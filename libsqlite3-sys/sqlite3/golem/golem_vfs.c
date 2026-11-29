/*
** The Golem SQLite VFS.
**
** On WASI, SQLite's default VFS is the unix VFS with dot-file locking. On Golem
** an agent's Stores (its own instance and the instances of the tool calls it
** hosts) share one filesystem, so the database locks must be shared by them
** too, and a lock must end when its Store ends. This VFS keeps the file IO of
** SQLite's "unix-none" VFS and replaces its locking:
**
**   - Between the connections of one Store, a table per database file keeps
**     SQLite's lock levels, as the unix VFS does between the connections of one
**     process (unixInodeInfo). A conflict there is SQLITE_BUSY at once.
**   - Between Stores, the host lock of golem:file-lock is taken when the first
**     connection of the Store takes a lock on the file, and released when the
**     last one leaves. The host acquire waits, bounded by the executor, for
**     another Store to release the lock.
**   - SQLite's busy handler sleeps and retries after every SQLITE_BUSY. A retry
**     cannot succeed after a refusal of this VFS: inside one Store no other
**     code runs during the busy handler, and the host acquire already waited.
**     So after a refusal xSleep does not sleep, and the retries that follow it
**     are refused without asking the host again, until the busy handler gives
**     up. sqlite3_sleep() called right after a refusal does not sleep either.
**
** SQLite builds for WASI without threads, so the tables need no mutex.
*/

#include "../sqlite3.h"
#include "file_lock_guest.h"

#include <stddef.h>
#include <string.h>

typedef struct GolemInode GolemInode;
struct GolemInode {
  char *zPath;          /* The database path, as SQLite opened it */
  int nRef;             /* Open files on the path */
  int nShared;          /* Connections holding SHARED or more */
  int eFileLock;        /* The highest lock any connection holds */
  GolemInode *pNext;
};

/* The state this VFS adds after the unix VFS's file object. */
typedef struct GolemFile {
  GolemInode *pInode;   /* NULL for files SQLite never locks */
  int eFileLock;        /* The lock this connection holds */
} GolemFile;

typedef enum {
  LATCH_NONE,
  LATCH_REFUSED,        /* The last lock request was refused */
  LATCH_RETRYING        /* The busy handler slept after a refusal */
} GolemLatch;

static sqlite3_vfs golemVfs;
static sqlite3_vfs *pUnixVfs;
static const sqlite3_io_methods *pUnixMethods;
static sqlite3_io_methods golemMethods;
static int golemFileOffset;
static GolemInode *pInodes;
static GolemLatch eLatch = LATCH_NONE;

static GolemFile *golemFile(sqlite3_file *pFile){
  return (GolemFile*)((char*)pFile + golemFileOffset);
}

static GolemInode *inodeFor(const char *zPath){
  GolemInode *p;
  for(p=pInodes; p; p=p->pNext){
    if( strcmp(p->zPath, zPath)==0 ){
      p->nRef++;
      return p;
    }
  }
  p = sqlite3_malloc(sizeof(GolemInode));
  if( p==0 ) return 0;
  memset(p, 0, sizeof(GolemInode));
  p->zPath = sqlite3_mprintf("%s", zPath);
  if( p->zPath==0 ){
    sqlite3_free(p);
    return 0;
  }
  p->nRef = 1;
  p->pNext = pInodes;
  pInodes = p;
  return p;
}

static void inodeRelease(GolemInode *pInode){
  GolemInode **pp;
  if( --pInode->nRef>0 ) return;
  for(pp=&pInodes; *pp; pp=&(*pp)->pNext){
    if( *pp==pInode ){
      *pp = pInode->pNext;
      break;
    }
  }
  sqlite3_free(pInode->zPath);
  sqlite3_free(pInode);
}

static int hostAcquire(GolemInode *pInode){
  file_lock_guest_string_t path;
  golem_file_lock_locks_lock_error_t err;
  file_lock_guest_string_set(&path, pInode->zPath);
  return golem_file_lock_locks_acquire(&path, &err) ? SQLITE_OK : SQLITE_BUSY;
}

static void hostRelease(GolemInode *pInode){
  file_lock_guest_string_t path;
  file_lock_guest_string_set(&path, pInode->zPath);
  golem_file_lock_locks_release(&path);
}

/* The lock rules of unixLock(), with the host lock in place of the POSIX locks. */
static int golemTryLock(GolemFile *p, int eFileLock){
  GolemInode *pInode = p->pInode;
  if( (p->eFileLock!=pInode->eFileLock
        && (pInode->eFileLock>=SQLITE_LOCK_PENDING || eFileLock>SQLITE_LOCK_SHARED)) ){
    return SQLITE_BUSY;
  }
  if( eFileLock==SQLITE_LOCK_SHARED
   && (pInode->eFileLock==SQLITE_LOCK_SHARED || pInode->eFileLock==SQLITE_LOCK_RESERVED) ){
    p->eFileLock = SQLITE_LOCK_SHARED;
    pInode->nShared++;
    return SQLITE_OK;
  }
  if( eFileLock==SQLITE_LOCK_EXCLUSIVE && p->eFileLock==SQLITE_LOCK_RESERVED ){
    p->eFileLock = SQLITE_LOCK_PENDING;
    pInode->eFileLock = SQLITE_LOCK_PENDING;
  }
  if( eFileLock==SQLITE_LOCK_SHARED ){
    int rc = hostAcquire(pInode);
    if( rc!=SQLITE_OK ) return rc;
    p->eFileLock = SQLITE_LOCK_SHARED;
    pInode->eFileLock = SQLITE_LOCK_SHARED;
    pInode->nShared = 1;
    return SQLITE_OK;
  }
  if( eFileLock==SQLITE_LOCK_EXCLUSIVE && pInode->nShared>1 ){
    return SQLITE_BUSY;
  }
  p->eFileLock = eFileLock;
  pInode->eFileLock = eFileLock;
  return SQLITE_OK;
}

static int golemLock(sqlite3_file *pFile, int eFileLock){
  GolemFile *p = golemFile(pFile);
  int rc;
  if( p->pInode==0 || p->eFileLock>=eFileLock ) return SQLITE_OK;
  if( eLatch==LATCH_RETRYING ){
    eLatch = LATCH_REFUSED;
    return SQLITE_BUSY;
  }
  rc = golemTryLock(p, eFileLock);
  eLatch = rc==SQLITE_BUSY ? LATCH_REFUSED : LATCH_NONE;
  return rc;
}

/* The unlock rules of posixUnlock(). */
static int golemUnlock(sqlite3_file *pFile, int eFileLock){
  GolemFile *p = golemFile(pFile);
  GolemInode *pInode = p->pInode;
  if( pInode==0 || p->eFileLock<=eFileLock ) return SQLITE_OK;
  if( p->eFileLock>SQLITE_LOCK_SHARED ){
    pInode->eFileLock = SQLITE_LOCK_SHARED;
  }
  if( eFileLock==SQLITE_LOCK_NONE ){
    pInode->nShared--;
    if( pInode->nShared==0 ){
      pInode->eFileLock = SQLITE_LOCK_NONE;
      hostRelease(pInode);
    }
  }
  p->eFileLock = eFileLock;
  return SQLITE_OK;
}

static int golemCheckReservedLock(sqlite3_file *pFile, int *pResOut){
  GolemFile *p = golemFile(pFile);
  *pResOut = p->pInode!=0 && p->pInode->eFileLock>SQLITE_LOCK_SHARED;
  return SQLITE_OK;
}

static int golemClose(sqlite3_file *pFile){
  GolemFile *p = golemFile(pFile);
  if( p->pInode ){
    golemUnlock(pFile, SQLITE_LOCK_NONE);
    inodeRelease(p->pInode);
    p->pInode = 0;
  }
  return pUnixMethods->xClose(pFile);
}

static int golemOpen(
  sqlite3_vfs *pVfs,
  sqlite3_filename zName,
  sqlite3_file *pFile,
  int flags,
  int *pOutFlags
){
  GolemFile *p = golemFile(pFile);
  int rc;
  (void)pVfs;
  memset(p, 0, sizeof(GolemFile));
  rc = pUnixVfs->xOpen(pUnixVfs, zName, pFile, flags, pOutFlags);
  if( rc!=SQLITE_OK || pFile->pMethods==0 ) return rc;
  if( pUnixMethods==0 ){
    pUnixMethods = pFile->pMethods;
    golemMethods = *pUnixMethods;
    golemMethods.xClose = golemClose;
    golemMethods.xLock = golemLock;
    golemMethods.xUnlock = golemUnlock;
    golemMethods.xCheckReservedLock = golemCheckReservedLock;
  }
  if( pFile->pMethods!=pUnixMethods ) return rc;
  if( (flags & SQLITE_OPEN_MAIN_DB) && zName ){
    p->pInode = inodeFor(zName);
    if( p->pInode==0 ){
      pUnixMethods->xClose(pFile);
      pFile->pMethods = 0;
      return SQLITE_NOMEM;
    }
  }
  pFile->pMethods = &golemMethods;
  return rc;
}

static int golemSleep(sqlite3_vfs *pVfs, int microseconds){
  (void)pVfs;
  if( eLatch==LATCH_REFUSED ){
    eLatch = LATCH_RETRYING;
    return microseconds;
  }
  return pUnixVfs->xSleep(pUnixVfs, microseconds);
}

/* Registers the Golem VFS as the default; SQLITE_EXTRA_INIT runs it from sqlite3_initialize(). */
int golem_vfs_init(const char *zUnused){
  (void)zUnused;
  if( pUnixVfs ) return SQLITE_OK;
  pUnixVfs = sqlite3_vfs_find("unix-none");
  if( pUnixVfs==0 ) return SQLITE_ERROR;
  golemFileOffset = (pUnixVfs->szOsFile + 7) & ~7;
  golemVfs = *pUnixVfs;
  golemVfs.zName = "golem";
  golemVfs.pNext = 0;
  golemVfs.szOsFile = golemFileOffset + (int)sizeof(GolemFile);
  golemVfs.xOpen = golemOpen;
  golemVfs.xSleep = golemSleep;
  return sqlite3_vfs_register(&golemVfs, 1);
}
