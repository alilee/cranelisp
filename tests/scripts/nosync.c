/* Preloaded into test runs by nosync.sh: a disk sync does nothing. */
int fsync(int fd) { (void)fd; return 0; }
int fdatasync(int fd) { (void)fd; return 0; }
