// What Lean's file API cannot do: read and write at a position, get or change a file's size, and force
// data to disk. This file knows nothing about records, hashes or values.
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <sys/stat.h>
#include <unistd.h>
#include <lean/lean.h>

static lean_external_class *file_class;
static pthread_once_t file_class_once = PTHREAD_ONCE_INIT;

static void file_close(void *fd) { close((int)(intptr_t)fd); }
static void file_foreach(void *fd, b_lean_obj_arg f) { (void)fd; (void)f; }
static void file_register(void) { file_class = lean_register_external_class(file_close, file_foreach); }
static int file_fd(b_lean_obj_arg file) { return (int)(intptr_t)lean_get_external_data(file); }
static lean_obj_res io_error(int code) { return lean_io_result_mk_error(lean_decode_io_error(code, NULL)); }

// off_t is signed, so check the whole range before converting to it.
static int valid_range(uint64_t offset, size_t size) {
    return offset <= (uint64_t)INT64_MAX && size <= (uint64_t)INT64_MAX - offset;
}

LEAN_EXPORT lean_obj_res pudding_file_open(b_lean_obj_arg path, uint8_t writable) {
    pthread_once(&file_class_once, file_register);
    int fd;
    do fd = open(lean_string_cstr(path), O_CLOEXEC | (writable ? O_RDWR | O_CREAT : O_RDONLY), 0644);
    while (fd < 0 && errno == EINTR);
    if (fd < 0) return lean_io_result_mk_error(lean_decode_io_error(errno, path));
    return lean_io_result_mk_ok(lean_alloc_external(file_class, (void *)(intptr_t)fd));
}

// Returns fewer bytes only at the end of the file.
LEAN_EXPORT lean_obj_res pudding_file_read(b_lean_obj_arg file, uint64_t offset, size_t size) {
    if (!valid_range(offset, size) || lean_alloc_sarray_would_overflow(1, size)) return io_error(EINVAL);
    lean_object *bytes = lean_alloc_sarray(1, 0, size);
    size_t done = 0;
    while (done < size) {
        ssize_t n = pread(file_fd(file), lean_sarray_cptr(bytes) + done, size - done, (off_t)(offset + done));
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) { int code = errno; lean_dec(bytes); return io_error(code); }
        if (n == 0) break;
        done += (size_t)n;
    }
    lean_sarray_set_size(bytes, done);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res pudding_file_write(b_lean_obj_arg file, uint64_t offset, b_lean_obj_arg bytes) {
    size_t size = lean_sarray_size(bytes), done = 0;
    if (!valid_range(offset, size)) return io_error(EINVAL);
    while (done < size) {
        ssize_t n = pwrite(file_fd(file), lean_sarray_cptr(bytes) + done, size - done, (off_t)(offset + done));
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return io_error(n < 0 ? errno : EIO);
        done += (size_t)n;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res pudding_file_size(b_lean_obj_arg file) {
    struct stat info;
    if (fstat(file_fd(file), &info) != 0) return io_error(errno);
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)info.st_size));
}

LEAN_EXPORT lean_obj_res pudding_file_truncate(b_lean_obj_arg file, uint64_t size) {
    if (!valid_range(size, 0)) return io_error(EINVAL);
    int result;
    do result = ftruncate(file_fd(file), (off_t)size); while (result != 0 && errno == EINTR);
    return result == 0 ? lean_io_result_mk_ok(lean_box(0)) : io_error(errno);
}

// Also works on a directory opened for reading, which makes new or renamed files durable.
LEAN_EXPORT lean_obj_res pudding_file_sync(b_lean_obj_arg file) {
    int result;
#ifdef F_FULLFSYNC
    // On macOS, fsync alone does not flush the drive's own cache. Some files do not support F_FULLFSYNC.
    do result = fcntl(file_fd(file), F_FULLFSYNC); while (result == -1 && errno == EINTR);
    if (result != -1) return lean_io_result_mk_ok(lean_box(0));
    if (errno != ENOTSUP && errno != EINVAL && errno != ENOTTY) return io_error(errno);
#endif
    do result = fsync(file_fd(file)); while (result != 0 && errno == EINTR);
    return result == 0 ? lean_io_result_mk_ok(lean_box(0)) : io_error(errno);
}

// Everything written to this file so far reaches the disk before anything written later. This can return
// sooner than a full sync. If barriers are not supported, use a full sync, because on macOS fsync alone
// does not keep the drive's writes in order.
LEAN_EXPORT lean_obj_res pudding_file_barrier(b_lean_obj_arg file) {
#ifdef F_BARRIERFSYNC
    int result;
    do result = fcntl(file_fd(file), F_BARRIERFSYNC); while (result == -1 && errno == EINTR);
    if (result != -1) return lean_io_result_mk_ok(lean_box(0));
#endif
    return pudding_file_sync(file);
}
