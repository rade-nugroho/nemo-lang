// Runtime of Nemo programs, part 1: failures, text, tasks and channels.
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef uint8_t nm_unit;
// cap == 0: the bytes are part of the program and are never freed.
typedef struct { char *data; int64_t len, cap; } nm_str;

#define NM_MAX_LEN ((int64_t)1 << 47)
#define unlikely(x) __builtin_expect(!!(x), 0)

static _Noreturn __attribute__((cold, noinline, format(printf, 2, 3))) void nm_trap(const char *at, const char *fmt, ...) {
    va_list ap;
    fflush(stdout);
    flockfile(stderr);
    fprintf(stderr, "%s: ", at);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    fflush(stderr);
    _exit(101);
}

static void nm_on_signal(int sig) {
    static const char m[] = "stopped: out of stack (recursion too deep), or a bug in nemo\n";
    static const char f[] = "stopped: took longer than 10 seconds\n";
    if (sig == SIGALRM) (void)!write(2, f, sizeof f - 1);
    else (void)!write(2, m, sizeof m - 1);
    // Recursion rarely runs out inside stdio, so what was printed can still go out.
    if (!ftrylockfile(stdout)) fflush(stdout);
    _exit(101);
}

// Handlers need a stack of their own when the normal one has run out.
static void nm_guard_stack(void) {
    static _Thread_local char room[65536];
    stack_t s = {.ss_sp = room, .ss_size = sizeof room};
    if (sigaltstack(&s, 0)) return;
    struct sigaction a = {0};
    a.sa_handler = nm_on_signal;
    a.sa_flags = SA_ONSTACK;
    sigaction(SIGSEGV, &a, 0);
    sigaction(SIGBUS, &a, 0);
    sigaction(SIGALRM, &a, 0);
}

static void *nm_alloc(int64_t n, size_t size) {
    if (unlikely(n < 0 || n > NM_MAX_LEN || (size && (uint64_t)n > SIZE_MAX / size))) nm_trap("memory", "a list of %lld elements is too long", (long long)n);
    void *p = malloc(n * size ? n * size : 1);
    if (unlikely(!p)) nm_trap("memory", "out of memory");
    return p;
}

static void *nm_grow(void *old, int64_t *cap, int64_t need, size_t size) {
    int64_t n = *cap ? *cap * 2 : 4;
    if (n < need) n = need;
    if (unlikely(n > NM_MAX_LEN || (uint64_t)n > SIZE_MAX / size)) nm_trap("memory", "a list of %lld elements is too long", (long long)n);
    void *p = realloc(old, n * size);
    if (unlikely(!p)) nm_trap("memory", "out of memory");
    *cap = n;
    return p;
}

// ---- integers: every operation the compiler could not prove goes through these

static inline int64_t nm_add(int64_t a, int64_t b, const char *at) {
    int64_t r;
    if (unlikely(__builtin_add_overflow(a, b, &r))) nm_trap(at, "%lld + %lld does not fit in 64 bits", (long long)a, (long long)b);
    return r;
}
static inline int64_t nm_sub(int64_t a, int64_t b, const char *at) {
    int64_t r;
    if (unlikely(__builtin_sub_overflow(a, b, &r))) nm_trap(at, "%lld - %lld does not fit in 64 bits", (long long)a, (long long)b);
    return r;
}
static inline int64_t nm_mul(int64_t a, int64_t b, const char *at) {
    int64_t r;
    if (unlikely(__builtin_mul_overflow(a, b, &r))) nm_trap(at, "%lld * %lld does not fit in 64 bits", (long long)a, (long long)b);
    return r;
}
// The remaining tests are cheap next to a division, so they always stay.
static inline int64_t nm_div(int64_t a, int64_t b, const char *at) {
    if (unlikely(b == 0)) nm_trap(at, "%lld divided by zero", (long long)a);
    if (unlikely(a == INT64_MIN && b == -1)) nm_trap(at, "%lld / -1 does not fit in 64 bits", (long long)a);
    return a / b;
}
static inline int64_t nm_rem(int64_t a, int64_t b, const char *at) {
    if (unlikely(b == 0)) nm_trap(at, "%lld divided by zero", (long long)a);
    return b == -1 ? 0 : a % b;
}
static inline int64_t nm_index(int64_t i, int64_t len, const char *at) {
    if (unlikely((uint64_t)i >= (uint64_t)len)) nm_trap(at, "index %lld is outside a length of %lld", (long long)i, (long long)len);
    return i;
}

// ---- text

static inline nm_str mv_nm_str(nm_str *s) { nm_str v = *s; *s = (nm_str){0}; return v; }
static inline void drop_nm_str(nm_str *s) { if (s->cap) free(s->data); }
static nm_str nm_text(const char *p, int64_t n) {
    if (!n) return (nm_str){0};
    nm_str s = {nm_alloc(n, 1), n, n};
    memcpy(s.data, p, n);
    return s;
}
static nm_str copy_nm_str(const nm_str *s) { return s->cap ? nm_text(s->data, s->len) : *s; }
static bool eq_nm_str(const nm_str *a, const nm_str *b) { return a->len == b->len && (!a->len || !memcmp(a->data, b->data, a->len)); }
static int nm_cmp(const nm_str *a, const nm_str *b) {
    int64_t n = a->len < b->len ? a->len : b->len;
    int c = n ? memcmp(a->data, b->data, n) : 0;
    return c ? c : (a->len > b->len) - (a->len < b->len);
}
static void nm_puts(nm_str *b, const char *p, int64_t n) {
    if (!n) return;
    if (b->len + n > b->cap) b->data = nm_grow(b->data, &b->cap, b->len + n, 1);
    memcpy(b->data + b->len, p, n);
    b->len += n;
}
#define NM_LIT(b, s) nm_puts(b, s, sizeof(s) - 1)
static void show_int64_t(nm_str *b, const int64_t *x) {
    char t[24];
    nm_puts(b, t, snprintf(t, sizeof t, "%lld", (long long)*x));
}
static void show_bool(nm_str *b, const bool *x) {
    if (*x) NM_LIT(b, "true"); else NM_LIT(b, "false");
}
static void show_nm_str(nm_str *b, const nm_str *s) {
    NM_LIT(b, "\"");
    for (int64_t i = 0; i < s->len; i++) {
        char c = s->data[i];
        if (c == '"') NM_LIT(b, "\\\"");
        else if (c == '\\') NM_LIT(b, "\\\\");
        else if (c == '\n') NM_LIT(b, "\\n");
        else if (c == '\t') NM_LIT(b, "\\t");
        else if (c == '{') NM_LIT(b, "{{");
        else if (c == '}') NM_LIT(b, "}}");
        else nm_puts(b, &c, 1);
    }
    NM_LIT(b, "\"");
}
static nm_str nm_slice(const nm_str *s, int64_t lo, int64_t hi, const char *at) {
    if (unlikely(lo < 0 || lo > hi || hi > s->len)) nm_trap(at, "%lld..%lld is outside a length of %lld", (long long)lo, (long long)hi, (long long)s->len);
    return nm_text(s->data + lo, hi - lo);
}
static bool nm_space(char c) { return c == ' ' || (c >= '\t' && c <= '\r'); }
static nm_str nm_trim(const nm_str *s) {
    int64_t a = 0, b = s->len;
    while (a < b && nm_space(s->data[a])) a++;
    while (b > a && nm_space(s->data[b - 1])) b--;
    return nm_text(s->data + a, b - a);
}
static bool nm_parse(const nm_str *s, int64_t *out) {
    int64_t i = 0, v = 0;
    bool neg = s->len && s->data[0] == '-';
    if (neg) i++;
    if (i == s->len) return false;
    for (; i < s->len; i++) {
        int d = s->data[i] - '0';
        // Count down, so the smallest number fits too.
        if (d < 0 || d > 9 || __builtin_mul_overflow(v, 10, &v) || __builtin_sub_overflow(v, d, &v)) return false;
    }
    if (!neg && v == INT64_MIN) return false;
    *out = neg ? v : -v;
    return true;
}

// ---- tasks and channels
// shortcut: one lock for all channels and one OS thread per task, good for
// tens of tasks; a scheduler with many tasks per thread replaces both later.

static pthread_mutex_t nm_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t nm_news = PTHREAD_COND_INITIALIZER;
static int64_t nm_running = 1, nm_waiting, nm_epoch;

static void nm_changed(void) {
    nm_epoch++;
    nm_waiting = 0;
    pthread_cond_broadcast(&nm_news);
}
// Wait for any change. If every task waits, no change can come.
static void nm_wait(const char *at) {
    int64_t e = nm_epoch;
    if (++nm_waiting == nm_running) nm_trap(at, "deadlock: every task is waiting for another one");
    while (e == nm_epoch) pthread_cond_wait(&nm_news, &nm_lock);
}

typedef struct { int64_t open; } nm_scope;
typedef struct { nm_scope *scope; void (*run)(void *); void *env; } nm_task;

static void *nm_thread(void *p) {
    nm_task t = *(nm_task *)p;
    free(p);
    nm_guard_stack();
    t.run(t.env);
    pthread_mutex_lock(&nm_lock);
    nm_running--;
    t.scope->open--;
    nm_changed();
    pthread_mutex_unlock(&nm_lock);
    return 0;
}
static void nm_spawn(nm_scope *s, void (*run)(void *), void *env, const char *at) {
    nm_task *t = nm_alloc(1, sizeof *t);
    *t = (nm_task){s, run, env};
    pthread_mutex_lock(&nm_lock);
    nm_running++;
    s->open++;
    pthread_mutex_unlock(&nm_lock);
    pthread_t id;
    if (pthread_create(&id, 0, nm_thread, t)) nm_trap(at, "the system cannot start another task");
    pthread_detach(id);
}
static void nm_join(nm_scope *s, const char *at) {
    pthread_mutex_lock(&nm_lock);
    while (s->open) nm_wait(at);
    pthread_mutex_unlock(&nm_lock);
}

typedef struct {
    char *data;
    size_t size;
    int64_t cap, len, head;
    bool closed;
    void (*drop)(void *);
} nm_chan;

static nm_chan *nm_chan_new(size_t size, int64_t cap, void (*drop)(void *), const char *at) {
    if (cap < 1) nm_trap(at, "a channel needs room for at least one value, not %lld", (long long)cap);
    nm_chan *c = nm_alloc(1, sizeof *c);
    *c = (nm_chan){nm_alloc(cap, size), size, cap, 0, 0, false, drop};
    return c;
}
static void nm_chan_free(nm_chan *c) {
    if (!c) return;
    for (int64_t i = 0; c->drop && i < c->len; i++) c->drop(c->data + (c->head + i) % c->cap * c->size);
    free(c->data);
    free(c);
}
static void nm_send(nm_chan *c, const void *v, const char *at) {
    pthread_mutex_lock(&nm_lock);
    while (c->len == c->cap && !c->closed) nm_wait(at);
    if (c->closed) nm_trap(at, "sent on a closed channel");
    memcpy(c->data + (c->head + c->len++) % c->cap * c->size, v, c->size);
    nm_changed();
    pthread_mutex_unlock(&nm_lock);
}
static bool nm_recv(nm_chan *c, void *out, const char *at) {
    pthread_mutex_lock(&nm_lock);
    while (!c->len && !c->closed) nm_wait(at);
    bool some = c->len > 0;
    if (some) {
        memcpy(out, c->data + c->head * c->size, c->size);
        c->head = (c->head + 1) % c->cap;
        c->len--;
        nm_changed();
    }
    pthread_mutex_unlock(&nm_lock);
    return some;
}
static void nm_close(nm_chan *c) {
    pthread_mutex_lock(&nm_lock);
    c->closed = true;
    nm_changed();
    pthread_mutex_unlock(&nm_lock);
}

// ---- generated test inputs
// Every input is built from a row of small choices. Shrinking a failing input
// means shortening that row and lowering its numbers, for any type.

#define NM_CHOICES 4096
typedef struct { int64_t n; uint64_t v[NM_CHOICES]; } nm_row;
static nm_row *nm_made;              // shared with the parent process
static const nm_row *nm_replay;      // null: draw at random
static uint64_t nm_seed;
static int nm_depth;

static uint64_t nm_random(void) {
    uint64_t z = (nm_seed += 0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
    return z ^ (z >> 31);
}
static uint64_t nm_draw(uint64_t below) {
    int64_t i = nm_made->n;
    if (i >= NM_CHOICES) return 0;
    uint64_t x = !nm_replay ? nm_random() % below : i < nm_replay->n ? nm_replay->v[i] % below : 0;
    nm_made->v[i] = x;
    nm_made->n = i + 1;
    return x;
}
static int64_t nm_zigzag(uint64_t x) { return x & 1 ? (int64_t)(x / 2) + 1 : -(int64_t)(x / 2); }
static int64_t gen_int64_t(void) {
    static const int64_t edge[] = {INT64_MAX, INT64_MIN, INT64_MAX - 1, INT64_MIN + 1, (int64_t)1 << 32, -((int64_t)1 << 32)};
    uint64_t k = nm_draw(12);
    if (k < 7) return nm_zigzag(nm_draw(21));
    if (k < 11) return nm_zigzag(nm_draw(2001));
    return edge[nm_draw(6)];
}
static bool gen_bool(void) { return nm_draw(2); }
static bool nm_more(void) { return nm_depth < 5 && nm_draw(8); }
static nm_str gen_nm_str(void) {
    static const char *const bits[] = {"a", "b", "0", "7", " ", "-", ",", "\n", "Z", "\"", "\xc3\xa9"};
    nm_str s = {0};
    while (s.len < 64 && nm_draw(6)) {
        const char *b = bits[nm_draw(11)];
        nm_puts(&s, b, strlen(b));
    }
    return s;
}
