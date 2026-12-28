// Runtime, part 2: the services `main` can use, and the test runner.

static nm_str nm_error(const char *what, const nm_str *path) {
    nm_str s = {0};
    nm_puts(&s, path->data, path->len);
    NM_LIT(&s, ": ");
    nm_puts(&s, what, strlen(what));
    return s;
}
static char *nm_path(const nm_str *s) {
    if (s->len && memchr(s->data, 0, s->len)) return 0;
    char *p = nm_alloc(s->len + 1, 1);
    if (s->len) memcpy(p, s->data, s->len);
    p[s->len] = 0;
    return p;
}

static nm_unit nat_Console_print(void *_, const nm_str *s) {
    flockfile(stdout);
    if (s->len) fwrite(s->data, 1, s->len, stdout);
    fputc('\n', stdout);
    funlockfile(stdout);
    return 0;
}
static NM_Option_str nat_Console_read(void *_) {
    char *line = 0;
    size_t cap = 0;
    fflush(stdout);
    ssize_t n = getline(&line, &cap, stdin);
    NM_Option_str r = {0};
    if (n >= 0) {
        if (n && line[n - 1] == '\n') n--;
        r.tag = 1;
        r.u.v1.f0 = nm_text(line, n);
    }
    free(line);
    return r;
}
static int64_t nat_Clock_now(void *_) {
    struct timespec t;
    clock_gettime(CLOCK_REALTIME, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}
static nm_unit nat_Clock_sleep(void *_, int64_t ms) {
    if (ms <= 0) return 0;
    struct timespec t = {ms / 1000, ms % 1000 * 1000000};
    while (nanosleep(&t, &t) && errno == EINTR) {}
    return 0;
}
static NM_Result_str nat_Files_read(void *_, const nm_str *path) {
    NM_Result_str r = {0};
    nm_str out = {0};
    char *p = nm_path(path), buf[65536];
    FILE *f = p ? fopen(p, "rb") : 0;
    size_t n;
    if (!p) errno = EINVAL;
    while (f && (n = fread(buf, 1, sizeof buf, f)) > 0) nm_puts(&out, buf, n);
    if (!f || ferror(f)) {
        r.tag = 1;
        r.u.v1.f0 = nm_error(strerror(errno), path);
        drop_nm_str(&out);
    } else {
        r.u.v0.f0 = out;
    }
    if (f) fclose(f);
    free(p);
    return r;
}
static NM_Result_unit nat_Files_write(void *_, const nm_str *path, const nm_str *text) {
    NM_Result_unit r = {0};
    char *p = nm_path(path);
    FILE *f = p ? fopen(p, "wb") : 0;
    if (!p) errno = EINVAL;
    bool ok = f && (!text->len || fwrite(text->data, 1, text->len, f) == (size_t)text->len);
    int e = errno;
    if (f && fclose(f)) {
        if (ok) e = errno;
        ok = false;
    }
    if (!ok) {
        r.tag = 1;
        r.u.v1.f0 = nm_error(strerror(e), path);
    }
    free(p);
    return r;
}
static int64_t nat_Random_between(void *_, int64_t lo, int64_t hi) {
    if (lo > hi) nm_trap("Random.between", "%lld is more than %lld", (long long)lo, (long long)hi);
    uint64_t span = (uint64_t)hi - (uint64_t)lo + 1, x;
    FILE *f = fopen("/dev/urandom", "rb");
    if (!f) nm_trap("Random.between", "the system has no random numbers");
    // Draw again instead of folding the range unevenly.
    do {
        if (fread(&x, sizeof x, 1, f) != 1) nm_trap("Random.between", "the system has no random numbers");
    } while (span && x >= UINT64_MAX - UINT64_MAX % span);
    fclose(f);
    return (int64_t)((uint64_t)lo + (span ? x % span : x));
}
static int nm_argc;
static char **nm_argv;
static NM_List_str nat_Args_all(void *_) {
    NM_List_str l = {0};
    for (int i = 1; i < nm_argc; i++) push_NM_List_str(&l, nm_text(nm_argv[i], strlen(nm_argv[i])));
    return l;
}

static NM_List_str nm_split(const nm_str *s, const nm_str *sep, const char *at) {
    NM_List_str l = {0};
    int64_t a = 0;
    if (!sep->len) nm_trap(at, "cannot split at an empty str");
    for (int64_t i = 0; i + sep->len <= s->len;) {
        if (memcmp(s->data + i, sep->data, sep->len)) { i++; continue; }
        push_NM_List_str(&l, nm_text(s->data + a, i - a));
        a = i += sep->len;
    }
    push_NM_List_str(&l, nm_text(s->data + a, s->len - a));
    return l;
}

// ---- tests: each case runs in a process of its own, so a failure ends only that case

typedef struct { const char *name, *at; bool inputs; void (*run)(bool show); } nm_test;

static int nm_case(const nm_test *t, const nm_row *replay, uint64_t seed, nm_str *say) {
    int p[2];
    fflush(stdout);
    if (pipe(p)) nm_trap(t->at, "the system cannot run another test");
    pid_t pid = fork();
    if (pid < 0) nm_trap(t->at, "the system cannot run another test");
    if (!pid) {
        dup2(p[1], 2);
        close(p[0]);
        close(p[1]);
        alarm(10);
        nm_made->n = 0;
        nm_replay = replay;
        nm_seed = seed;
        t->run(say != 0);
        _exit(0);
    }
    close(p[1]);
    char buf[4096];
    ssize_t n;
    while ((n = read(p[0], buf, sizeof buf)) > 0 || (n < 0 && errno == EINTR))
        if (say && n > 0) nm_puts(say, buf, n);
    close(p[0]);
    int st;
    while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    if (WIFSIGNALED(st)) return 102;
    return WEXITSTATUS(st);
}

// Try `next`; keep it if the test still fails and the row got no longer.
static bool nm_try(const nm_test *t, nm_row *best, nm_row *next, int *left) {
    if (--*left < 0) return false;
    int c = nm_case(t, next, 0, 0);
    if (c == 0 || c == 77 || nm_made->n > best->n) return false;
    *best = *nm_made;
    return true;
}
static void nm_shrink(const nm_test *t, nm_row *best) {
    static nm_row next;
    int left = 600;
    for (bool better = true; better && left > 0;) {
        better = false;
        for (int64_t k = 8; k; k /= 2)
            for (int64_t i = best->n - k; i >= 0; i--) {
                if (i + k > best->n) continue;
                next = *best;
                memmove(next.v + i, next.v + i + k, (next.n - i - k) * sizeof *next.v);
                next.n -= k;
                better |= nm_try(t, best, &next, &left);
            }
        for (int64_t i = 0; i < best->n; i++)
            for (uint64_t lo = 0; i < best->n && lo < best->v[i];) {
                // Binary search for the smallest choice that still fails.
                next = *best;
                next.v[i] = lo + (best->v[i] - lo) / 2;
                uint64_t mid = next.v[i];
                if (nm_try(t, best, &next, &left)) better = true;
                else lo = mid + 1;
            }
    }
}

static void nm_json(const char *s, int64_t n) {
    putchar('"');
    for (int64_t i = 0; i < n; i++) {
        unsigned char c = s[i];
        if (c == '"' || c == '\\') printf("\\%c", c);
        else if (c < 32) printf("\\u%04x", c);
        else putchar(c);
    }
    putchar('"');
}

// argv: [--json] [--seed N] [--only TEXT]
static int nm_run_tests(const nm_test *ts, int64_t count, int argc, char **argv) {
    bool json = false;
    const char *only = "";
    uint64_t seed = 1;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--json")) json = true;
        else if (!strcmp(argv[i], "--seed") && i + 1 < argc) seed = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--only") && i + 1 < argc) only = argv[++i];
    }
    nm_made = mmap(0, sizeof *nm_made, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (nm_made == MAP_FAILED) nm_trap("test", "out of memory");
    int64_t bad = 0, ran = 0;
    if (json) printf("{\"tests\":[");
    for (int64_t k = 0; k < count; k++) {
        const nm_test *t = &ts[k];
        if (!strstr(t->name, only)) continue;
        int64_t want = t->inputs ? 100 : 1, done = 0;
        nm_str say = {0};
        bool failed = false;
        for (int64_t tries = 0; done < want && tries < 20 * want && !failed; tries++) {
            int c = nm_case(t, 0, seed * 1000003 + tries, 0);
            if (c == 77) continue;
            done++;
            if (c) {
                static nm_row best;
                failed = true;
                best = *nm_made;
                if (t->inputs) nm_shrink(t, &best);
                nm_case(t, &best, 0, &say);
            }
        }
        if (!done) {
            failed = true;
            NM_LIT(&say, "no generated input met its `requires`\n");
        }
        if (json) {
            printf("%s{\"name\":", ran ? "," : "");
            nm_json(t->name, strlen(t->name));
            printf(",\"ok\":%s,\"cases\":%lld,\"output\":", failed ? "false" : "true", (long long)done);
            nm_json(say.data, say.len);
            putchar('}');
        } else {
            printf("%s %s", failed ? "FAIL" : "ok  ", t->name);
            if (t->inputs) printf(" (%lld cases)", (long long)done);
            putchar('\n');
            for (int64_t i = 0; i < say.len; i++) {
                if (!i || say.data[i - 1] == '\n') printf("     ");
                putchar(say.data[i]);
            }
        }
        drop_nm_str(&say);
        ran++;
        bad += failed;
    }
    if (json) printf("],\"ok\":%s,\"seed\":%llu}\n", bad ? "false" : "true", (unsigned long long)seed);
    else if (bad) printf("%lld of %lld tests failed (seed %llu)\n", (long long)bad, (long long)ran, (unsigned long long)seed);
    else printf("%lld tests passed\n", (long long)ran);
    return bad ? 1 : 0;
}
