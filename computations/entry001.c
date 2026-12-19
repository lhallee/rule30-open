/* entry001.c: when right halves driven by 001 enter one of a list of traps for 001, for computations/entry001.py.

   A right half is the cells 1, 2, ... beside the center, cell 0. Driven by 001 from phase ph, the center at step t is
   black exactly when (t + ph) % 3 == 2, and one step is a_i <- a_(i-1) xor (a_i or a_(i+1)). With bit i of a row the
   cell i + 1 this is y = ((x << 1) | center) ^ (x | (x >> 1)), carried across 64-bit words. One step moves the last
   black cell of a finite half one cell right, so the row of a half of n cells has its black cells among cells
   1 .. n + t at step t.

   A trap is a list of states, each a label and a window of the first K cells. A half is in it at step t when its cells
   1 .. K are the window of a state whose label is congruent to t + ph modulo 3. Every trap of a list is closed, so a
   half that is in one stays in it. A half is reported at the first step at which it is in some trap of the list, with
   the least index of a trap it is in. The states of all traps sit in one hash table keyed by the phase and the first
   KEY cells, KEY the width of the narrowest trap and at most 64; a hit is then compared on the trap's whole width.

   Input on stdin: the number of traps; for each trap a line "K count" and count lines "label window" (the window in
   hex, bit i is cell i + 1); then the lines of the mode. Each line of output starts with a letter.

   census N horizon lo hi threads
     The halves of at most N cells are the pairs (ph, R) with R < 2^N. One step of (ph - 1, r) with r < 2^(N-1) is a
     pair (ph, R), and the step is one-to-one on finite halves, so every pair is, for some k, the row after k steps of
     exactly one start, a pair that is no such step, and enters at max(0, E - k) if that start enters at step E.
     Runs the starts whose index in the order of (ph, R) is in [lo, hi), each to step `horizon`, and prints
     "C ph R entry trap" for each in that order (entry and trap -1 when the half is in no trap by then). Lines "P done"
     report progress.
   halves horizon threads
     Input lines "phase hex" after the traps, one half each. Runs each to step `horizon` and prints
     "H index entry trap" as each finishes.
   coin phase start width runs horizon seed threads
     One input line "hex" after the traps. The half runs by the rule from `phase`; if it is in a trap at a step before
     `start`, "E step trap" is printed and nothing else. From step `start` on, cells 1 .. width follow the rule and
     cell width + 1 is a fresh fair coin at every step (xorshift64, one stream per run, from `seed`), and
     "R run entry trap" gives, for each run, the first step at which cells 1 .. width are in a trap, counted from
     `start`, or -1 within `horizon` steps. `width` must be at least the widest trap.

   Build: computations/entry001.py compiles it with -O3 -march=native -fopenmp. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef struct { int cells, count, words; uint64_t *win; int *label; } Trap;
static Trap *traps;
static int ntraps, keybits, widest;
static uint64_t keymask;

typedef struct { uint64_t key; int trap, idx; } Slot;
static Slot *table;
static uint32_t tbits, tmask;

static int hexval(char ch) { return ch <= '9' ? ch - '0' : (ch | 32) - 'a' + 10; }

/* Reads a hex number into words (bit i of the number is bit i % 64 of word i / 64); returns its words, at least 1. */
static int read_hex(const char *hex, uint64_t **out) {
    int len = (int)strlen(hex), words = (4 * len + 63) / 64;
    if (words < 1) words = 1;
    uint64_t *w = calloc(words, 8);
    for (int j = 0; j < len; j++) w[(4 * j) / 64] |= (uint64_t)hexval(hex[len - 1 - j]) << ((4 * j) % 64);
    *out = w;
    return words;
}

static uint32_t slot_of(uint64_t key) { return (uint32_t)((key * 0x9E3779B97F4A7C15ULL) >> (64 - tbits)); }

static void load_traps(void) {
    static char hex[4096];
    if (scanf("%d", &ntraps) != 1 || ntraps < 1) { fprintf(stderr, "bad trap count\n"); exit(2); }
    traps = calloc(ntraps, sizeof(Trap));
    int total = 0;
    keybits = 64;
    widest = 0;
    for (int k = 0; k < ntraps; k++) {
        Trap *t = &traps[k];
        if (scanf("%d %d", &t->cells, &t->count) != 2 || t->cells < 1 || t->count < 1) {
            fprintf(stderr, "bad trap header %d\n", k);
            exit(2);
        }
        t->words = (t->cells + 63) / 64;
        t->win = calloc((size_t)t->count * t->words, 8);
        t->label = calloc(t->count, sizeof(int));
        for (int i = 0; i < t->count; i++) {
            uint64_t *w;
            if (scanf("%d %4095s", &t->label[i], hex) != 2) {
                fprintf(stderr, "bad state %d of trap %d\n", i, k);
                exit(2);
            }
            int words = read_hex(hex, &w);
            for (int j = 0; j < words && j < t->words; j++) t->win[(size_t)i * t->words + j] = w[j];
            free(w);
        }
        if (t->cells < keybits) keybits = t->cells;
        if (t->cells > widest) widest = t->cells;
        total += t->count;
    }
    keymask = keybits >= 64 ? ~0ULL : (1ULL << keybits) - 1;
    for (tbits = 4; (1u << tbits) < 4u * (uint32_t)total; tbits++) {}
    tmask = (1u << tbits) - 1;
    table = malloc(sizeof(Slot) << tbits);
    for (uint32_t s = 0; s <= tmask; s++) table[s].trap = -1;
    for (int k = 0; k < ntraps; k++)
        for (int i = 0; i < traps[k].count; i++) {
            uint64_t window = traps[k].win[(size_t)i * traps[k].words];
            uint64_t key = (window & keymask) << 2 | (uint64_t)(traps[k].label[i] % 3);
            uint32_t s = slot_of(key);
            while (table[s].trap >= 0) s = (s + 1) & tmask;
            table[s].key = key;
            table[s].trap = k;
            table[s].idx = i;
        }
}

/* Whether cells 1 .. K of the row x are the window of state i of trap k (x holds at least the trap's words). */
static int full_match(int k, int i, const uint64_t *x) {
    const Trap *t = &traps[k];
    const uint64_t *w = t->win + (size_t)i * t->words;
    for (int j = 0; j < t->words; j++) {
        int rem = t->cells - 64 * j;
        uint64_t m = rem >= 64 ? ~0ULL : (1ULL << rem) - 1;
        if ((x[j] & m) != w[j]) return 0;
    }
    return 1;
}

/* The least index of a trap whose state the row x is in at phase p, or -1. */
static int lookup(int p, const uint64_t *x) {
    uint64_t key = (x[0] & keymask) << 2 | (uint64_t)p;
    int found = -1;
    for (uint32_t s = slot_of(key); table[s].trap >= 0; s = (s + 1) & tmask)
        if (table[s].key == key && (found < 0 || table[s].trap < found) && full_match(table[s].trap, table[s].idx, x))
            found = table[s].trap;
    return found;
}

/* One step of words 0 .. nw - 1 of the row; x[nw] is read and must be 0 beyond the row. */
static inline void step_row(const uint64_t *restrict x, uint64_t *restrict y, size_t nw, uint64_t c) {
    y[0] = ((x[0] << 1) | c) ^ (x[0] | (x[0] >> 1) | (x[1] << 63));
    for (size_t k = 1; k < nw; k++)
        y[k] = ((x[k] << 1) | (x[k - 1] >> 63)) ^ (x[k] | (x[k] >> 1) | (x[k + 1] << 63));
}

/* Two rows of one thread; words [0, dirty) of either may be nonzero, every word beyond is 0. */
typedef struct { uint64_t *a, *b; size_t cap, dirty; } Rows;

static void rows_init(Rows *r, size_t cap) {
    r->cap = cap;
    r->a = calloc(cap, 8);
    r->b = calloc(cap, 8);
    r->dirty = 0;
    if (!r->a || !r->b) { fprintf(stderr, "out of memory\n"); exit(3); }
}

/* Runs the half (hw words, black cells among 1 .. n0) from phase ph to step `horizon`: the first step at which it is
   in a trap, with the trap in *trap, or -1. With `final` set, the row at step `horizon` is left in *final (words
   [0, *finalw)) when the half is in no trap by then. */
static long run(Rows *r, const uint64_t *half, size_t hw, long n0, int ph, long horizon, int *trap,
                uint64_t **final, size_t *finalw) {
    size_t need = (size_t)((n0 + horizon) / 64) + 3, wide = (size_t)(widest + 63) / 64;
    if (need < wide + 1) need = wide + 1;
    if (need < hw + 2) need = hw + 2;
    if (need > r->cap) {
        free(r->a);
        free(r->b);
        rows_init(r, need);
    }
    memset(r->a, 0, 8 * r->dirty);
    memset(r->b, 0, 8 * r->dirty);
    memcpy(r->a, half, 8 * hw);
    size_t dirty = hw;
    uint64_t *x = r->a, *y = r->b;
    long t;
    *trap = -1;
    for (t = 0;; t++) {
        int p = (int)((t + ph) % 3);
        int k = lookup(p, x);
        if (k >= 0) { *trap = k; break; }
        if (t == horizon) break;
        size_t nw = (size_t)((n0 + t) / 64) + 1;  /* the words of cells 1 .. n0 + t + 1 */
        step_row(x, y, nw, (uint64_t)(p == 2));
        if (nw > dirty) dirty = nw;
        uint64_t *s = x;
        x = y;
        y = s;
    }
    r->dirty = dirty;
    if (final) {
        *final = x;
        *finalw = dirty;
    }
    return *trap >= 0 ? t : -1;
}

static int threads_of(const char *s) {
    int n = atoi(s);
    return n < 1 ? 1 : n;
}

static int census(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: entry001 census N horizon lo hi threads\n"); return 1; }
    int N = atoi(argv[2]);
    long horizon = atol(argv[3]), lo = atol(argv[4]), hi = atol(argv[5]);
    int threads = threads_of(argv[6]);
    if (N < 1 || N > 30) { fprintf(stderr, "N must be 1 .. 30\n"); return 1; }
    uint64_t size = 1ULL << N;
    uint8_t *image = calloc(3 * size, 1);
    for (int ph = 0; ph < 3; ph++) {
        uint64_t c = (uint64_t)((ph + 2) % 3 == 2);  /* the center of the step from phase ph - 1 */
        for (uint64_t x = 0; x < size / 2; x++) image[ph * size + ((((x << 1) | c) ^ (x | (x >> 1))) & (size - 1))] = 1;
    }
    long starts = 0;
    for (uint64_t i = 0; i < 3 * size; i++) starts += !image[i];
    uint64_t *start = malloc(8 * (size_t)starts);
    long j = 0;
    for (uint64_t i = 0; i < 3 * size; i++)
        if (!image[i]) start[j++] = i;
    free(image);
    if (hi < 0 || hi > starts) hi = starts;
    if (lo < 0) lo = 0;
    long n = hi > lo ? hi - lo : 0;
    long *entry = malloc(8 * (size_t)(n > 0 ? n : 1));
    int *which = malloc(sizeof(int) * (size_t)(n > 0 ? n : 1));
    long done = 0, every = n / 1000 > 0 ? n / 1000 : 1;
#ifdef _OPENMP
    omp_set_num_threads(threads);
#endif
#pragma omp parallel
    {
        Rows r;
        rows_init(&r, (size_t)((N + horizon) / 64) + 3);
#pragma omp for schedule(dynamic, 16)
        for (long i = 0; i < n; i++) {
            uint64_t id = start[lo + i], half = id % size;
            entry[i] = run(&r, &half, 1, N, (int)(id / size), horizon, &which[i], NULL, NULL);
            long now;
#pragma omp atomic capture
            now = ++done;
            if (now % every == 0) {
#pragma omp critical
                {
                    printf("P %ld\n", now);
                    fflush(stdout);
                }
            }
        }
        free(r.a);
        free(r.b);
    }
    for (long i = 0; i < n; i++) {
        uint64_t id = start[lo + i];
        printf("C %d %llu %ld %d\n", (int)(id / size), (unsigned long long)(id % size), entry[i], which[i]);
    }
    return 0;
}

static int halves(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: entry001 halves horizon threads\n"); return 1; }
    long horizon = atol(argv[2]);
    int threads = threads_of(argv[3]);
    int cap = 1024, n = 0;
    int *phase = malloc(sizeof(int) * cap);
    uint64_t **half = malloc(sizeof(uint64_t *) * cap);
    int *words = malloc(sizeof(int) * cap);
    static char hex[65536];
    int ph;
    while (scanf("%d %65535s", &ph, hex) == 2) {
        if (n == cap) {
            cap *= 2;
            phase = realloc(phase, sizeof(int) * cap);
            half = realloc(half, sizeof(uint64_t *) * cap);
            words = realloc(words, sizeof(int) * cap);
        }
        phase[n] = ((ph % 3) + 3) % 3;
        words[n] = read_hex(hex, &half[n]);
        n++;
    }
#ifdef _OPENMP
    omp_set_num_threads(threads);
#endif
#pragma omp parallel
    {
        Rows r;
        rows_init(&r, 16);
#pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < n; i++) {
            int which;
            long e = run(&r, half[i], (size_t)words[i], 64L * words[i], phase[i], horizon, &which, NULL, NULL);
#pragma omp critical
            {
                printf("H %d %ld %d\n", i, e, which);
                fflush(stdout);
            }
        }
        free(r.a);
        free(r.b);
    }
    return 0;
}

static inline uint64_t xorshift(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return *s = x;
}

static int coin(int argc, char **argv) {
    if (argc < 9) { fprintf(stderr, "usage: entry001 coin phase start width runs horizon seed threads\n"); return 1; }
    int ph = ((atoi(argv[2]) % 3) + 3) % 3, width = atoi(argv[4]), runs = atoi(argv[5]);
    long start = atol(argv[3]), horizon = atol(argv[6]);
    uint64_t seed = strtoull(argv[7], NULL, 10);
    int threads = threads_of(argv[8]);
    if (width < widest) { fprintf(stderr, "the window must be at least %d cells\n", widest); return 1; }
    static char hex[65536];
    if (scanf("%65535s", hex) != 1) { fprintf(stderr, "no half\n"); return 1; }
    uint64_t *half;
    int hw = read_hex(hex, &half);
    /* the exact run to step start - 1, then the row at step start */
    Rows r;
    rows_init(&r, 16);
    uint64_t *row = half;
    size_t roww = (size_t)hw;
    if (start > 0) {
        int which;
        long e = run(&r, half, (size_t)hw, 64L * hw, ph, start - 1, &which, &row, &roww);
        if (e >= 0) {
            printf("E %ld %d\n", e, which);
            return 0;
        }
        /* one more step, from step start - 1 to step start */
        size_t nw = (size_t)((64L * hw + start - 1) / 64) + 1;
        uint64_t *next = row == r.a ? r.b : r.a;
        step_row(row, next, nw, (uint64_t)((start - 1 + ph) % 3 == 2));
        row = next;
        roww = nw;
    }
    int q = width / 64, rem = width % 64, cw = q + 2;  /* words of cells 1 .. width and the coin, and one beyond */
    uint64_t low = rem ? (1ULL << rem) - 1 : 0;
    uint64_t *first = calloc(cw, 8);
    for (int j = 0; j <= q && (size_t)j < roww; j++) first[j] = row[j];
    first[q] &= low;
    int phase = (int)((start + ph) % 3);
    long *entry = malloc(sizeof(long) * (runs > 0 ? runs : 1));
    int *which = malloc(sizeof(int) * (runs > 0 ? runs : 1));
#ifdef _OPENMP
    omp_set_num_threads(threads);
#endif
#pragma omp parallel for schedule(dynamic, 1)
    for (int run_ = 0; run_ < runs; run_++) {
        uint64_t s = seed * 0x9E3779B97F4A7C15ULL + (uint64_t)(run_ + 1) * 0xD1B54A32D192ED03ULL;
        if (!s) s = 1;
        for (int k = 0; k < 20; k++) xorshift(&s);
        uint64_t *x = calloc(cw, 8), *y = calloc(cw, 8), bits = 0;
        memcpy(x, first, 8 * (size_t)cw);
        int left = 0;
        entry[run_] = -1;
        which[run_] = -1;
        for (long t = 0; t <= horizon; t++) {
            int p = (int)((t + phase) % 3);
            int k = lookup(p, x);
            if (k >= 0) {
                entry[run_] = t;
                which[run_] = k;
                break;
            }
            if (left == 0) {
                bits = xorshift(&s);
                left = 64;
            }
            x[q] |= (bits & 1) << rem;  /* cell width + 1 */
            bits >>= 1;
            left--;
            step_row(x, y, (size_t)q + 1, (uint64_t)(p == 2));
            y[q] &= low;
            uint64_t *sw = x;
            x = y;
            y = sw;
        }
        free(x);
        free(y);
#pragma omp critical
        {
            printf("R %d %ld %d\n", run_, entry[run_], which[run_]);
            fflush(stdout);
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: entry001 census|halves|coin ...\n"); return 1; }
    load_traps();
    if (!strcmp(argv[1], "census")) return census(argc, argv);
    if (!strcmp(argv[1], "halves")) return halves(argc, argv);
    if (!strcmp(argv[1], "coin")) return coin(argc, argv);
    fprintf(stderr, "unknown mode %s\n", argv[1]);
    return 1;
}
