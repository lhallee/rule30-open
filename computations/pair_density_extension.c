/* Periodic extensions of a pair of columns (u, v) to the right, of period P <= 64, for computations/pair_density.py.

   A word of period P is a P-bit integer, bit t the cell at time t, 1 black. Columns u, v, w of an orbit, left to
   right, satisfy v(t + 1) = u(t) xor (v(t) or w(t)). So the pair (u, v) has a column w to its right exactly when
   v(t) = 1 forces v(t + 1) = not u(t) (the pair is valid), and then w(t) = v(t + 1) xor u(t) where v(t) = 0 and w(t)
   is free where v(t) = 1. A periodic extension of d + 2 columns is a list of columns of period P whose first two are
   (u, v), whose inner columns obey Rule 30 with their two neighbors, and whose pairs of adjacent columns are all
   valid. Breadth first from (u, v), with the pairs of each depth deduplicated in a hash set: depth d holds the pairs
   (column d, column d + 1) of the periodic extensions of d + 2 columns. Prints the number of pairs at each depth until
   none is left, the number of columns of the longest extension, and with the option `path` one longest extension as
   rows of '#' (black) and '.' (white), one row per time.

   usage: pair_density_extension P u v [path]       (u, v as strings of 0 and 1 of length P, time 0 first)
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P;
static uint64_t M;

static inline uint64_t rot(uint64_t x) { return ((x >> 1) | ((x & 1) << (P - 1))) & M; }  /* bit t <- bit t + 1 */
static inline int valid(uint64_t u, uint64_t v) { return (v & (rot(v) ^ (M ^ u))) == 0; }

typedef struct { uint64_t *a, *b; uint32_t *par; uint8_t *used; size_t cap, n; } hset;

static void hs_init(hset *h, size_t cap) {
    h->cap = cap; h->n = 0;
    h->a = malloc(cap * 8); h->b = malloc(cap * 8); h->par = malloc(cap * 4); h->used = calloc(cap, 1);
}
static void hs_free(hset *h) { free(h->a); free(h->b); free(h->par); free(h->used); }
static inline uint64_t mix(uint64_t a, uint64_t b) {
    uint64_t x = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x632BE59BD9B4E019ULL + (a << 6) + (a >> 2));
    x ^= x >> 31; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 29;
    return x;
}
static void hs_add(hset *h, uint64_t a, uint64_t b, uint32_t par);
static void hs_grow(hset *h) {
    hset g;
    hs_init(&g, h->cap * 2);
    for (size_t i = 0; i < h->cap; i++) if (h->used[i]) hs_add(&g, h->a[i], h->b[i], h->par[i]);
    hs_free(h);
    *h = g;
}
static void hs_add(hset *h, uint64_t a, uint64_t b, uint32_t par) {
    if (2 * (h->n + 1) > h->cap) hs_grow(h);
    size_t i = mix(a, b) & (h->cap - 1);
    while (h->used[i]) {
        if (h->a[i] == a && h->b[i] == b) return;
        i = (i + 1) & (h->cap - 1);
    }
    h->used[i] = 1; h->a[i] = a; h->b[i] = b; h->par[i] = par; h->n++;
}

typedef struct { uint64_t *a, *b; uint32_t *par; size_t n; } level;

static hset *out_set;
static uint32_t out_par;
static uint64_t cur_v, forced_val, free_mask;

/* The columns w right of (u, cur_v), bit by bit, keeping (cur_v, w) valid as far as it is built. */
static void extend(int t, uint64_t w) {
    if (t == P) { if (valid(cur_v, w)) hs_add(out_set, cur_v, w, out_par); return; }
    int opts[2], no = 0;
    if ((free_mask >> t) & 1) { opts[no++] = 0; opts[no++] = 1; } else opts[no++] = (int)((forced_val >> t) & 1);
    for (int i = 0; i < no; i++) {
        int b = opts[i];
        if (t > 0 && ((w >> (t - 1)) & 1) && b != !((cur_v >> (t - 1)) & 1)) continue;
        extend(t + 1, w | ((uint64_t)b << t));
    }
}

static uint64_t word(const char *s) {
    uint64_t x = 0;
    for (int t = 0; s[t]; t++) if (s[t] == '1') x |= 1ULL << t;
    return x;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: pair_density_extension P u v [path]\n"); return 1; }
    P = atoi(argv[1]);
    M = (P == 64) ? ~0ULL : ((1ULL << P) - 1);
    int keep = argc > 4 && strcmp(argv[4], "path") == 0;
    uint64_t u = word(argv[2]), v = word(argv[3]);
    if (!valid(u, v)) { printf("P=%d: the pair is not valid\n", P); return 0; }
    size_t cap = 1024;
    level *L = malloc(sizeof(level) * cap);
    L[0].a = malloc(8); L[0].b = malloc(8); L[0].par = malloc(4);
    L[0].a[0] = u; L[0].b[0] = v; L[0].par[0] = 0; L[0].n = 1;
    int nl = 1;
    printf("depth 0 pairs 1\n");
    while (L[nl - 1].n > 0) {
        hset nxt;
        hs_init(&nxt, 1 << 10);
        out_set = &nxt;
        level *cur = &L[nl - 1];
        for (size_t i = 0; i < cur->n; i++) {
            uint64_t a = cur->a[i], b = cur->b[i];
            cur_v = b; free_mask = b; forced_val = (rot(b) ^ a) & (M ^ b); out_par = (uint32_t)i;
            extend(0, 0);
        }
        level lv;
        lv.n = nxt.n;
        lv.a = malloc(8 * (lv.n + 1)); lv.b = malloc(8 * (lv.n + 1)); lv.par = malloc(4 * (lv.n + 1));
        size_t k = 0;
        for (size_t i = 0; i < nxt.cap; i++)
            if (nxt.used[i]) { lv.a[k] = nxt.a[i]; lv.b[k] = nxt.b[i]; lv.par[k] = nxt.par[i]; k++; }
        hs_free(&nxt);
        if (!keep && nl > 1) { free(L[nl - 2].a); free(L[nl - 2].b); free(L[nl - 2].par); }
        if ((size_t)nl == cap) { cap *= 2; L = realloc(L, sizeof(level) * cap); }
        L[nl++] = lv;
        printf("depth %d pairs %zu\n", nl - 1, lv.n);
        fflush(stdout);
    }
    int d = nl - 2;  /* the last nonempty depth */
    printf("P=%d longest extension %d columns\n", P, d + 2);
    if (keep) {
        int ncol = d + 2;
        uint64_t *cols = malloc(8 * ncol);
        size_t idx = 0;
        cols[d + 1] = L[d].b[idx];
        cols[d] = L[d].a[idx];
        for (int lvl = d; lvl > 0; lvl--) { idx = L[lvl].par[idx]; cols[lvl - 1] = L[lvl - 1].a[idx]; }
        for (int t = 0; t < P; t++) {
            for (int j = 0; j < ncol; j++) putchar(((cols[j] >> t) & 1) ? '#' : '.');
            putchar('\n');
        }
    }
    return 0;
}
