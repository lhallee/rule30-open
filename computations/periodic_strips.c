/* The least white density of J adjacent columns over three families of backgrounds of Rule 30 (orbits whose columns
   all repeat in time, which are periodic in space too), for computations/periodic_strips.py.

   Each family is the set of cycles of a map on a finite set; every cycle is found once (a bitmap of the visited
   states, and Brent's cycle detection on the path from each unvisited state).

   columns P  The backgrounds of period P (P <= 17): every column repeats with a period dividing P. By left
              permutivity the column j - 1 is w(t) = u(t + 1) xor (u(t) or v(t)) for the columns u = j, v = j + 1, so
              the map F(u, v) = (w, u) on pairs of P-periodic words (2^(2P) states) carries one adjacent pair of a
              background to the pair one column to its left. A background is a bi-infinite sequence of pairs with
              F(next) = previous, so every pair of it lies on a cycle of F; conversely a cycle of F of length L is a
              background of spatial period L. For each J = 1 .. 6 the program prints the least white cells of J
              adjacent columns over one period (J P cells) and the spatial period of a background that attains it.
   ring n     The backgrounds of spatial period dividing n (n <= 32): the cycles of Rule 30 on a ring of n cells. A
              cycle of length L gives each column a word of period dividing L; the program prints the least white
              cells of 2 and of 4 adjacent columns over L times, as whites/cells.
   slope p s  The rows x with Phi^p(x)_i = x_(i+s) for all i (s != 0, -p), whose columns repeat after p L / gcd(s, L)
              times on a row of period L. Every such row is a bi-infinite orbit of a map on words of W cells, so it
              is a cycle of that map and the row is periodic:
                1 - p <= s <= p: words of 2p cells, moving left; the new cell j - 1 is the unique value with
                                 Phi^p(x)_(j-1+p) = x_(j-1+p+s) (Phi^p is permutive in its leftmost cell).
                s > p:           words of the cells i - p .. i + s - 1, moving right; the new cell is
                                 x_(i+s) = Phi^p(x)_i.
                s < -p:          words of the cells j .. j - s + p - 1, moving left; the new cell is
                                 x_(j-1) = Phi^p(x)_(j-s-1).
              For each cycle the row is rebuilt on a ring of its period L, Phi^p(row) = shift_s(row) is checked by
              running Rule 30 on the ring, and the white cells of each column are counted over its time period.
              Prints the least white cells of 2 and of 4 adjacent columns, as whites/cells.

   usage: periodic_strips columns P | ring n | slope p s
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef uint64_t (*map_fn)(uint64_t);

static uint8_t *seen;
static inline int marked(uint64_t x) { return (seen[x >> 3] >> (x & 7)) & 1; }
static inline void mark(uint64_t x) { seen[x >> 3] |= (uint8_t)(1u << (x & 7)); }

/* Calls on_cycle(c, L) once for every cycle of f on [0, N), with c a state of the cycle and L its length. */
static long for_each_cycle(uint64_t N, map_fn f, void (*on_cycle)(uint64_t, uint64_t)) {
    seen = calloc(N / 8 + 1, 1);
    if (!seen) { fprintf(stderr, "out of memory\n"); exit(1); }
    long cycles = 0;
    for (uint64_t s0 = 0; s0 < N; s0++) {
        if (marked(s0)) continue;
        uint64_t power = 1, lam = 1, tort = s0, hare = f(s0);
        int hit = marked(hare);
        while (!hit && tort != hare) {
            if (power == lam) { tort = hare; power <<= 1; lam = 0; }
            hare = f(hare);
            lam++;
            hit = marked(hare);
        }
        if (!hit) {  /* a new cycle, through hare, of length lam */
            cycles++;
            on_cycle(hare, lam);
            uint64_t x = hare;
            do { mark(x); x = f(x); } while (x != hare);
        }
        for (uint64_t x = s0; !marked(x); x = f(x)) mark(x);
    }
    free(seen);
    return cycles;
}

/* Is a/b < c/d for positive b, d? */
static int less(long a, long b, long c, long d) { return (__int128)a * d < (__int128)c * b; }

/* ---- columns P ---- */
static int P;
static uint64_t M;
#define JMAX 6
static long colbest[JMAX + 1], colperiod[JMAX + 1];
static int *wc;
static uint64_t wcap;

static uint64_t colmap(uint64_t s) {
    uint64_t u = s >> P, v = s & M;
    uint64_t u1 = ((u >> 1) | ((u & 1) << (P - 1))) & M;  /* bit t = u(t + 1) */
    return ((u1 ^ (u | v)) << P) | u;
}

static void on_columns(uint64_t c, uint64_t L) {
    if (L > wcap) { wcap = 2 * L; wc = realloc(wc, sizeof(int) * wcap); }
    uint64_t x = c;
    for (uint64_t i = 0; i < L; i++) { wc[i] = P - __builtin_popcountll(x >> P); x = colmap(x); }  /* columns j, j-1, .. */
    for (uint64_t i = 0; i < L; i++) {
        long acc = 0;
        for (int J = 1; J <= JMAX; J++) {
            acc += wc[(i + J - 1) % L];
            if (acc < colbest[J]) { colbest[J] = acc; colperiod[J] = (long)L; }
        }
    }
}

/* ---- ring n ---- */
static int n;
static uint64_t RMASK;
static long rb2 = -1, rc2 = 1, rb4 = -1, rc4 = 1, rlongest = 0;
static long *rwc;

static uint64_t ring(uint64_t x) {
    uint64_t left = ((x << 1) | (x >> (n - 1))) & RMASK;   /* bit i = cell i - 1 */
    uint64_t right = ((x >> 1) | (x << (n - 1))) & RMASK;  /* bit i = cell i + 1 */
    return (left ^ (x | right)) & RMASK;
}

static void on_ring(uint64_t c, uint64_t L) {
    memset(rwc, 0, sizeof(long) * n);
    uint64_t x = c;
    for (uint64_t t = 0; t < L; t++) { for (int i = 0; i < n; i++) rwc[i] += !((x >> i) & 1); x = ring(x); }
    if ((long)L > rlongest) rlongest = (long)L;
    for (int i = 0; i < n; i++) {
        long w2 = rwc[i] + rwc[(i + 1) % n], w4 = w2 + rwc[(i + 2) % n] + rwc[(i + 3) % n];
        if (rb2 < 0 || less(w2, 2 * (long)L, rb2, rc2)) { rb2 = w2; rc2 = 2 * (long)L; }
        if (rb4 < 0 || less(w4, 4 * (long)L, rb4, rc4)) { rb4 = w4; rc4 = 4 * (long)L; }
    }
}

/* ---- slope p s ---- */
static int sp, ss, smode, SW;
static uint32_t *nx;
static long sb2 = -1, sc2 = 1, sb4 = -1, sc4 = 1, slongest = 0;
static uint8_t *row, *cur, *nxt, *orig;
static long *swc;
static uint64_t scap;

/* Phi^p on the 2p + 1 cells c[0 .. 2p]: the middle cell after p steps. */
static int fp_center(const int *c) {
    int buf[80], len = 2 * sp + 1;
    for (int i = 0; i < len; i++) buf[i] = c[i];
    for (int st = 0; st < sp; st++) { for (int i = 0; i + 2 < len; i++) buf[i] = buf[i] ^ (buf[i + 1] | buf[i + 2]); len -= 2; }
    return buf[0];
}

static uint64_t slope_map(uint64_t w) { return nx[w]; }

static long gcdl(long a, long b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { long t = a % b; a = b; b = t; } return a; }

static void on_slope(uint64_t c, uint64_t L64) {
    long L = (long)L64;
    if (L64 > scap) {
        scap = L64;
        row = realloc(row, L); cur = realloc(cur, L); nxt = realloc(nxt, L); orig = realloc(orig, L);
        swc = realloc(swc, sizeof(long) * L);
    }
    uint64_t w = c;
    for (long q = 0; q < L; q++) {
        if (smode == 1) row[q] = w & 1;              /* words move right: the low bit is the cell q */
        else row[((-q) % L + L) % L] = w & 1;        /* words move left: the low bit is the cell -q */
        w = nx[w];
    }
    memcpy(orig, row, L);
    memcpy(cur, row, L);
    long g = gcdl(ss, L);
    memset(swc, 0, sizeof(long) * g);
    for (int r = 0; r < sp; r++) {
        for (long i = 0; i < L; i++) swc[i % g] += !cur[i];
        for (long i = 0; i < L; i++) nxt[i] = cur[(i - 1 + L) % L] ^ (cur[i] | cur[(i + 1) % L]);
        memcpy(cur, nxt, L);
    }
    for (long i = 0; i < L; i++)
        if (cur[i] != orig[((i + ss) % L + L) % L]) { fprintf(stderr, "check failed p=%d s=%d L=%ld\n", sp, ss, L); exit(2); }
    if (L > slongest) slongest = L;
    long cells = (long)sp * (L / g);  /* the time period of a column */
    for (long j = 0; j < g; j++) {
        long w2 = swc[j] + swc[(j + 1) % g], w4 = w2 + swc[(j + 2) % g] + swc[(j + 3) % g];
        if (sb2 < 0 || less(w2, 2 * cells, sb2, sc2)) { sb2 = w2; sc2 = 2 * cells; }
        if (sb4 < 0 || less(w4, 4 * cells, sb4, sc4)) { sb4 = w4; sc4 = 4 * cells; }
    }
}

int main(int argc, char **argv) {
    if (argc >= 3 && !strcmp(argv[1], "columns")) {
        P = atoi(argv[2]);
        if (P < 1 || P > 17) { fprintf(stderr, "need 1 <= P <= 17\n"); return 1; }
        M = (1ULL << P) - 1;
        for (int J = 1; J <= JMAX; J++) colbest[J] = 1L << 40;
        long cycles = for_each_cycle(1ULL << (2 * P), colmap, on_columns);
        printf("columns P=%d cycles %ld:", P, cycles);
        for (int J = 1; J <= JMAX; J++) printf(" J%d %ld/%d L%ld", J, colbest[J], J * P, colperiod[J]);
        printf("\n");
    } else if (argc >= 3 && !strcmp(argv[1], "ring")) {
        n = atoi(argv[2]);
        if (n < 1 || n > 32) { fprintf(stderr, "need 1 <= n <= 32\n"); return 1; }
        RMASK = (1ULL << n) - 1;
        rwc = calloc(n, sizeof(long));
        long cycles = for_each_cycle(1ULL << n, ring, on_ring);
        printf("ring n=%d cycles %ld longest %ld: pair %ld/%ld four %ld/%ld\n", n, cycles, rlongest, rb2, rc2, rb4, rc4);
    } else if (argc >= 4 && !strcmp(argv[1], "slope")) {
        sp = atoi(argv[2]);
        ss = atoi(argv[3]);
        if (sp < 1 || ss == 0 || ss == -sp) { fprintf(stderr, "need p >= 1, s != 0, -p\n"); return 1; }
        if (ss >= 1 - sp && ss <= sp) { smode = 0; SW = 2 * sp; }
        else if (ss > sp) { smode = 1; SW = ss + sp; }
        else { smode = 2; SW = -ss + sp; }
        if (SW > 28 || 2 * sp + 1 > 80) { fprintf(stderr, "word too large\n"); return 1; }
        uint32_t N = 1u << SW, MSK = N - 1;
        nx = malloc(sizeof(uint32_t) * N);
        int c[80];
        for (uint32_t w = 0; w < N; w++) {
            if (smode == 0) {  /* c[0] = cell j - 1, c[k + 1] = cell j + k */
                int found = -1;
                for (int b = 0; b < 2; b++) {
                    c[0] = b;
                    for (int k = 0; k < SW; k++) c[k + 1] = (w >> k) & 1;
                    if (fp_center(c) == c[sp + ss]) found = b;
                }
                nx[w] = ((w << 1) | (uint32_t)found) & MSK;
            } else if (smode == 1) {  /* bit k = cell i - p + k */
                for (int k = 0; k < SW; k++) c[k] = (w >> k) & 1;
                nx[w] = (w >> 1) | ((uint32_t)fp_center(c) << (SW - 1));
            } else {  /* bit k = cell j + k; Phi^p at the cell j - s - 1 reads the cells j - s - 1 - p .. j - s - 1 + p */
                for (int k = 0; k < SW; k++) c[k] = (w >> k) & 1;
                nx[w] = ((w << 1) | (uint32_t)fp_center(c + (-ss - 1 - sp))) & MSK;
            }
        }
        long cycles = for_each_cycle(N, slope_map, on_slope);
        printf("slope p=%d s=%d cycles %ld longest %ld: pair %ld/%ld four %ld/%ld\n", sp, ss, cycles, slongest, sb2, sc2,
               sb4, sc4);
    } else {
        fprintf(stderr, "usage: periodic_strips columns P | ring n | slope p s\n");
        return 1;
    }
    return 0;
}
