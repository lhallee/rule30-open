/* The critical graph of the strip graph G(J, k) of computations/pair_density.py, found directly at one level and then
   lifted level by level.

   A state of G(J, k) is the cells a .. a+J+k-1 at one time, cell a the most significant of W = J + k bits. A state has
   an edge to the next state for each value of the free cells a - 1 (fl) and a + W (fr); the edge is kept as
   (state, next state, fr), and its weight is B * (white cells among a .. a+J-1 of the state) - A.

   1. Bellman-Ford from the all-zero potential converges exactly when every cycle has weight at least 0, that is, when
      the least mean of the white cells of the strip per step over the cycles of G(J, k) is at least A/B. It stops with
      "below" after W + 2^W rounds otherwise.
   2. The tight edges (potential of the next state = potential of the state + weight) and the strongly connected
      components of the graph they form (Tarjan): the critical graph is the tight edges inside a component with more
      than one state or that are loops. Its edges are exactly the edges on cycles of weight 0, so it is nonempty
      exactly when the least cycle mean equals A/B.
   3. Lifting: a cycle of weight 0 of G(J, k + 1) projects (drop cell a + J + k) to a closed walk of weight 0 of G(J, k),
      whose edges are critical; and a cycle made of lifts of critical edges has weight 0, since critical edges are
      tight. So the critical graph of level k + 1 is the critical part of the graph of lifts of the critical edges of
      level k: the lift of (s, s2, fr) is, for f = 0, 1, (2 s + fr, 2 s2 + (last(s) xor (fr or f)), f) with last(s)
      the cell a + J + k - 1 of s.
   Prints for the first level and every lifted level up to k1: the critical states and edges, and the number of
   distinct projections of the critical states onto the cells a .. a+m-1 for each m given.

   usage: pair_density J k0 k1 A B [m ...]       (J + k0 <= 26, J + k1 <= 63)
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint64_t s, d; uint8_t fr; } edge;

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

static int cmp_edge(const void *a, const void *b) {
    const edge *x = a, *y = b;
    if (x->s != y->s) return x->s < y->s ? -1 : 1;
    if (x->d != y->d) return x->d < y->d ? -1 : 1;
    return (int)x->fr - (int)y->fr;
}

static long find(const uint64_t *v, long n, uint64_t key) {
    long lo = 0, hi = n - 1;
    while (lo <= hi) {
        long mid = (lo + hi) / 2;
        if (v[mid] == key) return mid;
        if (v[mid] < key) lo = mid + 1; else hi = mid - 1;
    }
    return -1;
}

/* Keep the edges inside strongly connected components with a cycle; returns the new count. */
static long reduce(edge *E, long m) {
    if (m == 0) return 0;
    qsort(E, m, sizeof(edge), cmp_edge);
    long w = 0;
    for (long i = 0; i < m; i++) if (w == 0 || cmp_edge(&E[w - 1], &E[i]) != 0) E[w++] = E[i];
    m = w;
    uint64_t *V = malloc(sizeof(uint64_t) * 2 * m);
    for (long i = 0; i < m; i++) { V[2 * i] = E[i].s; V[2 * i + 1] = E[i].d; }
    qsort(V, 2 * m, sizeof(uint64_t), cmp_u64);
    long n = 0;
    for (long i = 0; i < 2 * m; i++) if (n == 0 || V[n - 1] != V[i]) V[n++] = V[i];
    long *start = calloc(n + 1, sizeof(long));
    long *to = malloc(sizeof(long) * m), *src = malloc(sizeof(long) * m);
    for (long i = 0; i < m; i++) { src[i] = find(V, n, E[i].s); start[src[i] + 1]++; }
    for (long i = 0; i < n; i++) start[i + 1] += start[i];
    for (long i = 0; i < m; i++) to[i] = find(V, n, E[i].d);  /* edges are sorted by s: CSR order is edge order */
    long *idx = malloc(sizeof(long) * n), *low = malloc(sizeof(long) * n), *comp = malloc(sizeof(long) * n);
    char *onst = calloc(n, 1);
    long *stk = malloc(sizeof(long) * n), sp = 0;
    long *cs = malloc(sizeof(long) * n), *ce = malloc(sizeof(long) * n), csp = 0;
    for (long i = 0; i < n; i++) idx[i] = -1;
    long counter = 0, ncomp = 0;
    for (long r = 0; r < n; r++) {  /* Tarjan, iterative */
        if (idx[r] >= 0) continue;
        cs[csp] = r; ce[csp] = start[r]; csp++;
        idx[r] = low[r] = counter++; stk[sp++] = r; onst[r] = 1;
        while (csp > 0) {
            long v = cs[csp - 1];
            if (ce[csp - 1] < start[v + 1]) {
                long u = to[ce[csp - 1]++];
                if (idx[u] < 0) {
                    idx[u] = low[u] = counter++; stk[sp++] = u; onst[u] = 1;
                    cs[csp] = u; ce[csp] = start[u]; csp++;
                } else if (onst[u] && idx[u] < low[v]) low[v] = idx[u];
            } else {
                if (low[v] == idx[v]) {
                    long x;
                    do { x = stk[--sp]; onst[x] = 0; comp[x] = ncomp; } while (x != v);
                    ncomp++;
                }
                csp--;
                if (csp > 0) { long u = cs[csp - 1]; if (low[v] < low[u]) low[u] = low[v]; }
            }
        }
    }
    long *csize = calloc(ncomp, sizeof(long));
    for (long i = 0; i < n; i++) csize[comp[i]]++;
    w = 0;
    for (long i = 0; i < m; i++) {
        long a = src[i], b = to[i];
        if (comp[a] == comp[b] && (csize[comp[a]] > 1 || a == b)) E[w++] = E[i];
    }
    free(V); free(start); free(to); free(src); free(idx); free(low); free(comp); free(onst); free(stk); free(cs);
    free(ce); free(csize);
    return w;
}

static void report(int k, int W, const edge *E, long m, const int *ms, int nm) {
    uint64_t *S = malloc(sizeof(uint64_t) * (m + 1));
    long n = 0;
    for (long i = 0; i < m; i++) if (i == 0 || E[i].s != E[i - 1].s) S[n++] = E[i].s;  /* E is sorted by s */
    printf("level %d states %ld edges %ld proj", k, n, m);
    uint64_t *P = malloc(sizeof(uint64_t) * (n + 1));
    for (int q = 0; q < nm; q++) {
        int mm = ms[q] < W ? ms[q] : W;
        for (long i = 0; i < n; i++) P[i] = S[i] >> (W - mm);
        qsort(P, n, sizeof(uint64_t), cmp_u64);
        long c = 0;
        for (long i = 0; i < n; i++) if (i == 0 || P[i] != P[i - 1]) c++;
        printf(" %d:%ld", ms[q], c);
    }
    printf("\n");
    fflush(stdout);
    free(S); free(P);
}

static inline uint64_t next_state(uint64_t s, int W, uint64_t fl, uint64_t fr) {
    uint64_t mask = (1ULL << W) - 1;
    uint64_t left = (s >> 1) | (fl << (W - 1));  /* bit i: the cell to the left of the cell at bit i */
    uint64_t right = ((s << 1) | fr) & mask;     /* bit i: the cell to the right */
    return (left ^ (s | right)) & mask;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: pair_density J k0 k1 A B [m ...]\n"); return 1; }
    int J = atoi(argv[1]), k = atoi(argv[2]), k1 = atoi(argv[3]);
    long A = atol(argv[4]), B = atol(argv[5]);
    int nm = argc - 6, ms[64];
    for (int q = 0; q < nm && q < 64; q++) ms[q] = atoi(argv[6 + q]);
    int W = J + k;
    if (W > 26 || J + k1 > 63) { fprintf(stderr, "too wide\n"); return 1; }
    uint64_t N = 1ULL << W;
    long *pot = calloc(N, sizeof(long));
    long *wt = malloc(N * sizeof(long));
    for (uint64_t s = 0; s < N; s++) wt[s] = B * (J - __builtin_popcountll(s >> k)) - A;
    long rounds = 0;
    for (int changed = 1; changed;) {
        changed = 0;
        if (++rounds > (long)N + W) { printf("J=%d k=%d A/B=%ld/%ld: below\n", J, k, A, B); return 0; }
        for (uint64_t s = 0; s < N; s++) {
            long base = pot[s] + wt[s];
            for (uint64_t fl = 0; fl < 2; fl++) for (uint64_t fr = 0; fr < 2; fr++) {
                uint64_t u = next_state(s, W, fl, fr);
                if (base < pot[u]) { pot[u] = base; changed = 1; }
            }
        }
    }
    long lo = 0;
    for (uint64_t s = 0; s < N; s++) if (pot[s] < lo) lo = pot[s];
    printf("J=%d k=%d A/B=%ld/%ld: no cycle below, potential range %ld\n", J, k, A, B, -lo);
    long cap = 1024, m = 0;
    edge *E = malloc(sizeof(edge) * cap);
    for (uint64_t s = 0; s < N; s++)
        for (uint64_t fl = 0; fl < 2; fl++) for (uint64_t fr = 0; fr < 2; fr++) {
            uint64_t u = next_state(s, W, fl, fr);
            if (pot[u] != pot[s] + wt[s]) continue;
            if (m == cap) { cap *= 2; E = realloc(E, sizeof(edge) * cap); }
            E[m].s = s; E[m].d = u; E[m].fr = (uint8_t)fr; m++;
        }
    free(pot); free(wt);
    m = reduce(E, m);
    report(k, W, E, m, ms, nm);
    while (k < k1 && m > 0) {
        edge *F = malloc(sizeof(edge) * 2 * m);
        for (long i = 0; i < m; i++) {
            uint64_t last = E[i].s & 1, b = E[i].fr;
            for (uint64_t f = 0; f < 2; f++) {
                F[2 * i + f].s = (E[i].s << 1) | b;
                F[2 * i + f].d = (E[i].d << 1) | (last ^ (b | f));
                F[2 * i + f].fr = (uint8_t)f;
            }
        }
        free(E);
        E = F;
        m = reduce(E, 2 * m);
        k++; W++;
        report(k, W, E, m, ms, nm);
    }
    free(E);
    return 0;
}
