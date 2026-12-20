/* The longest periodic extension of a pair of columns, level by level in the column direction, for
   computations/pair_extensions.py. computations/pair_density_extension.c finds the same lengths breadth first over
   pairs of whole columns, which grows quickly with the period; this search grows with the number of time slices that
   lie on closed walks.

   The pair (u, v) has period Q, time 0 first; a periodic extension of period L (a multiple of Q) of N + 1 columns
   c_0 = u, c_1 = v, c_2, ..., c_N is a list of columns of period L whose inner columns c_1 .. c_{N-1} obey Rule 30
   with their two neighbors and whose last column c_N has a right neighbor at every time: c_N(t) = 1 forces
   c_N(t + 1) = not c_{N-1}(t).

   Level N >= 1 is the graph whose states are the time slices (t mod Q, c_2(t), ..., c_N(t)) and whose edges are the
   steps t -> t + 1 that Rule 30 allows at the columns 1 .. N - 1 and, with a free right cell, at the column N. A
   periodic extension of period L of N + 1 columns is a closed walk of length L of this graph that starts at time 0,
   so the program keeps the states that lie on such walks (Per_N), marked by sweeping bit sets of sources forward and
   back over the L steps. A closed walk at level N + 1 projects onto one at level N, so Per_{N+1} consists of lifts
   of states of Per_N, and the program keeps only Per_N, level after level. When Per_N is empty the longest periodic
   extension of period L has N columns.

   Usage:
     pair_extensions U V L NMAX   U, V of 0s and 1s of one length Q; L a multiple of Q; levels up to NMAX
   Prints "level N states S" for every nonempty level, then "longest K" (K columns, or "longest at least NMAX + 1" if
   level NMAX is not empty), then "extension L K" and the K columns of one longest extension, L letters each, time 0
   first. Q is below 4096 and NMAX at most 245. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W 4                 /* words of a state: the phase in the top PHB bits, the columns c_2 .. c_N below */
#define PHB 12
#define MAXB (64 * W - PHB)
#define BW 4                /* words of sources per sweep */

typedef struct { uint64_t w[W]; } st_t;

static int Q, N, L;
static unsigned char pre[2][4096];

static inline int getph(const st_t *s) { return (int)(s->w[W - 1] >> (64 - PHB)); }
static inline int getbit(const st_t *s, int i) { return (int)((s->w[i >> 6] >> (i & 63)) & 1); }
static inline void setbit(st_t *s, int i, int v) {
    if (v) s->w[i >> 6] |= 1ULL << (i & 63);
    else s->w[i >> 6] &= ~(1ULL << (i & 63));
}
static inline int cmpst(const st_t *a, const st_t *b) {
    for (int k = W - 1; k >= 0; k--) {
        if (a->w[k] < b->w[k]) return -1;
        if (a->w[k] > b->w[k]) return 1;
    }
    return 0;
}
static int cmpq(const void *a, const void *b) { return cmpst((const st_t *)a, (const st_t *)b); }

/* The successors of the state s at level N, at most two (the free right cell of c_N); returns how many. Bit b of a
   state is the column c_{b + 2}. */
static int succ(const st_t *s, st_t *out) {
    int B = N - 1, ph = getph(s), nph = (ph + 1) % Q;
    int c1 = pre[1][ph], c0 = pre[0][ph];
    if (B >= 1) {
        if (pre[1][nph] != (c0 ^ (c1 | getbit(s, 0)))) return 0;  /* Rule 30 at the column 1 */
    } else if (c1 && pre[1][nph] != !c0)
        return 0;                                                  /* the column 1 is last */
    st_t n;
    memset(&n, 0, sizeof n);
    if (B == 0) {
        n.w[W - 1] = (uint64_t)nph << (64 - PHB);
        out[0] = n;
        return 1;
    }
    uint64_t carry = (uint64_t)c1;  /* the left neighbor of c_2 */
    for (int k = 0; k < W; k++) {
        uint64_t S = s->w[k];
        if (k == W - 1) S &= (1ULL << (64 - PHB)) - 1;
        uint64_t Sn = 0;
        if (k + 1 < W) {
            Sn = s->w[k + 1];
            if (k + 1 == W - 1) Sn &= (1ULL << (64 - PHB)) - 1;
        }
        uint64_t left = (S << 1) | carry;
        carry = S >> 63;
        uint64_t right = (S >> 1) | (Sn << 63);
        n.w[k] = left ^ (S | right);
    }
    for (int k = 0; k < W; k++) {  /* keep the columns c_2 .. c_{N-1}, whose right neighbors are known */
        int lo = 64 * k;
        if (B - 1 <= lo) n.w[k] = 0;
        else if (B - 1 < lo + 64) n.w[k] &= (1ULL << (B - 1 - lo)) - 1;
    }
    int last = getbit(s, B - 1), prev = B >= 2 ? getbit(s, B - 2) : c1;
    n.w[W - 1] |= (uint64_t)nph << (64 - PHB);
    if (last) {
        setbit(&n, B - 1, !prev);
        out[0] = n;
        return 1;
    }
    out[0] = n;
    setbit(&n, B - 1, 1);
    out[1] = n;
    return 2;
}

static st_t *V;           /* the states of the level, sorted (so by phase first) */
static int64_t nV;
static int32_t *S0, *S1;  /* their successors, as indices into V, or -1 */
static int64_t *lst;      /* lst[p]: the first state of phase p */
static uint8_t *keep;

static int64_t findv(const st_t *k) {
    int64_t lo = 0, hi = nV - 1;
    while (lo <= hi) {
        int64_t mid = (lo + hi) >> 1;
        int c = cmpst(&V[mid], k);
        if (!c) return mid;
        if (c < 0) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

static void build_succ(void) {
    S0 = realloc(S0, sizeof(int32_t) * (size_t)(nV + 1));
    S1 = realloc(S1, sizeof(int32_t) * (size_t)(nV + 1));
    for (int64_t i = 0; i < nV; i++) {
        st_t o[2];
        int k = succ(&V[i], o);
        S0[i] = S1[i] = -1;
        if (k > 0) S0[i] = (int32_t)findv(&o[0]);
        if (k > 1) S1[i] = (int32_t)findv(&o[1]);
    }
}

static void layers(void) {
    lst = realloc(lst, sizeof(int64_t) * (size_t)(Q + 1));
    int64_t i = 0;
    for (int p = 0; p <= Q; p++) {
        while (i < nV && getph(&V[i]) < p) i++;
        lst[p] = i;
    }
}

/* Keeps the states on closed walks of length L through a state of phase 0. With trace >= 0, instead records in walk
   one closed walk from the state trace. */
static void per_reduce(int64_t trace, int32_t *walk) {
    build_succ();
    layers();
    keep = realloc(keep, (size_t)nV + 1);
    memset(keep, 0, (size_t)nV + 1);
    int64_t n0 = lst[1] - lst[0], maxl = 0;
    for (int p = 0; p < Q; p++)
        if (lst[p + 1] - lst[p] > maxl) maxl = lst[p + 1] - lst[p];
    size_t layer = (size_t)maxl * BW;
    uint64_t *F = malloc(sizeof(uint64_t) * (size_t)(L + 1) * layer);  /* F[i][v]: the sources reaching v in i steps */
    uint64_t *Bc = malloc(sizeof(uint64_t) * layer), *Bn = malloc(sizeof(uint64_t) * layer);
    if (!F || !Bc || !Bn) {
        fprintf(stderr, "out of memory (%ld states in one phase)\n", (long)maxl);
        exit(1);
    }
    int64_t b0s = 0, b0e = n0;
    if (trace >= 0) {
        b0s = trace;
        b0e = trace + 1;
    }
    for (int64_t b0 = b0s; b0 < b0e; b0 += 64 * BW) {
        int64_t nb = b0e - b0 < 64 * BW ? b0e - b0 : 64 * BW;
        memset(F, 0, sizeof(uint64_t) * layer);
        for (int64_t s = 0; s < nb; s++) F[(b0 + s) * BW + (s >> 6)] |= 1ULL << (s & 63);
        for (int i = 0; i < L; i++) {
            int p = i % Q, np = (i + 1) % Q;
            uint64_t *cur = F + (size_t)i * layer, *nx = F + (size_t)(i + 1) * layer;
            memset(nx, 0, sizeof(uint64_t) * layer);
            for (int64_t v = lst[p]; v < lst[p + 1]; v++) {
                uint64_t *src = cur + (v - lst[p]) * BW;
                int any = 0;
                for (int q = 0; q < BW; q++) any |= src[q] != 0;
                if (!any) continue;
                int32_t e2[2] = {S0[v], S1[v]};
                for (int e = 0; e < 2; e++)
                    if (e2[e] >= 0) {
                        uint64_t *d = nx + (e2[e] - lst[np]) * BW;
                        for (int q = 0; q < BW; q++) d[q] |= src[q];
                    }
            }
        }
        /* Bc[v] at step i: the sources that v reaches in L - i steps */
        memset(Bc, 0, sizeof(uint64_t) * layer);
        for (int64_t s = 0; s < nb; s++) Bc[(b0 + s) * BW + (s >> 6)] |= 1ULL << (s & 63);
        for (int i = L; i >= 0; i--) {
            int p = i % Q;
            uint64_t *f = F + (size_t)i * layer;
            for (int64_t v = lst[p]; v < lst[p + 1]; v++) {
                uint64_t *a = f + (v - lst[p]) * BW, *b = Bc + (v - lst[p]) * BW;
                int hit = 0;
                for (int q = 0; q < BW; q++) hit |= (a[q] & b[q]) != 0;
                if (hit) keep[v] = 1;
            }
            if (i == 0) break;
            int pp = (i - 1) % Q;
            memset(Bn, 0, sizeof(uint64_t) * layer);
            for (int64_t v = lst[pp]; v < lst[pp + 1]; v++) {
                uint64_t *d = Bn + (v - lst[pp]) * BW;
                int32_t e2[2] = {S0[v], S1[v]};
                for (int e = 0; e < 2; e++)
                    if (e2[e] >= 0) {
                        uint64_t *src = Bc + (e2[e] - lst[p]) * BW;
                        for (int q = 0; q < BW; q++) d[q] |= src[q];
                    }
            }
            uint64_t *tmp = Bc;
            Bc = Bn;
            Bn = tmp;
        }
        if (trace >= 0) {
            /* the states from which the source is reached at step L, step by step, then a walk that stays in them */
            uint64_t **Bs = malloc(sizeof(uint64_t *) * (size_t)(L + 1));
            for (int i = 0; i <= L; i++) Bs[i] = calloc(layer, sizeof(uint64_t));
            Bs[L][(b0 - lst[0]) * BW] = 1;
            for (int i = L; i > 0; i--) {
                int p = i % Q, pp = (i - 1) % Q;
                for (int64_t v = lst[pp]; v < lst[pp + 1]; v++) {
                    int32_t e2[2] = {S0[v], S1[v]};
                    for (int e = 0; e < 2; e++)
                        if (e2[e] >= 0 && Bs[i][(e2[e] - lst[p]) * BW]) Bs[i - 1][(v - lst[pp]) * BW] = 1;
                }
            }
            int64_t v = b0;
            walk[0] = (int32_t)v;
            for (int i = 0; i < L; i++) {
                int np = (i + 1) % Q;
                int32_t e2[2] = {S0[v], S1[v]};
                int64_t nxv = -1;
                for (int e = 0; e < 2; e++)
                    if (e2[e] >= 0 && Bs[i + 1][(e2[e] - lst[np]) * BW]) {
                        nxv = e2[e];
                        break;
                    }
                if (nxv < 0) {
                    fprintf(stderr, "no walk back to the source\n");
                    exit(3);
                }
                v = nxv;
                walk[i + 1] = (int32_t)v;
            }
            for (int i = 0; i <= L; i++) free(Bs[i]);
            free(Bs);
        }
    }
    free(F);
    free(Bc);
    free(Bn);
    if (trace >= 0) return;
    int64_t w = 0;
    for (int64_t i = 0; i < nV; i++)
        if (keep[i]) V[w++] = V[i];
    nV = w;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: pair_extensions U V L NMAX\n");
        return 1;
    }
    Q = (int)strlen(argv[1]);
    L = atoi(argv[3]);
    int nmax = atoi(argv[4]);
    if (Q < 1 || Q >= (1 << PHB) || (int)strlen(argv[2]) != Q || L < 1 || L % Q || nmax < 1 || nmax - 1 > MAXB) {
        fprintf(stderr, "U and V have one length Q below %d, L is a multiple of Q and NMAX is 1 .. %d\n", 1 << PHB,
                MAXB + 1);
        return 1;
    }
    for (int t = 0; t < Q; t++) {
        if ((argv[1][t] != '0' && argv[1][t] != '1') || (argv[2][t] != '0' && argv[2][t] != '1')) {
            fprintf(stderr, "U and V are words of 0s and 1s\n");
            return 1;
        }
        pre[0][t] = (unsigned char)(argv[1][t] - '0');
        pre[1][t] = (unsigned char)(argv[2][t] - '0');
    }
    N = 1;
    nV = Q;
    V = calloc((size_t)Q, sizeof(st_t));
    for (int t = 0; t < Q; t++) V[t].w[W - 1] = (uint64_t)t << (64 - PHB);
    per_reduce(-1, 0);
    st_t *lastV = 0;
    int64_t lastn = 0;
    int lastN = -1;
    while (nV > 0) {
        printf("level %d states %ld\n", N, (long)nV);
        fflush(stdout);
        free(lastV);
        lastV = malloc(sizeof(st_t) * (size_t)nV);
        memcpy(lastV, V, sizeof(st_t) * (size_t)nV);
        lastn = nV;
        lastN = N;
        if (N >= nmax) break;
        st_t *lifted = malloc(sizeof(st_t) * 2 * (size_t)nV);
        int B = N - 1;
        for (int64_t i = 0; i < nV; i++)
            for (int b = 0; b < 2; b++) {
                lifted[2 * i + b] = V[i];
                setbit(&lifted[2 * i + b], B, b);
            }
        free(V);
        V = lifted;
        nV *= 2;
        N++;
        qsort(V, (size_t)nV, sizeof(st_t), cmpq);
        per_reduce(-1, 0);
    }
    if (nV == 0) printf("longest %d\n", N);
    else printf("longest at least %d\n", N + 1);
    if (lastn > 0) {
        free(V);
        V = lastV;
        nV = lastn;
        N = lastN;
        int32_t *walk = malloc(sizeof(int32_t) * (size_t)(L + 1));
        per_reduce(0, walk);  /* the first state of phase 0 */
        printf("extension %d %d\n", L, N + 1);
        for (int j = 0; j <= N; j++) {
            for (int i = 0; i < L; i++) {
                const st_t *s = &V[walk[i]];
                int ph = getph(s);
                putchar('0' + (j <= 1 ? pre[j][ph] : getbit(s, j - 2)));
            }
            putchar('\n');
        }
    }
    return 0;
}
