/* late_seed_scan.c -- late-seed separation of the a leftmost cells of the cone of c_t, for all 2^a settings at once.

   Conventions of computations/late_seed_cut.py and Rule30Open/Complexity/LateSeedCut.lean: the cone is the number
   N = 2^a r + P, P < 2^a the a leftmost cells (bit k the cell -t + k), r the completion from the cut on. One step is
   bit k <- bit k xor (bit k+1 or bit k+2), the frame moving one cell right, and c_t is bit 0 after t steps. The late
   seed (R, d) at t is r = 2^mu, mu = 2 (T1 - R) - d, T1 = t - ceil(a/2), allowed when R + d <= T1. Its letters, the
   two cells right of the cut, at time u are the bits 2u - mu and 2u - mu + 1 of Z_u, the single black cell read from
   its left edge: Z_0 = 1, Z_{s+1}[j] = Z_s[j-2] xor (Z_s[j-1] or Z_s[j]) (`edgeFrame`). Letters after T1 never
   reach the center (`lateCen_eq`).

   The settings are bit-sliced: plane k is a vector of 2^a bits, bit v of plane k is bit k of the setting v. Every
   probe is white before T1 - Rmax - 1 and the white run is a bijection of the settings (`nevo_inj`), so the program
   separates the values of the left cells at k0 = max(0, T1 - Rmax - 1), as `lateCheck` does. Classes are refined
   exactly, one probe at a time. One thread.

   usage: late_seed_scan [-m MODE] [-d D0] [-q Q] [-s SEED] COMMAND ARGS
     scan A0 A1 TLO THI RCAP   least R at each t = TLO .. THI (TLO = 0 means a + 1) for a = A0 .. A1, -1 when no
                               R <= RCAP separates: one line "a=A: t:R t:R ..." per a
     phase A0 A1 TB RCAP       least R at the eight times t = TB .. TB + 7 and their maximum (-1 if one fails)
     classes A T RCAP          the classes after the white probe and after each level R, up to the least R
     info A0 A1 T RCAP         per probe in the order (0,0), (0,1), (1,0), ...: the number of settings whose answer
                               differs from the white answer, and the classes and colliding pairs after it
     first A0 A1 TLO THI       at each t with T1 >= 1: the number of settings whose answer the seed (0,0) changes,
                               and 1 if the seeds (0,0) and (0,1) give every setting the same answer, else 0
   Edge modes (-m): 0 the true left edge; 1 fresh pseudorandom cells for every probe (seed -s), the edge cell black;
   2 the true edge to depth D0 - 1, depth-periodic beyond with period Q; 3 the true edge to depth D0 - 1, white beyond.
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXD 1024
#define MAXS 4096

static uint8_t Z[MAXS][MAXD]; /* Z[s][j]: bit j of the left-edge frame at time s */
static int zs_max = -1, zd_max = 0;
static int edge_mode = 0, edge_D0 = 0, edge_Q = 1, cur_probe = 0;
static uint64_t edge_seed = 12345;

static void build_edge(int smax, int dmax) {
    if (smax >= MAXS || dmax > MAXD) { fprintf(stderr, "edge too large\n"); exit(1); }
    memset(Z, 0, sizeof(Z));
    Z[0][0] = 1;
    for (int s = 0; s < smax; s++)
        for (int j = 0; j < dmax; j++) {
            uint8_t a2 = j >= 2 ? Z[s][j - 2] : 0, a1 = j >= 1 ? Z[s][j - 1] : 0;
            Z[s + 1][j] = a2 ^ (a1 | Z[s][j]);
        }
    zs_max = smax; zd_max = dmax;
}

static inline uint64_t mix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31);
}

static inline int zbit_true(int s, int j) {
    if (s > zs_max || j >= zd_max) { fprintf(stderr, "edge read out of range s=%d j=%d\n", s, j); exit(1); }
    return Z[s][j];
}

/* the cell at depth j of the left edge at time s, as the edge mode replaces it */
static inline int zbit(int s, int j) {
    if (j < 0) return 0;
    if (edge_mode == 1) {
        if (j == 0) return 1;
        return (int)(mix64(edge_seed ^ ((uint64_t)cur_probe << 40) ^ ((uint64_t)s << 20) ^ (uint64_t)j) & 1);
    }
    if (edge_mode == 2 && j >= edge_D0) j = edge_D0 + (j - edge_D0) % edge_Q;
    if (edge_mode == 3 && j >= edge_D0) return 0;
    return zbit_true(s, j);
}

typedef uint64_t W;

/* the a cells of every setting: a planes of nw words */
typedef struct { int a; size_t nw; W *p; } State;

static State st_new(int a) {
    State S; S.a = a; S.nw = ((size_t)1 << a) / 64; if (S.nw == 0) S.nw = 1;
    S.p = (W *)malloc(sizeof(W) * S.nw * (size_t)a);
    if (!S.p) { fprintf(stderr, "out of memory\n"); exit(1); }
    return S;
}
static void st_free(State *S) { free(S->p); S->p = NULL; }
static void st_copy(State *D, const State *S) { memcpy(D->p, S->p, sizeof(W) * S->nw * (size_t)S->a); }

static void st_identity(State *S) {
    int a = S->a; size_t nw = S->nw;
    for (int k = 0; k < a; k++) {
        W *pl = S->p + (size_t)k * nw;
        for (size_t w = 0; w < nw; w++) {
            W x = 0;
            for (int b = 0; b < 64; b++) {
                uint64_t v = (uint64_t)w * 64 + b;
                if (v < ((uint64_t)1 << a) && ((v >> k) & 1)) x |= (W)1 << b;
            }
            pl[w] = x;
        }
    }
}

/* one step in place; the letter is e0 (bit a) and e1 (bit a + 1) */
static void st_step(State *S, int e0, int e1) {
    int a = S->a; size_t nw = S->nw;
    W E0 = e0 ? ~(W)0 : 0, E1 = e1 ? ~(W)0 : 0;
    for (int k = 0; k < a; k++) {
        W *pk = S->p + (size_t)k * nw;
        const W *p1 = k + 1 < a ? S->p + (size_t)(k + 1) * nw : NULL;
        const W *p2 = k + 2 < a ? S->p + (size_t)(k + 2) * nw : NULL;
        if (p1 && p2) {
            for (size_t w = 0; w < nw; w++) pk[w] ^= (p1[w] | p2[w]);
        } else if (p1) { /* k = a - 2: bit k + 2 is e0 */
            if (E0) { for (size_t w = 0; w < nw; w++) pk[w] ^= ~(W)0; }
            else { for (size_t w = 0; w < nw; w++) pk[w] ^= p1[w]; }
        } else { /* k = a - 1: bits a and a + 1 are e0 and e1 */
            if (E0 | E1) { for (size_t w = 0; w < nw; w++) pk[w] ^= ~(W)0; }
        }
    }
}

/* the partition of the settings into classes, refined one column at a time */
typedef struct { size_t n; uint32_t *cls; uint32_t K; int32_t *map; } Classes;

static Classes cl_new(int a) {
    Classes C; C.n = (size_t)1 << a; C.cls = (uint32_t *)calloc(C.n, 4); C.K = 1;
    C.map = (int32_t *)malloc(sizeof(int32_t) * 2 * C.n);
    if (!C.cls || !C.map) { fprintf(stderr, "out of memory\n"); exit(1); }
    return C;
}
static void cl_free(Classes *C) { free(C->cls); free(C->map); }

static void cl_refine(Classes *C, const W *col) {
    uint32_t K2 = 2 * C->K;
    for (uint32_t i = 0; i < K2; i++) C->map[i] = -1;
    uint32_t nk = 0;
    for (size_t v = 0; v < C->n; v++) {
        uint32_t b = (col[v >> 6] >> (v & 63)) & 1;
        uint32_t key = 2 * C->cls[v] + b;
        if (C->map[key] < 0) C->map[key] = (int32_t)nk++;
        C->cls[v] = (uint32_t)C->map[key];
    }
    C->K = nk;
}

/* the colliding pairs: the sum over the classes of size (size - 1) / 2 */
static double cl_pairs(const Classes *C) {
    uint32_t *cnt = (uint32_t *)calloc(C->K, 4);
    for (size_t v = 0; v < C->n; v++) cnt[C->cls[v]]++;
    double p = 0;
    for (uint32_t i = 0; i < C->K; i++) p += 0.5 * (double)cnt[i] * (double)(cnt[i] - 1);
    free(cnt);
    return p;
}

/* the columns of the probes at t: white first, then (R, d) for R = 0 .. rmax, d = 0, 1 inside the cone; idx[2R + d] is
   the column of (R, d) or -1. Each seed's run branches off the white run at its first nonzero letter, T1 - R - d. */
static int all_columns(int a, int t, int rmax, W **cols_out, int *idx) {
    int T1 = t - (a + 1) / 2;
    int k0 = T1 - rmax - 1; if (k0 < 0) k0 = 0;
    State run = st_new(a), work = st_new(a);
    size_t nw = run.nw;
    int ncol = 1 + 2 * (rmax + 1);
    W *cols = (W *)malloc(sizeof(W) * nw * (size_t)ncol);
    if (!cols) { fprintf(stderr, "out of memory\n"); exit(1); }
    for (int i = 0; i < 2 * (rmax + 1); i++) idx[i] = -1;
    st_identity(&run);
    st_copy(&work, &run);
    for (int s = k0; s < t; s++) st_step(&work, 0, 0);
    memcpy(cols, work.p, sizeof(W) * nw);
    int nc = 1;
    for (int s = k0; s <= T1; s++) {
        for (int R = 0; R <= rmax; R++) for (int d = 0; d <= 1; d++) {
            if (R + d > T1) continue;
            int ss = T1 - R - d;
            if (ss < k0) ss = k0;
            if (ss != s) continue;
            int mu = 2 * (T1 - R) - d;
            cur_probe = 2 * R + d + 1;
            st_copy(&work, &run);
            for (int u = s; u < t; u++) {
                int e0 = 0, e1 = 0;
                if (u <= T1) { e0 = zbit(u, 2 * u - mu); e1 = zbit(u, 2 * u - mu + 1); }
                st_step(&work, e0, e1);
            }
            memcpy(cols + (size_t)nc * nw, work.p, sizeof(W) * nw);
            idx[2 * R + d] = nc++;
        }
        st_step(&run, 0, 0);
    }
    st_free(&run); st_free(&work);
    *cols_out = cols;
    return nc;
}

/* the least R <= rcap whose probes separate at t, or -1; counts[R + 1] = classes after the white probe and the seeds
   up to level R, counts[0] = classes after the white probe */
static int least_R(int a, int t, int rcap, long *counts) {
    int T1 = t - (a + 1) / 2;
    int rmax = rcap < T1 ? rcap : T1;
    if (rmax < 0) rmax = 0;
    int *idx = (int *)malloc(sizeof(int) * 2 * (rmax + 1));
    W *cols;
    all_columns(a, t, rmax, &cols, idx);
    size_t nw = ((size_t)1 << a) / 64; if (nw == 0) nw = 1;
    Classes C = cl_new(a);
    int found = -1;
    cl_refine(&C, cols);
    if (counts) counts[0] = C.K;
    for (int R = 0; R <= rmax && found < 0; R++) {
        for (int d = 0; d <= 1; d++)
            if (idx[2 * R + d] >= 0) cl_refine(&C, cols + (size_t)idx[2 * R + d] * nw);
        if (counts) counts[R + 1] = C.K;
        if (C.K == ((uint32_t)1 << a)) found = R;
    }
    cl_free(&C); free(cols); free(idx);
    return found;
}

static void probe_info(int a, int t, int rcap) {
    int T1 = t - (a + 1) / 2;
    int rmax = rcap < T1 ? rcap : T1;
    int *idx = (int *)malloc(sizeof(int) * 2 * (rmax + 1));
    W *cols;
    all_columns(a, t, rmax, &cols, idx);
    size_t nw = ((size_t)1 << a) / 64; if (nw == 0) nw = 1;
    Classes C = cl_new(a);
    cl_refine(&C, cols);
    printf("a=%d t=%d white: classes=%u pairs=%.0f\n", a, t, C.K, cl_pairs(&C));
    for (int R = 0; R <= rmax; R++) {
        for (int d = 0; d <= 1; d++) {
            if (idx[2 * R + d] < 0) continue;
            const W *col = cols + (size_t)idx[2 * R + d] * nw;
            long fl = 0;
            for (size_t w = 0; w < nw; w++) {
                W x = col[w] ^ cols[w];
                if (a < 6) x &= (((W)1) << (1u << a)) - 1;
                fl += __builtin_popcountll(x);
            }
            cl_refine(&C, col);
            printf("  (%d,%d) flip=%ld classes=%u pairs=%.0f\n", R, d, fl, C.K, cl_pairs(&C));
        }
        if (C.K == ((uint32_t)1 << a)) break;
    }
    cl_free(&C); free(cols); free(idx);
}

/* the seeds (0,0) and (0,1) at t: the number of settings whose answer (0,0) changes against the white answer, and
   whether (0,0) and (0,1) give every setting the same answer (1) or not (0); needs T1 >= 1 */
static void first_seeds(int a, int t, long *flip, int *same) {
    int idx[2];
    W *cols;
    all_columns(a, t, 0, &cols, idx);
    size_t nw = ((size_t)1 << a) / 64; if (nw == 0) nw = 1;
    const W *c00 = cols + (size_t)idx[0] * nw, *c01 = cols + (size_t)idx[1] * nw;
    W tail = a < 6 ? (((W)1) << (1u << a)) - 1 : ~(W)0;
    *flip = 0; *same = 1;
    for (size_t w = 0; w < nw; w++) {
        *flip += __builtin_popcountll((c00[w] ^ cols[w]) & tail);
        if ((c00[w] ^ c01[w]) & tail) *same = 0;
    }
    free(cols);
}

static int edge_depth(int rcap) { return 2 * rcap + 8 < MAXD ? 2 * rcap + 8 : MAXD; }

int main(int argc, char **argv) {
    int i = 1;
    while (i + 1 < argc && argv[i][0] == '-') {
        if (!strcmp(argv[i], "-m")) edge_mode = atoi(argv[i + 1]);
        else if (!strcmp(argv[i], "-d")) edge_D0 = atoi(argv[i + 1]);
        else if (!strcmp(argv[i], "-q")) edge_Q = atoi(argv[i + 1]);
        else if (!strcmp(argv[i], "-s")) edge_seed = strtoull(argv[i + 1], NULL, 10);
        else { fprintf(stderr, "unknown option %s\n", argv[i]); return 1; }
        i += 2;
    }
    if (edge_Q < 1) edge_Q = 1;
    int n = argc - i;
    char **v = argv + i;
    if (n == 6 && !strcmp(v[0], "scan")) {
        int a0 = atoi(v[1]), a1 = atoi(v[2]), tlo = atoi(v[3]), thi = atoi(v[4]), rcap = atoi(v[5]);
        build_edge(thi + 2, edge_depth(rcap));
        for (int a = a0; a <= a1; a++) {
            printf("a=%d:", a);
            for (int t = tlo ? tlo : a + 1; t <= thi; t++) {
                printf(" %d:%d", t, least_R(a, t, rcap, NULL));
                fflush(stdout);
            }
            printf("\n");
        }
        return 0;
    }
    if (n == 5 && !strcmp(v[0], "phase")) {
        int a0 = atoi(v[1]), a1 = atoi(v[2]), tb = atoi(v[3]), rcap = atoi(v[4]);
        build_edge(tb + 10, edge_depth(rcap));
        for (int a = a0; a <= a1; a++) {
            printf("a=%d phases from t=%d:", a, tb);
            int mx = 0;
            for (int t = tb; t < tb + 8; t++) {
                int R = least_R(a, t, rcap, NULL);
                printf(" %d", R);
                if (R < 0 || mx < 0) mx = -1; else if (R > mx) mx = R;
                fflush(stdout);
            }
            printf("  max=%d\n", mx);
        }
        return 0;
    }
    if (n == 4 && !strcmp(v[0], "classes")) {
        int a = atoi(v[1]), t = atoi(v[2]), rcap = atoi(v[3]);
        build_edge(t + 2, edge_depth(rcap));
        long *counts = (long *)calloc(rcap + 2, sizeof(long));
        int R = least_R(a, t, rcap, counts);
        printf("a=%d t=%d least R=%d; classes:", a, t, R);
        int last = R >= 0 ? R : rcap;
        int T1 = t - (a + 1) / 2;
        if (last > T1) last = T1;
        for (int k = 0; k <= last + 1; k++) printf(" %ld", counts[k]);
        printf(" (of %ld)\n", 1L << a);
        free(counts);
        return 0;
    }
    if (n == 5 && !strcmp(v[0], "info")) {
        int a0 = atoi(v[1]), a1 = atoi(v[2]), t = atoi(v[3]), rcap = atoi(v[4]);
        build_edge(t + 2, edge_depth(rcap));
        for (int a = a0; a <= a1; a++) probe_info(a, t, rcap);
        return 0;
    }
    if (n == 5 && !strcmp(v[0], "first")) {
        int a0 = atoi(v[1]), a1 = atoi(v[2]), tlo = atoi(v[3]), thi = atoi(v[4]);
        build_edge(thi + 2, edge_depth(0));
        for (int a = a0; a <= a1; a++) {
            printf("a=%d:", a);
            for (int t = tlo; t <= thi; t++) {
                if (t - (a + 1) / 2 < 1) continue;
                long flip; int same;
                first_seeds(a, t, &flip, &same);
                printf(" %d:%ld:%d", t, flip, same);
            }
            printf("\n");
        }
        return 0;
    }
    fprintf(stderr, "usage: see the head of late_seed_scan.c\n");
    return 1;
}
