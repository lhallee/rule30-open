/* The western phase classes of periodic center blocks under the consistency test of the kit's
   Rule30WesternPhaseReturns (main branch), for computations/western_phases.py.

   A block is a word of length P that the center reads cyclically, letter t mod P at time t; phase p reads letter
   (p + t) mod P at time t. A western word u (cells -1 .. -N at time 0) is consistent with phase p when
     - cells -1 .. -N follow Rule 30 with the block as the right neighbor of cell -1, which fixes the triangle of cells
       -j at time t, j + t <= N, from u and the block;
     - the gate g(t) = c(t + 1) xor (cell -1 at time t), which Rule 30 at cell 0 makes equal to c(t) or (cell 1 at t),
       is produced at times 0 .. N - 1 by an eastern strip of K cells (cells 1 .. K) with any state at time 0 and a
       free outer input (cell K + 1): at a time where the block is black the gate must be 1 and then every state
       passes, at a white time the states whose cell 1 equals the gate pass, and the passing states step with both
       values of the outer input.
   Two phases intersect when some word is consistent with both. d = gcd(P, q - p over intersecting pairs p < q).

   The search builds the shared word one cell at a time, cell -(k + 1) at step k, together with the anti-diagonal
   D_k (bit i = cell -(k + 1 - i) at time i, so bit k is cell -1 at time k) for each of the two phases, and keeps for
   each phase the set of strip states (a bit set of 2^K bits) that the gates at times 0 .. k allow. A branch dies when
   either set empties.

   Usage:
     western_phases all K N PMIN PMAX   one line "N P word d" for every primitive word of period PMIN .. PMAX that is
                                        the least of its rotations as an integer with bit t = letter t (word printed
                                        letter 0 first); d is found with early exits (a pair whose difference d
                                        already divides is skipped, and the search stops at d = 1)
     western_phases pairs K N WORD ...  for each word (letter 0 first), phases relative to it: "X p q" for every
                                        intersecting pair, then "N P word d"
   K is 1 .. 12, N is 1 .. 63, periods are 2 .. 30. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXW 64 /* words of a state set: 2^12 states */

static int K, N, P, nws;
static uint32_t word;                  /* the block, bit t = letter t */
static uint64_t *succ;                 /* succ[((a << K) + s) * nws + i]: the image of state s beside center a */
static uint64_t gate1[2][MAXW];        /* the states whose gate, a or cell 1, is 1 */
static uint64_t SA[65][MAXW], SB[65][MAXW];
static uint64_t DA[64], DB[64];
static int pa, pb;

static inline int letter(int p, int t) { return (int)((word >> ((p + t) % P)) & 1); }

static void prepare(void) {
    int ns = 1 << K;
    nws = ns < 64 ? 1 : ns / 64;
    succ = calloc((size_t)2 * ns * nws, 8);
    if (!succ) {
        fprintf(stderr, "out of memory\n");
        exit(1);
    }
    for (int a = 0; a < 2; a++) {
        memset(gate1[a], 0, sizeof gate1[a]);
        for (int s = 0; s < ns; s++) {
            if (a | (s & 1)) gate1[a][s >> 6] |= 1ULL << (s & 63);
            uint64_t *img = succ + ((size_t)(a << K) + s) * nws;
            for (int x = 0; x < 2; x++) {   /* the outer input, cell K + 1 */
                int t = 0;
                for (int i = 1; i <= K; i++) {
                    int l = (i == 1) ? a : (s >> (i - 2)) & 1;
                    int c = (s >> (i - 1)) & 1;
                    int r = (i == K) ? x : (s >> i) & 1;
                    t |= (l ^ (c | r)) << (i - 1);
                }
                img[t >> 6] |= 1ULL << (t & 63);
            }
        }
    }
}

/* R = the image of the states of S whose gate beside center a is g; returns 0 when none passes. */
static int advance(uint64_t *R, const uint64_t *S, int a, int g) {
    int any = 0;
    memset(R, 0, (size_t)nws * 8);
    for (int i = 0; i < nws; i++) {
        uint64_t F = S[i] & (g ? gate1[a][i] : ~gate1[a][i]);
        while (F) {
            int s = (i << 6) + __builtin_ctzll(F);
            F &= F - 1;
            const uint64_t *img = succ + ((size_t)(a << K) + s) * nws;
            for (int j = 0; j < nws; j++) R[j] |= img[j];
            any = 1;
        }
    }
    return any;
}

/* The anti-diagonal D_k from D_(k-1), D_(k-2), the new cell u = cell -(k + 1) at time 0, and the block in phase p. */
static uint64_t diag(const uint64_t *D, int k, int u, int p) {
    uint64_t d = (uint64_t)u;
    int left = u;
    for (int i = 1; i <= k; i++) {
        int x = (int)((D[k - 1] >> (i - 1)) & 1);                             /* cell -(k + 1 - i) at time i - 1 */
        int y = (i < k) ? (int)((D[k - 2] >> (i - 1)) & 1) : letter(p, i - 1); /* its right neighbor at time i - 1 */
        left = left ^ (x | y);                                                /* cell -(k + 1 - i) at time i */
        d |= (uint64_t)left << i;
    }
    return d;
}

static int dfs(int k) {
    if (k == N) return 1;
    for (int u = 0; u < 2; u++) {
        DA[k] = diag(DA, k, u, pa);
        if (!advance(SA[k + 1], SA[k], letter(pa, k), letter(pa, k + 1) ^ (int)((DA[k] >> k) & 1))) continue;
        DB[k] = diag(DB, k, u, pb);
        if (!advance(SB[k + 1], SB[k], letter(pb, k), letter(pb, k + 1) ^ (int)((DB[k] >> k) & 1))) continue;
        if (dfs(k + 1)) return 1;
    }
    return 0;
}

/* Whether phases p and q of the current block share a consistent western word of N cells. */
static int intersect(int p, int q) {
    pa = p;
    pb = q;
    memset(SA[0], 0, sizeof SA[0]);
    for (int s = 0; s < (1 << K); s++) SA[0][s >> 6] |= 1ULL << (s & 63);
    memcpy(SB[0], SA[0], sizeof SA[0]);
    return dfs(0);
}

static int gcd(int a, int b) {
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int least_primitive(uint32_t w) {
    uint32_t mask = (1u << P) - 1;
    for (int r = 1; r < P; r++) {
        uint32_t rot = ((w >> r) | (w << (P - r))) & mask;
        if (rot <= w) return 0; /* equal: not primitive; smaller: not the least rotation */
    }
    return 1;
}

static void print_word(void) {
    for (int t = 0; t < P; t++) putchar('0' + (int)((word >> t) & 1));
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: western_phases all K N PMIN PMAX | western_phases pairs K N WORD ...\n");
        return 1;
    }
    K = atoi(argv[2]);
    N = atoi(argv[3]);
    if (K < 1 || K > 12 || N < 1 || N > 63) {
        fprintf(stderr, "K must be 1 .. 12 and N 1 .. 63\n");
        return 1;
    }
    prepare();
    if (strcmp(argv[1], "all") == 0 && argc == 6) {
        int lo = atoi(argv[4]), hi = atoi(argv[5]);
        if (lo < 2 || hi > 30) {
            fprintf(stderr, "periods are 2 .. 30\n");
            return 1;
        }
        for (P = lo; P <= hi; P++)
            for (uint32_t w = 1; w + 1 < (1u << P); w++) {
                if (!least_primitive(w)) continue;
                word = w;
                int d = P;
                for (int p = 0; p < P && d > 1; p++)
                    for (int q = p + 1; q < P && d > 1; q++)
                        if ((q - p) % d != 0 && intersect(p, q)) d = gcd(d, q - p);
                printf("N %d ", P);
                print_word();
                printf(" %d\n", d);
                fflush(stdout);
            }
        return 0;
    }
    if (strcmp(argv[1], "pairs") == 0) {
        for (int a = 4; a < argc; a++) {
            P = (int)strlen(argv[a]);
            if (P < 2 || P > 30) {
                fprintf(stderr, "periods are 2 .. 30\n");
                return 1;
            }
            word = 0;
            for (int t = 0; t < P; t++) {
                if (argv[a][t] != '0' && argv[a][t] != '1') {
                    fprintf(stderr, "a word is a string of 0s and 1s\n");
                    return 1;
                }
                if (argv[a][t] == '1') word |= 1u << t;
            }
            int d = P;
            for (int p = 0; p < P; p++)
                for (int q = p + 1; q < P; q++)
                    if (intersect(p, q)) {
                        printf("X %d %d\n", p, q);
                        d = gcd(d, q - p);
                    }
            printf("N %d ", P);
            print_word();
            printf(" %d\n", d);
            fflush(stdout);
        }
        return 0;
    }
    fprintf(stderr, "unknown mode %s\n", argv[1]);
    return 1;
}
