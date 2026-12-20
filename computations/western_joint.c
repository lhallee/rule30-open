/* The kit's western phase test (Rule30WesternPhaseReturns, main branch) decided one pair of phases at a time, for
   computations/western_joint.py. computations/western_phases.c decides the same test for strips of up to 12 cells and
   depths up to 63; this program reaches strips of 31 cells and depths of 3998 when few western words survive.

   A block is a word of length P that the center reads cyclically; phase p reads letter (p + t) mod P at time t. A
   western word (cells -1 .. -N at time 0) is consistent with phase p when the gate g(t) = c(t + 1) xor (cell -1 at
   time t), which Rule 30 at cell 0 makes equal to c(t) or (cell 1 at time t), is produced at times 0 .. N - 1 by an
   eastern strip of K cells (cells 1 .. K) from any state at time 0 and with a free outer input (cell K + 1). Two
   phases intersect at (K, N) when one western word is consistent with both.

   The search keeps the western words of each length that are consistent with both phases of the pair, the joint
   nodes. A node holds, for each phase, the anti-diagonal of the western cells it fixes (bit m = cell -m at time
   i + 1 - m after step i, so bit i + 1 is the new cell -(i + 1) at time 0) and the set of strip states that the gates
   at times 0 .. i allow, a bit set of 2^K bits whose successors are computed when needed. The anti-diagonal is
   recovered sideways, cell -(m + 1) at time t = (cell -m at time t + 1) xor (cell -m or cell -m + 1, at time t), and
   is linear in the gate, so each value of the new western cell fixes the gate of each phase. A pair dies at the step
   where no node is left. On the pairs that live long one or two nodes survive at each step; the program stops with an
   error when more than CAP do.

   Usage:
     western_joint K N CAP WORD [p,q ...]   for the given pairs of phases of WORD (letter 0 first), or every pair p < q:
                                            "pair p q died D nodes M" (no node left after D steps) or "pair p q lives
                                            nodes M", M the most nodes at one step; then "N P d" with d = gcd(P, q - p
                                            over the pairs that live)
   K is 1 .. 31, N is 1 .. 3998, P is 2 .. 64. A set of 2^K bits takes 2^(K - 3) bytes, 256 MB at K = 31. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 4000
#define DW ((MAXN + 2) / 64 + 1)

static int K, N, P;
static int letter[64];
static size_t nwords;
static uint32_t mask;

static int center(int p, int t) { return letter[(p + t) % P]; }

typedef struct { uint64_t prev[DW], cur[DW]; } Diag;
typedef struct { uint64_t *SA, *SB; Diag A, B; } Node;

static inline int getbit(const uint64_t *d, int m) { return (int)((d[m >> 6] >> (m & 63)) & 1); }
static inline void setbit(uint64_t *d, int m, int v) {
    d[m >> 6] = (d[m >> 6] & ~(1ULL << (m & 63))) | ((uint64_t)(v & 1) << (m & 63));
}

/* The anti-diagonal after step i of phase p with gate g at time i; returns the new western cell -(i + 1) at time 0,
   and stores the anti-diagonal when commit is set. */
static int diag_add(Diag *D, int p, int i, int g, int commit) {
    static uint64_t nw[DW];
    int words = (i + 2) / 64 + 1;
    memset(nw, 0, (size_t)words * 8);
    setbit(nw, 1, center(p, i + 1) ^ g);
    for (int m = 1; m <= i; m++) {
        int right = (m == 1) ? center(p, i - 1) : getbit(D->prev, m - 1);
        setbit(nw, m + 1, getbit(nw, m) ^ (getbit(D->cur, m) | right));
    }
    int bit = getbit(nw, i + 1);
    if (commit) {
        memcpy(D->prev, D->cur, (size_t)words * 8);
        memcpy(D->cur, nw, (size_t)words * 8);
    }
    return bit;
}

/* One Rule 30 step of the strip state s (bit 0 = cell 1) beside center a, with outer input z. */
static inline uint32_t succ(uint32_t s, int a, int z) {
    uint32_t left = ((s << 1) | (uint32_t)a) & mask;
    uint32_t right = (s >> 1) | ((uint32_t)z << (K - 1));
    return (left ^ (s | right)) & mask;
}

/* R = the images, under both outer inputs, of the states of S whose gate a or (cell 1) equals g; returns how many
   states of S pass. */
static long stepset(const uint64_t *S, int a, int g, uint64_t *R) {
    memset(R, 0, nwords * 8);
    long kept = 0;
    for (size_t i = 0; i < nwords; i++) {
        uint64_t f = S[i];
        if (!f) continue;
        if (!a)
            f &= g ? 0xAAAAAAAAAAAAAAAAULL : 0x5555555555555555ULL; /* cell 1 = g: odd or even positions */
        else if (!g)
            f = 0;
        while (f) {
            uint32_t s = (uint32_t)(i * 64 + (size_t)__builtin_ctzll(f));
            f &= f - 1;
            kept++;
            uint32_t v0 = succ(s, a, 0), v1 = succ(s, a, 1);
            R[v0 >> 6] |= 1ULL << (v0 & 63);
            R[v1 >> 6] |= 1ULL << (v1 & 63);
        }
    }
    return kept;
}

static void release(Node **nodes, long count) {
    for (long k = 0; k < count; k++) {
        free(nodes[k]->SA);
        free(nodes[k]->SB);
        free(nodes[k]);
    }
    free(nodes);
}

/* The number of steps after which no node is left, or N + 1 if nodes are left after N steps. */
static int joint(int pa, int pb, long cap, long *most) {
    Node **cur = malloc(sizeof(Node *)), **nxt;
    long ncur = 1;
    cur[0] = calloc(1, sizeof(Node));
    cur[0]->SA = malloc(nwords * 8);
    cur[0]->SB = malloc(nwords * 8);
    memset(cur[0]->SA, 0xff, nwords * 8);
    memset(cur[0]->SB, 0xff, nwords * 8);
    if (K < 6) cur[0]->SA[0] = cur[0]->SB[0] = (1ULL << (1 << K)) - 1;
    *most = 1;
    int died = N + 1;
    for (int i = 0; i < N; i++) {
        nxt = malloc(sizeof(Node *) * (size_t)(2 * ncur + 1));
        long nn = 0;
        int ca = center(pa, i), cb = center(pb, i);
        for (long k = 0; k < ncur; k++) {
            Node *X = cur[k];
            int wa = diag_add(&X->A, pa, i, 0, 0), wb = diag_add(&X->B, pb, i, 0, 0);
            for (int u = 0; u < 2; u++) {
                int ga = u ^ wa, gb = u ^ wb;
                if ((ca && !ga) || (cb && !gb)) continue;
                uint64_t *RA = malloc(nwords * 8), *RB = malloc(nwords * 8);
                if (!stepset(X->SA, ca, ga, RA) || !stepset(X->SB, cb, gb, RB)) {
                    free(RA);
                    free(RB);
                    continue;
                }
                Node *Y = malloc(sizeof(Node));
                Y->A = X->A;
                Y->B = X->B;
                if (diag_add(&Y->A, pa, i, ga, 1) != u || diag_add(&Y->B, pb, i, gb, 1) != u) {
                    fprintf(stderr, "the recovery is not linear in the gate\n");
                    exit(3);
                }
                Y->SA = RA;
                Y->SB = RB;
                nxt[nn++] = Y;
            }
        }
        release(cur, ncur);
        cur = nxt;
        ncur = nn;
        if (ncur > *most) *most = ncur;
        if (ncur == 0) {
            died = i + 1;
            break;
        }
        if (ncur > cap) {
            fprintf(stderr, "%ld nodes after %d steps for the pair %d %d, more than %ld\n", ncur, i + 1, pa, pb, cap);
            exit(4);
        }
    }
    release(cur, ncur);
    return died;
}

static int gcd(int a, int b) {
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: western_joint K N CAP WORD [p,q ...]\n");
        return 1;
    }
    K = atoi(argv[1]);
    N = atoi(argv[2]);
    long cap = atol(argv[3]);
    const char *w = argv[4];
    P = (int)strlen(w);
    if (K < 1 || K > 31 || N < 1 || N > MAXN - 2 || cap < 1 || P < 2 || P > 64) {
        fprintf(stderr, "K must be 1 .. 31, N 1 .. %d, CAP at least 1 and the period 2 .. 64\n", MAXN - 2);
        return 1;
    }
    for (int t = 0; t < P; t++) {
        if (w[t] != '0' && w[t] != '1') {
            fprintf(stderr, "the word must be of 0s and 1s\n");
            return 1;
        }
        letter[t] = w[t] == '1';
    }
    mask = (uint32_t)((1ULL << K) - 1);
    nwords = K >= 6 ? ((size_t)1 << K) / 64 : 1;
    int npairs = argc > 5 ? argc - 5 : P * (P - 1) / 2;
    int (*pairs)[2] = malloc(sizeof(int[2]) * (size_t)npairs);
    if (argc > 5) {
        for (int i = 0; i < npairs; i++)
            if (sscanf(argv[5 + i], "%d,%d", &pairs[i][0], &pairs[i][1]) != 2 || pairs[i][0] < 0 ||
                pairs[i][0] >= pairs[i][1] || pairs[i][1] >= P) {
                fprintf(stderr, "a pair is p,q with 0 <= p < q < P\n");
                return 1;
            }
    } else {
        int k = 0;
        for (int p = 0; p < P; p++)
            for (int q = p + 1; q < P; q++) {
                pairs[k][0] = p;
                pairs[k][1] = q;
                k++;
            }
    }
    int d = P;
    for (int i = 0; i < npairs; i++) {
        long most;
        int died = joint(pairs[i][0], pairs[i][1], cap, &most);
        if (died > N) {
            d = gcd(d, pairs[i][1] - pairs[i][0]);
            printf("pair %d %d lives nodes %ld\n", pairs[i][0], pairs[i][1], most);
        } else
            printf("pair %d %d died %d nodes %ld\n", pairs[i][0], pairs[i][1], died, most);
        fflush(stdout);
    }
    printf("N %d %d\n", P, d);
    free(pairs);
    return 0;
}
