/* The tree of column walks of the right-edge map Phi(y) = y xor (2y or 4y) from the branch state (P, P), for words of
 * length L (bit t of a word is time t, P = 0101... with P(t) = t mod 2), as in computations/light_return_words.py.
 *
 * A state is a pair (u, v) of words. When u or v has odd weight the state has no children; otherwise its children are
 * (v, w) and (v, not w), where w(0) = 0 and w(t + 1) = w(t) xor (u or v)(t). The program walks the tree depth first
 * and prints its number of nodes, its number of leaves and its depth, and for Lemma 3 of light_return_words the number
 * of inner nodes, of those whose second word v has odd weight, and of inner nodes where the lemma fails (with |v| odd
 * exactly one child has children, with |v| even both or neither). With a depth limit it counts only the nodes at depth
 * at most that limit. With the flag `walk` it also prints the words of one deepest walk, W_2, W_3, ..., one per
 * line in hexadecimal, where (W_1, W_2) = (P, P).
 *
 *     edge_tree L [limit] [walk]      (L at most 512; limit -1 for none)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NMAX 8
#define MAXD 4000000

static int L, NW;
static uint64_t TOP; /* mask of the valid bits of the last limb */

typedef struct { uint64_t w[NMAX]; } Word;

static int parity(const Word *x) {
    uint64_t p = 0;
    for (int i = 0; i < NW; i++) p ^= x->w[i];
    return __builtin_popcountll(p) & 1;
}

static uint64_t prefix64(uint64_t x) {
    x ^= x << 1; x ^= x << 2; x ^= x << 4; x ^= x << 8; x ^= x << 16; x ^= x << 32;
    return x;
}

/* w(0) = 0, w(t + 1) = w(t) xor r(t): the prefix xor of r shifted up by one, cut to L bits. */
static void solve(const Word *r, Word *out) {
    uint64_t flip = 0, carry = 0;
    for (int i = 0; i < NW; i++) {
        uint64_t q = prefix64(r->w[i]) ^ flip; /* prefix xor including bit t */
        flip = (q >> 63) ? ~0ULL : 0ULL;
        out->w[i] = (q << 1) | carry;
        carry = q >> 63;
    }
    out->w[NW - 1] &= TOP;
}

static void print_word(const Word *x) {
    for (int i = NW - 1; i >= 0; i--) printf("%016llx", (unsigned long long)x->w[i]);
    printf("\n");
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: edge_tree L [limit] [walk]\n"); return 2; }
    L = atoi(argv[1]);
    long limit = argc > 2 ? atol(argv[2]) : -1;
    int want_walk = argc > 3 && strcmp(argv[3], "walk") == 0;
    if (L < 2 || L > 64 * NMAX) { fprintf(stderr, "L out of range\n"); return 2; }
    NW = (L + 63) / 64;
    TOP = (L % 64 == 0) ? ~0ULL : ((1ULL << (L % 64)) - 1);

    Word P; memset(&P, 0, sizeof P);
    for (int t = 1; t < L; t += 2) P.w[t / 64] |= 1ULL << (t % 64);

    Word *U = malloc(sizeof(Word) * MAXD), *V = malloc(sizeof(Word) * MAXD);
    Word *best = want_walk ? malloc(sizeof(Word) * MAXD) : NULL;
    unsigned char *next_child = malloc(MAXD);
    if (!U || !V || !next_child || (want_walk && !best)) { fprintf(stderr, "out of memory\n"); return 1; }

    int sp = 1;
    U[0] = P; V[0] = P; next_child[0] = 0;
    unsigned long long nodes = 1, leaves = 0, inner = 0, odd = 0, bad = 0;
    int depth = 0, best_len = 1;
    if (want_walk) best[0] = P;
    while (sp) {
        int d = sp - 1;
        Word r;
        memset(&r, 0, sizeof r);
        for (int i = 0; i < NW; i++) r.w[i] = U[d].w[i] | V[d].w[i];
        if (next_child[d] == 0 && (parity(&r) || d == limit)) {
            if (parity(&r)) leaves++;
            sp--;
            continue;
        }
        if (next_child[d] == 2) { sp--; continue; }
        Word w;
        memset(&w, 0, sizeof w);
        solve(&r, &w);
        if (next_child[d] == 0) { /* an inner node, seen for the first time: the counts of Lemma 3 */
            Word a, b;
            memset(&a, 0, sizeof a);
            memset(&b, 0, sizeof b);
            for (int i = 0; i < NW; i++) {
                a.w[i] = V[d].w[i] | w.w[i];
                b.w[i] = V[d].w[i] | (~w.w[i] & (i == NW - 1 ? TOP : ~0ULL));
            }
            int fertile_a = !parity(&a), fertile_b = !parity(&b);
            inner++;
            if (parity(&V[d])) { odd++; bad += fertile_a + fertile_b != 1; }
            else bad += fertile_a != fertile_b;
        }
        if (next_child[d] == 1) {
            for (int i = 0; i < NW; i++) w.w[i] = ~w.w[i];
            w.w[NW - 1] &= TOP;
        }
        next_child[d]++;
        if (sp >= MAXD) { fprintf(stderr, "depth cap %d reached\n", MAXD); return 1; }
        U[sp] = V[d]; V[sp] = w; next_child[sp] = 0; sp++;
        nodes++;
        if (sp - 1 > depth) {
            depth = sp - 1;
            if (want_walk) { memcpy(best, V, sizeof(Word) * sp); best_len = sp; }
        }
    }
    printf("nodes %llu leaves %llu depth %d inner %llu odd %llu violations %llu\n", nodes, leaves, depth, inner, odd, bad);
    if (want_walk)
        for (int d = 0; d < best_len; d++) print_word(&best[d]);
    return 0;
}
