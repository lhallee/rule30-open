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
 * With the flag `orbit` it walks one path of each orbit of the group G of even time rotations, which maps the tree to
 * itself (the recursion commutes with rotations, and rotation by 2 fixes P). The rotations that fix every word of a
 * path are those by the multiples of some s dividing L (s = 2 at the root). At an inner node, rotation by s fixes u and
 * v, so it sends w to the other solution w or not w. If to w, the two children lie in different orbits and keep s; if
 * to not w, they lie in one orbit, and the program walks (v, w) with 2s. A path with s stands for its orbit of
 * |G| / (L / s) = s / 2 paths, so the counts are those of the whole tree; the program also prints how many paths it
 * visited.
 *
 * With `budget=N` it stops after visiting N paths and prints the counts so far, with `stopped 1`; with `walk` it then
 * prints the first walk of the largest depth reached. The walk is recorded during the one pass: when the depth grows,
 * the levels of the stack that changed since the last record are copied, so the copying costs at most the walk.
 *
 * With the flag `doublings` (L divisible by 4, N = L / 2) it also prints, after the counts, one line `D size depth
 * mult` for each subtree that starts at a period doubling: a node whose word is not N-periodic while both words of its
 * parent are. Every node above such a node has N-periodic words, so these subtrees are disjoint and hold every node of
 * the tree outside the copy of T_N. `size` and `depth` are those of one such subtree, and `mult` is the number of its
 * roots that the line stands for (its orbit under the rotations with `orbit`, 1 without).
 *
 *     edge_tree L [limit] [walk] [orbit] [budget=N] [doublings]      (L even, at most 512; limit -1 for none)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NMAX 8
#define MAXD 8000000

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

static void complement(Word *x) {
    for (int i = 0; i < NW; i++) x->w[i] = ~x->w[i];
    x->w[NW - 1] &= TOP;
}

/* shift_down: bit t of out is bit t + s of x. shift_up: bit t of out is bit t - s of x (0 below s), cut to L bits. */
static void shift_down(const Word *x, int s, Word *out) {
    int q = s / 64, b = s % 64;
    for (int i = 0; i < NW; i++) {
        uint64_t lo = i + q < NW ? x->w[i + q] : 0, hi = i + q + 1 < NW ? x->w[i + q + 1] : 0;
        out->w[i] = b ? (lo >> b) | (hi << (64 - b)) : lo;
    }
}

static void shift_up(const Word *x, int s, Word *out) {
    int q = s / 64, b = s % 64;
    for (int i = 0; i < NW; i++) {
        uint64_t hi = i - q >= 0 ? x->w[i - q] : 0, lo = i - q - 1 >= 0 ? x->w[i - q - 1] : 0;
        out->w[i] = b ? (hi << b) | (lo >> (64 - b)) : hi;
    }
    out->w[NW - 1] &= TOP;
}

/* Bit t of out is bit t + s mod L of x, for 0 < s < L. */
static void rotate(const Word *x, int s, Word *out) {
    Word a, b;
    shift_down(x, s, &a);
    shift_up(x, L - s, &b);
    for (int i = 0; i < NW; i++) out->w[i] = a.w[i] | b.w[i];
}

static int same(const Word *a, const Word *b) {
    for (int i = 0; i < NW; i++)
        if (a->w[i] != b->w[i]) return 0;
    return 1;
}

static void print_word(const Word *x) {
    for (int i = NW - 1; i >= 0; i--) printf("%016llx", (unsigned long long)x->w[i]);
    printf("\n");
}

static int orbit;
static long limit;
static unsigned long long budget; /* 0: no budget */
static int stopped, record, best_len, low;
static Word *U, *V, *best; /* best: the first walk of the largest depth so far, while record is on */
static unsigned char *next_child, *both;
static int *S;
static unsigned long long nodes, leaves, inner, odd, bad, visited;
static int depth;
static int doublings, root = -1, root_depth; /* root: stack level of the current doubling subtree's root, or -1 */
static unsigned char *periodic; /* both words of the state at this level are N-periodic */
static unsigned long long root_size, n_out, cap_out, *out_size, *out_mult;
static int *out_depth;

/* the number of paths a visited path stands for: its orbit under G, or itself without `orbit` */
static unsigned long long weight(int d) { return orbit ? (unsigned long long)(S[d] / 2) : 1ULL; }

/* whether x(t + L/2) = x(t) for every t */
static int half_periodic(const Word *x) {
    Word turned;
    rotate(x, L / 2, &turned);
    return same(&turned, x);
}

/* the doubling subtree at stack level `root` is complete: keep its size, depth and number of roots */
static void close_root(void) {
    if (n_out == cap_out) {
        cap_out = cap_out ? 2 * cap_out : 1024;
        out_size = realloc(out_size, sizeof *out_size * cap_out);
        out_mult = realloc(out_mult, sizeof *out_mult * cap_out);
        out_depth = realloc(out_depth, sizeof *out_depth * cap_out);
        if (!out_size || !out_mult || !out_depth) { fprintf(stderr, "out of memory\n"); exit(1); }
    }
    out_size[n_out] = root_size; out_depth[n_out] = root_depth; out_mult[n_out] = weight(root); n_out++;
    root = -1;
}

/* Walks the tree depth first from (P, P), until it is complete or `budget` paths are visited (then `stopped` is set).
 * With `record` it keeps in `best` the first walk of the largest depth: `low` is the lowest level of the stack that may
 * differ from `best` since the last record. */
static void walk_tree(const Word *P) {
    int sp = 1;
    U[0] = *P; V[0] = *P; next_child[0] = 0; S[0] = 2;
    if (doublings) periodic[0] = half_periodic(P);
    nodes = weight(0); leaves = inner = odd = bad = 0; visited = 1; depth = 0; stopped = 0;
    if (record) { best[0] = V[0]; best_len = 1; low = 1; }
    while (sp) {
        int d = sp - 1;
        Word r;
        memset(&r, 0, sizeof r);
        for (int i = 0; i < NW; i++) r.w[i] = U[d].w[i] | V[d].w[i];
        if (next_child[d] == 0 && (parity(&r) || d == limit)) {
            if (parity(&r)) leaves += weight(d);
            sp--;
            if (sp < low) low = sp;
            if (sp == root) close_root();
            continue;
        }
        if (next_child[d] == 2 || (next_child[d] == 1 && !both[d])) {
            sp--;
            if (sp < low) low = sp;
            if (sp == root) close_root();
            continue;
        }
        Word w;
        memset(&w, 0, sizeof w);
        solve(&r, &w);
        if (next_child[d] == 0) { /* an inner node, seen for the first time */
            Word a = w, b = w; /* the counts of Lemma 3 */
            complement(&b);
            for (int i = 0; i < NW; i++) { a.w[i] |= V[d].w[i]; b.w[i] |= V[d].w[i]; }
            int fertile_a = !parity(&a), fertile_b = !parity(&b);
            inner += weight(d);
            if (parity(&V[d])) { odd += weight(d); bad += (fertile_a + fertile_b != 1) * weight(d); }
            else bad += (fertile_a != fertile_b) * weight(d);
            both[d] = 1;
            if (orbit && S[d] < L) { /* does rotation by S[d] send w to w or to not w? */
                Word turned, other = w;
                rotate(&w, S[d], &turned);
                complement(&other);
                if (same(&turned, &other)) both[d] = 0;
                else if (!same(&turned, &w)) { fprintf(stderr, "a rotation fixing (u, v) moved w off its two values\n"); exit(1); }
            }
        }
        if (next_child[d] == 1) complement(&w);
        next_child[d]++;
        if (sp >= MAXD) { fprintf(stderr, "depth cap %d reached\n", MAXD); exit(1); }
        U[sp] = V[d]; V[sp] = w; next_child[sp] = 0; S[sp] = both[d] ? S[d] : 2 * S[d]; sp++;
        nodes += weight(sp - 1);
        visited++;
        if (doublings) {
            periodic[sp - 1] = periodic[d] && half_periodic(&w);
            if (periodic[d] && !periodic[sp - 1]) { root = sp - 1; root_size = 0; root_depth = 0; }
            if (root >= 0) {
                root_size += weight(sp - 1) / weight(root);
                if (sp - 1 - root > root_depth) root_depth = sp - 1 - root;
            }
        }
        if (sp - 1 > depth) {
            depth = sp - 1;
            if (record) {
                for (int k = low; k < sp; k++) best[k] = V[k];
                best_len = sp;
                low = sp;
            }
        }
        if (budget && visited >= budget) { stopped = 1; return; }
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: edge_tree L [limit] [walk] [orbit] [budget=N]\n"); return 2; }
    L = atoi(argv[1]);
    limit = argc > 2 ? atol(argv[2]) : -1;
    for (int a = 3; a < argc; a++) {
        if (strcmp(argv[a], "walk") == 0) record = 1;
        else if (strcmp(argv[a], "orbit") == 0) orbit = 1;
        else if (strncmp(argv[a], "budget=", 7) == 0) budget = strtoull(argv[a] + 7, NULL, 10);
        else if (strcmp(argv[a], "doublings") == 0) doublings = 1;
        else { fprintf(stderr, "unknown flag %s\n", argv[a]); return 2; }
    }
    if (L < 2 || L % 2 || L > 64 * NMAX) { fprintf(stderr, "L out of range\n"); return 2; }
    if (doublings && L % 4) { fprintf(stderr, "doublings needs L divisible by 4\n"); return 2; }
    NW = (L + 63) / 64;
    TOP = (L % 64 == 0) ? ~0ULL : ((1ULL << (L % 64)) - 1);

    Word P; memset(&P, 0, sizeof P);
    for (int t = 1; t < L; t += 2) P.w[t / 64] |= 1ULL << (t % 64);

    U = malloc(sizeof(Word) * MAXD); V = malloc(sizeof(Word) * MAXD);
    next_child = malloc(MAXD); both = malloc(MAXD); S = malloc(sizeof(int) * MAXD);
    best = record ? malloc(sizeof(Word) * MAXD) : NULL;
    periodic = doublings ? malloc(MAXD) : NULL;
    if (doublings && !periodic) { fprintf(stderr, "out of memory\n"); return 1; }
    if (!U || !V || !next_child || !both || !S || (record && !best)) { fprintf(stderr, "out of memory\n"); return 1; }

    walk_tree(&P);
    printf("nodes %llu leaves %llu depth %d inner %llu odd %llu violations %llu visited %llu stopped %d\n", nodes,
           leaves, depth, inner, odd, bad, visited, stopped);
    if (record)
        for (int d = 0; d < best_len; d++) print_word(&best[d]);
    for (unsigned long long i = 0; i < n_out; i++) printf("D %llu %d %llu\n", out_size[i], out_depth[i], out_mult[i]);
    return 0;
}
