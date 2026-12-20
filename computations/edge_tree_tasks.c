/* The walk by orbits of the tree T_L of computations/edge_tree.c (its flag `orbit`), split among threads with OpenMP
 * tasks, for trees too large for one thread.
 *
 * A subtree of T_L depends only on its root state (u, v) and on the stabilizer s of the path to it, so a task is a root
 * state with its depth. A task walks its subtree depth first as edge_tree.c does, and after every `split` paths it
 * visits it gives away the shallowest second child still waiting on its stack as a new task, which it counts. Which
 * tasks exist thus depends on `split` alone, and a complete walk prints the counts of edge_tree.c with `orbit`: nodes,
 * leaves and depth of T_L, and the number of paths visited.
 *
 * With `seconds=X` the walk stops after about X seconds and, if it had not finished, prints the counts of the paths
 * visited so far with `stopped 1`. Every path counted is a path of T_L, so these are lower bounds for the size and the
 * depth of T_L; which paths a stopped walk has visited depends on the machine and the order in which the threads ran.
 * With `report=N` the program prints the counts so far to stderr after about every N paths. The threads are those of
 * OMP_NUM_THREADS.
 *
 *     edge_tree_tasks L [split=N] [seconds=X] [report=N]      (L even, at most 512; split 2^22 unless given)
 */
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NMAX 8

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
        uint64_t q = prefix64(r->w[i]) ^ flip;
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

/* A level of a task's stack: the second word v of the state (the first is the v of the level below, or the task's
 * root u), the stabilizer s, the next child to walk, and whether the two children lie in different orbits. */
typedef struct { Word v; int s; unsigned char next, both; } Frame;

static unsigned long long split = 1ULL << 22, report;
static double seconds, start;
static int stop, cut; /* stop: the time is up; cut: a task left part of its subtree unwalked */
static unsigned long long g_nodes, g_leaves, g_visited, next_report;
static int g_depth;

static void walk(Word u0, Word v0, int s0, int depth0);

/* The solution w(0) = 0, w(t + 1) = w(t) xor (u or v)(t) at a state. */
static void child_word(const Word *u, const Word *v, Word *w) {
    Word r;
    memset(&r, 0, sizeof r);
    for (int i = 0; i < NW; i++) r.w[i] = u->w[i] | v->w[i];
    solve(&r, w);
}

/* Adds a task's counts to the totals; reports and checks the time when asked. */
static void flush(unsigned long long *nodes, unsigned long long *leaves, unsigned long long *visited, int depth) {
    unsigned long long total;
    #pragma omp atomic
    g_nodes += *nodes;
    #pragma omp atomic
    g_leaves += *leaves;
    #pragma omp atomic capture
    { g_visited += *visited; total = g_visited; }
    *nodes = *leaves = *visited = 0;
    #pragma omp critical
    {
        if (depth > g_depth) g_depth = depth;
        if (report && total >= next_report) {
            fprintf(stderr, "visited %llu nodes %llu leaves %llu depth %d seconds %.0f\n", total, g_nodes, g_leaves,
                    g_depth, omp_get_wtime() - start);
            next_report = total + report;
        }
    }
    if (seconds > 0 && omp_get_wtime() - start >= seconds) {
        #pragma omp atomic write
        stop = 1;
    }
}

/* The subtree of the state (u0, v0) with stabilizer s0 at depth depth0, without its root, which the caller counted. */
static void walk(Word u0, Word v0, int s0, int depth0) {
    int halt;
    #pragma omp atomic read
    halt = stop;
    if (halt) {
        #pragma omp atomic write
        cut = 1;
        return;
    }
    int cap = 1024, sp = 1, depth = depth0;
    Frame *F = malloc(sizeof(Frame) * cap);
    if (!F) { fprintf(stderr, "out of memory\n"); exit(1); }
    F[0].v = v0; F[0].s = s0; F[0].next = 0;
    unsigned long long nodes = 0, leaves = 0, visited = 0, since = 0;
    while (sp) {
        Frame *f = &F[sp - 1];
        const Word *u = sp > 1 ? &F[sp - 2].v : &u0;
        Word w;
        if (f->next == 0) { /* the state is a leaf exactly when (u or v) has odd weight */
            Word r;
            memset(&r, 0, sizeof r);
            for (int i = 0; i < NW; i++) r.w[i] = u->w[i] | f->v.w[i];
            if (parity(&r)) { leaves += f->s / 2; sp--; continue; }
            solve(&r, &w);
            f->both = 1;
            if (f->s < L) { /* does rotation by s send w to w or to not w? */
                Word turned, other = w;
                rotate(&w, f->s, &turned);
                complement(&other);
                if (same(&turned, &other)) f->both = 0;
                else if (!same(&turned, &w)) {
                    fprintf(stderr, "a rotation fixing (u, v) moved w off its two values\n");
                    exit(1);
                }
            }
        } else if (f->next == 2 || !f->both) {
            sp--;
            continue;
        } else {
            child_word(u, &f->v, &w);
            complement(&w);
        }
        f->next++;
        int s = f->both ? f->s : 2 * f->s;
        if (sp == cap) {
            cap *= 2;
            F = realloc(F, sizeof(Frame) * cap);
            if (!F) { fprintf(stderr, "out of memory\n"); exit(1); }
        }
        F[sp].v = w; F[sp].s = s; F[sp].next = 0;
        sp++;
        nodes += s / 2; visited++; since++;
        if (depth0 + sp - 1 > depth) depth = depth0 + sp - 1;
        if (since < split) continue;
        since = 0;
        for (int d = 0; d < sp - 1; d++) { /* give away the shallowest second child still waiting */
            Frame *g = &F[d];
            if (g->next == 1 && g->both) {
                Word gu = d > 0 ? F[d - 1].v : u0, gv = g->v, x;
                child_word(&gu, &gv, &x);
                complement(&x);
                g->next = 2;
                int gs = g->s, gd = depth0 + d + 1;
                nodes += gs / 2; visited++;
                #pragma omp task firstprivate(gv, x, gs, gd)
                walk(gv, x, gs, gd);
                break;
            }
        }
        flush(&nodes, &leaves, &visited, depth);
        #pragma omp atomic read
        halt = stop;
        if (halt) {
            #pragma omp atomic write
            cut = 1;
            break;
        }
    }
    flush(&nodes, &leaves, &visited, depth);
    free(F);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: edge_tree_tasks L [split=N] [seconds=X] [report=N]\n"); return 2; }
    L = atoi(argv[1]);
    for (int a = 2; a < argc; a++) {
        if (strncmp(argv[a], "split=", 6) == 0) split = strtoull(argv[a] + 6, NULL, 10);
        else if (strncmp(argv[a], "seconds=", 8) == 0) seconds = strtod(argv[a] + 8, NULL);
        else if (strncmp(argv[a], "report=", 7) == 0) report = strtoull(argv[a] + 7, NULL, 10);
        else { fprintf(stderr, "unknown flag %s\n", argv[a]); return 2; }
    }
    if (L < 2 || L % 2 || L > 64 * NMAX) { fprintf(stderr, "L out of range\n"); return 2; }
    if (split < 1) { fprintf(stderr, "split must be positive\n"); return 2; }
    NW = (L + 63) / 64;
    TOP = (L % 64 == 0) ? ~0ULL : ((1ULL << (L % 64)) - 1);

    Word P;
    memset(&P, 0, sizeof P);
    for (int t = 1; t < L; t += 2) P.w[t / 64] |= 1ULL << (t % 64);

    start = omp_get_wtime();
    g_nodes = 1; g_visited = 1; g_depth = 0; next_report = report; /* the root (P, P), with s = 2 */
    #pragma omp parallel
    #pragma omp single
    walk(P, P, 2, 0);
    printf("nodes %llu leaves %llu depth %d visited %llu stopped %d seconds %.3f\n", g_nodes, g_leaves, g_depth,
           g_visited, cut, omp_get_wtime() - start);
    return 0;
}
