/* The strongly connected components of the finite game of computations/game.py, for computations/sparse_remaining.py.

A column repeats the word w of length P, read in time order. The game keeps the K cells right of it, cell x (1 .. K)
as bit x - 1 of a number r, and the phase; node phase * 2^K + r. A move reads the column's cell w[phase] and a free
cell K + 1 (0 or 1): cell x becomes cell x - 1 xor (cell x or cell x + 1), with cell 0 the column's cell, and the phase
advances by one modulo P. The column left of the repeating one is w[phase + 1] xor (w[phase] or cell 1) at the node.

Tarjan's algorithm, run without recursion, finds the components. For each component with a move inside it, which can
hold a play forever, the program finds the phases at which the left column takes both values (each such phase is one
pair of `game.bad_pairs`), the cyclic period d (the gcd of level(u) + 1 - level(v) over the moves u -> v inside it, the
levels by a breadth-first search inside it from one node, as `game.component_periods`), whether the left column takes
both values in one cyclic class (level mod d), and, when asked, whether Jen's theorem on a farther column closes it, by
the three tests of `game.jen_open`: some cell 1 .. K is a function of the phase on the component; the free cell is a
function of the phase on the moves inside it; or, for some j, the moves inside it read on the phase and cells 1 .. j
are a function of the phase and cells 1 .. j at the start.

    usage: game_components word K jen

word is the block as the digits 0 and 1, K the width, at most 26, and jen 1 to run the tests of Jen's theorem (0 not
to). The program prints one line "c size cycle phases class jen" for each component that can hold a play and shows both
values of the left column at some phase: its number of nodes, its cyclic period, the number of such phases, 1 if the
left column takes both values in one cyclic class (0 if not), and 1 if Jen's theorem closes it (0 if not, -1 if not
asked). It ends with the line "t nodes recurrent pairs": the nodes of the game, the components that can hold a play,
and the pairs of `game.bad_pairs`, the sum of the phases over the lines "c".
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int P, K, do_jen;
static uint8_t *w;                 /* the word, w[i] in {0, 1} */
static uint64_t cells, nodes;      /* 2^K and P * 2^K */
static const uint32_t NONE = 0xFFFFFFFFu;

static uint32_t *order_of, *low, *stack_nodes, *component, *frame_node, *queue;
static int32_t *level;
static uint8_t *on_stack, *frame_child;

static void *grab(size_t bytes) {
    void *p = malloc(bytes);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(1); }
    return p;
}

/* The node after a move from `v` with the free cell `f`. */
static inline uint64_t successor(uint64_t v, int f) {
    uint64_t phase = v >> K, r = v & (cells - 1);
    uint64_t wide = (uint64_t)w[phase] | (r << 1) | ((uint64_t)f << (K + 1));
    uint64_t next = (((wide << 1) ^ (wide | (wide >> 1))) >> 1) & (cells - 1);
    return ((phase + 1) % (uint64_t)P) << K | next;
}

/* The column left of the repeating one at the node `v`. */
static inline int left_column(uint64_t v) {
    uint64_t phase = v >> K;
    return w[(phase + 1) % (uint64_t)P] ^ (w[phase] | (int)(v & 1));
}

static long gcd(long a, long b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { long t = a % b; a = b; b = t; }
    return a;
}

static int compare_keys(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

/* Whether Jen's theorem on a farther column closes the component `id` of the `m` nodes `members`. */
static int jen_closed(const uint32_t *members, long m, uint32_t id) {
    uint8_t *seen = grab((size_t)P * 2);
    for (int j = 0; j < K; j++) {  /* cell j + 1 a function of the phase */
        memset(seen, 0, (size_t)P * 2);
        for (long i = 0; i < m; i++) seen[(members[i] >> K) * 2 + ((members[i] >> j) & 1)] = 1;
        int mixed = 0;
        for (int p = 0; p < P && !mixed; p++) mixed = seen[2 * p] && seen[2 * p + 1];
        if (!mixed) { free(seen); return 1; }
    }
    memset(seen, 0, (size_t)P * 2);  /* the free cell a function of the phase on the moves inside */
    for (long i = 0; i < m; i++)
        for (int f = 0; f < 2; f++)
            if (component[successor(members[i], f)] == id) seen[(members[i] >> K) * 2 + f] = 1;
    int mixed = 0;
    for (int p = 0; p < P && !mixed; p++) mixed = seen[2 * p] && seen[2 * p + 1];
    free(seen);
    if (!mixed) return 1;
    uint64_t *keys = grab((size_t)(2 * m) * sizeof(uint64_t));
    for (int j = 1; j <= K; j++) {  /* the moves inside, read on the phase and cells 1 .. j, a function of the start */
        uint64_t span = (uint64_t)P << j, mask = ((uint64_t)1 << j) - 1;
        long count = 0;
        for (long i = 0; i < m; i++)
            for (int f = 0; f < 2; f++) {
                uint64_t u = successor(members[i], f);
                if (component[u] != id) continue;
                uint64_t v = members[i], start = (v >> K) << j | (v & mask), end = (u >> K) << j | (u & mask);
                keys[count++] = start * span + end;
            }
        qsort(keys, (size_t)count, sizeof(uint64_t), compare_keys);
        int function = 1;
        for (long i = 1; i < count && function; i++)
            function = keys[i] / span != keys[i - 1] / span || keys[i] == keys[i - 1];
        if (function) { free(keys); return 1; }
    }
    free(keys);
    return 0;
}

static long recurrent = 0, pairs = 0;

/* The component `id` of the `m` nodes `members`, just found. */
static void handle(const uint32_t *members, long m, uint32_t id) {
    int inside = 0;
    for (long i = 0; i < m && !inside; i++)
        for (int f = 0; f < 2 && !inside; f++) inside = component[successor(members[i], f)] == id;
    if (!inside) return;
    recurrent++;
    uint8_t *seen = calloc((size_t)P * 2, 1);
    for (long i = 0; i < m; i++) seen[(members[i] >> K) * 2 + left_column(members[i])] = 1;
    long phases = 0;
    for (int p = 0; p < P; p++) phases += seen[2 * p] && seen[2 * p + 1];
    free(seen);
    if (!phases) return;
    pairs += phases;
    for (long i = 0; i < m; i++) level[members[i]] = -1;  /* the levels, by a breadth-first search inside */
    long head = 0, tail = 0;
    level[members[0]] = 0;
    queue[tail++] = members[0];
    while (head < tail) {
        uint32_t v = queue[head++];
        for (int f = 0; f < 2; f++) {
            uint64_t u = successor(v, f);
            if (component[u] == id && level[u] < 0) { level[u] = level[v] + 1; queue[tail++] = (uint32_t)u; }
        }
    }
    if (tail != m) { fprintf(stderr, "the search inside a component missed a node\n"); exit(2); }
    long cycle = 0;
    for (long i = 0; i < m; i++)
        for (int f = 0; f < 2; f++) {
            uint64_t u = successor(members[i], f);
            if (component[u] == id) cycle = gcd(cycle, (long)level[members[i]] + 1 - (long)level[u]);
        }
    uint8_t *classes = calloc((size_t)cycle * 2, 1);
    for (long i = 0; i < m; i++) classes[(level[members[i]] % cycle) * 2 + left_column(members[i])] = 1;
    int by_class = 0;
    for (long c = 0; c < cycle && !by_class; c++) by_class = classes[2 * c] && classes[2 * c + 1];
    free(classes);
    printf("c %ld %ld %ld %d %d\n", m, cycle, phases, by_class, do_jen ? jen_closed(members, m, id) : -1);
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: game_components word K jen\n"); return 1; }
    P = (int)strlen(argv[1]);
    K = atoi(argv[2]);
    do_jen = atoi(argv[3]);
    if (P < 1 || K < 1 || K > 26 || ((uint64_t)P << K) >= NONE) { fprintf(stderr, "bad word or width\n"); return 1; }
    w = grab((size_t)P);
    for (int i = 0; i < P; i++) w[i] = argv[1][i] == '1';
    cells = (uint64_t)1 << K;
    nodes = (uint64_t)P << K;
    order_of = grab(nodes * 4); low = grab(nodes * 4); stack_nodes = grab(nodes * 4); component = grab(nodes * 4);
    frame_node = grab(nodes * 4); queue = grab(nodes * 4); level = grab(nodes * 4);
    on_stack = calloc(nodes, 1); frame_child = grab(nodes);
    if (!on_stack) { fprintf(stderr, "out of memory\n"); return 1; }
    for (uint64_t v = 0; v < nodes; v++) { order_of[v] = NONE; component[v] = NONE; }
    uint32_t counter = 0, components = 0;
    long top = 0;  /* the height of Tarjan's stack of nodes */
    for (uint64_t s = 0; s < nodes; s++) {
        if (order_of[s] != NONE) continue;
        long frames = 0;  /* the depth of the search, which replaces the recursion */
        frame_node[frames] = (uint32_t)s; frame_child[frames] = 0; frames++;
        order_of[s] = low[s] = counter++; stack_nodes[top++] = (uint32_t)s; on_stack[s] = 1;
        while (frames > 0) {
            uint32_t v = frame_node[frames - 1];
            if (frame_child[frames - 1] < 2) {
                uint64_t u = successor(v, frame_child[frames - 1]++);
                if (order_of[u] == NONE) {
                    order_of[u] = low[u] = counter++; stack_nodes[top++] = (uint32_t)u; on_stack[u] = 1;
                    frame_node[frames] = (uint32_t)u; frame_child[frames] = 0; frames++;
                } else if (on_stack[u] && order_of[u] < low[v]) {
                    low[v] = order_of[u];
                }
            } else {
                if (low[v] == order_of[v]) {
                    long start = top;
                    do start--; while (stack_nodes[start] != v);
                    uint32_t id = components++;
                    for (long i = start; i < top; i++) { component[stack_nodes[i]] = id; on_stack[stack_nodes[i]] = 0; }
                    handle(stack_nodes + start, top - start, id);
                    top = start;
                }
                frames--;
                if (frames > 0 && low[v] < low[frame_node[frames - 1]]) low[frame_node[frames - 1]] = low[v];
            }
        }
    }
    printf("t %llu %ld %ld\n", (unsigned long long)nodes, recurrent, pairs);
    return 0;
}
