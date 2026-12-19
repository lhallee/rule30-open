/* backward_entry.c: finite right halves that enter a trap, found backward from the trap's states.

   A right half is the cells 1, 2, ... beside the center, cell 0, which a block drives: at phase q the center is the
   block's cell q.  One step is a_i <- a_(i-1) xor (a_i or a_(i+1)).  A finite half y whose last black cell is m >= 1
   has at most one finite predecessor: a finite x has last black cell m - 1 (one step moves the last black cell one
   cell right), so x_(m-1) = 1, x_i = 0 beyond, and x_(i-1) = y_i xor (x_i or x_(i+1)) for i = m - 1 down to 1 gives the
   rest; it is a predecessor exactly when the center it needs, x_0, is the block's cell at the phase before.

   For each state (label l, window w of K cells) of the trap and each tail tau < 2^T in the cells K + 1 .. K + T, the
   half w + tau * 2^K is in the trap at phase l mod p.  Finite predecessors taken from it, as long as there is one,
   end at a half that has none, its start, k steps back, which is in the trap at step k.  Every finite half that is in
   the trap at some step s with its last black cell plus s at most K + T is passed on the way back from some state and
   tail, so the least last black cell over the starts is the least over those halves.

   Input on stdin: "K n", then n lines "label window" (window in hex, bit i is cell i + 1).
   Usage: backward_entry <block> <T> <threads>        e.g. backward_entry 001 20 2
   Output: "P done n" after each state; then "S last phase steps state tail cells" for each state and tail whose start
   has the least last black cell (the start's cells 1 .. last as 0 and 1, cell 1 first), "H last count" for each last
   black cell of a start with the number of states and tails whose start has it, and "B least". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#define MAXC 512   /* cells of a state and its tail, with room for two cells beyond */
#define KEEP 256   /* states and tails kept per thread at its least last black cell */

typedef struct { int label; unsigned char c[MAXC]; } State;          /* c[j] = cell j, c[0] unused */
typedef struct { int last, phase, steps, state; uint64_t tail; unsigned char c[MAXC]; } Start;

/* The finite predecessor x of y (cells 1..m, y[m] = 1) when the center before is `center`; 1 if it exists. */
static int pred(const unsigned char *y, int m, int center, unsigned char *x) {
    x[m] = 0;
    x[m + 1] = 0;
    x[m - 1] = 1;
    for (int i = m - 1; i >= 1; i--) x[i - 1] = y[i] ^ (x[i] | x[i + 1]);
    return x[0] == center;
}

static int hexval(char ch) { return ch <= '9' ? ch - '0' : (ch | 32) - 'a' + 10; }

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: backward_entry block T threads < states\n"); return 1; }
    const char *block = argv[1];
    int period = (int)strlen(block), T = atoi(argv[2]), threads = atoi(argv[3]);
    int K, n;
    if (scanf("%d %d", &K, &n) != 2 || K < 1 || n < 1) { fprintf(stderr, "bad header\n"); return 2; }
    if (K + T + 2 >= MAXC || T > 40) { fprintf(stderr, "too wide\n"); return 3; }
    State *st = calloc(n, sizeof(State));
    static char hex[MAXC];
    for (int s = 0; s < n; s++) {
        if (scanf("%d %511s", &st[s].label, hex) != 2) { fprintf(stderr, "bad state %d\n", s); return 4; }
        int len = (int)strlen(hex);
        for (int j = 0; j < len; j++) {
            int v = hexval(hex[len - 1 - j]);
            for (int b = 0; b < 4; b++)
                if ((v >> b) & 1) {
                    if (4 * j + b + 1 > K) { fprintf(stderr, "window wider than K\n"); return 5; }
                    st[s].c[4 * j + b + 1] = 1;
                }
        }
    }
    long *hist = calloc(MAXC, sizeof(long));
    int best = MAXC, done = 0, kept = 0;
    Start *found = malloc(sizeof(Start) * KEEP);
#ifdef _OPENMP
    omp_set_num_threads(threads > 0 ? threads : 1);
#endif
    #pragma omp parallel
    {
        long *h = calloc(MAXC, sizeof(long));
        Start *mine = malloc(sizeof(Start) * KEEP);
        int mbest = MAXC, mkept = 0;
        unsigned char *a = malloc(MAXC + 4), *b = malloc(MAXC + 4);
        #pragma omp for schedule(dynamic, 1)
        for (int s = 0; s < n; s++) {
            for (uint64_t tau = 0; tau < (1ULL << T); tau++) {
                memset(a, 0, K + T + 3);
                memcpy(a, st[s].c, K + 1);
                for (int j = 0; j < T; j++) a[K + 1 + j] = (tau >> j) & 1;
                int m = K + T;
                while (m > 0 && !a[m]) m--;
                int q = st[s].label % period, k = 0;
                unsigned char *y = a, *x = b;
                while (m > 0) {
                    int before = (q + period - 1) % period;
                    if (!pred(y, m, block[before] == '1', x)) break;
                    unsigned char *swap = y; y = x; x = swap;
                    m--;  /* the predecessor's last black cell, or 0 for the white half */
                    q = before;
                    k++;
                }
                h[m]++;
                if (m < mbest) { mbest = m; mkept = 0; }
                if (m == mbest && mkept < KEEP) {
                    Start *r = &mine[mkept++];
                    r->last = m; r->phase = q; r->steps = k; r->state = s; r->tail = tau;
                    memcpy(r->c, y, m + 1);
                }
            }
            #pragma omp critical
            {
                done++;
                printf("P %d %d\n", done, n);
                fflush(stdout);
            }
        }
        #pragma omp critical
        {
            for (int j = 0; j < MAXC; j++) hist[j] += h[j];
            if (mbest < best) { best = mbest; kept = 0; }
            if (mbest == best)
                for (int j = 0; j < mkept && kept < KEEP; j++) found[kept++] = mine[j];
        }
        free(h); free(mine); free(a); free(b);
    }
    for (int j = 0; j < kept; j++) {
        Start *r = &found[j];
        printf("S %d %d %d %d %llu ", r->last, r->phase, r->steps, r->state, (unsigned long long)r->tail);
        for (int i = 1; i <= r->last; i++) putchar('0' + r->c[i]);
        if (r->last == 0) putchar('-');
        putchar('\n');
    }
    for (int j = 0; j < MAXC; j++)
        if (hist[j]) printf("H %d %ld\n", j, hist[j]);
    printf("B %d\n", best);
    free(st); free(hist); free(found);
    return 0;
}
