/* The longest white runs of the sideways columns over a class of columns, for computations/gap_slope.py.

A column y, column -1 of a zero-boundary left half, is black at every even time, and at the odd times 2s + 1 its
complement u(s) = !y(2s + 1) is read by a finite automaton given on the command line: the gap law, a refinement of it,
or no law. The sideways columns are col_0 = 0, col_1 = y and col_{j+1}(t) = col_j(t + 1) ^ (col_j(t) | col_{j-1}(t))
(the kit's `recon`), and col_k(t) reads y on [t, t + k). For every window y[a, a + n) that the class allows, the program
finds the white run of col_{n+1} that starts at a. A white cell col_{n+1}(a + i) forces y(a + n + i), so the run is the
number of forced values that the class accepts one after the other, and L_{n+1}, the longest white run of col_{n+1}
over the class, is the largest run over the windows of length n.

The window is kept as two anti-diagonals D_m(j) = col_j(a + m - j), j = 1 .. m, for m = n - 1 and n, as bits j - 1 of
four 64-bit words. With B_m(j) = D_m(j) | D_{m-1}(j - 1) (and D_{m-1}(0) = col_0 = 0), the recursion gives
D_{m+1}(1) = y(a + m) and D_{m+1}(j + 1) = D_{m+1}(j) ^ B_m(j), so D_{m+1}(j + 1) = y(a + m) ^ B_m(1) ^ ... ^ B_m(j),
and col_{m+1}(a) = D_{m+1}(m + 1) = y(a + m) ^ parity(B_m(1 .. m)). Along a run of col_{n+1} only the columns up to
n + 1 matter, so the diagonals are cut to n + 1 bits and B to n bits; the forced value at step i is the parity of B.

    usage: gap_slope nmax cap phases states start next_0_0 next_0_1 next_1_0 next_1_1 ...

nmax is the longest window, at most 254, so the deepest column is k = nmax + 1. A run is followed for at most cap
steps and reported as cap when it gets there. phases is 2 for the windows that start at an even or an odd time and 1 for
those that start at an even time. The automaton has the states 0 .. states - 1 and the start state start, and
next_s_u is its state after reading u in the state s, or -1 where the class stops. While it searches, the program
prints lines "p m", m being the thousandths of the search done (each window splits its share evenly among the windows
one longer that the class allows). At the end it prints for each k = 2 .. nmax + 1 a line
"k windows longest attaining phase window": the number of windows of length k - 1, L_k, the number of windows that
attain it, and the first of them in the order of the search, as the parity of its first time and its values y(a),
y(a + 1), ... as the digits 0 and 1.
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define WORDS 4
#define MAXN (64 * WORDS - 2)

typedef struct { uint64_t w[WORDS]; } Bits;

static int nmax, phases, states, start;
static long cap;
static int *next_state;  /* next_state[2 * s + u] */
static long windows[MAXN + 2], longest[MAXN + 2], attaining[MAXN + 2];
static int example_phase[MAXN + 2];
static char example[MAXN + 2][MAXN + 2];
static char window[MAXN + 2];
static double done;   /* the share of the search done */
static int reported;  /* the thousandths reported */

/* The class at time a + m of a window that starts at an even (phase 0) or odd (phase 1) time: an even time must be
   black, and an odd time steps the automaton with u = !y. Returns the next state, or -1. */
static int accept(int state, int phase, int m, int y) {
    if (((phase + m) & 1) == 0) return y ? state : -1;
    return next_state[2 * state + !y];
}

/* Keep bits 0 .. len - 1. */
static void cut(Bits *x, int len) {
    for (int i = 0; i < WORDS; i++) {
        int low = 64 * i;
        if (low >= len) x->w[i] = 0;
        else if (len - low < 64) x->w[i] &= (1ULL << (len - low)) - 1;
    }
}

/* B(j) = D_m(j) | D_{m-1}(j - 1) for j = 1 .. len, at bits j - 1. */
static Bits make_b(const Bits *d, const Bits *before, int len) {
    Bits b;
    for (int i = 0; i < WORDS; i++) b.w[i] = d->w[i] | (before->w[i] << 1) | (i ? before->w[i - 1] >> 63 : 0);
    cut(&b, len);
    return b;
}

static int parity(const Bits *b) {
    uint64_t x = 0;
    for (int i = 0; i < WORDS; i++) x ^= b->w[i];
    return __builtin_parityll(x);
}

/* D_{m+1}(j + 1) = y ^ B(1) ^ ... ^ B(j) for j = 0 .. len - 1, at bits j. */
static Bits make_d(const Bits *b, int y, int len) {
    Bits d;
    uint64_t carry = 0;  /* the parity of the bits of B in the words before */
    for (int i = 0; i < WORDS; i++) {
        uint64_t x = b->w[i];  /* prefix parities within the word, then the words before */
        x ^= x << 1; x ^= x << 2; x ^= x << 4; x ^= x << 8; x ^= x << 16; x ^= x << 32;
        x ^= carry ? ~0ULL : 0;
        d.w[i] = x;
        carry = x >> 63;
    }
    for (int i = WORDS - 1; i >= 0; i--) d.w[i] = (d.w[i] << 1) | (i ? d.w[i - 1] >> 63 : 0);
    if (y)
        for (int i = 0; i < WORDS; i++) d.w[i] = ~d.w[i];
    cut(&d, len);
    return d;
}

/* The white run of col_{n+1} from the start of a window of length n whose class state after it is `state`. */
static long run(int n, Bits d, Bits before, int state, int phase) {
    long steps = 0;
    for (int m = n;; m++) {
        Bits b = make_b(&d, &before, n);
        int forced = parity(&b);  /* the value of y(a + m) that keeps col_{n+1}(a + m - n) white */
        state = accept(state, phase, m, forced);
        if (state < 0 || steps == cap) return steps;
        steps++;
        before = d;
        d = make_d(&b, forced, n + 1);
    }
}

static void report(double share) {
    done += share;
    int m = (int)(1000 * done);
    if (m > reported) {
        reported = m;
        printf("p %d\n", m);
        fflush(stdout);
    }
}

static void search(int n, const Bits *d, const Bits *before, int state, int phase, double share) {
    windows[n]++;
    long r = run(n, *d, *before, state, phase);
    int k = n + 1;
    if (r > longest[k]) {
        longest[k] = r;
        attaining[k] = 0;
        example_phase[k] = phase;
        memcpy(example[k], window, n);
        example[k][n] = 0;
    }
    if (r == longest[k]) attaining[k]++;
    int allowed[2], count = 0;
    for (int y = 0; y <= 1 && n < nmax; y++) {
        allowed[y] = accept(state, phase, n, y);
        count += allowed[y] >= 0;
    }
    if (count == 0) {
        report(share);
        return;
    }
    Bits b = make_b(d, before, n);
    for (int y = 0; y <= 1; y++) {
        if (allowed[y] < 0) continue;
        Bits grown = make_d(&b, y, n + 1);
        window[n] = '0' + y;
        search(n + 1, &grown, d, allowed[y], phase, share / count);
    }
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: %s nmax cap phases states start next...\n", argv[0]);
        return 2;
    }
    nmax = atoi(argv[1]);
    cap = atol(argv[2]);
    phases = atoi(argv[3]);
    states = atoi(argv[4]);
    start = atoi(argv[5]);
    if (nmax < 1 || nmax > MAXN || cap < 1 || phases < 1 || phases > 2 || states < 1 || start < 0 ||
        start >= states || argc != 6 + 2 * states) {
        fprintf(stderr, "bad arguments\n");
        return 2;
    }
    next_state = malloc(2 * states * sizeof(int));
    for (int i = 0; i < 2 * states; i++) {
        next_state[i] = atoi(argv[6 + i]);
        if (next_state[i] < -1 || next_state[i] >= states) {
            fprintf(stderr, "bad state\n");
            return 2;
        }
    }
    for (int k = 0; k < MAXN + 2; k++) longest[k] = -1;
    Bits empty;
    memset(&empty, 0, sizeof empty);
    int roots = 0;
    for (int phase = 0; phase < phases; phase++)
        for (int y = 0; y <= 1; y++) roots += accept(start, phase, 0, y) >= 0;
    for (int phase = 0; phase < phases; phase++)
        for (int y = 0; y <= 1; y++) {
            int s = accept(start, phase, 0, y);
            if (s < 0) continue;
            Bits d = empty;
            d.w[0] = y;  /* D_1(1) = col_1(a) = y(a), and D_0 is empty */
            window[0] = '0' + y;
            search(1, &d, &empty, s, phase, 1.0 / roots);
        }
    for (int k = 2; k <= nmax + 1; k++)
        printf("%d %ld %ld %ld %d %s\n", k, windows[k - 1], longest[k], attaining[k], example_phase[k], example[k]);
    return 0;
}
