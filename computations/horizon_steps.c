/* The trees of the recursion on black cells for Q01 and for its gap form, and the seed prefixes of the kit's GE2, by
   depth-first search (computations/horizon_steps.py runs it).

   A start is packed into y, bit j = depth j + 1 of the zero-boundary left half, one step is
   F(y) = (y >> 1) ^ (y | (y << 1)), and the trace of y is c_t = bit 0 of F^t(y). d(y) is the number of trace bits an
   acceptor takes before it first rejects one:
     k    the set K of the kit's Q01: c_t black at every even t, so d(y) is the first white even step
          (few_black.first_white);
     gap  the kit's SurvivesTo: c_0 white, c_t black at every odd t, and the even steps from 2 on through the gate of
          gap_mass.GATE (gap_mass.gap_len).
   The tree has the root 0, and the children of a node y, whose black cells lie below bit `next`, are y + 2^b for
   next <= b <= d(y) (few_black.tree_nodes, gap_mass.tree_nodes). H(M) is one more than the largest d over the nodes
   with at most M black cells. The excess of a node y with top bit b is d(y) - b - 1.

   The seed prefixes of GE2: a seed prefix y_0 .. y_(n-1) fixes c_0 .. c_(n-1), and for n = 2m it is a GE2 prefix when
   the kit's `GE2 (tr y) m` holds (`Rule30PeriodTwoWidth13`: `GValid`, c_0 white, c_t black at odd t, no two white
   even steps in a row; and `E2Run`, the gap automaton `delta` with m = 1 from the state 10, fed the white even steps
   of t = 1 .. n - 1). The search extends a prefix by both values of the next bit and gets the next trace bit from the
   antidiagonal A_n (bit s is bit n - s of F^s(y)), with A_(n+1)[k] = y_(n+1) ^ XOR_(s < k) (A_n[s] | A_(n-1)[s]).

   Usage: horizon_steps k MAXM      "M m H nodes E" for m = 0 .. MAXM: H(m), the nodes with m black cells, and their
                                    largest excess (-1 at m = 0); then "X m e count" for every excess e at m >= 1
          horizon_steps gap MAXM    "M m H nodes" for m = 0 .. MAXM
          horizon_steps ge2 LENGTH  "G n count least" for every even n <= LENGTH: the GE2 prefixes of length n and
                                    their least weight (-1 if there is none)
   Before its results each mode prints lines "P p", p the thousandths of the search done so far, where a node passes
   its share of the search to its children in equal parts. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define WORDS 4    /* 256 bits */
#define CAP 250    /* the trace bits read; a node that is not rejected by then stops the search */
#define MAXM 120   /* the most black cells of a tree */

typedef struct {
  uint64_t w[WORDS];
} row;

static void step(row *y) {
  uint64_t out[WORDS];
  for (int i = 0; i < WORDS; i++) {
    uint64_t x = y->w[i];
    uint64_t up = i + 1 < WORDS ? y->w[i + 1] : 0;
    uint64_t down = i > 0 ? y->w[i - 1] : 0;
    out[i] = ((x >> 1) | (up << 63)) ^ (x | ((x << 1) | (down >> 63)));
  }
  memcpy(y->w, out, sizeof out);
}

/* The share of the search done so far, and the thousandths of it printed. */
static double done;
static int shown;

static void advance(double share) {
  done += share;
  if ((int)(done * 1000) > shown) {
    shown = (int)(done * 1000);
    printf("P %d\n", shown);
    fflush(stdout);
  }
}

static void stop(const char *why) {
  fprintf(stderr, "%s\n", why);
  exit(1);
}

/* The first white even step of y (the set K). */
static int death_k(const row *start) {
  row y = *start;
  for (int t = 0; t < CAP; t++) {
    if (t % 2 == 0 && !(y.w[0] & 1)) return t;
    step(&y);
  }
  stop("a node keeps depth 1 black to the cap");
  return CAP;
}

/* The gate of the kit's SurvivesTo: the next age after a symbol at an even step, or -1 to reject. */
static int gate(int age, int white) {
  if (age == 0 || age == 1 || age == 3) return white ? -1 : age + 1;
  if (age == 2) return white ? 0 : 3;
  return white ? 0 : -1; /* age 4 */
}

/* The number of trace bits the gap acceptor takes before it first rejects one. */
static int death_gap(const row *start) {
  row y = *start;
  int age = 0;
  for (int t = 0; t < CAP; t++) {
    int black = (int)(y.w[0] & 1);
    if (t == 0) {
      if (black) return 0;
    } else if (t % 2 == 1) {
      if (!black) return t;
    } else {
      age = gate(age, !black);
      if (age < 0) return t;
    }
    step(&y);
  }
  stop("a node passes the gap acceptor to the cap");
  return CAP;
}

static int gap_mode, max_black;
static long long nodes[MAXM + 1];
static int best[MAXM + 1], top_excess[MAXM + 1];
static long long excess[MAXM + 1][CAP + 2]; /* excess[m][e + 1] */

static void walk(row *y, int black, int next, double share) {
  int d = gap_mode ? death_gap(y) : death_k(y);
  nodes[black]++;
  if (d > best[black]) best[black] = d;
  if (black > 0) {
    int e = d - next; /* next is the top bit plus one */
    excess[black][e + 1]++;
    if (e > top_excess[black]) top_excess[black] = e;
  }
  if (black == max_black || d < next) {
    advance(share);
    return;
  }
  for (int b = next; b <= d; b++) {
    y->w[b >> 6] |= 1ULL << (b & 63);
    walk(y, black + 1, b + 1, share / (d - next + 1));
    y->w[b >> 6] &= ~(1ULL << (b & 63));
  }
}

static void trees(void) {
  for (int m = 0; m <= max_black; m++) best[m] = top_excess[m] = -1;
  row y;
  memset(&y, 0, sizeof y);
  walk(&y, 0, 0, 1.0);
  int horizon = 0;
  for (int m = 0; m <= max_black; m++) {
    if (best[m] + 1 > horizon) horizon = best[m] + 1;
    if (gap_mode)
      printf("M %d %d %lld\n", m, horizon, nodes[m]);
    else
      printf("M %d %d %lld %d\n", m, horizon, nodes[m], top_excess[m]);
  }
  if (!gap_mode)
    for (int m = 1; m <= max_black; m++)
      for (int e = -1; e <= top_excess[m]; e++)
        if (excess[m][e + 1]) printf("X %d %d %lld\n", m, e, excess[m][e + 1]);
}

/* The gap automaton of `Rule30PeriodTwoWidth13.delta` with m = 1: the next state after the kick k (a white even
   step), or -1 for none. */
static int delta(int q, int k) {
  static const int pairs[9][2] = {{2, 2}, {2, 4}, {2, 5}, {3, 3}, {3, 5}, {4, 5}, {5, 2}, {5, 3}, {5, 5}};
  if (q < 10) return k ? 10 : (q < 9 ? q + 1 : -1);
  if (q >= 60) return -1;
  int s = (q - 10) % 10, before = (q - 10) / 10;
  if (!k) return s < 9 ? q + 1 : -1;
  if (s % 2 != 1 || s < 3) return -1;
  int g = (s + 1) / 2;
  if (g < 2 || g > 5) return -1;
  int ok = before == 0;
  for (int i = 0; i < 9; i++)
    if (pairs[i][0] == before + 1 && pairs[i][1] == g) ok = 1;
  return ok ? 10 + 10 * (g - 1) : -1;
}

static uint64_t low_mask(int k) { return k >= 64 ? ~0ULL : (k <= 0 ? 0ULL : (1ULL << k) - 1); }

static int length;
static uint64_t anti[CAP + 2][WORDS]; /* anti[n + 1] = A_n, anti[0] = 0 */
static long long count_at[CAP + 1];
static int least_at[CAP + 1];

/* The prefix of length n + 1 is a GE2 prefix so far: the last even step was white (white_before), the automaton is in
   state q, and the prefix has `weight` black cells. */
static void grow(int n, int white_before, int q, int weight, double share) {
  int len = n + 1;
  if (len % 2 == 0) {
    count_at[len]++;
    if (least_at[len] < 0 || weight < least_at[len]) least_at[len] = weight;
  }
  if (len >= length) {
    advance(share);
    return;
  }
  int pos = n + 1;
  uint64_t parity = 0;
  for (int i = 0; i < WORDS; i++)
    parity ^= (uint64_t)(__builtin_popcountll((anti[n + 1][i] | anti[n][i]) & low_mask(n + 1 - 64 * i)) & 1);
  for (int bit = 0; bit <= 1; bit++) {
    int c = (int)parity ^ bit, white = white_before, nq;
    if (pos % 2 == 1) {
      nq = c ? delta(q, 0) : -1;
    } else {
      nq = !c && white_before ? -1 : delta(q, !c);
      white = !c;
    }
    if (nq < 0) {
      advance(share / 2);
      continue;
    }
    uint64_t carry = 0;
    for (int i = 0; i < WORDS; i++) {
      uint64_t o = (anti[n + 1][i] | anti[n][i]) & low_mask(n + 1 - 64 * i);
      uint64_t x = o;
      x ^= x << 1;
      x ^= x << 2;
      x ^= x << 4;
      x ^= x << 8;
      x ^= x << 16;
      x ^= x << 32;
      uint64_t v = (x << 1) ^ (carry ? ~0ULL : 0ULL);
      carry ^= (uint64_t)(__builtin_popcountll(o) & 1);
      if (bit) v = ~v;
      anti[n + 2][i] = v & low_mask(n + 2 - 64 * i);
    }
    grow(n + 1, white, nq, weight + bit, share / 2);
  }
}

int main(int argc, char **argv) {
  if (argc != 3) stop("usage: horizon_steps k|gap MAXM, or horizon_steps ge2 LENGTH");
  int value = atoi(argv[2]);
  if (!strcmp(argv[1], "k") || !strcmp(argv[1], "gap")) {
    if (value < 0 || value > MAXM) stop("MAXM out of range");
    gap_mode = !strcmp(argv[1], "gap");
    max_black = value;
    trees();
  } else if (!strcmp(argv[1], "ge2")) {
    if (value < 1 || value > CAP) stop("LENGTH out of range");
    length = value;
    for (int n = 0; n <= CAP; n++) least_at[n] = -1;
    /* length 1: c_0 = y_0 must be white; the automaton starts in the state 10 */
    grow(0, 1, 10, 0, 1.0);
    for (int n = 2; n <= length; n += 2) printf("G %d %lld %d\n", n, count_at[n], least_at[n]);
  } else {
    stop("the first argument is k, gap or ge2");
  }
  return 0;
}
