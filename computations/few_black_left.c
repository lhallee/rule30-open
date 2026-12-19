/* The few-black trees of the left-half statements of periods three and four, and of LeftLatch, for
 * computations/few_black_left.py.
 *
 *   few_black_left p drv ones zeros phi max_black cap          a statement
 *   few_black_left p 0 0 0 phi max_black cap block             LeftLatch of a block (bit q of `block` is phase q)
 *
 * A start y packs the left half: bit j is the cell at depth j + 1. One step at the phase q = (phi + t) % p is
 * y -> (y >> 1) ^ (y | (y << 1) | drv_q), with drv_q bit q of `drv`, and column -1 at step t is bit 0 of the row. A
 * statement breaks at the first step at which bit 0 is 0 at a phase of `ones` or 1 at a phase of `zeros`.
 *
 * LeftLatch (Rule30Open/Columns/LeftLatch.lean, the kicked half of Rule30Open/Columns/FewBlackLatch.lean): the half
 * follows held, with cell 0 flipped when the block reads 1 at the step and the next; at a 1 of the block, bit 0 must
 * be the negation of the next value of the block; at a 0, the cell right of the center is shown as the next value
 * xor bit 0; a black cell right of the center forces it to the negation of the block at the next step. Where nothing
 * forces it, it is taken white (the greedy checker `lf` of FewBlackLatch.lean).
 *
 * d(y) is the first break below `cap`. The children of y (whose black cells lie below bit n) are y + 2^b for
 * n <= b <= d(y), and the tree of M holds the starts with at most M black cells. For M = 0 .. max_black the program
 * prints one line: M, H(M) = 1 + the largest d over the tree of M, the nodes with exactly M black cells, the nodes of
 * the tree of M, its simulated steps (d + 1 per node), and a start attaining H(M) in hex. It exits with status 2 when
 * some start keeps the statement through step cap - 1. Rows hold 256 bits, masked to the bits 0 .. cap, which is
 * exact: bit 0 at step t reads only the bits 0 .. t of the start.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W64 4
#define MAXM 64

typedef struct {
  uint64_t w[W64];
} row_t;

static int P, PHI, CAP, MAXB;
static unsigned DRV, ONES, ZEROS;
static int LATCH = 0;
static unsigned BLOCK = 0;

static long long count[MAXM + 1];  /* nodes with exactly m black cells */
static long long steps[MAXM + 1];  /* their simulated steps */
static int best[MAXM + 1];         /* the largest d among them */
static row_t best_row[MAXM + 1];   /* a start attaining it */

static void row_step(row_t *y, int c) {
  row_t r = *y, o;
  for (int i = 0; i < W64; i++) {
    uint64_t down = (r.w[i] >> 1) | (i + 1 < W64 ? r.w[i + 1] << 63 : 0);
    uint64_t up = (r.w[i] << 1) | (i > 0 ? r.w[i - 1] >> 63 : 0);
    o.w[i] = down ^ (r.w[i] | up | (i == 0 ? (uint64_t)c : 0));
  }
  int keep = CAP + 1;
  for (int i = 0; i < W64; i++) {
    int lo = i * 64;
    if (keep <= lo) o.w[i] = 0;
    else if (keep < lo + 64) o.w[i] &= (1ULL << (keep - lo)) - 1;
  }
  *y = o;
}

/* The first break of the start y below CAP, or CAP. */
static int first_break(const row_t *start) {
  row_t y = *start;
  int q = PHI % P;
  int forced = -1; /* the value of the cell right of the center forced by its latch, or -1 */
  for (int t = 0; t < CAP; t++) {
    int bit = (int)(y.w[0] & 1ULL);
    int c;
    if (!LATCH) {
      if (!bit && ((ONES >> q) & 1)) return t;
      if (bit && ((ZEROS >> q) & 1)) return t;
      c = (DRV >> q) & 1;
    } else {
      int bt = (BLOCK >> q) & 1;
      int bn = (BLOCK >> ((q + 1) % P)) & 1;
      int a;
      if (bt) {
        if (bit != !bn) return t;
        a = forced >= 0 ? forced : 0;
      } else {
        a = bn ^ bit;
        if (forced >= 0 && a != forced) return t;
      }
      forced = a ? !bt : -1;
      c = bt && bn;
    }
    row_step(&y, c);
    q = q + 1 == P ? 0 : q + 1;
  }
  return CAP;
}

static int bit_length(const row_t *y) {
  for (int i = W64 - 1; i >= 0; i--)
    if (y->w[i]) return i * 64 + 64 - __builtin_clzll(y->w[i]);
  return 0;
}

static void print_hex(FILE *f, const row_t *y) {
  int started = 0;
  fprintf(f, "0x");
  for (int i = W64 - 1; i >= 0; i--) {
    if (!started) {
      if (y->w[i] || i == 0) {
        fprintf(f, "%llx", (unsigned long long)y->w[i]);
        started = 1;
      }
    } else {
      fprintf(f, "%016llx", (unsigned long long)y->w[i]);
    }
  }
}

static void walk(row_t y, int m) {
  int d = first_break(&y);
  if (d >= CAP) {
    fprintf(stderr, "a start with %d black cells keeps the statement to step %d: ", m, CAP);
    print_hex(stderr, &y);
    fprintf(stderr, "\n");
    exit(2);
  }
  count[m]++;
  steps[m] += d + 1;
  if (d > best[m]) {
    best[m] = d;
    best_row[m] = y;
  }
  if (m < MAXB) {
    for (int b = bit_length(&y); b <= d; b++) {
      row_t child = y;
      child.w[b / 64] |= 1ULL << (b % 64);
      walk(child, m + 1);
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 8) {
    fprintf(stderr, "usage: few_black_left p drv ones zeros phi max_black cap [block]\n");
    return 1;
  }
  P = atoi(argv[1]);
  DRV = (unsigned)strtoul(argv[2], 0, 0);
  ONES = (unsigned)strtoul(argv[3], 0, 0);
  ZEROS = (unsigned)strtoul(argv[4], 0, 0);
  PHI = atoi(argv[5]);
  MAXB = atoi(argv[6]);
  CAP = atoi(argv[7]);
  if (argc >= 9) {
    LATCH = 1;
    BLOCK = (unsigned)strtoul(argv[8], 0, 0);
  }
  if (P < 1 || MAXB < 0 || MAXB > MAXM || CAP < 1 || CAP + 1 > W64 * 64 - 2) {
    fprintf(stderr, "bad arguments\n");
    return 1;
  }
  for (int m = 0; m <= MAXM; m++) {
    count[m] = 0;
    steps[m] = 0;
    best[m] = -1;
    memset(&best_row[m], 0, sizeof(row_t));
  }
  row_t zero;
  memset(&zero, 0, sizeof zero);
  walk(zero, 0);
  int h = -1;
  row_t witness;
  memset(&witness, 0, sizeof witness);
  long long nodes = 0, work = 0;
  for (int m = 0; m <= MAXB; m++) {
    if (best[m] > h) {
      h = best[m];
      witness = best_row[m];
    }
    nodes += count[m];
    work += steps[m];
    printf("%d %d %lld %lld %lld ", m, h + 1, count[m], nodes, work);
    print_hex(stdout, &witness);
    printf("\n");
  }
  return 0;
}
