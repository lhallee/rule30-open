/* Fronts through the aligned (6, 0) ether beside 0001 (computations/ether_crossing.py runs it).

   A right half driven by 0001 (column 0 black exactly at phase 3, the phase t mod 4) carries the kit's ether with
   alignment (6, 0) when column p reads ether column 6 + p at every phase; columns 1, 2, 3 are then B1, B2, B3, and
   column 1 reads 0011 on every block. A defect is column 1 black at phase 1, which the ether never shows.

   bfs W PHASE REAL: the window of columns 1 .. W starts as the ether at PHASE, column W + 1 is free at every step,
   and column 1 is kept in the skeleton language (white at phase 0, black at phases 2 and 3; every half that starts
   in the ether keeps it, by SkeletonLock). A breadth-first search finds the least number of steps to a defect.
   REAL = 1 adds the one condition the rule puts on column W + 1 alone: if it is black at t, at t + 1 it is the
   complement of column W at t. Prints "B depth visited", depth -1 when no defect is reachable.
   path W PHASE: the same search (REAL = 0) with its witness, one line "R t phase window input" per step, the window
   as a decimal integer (column x at bit x - 1) and the free cell that led to it (-1 at the start).
   real D K SAMPLES TMAX SEED TARGET: real finite halves, the ether on columns 1 .. D at time 0 (phase 0), random cells
   on columns D + 1 .. D + K, white beyond, each run until its first defect or TMAX steps. Prints "H crossed min mean
   max" over the halves with a defect, "M column count", the least column the difference from the ether reached in
   the halves without one, and "E L(0) .. L(TARGET)" for each half whose first defect comes at step TARGET, L(t) the
   left edge of its difference from the ether. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *ETHER[7] = {"0011", "0110", "1101", "0101", "0011", "0001", "0001"};

static int ether(int column, int phase) { return ETHER[((column % 7) + 7) % 7][((phase % 4) + 4) % 4] - '0'; }

static void *must(void *p) {
  if (!p) { fprintf(stderr, "out of memory\n"); exit(1); }
  return p;
}

/* ---- the search with a free column ---- */

static int W;

static inline uint64_t step(uint64_t s, int phase, int x) {
  uint64_t left = (s << 1) | (uint64_t)(phase == 3);
  uint64_t right = (s >> 1) | ((uint64_t)x << (W - 1));
  return (left ^ (s | right)) & ((1ULL << W) - 1);
}

static inline int skeleton_ok(uint64_t s, int phase) { return phase == 1 || (int)(s & 1) == (phase != 0); }

static uint64_t ether_window(int phase) {
  uint64_t s = 0;
  for (int p = 1; p <= W; p++)
    if (ether(6 + p, phase)) s |= 1ULL << (p - 1);
  return s;
}

/* A state is window << 4 | phase << 2 | memory, memory = (column W at the last step) << 1 | (the last free cell) when
   REAL, else 0. States are kept in the order found, with an open-addressing index. */
static uint64_t *STATE;
static uint32_t *PARENT, *SLOT;
static size_t COUNT, CAP, SLOTS;

static inline uint64_t mix(uint64_t k) {
  k ^= k >> 33; k *= 0xff51afd7ed558ccdULL; k ^= k >> 33; k *= 0xc4ceb9fe1a85ec53ULL; k ^= k >> 33;
  return k;
}

static void grow(void) {
  CAP *= 2;
  STATE = must(realloc(STATE, CAP * sizeof(uint64_t)));
  PARENT = must(realloc(PARENT, CAP * sizeof(uint32_t)));
  if (2 * CAP > SLOTS) { /* at most half the slots are used */
    free(SLOT);
    SLOTS = 2 * CAP;
    SLOT = must(calloc(SLOTS, sizeof(uint32_t)));
    for (size_t i = 0; i < COUNT; i++) {
      size_t h = mix(STATE[i]) & (SLOTS - 1);
      while (SLOT[h]) h = (h + 1) & (SLOTS - 1);
      SLOT[h] = (uint32_t)(i + 1);
    }
  }
}

/* Adds the state if new; returns its index, or -1 if it was there. */
static int64_t add(uint64_t key, uint32_t parent) {
  size_t h = mix(key) & (SLOTS - 1);
  while (SLOT[h]) {
    if (STATE[SLOT[h] - 1] == key) return -1;
    h = (h + 1) & (SLOTS - 1);
  }
  if (COUNT == CAP) {
    grow();
    h = mix(key) & (SLOTS - 1);
    while (SLOT[h]) h = (h + 1) & (SLOTS - 1);
  }
  STATE[COUNT] = key;
  PARENT[COUNT] = parent;
  SLOT[h] = (uint32_t)(COUNT + 1);
  return (int64_t)COUNT++;
}

/* The breadth-first search; returns the index of the first defect state, or -1, with its depth in *depth. */
static int64_t search(int phase0, int real, long *depth) {
  CAP = 1 << 16; SLOTS = 2 * CAP; COUNT = 0;
  STATE = must(malloc(CAP * sizeof(uint64_t)));
  PARENT = must(malloc(CAP * sizeof(uint32_t)));
  SLOT = must(calloc(SLOTS, sizeof(uint32_t)));
  add(ether_window(phase0) << 4 | (uint64_t)phase0 << 2, UINT32_MAX);
  size_t lo = 0, hi = 1;
  for (*depth = 1; lo < hi; (*depth)++) {
    for (size_t i = lo; i < hi; i++) {
      uint64_t key = STATE[i], s = key >> 4;
      int phase = (int)(key >> 2) & 3, memory = (int)key & 3, next = (phase + 1) & 3;
      for (int x = 0; x < 2; x++) {
        if (real && (memory & 1) && x == ((memory >> 1) & 1)) continue; /* a black free cell forces the next one */
        uint64_t t = step(s, phase, x);
        if (!skeleton_ok(t, next)) continue;
        int remember = real ? (int)((s >> (W - 1)) & 1) << 1 | x : 0;
        int64_t j = add(t << 4 | (uint64_t)next << 2 | (uint64_t)remember, (uint32_t)i);
        if (j >= 0 && next == 1 && (t & 1)) return j;
      }
    }
    lo = hi;
    hi = COUNT;
  }
  *depth = -1;
  return -1;
}

/* ---- real finite halves ---- */

#define WORDS 64 /* a row of 4096 cells, column p at bit p, column 0 the drive */

static uint64_t RNG;
static uint64_t rnd(void) { RNG ^= RNG << 13; RNG ^= RNG >> 7; RNG ^= RNG << 17; return RNG; }

static void row_step(uint64_t *r, int t) {
  uint64_t n[WORDS];
  for (int i = 0; i < WORDS; i++) {
    uint64_t left = (r[i] << 1) | (i ? r[i - 1] >> 63 : 0);
    uint64_t right = (r[i] >> 1) | (i + 1 < WORDS ? r[i + 1] << 63 : 0);
    n[i] = left ^ (r[i] | right);
  }
  n[0] = (n[0] & ~1ULL) | (uint64_t)((t + 1) % 4 == 3);
  memcpy(r, n, sizeof n);
}

static inline int cell(const uint64_t *r, int p) { return (int)((r[p >> 6] >> (p & 63)) & 1); }

static void real(int D, int K, long samples, int tmax, long seed, int target) {
  RNG = (uint64_t)seed * 2654435761ULL + 1;
  long crossed = 0, park[4096] = {0};
  long first_min = -1, first_max = -1;
  double first_sum = 0;
  int *edge = must(malloc((size_t)(tmax + 2) * sizeof(int)));
  if (D + K + tmax + 2 > WORDS * 64) { fprintf(stderr, "too wide\n"); exit(2); }
  for (long n = 0; n < samples; n++) {
    uint64_t r[WORDS];
    memset(r, 0, sizeof r);
    for (int p = 0; p <= D; p++) if (ether(6 + p, 0)) r[p >> 6] |= 1ULL << (p & 63);
    for (int p = D + 1; p <= D + K; p++) if (rnd() & 1) r[p >> 6] |= 1ULL << (p & 63);
    int least = D + 1, first = -1;
    for (int t = 0; t < tmax; t++) {
      int left = -1;
      for (int p = 1; p <= D + K + t + 1; p++)
        if (cell(r, p) != ether(6 + p, t)) { left = p; break; }
      edge[t] = left;
      if (left > 0 && left < least) least = left;
      if (t % 4 == 1 && cell(r, 1)) { first = t; break; }
      row_step(r, t);
    }
    if (first >= 0) {
      crossed++;
      if (first_min < 0 || first < first_min) first_min = first;
      if (first > first_max) first_max = first;
      first_sum += first;
      if (first == target) {
        printf("E");
        for (int t = 0; t <= target; t++) printf(" %d", edge[t]);
        printf("\n");
      }
    } else {
      park[least]++;
    }
  }
  printf("H %ld %ld %.3f %ld\n", crossed, first_min, crossed ? first_sum / crossed : 0.0, first_max);
  for (int p = 0; p < 4096; p++) if (park[p]) printf("M %d %ld\n", p, park[p]);
  free(edge);
}

int main(int argc, char **argv) {
  if (argc >= 5 && strcmp(argv[1], "bfs") == 0) {
    W = atoi(argv[2]);
    if (W < 2 || W > 58) { fprintf(stderr, "the width must be 2 to 58\n"); return 2; }
    long depth;
    search(atoi(argv[3]), atoi(argv[4]), &depth);
    printf("B %ld %zu\n", depth, COUNT);
  } else if (argc >= 4 && strcmp(argv[1], "path") == 0) {
    W = atoi(argv[2]);
    if (W < 2 || W > 58) { fprintf(stderr, "the width must be 2 to 58\n"); return 2; }
    long depth;
    int64_t goal = search(atoi(argv[3]), 0, &depth);
    if (goal < 0) { printf("B -1 %zu\n", COUNT); return 0; }
    size_t length = 0, *chain = must(malloc((size_t)(depth + 2) * sizeof(size_t)));
    for (int64_t i = goal; i >= 0; i = PARENT[i] == UINT32_MAX ? -1 : (int64_t)PARENT[i]) chain[length++] = (size_t)i;
    printf("B %ld %zu\n", depth, COUNT);
    for (size_t k = 0; k < length; k++) {
      uint64_t key = STATE[chain[length - 1 - k]], s = key >> 4;
      int input = -1;
      if (k) { /* the free cell that leads from the state before, 0 when both do */
        uint64_t before = STATE[chain[length - k]] >> 4;
        int phase = (int)(STATE[chain[length - k]] >> 2) & 3;
        input = step(before, phase, 0) == s ? 0 : 1;
      }
      printf("R %zu %d %llu %d\n", k, (int)(key >> 2) & 3, (unsigned long long)s, input);
    }
    free(chain);
  } else if (argc >= 8 && strcmp(argv[1], "real") == 0) {
    real(atoi(argv[2]), atoi(argv[3]), atol(argv[4]), atoi(argv[5]), atol(argv[6]), atoi(argv[7]));
  } else {
    fprintf(stderr, "usage: bfs W PHASE REAL | path W PHASE | real D K SAMPLES TMAX SEED TARGET\n");
    return 2;
  }
  return 0;
}
