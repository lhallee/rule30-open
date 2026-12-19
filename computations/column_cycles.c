/* The states of the column graph G_L that lie on walks infinite in both directions, for L <= 16.
 *
 * A state is a pair (v, w) of L-bit words, bit t of a word being time t mod L; (v, w) -> (w, x) when x(t + 1) ^ x(t)
 * = (v | w)(t) for every t, which needs |v | w| even and then has two solutions x, complementary. A state with a
 * predecessor (u, v) -> (v, w) has v inside dw, dw(t) = w(t + 1) ^ w(t), since v | u = dw; for each w the v inside
 * dw are indexed by the bits of dw, which gives 3^L + 1 states in all for even L. The program keeps those with a
 * successor among them, then removes, pass after pass, every state with no kept successor or no kept predecessor. What
 * is left is every state on a walk infinite both ways, and so every state on a cycle.
 *
 *     column_cycles L
 *
 * prints "L <L> core <n>" and then one line "S <v> <w>" per state left.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int L;
static uint32_t MASK;

static uint32_t delta(uint32_t w) { return (((w >> 1) | (w << (L - 1))) ^ w) & MASK; } /* bit t: w(t+1) ^ w(t) */

static uint32_t solve(uint32_t r) { /* x(0) = 0, x(t + 1) = x(t) ^ r(t) */
  uint32_t x = 0, b = 0;
  for (int t = 0; t < L - 1; t++) { b ^= (r >> t) & 1; x |= b << (t + 1); }
  return x;
}

static uint32_t extract(uint32_t v, uint32_t m) { /* the bits of v at the set bits of m, packed */
  uint32_t r = 0; int k = 0;
  for (int i = 0; i < L; i++) if ((m >> i) & 1) { r |= ((v >> i) & 1u) << k; k++; }
  return r;
}

static uint32_t deposit(uint32_t r, uint32_t m) { /* the inverse of extract */
  uint32_t v = 0; int k = 0;
  for (int i = 0; i < L; i++) if ((m >> i) & 1) { v |= ((r >> k) & 1u) << i; k++; }
  return v;
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: column_cycles L\n"); return 2; }
  L = atoi(argv[1]);
  if (L < 1 || L > 16) { fprintf(stderr, "need 1 <= L <= 16\n"); return 2; }
  MASK = (1u << L) - 1;
  uint32_t words = 1u << L;
  uint64_t *offset = malloc((words + 1) * sizeof(uint64_t));
  uint32_t *dw = malloc(words * sizeof(uint32_t));
  uint64_t total = 0;
  for (uint32_t w = 0; w < words; w++) {
    dw[w] = delta(w);
    offset[w] = total;
    total += 1ull << __builtin_popcount(dw[w]);
  }
  uint32_t *vs = malloc(total * sizeof(uint32_t)), *ws = malloc(total * sizeof(uint32_t));
  uint64_t *next = malloc(total * sizeof(uint64_t)); /* index of the successor (w, solve(v | w)) */
  uint8_t *alive = malloc(total), *reached = malloc(total);
  if (!offset || !dw || !vs || !ws || !next || !alive || !reached) { fprintf(stderr, "out of memory\n"); return 1; }
  for (uint32_t w = 0; w < words; w++) {
    uint64_t n = 1ull << __builtin_popcount(dw[w]);
    for (uint64_t r = 0; r < n; r++) {
      uint64_t i = offset[w] + r;
      uint32_t v = deposit((uint32_t)r, dw[w]), g = v | w;
      vs[i] = v; ws[i] = w;
      alive[i] = !(__builtin_popcount(g) & 1);
      if (alive[i]) { uint32_t x = solve(g); next[i] = offset[x] + extract(w, dw[x]); }
    }
  }
  /* the other successor (w, ~x) has index offset[~x] + extract(w, dw[~x]), and dw[~x] = dw[x] */
  uint64_t kept;
  for (;;) {
    memset(reached, 0, total);
    for (uint64_t i = 0; i < total; i++) if (alive[i]) {
      uint32_t x = solve(vs[i] | ws[i]), y = (~x) & MASK;
      reached[next[i]] = 1;
      reached[offset[y] + extract(ws[i], dw[y])] = 1;
    }
    uint64_t removed = 0;
    kept = 0;
    for (uint64_t i = 0; i < total; i++) if (alive[i]) {
      uint32_t x = solve(vs[i] | ws[i]), y = (~x) & MASK;
      int ok = reached[i] && (alive[next[i]] || alive[offset[y] + extract(ws[i], dw[y])]);
      if (ok) kept++; else { alive[i] = 0; removed++; }
    }
    if (!removed) break;
  }
  printf("L %d core %llu\n", L, (unsigned long long)kept);
  for (uint64_t i = 0; i < total; i++) if (alive[i]) printf("S %u %u\n", vs[i], ws[i]);
  return 0;
}
