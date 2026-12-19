/* The cycles of Rule 30 on a ring of P cells, seen in the frame that moves one cell per step.
 *
 * H(u)_e = u_e ^ (u_(e-1) | u_(e-2)), indices mod P, on the P-bit words u (bit e of the integer is cell e). Every word
 * of the ring falls into a cycle of H; the program walks from each word not yet seen, marks the walk with its start,
 * and counts a cycle when the walk meets its own mark.
 *
 *     ring_cycles P0 P1
 *
 * prints, for each P from P0 to P1 (P1 at most 31), one line
 *     P <P> cycles <number of cycles> lengths <length>x<count> ...
 * in order of first discovery, and before it one line
 *     P <P> power <length> <least word of the cycle, cell 0 first>
 * for each cycle whose length is a power of two.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint32_t step(uint32_t u, int P, uint32_t M) {
  uint32_t r1 = ((u << 1) | (u >> (P - 1))) & M; /* bit e is u_(e-1) */
  uint32_t r2 = ((u << 2) | (u >> (P - 2))) & M; /* bit e is u_(e-2) */
  return (u ^ (r1 | r2)) & M;
}

static uint32_t step_small(uint32_t u, int P) { /* P = 1 or 2: the shifts above would be undefined */
  uint32_t out = 0;
  for (int e = 0; e < P; e++) {
    uint32_t b = (u >> e) & 1, a1 = (u >> ((e - 1 + 2 * P) % P)) & 1, a2 = (u >> ((e - 2 + 2 * P) % P)) & 1;
    out |= (b ^ (a1 | a2)) << e;
  }
  return out;
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: ring_cycles P0 P1\n"); return 2; }
  int P0 = atoi(argv[1]), P1 = atoi(argv[2]);
  if (P0 < 1 || P1 > 31 || P0 > P1) { fprintf(stderr, "need 1 <= P0 <= P1 <= 31\n"); return 2; }
  for (int P = P0; P <= P1; P++) {
    uint32_t N = (uint32_t)1 << P, M = N - 1;
    uint32_t *mark = calloc(N, sizeof(uint32_t)); /* 0: not seen; else 1 + the start of the walk that saw it */
    if (!mark) { fprintf(stderr, "out of memory at P = %d\n", P); return 1; }
    uint64_t lens[1 << 12], counts[1 << 12];
    int nl = 0;
    uint64_t ncycles = 0;
    for (uint32_t x = 0; x < N; x++) {
      if (mark[x]) continue;
      uint32_t y = x;
      while (!mark[y]) { mark[y] = x + 1; y = P > 2 ? step(y, P, M) : step_small(y, P); }
      if (mark[y] != x + 1) continue; /* the walk ran into an earlier one */
      uint64_t len = 1;
      uint32_t least = y, z = P > 2 ? step(y, P, M) : step_small(y, P);
      while (z != y) {
        if (z < least) least = z;
        len++;
        z = P > 2 ? step(z, P, M) : step_small(z, P);
      }
      ncycles++;
      int i;
      for (i = 0; i < nl; i++) if (lens[i] == len) break;
      if (i == nl) {
        if (nl == (1 << 12)) { fprintf(stderr, "too many lengths at P = %d\n", P); return 1; }
        lens[nl] = len; counts[nl] = 0; nl++;
      }
      counts[i]++;
      if ((len & (len - 1)) == 0) {
        printf("P %d power %llu ", P, (unsigned long long)len);
        for (int e = 0; e < P; e++) putchar((least >> e) & 1 ? '1' : '0');
        putchar('\n');
      }
    }
    printf("P %d cycles %llu lengths", P, (unsigned long long)ncycles);
    for (int i = 0; i < nl; i++) printf(" %llux%llu", (unsigned long long)lens[i], (unsigned long long)counts[i]);
    printf("\n");
    fflush(stdout);
    free(mark);
  }
  return 0;
}
