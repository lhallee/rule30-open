/* Exhaustive cones beside a center column of least period three (computations/skeleton_onset.py runs it).

   The center reads w[(t + ph) % 3] at step t, for a word w of three cells and a start phase ph. A right half is packed
   into y, bit i = cell i + 1, and one step is y' = ((y << 1) | c) ^ (y | (y >> 1)), c the center at that step. Column 1
   at step T depends only on cells 1 .. T + 1 at step 0, so running the 2^(T + 1) rows of T + 1 cells decides column 1
   at step T for every right half, finite or not. A skeleton s of three characters fixes column 1 at the phases where
   it reads 0 or 1 and leaves it free where it reads *. For each start phase ph and each step T <= TMAX at which
   s[(T + ph) % 3] is fixed, the program counts the rows whose column 1 at step T differs from it and keeps the least.

   Usage: skeleton_onset WORD SKELETON TMAX       e.g. skeleton_onset 001 0** 26, skeleton_onset 011 *10 26
   Output: for each such (ph, T), a line "P ph T" as the cone starts, then "C ph T p rows breaking least", where p is
   (T + ph) % 3 and least is the least breaking row (bit i = cell i + 1), or -1 when no row breaks it. TMAX is at most
   30, so a row and its growth over T steps fit in 64 bits. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
  if (argc != 4 || strlen(argv[1]) != 3 || strlen(argv[2]) != 3) {
    fprintf(stderr, "usage: skeleton_onset WORD SKELETON TMAX\n");
    return 2;
  }
  const char *skeleton = argv[2];
  int tmax = atoi(argv[3]);
  if (tmax < 0 || tmax > 30) {
    fprintf(stderr, "TMAX must be 0 to 30\n");
    return 2;
  }
  for (int ph = 0; ph < 3; ph++) {
    for (int T = 0; T <= tmax; T++) {
      int p = (T + ph) % 3;
      if (skeleton[p] == '*') continue;
      uint64_t want = skeleton[p] == '1';
      uint64_t drive[32]; /* the center at steps 0 .. T - 1 */
      for (int t = 0; t < T; t++) drive[t] = argv[1][(t + ph) % 3] == '1';
      uint64_t rows = 1ULL << (T + 1), breaking = 0;
      long long least = -1;
      printf("P %d %d\n", ph, T);
      fflush(stdout);
      for (uint64_t y0 = 0; y0 < rows; y0++) {
        uint64_t y = y0;
        for (int t = 0; t < T; t++) y = ((y << 1) | drive[t]) ^ (y | (y >> 1));
        if ((y & 1) != want) {
          if (least < 0) least = (long long)y0; /* the rows run in increasing order */
          breaking++;
        }
      }
      printf("C %d %d %d %llu %llu %lld\n", ph, T, p, (unsigned long long)rows, (unsigned long long)breaking, least);
      fflush(stdout);
    }
  }
  return 0;
}
