/* The cells -63 .. 0 of Rule 30 from one black cell at every time t < N, by a bit-sliced simulation of the past light
   cone of those cells (computations/western_returns.py runs it).

   Rule 30 is x_i(t + 1) = x_(i-1)(t) xor (x_i(t) or x_(i+1)(t)). Bit b of word w holds column 64 w + b - OFF, and
   column 0 is bit 63 of a word, so that word holds the columns -63 .. 0. At time t only the columns i with
   -63 - (N - 1 - t) <= i <= N - 1 - t can reach those columns before time N, and only |i| <= t can be black, so each
   step updates only the words that meet both ranges: about N^2 / 128 word operations in all. A cell outside the range
   may go wrong, but a wrong cell spreads by one column per step and never reaches the columns -63 .. 0 before time N.

   Usage: western_cells N OUT   writes N 64-bit little-endian words to the file OUT, word t holding cell b - 63 at
                                time t in bit b (the center in bit 63, cell -j in bit 63 - j), and prints lines
                                "P p" on stdout, p the thousandths of the steps done so far. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: western_cells N OUT\n");
        return 1;
    }
    long n = atol(argv[1]);
    if (n < 1) {
        fprintf(stderr, "N must be positive\n");
        return 1;
    }
    long reach = n / 2 + 64;               /* no column farther than this from 0 matters */
    long zero = (reach / 64 + 3) * 64 + 63; /* column 0, at bit 63 of word zero / 64 */
    long words = zero / 64 + reach / 64 + 4;
    uint64_t *a = calloc(words, 8), *b = calloc(words, 8), *out = malloc(8 * (size_t)n);
    if (!a || !b || !out) {
        fprintf(stderr, "out of memory\n");
        return 1;
    }
    a[zero / 64] = 1ULL << 63;
    int shown = -1;
    for (long t = 0; t < n; t++) {
        out[t] = a[zero / 64];
        int p = (int)(1000 * (t + 1) / n);
        if (p != shown) {
            printf("P %d\n", p);
            fflush(stdout);
            shown = p;
        }
        if (t == n - 1) break;
        long left = t + 1, right = t + 1, rest = n - 2 - t;  /* the columns that matter at time t + 1 */
        if (left > rest + 63) left = rest + 63;
        if (right > rest) right = rest;
        long lo = (zero - left) / 64 - 1, hi = (zero + right) / 64 + 1;
        if (lo < 1) lo = 1;
        if (hi > words - 2) hi = words - 2;
        for (long w = lo; w <= hi; w++) {
            uint64_t x = a[w];
            uint64_t l = (x << 1) | (a[w - 1] >> 63);  /* bit b holds column - 1 */
            uint64_t r = (x >> 1) | (a[w + 1] << 63);  /* bit b holds column + 1 */
            b[w] = l ^ (x | r);
        }
        b[lo - 1] = 0;
        b[hi + 1] = 0;
        uint64_t *swap = a;
        a = b;
        b = swap;
    }
    FILE *f = fopen(argv[2], "wb");
    if (!f || fwrite(out, 8, (size_t)n, f) != (size_t)n || fclose(f) != 0) {
        fprintf(stderr, "cannot write %s\n", argv[2]);
        return 1;
    }
    free(a);
    free(b);
    free(out);
    return 0;
}
