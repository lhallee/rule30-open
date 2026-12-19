/* The first N cells of the center column of Rule 30 from one black cell, by a bit-sliced simulation of the past light
   cone of the cell (N - 1, 0) (computations/rung_witnesses.py runs it).

   Rule 30 is x_i(t + 1) = x_(i-1)(t) xor (x_i(t) or x_(i+1)(t)). Bit b of word w holds column 64 w + b - OFF, so the
   left neighbor of a cell is the bit below it. At time t only the columns |i| <= min(t, N - 1 - t) can reach the cell
   (N - 1, 0), so each step updates only the words that meet them, and a step costs about min(t, N - t) / 32 word
   operations: about N^2 / 128 in all. Cells outside that range may go wrong in the second half of the run, but a
   wrong cell spreads by one column per step and never reaches column 0 before time N.

   Usage: center_cells N OUT   writes the cells c(0) .. c(N - 1) to the file OUT, cell t at bit t % 8 of byte t / 8,
                               and prints lines "P p" on stdout, p the thousandths of the steps done so far. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: center_cells N OUT\n");
        return 1;
    }
    long n = atol(argv[1]);
    if (n < 1) {
        fprintf(stderr, "N must be positive\n");
        return 1;
    }
    long half = n / 2 + 2;                 /* the range min(t, N - 1 - t) never exceeds this */
    long words = (2 * half + 1 + 256) / 64 + 4;
    long off = 128 + half;                 /* column 0 is bit OFF */
    uint64_t *a = calloc(words, 8), *b = calloc(words, 8);
    unsigned char *out = calloc((n + 7) / 8, 1);
    if (!a || !b || !out) {
        fprintf(stderr, "out of memory\n");
        return 1;
    }
    a[off / 64] = 1ULL << (off % 64);
    int shown = -1;
    for (long t = 0; t < n; t++) {
        if ((a[off / 64] >> (off % 64)) & 1) out[t >> 3] |= (unsigned char)(1 << (t & 7));
        int p = (int)(1000 * (t + 1) / n);
        if (p != shown) {
            printf("P %d\n", p);
            fflush(stdout);
            shown = p;
        }
        if (t == n - 1) break;
        long r = t + 1, r2 = n - 2 - t;    /* the columns that matter at time t + 1 */
        if (r2 < r) r = r2;
        long lo = (off - r) / 64 - 1, hi = (off + r) / 64 + 1;
        if (lo < 1) lo = 1;
        if (hi > words - 2) hi = words - 2;
        for (long w = lo; w <= hi; w++) {
            uint64_t x = a[w];
            uint64_t left = (x << 1) | (a[w - 1] >> 63);   /* bit b holds column - 1 */
            uint64_t right = (x >> 1) | (a[w + 1] << 63);  /* bit b holds column + 1 */
            b[w] = left ^ (x | right);
        }
        b[lo - 1] = 0;
        b[hi + 1] = 0;
        uint64_t *swap = a;
        a = b;
        b = swap;
    }
    FILE *f = fopen(argv[2], "wb");
    if (!f || fwrite(out, 1, (n + 7) / 8, f) != (size_t)((n + 7) / 8) || fclose(f) != 0) {
        fprintf(stderr, "cannot write %s\n", argv[2]);
        return 1;
    }
    free(a);
    free(b);
    free(out);
    return 0;
}
