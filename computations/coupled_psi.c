/* Psi(empty) for the alternating center, to depth n, for `python -m computations.coupled deep`.

The right half from white, driven by the center c(t) = 1 at even t and 0 at odd t, is a number Z whose bit i is the
cell at i + 1: Z(t + 1) = ((Z(t) << 1) | c(t)) ^ (Z(t) | (Z(t) >> 1)). The center forces column -1: y(t) = 1 at even t
and the opposite of column 1, bit 0 of Z(t), at odd t (`WhiteRightHalf.yAt`). Rule 30 rebuilds the left half sideways
beside the white wall: col_0 = 0, col_1 = y and col_{k+1} = (col_k >> 1) ^ (col_k | col_{k-1}), bit t being time t
(the kit's `recon`, `WhiteRightHalf.colN`), and Psi(empty) at depth k is bit 0 of col_k. col_k(t) reads y on
[t, t + k), so y at the times below n gives Psi at the depths up to n.

Both loops cut their numbers to the cells that matter. At time t the right half is white beyond cell t, and its cell
i + 1 reaches column 1 only at time t + i, so bits i < min(t, n - t) suffice; a bit cut off at time t is at least
n - t + 64 from bit 0 and moves toward it by one bit per step, so it never reaches column 1 before time n. In the same
way col_k is needed only at the times t <= n - k.

    usage: coupled_psi n out

writes y at the times 0 .. n - 1 (ceil(n / 8) bytes) and then Psi at the depths 0 .. n (ceil((n + 1) / 8) bytes,
depth 0 being the wall, white) to the file `out`, bit-packed with the least significant bit first, and prints a line
"right t" or "side k" every 65,536 steps of each loop.
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define REPORT 65536

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s n out\n", argv[0]);
        return 2;
    }
    long n = atol(argv[1]);
    if (n < 1) {
        fprintf(stderr, "n must be positive\n");
        return 2;
    }
    long words = n / 64 + 4;
    uint64_t *z = calloc(words + 2, 8), *next = calloc(words + 2, 8);  /* the right half at t and t + 1 */
    uint64_t *y = calloc(words + 2, 8);                                 /* column -1, bit t at time t */
    uint64_t *psi = calloc(words + 2, 8);                               /* Psi, bit k at depth k */
    if (!z || !next || !y || !psi) {
        fprintf(stderr, "out of memory\n");
        return 1;
    }

    /* The right half driven by the center, and column -1. */
    for (long t = 0; t < n; t++) {
        if (t % 2 == 0 || !(z[0] & 1)) y[t >> 6] |= 1ULL << (t & 63);
        uint64_t c = t % 2 == 0;
        long active = (t < n - t ? t : n - t) / 64 + 2;  /* words that hold the cells that matter */
        for (long w = 0; w < active; w++) {
            uint64_t v = z[w];
            uint64_t left = (v << 1) | (w ? z[w - 1] >> 63 : c);
            uint64_t right = (v >> 1) | (z[w + 1] << 63);
            next[w] = left ^ (v | right);
        }
        next[active] = 0;
        next[active + 1] = 0;
        uint64_t *swap = z;
        z = next;
        next = swap;
        if ((t + 1) % REPORT == 0) {
            printf("right %ld\n", t + 1);
            fflush(stdout);
        }
    }

    /* Sideways: a holds col_{k-1} and b holds col_k, and col_{k+1} overwrites a in place. */
    uint64_t *a = z, *b = next;
    for (long w = 0; w < words + 2; w++) {
        a[w] = 0;
        b[w] = y[w];
    }
    for (long k = 1; k <= n; k++) {
        if (b[0] & 1) psi[k >> 6] |= 1ULL << (k & 63);
        if (k % REPORT == 0) {
            printf("side %ld\n", k);
            fflush(stdout);
        }
        if (k == n) break;
        long active = (n - k) / 64 + 2;  /* col_{k+1} is needed at the times t <= n - k - 1 */
        for (long w = 0; w < active; w++) {
            uint64_t v = b[w];
            a[w] = ((v >> 1) | (b[w + 1] << 63)) ^ (v | a[w]);
        }
        a[active] = 0;
        a[active + 1] = 0;
        uint64_t *swap = a;
        a = b;
        b = swap;
    }

    FILE *out = fopen(argv[2], "wb");
    if (!out) {
        fprintf(stderr, "cannot write %s\n", argv[2]);
        return 1;
    }
    /* Little-endian words hold their bits in the order the bytes are written; spell the bytes out for any machine. */
    for (long i = 0; i < (n + 7) / 8; i++) fputc((int)((y[i >> 3] >> (8 * (i & 7))) & 0xFF), out);
    for (long i = 0; i < (n + 1 + 7) / 8; i++) fputc((int)((psi[i >> 3] >> (8 * (i & 7))) & 0xFF), out);
    fclose(out);
    printf("done\n");
    return 0;
}
