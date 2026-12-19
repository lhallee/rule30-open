/* The black-phase checks of a periodic center column beside a white left half, for computations/white_start.py.

   The center column reads a word w of length P, letter t mod P at time t. The cells left of it are white at time 0
   and follow Rule 30, x_(-j)(t + 1) = x_(-j-1)(t) xor (x_(-j)(t) or x_(-j+1)(t)), with x_0(t) = w(t). At a time t with
   w(t) = 1, Rule 30 at the center gives w(t + 1) = not x_(-1)(t) whatever the cells right of it are: the black-phase
   check. The program finds the first time at which a check fails, if one fails before the cap. Bit j of word i of the
   half is cell -(64 i + j + 1); at time t at most the cells -1 .. -t are black, and both buffers start white for every
   word.

   Usage:
     white_start all PMIN PMAX CAP   for every primitive word of length PMIN .. PMAX (at most 30) with letter 0 black,
                                     a line "F P d count" for each first failure time d < CAP that some word has, a
                                     line "M P d word" for each word whose first failure time d is the largest of its
                                     length, and "S P count" for the words that fail no check before CAP
     white_start words CAP WORD ...  a line "W word d" for each word (letter 0 first, any length up to 4096), d the
                                     first failure time, or CAP if no check fails before CAP
   CAP is 1 .. 4096. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXCAP 4096
#define WORDS (MAXCAP / 64 + 2)

static uint64_t A[WORDS], B[WORDS];

/* The first time at which a check fails for the white half driven by the letters w[0 .. P - 1], or cap if none fails
   before cap. */
static long first_failure(const unsigned char *w, int P, long cap) {
    uint64_t *a = A, *b = B;
    memset(A, 0, sizeof A);
    memset(B, 0, sizeof B);
    for (long t = 0; t < cap; t++) {
        int letter = w[t % P], next = w[(t + 1) % P];
        if (letter && (int)(a[0] & 1) == next) return t;
        long used = (t + 1) / 64 + 1;  /* the words that can hold a black cell at time t + 1 */
        for (long i = 0; i < used; i++) {
            uint64_t x = a[i];
            uint64_t deeper = (x >> 1) | (a[i + 1] << 63);                         /* cell -(j + 2) at bit j */
            uint64_t nearer = (x << 1) | (i ? a[i - 1] >> 63 : (uint64_t)letter);  /* cell -j at bit j */
            b[i] = deeper ^ (x | nearer);
        }
        uint64_t *swap = a;
        a = b;
        b = swap;
    }
    return cap;
}

static int primitive(uint32_t w, int P) {
    uint32_t mask = (1u << P) - 1;
    for (int r = 1; r < P; r++)
        if (P % r == 0 && ((((w >> r) | (w << (P - r))) & mask) == w)) return 0;
    return 1;
}

int main(int argc, char **argv) {
    static unsigned char letters[MAXCAP];
    if (argc >= 5 && strcmp(argv[1], "all") == 0) {
        int lo = atoi(argv[2]), hi = atoi(argv[3]);
        long cap = atol(argv[4]);
        if (lo < 1 || hi > 30 || cap < 1 || cap > MAXCAP) {
            fprintf(stderr, "lengths are 1 .. 30 and CAP is 1 .. %d\n", MAXCAP);
            return 1;
        }
        static long count[MAXCAP + 1];
        for (int P = lo; P <= hi; P++) {
            memset(count, 0, sizeof count);
            long best = -1;
            for (uint32_t w = 1; w < (1u << P); w += 2) {  /* letter 0 black */
                if (!primitive(w, P)) continue;
                for (int t = 0; t < P; t++) letters[t] = (w >> t) & 1;
                long d = first_failure(letters, P, cap);
                count[d]++;
                if (d > best) best = d;
            }
            for (long d = 0; d < cap; d++)
                if (count[d]) printf("F %d %ld %ld\n", P, d, count[d]);
            printf("S %d %ld\n", P, count[cap]);
            for (uint32_t w = 1; w < (1u << P); w += 2) {  /* the words that last longest */
                if (!primitive(w, P)) continue;
                for (int t = 0; t < P; t++) letters[t] = (w >> t) & 1;
                if (first_failure(letters, P, cap) != best) continue;
                printf("M %d %ld ", P, best);
                for (int t = 0; t < P; t++) putchar('0' + letters[t]);
                putchar('\n');
            }
            fflush(stdout);
        }
        return 0;
    }
    if (argc >= 3 && strcmp(argv[1], "words") == 0) {
        long cap = atol(argv[2]);
        if (cap < 1 || cap > MAXCAP) {
            fprintf(stderr, "CAP is 1 .. %d\n", MAXCAP);
            return 1;
        }
        for (int k = 3; k < argc; k++) {
            int P = (int)strlen(argv[k]);
            if (P < 1 || P > MAXCAP) {
                fprintf(stderr, "a word has 1 .. %d letters\n", MAXCAP);
                return 1;
            }
            for (int t = 0; t < P; t++) {
                if (argv[k][t] != '0' && argv[k][t] != '1') {
                    fprintf(stderr, "a word is a string of 0s and 1s\n");
                    return 1;
                }
                letters[t] = argv[k][t] == '1';
            }
            printf("W %s %ld\n", argv[k], first_failure(letters, P, cap));
        }
        return 0;
    }
    fprintf(stderr, "usage: white_start all PMIN PMAX CAP | white_start words CAP WORD ...\n");
    return 1;
}
