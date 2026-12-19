/* A beam search for long seed prefixes with few black cells in K, the set of the kit's Q01: the starts of the
   zero-boundary left half that keep depth 1 black at every even step (computations/few_black_long.py runs it).

   A start is packed into y, bit j = depth j + 1, and one step is F(y) = (y >> 1) ^ (y | (y << 1)). The trace
   c_t = bit 0 of F^t(y) reads only the bits 0 .. t of y, so a seed prefix y_0 .. y_(n-1) fixes c_0 .. c_(n-1); it is a
   K-prefix when c_t = 1 at every even t < n. At each length the search keeps at most WIDTH K-prefixes of least weight
   (number of black cells) and extends each by both values of the next bit.

   The next trace bit comes from the antidiagonal A_n, whose bit s is bit n - s of F^s(y) for s = 0 .. n, so that
   c_n = A_n[n]. Since bit j of F(z) is z_(j+1) ^ (z_j | z_(j-1)), with bit -1 white,
       A_(n+1)[k] = y_(n+1) ^ XOR_(s < k) (A_n[s] | A_(n-1)[s]).

   Ties of weight are broken by a 32-bit key drawn from xorshift64 when a prefix is made, then by the order in which the
   prefixes are made, so the search is the same on every machine.

   Usage: few_black_long WIDTH LENGTH SEED EVERY
   Prints "L n w" for every even n <= LENGTH, w the least weight kept at length n, and "W n w b1,b2,..." for every even
   n that is a multiple of EVERY or equal to LENGTH: the black bits of the first prefix kept at length n (least weight,
   then least key, then made first). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t rng = 88172645463325252ULL;

static uint64_t next_key(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}

static int words; /* 64-bit words of a row: enough for the bits 0 .. LENGTH */

/* A prefix is three rows (A_n, A_(n-1), y) of `words` words, its weight and its key. */
typedef struct {
  uint64_t *rows;
  int *weight;
  uint32_t *key;
} pool;

static pool make_pool(long size) {
  pool p;
  p.rows = calloc((size_t)size * 3 * words, sizeof(uint64_t));
  p.weight = calloc((size_t)size, sizeof(int));
  p.key = calloc((size_t)size, sizeof(uint32_t));
  if (!p.rows || !p.weight || !p.key) {
    fprintf(stderr, "out of memory\n");
    exit(1);
  }
  return p;
}

static uint64_t *row_a(const pool *p, long i) { return p->rows + (size_t)i * 3 * words; }
static uint64_t *row_b(const pool *p, long i) { return p->rows + (size_t)i * 3 * words + words; }
static uint64_t *row_y(const pool *p, long i) { return p->rows + (size_t)i * 3 * words + 2 * words; }

/* The bits 0 .. k - 1 of a word (all of them for k >= 64, none for k <= 0). */
static uint64_t low_mask(int k) { return k >= 64 ? ~0ULL : (k <= 0 ? 0ULL : (1ULL << k) - 1); }

/* A_(n+1) of the prefix whose antidiagonals are a = A_n and b = A_(n-1), with y_(n+1) = bit. */
static void extend(const uint64_t *a, const uint64_t *b, int n, int bit, uint64_t *out) {
  uint64_t carry = 0; /* the XOR of the bits of A_n | A_(n-1) in the words below */
  for (int i = 0; i < words; i++) {
    uint64_t o = (a[i] | b[i]) & low_mask(n + 1 - 64 * i);
    uint64_t x = o; /* bit k of x: the XOR of the bits 0 .. k of o */
    x ^= x << 1;
    x ^= x << 2;
    x ^= x << 4;
    x ^= x << 8;
    x ^= x << 16;
    x ^= x << 32;
    uint64_t v = (x << 1) ^ (carry ? ~0ULL : 0ULL);
    carry ^= (uint64_t)(__builtin_popcountll(o) & 1);
    if (bit) v = ~v;
    out[i] = v & low_mask(n + 2 - 64 * i);
  }
}

typedef struct {
  int weight;
  uint32_t key;
  long made;
} rank;

static int by_rank(const void *x, const void *y) {
  const rank *p = x, *q = y;
  if (p->weight != q->weight) return p->weight < q->weight ? -1 : 1;
  if (p->key != q->key) return p->key < q->key ? -1 : 1;
  return (p->made > q->made) - (p->made < q->made);
}

int main(int argc, char **argv) {
  if (argc != 5) {
    fprintf(stderr, "usage: few_black_long WIDTH LENGTH SEED EVERY\n");
    return 2;
  }
  long width = atol(argv[1]);
  int length = atoi(argv[2]);
  uint64_t seed = strtoull(argv[3], 0, 10);
  int every = atoi(argv[4]);
  if (width < 1 || length < 1 || every < 1) {
    fprintf(stderr, "WIDTH, LENGTH and EVERY must be positive\n");
    return 2;
  }
  rng ^= seed * 0x9E3779B97F4A7C15ULL;
  words = (length + 1 + 63) / 64;
  setvbuf(stdout, NULL, _IOLBF, 0); /* one line at a time, so the caller can show progress */

  pool cur = make_pool(width), nxt = make_pool(2 * width);
  rank *ranks = calloc((size_t)(2 * width), sizeof(rank));
  if (!ranks) {
    fprintf(stderr, "out of memory\n");
    return 1;
  }

  /* length 1: c_0 = y_0, which K needs black */
  long count = 1;
  row_a(&cur, 0)[0] = 1;
  row_y(&cur, 0)[0] = 1;
  cur.weight[0] = 1;
  cur.key[0] = (uint32_t)next_key();

  for (int n = 0; n + 1 < length; n++) {
    int pos = n + 1; /* the bit added, and the time of the trace bit it fixes */
    long made = 0;
    for (long i = 0; i < count; i++) {
      for (int bit = 0; bit <= 1; bit++) {
        uint64_t *a = row_a(&nxt, made);
        extend(row_a(&cur, i), row_b(&cur, i), n, bit, a);
        int c = (int)((a[pos >> 6] >> (pos & 63)) & 1);
        if (pos % 2 == 0 && !c) continue; /* a white even step: not a K-prefix */
        memcpy(row_b(&nxt, made), row_a(&cur, i), words * sizeof(uint64_t));
        memcpy(row_y(&nxt, made), row_y(&cur, i), words * sizeof(uint64_t));
        if (bit) row_y(&nxt, made)[pos >> 6] |= 1ULL << (pos & 63);
        nxt.weight[made] = cur.weight[i] + bit;
        nxt.key[made] = (uint32_t)next_key();
        made++;
      }
    }
    if (made == 0) {
      printf("extinct at %d\n", pos + 1);
      return 0;
    }
    for (long i = 0; i < made; i++) {
      ranks[i].weight = nxt.weight[i];
      ranks[i].key = nxt.key[i];
      ranks[i].made = i;
    }
    qsort(ranks, (size_t)made, sizeof(rank), by_rank);
    count = made < width ? made : width;
    for (long i = 0; i < count; i++) {
      long j = ranks[i].made;
      memcpy(row_a(&cur, i), row_a(&nxt, j), 3 * words * sizeof(uint64_t));
      cur.weight[i] = nxt.weight[j];
      cur.key[i] = nxt.key[j];
    }
    int len = pos + 1;
    if (len % 2 == 0) {
      printf("L %d %d\n", len, cur.weight[0]);
      if (len % every == 0 || len == length) {
        printf("W %d %d ", len, cur.weight[0]);
        const uint64_t *y = row_y(&cur, 0);
        for (int j = 0; j < len; j++)
          if ((y[j >> 6] >> (j & 63)) & 1) printf("%d,", j);
        printf("\n");
      }
    }
  }
  return 0;
}
