/* The window game beside 0001, width by width, with column 1 in the skeleton or not, the free bits it sustains, and
   the core of one word (computations/skeleton_ladder.py runs it).

   A node is a window, columns 1 .. W of a right half driven by 0001 (column x at bit x - 1), with a label: the phase
   t mod 4 in the ladder, the time modulo 4p in the core of a word of p blocks. Column 0 is black exactly at phase 3 and
   column W + 1 is free at every step, so a node has two moves, both to the next label. A predicate on columns 1 to 3
   limits the nodes: none (mode 0), the skeleton language (mode 1: column 1 white at phase 0 and black at phases 2 and
   3), the kit's skel0001 (mode 2), or, in the core, the skeleton with the free bit of block i equal to letter i of the
   word (mode 3).

   trim() keeps the greatest set of nodes in which every node has a predecessor and a successor (closure 0) or every
   successor (closure 1), by removing nodes until none is left to remove. With every node allowed it is the limit set
   of the channel ladder. Dropping column W + 1 maps a move at width W + 1 to a move at width W with the same column 1,
   so the set at W + 1 lies among the windows whose W-cell prefix is kept at W (the prefix lemma), and each width starts
   from those (widen).

   The components are Tarjan's strongly connected components; for each with a move inside it, the cyclic period is the
   gcd of lev(v) + 1 - lev(w) over its moves v -> w for breadth-first levels lev, and the class test asks whether
   column 1 at the phases of READS is a function of the level modulo that period. A word w of p blocks is sustained
   when the graph of the phase-1 nodes, joined when four moves inside the set lead from one to the other, has a cycle
   reading b = w repeated, b the cell of column 1 at phase 1; the product of that graph with the counter modulo p is
   pruned of its nodes with no successor, and the word is sustained exactly when nodes are left.

   Usage, one record per output line:
     ladder MODE CLOS W0 WMAX READS PMAX WTEST WORDS
       W w size_0 .. size_3 checksum              the kept set at width w, by phase, and a checksum of it
       C w size cycle passes terminal skeleton phase1 black1
                                                    each component with a move inside it, largest first
       S w word live shortest                       a word sustained at width w: product nodes left, shortest cycle
                                                    in blocks (-1 if not computed)
       D w word                                     the least width tested at which the word is not sustained
       Words are tested from width WTEST on, every primitive word of period at most PMAX (at most 30) with no two 1s
       in a row, cyclically, and not all 0, in its least rotation, or only those in the comma-separated list WORDS
       ("-" for all); a word not sustained at one width is not sustained at any wider one, so it is not tested again.
     core WORD W0 WMAX
       K w size                                     the core of the word at width w, until it is empty
     dump MODE CLOS W READS
       N label window component                     every kept node with its component, -1 when it has no move inside,
                                                    then the C records of width W
   Progress lines start with P. A word is written with the free bit of its first block first and has 1 to 60 letters;
   windows have 3 to 119 cells. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

#define LBITS 120 /* a key is label << 120 | window */

static int W;          /* the width */
static int L;          /* the number of labels: 4 in the ladder, 4p in the core */
static int MODE;       /* 0 none, 1 skeleton, 2 the kit's skel0001, 3 the core's word */
static int CLOS;       /* 0: a kept node has a kept successor, 1: every successor kept */
static int WORD[256];  /* the core's word, one free bit per block */

static inline u128 low_bits(int w) { return (((u128)1) << w) - 1; }
static inline int label_of(u128 key) { return (int)(key >> LBITS); }
static inline u128 window_of(u128 key) { return key & low_bits(LBITS); }
static inline u128 make_key(int label, u128 s) { return ((u128)label << LBITS) | s; }

static void *must(void *p) {
  if (!p) { fprintf(stderr, "out of memory\n"); exit(1); }
  return p;
}

/* One step of the window at `phase` with the free cell x: cell p becomes cell p - 1 xor (cell p or cell p + 1). */
static inline u128 step(u128 s, int phase, int x) {
  u128 left = (s << 1) | (u128)(phase == 3);
  u128 right = (s >> 1) | ((u128)x << (W - 1));
  return (left ^ (s | right)) & low_bits(W);
}

static inline int skeleton_ok(u128 s, int phase) { return phase == 1 || (int)(s & 1) == (phase != 0); }

static int allowed(u128 s, int label) {
  int phase = label & 3, c1 = (int)(s & 1), c2 = (int)((s >> 1) & 1), c3 = (int)((s >> 2) & 1);
  switch (MODE) {
    case 0: return 1;
    case 1: return skeleton_ok(s, phase);
    case 2:
      if (phase == 0) return !c1 && c3;
      if (phase == 1) return c2;
      if (phase == 2) return c1;
      return c1 && !c2;
    default: return phase == 1 ? c1 == WORD[label >> 2] : skeleton_ok(s, phase);
  }
}

/* The moves into the window s from `phase`, the phase before it: each predecessor window once per free cell that
   leads to s (so a predecessor whose cell W is black comes twice). Rule 30 is left-permutive, so cell W of the
   predecessor and the free cell give its other cells from right to left, and the rule at cell 1 checks them. */
static int preds(u128 s, int phase, u128 *out) {
  int n = 0, drive = (phase == 3);
  for (int top = 0; top < 2; top++)
    for (int x = 0; x < 2; x++) {
      u128 r = (u128)top << (W - 1);
      int here = top, right = x; /* cells p and p + 1 of the predecessor */
      for (int p = W; p >= 2; p--) {
        int left = (int)((s >> (p - 1)) & 1) ^ (here | right);
        if (left) r |= (u128)1 << (p - 2);
        right = here;
        here = left;
      }
      if ((int)(s & 1) == (drive ^ (here | right))) out[n++] = r;
    }
  return n;
}

/* ---- sets of nodes: sorted keys and an open-addressing index ---- */

typedef struct {
  size_t n;
  u128 *key;
  uint32_t *slot; /* index + 1, 0 for an empty slot */
  size_t cap;
} Set;

static inline uint64_t mix(u128 k) {
  uint64_t a = (uint64_t)k, b = (uint64_t)(k >> 64);
  uint64_t h = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL;
  h ^= h >> 31;
  h *= 0x94D049BB133111EBULL;
  h ^= h >> 29;
  return h;
}

static void index_build(Set *S) {
  S->cap = 16;
  while (S->cap < 2 * S->n) S->cap <<= 1;
  S->slot = must(calloc(S->cap, sizeof(uint32_t)));
  for (size_t i = 0; i < S->n; i++) {
    size_t h = mix(S->key[i]) & (S->cap - 1);
    while (S->slot[h]) h = (h + 1) & (S->cap - 1);
    S->slot[h] = (uint32_t)(i + 1);
  }
}

static void index_free(Set *S) {
  free(S->slot);
  S->slot = NULL;
}

static inline int64_t find(const Set *S, u128 k) {
  size_t h = mix(k) & (S->cap - 1);
  for (;;) {
    uint32_t v = S->slot[h];
    if (!v) return -1;
    if (S->key[v - 1] == k) return (int64_t)v - 1;
    h = (h + 1) & (S->cap - 1);
  }
}

static inline int64_t successor(const Set *S, size_t i, int x) {
  int label = label_of(S->key[i]);
  return find(S, make_key((label + 1) % L, step(window_of(S->key[i]), label & 3, x)));
}

/* Every allowed window of the width at every label, in key order. */
static void start(Set *S) {
  S->n = 0;
  S->key = must(malloc(((size_t)L << W) * sizeof(u128)));
  for (int label = 0; label < L; label++)
    for (uint64_t s = 0; s < (1ULL << W); s++)
      if (allowed((u128)s, label)) S->key[S->n++] = make_key(label, (u128)s);
}

/* The greatest subset in which every node has a predecessor and a successor (closure 0) or every successor
   (closure 1): nodes that fail are removed, and each removal updates the counts of its neighbors. */
static void trim(Set *S) {
  size_t n = S->n, head = 0, tail = 0;
  index_build(S);
  uint8_t *in = must(calloc(n + 1, 1)), *out = must(calloc(n + 1, 1)), *alive = must(malloc(n + 1));
  uint32_t *queue = must(malloc((n + 1) * sizeof(uint32_t)));
  for (size_t i = 0; i < n; i++)
    for (int x = 0; x < 2; x++) {
      int64_t j = successor(S, i, x);
      if (j >= 0) { out[i]++; in[j]++; }
    }
  for (size_t i = 0; i < n; i++) {
    alive[i] = in[i] > 0 && out[i] > 0 && (CLOS == 0 || out[i] == 2);
    if (!alive[i]) queue[tail++] = (uint32_t)i;
  }
  u128 pr[4];
  while (head < tail) {
    size_t i = queue[head++];
    int label = label_of(S->key[i]), prev = (label + L - 1) % L;
    for (int x = 0; x < 2; x++) {
      int64_t j = successor(S, i, x);
      if (j >= 0 && alive[j] && --in[j] == 0) { alive[j] = 0; queue[tail++] = (uint32_t)j; }
    }
    int np = preds(window_of(S->key[i]), prev & 3, pr);
    for (int k = 0; k < np; k++) {
      int64_t j = find(S, make_key(prev, pr[k]));
      if (j >= 0 && alive[j] && (CLOS == 1 || --out[j] == 0)) { alive[j] = 0; queue[tail++] = (uint32_t)j; }
    }
  }
  size_t m = 0;
  for (size_t i = 0; i < n; i++)
    if (alive[i]) S->key[m++] = S->key[i];
  S->n = m;
  free(in); free(out); free(alive); free(queue);
  index_free(S);
}

/* The candidates one cell wider: every kept window with cell W + 1 white, then black, label by label (in key order). */
static void widen(Set *S) {
  u128 *key = must(malloc((2 * S->n + 1) * sizeof(u128)));
  size_t m = 0, i = 0;
  while (i < S->n) {
    size_t j = i;
    while (j < S->n && label_of(S->key[j]) == label_of(S->key[i])) j++;
    for (int top = 0; top < 2; top++)
      for (size_t k = i; k < j; k++) key[m++] = S->key[k] | ((u128)top << W);
    i = j;
  }
  free(S->key);
  S->key = key;
  S->n = m;
  W++;
}

static void report_sizes(const Set *S) {
  size_t size[4] = {0, 0, 0, 0};
  uint64_t sum = 0;
  for (size_t i = 0; i < S->n; i++) {
    size[label_of(S->key[i]) & 3]++;
    sum += mix(S->key[i]);
  }
  printf("W %d %zu %zu %zu %zu %llu\n", W, size[0], size[1], size[2], size[3], (unsigned long long)sum);
  fflush(stdout);
}

/* ---- strongly connected components and the class test ---- */

typedef struct {
  size_t size, phase1, black1;
  int64_t cycle;
  int passes, terminal, skeleton;
} Comp;

static int by_size(const void *a, const void *b) {
  const Comp *x = a, *y = b;
  return (x->size < y->size) - (x->size > y->size);
}

static int64_t gcd(int64_t a, int64_t b) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  while (b) { int64_t t = a % b; a = b; b = t; }
  return a;
}

/* Tarjan's components (iteratively); `comp` gets the component of each node. Returns their number. */
static uint32_t tarjan(const Set *S, uint32_t *comp) {
  size_t n = S->n, sp = 0, cp = 0;
  const uint32_t none = UINT32_MAX;
  uint32_t *idx = must(malloc((n + 1) * 4)), *low = must(malloc((n + 1) * 4));
  uint32_t *stack = must(malloc((n + 1) * 4)), *calls = must(malloc((n + 1) * 4));
  uint8_t *tried = must(malloc(n + 1)), *on = must(calloc(n + 1, 1));
  uint32_t counter = 0, count = 0;
  for (size_t i = 0; i < n; i++) idx[i] = none;
  for (size_t r = 0; r < n; r++) {
    if (idx[r] != none) continue;
    idx[r] = low[r] = counter++;
    stack[sp++] = (uint32_t)r; on[r] = 1;
    calls[cp] = (uint32_t)r; tried[cp] = 0; cp++;
    while (cp) {
      uint32_t v = calls[cp - 1];
      if (tried[cp - 1] < 2) {
        int64_t w = successor(S, v, tried[cp - 1]++);
        if (w < 0) continue;
        if (idx[w] == none) {
          idx[w] = low[w] = counter++;
          stack[sp++] = (uint32_t)w; on[w] = 1;
          calls[cp] = (uint32_t)w; tried[cp] = 0; cp++;
        } else if (on[w] && idx[w] < low[v]) {
          low[v] = idx[w];
        }
      } else {
        cp--;
        if (cp && low[v] < low[calls[cp - 1]]) low[calls[cp - 1]] = low[v];
        if (low[v] == idx[v]) {
          uint32_t w;
          do { w = stack[--sp]; on[w] = 0; comp[w] = count; } while (w != v);
          count++;
        }
      }
    }
  }
  free(idx); free(low); free(stack); free(calls); free(tried); free(on);
  return count;
}

/* The components with a move inside them, largest first, with the class test reading column 1 at the phases of the
   bit mask `reads`. `comp` (may be NULL) keeps each node's component, renumbered in that order, -1 for the others. */
static size_t components(const Set *S, int reads, Comp **found, int32_t **comp_out) {
  size_t n = S->n;
  uint32_t *comp = must(malloc((n + 1) * 4));
  uint32_t count = tarjan(S, comp);
  size_t *start = must(calloc(count + 2, sizeof(size_t)));
  uint32_t *order = must(malloc((n + 1) * 4));
  for (size_t i = 0; i < n; i++) start[comp[i] + 1]++;
  for (uint32_t c = 0; c < count; c++) start[c + 1] += start[c];
  size_t *fill = must(malloc((count + 1) * sizeof(size_t)));
  memcpy(fill, start, (count + 1) * sizeof(size_t));
  for (size_t i = 0; i < n; i++) order[fill[comp[i]]++] = (uint32_t)i;
  free(fill);
  int32_t *lev = must(malloc((n + 1) * 4));
  uint32_t *queue = must(malloc((n + 1) * 4));
  int32_t *id = must(malloc((count + 1) * 4));
  for (size_t i = 0; i < n; i++) lev[i] = -1;
  Comp *list = must(malloc((count + 1) * sizeof(Comp)));
  size_t kept = 0;
  for (uint32_t c = 0; c < count; c++) {
    id[c] = -1;
    size_t head = 0, tail = 0;
    int64_t g = 0;
    int inside = 0, terminal = 1, skeleton = 1;
    queue[tail++] = order[start[c]];
    lev[order[start[c]]] = 0;
    while (head < tail) {
      uint32_t v = queue[head++];
      for (int x = 0; x < 2; x++) {
        int64_t w = successor(S, v, x);
        if (w < 0) continue;
        if (comp[w] != c) { terminal = 0; continue; }
        inside = 1;
        if (lev[w] < 0) { lev[w] = lev[v] + 1; queue[tail++] = (uint32_t)w; }
        else g = gcd(g, (int64_t)lev[v] + 1 - lev[w]);
      }
    }
    if (!inside) continue;
    Comp k = {start[c + 1] - start[c], 0, 0, g, 1, terminal, 1};
    int8_t *val = must(malloc((size_t)g + 1));
    memset(val, -1, (size_t)g + 1);
    for (size_t q = start[c]; q < start[c + 1]; q++) {
      uint32_t v = order[q];
      int phase = label_of(S->key[v]) & 3, bit = (int)(window_of(S->key[v]) & 1);
      if (!skeleton_ok(window_of(S->key[v]), phase)) skeleton = 0;
      if (phase == 1) { k.phase1++; k.black1 += (size_t)bit; }
      if (!((reads >> phase) & 1)) continue;
      int64_t cls = lev[v] % g;
      if (val[cls] < 0) val[cls] = (int8_t)bit;
      else if (val[cls] != bit) k.passes = 0;
    }
    free(val);
    k.skeleton = skeleton;
    id[c] = (int32_t)kept;
    list[kept++] = k;
  }
  /* largest first, keeping the ids in step */
  size_t *rank = must(malloc((kept + 1) * sizeof(size_t)));
  for (size_t a = 0; a < kept; a++) rank[a] = a;
  for (size_t a = 1; a < kept; a++)
    for (size_t b = a; b > 0 && by_size(&list[rank[b - 1]], &list[rank[b]]) > 0; b--) {
      size_t t = rank[b]; rank[b] = rank[b - 1]; rank[b - 1] = t;
    }
  Comp *sorted = must(malloc((kept + 1) * sizeof(Comp)));
  int32_t *pos = must(malloc((kept + 1) * 4));
  for (size_t a = 0; a < kept; a++) { sorted[a] = list[rank[a]]; pos[rank[a]] = (int32_t)a; }
  if (comp_out) {
    int32_t *cmp = must(malloc((n + 1) * 4));
    for (size_t i = 0; i < n; i++) cmp[i] = id[comp[i]] < 0 ? -1 : pos[id[comp[i]]];
    *comp_out = cmp;
  }
  free(rank); free(pos); free(list); free(comp); free(start); free(order); free(lev); free(queue); free(id);
  *found = sorted;
  return kept;
}

/* ---- the free bits that the set sustains ---- */

#define MAX_LETTERS 60 /* 4 * 60 labels fit in the 8 bits above a window */
#define MAX_PERIOD 30  /* the longest words the ladder lists itself */

typedef struct { int len; uint64_t bits; } Word; /* bit i = the free bit of block i */

typedef struct {
  Word *list;
  size_t n, cap;
} Words;

static void push_word(Words *ws, Word w) {
  if (ws->n == ws->cap) {
    ws->cap = ws->cap ? 2 * ws->cap : 64;
    ws->list = must(realloc(ws->list, ws->cap * sizeof(Word)));
  }
  ws->list[ws->n++] = w;
}

static void print_word(Word w) {
  for (int i = 0; i < w.len; i++) putchar('0' + (int)((w.bits >> i) & 1));
}

/* No two 1s in a row, cyclically; primitive; and the least of its rotations (len <= MAX_PERIOD). */
static int golden_least_primitive(int len, uint64_t bits) {
  uint64_t all = ((uint64_t)1 << len) - 1;
  for (int i = 0; i < len; i++)
    if (((bits >> i) & 1) && ((bits >> ((i + 1) % len)) & 1)) return 0;
  for (int q = 1; q < len; q++)
    if (len % q == 0) {
      int same = 1;
      for (int i = 0; i < len; i++) same &= ((bits >> i) & 1) == ((bits >> (i % q)) & 1);
      if (same) return 0;
    }
  for (int r = 1; r < len; r++)
    if ((((bits >> r) | (bits << (len - r))) & all) < bits) return 0;
  return 1;
}

/* The words of `len` letters that golden_least_primitive accepts, not all 0, in increasing order of bits: letters
   len - 1 down to i + 1 are set in `bits`, and letter i is chosen 0 first, then 1 when letter i + 1 is 0. */
static void golden_words(int len, int i, uint64_t bits, Words *ws) {
  if (i < 0) {
    if (bits && golden_least_primitive(len, bits)) push_word(ws, (Word){len, bits});
    return;
  }
  golden_words(len, i - 1, bits, ws);
  if (i == len - 1 || !((bits >> (i + 1)) & 1)) golden_words(len, i - 1, bits | ((uint64_t)1 << i), ws);
}

/* The phase-1 nodes, each joined to the phase-1 nodes four moves inside the set lead to: forward and backward
   adjacency in compressed rows, with local ids 0 .. n1 - 1 in key order. */
typedef struct {
  size_t n1, first;
  uint32_t *fo, *ft, *bo, *bt;
  uint8_t *b;
} Blocks;

static void blocks_build(const Set *S, Blocks *B) {
  size_t first = 0, n1 = 0;
  while (first < S->n && label_of(S->key[first]) < 1) first++;
  while (first + n1 < S->n && label_of(S->key[first + n1]) == 1) n1++;
  B->n1 = n1;
  B->first = first;
  B->fo = must(calloc(n1 + 1, 4));
  B->b = must(malloc(n1 + 1));
  size_t cap = 4 * n1 + 16, e = 0;
  B->ft = must(malloc(cap * 4));
  for (size_t a = 0; a < n1; a++) {
    u128 front[32];
    int nf = 1;
    front[0] = window_of(S->key[first + a]);
    B->b[a] = (uint8_t)(front[0] & 1);
    for (int phase = 1, k = 0; k < 4; k++, phase = (phase + 1) & 3) {
      u128 next[32];
      int m = 0;
      for (int f = 0; f < nf; f++)
        for (int x = 0; x < 2; x++) {
          u128 s = step(front[f], phase, x);
          if (find(S, make_key((phase + 1) & 3, s)) < 0) continue;
          int dup = 0;
          for (int q = 0; q < m; q++) dup |= next[q] == s;
          if (!dup) next[m++] = s;
        }
      nf = m;
      memcpy(front, next, (size_t)m * sizeof(u128));
    }
    for (int f = 0; f < nf; f++) {
      int64_t j = find(S, make_key(1, front[f]));
      if (j < 0) continue;
      if (e == cap) { cap *= 2; B->ft = must(realloc(B->ft, cap * 4)); }
      B->ft[e++] = (uint32_t)((size_t)j - first);
    }
    B->fo[a + 1] = (uint32_t)e;
  }
  B->bo = must(calloc(n1 + 2, 4));
  B->bt = must(malloc((e + 1) * 4));
  for (size_t q = 0; q < e; q++) B->bo[B->ft[q] + 2]++;
  for (size_t a = 0; a < n1; a++) B->bo[a + 2] += B->bo[a + 1];
  for (size_t a = 0; a < n1; a++)
    for (uint32_t q = B->fo[a]; q < B->fo[a + 1]; q++) B->bt[B->bo[B->ft[q] + 1]++] = (uint32_t)a;
}

static void blocks_free(Blocks *B) {
  free(B->fo); free(B->ft); free(B->bo); free(B->bt); free(B->b);
}

/* The product nodes (a, i), a phase-1 node with b(a) = letter i, that start an infinite path (a, i) -> (a', i + 1 mod
   p); returns how many, and the shortest cycle in blocks through them (-1 when there are more than `limit`). */
static size_t sustained(const Blocks *B, Word w, int64_t *shortest, size_t limit) {
  size_t n1 = B->n1, p = (size_t)w.len, m = n1 * p, head = 0, tail = 0;
  uint8_t *cnt = must(calloc(m + 1, 1)), *alive = must(calloc(m + 1, 1));
  uint32_t *queue = must(malloc((m + 1) * 4));
  for (size_t a = 0; a < n1; a++)
    for (size_t i = 0; i < p; i++)
      alive[a * p + i] = B->b[a] == ((w.bits >> i) & 1);
  for (size_t a = 0; a < n1; a++)
    for (size_t i = 0; i < p; i++)
      if (alive[a * p + i])
        for (uint32_t q = B->fo[a]; q < B->fo[a + 1]; q++) cnt[a * p + i] += alive[(size_t)B->ft[q] * p + (i + 1) % p];
  for (size_t u = 0; u < m; u++)
    if (alive[u] && !cnt[u]) { alive[u] = 0; queue[tail++] = (uint32_t)u; }
  while (head < tail) {
    size_t u = queue[head++], a = u / p, i = u % p, pi = (i + p - 1) % p;
    for (uint32_t q = B->bo[a]; q < B->bo[a + 1]; q++) {
      size_t v = (size_t)B->bt[q] * p + pi;
      if (alive[v] && --cnt[v] == 0) { alive[v] = 0; queue[tail++] = (uint32_t)v; }
    }
  }
  size_t live = 0;
  for (size_t u = 0; u < m; u++) live += alive[u];
  *shortest = -1;
  if (live && live <= limit) {
    /* compact ids, then a breadth-first search from every live node at letter 0 (every cycle passes one) */
    uint32_t *ids = must(malloc((live + 1) * 4));
    size_t k = 0;
    for (size_t u = 0; u < m; u++) if (alive[u]) ids[k++] = (uint32_t)u;
    int64_t *dist = must(malloc((live + 1) * sizeof(int64_t)));
    uint32_t *bfs = must(malloc((live + 1) * 4));
    for (size_t q = 0; q < live; q++) dist[q] = -1;
    for (size_t src = 0; src < live; src++) {
      if (ids[src] % p) continue;
      size_t h = 0, t = 0;
      bfs[t++] = (uint32_t)src;
      dist[src] = 0;
      int64_t hit = -1;
      while (h < t && hit < 0) {
        size_t c = bfs[h++], u = ids[c], a = u / p, ni = (u % p + 1) % p;
        if (*shortest >= 0 && dist[c] + 1 >= *shortest) break;
        for (uint32_t q = B->fo[a]; q < B->fo[a + 1] && hit < 0; q++) {
          size_t v = (size_t)B->ft[q] * p + ni;
          if (!alive[v]) continue;
          size_t lo = 0, hi = live; /* binary search for v among the sorted ids */
          while (lo < hi) { size_t mid = (lo + hi) / 2; if (ids[mid] < v) lo = mid + 1; else hi = mid; }
          if (lo == src) hit = dist[c] + 1;
          else if (dist[lo] < 0) { dist[lo] = dist[c] + 1; bfs[t++] = (uint32_t)lo; }
        }
      }
      for (size_t q = 0; q < t; q++) dist[bfs[q]] = -1;
      if (hit >= 0 && (*shortest < 0 || hit < *shortest)) *shortest = hit;
    }
    free(ids); free(dist); free(bfs);
  }
  free(cnt); free(alive); free(queue);
  return live;
}

/* A word of 0s and 1s at *c, advancing *c past it; 0 when none is there. More than MAX_LETTERS letters is an error. */
static int parse_word(const char **c, Word *w) {
  w->len = 0; w->bits = 0;
  while (**c == '0' || **c == '1') {
    if (w->len == MAX_LETTERS) { fprintf(stderr, "a word of 1 to %d letters is needed\n", MAX_LETTERS); exit(2); }
    if (**c == '1') w->bits |= (uint64_t)1 << w->len;
    w->len++;
    (*c)++;
  }
  return w->len > 0;
}

/* ---- commands ---- */

static void ladder(int w0, int wmax, int reads, int pmax, int wtest, const char *list) {
  Words ws = {NULL, 0, 0};
  if (list && strcmp(list, "-") != 0) {
    const char *c = list;
    Word w;
    while (parse_word(&c, &w)) { push_word(&ws, w); if (*c == ',') c++; else break; }
    if (*c) { fprintf(stderr, "words of 0s and 1s separated by commas are needed\n"); exit(2); }
  } else {
    if (pmax > MAX_PERIOD) { fprintf(stderr, "a period of at most %d is needed\n", MAX_PERIOD); exit(2); }
    for (int len = 1; len <= pmax; len++) golden_words(len, len - 1, 0, &ws);
  }
  Word *words = ws.list;
  size_t nw = ws.n;
  Set S;
  W = w0;
  L = 4;
  start(&S);
  for (;;) {
    trim(&S);
    report_sizes(&S);
    Comp *list_c;
    index_build(&S);
    size_t kept = components(&S, reads, &list_c, NULL);
    for (size_t a = 0; a < kept; a++)
      printf("C %d %zu %lld %d %d %d %zu %zu\n", W, list_c[a].size, (long long)list_c[a].cycle, list_c[a].passes,
             list_c[a].terminal, list_c[a].skeleton, list_c[a].phase1, list_c[a].black1);
    free(list_c);
    if (nw && W >= wtest) {
      Blocks B;
      blocks_build(&S, &B);
      size_t kept_words = 0;
      for (size_t k = 0; k < nw; k++) {
        int64_t shortest;
        size_t live = sustained(&B, words[k], &shortest, 200000);
        if (live) {
          printf("S %d ", W); print_word(words[k]); printf(" %zu %lld\n", live, (long long)shortest);
          words[kept_words++] = words[k];
        } else {
          printf("D %d ", W); print_word(words[k]); printf("\n");
        }
      }
      nw = kept_words;
      blocks_free(&B);
    }
    index_free(&S);
    printf("P %d\n", W);
    fflush(stdout);
    if (W >= wmax) break;
    widen(&S);
  }
  free(S.key);
  free(words);
}

static void core(const char *text, int w0, int wmax) {
  Word w;
  const char *c = text;
  if (!parse_word(&c, &w) || *c) {
    fprintf(stderr, "a word of 1 to %d letters 0 and 1 is needed\n", MAX_LETTERS);
    exit(2);
  }
  for (int i = 0; i < w.len; i++) WORD[i] = (int)((w.bits >> i) & 1);
  Set S;
  W = w0;
  L = 4 * w.len;
  MODE = 3;
  CLOS = 0;
  start(&S);
  for (;;) {
    trim(&S);
    printf("K %d %zu\n", W, S.n);
    printf("P %d\n", W);
    fflush(stdout);
    if (S.n == 0 || W >= wmax) break;
    widen(&S);
  }
  free(S.key);
}

static void dump(int width, int reads) {
  Set S;
  W = width;
  L = 4;
  start(&S);
  trim(&S);
  index_build(&S);
  Comp *list_c;
  int32_t *comp;
  size_t kept = components(&S, reads, &list_c, &comp);
  for (size_t i = 0; i < S.n; i++)
    printf("N %d %llu %d\n", label_of(S.key[i]), (unsigned long long)window_of(S.key[i]), comp[i]);
  for (size_t a = 0; a < kept; a++)
    printf("C %d %zu %lld %d %d %d %zu %zu\n", W, list_c[a].size, (long long)list_c[a].cycle, list_c[a].passes,
           list_c[a].terminal, list_c[a].skeleton, list_c[a].phase1, list_c[a].black1);
  free(list_c); free(comp);
  index_free(&S);
  free(S.key);
}

/* Widths from w0 to wmax cells, within the windows a key holds. */
static void check_widths(int w0, int wmax) {
  if (w0 < 3 || w0 > wmax || wmax > 119) { fprintf(stderr, "widths of 3 to 119 cells are needed\n"); exit(2); }
}

int main(int argc, char **argv) {
  if (argc >= 10 && strcmp(argv[1], "ladder") == 0) {
    MODE = atoi(argv[2]);
    CLOS = atoi(argv[3]);
    check_widths(atoi(argv[4]), atoi(argv[5]));
    ladder(atoi(argv[4]), atoi(argv[5]), atoi(argv[6]), atoi(argv[7]), atoi(argv[8]), argv[9]);
  } else if (argc >= 5 && strcmp(argv[1], "core") == 0) {
    check_widths(atoi(argv[3]), atoi(argv[4]));
    core(argv[2], atoi(argv[3]), atoi(argv[4]));
  } else if (argc >= 6 && strcmp(argv[1], "dump") == 0) {
    MODE = atoi(argv[2]);
    CLOS = atoi(argv[3]);
    check_widths(atoi(argv[4]), atoi(argv[4]));
    dump(atoi(argv[4]), atoi(argv[5]));
  } else {
    fprintf(stderr, "usage: ladder MODE CLOS W0 WMAX READS PMAX WTEST WORDS | core WORD W0 WMAX"
                    " | dump MODE CLOS W READS\n");
    return 2;
  }
  return 0;
}
