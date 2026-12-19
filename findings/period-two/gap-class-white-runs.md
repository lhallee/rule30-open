---
title: Over the gap class the white runs of sideways column k are at most 30 for k up to 201 and grow about 0.12 per depth, consistent with the slope hypothesis of GapSlope by a wide margin
category: period-two
problems: [1]
status: computed
formalization: partial
evidence: [computations/gap_slope.py, computations/gap_slope.c]
---

# Over the gap class the white runs of sideways column k are at most 30 for k up to 201 and grow about 0.12 per depth, consistent with the slope hypothesis of GapSlope by a wide margin

[GapSlope](../../Rule30Open/PeriodTwo/GapSlope.md) proves `CQ01Empty` from kit main's gap law of the white right half
and the slope hypothesis `FirstSlope GapOK`: that $k - L^0_k$ is unbounded, where $L^0_k$ is the longest white run of
sideways column $k$ that starts at a block start $2s_1$, over the columns of the gap class. Computed exactly for
$k = 2, \dots, 201$, with $L_k$ the longest white run from any time:

- $L_k \le 30$, the largest at $k = 181$. The least-squares line over $40 \le k \le 201$ is $0.124\,k + 1.98$, and
  $L_k \le 3k/20 + 8.4$ at every $k \le 201$.
- $L^0_k \le 30$, also at $k = 181$, with the line $0.128\,k + 0.77$ and $L^0_k \le k/4 + 7$. $L^0_k = L_k$ at 79 of
  the 200 depths, and $L_k - L^0_k \le 8$.
- For kit main's refinement `TwoWordsOK`, the class of `CQ01Empty_of_twoWordsSlope`, computed for $k = 2, \dots, 255$:
  $L_k \le 18$ for $k \le 254$ and $L_{255} = 23$, with the line $0.056\,k + 3.18$ and $L_k \le k/10 + 8.6$; $L^0_k$ is
  at most 18 for $k \le 254$ and 22 at $k = 255$, with the line $0.061\,k + 1.33$.
- With no law of the free bits, $L_k$ reaches the search's cap of 1,000 at every $k \le 34$, and so does $L^0_k$, except
  $L^0_2 = 0$ and $L^0_6 = 1$. In Lean, GapSlope proves that without a law the window form of the bound fails at every
  $k \ge 2$ and the first-run form at every $k \ge 3$ other than 6, so that the slope hypothesis is false without a
  law.

| $k$ | 2 | 10 | 20 | 40 | 60 | 80 | 100 | 120 | 140 | 160 | 181 | 200 | 201 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| gap windows of length $k - 1$ | 3 | 13 | 31 | 182 | 1,073 | 6,312 | 37,115 | 218,323 | 1,284,250 | 7,553,952 | 48,359,002 | 261,357,596 | 284,451,696 |
| gap $L_k$ | 8 | 4 | 3 | 7 | 7 | 18 | 13 | 17 | 17 | 23 | 30 | 26 | 29 |
| gap $L^0_k$ | 0 | 2 | 3 | 5 | 5 | 18 | 12 | 16 | 17 | 22 | 30 | 25 | 28 |
| `TwoWordsOK` $L_k$ | 8 | 4 | 3 | 7 | 6 | 9 | 6 | 8 | 17 | 16 | 14 | 14 | 15 |
| `TwoWordsOK` $L^0_k$ | 0 | 2 | 3 | 5 | 4 | 9 | 4 | 8 | 17 | 15 | 14 | 13 | 15 |

The largest $L_k$ of the gap class in each stretch of 20 depths from $k = 2$ to 201 is 9, 9, 9, 18, 19, 19, 23, 27, 30
and 29. So `FirstRunBound GapOK k (L^0_k + 1)` holds at every $k$ from 2 to 201 by computation (and at $k = 1$, where
column 1 is the column itself, black at $2s_1$, by `firstRunBound_one`), and $k - L^0_k$ reaches 175, at $k = 198$ to
200. The slope hypothesis asks that $k - L^0_k$ be unbounded; the numbers are evidence for it, not a proof, and no
finite computation of this kind proves it
([the slope route by computation](../../negative-results/period-two/slope-by-computation.md)).

## Method

A column $y$ of the gap class is black at the even times, and the complement of its values at the odd times,
$u(s) = 1 - y(2s + 1)$, is a factor of a concatenation of the blocks $A = 100$ and $B = 10000$ (kit main's `GapOK`);
`TwoWordsOK` also excludes the block words $AA$ and $ABBA$. The sideways columns are the kit's `recon`:
$\mathrm{col}_0 = 0$, $\mathrm{col}_1 = y$ and
$\mathrm{col}_{j+1}(t) = \mathrm{col}_j(t + 1) \oplus (\mathrm{col}_j(t) \lor \mathrm{col}_{j-1}(t))$, and
$\mathrm{col}_k(t)$ reads $y$ on $[t, t + k)$ (the kit's `recon_local`). Rule 30 is permutive in its left input, so
$\mathrm{col}_k(t) = y(t + k - 1) \oplus F(y(t), \dots, y(t + k - 2))$ for a function $F$ of the other values, and a
white cell $\mathrm{col}_k(a + i)$ forces $y(a + k - 1 + i)$. The white run of $\mathrm{col}_k$ from $a$ is therefore
the number of forced values that the class accepts one after the other, starting from the window
$y(a), \dots, y(a + k - 2)$, and $L_k$ is the largest such run over the windows of length $k - 1$ that the class allows
at an even or an odd start $a$; $L^0_k$ is the same over the windows that start at a block start.

[gap_slope.py](../../computations/gap_slope.py) builds a deterministic automaton on $u$ for the class from its blocks by
a subset construction (9 states for the gap class, 5 for the windows from a block start, 47 and 34 for `TwoWordsOK`),
and [gap_slope.c](../../computations/gap_slope.c) searches every window of the class depth first. It keeps the window as
two anti-diagonals of the sideways columns, so that each forced value costs $O(k / 64)$ word operations, and reports
$L_k$, the number of windows that attain it, and the first of them.

The tests check the automata against the concatenations of blocks, the search against a brute force that lists the
windows from the blocks and computes $\mathrm{col}_k$ on each by the recursion, for both forms and $k \le 40$, and the
attaining windows for $k \le 30$. The `check` mode of the module runs the same brute force further: it agrees with the
search on $L_k$ and $L^0_k$ for $k \le 100$ in the gap class and $k \le 140$ for `TwoWordsOK`.

Heuristic: the windows of length $k - 1$ number about $2^{hk}$, with $h = \frac12 \log_2 \lambda = 0.1278$ and
$\lambda = 1.19386$ the growth rate of the concatenations of $A$ and $B$ ($\lambda^5 = \lambda^2 + 1$); the counts fit
$\log_2(\text{windows}) = 0.1278\,k + 2.40$ over $40 \le k \le 201$. If each forced value were accepted with
probability $1/2$, independently, the longest run $r$ would satisfy $2^{h(k + r) - r} \approx 1$, so
$r \approx h k / (1 - h) = 0.147\,k$, against the measured 0.124. For `TwoWordsOK` the counts fit
$\log_2(\text{windows}) = 0.0662\,k + 3.28$ over $40 \le k \le 255$, which predicts $0.071\,k$, against the measured
0.056. The `table` mode prints these lines.

## What it means

With kit main's gap law of the white right half, the slope route turns `CQ01Empty` into a statement about the gap
class alone, and the data fit it with a wide margin: the runs grow with a slope near 0.12 for the gap class and 0.06
for `TwoWordsOK`, where a linear bound with any slope below 1 from some depth on would do (`firstSlope_of_linear`). The
runs are a little shorter than a random model of the windows predicts, so the data show no structure that would make
the bound easy, only that it is not close to failing. Each depth is a separate finite search over about
$2^{0.128 k}$ windows, so the computation can only illustrate the bound; a proof has to hold for every $k$ at once.
Without a law of the free bits the slope hypothesis is false (`not_firstSlope_free`), so such a proof has to use the
gap law.

This is not the run bound that
[the inverse diagonal over the gap shift](../../negative-results/period-two/gap-inverse-runs.md) refutes. That entry
refutes a uniform bound on the constant runs of the kit's inverse diagonal over the same gap shift and expects their
records to keep growing about linearly (a heuristic). The slope route asks for no uniform bound, only that
$k - L^0_k$ be unbounded, which runs that grow linearly with a slope of about 0.12 allow.

## Reproduce

```bash
python -m computations.gap_slope table --cls gap --kmax 201
python -m computations.gap_slope table --cls twowords --kmax 255
python -m computations.gap_slope table --cls binary --kmax 34 --cap 1000
python -m computations.gap_slope check --cls gap --kmax 100
python -m computations.gap_slope check --cls twowords --kmax 140
```

Each `table` prints $L_k$, $L^0_k$, the window counts and an attaining window for every $k$, then the least-squares
lines of $L_k$, of $L^0_k$ and of $\log_2$ of the window counts, with the slope that the fair-coin model predicts. The
gap table takes about 7 min of CPU time on one core (12 to 14 min of wall time on a loaded four-core machine), the
`TwoWordsOK` table 3 s, the table without a law under a second, the gap check 3 min 14 s and the `TwoWordsOK`
check 35 s.
