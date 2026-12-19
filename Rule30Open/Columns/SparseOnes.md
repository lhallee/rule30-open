---
title: A period of 28 or more of any column of a row with a leftmost 1 holds at least three 1s
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseOnes
headline: [SparseOnes.three_ones, SparseOnes.center_three_ones, SparseOnes.after_four]
kit: new
kit_modules: [Rule30WhiteEndNine, Rule30WhiteRunEight, Rule30PaddedWords, Rule30ArbitraryWhitePadding, Rule30Jen]
evidence: [computations/sparse_gaps.py]
---

# A period of 28 or more of any column of a row with a leftmost 1 holds at least three 1s

In the orbit of a row with a leftmost 1, a column that repeats with period $P \ge 28$ from some time on reads 1 at least
three times in each period. So a column with at most two 1s in a period has period at most 27, which
[SparsePeriods](SparsePeriods.md) turns into finitely many blocks. The theorem and its method, a window of 12 cells
carried across four gaps between 1s, are from [skryl/rule30](https://github.com/skryl/rule30), which states it for every
column of every row with a leftmost 1 (`Rule30.Center.Two.at_least_three` in `Rule30/CenterTwo.lean`) and for the center
column (`center_three_ones`). The proof here is written separately, on the sets of windows of
[SparseGaps](SparseGaps.md).

## Statement

Take a row that is 1 at $m$ and 0 left of $m$, a column $k$, a time $T$ and a period $P \ge 28$, and write $a_t(x)$ for
the cell $x$ at time $t$.

- `three_ones`: if $a_{t+P}(k) = a_t(k)$ for all $t \ge T$, then $a_t(k) = 1$ for at least three of the times
  $t = T, \dots, T + P - 1$.
- `center_three_ones`: the same for `Rule30Prize.center`.
- `after_four`: if column $k$ reads 1 at $x_0 < \dots < x_4$, 0 strictly between consecutive ones, and
  $x_{i+2} - x_i \ge 28$ for $i \le 2$, then at every $t > x_4$ with 0 strictly between $x_4$ and $t$,
  $a_t(k + 1) = 1$ exactly when $t - x_4 - 1 \ge \min(x_4 - x_3 - 1, 2)$.

## Argument

1. **The certificate** (`certificate`). The kernel decides `check true 12 26 18 64 4 (fun _ _ => true) want` of
   SparseGaps, with $\mathrm{want}(h, i) = [\min(h, 2) \le i]$: windows of 12 cells, gaps of 18 steps or more in one
   class, any two consecutive gaps together at least 26 steps, and four levels. After four such gaps, every window
   reached $i$ steps after the last 1 has first cell 1 when $i \ge \min(h, 2)$ and 0 otherwise, where $h$ is the class
   of the last gap. The closures end within 3 rounds.
2. **After four gaps** (`after_four`). Statement 3 of SparseGaps with this check.
3. **Three 1s** (`three_ones`). Suppose a period holds at most two 1s. If it holds none, the column reads 0 from $T$ on,
   which `no_constant_column` excludes. Otherwise every window of $P$ steps from $T$ on holds one or two 1s, so with
   $P \ge 28 = M + 2$, `first_repeats` makes column $k + 1$ repeat with period $P$ from $T + 5P$ on. Columns $k$ and
   $k + 1$ would then both be eventually periodic, which Jen's theorem (`adjacent_columns`) excludes.

The check needs all of its parameters. With 10 or 11 cells (at three, four or five levels), with three levels, or with
a bound of 24 or 25 on two consecutive gaps (at four or five levels), the first window cell is not determined at any
top class ([SparseGaps](SparseGaps.md#top-classes)); with the bound 26 it is not determined at a top class of 13, 15 or
17 (`python -m computations.sparse_gaps --scan`). So at 12 cells and four or five levels the method gives no bound
below 28.

## In Lean

`Rule30Open.Columns.SparseOnes`, in the namespace `Rule30Open.SparseOnes`: `want`, the kernel check `certificate`
(`decide +kernel`), `after_four` from `final_sound`, `three_ones` from `first_repeats`, `no_constant_column` and
`adjacent_columns`, and `center_three_ones` through `evolve_single_center`. The module builds in 2.1 to 2.2 seconds
with a peak of 917 MB, most of it the kernel check (`lean` on the module, on a shared machine of 4 cores).

## Relation to the kit

The pinned kit excludes one 1 in a long period, the words $1\,0^q$ for $q \ge 9$
(`Rule30WhiteEndNine.not_eventually_white_end_ge9`), and states no bound for two 1s in a period. Its
`Rule30WhiteRunEight.no_white_run_11_ge8` and `Rule30PaddedWords.no_padded_word` exclude the words $0^r\,1\,0^a\,1$
once $r$ reaches a bound that depends on $a$: 8 for $a = 0$, 49 for $a = 1, 2$, 69 and 74 for $a = 3, 4$, and beyond
that `Rule30ArbitraryWhitePadding.paddingThreshold` of $a + 2$, which is exponential in $a$. So they exclude no block
$1\,0^a\,1\,0^{a+1}$ and bound no period with two 1s. The kit's main branch,
after the pinned commit, bounds a period of the center column with at most $K$ 1s by $2^{79K + 81}$
(`Rule30MarkedPeriods.period_by_black`). Jen's theorem is the kit's `Rule30Jen`, in its adjacent form of
[AdjacentColumns](AdjacentColumns.md).

## Reproduce

```bash
python -m computations.sparse_gaps          # the check in Python, and the first-cell table that `want` encodes
python -m computations.sparse_gaps --scan   # the parameters at which the first cell is determined
lake build Rule30Open.Columns.SparseOnes
```
