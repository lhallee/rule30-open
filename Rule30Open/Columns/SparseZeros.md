---
title: A period of 24 or more of any column of a row with a leftmost 1 holds at least three 0s
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseZeros
headline: [SparseZeros.three_zeros, SparseZeros.center_three_zeros, SparseZeros.after_two]
kit: new
kit_modules: [Rule30BlackRuns, Rule30FiniteBlackRuns, Rule30Jen]
evidence: [computations/sparse_gaps.py]
---

# A period of 24 or more of any column of a row with a leftmost 1 holds at least three 0s

In the orbit of a row with a leftmost 1, a column that repeats with period $P \ge 24$ from some time on reads 0 at least
three times in each period. So a column with at most two 0s in a period has period at most 23, which
[SparsePeriods](SparsePeriods.md) turns into finitely many blocks. The theorem and its method are from
[skryl/rule30](https://github.com/skryl/rule30), which states it for every column of every row with a leftmost 1
(`Rule30.Center.Zeros.weight_bound` with $k = 0$, in `Rule30/CenterZeros.lean`) and for the center column
(`center_three_zeros`). The method is a window of 7 cells carried across the 23 steps before a 0, which fixes the cell
beside the column at that 0 when those steps hold at most one other 0, followed by left permutivity and a fact of Jen's
type, that the column to the left fails to repeat at arbitrarily late times. The proof here is written separately, on
the sets of windows of [SparseGaps](SparseGaps.md).

## Statement

Take a row that is 1 at $m$ and 0 left of $m$, a column $k$, a time $T$ and a period $P \ge 24$, and write $a_t(x)$ for
the cell $x$ at time $t$.

- `three_zeros`: if $a_{t+P}(k) = a_t(k)$ for all $t \ge T$, then $a_t(k) = 0$ for at least three of the times
  $t = T, \dots, T + P - 1$.
- `center_three_zeros`: the same for `Rule30Prize.center`.
- `after_two`: if column $k$ reads 0 at $d < e$, and 1 strictly between $d$ and $e$ and strictly between $e$ and a time
  $t \ge d + 24$, then $a_t(k + 1) = 1$ exactly when $t - e - 1$ is even and at most 6.

## Argument

1. **The certificate** (`certificate`). The kernel decides `check false 7 22 23 64 1 (compat 22 23) want` of
   SparseGaps, with $\mathrm{want}(h, i) = [i \text{ even and } i \le 6]$: windows of 7 cells, gaps of 23 steps or more
   in one class, and one level, so one gap of 1s between two 0s with any window at the first. Cell $k + 1$, $i$ steps of
   1 after the second 0, is then $\mathrm{want}(h, i)$ wherever the class $h$ of the gap and $i$ fit: $h + i \ge 22$, or
   one of them is 23. The sets of class 23 hold their own images with no added round.
2. **After two 0s** (`after_two`). The chain of rare times $d < e$ and statement 3 of SparseGaps; $t \ge d + 24$ is
   the fit.
3. **Three 0s** (`three_zeros`). Suppose a period holds at most two 0s. If it holds none, the column reads 1 from $T$
   on, which `no_constant_column` excludes. Otherwise every window of $P$ steps from $T$ on holds one or two 0s, and
   with $P \ge 24 = M + 2$, `first_repeats_rare` gives $a_{t+P}(k + 1) = a_t(k + 1)$ at every $t \ge T + 2P$ with
   $a_t(k) = 0$. By left permutivity, $a_t(k - 1) = a_{t+1}(k) \oplus (a_t(k) \lor a_t(k + 1))$ (`left_cell`). Where
   $a_t(k) = 1$ the right side does not depend on cell $k + 1$, and where $a_t(k) = 0$ cell $k + 1$ repeats, so column
   $k - 1$ repeats with period $P$ from $T + 2P$ on. Columns $k - 1$ and $k$ would then both be eventually periodic,
   which Jen's theorem (`adjacent_columns`) excludes.

The check needs its parameters. At 5 or 6 cells, and with a bound of 21 on the two gaps at 7 to 11 cells and one or
two levels, the cell beside the column is not determined at any top class ([SparseGaps](SparseGaps.md#top-classes)).
With a top class of 15 it is not determined, and a top class of 18 also works
(`python -m computations.sparse_gaps --scan`). So at 7 to 11 cells and one or two levels the method gives no bound
below 24.

## In Lean

`Rule30Open.Columns.SparseZeros`, in the namespace `Rule30Open.SparseZeros`: `want`, the kernel check `certificate`
(`decide +kernel`), `after_two` from `final_sound` with a chain of two 0s, `three_zeros` from `first_repeats_rare`,
`left_cell`, `no_constant_column` and `adjacent_columns`, and `center_three_zeros` through `evolve_single_center`. The
module builds in 1.2 to 1.3 seconds with a peak of 440 MB (`lean` on the module, on a shared machine of 4 cores).

## Relation to the kit

The pinned kit excludes one 0 in a long period, the words $0\,1^k$ for $k \ge 9$
(`Rule30BlackRuns.not_eventually_zero_ones`), and states no bound for two 0s in a period. Two of its theorems for every
column of a row with a leftmost 1 give one. Write the block as $0\,1^a\,0\,1^b$ with $a \le b$. The long-runs
criterion (`Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs`) excludes it when $b \ge 9$ and $a = 0$ or
$a \ge 9$, and Theorem B (`Rule30FiniteBlackRuns.no_long_black_run`) excludes it for $1 \le a \le 8$ once
$b \ge 9 \lfloor (a + 12)/2 \rfloor$, which is at most 90. So a period with one or two 0s is at most
$8 + 89 + 2 = 99$ (`python -m computations.sparse_gaps --blocks`), and this module lowers that to 23. The kit's main
branch, after the pinned commit, has the bound 23: `Rule30FivePairRelay.periodSpan` bounds an eventual period of any
column of a row with a leftmost 1 by `span` of the number of 0s in a period, and `span 2 = 23` (`shortSpans`). Its proof
checks strips of 9 and 11 cells in the kernel and goes through the masked Jen theorem
(`Rule30FiniteMaskedJen.masked_jen`); the proof here, by the method of skryl/rule30, uses a check of 7 cells across the
23 steps before a 0 and Jen's theorem on the column to the left.

## Reproduce

```bash
python -m computations.sparse_gaps          # the check in Python, and the first-cell table that `want` encodes
python -m computations.sparse_gaps --scan   # the parameters at which the cell beside the column is determined
lake build Rule30Open.Columns.SparseZeros
```
