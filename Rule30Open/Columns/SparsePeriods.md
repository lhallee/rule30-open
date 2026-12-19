---
title: A column of a row with a leftmost 1 with at most two 1s in a period has period at most 27, with at most two 0s at most 23, and repeats one of finitely many blocks
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparsePeriods
headline: [SparsePeriods.reduce, SparsePeriods.few_ones, SparsePeriods.few_zeros, SparsePeriods.center_few_ones, SparsePeriods.center_few_zeros]
kit: new
kit_modules: [Rule30StripCertificates, Rule30WhiteEndNine, Rule30WhiteRunEight, Rule30PaddedWords, Rule30BlackRuns, Rule30FiniteBlackRuns]
evidence: [computations/sparse_gaps.py]
---

# A column of a row with a leftmost 1 with at most two 1s in a period has period at most 27, with at most two 0s at most 23, and repeats one of finitely many blocks

Problem 1 asks whether the center column is eventually periodic. For the eventual periods with at most two 1s in a
period, or at most two 0s, it comes down to finitely many blocks. A column that repeats with period $P$ and reads a
value $v$ once or twice in a period repeats, from some time on, a block $v\,\bar v^a\,v\,\bar v^b$ with $a \le b$, where
$\bar v$ is the other value. In the orbit of a row with a leftmost 1, [SparseOnes](SparseOnes.md) and
[SparseZeros](SparseZeros.md) bound the period by 27 for 1s and by 23 for 0s, so the column repeats one of 195 blocks
$1\,0^a\,1\,0^b$ or one of 143 blocks $0\,1^a\,0\,1^b$.

## Statement

Write `pairBlock v a b` for the block $v\,\bar v^a\,v\,\bar v^b$, and say that column $k$ repeats a block $w$ from $t_0$
on (`Repeats`) when $a_t(k)$ is letter $(t - t_0) \bmod |w|$ of $w$ for every $t \ge t_0$.

1. `reduce`: for every row, if column $k$ repeats with period $P$ from $T$ on and reads $v$ once or twice in
   $T, \dots, T + P - 1$, then from some $t_0 \ge T$ on it repeats `pairBlock v a b` with $a \le b$, and
   $a + b + 2 = P$ (two $v$ in a period), or $a = b$ and $a + 1 = P$ (one $v$, the block $v\,\bar v^a$ written twice).
2. `few_ones`: for a row with a leftmost 1, if column $k$ repeats with period $P > 0$ from $T$ on and reads 1 at most
   twice in a period, then $P \le 27$, and the column repeats `pairBlock true a b` as in 1, with $b > 0$.
3. `few_zeros`: the same with at most two 0s in a period, $P \le 23$, and `pairBlock false a b`.
4. `center_few_ones`, `center_few_zeros`: the same for `Rule30Prize.center`, in the kit's form
   `Rule30StripCertificates.EventuallyWord (pairBlock v a b)`.

## Argument

1. **The reduction** (`reduce`). Let $s \ge T$ be a time in the first period at which the column reads $v$. The period
   from $s$ holds as many $v$ as the first one (`count_window`). If it holds one, the column reads $v$ at $s$ and
   $s + P$ and $\bar v$ at the other times of $s, \dots, s + 2P - 1$, which is `pairBlock v (P - 1) (P - 1)`. If it
   holds two, at $s$ and $s' < s + P$, take $a = s' - s - 1$ and $b = s + P - s' - 1$, so $a + b + 2 = P$. When
   $a \le b$ the column reads `pairBlock v a b` from $s$; otherwise it reads `pairBlock v b a` from $s'$, since the next
   $v$ after $s'$ is $s + P$. In each case the column holds the block on one length of it and repeats with that length,
   so it repeats the block (`repeats_of_window`).
2. **The bounds** (`few_ones`, `few_zeros`). A period of 28 or more holds three 1s (`SparseOnes.three_ones`), and one of
   24 or more three 0s (`SparseZeros.three_zeros`). A column never reads one value from some time on
   (`no_constant_column`), so it reads 1, or 0, at least once in a period, and it does not repeat the block $v\,v$,
   `pairBlock v 0 0`, which would make it read $v$ from some time on (`repeats_constant`); hence $b > 0$.
3. **The center column.** Column 0 of the single cell is `Rule30Prize.center` (`evolve_single_center`), and `Repeats`
   for it is the kit's `EventuallyWord` (`eventuallyWord_of_repeats`, through `evolve_single_eq_cell`).

The pairs $(a, b)$ with $0 < b$, $a \le b$, and $a + b + 2 \le 27$ or $a = b < 27$ give 195 distinct blocks for 1s; with
23 in place of 27 they give 143 for 0s (`python -m computations.sparse_gaps --blocks`; the test compares them with the
periodic columns of all words of these lengths with one or two 1s, or 0s).

## In Lean

`Rule30Open.Columns.SparsePeriods`, in the namespace `Rule30Open.SparsePeriods`: `pairBlock`, `pairBlock_length`,
`pairBlock_getD`; `Repeats`, `repeats_of_window`, `eventuallyWord_of_repeats`, `repeats_constant`; `reduce`;
`few_ones`, `few_zeros`, `single_period`, `center_few_ones` and `center_few_zeros`. The module builds in 1.5 to 2.4
seconds with a peak of 363 MB (`lean` on the module, on a shared machine of 4 cores).

## Relation to the kit

The kit states eventual words of the center column as `Rule30StripCertificates.EventuallyWord`, and its
`problem1_iff_no_word` reduces Problem 1 to excluding every word; `center_few_ones` and `center_few_zeros` give the
words for these periods in that form.

Uniform exclusions in Lean already rule out some of the blocks for the center column
(`python -m computations.sparse_gaps --blocks`). For 1s they rule out 77 of the 195: $1\,0^q$ for $q \ge 9$ (the kit's
`Rule30WhiteEndNine.not_eventually_white_end_ge9`), $1\,1\,0^b$ for $b \ge 8$ (its
`Rule30WhiteRunEight.no_white_run_11_ge8`), and $1\,0^a\,1\,0^b$ for $a = 1, 2, 3, 4$ from $b = 9, 16, 11, 17$
(`TailFamilies14.tail_thresholds_column`, [TailFamilies14](TailFamilies14.md)). The kit's other padded words
(`Rule30PaddedWords.no_padded_word`) start at 49 white cells and add none of them. For 0s they rule out 64 of the 143:
$0\,1^k$ for $k \ge 9$, and $0\,1^a\,0\,1^b$ for $a = 0$ or $a \ge 9$ with $b \ge 9$, by the kit's long-runs criterion
(`Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs`, and [LongRuns](LongRuns.md) here), and
$0\,1^a\,0\,1^b$ for $a = 1, 2, 3$ with $b \ge 9$, which are the blocks $1^b\,0\,1^a\,0$ of
`WallSegments.run_family_column` ([WallSegments](WallSegments.md)). All of these but the two kit modules for 1s hold for
every column of every row with a leftmost 1. The game modules of this repository exclude more of the blocks, among them
[GameBlocks](GameBlocks.md), [BitGame](BitGame.md) and [BitBlocksLocal](BitBlocksLocal.md), whose three blocks
$1\,0^8\,1\,0^{10}$, $1\,0^4\,1\,0^{15}$ and $1\,0^8\,1\,0^{15}$ are in the list of 195 and not among the 77.
[SparseRemaining](SparseRemaining.md) combines these exclusions and those of [SparseLocalA](SparseLocalA.md) to
SparseLocalI with the lists, and leaves 71 of the 195 blocks for 1s and 54 of the 143 for 0s; [a
finding](../../findings/columns/sparse-remaining.md) runs the game on those.
