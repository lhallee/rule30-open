---
title: A center column with at most two 1s in a period repeats one of 71 blocks, and one with at most two 0s one of 54
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseRemaining
headline: [SparseRemaining.center_sparse_ones, SparseRemaining.center_sparse_zeros]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable, Rule30WhiteEndNine]
evidence: [computations/sparse_remaining.py, computations/sparse_gaps.py, computations/local_phases.py]
---

# A center column with at most two 1s in a period repeats one of 71 blocks, and one with at most two 0s one of 54

Problem 1 asks whether the center column is eventually periodic. [SparsePeriods](SparsePeriods.md) reduces an eventual
period with at most two 1s, or at most two 0s, to one of 195 blocks $1\,0^a\,1\,0^b$ or one of 143 blocks
$0\,1^a\,0\,1^b$. This module rules out in Lean every block that an exclusion of the pinned kit or of this repository
reaches, the nine modules [SparseLocalA](SparseLocalA.md) to [SparseLocalI](SparseLocalI.md) among them, and keeps the
others in two explicit lists. If the center column is eventually periodic with at most two 1s in a period, it eventually
repeats one of the 71 blocks of `remainingOnes` (`center_sparse_ones`); with at most two 0s, one of the 54 blocks of
`remainingZeros` (`center_sparse_zeros`). Four of the 71 are excluded by a computation that is not in Lean ([the
remaining sparse blocks](../../findings/columns/sparse-remaining.md)).

## Statement

Write `pairBlock v a b` for the block $v\,\bar v^a\,v\,\bar v^b$ of [SparsePeriods](SparsePeriods.md).

1. `center_sparse_ones`: for every $T$ and $P > 0$, if `Rule30Prize.center` $(t + P) = $ `center` $t$ for every
   $t \ge T$ and the cells $T, \dots, T + P - 1$ hold at most two 1s, then there are $(a, b)$ in `remainingOnes` with
   $a + b + 2 = P$, or $a = b$ and $a + 1 = P$, such that the center column is eventually `pairBlock true a b`, in the
   kit's form `Rule30StripCertificates.EventuallyWord`.
2. `center_sparse_zeros`: the same with at most two 0s, `remainingZeros` and `pairBlock false a b`.

The lists, as pairs $(a, b)$ with $a \le b$:

- `remainingOnes`, 71 pairs: $(0, b)$ for $b$ = 1 to 5 and 7; $(1, b)$ for $b$ = 1 to 8; $(2, b)$ for $b$ = 2 to 15;
  $(3, b)$ for $b$ = 3 to 8; $(4, b)$ for $b$ = 4 to 14 and 16; $(5, b)$ for $b$ = 5 to 9 and 12; $(6, b)$ for $b$ = 6
  to 16; $(7, 8)$; and $(8, b)$ for $b$ = 8, 9, 11 to 14 and 16.
- `remainingZeros`, 54 pairs: $(0, b)$ for $b$ = 1 to 7; $(1, b)$ for $b$ = 1 to 7; $(2, b)$ for $b$ = 2 to 8; $(3, b)$
  for $b$ = 3 to 8; $(4, b)$ for $b$ = 4 to 10; $(5, b)$ for $b$ = 5 to 8; $(6, b)$ for $b$ = 6 to 15; $(7, 8)$; and
  $(8, b)$ for $b$ = 8 to 12.

The 125 pairs hold 121 distinct blocks up to rotation (`python -m computations.sparse_remaining`): the blocks $1\,0$,
$1\,0\,0$, $1\,1\,0$ and $1\,1\,0\,0$ have at most two 1s and at most two 0s in a period, and each is in both lists.

## Argument

1. **The reduction.** `SparsePeriods.center_few_ones` gives $(a, b)$ with $a \le b$, $0 < b$, $P \le 27$, and
   $a + b + 2 = P$ or $a = b$ and $a + 1 = P$, such that the center column is eventually `pairBlock true a b`.
2. **The cover.** `coverOnes` checks by `decide +kernel` that every such pair lies in `remainingOnes` or in
   `excludedOnes`, which holds the other 124 pairs.
3. **The exclusions.** `excludedOnes_not` excludes each pair of `excludedOnes` by its lemma `ones_a_b`. The lemma turns
   the eventual block into the form of the theorem it uses: `shift_form` reads the column, from some time on, as a word
   $w'$ from some phase, where $w'$ is the rotation of the block that the theorem names, or for $a = b$ the block
   $1\,0^a$ of half the length; `ew_of_shift` turns that form back into `EventuallyWord` for the kit's theorems. The
   docstring of each lemma names its theorem.
4. **The corollary.** In `center_sparse_ones` a pair of `excludedOnes` would contradict its lemma, so the pair lies in
   `remainingOnes`. The 0s go the same way with `coverZeros`, `excludedZeros` (89 pairs) and `excludedZeros_not`.

`choose` in [computations/sparse_remaining.py](../../computations/sparse_remaining.py) picks the exclusion of each pair,
in this order: [WallSets](WallSets.md) on the block itself, [TailFamilies14](TailFamilies14.md) for a tail after white
cells, a block list or class theorem of this repository, the kit's strip certificates and their table, and its white end
$1\,0^q$ for $q \ge 9$. The 213 excluded pairs come from these modules:

| Exclusion | 1s | 0s |
|---|---:|---:|
| `TailFamilies14.tail_thresholds_column` | 76 | 0 |
| `WallSets.center_wall_set_block` | 0 | 78 |
| the kit (`not_eventually_00000011`, `not_eventually_01111111`, `not_eventually_certTable`, `not_eventually_white_end_ge9`) | 2 | 3 |
| block lists and class theorems of 13 modules | 15 | 5 |
| SparseLocalA to SparseLocalI | 31 | 3 |
| in all | 124 | 89 |

The 13 modules are [BitBlocks19Wide](BitBlocks19Wide.md), [BitBlocks20Mid](BitBlocks20Mid.md),
[BitBlocks21Mid](BitBlocks21Mid.md), [BitBlocksLocal](BitBlocksLocal.md), [BitGame](BitGame.md),
[BitPhases20](BitPhases20.md), [BitPhases21](BitPhases21.md), [ClassBlocks17Split](ClassBlocks17Split.md),
[ClassBlocks17Wide](ClassBlocks17Wide.md), [ClassBlocks18](ClassBlocks18.md),
[ClassBlocks18Split](ClassBlocks18Split.md), [GameBlocks](GameBlocks.md) and [GameBlocksLong](GameBlocksLong.md). The
kit's exclusions and the block lists of BitBlocks19Wide, BitBlocks20Mid, BitBlocks21Mid, BitPhases20, BitPhases21 and
GameBlocksLong are stated for the center column, so the corollaries are too.

The four pairs $(5, 9)$, $(5, 12)$, $(8, 11)$ and $(8, 14)$ of 1s stay in `remainingOnes`. The finite game, its cyclic
classes or the game on the block read three times excludes them at 15 to 21 cells, but no Lean certificate of them is in
this repository: the checks of [LocalPhases](LocalPhases.md) for $(8, 14)$ at 19 cells and for $(5, 12)$ read three
times at 15 cells pass 3.5 GB at a single phase ([the remaining sparse
blocks](../../findings/columns/sparse-remaining.md)).

## In Lean

`Rule30Open.Columns.SparseRemaining`, in the namespace `Rule30Open.SparseRemaining`: `center_eq_cell`, `shift_form`,
`ew_of_shift`; the lemmas `ones_a_b` (124) and `zeros_a_b` (89); `remainingOnes`, `excludedOnes`, `excludedOnes_not`,
`coverOnes`; `remainingZeros`, `excludedZeros`, `excludedZeros_not`, `coverZeros`; `center_sparse_ones` and
`center_sparse_zeros`. The module is printed by `lean_module` and has 222 theorems. With the modules it imports built,
`lake build Rule30Open.Columns.SparseRemaining` takes 42 seconds of CPU time and 85 seconds of wall time, with a peak of
678 MB, on a shared machine of 4 cores under a load of about 14. `#print axioms` gives `propext`, `Classical.choice` and
`Quot.sound` for the two corollaries, and `propext` and `Quot.sound` for `coverOnes` and `coverZeros`.

## Relation to the kit

The kit states eventual words of the center column as `Rule30StripCertificates.EventuallyWord`, and its
`problem1_iff_no_word` reduces Problem 1 to excluding every word; the two corollaries keep that form. Five of the 213
exclusions are the kit's: $1\,1\,0^6$ (`Rule30StripCertificates.not_eventually_00000011`), $0\,1^7$
(`not_eventually_01111111`), $0\,0\,1^8$ and $0\,1\,0\,1^8$ (`Rule30StripCertificateTable.not_eventually_certTable`),
and $1\,0^9$ (`Rule30WhiteEndNine.not_eventually_white_end_ge9`). Neither part of the pinned kit lists the remaining
blocks or combines its exclusions with a bound on the period.

The kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68), which this
repository does not pin, excludes 17 of the 34 blocks of SparseLocalA to SparseLocalI: the 15 blocks of 1s whose two
white runs are both at least 9 (`Rule30RequiredGapFactor.sparse_cyclic_factor`) and $0\,1^4\,0\,1^{16}$ and
$0\,1^4\,0\,1^{17}$ (`Rule30BlackRunsLe8.no_black_run_ge16_len_le8_seed`). Its criterion
`Rule30SevenNineReset.excludes_of_iterate`, for isolated 1s whose white runs are all 7 or at least 9, gives six more,
$1\,0^7\,1\,0^b$ for $b$ from 13 to 18, with a check over two periods of the block that the commit does not state
(`reset_iterations`). As far as read, its families exclude none of the 125 remaining pairs (`kit_main`, which writes
each family as a condition on the pair), and none of them has the runs that the criterion needs. The hypotheses of
`Rule30RunTransitions.not_eventuallyWord_of_good` (`AllGood`) and `Rule30RunTransitionWindows.not_eventually_combined`
(`Combined`) hold for none of the 54 remaining blocks of 0s, and that of
`Rule30LongRunTails.not_eventually_longRunTails` holds for none of them with strips of 1 to 15 cells.

## Reproduce

```bash
python -m computations.sparse_remaining   # every pair, its exclusion and the kit's main branch, 3 s
python -m computations.sparse_remaining --lean > Rule30Open/Columns/SparseRemaining.lean   # 3 s
python -m computations.sparse_remaining --tails 15   # the long-run tails criterion on the blocks of 0s, 30 s
```
