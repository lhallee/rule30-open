---
title: The game decided phase by phase on the tables of one block excludes 1 0^11 1 0^13, 1 0^11 1 0^14, 1 0^12 1 0^13 and 0 1^4 0 1^16
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseLocalH
headline: [column_not_sparseLocalH, center_not_sparseLocalH, not_eventually_sparseLocalH]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/game.py, computations/bit_game.py, computations/sparse_remaining.py]
---

# The game decided phase by phase on the tables of one block excludes 1 0^11 1 0^13, 1 0^11 1 0^14, 1 0^12 1 0^13 and 0 1^4 0 1^16

In the orbit of a row with a leftmost 1, no column repeats $1\,0^{11}\,1\,0^{13}$, $1\,0^{11}\,1\,0^{14}$,
$1\,0^{12}\,1\,0^{13}$ or $0\,1^4\,0\,1^{16}$ from any time on, in any rotation (`column_not_sparseLocalH`). So the
center column of the single cell does not eventually repeat them (`center_not_sparseLocalH`, and
`not_eventually_sparseLocalH` in the kit's form `Rule30StripCertificates.EventuallyWord`). The first three blocks have
two 1s per period and periods 26, 27 and 27, and the last two 0s and period 22; they are among the 195 blocks for 1s and
the 143 for 0s of [SparsePeriods](SparsePeriods.md), and [SparseRemaining](SparseRemaining.md) rules them out with this
module. [The finite game](FiniteGame.md) excludes the first three at 6 cells and the last at 7, and none of them at
fewer. Neither the pinned kit nor another module of this repository excludes any of them; the kit's main branch, which
this repository does not pin, excludes all four (`Rule30RequiredGapFactor.sparse_cyclic_factor` the first three,
`Rule30BlackRunsLe8.no_black_run_ge16_len_le8_seed` the last).

## Statement

`sparseLocalH` lists each block as its least rotation `wordOf n bits`, with the width of its checks:

| Block | Least rotation | Period | Width | Pairs at one cell fewer |
|---|---|---:|---:|---:|
| $1\,0^{11}\,1\,0^{13}$ | $00000000000001000000000001$ | 26 | 6 | 24 |
| $1\,0^{11}\,1\,0^{14}$ | $000000000000001000000000001$ | 27 | 6 | 25 |
| $1\,0^{12}\,1\,0^{13}$ | $000000000000010000000000001$ | 27 | 6 | 25 |
| $0\,1^4\,0\,1^{16}$ | $0111101111111111111111$ | 22 | 7 | 1 |

The width is the least at which the game excludes the block (`game.least_width`). At one cell fewer, `game.bad_pairs`
finds the number of pairs in the last column: pairs of a component of the game that can hold a play and a phase at which
the column left of the repeating one takes both values.

- `column_not_sparseLocalH`: for each entry $((n, \mathit{bits}), K)$ of `sparseLocalH`, with $b$ = `wordOf n bits`, no
  column $k$ of the orbit of a row with a leftmost 1 has cell $b_{(t + s) \bmod n}$ at every time $t \ge T$, for any $T$
  and $s$.
- `center_not_sparseLocalH`, `not_eventually_sparseLocalH`: the same for `Rule30Prize.center`, and in the kit's form.

## Argument

The argument of [LocalPhases](LocalPhases.md): for each phase of each block the kernel checks `localCheck` in its own
declaration, and `column_not_local_list` turns the passing checks into the exclusions. Each check takes $D$ images of
one block's table and then a number of rounds of the refinement, with fuel 300. `phase_parameters` in
[computations/local_phases.py](../../computations/local_phases.py) chooses $D$ and the rounds phase by phase: the fewest
images after which the nodes of the phase show one value of the column left of the repeating one, or else the fewest
rounds of the refinement, with the fewest images after which they suffice.

At a phase whose cell is 1 no image is needed: the left column is then $1 - b_{\varphi + 1}$ whatever the cells to the
right. $1\,0^{11}\,1\,0^{13}$, $1\,0^{11}\,1\,0^{14}$ and $1\,0^{12}\,1\,0^{13}$ go as the blocks of
[SparseLocalG](SparseLocalG.md): at 6 cells every phase whose cell is 0 needs one round of the refinement, after one
image at the two phases just before a 1 and none at the others, with closures of at most 44 steps; each block takes 2
images. In $0\,1^4\,0\,1^{16}$ only the two phases whose cell is 0 need images: phase 0 needs 9 and phase 5 needs 20,
with no round; 29 images in all.

## In Lean

`Rule30Open.Columns.SparseLocalH`: for each block one theorem `w<block>_<φ>` per phase, the check
`localCheck (wordOf n bits) K D rounds 300 φ` by `decide +kernel`, and `w<block>` that gathers them; then
`sparseLocalH`, `sparseLocalH_phases`, `sparseLocalH_pos`, `column_not_sparseLocalH`, `center_not_sparseLocalH` and
`not_eventually_sparseLocalH`. The checks run one after another (`Elab.async false`).
`lake build Rule30Open.Columns.SparseLocalH` takes 38 seconds of CPU time and 104 seconds of wall time, with a peak of
388 MB, on a shared machine of 4 cores under a load of about 16.

## Relation to the kit

The pinned kit excludes none of the four, and no other module of this repository does:
`python -m computations.sparse_remaining` finds for each no exclusion in Lean of either. `kit_blocks(27)` in
[computations/game.py](../../computations/game.py), the kit's strip certificates, padded words, white-padding and
black-run families and blocks whose runs of 1s all last at least nine steps, holds none of them. The kit's other
families need longer periods than these blocks have, at most 27: its tails of at most six cells need at least 49 white
cells before them (`Rule30ShortTail`, `Rule30FiveTail`, `Rule30SixTailSharpened`), its suffix families at least 41, its
mixtures white runs of at least 29, and its arbitrary padding (`Rule30PaddedWords.no_padded_word` for a tail of seven
cells or more) more than $2^{140}$ white cells. In this repository [TailFamilies14](TailFamilies14.md) excludes
$1\,0^a\,1\,0^b$ only for $a \le 4$, and no block list or class theorem names a rotation of any of the four. For
$0\,1^4\,0\,1^{16}$ the kit's long-runs criterion (`Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs`)
needs every run of 1s to last at least 9 steps, and its black-run family (`Rule30BlackRuns`) a run of at least 18 1s
before a block of at most 8 cells; $1^{16}\,0\,1^4\,0$ has a run of 4 and its long run is 16. In this repository
[LongRuns](LongRuns.md) and [WallSegments](WallSegments.md) exclude $0\,1^a\,0\,1^b$ only for $a \le 3$ or $a \ge 9$,
and the test of [WallSets](WallSets.md) fails on it for windows of 2 to 9 cells (`--walls 9`).

The families of the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68), which this
repository does not pin, are read in its source; `kit_main` in
[computations/sparse_remaining.py](../../computations/sparse_remaining.py) writes each that reaches a pair as a
condition on the pair. Its `Rule30RequiredGapFactor.sparse_cyclic_factor` excludes the first three: a column of isolated
1s whose white runs are all at least 9 holds the runs 12, 10, 9 in a row arbitrarily late, and a cyclic list of two runs
does not. Its `Rule30GrammarRuns.not_eventually_grammar` also excludes them, since their white runs are at least 10. Its
`Rule30BlackRunsLe8.no_black_run_ge16_len_le8_seed` lowers the run of `Rule30BlackRuns` to 16 and excludes
$1^{16}\,0\,1^4\,0$, whose block after the run, $0\,1^4\,0$, has 6 cells.
`Rule30RunTransitionWindows.not_eventually_combined` excludes it too, since its run of 4 follows a run of at least 15
(`combined`), and the hypothesis of `Rule30LongRunTails.not_eventually_longRunTails` holds for it with strips of 7 cells
after 15 1s (`--tails 15`). This module excludes the four for this repository and the pinned kit, which have no such
theorem.

## Reproduce

```bash
python -m computations.local_phases --module SparseLocalH   # each block's least width and every phase, seconds
python -m computations.local_phases --lean SparseLocalH > Rule30Open/Columns/SparseLocalH.lean   # seconds
python -m computations.sparse_remaining   # the exclusion in Lean of every pair and the kit's main branch, 3 s
```

With `--walls 9` and `--tails 15` (2 s and 30 s) the last command prints the wall-set test and the long-run tails
criterion on the 0-blocks.
