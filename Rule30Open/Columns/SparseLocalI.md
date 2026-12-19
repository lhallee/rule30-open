---
title: The game decided phase by phase on the tables of one block excludes 0 1^4 0 1^17 and 0 1^8 0 1^13
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseLocalI
headline: [column_not_sparseLocalI, center_not_sparseLocalI, not_eventually_sparseLocalI]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/game.py, computations/bit_game.py, computations/sparse_remaining.py]
---

# The game decided phase by phase on the tables of one block excludes 0 1^4 0 1^17 and 0 1^8 0 1^13

In the orbit of a row with a leftmost 1, no column repeats $0\,1^4\,0\,1^{17}$ or $0\,1^8\,0\,1^{13}$ from any time on,
in any rotation (`column_not_sparseLocalI`). So the center column of the single cell does not eventually repeat them
(`center_not_sparseLocalI`, and `not_eventually_sparseLocalI` in the kit's form
`Rule30StripCertificates.EventuallyWord`). The two blocks have two 0s per period and period 23; they are among the 143
blocks for 0s of [SparsePeriods](SparsePeriods.md), and [SparseRemaining](SparseRemaining.md) rules them out with this
module. [The finite game](FiniteGame.md) excludes the first at 7 cells and the second at 8, and neither at fewer.
Neither the pinned kit nor another module of this repository excludes either of them; the kit's main branch, which this
repository does not pin, excludes the first (`Rule30BlackRunsLe8.no_black_run_ge16_len_le8_seed`) and, as far as read,
not the second.

## Statement

`sparseLocalI` lists each block as its least rotation `wordOf n bits`, with the width of its checks:

| Block | Least rotation | Period | Width | Pairs at one cell fewer |
|---|---|---:|---:|---:|
| $0\,1^4\,0\,1^{17}$ | $01111011111111111111111$ | 23 | 7 | 1 |
| $0\,1^8\,0\,1^{13}$ | $01111111101111111111111$ | 23 | 8 | 1 |

The width is the least at which the game excludes the block (`game.least_width`). At one cell fewer, `game.bad_pairs`
finds the number of pairs in the last column: pairs of a component of the game that can hold a play and a phase at which
the column left of the repeating one takes both values.

- `column_not_sparseLocalI`: for each entry $((n, \mathit{bits}), K)$ of `sparseLocalI`, with $b$ = `wordOf n bits`, no
  column $k$ of the orbit of a row with a leftmost 1 has cell $b_{(t + s) \bmod n}$ at every time $t \ge T$, for any $T$
  and $s$.
- `center_not_sparseLocalI`, `not_eventually_sparseLocalI`: the same for `Rule30Prize.center`, and in the kit's form.

## Argument

The argument of [LocalPhases](LocalPhases.md): for each phase of each block the kernel checks `localCheck` in its own
declaration, and `column_not_local_list` turns the passing checks into the exclusions. Each check takes $D$ images of
one block's table and then a number of rounds of the refinement, with fuel 300. `phase_parameters` in
[computations/local_phases.py](../../computations/local_phases.py) chooses $D$ and the rounds phase by phase: the fewest
images after which the nodes of the phase show one value of the column left of the repeating one, or else the fewest
rounds of the refinement, with the fewest images after which they suffice.

At a phase whose cell is 1 no image is needed: the left column is then $1 - b_{\varphi + 1}$ whatever the cells to the
right. In both blocks only the two phases whose cell is 0 need work. In $0\,1^4\,0\,1^{17}$, as in $0\,1^4\,0\,1^{16}$
of [SparseLocalH](SparseLocalH.md), phase 0 needs 9 images and phase 5 needs 20, with no round; 29 images in all. In
$0\,1^8\,0\,1^{13}$ phase 0 needs 9 images and no round, and phase 9 one round of the refinement and no image, with
closures of at most 45 steps; 9 images in all.

## In Lean

`Rule30Open.Columns.SparseLocalI`: for each block one theorem `w<block>_<φ>` per phase, the check
`localCheck (wordOf n bits) K D rounds 300 φ` by `decide +kernel`, and `w<block>` that gathers them; then
`sparseLocalI`, `sparseLocalI_phases`, `sparseLocalI_pos`, `column_not_sparseLocalI`, `center_not_sparseLocalI` and
`not_eventually_sparseLocalI`. The checks run one after another (`Elab.async false`).
`lake build Rule30Open.Columns.SparseLocalI` takes 2 seconds of CPU time and 5 seconds of wall time, with a peak of 387
MB, on a shared machine of 4 cores under a load of about 16.

## Relation to the kit

The pinned kit excludes neither, and no other module of this repository does: `python -m computations.sparse_remaining`
finds for each no exclusion in Lean of either, and `kit_blocks(27)` in
[computations/game.py](../../computations/game.py) holds neither. The kit's long-runs criterion
(`Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs`) needs every run of 1s to last at least 9 steps, while
these blocks have a run of 4 or 8, and its black-run family (`Rule30BlackRuns`) needs a run of at least 18 1s before a
block of at most 8 cells, while their long runs are 17 and 13. In this repository [LongRuns](LongRuns.md) and
[WallSegments](WallSegments.md) exclude $0\,1^a\,0\,1^b$ only for $a \le 3$ or $a \ge 9$, the test of
[WallSets](WallSets.md) fails on both for windows of 2 to 9 cells (`--walls 9`), and no block list or class theorem
names a rotation of these blocks.

The families of the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68), which this
repository does not pin, are read in its source; `kit_main` in
[computations/sparse_remaining.py](../../computations/sparse_remaining.py) writes each that reaches a pair as a
condition on the pair. Its `Rule30BlackRunsLe8.no_black_run_ge16_len_le8_seed` lowers the run of `Rule30BlackRuns` to 16
and excludes $1^{17}\,0\,1^4\,0$, whose block after the run has 6 cells;
`Rule30RunTransitionWindows.not_eventually_combined` excludes it too, and the hypothesis of
`Rule30LongRunTails.not_eventually_longRunTails` holds for it with strips of 7 cells after 15 1s. None of the three
reaches $1^{13}\,0\,1^8\,0$, whose long run is 13 and whose block after it has 10 cells. At its 0 after the run of 8,
`Rule30RunTransitions.not_eventuallyWord_of_good` needs one of the windows of `AllGood` and
`Rule30RunTransitionWindows.not_eventually_combined` such a window or a run of at least 14 before the 8, while the run
before it is 13 (`all_good` and `combined` in
[computations/sparse_remaining.py](../../computations/sparse_remaining.py)); the hypothesis of
`Rule30LongRunTails.not_eventually_longRunTails` holds with no strip of 1 to 15 cells and no threshold (`--tails 15`).
The other families of that commit do not reach it either, as far as read: `Rule30LongRunTails.not_eventually_pairTails`
needs the block after a run of at least 9 1s to be $0^q$ or $0^c\,1\,1\,0^d$ with $c$ odd, and
`Rule30ShieldDiodeMixtures.not_eventually_sub9_mixture_center` the block $0\,1\,0$. `Rule30SparseWhitePeriods` bounds a
period with two 0s by 32, above 23, and `Rule30CrystalBridge.two_crystal_bridge` would need a run of at least 90 1s.
This module excludes $0\,1^4\,0\,1^{17}$ for this repository and the pinned kit, and $0\,1^8\,0\,1^{13}$ for them and
for the kit's main branch as far as read.

## Reproduce

```bash
python -m computations.local_phases --module SparseLocalI   # each block's least width and every phase, seconds
python -m computations.local_phases --lean SparseLocalI > Rule30Open/Columns/SparseLocalI.lean   # seconds
python -m computations.sparse_remaining   # the exclusion in Lean of every pair and the kit's main branch, 3 s
```

With `--walls 9` and `--tails 15` (2 s and 30 s) the last command prints the wall-set test and the long-run tails
criterion on the 0-blocks.
