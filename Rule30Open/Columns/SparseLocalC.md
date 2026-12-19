---
title: The game decided phase by phase on the tables of one block excludes 1 0^6 1 0^19, 1 0^7 1 0^13, 1 0^7 1 0^14 and 1 0^7 1 0^15
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseLocalC
headline: [column_not_sparseLocalC, center_not_sparseLocalC, not_eventually_sparseLocalC]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/game.py, computations/bit_game.py, computations/sparse_remaining.py]
---

# The game decided phase by phase on the tables of one block excludes 1 0^6 1 0^19, 1 0^7 1 0^13, 1 0^7 1 0^14 and 1 0^7 1 0^15

In the orbit of a row with a leftmost 1, no column repeats $1\,0^6\,1\,0^{19}$, $1\,0^7\,1\,0^{13}$, $1\,0^7\,1\,0^{14}$
or $1\,0^7\,1\,0^{15}$ from any time on, in any rotation (`column_not_sparseLocalC`). So the center column of the single
cell does not eventually repeat them (`center_not_sparseLocalC`, and `not_eventually_sparseLocalC` in the kit's form
`Rule30StripCertificates.EventuallyWord`). The blocks have two 1s per period and periods 27, 22, 23 and 24; they are
among the 195 blocks for 1s of [SparsePeriods](SparsePeriods.md), and [SparseRemaining](SparseRemaining.md) rules them
out with this module. [The finite game](FiniteGame.md) excludes each of them at 8 cells and at no fewer. Neither the
pinned kit nor another module of this repository excludes any of them. The kit's main branch states no exclusion of
them, as far as read, but for the last three its criterion `Rule30SevenNineReset.excludes_of_iterate` needs only a check
over two periods of the block, which it does not state and which holds in `python -m computations.sparse_remaining`.

## Statement

`sparseLocalC` lists each block as its least rotation `wordOf n bits`, with the width of its checks:

| Block | Least rotation | Period | Width | Pairs at one cell fewer |
|---|---|---:|---:|---:|
| $1\,0^6\,1\,0^{19}$ | $000000000000000000010000001$ | 27 | 8 | 1 |
| $1\,0^7\,1\,0^{13}$ | $0000000000000100000001$ | 22 | 8 | 8 |
| $1\,0^7\,1\,0^{14}$ | $00000000000000100000001$ | 23 | 8 | 8 |
| $1\,0^7\,1\,0^{15}$ | $000000000000000100000001$ | 24 | 8 | 8 |

The width is the least at which the game excludes the block (`game.least_width`). At one cell fewer, `game.bad_pairs`
finds the number of pairs in the last column: pairs of a component of the game that can hold a play and a phase at which
the column left of the repeating one takes both values.

- `column_not_sparseLocalC`: for each entry $((n, \mathit{bits}), K)$ of `sparseLocalC`, with $b$ = `wordOf n bits`, no
  column $k$ of the orbit of a row with a leftmost 1 has cell $b_{(t + s) \bmod n}$ at every time $t \ge T$, for any $T$
  and $s$.
- `center_not_sparseLocalC`, `not_eventually_sparseLocalC`: the same for `Rule30Prize.center`, and in the kit's form.

## Argument

The argument of [LocalPhases](LocalPhases.md): for each phase of each block the kernel checks `localCheck` in its own
declaration, and `column_not_local_list` turns the passing checks into the exclusions. Each check takes $D$ images of
one block's table and then a number of rounds of the refinement, with fuel 300. `phase_parameters` in
[computations/local_phases.py](../../computations/local_phases.py) chooses $D$ and the rounds phase by phase: the fewest
images after which the nodes of the phase show one value of the column left of the repeating one, or else the fewest
rounds of the refinement, with the fewest images after which they suffice.

At a phase whose cell is 1 no image is needed: the left column is then $1 - b_{\varphi + 1}$ whatever the cells to the
right. For $1\,0^6\,1\,0^{19}$ phase 0 needs 18 images and no round, and every other phase whose cell is 0 one round of
the refinement after at most 10 images, with closures of at most 47 steps; it takes 38 images, as the blocks
$1\,0^6\,1\,0^q$ of [SparseLocalB](SparseLocalB.md) do. For $1\,0^7\,1\,0^q$ with $q$ = 13, 14 and 15, phase 0 needs 19
images and phase $P - 2$, the one before the second 1 of the least rotation, needs 17, both with no round, and every
other phase whose cell is 0 one round after at most 13 images, with closures of at most 49 steps; each block takes 56
images.

## In Lean

`Rule30Open.Columns.SparseLocalC`: for each block one theorem `w<block>_<φ>` per phase, the check
`localCheck (wordOf n bits) K D rounds 300 φ` by `decide +kernel`, and `w<block>` that gathers them; then
`sparseLocalC`, `sparseLocalC_phases`, `sparseLocalC_pos`, `column_not_sparseLocalC`, `center_not_sparseLocalC` and
`not_eventually_sparseLocalC`. The checks run one after another (`Elab.async false`).
`lake build Rule30Open.Columns.SparseLocalC` takes 38 seconds of CPU time and 43 seconds of wall time, with a peak of
423 MB, on a shared machine of 4 cores under a load of about 11.

## Relation to the kit

The pinned kit excludes none of the four, and no other module of this repository does:
`python -m computations.sparse_remaining` finds for each no exclusion in Lean of either. `kit_blocks(27)` in
[computations/game.py](../../computations/game.py), the kit's strip certificates, padded words, white-padding and
black-run families and blocks whose runs of 1s all last at least nine steps, holds none of them. The kit's other
families need longer periods than these blocks have, at most 27: its tails of at most six cells need at least 49 white
cells before them (`Rule30ShortTail`, `Rule30FiveTail`, `Rule30SixTailSharpened`), its suffix families at least 41, its
mixtures white runs of at least 29, and its arbitrary padding (`Rule30PaddedWords.no_padded_word` for a tail of seven
cells or more) more than $2^{140}$ white cells. In this repository [TailFamilies14](TailFamilies14.md) excludes
$1\,0^a\,1\,0^b$ only for $a \le 4$, and no block list or class theorem names a rotation of these blocks.

The families of the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68), which this
repository does not pin, are read in its source; `kit_main` in
[computations/sparse_remaining.py](../../computations/sparse_remaining.py) writes each that reaches a pair as a
condition on the pair. None of them reaches these blocks, as far as read. Each block has a white run of 6 or 7 cells
between its two 1s, and its longer run is at most 19. `Rule30RequiredGapFactor.sparse_cyclic_factor` needs every white
run between isolated 1s to be at least 9, `Rule30ResetMixtures.not_eventually_reset_mixtures` at least 9 with one of at
least 17, `Rule30GrammarRuns.not_eventually_grammar` at least 10 after an isolated 1, and
`Rule30MixedGapClocks.excluded_from_twenty` 7 or at least 9 with one of at least 20, while the blocks with a run of 7
here have a longer run of at most 15, and `Rule30PulsePairs` the run 2. The criterion behind `excluded_from_twenty`,
`Rule30SevenNineReset.excludes_of_iterate`, excludes a block of isolated 1s whose white runs are all 7 or at least 9
once some number $k$ of periods of the block carries the strip set `F` of `Rule30MixedGapClocks` at 12 cells into its
set `E`. That commit checks it for its motif of ten runs, for $1\,0^q$ with $q \ge 15$ and for lists with a run of at
least 20, and not for these blocks. `reset_iterations` in
[computations/sparse_remaining.py](../../computations/sparse_remaining.py), which agrees with the facts those modules
prove (`tests/test_sparse_remaining.py`), finds $k = 2$ for $1\,0^7\,1\,0^{13}$, $1\,0^7\,1\,0^{14}$ and
$1\,0^7\,1\,0^{15}$, so these three follow from that commit and a check of two periods; $1\,0^6\,1\,0^{19}$ has a run of
6 and is outside the criterion. `Rule30PaddedWords` there keeps the bound `paddingThreshold` for the tails $1\,0^a\,1$
with $a$ from 5 to 8, `Rule30CrystalReset` needs at least 27 white cells after its reset words, the period bounds of
`Rule30BlackPhasePeriods` and `Rule30MarkedPeriods` for two 1s per period are far above 27, and `Rule30IsolatedBlackQP`
excludes the blocks of isolated 1s of period $P$ only under the statement `QP P`, which that commit proves for no $P$.

## Reproduce

```bash
python -m computations.local_phases --module SparseLocalC   # each block's least width and every phase, seconds
python -m computations.local_phases --lean SparseLocalC > Rule30Open/Columns/SparseLocalC.lean   # seconds
python -m computations.sparse_remaining   # every exclusion in Lean, the kit's main branch and its reset check, 3 s
```
