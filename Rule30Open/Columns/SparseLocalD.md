---
title: The game decided phase by phase on the tables of one block excludes 1 0^7 1 0^16, 1 0^7 1 0^17, 1 0^7 1 0^18 and 1 0^8 1 0^17
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseLocalD
headline: [column_not_sparseLocalD, center_not_sparseLocalD, not_eventually_sparseLocalD]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/game.py, computations/bit_game.py, computations/sparse_remaining.py]
---

# The game decided phase by phase on the tables of one block excludes 1 0^7 1 0^16, 1 0^7 1 0^17, 1 0^7 1 0^18 and 1 0^8 1 0^17

In the orbit of a row with a leftmost 1, no column repeats $1\,0^7\,1\,0^{16}$, $1\,0^7\,1\,0^{17}$, $1\,0^7\,1\,0^{18}$
or $1\,0^8\,1\,0^{17}$ from any time on, in any rotation (`column_not_sparseLocalD`). So the center column of the single
cell does not eventually repeat them (`center_not_sparseLocalD`, and `not_eventually_sparseLocalD` in the kit's form
`Rule30StripCertificates.EventuallyWord`). The blocks have two 1s per period and periods 25 to 27; they are among the
195 blocks for 1s of [SparsePeriods](SparsePeriods.md), and [SparseRemaining](SparseRemaining.md) rules them out with
this module. [The finite game](FiniteGame.md) excludes the first three at 8 cells and the last at 9, and none of them at
fewer. Neither the pinned kit nor another module of this repository excludes any of them. The kit's main branch states
no exclusion of them, as far as read, but for the first three its criterion `Rule30SevenNineReset.excludes_of_iterate`
needs only a check over two periods of the block, which it does not state and which holds in
`python -m computations.sparse_remaining`.

## Statement

`sparseLocalD` lists each block as its least rotation `wordOf n bits`, with the width of its checks:

| Block | Least rotation | Period | Width | Pairs at one cell fewer |
|---|---|---:|---:|---:|
| $1\,0^7\,1\,0^{16}$ | $0000000000000000100000001$ | 25 | 8 | 8 |
| $1\,0^7\,1\,0^{17}$ | $00000000000000000100000001$ | 26 | 8 | 8 |
| $1\,0^7\,1\,0^{18}$ | $000000000000000000100000001$ | 27 | 8 | 8 |
| $1\,0^8\,1\,0^{17}$ | $000000000000000001000000001$ | 27 | 9 | 10 |

The width is the least at which the game excludes the block (`game.least_width`). At one cell fewer, `game.bad_pairs`
finds the number of pairs in the last column: pairs of a component of the game that can hold a play and a phase at which
the column left of the repeating one takes both values.

- `column_not_sparseLocalD`: for each entry $((n, \mathit{bits}), K)$ of `sparseLocalD`, with $b$ = `wordOf n bits`, no
  column $k$ of the orbit of a row with a leftmost 1 has cell $b_{(t + s) \bmod n}$ at every time $t \ge T$, for any $T$
  and $s$.
- `center_not_sparseLocalD`, `not_eventually_sparseLocalD`: the same for `Rule30Prize.center`, and in the kit's form.

## Argument

The argument of [LocalPhases](LocalPhases.md): for each phase of each block the kernel checks `localCheck` in its own
declaration, and `column_not_local_list` turns the passing checks into the exclusions. Each check takes $D$ images of
one block's table and then a number of rounds of the refinement, with fuel 300. `phase_parameters` in
[computations/local_phases.py](../../computations/local_phases.py) chooses $D$ and the rounds phase by phase: the fewest
images after which the nodes of the phase show one value of the column left of the repeating one, or else the fewest
rounds of the refinement, with the fewest images after which they suffice.

At a phase whose cell is 1 no image is needed: the left column is then $1 - b_{\varphi + 1}$ whatever the cells to the
right. For $1\,0^7\,1\,0^q$ with $q$ = 16, 17 and 18 the phases go as for the blocks $1\,0^7\,1\,0^q$ of
[SparseLocalC](SparseLocalC.md): phase 0 needs 19 images and phase $P - 2$ needs 17, both with no round, and every other
phase whose cell is 0 one round of the refinement after at most 13 images, with closures of at most 53 steps; each block
takes 56 images. $1\,0^8\,1\,0^{17}$ is decided mostly by images: 19 of its phases need 17 to 37 images and no round,
and its 6 other phases whose cell is 0 one round after at most 16 images, with closures of at most 52 steps; it takes
472 images over its 27 phases.

## In Lean

`Rule30Open.Columns.SparseLocalD`: for each block one theorem `w<block>_<φ>` per phase, the check
`localCheck (wordOf n bits) K D rounds 300 φ` by `decide +kernel`, and `w<block>` that gathers them; then
`sparseLocalD`, `sparseLocalD_phases`, `sparseLocalD_pos`, `column_not_sparseLocalD`, `center_not_sparseLocalD` and
`not_eventually_sparseLocalD`. The checks run one after another (`Elab.async false`).
`lake build Rule30Open.Columns.SparseLocalD` takes 39 seconds of CPU time and 51 seconds of wall time, with a peak of
437 MB, on a shared machine of 4 cores under a load of about 11.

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
condition on the pair. None of them reaches these blocks, as far as read. Each block has a white run of 7 or 8 cells
between its two 1s, and its longer run is at most 18. `Rule30RequiredGapFactor.sparse_cyclic_factor` needs every white
run between isolated 1s to be at least 9, `Rule30ResetMixtures.not_eventually_reset_mixtures` at least 9 with one of at
least 17, `Rule30GrammarRuns.not_eventually_grammar` at least 10 after an isolated 1, and
`Rule30MixedGapClocks.excluded_from_twenty` 7 or at least 9 with one of at least 20, while the blocks with a run of 7
here have a longer run of at most 18, and `Rule30PulsePairs` the run 2. The criterion behind `excluded_from_twenty`,
`Rule30SevenNineReset.excludes_of_iterate`, excludes a block of isolated 1s whose white runs are all 7 or at least 9
once some number $k$ of periods of the block carries the strip set `F` of `Rule30MixedGapClocks` at 12 cells into its
set `E`. That commit checks it for its motif of ten runs, for $1\,0^q$ with $q \ge 15$ and for lists with a run of at
least 20, and not for these blocks. `reset_iterations` in
[computations/sparse_remaining.py](../../computations/sparse_remaining.py), which agrees with the facts those modules
prove (`tests/test_sparse_remaining.py`), finds $k = 2$ for $1\,0^7\,1\,0^{16}$, $1\,0^7\,1\,0^{17}$ and
$1\,0^7\,1\,0^{18}$, so these three follow from that commit and a check of two periods; $1\,0^8\,1\,0^{17}$ has a run of
8 and is outside the criterion. `Rule30PaddedWords` there keeps the bound `paddingThreshold` for the tails $1\,0^a\,1$
with $a$ from 5 to 8, `Rule30CrystalReset` needs at least 27 white cells after its reset words, the period bounds of
`Rule30BlackPhasePeriods` and `Rule30MarkedPeriods` for two 1s per period are far above 27, and `Rule30IsolatedBlackQP`
excludes the blocks of isolated 1s of period $P$ only under the statement `QP P`, which that commit proves for no $P$.

## Reproduce

```bash
python -m computations.local_phases --module SparseLocalD   # each block's least width and every phase, seconds
python -m computations.local_phases --lean SparseLocalD > Rule30Open/Columns/SparseLocalD.lean   # seconds
python -m computations.sparse_remaining   # every exclusion in Lean, the kit's main branch and its reset check, 3 s
```
