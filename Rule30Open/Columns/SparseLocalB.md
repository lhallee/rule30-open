---
title: The game decided phase by phase on the tables of one block excludes 1 0^5 1 0^19, 1 0^5 1 0^20, 1 0^6 1 0^17 and 1 0^6 1 0^18
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseLocalB
headline: [column_not_sparseLocalB, center_not_sparseLocalB, not_eventually_sparseLocalB]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/game.py, computations/bit_game.py, computations/sparse_remaining.py]
---

# The game decided phase by phase on the tables of one block excludes 1 0^5 1 0^19, 1 0^5 1 0^20, 1 0^6 1 0^17 and 1 0^6 1 0^18

In the orbit of a row with a leftmost 1, no column repeats $1\,0^5\,1\,0^{19}$, $1\,0^5\,1\,0^{20}$, $1\,0^6\,1\,0^{17}$
or $1\,0^6\,1\,0^{18}$ from any time on, in any rotation (`column_not_sparseLocalB`). So the center column of the single
cell does not eventually repeat them (`center_not_sparseLocalB`, and `not_eventually_sparseLocalB` in the kit's form
`Rule30StripCertificates.EventuallyWord`). The blocks have two 1s per period and periods 25 to 27; they are among the
195 blocks for 1s of [SparsePeriods](SparsePeriods.md), and [SparseRemaining](SparseRemaining.md) rules them out with
this module. [The finite game](FiniteGame.md) excludes the first two at 10 cells and the last two at 8, and none of them
at fewer. Neither the pinned kit nor another module of this repository excludes any of them, and the kit's main branch
does not either, as far as read.

## Statement

`sparseLocalB` lists each block as its least rotation `wordOf n bits`, with the width of its checks:

| Block | Least rotation | Period | Width | Pairs at one cell fewer |
|---|---|---:|---:|---:|
| $1\,0^5\,1\,0^{19}$ | $00000000000000000001000001$ | 26 | 10 | 5 |
| $1\,0^5\,1\,0^{20}$ | $000000000000000000001000001$ | 27 | 10 | 5 |
| $1\,0^6\,1\,0^{17}$ | $0000000000000000010000001$ | 25 | 8 | 1 |
| $1\,0^6\,1\,0^{18}$ | $00000000000000000010000001$ | 26 | 8 | 1 |

The width is the least at which the game excludes the block (`game.least_width`). At one cell fewer, `game.bad_pairs`
finds the number of pairs in the last column: pairs of a component of the game that can hold a play and a phase at which
the column left of the repeating one takes both values.

- `column_not_sparseLocalB`: for each entry $((n, \mathit{bits}), K)$ of `sparseLocalB`, with $b$ = `wordOf n bits`, no
  column $k$ of the orbit of a row with a leftmost 1 has cell $b_{(t + s) \bmod n}$ at every time $t \ge T$, for any $T$
  and $s$.
- `center_not_sparseLocalB`, `not_eventually_sparseLocalB`: the same for `Rule30Prize.center`, and in the kit's form.

## Argument

The argument of [LocalPhases](LocalPhases.md): for each phase of each block the kernel checks `localCheck` in its own
declaration, and `column_not_local_list` turns the passing checks into the exclusions. Each check takes $D$ images of
one block's table and then a number of rounds of the refinement, with fuel 300. `phase_parameters` in
[computations/local_phases.py](../../computations/local_phases.py) chooses $D$ and the rounds phase by phase: the fewest
images after which the nodes of the phase show one value of the column left of the repeating one, or else the fewest
rounds of the refinement, with the fewest images after which they suffice.

At a phase whose cell is 1 no image is needed: the left column is then $1 - b_{\varphi + 1}$ whatever the cells to the
right. For $1\,0^5\,1\,0^{19}$ and $1\,0^5\,1\,0^{20}$ the phases go as in [SparseLocalA](SparseLocalA.md): phase 0
needs 17 images and no round, and every other phase whose cell is 0 one round of the refinement after at most 9 images,
with closures of at most 53 steps; each block takes 35 images. For $1\,0^6\,1\,0^{17}$ and $1\,0^6\,1\,0^{18}$ phase 0
needs 18 images and no round, and every other phase whose cell is 0 one round after at most 10 images, with closures of
at most 46 steps; each block takes 38 images.

## In Lean

`Rule30Open.Columns.SparseLocalB`: for each block one theorem `w<block>_<φ>` per phase, the check
`localCheck (wordOf n bits) K D rounds 300 φ` by `decide +kernel`, and `w<block>` that gathers them; then
`sparseLocalB`, `sparseLocalB_phases`, `sparseLocalB_pos`, `column_not_sparseLocalB`, `center_not_sparseLocalB` and
`not_eventually_sparseLocalB`. The checks run one after another (`Elab.async false`).
`lake build Rule30Open.Columns.SparseLocalB` takes 53 seconds of CPU time and 76 seconds of wall time, with a peak of
460 MB, on a shared machine of 4 cores under a load of about 13.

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
condition on the pair. None of them reaches these blocks, as far as read. Each block has a white run of 5 or 6 cells
between its two 1s. `Rule30RequiredGapFactor.sparse_cyclic_factor` needs every white run between isolated 1s to be at
least 9, `Rule30ResetMixtures.not_eventually_reset_mixtures` at least 9 with one of at least 17,
`Rule30GrammarRuns.not_eventually_grammar` at least 10 after an isolated 1, and
`Rule30MixedGapClocks.excluded_from_twenty` 7 or at least 9 with one of at least 20; the criterion behind it,
`Rule30SevenNineReset.excludes_of_iterate`, needs every run to be 7 or at least 9, and `Rule30PulsePairs` the run 2.
`Rule30PaddedWords` there keeps the bound `paddingThreshold` for the tails $1\,0^a\,1$ with $a$ from 5 to 8,
`Rule30CrystalReset` needs at least 27 white cells after its reset words, the period bounds of `Rule30BlackPhasePeriods`
and `Rule30MarkedPeriods` for two 1s per period are far above 27, and `Rule30IsolatedBlackQP` excludes the blocks of
isolated 1s of period $P$ only under the statement `QP P`, which that commit proves for no $P$.

## Reproduce

```bash
python -m computations.local_phases --module SparseLocalB   # each block's least width and every phase, seconds
python -m computations.local_phases --lean SparseLocalB > Rule30Open/Columns/SparseLocalB.lean   # seconds
python -m computations.sparse_remaining   # the exclusion in Lean of every pair and the kit's main branch, 3 s
```
