---
title: The game decided phase by phase on the tables of one block excludes 1 0^9 1 0^15, 1 0^9 1 0^16, 1 0^10 1 0^11 and 1 0^10 1 0^12
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseLocalF
headline: [column_not_sparseLocalF, center_not_sparseLocalF, not_eventually_sparseLocalF]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/game.py, computations/bit_game.py, computations/sparse_remaining.py]
---

# The game decided phase by phase on the tables of one block excludes 1 0^9 1 0^15, 1 0^9 1 0^16, 1 0^10 1 0^11 and 1 0^10 1 0^12

In the orbit of a row with a leftmost 1, no column repeats $1\,0^9\,1\,0^{15}$, $1\,0^9\,1\,0^{16}$,
$1\,0^{10}\,1\,0^{11}$ or $1\,0^{10}\,1\,0^{12}$ from any time on, in any rotation (`column_not_sparseLocalF`). So the
center column of the single cell does not eventually repeat them (`center_not_sparseLocalF`, and
`not_eventually_sparseLocalF` in the kit's form `Rule30StripCertificates.EventuallyWord`). The blocks have two 1s per
period and periods 26, 27, 23 and 24; they are among the 195 blocks for 1s of [SparsePeriods](SparsePeriods.md), and
[SparseRemaining](SparseRemaining.md) rules them out with this module. [The finite game](FiniteGame.md) excludes the
first two at 8 cells and the last two at 6, and none of them at fewer. Neither the pinned kit nor another module of this
repository excludes any of them; the kit's main branch, which this repository does not pin, excludes all four
(`Rule30RequiredGapFactor.sparse_cyclic_factor`).

## Statement

`sparseLocalF` lists each block as its least rotation `wordOf n bits`, with the width of its checks:

| Block | Least rotation | Period | Width | Pairs at one cell fewer |
|---|---|---:|---:|---:|
| $1\,0^9\,1\,0^{15}$ | $00000000000000010000000001$ | 26 | 8 | 7 |
| $1\,0^9\,1\,0^{16}$ | $000000000000000010000000001$ | 27 | 8 | 7 |
| $1\,0^{10}\,1\,0^{11}$ | $00000000000100000000001$ | 23 | 6 | 21 |
| $1\,0^{10}\,1\,0^{12}$ | $000000000000100000000001$ | 24 | 6 | 22 |

The width is the least at which the game excludes the block (`game.least_width`). At one cell fewer, `game.bad_pairs`
finds the number of pairs in the last column: pairs of a component of the game that can hold a play and a phase at which
the column left of the repeating one takes both values.

- `column_not_sparseLocalF`: for each entry $((n, \mathit{bits}), K)$ of `sparseLocalF`, with $b$ = `wordOf n bits`, no
  column $k$ of the orbit of a row with a leftmost 1 has cell $b_{(t + s) \bmod n}$ at every time $t \ge T$, for any $T$
  and $s$.
- `center_not_sparseLocalF`, `not_eventually_sparseLocalF`: the same for `Rule30Prize.center`, and in the kit's form.

## Argument

The argument of [LocalPhases](LocalPhases.md): for each phase of each block the kernel checks `localCheck` in its own
declaration, and `column_not_local_list` turns the passing checks into the exclusions. Each check takes $D$ images of
one block's table and then a number of rounds of the refinement, with fuel 300. `phase_parameters` in
[computations/local_phases.py](../../computations/local_phases.py) chooses $D$ and the rounds phase by phase: the fewest
images after which the nodes of the phase show one value of the column left of the repeating one, or else the fewest
rounds of the refinement, with the fewest images after which they suffice.

At a phase whose cell is 1 no image is needed: the left column is then $1 - b_{\varphi + 1}$ whatever the cells to the
right. $1\,0^9\,1\,0^{15}$ goes as the blocks of [SparseLocalE](SparseLocalE.md): phase 1 needs one round of the
refinement and no image, with closures of at most 49 steps, and every other phase whose cell is 0 needs 17 to 40 images
and no round; 659 images in all. $1\,0^9\,1\,0^{16}$ needs no round: its phases whose cell is 0 need 17 to 74 images,
the 74 at phase 1; 773 images in all. $1\,0^{10}\,1\,0^{11}$ and $1\,0^{10}\,1\,0^{12}$ are excluded at 6 cells, where
every phase whose cell is 0 needs one round of the refinement, after one image at the two phases just before a 1 and
none at the others, with closures of at most 41 steps; each block takes 2 images.

## In Lean

`Rule30Open.Columns.SparseLocalF`: for each block one theorem `w<block>_<φ>` per phase, the check
`localCheck (wordOf n bits) K D rounds 300 φ` by `decide +kernel`, and `w<block>` that gathers them; then
`sparseLocalF`, `sparseLocalF_phases`, `sparseLocalF_pos`, `column_not_sparseLocalF`, `center_not_sparseLocalF` and
`not_eventually_sparseLocalF`. The checks run one after another (`Elab.async false`).
`lake build Rule30Open.Columns.SparseLocalF` takes 23 seconds of CPU time and 42 seconds of wall time, with a peak of
414 MB, on a shared machine of 4 cores under a load of about 12.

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
condition on the pair. Its `Rule30RequiredGapFactor.sparse_cyclic_factor` excludes all four: a column of isolated 1s
whose white runs are all at least 9 holds the runs 12, 10, 9 in a row arbitrarily late, and a cyclic list of two runs
does not. Its `Rule30GrammarRuns.not_eventually_grammar` also excludes $1\,0^{10}\,1\,0^{11}$ and
$1\,0^{10}\,1\,0^{12}$, whose white runs are at least 10. This module excludes them for this repository and the pinned
kit, which have no such theorem.

## Reproduce

```bash
python -m computations.local_phases --module SparseLocalF   # each block's least width and every phase, seconds
python -m computations.local_phases --lean SparseLocalF > Rule30Open/Columns/SparseLocalF.lean   # seconds
python -m computations.sparse_remaining   # the exclusion in Lean of every pair and the kit's main branch, 3 s
```
