---
title: The game decided phase by phase on the tables of one block excludes 1 0^5 1 0^15, 1 0^5 1 0^16, 1 0^5 1 0^17 and 1 0^5 1 0^18
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseLocalA
headline: [column_not_sparseLocalA, center_not_sparseLocalA, not_eventually_sparseLocalA]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/game.py, computations/bit_game.py, computations/sparse_remaining.py]
---

# The game decided phase by phase on the tables of one block excludes 1 0^5 1 0^15, 1 0^5 1 0^16, 1 0^5 1 0^17 and 1 0^5 1 0^18

In the orbit of a row with a leftmost 1, no column repeats $1\,0^5\,1\,0^{15}$, $1\,0^5\,1\,0^{16}$, $1\,0^5\,1\,0^{17}$
or $1\,0^5\,1\,0^{18}$ from any time on, in any rotation (`column_not_sparseLocalA`). So the center column of the single
cell does not eventually repeat them (`center_not_sparseLocalA`, and `not_eventually_sparseLocalA` in the kit's form
`Rule30StripCertificates.EventuallyWord`). The blocks have two 1s per period and periods 22 to 25; they are among the
195 blocks for 1s of [SparsePeriods](SparsePeriods.md), and [SparseRemaining](SparseRemaining.md) rules them out with
this module. [The finite game](FiniteGame.md) excludes each of them at 10 cells and at no fewer. Neither the pinned kit
nor another module of this repository excludes any of them, and the kit's main branch does not either, as far as read.

## Statement

`sparseLocalA` lists each block as its least rotation `wordOf n bits`, with the width of its checks:

| Block | Least rotation | Period | Width | Pairs at one cell fewer |
|---|---|---:|---:|---:|
| $1\,0^5\,1\,0^{15}$ | $0000000000000001000001$ | 22 | 10 | 5 |
| $1\,0^5\,1\,0^{16}$ | $00000000000000001000001$ | 23 | 10 | 5 |
| $1\,0^5\,1\,0^{17}$ | $000000000000000001000001$ | 24 | 10 | 5 |
| $1\,0^5\,1\,0^{18}$ | $0000000000000000001000001$ | 25 | 10 | 5 |

The width is the least at which the game excludes the block (`game.least_width`). At one cell fewer, `game.bad_pairs`
finds the number of pairs in the last column: pairs of a component of the game that can hold a play and a phase at which
the column left of the repeating one takes both values.

- `column_not_sparseLocalA`: for each entry $((n, \mathit{bits}), K)$ of `sparseLocalA`, with $b$ = `wordOf n bits`, no
  column $k$ of the orbit of a row with a leftmost 1 has cell $b_{(t + s) \bmod n}$ at every time $t \ge T$, for any $T$
  and $s$.
- `center_not_sparseLocalA`, `not_eventually_sparseLocalA`: the same for `Rule30Prize.center`, and in the kit's form.

## Argument

The argument of [LocalPhases](LocalPhases.md): for each phase of each block the kernel checks `localCheck` in its own
declaration, and `column_not_local_list` turns the passing checks into the exclusions. Each check takes $D$ images of
one block's table and then a number of rounds of the refinement, with fuel 300. `phase_parameters` in
[computations/local_phases.py](../../computations/local_phases.py) chooses $D$ and the rounds phase by phase: the fewest
images after which the nodes of the phase show one value of the column left of the repeating one, or else the fewest
rounds of the refinement, with the fewest images after which they suffice.

In the least rotation $0^q\,1\,0^5\,1$, with $q$ from 15 to 18, the 1s sit at phases $q$ and $q + 6$. At a phase whose
cell is 1 no image is needed: the left column is then $1 - b_{\varphi + 1}$ whatever the cells to the right. Phase 0
needs 17 images and no round. Every other phase needs one round of the refinement, after at most 9 images, with closures
of at most 66 steps. Each of the four blocks takes 35 images over its phases.

## In Lean

`Rule30Open.Columns.SparseLocalA`: for each block one theorem `w<block>_<φ>` per phase, the check
`localCheck (wordOf n bits) K D rounds 300 φ` by `decide +kernel`, and `w<block>` that gathers them; then
`sparseLocalA`, `sparseLocalA_phases`, `sparseLocalA_pos`, `column_not_sparseLocalA`, `center_not_sparseLocalA` and
`not_eventually_sparseLocalA`. The checks run one after another (`Elab.async false`).
`lake build Rule30Open.Columns.SparseLocalA` takes 48 seconds of CPU time and 74 seconds of wall time, with a peak of
449 MB, on a shared machine of 4 cores under a load of about 13.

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
condition on the pair. None of them reaches these blocks, as far as read. Each block has a white run of 5 cells between
its two 1s. `Rule30RequiredGapFactor.sparse_cyclic_factor` needs every white run between isolated 1s to be at least 9,
`Rule30ResetMixtures.not_eventually_reset_mixtures` at least 9 with one of at least 17,
`Rule30GrammarRuns.not_eventually_grammar` at least 10 after an isolated 1, and
`Rule30MixedGapClocks.excluded_from_twenty` 7 or at least 9 with one of at least 20; the criterion behind it,
`Rule30SevenNineReset.excludes_of_iterate`, needs every run to be 7 or at least 9, and `Rule30PulsePairs` the run 2.
`Rule30PaddedWords` there keeps the bound `paddingThreshold` for the tails $1\,0^a\,1$ with $a$ from 5 to 8,
`Rule30CrystalReset` needs at least 27 white cells after its reset words, the period bounds of `Rule30BlackPhasePeriods`
and `Rule30MarkedPeriods` for two 1s per period are far above 27, and `Rule30IsolatedBlackQP` excludes the blocks of
isolated 1s of period $P$ only under the statement `QP P`, which that commit proves for no $P$.

## Reproduce

```bash
python -m computations.local_phases --module SparseLocalA   # each block's least width and every phase, seconds
python -m computations.local_phases --lean SparseLocalA > Rule30Open/Columns/SparseLocalA.lean   # seconds
python -m computations.sparse_remaining   # the exclusion in Lean of every pair and the kit's main branch, 3 s
```
