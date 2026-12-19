---
title: The game decided phase by phase on the tables of one block excludes 1 0^8 1 0^10, 1 0^4 1 0^15 and 1 0^8 1 0^15
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.BitBlocksLocal
headline: [column_not_blocksLocal, center_not_blocksLocal, not_eventually_blocksLocal]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/game.py, computations/bit_game.py, computations/kit_main.py]
---

# The game decided phase by phase on the tables of one block excludes 1 0^8 1 0^10, 1 0^4 1 0^15 and 1 0^8 1 0^15

In the orbit of a row with a leftmost 1, no column repeats $1\,0^8\,1\,0^{10}$, $1\,0^4\,1\,0^{15}$ or
$1\,0^8\,1\,0^{15}$ from any time on, in any rotation (`column_not_blocksLocal`). So the center column of the single
cell does not eventually repeat them (`center_not_blocksLocal`, and `not_eventually_blocksLocal` in the kit's form
`Rule30StripCertificates.EventuallyWord`). The three blocks have two 1s per period and periods 20, 21 and 25.
[The finite game](FiniteGame.md) excludes the first two at 16 cells and the third at 15, and none of them at fewer
cells. Neither the pinned kit nor another module of this repository excludes any of them.

## Statement

`blocksLocal` lists each block as its least rotation `wordOf n bits`, with the width of its checks:

| Block | Least rotation | Period | Width | Pairs at one cell fewer |
|---|---|---:|---:|---:|
| $1\,0^8\,1\,0^{10}$ | $00000000001000000001$ | 20 | 16 | 7 |
| $1\,0^4\,1\,0^{15}$ | $000000000000000100001$ | 21 | 16 | 2 |
| $1\,0^8\,1\,0^{15}$ | $0000000000000001000000001$ | 25 | 15 | 6 |

The width is the least at which the game excludes the block (`game.least_width`). At one cell fewer, `game.bad_pairs`
finds the number of pairs in the last column: pairs of a component of the game that can hold a play and a phase at
which the column left of the repeating one takes both values.

- `column_not_blocksLocal`: for each entry $((n, \mathit{bits}), K)$ of `blocksLocal`, with $b$ = `wordOf n bits`, no
  column $k$ of the orbit of a row with a leftmost 1 has cell $b_{(t + s) \bmod n}$ at every time $t \ge T$, for any
  $T$ and $s$.
- `center_not_blocksLocal`, `not_eventually_blocksLocal`: the same for `Rule30Prize.center`, and in the kit's form.

## Argument

The argument of [LocalPhases](LocalPhases.md): for each phase of each block the kernel checks `localCheck` in its own
declaration, and `column_not_local_list` turns the passing checks into the exclusions. Each check takes $D$ images of
one block's table and then a number of rounds of the refinement, with fuel 300. `phase_parameters` in
[computations/local_phases.py](../../computations/local_phases.py) chooses $D$ and the rounds phase by phase:

- **Images alone.** At most phases, after some number of images the nodes of the phase show only one value of the left
  column, and the check needs no round. The fewest such images, phase by phase from phase 0 of the least rotation, are
  18, 30, 82, 83, 84, 85, 86, 87, 17, 18, 0, 18, 92, 53, 54, 55, 56, 17, 18, 0 for $1\,0^8\,1\,0^{10}$ (953 in all)
  and 30, 31, 74, 75, 76, 56, 36, 25, 26, 27, 23, 20, 21, 22, 23, 0, 25, 26, 27, 28, 0 for $1\,0^4\,1\,0^{15}$ (671).
  At a phase whose cell is 1 no image is needed: the left column is then $1 - b_{\varphi + 1}$ whatever the cells to
  the right.
- **One round.** For $1\,0^8\,1\,0^{15}$, at phases 2 to 7 both values stay in every image, and one round of the
  refinement empties a side, after 11, 12, 13, 42, 43 and 16 images, with closures of at most 88 steps. Its other
  phases need 18, 33, 17, 18, 19, 18, 19, 20, 21, 0, 23, 24, 25, 26, 27, 28, 17, 18 and 0 images (phases 0, 1 and 8
  to 24), so the block takes 508 images over its 25 phases.

One `gameCheck` takes one number of images for every phase, on tables of all 20 phases, and with no rounds it would
take at each phase of $1\,0^8\,1\,0^{10}$ the 92 that phase 12 needs. Here each phase takes its own number of images,
on tables of one block, and the kernel holds the tables of one phase at a time.

## In Lean

`Rule30Open.Columns.BitBlocksLocal`: for each block one theorem `w<block>_<φ>` per phase, the check
`localCheck (wordOf n bits) K D rounds 300 φ` by `decide +kernel`, and `w<block>` that gathers them; then
`blocksLocal`, `blocksLocal_phases`, `blocksLocal_pos`, `column_not_blocksLocal`, `center_not_blocksLocal` and
`not_eventually_blocksLocal`. The checks run one after another (`Elab.async false`). The module builds in about 35
seconds with a peak of about 3.3 GB.

## Relation to the kit

The pinned kit excludes none of the three. `kit_blocks(25)` in [computations/game.py](../../computations/game.py), its
strip certificates, padded words, white-padding and black-run families and blocks whose runs of 1s all last at least
nine steps up to period 25, holds none of them. Its other families do not reach them either: its tails of at most
four, five and six cells need white runs of at least 49, 69 and 74 cells before them (`Rule30ShortTail`,
`Rule30FiveTail`, `Rule30SixTailSharpened`), its suffix families the suffix $011$, $001001$ or $111001$, its mixtures
white runs of at least 29 cells, and its arbitrary padding more than $2^{20}$ white cells, while these blocks have two
isolated 1s and white runs of at most 15.

The families of the kit's main branch named here do not reach them either. Each of the blocks has a white run shorter
than 9 and other than 7: $1\,0^8\,1\,0^{10}$ and $1\,0^8\,1\,0^{15}$ one of 8, $1\,0^4\,1\,0^{15}$ one of 4.

- `main_reasons` in [computations/kit_main.py](../../computations/kit_main.py), which encodes the families of the main
  branch up to commit [27060a7](https://github.com/WolframInstitute/Rule30PrizeKit/commit/27060a7), finds none that
  excludes them. Its reset mixtures need every white run of at least 9, and its run grammar a white run of at least 10
  after an isolated 1.
- At main-branch commit
  [55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68), the
  mixed gap clocks (`Rule30MixedGapClocks`, with one white run of at least 20) and `Rule30SevenNineReset` need every
  white run between isolated 1s to be 7 or at least 9, `Rule30RequiredGapFactor` every one at least 9, and the pulse
  pairs (`Rule30PulsePairs`) the word $1001$ after at least 17 white cells. `Rule30PaddedWords` there excludes
  $0^r\,100001$ from $r = 17$, while $1\,0^4\,1\,0^{15}$ is $0^{15}\,100001$, and `Rule30IsolatedBlackQP` excludes the
  blocks of isolated 1s of period $P$ only under the statement `QP P`, which that commit proves for no $P$.

In this repository, [TailFamilies14](TailFamilies14.md) also excludes $0^q\,100001$ from $q = 17$ on, and no other
module names a rotation of any of the three. The game surveys of periods 19 to 21 stop at 14 cells ([the game blocks of
period 19 and 20](../../findings/columns/game-blocks-20.md), [of period 21](../../findings/columns/game-blocks-21.md)),
and the surveys at 16 cells cover periods 13 to 18 ([the class blocks](../../findings/columns/class-blocks.md)), so none
of them lists these blocks.

## Reproduce

```bash
python -m computations.local_phases   # each block's least width and the parameters of every phase, about 45 s
python -m computations.local_phases --lean BitBlocksLocal > Rule30Open/Columns/BitBlocksLocal.lean   # about 40 s
```
