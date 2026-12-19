---
title: The game with cyclic classes excludes 4 of the 71 blocks for 1s that SparseRemaining leaves, and at 19 cells none of the other 67 or of the 54 for 0s
category: columns
problems: [1]
status: computed
formalization: partial
evidence: [computations/sparse_remaining.py, computations/game_components.c, computations/game.py, computations/wall_segments.py, computations/local_phases.py]
---

# The game with cyclic classes excludes 4 of the 71 blocks for 1s that SparseRemaining leaves, and at 19 cells none of the other 67 or of the 54 for 0s

[SparseRemaining](../../Rule30Open/Columns/SparseRemaining.md) proves that an eventually periodic center column with at
most two 1s in a period repeats one of 71 blocks $1\,0^a\,1\,0^b$, and one with at most two 0s one of 54 blocks
$0\,1^a\,0\,1^b$. Of the 195 and 143 blocks of [SparsePeriods](../../Rule30Open/Columns/SparsePeriods.md) they stand as
follows (`python -m computations.sparse_remaining`):

| Blocks | All | Lean, without SparseLocal | [SparseLocalA](../../Rule30Open/Columns/SparseLocalA.md) to SparseLocalI | A computation only | Open |
|---|---:|---:|---:|---:|---:|
| $1\,0^a\,1\,0^b$ | 195 | 93 | 31 | 4 | 67 |
| $0\,1^a\,0\,1^b$ | 143 | 86 | 3 | 0 | 54 |

Four blocks are in both lists of SparseRemaining, since a column that repeats 01, 001, 011 or 0011 reads at most two 1s
and at most two 0s in a period.

The finite game of [FiniteGame](../../Rule30Open/Columns/FiniteGame.md), read with the cyclic classes of [the class
game](class-game.md), excludes four of the 71 blocks for 1s from every column of every row with a leftmost 1, and so
from the center column (`--computed`). A (component, phase) pair is bad when the component can hold a play and the
column left of the repeating one takes both values in it at that phase; a component mixes a class when that column takes
both values in one of its cyclic classes.

| Block | Period | Excluded by | At one cell fewer |
|---|---:|---|---|
| $1\,0^8\,1\,0^{14}$ | 24 | the game at 19 cells; the classes at 18 | at 18 cells, 3 bad pairs in a component of 362 nodes that mixes no class; at 17, 5 in one of 697 nodes that mixes a class |
| $1\,0^5\,1\,0^9$ | 16 | the classes at 21 cells: 1 bad pair, in a component of 102 nodes and cyclic period 32 that mixes no class | at 20 cells, 8 bad pairs; a component of 774 nodes mixes a class, and Jen's theorem on a farther column does not close it |
| $1\,0^5\,1\,0^{12}$ | 19 | the classes at 15 cells: 1 bad pair, in a component of 228 nodes and cyclic period 57 that mixes no class; the game on the block read three times at 15 | at 14 cells, 1 bad pair in a component of 341 nodes that mixes a class |
| $1\,0^8\,1\,0^{11}$ | 21 | the classes at 16 cells: 7 bad pairs, in a component of 284 nodes and cyclic period 63 that mixes no class; the game on the block read three times at 16 | at 15 cells, 7 bad pairs in a component of 362 nodes that mixes a class |

The game, its classes and Jen's theorem leave the other 121 blocks, 67 for 1s and 54 for 0s, open at 19 cells
(`--attack 17,18,19`): each has 1 to 17 bad pairs, the classes close none of them, and with Jen's theorem each keeps a
component open, the largest of each block having 2,181 to 252,209 nodes. The five blocks with the smallest largest open
component at 19 cells, $1\,0^8\,1\,0^{13}$, $1\,0^8\,1\,0^{16}$, $0\,0\,1^6$, $0\,1^4\,0\,1^{10}$ and $0\,1^4\,0\,1^9$
(2,181 to 9,852 nodes), stay open at 20 cells with 2 to 6 bad pairs, and the largest open component of each grows, to
2,300 to 10,890 nodes. $1\,0^5\,1\,0^9$ has 13 bad pairs at 17 cells and 10, 8, 8 and 1 at 18 to 21 cells, where the
classes close it.

Two strip tests reach none of the 54 blocks for 0s. The test of [WallSets](../../Rule30Open/Columns/WallSets.md), the
set of windows right of the column after nine 1s, fails with windows of 2 to 9 cells on each of the 13 that have nine 1s
in a row: $0\,1^4\,0\,1^9$, $0\,1^4\,0\,1^{10}$, $0\,1^6\,0\,1^b$ for $b$ = 9 to 15, and $0\,1^8\,0\,1^b$ for $b$ = 9 to
12 (`--walls 9`). On the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68), which this
repository does not pin, the condition `AllGood` of `Rule30RunTransitions` and `Combined` of
`Rule30RunTransitionWindows` hold for none of the 54, and the hypothesis of
`Rule30LongRunTails.not_eventually_longRunTails` holds for none of them with strips of 1 to 15 cells after runs of any
length (`--tails 15`). The families of that commit that `kit_main` writes as conditions on the block reach none of the
125 blocks of SparseRemaining, as far as read, and its criterion `Rule30SevenNineReset.excludes_of_iterate` needs
isolated 1s whose white runs are all 7 or at least 9, which none of them has.

## Method

`components` runs the game of [computations/game.py](../../computations/game.py) in C
([computations/game_components.c](../../computations/game_components.c)), at widths that the Python game does not hold
in memory. A node is a phase of the block and the cells right of the repeating column, the cell beyond them free. For
each strongly connected component that can hold a play and has a bad pair, the program prints its size, its cyclic
period $d$ (the gcd of its cycle lengths), its number of bad pairs, whether it mixes one of its $d$ cyclic classes
(`game.component_periods`), and whether Jen's theorem on a farther column closes it (the three tests of
`game.jen_open`). The game excludes the block when no component has a bad pair, the classes when no component mixes a
class, and the classes with Jen when Jen's theorem closes every component that mixes a class; each holds for every
column of every row with a leftmost 1 ([the class game](class-game.md)). The test compares the C program with `game.py`
on six small blocks.

A column that repeats a block $b$ repeats $b\,b\,b$, so the game on the block read three times excludes $b$ too; on it
the phase counts modulo $3P$. The components that close $1\,0^5\,1\,0^{12}$ and $1\,0^8\,1\,0^{11}$ for the classes have
cyclic period $57 = 3 \cdot 19$ and $63 = 3 \cdot 21$, and the game on the block read three times excludes the two
blocks at the same widths as the classes (`--computed`). Reading the block three times is the method of [the class
game](class-game.md), not new here.

`wall_width` runs `wall_segments.in_set_family` with windows of 2 to 9 cells. `all_good`, `combined`, `long_run_tails`
and `reset_iterations` transcribe `AllGood`, `Combined`, the strip sets `longSet` and `tailOK`, and the passage from `F`
into `E` of `Rule30MixedGapClocks` of the kit's main branch, and the tests check them against examples and facts that
its modules prove.

## What it means

For the eventual periods with at most two 1s or at most two 0s in a period, Problem 1 comes down to the 67 open blocks
for 1s and the 54 for 0s, and to a Lean certificate for the four that the classes exclude. The game at 19 cells, its
classes and Jen's theorem do not reach the open blocks, and on the five tried at 20 cells the largest open component
grows.

The four have no Lean certificate. [LocalPhases](../../Rule30Open/Columns/LocalPhases.md) checks the plain game one
phase at a time, with the images and rounds that `local_phases.phase_parameters` chooses. A file with one theorem
`localCheck ... = true` for one phase, by `decide +kernel`, passes 3.5 GB of memory within 4 seconds of `lean` at a
phase of $1\,0^8\,1\,0^{14}$ at 19 cells that takes images only, and at a phase of $1\,0^5\,1\,0^{12}$ read three times
at 15 cells that takes one round of the refinement; the phase of the latter with the most images and no round passes in
1.3 seconds at 1.0 GB. These are measurements on a shared machine of 4 cores, not the output of a computation. The block
$1\,0^8\,1\,0^{11}$ read three times at 16 cells has no such measurement, and LocalPhases does not check the classes
that $1\,0^5\,1\,0^9$ needs at 21 cells. The certificate of [ClassGame](../../Rule30Open/Columns/ClassGame.md), heights
into a reached set and labels modulo the cyclic period, is sound for any block (`class_column`), and this finding leaves
it untried on the four.

The table of where the 338 blocks stand, the four exclusions and the attack on the other 121 blocks are new for the
repository and the pinned kit. The kit's main branch at 55fc21d excludes 17 of the 34 blocks of SparseLocalA to
SparseLocalI, and its criterion `Rule30SevenNineReset.excludes_of_iterate` six more with a check over two periods that
it does not state, as the arguments of those modules say; it excludes none of the 125, as far as read.

## Reproduce

```bash
python -m computations.sparse_remaining   # the table, the exclusion of each block, the kit's main branch, 3 s
python -m computations.sparse_remaining --computed   # the four blocks, 20 to 40 s, 0.4 GB
python -m computations.sparse_remaining --attack 17,18,19   # the 125 blocks at 17 to 19 cells, 5 minutes
python -m computations.sparse_remaining --attack 20 --pairs "1,8,13 1,8,16 0,0,6 0,4,9 0,4,10 1,5,9"   # 20 s
python -m computations.sparse_remaining --attack 17,18,19,20,21 --pairs "1,5,9"   # 11 s, 0.4 GB
python -m computations.sparse_remaining --walls 9   # the wall-set test, 2 s
python -m computations.sparse_remaining --tails 15   # the long-run tails criterion, 30 s
```

The attack prints, block by block, the number of bad pairs at each width and the sizes of the components left open at
the last, then the range over the blocks outside `COMPUTED` and the five with the smallest largest open component. On a
shared machine of 4 cores under a load of 10 to 15, the attack at 17 to 19 cells takes 262 seconds of wall time and 149
of CPU time with a peak of 210 MB, the attack at 20 cells 22 seconds and 351 MB, and `--computed` 40 seconds and 419 MB.
