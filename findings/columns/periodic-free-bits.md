---
title: Beside 0001, the free bit of column 1's skeleton is eventually 0 whenever it is eventually periodic with period at most 18
category: columns
problems: [1]
status: computed
formalization: wanted
evidence: [computations/skeleton_ladder.py]
---

# Beside 0001, the free bit of column 1's skeleton is eventually 0 whenever it is eventually periodic with period at most 18

Beside a center that repeats $0001$, a right half whose column 1 shows one block $0011$ stays in the skeleton: from then
on column 1 reads $0\,b_n\,1\,1$ on block $n$ (times $4n$ to $4n + 3$), with one free bit $b_n$ per block and no two
$b_n = 1$ in a row ([SkeletonLock](../../Rule30Open/Columns/SkeletonLock.md)). For every right half driven by $0001$,
finite or not, whose column 1 reaches the skeleton: if the free bits are eventually periodic with a period of at most 18
blocks, they are eventually 0. Free bits that are eventually 0 do occur, in the kit's ether with alignment $(6, 0)$ and
in the members of its ether-and-wall family with that alignment, so among the periods up to 18 only the word $0$ is
realized. The computation stops at period 19: every word of period 19 but one is excluded by windows of at most 88
cells, and the core of $101\,0^{16}$, the remaining word, is not empty at any width up to 82.

## Method

**The game and the core of a word.** As in [the channel ladder](../../negative-results/columns/channel-ladder.md), the
window of columns 1 to $W$ steps by the rule beside the drive, with column $W + 1$ free at every step. For a cyclic
word $w = w_0 \dots w_{p-1}$, a node is a pair of a label $\ell$, the time modulo $4p$, and a window whose column 1
reads the skeleton with $b = w$: white at phase 0, $w_k$ at phase 1 of block $k = \lfloor \ell / 4 \rfloor$, black at
phases 2 and 3. A move steps the window with either free cell and adds 1 to the label. The core of $w$ at width $W$ is
the greatest set of nodes in which every node has a predecessor and a successor.

**Why an empty core excludes the word.** Suppose a half is in the skeleton from block $n_0$ on, with
$b_{n_0 + k} = w_{k \bmod p}$ for every $k \ge 0$ (rotate $w$ to start there), and fix $W$. At each time
$t \ge 4 n_0$ the label $t - 4 n_0 \bmod 4p$ and columns 1 to $W$ form a node, and consecutive times are joined by a
move whose free cell is column $W + 1$ of the half. The nodes are finitely many, so one repeats, and the play between
the two times is a cycle of moves. Every node on a cycle has a predecessor and a successor on it, so the cycle lies in
the core. So if the core of $w$ is empty at some width, no half, finite or not, has free bits that are eventually $w$
repeated, from any block on and in any rotation.

**Which words.** Two consecutive free bits are never both 1, so an eventually periodic sequence of free bits repeats a
word with no two 1s in a row, cyclically; taking the least period makes it primitive. `words_up_to` lists these words,
one rotation each, leaving out the word $0$: 78 of period at most 12, 927 of period at most 18 and 492 of period
exactly 19.

**Computing the core.** Dropping column $W + 1$ maps a move at width $W + 1$ to a move at width $W$, so the first $W$
cells of the nodes of the core at width $W + 1$ form a set in which every node has a predecessor and a successor, which
lies in the core at width $W$ (the prefix lemma of the channel ladder). The C program of `skeleton_ladder` starts from
all windows of 5 cells, widens one cell at a time, keeping the candidates whose prefix is in the core, and removes
nodes until each left has a predecessor and a successor, up to 119 cells.

**A second computation.** The ladder of `skeleton_ladder` keeps every window, labeled by the phase alone, with column
1 in the skeleton language and a predecessor and a successor, and calls $w$ sustained at width $W$ when its step graph,
read at phase 1 one block at a time, has a cycle reading $w$ repeated (a search in the product of that graph with a
counter modulo $p$). Such a cycle, labeled by the time modulo $4p$, is a cycle of the core's graph, and a core that
is not empty contains a cycle, which lies in the ladder's set, so the two agree. For the 78 words of period at most 12
at the widths from 5 to 35 they do: each word stops being sustained exactly at the width where its core becomes
empty, and the two words still sustained at 35 cells have cores there.

**Plays periodic in time.** In a play in which every column repeats with period $P = 4p$, each column is a word of $P$
cells, and columns 1 to 3 are fixed by $w$ (`skeleton_columns` of SkeletonLock). Each further column must keep the
rule at the column before it: where that column is white, the rule fixes the cell of the next column, and where it is
black, the next column's cell is free and the column's own cell one step later must be the complement of the cell on
its left. `chains` follows these chains of columns depth first; the longest gives the widest window with a play of
period $P$.

## Results

- **Period at most 18.** The core of each of the 927 words is empty at some width of at most 46 cells: 764 of them at
  8 cells, and the last $1000$ at 35, $101\,0^7$, $101\,0^9$ and $101\,000\,1\,0^6$ at 36, $1\,000\,1\,000\,1\,0^6$ at
  40 and $1\,000\,1\,0^{12}$ at 46. No core on the way holds more than 9,206 nodes ($1000$).
- **Period 19.** The core of every word but $101\,0^{16}$ is empty by 88 cells; the last is $1\,000\,1\,0^{14}$ at 88,
  and the largest core on the way, of $101\,0^5\,1\,000\,1\,0^6$, holds 39,917 nodes before it empties at 51. The core
  of $101\,0^{16}$ holds at most 4,445 nodes up to 35 cells and 47,548 at 47, falls to 28,424 at 48, and from 45,359
  nodes at 52 cells grows by a factor of 1.18 per cell on average, to 6,430,619 nodes at 82 cells.
- **The ladder to 35 cells.** Among the words of period at most 12 the ladder still sustains $101\,0^7$ and
  $101\,0^9$ at 35 cells, in 443 and 3,277 nodes of the product; $1000$ is sustained up to 34 cells, with a shortest
  cycle of 4 blocks up to 32 cells and of 16 blocks at 33 and 34. The cores of the first two, of at most 892 and 1,417
  nodes, are empty at 36 cells.
- **Periodic plays.** For the nonzero words of period at most 5, $01$, $001$, $0001$, $00001$ and $00101$, the widest
  window with a play of period $4p$ has 10, 7, 32, 8 and 7 cells, so no right half has every column periodic with
  period $4p$ and these free bits (the cores exclude the words in every half). For $0001$, 32 cells is the width up to
  which the ladder sustains $1000$ by a cycle of 4 blocks.

## What it means

- **For `SkelLock`.** Its first alternative asks the free bits to be eventually periodic. With a period of at most 18
  that already means they are eventually 0, so column 1 eventually reads $0011$ on every block, the ether's column
  $B_1$. The computation does not touch the second alternative (some column eventually periodic) and says nothing
  about longer periods, so it does not prove `SkelLock`, which stays open.
- **Where it stops.** The words that survive longest are sparse, with isolated 1s or pairs $101$ far apart, and the
  core of $101\,0^{16}$ grows with the width. If it is nonempty at every width, the cores at all widths fit together
  (by the prefix lemma and compactness) into a right half, not necessarily finite, whose free bits are exactly
  $101\,0^{16}$ repeated. Whether that happens is open; the computation gives no sign either way.
- **The core is the efficient form.** The ladder's set holds 36,944,401 windows at 35 cells, while the cores of the two
  words it still sustains there hold at most 1,417 nodes and settle the words at 36 cells in under a second. The same
  skeleton limit leaves the ladder's failing component whole, so the class test still fails at every width up to 35
  ([the channel ladder](../../negative-results/columns/channel-ladder.md)). A layer of up to 52 cells of the ether,
  whose free bits are 0, does not keep them 0 in every half: some finite halves send a front through it to column 1
  ([crossing the ether](../../negative-results/columns/ether-crossing.md)).

## Reproduce

```bash
python -m computations.skeleton_ladder cores --period 18                                  # 6 s
python -m computations.skeleton_ladder cores --period 19 --skip 1010000000000000000      # 10 s
python -m computations.skeleton_ladder core --words 1010000000000000000 --widths 5-82   # 2 to 4 min, 0.34 GB
python -m computations.skeleton_ladder core --words 1000,1010000000,101000000000         # under 1 s
python -m computations.skeleton_ladder ladder --widths 5-35 --period 12                  # 5 to 11 min, 2.0 GB
python -m computations.skeleton_ladder chains --words 01,001,0001,00001,00101             # 3 s
```

`cores` prints how many words have their cores become empty at each width, the three largest cores on the way with
their words, and each word that lasts beyond 30 cells with that width and its largest core (`--list` prints every
word). `core` prints the size of each core width by width. `ladder` prints each width's set, its components, and the
words that stop being sustained there; with `--period`, in its default mode with column 1 in the skeleton language,
it ends by comparing, for every word it tests, the width at which the word stops being sustained with the width at
which its core becomes empty. The times are on a machine with four cores shared with other jobs, and the longer ones
vary with the load. [tests/test_skeleton_ladder.py](../../tests/test_skeleton_ladder.py) checks the
cores of $10$, $100$ and $1000$ at widths 5 to 9, and of $1\,0^{33}$ at widths 5 and 6, against a computation in
Python from all windows, the widths at which the ladder stops sustaining each word of period at most 6 against its
core, at widths 5 to 12, the columns that keep the rule against all columns of period 8, and the widths 10 and 7 of
`chains` for $01$ and $001$ against the ladder.
