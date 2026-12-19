---
title: No column repeats a block whose phases each pass the game's check on the images of one block
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.LocalPhases
headline: [BitGame.play_reachAt, held_column, local_column, center_not_local, local_not_eventuallyWord,
  column_not_local_list, center_not_local_list, local_list_not_eventually]
kit: new
kit_modules: [Rule30StripCertificates, Rule30StripCertificateTable]
evidence: [computations/local_phases.py, computations/bit_game.py]
---

# No column repeats a block whose phases each pass the game's check on the images of one block

[BitPhases](BitPhases.md) checks [the finite game](FiniteGame.md) in the kernel one phase at a time: at phase
$\varphi$ it takes the nodes of that phase among $D$ images of every node and refines them by the value of the column
left of the repeating one. It computes the images on tables of all $P$ phases of the block side by side, $P \cdot
2^{K+2}$ bits at $K$ cells. A move of the game takes a node of each phase to a node of the next phase, so the nodes of
phase $\varphi$ after $D$ images are the $D$ images of the nodes of phase $\varphi - D$, taken one phase at a time.
This module computes them that way, on tables of one block, $2^{K+2}$ bits (`reachAt`), and proves the exclusion from
the check that refines them (`localCheck`). [BitBlocksLocal](BitBlocksLocal.md) uses it on three blocks that need 15
or 16 cells and up to 92 images at a phase, and [SparseLocalA](SparseLocalA.md) to SparseLocalI on 34 blocks with two
1s or two 0s in a period, of periods 22 to 27, at 6 to 10 cells.

## Statement

Let column $k$ of the orbit of a row repeat the block $b$ of length $P \ge 1$ from time $T$ on, read from phase $s$:
the cell at time $t \ge T$ is $b_{(t + s) \bmod P}$. Let $K \ge 1$.

1. `BitGame.play_reachAt`: for every $n$ and every $t \ge T + n$, the cells $k + 1, \dots, k + K$ at time $t$ are a
   node of `reachAt b K n` at the phase $(t + s) \bmod P$.
2. `held_column`: if the row has a leftmost 1, it is impossible that at each phase $\varphi < P$ some table $M$ holds
   the node of the row at every time of phase $\varphi$ from some time on, and the refinement `refine` at phase
   $\varphi$, started from the nodes of $M$ split by the value of column $k - 1$, empties one side within some number
   of rounds and some fuel.
3. `local_column`: so in the orbit of a row with a leftmost 1, no column repeats a block each of whose phases passes
   `localCheck b K D rounds fuel φ` for some $D$, rounds and fuel.
4. `center_not_local`, `local_not_eventuallyWord`: the same for the center column of the single cell, and in the kit's
   form `Rule30StripCertificates.EventuallyWord`.
5. `column_not_local_list`, `center_not_local_list`, `local_list_not_eventually`: the same three for every entry
   $((n, \mathit{bits}), K)$ of a list with $n, K \ge 1$ whose phases all pass, for the block `wordOf n bits`.

## Argument

1. **A move sees one cell of the block.** A move from a time of phase $\psi$ reads the repeating column only through
   its cell $b_\psi$, so it is a move of the game of the block $[b_\psi]$ of one cell, and `post_sound` for that block
   puts its target in `post [b_ψ] K` of any table that holds its source.
2. **The play stays in the images** (`play_reachAt`). `reachAt b K 0 φ` is every node, and `reachAt b K (n + 1) φ`
   is the image under the move of phase $\varphi - 1$ of `reachAt b K n (φ - 1)`. By induction on $n$: at a time
   $t \ge T + n + 1$ of phase $\varphi$, the time $t - 1$ has phase $\varphi - 1$ (`pred_phase`), its node lies in
   `reachAt b K n (φ - 1)`, and the move from it reads the cell $b_{\varphi - 1}$, so step 1 puts the node of time $t$
   in `reachAt b K (n + 1) φ`.
3. **Any table that holds the play will do** (`held_column`). The proof of `phases_column` uses the images of
   `reach` only to know that they hold the node of the row at every late time of the phase. Suppose column $k - 1$
   took both values at phase $\varphi$ at arbitrarily late times. Then some node of each value is visited again and
   again (`pigeonhole`), each of them after the time from which $M$ holds the play, so both lie in $M$, in opposite
   sides. Each reaches the other, so both survive every round (`refine_sound`), and no side is ever empty. So at each
   phase column $k - 1$ is constant from some time on, it repeats with period $P$ like column $k$, and the
   [adjacent-column theorem](AdjacentColumns.md) excludes two adjacent eventually periodic columns.
4. **The check** (`local_column`). `localCheck` is the refinement of step 3 with $M$ the table `reachAt b K D φ` moved
   to the block of phase $\varphi$, which holds the play from time $T + D$ on by step 2.

Block $\varphi$ of `reach b K D` holds the same nodes as `reachAt b K D φ`; `test_reach_at` in
[tests/test_local_phases.py](../../tests/test_local_phases.py) compares the two in Python on small games. The proof
needs only step 2. The refinement, its closures and their checks are those of `phaseCheck`: what changes in the kernel
is that each of the $D$ images is a number of $2^{K+2}$ bits rather than $P \cdot 2^{K+2}$.

## In Lean

`Rule30Open.Columns.LocalPhases`. In the namespace `Rule30Open.BitGame`: `reachAt` and `localCheck`, then
`pred_phase` and `play_reachAt` (step 2, from `post_sound` of [BitGame](BitGame.md) for the block of one cell). Then
`held_column` (step 3, with `pigeonhole`, `refine_sound`, `common_bound` and `adjacent_columns`), `local_column`
(step 4), `center_not_local`, `local_not_eventuallyWord`, and for lists of blocks `column_not_local_list`,
`center_not_local_list` and `local_list_not_eventually`. The module holds no kernel check of a block; it builds in
about 2 seconds with a peak of about 450 MB.

## Relation to the kit

The kit's strip certificates (`Rule30StripCertificates`) are checked against stored tables; the kit has nothing that
decides a block from the block alone, at one phase or all of them. The statement forms come from
`Rule30StripCertificates` and `Rule30StripCertificateTable`, as in [BitGame](BitGame.md).
