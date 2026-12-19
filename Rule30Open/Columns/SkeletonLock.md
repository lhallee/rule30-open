---
title: Beside 0001, the skeleton of column 1 absorbs every right half that shows one 0011 block, and a lock on the skeleton's free bit alone excludes 0001 from the center column
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SkeletonLock
headline: [SkeletonLock.skeleton_absorbing, SkeletonLock.skeleton_columns, SkeletonLock.column_one_trichotomy, SkeletonLock.drv_skeleton_absorbing, SkeletonLock.skelLock_iff_lit, SkeletonLock.lock_imp_skelLock, SkeletonLock.skelLock_excludes, SkeletonLock.center_not_0001_of_skelLock]
kit: refines
kit_modules: [Rule30PeriodFourSkeleton, Rule30Ether, Rule30MaskedJen]
---

# Beside 0001, the skeleton of column 1 absorbs every right half that shows one 0011 block, and a lock on the skeleton's free bit alone excludes 0001 from the center column

Beside a column that repeats $0001$, column 1 reads $0^a 1^{4-a}$ on each block of four steps, and the values $a$
follow a graph of 13 edges ([ColumnOneBlocks](ColumnOneBlocks.md)). This module proves, for every rule 30 right half
driven by $0001$, finite or not, that once column 1 shows a block $0011$ it stays in the skeleton: every later block
reads $0011$ or $0111$, and every $0111$ is followed by $0011$. On the skeleton, columns 1 to 4 are fixed except
through one free bit per block. The kit proves the skeleton for the true center column through masked Jen; here it
follows from the light cone alone. As a consequence, the kit's open `Lock` for $0001$ can be weakened, to the halves
that show a $0011$ block and to the free bit alone, and still exclude $0001$ as a tail of the center column.

## Statement

Let $F(t, p)$, $p \ge 0$, follow rule 30 on the columns $p \ge 1$ (the kit's `IsR30 F`) with column 0 reading $0001$
from a time $T$ on: $F(t, 0) = 1$ exactly when $t \equiv 3 \pmod 4$, for $t \ge T$. Block $n$ is the times
$4n, \dots, 4n + 3$, and $a_n$ = `colOneVal F (4n)` is the number of white cells of column 1 on it. Write
$b_m = F(4m + 1, 1)$, the cell of column 1 at phase 1 of block $m$.

- `skeleton_absorbing`: if $T \le 4n$ and $a_n = 2$, then for every $m \ge n$, $a_m \in \{1, 2\}$, and $a_m = 1$
  implies $a_{m+1} = 2$.
- `skeleton_columns`: under the same hypotheses, for every $m \ge n$, column 1 reads $0, b_m, 1, 1$ on block $m$ and
  column 2 reads $b_m, 1, \lnot b_m, 0$. If $b_m = 0$, column 3 reads $1, 1, 0, \lnot b_{m+1}$ and
  $F(4m + 2, 4) = b_{m+1}$. If $b_m = 1$, column 3 reads $1, 0, 1, 1$ and $b_{m+1} = 0$.
- `column_one_trichotomy`: there is $n_0$ with $T \le 4 n_0$ such that from block $n_0$ on, column 1 is in the
  skeleton as in `skeleton_absorbing`, or $a_m = 3$ for every $m \ge n_0$, or every pair $(a_m, a_{m+1})$ is one of
  the five edges $0 \to 1$, $0 \to 4$, $1 \to 4$, $4 \to 0$, $4 \to 1$.
- `drv_skeleton_absorbing`: the first two statements for the kit's driven half `drv (wordAt w0001) x`, for every
  $x : \mathbb{N} \to \mathrm{Bool}$, with $T = 0$.
- `SkelLock` (a definition, open): for every finitely supported right half $x$ driven by $0001$ whose column 1 has
  $a_m = 2$ for some $m$, the free bits $b_k$ are eventually periodic in $k$, or some column $q \ge 1$ is eventually
  periodic in $t$. `SkelLockLit` asks the same of the halves whose column 1 reads $0, b_k, 1, 1$ from some block on,
  with no two consecutive $b_k = 1$. `skelLock_iff_lit`: the two hypotheses are equivalent.
- `lock_imp_skelLock`: `KitLock w0001` implies `SkelLock`. `KitLock w` is the kit's `Rule30Ether.Lock w`, restated
  word for word: every finitely supported right half driven by $w$ has column 1 eventually periodic, with a period
  $4Q$, at the white times of the drive, or some column $q \ge 1$ eventually periodic.
- `skelLock_excludes`, `center_not_0001_of_skelLock`: if `SkelLock` holds, there is no $T$ with
  $c(t) = $ `wordAt w0001 (t - T)` for every $t \ge T$, so the center column does not eventually repeat $0001$ in any
  rotation.

## Argument

1. **A light cone of 8 cells.** As in [ColumnOneBlocks](ColumnOneBlocks.md), columns 1 to 8 at a block start $t_0$
   and the drive, which reads $0001\,000$ at times $t_0$ to $t_0 + 6$, determine column 1 on two blocks and columns 1
   to 5 on the first. Three checks read that cone.
   - (A) If the block at $t_0$ is $0011$ and the block at $t_0 + 4$ is $0111$, columns 1 to 4 read $0, 1, 1, 1$ at
     time $t_0 + 4$.
   - (B) If columns 1 to 4 read $0, 1, 1, 1$ at time $t_0$, the block at $t_0$ is $0111$, the block at $t_0 + 4$ is
     $0011$, column 2 reads $1, 1, 0, 0$ and column 3 reads $1, 0, 1, 1$ on the block.
   - (C) If the block at $t_0$ is $0011$, column 2 reads $0, 1, 1, 0$, column 3 reads $1, 1, 0, \lnot b'$, and column 4
     at time $t_0 + 2$ reads $b'$, where $b' = F(t_0 + 5, 1)$.

   Each holds for all $2^8 = 256$ rows of 8 cells, so for every $F$.
2. **The skeleton is absorbing.** By induction on $k$, block $n + k$ is $0011$, or it is $0111$ and block
   $n + k - 1$ is $0011$. From $0011$ the graph allows only $0011$ and $0111$ ($2 \to 1$, $2 \to 2$). A $0111$ block
   after a $0011$ block starts with columns 1 to 4 reading $0, 1, 1, 1$ by (A), and then (B) makes the next block
   $0011$. The graph alone would allow $1 \to 3$ and $1 \to 4$; the block before rules them out.
3. **The columns.** On a $0011$ block, $b_m = 0$ and (C) gives columns 2 to 4. On a $0111$ block, $b_m = 1$, the block
   before is $0011$, and (A) with (B) gives column 2 as $1, 1, 0, 0$, column 3 as $1, 0, 1, 1$, and a next block $0011$,
   so $b_{m+1} = 0$. In both cases column 2 reads $b_m, 1, \lnot b_m, 0$.
4. **Three ways to end.** If some block from $\lceil T/4 \rceil$ on has value 2, step 2 applies. Otherwise, if some
   block has value 3, every later one does, since the edges out of 3 go to 2 or 3. Otherwise no value is 2 or 3 from
   that block on, and the edges of the graph inside $\{0, 1, 4\}$ are the five listed.
5. **The two forms of the lock.** A half in the literal skeleton shows a $0011$ block: block $n_0$ if $b_{n_0} = 0$,
   and block $n_0 + 1$ otherwise, since then $b_{n_0 + 1} = 0$. Conversely, step 3 puts every half with a $0011$ block
   in the literal skeleton from that block on. The times $4k + 1$ are white times of the drive, so the kit's `Lock`
   gives $b_{k + Q} = b_k$ for large $k$, which is the first alternative of `SkelLock`.
6. **The exclusion.** Suppose $c(t)$ repeats $0001$ from $T$ on. The row at time $T$ is white beyond cell $T$, and from
   $T$ on the columns $p \ge 0$ are the half driven by $0001$ from that row. The kit's `skeleton_0001` and `no11_0001`
   say that column 1 of the true evolution is eventually white at phase 0 and black at phases 2 and 3, with no two
   consecutive black free bits. So column 1 shows a $0011$ block, and `SkelLock` applies. If $b$ is eventually periodic
   with period $Q$, column 1 is eventually periodic with period $4Q$ at phases 0, 1 and 2, the white times of the
   center, while the center has period 4; masked Jen excludes that. If some column $q \ge 1$ is eventually periodic,
   so are it and the center, which Jen's theorem excludes.

## In Lean

`cq` reads a cell of the cone of a row, computed by `cobRows` of [ColumnOneBlocks](ColumnOneBlocks.md). `checkA`,
`checkB` and `checkC` are checks (A), (B) and (C) on a row of 8 cells, and `checks_all` evaluates them on all 256 rows
by `decide +kernel`. `checks_F` instantiates them at the row of $F$ at time $t_0$, and `cq_cell` turns a cone cell into
a cell of $F$ through `cob_cell`. `sk_A`, `sk_B` and `sk_C` are (A), (B) and (C) for $F$. `edge_from_two`,
`edge_from_three` and `edge_014` check the needed facts about the 13 edges. `absorbing_inv` is the induction of step 2,
and `skeleton_absorbing`, `skeleton_columns` and `column_one_trichotomy` follow. `skelLock_excludes` follows the kit's
proof of `lock_excludes`, with the kit's `cell_eq_drv`, `skeleton_0001`, `no11_0001`, `Rule30MaskedJen.masked_jen`
and `Rule30Jen.jen`. The module builds in a few seconds, and the audit finds only `propext`, `Classical.choice` and
`Quot.sound`.

## What it does not say

- `SkelLock` is open. It follows from the kit's `Lock` for $0001$ and implies the exclusion of $0001$; nothing here
  shows that it is strictly weaker than `Lock`. The halves it leaves out are those that never show a $0011$ block, which
  by `column_one_trichotomy` settle into the value 3 or walk in $\{0, 1, 4\}$ forever; no finite half is shown to walk
  in $\{0, 1, 4\}$ forever.
- On the skeleton, columns 1 to 4 are fixed except through the free bit, so `SkelLock` is a statement about the free
  bit sequence $b$ of a finite half, which carries the chaotic part of the half. Whether it is eventually periodic is
  a question of the same kind as the problem. The exact channel from a free column into column 1 keeps positive entropy
  at every width tested ([the channel ladder](../../negative-results/columns/channel-ladder.md)).
- Nothing here concerns $0011$ or $0111$.

## Relation to the kit

The kit's
[`Rule30PeriodFourSkeleton`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean)
proves, for the true center column eventually $0001$, through its rank certificates and masked Jen, that column 1 is
eventually in the skeleton (`skeleton_0001`) with no two consecutive black free bits (`no11_0001`). This module proves
that the skeleton absorbs every driven half that shows one $0011$ block, with no hypothesis on the center and no use
of Jen's theorem, and gives columns 2 to 4 on it. The kit's main branch, after the pinned commit, adds
`Rule30Ether.Lock` with `lock_excludes` ([the kit's pull requests](../../literature/kit-pull-requests.md)); `KitLock`
restates it because the pinned kit lacks it, and `lock_imp_skelLock` shows that `SkelLock` is implied by it. The
driven half `drv`, `IsR30`, `rowOf` and `wordAt` are the kit's
[`Rule30Ether`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30Ether.lean).
