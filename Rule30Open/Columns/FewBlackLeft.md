---
title: A light-cone tree settles the driven left half for starts with few black cells at any depths
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlackLeft
headline: [FewBlackLeft.L_ofNat, FewBlackLeft.tree_sound, FewBlackLeft.L_add, FewBlackLeft.few3, FewBlackLeft.few4]
kit: bridge
kit_modules: [Rule30DrivenLeft]
---

# A light-cone tree settles the driven left half for starts with few black cells at any depths

The kit's left-half statements of periods three and four (`Rule30EtherThree.C3s001`, `Rule30EtherThree.Q001`,
`Rule30EtherThree.C3w`, `Rule30PeriodFourSkeleton.C3`) run Rule 30 on the cells left of a column that is replaced by a
periodic driver (`Rule30DrivenLeft.L`) and ask whether column $-1$ can keep a periodic pattern for ever. This module
holds what their forms for few black cells share: a packed run that agrees with the kit's `L`, checkers of patterns of
period three and four, and a finite tree whose kernel check covers every start black at no more than $M$ depths, at
any depths. The modules [FewBlackC3s001](FewBlackC3s001.md), [FewBlackQ001](FewBlackQ001.md),
[FewBlackC3w011](FewBlackC3w011.md), [FewBlack0001](FewBlack0001.md), [FewBlack0011](FewBlack0011.md) and
[FewBlack0111](FewBlack0111.md) apply it to the six statements, and [FewBlackLatch](FewBlackLatch.md) to `LeftLatch`.

## Statement

Write $L_c(s)(t, p)$ for the kit's driven left half from the start $s$ beside the driver $c$, and $\bar y$ for the
start packed in a natural number $y$, black at depth $j + 1$ exactly when bit $j$ of $y$ is 1 (`ofNat`).

- `L_ofNat`: for a driver $d$ with values in $\{0, 1\}$, $L_{d = 1}(\bar y)(t, -(j + 1))$ is bit $j$ of `prunN d y t`,
  the run of $y \mapsto (y \gg 1) \oplus (y \lor (y \ll 1) \lor d_t)$.
- `tree_sound`: let `Breaks s t` say that the start $s$ breaks a pattern at step $t$ and depend only on the depths
  $1, \dots, t + 1$ of $s$, and let `F y < H` imply `Breaks (ofNat y) (F y)`. If `tree F H rem y nextB` passes, every
  start that agrees with $\bar y$ at the depths $1, \dots, \mathit{nextB}$ and is black at no more than `rem` depths
  beyond them breaks the pattern at some step $t < H$.
- `L_add`: $L_c(s)(K + t, p) = L_{c(K + \cdot)}(L_c(s)(K, \cdot))(t, p)$ for $p \le 0$: the half from step $K$ on is
  the half started from its row at step $K$ beside the shifted driver.
- `few3`, `few4`: if the tree of the checker `ff3 d0 d1 d2 v0 v1 v2 n 0` (or `ff4`) passes for $M$ black cells with
  horizon $H \le 3n$ (or $4n$), every start black at no more than $M$ depths, beside the driver with schedule $d$, has
  column $-1$ equal to the forbidden value $v$ of its step at some step $t < H$ (a value 2 is never forbidden).

## Argument

1. **The packed run.** Rule 30 at depth $j + 1 \ge 2$ reads the depths $j + 2$, $j + 1$ and $j$, which are the bits
   $j + 1$, $j$ and $j - 1$ of $y$; at depth 1 the right neighbor is the driver. So one step is
   $(y \gg 1) \oplus (y \lor (y \ll 1) \lor d_t)$ on bits, and induction on $t$ gives `L_ofNat` from the kit's
   `L_zero`, `L_succ` and `L_col0`.
2. **The checkers.** `ff3` runs three steps per round and returns the first step at which bit 0 has the forbidden value
   of its step, or $t + 3n$ after $n$ rounds; `ff3_spec` states this against `prunN`. `ff4` is the same with four.
3. **The light cone.** Column $-1$ at step $t$ reads the start only at the depths $1, \dots, t + 1$ (the kit's
   `Rule30DrivenLeft.light_cone`, through `col_cone`). So if a start $\bar y$ breaks the pattern at $F(y)$, every start
   that agrees with it at the depths $1, \dots, F(y) + 1$ breaks it there too.
4. **The tree.** Take a start $s$ black at no more than $M$ depths and walk down: at a node $y$ whose black cells lie
   below bit `nextB`, either $s$ has no black depth in $\mathit{nextB} + 1, \dots, F(y) + 1$, and then $s$ agrees with
   $\bar y$ through depth $F(y) + 1$ and breaks at $F(y) < H$, or its first such depth is $b + 1$ with
   $\mathit{nextB} \le b \le F(y)$, and $s$ agrees with the child $y + 2^b$ through depth $b + 1$, with one black cell
   fewer to place (`exists_least`). Induction on `rem` gives `tree_sound`.
5. **The cut.** A tree too large for one kernel check is checked as a top part, whose nodes stop at a list of roots
   (`treeCut`), and the subtrees of the roots in groups (`groupsPass`); `tree_of_treeCut` puts the pieces together.
6. **The restart.** `L_add` is induction on $t$ with `L_succ`. A start that keeps an eventual pattern from step $K$ on
   gives a start, its row at step $K$, that keeps the pattern from step 0 read from phase $K \bmod p$; so each
   statement's eventual form for few black cells comes down to its forms from step 0 at every phase.
7. **Few black cells.** `few3` and `few4` join 1 to 4. `keeps3`, `keeps4` and `depths_of_ok` serve the sharpness
   witnesses of the statement modules: a start whose checker reports step $r$ keeps every allowed value before $r$.

## In Lean

The packed run is `dstep`, `prunN` and `ofNat`, with `L_ofNat` and the periodicity `prunN_add`. The checkers are `ff3`
and `ff4` with the schedules `sched3`, `sched4`, the rotations `rot3`, `rot4` and the specifications `ff3_spec`,
`ff4_spec`. The tree is `tree`, built with `Nat.rec` and `checkRange` so that the kernel evaluates it with raw `Nat`
operations, and `tree_sound` is stated for any checker `F` and any predicate `Breaks` that respects the light cone, so
[FewBlackLatch](FewBlackLatch.md) uses it unchanged. The cut is `treeCut`, `tree_of_treeCut`, `groupsPass` and
`groupsPass_mem`. `lake build` checks the module in 13 s with a peak of 441 MiB, and `lake env lean` in 12 s, 6.5 s of
processor time, with a peak of 425 MiB, on a machine running other jobs (load about 10 on 4 cores).

## Relation to the kit

The module builds on the pinned kit's `Rule30DrivenLeft`: `L`, `L_zero`, `L_succ`, `L_col0` and `light_cone`. Neither
part of the pinned kit packs the driven half or has a tree over black cells. On the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68),
[`Rule30DrivenLeft`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30DrivenLeft.lean)
proves `L_add` with the same statement, and
[`Rule30PeriodThreeArithmeticH`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30PeriodThreeArithmeticH.lean)
checks the same kind of tree for one statement (`checkPopTree`, see [FewBlackC3w011](FewBlackC3w011.md)). The tree
of [FewBlack](../PeriodTwo/FewBlack.md) does the same for the zero-boundary half of period two.
