---
title: Every left half with at most 16 black cells breaks the kit's left-half pattern for C3s001 within 92 steps
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlackC3s001
headline: [FewBlackC3s001.from_phase, FewBlackC3s001.sharp, FewBlackC3s001.restart, FewBlackC3s001.many_black, FewBlackC3s001.kit_form]
kit: new
kit_modules: [Rule30EtherThreeSkeleton, Rule30EtherThreeLeft, Rule30DrivenLeft]
evidence: [computations/few_black_left.py]
---

# Every left half with at most 16 black cells breaks the kit's left-half pattern for C3s001 within 92 steps

The kit's `Rule30EtherThree.C3s001` asks whether a finitely supported left half can keep column $-1$ equal to $(0, *,
1)$ at the phases $(0, 1, 2)$ beside the zero driver for all large steps, and it is open. This module settles the halves
black at no more than 16 depths, at any depths. From step 0, read from any phase $\varphi$ of the pattern, such a half
breaks the pattern before step $H_\varphi$, with $H_0 = 78$, $H_1 = 92$, $H_2 = 67$, and these horizons cannot be
lowered. A half that keeps the pattern from some step on therefore has more than 16 black cells at every step from then
on.

## Statement

Write $c$ for the kit's driver (white at every step), $c_\varphi(t) = c(\varphi + t)$ for it shifted by $\varphi$, and
$u_s(t)$ for column $-1$ at step $t$ of `Rule30DrivenLeft.L` from the start $s$ beside $c_\varphi$. A start is black at
no more than $M$ depths when its black depths lie in a list of at most $M$ depths, and $M = 16$.

- `from_phase`: for every phase $\varphi < 3$ and every start $s$ black at no more than $M$ depths, $u_s(t)$ breaks
  the pattern at the phase $(\varphi + t) \bmod 3$ for some $t < H_\varphi$.
- `sharp`: for every phase $\varphi < 3$ some start black at no more than $M$ depths keeps the pattern at every step
  $t < H_\varphi - 1$ and breaks it at step $H_\varphi - 1$.
- `restart`: if $s$ keeps the pattern beside $c$ at every step $k \ge K$, its row at step $K$ is black at some depth
  outside any list of $M$ depths.
- `many_black`: the same at every step $K' \ge K$.
- `kit_form`: the kit's statement, no $K$ with the pattern kept at every step $k \ge K$, for every start whose rows
  are black at no more than $M$ depths at arbitrarily late steps.

Lean's `sharp` says at most $M$ black depths. The starts in the module are black at exactly 16 depths, which the
generator counts:

| Phase $\varphi$ | $H_\varphi$ | Nodes | Simulated steps | Kernel checks of subtrees | Black depths of the sharp start |
|---|---|---|---|---|---|
| 0 | 78 | 15,263 | 623,518 | 6 | 3, 4, 9, 12, 19, 21, 25, 26, 29, 31, 35, 41, 43, 52, 57, 68 |
| 1 | 92 | 32,322 | 1,370,870 | 12 | 2, 11, 15, 18, 25, 29, 34, 35, 37, 38, 40, 48, 53, 61, 62, 69 |
| 2 | 67 | 10,092 | 367,339 | 3 | 1, 2, 5, 9, 12, 16, 17, 19, 20, 32, 37, 40, 46, 47, 50, 61 |

## Argument

1. **The trees.** For each phase $\varphi$ the tree of [FewBlackLeft](FewBlackLeft.md) for the checker `ff3` of the
   pattern read from $\varphi$ passes with the horizon $H_\varphi$. Column $-1$ at step $t$ reads the start only at
   the depths $1, \dots, t + 1$, so a start black at no more than 16 depths agrees, through the depth that matters,
   with a node of the tree, and breaks the pattern where that node does (`few3`, from `tree_sound`). The checker
   reads the driver and the forbidden values of the pattern as schedules rotated by $\varphi$ (`rot3`); `drv_shift`
   and `fits_false` identify them with the kit's driver shifted by $\varphi$ and the kit's pattern.
2. **Sharpness.** In each namespace `P0`, `P1`, ... the start `sharpStart` printed by the generator is black at the
   depths `sharpDepths`, and the checker reports step $H_\varphi - 1$ for it (`sharp_fail`); so it keeps the pattern
   before that step and breaks it there (`keeps3`).
3. **The restart.** By `FewBlackLeft.L_add` the half from step $K$ on is the half started from its row at step $K$
   beside $c$ shifted by $K$, which is $c_{K \bmod 3}$. If that row were black at no more than 16 depths,
   `from_phase` at the phase $K \bmod 3$ would give a break at a step $K + t$, against the hypothesis. This is
   `restart`; `many_black` applies it at every $K' \ge K$, and `kit_form` reads it as the kit's statement.

**What the eventual forms are worth.** The hypothesis of `kit_form` is strong. A nonzero start never dies: if its
deepest black cell is at depth $k$, the cell at depth $k + 1$ sees white, white and black and turns black, so the
deepest black cell moves one depth deeper at every step. Beside the driver of this statement, each of 300 random nonzero
starts, from every phase of the driver, has at least 710 black cells at every step from 1500 to 2999, and the single
black cell beside the zero driver has 497, 992 and 2019 black cells at the steps 1000, 2000 and 4000 (`python -m
computations.few_black_left late`). So the hypothesis of `kit_form` fails for every start sampled here, and `kit_form`
is close to vacuous; `many_black` asks less of a start than those starts already have, and the content of the module is
`from_phase` with its horizons.

The horizons grow with $M$: from the phases 0, 1 and 2 they are 19, 26 and 13 at $M = 4$ and 111, 119 and 100 at $M =
22$, and the tree grows by a factor near 1.7 per black cell ([the
finding](../../findings/columns/few-black-left-halves.md)). Left permutivity alone gives $H_\varphi(M) \ge M + 1$ for
every $M$: the kit's `Rule30DrivenLeft.exists_prefix` makes any $M$ readings of column $-1$ from a start black only at
the depths $1, \dots, M$. So no horizon holds uniformly in $M$, and this route settles bounded counts only.

## In Lean

The module is written by `python -m computations.few_black_left lean C3s001`, which builds each tree in Python with the
checker `first_break`, cuts it into a top part (`cut_top`, `treeCut`) and subtrees of at most 150,000 simulated steps,
and puts consecutive subtrees in groups of at most 150,000 steps, one `decide +kernel` per group (`grp<i>_pass`);
`tree_of_treeCut` and `groupsPass_mem` put the pieces together into `tree_pass`. The namespaces `P0` to `P2` hold the
certificates of the phases, and the theorems in the kit's terms follow them. `lake build` checks the module in 138 s, 75
s of processor time, with a peak of 767 MiB, on a machine running other jobs (load about 11 on 4 cores).

## Relation to the kit

The pinned kit states `C3s001` in `Rule30EtherThreeSkeleton` and reduces the tail $001$ of the center column to it
(`not_eventually_001_of_C3s`); its docstring reports a C check, not kernel-checked, of `C3s001` for the starts of width
at most 70 at the three offsets. Neither part of the pinned kit bounds the number of black cells of a start, and this
module's count form, at any depths, is new. On the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68),
[`Rule30PhaseClock001`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30PhaseClock001.lean)
reduces `C3s001` to a deadline at offset zero for each width (`Deadline001`, `C3s001_of_deadline`), which also counts
width rather than black cells. In this repository [PhaseZero001](PhaseZero001.md) and
[ConstrainedLeft001](ConstrainedLeft001.md) reduce the tail $001$ to `C3s001` and to a weaker form of it.

## Reproduce

```bash
python -m computations.few_black_left lean C3s001 > Rule30Open/Columns/FewBlackC3s001.lean
lake build Rule30Open.Columns.FewBlackC3s001
python -m computations.few_black_left tables --only C3s001
python -m computations.few_black_left late
```

The module prints in a few seconds; the tables take a few seconds per statement and `late` about 10 s.
