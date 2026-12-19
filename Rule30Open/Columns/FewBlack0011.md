---
title: Every left half with at most 16 black cells breaks the kit's left-half pattern for 0011 within 119 steps
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlack0011
headline: [FewBlack0011.from_phase, FewBlack0011.sharp, FewBlack0011.restart, FewBlack0011.many_black, FewBlack0011.kit_form]
kit: new
kit_modules: [Rule30PeriodFourSkeleton, Rule30Ether, Rule30DrivenLeft]
evidence: [computations/few_black_left.py]
---

# Every left half with at most 16 black cells breaks the kit's left-half pattern for 0011 within 119 steps

The kit's `Rule30PeriodFourSkeleton.C3 w0011` asks whether a finitely supported left half can keep column $-1$ equal to
$(*, 0, 0, 1)$ at the phases $(0, 1, 2, 3)$ beside the driver $(0, 0, 1, 0)$ (the effective boundary of $0011$) for all
large steps, and it is open. This module settles the halves black at no more than 16 depths, at any depths. From step 0,
read from any phase $\varphi$ of the pattern, such a half breaks the pattern before step $H_\varphi$, with $H_0 = 119$,
$H_1 = 118$, $H_2 = 113$, $H_3 = 71$, and these horizons cannot be lowered. A half that keeps the pattern from some step
on therefore has more than 16 black cells at every step from then on.

## Statement

Write $c$ for the kit's driver (`wordAt (effWord w0011)`, black at the steps $4k + 2$), $c_\varphi(t) = c(\varphi + t)$
for it shifted by $\varphi$, and $u_s(t)$ for column $-1$ at step $t$ of `Rule30DrivenLeft.L` from the start $s$ beside
$c_\varphi$. A start is black at no more than $M$ depths when its black depths lie in a list of at most $M$ depths, and
$M = 16$.

- `from_phase`: for every phase $\varphi < 4$ and every start $s$ black at no more than $M$ depths, $u_s(t)$ breaks
  the pattern at the phase $(\varphi + t) \bmod 4$ for some $t < H_\varphi$.
- `sharp`: for every phase $\varphi < 4$ some start black at no more than $M$ depths keeps the pattern at every step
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
| 0 | 119 | 8,466 | 404,918 | 4 | 5, 12, 19, 26, 33, 40, 47, 54, 61, 68, 75, 82, 89, 96, 103, 110 |
| 1 | 118 | 6,402 | 326,595 | 3 | 6, 13, 20, 27, 34, 41, 48, 55, 62, 69, 76, 83, 90, 97, 104, 111 |
| 2 | 113 | 10,242 | 513,057 | 5 | 3, 6, 13, 20, 27, 34, 41, 48, 55, 62, 69, 76, 83, 90, 97, 104 |
| 3 | 71 | 2,217 | 78,490 | 1 | 1, 4, 6, 7, 12, 13, 19, 29, 30, 31, 32, 41, 44, 57, 59, 61 |

## Argument

1. **The trees.** For each phase $\varphi$ the tree of [FewBlackLeft](FewBlackLeft.md) for the checker `ff4` of the
   pattern read from $\varphi$ passes with the horizon $H_\varphi$. Column $-1$ at step $t$ reads the start only at
   the depths $1, \dots, t + 1$, so a start black at no more than 16 depths agrees, through the depth that matters,
   with a node of the tree, and breaks the pattern where that node does (`few4`, from `tree_sound`). The checker
   reads the driver and the forbidden values of the pattern as schedules rotated by $\varphi$ (`rot4`); `drv_shift`
   and `fits_false` identify them with the kit's driver shifted by $\varphi$ and the kit's pattern.
2. **Sharpness.** In each namespace `P0`, `P1`, ... the start `sharpStart` printed by the generator is black at the
   depths `sharpDepths`, and the checker reports step $H_\varphi - 1$ for it (`sharp_fail`); so it keeps the pattern
   before that step and breaks it there (`keeps4`).
3. **The restart.** By `FewBlackLeft.L_add` the half from step $K$ on is the half started from its row at step $K$
   beside $c$ shifted by $K$, which is $c_{K \bmod 4}$. If that row were black at no more than 16 depths,
   `from_phase` at the phase $K \bmod 4$ would give a break at a step $K + t$, against the hypothesis. This is
   `restart`; `many_black` applies it at every $K' \ge K$, and `kit_form` reads it as the kit's statement.

**What the eventual forms are worth.** The hypothesis of `kit_form` is strong. A nonzero start never dies: if its
deepest black cell is at depth $k$, the cell at depth $k + 1$ sees white, white and black and turns black, so the
deepest black cell moves one depth deeper at every step. Beside the driver of this statement, each of 300 random nonzero
starts, from every phase of the driver, has at least 702 black cells at every step from 1500 to 2999, and the single
black cell beside the zero driver has 497, 992 and 2019 black cells at the steps 1000, 2000 and 4000 (`python -m
computations.few_black_left late`). So the hypothesis of `kit_form` fails for every start sampled here, and `kit_form`
is close to vacuous; `many_black` asks less of a start than those starts already have, and the content of the module is
`from_phase` with its horizons.

From the phases 0 and 1 the horizon is at least $7M + 5$ and $7M + 6$ for every $M$: the cuts of the ether black at the
depths $5 + 7j$ and $6 + 7j$ keep the pattern at every step $t$ with $t + 1 < 7M + 5$ and $7M + 6$
([FewBlackEther](FewBlackEther.md), `lower_0011_p0`, `lower_0011_p1`). From phase 2 the tables give $H_2(M) \ge 7M - 1$
for every $M \le 22$, and the starts black at the depths $6 + 7j$ of a window of 420 depths with depth 3 or depth 5
added keep the pattern through step 424 (`python -m computations.few_black_left ether`); no Lean module proves a bound
for this phase. The horizon of phase 3 rises by about 4 steps per black cell to $M = 22$ ([the
finding](../../findings/columns/few-black-left-halves.md)).

## In Lean

The module is written by `python -m computations.few_black_left lean 0011`, which builds each tree in Python with the
checker `first_break`, cuts it into a top part (`cut_top`, `treeCut`) and subtrees of at most 150,000 simulated steps,
and puts consecutive subtrees in groups of at most 150,000 steps, one `decide +kernel` per group (`grp<i>_pass`);
`tree_of_treeCut` and `groupsPass_mem` put the pieces together into `tree_pass`. The namespaces `P0` to `P3` hold the
certificates of the phases, and the theorems in the kit's terms follow them. `lake build` checks the module in 56 s, 38
s of processor time, with a peak of 740 MiB, on a machine running other jobs (load about 11 on 4 cores).

## Relation to the kit

The pinned kit states `C3 w` in `Rule30PeriodFourSkeleton` and reduces the words of period four to it. Neither part of
the pinned kit bounds the number of black cells of a start. In this repository [LeftHalfDriven](LeftHalfDriven.md)
proves `C3 w0011` for every start within depth 88 (`c3_0011_small`) and gives the eventual form a black cell beyond
depth 88 (`c3_0011_bounded`); the count form here is new, since a start with 16 black cells may reach any depth. The
ether's alignments are checked in `tests/test_absorption.py` and proved in the kit's form in
[FewBlackEther](FewBlackEther.md). On the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68),
[`Rule30TruncatedEtherFront`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30TruncatedEtherFront.lean)
proves that cuts of periodic ethers beside a periodic clock die within a bounded time after their front arrives, for
families that include clocks of $0011$ (`excludes_c0011_y1111`); it bounds lifetimes from above, in terms of the clock
and its OR profile, not the black cells of a start in the form of `C3`.

## Reproduce

```bash
python -m computations.few_black_left lean 0011 > Rule30Open/Columns/FewBlack0011.lean
lake build Rule30Open.Columns.FewBlack0011
python -m computations.few_black_left tables --only 0011
python -m computations.few_black_left late
python -m computations.few_black_left ether
```

The module prints in a few seconds; the tables take a few seconds per statement and `late` about 10 s.
