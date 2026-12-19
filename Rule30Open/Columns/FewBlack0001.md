---
title: Every left half with at most 16 black cells breaks the kit's left-half pattern for 0001 within 116 steps
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlack0001
headline: [FewBlack0001.from_phase, FewBlack0001.sharp, FewBlack0001.restart, FewBlack0001.many_black, FewBlack0001.kit_form]
kit: new
kit_modules: [Rule30PeriodFourSkeleton, Rule30Ether, Rule30DrivenLeft]
evidence: [computations/few_black_left.py]
---

# Every left half with at most 16 black cells breaks the kit's left-half pattern for 0001 within 116 steps

The kit's `Rule30PeriodFourSkeleton.C3 w0001` asks whether a finitely supported left half can keep column $-1$ equal to
$(0, *, 0, 1)$ at the phases $(0, 1, 2, 3)$ beside the zero driver (the effective boundary of $0001$) for all large
steps, and it is open. This module settles the halves black at no more than 16 depths, at any depths. From step 0, read
from any phase $\varphi$ of the pattern, such a half breaks the pattern before step $H_\varphi$, with $H_0 = 116$, $H_1
= 52$, $H_2 = 59$, $H_3 = 41$, and these horizons cannot be lowered. A half that keeps the pattern from some step on
therefore has more than 16 black cells at every step from then on.

## Statement

Write $c$ for the kit's driver (`wordAt (effWord w0001)`, white at every step), $c_\varphi(t) = c(\varphi + t)$ for it
shifted by $\varphi$, and $u_s(t)$ for column $-1$ at step $t$ of `Rule30DrivenLeft.L` from the start $s$ beside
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
| 0 | 116 | 15,213 | 772,888 | 8 | 4, 11, 18, 25, 32, 39, 46, 53, 60, 67, 74, 81, 88, 95, 102, 109 |
| 1 | 52 | 2,199 | 68,330 | 1 | 3, 4, 5, 10, 11, 12, 19, 22, 24, 25, 28, 32, 43, 44, 46, 48 |
| 2 | 59 | 2,531 | 88,526 | 1 | 2, 4, 6, 9, 12, 13, 16, 19, 29, 30, 35, 36, 37, 46, 53, 54 |
| 3 | 41 | 375 | 8,523 | 1 | 1, 2, 4, 6, 8, 10, 11, 12, 14, 17, 19, 20, 23, 28, 32, 38 |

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
starts, from every phase of the driver, has at least 710 black cells at every step from 1500 to 2999, and the single
black cell beside the zero driver has 497, 992 and 2019 black cells at the steps 1000, 2000 and 4000 (`python -m
computations.few_black_left late`). So the hypothesis of `kit_form` fails for every start sampled here, and `kit_form`
is close to vacuous; `many_black` asks less of a start than those starts already have, and the content of the module is
`from_phase` with its horizons.

From phase 0 the horizon is at least $7M + 4$ for every $M$: the start black at the depths $4, 11, \dots, 4 + 7(M - 1)$
is a cut of the kit's ether, which keeps the pattern for ever, and it keeps the pattern at every step $t$ with $t + 1 <
7M + 4$ ([FewBlackEther](FewBlackEther.md), `lower_0001`). The tables give $H_0(M) = 7M + 4$ for 16 of the 23 values $M
\le 22$, and the sharp start of phase 0 above is that cut. The horizons of the other phases rise by about 4 steps per
black cell to $M = 22$, and in every phase the tree grows by a factor near 1.46 per black cell ([the
finding](../../findings/columns/few-black-left-halves.md)).

## In Lean

The module is written by `python -m computations.few_black_left lean 0001`, which builds each tree in Python with the
checker `first_break`, cuts it into a top part (`cut_top`, `treeCut`) and subtrees of at most 150,000 simulated steps,
and puts consecutive subtrees in groups of at most 150,000 steps, one `decide +kernel` per group (`grp<i>_pass`);
`tree_of_treeCut` and `groupsPass_mem` put the pieces together into `tree_pass`. The namespaces `P0` to `P3` hold the
certificates of the phases, and the theorems in the kit's terms follow them. `lake build` checks the module in 40 s, 26
s of processor time, with a peak of 739 MiB, on a machine running other jobs (load about 11 on 4 cores).

## Relation to the kit

The pinned kit states `C3 w` in `Rule30PeriodFourSkeleton` and reduces the words of period four to it. Neither part of
the pinned kit bounds the number of black cells of a start. In this repository [LeftHalf0001](LeftHalf0001.md) proves
`C3 w0001` for every start within depth 88, from every phase within 114 steps (`c3_0001_depth`), and gives the eventual
form a black cell beyond depth 88 (`c3_0001_bounded`); only the count form here is new, since a start with 16 black
cells may reach any depth. [EtherDomain](EtherDomain.md) shows that the ether keeps the condition of $0001$ for ever in
the held form (`held_etherLeft`, `ether_fits`, `ether_countdown`); [FewBlackEther](FewBlackEther.md) states it in the
kit's form. On the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68),
[`Rule30TruncatedEtherFront`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30TruncatedEtherFront.lean)
proves that cuts of periodic ethers beside a periodic clock die within a bounded time after their front arrives, for
families of periods three and four; it bounds lifetimes from above, in terms of the clock and its OR profile, not the
black cells of a start in the form of `C3`.

## Reproduce

```bash
python -m computations.few_black_left lean 0001 > Rule30Open/Columns/FewBlack0001.lean
lake build Rule30Open.Columns.FewBlack0001
python -m computations.few_black_left tables --only 0001
python -m computations.few_black_left late
python -m computations.few_black_left ether
```

The module prints in a few seconds; the tables take a few seconds per statement and `late` about 10 s.
