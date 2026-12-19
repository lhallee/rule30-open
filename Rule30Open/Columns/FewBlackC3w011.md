---
title: Every left half with at most 16 black cells breaks the kit's left-half pattern for the word 011 within 82 steps
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlackC3w011
headline: [FewBlackC3w011.from_phase, FewBlackC3w011.sharp, FewBlackC3w011.restart, FewBlackC3w011.many_black, FewBlackC3w011.kit_form]
kit: new
kit_modules: [Rule30EtherThreeLeft, Rule30EtherThree, Rule30DrivenLeft]
evidence: [computations/few_black_left.py]
---

# Every left half with at most 16 black cells breaks the kit's left-half pattern for the word 011 within 82 steps

The kit's `Rule30EtherThree.C3w w011` asks whether a finitely supported left half can keep column $-1$ equal to $(*, 0,
1)$ at the phases $(0, 1, 2)$ beside the driver $(0, 1, 0)$ (the effective boundary of $011$) for all large steps, and
it is open. This module settles the halves black at no more than 16 depths, at any depths. From step 0, read from any
phase $\varphi$ of the pattern, such a half breaks the pattern before step $H_\varphi$, with $H_0 = 72$, $H_1 = 82$,
$H_2 = 67$, and these horizons cannot be lowered. A half that keeps the pattern from some step on therefore has more
than 16 black cells at every step from then on.

## Statement

Write $c$ for the kit's driver (`wordAt3 (effWord3 w011)`, black at the steps $3k + 1$), $c_\varphi(t) = c(\varphi + t)$
for it shifted by $\varphi$, and $u_s(t)$ for column $-1$ at step $t$ of `Rule30DrivenLeft.L` from the start $s$ beside
$c_\varphi$. A start is black at no more than $M$ depths when its black depths lie in a list of at most $M$ depths, and
$M = 16$.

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
| 0 | 72 | 12,965 | 473,607 | 4 | 6, 9, 11, 12, 14, 15, 16, 17, 20, 31, 34, 37, 44, 45, 60, 69 |
| 1 | 82 | 23,958 | 1,006,172 | 9 | 5, 7, 8, 10, 14, 15, 16, 26, 28, 37, 41, 48, 52, 53, 54, 65 |
| 2 | 67 | 11,114 | 409,454 | 4 | 1, 4, 8, 9, 10, 13, 17, 24, 27, 33, 34, 35, 37, 41, 44, 60 |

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
starts, from every phase of the driver, has at least 704 black cells at every step from 1500 to 2999, and the single
black cell beside the zero driver has 497, 992 and 2019 black cells at the steps 1000, 2000 and 4000 (`python -m
computations.few_black_left late`). So the hypothesis of `kit_form` fails for every start sampled here, and `kit_form`
is close to vacuous; `many_black` asks less of a start than those starts already have, and the content of the module is
`from_phase` with its horizons.

The horizons grow with $M$: from the phases 0, 1 and 2 they are 14, 20 and 15 at $M = 4$ and 122, 110 and 106 at $M =
22$, and the tree grows by a factor near 1.7 per black cell ([the
finding](../../findings/columns/few-black-left-halves.md)). No horizon holds uniformly in $M$, and the kit's ether gives
a bound that grows with $M$: its left half `etherLeft` keeps the pattern for ever (`C3w_011_ether`), it is black at 6 of
every 12 depths, and cut to its first $12j$ depths, with $6j$ black cells, it breaks the pattern first at step $2 \cdot
6j + 5$, $2 \cdot 6j + 4$ and $2 \cdot 6j$ from the phases 0, 1 and 2, for $j = 1, \dots, 100$ (`python -m
computations.few_black_left ether`). So $H_\varphi(M) \ge 2M + 6$, $2M + 5$ and $2M + 1$ when 6 divides $M$, below the
computed slopes of 5.0 to 6.7 per black cell, least-squares fits over $8 \le M \le 22$ that are not asymptotic rates.

## In Lean

The module is written by `python -m computations.few_black_left lean C3w011`, which builds each tree in Python with the
checker `first_break`, cuts it into a top part (`cut_top`, `treeCut`) and subtrees of at most 150,000 simulated steps,
and puts consecutive subtrees in groups of at most 150,000 steps, one `decide +kernel` per group (`grp<i>_pass`);
`tree_of_treeCut` and `groupsPass_mem` put the pieces together into `tree_pass`. The namespaces `P0` to `P2` hold the
certificates of the phases, and the theorems in the kit's terms follow them. `lake build` checks the module in 107 s, 59
s of processor time, with a peak of 765 MiB, on a machine running other jobs (load about 11 on 4 cores).

## Relation to the kit

The pinned kit states `C3w` in `Rule30EtherThreeLeft`, proves that its ether keeps the pattern of `C3w w011` for ever
(`C3w_011_ether`), and reports in a docstring a C search, not kernel-checked, in which every start of width at most 70
breaks the pattern of $011$ by step 99 at all three phases. Neither part of the pinned kit bounds the number of black
cells of a start. On the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68),
[`Rule30PeriodThreeArithmeticH`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30PeriodThreeArithmeticH.lean)
proves the same kind of statement for phase 0 and at most 12 black cells (`no_finite_survivor_popcount_le_12`: no such
start survives to step 51), by the same tree (`checkPopTree`); this module extends it to 16 black cells and to every
phase. The tree for 12 black cells from phase 0 has 1,620 nodes and horizon 51 by `python -m computations.few_black_left
tables`, where the docstring of `checkPopTree_12_ok` says 1,720 nodes.
[`Rule30PeriodThreeCoupledArithmetic`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30PeriodThreeCoupledArithmetic.lean)
proves `no_coupled_popcount_le_24` for 24 black cells under a stronger, coupled hypothesis (the pattern `*01` together
with conditions on the gaps of $011$), which does not cover the left half alone, and `truncated_q0_exact_first_fail`
gives the first break of every cut of the ether from phase 0 exactly, in agreement with the bound above.

## Reproduce

```bash
python -m computations.few_black_left lean C3w011 > Rule30Open/Columns/FewBlackC3w011.lean
lake build Rule30Open.Columns.FewBlackC3w011
python -m computations.few_black_left tables --only C3w011
python -m computations.few_black_left late
python -m computations.few_black_left ether
```

The module prints in a few seconds; the tables take a few seconds per statement and `late` about 10 s.
