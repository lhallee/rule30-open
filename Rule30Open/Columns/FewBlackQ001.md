---
title: Every left half with at most 8 black cells turns column -1 white at a step 3k below 94
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlackQ001
headline: [FewBlackQ001.few, FewBlackQ001.kit_form, FewBlackQ001.sharp]
kit: new
kit_modules: [Rule30EtherThreeLeft, Rule30DrivenLeft]
evidence: [computations/few_black_left.py]
---

# Every left half with at most 8 black cells turns column -1 white at a step 3k below 94

The kit's `Rule30EtherThree.Q001` says that no start of the left half beside the zero driver with a leftmost black
cell keeps column $-1$ black at every step $3k$, from step 0, and it excludes $001$ repeated as a tail of the center
column (`not_eventually_001_of_Q001`); it is open. This module proves it for the starts black at no more than 8
depths, at any depths: column $-1$ is white at some step $3k < 94$, and 94 cannot be lowered. Unlike the eventual forms
of [FewBlackC3s001](FewBlackC3s001.md) and its siblings, the extra hypothesis here is on the start itself, so
`kit_form` is the kit's statement restricted to a class of starts that the kit's statement covers.

## Statement

Write $u_s(t)$ for column $-1$ at step $t$ of `Rule30DrivenLeft.L` from the start $s$ beside the zero driver, and
$M = 8$.

- `few`: every start $s$ whose black depths lie in a list of at most $M$ depths has $u_s(3k) = 0$ for some $k$ with
  $3k < 94$.
- `kit_form`: the kit's statement under the extra hypothesis that the start is black at no more than $M$ depths: such a
  start with a leftmost black cell does not have $u_s(3k) = 1$ for every $k$.
- `sharp`: the start black exactly at the depths 1, 2, 7, 12, 16, 21, 45 and 88 has $u_s(3k) = 1$ at every step
  $3k < 93$ and $u_s(93) = 0$.

## Argument

The tree of [FewBlackLeft](FewBlackLeft.md) for the checker `ff3 0 0 0 0 2 2`, which forbids white at the steps $3k$
and nothing at the other steps, passes for 8 black cells with the horizon 94. It has 25,080 nodes and 844,662 simulated
steps, cut into a top part of 4 nodes and 25 subtrees checked in 8 groups. `few3` turns it into a step $t < 94$ at
which column $-1$ has the forbidden value of its step; only the steps $3k$ forbid anything, so $t = 3k$ and column $-1$
is white there (`few`). `kit_form` follows at once. For `sharp` the checker reports step 93 for the start of the
module (`P0.sharp_fail`), so `keeps3` gives black at every step $3k < 93$ and white at 93. Lean's `sharp` states that
the start's black depths lie in the list of 8 depths; the generator counts exactly 8 black cells.

The horizons grow fast: 1, 7, 16, 22, 31, 49, 64, 88 and 94 for $M = 0, \dots, 8$, and 106, 121, 133 and 148 for
$M = 9, \dots, 12$, where the tree has 5,580,507 nodes and grows by a factor near 3.8 per black cell ([the
finding](../../findings/columns/few-black-left-halves.md)). The checker constrains one step in three, against two in
three for `C3s001`, which leaves many more starts alive at each level.

## In Lean

The module is written by `python -m computations.few_black_left lean Q001`: the namespace `P0` holds the tree, cut
and grouped as in [FewBlackC3s001](FewBlackC3s001.md), and the theorems in the kit's terms follow it. `lake build`
checks the module in 55 s, 28 s of processor time, with a peak of 716 MiB, on a machine running other jobs (load about
11 on 4 cores).

## Relation to the kit

The pinned kit states `Q001` in `Rule30EtherThreeLeft`, proves that finiteness is essential (`Q001_stripe`: the
infinite stripe keeps column $-1$ black at every step $3k$), and reports in a docstring a C search, not kernel-checked,
in which every start of width at most 37 breaks `Q001` by step 94. Neither part of the pinned kit bounds the number of
black cells of a start, and the count form here, at any depths, is new; it covers starts far wider than 37 cells,
such as the sharp start, which reaches depth 88. On the kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68) no module
bounds the black cells of a start for `Q001`.

## Reproduce

```bash
python -m computations.few_black_left lean Q001 > Rule30Open/Columns/FewBlackQ001.lean
lake build Rule30Open.Columns.FewBlackQ001
python -m computations.few_black_left tables --only Q001
```

The module prints in about a second, and the tables to $M = 12$ take a few seconds.
