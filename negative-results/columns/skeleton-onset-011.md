---
title: Driven by 011, some right half breaks the kit's skeleton of column 1 at every step up to 30 that it fixes, and no strip of up to 16 columns proves an onset
category: columns
problems: [1]
status: negative
kind: no-signal
evidence: [computations/skeleton_onset.py]
---

# Driven by 011, some right half breaks the kit's skeleton of column 1 at every step up to 30 that it fixes, and no strip of up to 16 columns proves an onset

Beside a center column repeating $001$, column 1 is white at every first white step from step 23 on, for every right
half, finite or not, by a rank certificate on 13 columns that does not use Jen's theorem
([PhaseZero001](../../Rule30Open/Columns/PhaseZero001.md)). For $011$ the kit's
[`Rule30EtherThreeSkeleton.skeleton_011`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean)
says that column 1 is eventually black at phase 1 and white at phase 2, the two black steps of the period, for the
single black cell from an unknown time, through masked Jen. Here the center reads $011$ at the phases 0, 1 and 2, and
a right half is driven from a start phase as for $001$. Does `skeleton_011` hold from one step on for every right half,
so that a certificate of the same kind, or a cone with the shift argument, proves it with an explicit time?

## What was done

Three tests by `computations/skeleton_onset.py`, each run for $001$ with its skeleton (column 1 white at phase 0) as
the control.

1. **Cones.** For every start phase and every step $T$ at which the skeleton fixes column 1, up to step 30 for $011$
   and step 26 for $001$, all $2^{T + 1}$ rows of $T + 1$ cells, which decide column 1 at step $T$ for every right
   half, finite or not, with the rows that break the skeleton counted by the C program
   `computations/skeleton_onset.c`. The row at step $3j$ of a driven half is again a right half driven from the same
   start phase, so a step with no breaking row has none three steps later; an onset that holds for every right half
   from some step $S$ on would show as no breaking row at the fixed steps from $S$ to the last one tested.
2. **Strips.** For widths $W$ from 3 to 16, the strip relaxation with column $W + 1$ free at every step: the good
   set, the greatest set of states (phase, window of columns 1 to $W$) that both successors keep and on which column 1
   is on the skeleton, and the backward ranks. A rank certificate of the kind that proves PhaseZero001 exists on $W$
   columns exactly when every state has a rank. The graph of states also gives what the free column can do forever:
   break the skeleton at infinitely many steps, from the states that reach a breaking state on a cycle (by the strongly
   connected components of the graph), and keep column 1 off the skeleton at every step that the skeleton fixes, from
   the greatest set of states, each off the skeleton or at a phase that it does not fix, in which every state has a
   successor in the set. A state with a rank can do neither, since from it every path enters the good set within its
   rank and then keeps column 1 on the skeleton.
3. **Periodic halves.** Every right half of spatial period at most 10, 2,046 patterns, from each start phase, run
   exactly for 900 steps.

## Outcome

Under $011$ rows break the skeleton at every step up to 30 at which it fixes column 1, in every start phase; under
$001$ no row breaks its skeleton from the steps 24, 23 and 25 on.

| word | start phase | fixed steps with a breaking row | at the last fixed step tested |
|---|---|---|---|
| $011$ | 0 | all 20 up to step 30, from 1 to 29 | 278,528 of $2^{30}$ rows at step 29 |
| $011$ | 1 | all 21 up to step 30, from 0 to 30 | 786,432 of $2^{31}$ at step 30 |
| $011$ | 2 | all 21 up to step 30, from 0 to 30 | 1,114,112 of $2^{31}$ at step 30 |
| $001$ | 0 | 8 of the 9 up to step 26, from 0 to 21 | none of $2^{25}$ at step 24 |
| $001$ | 1 | 7 of the 9 up to step 26, from 2 to 20 | none of $2^{24}$ at step 23 or of $2^{27}$ at step 26 |
| $001$ | 2 | 8 of the 9 up to step 26, from 1 to 22 | none of $2^{26}$ at step 25 |

The share of breaking rows under $011$ falls with the step without reaching 0: from start phase 0, at the steps of
phase 2, it is 1 of 8 at step 2, 3,072 of $2^{21}$ at step 20, 49,152 of $2^{27}$ at step 26 and 278,528 of $2^{30}$
at step 29.

The strips under $011$ leave states without a rank at every width from 3 to 16: 1, 1 and 2 at the phases 0, 1 and 2
on 3 columns, and 4, 6 and 10 on 16 columns. At every one of these widths the states from which the free column can
keep column 1 off the skeleton at every fixed step, forever, are exactly the states without a rank. Under $001$ some
states have no rank on 4 to 10 columns, and every state has one from 11 columns on; from each state without a rank
the free column can break the skeleton at infinitely many steps, but from none can it keep column 1 black at every
first white step.

No periodic half breaks either skeleton late: under $011$ none of the 6,138 runs breaks it after step 30, the last
break being by the half of period 10 with pattern $0011110111$ from start phase 1, and under $001$ none after step 22.

## What it means

- An onset of `skeleton_011` that holds for every right half, if there is one, comes after step 29 from start phase 0
  and after step 30 from the start phases 1 and 2, and no certificate of the kind that proves PhaseZero001 exists on
  16 columns or fewer: from every state without a rank in such a strip, the free column can keep column 1 off the
  skeleton at every step that the skeleton fixes, forever. Within this range the method of PhaseZero001 does not carry
  over to $011$, and `skeleton_011` stands as the kit proves it, for the single cell from an unknown time through
  masked Jen.
- From start phase 0 the least breaking row is white at the steps 1 and 2, black only on cell 4 at the steps 4 to
  10, and from step 11 on black on cell 4 and on a run of cells from cell 7, of one cell at the steps 11 to 16, three
  at 17 and 19, four at 20 and 22, and five at 23, 25, 26, 28 and 29. This is consistent with an onset that grows
  with the half rather than a uniform one; it is read off the least rows and not tested.
- The onset does not bear on the left half. For $011$ the skeleton fixes column 1 only at the black steps, where column
  $-1$ is already forced, so the kit's left-only statement stays `C3w w011`, as the kit notes; an explicit onset would
  not change it, as it does not change `C3s001` for $001$. The route for $011$ remains the left half ([the word
  011](period-three-011.md), [the constrained left halves](constrained-left-halves.md)), and column 1 at its white step
  is constrained as [the reading constraints](../../findings/columns/reading-constraints.md) say.
- Not tested: the steps past 30, except for the spatially periodic halves of period at most 10, and strips wider
  than 16 columns.

## Reproduce

```bash
python -m computations.skeleton_onset cones 011 30         # about 4 min
python -m computations.skeleton_onset cones 011 26         # the same to step 26, about 15 s
python -m computations.skeleton_onset cones 001 26         # the control, about 7 s
python -m computations.skeleton_onset strip 011 3 16       # about 2 s
python -m computations.skeleton_onset strip 001 4 20       # the control, about 5 s
python -m computations.skeleton_onset periodic 011 10 900  # about 3 s
python -m computations.skeleton_onset periodic 001 10 900  # the control, about 3 s
```

`tests/test_skeleton_onset.py` checks the cones of both words to step 13 against every row run cell by cell, the strips
on 7 columns against naive greatest fixed points and backward layers, what the free column can do forever on 6 columns
against a search of the graph of states from each state, and the periodic halves of period at most 6 against longer
rows run cell by cell.
