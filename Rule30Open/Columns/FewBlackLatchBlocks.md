---
title: LeftLatch holds for every half with at most 6 black cells, at any depths, for every block of period 3, 5, 6, 7 or 9
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlackLatchBlocks
headline: [FewBlackLatch.leftLatchFew_lockFree, FewBlackLatch.lockFree_length]
kit: new
evidence: [computations/few_black_left.py]
---

# LeftLatch holds for every half with at most 6 black cells, at any depths, for every block of period 3, 5, 6, 7 or 9

No window lock reaches the periods 2, 3, 5, 6, 7 and 9 ([window locks](../../negative-results/columns/window-locks.md)),
so for those periods [LeftLatch](LeftLatch.md) is the open statement about the left half that remains. This module
proves its form for few black cells, `LeftLatchFew b 6`, for one block of each rotation class of the primitive blocks
of the periods 3, 5, 6, 7 and 9, 91 blocks in all: from every phase, no half black at no more than 6 depths, at any
depths, keeps the conditions of `LeftLatch b` for ever with any sequence for the cell right of the center.

## Statement

- `lockFree_length`: the list `lockFree` holds 91 blocks: 2 of period 3, 6 of period 5, 9 of period 6, 18 of period 7
  and 56 of period 9, each the least rotation of a primitive block with both colors.
- `leftLatchFew_lockFree`: `LeftLatchFew b 6` for every block $b$ in `lockFree`.

A rotation of a block is the block read from another phase, and `LeftLatchFew` holds for every phase, so the statement
for a rotation is the same statement about the halves; the module states it for the 91 representatives.

## Argument

For each block and each phase $\varphi$ below its length, one `decide +kernel` checks the tree of the greedy checker
`lf` of [FewBlackLatch](FewBlackLatch.md) for 6 black cells, with fuel and horizon equal to the largest first stop of
the tree (`tree<block>p<φ>`), and `leftLatchFew_of` turns the trees of a block into `LeftLatchFew b 6`
(`few<block>`). The 720 trees have 92,276 nodes and 1,434,213 simulated steps. Their horizons run from 10 to 57; the
largest by period are 39, 42, 57, 47 and 48 for the periods 3, 5, 6, 7 and 9.

At 16 black cells the trees are computed but not checked in Lean: every one of the 91 blocks fails from every phase
by step 126, with the largest horizons 98, 100, 118, 120 and 126 by period, the last for the block $000010001$ ([the
finding](../../findings/columns/few-black-left-halves.md)).

## In Lean

The module is written by `python -m computations.few_black_left lean-latch`, which builds each tree in Python with
`latch_break`, the mirror of `lf`. `lake build` checks it in 188 s, 79 s of processor time, with a peak of 513 MiB, on
a machine running other jobs (load 15 to 19 on 4 cores).

## Relation to the kit

The kit has no form of `LeftLatch`. In this repository [LeftLatch](LeftLatch.md) proves it for the block of period 1
(`leftLatch_one`), and [the survey of every block](../../findings/columns/left-half-every-block.md) computes, without
Lean, that no half of at most 37 to 100 cells, by block, meets the statement; the halves here are bounded by their
black cells instead, at any depths.

## Reproduce

```bash
python -m computations.few_black_left lean-latch > Rule30Open/Columns/FewBlackLatchBlocks.lean
lake build Rule30Open.Columns.FewBlackLatchBlocks
python -m computations.few_black_left latch --black 6
python -m computations.few_black_left latch
```

The module prints in a few seconds; `latch --black 6` prints the horizons, nodes and simulated steps of the trees of
the module in a few seconds, and the survey at 16 black cells takes about a minute.
