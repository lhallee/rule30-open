---
title: A greedy checker reduces LeftLatch for halves with few black cells to a finite tree per block and phase
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlackLatch
headline: [FewBlackLatch.lf_sound, FewBlackLatch.fewLatch, FewBlackLatch.leftLatchFew_of, FewBlackLatch.leftLatchFew_of_leftLatch]
kit: new
---

# A greedy checker reduces LeftLatch for halves with few black cells to a finite tree per block and phase

[LeftLatch](LeftLatch.md) reduces every eventual period of the center column to one statement about the left half:
for a block $b$ repeated by the center, no finitely supported half $u$, run by `kickOrbit`, keeps the conditions
`Keeps` at every step together with some sequence $a$ for the cell right of the center. The sequence $a$ is free at
the 1s of the block, so the statement quantifies over infinitely many sequences. This module shows that one sequence,
the greedy one, decides it, and reduces the statement for the halves black at no more than $M$ depths, at any depths, to
the tree of [FewBlackLeft](FewBlackLeft.md), one tree per block and phase. [FewBlackLatchBlocks](FewBlackLatchBlocks.md)
checks the trees for the 91 blocks of the periods 3, 5, 6, 7 and 9 at $M = 6$.

## Statement

Let $b$ be a block of length $P$ packed in the number $B$, bit $q$ of $B$ equal to $b(q)$ (`Packs b B P`).

- `lf_sound`: if the greedy checker `lf B P φ n t₀ x f` stops at a step $r < t_0 + n$, from a half packed in $x$ at
  step $t_0$ and a state $f$ of the cell right of the center that every admissible $a$ respects, then no sequence $a$
  that keeps the conditions before $t_0$ keeps them through step $r$.
- `fewLatch`: if the tree of the checker `lf B P φ n 0 · 0` passes for $M$ black cells with horizon $H \le n$, every
  half black at no more than $M$ depths fails the conditions, with every $a$, at some step $t < H$ (`Fails`).
- `leftLatchFew_of`: if the tree passes for every phase $\varphi < P$, then `LeftLatchFew b M`: from every phase, no
  half black at no more than $M$ depths keeps the conditions for ever with any $a$.
- `leftLatchFew_of_leftLatch`: `LeftLatch b` implies `LeftLatchFew b M` for every $M$.

## Argument

1. **The packed kicked half** (`kstepN`, `testBit_kstepN`). One step of `kickOrbit` is the step of `held`, with cell 0
   flipped by the kick; on a half packed in a number it is $(x \gg 1) \oplus (x \lor (x \ll 1)) \oplus k$.
2. **The greedy checker** (`lf`). At a 1 of the block the conditions check cell 0 against the negation of the block's
   next value, and $a(t)$ is free unless the latch forces it; at a 0 of the block, $a(t)$ is shown as the next value of
   the block xor cell 0, and a black $a(t)$ forces $a(t + 1)$ to the negation of the block at $t + 1$. The checker takes
   $a(t)$ white wherever it is free. A white $a(t)$ adds no condition, so every $a$ that keeps the conditions is black
   wherever the greedy sequence is: the state $f$ of `lf_sound` (0 free, 1 forced white, 2 forced black) records what
   every admissible $a$ must be at the current step, and induction on $n$ proves `lf_sound`.
3. **The light cone** (`kickOrbit_cone`, `fails_cone`). The conditions through step $t$ read the half only at the cells
   $0, \dots, t$, so `Fails` respects the light cone and `FewBlackLeft.tree_sound` applies with `Breaks` taken as
   `Fails` (`fewLatch`).
4. **Every phase** (`keeps_mod`). The conditions depend on the phase only modulo the length of the block, so the trees
   of the phases below $P$ give every phase (`leftLatchFew_of`).
5. **The converse direction** (`leftLatchFew_of_leftLatch`). A half with finitely many black cells is finitely
   supported, so `LeftLatch b` covers it.

## In Lean

The module holds `kstepN`, `bitN`, `lf` (built with `Nat.rec` for the kernel), `lf_sound`, `kickOrbit_cone`, `Fails`,
`fails_cone`, `fewLatch`, `keeps_mod`, `LeftLatchFew`, `leftLatchFew_of_leftLatch` and `leftLatchFew_of`. `lake build`
checks it in 4.2 s, 1.5 s of processor time, with a peak of 334 MiB.

## Relation to the kit

The kit has no form of `LeftLatch`, which is this repository's reduction ([LeftLatch](LeftLatch.md), through
[KickedForm](KickedForm.md)); [LeftLatch](LeftLatch.md) proves it only for the block of period 1 (`leftLatch_one`), and
[the survey of every block](../../findings/columns/left-half-every-block.md) computes it for halves of bounded width.
For the block $011$ the horizons of `lf` at 16 black cells from the phases 0, 1 and 2, 72, 82 and 67, are those of
the kit's `C3w w011` in [FewBlackC3w011](FewBlackC3w011.md)
([the finding](../../findings/columns/few-black-left-halves.md)).
