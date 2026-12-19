---
title: Q01 holds for every start of the zero-boundary left half with at most twelve black cells, at any depths
category: period-two
problems: [1]
status: proved
lean: Rule30Open.PeriodTwo.FewBlack
headline: [FewBlack.q01_twelve_black, FewBlack.not_inX_twelve_black, FewBlack.twelve_black_sharp, FewBlack.tree_sound]
kit: new
kit_modules: [Rule30ZeroBoundary, Rule30ZeroBoundarySmall, Rule30ZeroBoundaryWidth52, Rule30ZeroBoundaryStripeFamily]
evidence: [computations/few_black.py]
---

# Q01 holds for every start of the zero-boundary left half with at most twelve black cells, at any depths

The kit reduces an eventual period two of the center column to `Q01`: no finitely supported start of the zero-boundary
left half keeps depth 1 black at every even step. The kit proves `Q01` for every start of width at most 52 and for
stripe prefixes with short tails. This module proves it for every start with at most twelve black cells, wherever they
lie: such a start has a white cell at depth 1 at some even step below 83, and one start with twelve black cells shows
that 83 cannot be lowered.

## Statement

The zero-boundary left half is the kit's `zrow L t k`: Rule 30 on the depths $k \ge 1$ (position $-k$) with depth 0
held white, from the start $L$. Write $z_t(k)$ for it.

- `FewBlack.q01_twelve_black`: if $L$ is black only at depths in a list of at most 12 entries, then $z_{2j}(1) = 0$
  for some $j$ with $2j < 83$.
- `FewBlack.not_inX_twelve_black`: such an $L$ is not in the kit's set $X$ (`InX`: $z_{2s}(1) = 1$ for every $s$).
- `FewBlack.twelve_black_sharp`: the start black exactly at the depths 1, 2, 4, 7, 9, 12, 17, 31, 35, 39, 56 and 70
  has $z_{2j}(1) = 1$ for every $2j < 82$.
- `FewBlack.tree_sound`: the soundness of the tree below, for every horizon and every number of black cells.

## Argument

Pack a start into the integer $y$ whose bit $k - 1$ is depth $k$; one step is
$y \mapsto (y \gg 1) \oplus (y \lor (y \ll 1))$, the kit's `pstep`. Let $d(y)$ be the first even step at which depth 1
of $y$ is white.

1. **The light cone.** Depth 1 at step $t$ depends only on the start at depths $1, \dots, t + 1$, that is on bits
   $0, \dots, t$ of $y$.
2. **A deep cell arrives late.** Let $y$ have its highest black cell at bit $b$, and let $y' = y - 2^b$. If
   $b > d(y')$, then $y$ and $y'$ agree on bits $0, \dots, d(y')$, so $y$ dies at the step $d(y')$ too. So a start with
   $M$ black cells can survive longer than all starts with $M - 1$ black cells only if its top cell lies at a bit
   $b \le d(y')$ of its truncation.
3. **The tree.** A node is a start $y$ whose black cells lie below bit $n$, with room for $r$ more. Its children are
   $y + 2^b$ for $n \le b \le d(y)$, with room for $r - 1$. Every start with at most $M$ black cells either is a node of
   the tree from $y = 0$, $n = 0$, $r = M$, or agrees with a node $y$ on bits $0, \dots, d(y)$ and so dies with it, by
   step 2 applied to its lowest black cell beyond the node. So if every node dies before step $H$, every start with at
   most $M$ black cells does.
4. **The count.** For $M = 12$ and $H = 83$ the tree has 23,513 nodes, and each dies before step 83. The largest first
   white even step over all starts with at most $M$ black cells, plus one, is the horizon $H(M)$:

   | $M$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
   | $H(M)$ | 1 | 3 | 7 | 13 | 17 | 19 | 25 | 33 | 49 | 55 | 65 | 73 | 83 | 99 | 103 | 109 | 111 |
   | nodes with $M$ black cells | 1 | 1 | 2 | 7 | 13 | 27 | 61 | 145 | 404 | 958 | 2,267 | 5,797 | 13,830 | 33,096 | 80,716 | 194,833 | 470,674 |

   The values for $M \le 12$ are proved here; those for $M \ge 13$ are computed.

## In Lean

- `firstEven n t r` is the first white even step of the packed run below $t + n$, and `firstEven_spec` its meaning.
  `dies_of_agree` is step 1, from the kit's `zrow_light_cone` and `run_toFun`.
- `tree` is the tree of step 3 as a Boolean function, and `tree_sound` proves step 3 by induction on the room $r$: the
  case without a black cell beyond the node, the case of a lowest black cell beyond $d(y)$ (`exists_least` finds it,
  `dies_of_agree` finishes), and the case of a child, where the list of black depths loses one entry
  (`List.erase`).
- **The cut.** One kernel check of the whole tree runs out of memory on a machine with 15 GB, so `treeCut` stops at the 56 roots of
  `cutRoots`, each with at most 1,500 nodes below it; `cut_0` to `cut_55` check those subtrees, `cut_top` the 22 nodes
  above them, and `tree_of_treeCut` joins them into `tree_twelve`. The checks run one after another and take about 75
  seconds; the largest needs under 1 GB.
- `twelve_black_sharp` runs the start of `sharpStart` to step 81 (`sharp_survives`) and checks its twelve depths.

## Relation to the kit

The kit proves `Q01` for every start of width at most 16 (`Rule30ZeroBoundarySmall.q01_width_le_16`) and 52
(`Rule30ZeroBoundaryWidth52`), and for the stripe prefixes with tails of at most four cells, an infinite family
(`Rule30ZeroBoundaryStripeFamily`, `Rule30ZeroBoundaryStripeFour`). Neither part of the pinned kit bounds the number of
black cells. This module uses the kit's `zrow`, `InX`, `toFun`, `pstep`, `prun`, `run_toFun` and `zrow_light_cone`.

On the kit's main branch at commit 319ab7f,
[`Rule30PeriodThreeArithmeticH`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/319ab7fbc6dde2f040eff6326cf502667d0fad3f/lean/Ruliology/CellularAutomata/Rule30PeriodThreeArithmeticH.lean)
proves the same kind of statement, by the same kind of tree, for the left statement of the word 011 of period three
(`no_finite_survivor_popcount_le_12`), and
[`Rule30ZeroCoastBridge`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/319ab7fbc6dde2f040eff6326cf502667d0fad3f/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean)
states `NoMass M H` for the gap form of `Q01` and proves it for $M = 0$.

## What it means

A start with few black cells dies within a horizon that grows about linearly in the number of black cells, but the
tree grows by a factor near 2.4 per black cell, so this route certifies only bounded counts. It does not reach the left
half of the single cell at the onset of an alternation: by [WideWindow](../Columns/WideWindow.md) an onset lies at step
262,123 or later, and at step 262,123 the left half of the single cell already has 131,229 black cells.

## Reproduce

```bash
python -m computations.few_black --max-black 16
python -m computations.few_black --lean > Rule30Open/PeriodTwo/FewBlack.lean
python -m computations.few_black --left-black 262123
```

The first prints the table above in about 10 seconds, the second prints the module in about a second, and the third
counts the black cells left of the center at step 262,123 in about 6 seconds.
