---
title: The kit's NoMass 40 116 holds, so the gap form of Q01 holds for every start with at most forty black cells, at any depths
category: period-two
problems: [1]
status: proved
lean: Rule30Open.PeriodTwo.GapMass
headline: [GapMass.noMass_forty, GapMass.noMass_forty_sharp, GapMass.survivesTo_iff_le, GapMass.tree_sound]
kit: new
kit_modules: [Rule30ZeroBoundary, Rule30ZeroBoundarySmall, Rule30ZeroBoundaryWidth52]
evidence: [computations/gap_mass.py]
---

# The kit's NoMass 40 116 holds, so the gap form of Q01 holds for every start with at most forty black cells, at any depths

The kit's main branch reduces its open `Q01Gap`, the gap form of `Q01`, to a recursion on the number of black cells:
`MassDiverges`, that for every $M$ some horizon $H$ has `NoMass M H` (no start with at most $M$ black cells survives
to $H$), is equivalent to `Q01Gap`, and the kit proves the first case, `NoMass 0 2`. Here `NoMass 40 116` is proved in
Lean, and 116 is the least horizon for forty black cells. The least horizon grows by about three per black cell, and
the starts that the recursion has to examine grow about 1.2-fold per black cell, so the recursion reaches far more
black cells than its analogue for `Q01` ([FewBlack](FewBlack.md)), but it still grows exponentially and does not close
by enumeration.

## Statement

The kit packs a start of the zero-boundary left half into a natural number $y$ whose bit $k - 1$ is depth $k$, and one
step is $F(y) = (y \gg 1) \oplus (y \lor (y \ll 1))$. The trace of $y$ is the sequence of bits 0 of
$y, F(y), F^2(y), \dots$, and `SurvivesTo y H` says that the kit's acceptor `accept` takes its first $H$ symbols: the
symbol at index 0 is 0, every symbol at an odd index is 1, and the symbols at the even indices from 2 on spell a
prefix of a word made of the blocks 110 and 11110 (the gate `gateNext`, whose age runs through 0 to 4).
`popcount y` is the number of black cells.

- `GapMass.noMass_forty : NoMass 40 116`: no $y$ with at most 40 black cells, at any depths, survives to 116.
- `GapMass.noMass_forty_sharp : ¬ NoMass 40 115`: the start black at the bits 1, 2, 4, 6, 8, 15 to 20, 23, 26, 27, 28,
  36, 37, 39, 42, 43, 44, 46, 51, 57, 60, 62 to 67, 76, 80, 83, 84, 87, 92, 93, 100 and 107, forty bits, survives to
  115.
- `GapMass.survivesTo_iff_le`: for $m \le n + 1$, `SurvivesTo y m` holds exactly when $m \le$ `gapLen n y`, the number
  of symbols among the first $n + 1$ that the acceptor takes before it first rejects one.
- `GapMass.tree_sound`: the soundness of the tree below, for every horizon and every number of black cells.

## Argument

1. **One pass.** The acceptor reads its symbols one at a time and never revisits one, so the prefixes it takes are
   exactly those no longer than the count $g(y)$ = `gapLen` of symbols it takes before its first rejection.
2. **The light cone.** Bit $j$ of $F(y)$ reads bits $j - 1$, $j$ and $j + 1$ of $y$, so the symbol at index $t$
   reads only bits $0, \dots, t$ of $y$, and two starts that agree below bit $t + 1$ have the same first $t + 1$
   symbols.
3. **A deep cell is read late.** Let $y$ have its highest black cell at bit $b$, and let $y' = y - 2^b$. If
   $g(y') < b$, then $y$ and $y'$ agree on bits $0, \dots, g(y')$, so the acceptor rejects the symbol of index
   $g(y')$ of both. So a start with $M$ black cells can survive longer than all starts with $M - 1$ black cells only
   if its top cell lies at a bit $b \le g(y')$ of its truncation.
4. **The tree.** A node is a start $y$ whose black cells lie below bit $n$, with room for $r$ more. Its children are
   $y + 2^b$ for $n \le b \le g(y)$, with room for $r - 1$. Every start with at most $M$ black cells either is a node
   of the tree from $y = 0$, $n = 0$, $r = M$, or agrees with a node $y$ on bits $0, \dots, g(y)$ and is rejected with
   it, by step 3 applied to its lowest black cell beyond the node. So if no node survives to $H$, `NoMass M H` holds.
5. **The count.** For $M = 40$ and $H = 116$ the tree has 14,436 nodes, and none survives to 116. The least horizon
   for $M$ is the largest $g(y) + 1$ over all starts with at most $M$ black cells:

   | $M$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
   | least $H$ | 2 | 3 | 5 | 9 | 15 | 18 | 19 | 21 | 22 | 24 | 29 | 30 | 32 | 34 | 39 | 40 | 41 |
   | nodes | 1 | 2 | 1 | 2 | 4 | 8 | 11 | 5 | 6 | 8 | 6 | 13 | 10 | 12 | 20 | 29 | 34 |

   | $M$ | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
   | least $H$ | 42 | 46 | 49 | 50 | 54 | 56 | 63 | 66 | 72 | 73 | 75 | 78 | 82 | 83 | 86 | 88 |
   | nodes | 27 | 33 | 47 | 51 | 55 | 88 | 97 | 146 | 161 | 189 | 216 | 267 | 290 | 381 | 431 | 582 |

   | $M$ | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
   | least $H$ | 91 | 94 | 97 | 100 | 102 | 111 | 112 | 116 | 119 | 120 | 123 | 124 | 128 | 131 | 135 | 138 |
   | nodes | 655 | 792 | 969 | 1,175 | 1,417 | 1,656 | 2,121 | 2,418 | 2,922 | 3,605 | 4,187 | 5,159 | 6,284 | 7,396 | 9,110 | 10,923 |

   Here "nodes" counts the nodes of the tree with exactly $M$ black cells. The values for $M \le 40$ are proved here;
   those for $M \ge 41$ are computed.

## In Lean

- `Rule30Open.ZeroCoastKit` copies the kit's `F` (from `Rule30ZeroBoundary.IntegerForm`), `trace`, `gateNext`,
  `acceptRest`, `accept`, `SurvivesTo`, `popcountAux`, `popcount`, `NoMass` and `MassDiverges` verbatim from the
  kit's main branch at commit 319ab7f, since the pinned kit has none of them.
- `gapRest` and `gapLen` run the acceptor along the trace once, and `gapRest_spec` and `survivesTo_iff_le` prove step 1
  by induction along the trace.
- `testBit_F_of_agree` and `trace_eq_of_agree` prove step 2, and `dies_of_agree` step 3.
- `exists_list_popcount` puts the set bits of a number in a list as long as its `popcount`.
- `tree` is the tree of step 4 as a Boolean function, `tree_sound` proves step 4 by induction on the room $r$, and
  `noMass_of_tree` turns a passing tree into `NoMass`.
- **The cut.** `treeCut` stops at the 64 roots of `cutRoots`, each with at most 1,500 nodes below it; `cut_0` to
  `cut_63` check those subtrees, `cut_top` the 48 nodes above them, and `tree_of_treeCut` joins them into
  `tree_forty`. The checks run one after another and take about three and a half minutes, and the Lean process peaks
  below 3 GB of resident memory.
- `sharp_popcount` and `sharp_survives` check the start of `sharpStart`.

## Relation to the kit

The pinned kit proves `Q01` for every start of width at most 16 (`Rule30ZeroBoundarySmall.q01_width_le_16`) and 52
(`Rule30ZeroBoundaryWidth52`). It has neither the gap acceptor nor the mass recursion. On the kit's main branch at
commit 319ab7f,
[`Rule30ZeroCoastBridge`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/319ab7fbc6dde2f040eff6326cf502667d0fad3f/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean)
defines `SurvivesTo`, `NoMass` and `MassDiverges`, proves `noMass_zero_two`, `massDiverges_iff_Q01Gap` (with
`Rule30GateTrap.Q01Gap`), `massDiverges_of_Q01` and `CQ01Empty_of_massDiverges`, and leaves `MassDiverges` open.
`noMass_forty` is its case $M = 40$, in the kit's own definitions.

## What it means

Step 3 gives the recursion its shape: `NoMass M K` implies that every start with $M + 1$ black cells whose top cell
lies at bit $K$ or beyond is rejected before $K$, so `NoMass (M + 1) B` for some $B$ comes down to the finitely many
starts of width at most $K$; this is what the kit's `UniformNoMassStep` asks, and `BoxZeroCoastTerminates` is its box
form. Each box holds starts that have to be shown to die, and the boxes grow: the starts that matter grow about 1.2-fold per black cell, against about
2.4-fold for `Q01` in [FewBlack](FewBlack.md), where the acceptor checks only every other symbol. So this route
certifies only bounded counts too, and `MassDiverges` needs an argument that does not enumerate.

## Reproduce

```bash
python -m computations.gap_mass --max-black 48
python -m computations.gap_mass --lean > Rule30Open/PeriodTwo/GapMass.lean
```

The first prints the table above in a few seconds; the second prints the module in about a second.
