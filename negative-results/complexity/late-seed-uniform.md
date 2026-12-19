---
title: Late-seed separation is not proved for every a; the step from a to a + 1 leaves the single-cell completions, separation fails with every seed cap up to 60 for some a ≤ 11 when the single cell's left edge is white beyond any depth up to 12, and the bounds proved for every a have slopes 1/2 in R and 1 in t against about 1.3 and 1.75 computed
category: complexity
problems: [3]
status: negative
kind: barrier
evidence: [computations/late_seed_scan.py, computations/late_seed_scan.c, tests/test_late_seed_scan.py]
---

# Late-seed separation is not proved for every a; the step from a to a + 1 leaves the single-cell completions, separation fails with every seed cap up to 60 for some a ≤ 11 when the single cell's left edge is white beyond any depth up to 12, and the bounds proved for every a have slopes 1/2 in R and 1 in t against about 1.3 and 1.75 computed

**Question.** [LateSeedCut](../../Rule30Open/Complexity/LateSeedCut.md) reduces the separation of the $2^a$ settings of
the $a$ leftmost cells of the cone by the white completion and the late seeds $(R, d)$, $R \le R_{\max}$
(`LateSep a Rmax t`), at every $t \ge t_A(a)$, to finitely many kernel checks for each $a$, and proves it for
$a \le 10$; [LateSeedCutWide](../../Rule30Open/Complexity/LateSeedCutWide.md) and
[LateSeedCut14](../../Rule30Open/Complexity/LateSeedCut14.md) add $11 \le a \le 14$. Its uniform version, seeds with
$R \le c\,a$ separating from $t_A(a) \le c'a + c_0'$ on for every $a$, with onsets of the left edge at most linear,
would give every left-to-right ordered decision diagram of the center width $2^{\Omega(t)}$ at level $\Omega(t)$, for
every $t$. Is there an argument for every $a$? The question belongs to the route of [the exponential
width](exponential-left-width.md), where every route to a bound for every $t$ meets the single cell's eventual left
edge. These diagrams read the initial row, unlike the models of [restricted models](restricted-models.md), which read
the digits of the time and whose lower bounds past reading them imply Problem 1.

## What was done

1. **Counting, for every $a$.** [LateSeedCount](../../Rule30Open/Complexity/LateSeedCount.md) proves in Lean that the
   probes number at most $2R_{\max} + 3$, and at most $2(t - \lceil a/2 \rceil) + 2$ inside the cone, so separation
   needs $a \le 2R_{\max} + 3$ and $a \le t + 1$. On paper, the first two seeds coincide for even $a$ and change only
   $2^{a/2}$ centers, which gives $a \le 2R_{\max}$ for even $a \ge 4$ ([the action of a late
   seed](../../findings/complexity/late-seed-probes.md)).
2. **Induction on $a$.** LateSeedCount proves `lateCen_succ`: $c_t(a + 1, r, 2^a b + P) = c_t(a, 2r + b, P)$, where
   $c_t(a, r, P)$ is the center with the bits of $P$ on the $a$ left cells and the bits of $r$ on the completion; the
   cell $b$ next to the cut joins the completion.
3. **Single probes.** On paper, a seed $(R, d)$ permutes the $2(R + d + 1)$ cells next to the cut and nothing else, by a
   map that does not depend on $a$ ([the action of a late seed](../../findings/complexity/late-seed-probes.md)).
4. **Computations** (`computations/late_seed_scan.py`, exact over all $2^a$ settings): the thresholds $t_A(a)$ and $R_a$
   for $a \le 22$ and the eventual level $R^*(a)$ for $a \le 26$ ([the thresholds of late
   seeds](../../findings/complexity/late-seed-thresholds.md)); the number of settings each probe changes; the classes
   left one level below the least; and the eight eventual phases $t = 400, \dots, 407$ with the single cell's left edge,
   which the probes read at depths up to $2R + 2$, changed in three ways, with seed caps up to 60.

## Outcome

**The bounds for every $a$ are far below the data.** Counting gives slopes $1/2$ in $R$ and $1$ in $t$; the thresholds
computed have $R_a/a$ between 1.29 and 1.55 and $t_A(a)/a$ between 1.70 and 1.85 for $10 \le a \le 22$, and $R^*(a)/a$
between 1.28 and 1.35 for $19 \le a \le 26$. No upper bound for every $a$ came out of the arguments below.

**Induction on $a$ stops at its first step.** By `lateCen_succ`, pairs of $(a+1)$-cell settings whose cell next to the
cut is white meet the $a$-cell settings under the completions $2r$: white, late seeds of $a$ cells (for even $a$,
$(R, 0)$ and $(R, 1)$ become $(R, 1)$ and $(R + 1, 0)$; for odd $a$, $(R, 1)$ and $(R + 1, 0)$ become $(R, 0)$ and
$(R, 1)$), and for odd $a$ the black cell at $t$, the last cell of the cone. Pairs whose cell next to the cut is black
meet the completions $2r + 1$: for the white completion a black cell at the cut, and for a late seed a black cell at the
cut together with the seed, which is not a single-cell completion. Mixed pairs compare $2r$ with $2r + 1$. So the
hypothesis must carry, for the cells added, every prefix followed by a late seed: after $k$ steps it is the
$(a + k)$-cell statement for the pairs that agree on the $k$ added cells, and the other pairs still compare different
completions, so the induction gains nothing. This is route 3 of [the exponential width](exponential-left-width.md),
where the highest differing cell splits separation exactly, specialized to late seeds.

**Arguments that ignore the deep left edge fail** (computed). With the true diagonals of the single cell's left edge
below a depth $D_0$ and white cells beyond, the eight eventual phases give, with every seed cap up to 60:

| Left edge | Phases that no cap up to 60 separates |
|---|---|
| white beyond $D_0 = 2$ | all eight for $6 \le a \le 11$; $a = 12, \dots, 16$ need 29, 35, 36, 49, 47 against 15, 16, 19, 21, 21 |
| white beyond $D_0 = 4$ | four for $a = 5, 6, 7, 8, 11$, all eight for $a = 9, 10$ |
| white beyond $D_0 = 8$ | four for $a = 5, 6, 10, 11$, all eight for $a = 7, 8, 9$ |
| white beyond $D_0 = 12$ | two for $a = 8$; $a = 11$ needs 24 against 14 |
| white beyond $D_0 = 16$ or 30 | none for $a \le 16$; $R^*$ within 3 and 2 of the true edge |
| true below 29, period 1, 2 or 8 in depth beyond | none for $a \le 16$; $R^*$ within 1 of the true edge |
| fresh random cells for every probe, edge cell black (3 seeds of the generator) | none for $4 \le a \le 18$; $R^*$ from 2 below to 5 above the true edge |

So an argument for every $a$ cannot use the left edge only through properties that its truncations at depths up to 12
also have, such as the true values of the diagonals below some depth $D_0 \le 12$ and nothing about the deeper ones:
applied to a truncated edge it would prove separation at every large $t$ for every $a \le 11$, with a cap up to 60 if
its bound is at most 60 there, which fails. The single cell's left edge has eventually white diagonals only at depths 2,
7, 28 and 399 below depth 400 ([SettledSlope](../../Rule30Open/Diagonals/SettledSlope.md)), and replacing it by fresh
random cells for every probe changes $R^*$ little, so the edge behaves like random letters in the range computed, and
unlike edges that turn white.

**Separation is worst case, the probes act like coins** (computed; the reading is an interpretation). Over the $2^a$
settings the left cells are uniform at every time, because white runs are bijections, and a probe changes the center
only where its change arrives: the first seed changes a fraction $2^{-\lfloor a/2 \rfloor}$ of the centers, the fraction
reaches a quarter after a ramp of about $a/4$ levels and then rises to about one half, and from the ramp on each probe
lowers $\log_2$ of the number of colliding pairs by MEANDROP on average. Separation needs every one of the
$2^{a-1}(2^a - 1)$ pairs split, and the last ones are few and specific: at $a = 10$, $t = 401$, where the least level is
13, the seeds up to $R = 12$ leave four classes of two settings, all with $x_{-t+3}, \dots, x_{-t+9} = 0101011$, two
differing only at $x_{-t+1}$ and two at $x_{-t}$ and $x_{-t+1}$.

## What it means

Do not retry an induction on $a$ inside the single-cell completions, or an argument that uses the left edge only through
its diagonals below depth 12. A proof for every $a$ needs a statement about all pairs of settings at once: that the
frozen-boundary automaton, driven by the letters of the single cell's left edge at depths up to about $2.6a$, splits
every pair within about $1.3a$ levels. The random-letter control suggests a route in two parts, both open: separation
for random letters with high probability, from a bound on the probability that one probe leaves a given pair together,
and a transfer to the single cell's edge, which needs a pseudorandomness property of its diagonals that the white
truncations lack. This is the uniform late-seed statement that [the exponential width](exponential-left-width.md) names,
with the depth and the number of levels measured.

## Reproduce

```bash
python -m computations.late_seed_scan edge 4 16 white 2 4 8 12 16 30   # the edge white beyond D0 (seconds)
python -m computations.late_seed_scan edge 4 16 periodic 29 1 2 8      # depth-periodic beyond 29 (seconds)
python -m computations.late_seed_scan edge 4 18 random 1 2 3           # fresh random cells for every probe (under a minute)
python -m computations.late_seed_scan last 10 401 12                   # the classes left at a = 10, t = 401 (seconds)
python -m computations.late_seed_scan info 8 22                        # flips and pair drops per probe (minutes)
```

Each `edge` command prints the eight least levels and $R^*$ for every $a$, first with the true edge and then with each
replacement; a phase that no cap up to 60 separates prints `None`.
