---
title: "Conjecture: the least white density over all Rule 30 orbits is 5/18 for two adjacent columns and 11/28 for four, the values the strip graphs give at every computed width"
category: foundations
problems: [2]
status: conjecture
formalization: wanted
evidence: [computations/pair_density.py, computations/periodic_strips.py]
---

# Conjecture: the least white density over all Rule 30 orbits is 5/18 for two adjacent columns and 11/28 for four, the values the strip graphs give at every computed width

Write $D_J$ for the least lower white density of $J$ adjacent columns over all orbits of Rule 30, from any initial row.
In Lean, $5/18 \le D_2 \le 3/10$ and $11/28 \le D_4 \le 2/5$
([PairWhiteDensity](../../Rule30Open/Foundations/PairWhiteDensity.md),
[PairThreeTenths](../../Rule30Open/Foundations/PairThreeTenths.md),
[QuadWhiteDensity](../../Rule30Open/Foundations/QuadWhiteDensity.md), and the orbit of $(11001)^\infty$ in
[StripWhiteSharp](../../Rule30Open/Foundations/StripWhiteSharp.md)). The other widths are known exactly: $D_1 = 0$ and
$D_3 = 1/3$ by PairWhiteDensity (the fixed point $(10)^\infty$ has a column black at every time, and three adjacent
columns of every orbit are at least $1/3$ white, exactly $1/3$ at that fixed point), and $D_J = 2/5$ for $J \ge 5$ by
[StripWhiteDensity](../../Rule30Open/Foundations/StripWhiteDensity.md) and StripWhiteSharp.

**Conjecture.** $D_2 = 5/18$ and $D_4 = 11/28$: the lower bounds of the strip potentials are sharp.

By [the dichotomy](two-column-white-density.md), $D_2 = 5/18$ holds exactly when some orbit reads the core pair
$x = 011111111$, $y = 110101010$ in two adjacent columns at all times, and then the columns to the right of the pair
do not all repeat in time with one common period. The conjecture is weakly supported.

## Evidence

For the conjecture (computed, in [the finding on two columns](two-column-white-density.md)):

- The least cycle mean of the strip graph of two columns with $k$ columns to their right stays at $5/18$ for every
  $4 \le k \le 157$, and the graph of its cycles of mean $5/18$ is nonempty at every level up to 49 and grows by a
  factor of about 1.5 per level (17,678,384 states at the level 49). An orbit reading the core pair forever needs a
  nonempty graph at every level.
- For four columns the least cycle mean stays at $11/28$ for every $4 \le k \le 30$ (2,592,958 states at the level 30).

Against it:

- Every background in the families computed has two adjacent columns at least $3/10$ white and four at least $2/5$
  white: the values of PairThreeTenths and of $(11001)^\infty$.
- An orbit with two columns at $5/18$ needs columns to their right that do not all repeat in time with one common
  period ([PairNoPeriodicExtension](../../Rule30Open/Foundations/PairNoPeriodicExtension.md), in Lean), and the
  periodic extensions of the core pair end: the longest have between 35 and 159 columns for the periods 9 to 117.
- The projections of the critical graphs onto their first columns keep shrinking (two columns: on 26 columns, 698
  states at the level 25 and 479 at 46 to 49; four columns: on 15 columns, 448 at the level 12 and 375 at 29 and 30).
  If a critical graph is empty at some larger level, a finite potential proves $D_2 > 5/18$ or $D_4 > 11/28$.

## What it means

Every bound here holds for every orbit, so it bounds the two or four columns around the center column of the single
cell's orbit from below, and $D_2$ and $D_4$ are the most that an argument valid for every orbit can give there: at
least $5/18$ and $11/28$, at most $3/10$ and $2/5$, and exactly $5/18$ and $11/28$ if the conjecture holds. A level $k$
at which the critical graph of the strip graph is empty would give a potential of the kind in PairWhiteDensity,
checkable in Lean, and refute the conjecture for that width; the lift finds the critical graph level by level, at a cost
that grows with it, by a factor of about 1.5 per level for two columns. A proof of $D_2 = 5/18$ needs an orbit that
reads the core pair forever with columns to its right that do not all repeat in time with one common period; in
particular no background has two adjacent columns of white density $5/18$ (item 3 of
[the finding on two columns](two-column-white-density.md)). For four columns no such reduction is known, since
QuadWhiteDensity has no analog of the stability bound of [PairStability](../../Rule30Open/Foundations/PairStability.md).

## Reproduce

```bash
python -m computations.pair_density levels 2 4 49 10 18       # two columns to the level 49, 2 minutes and 3.5 GB
python -m computations.pair_density levels 4 4 30 11 7        # four columns to the level 30, 20 s and 0.5 GB
python -m computations.pair_density right 9 18 27             # the periodic extensions of periods 9, 18, 27, 2 s
python -m computations.pair_density right 36 --path           # the extension of 87 columns, 1 minute and 1.7 GB
python -m computations.pair_extensions 9 18 27 36 45 54 63 72 # the extensions of periods 9 to 72, 15 s
python -m computations.periodic_strips columns 1 15           # the backgrounds of period at most 15, 40 s
```

Times are wall times on a 4-core machine shared with other jobs, one thread each. The other families of backgrounds
and their commands are in [the finding on two columns](two-column-white-density.md#reproduce).
