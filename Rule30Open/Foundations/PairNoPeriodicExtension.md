---
title: No Rule 30 orbit whose columns a, a + 1 read the core pair x = 011111111, y = 110101010 from some time on has its columns a, a + 1, a + 2, ... periodic in time with one common period from some time on
category: foundations
problems: [2]
status: proved
lean: Rule30Open.Foundations.PairNoPeriodicExtension
headline: [PairNoPeriodicExtension.no_eventually_periodic_right_extension, PairNoPeriodicExtension.no_periodic_right_extension, PairNoPeriodicExtension.never_returns, PairNoPeriodicExtension.cycle]
kit: new
kit_modules: [Rule30Jen]
---

# No Rule 30 orbit whose columns a, a + 1 read the core pair x = 011111111, y = 110101010 from some time on has its columns a, a + 1, a + 2, ... periodic in time with one common period from some time on

Two adjacent columns of an orbit reach the white density $5/18$ of [PairWhiteDensity](PairWhiteDensity.md) only by
reading the core pair
$$x = 011111111, \qquad y = 110101010$$
(time 0 first, 1 black, indices modulo 9) at almost all times ([PairStability](PairStability.md)). Whether some orbit
reads it at all times is open ([two-column white density](../../findings/foundations/two-column-white-density.md)).
This module shows that if one does, the columns to its right do not all repeat in time with one common period.

## Statement

Let $f$ be an orbit of Rule 30 (every row the image of the one before), $a$ a column, $k$ a phase, $P > 0$ and $T$
times. If $f_t(a) = x(t + k)$ and $f_t(a + 1) = y(t + k)$ for every $t \ge T$, then the columns $a + j$, $j \ge 0$,
do not all satisfy $f_{t + P}(a + j) = f_t(a + j)$ for every $t \ge T$.

## Argument

Rule 30 solved for its left cell, $u_{j-1}(t) = u_j(t + 1) \oplus (u_j(t) \lor u_{j+1}(t))$, gives the column map
$(u, v) \mapsto (\ell(u, v), u)$ with $\ell(u, v)(t) = u(t + 1) \oplus (u(t) \lor v(t))$, and for the columns
$c_j = f_{T + \cdot}(a + j)$ it gives $(c_j, c_{j+1}) = \mathrm{map}(c_{j+1}, c_{j+2})$. If every column had the period
$P$ from the time $T$ on, the pairs $(c_J, c_{J+1})$ would take at most $4^P$ values, so two of them, at $J < J'$, would
coincide, and applying the map $J$ times to both would give $(c_0, c_1) = \mathrm{map}^{J' - J}(c_0, c_1)$: the core
pair, in some phase, would return to itself under the column map. On pairs of columns of period 9 the column map
sends the core pair along a path with a preperiod of 12 steps into a cycle of 135, and the core pair is not on that
cycle, so no power of the map returns it to itself.

## In Lean

- `colMap`, `leftCol`: the column map; `wMap` and `core`: the same on pairs of columns of period 9, stored by their
  nine cells, and the core pair.
- `cycle`: `wMap` applied 147 times equals `wMap` applied 12 times on `core`; `noRet_146`: none of the first 146
  images is `core` (both by `decide +kernel`); `never_returns`: no power $d \ge 1$ of `wMap` returns `core`.
- `pigeon`: two of $M + 1$ values below $M$ coincide; `enc`, `enc_inj`: a column of period $P$ is coded by its first
  $P$ cells.
- `no_periodic_right_extension`: the statement for $T = 0$; `no_eventually_periodic_right_extension`: for every $T$.

`IsOrbit` is the one of [PairWhiteDensity](PairWhiteDensity.md), with the kit's `Rule30Jen.step`.

## Relation to the kit

The kit has nothing on the columns of the two-column bound; it supplies Rule 30 on rows (`Rule30Jen.step`,
`Rule30Jen.rule`).

## Reproduce

```bash
lake build Rule30Open.Foundations.PairNoPeriodicExtension    # about 2 s
```
