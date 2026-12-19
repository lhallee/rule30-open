---
title: Some Rule 30 orbit has two adjacent columns exactly 3/10 white, so the least white density of two adjacent columns over all orbits is at most 3/10
category: foundations
problems: [2]
status: proved
lean: Rule30Open.Foundations.PairThreeTenths
headline: [PairThreeTenths.q15_step, PairThreeTenths.pair_three_tenths, PairThreeTenths.pair_density_le_three_tenths]
kit: new
kit_modules: [Rule30Jen]
---

# Some Rule 30 orbit has two adjacent columns exactly 3/10 white, so the least white density of two adjacent columns over all orbits is at most 3/10

Rule 30 moves the row $q = (100010110100111)^\infty$ of period 15 three cells to the left at every step. In its orbit
every column has time period 5, and the columns $0, 1$ have exactly 3 white cells in every 5 steps. So the least lower
white density of two adjacent columns over all orbits, which [PairWhiteDensity](PairWhiteDensity.md) bounds below by
$5/18$, is at most $3/10$: it lies in $[5/18, 3/10]$.

## Statement

Write $q_p$ for the cell $p \bmod 15$ of the word $100010110100111$ (cell 0 first, 1 black), and $f_t(p) = q_{p + 3t}$.

- `q15_step`: $\mathrm{step}(q)_p = q_{p+3}$ for every $p \in \mathbb{Z}$, where
  $\mathrm{step}(x)_p = x_{p-1} \oplus (x_p \lor x_{p+1})$ is Rule 30. So $f$ is an orbit (`orbit_isOrbit`).
- `pair_three_tenths`: the columns $0, 1$ of $f$ have exactly $3n$ white cells at the times $0, \dots, 5n - 1$.
- `pair_density_le_three_tenths`: some orbit has two adjacent columns with exactly $3n$ white cells among their $10n$
  cells at the times $0, \dots, 5n - 1$, for every $n$.

## Argument

The row step is checked on the 15 residues of $p$ modulo 15: the cells $p - 1, p, p + 1$ of $q$ are the cells
$p - 1, p, p + 1$ of the word read cyclically, and Rule 30 gives the cell $p + 3$. Then $f_{t+1}(p) = q_{p+3t+3} =
\mathrm{step}(q)_{p+3t} = \mathrm{step}(f_t)(p)$, since $f_t$ is $q$ shifted by $3t$.

Column $j$ of $f$ reads $q_{j+3t}$. As $3 \cdot 5 = 15$, it has time period 5 and reads, at the times $0, \dots, 4$, the
five cells of $q$ congruent to $j$ modulo 3. Column 0 reads $q_0, q_3, q_6, q_9, q_{12} = 1, 0, 1, 1, 1$ and column 1
reads $q_1, q_4, q_7, q_{10}, q_{13} = 0, 1, 1, 0, 1$: three white cells in every block of 5 times, so $3n$ white cells
at the times $0, \dots, 5n - 1$.

This orbit is the background of period 5 and 15 cells that
[space-time backgrounds](../../findings/columns/space-time-backgrounds.md) lists: its columns 0 and 1 lie on the cycle
of length 15 of the column map on pairs of words of period 5 (computed). No background in the families of
[the finding on the sharp constant](../../findings/foundations/two-column-white-density.md) has two adjacent columns
below $3/10$ white, and this background and the background of period 10 and 155 cells attain it.

## In Lean

`word` and `q15` define the row, and `q15_step` checks the step by splitting $p \bmod 15$ into its 15 values and
`decide`. `orbit` is $f$, `orbit_isOrbit` shows it satisfies `PairWhiteDensity.IsOrbit`, and `q15_periodic` gives the
period 15. `block` counts the white cells of the columns $0, 1$ at the times $5n, \dots, 5n + 4$, and
`pair_three_tenths` sums the blocks by induction on $n$, with `PairWhiteDensity.pairW` as the count.
`pair_density_le_three_tenths` packages the orbit. The headline theorems use only `propext` and `Quot.sound`. The module
checks in about 5 s with `lake env lean` and peak memory about 320 MB, on a 4-core machine shared with other jobs.

## Relation to the kit

The pinned kit has no two-column density statement, so against it the module is new. Its main branch, which is not
pinned here, has the same row as the phase `e15_1` of `Rule30ClockEntry` (packed as `29393`, speed 3), where
`travelling` and `background` show that Rule 30 moves it three cells per step, as `q15_step` does; it uses the row as a
background for clocks and does not count the white cells of its columns.

The main branch also has the upper bound $3/10$ itself. `Rule30NineTenthsRing.sharp_ring` gives an orbit of time period
10 and spatial period 155 in which column 0 is black at 9 of the times $0, \dots, 9$, and at 4 of them column 1 is white
(`black u 0 0 10 = 9` and `ends u 0 0 10 = 4`, in the counts of `Rule30SourceDensityRegion`). So its columns 0 and 1
have at most 6 white cells in every 10 steps, and the least lower white density of two adjacent columns is at most
$3/10$ by counting. That orbit is the background of period 10 and 155 cells of space-time backgrounds, whose columns 0
and 1 have exactly 6 white cells in every 10 steps (computed). This module adds a shorter orbit, a row of period 15 with
time period 5 whose step is checked on 15 residues, and the exact count of $3n$ white cells at the times
$0, \dots, 5n - 1$. Against the main branch it is an independent proof of a bound that `sharp_ring` gives too, so its
kit value becomes `independent` when the kit is pinned to the main branch. The main branch's
`Rule30BulkStationaryDensity.two_bound` is the lower bound of [PairWhiteDensity](PairWhiteDensity.md) and leaves the
sharp constant open.

## Reproduce

    lake build Rule30Open.Foundations.PairThreeTenths
