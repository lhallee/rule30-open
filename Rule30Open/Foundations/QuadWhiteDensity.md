---
title: In every Rule 30 orbit four adjacent columns have at least (11n - 15)/7 white cells in their first n rows, lower white density at least 11/28
category: foundations
problems: [2]
status: proved
lean: Rule30Open.Foundations.QuadWhiteDensity
headline: [QuadWhiteDensity.quad_white, QuadWhiteDensity.quad_step]
kit: new
kit_modules: [Rule30Jen]
evidence: [computations/pair_density.py, computations/strip_cycle_mean.py, tests/test_pair_density.py]
---

# In every Rule 30 orbit four adjacent columns have at least (11n - 15)/7 white cells in their first n rows, lower white density at least 11/28

In every orbit of Rule 30, from any initial row, the columns $a, \dots, a + 3$ have $W$ white cells at the times
$0, \dots, n - 1$ with $11n \le 7W + 15$. So their lower white density is at least $11/28$. The proof is the telescoping
in time of [PairWhiteDensity](PairWhiteDensity.md), with a potential on the seven cells $a + 1, \dots, a + 7$. With
the orbit of $(11001)^\infty$, which is exactly $2/5$ white on every strip ([StripWhiteSharp](StripWhiteSharp.md)),
the least lower white density of four adjacent columns over all orbits lies in $[11/28, 2/5]$.

## Statement

Let $x_0, x_1, \dots$ be an orbit of Rule 30 and $W$ the white cells of the columns $a, \dots, a + 3$ at the times
$0, \dots, n - 1$.

- `quad_step`: a table $\psi$ on seven cells, with values in $[0, 15]$, satisfies
  $$\psi(c'_1, \dots, c'_7) + 11 \le \psi(c_1, \dots, c_7) + 7\,([c_0 = 0] + [c_1 = 0] + [c_2 = 0] + [c_3 = 0])$$
  for all cells $c_0, \dots, c_8$, where $c'_i = c_{i-1} \oplus (c_i \lor c_{i+1})$ (512 cases).
- `quad_white`: $11n \le 7W + 15$, for every orbit, every column $a$ and every $n$.

## Argument

At the time $t$ let $c_0, \dots, c_8$ be the cells $a, \dots, a + 8$. The cells $a + 1, \dots, a + 7$ at the time
$t + 1$ are $c'_1, \dots, c'_7$, so `quad_step` gives
$\psi(\text{row } t + 1) + 11 \le \psi(\text{row } t) + 7 w_t$, with $w_t$ the white cells of the four columns at the
time $t$ and $\psi(\text{row } t)$ the value of $\psi$ on the cells $a + 1, \dots, a + 7$ of row $t$. Summing over
$t < n$ gives $11n + \psi(\text{row } n) \le \psi(\text{row } 0) + 7W$, and $0 \le \psi \le 15$ gives the bound.

The table comes from the strip graph $G(4, 4)$ of [PairWhiteDensity](PairWhiteDensity.md): its states are the cells
$a, \dots, a + 7$, its edges are the steps for each value of the cells $a - 1$ and $a + 8$, and the least mean of the
white cells of the four columns over its cycles is $11/7$ per step, $11/28$ per cell. The Bellman-Ford potential for
the weight $28 \cdot \text{whites} - 44$ (`strip_cycle_mean.potential(4, 4, 11, 28)`) is a multiple of 4 and does not
depend on the cell $a$; divided by 4 it is $\psi$ (`pair_density.quad_table`). The bound cannot be improved by this
graph: it has cycles of mean exactly $11/28$ per cell. The finding
[two-column white density](../../findings/foundations/two-column-white-density.md) gives the least cycle means of the
wider graphs $G(4, k)$, which stay at $11/28$ for $4 \le k \le 30$.

## In Lean

`tab4` is the table, `psi7` reads it on seven cells, and `psi7_le` bounds it by 15. `quad_step` is checked by
`decide` over the 512 values of the nine cells. `quadW` counts the white cells of the four columns, `pot4` is the
potential of a row, and `quad_aux` sums `quad_step` over the times by induction, rewriting the next cells with
`PairWhiteDensity.nxt`. `quad_white` is the headline. The module is printed by
`python -m computations.pair_density --lean QuadWhiteDensity`; the test checks that the table and the statement it
prints are those of the file. The module checks in about 10 s with `lake env lean` and peak memory about 390 MB, on a
4-core machine shared with other jobs; the headline theorems use only `propext` and `Quot.sound`.

## Relation to the kit

The pinned kit has no strip density bound. The kit's main branch, after the pinned commit, proves the same inequality
as `Rule30BulkStationaryDensity.four_bound`: $7B \le 17N + 15$ for the black cells $B$ of four adjacent columns over
$N$ steps from any starting time, which is $11N \le 7W + 15$ with $W = 4N - B$. It is proved there with its own
potential table and `physical_bound`, alongside `two_bound`, `three_bound`, `five_bound` and
`stationary_bulk_bound`. This module proves it with the strip potential of PairWhiteDensity, so against the pinned
kit it is new and against the main branch it is an independent proof of `four_bound`; its kit value becomes
`independent` when the kit is pinned to the main branch.

## Reproduce

    python -m computations.pair_density --lean QuadWhiteDensity > Rule30Open/Foundations/QuadWhiteDensity.lean
    lake build Rule30Open.Foundations.QuadWhiteDensity
    python -m pytest tests/test_pair_density.py
