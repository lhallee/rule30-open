---
title: In every Rule 30 orbit two adjacent columns with W white cells in their first n rows step off the cycles that read the pair x = 011111111, y = 110101010 of period 9 at most 36W - 20n + 43 times
category: foundations
problems: [2]
status: proved
lean: Rule30Open.Foundations.PairStability
headline: [PairStability.pair_stability, PairStability.core_run, PairStability.core_edge_layer, PairStability.core_state_pair]
kit: new
kit_modules: [Rule30Jen]
evidence: [computations/pair_density.py, tests/test_pair_density.py]
---

# In every Rule 30 orbit two adjacent columns with W white cells in their first n rows step off the cycles that read the pair x = 011111111, y = 110101010 of period 9 at most 36W - 20n + 43 times

[PairWhiteDensity](PairWhiteDensity.md) proves that two adjacent columns of every orbit are at least $5/18$ white, with
the strip graph $G(2, 4)$, whose states are the contents of the cells $a, \dots, a + 5$ at one time and whose edges are
the steps of Rule 30. Here every step that does not move along one of 15 core edges costs a fixed extra amount, and
along core edges the columns $a, a + 1$ read the pair of period 9
$$x = 011111111, \qquad y = 110101010$$
(time 0 first, 1 black; 5 white cells in 18), the core pair. So two adjacent columns can approach the white density
$5/18$ only by reading $(x, y)$ at almost all times.

## Statement

Let $f_0, f_1, \dots$ be the rows of an orbit of Rule 30, from any initial row, $W$ the white cells of the columns
$a, a + 1$ at the times $0, \dots, n - 1$, and $B$ the number of steps $t < n$ that do not move along a core edge
(`badCount`).

- `pair_stability`: $20n + B \le 36W + 43$.
- `core_run`: if the steps $t, t + 1, \dots, t + m - 1$ ($m \ge 1$) all move along core edges, then the columns
  $a, a + 1$ at the times $t, \dots, t + m$ read $x, y$ from one phase on: there is an $l$ with
  $(f_{t+k}(a), f_{t+k}(a + 1)) = (x(l + k), y(l + k))$ for $0 \le k \le m$, indices modulo 9.
- `core_edge_layer`, `core_state_pair`: the 12 core states carry a phase in $\mathbb{Z}/9$, every core edge goes from
  a phase $l$ to $l + 1$, and a core state of phase $l$ has the cells $x(l), y(l)$ in the columns $a, a + 1$.

So if $W \le 5n/9 + \varepsilon n$, all but at most $36 \varepsilon n + 43$ of the $n$ steps move along core edges,
and every run of consecutive steps on core edges reads $(x, y)$.

## Argument

The core is the critical graph of $G(2, 4)$ at the mean $5/18$ per cell: the edges that lie on a cycle whose two
columns have exactly $10$ white cells per $18$ steps. It has 12 states and 15 edges, and its cycles are the six cycles
of length 9 that all read $(x, y)$ (`python -m computations.pair_density tables`). Each core state gets a phase in
$\mathbb{Z}/9$ such that every core edge raises it by one (`core_edge_layer`), and the columns $a, a + 1$ of a core
state of phase $l$ are $x(l), y(l)$ (`core_state_pair`).

For the stability, give a step of $G(2, 4)$ the weight $K(18 w - 10) - [\text{the step is not on a core edge}]$, with
$w$ the white cells of the columns $a, a + 1$ before the step. A cycle of core edges has total weight 0. Every other
cycle has $\sum (18 w - 10) > 0$, since the core holds every cycle of mean exactly $5/18$ per cell, and the least
integer $K$ for which no cycle has negative total weight is 2 (Bellman-Ford converges for $K = 2$ and finds a negative
cycle for $K = 1$; the test checks both with Floyd-Warshall). The potential $\varphi$ on the 64 states, with values in
$[0, 43]$, satisfies
$$\varphi(\text{next}) + 20 + [\text{not on a core edge}] \le \varphi(\text{now}) + 36\,([c_a = 0] + [c_{a+1} = 0])$$
for every value of the cells $a - 1, \dots, a + 6$ (`stab_step`, 256 cases). Summing over the times gives
$20n + B + \varphi_n \le \varphi_0 + 36W$, so $20n + B \le 36W + 43$.

For `core_run`: along core edges the state stays in the core and its phase rises by one per step, so the columns
$a, a + 1$ follow $x, y$ from the phase of the state at the time $t$.

The finding [two-column white density](../../findings/foundations/two-column-white-density.md) derives from these two
theorems and compactness that either some orbit reads $(x, y)$ in two adjacent columns at all times, and then the least
white density of two adjacent columns over all orbits is exactly $5/18$, or that least density is above $5/18$ by a
definite amount.

## In Lean

`idx6` indexes a state, `coreEdges` lists the 15 core edges as pairs of indices, and `bad` is the penalty. `tabS` is
the potential and `phi6_le` its bound 43. `stab_step` is checked by `decide` over the 256 values of the eight cells.
`stateAt`, `badCount` and `phiW` follow the state along an orbit, `stab_aux` sums the steps by induction with
`PairWhiteDensity.nxt`, and `pair_stability` is the headline. `xs` and `ys` are the words $x, y$, `layerTab` and
`layerOf` the phases, `coreStates` the 12 core states; `core_edge_layer`, `core_edge_states` and `core_state_pair` are
checked by `decide`, `core_run_layer` follows the phase along a run of core edges, and `core_run` reads the columns.
The module is printed by `python -m computations.pair_density --lean PairStability`; the test checks that the core
edges, the potential, the phases, the core states and the statement it prints are those of the file. The module checks
in about 9 s with `lake env lean` and peak memory about 390 MB, on a 4-core machine shared with other jobs. The
headline theorems use only `propext` and `Quot.sound`.

## Relation to the kit

The pinned kit has no strip density bound. The kit's main branch, after the pinned commit, proves the lower bound of
PairWhiteDensity as `Rule30BulkStationaryDensity.two_bound`, and has statements of the same kind as `pair_stability` and
`core_run` for another count: the black cells of one column against the times at which it is black and its right
neighbor white, the region that `Rule30SourceDensityRegion` bounds. In `Rule30DensityEscape`, six-cell potentials at the
corners of black density $3/4$ and $9/10$ of that region have a nonnegative loss at every step of every orbit, and runs
of steps without loss force a pair of columns to repeat after 4 or 10 steps (`tight_columns`). `Rule30NineTenthsRing`
carries the argument to its end at the $9/10$ corner: a bounded deficit there forces the two columns to repeat with
period 10 from some time on (`aligned_of_bounded`), and then every column at and left of the first of them agrees with
the background of period 10 and 155 cells (`rigid_left_of_bounded`). The main branch has no stability statement for the
white cells of two columns at $5/18$. The analogous consequence here is in the finding on two-column white density: if
$36W - 20n$ is bounded above, the columns $a - 11, a - 12, \dots$ agree, from some time on, with the background of
period 9 and 135 cells.

## Reproduce

    python -m computations.pair_density tables
    python -m computations.pair_density --lean PairStability > Rule30Open/Foundations/PairStability.lean
    lake build Rule30Open.Foundations.PairStability
    python -m pytest tests/test_pair_density.py
