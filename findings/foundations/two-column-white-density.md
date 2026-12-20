---
title: The least white density of two adjacent Rule 30 columns over all orbits is 5/18 exactly when some orbit reads the core pair (011111111, 110101010) in two adjacent columns at all times, and at least 5/18 + 1/(72 L*) otherwise; such an orbit has no time-periodic right side, and the strip graphs stay at 5/18 to 159 cells
category: foundations
problems: [2]
status: paper
formalization: partial
evidence: [computations/pair_density.py, computations/pair_extensions.py, computations/periodic_strips.py, tests/test_pair_density.py, tests/test_pair_extensions.py, tests/test_periodic_strips.py]
---

# The least white density of two adjacent Rule 30 columns over all orbits is 5/18 exactly when some orbit reads the core pair (011111111, 110101010) in two adjacent columns at all times, and at least 5/18 + 1/(72 L*) otherwise; such an orbit has no time-periodic right side, and the strip graphs stay at 5/18 to 159 cells

Write $f_t(p)$ for the cell $p$ at the time $t$ of an orbit of Rule 30 from any initial row, $W_a(n)$ for the white
cells of the columns $a, a + 1$ at the times $0, \dots, n - 1$, and $D_2$ for the least lower white density of two
adjacent columns over all orbits, the infimum over orbits and columns of $\liminf_n W_a(n) / (2n)$. In Lean,
$5/18 \le D_2 \le 3/10$ ([PairWhiteDensity](../../Rule30Open/Foundations/PairWhiteDensity.md),
[PairThreeTenths](../../Rule30Open/Foundations/PairThreeTenths.md)). The *core pair* is
$$x = 011111111, \qquad y = 110101010$$
(time 0 first, 1 black, indices modulo 9), with 5 white cells in 18. The columns $a, a + 1$ read it along every cycle of
mean $5/18$ per cell of the strip graph $G(2, 4)$, and [PairStability](../../Rule30Open/Foundations/PairStability.md)
proves in Lean that steps off these cycles cost white cells (`pair_stability`: $20n + B \le 36 W_a(n) + 43$, with $B$
the steps that do not move along a core edge) and that runs of steps on core edges read the core pair (`core_run`).

**Proved on paper** (1 and 3 from the Lean theorems of PairStability; 2 also in Lean).

1. *Dichotomy.* Let $L^*$ be the supremum of the lengths $m$ for which some orbit, column $a$, time $t_0$ and phase
   $\varphi$ have $(f_{t_0+i}(a), f_{t_0+i}(a+1)) = (x(\varphi + i), y(\varphi + i))$ for $0 \le i < m$. If
   $L^* = \infty$, some orbit has its columns $0, 1$ equal to the core pair at all times $t \ge 0$, so $D_2 = 5/18$ and
   an orbit attains it. If $L^* < \infty$, every two adjacent columns of every orbit have
   $$\frac{W_a(n)}{2n} \ge \frac{5}{18} + \frac{1}{72 L^*} - \frac{11}{18n},$$
   so $D_2 \ge 5/18 + 1/(72 L^*)$.
2. *No time-periodic right side.* No orbit whose columns $a, a + 1$ read the core pair at all times from some time on
   has its columns $a, a + 1, a + 2, \dots$ periodic in time, with one common period, from some time on. The proof uses
   one computation: the orbit of the core pair under the column map has preperiod 12.
   [PairNoPeriodicExtension](../../Rule30Open/Foundations/PairNoPeriodicExtension.md) proves it in Lean
   (`no_eventually_periodic_right_extension`).
3. *Consequence.* If the columns $a, a + 1, a + 2, \dots$ of an orbit are periodic in time with one common period from
   some time on, the columns $a, a + 1$ have white density above $5/18$. So an orbit whose two adjacent columns have
   lower white density $5/18$ has columns to their right that do not all repeat in time with one common period.

**Computed** (by [computations/pair_density.py](../../computations/pair_density.py) and
[computations/periodic_strips.py](../../computations/periodic_strips.py)).

4. *Strip graphs.* The least mean of the white cells of the columns $a, a + 1$ over the cycles of the strip graph
   $G(2, k)$ (its states are the cells $a, \dots, a + k + 1$) is $1/4$ per cell for $k \le 3$ and exactly $5/18$ for
   every $4 \le k \le 157$. So no potential of the kind in PairWhiteDensity on at most 159 adjacent cells proves more
   than $5/18$.
5. *Critical graphs.* The cycles of mean $5/18$ of $G(2, k)$ form a nonempty graph at every level $k$ from 4 to 49,
   with 12, 11, 10, 15, 18, 27, 32, 23, 22, 14, 21, 31, 34, 53, 83, 122, 175 states for $k = 4, \dots, 20$, 526,082 at
   $k = 40$ and 17,678,384 at $k = 49$. Its states have 9 distinct values on the first 15 columns at every level from
   24 to 49, one for each phase of the core pair. On the first 18 columns they have 19 values from the level 24 on; on
   the first 22 columns, 97 at the levels 28 to 45 and 88 at 46 to 49; on the first 26 columns, 698 at the level 25,
   576 at 29 and 30, 513 at 39 to 42, 510 at 43 to 45 and 479 at 46 to 49. These counts never increase with the level,
   and they still decrease at the level 46.
6. *Shortest cycles.* The shortest cycle of mean $5/18$ per cell of $G(2, k)$ has length 9 for $4 \le k \le 33$, 18 for
   $34 \le k \le 37$, 27 for $k = 38$ and 36 for $39 \le k \le 85$. A *periodic extension* of the core pair, of period
   $P$, is a strip of columns of period $P$ whose first two read the core pair, whose inner columns obey Rule 30 with
   their two neighbors, and whose last column has a right neighbor at every time. The longest periodic extensions of
   the periods $P = 9, 18, 27, \dots, 117$ have 35, 39, 40, 87, 49, 88, 159, 119, 89, 79, 141, 137 and 87 columns.
   [PairLongExtensions](../../Rule30Open/Foundations/PairLongExtensions.md) checks in Lean the ones of the periods 36,
   54, 63 and 72, each with one more column on its right. Two more facts were computed outside the repository, by a
   threaded copy of the same search and a count of the walks of its last level: the periodic extensions of period 126
   reach at least 83 columns (the run was stopped there, with 152,856 states still on closed walks), and every longest
   periodic extension of period 54 has the same first 86 of its 87 columns, up to a time shift by a multiple of 9.
7. *Backgrounds and moving rows.* Write $\Phi$ for Rule 30 on rows and $\sigma^s(r)_i = r_{i+s}$. No background of
   period at most 17 (an orbit whose columns all repeat with one period $P \le 17$), no orbit of spatial period at most
   31, and no orbit of a row $r$ with $\Phi^p(r) = \sigma^s(r)$, for $|s| > p$ and $|s| + p \le 22$, for
   $1 - p \le s \le p$, $s \ne 0$, $p \le 12$, or for $s = -p$, $p \le 8$, has two adjacent columns of lower white
   density below $3/10$ or four below $2/5$. The orbit of PairThreeTenths, the background of period 5 and 15 cells,
   attains $3/10$, and so does the background of period 10 and 155 cells, which the kit's main branch has as the orbit
   `film` of `Rule30NineTenthsRing.sharp_ring`.
8. *Four columns.* The least cycle mean of $G(4, k)$ is $3/8$ per cell for $k \le 3$ and exactly $11/28$ for every
   $4 \le k \le 30$, the bound of [QuadWhiteDensity](../../Rule30Open/Foundations/QuadWhiteDensity.md). The closed
   walks of length at most 35 of the critical graph of $G(4, 4)$ have lengths 7, 14, 21, 28, 35 and read 1, 3, 3, 6
   and 7 words of the columns $a, \dots, a + 3$ up to a time rotation, 11 white cells in every 28. For none of them do
   the columns $a + 2, a + 3$ lie on a cycle of the column map, so no orbit whose columns $a, a + 1, \dots$ all have
   one time period $P \le 35$ reads in its columns $a, \dots, a + 3$ the word of a closed walk of length $P$. Whether
   this holds for every period is open.

## Proof of 1

Suppose $L^* = \infty$. For every $m$ pick an orbit, a column, a time and a phase with a run of length $m$, and shift
time and space so that the run starts at the time 0 in the columns 0, 1. Some phase $\varphi$ occurs for infinitely
many $m$; keep those. The rows at the time 0 lie in the compact space $\{0, 1\}^{\mathbb{Z}}$, so a subsequence
converges cell by cell to a row $r$. The cells $f_t(0), f_t(1)$ depend only on the cells $-t, \dots, t + 1$ of the row
at the time 0, so the orbit of $r$ reads $(x(\varphi + t), y(\varphi + t))$ in its columns 0, 1 at every time $t$. Its
white density there is exactly $5/18$, and PairWhiteDensity gives $D_2 \ge 5/18$.

Suppose $L^* < \infty$. By `core_run`, $m \ge 1$ consecutive steps on core edges give $m + 1$ consecutive times reading
the core pair, so $m + 1 \le L^*$: among any $L^*$ consecutive steps one does not move along a core edge. Splitting the
times $0, \dots, n - 1$ into $\lfloor n / L^* \rfloor$ blocks of $L^*$ consecutive steps gives
$B \ge \lfloor n / L^* \rfloor > n / L^* - 1$, and `pair_stability` gives $36 W_a(n) \ge 20n + n / L^* - 44$, which is
the bound.

## Proof of 2 and 3

By left permutivity the column $j - 1$ of an orbit is determined by the columns $j, j + 1$: at every time,
$f_t(j - 1) = f_{t+1}(j) \oplus (f_t(j) \lor f_t(j + 1))$. On pairs $(u, v)$ of words of period $P$ this is the
*column map* $F(u, v) = (w, u)$ with $w(t) = u(t + 1) \oplus (u(t) \lor v(t))$, the map of
[space-time backgrounds](../columns/space-time-backgrounds.md) (`space_time_periodic.column_map`), whose cycles are the
backgrounds of period $P$.

Suppose the columns $a, a + 1$ read the core pair and the columns $a, a + 1, \dots$ all have period $P$ from the time
$T$ on. Restricted to the times $t \ge T$, the pairs $p_j = (\text{column } a + j, \text{column } a + j + 1)$ are pairs
of words of period $P$ with $F(p_{j+1}) = p_j$. They lie in a finite set, so $p_i = p_k$ for some $i < k$, and then
$F^{k - i}(p_i) = p_i$: $p_i$ lies on a cycle of $F$, and so does $p_0 = F^i(p_i)$. The word $x$ has least period 9, so
$9 \mid P$, and $F$ maps pairs of period 9 to pairs of period 9, so the core pair in some phase lies on a cycle of $F$
on pairs of period 9. It does not: its orbit under $F$ has preperiod 12 and then a cycle of length 135, in each of the 9
phases (`python -m computations.pair_density left`; the test finds the left column from Rule 30 itself). Carried
leftward, the core pair ends after 12 columns in the background of period 9 and 135 cells that space-time backgrounds
lists, the one in which the first wall of [NineTraps](../../Rule30Open/Columns/NineTraps.md) also ends. The same
conclusion follows from the kit: the whole row at the time $T$ is then periodic in time, since the columns left of $a$
are determined by $F$, and the pinned kit proves that a row $r$ with $\Phi^P(r) = r$ is periodic in space
(`Rule30Equivalents.PeriodicPoints.evol_add_factorial`, the case $s = 0$ of `recurs_add_factorial`), which makes $p_0$ a
periodic point of $F$.

For 3, suppose the columns $a, a + 1, \dots$ have one common period $P$ from the time $T$ on and the columns $a, a + 1$
have white density exactly $5/18$. Then $W_a(n) - 5n/9$ is bounded, so `pair_stability` bounds $B$: only finitely many
steps do not move along a core edge. After the last of them every step is on a core edge, and by `core_run` the columns
$a, a + 1$ read the core pair at all later times, which 2 excludes. PairWhiteDensity excludes a density below $5/18$.

## Method of the computations

The strip graph $G(J, k)$ has as states the cells $a, \dots, a + J + k - 1$ at one time and an edge for each value of
the cells $a - 1$ and $a + J + k$ beside them; every orbit follows a path of it. For a mean $A/B$ white cells per step,
Bellman-Ford for the weight $B \cdot \text{whites} - A$ converges exactly when no cycle has a smaller mean, and then the
*critical graph*, the tight edges inside a strongly connected part with a cycle, is exactly the union of the cycles of
mean $A/B$. A converged potential with a nonempty critical graph certifies that the least cycle mean is exactly $A/B$
(`pair_density.c`; the test compares it with Floyd-Warshall on a strip graph built cell by cell).

A cycle of $G(J, k + 1)$ projects, by dropping its last cell, to a closed walk of $G(J, k)$ with the same white cells.
So the least cycle mean never decreases with $k$, a cycle of mean $A/B$ at the level $k + 1$ projects to critical
edges, and every cycle made of lifts of critical edges has mean $A/B$. The critical graph of the level $k + 1$ is the
critical part of the graph of the lifts of the critical edges of the level $k$; a nonempty lift proves that the least
cycle mean of $G(J, k + 1)$ is still $A/B$, and projections of the critical states onto the first $m$ columns can only
shrink with the level. For $k$ up to 157, a cycle comes from the periodic extension of 159 columns of period 63 that
`computations/pair_extensions.py` finds and PairLongExtensions checks in Lean, which satisfies Rule 30 in every inner
column and in its last column for some right neighbor; its first $k + 2$ columns are a cycle of mean $5/18$ of
$G(2, k)$ for every $k \le 157$ (for $k \le 85$ the extension of 87 columns of period 36 in
`pair_density.EXTENSION36` does the same).

The periodic extensions of item 6 are found by breadth-first search over the pairs of columns of period $P$, starting
from the core pair; a pair is kept at a depth when its last column has a right neighbor of period $P$ with which it
satisfies Rule 30. Every critical graph is layered modulo 9 by its projection onto the core, so its cycles have lengths
divisible by 9, and a cycle of length $P$ of $G(2, k)$ is a periodic extension of period $P$ of $k + 2$ columns (in
some phase of the core pair). That gives item 6 for $P \le 36$. For the longer periods,
[computations/pair_extensions.c](../../computations/pair_extensions.c) searches level by level in the column
direction: the states of the level $N$ are the time slices of the columns $2, \dots, N$ with the phase, an extension
of period $P$ of $N + 1$ columns is a closed walk of length $P$ through the time 0, and the program keeps the states on
such walks and lifts them one column at a time until none is left. The tests compare the two programs at the periods
9, 18 and 27.

The families of item 7 are cycles of finite maps (`periodic_strips.c`). A background of period $P$ is a cycle of the
column map on pairs of words of period $P$; space-time backgrounds lists every background to period 14 and cites the
kit's proof that each is periodic in space, and here the cycles are found with a bitmap of $2^{34}$ bits, 2 GB, for
$P = 17$ (the test compares them with `space_time_periodic.cycles`). An orbit of spatial period dividing $n$ runs into a
cycle of Rule 30 on the ring of $n$ cells. A row with $\Phi^p(r) = \sigma^s(r)$ is `Recurs p s r` in the kit's
notation. For $1 - p \le s \le p$ it is determined to the left by any $2p$ adjacent cells and is periodic in space (the
pinned kit's `Rule30Equivalents.PeriodicPoints.eq_of_recurs_of_eq_on` and `recurs_add_factorial`), so these rows are
the cycles of a map on words of $2p$ cells. For $|s| > p$ any $|s| + p$ adjacent cells determine the row, which is
periodic in space (the kit's main branch, `Rule30SuperluminalWaves.window_bijective`, `window_injective` and
`spatially_periodic`), so these rows are the cycles of a map on words of $|s| + p$ cells. For $s = -p$ they are the
rows $\Sigma_p$ of [LightLikeEntropy](../../Rule30Open/RandomRows/LightLikeEntropy.md), the rows $x$ with
`orbit x p = x` of the kit's main branch's `Rule30RingOrbits` (by `orbit_eq_iff`), and the bi-infinite paths of a
graph on words of $2p - 1$ cells. For $p \le 8$ every strongly connected part of this graph with a cycle is one simple
cycle (computed); for $p \le 11$ this follows also from the kit's main branch, whose
`Rule30MovingWaves.low_period_linear_words` bounds the words of length $m$ of these rows by $81 + 14m$, since two
cycles in one part would give exponentially many. So the cycles are the periodic rows of $\Sigma_p$, and every other
row agrees, left of some cell, with one of them, which the columns of its orbit read from some time on. At $p = 12$
not every row of $\Sigma_p$ is periodic (`Rule30SuperluminalWaves.rightward_light_speed_aperiodic` on the kit's main
branch, and LightLikeEntropy, which proves positive entropy at $p = 12$, 15 and 17).

The least two-column densities of the backgrounds of period $P = 1, \dots, 17$ are $1/2, 1/2, 1/3, 3/8, 3/10, 1/3,
5/14, 3/8, 1/3, 3/10, 7/22, 1/3, 9/26, 9/28, 3/10, 11/32, 11/34$, and over all $P \le 17$ the least density of
$J = 1, \dots, 6$ adjacent columns is $0, 3/10, 1/3, 2/5, 2/5, 2/5$; at $P = 10$ the background of 155 cells attains
$3/10$ on two columns. On rings of at most 31 cells the least is $3/10$ for two columns (at 15 and 30 cells) and $2/5$
for four.

The four-column words of item 8 are found by a subset construction over the closed walks of the critical graph of
$G(4, 4)$, grouped by the word read so far, and each closed walk of $G(4, k)$, $k \ge 4$, projects to one of
$G(4, 4)$ with the same four columns.

## What it means

The question $D_2 = 5/18$ is the question whether $L^* = \infty$, that is, whether some orbit reads the core pair in two
adjacent columns forever; otherwise $D_2$ is above $5/18$ by at least $1/(72 L^*)$. If $36 W_a(n) - 20n$ is bounded
above, `pair_stability` bounds $B$, and by `core_run` the columns $a, a + 1$ read the core pair from some time $T$ on;
by the column map the columns $a - 11, a - 12, \dots$ then agree at the times $t \ge T$ with the background of 135
cells (Proof of 2). The kit's main branch has the same structure for another count: the black cells of one column
against the times at which it is black and its right neighbor white, the region that `Rule30SourceDensityRegion`
bounds. In `Rule30DensityEscape`, six-cell potentials at the corners of black density $3/4$ and $9/10$ of that region
have a nonnegative loss at every step of every orbit, and runs of steps without loss force a pair of columns to repeat
after 4 or 10 steps (`tight_columns`); `Rule30NineTenthsRing` turns a bounded deficit at the $9/10$ corner into two
columns that repeat with period 10 from some time on (`aligned_of_bounded`) and then into a left half equal to the
background of period 10 and 155 cells (`rigid_left_of_bounded`).

An orbit that reads the core pair forever follows, from some time on, the critical graph of $G(2, k)$ at every level
$k$ (its path has bounded total slack over the potential, so it leaves the tight edges finitely often and then stays
in one strongly connected part with a cycle). By item 5 at the level 24 its columns $a, \dots, a + 14$ are then
periodic with period 9 from some time on, while by 2 its columns to the right are not all periodic with one common
period. An empty critical graph at some level would prove $D_2 > 5/18$ with a finite potential; through the level 49
none is empty, and by item 4 no potential on at most 159 cells can prove it. The same reading for four columns lacks
the analog of `pair_stability`.

## Reproduce

```bash
python -m computations.pair_density tables                     # the core and its 9-cycles, 1 s
python -m computations.pair_density left                       # preperiod 12 and cycle 135, 1 s
python -m computations.pair_density right                      # EXTENSION36 checked, 1 s
python -m computations.pair_density levels 2 0 3 1 2           # item 4 for k <= 3, 1 s
python -m computations.pair_density direct 2 4 20 10 18        # items 4 and 5 for k <= 20, 10 s
python -m computations.pair_density levels 2 4 49 10 18        # item 5, 2 minutes and 3.5 GB
python -m computations.pair_density right 9 18 27              # item 6, 2 s
python -m computations.pair_density right 36 --path            # item 6 and EXTENSION36, 1 minute and 1.7 GB
python -m computations.pair_extensions 9 18 27 36 45 54 63 72  # item 6 to P = 72 and item 4 to k = 157, 15 s
python -m computations.pair_extensions 81 90 99 108 117        # item 6 to P = 117, 15 minutes
python -m computations.pair_extensions --lean                  # the text of PairLongExtensions, 15 s
python -m computations.periodic_strips columns 1 15            # item 7, 40 s
python -m computations.periodic_strips columns 16 17           # 6 minutes and 2 GB
python -m computations.periodic_strips rings 1 31              # 6 minutes
python -m computations.periodic_strips slopes 22               # 220 families, 2 minutes
python -m computations.periodic_strips subluminal 12           # 144 families, 5 minutes
python -m computations.periodic_strips light 8                 # 2 s
python -m computations.pair_density levels 4 0 3 3 2           # item 8 for k <= 3, 1 s
python -m computations.pair_density direct 4 4 18 11 7         # item 8 for k <= 18, 15 s
python -m computations.pair_density levels 4 4 30 11 7         # item 8 to k = 30, 20 s and 0.5 GB
python -m computations.pair_density words 4 35                 # item 8, the words, 3 minutes and 1.2 GB
```

Times are wall times on a 4-core machine shared with other jobs, one thread each.
