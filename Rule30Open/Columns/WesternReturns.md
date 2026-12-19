---
title: A western word returns after one step exactly when it and the cell beyond each end are white or striped, and the segment of a return after l steps is fixed by its 2l cells nearest the column, one for each choice of them
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.WesternReturns
headline: [WesternReturns.lag_one_return, WesternReturns.western_lag_one, WesternReturns.return_segment_unique, WesternReturns.orbit_return_segment_unique, WesternReturns.return_segment_exists, WesternReturns.coprime_returns_of_segments]
kit: refines
kit_modules: [Rule30Equivalents.PeriodicPoints, Rule30Equivalents.Genericity, Rule30LightCone, Rule30Jen, Rule30DrivenLeft, Rule30PeriodTwo, Rule30Realization]
evidence: [computations/western_returns.py]
---

# A western word returns after one step exactly when it and the cell beyond each end are white or striped, and the segment of a return after l steps is fixed by its 2l cells nearest the column, one for each choice of them

Fix a column $k$ and a width $n$. The western word at time $t$ is the $n$ cells $k - 1, \ldots, k - n$. It returns after
$l$ steps when it is the same at times $t$ and $t + l$, and the segment of the return is the $n + 2l$ cells
$k - n - l, \ldots, k + l - 1$ at time $t$: the western word with $l$ cells on each side. Rule 30,
$x' = x_{-1} \oplus (x \lor x_{+1})$, is permutive in its left input, and this module draws three elementary
consequences. They are local forms of the kit's theorems on rows that return as a whole ([Relation to the
kit](#relation-to-the-kit)). A western word returns after one step exactly when its segment of $n + 2$ cells is white or
striped: all white, black exactly at the odd distances from the column (the column cell either color), or black exactly
at the even distances, four segments in all. The segment of a return after $l$ steps is fixed by its $2l$ cells
$k - l, \ldots, k + l - 1$, and every choice of those cells occurs, so there are exactly $4^l$ such segments. And since
a return after one step has a lag that no $g > 1$ divides, white or striped segments of the single seed at arbitrarily
late times would give the return hypothesis `CoprimeReturns` of the kit's main branch, which excludes every eventual
period from 2 to 8.

## Statement

Write $x_t(i)$ for cell $i$ of the row $x$ after $t$ steps.

- `lag_one_return`: for every row $x$, time $t$, column $k$ and width $n$, $x_{t+1}(k - j) = x_t(k - j)$ for
  $1 \le j \le n$ exactly when, at time $t$, the cells $k - j$ for $0 \le j \le n + 1$ are all white, or black exactly
  at the odd $j$ (the cell $k$ either color), or black exactly at the even $j$. These are the four segments of a
  return after one step.
- `western_lag_one`: for the single seed, the 19 cells $-1, \ldots, -19$ return after one step at time $t$ exactly when
  the 21 cells $-20, \ldots, 0$ at time $t$ form one of the four segments.
- `return_segment_unique`: if the western words of two rows $x$ and $y$ both return after $l \ge 1$ steps and the rows
  agree on the $2l$ cells $k - l, \ldots, k + l - 1$, they agree on the whole segment $k - n - l, \ldots, k + l - 1$.
  `orbit_return_segment_unique` says the same of $x$ at time $t$ and $y$ at time $t'$.
- `return_segment_exists`: every row $y$ agrees, outside the cells $k - n - l, \ldots, k - l - 1$, with a row whose
  western word returns after $l \ge 1$ steps.
- `coprime_returns_of_segments`: if for every $T$ some $s \ge T$ has its 21 cells $-20, \ldots, 0$ in one of the four
  segments, then for every $T$ and every $g > 1$ there are $T \le s < t$ with
  $\mathrm{cell}(s, -j-1) = \mathrm{cell}(t, -j-1)$ for $j < 19$ (the kit's `Rule30Jen.cell`) and $g \nmid t - s$.

`return_segment_exists` and `return_segment_unique` together count the segments: each choice of the $2l$ cells
$k - l, \ldots, k + l - 1$ is the right end of exactly one segment $k - n - l, \ldots, k + l - 1$ of a return after
$l$ steps, so these segments are $4^l$, whatever $n$ is. The count is this combination of the two theorems, not a
statement of its own in the module. The conclusion of `coprime_returns_of_segments` is the body of
`Rule30WesternPhaseReturns.CoprimeReturns` on the kit's main branch, with its `Recurrent.west` written out.

## Argument

1. **One step.** Write $b_j = x_t(k - j)$. Cell $k - j$ at time $t + 1$ is $b_{j+1} \oplus (b_j \lor b_{j-1})$, so
   the return at distance $j$, $1 \le j \le n$, says $b_{j+1} = 0$ when $b_j = 1$ and $b_{j+1} = b_{j-1}$ when
   $b_j = 0$. So $b_0$ and $b_1$ fix $b_2, \ldots, b_{n+1}$: from $(0, 0)$ every cell is white; from $b_1 = 1$ every
   black cell is followed by a white one and every white cell repeats the cell before it, so the cells are black exactly
   at the odd $j \ge 1$; from $(1, 0)$ they are black exactly at the even $j$. Each of the four segments satisfies the
   equations, which gives the converse.
2. **Iterated permutivity.** If two rows agree on $z - l + 1, \ldots, z + l$, their cells $z$ at time $l$ differ
   exactly as their cells $z - l$ at time 0. By induction on $l$: at the last step the cells $z$ and $z + 1$ agree by
   the light cone, and the cells $z - 1$ differ as the cells $z - l$ did, by induction.
3. **Uniqueness.** By induction on $j \le n$ the two rows agree on $k - j - l, \ldots, k + l - 1$. For the step take
   $z = k - j - 1$: the rows agree on $z - l + 1, \ldots, z + l$, so by step 2 their cells $z$ at time $l$ differ as
   their cells $z - l$ at time 0. Both western words return, so the cells $z$ at time $l$ are the cells $z$ at time 0,
   which agree; hence so do the cells $z - l$.
4. **Existence.** Change the cells $k - l - 1, k - l - 2, \ldots, k - l - n$ one at a time: at step $m$, if cell
   $k - m$ does not return, flip cell $k - m - l$, which by step 2 flips cell $k - m$ at time $l$ and so makes it
   return. Cells $k - 1, \ldots, k - m + 1$ at time $l$ see only cells from $k - m + 1 - l$ on, so they keep returning,
   and no cell outside $k - n - l, \ldots, k - l - 1$ changes.
5. **Coprime returns.** At a time $s \ge T$ with one of the four segments, step 1 gives a return after one step, and
   $g > 1$ does not divide the lag 1. The repository's `evolve single` is the kit's `Rule30Jen.cell`
   (`evolve_single_eq_cell` of [Official](../Foundations/Official.md)).

## In Lean

`Rule30Open.Columns.WesternReturns`, in the namespace `Rule30Open.WesternReturns`:

- Step 1 on sequences: `next_of_fixed` (the return at one distance as a rule for the next cell), `sol` (the four
  segments as a function of $b_0$ and $b_1$), `sol_step`, `eq_sol`, `sol_fixed` and `fixed_iff`; `lag_one_return`
  reads it on rows, and `western_lag_one` is the case $k = 0$, $n = 19$ for `single`.
- Step 2: `evolve_add`, `cone` (the light cone) and `diff_at_lag`.
- Step 3: `return_segment_unique`, and `orbit_return_segment_unique` through `evolve_add`.
- Step 4: `flipAt`, `adjust` (the cells set one at a time), `adjust_stable`, `adjust_right`, `adjust_left`,
  `adjust_returns`, and `return_segment_exists`.
- Step 5: `coprime_returns_of_segments`.

On a shared machine of 4 cores, at load averages of 9 to 14, the module builds alone
(`lake build Rule30Open.Columns.WesternReturns`) in 4 to 7 seconds and checks with `lake env lean` in 3 to 6 seconds,
with a peak of about 340 MB. Its six headline theorems use `propext` and `Quot.sound`.

## What it covers

The four segments are rare on the single seed's orbit: before time $2^{22}$ the 19-cell western word returns after one
step at 22 times in 9 runs of consecutive times, the last at 3,526,272 ([western returns on the
orbit](../../findings/columns/western-returns-orbit.md)). Whether they occur at arbitrarily late times, the hypothesis
of `coprime_returns_of_segments`, is open, and it asks for more than `CoprimeReturns`. The count $4^l$ makes the
segments of returns after $l$ steps a fraction $4^l / 2^{n + 2l} = 2^{-n}$ of the $2^{n + 2l}$ words of $n + 2l$ cells,
for every lag: the chance that two uniform words of $n$ cells agree.

## Relation to the kit

The kit's equivalent forms prove the whole-row versions in
[`Rule30Equivalents.PeriodicPoints`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/equivalents/Rule30Equivalents/PeriodicPoints.lean).
The rows fixed by one step are white and the two alternating rows (`evol_one_eq_self_iff`), from the local relation
$x(i - 1) = \lnot x(i) \land x(i + 1)$ (`evol_one_eq_self_iff_local`), which is `next_of_fixed` here. Two rows that
return after $k$ steps moved by $d$ cells, $1 - k \le d \le k$, and agree on $2k$ adjacent cells agree left of them
(`eq_of_recurs_of_eq_on`), and at most $4^k$ rows return so (`ncard_recurs_le`). $k$ steps are
left-permutive (`evol_ne_of_ne_left`, here `diff_at_lag`), the light cone is `Rule30LightCone.evol_window` (here
`cone`), and `Rule30Equivalents.Genericity.exists_extend` sets the cells of a row one at a time to realize a center
column, as `adjust` sets them here. This module localizes these results. Only the $n$ western cells must return, not
the whole row. The fourth segment, the odd stripe beside a black column cell, lies in no fixed row. Every choice of
the $2l$ cells occurs, so the segments number exactly $4^l$, where the kit bounds the rows by $4^k$.
[LightLikeEntropy](../RandomRows/LightLikeEntropy.md) treats the one velocity that these kit theorems leave out, rows
that come back moved to the right at the speed of light.

The pinned kit also has the two stripes as fixed points of the left half beside a held column:
[`Rule30PeriodTwo.stripe_fixed`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean)
beside a white column (black at the odd positions) and
[`Rule30DrivenLeft.alt_fixed`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30DrivenLeft.lean)
beside a black column (black at the even positions). `Rule30DrivenLeft.permutive` is left-permutivity for the driven
left half, and `Rule30Realization.left_agree` rebuilds a left half from its column and right half by the same left
inverse.

The kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68) has the
local form for the single seed. In
[`Rule30HorizontalVocabulary`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30HorizontalVocabulary.lean),
namespace `ReturnWindows`, two words of $n$ adjacent cells of the single seed (`patch`) that return after $p$ steps
and agree on their $2p$ eastern cells are equal (`reconstruct`, through `left_cancel`), and in namespace `EdgePeriod`
a return after $p$ steps at a fixed offset from the edge has an interior of spatial period at most $4^p$
(`local_return_model`). `return_segment_unique` holds for every row and asks only the $n$ western cells to return,
not the $l$ cells from the column eastward, and its agreement reaches $l$ cells farther west. In
`Rule30WesternReferences`, namespace `Stripe`, `unique_fixed` shows that the stripe is the only western half unchanged
by both center inputs: the infinite form of the odd segment with its column cell either color.
`Rule30StrobedBorders.iter_step_left_permutive_and_east_locality` is iterated left-permutivity, and
`Rule30CheckerboardLock.cb_fixed` is the checkerboard as a fixed point of Rule 30 on the whole line, of which the
striped segments are pieces. The main branch defines `CoprimeReturns` in `Rule30WesternPhaseReturns` and proves that
it excludes every eventual period from 2 to 8 (`no_short_period_of_returns`); it calls the hypothesis open.
`coprime_returns_of_segments` gives a sufficient condition for it and does not prove it.

Against both parts of the kit, the module adds the local form for every row, in which the western word alone
returns, the fourth segment, the exact count $4^l$ from existence, and the sufficient condition for
`CoprimeReturns`. These theorems are elementary; their use is to say which western returns are cheap.
