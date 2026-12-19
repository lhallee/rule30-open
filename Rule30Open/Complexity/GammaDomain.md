---
title: The binomial transform in time turns Rule 30 into Rule 90 plus an OR-convolution, for every starting row, and keeps left permutivity, the light cone with its black edges for finite rows, Jen's theorem for rows with a leftmost black cell, and the realization of columns
category: complexity
problems: [1, 3]
status: proved
lean: Rule30Open.Complexity.GammaDomain
headline: [GammaDomain.zeta_orConv, GammaDomain.zeta_mul, GammaDomain.zeta_xor, GammaDomain.gammaCol_single_zero, GammaDomain.gamma_domain_step, GammaDomain.gamma_domain_left, GammaDomain.gammaCol_eq_false_of_lt, GammaDomain.gammaCol_eq_false_of_gt, GammaDomain.gammaCol_left_edge, GammaDomain.gammaCol_right_edge, GammaDomain.gamma_jen_of_leftmost, GammaDomain.gammaCol_eq_false, GammaDomain.gammaCol_natAbs, GammaDomain.gamma_jen, GammaDomain.gamma_realize, GammaDomain.gamma_seed_perturbation, GammaDomain.zeta_run150, GammaDomain.zeta_run90, GammaDomain.zeta_run150_center, GammaDomain.fixed_transient_iff, GammaDomain.transient_one_iff]
kit: new
kit_modules: [Rule30Realization, Rule30Jen, Rule30FiniteConfigs, Rule30FiniteDiagonals, Rule30ZeroBoundaryBarriers, Rule30DifferenceOrder, Rule30Equivalents.TwoAdicPeriods, Rule30Equivalents.CenterFormulas, Rule30Prize]
---

# The binomial transform in time turns Rule 30 into Rule 90 plus an OR-convolution, for every starting row, and keeps left permutivity, the light cone with its black edges for finite rows, Jen's theorem for rows with a leftmost black cell, and the realization of columns

[BinomialDuality](BinomialDuality.md) applies the binomial transform over GF(2),
$\zeta f(n) = \sum_{t \subseteq n} f(t) \bmod 2$, to the center column $c$ and gets $\gamma = \zeta c$. This entry
applies it to every column of the space-time diagram at once. For a starting row $x$ write $x_i(t)$ for cell $i$ at time
$t$ (`evolve x t i`) and $\gamma_i = \zeta(t \mapsto x_i(t))$ for the transform in time of column $i$ (`gammaCol x i`).
Rule 30 is $x_i(t + 1) = x_{i-1}(t) \oplus x_i(t) \oplus x_{i+1}(t) \oplus x_i(t)\,x_{i+1}(t)$ over GF(2), Rule 150
plus the product of the cell and its right neighbor (the kit's `X_succ` in `Rule30Equivalents.CenterFormulas`). The
transform turns Rule 150 into Rule 90, and it turns the product of two columns into the OR-convolution of their
transforms, so the transformed columns follow Rule 90 plus one OR-convolution term, for every starting row. That
recursion is still left-permutive. For every row with a leftmost black cell the transformed columns keep the left half
of the light cone with its black edge and Jen's theorem, and for every row with a rightmost black cell they keep the
right half with its black edge, so the transformed system has the shape of Rule 30 itself. The kit's barrier for
left-permutive rules therefore holds for the transformed system as well ([the transformed
barrier](../../negative-results/complexity/gamma-domain-barrier.md)).

## Statement

Write $u \subseteq n$ when every binary digit of $u$ is a digit of $n$, $u \vee v$ for the bitwise OR, and, for
$F, G : \mathbb{N} \to \{0, 1\}$,
$$(F \circledast G)(n) = \sum_{u \vee v = n} F(u)\,G(v) \bmod 2,$$
the OR-convolution (`orConv F G n`). All items are in Lean.

1. **The transform and the OR-convolution.** $\zeta(F \circledast G) = \zeta F \cdot \zeta G$ pointwise
   (`zeta_orConv`), so $\zeta(f \cdot g) = \zeta f \circledast \zeta g$ (`zeta_mul`), and $\zeta$ is linear over GF(2)
   (`zeta_xor`).
2. **Rule 30 in the transformed domain**, for every starting row $x$, every column $i \in \mathbb{Z}$ and every
   $n \ge 0$ (`gamma_domain_step`):
   $$\gamma_i(n + 1) = \gamma_{i-1}(n) \oplus \gamma_{i+1}(n) \oplus (\gamma_i \circledast \gamma_{i+1})(n).$$
   Solved for the left neighbor (`gamma_domain_left`):
   $\gamma_{i-1}(n) = \gamma_i(n + 1) \oplus \gamma_{i+1}(n) \oplus (\gamma_i \circledast \gamma_{i+1})(n)$.
3. **The light cone and Jen's theorem.** Let $x$ be white left of the cell $\ell$. Then $\gamma_p(n) = 0$ for
   $p < \ell - n$ (`gammaCol_eq_false_of_lt`). If moreover $x(\ell) = 1$, then $\gamma_{\ell - n}(n) = 1$ for every $n$
   (`gammaCol_left_edge`), and no two different transformed columns are both eventually periodic
   (`gamma_jen_of_leftmost`). Let $x$ be white right of the cell $h$. Then $\gamma_p(n) = 0$ for $p > h + n$
   (`gammaCol_eq_false_of_gt`), and if moreover $x(h) = 1$, then $\gamma_{h + n}(n) = 1$ for every $n$
   (`gammaCol_right_edge`).
4. **The single black cell.** Column 0 gives the official transform, $\gamma_0 = \gamma$ (`gammaCol_single_zero`,
   through `evolve_single_center`). By item 3, $\gamma_i(n) = 0$ for $n < |i|$ (`gammaCol_eq_false`),
   $\gamma_i(|i|) = 1$ (`gammaCol_natAbs`), and no two different transformed columns are both eventually periodic
   (`gamma_jen`).
5. **Realization and seed perturbation.** For every right half $R$ (the cells $p \ge 1$) and every
   $g : \mathbb{N} \to \{0, 1\}$, some starting row agrees with $R$ on $p \ge 1$ and has $\gamma_0 = g$
   (`gamma_realize`). For every $n$, some starting row agrees with the single black cell on every cell $p \ge -n$, has
   $\gamma_0(m) = \gamma(m)$ for $m \le n$, and has $\gamma_0(m + 2^L) = \gamma_0(m)$ for every $m$ and every $L$ with
   $2^L > n$ (`gamma_seed_perturbation`).
6. **Rules 150 and 90 trade places.** For the kit's patterns from one black cell (`Rule30Realization.run`), the
   transform in time of column $i$ of Rule 150 is column $i$ of Rule 90 (`zeta_run150`), and the transform of Rule 90
   is Rule 150 (`zeta_run90`). The transformed center column of Rule 150 is $1, 0, 0, \dots$ (`zeta_run150_center`).
7. **A fixed transient.** $c$ has period $2^a$ on $[2^m, \infty)$ for some $a$ if and only if $\gamma$ has the
   eventual period $2^m$ (`fixed_transient_iff`). For $m = 0$: $c$ restricted to $t \ge 1$ is periodic with a period
   that is a power of two if and only if $\gamma$ is eventually constant (`transient_one_iff`).

## Argument

**Item 1.** By definition,
$$\zeta(F \circledast G)(n) = \sum_{w \subseteq n} \sum_{u \vee v = w} F(u)G(v) = \sum_{u \vee v \subseteq n} F(u)G(v),$$
since every pair $(u, v)$ has exactly one $w = u \vee v$. A union of digit sets lies in the digits of $n$ exactly when
both do, so the last sum runs over $u \subseteq n$ and $v \subseteq n$ independently and factors as
$\zeta F(n) \cdot \zeta G(n)$. For `zeta_mul` apply this to $F = \zeta f$ and $G = \zeta g$ and use that $\zeta$ is an
involution (`binomial_involutive`). Linearity is distributivity of AND over XOR.

**Item 2.** The transform of the shifted sequence $t \mapsto f(t + 1)$ is $n \mapsto \zeta f(n + 1) \oplus \zeta f(n)$
(`binomial_shift_one` of BinomialDuality). Apply $\zeta$ to both sides of the GF(2) form of the rule in column $i$, the
kit's split of Rule 30 into Rule 150 plus $x_i x_{i+1}$ (`X_succ`): the left side gives
$\gamma_i(n + 1) \oplus \gamma_i(n)$, the three linear terms give $\gamma_{i-1}(n) \oplus \gamma_i(n) \oplus
\gamma_{i+1}(n)$ by item 1, and the product gives $(\gamma_i \circledast \gamma_{i+1})(n)$ by item 1. The two copies
of $\gamma_i(n)$ cancel. The OR-convolution at $n$ reads $\gamma_i$ and $\gamma_{i+1}$ only at arguments up to $n$,
because $u \vee v = n$ forces $u, v \le n$. So, as in the time domain, column $i - 1$ up to time $n$ is a function of
columns $i$ and $i + 1$ up to times $n + 1$ and $n$: the transformed system is left-permutive.

**Item 3.** Rule 30 turns three white cells into a white cell, so a row white left of $\ell$ stays white left of
$\ell - t$ at time $t$ (the kit's `Rule30FiniteConfigs.evol_eq_false_of_lt`), and a row white right of $h$ stays white
right of $h + t$ (`Rule30FiniteDiagonals.evol_eq_false_of_gt`). If $x(\ell) = 1$, then by induction the cell
$\ell - t$ is black at time $t$, because the parents of the cell $\ell - t - 1$ at time $t + 1$ are white, white and
black (`Rule30FiniteConfigs.evol_left_edge`). If $x(h) = 1$, the cell $h + t$ is black at time $t$, because the
parents of the cell $h + t + 1$ at time $t + 1$ are black, white and white (`Rule30ZeroBoundaryBarriers.right_edge`).
The sum for $\zeta$ at $n$ only reads $f(t)$ for $t \le n$. So a column that is white up to time $n$ has a transform
that is white up to $n$ (`binomial_eq_false_of_prefix` of BinomialDuality), and a column that is white before time $n$
has $\zeta f(n) = f(n)$, because the only term that can be 1 is $t = n$ (`zeta_eq_of_prefix`). This gives the two
halves of the light cone and the two black edges. The transform keeps eventual periodicity in both directions
(`binomial_eventuallyPeriodic_iff` of BinomialDuality), so Jen's theorem for the columns of every row with a leftmost
black cell (the kit's `Rule30FiniteConfigs.jen`) is Jen's theorem for the transformed columns.

**Item 4.** The single black cell is black at 0 and white elsewhere, so item 3 applies with $\ell = h = 0$: for
$i \ge 0$ the right half and the right edge give $\gamma_i(n) = 0$ for $n < i$ and $\gamma_i(i) = 1$, and for $i < 0$
the left half and the left edge give the same with $|i|$.

**Item 5.** The kit's `Rule30Realization.realize` gives, for every right half $R$ and every column $h$, a starting row
that agrees with $R$ on $p \ge 1$ and has column 0 equal to $h$. Take $h = \zeta g$; then
$\gamma_0 = \zeta \zeta g = g$. The kit's `seed_perturbation` gives, for every $n$, a starting row that agrees with
the single black cell on $p \ge -n$ and whose column 0 equals $c$ up to time $n$ and is white after $n$. The transform
at $m \le n$ reads only times up to $m$, so $\gamma_0(m) = \gamma(m)$ for $m \le n$. A sequence white from $2^L$ on
has a transform of period $2^L$ (`binomial_support_iff` of BinomialDuality: for $t < 2^L$, whether $t \subseteq m$
depends only on $m \bmod 2^L$), so $\gamma_0$ has the period $2^L$ whenever $2^L > n$. The kit runs Rule 30 from an
arbitrary row as `Rule30Realization.evol`, which is `evolve` (`evol_eq_evolve`, by induction on time).

**Item 6.** Rule 150 is $x_i(t + 1) = x_{i-1}(t) \oplus x_i(t) \oplus x_{i+1}(t)$. The computation of item 2 without
the product term gives $\zeta x_i(n + 1) = \zeta x_{i-1}(n) \oplus \zeta x_{i+1}(n)$, Rule 90's step, and the row at
$n = 0$ is the same ($\zeta f(0) = f(0)$), so by induction on $n$ the transformed pattern is Rule 90's pattern. Apply
the involution for the converse. In polynomial form this is the binomial theorem over GF(2): Rule 150 multiplies a row
by $1 + y$ where Rule 90 multiplies it by $y = x + x^{-1}$, and $(1 + y)^t = \sum_{k \subseteq t} y^k$ by Lucas's
theorem. Rule 150's center column is $1, 1, 1, \dots$ (the kit's `center150`), and its transform is Rule 90's center
column, $1, 0, 0, \dots$ (`center90`).

**Item 7.** By `center_binomial_period_iff` of BinomialDuality, $c$ has period $2^a$ on $[2^m, \infty)$ if and only if
$\gamma$ has period $2^m$ on $[2^a, \infty)$. The left side for some $a$ gives an eventual period $2^m$ of $\gamma$.
Conversely, if $\gamma$ has period $2^m$ from $T$, it has that period from $2^T \ge T$, and then $c$ has period $2^T$
from $2^m$. For $m = 0$, an eventual period 1 is eventual constancy.

## In Lean

The module works with `BinomialDuality.zeta` and its finite XOR sums `xorSum`. It adds the facts about `xorSum` that the
double sums need: linearity (`xorSum_xor`), scalars on either side (`xorSum_and_left`, `xorSum_and_right`), exchange of
two sums (`xorSum_comm`), widening the range over vanishing terms (`xorSum_extend`, `xorSum_eq_of_le`), and a sum with
one nonzero term (`xorSum_single`). `orConv` sums over $u, v \le n$, and `orConv_wide` widens both ranges to any
$N > n$, so that `zeta_orConv` can exchange the sum over $w$ with the sums over $u$ and $v$ and collapse it with
`xorSum_single`; the equivalence "$u \vee v \subseteq n$ if and only if $u \subseteq n$ and $v \subseteq n$" goes digit
by digit through `land_eq_self_iff` of BinomialDuality.

`gamma_domain_step` rewrites `rule30` into its GF(2) form by cases on the three cells, applies `binomial_shift_one`,
`zeta_xor` and `zeta_mul`, and closes the Boolean identity by cases. The theorems of item 3 move the kit's facts about
`Rule30Realization.evol` to `evolve` with `evol_eq_evolve` and transform them with `binomial_eq_false_of_prefix` and
`zeta_eq_of_prefix`; `gamma_jen_of_leftmost` combines `binomial_eventuallyPeriodic_iff` with the kit's
`Rule30FiniteConfigs.jen`. The single-cell forms of item 4 apply them with $\ell = h = 0$ (`single_white_left`,
`single_white_right`). `gamma_realize` combines `evol_eq_evolve` with the kit's `realize` and `binomial_involutive`,
and `gamma_seed_perturbation` combines it with the kit's `seed_perturbation`, `xorSum_congr` for the prefix and
`binomial_support_iff` for the period. `zeta_run150` is an induction on $n$ for all columns at once, with the kit's
`Rule30Realization.run`, `g150` and `g90`; `zeta_run150_center` uses the kit's `center90`. Item 7 rests on
`center_binomial_period_iff`.

`lake env lean Rule30Open/Complexity/GammaDomain.lean` checks the module in 1.6 s with a peak of 331 MB, and
`lake build Rule30Open.Complexity.GammaDomain` builds it in 2.5 s with a peak of 340 MB, both with a load average of
about 6 on 4 cores. Every headline theorem uses only `propext`, `Classical.choice` and `Quot.sound` (`zeta_xor`,
`gammaCol_single_zero`, `gammaCol_left_edge`, `gammaCol_right_edge` and `gammaCol_natAbs` only `propext` and
`Quot.sound`).

## Relation to the kit

The pinned kit has the binomial transform of one sequence in two forms: the iterated difference at 0, `difs n f 0` of
`Rule30DifferenceOrder`, which BinomialDuality identifies with $\zeta f(n)$ (`binomial_eq_difs`), and the Mahler
coefficients over $\mathbb{F}_2$, $\sum_{j \le n} \binom{n}{j} u(j)$ (`fwdDiff_iter_zero` of
`Rule30Equivalents.TwoAdicPeriods`). It splits Rule 30 into Rule 150 plus $x_p x_{p+1}$ (`X_succ` of
`Rule30Equivalents.CenterFormulas`, with Duhamel's formula `center_duhamel`). It has the patterns of Rules 90, 150 and
210 from one black cell (`Rule30Realization.run`), their center columns (`center90`, `center150`, `center210`), the
barrier built from them (`barrier`), the realization of columns (`realize`), the seed perturbation
(`seed_perturbation`), the light cone and edges of rows white on one side, and Jen's theorem for every row with a
leftmost black cell (`Rule30FiniteConfigs.jen`). It does not have the transform of every column, the OR-convolution,
or the recursion of item 2, so `kit: new`. That the binomial transform over the subsets of the digits diagonalizes the
OR-convolution (item 1) is the standard fact behind the subset-sum butterfly; the kit's main branch (at 55fc21d) has
it for $k$-bit indices, as `submaskXor_and` with `submaskXor` and `unionConvolution` in `Rule30SameAgeLucasCarry`, and
in polynomial form as `eval_or_mul` in `Rule30MahlerLucasEastAlgebra`. The same main-branch module has `band_step`, an
OR-convolution recursion for the transformed right diagonals of the single black cell on dyadic blocks. Item 6 is the
binomial theorem over GF(2), read column by column. New here are the recursion of item 2 for every starting row, every
column and every $n$, its left permutivity, the transfers of items 3 to 5, and items 6 and 7 in Lean; item 7 restates
`center_binomial_period_iff` of [BinomialDuality](BinomialDuality.md) with the transient fixed.
