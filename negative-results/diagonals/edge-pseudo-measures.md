---
title: Telescoping certificates of range 1 on the left-edge frame prove at most (65 - sqrt 5)/16 = 3.9227... black cells on diagonals 0..J-1 for every J, and that is the supremum (exact); those of range 2 to 6 level off near 6.4, 8.7, 11.1, 24.2 and at least 26.49 for J up to 96 to 160 (computed, floating point), and the best bound is not bounded uniformly in the range (on paper); the optimal pseudo-measures reproduce the true diagonals to a depth that grows with k and then fade to white, and no pseudo-measure of range 1, 2 or 3 fades faster than 0.618, 0.780 or 0.819 per diagonal (exact)
category: diagonals
problems: [2]
status: negative
kind: barrier
evidence: [computations/edge_pseudo_measures.py, computations/edge_pseudo_measures_exact.py]
---

# Telescoping certificates of range 1 on the left-edge frame prove at most (65 - sqrt 5)/16 = 3.9227... black cells on diagonals 0..J-1 for every J, and that is the supremum (exact); those of range 2 to 6 level off near 6.4, 8.7, 11.1, 24.2 and at least 26.49 for J up to 96 to 160 (computed, floating point), and the best bound is not bounded uniformly in the range (on paper); the optimal pseudo-measures reproduce the true diagonals to a depth that grows with k and then fade to white, and no pseudo-measure of range 1, 2 or 3 fades faster than 0.618, 0.780 or 0.819 per diagonal (exact)

**Question.** In the left-edge frame the row is $R = (R_0, R_1, \dots)$ with $R_0 = 1$ and
$R'_d = R_{d-2} \oplus (R_{d-1} \lor R_d)$ ($R_{-1} = R_{-2} = 0$). The boundary rules out the white row, so a local
certificate might prove that black cells have positive density on diagonals $0, \dots, J-1$ uniformly in $J$, the way
the pair potential of [RowWhiteDensity](../../Rule30Open/Foundations/RowWhiteDensity.md) proves white density at least
$2/5$. Which bounds can a telescoping certificate of finite range prove?

## The linear program and its dual

A *certificate of range $k$* is a spatial potential $\psi_d$ on $k+1$ adjacent cells of $R$ (allowed to depend on the
diagonal $d$), a temporal potential $\phi_d$ on $k$ adjacent cells, and numbers $c_d$ with
$[R_d = 1] + \psi_d - \psi_{d+1} + \phi_d(R'[d, d+k)) - \phi_d(R[d, d+k)) \ge c_d$ for every word of $R$ on
$[d-2, d+k)$ allowed by the boundary. Summing over $d < J$ and averaging over a period of any periodic orbit, the
$\phi$ terms cancel and the $\psi$ terms telescope, so the time-averaged number of black cells on diagonals $0..J-1$ is
at least $\sum_d c_d$ minus boundary terms. By linear programming duality the best such bound is

$$B_k(J) = \min \sum_{d<J} \mu_d[R_d = 1]$$

over *range-$k$ pseudo-measures*: probability vectors $\mu_d$ on the words of $R$ on $[d-2, d+k)$, with the boundary
cells fixed, $\mu_d$ and $\mu_{d+1}$ agreeing on their overlap $[d-1, d+k)$, and the image word $R'[d, d+k)$ having
the same law as $R[d, d+k)$ under $\mu_d$. The empirical measure of every periodic orbit is one, so
$B_k(J)$ is a valid lower bound and is the best a range-$k$ certificate gives. $B_k(J)$ is nondecreasing in $J$
(restrict a pseudo-measure to fewer diagonals). The same program with the white color gives the white bound.

**Validation.** In the ordinary frame (one translation-invariant $\mu$, with stationarity) the program for white cells
returns exactly $0.4$ for every $k$ from 1 to 5, the bound the pair potential proves; `check_pair_potential` re-verifies
the pair inequality exactly over all 8 triples.

## What the program returns (computed, floating point, HiGHS)

| $k$ | largest $J$ | $B_k(J)$ for black | tail ratio of $\mu_d[R_d = 1]$ |
|---|---|---|---|
| 1 | 48 | 3.9227 | 0.618 (successive ratios, $d = 12..16$) |
| 2 | 96 | 6.3677 | about 0.78 |
| 3 | 128 | 8.7128 | about 0.83 |
| 4 | 160 | 11.0964 | about 0.88 |
| 5 | 160 | 24.1801 | about 0.90 |
| 6 | 128 | 26.4951 (still rising slowly) | about 0.92 |

The increments shrink as $J$ grows; for example $B_5(96) = 24.1691$, $B_5(128) = 24.1797$, $B_5(160) = 24.1801$
(increments $0.0105$ and $0.0004$ before rounding), and $B_2(48) = 6.3676$, $B_2(96) = 6.3677$. For $k = 6$ the
value was still rising at $J = 128$. The tail ratio for $k = 1$ is the successive ratio $\mu_{d+1}[R_{d+1} = 1] / \mu_d[R_d = 1]$,
which equals $0.618034$ for $d = 12..16$ (`successive_ratios`). For $k \ge 2$ the tail ratios are least-squares fits of
$\log \mu_d[R_d = 1]$ over the diagonals where it lies between $10^{-6}$ and $0.03$ (`tail_ratio`); they are rough. For white cells the program grows linearly with
slope $0.4$ (for $k = 1$, $B(32) - B(24) = 3.201$): the $2/5$ white bound carries over to the left-edge frame, as it
must, and nothing better appears for $k \le 4$.

**The shape of the optimal pseudo-measure.** Up to some depth the optimum that HiGHS returns (optima need not be unique) has $\mu_d[R_d = 1]$ equal to the true density of
black cells on diagonal $d$ of the single cell's cycle ($1, 1, 0, 1/2, 1, 1/2, 1/2, 0, 1/2, 1, 1/2, 1/4, 3/4, 3/4,
\dots$, through depth 3, 5, 8, 10, 28, 28 for $k = 1, \dots, 6$ at the $J$ of the table, `matching_depth`).
Beyond that depth it mixes the true behavior with white and fades geometrically.

## Range one, exactly (computed exactly, with a lemma on paper)

For $k = 1$, with $M = (65 - \sqrt 5)/16 = 3.92274575\dots$ and $r = (\sqrt 5 - 1)/2$, for every $J \ge 26$

$$M - (123 + 55\sqrt 5)\, r^{\lceil J/2 \rceil - 1} - \tfrac{3 + \sqrt 5}{2}\, r^{\lfloor J/2 \rfloor} \;\le\;
B_1(J) \;\le\; M - r^{J - 11}/8,$$

so $\sup_J B_1(J) = \lim_J B_1(J) = M$. No telescoping certificate of range 1 proves more than $M$ black cells on any
number of diagonals.

*Upper bound.* `infinite_k1_law` is an infinite range-1 pseudo-measure with entries in $\mathbb{Q}(\sqrt 5)$: an explicit
head on the diagonals 0 to 10 and, from the diagonal 11 on, the law $000: 1 - 2a_d - b_d$, $100: a_d$, $110: b_d$,
$111: a_d$ on $R_{d-2} R_{d-1} R_d$ with $a_d = r^{d-9}/8$ and $b_d = r a_d$. On the tail the shift and stationarity
conditions reduce to $a_{d+1} = b_d$ and $a_{d+1} + b_{d+1} = a_d$, that is to $r + r^2 = 1$; the head and the first
200 diagonals pass both exact checkers over $\mathbb{Q}(\sqrt 5)$. Its black mass is $M$, and $M - r^{J-11}/8$ on
diagonals $0..J-1$.

*Lower bound.* A dual certificate for range 1 is a potential $\psi_d$ on pairs, a multiplier $g_d$ and a value $c_d$
with $[R_d = 1] - \psi_d(R_{d-1} R_d) + \psi_{d-1}(R_{d-2} R_{d-1}) - g_d s \ge c_d$ on every allowed word, where
$s = [R'_d = 1] - [R_d = 1]$; then $B_1(J) \ge \sum_d c_d$ (multiply by $\mu_d$ and sum: the $g$ terms vanish by
stationarity and the $\psi$ terms telescope). The pattern $\psi = [00]$, $g = -1$, $c = 0$ satisfies every constraint.
Two certificates perturb it: a forward one, with an explicit head on $d < 12$ and then $\psi_d = [00] + (-r)^d Q$,
$g_d = -1 + (-r)^d h$, worth $M - 1$, and an end layer indexed by $i = J - 1 - d$, with an explicit head on $i < 2$
and then $[00] + r^i E$, $g = -1 + r^i$, worth 1. A tail constraint of the forward certificate reads
$A_w + (-r)^d B_w \ge 0$ and one of the end layer $A_w + r^i C_w \ge 0$, with $A_w$ the slack of the pattern; the
computation checks $B_w = 0$ and $C_w \ge 0$ where $A_w = 0$, and $A_w \ge r^{13} |B_w|$ and
$A_w + r^2 \min(C_w, 0) \ge 0$ elsewhere, which covers every diagonal at once, and checks the heads with 40 tail
diagonals one by one. *The junction lemma (on paper).* Use the forward certificate on
$d < j_0$ and the end layer on $d \ge j_0$, with $j_0 - 1 \ge 12$ and $L = J - j_0 \ge 2$. Every constraint except
the one at $d = j_0$ is a constraint of one certificate; that one is the end layer's at $i = L - 1$ with $\psi^B_L$
replaced by $\psi^A_{j_0 - 1}$, so its value drops by at most
$\|\psi^A_{j_0-1} - \psi^B_L\|_\infty \le r^{j_0 - 1}\|Q\|_\infty + r^L \|E\|_\infty$, with
$\|Q\|_\infty = 123 + 55\sqrt 5$ and $\|E\|_\infty = (3 + \sqrt 5)/2$. Taking $j_0 = \lceil J/2 \rceil$ gives the
lower bound. The computation also recomputes every $c_d$ of the glued certificate as an exact minimum over words for
$J = 26, 30, 40, 48, 64, 100, 150$; at $J = 150$ it is within $2 \cdot 10^{-14}$ of $M$.

## Why it cannot reach exactly white (proved on paper)

**No range-$k$ pseudo-measure ($k \ge 1$) has $\mu_{J-1}$ equal to the all-white word.** Suppose $\mu_d$ is all white.
Then $\mu_{d-1}$ is white on $[d-2, d+k-1)$, its overlap with $\mu_d$. Stationarity at $d-1$ says $R'_{d-1}$ has the law
of $R_{d-1}$, which is white; and $R'_{d-1} = R_{d-3} \oplus (R_{d-2} \lor R_{d-1}) = R_{d-3}$ on that support, so
$R_{d-3}$ is white and $\mu_{d-1}$ is all white. By induction $\mu_2$ is all white, but its word contains $R_0 = 1$.
(`white_end_feasible` confirms the program is infeasible for $J \in \{3, 5, 9\}$, $k \in \{1, 2\}$.)

This is left permutivity read backwards: a white region deep in the frame forces white everywhere to its left, so a
pseudo-measure must carry black mass at every depth. But nothing in the local constraints keeps that mass from
shrinking by a constant factor per diagonal, and that is what the optimum does.

## How fast it can fade (computed exactly, with proofs on paper)

For $k = 1, 2, 3$ the least ratio $\rho_k$ of a geometric tail (laws $(1 - \rho^t |u|)\,\text{white} + \rho^t u$
with a fixed nonwhite part $u \ge 0$) is $0.6180339887$, $0.7795446638$ and $0.8191725134$, the root in $(0, 1)$ of
$x^2 + x - 1$, $x^5 - x^4 + x^3 + x^2 - 1$ and $x^4 + x^3 - 1$. The certificate of each is a tail $u > 0$ of ratio
$\rho_k$, exact in $\mathbb{Q}[x]/(f)$, and weights $y > 0$ on the nonzero $(k+1)$-words ($y(0) = 0$) and $z$ on the
$k$-words with $A(w) = y(w[1:]) - \rho_k y(w[:-1]) + z(\mathrm{img}\, w) - z(w[2:]) \ge 0$ on every nonwhite word and
$A(0^{k+1}1) > 0$, the signs decided on an interval of width $2^{-300}$ around $\rho_k$ (`check_tail_ratio`).
*No pseudo-measure fades faster (on paper).* For any range-$k$ pseudo-measure put $Y_d = \sum_w y(w[:-1])\,\mu_d(w)$.
By the shift condition $Y_{d+1} = \sum_w y(w[1:])\,\mu_d(w)$, and by stationarity the $z$ terms have mean 0, so
$Y_{d+1} - \rho_k Y_d = \sum_w A(w)\,\mu_d(w) \ge 0$. At $d = 1$ every allowed word has $w[:-1] \ne 0$, so
$Y_1 \ge \min y > 0$, and the nonwhite mass of $\mu_d$ is at least $(\min y / \max y)\,\rho_k^{d-1}$. *No tail
fades faster.* For $\rho < \rho_k$, $A + (\rho_k - \rho)\,y(w[:-1])$ is positive on every nonwhite word, while its sum
against a tail of ratio $\rho$ is 0. For $k = 1$ the infinite pseudo-measure above fades at exactly $\rho_1 = r$; the
rough fits 0.78 and 0.83 of the table for $k = 2$ and 3 lie at or above $\rho_2$ and $\rho_3$.

## Not uniform in the range (proved on paper)

**For every $C$ there are $k$ and $J$ with $B_k(J) > C$.** $B_k(J) \le B_K(J)$ for $k \le K$, since the first
$k + 2$ letters of a range-$K$ pseudo-measure form a range-$k$ one with the same black mass (the image cells
$R'[d, d+k)$ depend only on $R[d-2, d+k)$). Suppose $B_J(J) \le C$ for every $J$, and pick a range-$J$ pseudo-measure
on diagonals $0..J-1$ of mass at most $C$. Along a subsequence its laws on every window $[d - 2, d + n)$ converge; the
limits agree under marginalization and shift and are stationary, so by Kolmogorov's extension theorem they come from
one probability measure $\nu$ on the rows with $R_0 = 1$, invariant under the left-edge map $F$, with
$E_\nu[\sum_d R_d] \le C$ by Fatou's lemma. Then $\nu$-almost every row has a last black cell $D(R)$, and
$D(FR) = D(R) + 2$ (from $R'_{D+2} = R_D = 1$ and $R'_d = 0$ beyond). Invariance gives
$P(D \le n) = P(D \le n - 2)$ for every $n$, so $P(D < \infty) = 0$, a contradiction. This does not say whether a
fixed $k$ proves a positive density: only that the values cannot stay below one constant for every $k$.

## Where it stops

The step that fails is the passage from "black mass at every depth" to "black mass bounded below at every depth": for
each $k \le 6$ and each $J$ computed, the best range-$k$ certificate proves no more than about 3.9, 6.4, 8.7, 11.1,
24.2 and (for $k = 6$, $J = 128$) 26.4951 black cells on diagonals $0..J-1$, while the single cell's cycle has about
$J/2$ black cells there (computed; compare the white fraction $0.5002$ of the settled words in
[SkeletonWhiteDensity](../../Rule30Open/Diagonals/SkeletonWhiteDensity.md)). The fitted decay ratio rises with $k$, so
wider windows push the fade deeper without removing it in the range computed.

**What is a computation and what is not.** The values are floating-point optima for the stated $(k, J)$, checked
against the actual cycle (the cycle's empirical measure passes the exact rational check `verify_pseudo_measure`, and
every LP value lies below its count, `tests/test_edge_pseudo_measures.py`). That $B_k(J)$ stays bounded as
$J \to \infty$ is proved for $k = 1$ (above). For $2 \le k \le 7$, exact rational certificates computed outside the
repository (an exact head glued to a geometric tail of rational ratio; their code and data are not in the repository)
bound $\sup_J B_k(J)$ by 6.3676911, 8.7128337, 11.0964370, 24.1800727, 26.5000605 and 29.1158927, and exact
rational optima from the same computation agree with every value of the table to the digits printed. Two-step updates
and the right-edge frame were not run.

**Consequence.** A proof that black cells have positive density on the regular left side is not supported by a
fixed-range telescoping (discharging) argument of range $k \le 6$ in the computed range: for $k = 1$ no such
argument proves more than $(65 - \sqrt 5)/16$ black cells on any number of diagonals, and for $2 \le k \le 6$ the
bound levels off for $J$ up to the stated values (with the certificates computed outside the repository, it stays
bounded for $k \le 7$; in this repository a small positive slope for $k \ge 2$ is not ruled out). Since the bounds
are not uniform in $k$, wider ranges prove arbitrarily many black cells; whether a fixed range proves a bound linear in
$J$, a positive density, is open. The trend suggests (heuristic) that no fixed range works
and that a proof needs an input
that is not locally consistent in this sense, such as the period being a power of two or the global structure of the
[eternal skeleton](../../Rule30Open/Diagonals/EternalSkeleton.md). In the ordinary frame [black density from row runs](../structure/black-density-from-row-runs.md) shows that every
count valid for all rows gives black cells density 0, because the white row is allowed; here the boundary $R_0 = 1$
rules out the white row (and, by the paper argument above, every pseudo-measure ending white), so that argument does not
apply, and the obstruction is instead the geometric fade. Compare the period-uniform barrier of
[depth-register density](depth-register-density.md), which reaches the same conclusion for the depth-direction register.

## Reproduce

`python computations/edge_pseudo_measures.py` (small $J$ and the ordinary-frame check);
`python computations/edge_pseudo_measures.py --table` prints $(k, J, B_k(J)$, matching depth, tail ratio$)$ for every
table row through `table_rows` (the rows with $J \ge 96$ take up to about a minute each);
`successive_ratios(48, 1, range(12, 17))` gives the $k = 1$ ratio;
`python -m computations.edge_pseudo_measures_exact` checks the exact bounds of range 1 and the fade rates of ranges 1
to 3 (about 1 s).
