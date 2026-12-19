---
title: The binomial transform keeps Rule 30's shape and swaps Rules 150 and 90, so the kit's barrier for left-permutive rules holds for the transform gamma, and its simplest case, eventual constancy, is open
category: complexity
problems: [1, 3]
status: negative
kind: barrier
evidence: [Rule30Open/Complexity/GammaDomain.lean, Rule30Open/Complexity/BinomialDuality.lean, Rule30Open/Complexity/CenterRung18.lean, computations/rung_witnesses.py]
---

# The binomial transform keeps Rule 30's shape and swaps Rules 150 and 90, so the kit's barrier for left-permutive rules holds for the transform gamma, and its simplest case, eventual constancy, is open

**Question.** [BinomialDuality](../../Rule30Open/Complexity/BinomialDuality.md) shows that Problem 1 and the first rung
of Problem 3 ([restricted models](restricted-models.md)) are the same statements for the binomial transform
$\gamma(n) = \sum_{t \subseteq n} c(t) \bmod 2$ of the center column, with period and transient exchanged. Could the
transformed side be easier? The transform might linearize Rule 30, lose its light cone, or turn the open statements
into ones that a structural argument reaches.

## What was done

[GammaDomain](../../Rule30Open/Complexity/GammaDomain.md) transforms every column of the space-time diagram in time,
$\gamma_i = \zeta(t \mapsto x_i(t))$, and proves in Lean which recursion the transformed columns follow and which of the
kit's structural facts survive:

- for every starting row, $\gamma_i(n + 1) = \gamma_{i-1}(n) \oplus \gamma_{i+1}(n) \oplus
  (\gamma_i \circledast \gamma_{i+1})(n)$, with $\circledast$ the OR-convolution $(F \circledast G)(n) =
  \sum_{u \vee v = n} F(u)G(v)$ (`gamma_domain_step`), and the same recursion solved for $\gamma_{i-1}$
  (`gamma_domain_left`);
- for every row with a leftmost black cell, the left half of the light cone with its black edge and Jen's theorem
  (`gammaCol_eq_false_of_lt`, `gammaCol_left_edge`, `gamma_jen_of_leftmost`), and for every row with a rightmost
  black cell, the right half with its black edge (`gammaCol_eq_false_of_gt`, `gammaCol_right_edge`);
- for the single black cell, $\gamma_0 = \gamma$, the light cone and its black edges (`gammaCol_eq_false`,
  `gammaCol_natAbs`), and Jen's theorem (`gamma_jen`);
- for every right half and every sequence $g$, a row with that right half and $\gamma_0 = g$ (`gamma_realize`);
- for every $n$, a row that agrees with the single black cell from $-n$ on, whose $\gamma_0$ equals $\gamma$ up to
  $n$ and has the period $2^L$ for every $2^L > n$ (`gamma_seed_perturbation`);
- for the kit's patterns from one black cell, the transform of Rule 150 is Rule 90 and the transform of Rule 90 is
  Rule 150 (`zeta_run150`, `zeta_run90`);
- the families with a fixed transient (`fixed_transient_iff`, `transient_one_iff`).

## Outcome

1. **No linearization.** Removing the OR-convolution term leaves Rule 90 on the transformed columns, which is the
   transform of Rule 150, the linear part of Rule 30. The nonlinear term becomes $\gamma_i \circledast \gamma_{i+1}$,
   which at $n$ reads both columns at every argument up to $n$.
2. **The kit's barrier holds on the transformed side.** The kit's `Rule30Realization.barrier` and `run_not_adjacent`
   say that Rules 90, 150 and 210, written as $x_{i-1} \oplus g(x_i, x_{i+1})$, are left-permutive with a left edge that
   moves one cell per step and satisfy Jen's theorem, yet have eventually periodic center columns. Under the transform
   Rules 90 and 150 trade places, so the transformed patterns are again the kit's patterns of Rules 150 and 90, with the
   same light cone and center columns $1, 1, 1, \dots$ and $1, 0, 0, \dots$ (`zeta_run150_center`). The transformed Rule
   30 has the properties that the barrier lists: it is left-permutive (`gamma_domain_left`), its light cone has black
   edges (`gammaCol_left_edge`, `gammaCol_right_edge`), and it satisfies Jen's theorem, for the single black cell
   (`gamma_jen`) and for every row with a leftmost black cell (`gamma_jen_of_leftmost`). An argument that $\gamma$ is
   not eventually periodic that uses only these properties would therefore also apply to the transformed Rule 90,
   whose center column is constant.
3. **The realization barrier holds too.** Every sequence is the transformed column 0 of a row with any given right half
   (`gamma_realize`), so no argument from the right half alone decides anything about $\gamma$. The kit's
   `seed_perturbation` carries over as well (`gamma_seed_perturbation`): for every $n$ some row agrees with the single
   black cell on every cell from $-n$ on, has transformed column 0 equal to $\gamma$ up to $n$, and that column has
   the period $2^L$ for every $2^L > n$. The kit's row has column 0 equal to $c$ up to time $n$ and white after, and
   the transform of a sequence white from $2^L$ on has the period $2^L$ (`binomial_support_iff` of BinomialDuality).
   So an argument that ignores the cells far to the left of the seed cannot show that $\gamma$ is not periodic.
4. **No case gets easier.** The kit proves that $c$ is not eventually constant, and its dual, that $\gamma$ has no
   period $2^m$ on $[1, \infty)$, is `gamma_not_period_from_one` of BinomialDuality. The simplest case of Problem 1 for
   $\gamma$, that $\gamma$ is not eventually constant, is by `transient_one_iff` the family "for no $a$ is $c$ periodic
   with period $2^a$ on $[1, \infty)$". The kit's theorem excludes $a = 0$. For $a \ge 1$ periodicity from 1 implies
   periodicity from $2^{a-1}$, so the first rung at level $a$ excludes it, for $a \le 18$ in Lean
   ([CenterRung18](../../Rule30Open/Complexity/CenterRung18.md)) and for $a \le 23$ by computation; for larger $a$ it is
   open. So eventual constancy of $\gamma$, the period-1 case that the kit settles for $c$, is open for $\gamma$.

## What it means

The transform does not simplify Problem 1 or the first rung. The transformed system is another left-permutive system
with a light cone and Jen's theorem, its linear part is Rule 90, and on the transformed side the period-1 case is
already open. Do not look for a proof on the transformed side that uses only left permutivity, the light cone, Jen's
theorem or the right half of the row: the transformed Rules 90 and 150 meet every such hypothesis and have eventually
constant center columns. As the kit's barrier says that a proof for $c$ must use the OR of Rule 30 together with the
single seed, a proof for $\gamma$ must use the OR-convolution term $\gamma_i \circledast \gamma_{i+1}$ together with the
single seed. What could get past the barrier is a property of that term the linear part lacks, for instance a parity or
support statement about $\gamma_i \circledast \gamma_{i+1}$ on dyadic blocks of $n$; the kit's main branch starts such a
recursion for the transformed right diagonals (`Rule30SameAgeLucasCarry.band_step`, as
[GammaDomain](../../Rule30Open/Complexity/GammaDomain.md) describes).

## Reproduce

```bash
lake build Rule30Open.Complexity.GammaDomain
```

The Lean statements are theorems of GammaDomain, BinomialDuality, CenterRung18 and the kit. The range $a \le 23$ in
item 4 is the computation of [restricted models](restricted-models.md).
