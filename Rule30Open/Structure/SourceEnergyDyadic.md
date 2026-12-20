---
title: The source-energy estimate of the kit's main branch gives density 1/2 on every class mod 2^a and mod 3 · 2^a of a sequence, hence Problem 1 as well as Problem 2 on the center column, and is strictly stronger than density 1/2
category: structure
problems: [1, 2]
status: proved
lean: Rule30Open.Structure.SourceEnergyDyadic
headline: [SourceEnergyDyadic.problems_of_sourceEnergySmallO, SourceEnergyDyadic.problem1_of_sourceEnergySmallO, SourceEnergyDyadic.weighted_transfer_of, SourceEnergyDyadic.dyadic_densityHalf_of, SourceEnergyDyadic.three_dyadic_densityHalf_of, SourceEnergyDyadic.not_eventuallyPeriodic_of_dyadic, SourceEnergyDyadic.sourceEnergy_strictly_stronger, SourceEnergyDyadic.parity_energy]
kit: new
kit_modules: [Rule30Prize, Rule30Jen]
---

# The source-energy estimate of the kit's main branch gives density 1/2 on every class mod 2^a and mod 3 · 2^a of a sequence, hence Problem 1 as well as Problem 2 on the center column, and is strictly stronger than density 1/2

The kit's main branch derives Problem 2 from one estimate, `SourceEnergySmallO`: $E_{\mathrm{src}}(n) = o(2^n n^2)$.
The same estimate gives density $1/2$ along every progression $r + 2^a k$ and $r + 3 \cdot 2^a k$, and so Problem 1:
the center column is not eventually periodic. So the estimate is a joint sufficient condition for Problems 1 and 2,
and any proof of it has to exclude every eventual period. As a property of 0/1 sequences it is strictly stronger than
density $1/2$: $t \bmod 2$ has density $1/2$ and fails it. This is items 3 (for the moduli $2^a$ and $3 \cdot 2^a$),
4 and 5 of [the finding on source energy](../../findings/structure/source-energy-dyadic.md). Nothing here bounds
$E_{\mathrm{src}}$ on the center column.

## Statement

For a sequence $c$ let $z(t) = (-1)^{c(t)}$, extended by $0$ outside $[0, N)$ with $N = 2^n$, let
$S_n = \{0, 1, 2, 4, \dots, 2^{n-2}\}$ ($n$ shifts), $Z(u) = \sum_{s \in S_n} z(u + s)$ and
$E_{\mathrm{src}}(n) = \sum_{0 \le u < N} Z(u)^2$ (`EsrcOf c n`). `SourceEnergySmallOOf c` is the integer form of the
estimate: for every $k > 0$, eventually $8 k^2 E_{\mathrm{src}}(n) \le 2^n n^2$, and `SourceEnergySmallO` is its case
$c$ = the center column. A sequence has density $1/2$ (`DensityHalf`) when for every $m$, eventually
$m\,|2A(T) - T| \le T$, with $A(T)$ its black cells among the first $T$.

- `weighted_transfer_of`: for every sequence, every $a < n$, every $M \le 2^n$ and every $f : \mathbb{N} \to \mathbb{Z}$
  of period $2^a$ with $|f| \le 1$, with $X = (n - a)\,\bigl|\sum_{t<M} z(t) f(t)\bigr| - aM - 2^n$: if $X \ge 0$ then
  $X^2 \le M\,E_{\mathrm{src}}(n)$. That is, $(n - a)\,\bigl|\sum_{t<M} z(t) f(t)\bigr| \le \sqrt{M E_{\mathrm{src}}(n)}
  + aM + 2^n$.
- `dyadic_densityHalf_of`: if `SourceEnergySmallOOf c`, then for every $a$ and $r < 2^a$ the sequence
  $k \mapsto c(r + 2^a k)$ has density $1/2$.
- `three_dyadic_densityHalf_of`: under the estimate, for every $a$ and $r < 3 \cdot 2^a$, $k \mapsto c(r + 3 \cdot 2^a k)$
  has density $1/2$; `mod3_densityHalf_of` is the case $a = 0$.
- `not_eventuallyPeriodic_of_dyadic`: a sequence whose class of $0$ mod $2^a$ has density $1/2$ for every $a$ is not
  eventually periodic.
- `problems_of_sourceEnergySmallO`: `SourceEnergySmallO` implies `Problem1` and `Problem2` of the pinned kit
  (`problem1_of_sourceEnergySmallO` for the first).
- `parity_energy`: for $c(t) = t \bmod 2$ and $n \ge 2$, $4 E_{\mathrm{src}}(n) \ge 3 \cdot 2^n (n - 2)^2$.
- `sourceEnergy_strictly_stronger`: every sequence with `SourceEnergySmallOOf` has density $1/2$
  (`densityHalf_of`), and $t \bmod 2$ has density $1/2$ but not `SourceEnergySmallOOf`.

## Argument

1. **Summing the weighted shifted sums** (`sum_ZOf_mul`). Exchanging the sums,
   $\sum_{u<M} Z(u) f(u) = \sum_{s \in S_n} \sum_{u<M} z(u + s) f(u)$.
2. **The shifts that keep the weight** (`shift_close`, `per_pow`). For $s = 0$ and $s = 2^j$ with $a \le j \le n - 2$,
   $f(u) = f(u + s)$, so the inner sum is $\sum_{u<M} g(u + s)$ with $g(t) = z(t) f(t)$, $|g| \le 1$. It differs from
   $\sum_{t<M} g(t)$ by at most $2s$: $s$ terms leave at the start and at most $s$ enter at the end. There are
   $1 + (n - 1 - a) = n - a$ such shifts, and their errors add up to at most $\sum_{j=a}^{n-2} 2^{j+1} < 2^n$
   (`tail_close`). As $M \le 2^n$, $\sum_{t<M} g(t) = \sum_{t<M} z(t) f(t)$ (`zextOf_of_lt`).
3. **The other shifts** (`sum_ZOf_mul_close`). The $a$ shifts $2^j$ with $j < a$ contribute at most $M$ each. So
   $\bigl|\sum_{u<M} Z(u) f(u) - (n - a) \sum_{t<M} z(t) f(t)\bigr| \le aM + 2^n$.
4. **Cauchy-Schwarz** (`sum_ZOf_mul_sq_le`). $\bigl(\sum_{u<M} Z(u) f(u)\bigr)^2 \le M \sum_{u<M} Z(u)^2 f(u)^2
   \le M \sum_{u<M} Z(u)^2 \le M E_{\mathrm{src}}(n)$, using $f^2 \le 1$, $M \le 2^n$ and nonnegative terms (`cauchy_schwarz`). With step 3 this is the transfer (`weighted_transfer_of`).
5. **Classes** (`class_sum`, `sum_subseq`). Let $f$ be the indicator of $t \equiv r \pmod{2^a}$, of period $2^a$. Each
   block $[k 2^a, (k+1) 2^a)$ meets the class once, at $r + k 2^a$, so for $M = T 2^a$,
   $\sum_{t<M} z(t) f(t) = \sum_{k<T} z(r + k 2^a) = T - 2A(T)$, with $A(T)$ the black cells among
   $c(r), c(r + 2^a), \dots, c(r + (T-1) 2^a)$.
6. **Density** (`dyadic_densityHalf_of`, `arith_dyadic`). Fix $m > 0$, put $K = 2^a m$ and take $n_0$ from the
   hypothesis at $k = K$. For $T$ large, $M = T 2^a$ has dyadic scale $n$ ($2^{n-1} < M \le 2^n$) with $n \ge n_0$ and
   $n \ge 2a + 2aK + 4K$. Suppose $m\,|2A(T) - T| > T$. Then $K\,|2A(T) - T| \ge 2^a (T + 1) > M$, and
   $KX > (n - a)M - aKM - 2KM \ge (n/2) M \ge 0$ with $X$ as in the transfer (using $2^n < 2M$). So $X > 0$ and
   $X^2 \le M E_{\mathrm{src}}(n) \le M \cdot 2^n n^2 / (8K^2) < M^2 n^2 / (4K^2)$, so $2KX < Mn$, a contradiction.
   Hence $m\,|2A(T) - T| \le T$ for all large $T$, which is `DensityHalf`.
7. **Problem 1** (`problem1_of_sourceEnergySmallO`, `not_eventuallyPeriodic_of_dyadic`). Write an eventual period
   as $L = 2^b q$ with $q$ odd (`exists_two_pow_mul_odd`). The class of $0$ mod $2^b$, $k \mapsto c(2^b k)$, is then
   eventually periodic with the odd period $q$: over $j$ whole periods from its onset its count of black cells grows by
   $j w$, so $2A(T) - T$ moves by $j (2w - q)$ with $2w - q$ odd and not $0$, and $(q + 1)\,|2A(T) - T| > T$ along
   those $T$ (`not_densityHalf_of_odd_period`). Step 6 at $a = b$ and $r = 0$ says the opposite. Step 6 at $a = 0$ is
   Problem 2 as the pinned kit states it (`problem2_of_densityHalf`, with `ones_center` for its `blackCount`).
8. **Strictly stronger** (`parity_energy`, `sourceEnergy_strictly_stronger`). For $z(t) = (-1)^t$ and
   $u < 3 \cdot 2^{n-2}$ every shift is in range, $z(u + 1) = -z(u)$ and $z(u + 2^j) = z(u)$ for $j \ge 1$, so
   $Z(u) = (n - 2) z(u)$ (`ZOf_parity`) and $E_{\mathrm{src}}(n) \ge 3 \cdot 2^{n-2} (n-2)^2$. Then
   $8 E_{\mathrm{src}}(n) \ge 6 \cdot 2^n (n-2)^2 > 2^n n^2$ for $n \ge 4$, so the hypothesis fails at $k = 1$, while
   $t \bmod 2$ has $|2A(T) - T| \le 1$. The case $a = 0$ of step 6 is density $1/2$ for every sequence with the
   hypothesis (`densityHalf_of`).
9. **Classes mod $3 \cdot 2^a$** (`three_dyadic_densityHalf_of`). Put $p = 2^a$, $q = 3p$. For $j \ge a$,
   $2^{j-a} \equiv 1$ or $2 \pmod 3$ as $j - a$ is even or odd, so with $\rho_j = 2p$ or $p$, $q \mid 2^j + \rho_j$ and
   a weight $f$ of period $q$ has $f(u) = f(u + 2^j + \rho_j)$. As in step 2, $\sum_{u<M} z(u + 2^j) f(u)$ is
   $V_{\rho_j} = \sum_{t<M} z(t) f(t + \rho_j)$ up to $2 \cdot 2^j$ (`shift_weight_close`); grouping these shifts by
   parity and keeping the $a$ short shifts as a term $L$ with $|L| \le aM$ (`tail_mod3`, `sum_ZOf_mul_close_mod3`),
   $$\Bigl|\sum_{u<M} Z(u) f(u) - V_0 - L - \lfloor (n-a)/2 \rfloor V_{2p} - \lfloor (n-1-a)/2 \rfloor V_p\Bigr| \le 2^n.$$
   For $f$ the indicator of $r \bmod q$, $V_\rho$ is the signed count on the class $r - \rho$, and the classes
   $r, r - p, r - 2p$ mod $q$ make up the class of $r$ mod $p$ (`classInd_three_mul_sum`; two numbers below $3p$ that
   agree mod $p$ and mod 3 are equal, `eq_of_mod_eq`). So $V_0 + V_p + V_{2p} = D_a$, the signed count on the class
   of $r$ mod $2^a$, and the dyadic transfer (step 3 with the indicator of that class) gives
   $|(n - a) D_a - Y_a| \le aM + 2^n$ with $Y_a = \sum_{u<M} Z(u) [u \equiv r \bmod 2^a]$. Put
   $N_o = \lfloor (n-1-a)/2 \rfloor$, $\delta = \lfloor (n-a)/2 \rfloor - N_o \in \{0, 1\}$ and eliminate
   $V_p + V_{2p} = D_a - V_0$: $2(N_o - 1) V_0 = 2\,\mathrm{err} + 2L - 2Y + (n - a) D_a - (1 + \delta) D_a + 2\delta V_{2p}$
   with $Y = \sum_{u<M} Z(u) f(u)$ and $|\mathrm{err}| \le 2^n$. Hence
   $(n - a - 4)|V_0| \le 2|Y| + |Y_a| + 3 \cdot 2^n + 3aM + 4M$ (`linear_mod3`). By step 4, $|Y|$ and $|Y_a|$ are at
   most $\sqrt{M E_{\mathrm{src}}(n)}$, so $(2|Y| + |Y_a|)^2 \le 9 M E_{\mathrm{src}}(n)$. With $M = qT$, $K = qm$ and
   the hypothesis at $k = 6K$, the contradiction of step 6 goes through once $n \ge 2a + 6 + 14K + 4aK$
   (`arith_mod3`). The case $a = 0$ is the classes mod 3 (`mod3_densityHalf_of`).

## In Lean

The module restates the definitions of the kit's main branch that it uses, for any sequence in place of the center
column: the finite sums `rsum`, the shift set `S`, `zOf`, `zextOf`, `ZOf`, `EsrcOf` and `SourceEnergySmallOOf`, and
`ones`, `DensityHalf` and `subseq`. The lemmas about them, Cauchy-Schwarz for finite sums included, are proved here.
`rsum_blocks` and `rsum_delta` serve the classes, and the final contradiction is the integer lemma `arith_dyadic`.
Core Lean only; the arithmetic is `omega` and `grind`.

## Relation to the kit

The kit's main branch has `SourceEnergySmallO`, `Esrc`, the frequency-zero bound `sum_Z_close` and
`problem2_of_source_energy` in `Rule30SourceEnergy`, and a bridge from density $1/2$ on dyadic classes to Problem 1,
`problem1_of_dyadic_subseq_densityHalf`, in `Rule30P2Bridge`; neither module is in the pinned commit. The main branch
has no weighted form of `sum_Z_close`, no density on progressions from the estimate, and no implication from it to
Problem 1. The definitions here are those of the main branch, so after a re-pin `EsrcOf center` and
`SourceEnergySmallO` should be the kit's own by `rfl`, and the bridge here can give way to the kit's. The statements
use the pinned kit's `Problem1`, `Problem2`, `center`, `blackCount` and `EventuallyPeriodic`.

## Reproduce

```bash
lake build Rule30Open.Structure.SourceEnergyDyadic    # about 10 s
```
