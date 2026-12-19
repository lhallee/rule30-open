---
title: No finite computation of the white runs of the gap class proves the slope hypothesis, because each depth reaches only starts narrower than that depth and the windows grow like 2^(0.128 k)
category: period-two
problems: [1]
status: negative
kind: dead-end
evidence: [computations/gap_slope.py, computations/gap_slope.c, computations/coupled.py]
---

# No finite computation of the white runs of the gap class proves the slope hypothesis, because each depth reaches only starts narrower than that depth and the windows grow like 2^(0.128 k)

**Question.** [GapSlope](../../Rule30Open/PeriodTwo/GapSlope.md) proves `Q01Gap` from the slope hypothesis
`FirstSlope GapOK`, that for every $C$ some depth $k$ and bound $R$ with $C + R \le k$ have `FirstRunBound GapOK k R`,
and `CQ01Empty` from it together with kit main's gap law of the white right half. The bound at one depth is a finite
statement: $R > L^0_k$, the longest white run of sideways column $k$ from a block start over the gap class, which
[the white runs of the gap class](../../findings/period-two/gap-class-white-runs.md) computes exactly for $k \le 201$.
Can computation finish the route, by certifying the bound at enough depths (as kernel-checked certificates of the
search, say) or by finding a structure that makes it recursive in $k$?

**What was done.**

1. **What one depth gives.** In the proof of `Q01Class_of_firstSlope`, a start of width $W$ whose first white free bit
   from $s_0$ on is at the double step $s_1$ has column $k$ white on $[0, k - W)$, by the light cone. The proof uses a
   bound `FirstRunBound GapOK k R` only against the starts with $W + 2s_1 + R \le k$, whose run of column $k$ from
   $2s_1$ is then at least $R$ long. Finitely many depths therefore reach only starts of bounded $W + 2s_1$, and the
   slope hypothesis needs bounds at infinitely many depths. The computed values reach
   $W + 2s_1 \le 174$, at $k = 198$, 199 and 200, where $k - L^0_k = 175$.
2. **What one depth gives for $\Psi(\emptyset)$.** The free bits of $\Psi(\emptyset)$ follow the gap law from the step
   146 on, and its free bit at 146 is white (kit main's `u_empty_gaps` and `u_empty_146`, which the pinned kit lacks),
   so $s_1 = 146$, and `regeneration`, applied with these two facts, puts a black cell of $\Psi(\emptyset)$ in
   $(d, k + 292 + R)$ for each $d \le k - 292 - R$ once the bound holds at depth $k$.
   [The white right half](../../findings/period-two/white-right-half.md) computes $\Psi(\emptyset)$ directly to depth
   $2^{24}$, with its last black cell there at depth 16,777,214. A bound at depth $k$ says something about
   $\Psi(\emptyset)$ beyond that only if $k - 292 - R \ge 16{,}777{,}214$, so $k > 16{,}777{,}506$.
3. **The cost of a depth.** The search visits every window of length $k - 1$ of the class, and their number fits
   $2^{0.1278\,k + 2.40}$ over $40 \le k \le 201$, the entropy of the gap class (half of $\log_2 \lambda$, with
   $\lambda = 1.19386$, $\lambda^5 = \lambda^2 + 1$): 284,451,696 windows at $k = 201$, and, by the same line, about
   $2^{2{,}144{,}000}$ at $k = 16{,}777{,}507$. The refinement `TwoWordsOK` has fewer windows, with the line
   $2^{0.0662\,k + 3.28}$ over $40 \le k \le 255$, which changes the exponent but not the growth.
4. **Self-similarity.** A recursion in $k$ would need the class to reproduce itself deeper down. The kit's eight-column
   identity
   ([`Rule30SpacingRenormalization.reconstruction_translate`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30SpacingRenormalization.lean))
   does this once: for gates whose black cells are at least three apart, which the gap law gives, column $m + 9$ of
   the reconstruction is column $m + 1$ of the reconstruction of the gate $G(r + 2) \oplus G(r + 4)$, and the kit's
   `transform_spaced_iff` shows that the new gate is spaced only if the old one is white from index 4 on, so the
   identity does not apply twice. In the gap class the identity rests on two columns that the class makes constant at
   one parity of time: column 8 is white at the odd times and column 9 black at the even times, so column 8 never
   changes column 10 and column 9 acts as a new column $-1$. The `parity` mode lists every such law over the windows
   of the class: for $k \le 60$ they are $\mathrm{col}_1$ (black at the even times), $\mathrm{col}_4$ (white at the odd
   times), $\mathrm{col}_8$ (white at the odd times) and $\mathrm{col}_9$ (black at the even times), for the gap class
   and for `TwoWordsOK` alike. Since column $m + 9$ is column $m + 1$ of the new reconstruction, the new columns have no
   such law at depths 2 to 52.

**Outcome.** The route stops at the step from finitely many depths to all of them. A bound at each depth is a finite
check, but each reaches only starts with $W + 2s_1 \le k - R$, a bound says something new about $\Psi(\emptyset)$ only
past depth 16,777,506, the cost of a depth grows like $2^{0.128 k}$, and up to depth 60 the class has no parity law
beyond depth 9 that could make the bound recursive.

**What it means.** Do not try to finish the slope route by certifying the bound at more depths, or by looking for more
parity laws of the gap class up to depth 60. What would get past the stopping point is a proof of a bound
$L^0_k \le \alpha k + \beta$ with $\alpha < 1$ at every depth $k$ from some $k_0 \ge 1$ on, all at once
(`firstSlope_of_linear`), where the data suggest $\alpha$ near $1/8$. Such a proof has to use the gap law, because
without a law of the free bits the slope hypothesis is false (`not_firstSlope_free`). While column $k$ is white,
depths 1 to $k - 1$ evolve as Rule 30 between two white walls, so such a proof is a statement about Rule 30 on a strip
of $k - 1$ cells: started anywhere, its column next to the wall leaves the gap class within about $(1 + \alpha) k$
steps.

The route is not the run bound that [the inverse diagonal over the gap shift](gap-inverse-runs.md) refutes. That
entry refutes a uniform bound on the constant runs of the kit's inverse diagonal over the same gap shift. The slope
route asks for no uniform bound, only that $k - L^0_k$ be unbounded, which runs that grow linearly with a slope of
about 0.12 allow.

## Reproduce

```bash
python -m computations.gap_slope table --cls gap --kmax 201
python -m computations.gap_slope parity --cls gap --kmax 60
python -m computations.gap_slope parity --cls twowords --kmax 60
python -m computations.coupled deep --depth 16777216
```
