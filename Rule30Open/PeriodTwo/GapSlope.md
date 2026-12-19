---
title: A slope bound on the white runs of the sideways columns of the gap class implies the gap form of Q01 and, with kit main's gap law of the white right half, CQ01Empty
category: period-two
problems: [1]
status: proved
lean: Rule30Open.PeriodTwo.GapSlope
headline: [GapSlope.Q01Class_of_firstSlope, GapSlope.Q01Gap_of_firstSlope, GapSlope.Q01TwoWords_of_firstSlope, GapSlope.CQ01Empty_of_firstSlope, GapSlope.CQ01Empty_of_twoWordsSlope, GapSlope.regeneration, GapSlope.firstSlope_of_linear, GapSlope.Q01Class_free_iff, GapSlope.not_zeroRunBound_free, GapSlope.not_firstRunBound_free, GapSlope.not_firstSlope_free]
kit: new
kit_modules: [Rule30PeriodTwoSideways, Rule30ZeroBoundary, Rule30Jen]
evidence: [computations/gap_slope.py]
---

# A slope bound on the white runs of the sideways columns of the gap class implies the gap form of Q01 and, with kit main's gap law of the white right half, CQ01Empty

The kit's main branch reduces its open milestone `CQ01Empty`, that the row $\Psi(\emptyset)$ keeping the center
alternating against the white right half has infinitely many black cells, to its open `Q01Gap`: no finite left half
whose column $-1$ is black at the even times has free bits that, from some step on, follow the gap law (each black cell
of their complement followed by the next 3 or 5 steps later). Here `Q01Gap` follows from a statement about the
sideways reconstruction alone, the slope hypothesis: for every $C$ there is a depth $k$ at which column $k$ of every
column of the gap class has a black cell among the first $k - C$ times from each block start. The reduction works for
any law of the free bits, and gives `CQ01Empty` from the slope hypothesis of the gap class or of its refinement
`TwoWordsOK`, together with kit main's law for the white right half. **The slope hypothesis is open for both
classes.** By computation the white runs of the gap class are at most 30 for $k \le 201$ and grow about 0.12 per depth
([the white runs of the gap class](../../findings/period-two/gap-class-white-runs.md)), but no finite computation can
finish this route ([the slope route by computation](../../negative-results/period-two/slope-by-computation.md)).
Without a law of the free bits the slope hypothesis is false, so the route needs the law: the bound from $2s_1$ fails
at every depth $k \ge 3$ other than 6, and the bound for every window at every depth $k \ge 2$.

## Statement

A column $y$ ($y(t)$ the cell at depth 1 and time $t$ of a zero-boundary left half) has the sideways columns of the
kit's `recon`: $\mathrm{col}_0 = 0$, $\mathrm{col}_1 = y$ and
$\mathrm{col}_{j+1}(t) = \mathrm{col}_j(t + 1) \oplus (\mathrm{col}_j(t) \lor \mathrm{col}_{j-1}(t))$, the history that
$y$ rebuilds beside the white wall. A law $P(g, s)$ is a property of a sequence $g$ at the step $s$. The column $y$ is
in the class of $P$ from the double step $s_1$ (`ClassCol`) when $y(2s) = 1$ for $s \ge s_1$, $y(2s_1 + 1) = 0$, and
$P(\bar g, s)$ for $s \ge s_1$, where $\bar g(s) = 1 - y(2s + 1)$ is the complement of the free bits. Then

- `FirstRunBound P k R`: for every column of the class of $P$ from any $s_1$,
  $\mathrm{col}_k(2s_1 + i) = 1$ for some $i < R$;
- `ZeroRunBound P k R`: the same in every window $[a, a + R)$ with $a \ge 2s_1$;
- `FirstSlope P`, the slope hypothesis: for every $C$ there are $k$ and $R$ with $C + R \le k$ and
  `FirstRunBound P k R`; `Slope P` is the same with `ZeroRunBound`;
- `Q01Class P`: no finitely supported start $L$ of the zero-boundary left half that is black at depth 1 at the even
  times (the kit's `InX`) has $P(\bar g_L, s)$ for every $s$ from some $s_0$ on, where
  $\bar g_L(s) = 1 - $ `zrow L (2 s + 1) 1`.

If $L_k^0$ is the longest white run of $\mathrm{col}_k$ from $2s_1$ over the class, `FirstRunBound P k R` holds exactly
for $R > L_k^0$, so `FirstSlope P` says that $k - L_k^0$ is unbounded. The theorems:

1. `GapSlope.Q01Class_of_firstSlope`: `FirstSlope P` implies `Q01Class P`, for every law $P$.
2. `GapSlope.Q01Gap_of_firstSlope` and `GapSlope.Q01TwoWords_of_firstSlope`: the instances $P$ = `GapOK` and
   $P$ = `TwoWordsOK`, whose `Q01Class` is kit main's `Q01Gap` and `Q01TwoWords` by definition (`Q01Class_gap`,
   `Q01Class_twoWords`).
3. `GapSlope.CQ01Empty_of_firstSlope`: `FirstSlope GapOK` and `GapOK (u ∅) s` for every $s \ge 146$ imply
   `CQ01Empty`. `GapSlope.CQ01Empty_of_twoWordsSlope`: the same with `TwoWordsOK` and $s \ge 156$.
4. `GapSlope.regeneration`: if `FirstRunBound P k R₀`, $u_R(s_1) = 1$, $P(u_R, s)$ for $s \ge s_1$ and
   $d + 2s_1 + R_0 \le k$, then $\Psi(R)$ has a black cell at some depth $j$ with $d < j < k + 2s_1 + R_0$, for every
   right half $R$ (the kit's `Psi R`, whose free bits are the complement of `u R`).
5. `GapSlope.firstSlope_of_linear`: if $p < q$ and `FirstRunBound P k (p k / q + β)` for every $k \ge k_0$ (integer
   division), then `FirstSlope P`. Column 0 is white, so no bound holds at depth 0 for a class with a column
   (`not_firstRunBound_zero`), and the hypothesis can hold only with $k_0 \ge 1$.
6. `GapSlope.Q01Class_free_iff`: for the law `Free` that asks nothing, `Q01Class Free` is the kit's `Q01`.
   `GapSlope.not_zeroRunBound_free`: `ZeroRunBound Free k R` is false for every $k \ge 2$ and every $R$.
   `GapSlope.not_firstRunBound_free`: `FirstRunBound Free k R` is false for every $k \ge 3$ other than 6 and every
   $R$, so `GapSlope.not_firstSlope_free`: `FirstSlope Free` is false. At the depths 1 and 2 the bound 1 holds for
   every law (`firstRunBound_one`, `firstRunBound_two`).

## Argument

1. **The light cone.** If $L$ is white beyond depth $W$, its history is white at depth $k$ and time $t$ whenever
   $W + t < k$ (the kit's `zrow_fin`), and depth $k$ of the history is $\mathrm{col}_k$ of its own column $-1$ (the
   kit's `history_eq_recon`). So $\mathrm{col}_k(t) = 0$ for $t < k - W$.
2. **The reduction.** Let $L$ have width $W$, be black at depth 1 at the even times, and have $P(\bar g_L, s)$ for
   $s \ge s_0$. If its free bits are black at every step from $s_0$ on, they are eventually periodic, which the kit's
   `free_not_eventuallyPeriodic` (Jen's theorem) excludes. Otherwise some $s_1 \ge s_0$ has a white free bit, and the
   column of $L$ is in the class of $P$ from $s_1$. The slope hypothesis with $C = W + 2s_1$ gives $k$ and $R$ with
   $W + 2s_1 + R \le k$ and a black cell of $\mathrm{col}_k$ at $2s_1 + i$ for some $i < R$; but
   $2s_1 + i < k - W$, so step 1 makes that cell white.
3. **`CQ01Empty`.** $\Psi(R)$ is black at depth 1 at the even times (`Psi_inX`), and its free bits are the complement
   of $u_R$ (`Psi_free`), so $\bar g_{\Psi(R)} = u_R$ (`free_compl_eq`). If $u_R$ satisfies the law from some step on,
   step 2 says that $\Psi(R)$ is not finitely supported (`not_finSupp_Psi_of_firstSlope`); for $R = \emptyset$ that is
   `CQ01Empty`.
4. **Regeneration.** Suppose $\Psi(R)$ is white at every depth in $(d, k + 2s_1 + R_0)$, and cut it at depth $d$ (the
   kit's `truncate`). By the light cone (`zrow_light_cone`) the cut row has the same column $-1$ at every time $t$ with
   $t + 2 \le k + 2s_1 + R_0$, which covers the times that $\mathrm{col}_k$ reads at $2s_1 + i$ for $i < R_0$ (the
   kit's `recon_local`). The column of $\Psi(R)$ is in the class of $P$ from $s_1$, so the bound gives a black cell of
   $\mathrm{col}_k$ at some $2s_1 + i$, $i < R_0$; the cut row has width $d$ and $d + 2s_1 + i < k$, so step 1 makes
   that cell white.
5. **Linear bounds.** At the depth $k = q(C + \beta + k_0)$, which is at least $k_0$, the bound is
   $R = p(C + \beta + k_0) + \beta$, and $C + R \le (p + 1)(C + \beta + k_0) \le q(C + \beta + k_0) = k$.
   $\mathrm{col}_0$ is white, so no column of the class has a black cell there. $\mathrm{col}_1$ is $y$ itself, black
   at $2s_1$, and $\mathrm{col}_2(2s_1) = y(2s_1 + 1) \oplus y(2s_1) = 1$.
6. **Without a law.** The alternating column $1, 0, 1, 0, \dots$ is in the class of `Free` from 0, and its
   $\mathrm{col}_{j+2}$ is constant, black exactly when $j$ is even (`recon_alt`), so for odd $k \ge 3$ its column $k$
   is white at every time. The column white at time 1 and black at every other time is in the class from 0 too, and
   from time 2 on its columns are those of the all-black column (`recon_local`), which rebuilds the stripe, white at
   every even depth (`recon_allBlack`). So for even $k$ its column $k$ is white at every time from 2 on, which with
   the alternating column refutes the window form at every $k \ge 2$. For the times 0 and 1, let $a_j$ and $b_j$ be
   its column $j$ there. Column $j + 1$ at time 2 is the stripe, so the recursion reads
   $b_{j+2} = \mathrm{stripe}(j + 1) \oplus (b_{j+1} \lor b_j)$ and $a_{j+2} = b_{j+1} \oplus (a_{j+1} \lor a_j)$.
   By evaluation $(a_7, b_7) = (1, 1)$ and $(a_8, b_8) = (0, 0)$, and from $(1, 1)$ at an odd depth $j$ the recursion
   gives $(0, 0)$ at $j + 1$, because $\mathrm{stripe}(j) = 1$, and $(1, 1)$ again at $j + 2$, because
   $\mathrm{stripe}(j + 1) = 0$ (`recon_oneWhite_start`). With $(a_4, b_4) = (0, 0)$, column $k$ of this column is
   white at every time for $k = 4$ and every even $k \ge 8$ (`recon_oneWhite_white`), which with the alternating
   column refutes the first-run form at every $k \ge 3$ other than 6. The slope hypothesis with $C = 7$ asks for a
   bound at some depth $k \ge 7$, so it is false. `Q01Class Free` and `Q01` differ only in the trivially true
   "$P$ from some step on".

So a bound of the slope kind holds only through the law of the free bits. Without a law the computed $L_k^0$ is 0 at
$k = 2$, 1 at $k = 6$, and at least the search's cap of 1,000 at every other $k$ from 3 to 34, in agreement with steps
5 and 6 ([the white runs of the gap class](../../findings/period-two/gap-class-white-runs.md)).

The regeneration lemma turns a linear bound into linear regeneration. Suppose $L_k^0 + 1 \le \alpha k + \beta$ for
every $k \ge 1$, with $\alpha < 1$. For $d \ge 0$ take the least $k$ with $(1 - \alpha) k \ge d + 292 + \beta$. With
$R = \emptyset$, $s_1 = 146$ and kit main's `u_empty_146` and `u_empty_gaps`, which the pinned kit lacks, the lemma
puts a black cell of $\Psi(\emptyset)$ at a depth in
$(d, \frac{1 + \alpha}{1 - \alpha}(d + 292 + \beta) + 294 + \beta)$, within a constant factor of $d$. Regeneration
within a bounded distance already fails for every distance up to 24
([bounded regeneration](../../negative-results/period-two/bounded-regeneration.md)).

## In Lean

- `Rule30Open.GateTrapKit` restates `GapOK` and `Q01Gap` from kit main's `Rule30GateTrap` and `gapWord`, `Reads`,
  `TwoWordsOK` and `Q01TwoWords` from its `Rule30GateTrapWords`, verbatim from commit 319ab7f, because the pinned kit
  has none of them.
- `Law`, `ClassCol`, `FirstRunBound`, `ZeroRunBound`, `FirstSlope`, `Slope` and `Q01Class` are the definitions above;
  `Q01Class_gap` and `Q01Class_twoWords` hold by `rfl`. `firstRunBound_of_zeroRunBound` and `firstSlope_of_slope`
  compare the two forms.
- `Q01Class_of_firstSlope` is steps 1 and 2; `Q01Gap_of_firstSlope` and `Q01TwoWords_of_firstSlope` are its instances.
- `free_compl_eq`, `not_finSupp_Psi_of_firstSlope`, `CQ01Empty_of_firstSlope` and `CQ01Empty_of_twoWordsSlope` are
  step 3, `regeneration` step 4, and `firstSlope_of_linear`, `not_firstRunBound_zero`, `firstRunBound_one` and
  `firstRunBound_two` step 5.
- `Free`, `Q01Class_free_iff`, `recon_allBlack`, `altY`, `recon_alt`, `classCol_altY`, `oneWhite`,
  `classCol_oneWhite`, `recon_oneWhite`, `recon_oneWhite_start`, `recon_oneWhite_white`, `not_zeroRunBound_free`,
  `not_slope_free`, `not_firstRunBound_free_odd`, `not_firstRunBound_free` and `not_firstSlope_free` are step 6. The
  base of `recon_oneWhite_start` and the case $k = 4$ are checked by `decide`. `recon_allBlack` has the statement of
  kit main's `Rule30WallCutThresholds.recon_all_true`, which the pinned kit lacks. `gapCol_example` shows that the gap
  class is not empty: the column whose complement of the free bits is $(100)^\infty$ is in it from 0.
- The module has no data. `lake env lean` checks it in 1.7 to 1.8 s of CPU time (1.9 to 4.4 s of wall time on a
  shared machine with a load average of 9 to 14) with a peak of 329 to 331 MB of resident memory, and
  `lake build Rule30Open.PeriodTwo.GapSlope` builds it in 2.5 to 4.7 s of wall time with a peak of 341 MB.

## Relation to the kit

The pinned kit has the sideways reconstruction (`Rule30ZeroBoundary.recon`, `history_eq_recon`, `recon_local`), the
light cone (`zrow_fin`, `zrow_light_cone`, `truncate`), Jen's theorem for constrained starts
(`free_not_eventuallyPeriodic`), `Q01`, and the candidate row with its milestone (`Rule30PeriodTwoSideways.Psi`, `u`,
`Psi_free`, `CQ01Empty`). It has neither `GapOK` nor `Q01Gap`. The kit's main branch at commit 319ab7f defines them
([`Rule30GateTrap`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/319ab7fbc6dde2f040eff6326cf502667d0fad3f/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean),
[`Rule30GateTrapWords`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/319ab7fbc6dde2f040eff6326cf502667d0fad3f/lean/Ruliology/CellularAutomata/Rule30GateTrapWords.lean)),
proves `CQ01Empty_of_Q01Gap` and `CQ01Empty_of_Q01TwoWords` through the gate trap that the white right half enters at
time 293 (`entry_empty`), proves the laws `u_empty_gaps` (from step 146) and `TwoWordsOK_of_entry` (from step 156 for
the white right half), and shows `Q01Gap` equivalent to its mass recursion
([GapMass](GapMass.md)); it leaves `Q01Gap` open. The hypothesis `hgaps` of `CQ01Empty_of_firstSlope` is the
statement of `u_empty_gaps` with `GapOK` unfolded, and the hypothesis `hwords` of `CQ01Empty_of_twoWordsSlope` is what
`TwoWordsOK_of_entry` gives for the white right half with `entry_empty`; both are hypotheses here because this
repository builds against the pinned kit. This module adds a sufficient condition for `Q01Gap`, stated through the
kit's own reconstruction, to the kit's chain of reductions of `CQ01Empty`, and shows that the condition needs a law of
the free bits. Neither part of the pinned kit, and not kit main at commit 55fc21d, has the reduction, the regeneration
lemma or the results without a law.
