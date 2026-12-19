---
title: No increment bound below 16 holds for the horizon of the recursion on black cells for Q01, and the excess that bounds the increments grows to 46 at twenty black cells
category: period-two
problems: [1]
status: negative
kind: refuted
evidence: [computations/horizon_steps.py, computations/horizon_steps.c]
---

# No increment bound below 16 holds for the horizon of the recursion on black cells for Q01, and the excess that bounds the increments grows to 46 at twenty black cells

[FewBlack](../../Rule30Open/PeriodTwo/FewBlack.md) proves the kit's `Q01` for every start of the zero-boundary left
half with at most twelve black cells by a tree, and [GapMass](../../Rule30Open/PeriodTwo/GapMass.md) proves the gap
form, `NoMass 40 116` of the kit's main branch, by the same kind of tree. Each tree gives a horizon $H(M)$: every start
with at most $M$ black cells has a white cell at depth 1 at some even step below $H(M)$ (for the gap form, the
acceptor of the kit's main branch rejects one of the first $H(M)$ symbols of its trace). $H(M)$ is finite for every
$M$ exactly when `Q01` holds for every start with finitely many black cells, which by the kit's reduction excludes an
eventual period two of the center column.

An increment bound, $H(M + 1) \le H(M) + c$ for a fixed $c$, would make every $H(M)$ finite. On the kit's main branch
at commit 319ab7f,
[`Rule30ZeroCoastBridge`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/319ab7fbc6dde2f040eff6326cf502667d0fad3f/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean)
states the gap form as a step with no bound on its size, `UniformNoMassStep` (from `NoMass M K` follows
`NoMass (M + 1) B` for some $B$), and proves it equivalent to `MassDiverges` (`massDiverges_iff_uniform_noMass_step`).
This entry asks how large the increments $H(M + 1) - H(M)$ are, and whether the shape of the tree bounds them.

**Terms.** A start is packed into $y$, bit $k - 1$ being depth $k$, and one step is
$F(y) = (y \gg 1) \oplus (y \lor (y \ll 1))$, the kit's `pstep`. The trace $c_0, c_1, \dots$ of $y$ is bit 0 of
$y, F(y), F^2(y), \dots$, the cell at depth 1. Bit $j$ of $F(y)$ is $y_{j+1} \oplus (y_j \lor y_{j-1})$, so by
induction $c_t = y_t \oplus g_t(y_0, \dots, y_{t-1})$ for a function $g_t$: seed prefixes and trace prefixes of the
same length correspond one to one. A **K-prefix** is a seed prefix $y_0 \dots y_{n-1}$ whose trace is black at every
even step below $n$; there are $2^{\lfloor n/2 \rfloor}$ of length $n$. Let $d(y)$ be the first white even step of the
start $y$, $m(n)$ the least number of black cells of a K-prefix of length $n$, and $P_n(M)$ the number of K-prefixes
of length $n$ with $M$ black cells. FewBlack's tree has the root 0, with $\nu(0) = 0$, and the children of a node $y$
whose black cells lie below bit $\nu(y)$ are $y + 2^b$ for $\nu(y) \le b \le d(y)$, with $\nu(y + 2^b) = b + 1$.
Every start with at most $M$ black cells dies at the same step as a node with at most $M$ black cells, so
$H(M) - 1$ is the largest $d(y)$ over those nodes. $N(M)$ is the number of nodes with $M$ black cells. The
**excess** of a node $y$ with top bit $b$ is $e(y) = d(y) - b - 1$, and $E(M)$ is the largest excess over the nodes
with $M$ black cells.

## What was done

`horizon_steps.c` walks FewBlack's tree depth first to $M = 20$, recording $H(M)$, $N(M)$ and the excess of every
node, and GapMass's tree to $M = 75$. The tests check the trees against `few_black.horizons` to $M = 12$ and
`gap_mass.horizons` to $M = 30$, and the excess of every node with at most ten black cells against the tree of
`few_black.tree_nodes`. It also enumerates every seed prefix of the language `GE2` of the kit's main branch to length
140, which the tests check to length 40 against a transcription of the kit's `GValid`, `E2Run` and `delta`.

Four elementary statements relate the increments to the K-prefixes and the excess. The tests check the first three on
small cases (the K-prefixes enumerated in Python to length 24, and the excess bound to $M = 14$) and the fourth on 400
starts.

1. **Fewest black cells.** $H(M) - 1 = \max\{n : m(n) \le M\}$, and $m(n) \le m(n + 1) \le m(n) + 1$. So
   $H(M + 1) - H(M)$ is the number of lengths $n$ with $m(n) = M + 1$.

   *Proof.* A start $y$ with at most $M$ black cells gives the K-prefix $y_0 \dots y_{d(y) - 1}$, with at most $M$
   black cells. Conversely a K-prefix of length $n$ with at most $M$ black cells, taken as a start with every deeper
   cell white, has the same trace below $n$, so $d \ge n$. A truncated K-prefix is a K-prefix with no more black cells,
   so $m$ does not decrease, and the lengths with $m(n) \le M$ are the $n \le H(M) - 1$. A K-prefix of length $n$
   extends by a white cell when $n$ is odd and by the forced cell $y_n = 1 \oplus g_n$ when $n$ is even, so
   $m(n + 1) \le m(n) + 1$. $\square$
2. **Tree identity.** $N(M + 1) = \sum_n P_n(M)$.

   *Proof.* The nodes with $M + 1$ black cells are the pairs of a node $y$ with $M$ black cells and a bit $b$ with
   $\nu(y) \le b \le d(y)$. The pair gives the K-prefix $y_0 \dots y_{b-1}$ of length $b$ with $M$ black cells.
   Conversely, let a K-prefix $p$ of length $n$ have its black cells at the bits $b_1 < \dots < b_M$, and let $p_j$ be
   its truncation to the first $j$ of them. Then $p_j$ agrees with $p$ below $b_{j+1} < n$, so
   $d(p_j) \ge b_{j+1}$, and the $p_j$ are a path from the root: $p$ is a node with $\nu(p) \le n \le d(p)$.
   $\square$
3. **Excess bound.** $H(M + 1) \le H(M) + 1 + E(M + 1)$.

   *Proof.* The nodes with at most $M$ black cells have $d \le H(M) - 1$. A node $y$ with $M + 1$ black cells and top
   bit $b$ is a child of $y - 2^b$, so $b \le d(y - 2^b) \le H(M) - 1$ and
   $d(y) = b + 1 + e(y) \le H(M) + E(M + 1)$. $\square$

   **An automaton.** Every deterministic automaton that reads seed bits from bit 0 and accepts exactly the K-prefixes
   has at least $E(M) + 1$ accepting states, for every $M$. *Proof.* Let a node $y$ with top bit $b$ have excess
   $e \ge 0$. The words $y_0 \dots y_b 0^k$ are K-prefixes for $0 \le k \le e$, of lengths up to $d(y)$, and not for
   $k = e + 1$. If two of the states after $k = 0, \dots, e$ were equal, the zero run would cycle through accepting
   states from there on, and $k = e + 1$ would be accepted. $\square$
4. **The first deviation from the stripe.** The kit's `Rule30ZeroBoundaryStripe.first_defect_run` and
   `first_defect_hits` show that if a start agrees with the stripe (black at the odd depths) at the depths below $d$
   and differs from it at $d$, the first difference moves to depth $d - i$ after $i$ steps, and depth 1 is black
   before step $d - 1$ and white at it. So at every step the depth of the first difference, less one, is the number of
   steps to the next white cell at depth 1.

## Outcome

**The increments.** FewBlack's tree to twenty black cells:

| $M$ | $H(M)$ | $H(M) - H(M-1)$ | $E(M)$ | $N(M)$ | $N(M) / N(M-1)$ | $2 \log_2 N(M)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | | | 1 | | 0 |
| 1 | 3 | 2 | 1 | 1 | 1.0000 | 0 |
| 2 | 7 | 4 | 4 | 2 | 2.0000 | 2.0 |
| 3 | 13 | 6 | 5 | 7 | 3.5000 | 5.6 |
| 4 | 17 | 4 | 4 | 13 | 1.8571 | 7.4 |
| 5 | 19 | 2 | 9 | 27 | 2.0769 | 9.5 |
| 6 | 25 | 6 | 7 | 61 | 2.2593 | 11.9 |
| 7 | 33 | 8 | 19 | 145 | 2.3770 | 14.4 |
| 8 | 49 | 16 | 20 | 404 | 2.7862 | 17.3 |
| 9 | 55 | 6 | 20 | 958 | 2.3713 | 19.8 |
| 10 | 65 | 10 | 19 | 2,267 | 2.3664 | 22.3 |
| 11 | 73 | 8 | 26 | 5,797 | 2.5571 | 25.0 |
| 12 | 83 | 10 | 24 | 13,830 | 2.3857 | 27.5 |
| 13 | 99 | 16 | 30 | 33,096 | 2.3931 | 30.0 |
| 14 | 103 | 4 | 35 | 80,716 | 2.4388 | 32.6 |
| 15 | 109 | 6 | 35 | 194,833 | 2.4138 | 35.1 |
| 16 | 111 | 2 | 43 | 470,674 | 2.4158 | 37.7 |
| 17 | 127 | 16 | 43 | 1,138,110 | 2.4180 | 40.2 |
| 18 | 133 | 6 | 43 | 2,743,214 | 2.4103 | 42.8 |
| 19 | 139 | 6 | 40 | 6,622,871 | 2.4143 | 45.3 |
| 20 | 149 | 10 | 46 | 15,996,430 | 2.4153 | 47.9 |

The increment is 16 at $M = 8$, 13 and 17, so **no bound $H(M + 1) \le H(M) + c$ with $c < 16$ holds**. By statement
1 the increment at $M = 8$ is the run of the 16 lengths $33 \le n \le 48$ with $m(n) = 8$. In this range the
increments do not grow with $M$: none exceeds 16.

For the gap form the least horizons from $M = 49$ to 75 (GapMass lists those to 48) are 143, 148, 152, 157, 159, 162,
165, 166, 170, 176, 181, 182, 184, 186, 189, 191, 195, 198, 203, 204, 207, 212, 214, 216, 220, 223 and 226. The largest
increment to $M = 75$ is 9, from 102 to 111 at $M = 38$, and the increments are 6 or more only at $M = 4$, 23, 25, 38
and 58. The tree has 1,632,839 nodes with 75 black cells.

**The excess.** $E(M)$ grows with $M$, to 46 at $M = 20$, and from $M = 7$ on it stays within 6 of
$2 \log_2 N(M)$. The nodes with twenty black cells halve every two units of excess: the number with excess $e + 2$
over the number with excess $e$ is 0.5003, 0.4991, 0.5024, 0.4987, 0.5001 and 0.4981 for $e = 0, 2, \dots, 10$. By
statement 3 a bound $E(M) \le c'$ would give the increment bound $c = c' + 1$, but $E(M)$ is far above the
increments: at $M = 20$ statement 3 gives 47 against an increment of 10. By the automaton of statement 3, no automaton
with fewer than 47 accepting states accepts exactly the K-prefixes.

**The growth of the trees.** FewBlack's tree grows by 2.4103 to 2.4388 per black cell from $M = 14$ to 20, and the
tree of the gap form by 1.1980 to 1.2097 per black cell from $M = 66$ to 75 (1.2027 at 75).

**GE2.** `ConjS4GE2` on the kit's main branch
([`Rule30PeriodTwoQuintupleExclusions`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/319ab7fbc6dde2f040eff6326cf502667d0fad3f/lean/Ruliology/CellularAutomata/Rule30PeriodTwoQuintupleExclusions.lean))
asks that every seed $Y < 2^{2m}$, $m \ge 1$, whose trace satisfies `GE2 (tr Y) m` have at least $(2m + 2)/4$ black
cells, and `not_eventually_period_two_of_conjS4_GE2` derives from it that the center column is not eventually of
period two. `GE2` (`Rule30PeriodTwoWidth13`) asks for $c_0$ white, every odd step black, and white even steps 2 to 5
pairs of steps apart, with consecutive gaps among nine allowed pairs. Over every GE2 prefix to length 140 (119,441,467
of length 140), `ConjS4GE2` holds at every even length $n = 2m \le 140$, with equality only at $n = 2$, 14 and 34;
with $w$ the least number of black cells, $4w - n - 2 \ge 8$ from $n = 46$ on, and $w = 41$ at $n = 140$, a margin of
22.

## What it means

**Heuristics.** If every seed bit of a prefix were black with probability one half, independently (a model, not a
theorem), a trace language with $\theta^n$ words of length $n$ would have
$\sum_w P_n(w) z^w \approx \theta^n ((1 + z)/2)^n$. By statement 2, whose proof holds for the gap form too, its tree
would grow by $\theta / (2 - \theta)$ per black cell, and its least number of black cells at length $n$ would be about
$\alpha n$ with $h(\alpha) = 1 - \log_2 \theta$, $h$ the binary entropy. For the K-prefixes $\theta = \sqrt 2$, which
gives the growth $1 + \sqrt 2 = 2.41421$ and $\alpha = 0.1100$, so $H(M)$ near $9.09\,M$; for the gap form
$\theta = \sqrt\lambda$ with $\lambda^5 = \lambda^2 + 1$, which gives 1.20419 and $\alpha = 0.2927$, so a horizon
near $3.42\,M$. Both trees grow at the model's rate in the range computed. The halving of the nodes every two units of
excess fits the model too: each further even step of the zero continuation is white with probability one half. In the
model the number of nodes with excess at least $e$ is about $N(M)\,2^{-e/2}$, so $E(M)$ is about $2 \log_2 N(M)$,
linear in $M$. And the K-prefixes with the fewest black cells are the minima of a branching random walk: a run of
$\ell$ lengths with the same $m(n)$ needs such a K-prefix whose zero continuation survives $\ell$ steps, so the
longest run up to $M$, the largest increment, grows without bound but only like a logarithm of $M$. The data, with
largest increment 16 from $M = 8$ to 20, neither confirm nor refute this.

**What not to retry.** A proof of `Q01` through an increment bound needs $c \ge 16$. Bounding the increment by the
excess gives at best $c = 47$, and no bound if the excess keeps growing as the model predicts. The survivors have no
small finite generator: an automaton for the K-prefixes needs 47 accepting states already, and more as $E(M)$ grows.
Enumerating the tree, as FewBlack and GapMass do, costs a factor of about 2.4 per black cell (1.2 for the gap form).
The depth of the first deviation from the stripe is, by statement 4, one more than the time to the next white cell
at depth 1, so a potential built on it carries nothing across a white cell.

**What could get past.** A linear floor $m(n) \ge \alpha n - \beta$ with $\alpha > 0$ gives
$H(M) \le (M + \beta)/\alpha + 1$ for every $M$ by statement 1, so `Q01`, without bounding any single increment. The
model puts the best slope of such a floor near 0.110, and [FewBlackLong](../../Rule30Open/PeriodTwo/FewBlackLong.md)
shows $m(1000) \le 117$ and $m(2000) \le 232$. `ConjS4GE2` and `MassFloorGE2 q d` of the kit's main branch are floors
of this kind for GE2. For GE2 the model gives $\theta = 1.141476$ and $\alpha = 0.2486$, just below the $1/4$ of
`ConjS4GE2`, so in the model `ConjS4GE2` fails for long prefixes (a heuristic). The least number of black cells at
which the model expects one of the GE2 prefixes agrees with the computed one to within 2 up to length 44, and lies 2
to 4 below it from length 80 on (37 against 41 at length 140), so the data do not decide `ConjS4GE2`. The kit's
`not_eventually_period_two_of_massFloorGE2` accepts a floor `MassFloorGE2 q d` ($2m \le q w + d$ for a seed with $w$
black cells) of any slope $q > 0$, and a floor of slope 5 holds in the model with room, since $0.2486 > 1/5$.

## Reproduce

```bash
python -m computations.horizon_steps k 20      # FewBlack's tree to M = 20 with the excess: about 25 s
python -m computations.horizon_steps gap 75    # the tree of the gap form to M = 75: about 20 s
python -m computations.horizon_steps ge2 140   # the GE2 prefixes to length 140 and ConjS4GE2: about 50 s
python -m computations.horizon_steps coin      # the fair-coin predictions: under a second
```
