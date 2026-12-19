---
title: A late seed (R, d) acts on the a leftmost cells of the cone by a permutation of the 2(R + d + 1) cells next to the cut that does not depend on a, and for even a the first two seeds give the same centers and change the white center of exactly 2^(a/2) of the 2^a settings, so late-seed separation needs a ≤ 2 Rmax for even a ≥ 4
category: complexity
problems: [3]
status: paper
formalization: wanted
evidence: [computations/late_seed_scan.py, computations/late_seed_scan.c, tests/test_late_seed_scan.py]
---

# A late seed (R, d) acts on the a leftmost cells of the cone by a permutation of the 2(R + d + 1) cells next to the cut that does not depend on a, and for even a the first two seeds give the same centers and change the white center of exactly 2^(a/2) of the 2^a settings, so late-seed separation needs a ≤ 2 Rmax for even a ≥ 4

The setting is that of [LateSeedCut](../../Rule30Open/Complexity/LateSeedCut.md): the cone after $t$ steps is the number
$N = 2^a r + P$, $P < 2^a$ the cells $x_{-t}, \dots, x_{-t+a-1}$ and $r$ the completion; the left cells
$A_s = \mathrm{nevo}(N, s) \bmod 2^a$ follow $A_{s+1} = \mathrm{nstep}(2^a e_s + A_s) \bmod 2^a$ (`aliceStep`), driven
by the letters $e_s = \mathrm{nevo}(r, s) \bmod 4$; and the center is bit 0 of $\mathrm{nevo}(A_{T_1 + 1}, n)$, with
$T_1 = t - \lceil a/2 \rceil$ and $n = \lceil a/2 \rceil - 1$ (the horizon, `lateCen_eq`). The late seed $(R, d)$ is
$r = 2^{\mu}$ with $\mu = 2(T_1 - R) - d$; its letters are bits $2s - \mu$ and $2s - \mu + 1$ of the left-edge frame
$Z_s$, white before $s_1 = T_1 - R - d$. A *probe* is the white completion or a late seed inside the cone, and
`LateSep a Rmax t` says that the probes with $R \le R_{\max}$ give the $2^a$ settings pairwise different centers. Two
statements hold for every $a$, on paper:

1. **Locality.** Let $X_s$ and $Y_s$ be the left cells under the white completion and under the seed $(R, d)$, and
   $K = \min(a, 2(R + d + 1))$. Then $X_s = Y_s$ for $s \le s_1$, and at time $T_1 + 1$ the two agree on the low $a - K$
   bits, while the top $K$ bits of $Y_{T_1 + 1}$ are $g$ of the top $K$ bits of $X_{T_1 + 1}$, for a bijection $g$ of
   $K$-bit numbers that the letters $e_{s_1}, \dots, e_{T_1}$ determine. These letters are bits $2i - d$ and
   $2i - d + 1$ of $Z_{s_1 + i}$, so $g$ depends on $R$, $d$ and $T_1$, and not on $a$ or on the other cells.
2. **The first two seeds.** Let $a \ge 2$ be even and $T_1 \ge 1$. (i) The seeds $(0, 0)$ and $(0, 1)$ give every
   setting the same center. (ii) The seed $(0, 0)$ changes the white center of exactly $2^{a/2}$ of the $2^a$ settings.

**Corollary.** If $a \ge 4$ is even and `LateSep a Rmax t` holds, then $a \le 2R_{\max}$.
[LateSeedCount](../../Rule30Open/Complexity/LateSeedCount.md) proves $a \le 2R_{\max} + 3$ in Lean for every $a$, which
is $a \le 2R_{\max} + 2$ for even $a$; the corollary gains 2 for even $a$ and keeps the slope $1/2$.

For odd $a$ the seed $(0, 0)$ changes the white center of exactly $2^{\lceil a/2 \rceil}$ settings and the seeds
$(0, 0)$ and $(0, 1)$ differ, at every $t$ computed: $2 \le a \le 16$ at $T_1 \ge 1$, $t \le 90$ and
$400 \le t \le 407$, and $17 \le a \le 24$ at $t = 60, 400, 401$. The same computation confirms 2 for even $a$ in that
range. So in the whole range the first seed changes the center of a fraction $2^{-\lfloor a/2 \rfloor}$ of the settings,
against about one half for a probe whose effect reaches the center ([the thresholds of late
seeds](late-seed-thresholds.md)).

## Proof

**Locality.** Bit $k$ of $\mathrm{nstep}(y)$ is $y_k \oplus (y_{k+1} \lor y_{k+2})$: it reads bits $k$, $k + 1$, $k + 2$
of $y = 2^a e + x$ only. The letters of the seed vanish before $s_1$ (`seed_letter_zero`), so $X_s = Y_s$ for
$s \le s_1$. If $X_s$ and $Y_s$ agree below bit $b$, then $X_{s+1}$ and $Y_{s+1}$ agree below bit $b - 2$, whatever the
letters; from $b = a$ at $s_1$ this gives agreement below $a - 2(s - s_1)$, and below $a - K$ at
$T_1 + 1 = s_1 + R + d + 1$. The bits from $a - K$ up of a step read only bits from $a - K$ up and the letter, so the
top $K$ bits run on their own: they follow $u \mapsto \mathrm{nstep}(2^K e + u) \bmod 2^K$, the same frozen-boundary
step on $K$ cells. Each such step is a bijection, since bit $k$ of the result is $u_k$ changed by a function of the bits
above $k$ and the letter (`nstep_inj`). With $F_e$ that step, the top $K$ bits are $U$ under the white completion and
$F_{e_{T_1}} \circ \dots \circ F_{e_{s_1}} \circ F_0^{-(T_1 + 1 - s_1)}(U)$ under the seed, where $U$ is the top of
$X_{T_1 + 1}$: this is $g$. With $s = s_1 + i$, $2s - \mu = 2i - d$
([LateSeedCut](../../Rule30Open/Complexity/LateSeedCut.md), step 3). $\square$

So a seed changes the center of a setting only if the change that $g$ makes in the $K$ cells next to the cut reaches bit
0 in the last $n$ steps. The center reads bits $0$ to $2n$ of $A_{T_1+1}$, all but at most the top one, and a change
moves down at most two bits per step, so locality does not exclude any seed by itself; it says where a seed acts and
that its action is the same for every $a$.

**The first two seeds.** Let $f_m(Z)$ be bit 0 of $\mathrm{nevo}(Z, m)$, which reads bits $0$ to $2m$ of $Z$.

- *L1.* Let $Z'$ and $Z$ agree below bit $2m$ and differ at bit $2m$. For $\tau < m$ let $w_\tau$ be bit
  $2(m - \tau) - 1$ of $\mathrm{nevo}(Z, \tau)$. Then $f_m(Z') \ne f_m(Z)$ exactly when $w_\tau = 0$ for every
  $\tau < m$. By induction on $m$: for $m = 0$ the bit read is the one that differs. For $m \ge 1$,
  $f_m = f_{m-1} \circ \mathrm{nstep}$; the two images agree below bit $2m - 2$, and at bit $2m - 2$ they are
  $Z_{2m-2} \oplus (Z_{2m-1} \lor Z_{2m})$ and $Z_{2m-2} \oplus (Z_{2m-1} \lor \lnot Z_{2m})$, equal when
  $w_0 = Z_{2m-1} = 1$ and different when $w_0 = 0$. In the first case the images agree on every bit that $f_{m-1}$
  reads; in the second they satisfy the hypothesis for $m - 1$, and the witnesses of $\mathrm{nstep}(Z)$ for $m - 1$ are
  $w_1, \dots, w_{m-1}$.
- *L2.* Let $Z'$ and $Z$ agree on bits $0$ to $2m - 2$ and at bit $2m$, where both are 1. Then $f_m(Z') = f_m(Z)$. By
  induction on $m$: for $m = 0$ bit 0 agrees. For $m \ge 1$ the images under $\mathrm{nstep}$ agree below bit $2m - 3$;
  at bit $2m - 2$ both are $Z_{2m-2} \oplus 1$; at bit $2m - 3$ they read $Z_{2m-1}$ and $Z'_{2m-1}$ through
  $Z_{2m-2} \lor Z_{2m-1}$, and so can differ only when $Z_{2m-2} = 0$, and then bit $2m - 2$ of both images is 1. So
  the images agree on bits $0$ to $2(m - 1)$, or satisfy the hypothesis for $m - 1$.

Let $Y = X_{T_1}$, the white left cells at $T_1$, with $n = a/2 - 1$, so $2n = a - 2$. Bits 0 and 1 of $Z_s$ are 1 for
$s \ge 1$ and bit 0 of $Z_0$ is 1 (the left edge of the single cell and the cell next to it). The seed $(0, 0)$ has
$\mu = 2T_1$: its letters vanish before $T_1$, and $e_{T_1}$ has low bit 1. The seed $(0, 1)$ has $\mu = 2T_1 - 1$:
$e_{T_1 - 1} = 2$, which flips bit $a - 1$ and nothing else, and $e_{T_1}$ has low bit 1, bit 1 of $Z_{T_1}$. A letter
with low bit 1 sets the or that enters bit $a - 1$ and the one that enters bit $a - 2$, so its other bit does not
matter, and letters after $T_1$ do not reach the center. The three left cells at $T_1 + 1$ agree below bit $a - 3$, and
on bits $a - 1$, $a - 2$, $a - 3$ are:

| probe | bit $a - 1$ | bit $a - 2$ | bit $a - 3$ |
|---|---|---|---|
| white | $Y_{a-1}$ | $Y_{a-2} \oplus Y_{a-1}$ | $Y_{a-3} \oplus (Y_{a-2} \lor Y_{a-1})$ |
| $(0, 0)$ | $\lnot Y_{a-1}$ | $\lnot Y_{a-2}$ | $Y_{a-3} \oplus (Y_{a-2} \lor Y_{a-1})$ |
| $(0, 1)$ | $Y_{a-1}$ | $\lnot Y_{a-2}$ | $Y_{a-3} \oplus (Y_{a-2} \lor \lnot Y_{a-1})$ |

The center is $f_n$ of these cells, and $f_n$ does not read bit $a - 1$.

(i) The cells of $(0, 0)$ and $(0, 1)$ agree on bits $0$ to $a - 4$ and at bit $a - 2 = 2n$. At bit $a - 3$ they differ
only when $Y_{a-2} = 0$, and then bit $2n$ is 1 in both, so L2 applies (for $a = 2$ they agree on bit 0, all that $f_0$
reads).

(ii) The white cells $X = X_{T_1 + 1}$ and those of $(0, 0)$ agree on bits $0$ to $2n - 1$, and at bit $2n$ they differ
exactly when $Y_{a-1} = 0$, that is $X_{a-1} = 0$. When they agree there, the centers agree; when they differ, L1 says
the centers differ exactly when every witness $w_\tau$ of $X$ vanishes. White runs are bijections of the $a$-bit numbers
(`nevo_inj`), so $X$ takes each of the $2^a$ values once, and the count is the number of $X$ with $X_{a-1} = 0$ and
$w_0 = \dots = w_{n-1} = 0$. Bit $j$ of $\mathrm{nevo}(X, \tau)$ is $X_j$ changed by a function of the bits of $X$ above
$j$, so $w_\tau$ is $X_{2(n - \tau) - 1}$ changed by a function of the higher bits. The conditions fix the odd bits
$X_{a-1}, X_{a-3}, \dots, X_1$ one after another from the top, given the even bits, so for each of the
$2^{n+1} = 2^{a/2}$ choices of the even bits exactly one setting qualifies. $\square$

**Corollary.** Let $a \ge 4$ be even and `LateSep a Rmax t`. By `lateSep_time` of LateSeedCount, $a \le 2T_1 + 2$, so
$T_1 \ge 1$. On the $2^a - 2^{a/2}$ settings where $(0, 0)$ gives the white center, $(0, 0)$ and $(0, 1)$ give it too,
by (i) and (ii), so their answers to all probes are determined by the white probe and the at most $2R_{\max}$ seeds with
$R \ge 1$, and they must be pairwise different: $2^a - 2^{a/2} \le 2^{2R_{\max} + 1}$. If $R_{\max} \ge 1$ and
$a \ge 2R_{\max} + 2$, the left side is at least $2^{2R_{\max} + 2} - 2^{R_{\max} + 1}$, more than $2^{2R_{\max} + 1}$;
if $R_{\max} = 0$, `lateSep_count` gives $a \le 3$. So $a \le 2R_{\max} + 1$, and $a \le 2R_{\max}$ since $a$ is even.
$\square$

## What it means

Locality makes a seed a permutation of the cells next to the cut, read from the left edge of the single cell; how far
its effect travels toward $x_{-t}$ in the remaining $\lceil a/2 \rceil - 1$ steps decides whether it helps. The first
seed is a light-like probe: its change must run down the whole cone at the speed of light, and it changes the center of
only $2^{\lceil a/2 \rceil}$ settings (proved for even $a$, computed for odd $a$). The count bounds of LateSeedCount and
the corollary are linear with slope $1/2$, while the thresholds computed grow with slope about $1.3$ ([the thresholds of
late seeds](late-seed-thresholds.md)); [the uniform late seeds](../../negative-results/complexity/late-seed-uniform.md)
says why the gap between the two is not closed by these tools. Flipping $x_{-t}$ alone flips the center under every
completion (left permutivity; route 2 of [the exponential
width](../../negative-results/complexity/exponential-left-width.md)), so the classes of settings that the probes leave
together come in pairs, a class and its image under that flip.

## Reproduce

```bash
python -m computations.late_seed_scan first 2 16 --times 2-90,400-407   # (0,0) against white and (0,1): 1399 cases
python -m computations.late_seed_scan first 17 24 --times 60,400-401    # a = 17 .. 24 at three values of t
```

Each line gives, for one $a$, the numbers of settings whose center the seed $(0, 0)$ changes over the values of $t$ (one
number, $2^{\lceil a/2 \rceil}$, for every $a$) and whether $(0, 0)$ and $(0, 1)$ give the same centers (for even $a$
only). Both commands take seconds.
