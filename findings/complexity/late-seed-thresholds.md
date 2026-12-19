---
title: For 10 ≤ a ≤ 22 the late seeds separate the 2^a settings of the a leftmost cells of the cone at every t from t_A(a) between 1.70a and 1.85a on, with seeds up to R_a between 1.29a and 1.55a, and the level they need at every large t is between 1.28a and 1.35a for 19 ≤ a ≤ 26
category: complexity
problems: [3]
status: computed
formalization: partial
evidence: [computations/late_seed_scan.py, computations/late_seed_scan.c, tests/test_late_seed_scan.py]
---

# For 10 ≤ a ≤ 22 the late seeds separate the 2^a settings of the a leftmost cells of the cone at every t from t_A(a) between 1.70a and 1.85a on, with seeds up to R_a between 1.29a and 1.55a, and the level they need at every large t is between 1.28a and 1.35a for 19 ≤ a ≤ 26

[LateSeedCut](../../Rule30Open/Complexity/LateSeedCut.md) calls $t$ *separated* with seeds up to $R_{\max}$
(`LateSep a Rmax t`) when the white completion and the late seeds $(R, d)$, the completions white except a black cell at
$t - (a \bmod 2) - 2R - d$ with $R \le R_{\max}$, $d \in \{0, 1\}$ and $R + d + \lceil a/2 \rceil \le t$, give the $2^a$
settings of the cells $x_{-t}, \dots, x_{-t+a-1}$ pairwise different centers after $t$ steps. For each $a$:

- $t_A(a)$ is the least $t_0$ such that every $t \ge t_0$ is separated with some $R_{\max}$ (`lateStart` of
  LateSeedCut);
- $R_a$ is the largest, over $t \ge t_A(a)$, of the least $R_{\max}$ that separates $t$ (`lateR`);
- $R^*(a)$ is the largest least $R_{\max}$ over $t = 400, \dots, 407$, which is the least cap that separates every
  $t \ge 400$.

Computed exactly, over all $2^a$ settings, for $2 \le a \le 22$ and, for $R^*$, $2 \le a \le 26$. The column $T_1 - R$
gives the least $R_{\max}$ at $t = t_A(a)$ below $T_1 = t_A(a) - \lceil a/2 \rceil$, the largest $R$ in the cone there;
$t_0(R_a)$ is the time from which separation repeats with period 8 (Method).

| $a$ | $t_A(a)$ | $R_a$ | $R^*(a)$ | $R_a/a$ | $t_A(a)/a$ | $T_1 - R$ at $t_A(a)$ | first $t$ with $R_a$ | $t_0(R_a)$ |
|---|---|---|---|---|---|---|---|---|
| 2 | 3 | 0 | 0 | 0.00 | 1.50 | 2 | 3 | 4 |
| 3 | 4 | 1 | 1 | 0.33 | 1.33 | 1 | 4 | 6 |
| 4 | 6 | 3 | 3 | 0.75 | 1.50 | 2 | 7 | 8 |
| 5 | 7 | 4 | 4 | 0.80 | 1.40 | 0 | 7 | 14 |
| 6 | 10 | 7 | 7 | 1.17 | 1.67 | 2 | 15 | 27 |
| 7 | 12 | 7 | 7 | 1.00 | 1.71 | 2 | 15 | 28 |
| 8 | 14 | 8 | 8 | 1.00 | 1.75 | 3 | 16 | 33 |
| 9 | 17 | 11 | 10 | 1.22 | 1.89 | 3 | 22 | 44 |
| 10 | 17 | 14 | 14 | 1.40 | 1.70 | 1 | 23 | 53 |
| 11 | 19 | 17 | 14 | 1.55 | 1.73 | 2 | 35 | 70 |
| 12 | 21 | 18 | 15 | 1.50 | 1.75 | 1 | 35 | 73 |
| 13 | 24 | 17 | 16 | 1.31 | 1.85 | 1 | 26 | 71 |
| 14 | 24 | 20 | 19 | 1.43 | 1.71 | 1 | 56 | 85 |
| 15 | 26 | 21 | 21 | 1.40 | 1.73 | 1 | 64 | 91 |
| 16 | 28 | 21 | 21 | 1.31 | 1.75 | 1 | 39 | 91 |
| 17 | 31 | 22 | 21 | 1.29 | 1.82 | 1 | 41 | 96 |
| 18 | 32 | 25 | 23 | 1.39 | 1.78 | 1 | 40 | 111 |
| 19 | 35 | 25 | 25 | 1.32 | 1.84 | 2 | 40 | 112 |
| 20 | 36 | 27 | 27 | 1.35 | 1.80 | 2 | 46 | 120 |
| 21 | 37 | 29 | 28 | 1.38 | 1.76 | 1 | 44 | 127 |
| 22 | 39 | 31 | 29 | 1.41 | 1.77 | 1 | 54 | 134 |
| 23 | | | 30 | | | | | |
| 24 | | | 32 | | | | | |
| 25 | | | 32 | | | | | |
| 26 | | | 35 | | | | | |

For $a \le 13$ the thresholds are `lateStart`, `lateR`, `lateStartWide` and `lateRWide` of LateSeedCut and
[LateSeedCutWide](../../Rule30Open/Complexity/LateSeedCutWide.md), and for $a = 14$ those of
[LateSeedCut14](../../Rule30Open/Complexity/LateSeedCut14.md); these modules prove separation from $t_A(a)$ on with
seeds up to $R_a$ in Lean, and the rest of the table is computed. The three quantities grow linearly in the range:
$t_A(a)/a$ is between 1.70 and 1.85 and $R_a/a$ between 1.29 and 1.55 for $10 \le a \le 22$, and $R^*(a)/a$ between 1.28
and 1.35 for $19 \le a \le 26$. In the whole range $R_a \le \lfloor 3a/2 \rfloor + 1$, with equality only at
$R_{11} = 17$, and $t_A(a) \le 2a$, so the constant $c = 1.6$ of the uniform version in LateSeedCut holds to $a = 22$.
[LateSeedCount](../../Rule30Open/Complexity/LateSeedCount.md) proves in Lean, for every $a$, that separation needs
$a \le 2R_{\max} + 3$ and $a \le t + 1$: slopes $1/2$ and $1$, against about $1.3$ and $1.75$ here.

Two regularities hold in the whole range. $R_a$ exceeds $R^*(a)$ for $a = 9, 11, 12, 13, 14, 17, 18, 21, 22$: the most
demanding $t$ is then a transient one, between $t_A(a)$ and the onset of the period. And for $10 \le a \le 22$ the least
$R_{\max}$ at $t = t_A(a)$ is $T_1 - 1$ or $T_1 - 2$: separation starts as soon as the cone holds nearly all the seeds
it will need, so the threshold in $t$ is the threshold in $R$ seen from the cone.

## Method

`computations/late_seed_scan.c` runs, for one $t$, the $a$ left cells of all $2^a$ settings at once, as $a$ words of
$2^a$ bits, from the time $\max(0, T_1 - R_{\max} - 1)$ before which every probe is white next to the cut (the white run
up to there is a bijection of the settings, step 7 of LateSeedCut). Each probe feeds its letters, bits $2s - \mu$ and
$2s - \mu + 1$ of the single cell's left-edge frame $Z_s$, for $\mu = 2(T_1 - R) - d$, and after the horizon its column
of centers refines the partition of the settings, exactly; the least $R_{\max}$ is the first level at which every class
is a single setting. The program has one thread.

**Every $t$ from finitely many.** Let $s_0(J)$ be the time from which the low $J$ bits of $Z_s$ repeat with a period
dividing 8 (`late_seed_cut.edge_period`), and $t_0(R) = s_0(2R + 3) + R + 1 + \lceil a/2 \rceil$. From $t_0(R)$ on,
`lateCen_shift` of LateSeedCut is an identity for every setting with period 8, and $P \mapsto \mathrm{nevo}(P, 8)$ is a
bijection of the settings, so separation with seeds up to $R$ holds at $t + 8$ exactly when it holds at $t$, and so does
its failure. The scans reach $t = 120$ for $a \le 13$, 200 for $14 \le a \le 18$ and 190 for $19 \le a \le 22$, past
$t_0(R_a) + 7$ in every case: the separation at every later $t$ follows with seeds up to $R_a$, the failures below
$t_A(a)$ are scanned, and $t_A(a)$ and $R_a$ are exact. For the same reason the eight values at $t = 400, \dots, 407$,
past $t_0(R^*(a))$ for every $a \le 26$, give the least level at every $t \ge 400$.

The tests check the program against plain runs of the cone in Python for $a \le 7$, the thresholds for $a \le 6$ against
LateSeedCut, and the counts of single probes against plain columns.

## How the probes act

For each probe, in the order $(0, 0), (0, 1), (1, 0), \dots$, the *flip* is the number of settings whose center differs
from the white center (`info`, at $t = 400$). The first seed flips exactly $2^{\lceil a/2 \rceil}$ settings, a fraction
$2^{-\lfloor a/2 \rfloor}$ (proved for even $a$ in [the action of a late seed](late-seed-probes.md), computed for odd
$a$), and the flips rise to about half the settings. Call the *ramp* the first level $R + d/2$ whose flip reaches a
quarter of the settings:

| $a$ | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 24 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| ramp | 1 | 0.5 | 2 | 1.5 | 2 | 2.5 | 3 | 2.5 | 4 | 3.5 | 4 | 4 | 5 | 5 | 5.5 | 6 |
| $R^*(a) - a - \text{ramp}$ | $-1$ | 0.5 | 2 | 1.5 | 1 | 0.5 | 2 | 3.5 | 1 | 0.5 | 1 | 2 | 2 | 2 | 1.5 | 2 |

So the ramp is about $a/4$, and $R^*(a)$ is $a$ more levels: from the ramp on, each probe lowers $\log_2$ of the number
of colliding pairs by MEANDROP on average, and the pairs left by the white completion number about $2^{2a - 2}$.

*Heuristic.* In random rows the left end of the damage of one flipped cell moves left at $\lambda = 0.2441 \pm 0.0007$
cells per step ([the onset edge](../diagonals/onset-edge.md)). In the frame of the left cells, which moves one cell
right per step, that is $1 + \lambda$ bits per step toward $x_{-t}$, against 2 for the light cone. A seed's change
starts next to the cut at time $T_1 - R - d$ and has $R + d + \lceil a/2 \rceil$ steps to cover the $a$ bits, so if it
moved like that damage, a seed would change about half the centers once $(1 + \lambda)(R + a/2) \ge a$, that is
$R \ge a (1 - \lambda)/(2(1 + \lambda)) \approx 0.30a$. The measured ramp is about $0.25a$ for $a \le 24$, so this
heuristic does not account for it; a seed injects letters over $R + d + 1$ steps rather than one defect, which may let
it act sooner.

The probes read the single cell's left edge at depths up to $2R + 2$. Replacing that edge beyond a depth $D_0$ by white
cells, or every probe's cells by fresh random ones, changes the levels as [the uniform late
seeds](../../negative-results/complexity/late-seed-uniform.md) reports: white beyond any $D_0 \le 12$ breaks separation
for some $a \le 11$, while random cells give about the same levels as the true edge.

## What it means

The late seeds separate with a linear number of levels in the whole range, and the thresholds grow linearly too, as the
uniform version of LateSeedCut asks. That version, $R_a \le c\,a$ for every $a$ together with onsets $s_0(2R_a + 3)$ at
most linear, would give width $2^{\Omega(t)}$ at level $\Omega(t)$ for left-to-right ordered decision diagrams of the
center. Whether $R_a \le \lfloor 3a/2 \rfloor + 1$ and $t_A(a) \le 2a$ for every $a$ is open; [the uniform late
seeds](../../negative-results/complexity/late-seed-uniform.md) records where the arguments tried stop. The thresholds
concern this family of completions; the range of $a$ in which some completion separates is in [the exponential
width](../../negative-results/complexity/exponential-left-width.md).

## Reproduce

```bash
python -m computations.late_seed_scan table 2 13 --thi 120 --rcap 40       # a <= 13 (seconds)
python -m computations.late_seed_scan table 14 18 --thi 200 --rcap 3a     # a = 14 .. 18 (a few minutes)
python -m computations.late_seed_scan table 19 22 --thi 190 --rcap a+16   # a = 19 .. 22 (TIME19)
python -m computations.late_seed_scan phase 23 26 --rcap a+14             # R* for a = 23 .. 26 (TIME23)
python -m computations.late_seed_scan info 8 22                           # flips, ramps and pair drops (TIMEINFO)
python -m computations.late_seed_scan info 24 24 --rcap 40                # a = 24 (TIMEINFO24)
```

`table` prints one line per $a$ with the columns above, whether the scan reaches $t_0(R_a) + 7$ (`settled`, true for
every $a$ here) and the least levels at $t = 400, \dots, 407$. `phase` prints the eight least levels, $R^*(a)$ and
$t_0(R^*(a))$. `info` prints the flip of every probe, the ramp, $R^*(a) - a - \text{ramp}$ and the drops in $\log_2$ of
the colliding pairs. Times are for one thread on a machine shared with other jobs.
