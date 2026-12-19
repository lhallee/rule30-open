---
title: The 14 leftmost cells of the cone are pairwise distinguishable at every t ≥ 24 by white and single black cell completions with R ≤ 20, so left-to-right ordered decision diagrams of the center have width 2^14 at level 14 for every such t
category: complexity
problems: [3]
status: proved
lean: Rule30Open.Complexity.LateSeedCut14
headline: [late_seed_cut_14, late_seed_width_14, lateSep_14]
kit: new
kit_modules: [Rule30ColumnSeparation, Rule30Diagonals]
evidence: [computations/late_seed_cut.py, computations/late_seed_scan.py, tests/test_late_seed_cut.py,
  tests/test_late_seed_scan.py]
---

# The 14 leftmost cells of the cone are pairwise distinguishable at every t ≥ 24 by white and single black cell completions with R ≤ 20, so left-to-right ordered decision diagrams of the center have width 2^14 at level 14 for every such t

The statement and the argument are those of [LateSeedCut](LateSeedCut.md) and [LateSeedCutWide](LateSeedCutWide.md),
with 14 cells; only the kernel checks are new. Write $c_t$ for the center after $t$ steps, $\mathrm{splice}_b(x, z)$ for
the row equal to $x$ left of cell $b$ and to $z$ from $b$ on, and $\delta_m$ for the row white except a black cell at
$m$.

## Statement

- `late_seed_cut_14`: for every $t \ge 24$, if the rows $x$ and $y$ differ at some cell $i$ with $-t \le i \le -t + 13$,
  then $c_t(\mathrm{splice}_{-t+14}(x, z)) \ne c_t(\mathrm{splice}_{-t+14}(y, z))$ for $z$ white, or for $z = \delta_m$
  with $m = t - 2R - d$, $0 \le R \le 20$, $d \in \{0, 1\}$, $R + d + 7 \le t$.
- `late_seed_width_14`: for every $t \ge 24$, every factorization $c_t(\mathrm{splice}_{-t+14}(x, z)) = G(F(x), z)$ has
  at least $2^{14}$ states: an ordered binary decision diagram that reads the row from the left has at least $2^{14}$
  nodes at level 14, at every such $t$.
- `lateSep_14`: `LateSep 14 20 t` for every $t \ge 24$.

The threshold is sharp for the family: at $t = 23$ the white completion and all the late seeds inside the cone
($R + d \le 16$) leave settings unseparated, and $R \le 20$ is the least cap that works at every $t \ge 24$; both are
computed (`computations/late_seed_scan.py`), with the rest of the thresholds to $a = 22$, in [the thresholds of late
seeds](../../findings/complexity/late-seed-thresholds.md).

## Argument

`lateSep_all` of [LateSeedCut](LateSeedCut.md) reduces every $t \ge 24$ to the checks at $24 \le t < t_0 + 8$,
$t_0 = s_0 + 20 + 1 + \lceil 14/2 \rceil$, given that the low $J = 2 \cdot 20 + 3 = 43$ bits of the single cell's left
edge repeat with period 8 from $s_0$ on. The kernel checks the repetition at $s_0 = 57$ (`edge_period_43`; 57 is the
least onset, by `late_seed_cut.edge_period`), so $t_0 = 85$, and `lateCheck 14 t 20` passes at the 69 values
$24 \le t \le 92$ (`late_checks_14_0` to `late_checks_14_68`, collected in `late_checks_14`). Each check runs the probes
the last $\min(t, 7 + 20 + 1)$ steps on all $2^{14}$ values of the left cells at once and splits them with
`refineMasks`. `late_seed_cut_of_sep` and `late_seed_width_of_sep` turn `lateSep_14` into the row statements.

## In Lean

The module is printed by `computations/late_seed_cut.py` (`module_text`). It holds one value of $t$ per kernel check and
sets `Elab.async false`, so the 70 kernel checks run one after another, each a few seconds. `lake build` builds the
module in 394 seconds of processor time with a peak of 1.2 GB (1,067 seconds of wall time on a machine shared with other
jobs), and `lake env lean` checks it in about 400 seconds of processor time with a peak of 1.1 GB. This is the slowest
of the late-seed modules: LateSeedCut takes about 40 seconds of processor time and LateSeedCutWide about 4 minutes.

## Relation to the kit

The pinned kit's `Rule30ColumnSeparation.left_bits` and `left_periodic` give the period of the low 20 bits of the left
edge only, short of $J = 43$; the kit's main branch gives period 8 for the low 399 bits from time 2985
(`Rule30LeftAntiPeriod.D_zero_to_three_hundred_ninety_eight_eq_fullGate8` with
`Rule30TraceEdge.osc3State_add_eq_iter_mod_eight`), which covers $J = 43$ with a later onset, and the kit's bound for
every left diagonal (`Rule30Diagonals.D_periodic`) is too weak for it. Neither part of the kit has decision diagram or
branching program bounds for Rule 30, so the separation statement is new, as in LateSeedCut.

## Reproduce

```bash
python -m computations.late_seed_scan table 14 14 --thi 200 --rcap 3a   # t_A(14) = 24 and R_14 = 20 (under a minute)
python -m computations.late_seed_cut --module 14 24 20 > Rule30Open/Complexity/LateSeedCut14.lean
python -m computations.late_seed_cut --check-params 14 24 20           # the 69 checks, mirrored in Python (minutes)
```
