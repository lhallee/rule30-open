---
title: For every a, white and late-seed completions separate the 2^a settings of the a leftmost cells of the cone only with seeds up to R ≥ (a - 3)/2 and, for a ≥ 3, only at t ≥ a - 1, and the cell next to the cut joins the completion
category: complexity
problems: [3]
status: proved
lean: Rule30Open.Complexity.LateSeedCount
headline: [LateSeedCount.lateSep_count, LateSeedCount.lateSep_time, LateSeedCount.lateSep_time_le,
  LateSeedCount.lateCen_succ, LateSeedCount.two_pow_le_of_sep]
kit: new
---

# For every a, white and late-seed completions separate the 2^a settings of the a leftmost cells of the cone only with seeds up to R ≥ (a - 3)/2 and, for a ≥ 3, only at t ≥ a - 1, and the cell next to the cut joins the completion

[LateSeedCut](LateSeedCut.md) calls $t$ *separated* with seeds up to $R_{\max}$ (`LateSep a Rmax t`) when the white
completion and the late seeds $(R, d)$, $R \le R_{\max}$, $d \in \{0, 1\}$, inside the cone give the $2^a$ settings of
the cells $x_{-t}, \dots, x_{-t+a-1}$ pairwise different centers after $t$ steps, and proves it from a threshold on for
each $a \le 13$ ([LateSeedCutWide](LateSeedCutWide.md), and $a = 14$ in [LateSeedCut14](LateSeedCut14.md)). This module
proves two bounds the other way, for every $a$: there are at most $2R_{\max} + 3$ probes, and at most
$2(t - \lceil a/2 \rceil) + 2$ inside the cone, so separation needs $a \le 2R_{\max} + 3$, and $a \le t + 1$ once
$a \ge 3$. Any bound $R_a \le c\,a + c_0$ that holds for every $a$ therefore has $c \ge 1/2$, and any threshold
$t_A(a) \le c'a + c_0'$ has $c' \ge 1$. The module also proves the identity that moves the cell next to the cut into the
completion, which is why an induction on $a$ leaves the family of late seeds ([the uniform late
seeds](../../negative-results/complexity/late-seed-uniform.md)).

## Statement

Write $c_t(a, r, P)$ for the center after $t$ steps of the row with the bits of $P < 2^a$ on the cells
$x_{-t}, \dots, x_{-t+a-1}$ and the bits of $r$ from $-t + a$ on (`lateCen`), and $\lceil a/2 \rceil$ for `(a + 1) / 2`.
For all natural numbers $a$, $R_{\max}$, $t$:

- `lateSep_count`: if $t$ is separated with seeds up to $R_{\max}$, then $a \le 2R_{\max} + 3$.
- `lateSep_time`: if $t$ is separated with seeds up to $R_{\max}$, then $a \le 2\max(t - \lceil a/2 \rceil, 0) + 2$.
- `lateSep_time_le`: if moreover $\lceil a/2 \rceil \le t$, then $a \le t + 1$.
- `two_pow_le_of_sep`: if every probe of `LateSep a Rmax t` is one of the first $m$ probes `probeAt a t i`, $i < m$, and
  $t$ is separated, then $2^a \le 2^m$.
- `lateCen_succ`: for all $r$, $P$, $b$, $c_t(a + 1, r, 2^a b + P) = c_t(a, 2r + b, P)$.

## Argument

**Counting the probes** (`probeAt`, `probe_index`). Number the probes $i = 0$ for the white completion and
$i = 2R + d + 1$ for the late seed $(R, d)$. A probe of `LateSep a Rmax t` has $R \le R_{\max}$ and $d \le 1$, so
$i \le 2R_{\max} + 2$, and it lies in the cone, $R + d + \lceil a/2 \rceil \le t$, so
$i \le 2(R + d) + 1 \le 2(t - \lceil a/2 \rceil) + 1$. Either way the probes are among the first $m$ numbers, with
$m = 2R_{\max} + 3$ or $m = 2(t - \lceil a/2 \rceil) + 2$.

**Answer lists** (`answers`, `two_pow_le_of_sep`). Map a setting $P < 2^a$ to the list of its centers at the probes
$0, \dots, m - 1$. If two settings had the same list, no probe would give them different centers, against separation; so
the map is injective on the $2^a$ settings. Its values are Boolean lists of length $m$, of which there are $2^m$
(`boolLists`, `length_boolLists`, `mem_boolLists`), so $2^a \le 2^m$ and $a \le m$. With the two values of $m$ this
gives `lateSep_count` and `lateSep_time`, and `lateSep_time_le` is arithmetic: with $\lceil a/2 \rceil \le t$,
$a \le 2t - 2\lceil a/2 \rceil + 2 \le 2t - a + 2$. For $a \ge 3$ the hypothesis holds by itself, since for
$t < \lceil a/2 \rceil$ only the white probe is in the cone and `lateSep_time` gives $a \le 2$.

**The cell next to the cut** (`lateCen_succ`). The rows are numbers: the row of $a + 1$ cells set to $2^a b + P$ with
the completion $r$ is the number $2^{a+1} r + 2^a b + P = 2^a (2r + b) + P$, which is the row of the $a$ cells set to
$P$ with the completion $2r + b$. For a late seed $r = 2^{\mu}$ of $a + 1$ cells and $b = 0$, the completion
$2r = 2^{\mu + 1}$ is a late seed of $a$ cells; for $b = 1$, the completion $2r + 1$ has a black cell next to the cut
besides the seed, and is neither white nor a single black cell.

## What it means

The bounds are far below the thresholds computed: [the thresholds of late
seeds](../../findings/complexity/late-seed-thresholds.md) has $R_a / a \in [1.29, 1.55]$ and
$t_A(a) / a \in [1.70, 1.85]$ for $10 \le a \le 22$, against the slopes $1/2$ and $1$ proved here, and [the action of a
late seed](../../findings/complexity/late-seed-probes.md) improves the count to $a \le 2R_{\max}$ for even $a \ge 4$, on
paper. They hold for every $a$, and they are the first bounds on `LateSep` in this direction: the uniform statements of
LateSeedCut (`lateSep_step`, `lateSep_all`, `lateCen_shift`) move separation in $t$ for a fixed $a$. `lateCen_succ` is
the exact form of the step from $a$ to $a + 1$: the settings whose cell next to the cut is white meet late seeds of $a$
cells, and those whose cell next to the cut is black meet completions outside the family, so an induction hypothesis on
$a$ must carry them; [the uniform late seeds](../../negative-results/complexity/late-seed-uniform.md) follows this
through and shows where it stops. The splitting by the highest differing cell is route 3 of [the exponential
width](../../negative-results/complexity/exponential-left-width.md), specialized to late seeds.

## In Lean

The module imports [LateSeedCut](LateSeedCut.lean) and works in the namespace `Rule30Open.LateSeedCount`. `boolLists n`
lists the Boolean lists of length $n$; `nodup_map_of_inj` and `List.Nodup.length_le_of_subset` give the count; `probeAt`
and `answers` are the numbering and the answer lists. Every proof is a short term or tactic proof; `lake env lean`
checks the module in about 3 seconds with a peak near 0.3 GB.

## Relation to the kit

Neither part of the pinned kit nor the kit's main branch has decision diagram, branching program or communication bounds
for Rule 30, or the late seeds, so the statements are new. The kit's main branch has decision-tree depth bounds for
`evol · n 0` (`Rule30AlgebraicDegree.evol_dtree_universal_two_mul_bounds`), a different model: a decision tree may read
the cells in any order, while the probes here fix the order and count the states at one cut.
