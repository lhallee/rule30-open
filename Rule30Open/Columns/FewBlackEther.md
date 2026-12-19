---
title: The ether keeps the kit's period-four left-half patterns for ever in four phases, so the few-black horizons there are at least 7M + 4
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.FewBlackEther
headline: [FewBlackEther.ring_solution, FewBlackEther.eternal_0001, FewBlackEther.eternal_0011_p0, FewBlackEther.eternal_0011_p1, FewBlackEther.eternal_0111_p2, FewBlackEther.kit_0001, FewBlackEther.kit_0011, FewBlackEther.lower_0001, FewBlackEther.lower_0011_p0, FewBlackEther.lower_0011_p1, FewBlackEther.lower_0111_p2, FewBlackEther.no_horizon]
kit: new
kit_modules: [Rule30PeriodFourSkeleton, Rule30Ether, Rule30DrivenLeft]
evidence: [computations/few_black_left.py]
---

# The ether keeps the kit's period-four left-half patterns for ever in four phases, so the few-black horizons there are at least 7M + 4

The kit's ether has spatial period 7 and temporal period 4. Read as a left half, the start black exactly at the depths
$a + 7j$, $j \ge 0$, keeps the pattern of the kit's `C3 w` for ever in four cases: $w = 0001$ from phase 0 with
$a = 4$, $w = 0011$ from the phases 0 and 1 with $a = 5$ and $a = 6$, and $w = 0111$ from phase 2 with $a = 7$. So
finiteness is essential in `C3 w0001` and `C3 w0011`, as the kit shows for `Q001` and `C3w w011` with `Q001_stripe` and
`C3w_011_ether`. Cut to its first $M$ black cells, such a start keeps the pattern at every step $t$ with
$t + 1 < 7M + a$, so in those phases no few-black horizon below $7M + a$ holds, for any $M$.

## Statement

Write $\mathrm{prog}_a$ for the start black exactly at the depths $k \ge 1$ with $k \equiv a \pmod 7$, and
$\mathrm{prog}_{a,M}$ for its cut, black at $a, a + 7, \dots, a + 7(M - 1)$.

- `ring_solution`: if a table $R(t, i)$ follows Rule 30 on the ring of 7 cells and its cell 0 follows Rule 30 with the
  driver $c(t)$ as its right neighbor, then the start that repeats row 0 of $R$ with period 7 evolves as $R$.
- `eternal_0001`, `eternal_0011_p0`, `eternal_0011_p1`, `eternal_0111_p2`: beside the kit's driver shifted by the
  phase, $\mathrm{prog}_a$ keeps the kit's pattern at every step.
- `kit_0001`, `kit_0011`: the kit's eventual form holds for $\mathrm{prog}_4$ under `C3 w0001` and $\mathrm{prog}_5$
  under `C3 w0011`, from $K = 0$.
- `lower_0001`, `lower_0011_p0`, `lower_0011_p1`, `lower_0111_p2`: for every $M$, $\mathrm{prog}_{a,M}$ is black at the
  $M$ depths $a + 7i$, $i < M$, and keeps the pattern at every step $t$ with $t + 1 < 7M + a$.
- `no_horizon`: if $\mathrm{prog}_a$ keeps the pattern for ever, no statement "every start black at no more than $M$
  depths breaks the pattern at a step $t$ with $t + 1 < 7M + a$" holds; `no_horizon_0001` and its three siblings
  apply it.

## Argument

On the ring of 7 cells the single black cell has period 4: $0001000 \to 0011100 \to 0100110 \to 1111011 \to 0001000$.
A left half that repeats a row of this orbit with period 7 stays 7-periodic as long as column $-1$ evolves as the ring
cell beside it would, that is, as long as the driver gives column $-1$ the value the ring gives it; then the half is
the ring's orbit at every step (`ring_solution`, by induction on the step with the kit's `L_succ` and `L_col0`). For
each case the tables `tbl4` to `tbl7` are the orbit rotated to start at $a$, and `decide` checks over one period the
ring step, the driver condition and the pattern at the four phases (`eternal`). The kit's
`Rule30DrivenLeft.light_cone` gives the cuts: column $-1$ at step $t$ reads the start only at the depths
$1, \dots, t + 1$, where $\mathrm{prog}_{a,M}$ and $\mathrm{prog}_a$ agree while $t + 1 < 7M + a$ (`lower`).

[FewBlack0001](FewBlack0001.md), [FewBlack0011](FewBlack0011.md) and [FewBlack0111](FewBlack0111.md) find these cuts
again: at 16 black cells the sharp start of each of the four phases is the cut $\mathrm{prog}_{a,16}$, and the computed
horizons equal $7M + a$ for 15 to 17 of the 23 values $M \le 22$ in each of them ([the
finding](../../findings/columns/few-black-left-halves.md)). The search of `python -m computations.few_black_left ether`
over the starts of period 7 with at most one depth flipped finds these four phases and, in addition, phase 2 of $0011$,
where $\mathrm{prog}_6$ with depth 3 or depth 5 added keeps the pattern through a window of 420 depths; that case is
computed only.

## In Lean

The module holds `tab`, `ring_solution`, `prog`, `progT`, the tables `tbl4` to `tbl7`, `eternal`, `lower` and
`no_horizon`, and the cases. `lake build` checks it in 6.4 s with a peak of 341 MiB.

## Relation to the kit

The pinned kit has the ether (`Rule30Ether`, `ether_rule`) and proves that finiteness is essential for `Q001` and
`C3w w011` (`Q001_stripe`, `C3w_011_ether`), but not for the period-four statement `C3 w`; neither part of the pinned
kit has these solutions or bounds. In this repository [EtherDomain](EtherDomain.md) proves that the ether keeps the
condition of $0001$ for ever in the held form, the integer $-8/127$, which is $\mathrm{prog}_4$
(`held_etherLeft`, `ether_fits`), and that a half that agrees with it on its $k$ lowest bits reads as it does for
exactly $k$ steps (`ether_countdown`); `eternal_0001`, `kit_0001` and `lower_0001` restate that case in the kit's
form. `tests/test_absorption.py` checks the alignments of the ether with the three words by computation. On the kit's
main branch at commit [55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68),
[`Rule30TruncatedEtherFront`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30TruncatedEtherFront.lean)
proves, for periodic ethers beside a periodic clock, that a cut agrees with the ether behind a front that moves one
cell per step (`interior`, `front_exact`) and dies within a bounded time after the front arrives (`all_widths`), for
families of spatial period 7 beside clocks of $0011$ and $0111$ (`excludes_c0011_y1111`, `excludes_c0111_y0111`).
Those theorems bound lifetimes from above, in terms of the clock and its OR profile; this module bounds the horizons of
the kit's `C3` form from below.

## Reproduce

```bash
lake build Rule30Open.Columns.FewBlackEther
python -m computations.few_black_left ether
```
