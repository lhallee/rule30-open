---
title: Against a white right half, no left half of fewer than 16 million cells keeps the center alternating as 1, 0, 1, ...
category: period-two
problems: [1]
status: computed
formalization: partial
evidence: [computations/coupled.py, computations/coupled_psi.c]
---

# Against a white right half, no left half of fewer than 16 million cells keeps the center alternating as 1, 0, 1, ...

The kit's open milestone for period two,
[`Rule30PeriodTwoSideways.CQ01Empty`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean),
asks that no finite configuration whose cells right of the center are white keeps its center alternating as
$1, 0, 1, \dots$ from time 0. Exactly one left half, finite or not, does so, and computing it to depth $2^{24}$ shows
that every left half of fewer than 16,777,214 cells loses the alternation within 25 steps past its width. That left half
has density 1/2 and white runs no longer than a random sequence has, so this is evidence for the milestone, not a
proof. For the other phase, $0, 1, 0, \dots$, computed to depth $2^{20}$, every left half of fewer than 1,048,576 cells
loses it within 23 steps, and for every right half of at most 14 cells the same holds for left halves of fewer than
4,079 cells, within 26 steps.

In Lean, [WhiteRightHalf](../../Rule30Open/PeriodTwo/WhiteRightHalf.md) computes $\Psi(\emptyset)$ to depth 32,768
in the kernel: every configuration with a white right half and a left half within depth 32,754 leaves the alternation
$1, 0, 1, \dots$ within 13 steps past its width. [GapSlope](../../Rule30Open/PeriodTwo/GapSlope.md) proves
`CQ01Empty` from kit main's gap law of the white right half and an open bound on the white runs of the sideways columns
of the gap class, which [the white runs of the gap class](gap-class-white-runs.md) computes for $k \le 201$.
Regeneration within a bounded distance fails for every distance up to 24
([bounded regeneration](../../negative-results/period-two/bounded-regeneration.md)).

## The one candidate

Fix the center column $c$ and the right half $R$ at time 0. The right half evolves as the half driven by $c$, so its
column 1 is known; the center's update $c(t + 1) = x(t, -1) \oplus (c(t) \lor x(t, 1))$ forces column $-1$; and
Rule 30 is permutive in its left input, so columns 0 and $-1$ rebuild every column to the left,
$x(t, -j - 1) = x(t + 1, -j) \oplus (x(t, -j) \lor x(t, -j + 1))$. The row at time 0 that results, $\Psi(R)$, is the
only left half that keeps the center on $c$ forever (the kit's `Psi_unique`), and a left half that first differs from
it at depth $d$ keeps the center on $c$ through time $d - 1$ and leaves it at time $d$ (`exact_death_center`). A finite
left half of width $W$ differs from $\Psi(R)$ by the first black depth of $\Psi(R)$ past $W$, so the white runs of
$\Psi(R)$ are exactly how far finite left halves outlast their widths. `CQ01Empty` says that $\Psi(\emptyset)$ has
infinitely many black cells. The kit records this death identity for widths up to 300.

## Result

$\Psi(\emptyset)$ for the alternating center, computed sideways to depth $2^{24} = 16{,}777{,}216$ for the kit's phase
and to depth $2^{20} = 1{,}048{,}576$ for the other:

| center from time 0 | depth | black cells | last black depth | longest white run | last records (length at first depth) |
|---|---|---|---|---|---|
| $1, 0, 1, \dots$ (the kit's) | $2^{24}$ | 8,387,996 | 16,777,214 | 24 | 19 at 41,071, 20 at 564,974, 24 at 2,366,303 |
| $0, 1, 0, \dots$ | $2^{20}$ | 523,677 | 1,048,576 | 22 | 17 at 193,423, 19 at 264,573, 22 at 564,973 |

To depth $2^{20}$ the kit's phase has 525,185 black cells, the last at 1,048,573, and white runs of at most 20. To depth
$2^{24}$ its white runs of length at least 20 have the lengths 20, 24, 22, 24, 23, 20 and 20 and start at the depths
564,974, 2,366,303, 4,902,407, 6,465,835, 6,649,993, 7,292,656 and 11,374,609.

So every finite configuration with a white right half and a left half of width $W < 16{,}777{,}214$ has a center that
leaves the alternation $1, 0, 1, \dots$ by time $W + 25$, and the alternation $0, 1, 0, \dots$ by time $W + 23$ when
$W < 1{,}048{,}576$.

Over all 16,384 right halves of at most 14 cells, $\Psi(R)$ to depth 4,096 has white runs of at most 25 in either
phase, and a black cell at depth 4,079 or beyond. So no finite configuration with a right half of at most 14 cells and a
left half of fewer than 4,079 cells keeps its center alternating from time 0 past 26 steps beyond the left width. This
complements [the 120-cell finding](alternating-within-120.md), which covers every right half but left halves of at most
120 cells.

Heuristic: among $n$ fair coin flips the longest run of tails is about $\log_2 n$, 24 for $n = 2^{24}$, 20 for
$n = 2^{20}$ and 26 for the $2^{26}$ cells of each phase of the second computation, against 24, 22 and 25 here. The
white runs of the kit's phase to depth $2^{24}$ are consistent with a fair coin in their counts too: of its 8,387,996
runs, one before each black cell and possibly empty, the number of each length $L \le 18$ is within 1.83 standard
deviations of the coin's $8{,}387{,}996 \cdot 2^{-(L + 1)}$, and the runs of length at least $L$ number 21, 7, 4, 4, 3
and 2 for $L = 19, \dots, 24$, against the coin's 16, 8, 4, 2, 1 and 0.5.

## What it means

$\Psi(\emptyset)$ is one explicit 2-adic integer, and `CQ01Empty` asks only that its binary expansion does not end in
zeros. To depth $2^{24}$ it looks like a random sequence, so nothing in it suggests a pattern a proof could use.

For the three words of period four the same candidate is periodic. Against a white right half, $\Psi$ repeats with
period 7 or 14 from depth at most 34, in each word and phase. In 6 of the 12 cases the repeating row is a row of the
kit's ether, and in the other 6 it becomes one within 1 to 10 steps of Rule 30. The reason is absorption: the white
right half enters the kit's ether-and-wall family within 16 steps, after which column 1 repeats, and a repeating pair
of columns rebuilds a periodic left half. [EmptyRight.lean](../../Rule30Open/Columns/EmptyRight.md) turns that into a
proof that no finite configuration with a white right half has a center repeating $0001$, $0011$ or $0111$, and, through
the kit's period-three trap, $001$. Beside an alternating center the right half never locks
([the right channel](right-channel.md), [the absorption route](../../negative-results/period-two/absorption-route.md)),
and the candidate inherits its randomness.

## Reproduce

```bash
python -m computations.coupled deep --depth 16777216
python -m computations.coupled empty --depth 1048576
python -m computations.coupled all --cells 14 --depth 4096
```

[computations/coupled.py](../../computations/coupled.py) runs the first through the C program
[coupled_psi.c](../../computations/coupled_psi.c) in 27 min of CPU time on one core (38 min of wall time on a loaded
machine), the second in about 2.5 min and the third in about 2 min. The tests check $\Psi$ against stepping whole rows
(the death identity, for random words, phases, right halves and widths), against the antidiagonal rebuild of
[held_map.py](../../computations/held_map.py), and, for $0011$, against the left half of the kit's ether. They check the
C program against the kernel-checked literals of [WhiteRightHalf](../../Rule30Open/PeriodTwo/WhiteRightHalf.md) at depth
32,768 and against the Python computation at depth 1,000.
