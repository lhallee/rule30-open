---
title: Psi(empty) has white runs of 24 at the depths 2,366,303 and 6,465,835, so regeneration within a bounded distance fails for every distance up to 24
category: period-two
problems: [1]
status: negative
kind: refuted
evidence: [computations/coupled.py, computations/coupled_psi.c]
---

# Psi(empty) has white runs of 24 at the depths 2,366,303 and 6,465,835, so regeneration within a bounded distance fails for every distance up to 24

**Question.** `CQ01Empty` asks that $\Psi(\emptyset)$, the one left half that keeps the center on $1, 0, 1, \dots$
against the white right half, has infinitely many black cells
([the white right half](../../findings/period-two/white-right-half.md)). The strongest local form of this is bounded
regeneration: some $K$ such that every black cell of $\Psi(\emptyset)$ is followed by another within $K$ depths, so that
its white runs are shorter than $K$. That would prove `CQ01Empty` at once.
[GapSlope](../../Rule30Open/PeriodTwo/GapSlope.md) proves a weaker form, `regeneration`, for every right half. Applied
with $s_1 = 146$ and kit main's `u_empty_gaps` and `u_empty_146`, which are not in the pinned kit, it says that a bound
`FirstRunBound GapOK k R` puts a black cell of $\Psi(\emptyset)$ in $(d, k + 292 + R)$ for every
$d \le k - 292 - R$, a window that grows with $d$.

**What was done.** [coupled.py](../../computations/coupled.py) `deep` computes $\Psi(\emptyset)$ to depth
$2^{24} = 16{,}777{,}216$ with the C program [coupled_psi.c](../../computations/coupled_psi.c): it steps the right half
driven by the alternating center to time $2^{24}$, then rebuilds the left half sideways, column by column, on 64-bit
words cut to the light cone. The tests check the program against the kernel-checked literals of
[WhiteRightHalf](../../Rule30Open/PeriodTwo/WhiteRightHalf.md) at depth 32,768 and against the Python computation of
`coupled.psi` at depth 1,000, and its numbers at depth $2^{20}$ are those of the white right half finding.

**Outcome.** $\Psi(\emptyset)$ has 8,387,996 black cells up to depth $2^{24}$, the last at 16,777,214. Its record white
runs are 19 from depth 41,071, 20 from 564,974 and 24 from 2,366,303, and a second run of 24 starts at 6,465,835. So the
black cells at the depths 2,366,302 and 6,465,834 are followed by no other within 24 depths, and bounded regeneration
fails for every $K \le 24$. Every black cell before depth 16,777,214 is followed by another within 25 depths. The run
counts are consistent with a fair coin: the runs of length at least $L$ number 21, 7, 4, 4, 3 and 2 for
$L = 19, \dots, 24$, against the coin's 16, 8, 4, 2, 1 and 0.5, and the records grow like $\log_2$ of the depth, 20 by
depth $2^{20}$ and 24 by $2^{21.2}$.

**What it means.** If the white runs behave like a fair coin's, which their counts to depth $2^{24}$ are consistent
with, their records grow without bound, about one more for each doubling of the depth, and no $K$ works; so do not look
for a bounded regeneration lemma with $K \le 24$, and expect none for larger $K$. Beyond depth $2^{24}$ this is a
heuristic, not a proof that no $K$ exists. The regeneration that the slope route aims at is linear, a black cell in
$(d, c\,d + c')$, and the runs to depth $2^{24}$ are consistent with it, as with any bound that grows faster than
$\log_2 d$.

## Reproduce

```bash
python -m computations.coupled deep --depth 16777216
```

It prints the black cells, the record white runs, every run of length at least 20 and the comparison with a fair coin,
in 27 min of CPU time on one core.
