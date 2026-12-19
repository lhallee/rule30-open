---
title: The left-half statements of periods three and four, and LeftLatch, for starts with at most 22 black cells at any depths
category: columns
problems: [1]
status: computed
formalization: partial
evidence: [computations/few_black_left.py]
---

# The left-half statements of periods three and four, and LeftLatch, for starts with at most 22 black cells at any depths

The kit's left-half statements of periods three and four ask whether a finitely supported left half, run beside a
periodic driver, can keep column $-1$ in a periodic pattern for ever: `C3s001`, `Q001` and `C3w w011` of period three,
and `C3 w0001`, `C3 w0011` and `C3 w0111` of period four. For a statement read from the phase $\varphi$ of its
pattern, let $H_\varphi(M)$ be the least $H$ such that every start black at no more than $M$ depths, at any depths,
breaks the pattern before step $H$. The table gives $H_\varphi(M)$ exactly for $M \le 22$ (`Q001`: $M \le 12$, from
step 0 only, as the kit states it). Some start black at no more than $M$ depths breaks the pattern first at step
$H_\varphi(M) - 1$, and black cells added beyond depth $H_\varphi(M)$ do not change that, so one black at exactly $M$
depths does too.

| Statement | Phase | $H(4)$ | $H(8)$ | $H(12)$ | $H(16)$ | $H(20)$ | $H(22)$ | Nodes, $M = 16$ | Nodes, $M = 22$ | Growth | Slope |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `C3s001` | 0 | 19 | 36 | 54 | 78 | 100 | 111 | 15,263 | 373,615 | 1.704 | 5.53 |
| `C3s001` | 1 | 26 | 41 | 60 | 92 | 104 | 119 | 32,322 | 786,921 | 1.703 | 5.78 |
| `C3s001` | 2 | 13 | 26 | 50 | 67 | 91 | 100 | 10,092 | 247,973 | 1.689 | 5.00 |
| `C3w w011` | 0 | 14 | 35 | 51 | 72 | 114 | 122 | 12,965 | 310,311 | 1.687 | 6.68 |
| `C3w w011` | 1 | 20 | 40 | 62 | 82 | 100 | 110 | 23,958 | 591,661 | 1.711 | 4.99 |
| `C3w w011` | 2 | 15 | 30 | 46 | 67 | 90 | 106 | 11,114 | 273,804 | 1.708 | 5.28 |
| `C3 w0001` | 0 | 32 | 60 | 88 | 116 | 144 | 159 | 15,213 | 149,021 | 1.459 | 6.83 |
| `C3 w0001` | 1 | 11 | 24 | 43 | 52 | 71 | 78 | 2,199 | 22,138 | 1.457 | 3.86 |
| `C3 w0001` | 2 | 13 | 29 | 42 | 59 | 74 | 91 | 2,531 | 23,741 | 1.459 | 4.16 |
| `C3 w0001` | 3 | 8 | 16 | 25 | 41 | 61 | 66 | 375 | 3,589 | 1.477 | 4.04 |
| `C3 w0011` | 0 | 34 | 67 | 90 | 119 | 146 | 159 | 8,466 | 83,836 | 1.464 | 6.80 |
| `C3 w0011` | 1 | 34 | 62 | 90 | 118 | 146 | 163 | 6,402 | 63,892 | 1.469 | 7.06 |
| `C3 w0011` | 2 | 28 | 61 | 84 | 113 | 140 | 153 | 10,242 | 101,871 | 1.479 | 6.86 |
| `C3 w0011` | 3 | 12 | 32 | 44 | 71 | 80 | 88 | 2,217 | 21,856 | 1.456 | 4.25 |
| `C3 w0111` | 0 | 19 | 31 | 50 | 66 | 87 | 95 | 3,249 | 32,964 | 1.475 | 4.82 |
| `C3 w0111` | 1 | 9 | 19 | 31 | 51 | 69 | 77 | 715 | 7,052 | 1.479 | 4.34 |
| `C3 w0111` | 2 | 37 | 64 | 94 | 120 | 149 | 161 | 7,095 | 71,922 | 1.467 | 6.97 |
| `C3 w0111` | 3 | 15 | 32 | 44 | 65 | 83 | 89 | 2,625 | 26,942 | 1.491 | 4.36 |
| `Q001` | 0 | 31 | 94 | 148 | | | | | 5,580,507 (at 12) | 3.835 | 13.50 |

Nodes are those of the tree for $M$ black cells; growth is the geometric mean of $N(M) / N(M - 1)$ over the last ten
levels, $N(M)$ the nodes with exactly $M$ black cells ($M = 13, \dots, 22$; `Q001`: $3, \dots, 12$); slope is the
least-squares slope of $H(M)$ over $M \ge 8$. Both describe the computed range and are not asymptotic rates. Lean
checks the rows at $M = 16$ (`Q001`: $M = 8$), with their sharp starts, in
[FewBlackC3s001](../../Rule30Open/Columns/FewBlackC3s001.md),
[FewBlackC3w011](../../Rule30Open/Columns/FewBlackC3w011.md), [FewBlack0001](../../Rule30Open/Columns/FewBlack0001.md),
[FewBlack0011](../../Rule30Open/Columns/FewBlack0011.md), [FewBlack0111](../../Rule30Open/Columns/FewBlack0111.md) and
[FewBlackQ001](../../Rule30Open/Columns/FewBlackQ001.md); the sharpness that Lean states is for at most $M$ black
depths, and the count of exactly $M$ comes from the generator.

For [LeftLatch](../../Rule30Open/Columns/LeftLatch.md), one block per rotation class of the primitive blocks of the
periods 3, 5, 6, 7 and 9, 91 blocks, every half black at no more than 16 depths, at any depths, fails the conditions
from every phase by step 126. The largest horizons at 16 black cells by period:

| Period | Blocks | Largest $H(16)$ | Block |
|---|---|---|---|
| 3 | 2 | 98 | $001$ |
| 5 | 6 | 100 | $00101$ |
| 6 | 9 | 118 | $000011$ |
| 7 | 18 | 120 | $0001001$ |
| 9 | 56 | 126 | $000010001$ |

The 720 trees have 41,733,230 nodes in all. Lean checks the 91 blocks at 6 black cells
([FewBlackLatchBlocks](../../Rule30Open/Columns/FewBlackLatchBlocks.md)). For the block $011$ the horizons at 16 black
cells from its three phases, 72, 82 and 67, are those of `C3w w011`.

## Method

A start packs the left half into an integer whose bit $j$ is the cell at depth $j + 1$; one step beside the driver
value $d$ is $y \mapsto (y \gg 1) \oplus (y \lor (y \ll 1) \lor d)$, and column $-1$ is bit 0. Column $-1$ at step $t$
reads the start only at the depths $1, \dots, t + 1$, so the starts that matter form a tree: the children of a start
$y$ whose black cells lie below bit $n$ are $y + 2^b$ for $n \le b \le d(y)$, $d(y)$ its first break, and
$H(M) = 1 + \max d$ over the tree of $M$ ([FewBlackLeft](../../Rule30Open/Columns/FewBlackLeft.md) proves this in
Lean). `computations/few_black_left.c` walks the tree in rows of 256 bits; a start that kept its statement to step 250
would stop the run, and none did. For `LeftLatch` the first break is the first stop of the greedy checker of
[FewBlackLatch](../../Rule30Open/Columns/FewBlackLatch.md), which takes the cell right of the center white wherever the
conditions leave it free.

## What it means

No horizon holds uniformly in $M$, for a trivial reason: by the kit's `Rule30DrivenLeft.exists_prefix` any $M$
readings of column $-1$ come from a start black only at the depths $1, \dots, M$, so $H_\varphi(M) \ge M + 1$ in every
statement and phase. The question is how fast $H_\varphi(M)$ grows with $M$. In four phases of period four it is at
least $7M + a$, with $a$ from 4 to 7: the kit's ether, read as a left half black at the depths $a + 7j$, keeps the
pattern for ever, and its cuts give $H_\varphi(M) \ge 7M + a$ for every $M$
([FewBlackEther](../../Rule30Open/Columns/FewBlackEther.md)); the table meets that bound for most $M$. In phase 2 of
`C3 w0011` the table gives $H_2(M) \ge 7M - 1$ for $M \le 22$, and the ether with one depth added keeps the pattern
through a window of 420 depths (computed only). For `C3w w011` the kit's ether (`C3w_011_ether`), cut to $12j$
depths with $6j$ black cells, breaks the pattern first at $2 \cdot 6j + 5$, $2 \cdot 6j + 4$ and $2 \cdot 6j$ from
the phases 0, 1 and 2, for $j \le 100$, so it gives only $H_\varphi(M) > 2M$ when 6 divides $M$, below the computed
slopes.

The trees grow by a factor near 1.7 per black cell at period three, 1.46 at period four and 3.8 for `Q001`, so this
route settles bounded counts only. The eventual forms that follow from a horizon (`many_black`, `kit_form` in the
modules) ask for halves with few black cells at late steps, and the sampled halves are not sparse: a nonzero start
never dies, since its deepest black cell moves one depth deeper at every step, and each of 300 random nonzero starts
beside each of the four drivers $000$, $010$, $0010$ and $0110$, from every phase, has at least 702 black cells at
every step from 1500 to 2999 (710, 704, 702 and 705 beside $000$, $010$, $0010$ and $0110$). So those eventual forms
are close to vacuous. The content is the statement from step 0 with its horizons, which no width bound covers: a start
with 16 black cells may reach any depth.

## Reproduce

```bash
python -m computations.few_black_left tables     # the first table, every M and phase: 10 to 20 s
python -m computations.few_black_left latch      # the LeftLatch survey at 16 black cells: about 1 min
python -m computations.few_black_left late       # the black cells of random starts at late steps: about 10 s
python -m computations.few_black_left ether      # cut ethers under C3w w011 and starts of period 7: under 1 s
```

`tables` prints, for every statement, phase and $M$, the horizon, the nodes with exactly $M$ black cells, the nodes and
simulated steps of the tree, and the black depths of a start attaining the horizon at the $M$ of the Lean modules.
The times are on a machine with 4 cores running other jobs.
