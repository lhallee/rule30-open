---
title: A layer of up to 52 cells of the aligned ether does not shield column 1 beside 0001, since some finite right halves send a front through it
category: columns
problems: [1]
status: negative
kind: refuted
evidence: [computations/ether_crossing.py]
---

# A layer of up to 52 cells of the aligned ether does not shield column 1 beside 0001, since some finite right halves send a front through it

Beside a center that repeats $0001$, the kit's ether with alignment $(6, 0)$ puts the ether's columns $B_1 = 0011$,
$B_2 = 0110$, $B_3 = 1101$, $B_4 = 0101$, ... at columns 1, 2, 3, 4, ..., so column 1 is in the skeleton of
[SkeletonLock](../../Rule30Open/Columns/SkeletonLock.md), reading $0\,b\,1\,1$ on every block, with every free bit
$b = 0$. A defect is a free bit 1, column 1 black at phase 1, the only way column 1 can leave the ether's $0011$ once it
is in the skeleton. In the members of the kit's ether-and-wall family with this alignment, a wall of 13 cells after the
ether keeps the free bits 0 ([the absorption census](../../findings/columns/absorption-census.md)). This entry asks
whether a layer of ether alone does: is there a depth $D$ such that every right half driven by $0001$ whose columns 1 to
$D$ read the ether at some time never has a defect afterwards? Such a left opacity would settle `SkelLock` for every
half that ever shows $D$ cells of ether, by its first alternative: free bits that are eventually 0. No depth up to 52
shields column 1.

## What was done

`ether_crossing` asks the question three ways, with the C program `ether_crossing.c`.

- **The crossing time with a free column.** The window of columns 1 to $W$ starts as the ether at a phase; column
  $W + 1$ is free at every step, and column 1 is held to the skeleton language (white at phase 0, black at phases 2 and
  3). A breadth-first search over pairs of window and phase gives the least number of steps $T(W)$ to a defect. For
  $W \ge 7$, a right half whose columns 1 to $W$ read the ether at a time $t_0$ of that phase shows a block $0011$ in
  column 1 before column $W + 1$ can reach it, so by SkeletonLock it stays in the skeleton; it plays this game, and it
  has no defect before $t_0 + T(W)$. A second search adds the one condition that the rule puts on column $W + 1$ alone,
  the real condition: when it is black at $t$, at $t + 1$ it is the complement of column $W$ at $t$. The searches ran
  from all four phases at widths 3 to 26 and from phase 0 at widths 3 to 52, the second search to width 45.
- **Real halves.** The ether on columns 1 to $D$ at time 0 (phase 0), $K$ random cells after it and white cells
  beyond, run until the first defect or a step limit: for $D$ = 10, 17 and 24, 2,000 halves with $K = 30$ and limits
  600, 800 and 1,000 steps; for $D$ = 31, 38, 45 and 52, 20,000 halves with $K = 40$ and a limit of $8D + 200$ steps.
- **Fronts.** The left edge $L(t)$ of a half's difference from the ether is the least column where the two differ. For
  the witness of the search (the fastest play it finds first) at widths 31 and 52, and for the real halves with
  $D = 31$, $K = 40$ whose first defect comes at $T(31)$ among 100,000, the computation compares $L(t)$ with
  $L(t + 44)$ and with each other.

## Outcome

**Real finite halves cross every layer tried.** At each depth some halves have a defect, and the earliest ones come
at the crossing time of the free column for $D$ up to 31:

| $D$ | halves | with a defect | first defect: least | mean | largest | $T(D)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 2,000 | 860 | 37 | 63.2 | 165 | 37 |
| 17 | 2,000 | 302 | 81 | 114.6 | 237 | 81 |
| 24 | 2,000 | 152 | 125 | 157.8 | 261 | 125 |
| 31 | 20,000 | 499 | 169 | 213.3 | 345 | 169 |
| 38 | 20,000 | 147 | 229 | 264.3 | 329 | 213 |
| 45 | 20,000 | 68 | 273 | 312.1 | 405 | 257 |
| 52 | 20,000 | 20 | 333 | 361.8 | 413 | 305 |

A half with the ether on columns 1 to 52 also has it on columns 1 to $D$ for every $D \le 52$, so each of the 20
crossing halves at $D = 52$ is a counterexample to shielding by every depth up to 52. In the halves without a defect
the least column that the difference from the ether reached within the step limit is always $4 \bmod 7$, a $B_4$
column: at $D = 52$, column 4 in 41 halves, 11 in 90, 18 in 379, 25 in 1,003, 32 in 1,836, 39 in 5,305 and 46 in
8,601, and in 2,725 the difference never entered the ether (column 53). The share that crosses falls by a factor of
0.29 to 0.46 per 7 cells from $D = 31$ to 52.

**The crossing time grows by about 44 steps per 7 cells.** From phase 0, $T(W)$ for $W$ = 3 to 52 is

| widths | first | +1 | +2 | +3 | +4 | +5 | +6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 to 9 | 5 | 5 | 9 | 13 | 13 | 17 | 17 |
| 10 to 16 | 37 | 37 | 41 | 45 | 45 | 49 | 49 |
| 17 to 23 | 81 | 81 | 85 | 89 | 89 | 93 | 93 |
| 24 to 30 | 125 | 125 | 129 | 133 | 133 | 137 | 137 |
| 31 to 37 | 169 | 169 | 173 | 177 | 177 | 181 | 181 |
| 38 to 44 | 213 | 213 | 217 | 221 | 221 | 225 | 225 |
| 45 to 51 | 257 | 257 | 261 | 265 | 265 | 269 | 269 |
| 52 | 305 | | | | | | |

so $T(10 + 7k) = 37 + 44k$ for $k = 0, \dots, 5$, and $T(52) = 305$, 4 steps more than the pattern. The search
visited 24,568,965 states at width 45 and 223,391,021 at 52. The real condition on the free column leaves $T(W)$
unchanged at every width from 3 to 45 except two classes: it adds 4 steps at the widths $4 \bmod 7$ (4, 11, ..., 39)
and 12 steps at the widths $2 \bmod 7$ from 16 on (49 to 61 at width 16, ..., 225 to 237 at 44). From phases 1 to 3
the times with a free column differ from those from phase 0 by at most 3 steps at every width from 3 to 26.

**The fastest front is rigid.** The witness at width 31 has $L(t + 44) = L(t) - 7$ at every $t$ from 16 to 125: from
time 16 to its defect at 169 its edge moves 7 cells left every 44 steps along the same path. The 6 real halves with
$D = 31$ whose first defect comes at 169 (among 100,000 halves, 2,401 of them with a defect) have exactly the witness's
left edge at every time from 16 to 169, and at 165 of the 167 times from 3 on. At width 52 the witness keeps the same
relation for $t$ from 16 to 53 and from 108 to 261, and loses 4 steps in between, which is where $T(52)$ leaves the
pattern.

**Two facts about the edges of a difference.** Both follow from one step of the rule,
$x'_p = x_{p-1} \oplus (x_p \lor x_{p+1})$. The left-edge fact is proved in Lean for histories on the whole line
([OnsetEdge](../../Rule30Open/Diagonals/OnsetEdge.md)), and the right-edge fact follows in one line from `left_cell`.
Beside the drive the right-edge fact holds as stated, and the left-edge fact holds for an edge at column 2 or more; an
edge at column 1 cannot move left, since column 0 is the drive, which is the same in both rows.

- *The right edge moves right by exactly one cell per step.* If two rows agree right of column $R$ and differ at $R$,
  then after one step they differ at $R + 1$ and agree right of it: cell $R + 1$ is
  $x_R \oplus (x_{R+1} \lor x_{R+2})$, whose second term the rows share, and the cells right of $R + 1$ read only shared
  cells. This is the left-permutivity of rule 30 (`left_cell` in [Evolve](../../Rule30Open/Foundations/Evolve.md)),
  used the same way in [the one-way valve](../../findings/dynamics/one-way-valve.md), and the kit proves the same step
  against the ether of period three as `redge_step` (`Rule30EtherThreeErosion`). So a difference of finite support
  never shrinks from the right, and no localized difference moves left.
- *The left edge moves left by one cell exactly when the background cell left of it is white.* If $x$ agrees with a
  background $e$ left of column $L$ and differs at $L$, then after one step the cells left of $L - 1$ agree, since they
  read only cells left of $L$, and cell $L - 1$ is $e_{L-2} \oplus (e_{L-1} \lor x_L)$ against
  $e_{L-2} \oplus (e_{L-1} \lor e_L)$: equal when $e_{L-1} = 1$, and different when $e_{L-1} = 0$, since
  $x_L \ne e_L$. So the left edge moves left by one when $e_{L-1}$ is white, and otherwise stays or moves right. For
  histories on the whole line this is `diffEdge_left`, with `diffEdge_stay` and `diffEdge_retreat` for a black cell
  $e_{L-1}$, in OnsetEdge. The tests check both facts on random rows, on the whole line and beside the drive.

So a front into the ether is an erosion edge, which advances only across white cells of the ether, not a particle.

## What it means

- **The ether is not a shield.** In the members of the ether-and-wall family with this alignment, the wall after the
  ether keeps column 1 at $0011$; a layer of ether of up to 52 cells alone does not. An argument for `SkelLock` or for
  attraction cannot stop at an ether prefix of up to 52 cells next to the center: it has to produce the wall, or show
  that the fronts coming through stop. With a free column the time to cross grows by about 44 steps per 7 cells, and a
  defect is reachable at every width up to 52.
- **Crossing is rare and gets rarer.** From depth 31 to 52 the share of random disturbances that cross falls by a factor
  of about 0.3 to 0.5 per 7 cells, and the others stop, within the step limits, at a $B_4$ column. That is consistent
  with the census's long ether segments, where from 120 cells of ether, at the alignment $(5, 0)$ beside $0001$ and at
  one alignment each beside $0011$ and $0111$, the first column off the ether moved toward the center by at most 71
  columns in 3,600 halves before it stopped at the wall. In those runs a disturbance on the right eats into the ether
  only so far; here, at the alignment $(6, 0)$, some fronts cross every layer of up to 52 cells, so that does not hold
  in every half. Shielding in probability, a crossing chance that tends to 0 with the depth, is open; this entry refutes
  shielding of every half, for every depth up to 52. What a half does after a front reaches column 1 is not studied
  here.
- **A fastest front has a fixed shape.** At depth 31 the real halves that cross as fast as possible follow the
  witness's edge at every time from 16 on, so the fastest crossing there is one front, which moves 7 cells per 44
  steps, and not an accident of the free column. The 4 extra steps of the free-column search at width 52 show that its
  fastest play does not keep that period at every width.

## Reproduce

```bash
python -m computations.ether_crossing real                                      # the real halves: 8 to 20 s
python -m computations.ether_crossing crossing --widths 3-45                     # T(W) from phase 0: 35 s, 0.6 GB
python -m computations.ether_crossing crossing --widths 46-52 --free-only        # 3 min, 4.5 GB
python -m computations.ether_crossing depths --widths 3-26                      # all four phases: under 1 s
python -m computations.ether_crossing front --width 31                           # under 1 s
python -m computations.ether_crossing front --width 52                           # about 1 min, 4.5 GB
python -m computations.ether_crossing fronts --depth 31 --samples 100000 --seed 31   # 7 to 15 s
```

The times are on a machine with four cores shared with other jobs, and they grow with the load. The halves come from a
fixed xorshift generator seeded by the given seeds (`REAL_SAMPLES` in the module).
[tests/test_ether_crossing.py](../../tests/test_ether_crossing.py) checks the crossing times at widths 3 to 11 from
every phase, with and without the real condition, against a breadth-first search in Python, the witness at width 17
against the rule, 120 real halves against the same halves stepped in Python, and the two edge facts on random rows, on
the whole line and beside the drive.
