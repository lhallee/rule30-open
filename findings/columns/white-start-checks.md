---
title: Beside a white left half, a column that repeats from time 0 a word of primitive length up to 26 with a black letter fails a black-phase check within 63 steps of its first black letter, whatever lies right of it
category: columns
problems: [1]
status: computed
formalization: wanted
evidence: [computations/white_start.py]
---

# Beside a white left half, a column that repeats from time 0 a word of primitive length up to 26 with a black letter fails a black-phase check within 63 steps of its first black letter, whatever lies right of it

Take a row whose cells left of column 0 are white at time 0, and suppose column 0 reads a word $w$ of length $P$
repeated from time 0: $c(t) = w(t \bmod P)$. Whatever lies right of column 0, the left half then runs as Rule 30 with
column 0 as the right neighbor of cell $-1$ (the kit's `Rule30DrivenLeft`, `cell_eq_L`), and at every time $t$ with
$c(t) = 1$ Rule 30 at the center needs $c(t + 1) = \lnot x_{-1}(t)$. The kit's main branch calls this condition the
**black-phase check** at $t$, [LeftLatch](../../Rule30Open/Columns/LeftLatch.md) calls it the check, and a
[driver](../../GLOSSARY.md) is admissible when it passes every check. For every primitive word of length 1 to 26 with
letter 0 black, the left half driven from white fails a check by time 63, and a word whose first letters are white
leaves the half white until its first black letter. So **no row white left of a column has that column repeat, from
time 0, a word of primitive length up to 26 with a black letter**: a check fails within 63 steps of its first black
letter, whatever the row holds right of the column, finite or not.

In the pinned kit's terms
([`Rule30Coupled`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30Coupled.lean)),
for each column $\omega$ that repeats such a word from time 0, `Coupled ω s x` fails for the white left half $s$ and
every right half $x$, finite or not: at a black letter of $\omega$ the update that `Coupled` asks for is the
black-phase check, whatever $x$ is. These are the cases with the white left half of `CQ ω`, the open question that no
finite left half and finite right half are coupled to $\omega$; `CQ ω` for every periodic $\omega$ with a black letter
gives Problem 1 (`problem1_of_CQ`). The result settles those cases for every $\omega$ of period at most 26 with a black
letter, and `CQ ω` also needs every other finite left half.

| length | words with letter 0 black | first failure before time 8 | before 16 | before 32 | latest failure |
|---:|---:|---:|---:|---:|---|
| 1 to 6 | 53 | 53 | 53 | 53 | 7, for 1101 |
| 7 | 63 | 60 | 63 | 63 | 14, for 1100000 |
| 10 | 495 | 463 | 493 | 495 | 20 |
| 16 | 32,640 | 30,601 | 32,454 | 32,626 | 33 |
| 20 | 523,770 | 491,034 | 520,884 | 523,737 | 40 |
| 21 | 1,048,509 | 982,976 | 1,042,733 | 1,048,435 | 63, for 110000000000000000001 and three others |
| 22 | 2,096,127 | 1,965,119 | 2,084,577 | 2,096,097 | 57 |
| 25 | 16,777,200 | 15,728,624 | 16,684,784 | 16,776,905 | 63 |
| 26 | 33,550,335 | 31,453,439 | 33,365,532 | 33,548,897 | 52 |

The latest first failure is 0, 4, 7, 5, 6, 14, 11, 18, 20, 30, 22, 26, 21, 23, 33, 34, 33, 32, 40, 63, 57, 45, 44,
63, 52 for the lengths 2 to 26, and 1 for the black word $1$. In the language of
[driver density](../diagonals/driver-density.md), the set $\Lambda_L$ of drivers that start black and pass every check
from the white left half holds no sequence that repeats a word of primitive length up to 26 from time 0.

**Which right halves.** For a center column $c$, some sequence $a$ in column 1 makes the columns $\le 0$ rebuilt
sideways from $c$ and $a$ white left of column 0 at time 0 (equivalently, column $-k$ white before time $k$ for every
$k \ge 1$, fronts that move one cell per step) exactly when the left half driven by $c$ from white passes every check.
Then $a(t) = c(t + 1) \oplus x_{-1}(t)$ at every white time of $c$, and $a$ is free at the black times.

- If the rebuilt columns are white left of 0 at time 0, they are the left half driven by $c$ from white, so at a
  black time $t$ its cell $-1$ is the rebuilt $c(t + 1) \oplus (1 \lor a(t)) = \lnot c(t + 1)$: the check.
- If every check passes, set $a$ at the white times as above. Then the rebuilt column $-1$,
  $c(t + 1) \oplus (c(t) \lor a(t))$, is $x_{-1}(t)$ at every time, at the black times by the check. Rule 30 is
  permutive in its left input, $x_{-1} = x' \oplus (x \lor x_{+1})$ (`Rule30Realization.rule_left`), so two adjacent
  columns rebuild every column to their left, and the rebuilt half is the driven one.
- A left half white at time 0 has column $-k$ white before time $k$ by the light cone, and the converse is the case
  of time 0.

Every column is realized beside every right half, with a left half that the two fix
(`Rule30Realization.column_realizable_unique`), so the right halves that give a white left half are those whose
column 1 takes the forced values. A sequence $a$ that a real right half produces also keeps the latch of
[LeftLatch](../../Rule30Open/Columns/LeftLatch.md) (a black cell right of the center is followed by the negation of
the center), so for such a row the checks are necessary, and the forced values must also keep the latch.

## Method

[computations/white_start.c](../../computations/white_start.c) runs the left half as bits from white, driven by the
word, and stops at the first failed check, for every primitive word of each length with letter 0 black (a word and its
rotations are run separately, so every phase is covered). Both buffers of the half start white for every word. The
tests compare the first failure of every word of length 1 to 11, the counts per time and the words that fail last
with the half run with `step` in Python, time by time.

**Control.** The single seed's left half is white at time 0, so its own center column passes every check. Its first
1,024 cells, read as one word, pass them through time 1,023 and first fail at time 1,024, where the word starts again.
A word made of its first $P$ cells passes them for $P - 1$ steps or more (it first fails at time 1, 4, 7, 5, 5, 7, 11,
9, 9, 11, 13, 13, 13, 20, 16, 16, 19, 19, 19, 25, 23 for $P = 2, \ldots, 22$), so a failure is not an artifact of the
test.

## What it means

The result covers one left half, the white one, for every word of primitive length up to 26 and every phase.
[LeftLatch](../../Rule30Open/Columns/LeftLatch.md) reduces every eventual period of the center column to a statement
about every finitely supported left half, with the check and two conditions on column 1; this tests the white half
against the check alone. The survey of [small left halves](left-half-every-block.md) tests every half of up to 18 to
100 cells, the white one among them, for the blocks of period 3, 5, 6, 7 and 9; here every block of length up to 26 is
tested, for the white half only.

The kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68) asks, as
the open `UBE`
([`Rule30BlackPhaseEscape`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30BlackPhaseEscape.lean)),
that every finite nonzero left start, driven by every periodic word with a black letter, fail a black-phase check.
`UBE` gives Problem 1 (`problem1_of_UBE`) and `CQ ω` for every periodic $\omega$ with a black letter (`CQ_of_UBE`). One
step after its first black time the white half is the start with one black cell at $-1$
(`Rule30DrivenLeft.L_first_black_driver_edge` there, which `CQ_of_UBE` uses). So the computation settles the instances
of `UBE` with that start and a word of primitive length up to 26 whose letter before time 0, read cyclically, and
letter at time 0 are both black, and no other instances. The single seed's own left half is not white at any time
$T \ge 1$, so the result excludes no eventual period of the single seed's center column. It complements
[no column repeats from time 0](../../negative-results/columns/periodic-from-start.md), which tests every column of
rows of up to 24 cells for periods up to 32: here the right half is arbitrary, and only a column with white cells to
its left is tested.

A Lean proof is wanted. Each length is a finite computation, since every word fails by time 63.

## Reproduce

```bash
python -m computations.white_start                  # every primitive word of length 1 to 22, and the control
python -m computations.white_start --max-length 26  # to length 26
```

The first command prints one line per length and the control in 2 to 4 seconds, the second in 27 to 45 seconds, on one
core of a shared machine of 4 cores.
