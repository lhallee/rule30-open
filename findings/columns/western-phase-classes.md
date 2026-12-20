---
title: The kit's western phase test separates the phases of 8,440 of the 8,798 primitive necklaces of period 2 to 16 at its own sizes, of all but five with a strip of 10 or 12 cells at depth 63 and of all but 101010100 with a strip of at most 31 cells at depth at most 227, and for 101010100 the kit's ambiguity theorem implies that no strip separates its phases
category: columns
problems: [1]
status: computed
formalization: wanted
evidence: [computations/western_phases.py, computations/western_joint.py]
---

# The kit's western phase test separates the phases of 8,440 of the 8,798 primitive necklaces of period 2 to 16 at its own sizes, of all but five with a strip of 10 or 12 cells at depth 63 and of all but 101010100 with a strip of at most 31 cells at depth at most 227, and for 101010100 the kit's ambiguity theorem implies that no strip separates its phases

The kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68) asks, in
[`Rule30WesternPhaseReturns`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30WesternPhaseReturns.lean),
whether two phases of a block that the center repeats (the kit calls it a clock) can sit beside one western word, the
cells $-1, \ldots, -n$ (the test is under [Method](#method)). A necklace is a primitive block up to rotation. The kit's
Lean table runs the test on the 69 primitive necklaces of period 2 to 8 with an eastern strip of $K = 6$ cells and depth
$n \le 19$, and `no_short_period_of_returns` turns the table into a conditional result: under the open hypothesis
`CoprimeReturns`, that equal 19-cell western words recur after every cutoff at lags with gcd 1, no eventual period from
2 to 8. Call $d$ the **phase divisor** of a necklace of period $P$: the gcd of $P$ and of $q - p$ over the pairs of
phases $p < q$ that share a western word. The test separates the phases of the necklace when $d > 1$: two phases that
share a western word are then in one class mod $d$, and every lag between equal western words of $n$ cells after the
onset of the block is a multiple of $d$. Over all 8,798 primitive necklaces of period 2 to 16:

- **The kit's sizes.** At $K = 6$, $n = 19$, $d$ equals the kit's divisor on all 69 rows of its table, at each row's
  own depth (4 to 19) and at 19, and $d = P$ at $K = 7$, $n = 16$ on the eight blocks of its `sharpTable`. Of the
  8,798 necklaces, 8,440 have $d > 1$, of which 8,371 have period 9 to 16.
- **Deeper and wider.** At $K = 6$ the necklaces with $d > 1$ number 8,729 at $n = 24$, 8,780 at $n = 32$ and 8,785 at
  $n = 40$; at $K = 10$, $n = 19$, they number 8,459.
- **The five with $d = 1$.** Of the 13 with $d = 1$ at $K = 6$, $n = 40$, three have $d > 1$ at $K = 8$, $n = 63$
  (10111010100 with $d = 11$, 10101010100100 with $d = 14$, 1010100101010000 with $d = 16$) and five more at $K = 10$,
  $n = 63$ (100100110000 with $d = 12$, 1010101010100 with $d = 13$, and 101001000100000, 101010010101000 and
  101010101010100 with $d = 15$). The other five keep $d = 1$ at $K = 10$ and at $K = 12$, $n = 63$: **101010100,
  10110100000, 1111010111100, 1101111011100100 and 1100111110110100**. In each, every pair of phases that share a
  western word is the same distance apart around the period, 4 in the first three and 7 in the two of period 16, a
  distance prime to the period.
- **For one of the five no strip separates the phases.** The kit's main branch proves in
  [`Rule30WesternPhaseAmbiguity`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30WesternPhaseAmbiguity.lean)
  that the block 001010101 has phases 0 and 4 above one infinite western half, in two Rule 30 histories
  (`western_phase_ambiguity`). The western word of a history is consistent with its own phase at every $K$ and $n$
  ([Method](#method)), so those two phases share a western word at every size, and $d = 1$ at every strip and depth.
  Phase $j$ of 101010100 is phase $j + 2$ of 001010101, so the kit's pair is the pair $\{2, 7\}$ of 101010100; at
  $K = 12$, $n = 63$ it is one of the 9 pairs, which in the kit's labels are $\{i, i + 4 \bmod 9\}$ for every $i$.
- **Wider strips separate the other four.** Decided one pair of phases at a time ([Method](#method)), the phases of
  1111010111100 are separated with $K = 13$ at $n = 61$ ($d = 13$): its pairs $\{2, 6\}$ and $\{4, 8\}$ share
  western words to depths 49 and 60. Those of 1101111011100100 are separated with $K = 13$ at $n = 59$ ($d = 16$): its
  five pairs share western words to depths 43 to 58. With $K = 12$ both keep $d = 1$ at $n = 400$. The phases of
  10110100000 are separated with $K = 28$ at $n = 227$ ($d = 11$): its four pairs share western words to depths 223 to
  226. Those of 1100111110110100 are separated with $K = 31$ at $n = 194$ ($d = 16$): its seven pairs share western
  words to depths 179 to 193.
- **No strip separates the four at depth 19.** At depth $n$ a strip of $K \ge n$ cells gives the answer of a whole
  eastern half-line, since its outer input reaches cell 1 only $K$ steps later. With $K = 20$ at $n = 19$, and with
  $K = 24$ at $n = 23$, the four keep $d = 1$, with the same pairs as at $K = 10$, $n = 63$. So western words of 19 or
  23 cells do not separate their phases beside any eastern half-line; the separations above use words of 59 to 227
  cells.

| $P$ | necklaces | $d > 1$ | $d = P$ | other $d$ at $K = 6$, $n = 19$ |
|---:|---:|---:|---:|---|
| 2 to 5 | 12 | 12 | 12 | |
| 6 | 9 | 9 | 8 | one with $d = 2$ |
| 7 | 18 | 18 | 18 | |
| 8 | 30 | 30 | 25 | five with $d = 4$ |
| 9 | 56 | 54 | 54 | two with $d = 1$ |
| 10 | 99 | 97 | 96 | two with $d = 1$, one with $d = 2$ |
| 11 | 186 | 180 | 180 | six with $d = 1$ |
| 12 | 335 | 327 | 306 | 8, 1, 2, 9, 9 with $d = 1, 2, 3, 4, 6$ |
| 13 | 630 | 599 | 599 | 31 with $d = 1$ |
| 14 | 1,161 | 1,116 | 1,066 | 45, 26, 24 with $d = 1, 2, 7$ |
| 15 | 2,182 | 2,092 | 2,037 | 90, 39, 16 with $d = 1, 3, 5$ |
| 16 | 4,080 | 3,906 | 3,709 | 174, 79, 50, 68 with $d = 1, 2, 4, 8$ |

**Periods 17 to 20.** Of the 102,213 primitive necklaces of period 17 to 20, 7,407 have $d = 1$ at $K = 6$, $n = 19$,
22 at $K = 8$, $n = 40$, 10 at $K = 10$, $n = 63$ and five at $K = 12$, $n = 63$. Wider strips separate the phases of
four of the five: 1010010100101001000 with $K = 13$ at $n = 53$, 10101000010101000000 with $K = 16$ at $n = 97$,
1010101001001010000 with $K = 17$ at $n = 96$ and 11001010101000000 with $K = 20$ at $n = 154$, and each keeps
$d = 1$ with one cell fewer at $n = 400$. The fifth, 1011000111111100000, keeps $d = 1$ with $K = 24$ at $n = 600$,
through the single pair of phases $\{2, 16\}$.

## Method

**The test.** The center reads a block of $P$ letters cyclically, letter $t \bmod P$ at time $t$, and its phase $p$
reads letter $(p + t) \bmod P$ at time $t$. A western word $u$ of $n$ cells is consistent with phase $p$ when:

1. the cells $-1, \ldots, -n$ follow Rule 30 with the block as the right neighbor of cell $-1$, which fixes cell $-1$
   at the times $0, \ldots, n - 1$ from $u$ and the block;
2. the gate $g(t) = c(t + 1) \oplus x_{-1}(t)$, which Rule 30 at the center makes equal to $c(t) \lor x_1(t)$, is
   produced at the times $0, \ldots, n - 1$ by a strip of $K$ cells $1, \ldots, K$, from any state at time 0 and with
   any cell $K + 1$ at every time: where the block is black the gate must be 1, and where it is white the strip's
   cell 1 must equal it.

These are the kit's `codes` and `check`: the kit encodes the strip as a set of states and recovers the west from each
gate sequence sideways. Both conditions hold in every Rule 30 history whose center reads the block, at every $K$ and
$n$ (for the kit's own rows this is its lemma `covers`). So if the center reads the block from some time on and the
western words at two later times $s < t$ agree, the phases at $s$ and $t$ share a western word and $d$ divides
$t - s$: that is the kit's `separate`, and with `western_return_divisor` it is how `no_short_period_of_returns` uses
the table.

**The search.** [computations/western_phases.c](../../computations/western_phases.c) builds the shared western word
cell by cell, cell $-(k + 1)$ at step $k$, keeping for each of the two phases the anti-diagonal of western cells that
the new cell fixes and the set of strip states, a bit set of $2^K$ bits, that the gates so far allow; a branch dies
when either set empties. The consistent words only shrink as $K$ or $n$ grows (a wider strip is a narrower one with a
particular outer input, and a deeper word restricts to a shallower one), so $d$ at $(K, n)$ divides $d$ at every larger
$K$ and $n$. A necklace with $d > 1$ keeps $d > 1$, and only the ones with $d = 1$ are retested at larger sizes.

**Pair by pair.** [computations/western_joint.c](../../computations/western_joint.c) decides the test for one pair of
phases. It keeps the western words consistent with both phases, one cell longer at each step, each with the two
anti-diagonals and the two sets of strip states, and the pair dies at the step where no word is left. On the pairs of
the four necklaces that intersect at $K = 10$, $n = 63$, at most two words survive at each step of the runs above, so
sets of $2^{31}$ states, 256 MB each, fit in memory.

**Checks.** The tests run the program against a direct Python version of the test, which tries every western word with
rows stepped by `step` and the strip's states as a set, for strips of 1 to 3 cells and depths 5 to 7: pair by pair on
ten words of period 2 to 6, and divisor by divisor on every primitive necklace of period 2 to 5. They also check it
against the kit's own divisors for the 69 necklaces of period 2 to 8 and its eight sharp rows. They check
`western_joint.c` against `western_phases.c` on every pair of phases of nine blocks, the four among them, at strips of
3 to 12 cells and depths 12 to 63, and that strips of 11 to 14 cells give one answer at depth 11. The kit's rows are
copied into [computations/western_phases.py](../../computations/western_phases.py) from its source at 55fc21d.

## What it means

The kit's argument, run on these divisors, gives conditional exclusions well past period 8. If `CoprimeReturns` held,
no necklace with $d > 1$ at $K = 6$, $n = 19$ could be the eventual period of the single seed's center column: 8,440
necklaces of period 2 to 16, against the 69 of period 2 to 8 that the kit proves, and 8,459 with $K = 10$. Read the
other way, this is the kit's `western_return_divisor`: under an eventual block with $d > 1$, any two equal 19-cell
western words after the onset are a multiple of $d$ apart. The kit proves it for its 69 rows; for periods 9 to 16 the
same argument runs on the divisors computed here. The same hypothesis for western words of 63 cells, which is
stronger, would exclude every necklace of period 2 to 16 but five, with a strip of 10 or 12 cells, and the same
hypothesis for western words of 227 cells every necklace but 101010100, with strips of up to 31 cells.

Strips of up to 12 cells at depth 63 leave those five. For 101010100 the kit's ambiguity theorem implies that no strip
and no depth separates its phases. The kit's `no_two_window_divisor` shows more: no divisor $g > 1$ of 9 holds for the
lags between equal western words when the two starting times lie in two separate Rule 30 histories, at any depth. So
no comparison of western words between times of different histories can exclude 101010100, and an exclusion through
equal western words must use that both times lie in the single seed's one history. For the other four, strips of 13
to 31 cells separate their phases at depths 59 to 227, but at depth 19 no strip does, so the kit's 19-cell hypothesis
cannot exclude them through this test. [NoSharedReadings](../../Rule30Open/Columns/NoSharedReadings.md) proves in Lean
that for these four the kind of witness the kit builds for 101010100, two histories that agree left of column 0 at
every date, does not exist. Whether `CoprimeReturns`
holds is also open; [western returns on the orbit](western-returns-orbit.md) measures it on the first $2^{22}$ times,
and [WesternReturns](../../Rule30Open/Columns/WesternReturns.md) gives it from white or striped segments at
arbitrarily late times, a stronger condition.

A Lean proof is wanted for the necklaces of period 9 to 16. The kit's rows hold a block of at most 8 letters and its
check asks for a period of at most 8, so this needs a wider row format and 8,371 more kernel checks at $K = 6$,
$n = 19$.

## Reproduce

```bash
python -m computations.western_phases --table         # the kit's rows against d at K = 6 and 7
python -m computations.western_phases --counts        # periods 2 to 16 at K = 6 and n = 19, 24, 32, 40
python -m computations.western_phases --unseparated   # the necklaces with d = 1, up to K = 12 at n = 63
python -m computations.western_phases --wide          # periods 2 to 16 at K = 10, n = 19
python -m computations.western_joint --narrow          # 1111010111100 and 1101111011100100 at K = 13
python -m computations.western_joint --exact 19       # the four at K = 20, n = 19
python -m computations.western_joint --exact 23       # the four at K = 24, n = 23
python -m computations.western_joint --wide           # 10110100000 at K = 28 and 1100111110110100 at K = 31
python -m computations.western_joint --periods        # periods 17 to 20
```

`--table` prints the comparison with the kit in under a second, `--counts` the table above and the deeper counts in 6
to 15 seconds, `--unseparated` the necklaces of the third item with their intersecting pairs and the kit's pair in 2.5
to 5 seconds, and `--wide` the count at $K = 10$ in 40 to 90 seconds, on one core of a shared machine of 4 cores.
`western_joint --narrow` prints the separations at $K = 13$ in under a second, `--exact 19` and `--exact 23` the pairs
at depths 19 and 23 in about 2 and 45 seconds, `--periods` the counts and separations of periods 17 to 20 in about 50
seconds, and `--wide` the separations at $K = 28$ and $K = 31$ in about 70 seconds and 15 minutes, the second with
2 GB of memory.
