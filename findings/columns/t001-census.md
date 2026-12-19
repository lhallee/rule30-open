---
title: Every right half of up to 20 cells enters the kit's trap for 001, the latest after 300,980 steps
category: columns
problems: [1]
status: computed
formalization: partial
evidence: [computations/period_three.py, computations/lock_chain.py, computations/coin_lock.py, computations/entry001.py]
---

# Every right half of up to 20 cells enters the kit's trap for 001, the latest after 300,980 steps

For the word $001$ of least period three the kit has a trap for the driven right half
([`Rule30EtherThreeTrap`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30EtherThreeTrap.lean),
`t001`): 815 states of a strip of 47 columns, of which the first 38 repeat with period 21 and the last 9 absorb every
input. Once a right half is in it, cell 1 at the white steps, the steps at which the center is white, repeats, which
masked Jen forbids in a finite configuration, so $001$ is excluded if every finite right half enters
(`AbsorptionT t001`, which the kit states as open and which is false, as [below](#what-it-means) says). In Lean the
white half enters at step 1,270, 1,269 or 1,268 by phase ([EmptyRight](../../Rule30Open/Columns/EmptyRight.md)), and
so does every half white on its first 1,317 cells ([HighThree](../../Rule30Open/Columns/HighThree.md)). The kit reports
by computation that 18,258 tested halves entered, the slowest after about $2 \cdot 10^5$ steps. Here every right half
of at most 20 cells is tested, exactly, in each phase, against `t001` and the other three traps for $001$ of
[Traps001](../../Rule30Open/Columns/Traps001.md): all 3,145,728 enter `t001`, the latest at step 300,980, and none is in
one of the other three at any step.

## Census

Each half is stepped with the center repeating $001$ from the given phase, and enters a trap at the first step at which
its cells 1 to $K$, for the trap's width $K$, are a state of the trap whose label agrees with the drive's phase. The
four traps are closed and pairwise apart, so a half stays in the trap it enters and is never in another.

| phase | halves | entered | by step 1,300 | by 10,000 | by 50,000 | by 100,000 | median | mean | latest |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 1,048,576 | 1,048,576 | 30,067 | 352,469 | 939,230 | 1,038,011 | 16,070 | 22,688 | 300,980 |
| 1 | 1,048,576 | 1,048,576 | 29,889 | 352,498 | 939,233 | 1,037,727 | 16,036 | 22,668 | 300,197 |
| 2 | 1,048,576 | 1,048,576 | 29,978 | 352,217 | 938,977 | 1,037,693 | 16,095 | 22,707 | 300,196 |

Every half enters `t001`, and so never one of the other three traps. The halves that enter at the latest step of their
phase, cell 1 first, are $10000111011110110111$ from phase 0, $0010110101011010001$ from phase 1 together with the same
half with cell 20 black, and $01101001010100110111$ from phase 2. The last is one step of that half of 19 cells from
phase 1.

The census steps only its starts, the halves that are not one step of another half of the census. One step of a half
of at most 19 cells from one phase is a half of at most 20 cells from the next, and a step is one-to-one on finite
halves, so every half of at most 20 cells is, for some $k$, the row after $k$ steps of exactly one start, and it enters
$k$ steps before that start does, or at step 0. The $3 \cdot 2^{19} = 1{,}572{,}864$ starts are run to step
2,000,000, with every row looked up among the states of all four traps (`census_records`), and `expand` gives every
half its entry step.

The census of ten cells gives the same picture. In each phase all 1,024 halves enter, 938, 931 and 933 of them by step
50,000, with medians 15,914, 15,806.5 and 16,863.5 and the latest at steps 186,490, 186,489 and 172,527. The halves of
at most eight cells alone enter by steps 172,529, 110,529 and 108,771, with medians 16,808, 17,330 and 20,307.
`entry001` prints these numbers, and `period_three`, which steps every half and looks only for `t001`, gives the same
counts and latest steps at ten and at eight cells.

Entry steps come in groups that differ by multiples of 3, such as 1,258, 1,261, 1,264, 1,267 and 1,270 from phase 0 in
the census of ten cells (2, 5, 8, 10 and 1 halves): a half whose row after three steps is another half of the census
enters exactly three steps after that one. In the census of 20 cells the groups overlap: every step from 1,255 to 1,273
is the entry step of some half from phase 0, and the 3,145,728 halves have 106,180 distinct entry steps.

Heuristic: if a half outside the trap entered with the same small probability at every step after the first 1,260 or so,
entry steps past that point would be exponential, and the mean excess over step 1,260 would be $1/\ln 2 \approx 1.44$
times the median excess. The census of 20 cells gives 1.447, 1.449 and 1.446 by phase (`constant_rate`), and a constant
rate fitted to the mean leaves 1.00%, 0.99% and 1.00% of the halves out at step 100,000, where 1.01%, 1.03% and 1.04%
are. At ten cells the ratios are 1.454, 1.462 and 1.395, and 1.56%, 1.56% and 1.17% are out where the fit leaves 0.97%,
0.96% and 1.07%.

The rate can also be measured directly. Pooled over the phases, with $n_a$ halves out at step $a$ and $n_b$ at step $b$,
the rate $\ln(n_a / n_b)/(b - a)$ per step rises from $3.57 \cdot 10^{-5}$ on the steps 1,300 to 2,000 to
$4.24 \cdot 10^{-5}$ on the steps 3,000 to 4,000. On each of the nine stretches from step 4,000 to step 100,000, of
2,000 to 25,000 steps, it is between $4.49 \cdot 10^{-5}$ and $4.68 \cdot 10^{-5}$. On each of the three stretches of
25,000 steps from step 100,000 to step 175,000 it is between $4.46 \cdot 10^{-5}$ and $4.49 \cdot 10^{-5}$, with 1,125
halves still out at step 175,000. From step 175,000 to step 200,000 it is $5.14 \cdot 10^{-5}$, with 311 halves out at
step 200,000 (`hazard`). Over the whole of the steps 4,000 to 100,000 it is $4.63 \cdot 10^{-5}$, and over the steps
100,000 to 175,000 it is $4.48 \cdot 10^{-5}$. So from step 4,000 to step 175,000 entry is close to entry at a constant
rate per step, about 3% lower from step 100,000 on.

Heuristic: a fair coin in place of the cells beyond the trap enters it at about Rule 30's own rate. With cells 1 to 47
started as a half and cell 48 a fresh fair coin at every step, 50 runs of each half of at most eight cells from each
phase enter `t001` at a mean step of 25,735 and a median of 17,945 (`coin_entries`); the halves themselves, under Rule
30, enter at a mean of 22,825 and a median of 17,331 (`cut_entries`). Cut to its first $w$ cells, with the coin in cell
$w + 1$, the trap is entered at the same pace by both, within a factor of 2.1 at every width tried (the table below),
and the coin's exact rate per step, a factor of 0.98714 at 12 cells and 0.99734 at 20 on the chance of staying out
(`t001_coin`), gives mean times of 78 and 376 steps, in line with its runs. A coin conditioned on the phase and on up to
the last 12 cells of a window of 16, 18 or 20 cells, with chances counted over the 16,512,927 steps that the halves of
at most eight cells spend outside the trap within 50,000 steps, changes the rate of entry into the trap cut to the
window by 27% at most (`conditioned_coin`). As far as entry into `t001` goes, the cells beyond the trap behave like fair
coins. This is a heuristic: a finite half is one sequence, and no theorem says its cells behave like coins.

## How entry happens

Within a few hundred steps the columns next to the center repeat with the trap's period 21, but only on at most the
first 17 of them, and disturbances from the disordered region beyond keep breaking that core, which then forms again. A
half enters when the repeating region grows past about 40 columns, where the trap's absorbing columns form. For the half
with cell 2 black, from phase 0, the repeating region, sampled every 1,000 steps, reaches at most 17 columns before
step 34,000, often 0 or 1, and 45 columns at step 36,000, after entry at step 35,536 (`periodic_extent`). The first
step at which a half's first $w$ cells are those of a state of `t001` with the right label shows where the time goes,
for the 768 halves of at most eight cells and phases, and for the coin in cell $w + 1$ started from them:

| cells $w$ | 12 | 16 | 20 | 24 | 28 | 30 | 32 | 34 | 36 | 40 | 47 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Rule 30, mean | 119 | 190 | 356 | 1,221 | 2,424 | 9,411 | 12,720 | 21,233 | 21,645 | 22,567 | 22,825 |
| Rule 30, median | 80 | 140 | 250 | 1,040 | 1,883 | 8,710 | 9,270 | 16,457 | 16,725 | 17,324 | 17,331 |
| coin, mean | 87 | 273 | 420 | 1,115 | 4,859 | 8,481 | 9,132 | 23,862 | 32,151 | 33,986 | 25,735 |
| coin, median | 63 | 189 | 305 | 846 | 3,425 | 5,972 | 6,380 | 16,682 | 22,384 | 23,736 | 17,945 |

A half has the trap's first 20 cells within a few hundred steps and its first 34 only after some 20,000: entry is slow
because the trap is wide.

## What it means

No small half stays out, but entry for every finite half, the kit's `AbsorptionT t001`, is false: a half of 52 cells
that starts inside the second trap for $001$ of [WordTraps](../../Rule30Open/Columns/WordTraps.md), with labels modulo
15, stays in it and never enters `t001` ([Traps001](../../Rule30Open/Columns/Traps001.md), in Lean). No half of the
census does that, so a finite half that never enters `t001` has its last black cell beyond cell 20; a half of 25 cells,
which enters `trap001fifteen` at step 31, never enters `t001` ([SmallHalf001](../../Rule30Open/Columns/SmallHalf001.md),
in Lean), so the least such last black cell is between 21 and 25. Two more traps for $001$, of 144 and 304 cells, make
entry into one of any three of the four false too, and the route for $001$ becomes entry into one of the four, or into
some trap of $001$, which is open. The census cannot tell these from the kit's false statement, since every half of at
most 20 cells enters `t001`. The slowest halves known for the four traps are cut from the states of the two wide traps
([the slow halves for 001](slow-halves-001.md)). The census also shows why the route is hard in Lean: entry under $001$
is two orders of magnitude slower and far more spread out than under the words of period four, where every half of 20
cells enters within 1,959 steps ([the absorption census](absorption-census.md)), and a kernel check of one slow half
costs a computation of the size of [LongWindow](../../Rule30Open/Columns/LongWindow.md). The light cone of HighThree
turns each entry at step $t$ into entry for every half that agrees on cells $1, \dots, t + 47$, which for the slowest
halves of the census asks for a white stretch of more than $3 \cdot 10^5$ cells.

## Relation to other work

D. Condrey's repository [dcondrey/rule30](https://github.com/dcondrey/rule30) (code under Apache-2.0, documents and data
under CC BY 4.0), whose citation file asks that it be cited through its paper,
[Condrey (2026)](../../literature/rule-30.md#work-on-the-prize-problems-since-2019), reports a census of the right
halves driven by $001$ from phase 0, in the encoding used here, as a measurement: section 3.2 of
[`experiments/rule30/walls-period-3-4/RESULTS.md`](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/walls-period-3-4/RESULTS.md)
at commit [3bf7ccf](https://github.com/dcondrey/rule30/tree/3bf7ccfb07807e80ab111d501e198134505c856f), recorded as
`r30-w3-001-census-removal-rests-on-horizon` in its register of findings. There a half settles when cell 1 at the white
steps, read twice in each period, becomes periodic. Of the $2^{16}$ halves of at most 16 cells, 24,936 settle within
49,152 steps, all onto one word. The share not yet settled falls at a constant rate of about $6.9 \cdot 10^{-5}$ per
reading from reading 2,000 to reading 6,553, which at two readings in three steps is $4.6 \cdot 10^{-5}$ per step, and
at reading 6,553 it is 0.62 at every width from 8 to 16. All 300 of a sample of the others settle by reading 90,531, and
of the $2^{20}$ halves of at most 20 cells, the 140,054 that settle within 12,288 steps all settle onto the same word.
The repository says that nothing there proves that every half settles and that the census shows none that fails to.

The census here confirms that picture for the same $2^{20}$ halves, and for those of phases 1 and 2, with entry into
`t001` in place of settling. Every one of them enters `t001`, after which cell 1 at the white steps repeats with period
21, a rotation of the word of 14 readings in which the settled halves there end. Readings 2,000 to 6,553 are at steps
3,000 to 9,829. Over those steps the halves of the census enter at $4.50 \cdot 10^{-5}$ per step, and the $2^{16}$
halves of at most 16 cells from phase 0 at $4.41 \cdot 10^{-5}$, against $4.6 \cdot 10^{-5}$ for settling there.

## Reproduce

```bash
python -m computations.entry001 --census 20 --steps 2000000 --threads 2 --save census20.txt
```

```bash
python -m computations.entry001 --census 20 --records census20.txt --check 1000
```

```bash
python -m computations.entry001 --census 10 --steps 400000
```

```bash
python -m computations.period_three --trap --cells 10 --steps 400000
```

```bash
python -m computations.period_three --cut-profile --cells 8 --steps 2000000
```

```bash
python -m computations.period_three --conditioned-coin 20 --cells 8 --steps 50000
```

```bash
python -m computations.lock_chain --t001-coin
```

The numbers of the census of 20 cells are those that the first two commands print. The first is estimated at about 80
minutes of processor time, so about 40 minutes on 2 threads that have a core each: it takes 3 ms for each of its
1,572,864 starts, on average over 20,000 of them in 100 ranges of 200 consecutive starts at random places. It saves one
line per start. From the saved lines `--records` prints, in a few seconds, the table, every half that enters at the
latest step of its phase and which of them is one step of another, `constant_rate`, `hazard` on the stretches above and
on the steps of readings 2,000 to 6,553, the entry steps of phase 0 from 1,255 to 1,273 with their numbers of halves
(`entry_counts`), and the number of distinct entry steps. `--check 1000` steps directly the least half that enters at
the latest step of each phase and 1,000 halves drawn at random, one row at a time with Python integers and from the half
itself rather than from its start, and finds the same entry step and trap for every one, in about two and a half
minutes. The third command, `--census 10 --steps 400000`, gives the census of ten cells and the same lines in a few
seconds, and with `--census 8 --steps 200000` in place of its arguments it gives that of eight cells.
tests/test_entry001.py checks `census` against `trap_entries` of `period_three` at seven cells, the counts quoted above
at eight cells, `expand` on starts made by hand, `hazard` on an exact geometric law, `next_row` against `step`,
`latest_halves` and `entry_counts` on a case made by hand, and `reading_step` against a list of the white steps. The
census of ten cells by `period_three` takes about eight minutes; `--cells 8 --steps 300000` takes about four.
`trap_entries` reads the trap from the kit's source, and `periodic_extent` measures the repeating region;
tests/test_period_three.py checks the white half's entry steps against the kit, the trap's closure against rows stepped
one at a time, one slow entry, and `constant_rate` against values computed by hand and against the exponential law. The
table takes about six minutes; `test_cut_entries` checks `cut_entries` against halves stepped cell by cell and looked up
among the cut states, and `test_coin_entries` checks the coin's runs at 10 cells against its exact mean, summed from the
chance of staying out. The conditioned coin takes about 1.5, 3 and 13 minutes at 16, 18 and 20 cells
(`--conditioned-coin 16`, `18`, `20`); `test_beyond_stats` checks its counts against a direct count and
`test_biased_rate` its rate. The coin's exact factors take about a minute and a half; `test_t001_coin` checks them at 8
and 10 cells against the spectral radius of the coin's step built cell by cell.
