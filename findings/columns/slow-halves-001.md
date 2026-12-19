---
title: Cut from the states of the wide traps for 001, 2,363 halves enter none of the four traps by step 400,000, and every one enters n111
category: columns
problems: [1]
status: computed
formalization: not-applicable
evidence: [computations/entry001.py, computations/narrow_traps.py]
---

# Cut from the states of the wide traps for 001, 2,363 halves enter none of the four traps by step 400,000, and every one enters n111

[Traps001](../../Rule30Open/Columns/Traps001.md) reduces the word $001$ of least period three to entry into one of four
traps, pairwise apart: the kit's `t001` of 47 cells, `trap001fifteen` of 52, `trap001b` of 144 and `trap001c` of 304.
Every right half of at most 20 cells enters `t001` ([the census for 001](t001-census.md)), so small halves do not test
the other three. Here the halves are cut from the traps' own states: each state of `trap001fifteen`, `trap001b` and
`trap001c`, cut to its first $k$ cells for $k = 0, \dots, K$ and white beyond, driven by $001$ from the phase of its
label. That gives 5,487 distinct halves, each counted under the first trap, state and $k$ that give it, and each is run
to step 400,000 against all four traps:

| states cut from | halves | enter `t001` | enter `trap001fifteen` | enter `trap001b` | enter `trap001c` | in none by step 400,000 |
|---|---|---|---|---|---|---|
| `trap001fifteen` | 520 | 307 | 213 | 0 | 0 | 0 |
| `trap001b` | 2,511 | 945 | 0 | 1,230 | 0 | 336 |
| `trap001c` | 2,456 | 5 | 0 | 73 | 351 | 2,027 |

The 2,363 halves in no trap by step 400,000 have their last black cell between cells 88 and 302. They are the slowest
halves known here for the hypothesis of Traps001, entry into one of the four traps. Among the halves cut here, the one
with the fewest cells that enters a trap other than `t001` has 37 cells and enters `trap001fifteen` at step 10.

## Twenty-two of them, run further

For each of `trap001b` and `trap001c`, the halves cut from its states that enter no trap by step 400,000 and have at
most as many cells as the tenth fewest of them are run to step 3,000,000 (`slowest`): the 12 of 88 to 92 cells cut from
`trap001b`, four of them of 92 cells, and the 10 of 97 to 99 cells cut from `trap001c`. Two of them, state 251 of
`trap001c` cut to 99 and to 98 cells, enter `trap001b`, at steps 443,569 and 1,716,518. The other 20, state 251 cut to
97 cells among them, enter no trap by step 3,000,000.

## Every one enters n111

[NarrowTrap001](../../Rule30Open/Columns/NarrowTrap001.md) closes the states of `trap001b` cut to 111 cells to a trap
`n111` of 2,258 states with labels modulo 21. It holds every half that is in `trap001b`, and it is apart from the other
three traps. NarrowTrap001 proves in Lean that entry into one of `t001`, `trap001fifteen`, `n111` and `trap001c`
follows from entry into one of the four traps of Traps001 and still excludes $001$. Run against those four, each of the
2,363 halves enters `n111`, at a median step of 995: 2,349 by step 400,000 and the other 14 between steps 406,606 and
654,187.

A half in `n111` stays in it, and since `n111` is apart from `t001`, `trap001fifteen` and `trap001c`, the only one of
the four traps of Traps001 it can still enter is `trap001b`. For these halves, then, the hypothesis of Traps001 asks for
entry into `trap001b` from inside `n111`. At that step the half's first 111 cells are one of the 21 states of `trap001b`
cut to 111 cells, at a label of the right phase, and its cells 112 to 144 agree with that state as well. As a graph,
with an edge from each state to its move under each value of cell 112, `n111` is one strongly connected component
(`narrow_share`).

In `n111`, as in `t001` and `trap001c`, cell 1 at the steps of phase 1, which the kit's main branch calls the gate,
repeats a rotation of $0000011$ (NarrowTrap001, by computation from the traps' tables). The open hypothesis
`GateEntry` of the kit's main branch
([`Rule30EtherThreeGate`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30EtherThreeGate.lean),
at commit 55fc21d), which excludes $001$, asks that the gate of every finitely supported right half, from every phase,
eventually repeat $1100000$ or $11000$. Each of the 2,363 halves does so from its entry into `n111` on, by step
654,187.

Heuristic: with a fair coin in cell 112 at every step, the windows of `n111` are on those 21 states 1.256% of the time
in the long run, the share under the walk's stationary law (`narrow_walk`). With a fair coin further out, in cell 321,
and cells 1 to 320 stepped by the rule from their row at step 400,000, the 22 halves run to step 3,000,000 enter a trap
within 2,600,000 steps, the steps from 400,000 to 3,000,000, in 203 of 880 runs, 40 from each half, all of them
entries into `trap001b` (`slow_coin`). So by the coin about 5 of the 22 halves, 5.08 in expectation, would have
entered `trap001b` by step 3,000,000, where 2 have. With each half in `trap001b` at the share of its runs that enter,
independently of the others, the coin gives 2 or fewer with chance 0.086 (`at_most`). Run for up to 100,000,000
steps, the 100 runs from the row at step 400,000 of the half with the fewest cells, state 590 of `trap001b` cut to 88
cells, all enter `trap001b`, from 75,647 to 48,404,774 steps later, with a median of 6,665,951 (`coin_runs`, seed 1).
This is a heuristic: a finite half is one sequence, its cells beyond the window are not coins, and no theorem says they
behave like coins.

## What it means

Nothing here refutes or proves the hypothesis of Traps001, entry into one of the four traps, or its form with `n111`. No
half is shown to stay out of all four traps forever, and 2,361 of the 2,363 halves are not shown to enter one. Every one
of the 2,363 does enter one of `t001`, `trap001fifteen`, `n111` and `trap001c`, by step 654,187. So on these halves the
form with `n111` holds, and so does what `GateEntry` asks. The form with `trap001b` asks of the other 2,361 an entry
into `trap001b`, and for the 20 of them run with the coin, the heuristic puts that entry millions of steps out, beyond a
census. These 20, still out of all four traps at step 3,000,000, are the halves known here that stay out of them the
longest.

## Reproduce

```bash
python -m computations.entry001 --truncations --steps 400000 --threads 2 --save trunc.txt
```

```bash
python -m computations.entry001 --slow trunc.txt --steps 3000000 --threads 2
```

```bash
python -m computations.entry001 --narrow trunc.txt --steps 700000 --threads 2
```

```bash
python -m computations.entry001 --structure
```

```bash
python -m computations.entry001 --slow-coin trunc.txt --start 400000 --runs 40 --within 2600000 --seed 1 --threads 2
```

```bash
python -m computations.entry001 --coin trap001b 590 88 --start 400000 --runs 100 --steps 100000000 --seed 1 --threads 2
```

On 2 threads of a machine of 4 cores shared with other work, the truncations take about 30 minutes, since the 2,363
halves that enter no trap run to the step limit, and print the table, the range of the last black cells and the halves
with the fewest cells that enter a trap other than `t001`. `--slow` takes about 10 minutes and prints the 22 halves and
their entries. `--narrow` takes about a minute and a half and prints the entries into `n111`, and `--structure` takes a
second. `--slow-coin` takes about 8 minutes and prints, for each of the 22 halves, the runs that enter each trap, then
the coin's expected number of halves in a trap by step 3,000,000 and its chance of at most $k$ of them. The long coin
runs take 2.5 to 5 minutes and print the entries, with `--within` (2,600,000 by default) the number of runs that enter
within that many steps. tests/test_entry001.py checks the counts of the truncations and that each is its state's window
cut to its cells, `run_halves` and `direct_entry` against runs with `step` of every 200th truncation and of the half of
37 cells, `coin_runs` and `slow_coin` against a coin in Python with the same generator, `slowest` on a case made by
hand, `at_most` against a sum over every set of entries, and the walk on `n111` by a search of its strong connection in
both directions and its law as a fixed point.
