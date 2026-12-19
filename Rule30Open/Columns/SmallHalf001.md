---
title: The kit's AbsorptionT t001 fails at a right half of 25 cells, which enters trap001fifteen at step 31
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SmallHalf001
headline: [SmallHalf001.not_absorptionT_t001_25, SmallHalf001.half25_never_enters_t001, SmallHalf001.half25_enters_fifteen]
kit: new
kit_modules: [Rule30EtherThreeTrap, Rule30EtherThreeReach, Rule30EtherThree, Rule30Ether]
evidence: [computations/backward_entry.py]
---

# The kit's AbsorptionT t001 fails at a right half of 25 cells, which enters trap001fifteen at step 31

The kit reduces the word $001$ of least period three to entry into its trap `t001`, 815 states of the first 47 cells
beside the center with labels modulo 21: if every finitely supported right half driven by $001$, from any phase,
eventually has its first 47 cells in a state of `t001` whose label reads the drive's phase (`AbsorptionT t001`, open in
the kit), the center column is not eventually $001$ repeated. [Traps001](Traps001.md) refutes the entry with the right
half of a state of a second trap, `trap001fifteen` (52 cells, 153 states, labels modulo 15), whose last black cell is
cell 48 and which is in that trap from step 0. Here a right half of 25 cells refutes it: the half whose cells 1 to 25
are

$$1000011000110001111101111,$$

cell 1 first, white from cell 26 on, driven by $001$ from phase 1. At step 0 it is in none of the four traps for $001$
of Traps001, at step 31 its first 52 cells are a state of `trap001fifteen`, and that trap keeps them, so it never enters
`t001`. Every right half of at most 20 cells enters `t001`, in each phase ([the census for
001](../../findings/columns/t001-census.md), by computation), so the least last black cell of a finitely supported half
that never enters `t001` is between 21 and 25.

## Statement

Let $x$ be the right half above, with the center at step $t$ the cell of $001$ at phase $t + 1$.

- `SmallHalf001.not_absorptionT_t001_25`: $\lnot\,$`Rule30EtherThree.AbsorptionT t001`, the kit's own proposition
  about its own trap, refuted at $x$, with every cell after 25 white, and phase 1.
- `SmallHalf001.half25_never_enters_t001`: for every step $t$ and every state $i$ of `t001` whose label is congruent
  to $t + 1$ modulo 3, cells 1 to 47 of $x$ at step $t$ are not state $i$.
- `SmallHalf001.half25_enters_fifteen`: at step 31, cells 1 to 52 of $x$ are state 85 of `trap001fifteen`; its label,
  8, is congruent to $31 + 1$ modulo 3 (`half25_label`).

## Argument

1. **Entry.** Each step of a driven half reads one cell further, and the half is finite, so its row at step 31 is a
   finite computation: its cells 1 to 52 are state 85 of `trap001fifteen`, with label 8, and $8 \equiv 31 + 1 \pmod 3$.
2. **Staying.** A set that no move leaves keeps a half that is in it: from a state with label $l$, the half's next
   cells 1 to $K$ are the move of the state under the center at that step and the value of cell $K + 1$, and that move
   leads, under either value, to a state with label $l + 1$. By induction on the steps, this is `stays`. Both
   `trap001fifteen` and `t001` pass `closedCheck` (Traps001), so $x$ is in `trap001fifteen` at every step from 31 on.
3. **Never in `t001`.** Suppose cells 1 to 47 of $x$ at some step $t_1$ were a state of `t001` with a label of the
   right phase. By step 2 they would stay in `t001` from $t_1$ on, and at step $\max(t_1, 31)$ cells 1 to 52 would be a
   state of `trap001fifteen` whose first 47 cells are a state of `t001`, the two labels congruent modulo 3. No such
   pair exists: that is `fifteen_apart_t001` of Traps001, which compares all $153 \cdot 815$ pairs.
4. **The kit's statement.** `AbsorptionT t001` applied to $x$, $n = 25$ and phase 1 gives such a step and state.

At step 0, $x$ is in none of the four traps of Traps001, and run for 20,000 steps it enters none of them but
`trap001fifteen` (`first_entries`, by computation). The first part also follows from the steps above: $x$ is first in
`trap001fifteen` at step 31 (`first_entry`), and `t001`, `trap001b` and `trap001c` pass `closedCheck` and are apart from
`trap001fifteen` (Traps001), so a half in one of them at step 0 would stay there (step 2 of the argument) and could not
be in `trap001fifteen` at step 31.

The separation can be read from cell 1. In a trap for $001$, cell 1 at a white label is a function of the label, so a
half in the trap repeats it with the trap's period. At the steps of phase 1, cell 1 repeats $0000011$ in `t001` and
$00011$ in `trap001fifteen`, up to rotation (`free_word`, read from the traps' tables), so from step 31 on $x$ repeats
the second word. A half in both traps would repeat both words at the same steps, which two words of least periods 7
and 5 that are not constant cannot do.

**The backward search.** One step of Rule 30 takes a finite half with last black cell $p \ge 1$ to one with last black
cell $p + 1$, because the new cell $p + 1$ is $x_p \oplus (x_{p+1} \lor x_{p+2}) = 1$. So a finite predecessor of a half
$y$ with last black cell $m \ge 1$ has last black cell $m - 1$, and since the new cell $i$ is
$x_{i-1} \oplus (x_i \lor x_{i+1})$, its cells follow from the top: $x_{m-1} = 1$, cells $m$ and beyond white, and
$x_{i-1} = y_i \oplus (x_i \lor x_{i+1})$ for $i = m - 1$ down to 1. The value this gives to $x_0$ is the center the
predecessor needs, and the predecessor exists exactly when that is the cell of $001$ at the phase before. So a finite
half has at most one finite predecessor. Finite predecessors taken from a finite half, as long as there is one, end at a
half with none, its start, which has the least last black cell of the halves on the way. A finite half with last black
cell $m$ that is in `trap001fifteen` at step $s$ has, at that step, a state of the trap as its first 52 cells and no
black cell beyond cell $m + s$. Finite predecessors taken back from every state with every tail beyond its 52 cells that
ends by cell $52 + T$ pass every such half with $m + s \le 52 + T$, and end at its start. With $T = 20$, the least last
black cell over these starts is 25, and only $x$ has it: no finite half whose last black cell $m$ is below 25 is in
`trap001fifteen` at a step $s$ with $m + s \le 72$. The search covers `trap001fifteen` only; a half could avoid `t001`
by entering another trap, or none.

## In Lean

`Rule30Open.Columns.SmallHalf001`, in the namespace `Rule30Open.SmallHalf001`:

- `stays` is step 2 for any set of windows that passes `closedCheck` of [MissedTraps](MissedTraps.md), from any step
  and any state: it reads each state's two moves from the check (`edgeOK`), takes the center from the drive
  (`Rule30Ether.drv_col0`), and moves the encoding of the first $K$ cells one step with the kit's
  `Rule30EtherThree.encF_step`. It is the kit's `PTrap.invariant` (`Rule30EtherThreeTrap`) for a set of windows of
  WordTraps that passes only `closedCheck`, with any block and the driven half `drv`, and the induction of
  `never_enters_fwd` of [Traps001](Traps001.md) started at any state and any step.
- `half25`, `x25`, `drive25`, `x25_white` are the half as a number (bit $i$ is cell $i + 1$), as a function of the
  cell, its drive `wordAt3 w001 (t + 1)`, and its white cells beyond 25.
- `half25_window` is step 1, a kernel check (`decide +kernel`) of 31 steps of the kit's `Rule30EtherThree.rowN`, which
  steps a finite half as a number; `half25_label` checks the label; `half25_enters_fifteen` carries the window to the
  driven half through the kit's `rowN_eq_drv`.
- `half25_never_enters_t001` is step 3, with `stays` for `trap001fifteen` (`trap001fifteen_closed`) and for `t001W`
  (`t001W_closed`), the kit's `t001` as a trap of WordTraps, and with `fifteen_apart_t001`.
- `not_absorptionT_t001_25` is step 4.

The module checks with `lake env lean` in about a second and builds with `lake build Rule30Open.Columns.SmallHalf001`
in 1 to 3 seconds, with a peak of 315 to 330 MB, on a shared machine of 4 cores. Its three headline theorems, and
`stays`, use `propext` and `Quot.sound`.

## Relation to the kit

The pinned kit's `Rule30EtherThreeTrap` defines `t001` and `AbsorptionT`, proves that `AbsorptionT t001` excludes $001$
(`not_eventually_001_of_absorption`), and calls the entry open. It also proves step 2 for its own traps
(`PTrap.invariant`), and `stays` is that invariance for a set of windows of WordTraps that passes only `closedCheck`.
`Rule30EtherThreeReach` shows that the white half enters `t001` (`t001_reached`) and gives `rowN` and `rowN_eq_drv`,
which this module uses. Neither part of the pinned kit refutes the entry. This module refutes it with the kit's own
definitions, at a half of 25 cells that is in none of the four traps of [Traps001](Traps001.md) at step 0.

The kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68) refutes the
entry with the half of 48 cells of Traps001 (`Rule30EtherThreeNotAbsorption.not_absorptionT_t001`), and proves in Lean
that a half that enters `t001` or `trap001fifteen` has cell 1 at the steps of phase 1, which it calls the gate,
eventually repeating $1100000$ or $11000$ (`Rule30EtherThreeGate.gate_of_t001`, `gate_of_fifteen`). These are rotations
of the words read here by `free_word`. Neither the pinned kit nor its main branch has the half of 25 cells, which is in
no trap at step 0.

The half enters `trap001fifteen`, one of the four traps of Traps001, so it bears on neither of the hypotheses that
Traps001 proposes in place of the kit's: entry into one of the four traps (`WTrap.AbsorptionSome traps001`) and entry
into some trap of $001$ that passes the check of WordTraps (`WTrap.AbsorptionAny`). Both stay open.

## Relation to other work

D. Condrey's repository [dcondrey/rule30](https://github.com/dcondrey/rule30) (code under Apache-2.0, documents and data
under CC BY 4.0), at commit [3bf7ccf](https://github.com/dcondrey/rule30/tree/3bf7ccfb07807e80ab111d501e198134505c856f),
whose citation file asks that it be cited through its paper, [Condrey
(2026)](../../literature/rule-30.md#work-on-the-prize-problems-since-2019), reports in
`experiments/rule30/walls-period-3-4/RESULTS.md`, section 3.2, a census of the right halves driven by $001$ from phase
0, as a measurement: of all $2^{20}$ halves of at most 20 cells, run 12,288 steps, the 140,054 that settle all settle
onto one word, in which cell 1 is white at the steps of phase 0 and repeats $0000011$ at the steps of phase 1. That is
the word of `t001`. The half $x$ repeats $00011$ at the steps of phase 1 from step 31 on, the word of `trap001fifteen`,
and two steps on it is a right half of 27 cells driven from phase 0, $001110010100101010001110111$. The white cell 1 at
the steps of phase 0 is that repository's theorem `r30-w3-001-phase-zero-forcing` of its findings register, with a
written proof by an exhaustive cone and a shift in time, for every right half driven from phase 0, at the steps $3k$
with $k \ge 8$, which [PhaseZero001](PhaseZero001.md) checks in Lean for every start phase; this module does not use it.

## Reproduce

```bash
python -m computations.backward_entry --trap trap001fifteen --tail 20 --threads 2
```

The backward search with tails of up to 20 cells takes 25 to 80 seconds on 2 threads, with a peak of 65 MB, on a shared
machine of 4 cores. It prints the least last black cell of a start; the number of states and tails whose start has it,
17, one for each step from 31 to 47 at which $x$ is in the trap, and the number of distinct starts among them, one; the
half, its first entry into `trap001fifteen`, the traps of Traps001 it is in at step 0 (none), its first entries into the
four traps within 20,000 steps, and its form at phase 0; the number of states and tails by the last black cell of their
start; and the words of cell 1 at the steps of phase 1. With `--tail 12` the same half comes in 1 to 3 seconds.
`test_backward_entry` checks the C search against a search in Python with tails of up to 4 cells, the uniqueness of
predecessors against every half of up to 11 cells, the half by a run with `step` and against the states of the four
traps at step 0, the words of cell 1 by runs with `step` inside the two traps, and the literals of the module.
