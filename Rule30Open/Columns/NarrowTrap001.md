---
title: The closure of the states of trap001b cut to 111 cells is a trap n111 of 2,258 states, so entry into one of t001, trap001fifteen, n111 and trap001c follows from entry into one of the four traps for 001 and excludes 001
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.NarrowTrap001
headline: [NarrowTrap001.n111_check, NarrowTrap001.absorptionSome_n111, NarrowTrap001.traps001n_excludes, NarrowTrap001.absorptionAny_of_traps001n, NarrowTrap001.t001W_not_absorption_some_n, NarrowTrap001.trap001fifteen_not_absorption_some_n, NarrowTrap001.trap001c_not_absorption_some_n]
kit: new
kit_modules: [Rule30EtherThreeTrap, Rule30EtherThree, Rule30Ether, Rule30StripCertificates]
evidence: [computations/narrow_traps.py]
---

# The closure of the states of trap001b cut to 111 cells is a trap n111 of 2,258 states, so entry into one of t001, trap001fifteen, n111 and trap001c follows from entry into one of the four traps for 001 and excludes 001

[Traps001](Traps001.md) reduces the word $001$ of least period three to entry into one of four traps, pairwise apart:
the kit's `t001` (written `t001W`), `trap001fifteen`, `trap001b` and `trap001c`. A trap is a set of states, each a
window of the first $K$ cells beside the center with a label, that no move leaves under either value of cell $K + 1$,
on which cell 1 is a function of the label at the labels where the block is white. `trap001b` has 144 cells, 879 states
and labels modulo 21. Cut to their first 111 cells, its states give 21 states, one at each label, which are not
closed; adding every state that a move reaches, under both values of cell 112, ends at a set `n111` of 2,258 states of
111 cells with labels modulo 21, which is a trap. A half whose first 144 cells are a state of `trap001b` has its first
111 cells in `n111` at the same step, and `n111` is apart from the other three traps. So, with `n111` in place of
`trap001b`:

- entry into one of `t001`, `trap001fifteen`, `n111` and `trap001c` follows from entry into one of the four traps of
  Traps001, and it excludes $001$;
- it gives entry into some trap of $001$ that passes the check of WordTraps, the hypothesis `WTrap.AbsorptionAny` of
  Traps001;
- entry into one of any three of the four is false.

Among the closures of `trap001b` with at most 50,000 states, 111 cells is the least width at which the closure is a
trap. For each width $W$ from 1 to 144, the closure of the states of `trap001b` cut to $W$ cells (`narrow_scan`) is:

| cells | states of the closure | a trap |
|---|---|---|
| 1 to 15 | 42 to 43,764 | no: cell 1 is not a function of the label at the white labels |
| 16 to 110 | more than 50,000 | not known |
| 111 to 117 | 2,258, 3,838, 6,362, 10,368, 17,135, 27,375, 44,690 | yes, apart from the other three |
| 118 to 141 | more than 50,000 | not known |
| 142 to 144 | 318, 518, 879 (`trap001b` itself) | yes, apart from the other three |

## Statement

A finitely supported right half is driven by a trap's block from phase $\varphi$ when the center at step $t$ is the
block's cell at phase $t + \varphi$. It enters one of a list of traps when, for some trap $C$ of the list, some step
$t$ and some state $i$ of $C$ whose label is congruent to $t + \varphi$ modulo the block's period, its first $K$ cells
at step $t$ are state $i$ (`WTrap.AbsorptionSome`, of [TrapPairs](TrapPairs.md)). Let `traps001` be
`[t001W, trap001fifteen, trap001b, trap001c]` and `traps001n` be `[t001W, trap001fifteen, n111, trap001c]`.

- `NarrowTrap001.n111_check`: `n111` passes the check of [WordTraps](WordTraps.md): every state's move under each value
  of cell 112 is a state whose label is the next modulo 21, and cell 1 is a function of the label at every label of
  phase 0 or 1.
- `NarrowTrap001.absorptionSome_n111`: if every finitely supported right half, from every phase, enters one of
  `traps001`, then every one enters one of `traps001n`.
- `NarrowTrap001.traps001n_excludes`: if every finitely supported right half, from every phase, enters one of
  `traps001n`, the center column of the single black cell is not eventually $001$ repeated.
- `NarrowTrap001.absorptionAny_of_traps001n`: under the same hypothesis, every finitely supported right half, from
  every phase, enters some trap of $001$ that passes the check of WordTraps (`WTrap.AbsorptionAny`).
- `NarrowTrap001.t001W_not_absorption_some_n`, `NarrowTrap001.trap001fifteen_not_absorption_some_n`,
  `NarrowTrap001.trap001c_not_absorption_some_n`: entry into one of `[trap001fifteen, n111, trap001c]`, of
  `[t001W, n111, trap001c]`, and of `[t001W, trap001fifteen, n111]` is false. With `trap001b_not_absorption_some` of
  Traps001, for `[t001W, trap001fifteen, trap001c]`, entry into one of any three of `traps001n` is false.

## Argument

1. **The trap.** `n111` is computed as the closure of the 21 states (`narrow_closure`), and the kernel checks the
   result (`n111_check`): each of the 2,258 states has its two moves among the states, with the next label, and cell
   1 takes one value at each label of phase 0 or 1.
2. **It holds `trap001b`.** For each of the 879 states $i$ of `trap001b` a state `bmap i` of `n111` has the first 111
   cells of state $i$ as its window and a label of the same phase modulo 3, which the kernel checks (`bmap_ok`). A half
   whose first 144 cells are state $i$ at step $t$ therefore has its first 111 cells equal to state `bmap i` at step
   $t$, with a label of the right phase. Entry into `trap001b` gives entry into `n111` at the same step, and the other
   three traps are in both lists, which is `absorptionSome_n111`.
3. **It excludes $001$.** Each of the four traps of `traps001n` has the block $001$ and passes the check, so entry into
   one of them is entry into some trap of $001$ that passes the check (`absorptionAny_of_traps001n`), and
   `absorption_some_excludes` of TrapPairs gives `traps001n_excludes`, as it gives `traps001_excludes` for the four
   traps of Traps001.
4. **It is apart from the other three.** Cut to 47 and to 52 cells, the states of `n111` are those of `trap001b`, so
   the sets of windows of Traps001 that hold the states of `trap001b` so cut, and that the states of `t001W` and
   `trap001fifteen` avoid, hold those of `n111` too. Cut to 101 cells, the states of `n111` are again those of
   `trap001b`, seven windows at each phase, and no state of `trap001c` cut to 101 cells is one of them at a label of
   the same phase; at 100 cells one is, so 101 is the least width that separates the two (`separating_width`).
5. **Three at a time.** A half that starts in a closed set stays in it, so the right half of state 0 of `t001W`, of
   `trap001fifteen` and of `trap001c` stays in its trap and never has its first cells, cut to the width of a set of
   step 4, in that set at a label of the right phase. So it enters none of the other three traps of `traps001n`; that
   is `not_absorption_some_fwd` of Traps001, with the sets of Traps001 for the other pairs.

## In Lean

`Rule30Open.Columns.NarrowTrap001`, in the namespace `Rule30Open.NarrowTrap001`, printed by
`python -m computations.narrow_traps --lean`:

- `n111` is the trap as a `WTrap` of WordTraps, its tables packed by `lean_entry` of `computations/lock_chain.py`, and
  `n111_check` is step 1, a kernel check (`decide +kernel`).
- `bmapN`, `bmap` and `bmap_ok` are the map of step 2 and its kernel check; `encF_cut` cuts the encoding of the first
  144 cells to the first 111; `traps001n` and `absorptionSome_n111` finish step 2.
- `traps001n_excludes` and `absorptionAny_of_traps001n` are step 3, the first through `absorption_some_excludes` with
  the checks `t001W_check`, `trap001fifteen_check`, `n111_check` and `trap001c_check`.
- `cert_t001W_trap001b_holds_n111` and `cert_trap001fifteen_trap001b_holds_n111` check that the sets
  `cert_t001W_trap001b` and `cert_trap001fifteen_trap001b` of Traps001 hold the states of `n111`; `cert_trap001c_n111`
  is the set of 21 windows of 101 cells, a `WinSet` of [ReachRefuted](ReachRefuted.md), with the kernel checks
  `cert_trap001c_n111_holds` and `cert_trap001c_n111_avoids`. That is step 4.
- `t001W_not_absorption_some_n`, `trap001fifteen_not_absorption_some_n` and `trap001c_not_absorption_some_n` are step
  5, each through `not_absorption_some_fwd` with `t001W_closed`, `trap001fifteen_closed` or `trap001c_closed`.

The module sets `Elab.async false`, so its kernel checks run one after another. It checks with `lake env lean` in 8 to
12 seconds and builds with `lake build Rule30Open.Columns.NarrowTrap001` in 12 to 21 seconds, with a peak of 600 to
650 MB, on a shared machine of 4 cores. Its headline theorems use `propext` (`n111_check`,
`absorptionAny_of_traps001n`), `propext` and `Quot.sound` (`absorptionSome_n111` and the three refutations), and
`propext`, `Classical.choice` and `Quot.sound` (`traps001n_excludes`).

## Relation to the kit

The pinned kit's `Rule30EtherThreeTrap` has one trap for $001$, `t001`, and the hypothesis `AbsorptionT t001`, which it
calls open and which is false ([Traps001](Traps001.md), [SmallHalf001](SmallHalf001.md)). The pinned kit has neither
`n111` nor any list of traps for $001$. Between the two hypotheses that Traps001 proposes in its place this module puts
a third: entry into one of `traps001` implies entry into one of `traps001n` (`absorptionSome_n111`), which implies entry
into some trap of $001$ that passes the check (`absorptionAny_of_traps001n`), which excludes $001$
(`not_eventually_001_of_absorption_any` of Traps001). The new hypothesis asks of each half only that it reach `n111`,
which holds every half in `trap001b`. Each of the 2,363 halves cut from the states of the wide traps that enter none of
the four traps by step 400,000 enters `n111` by step 654,187 ([the slow halves for
001](../../findings/columns/slow-halves-001.md), by computation). All three hypotheses are open.

The kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68) has two
weaker hypotheses of the same kind, both open, that also exclude $001$ (`Rule30EtherThreeGate`). `GateEntry` asks that
cell 1 at the steps of phase 1, which it calls the gate, of every finitely supported right half, from every phase,
eventually repeat $1100000$ or $11000$; `GatePeriodic` asks only that it be eventually periodic, and is the form for
$001$ of the first alternative of the kit's `Rule30Ether.Lock`, which is for period four ([the kit's pull
requests](../../literature/kit-pull-requests.md)). Its `gatePeriodic_of_some_trap` derives `GatePeriodic` from entry
into some checked trap for $001$ of the kit's form (`PTrap`) of positive width, its counterpart of
`WTrap.AbsorptionAny`. The gate repeats a rotation of $0000011$ in `t001W`, `n111` and `trap001c` and one of $00011$ in
`trap001fifteen` (by computation from the traps' tables, `free_word` of
[computations/backward_entry.py](../../computations/backward_entry.py), printed by
`python -m computations.narrow_traps`), so entry into one of `traps001n` gives `GateEntry`. The same branch proves that
every finitely supported right half enters `trap001` of `Rule30PeriodThreeEntry`, the least nonempty closed set of
windows of 14 cells read at the gate steps, and `Rule30PeriodThreeCoupled001`, at commit
[bd052be](https://github.com/WolframInstitute/Rule30PrizeKit/commit/bd052bef86f8e47d895920f8c06dc333b1a21d6a) of
December 17, 2026, bounds that entry at slope one when the whole row is white beyond some cell on the left; the kit
notes that nothing there excludes $001$ or $011$ or shows a gate to be periodic.

## Reproduce

```bash
python -m computations.narrow_traps --lean > Rule30Open/Columns/NarrowTrap001.lean
```

```bash
python -m computations.narrow_traps --scan trap001b 1 144
```

The module is printed in about a second, and the scan of the table above takes 5 to 10 seconds with a peak of 80 MB, on
a shared machine of 4 cores. `python -m computations.narrow_traps` prints the sizes of `trap001b` and of `n111`, that
`n111` is a trap, that its states agree with those of `trap001b` on their first 101 cells, and the word that cell 1
repeats at the steps of phase 1 in each of the five traps (`free_word`). `test_narrow_traps` checks `n111` against a
closure grown with `step` on whole rows, its cell 1 at the white labels and its map from `trap001b`, its apartness from
the other three traps by direct comparison of the cut windows, the scan at 15, 16 and 111 cells, that each piece the
generator prints, among them `n111`, the map `bmapN` and the set of 101 cells, is text of the module, and the words of
cell 1 in `n111` and `trap001c` against runs with `step`.
