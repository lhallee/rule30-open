"""Narrower traps for 001: a trap's states cut to fewer cells and closed under both values of the cell beyond, and the
trap `n111` of `Rule30Open.Columns.NarrowTrap001`, the states of `trap001b` cut to 111 cells, so closed.

A trap for a block is a set of states, each a label and a window of the first K cells beside the center, that no move
leaves, under either value of cell K + 1, with label l reading the block at phase l modulo its period, and with cell 1
a function of the label at the white labels. Cut to W < K cells, the states of a trap need not be closed any more;
`narrow_closure` adds every state a move reaches until no move leaves the set, or until it passes a cap. When the
closure keeps cell 1 a function of the label (`lock_chain.is_lock`), it is a trap of W cells that holds every half in
the first trap: a half whose first K cells are a state of the trap has its first W cells in the closure, at the same
label. `narrow_scan` does this at each width of a range and says, against each of the other three traps for 001 of
`Rule30Open.Columns.Traps001`, whether the two are apart: no state of one, cut to the narrower width, is a state of
the other so cut at a label of the same phase.

`trap001b` cut to 111 cells closes with 2,258 states, labels modulo 21, and is a trap apart from `t001W`,
`trap001fifteen` and `trap001c`: that is `n111`. Cut to 111 cells, the 879 states of `trap001b` are 21 states, one at
each label, and `n111` is their closure. With at most 50,000 states, the closure of `trap001b` cut to W cells, for W
from 1 to 144, exists at 1 to 15 cells, where it is not a trap, and at 111 to 117 and 142 to 144 cells, where it is a
trap apart from the other three traps, so 111 is the least width at which it is a trap of at most 50,000 states. Cut
to their first 101 cells, the states of `n111` are those of `trap001b` so cut, seven windows at each phase
(`core_width`), and at 101 cells these are apart from the states of `trap001c` so cut (`separating_width`).
`lean_module` prints `NarrowTrap001.lean`: `n111` packed by `lock_chain.lean_entry`, the map from the states of
`trap001b` to those of `n111`, and the states of `n111` cut to 101 cells as a set of windows of `ReachRefuted`
(`lock_chain.lean_winset`), which `trap001c` avoids. In `n111`, `t001W`, `trap001b` and `trap001c` cell 1 at the steps
of phase 1 repeats 0000011, and in `trap001fifteen` 00011, up to rotation (`backward_entry.free_word`).

    python -m computations.narrow_traps   # trap001b and n111, that n111 is a trap, and the words of cell 1, about 1 s
    python -m computations.narrow_traps --scan trap001b 1 144   # closures by width, 5 to 10 s at the cap of 50,000
    python -m computations.narrow_traps --lean > Rule30Open/Columns/NarrowTrap001.lean   # the module, about 1 s
"""

from __future__ import annotations

import argparse
import functools
import sys

from typing import TypedDict

from tqdm.auto import tqdm

from computations.backward_entry import free_word
from computations.lock_chain import (
    TrapTables, cut_rows, is_lock, lean_entry, lean_number, lean_winset, relabeled_tables, traps001_tables,
)

N111_WIDTH = 111  # the width of `n111`, the least at which `trap001b` cut to it closes to a trap of <= 50,000 states


class NarrowRow(TypedDict):
    """One width of `narrow_scan`: the width, the closure's number of states (None past the cap), whether it is a trap
    (`lock_chain.is_lock`), and, for each other trap, whether the closure is apart from it (None past the cap)."""

    width: int
    size: int | None
    trap: bool | None
    apart: dict[str, bool | None]


def narrow_closure(t: TrapTables, cells: int, cap: int) -> set[tuple[int, int]] | None:
    """The states (label modulo the trap's modulus, window of `cells` cells) reached from the trap's states cut to
    `cells` cells under both values of the cell beyond, or None once there are more than `cap`."""
    word, modulus, mask = t["word"], t["modulus"], (1 << cells) - 1
    period = len(word)
    seen = {(label % modulus, window & mask) for label, window in t["states"]}
    todo = list(seen)
    while todo:
        label, window = todo.pop()
        here, after = int(word[label % period]), (label + 1) % modulus
        for free in (0, 1):
            wide = here | window << 1 | free << (cells + 1)  # bit 0 the center, bit cells + 1 the cell beyond
            state = (after, ((wide << 1) ^ (wide | (wide >> 1))) >> 1 & mask)  # one step of the rule
            if state not in seen:
                seen.add(state)
                todo.append(state)
                if len(seen) > cap:
                    return None
    return seen


def apart(states: set[tuple[int, int]], cells: int, t: TrapTables, period: int) -> bool:
    """Whether no state of `states`, cut to the narrower of `cells` and the trap's width, is a state of the trap so cut
    at a label of the same phase."""
    mask = (1 << min(cells, t["cells"])) - 1
    cut = {(label % period, window & mask) for label, window in t["states"]}
    return not any((label % period, window & mask) in cut for label, window in states)


def narrow_scan(name: str, widths: range, cap: int = 50000, progress: bool = False) -> list[NarrowRow]:
    """For each width, the closure of the trap of Traps001 named `name` cut to it (`narrow_closure`), whether it is a
    trap (`lock_chain.is_lock`), and whether it is apart from each of the other three traps."""
    traps = dict(traps001_tables())
    t, period = traps[name], len(traps[name]["word"])
    full = t["word"] * (t["modulus"] // period)  # the block at the trap's labels
    rows: list[NarrowRow] = []
    for width in tqdm(widths, desc=f"{name} cut", file=sys.stderr, disable=not progress, leave=False):
        states = narrow_closure(t, width, cap)
        if states is None:
            rows.append({"width": width, "size": None, "trap": None, "apart": {k: None for k in traps if k != name}})
            continue
        rows.append({"width": width, "size": len(states), "trap": is_lock(full, sorted(states), width),
                     "apart": {k: apart(states, width, u, period) for k, u in traps.items() if k != name}})
    return rows


@functools.cache
def _n111() -> TrapTables:
    """`n111`, computed once (`n111`)."""
    b = dict(traps001_tables())["trap001b"]
    states = narrow_closure(b, N111_WIDTH, 10 ** 6)
    assert states is not None
    return relabeled_tables(b["word"] * (b["modulus"] // len(b["word"])), N111_WIDTH, states)


def n111() -> TrapTables:
    """`n111`: the states of `trap001b` cut to 111 cells, closed under both values of cell 112, as tables
    (`relabeled_tables`, labels modulo 21). The tables are computed once, and each call gets its own copy of them."""
    t = _n111()
    return {"word": t["word"], "cells": t["cells"], "modulus": t["modulus"], "states": list(t["states"]),
            "successors": list(t["successors"]), "first": t["first"]}


def state_map(wide: TrapTables, narrow: TrapTables) -> list[int]:
    """For each state of `wide`, the index of the state of `narrow` whose window is its window cut to the narrower
    width, at the same label modulo the narrower trap's modulus."""
    index = {state: i for i, state in enumerate(narrow["states"])}
    mask = (1 << narrow["cells"]) - 1
    return [index[(label % narrow["modulus"], window & mask)] for label, window in wide["states"]]


def core_width(t: TrapTables, u: TrapTables) -> int:
    """The largest width at which the states of the two traps, cut to it, are the same windows at each phase."""
    width = 0
    while width < min(t["cells"], u["cells"]) and cut_rows((t,), width + 1) == cut_rows((u,), width + 1):
        width += 1
    return width


def separating_width(t: TrapTables, u: TrapTables) -> int | None:
    """The least width at which no state of one trap, cut to it, is a state of the other so cut at a label of the same
    phase, or None if they share a window at every width up to the narrower trap's."""
    for width in range(1, min(t["cells"], u["cells"]) + 1):
        if all(not set(a) & set(b) for a, b in zip(cut_rows((t,), width), cut_rows((u,), width))):
            return width
    return None


HEADER = """module

public import Rule30Open.Columns.Traps001

/-!
# A trap of 111 cells for `001` that holds `trap001b`, apart from the other three traps for `001`

[Traps001](Traps001.md) reduces `001` to entry into one of four traps, pairwise apart: the kit's `t001` (`t001W`),
`trap001fifteen`, `trap001b` and `trap001c`. Here `n111` is the set of states of `trap001b` cut to their first 111
cells and closed under both values of cell 112: {states} states with labels modulo 21. It passes the check of
WordTraps, every half in `trap001b` is in it at the same step, and it is apart from the other three. So entry into one
of `t001W`, `trap001fifteen`, `n111`, `trap001c` follows from entry into one of the four traps of Traps001 and still
excludes `001`, and entry into one of any three of them is false.

* `n111`, `n111_check`: the trap and its kernel check.
* `bmap`, `bmap_ok`, `absorptionSome_n111`: state `bmap i` of `n111` is state `i` of `trap001b` cut to 111 cells, with
  a label of the same phase, so entry into one of the four traps of Traps001 gives entry into one of `traps001n`.
* `traps001n`, `traps001n_excludes`: entry into one of `t001W`, `trap001fifteen`, `n111`, `trap001c` excludes `001`;
  `absorptionAny_of_traps001n`: it is entry into some trap of `001` that passes the check (`WTrap.AbsorptionAny`).
* `cert_t001W_trap001b_holds_n111`, `cert_trap001fifteen_trap001b_holds_n111`: the sets of windows of Traps001 that hold
  the states of `trap001b` cut to 47 and 52 cells, which `t001W` and `trap001fifteen` avoid, hold those of `n111` too;
  `cert_trap001c_n111`, with `_holds` and `_avoids`: the states of `n111` cut to 101 cells, which are those of
  `trap001b` so cut, by label, and which `trap001c` so cut avoids.
* `t001W_not_absorption_some_n`, `trap001fifteen_not_absorption_some_n`, `trap001c_not_absorption_some_n`: for each of
  the three, entry into one of the other three traps of `traps001n` is false. The fourth case, entry into one of
  `t001W`, `trap001fifteen`, `trap001c`, is `trap001b_not_absorption_some` of Traps001.

The tables come from `python -m computations.narrow_traps --lean`. The natural-language argument is
`NarrowTrap001.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open.NarrowTrap001

open Ruliology.CellularAutomata Rule30Open BitGame

"""

MAP = """
theorem n111_check : n111.check = true := by decide +kernel

/-- For each state `i` of `trap001b`, a state of `n111` ({bits} bits each). -/
def bmapN : Nat :=
  {packed}

def bmap (i : Nat) : Nat := (bmapN >>> ({bits} * i)) % 2 ^ {bits}

/-- State `bmap i` of `n111` is state `i` of `trap001b` cut to 111 cells, with a label of the same phase. -/
theorem bmap_ok : Rule30EtherThree.allBelowT (fun i => decide (bmap i < n111.n) &&
    (n111.st (bmap i) == trap001b.st i % 2 ^ 111) &&
    (n111.lab (bmap i) % 3 == trap001b.lab i % 3)) trap001b.n = true := by decide +kernel

/-- An encoding of `K` cells gives one of its first `K'` cells. -/
theorem encF_cut (F : Nat → Nat → Bool) (K K' t v : Nat) (hK : K' ≤ K)
    (h : Rule30EtherThree.EncF F K t 0 v) : Rule30EtherThree.EncF F K' t 0 (v % 2 ^ K') :=
  ⟨Nat.mod_lt _ (Nat.two_pow_pos _), fun i hi => by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    exact h.2 i (by omega)⟩

/-- The four traps with `n111` in place of `trap001b`. -/
def traps001n : List WTrap := [t001W, trap001fifteen, n111, trap001c]

/-- **Entry into one of the four traps of Traps001 gives entry into one of `traps001n`**: a half in `trap001b` is in
`n111` at the same step. -/
theorem absorptionSome_n111 (hA : WTrap.AbsorptionSome traps001) : WTrap.AbsorptionSome traps001n := by
  intro x n hfin φ
  obtain ⟨C, hC, t1, i, hi, hph, hr⟩ := hA x n hfin φ
  simp only [traps001, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact ⟨t001W, by simp [traps001n], t1, i, hi, hph, hr⟩
  · exact ⟨trap001fifteen, by simp [traps001n], t1, i, hi, hph, hr⟩
  · have h := Rule30EtherThree.allBelowT_spec bmap_ok i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hj, hst⟩, hlab⟩ := h
    refine ⟨n111, by simp [traps001n], t1, bmap i, hj, ?_, ?_⟩
    · show (t1 + φ) % 3 = n111.lab (bmap i) % 3
      rw [hlab]
      exact hph
    · rw [hst]
      exact encF_cut _ 144 111 t1 _ (by decide) hr
  · exact ⟨trap001c, by simp [traps001n], t1, i, hi, hph, hr⟩

/-- **Entry into one of `traps001n` excludes `001`.** -/
theorem traps001n_excludes (hA : WTrap.AbsorptionSome traps001n) :
    ¬ Rule30StripCertificates.EventuallyWord Rule30EtherThree.w001 := by
  refine absorption_some_excludes _ traps001n ?_ ?_ hA <;>
    simp only [traps001n, List.mem_cons, List.not_mem_nil, or_false] <;> rintro C (rfl | rfl | rfl | rfl)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact t001W_check
  · exact trap001fifteen_check
  · exact n111_check
  · exact trap001c_check

/-- **Entry into one of `traps001n` is entry into some trap of `001` that passes the check of WordTraps**
(`WTrap.AbsorptionAny` of Traps001). -/
theorem absorptionAny_of_traps001n (hA : WTrap.AbsorptionSome traps001n) :
    WTrap.AbsorptionAny Rule30EtherThree.w001 := by
  intro x n hfin φ
  obtain ⟨C, hC, t1, i, hi, hph, hr⟩ := hA x n hfin φ
  have hb : C.b = Rule30EtherThree.w001 ∧ C.check = true := by
    simp only [traps001n, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨rfl, t001W_check⟩
    · exact ⟨rfl, trap001fifteen_check⟩
    · exact ⟨rfl, n111_check⟩
    · exact ⟨rfl, trap001c_check⟩
  exact ⟨C, hb.1, hb.2, t1, i, hi, hph, hr⟩

/-! ### `n111` is apart from `t001W`, `trap001fifteen` and `trap001c` -/

/-- The states of `n111` cut to 47 cells are those of `trap001b` so cut: the set `cert_t001W_trap001b` of Traps001,
which `t001W` avoids, holds them. -/
theorem cert_t001W_trap001b_holds_n111 : cert_t001W_trap001b.holds n111 = true := by
  decide +kernel

/-- The states of `n111` cut to 52 cells are those of `trap001b` so cut: the set `cert_trap001fifteen_trap001b` of
Traps001, which `trap001fifteen` avoids, holds them. -/
theorem cert_trap001fifteen_trap001b_holds_n111 : cert_trap001fifteen_trap001b.holds n111 = true := by
  decide +kernel

/-- The states of `n111` cut to {width} cells, by label: the windows of `trap001b` so cut, none of them a window of
`trap001c` so cut at a label of the same phase. -/
"""

FOOTER = """
theorem cert_trap001c_n111_holds : cert_trap001c_n111.holds n111 = true := by
  decide +kernel

theorem cert_trap001c_n111_avoids : cert_trap001c_n111.avoids trap001c = true := by
  decide +kernel

/-- **Entry into one of `trap001fifteen`, `n111`, `trap001c` is false**: the right half of state 0 of `t001W` never
enters any. -/
theorem t001W_not_absorption_some_n : ¬ WTrap.AbsorptionSome [trap001fifteen, n111, trap001c] := by
  refine not_absorption_some_fwd _ t001W t001W_closed (by decide) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro C (rfl | rfl | rfl)
  · exact ⟨cert_t001W_trap001fifteen, rfl, rfl, by decide, by decide,
      cert_t001W_trap001fifteen_holds, cert_t001W_trap001fifteen_avoids⟩
  · exact ⟨cert_t001W_trap001b, rfl, rfl, by decide, by decide,
      cert_t001W_trap001b_holds_n111, cert_t001W_trap001b_avoids⟩
  · exact ⟨cert_t001W_trap001c, rfl, rfl, by decide, by decide,
      cert_t001W_trap001c_holds, cert_t001W_trap001c_avoids⟩

/-- **Entry into one of `t001W`, `n111`, `trap001c` is false**: the right half of state 0 of `trap001fifteen` never
enters any. -/
theorem trap001fifteen_not_absorption_some_n : ¬ WTrap.AbsorptionSome [t001W, n111, trap001c] := by
  refine not_absorption_some_fwd _ trap001fifteen trap001fifteen_closed (by decide) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro C (rfl | rfl | rfl)
  · exact ⟨cert_trap001fifteen_t001W, rfl, rfl, by decide, by decide,
      cert_trap001fifteen_t001W_holds, cert_trap001fifteen_t001W_avoids⟩
  · exact ⟨cert_trap001fifteen_trap001b, rfl, rfl, by decide, by decide,
      cert_trap001fifteen_trap001b_holds_n111, cert_trap001fifteen_trap001b_avoids⟩
  · exact ⟨cert_trap001fifteen_trap001c, rfl, rfl, by decide, by decide,
      cert_trap001fifteen_trap001c_holds, cert_trap001fifteen_trap001c_avoids⟩

/-- **Entry into one of `t001W`, `trap001fifteen`, `n111` is false**: the right half of state 0 of `trap001c` never
enters any. -/
theorem trap001c_not_absorption_some_n : ¬ WTrap.AbsorptionSome [t001W, trap001fifteen, n111] := by
  refine not_absorption_some_fwd _ trap001c trap001c_closed (by decide) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro C (rfl | rfl | rfl)
  · exact ⟨cert_trap001c_t001W, rfl, rfl, by decide, by decide,
      cert_trap001c_t001W_holds, cert_trap001c_t001W_avoids⟩
  · exact ⟨cert_trap001c_trap001fifteen, rfl, rfl, by decide, by decide,
      cert_trap001c_trap001fifteen_holds, cert_trap001c_trap001fifteen_avoids⟩
  · exact ⟨cert_trap001c_n111, rfl, rfl, by decide, by decide,
      cert_trap001c_n111_holds, cert_trap001c_n111_avoids⟩

end Rule30Open.NarrowTrap001
"""


def lean_header(t: TrapTables) -> str:
    """The start of `NarrowTrap001.lean`, up to the definition of `n111`, for the trap `t` (`n111`)."""
    return HEADER.replace("{states}", f"{len(t['states']):,}")


def lean_map(t: TrapTables, b: TrapTables, width: int, piece: int = 1 << 16) -> str:
    """The part of `NarrowTrap001.lean` from `n111_check` to the docstring of `cert_trap001c_n111`: the map from the
    states of `b` (`trap001b`) to those of `t` (`n111`) by `state_map`, packed in `bmapN`, the theorems on it, and the
    docstring of the set of windows of `width` cells."""
    bits = max(1, (len(t["states"]) - 1).bit_length())
    packed = lean_number(sum(j << (bits * i) for i, j in enumerate(state_map(b, t))), piece)
    return MAP.replace("{bits}", str(bits)).replace("{packed}", packed).replace("{width}", str(width))


def lean_module(piece: int = 1 << 16) -> str:
    """The text of `Rule30Open/Columns/NarrowTrap001.lean`: `lean_header`, `n111` (`lean_entry`), `lean_map`, the
    states of `n111` cut to the least width at which they are apart from `trap001c` (`separating_width`) as a set of
    windows by label modulo 3 (`lean_winset`), and the theorems (`FOOTER`)."""
    t, traps = n111(), dict(traps001_tables())
    width = separating_width(t, traps["trap001c"])
    assert width is not None
    return (lean_header(t) + lean_entry(t, "n111", piece) + lean_map(t, traps["trap001b"], width, piece)
            + lean_winset("cert_trap001c_n111", t["word"], width, cut_rows((t,), width), piece) + FOOTER)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--scan", nargs=3, metavar=("TRAP", "WMIN", "WMAX"),
                        help="the closures of a trap of Traps001 cut to each width from WMIN to WMAX")
    parser.add_argument("--cap", type=int, default=50000, help="the most states a closure may have")
    parser.add_argument("--lean", action="store_true", help="print Rule30Open/Columns/NarrowTrap001.lean")
    args = parser.parse_args()

    if args.lean:
        sys.stdout.write(lean_module())
        return
    if args.scan:
        name, low, high = args.scan[0], int(args.scan[1]), int(args.scan[2])
        for row in narrow_scan(name, range(low, high + 1), args.cap, progress=True):
            if row["size"] is None:
                print(f"{name} cut to {row['width']}: more than {args.cap} states", flush=True)
                continue
            others = ", ".join(f"{k} {'yes' if v else 'no'}" for k, v in row["apart"].items())
            print(f"{name} cut to {row['width']}: {row['size']} states, a trap: {'yes' if row['trap'] else 'no'}; "
                  f"apart from {others}", flush=True)
        return
    t, b = n111(), dict(traps001_tables())["trap001b"]
    mask = (1 << t["cells"]) - 1
    starts = {(label, window & mask) for label, window in b["states"]}
    trap = is_lock(t["word"] * (t["modulus"] // len(t["word"])), t["states"], t["cells"])
    print(f"trap001b: {len(b['states'])} states of {b['cells']} cells, labels modulo {b['modulus']}; cut to "
          f"{t['cells']} cells, {len(starts)} states at {len({label for label, _ in starts})} labels")
    print(f"n111: {len(t['states'])} states of {t['cells']} cells, labels modulo {t['modulus']}, a trap: "
          f"{'yes' if trap else 'no'}; its states agree with those of trap001b on their first {core_width(t, b)} cells")
    words = ", ".join(f"{name} {free_word(u)}" for name, u in [*traps001_tables(), ("n111", t)])
    print(f"cell 1 at the steps of phase 1 repeats, up to rotation (free_word): {words}")


if __name__ == "__main__":
    main()
