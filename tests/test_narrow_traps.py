"""Tests of computations.narrow_traps: the closure against one grown with `step` on whole rows, cell 1 at the white
labels and the apartness against direct checks, the widths around 111 cells, the pieces that the generator prints
against the text of NarrowTrap001.lean, and the words of cell 1 in `n111` and `trap001c` against runs with `step`."""

from __future__ import annotations

import re

from computations import narrow_traps as module
from computations.backward_entry import free_word
from computations.lock_chain import cut_rows, lean_entry, lean_winset, traps001_tables
from computations.rule30 import step
from tests.references import ROOT


def grown(states: list[tuple[int, int]], cells: int, modulus: int) -> set[tuple[int, int]]:
    """The closure of the states cut to `cells` cells, each move a step of the row with the center at bit 0, the
    window above it and the free cell beyond, read back with `step`."""
    mask = (1 << cells) - 1
    seen = {(label % modulus, window & mask) for label, window in states}
    todo = list(seen)
    while todo:
        label, window = todo.pop()
        for free in (0, 1):
            row = (label % 3 == 2) | window << 1 | free << (cells + 1)  # the block 001 is black at phase 2
            state = ((label + 1) % modulus, (step(row) >> 1) & mask)
            if state not in seen:
                seen.add(state)
                todo.append(state)
    return seen


def test_n111_against_step() -> None:
    """`n111` is the closure of `trap001b`'s states cut to 111 cells grown with `step`: 2,258 states, with labels
    modulo 21, cell 1 one value at each white label, and holding every state of `trap001b` so cut, which are 21
    states, one at each label."""
    traps = dict(traps001_tables())
    b, t = traps["trap001b"], module.n111()
    starts = {(label % 21, window & ((1 << 111) - 1)) for label, window in b["states"]}
    assert len(b["states"]) == 879 and len(starts) == 21 and {label for label, _ in starts} == set(range(21))
    states = grown(b["states"], 111, 21)
    assert len(states) == 2258 and set(t["states"]) == states
    white: dict[int, int] = {}
    assert all(white.setdefault(label, window & 1) == window & 1 for label, window in states if label % 3 != 2)
    assert all(t["states"][j] == (label % 21, window & ((1 << 111) - 1))
               for j, (label, window) in zip(module.state_map(b, t), b["states"]))


def test_apart() -> None:
    """`n111` against the other three traps, cut to the narrower width: no common window at a label of the same phase;
    its states agree with those of `trap001b` on 101 cells and not on 102; and at 101 cells, not at 100, they are apart
    from those of `trap001c`."""
    traps, t = dict(traps001_tables()), module.n111()

    def cut(states: list[tuple[int, int]], cells: int) -> set[tuple[int, int]]:
        return {(label % 3, window & ((1 << cells) - 1)) for label, window in states}

    for name in ("t001W", "trap001fifteen", "trap001c"):
        cells = min(111, traps[name]["cells"])
        assert not cut(t["states"], cells) & cut(traps[name]["states"], cells)
    assert cut(t["states"], 101) == cut(traps["trap001b"]["states"], 101)
    assert cut(t["states"], 102) != cut(traps["trap001b"]["states"], 102)
    assert module.core_width(t, traps["trap001b"]) == 101
    assert cut(t["states"], 100) & cut(traps["trap001c"]["states"], 100)
    assert not cut(t["states"], 101) & cut(traps["trap001c"]["states"], 101)
    assert module.separating_width(t, traps["trap001c"]) == 101


def test_scan_widths() -> None:
    """The scan of `trap001b` at 15, 16 and 111 cells: a closure that is no trap, one past the cap, and `n111`."""
    rows = module.narrow_scan("trap001b", range(15, 17), 50000) + module.narrow_scan("trap001b", range(111, 112))
    assert [(r["width"], r["size"], r["trap"]) for r in rows] == [(15, 43764, False), (16, None, None),
                                                                     (111, 2258, True)]
    assert rows[2]["apart"] == {"t001W": True, "trap001fifteen": True, "trap001c": True}


def test_lean_pieces() -> None:
    """Each piece that the generator prints is text of NarrowTrap001.lean, in this order: the header, `n111` packed by
    `lean_entry`, the map `bmapN` and the theorems on it (`lean_map`), the set `cert_trap001c_n111` of the states of
    `n111` cut to 101 cells (`lean_winset`), and the theorems at the end. The literal `bmapN` of the file, read back,
    is the map of `state_map`, and its entry for each state of `trap001b` is a state of `n111` with the same window cut
    to 111 cells and a label of the same phase."""
    text = (ROOT / "Rule30Open" / "Columns" / "NarrowTrap001.lean").read_text(encoding="utf-8")
    traps, t = dict(traps001_tables()), module.n111()
    pieces = [module.lean_header(t), lean_entry(t, "n111", 1 << 16), module.lean_map(t, traps["trap001b"], 101),
              lean_winset("cert_trap001c_n111", "001", 101, cut_rows((t,), 101), 1 << 16), module.FOOTER]
    at = 0
    for piece in pieces:
        assert piece in text[at:]
        at = text.index(piece, at) + len(piece)
    literal = re.search(r"def bmapN : Nat :=\s+(\d+)\s", text)
    assert literal is not None and "def bmap (i : Nat) : Nat := (bmapN >>> (12 * i)) % 2 ^ 12" in text
    packed, b = int(literal.group(1)), traps["trap001b"]
    bmap = [(packed >> (12 * i)) % (1 << 12) for i in range(len(b["states"]))]
    assert bmap == module.state_map(b, t)
    assert all(t["states"][j][0] % 3 == label % 3 and t["states"][j][1] == window & ((1 << 111) - 1)
               for j, (label, window) in zip(bmap, b["states"]))


def test_gate_words() -> None:
    """Cell 1 at the steps of phase 1, run with `step` from the right half of state 0 of `trap001b` and of `trap001c`,
    driven from the phase of its label: from step 0 it repeats a rotation of 0000011, the word that `free_word` reads
    from the tables of `n111` (which holds every half in `trap001b`) and of `trap001c`."""
    traps = dict(traps001_tables())
    for name, table in (("trap001b", module.n111()), ("trap001c", traps["trap001c"])):
        label, row = traps[name]["states"][0]
        phase, samples = label % 3, ""
        for s in range(3 * 7 * 6):
            if (s + phase) % 3 == 1:
                samples += str(row & 1)
            row = step(int("001"[(s + phase) % 3]) | row << 1) >> 1
        cycle = samples[:7]
        assert samples == cycle * 6 and min(cycle[r:] + cycle[:r] for r in range(7)) == "0000011"
        assert free_word(table) == "0000011"
