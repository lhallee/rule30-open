"""Tests of computations.backward_entry: the C search against a search in Python that checks each predecessor with
`step`, the uniqueness of finite predecessors against every short half stepped with `step`, the half of 25 cells
against a forward run with `step`, against the states of the four traps for 001 at step 0 and against the literals of
`SmallHalf001.lean`, and the words of cell 1 at the steps of phase 1 against runs with `step` inside `trap001fifteen`
and `t001`."""

from __future__ import annotations

import collections
import random
import re

from computations import backward_entry as module
from computations.lock_chain import traps001_tables
from computations.rule30 import step
from tests.references import ROOT


def forward(word: str, phase: int, half: int) -> int:
    """One step of a finite right half (bit i is cell i + 1) whose center is the block's cell at `phase`: the row
    stepped with `step`, cells 1 on read back."""
    return step(int(word[phase % len(word)]) | half << 1) >> 1


def predecessor(word: str, phase: int, half: int) -> int | None:
    """The finite predecessor of a nonzero half at `phase`, at the phase before, cell by cell from the top, checked with
    `forward`; None if the center it needs is not the block's."""
    m = half.bit_length()  # the last black cell
    cells = [0] * (m + 2)  # cells[j] is cell j of the predecessor, cells[0] the center it needs
    cells[m - 1] = 1
    for i in range(m - 1, 0, -1):
        cells[i - 1] = ((half >> (i - 1)) & 1) ^ (cells[i] | cells[i + 1])
    before = (phase - 1) % len(word)
    if cells[0] != int(word[before]):
        return None
    x = sum(cells[j] << (j - 1) for j in range(1, m))
    assert forward(word, before, x) == half
    return x


def python_search(t: module.TrapTables, tail: int) -> module.Search:
    """The backward search of `module.search`, in Python."""
    period, starts, counts = len(t["word"]), [], collections.Counter()
    for s, (label, window) in enumerate(t["states"]):
        for tau in range(1 << tail):
            y, q, k = window | tau << t["cells"], label % period, 0
            while y and (x := predecessor(t["word"], q, y)) is not None:
                y, q, k = x, (q - 1) % period, k + 1
            counts[y.bit_length()] += 1
            starts.append({"last": y.bit_length(), "phase": q, "steps": k, "state": s, "tail": tau, "half": y})
    least = min(counts)
    kept = sorted((r for r in starts if r["last"] == least),
                  key=lambda r: (r["half"], r["phase"], r["steps"], r["state"], r["tail"]))
    return {"least": least, "starts": kept, "counts": dict(counts)}


def test_c_against_python() -> None:
    """The C search on `trap001fifteen` with tails below 2^4 against the search in Python: the same least last black
    cell, the same states and tails whose start has it, and the same counts; the half of 25 cells is their one
    start."""
    t = module.named_trap("trap001fifteen")
    found = module.search(t, 4, threads=1)
    assert found == python_search(t, 4)
    assert found["least"] == 25
    assert {(r["half"], r["phase"], r["steps"], r["state"], r["tail"]) for r in found["starts"]} == {
        (32476257, 1, 31, 85, 9)}


def test_predecessor_unique() -> None:
    """A finite half has at most one finite predecessor: for random halves whose last black cell is 12 and each phase,
    every half of at most 11 cells stepped with `step` against the one the cells from the top give."""
    rng = random.Random(30)
    for _ in range(6):
        half = rng.randrange(1 << 11, 1 << 12)
        for phase in range(3):
            before = (phase - 1) % 3
            found = [x for x in range(1 << 11) if forward("001", before, x) == half]
            x = predecessor("001", phase, half)
            assert found == ([] if x is None else [x])


def test_half_of_25_cells() -> None:
    """The half of 25 cells, run with `step`: at step 0 its first cells are a state of none of the four traps for 001
    at a label of phase 1; its first 52 cells are first a state of `trap001fifteen` at step 31, state 85, whose label
    reads the drive's phase; it is in none of the other three within 1,500 steps; and the literals of SmallHalf001.lean
    are these."""
    t = module.named_trap("trap001fifteen")
    half = int("1000011000110001111101111"[::-1], 2)
    assert half == 32476257
    row, phase = half, 1
    for name, u in traps001_tables():
        assert (phase, half) not in {(lab % 3, window) for lab, window in u["states"]}, name
    for s in range(31):
        row = forward("001", s + phase, row)
    label, window = t["states"][85]
    assert row & ((1 << 52) - 1) == window and label % 3 == (31 + phase) % 3
    assert module.first_entry(t, half, phase, 100) == (31, 85)
    assert module.first_entries(half, phase, 0) == dict.fromkeys(("t001W", "trap001fifteen", "trap001b", "trap001c"))
    assert module.first_entries(half, phase, 1500) == {"t001W": None, "trap001fifteen": (31, 85), "trap001b": None,
                                                       "trap001c": None}
    source = (ROOT / "Rule30Open" / "Columns" / "SmallHalf001.lean").read_text(encoding="utf-8")
    assert re.search(r"def half25 : Nat := 32476257\b", source)
    assert "rowN drive25 half25 31 % 2 ^ 52 = trap001fifteen.st 85" in source


def test_free_words() -> None:
    """Cell 1 at the steps of phase 1, read from runs with `step` once the half is in the trap: the half of 25 cells in
    `trap001fifteen` repeats 00011 and the white half in `t001` repeats 0000011, up to rotation, as `free_word` reads
    from the tables; two steps bring the half of 25 cells from phase 1 to phase 0, with 27 cells."""
    for name, half, phase, word in (("trap001fifteen", 32476257, 1, "00011"), ("t001W", 0, 0, "0000011")):
        t = module.named_trap(name)
        assert module.free_word(t) == word
        entry = module.first_entry(t, half, phase, 2000)
        assert entry is not None
        row, samples = half, ""
        for s in range(entry[0] + 18 * len(word)):
            if s >= entry[0] and (s + phase) % 3 == 1:
                samples += str(row & 1)
            row = forward("001", s + phase, row)
        cycle = samples[:len(word)]
        assert len(samples) == 6 * len(word) and samples == cycle * 6
        assert min(cycle[r:] + cycle[:r] for r in range(len(cycle))) == word
    row, steps = module.phase_zero(32476257, 1)
    assert steps == 2 and row == forward("001", 2, forward("001", 1, 32476257)) and row.bit_length() == 27
