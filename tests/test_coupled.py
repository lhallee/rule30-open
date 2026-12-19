"""Tests of computations.coupled: Psi against whole rows stepped with the rule and against the rebuild of `held_map`,
and the C program of `deep` against the kernel-checked literals of `WhiteRightHalf.lean` and against `psi`."""

from __future__ import annotations

import re
import numpy as np

from computations import absorption, coupled, held_map
from computations.rule30 import spacetime
from references import ROOT


def test_coupled_exact_death() -> None:
    """Psi against stepping whole rows: a left half equal to Psi(R) at depths 1 .. W and white beyond keeps the center
    on the word exactly until the first black depth of Psi(R) past W, for random words, phases, right halves and
    widths."""
    rng = np.random.default_rng(11)
    steps = 120
    for _ in range(40):
        word = coupled.WORDS[int(rng.integers(len(coupled.WORDS)))]
        phase, right, width = int(rng.integers(len(word))), int(rng.integers(1 << 10)), int(rng.integers(1, 60))
        row = coupled.psi(word, phase, right, steps)
        death = next(j for j in range(width, steps) if (row >> j) & 1) + 1
        middle = width + steps
        cells = np.zeros(middle + steps + 12, dtype=bool)  # (n,), the center at index `middle`
        cells[middle - width:middle] = [(row >> j) & 1 for j in reversed(range(width))]
        cells[middle] = word[phase] == "1"
        cells[middle + 1:middle + 11] = [(right >> i) & 1 for i in range(10)]
        column = spacetime(cells, death)[:, middle]  # (death + 1,)
        want = [int(word[(t + phase) % len(word)]) for t in range(death + 1)]
        assert column[:death].tolist() == want[:death] and column[death] != want[death]


def test_coupled_rebuilds() -> None:
    """Psi of the empty right half against the antidiagonal rebuild of `held_map` with the center as the boundary, and
    for 0011 at phase 2 against the left half of the kit's ether, which it equals from depth 1."""
    c, column = coupled.center("01", 1, 301), coupled.drive_column("01", 1, 0, 301)
    rebuilt, a1, a2 = 0, 0, 0
    for m in range(300):
        reading = ((c >> (m + 1)) ^ ((c >> m) | (column >> m))) & 1  # column -1 at time m, forced
        d = a1 | a2 | ((((c >> (m - 1)) & 1) << (m - 1)) if m else 0)
        bit = reading ^ ((d & ((1 << m) - 1)).bit_count() & 1)
        a1, a2 = held_map.next_diagonal(bit, d, m), a1
        rebuilt |= bit << m
    assert rebuilt == coupled.psi("01", 1, 0, 300)
    ether_left = sum(int(absorption.ETHER[-k % 7][2]) << (k - 1) for k in range(1, 701))
    assert coupled.psi("0011", 2, 0, 700) == ether_left
    assert coupled.ether_after("10001010111100") == 4 and coupled.ether_after("0010011") == 0


def as_number(cells: np.ndarray) -> int:
    """The number whose bit i is cells[i]."""
    # cells: (n,)
    return int.from_bytes(np.packbits(cells, bitorder="little").tobytes(), "little")


def test_deep_against_lean_and_psi() -> None:
    """`coupled_psi.c` against the literals `yBits` and `psiBitsLit` that the kernel checks in `WhiteRightHalf.lean`
    (column -1 at the times below 32,768 and Psi(empty) at the depths up to 32,768), against `psi`, which rebuilds the
    row beside the alternating center rather than the white wall, at a depth that is not a multiple of 64, and its white
    runs against `white_runs`."""
    source = (ROOT / "Rule30Open/PeriodTwo/WhiteRightHalf.lean").read_text(encoding="utf-8")
    y_lit = int(re.search(r"def yBits : Nat :=\n  0x([0-9a-f]+)\n", source).group(1), 16)
    psi_lit = int(re.search(r"def psiBitsLit : Nat :=\n  0x([0-9a-f]+)\n", source).group(1), 16)
    y, row = coupled.deep_empty(32768)  # (32768,), (32769,)
    assert as_number(y) == y_lit and as_number(row) == psi_lit
    _, short = coupled.deep_empty(1000)  # (1001,)
    assert as_number(short) == coupled.psi("01", 1, 0, 1000) << 1
    lengths, starts = coupled.run_lengths(row)
    assert coupled.record_runs(lengths, starts) == coupled.white_runs(psi_lit >> 1, 32768)
    assert coupled.record_runs(lengths, starts)[-1] == (12, 16529)
