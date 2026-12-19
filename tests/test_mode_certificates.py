"""Tests for computations/mode_certificates.py: the strip step against Rule 30 on explicit cells, the limit sets against
the kit's certificate for 1 0^9 (label phase 2 at width 12), and the driven right half against explicit cells."""

from __future__ import annotations

import numpy as np

from computations import mode_certificates as mc


def step_cells(cells: list[int]) -> list[int]:
    """Rule 30 on the inner cells of a list, the ends held: cell i becomes cell i - 1 xor (cell i or cell i + 1)."""
    return [cells[i - 1] ^ (cells[i] | cells[i + 1]) for i in range(1, len(cells) - 1)]


def test_strip_successors_against_cells() -> None:
    """Every strip of 6 cells, with the center and the free cell either color, steps as Rule 30 on its cells."""
    K = 6
    succ = mc.strip_successors(K)
    for r in range(1 << K):
        for a in (0, 1):
            for z in (0, 1):
                cells = [a] + [(r >> i) & 1 for i in range(K)] + [z]  # center, cells 1 .. K, cell K + 1
                new = step_cells(cells)
                assert int(succ[(a, z)][r]) == sum(bit << i for i, bit in enumerate(new))


def test_limit_sets() -> None:
    """At width 12 the kit's word 1 0^9 leaves only phase 2 unforced, its certificate's label phase, while 1 0^8
    leaves every white phase from 2 on."""
    S9, sizes9 = mc.limit_set(9, 12)
    assert mc.unforced(9, 12, S9) == [2] and sizes9[-1] == 224
    S8, sizes8 = mc.limit_set(8, 12)
    assert mc.unforced(8, 12, S8) == [2, 3, 4, 5, 6, 7, 8] and sizes8[-1] == 393


def test_driven_column_against_cells() -> None:
    """Cell 1 of a right half beside 1 0^8, against Rule 30 on an explicit row whose cell 0 is set to the word."""
    steps = 200
    rng = np.random.default_rng(8)
    start = [int(b) for b in rng.integers(0, 2, 20)]
    x = sum(bit << i for i, bit in enumerate(start))
    column = mc.driven_column(x, 8, steps)
    w = mc.word(8)
    cells = [w[0]] + start + [0] * (steps + 2)  # cell 0, cells 1 .. 20, white beyond
    for t in range(steps):
        assert column[t] == cells[1]
        cells = [w[(t + 1) % len(w)]] + step_cells(cells + [0])
        assert len(cells) == steps + 23


def test_white_half_colors() -> None:
    """Beside 1 0^8 the white right half shows both colors at phases 2 and 3 late in its run."""
    column = mc.driven_column(0, 8, 20_000)
    rows = {phase: rest for phase, *rest in mc.last_colors(column, 8)}
    for phase in (2, 3):
        black, last_white, last_black = rows[phase]
        assert 0 < black and min(last_white, last_black) > 19_000
