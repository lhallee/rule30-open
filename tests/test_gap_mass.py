"""Tests for computations/gap_mass.py: the least horizons against an exhaustive run of every start of up to 16 cells,
stepped as arrays of cells with the wall held white and read by a transcription of the kit's acceptor, the one-pass
count against that transcription, the tree against the counts of the horizon table, and the certificate against the
module `GapMass.lean`."""

from __future__ import annotations

import random

import numpy as np

from pathlib import Path

from computations import gap_mass as gm


MODULE = Path(__file__).resolve().parent.parent / "Rule30Open" / "PeriodTwo" / "GapMass.lean"


def kit_trace(y: int, length: int) -> list[bool]:
    """The kit's `trace y length`: bit 0 of y, F y, F (F y), ..."""
    out = []
    for _ in range(length):
        out.append(bool(y & 1))
        y = (y >> 1) ^ (y | (y << 1))
    return out


def kit_accept(symbols: list[bool]) -> bool:
    """The kit's `accept`, transcribed clause by clause from `acceptRest` and `gateNext`."""
    gate = {(0, False): 1, (1, False): 2, (2, False): 3, (2, True): 0, (3, False): 4, (4, True): 0}

    def rest(flag: bool, age: int, w: list[bool]) -> bool:
        if not w:
            return True
        b, tail = w[0], w[1:]
        if flag:
            return b and rest(False, age, tail)
        nxt = gate.get((age, not b))
        return nxt is not None and rest(True, nxt, tail)

    if not symbols:
        return True
    return (not symbols[0]) and rest(True, 0, symbols[1:])


def death_all(width: int, steps: int) -> np.ndarray:
    """For every start of the given width (bit j of the row index is depth j + 1), the length of the shortest trace
    the acceptor rejects, or `steps + 1` if it takes all `steps` symbols, from rows of cells stepped with the wall."""
    n = 1 << width
    cells = np.zeros((n, width + steps + 2), dtype=bool)  # (n, bits); column j is depth j + 1
    rows = np.arange(n)  # (n,)
    for j in range(width):
        cells[:, j] = (rows >> j) & 1
    death = np.full(n, steps + 1, dtype=np.int64)  # (n,)
    age = np.zeros(n, dtype=np.int64)  # (n,)
    nxt_age = np.full((5, 2), -1, dtype=np.int64)  # (age, the symbol is 0) -> next age, -1 rejects
    for (a, zero), b in gm.GATE.items():
        nxt_age[a, int(zero)] = b
    for t in range(steps):
        sym = cells[:, 0]  # (n,)
        alive = death == steps + 1
        if t == 0:
            bad = sym
        elif t % 2 == 1:
            bad = ~sym
        else:
            new_age = nxt_age[np.clip(age, 0, 4), (~sym).astype(np.int64)]  # (n,)
            bad = new_age < 0
            age = np.where(alive & ~bad, new_age, age)
        death[alive & bad] = t + 1
        new = np.zeros_like(cells)
        new[:, :-1] = cells[:, 1:]  # bit j + 1
        left = np.zeros_like(cells)
        left[:, 1:] = cells[:, :-1]  # bit j - 1, white below bit 0
        cells = new ^ (cells | left)
    return death


def test_gap_len_against_kit() -> None:
    """`gap_len` agrees with the transcribed `accept` on every prefix length, for random starts."""
    rng = random.Random(30)
    for _ in range(300):
        y = rng.getrandbits(rng.randint(1, 60)) & ~1  # bit 0 white, so the first symbol is taken
        n = 60
        count = gm.gap_len(y, n)
        for m in range(n + 2):
            assert kit_accept(kit_trace(y, m)) == (m <= count)
    assert gm.gap_len(1, 10) == 0 and not gm.passes(1, 1)


def test_horizons_against_exhaustive_run() -> None:
    """The least horizon for M <= 6 is attained by a start of at most 16 cells, so it is the largest death over all
    starts of 16 cells; for every M <= 20 no start of 16 cells with at most M black cells passes the horizon."""
    width, steps = 16, 60
    death = death_all(width, steps)
    pop = np.array([bin(r).count("1") for r in range(1 << width)])
    rows = gm.horizons(20)
    assert [h for _, h, _, _ in rows[:7]] == [2, 3, 5, 9, 15, 18, 19]
    for m, h, _, _ in rows:
        best = int(death[pop <= m].max())
        assert best <= h
        if m <= 6:
            assert best == h


def test_tree_counts() -> None:
    """The tree of the module walks exactly the nodes counted by `horizons`."""
    rows = gm.horizons(gm.BLACK)
    assert rows[-1][1] == gm.HORIZON
    assert len(gm.tree_nodes(gm.HORIZON, gm.BLACK)) == sum(count for *_, count in rows) == 14436


def test_sharp_start() -> None:
    """The module's start with forty black cells passes 115 symbols and not 116, by the transcribed acceptor."""
    y = gm.horizons(gm.BLACK)[-1][2]
    assert bin(y).count("1") <= gm.BLACK
    assert kit_accept(kit_trace(y, gm.HORIZON - 1)) and not kit_accept(kit_trace(y, gm.HORIZON))


def test_certificate_in_module() -> None:
    """The module carries the generator's cut: its roots and the size of its top."""
    text = MODULE.read_text()
    roots, top = gm.chunks(gm.HORIZON, gm.BLACK, gm.LIMIT)
    assert len(roots) == 64 and top == 48
    entries = ", ".join(f"({r}, {y}, {n})" for r, y, n in roots)
    assert f"def cutRoots : List (Nat × Nat × Nat) := [{entries}]" in text
    r, y, n = roots[7]
    assert f"theorem cut_7 : tree {gm.HORIZON} {r} {y} {n} = true := by\n  decide +kernel" in text
