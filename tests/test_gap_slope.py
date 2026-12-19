"""Tests of computations.gap_slope: the class automata against the windows listed from concatenations of blocks, the C
search against the brute force on the windows of each class for k up to 40, the values that the finding quotes at the
first depths, the window counts against the listed windows and their growth against the entropy of the gap shift, the
example windows against the forced white run computed on the whole window, the class with no law against the theorems
and witnesses of `GapSlope.not_zeroRunBound_free` and `GapSlope.not_firstRunBound_free`, and the parity laws against
random long columns."""

from __future__ import annotations

import numpy as np

from computations import gap_slope as g


def automaton_windows(cls: str, length: int, first: bool) -> set[int]:
    """The windows of the class of this length that the automaton accepts, bit i being y(a + i)."""
    start, table = g.automaton(cls, first)
    found = set()
    for phase in ((0,) if first else (0, 1)):
        stack = [(0, 0, start)]  # (cells read, the window so far, the state)
        while stack:
            i, y, state = stack.pop()
            if i == length:
                found.add(y)
            elif (phase + i) % 2 == 0:
                stack.append((i + 1, y | (1 << i), state))  # an even time is black
            else:
                for cell in (0, 1):
                    nxt = table[state][1 - cell]  # u = !y at an odd time
                    if nxt >= 0:
                        stack.append((i + 1, y | (cell << i), nxt))
    return found


def column(y: int, k: int) -> int:
    """Column k of the window y by the kit's recursion, bit t being time t (exact while t + k <= the length of y)."""
    before, col = 0, y
    for _ in range(k - 1):
        before, col = col, (col >> 1) ^ (col | before)
    return col


def test_automata_against_blocks() -> None:
    """Each automaton accepts exactly the windows that concatenations of blocks give, for every length up to 24."""
    for cls in ("gap", "twowords"):
        for first in (False, True):
            for length in range(1, 25):
                assert automaton_windows(cls, length, first) == g.class_windows(cls, length, first), (cls, first)


def test_search_against_brute_force() -> None:
    """L_k and L0_k of the gap and twowords classes for k = 2 .. 40 against the brute force, and the first values."""
    for cls in ("gap", "twowords"):
        for first in (False, True):
            rows = g.longest_runs(cls, 40, first)
            assert [row.k for row in rows] == list(range(2, 41))
            assert [row.longest for row in rows] == [g.brute_longest(cls, k, first) for k in range(2, 41)], (cls, first)
    assert [row.longest for row in g.longest_runs("gap", 40)][:12] == [8, 2, 9, 2, 5, 3, 7, 1, 4, 4, 5, 3]
    assert [row.longest for row in g.longest_runs("gap", 40, True)][:12] == [0, 1, 8, 1, 0, 0, 4, 0, 2, 0, 0, 0]


def test_window_counts() -> None:
    """The search visits as many windows of length k - 1 as the concatenations of blocks give, for k up to 22, and over
    40 <= k <= 80 the counts of the gap class grow like 2^(h k), with h = log2(lambda) / 2 and lambda^5 = lambda^2 + 1,
    the fit that `window_summary` prints."""
    for cls in ("gap", "twowords"):
        for first in (False, True):
            phases = (0,) if first else (0, 1)
            listed = [sum(len(g.class_windows(cls, k - 1, first, (phase,))) for phase in phases) for k in range(2, 23)]
            assert [row.windows for row in g.longest_runs(cls, 22, first)] == listed, (cls, first)
    lam = max(root.real for root in np.roots([1, 0, 0, -1, 0, -1]) if abs(root.imag) < 1e-12)
    slope, _ = g.fit(g.longest_runs("gap", 80), windows=True)
    assert abs(slope - np.log2(lam) / 2) < 1e-3


def test_examples_attain_the_runs() -> None:
    """The example window of each depth is a window of the class, and extended by the forced values it gives a window
    of the class whose column k is white at its first L_k times."""
    for cls in ("gap", "twowords"):
        rows = g.longest_runs(cls, 30)
        for row in rows:
            k, n = row.k, row.k - 1
            y = sum(int(c) << i for i, c in enumerate(row.window))
            assert y in g.class_windows(cls, n, False)
            for i in range(row.longest):  # the forced value keeps column k white at time i
                y |= (column(y, k) >> i & 1) << (n + i)
                assert column(y, k) >> i & 1 == 0
            assert y in g.class_windows(cls, n + row.longest, False)


def test_no_law_reaches_the_cap() -> None:
    """With no law the white runs of every column k = 2 .. 14 reach the cap, as `GapSlope.not_zeroRunBound_free`
    proves. From 2 s1 they reach it at every k = 3 .. 14 other than 6, as `GapSlope.not_firstRunBound_free` proves,
    while L0_2 = 0 (`firstRunBound_two`) and L0_6 = 1. The witnesses of the theorems, the alternating column at odd k
    and the column white only at time 1 at k = 4 and even k >= 8, have column k white at every time they cover."""
    assert all(row.longest == 300 for row in g.longest_runs("binary", 14, cap=300))
    first = {row.k: row.longest for row in g.longest_runs("binary", 14, True, cap=300)}
    assert first == {2: 0, 6: 1} | {k: 300 for k in range(3, 15) if k != 6}
    one_white = sum(1 << t for t in range(400) if t != 1)  # times 0 .. 399
    alternating = sum(1 << t for t in range(0, 400, 2))  # times 0 .. 399
    for k in range(3, 80):
        if k != 6:
            col = column(alternating if k % 2 else one_white, k)
            assert col & ((1 << (401 - k)) - 1) == 0, k  # the times t with t + k <= 400


def test_parity_laws_on_random_columns() -> None:
    """The laws that `parity_laws` finds for k <= 12, col_1 = 1 at the even times, col_4 = col_8 = 0 at the odd times
    and col_9 = 1 at the even times, hold on random columns of the gap class of 2,000 times, built block by block, at
    every time they cover; at every other depth both values occur at both parities."""
    laws = {k: (even, odd) for k, even, odd in g.parity_laws("gap", 12) if (even, odd) != (None, None)}
    assert laws == {1: (1, None), 4: (None, 0), 8: (None, 0), 9: (1, None)}
    rng = np.random.default_rng(5)
    seen = {(k, parity): set() for k in range(1, 13) for parity in (0, 1)}
    for _ in range(4):
        u: list[int] = []
        while len(u) < 1000:
            u += [1, 0, 0] if rng.random() < 0.5 else [1, 0, 0, 0, 0]
        y = sum((1 << (2 * s)) | ((1 - bit) << (2 * s + 1)) for s, bit in enumerate(u[:1000]))  # times 0 .. 1999
        for k in range(1, 13):
            col = column(y, k)
            for t in range(2000 - k + 1):
                seen[(k, t % 2)].add(col >> t & 1)
    for (k, parity), values in seen.items():
        law = laws.get(k, (None, None))[parity]
        assert values == ({law} if law is not None else {0, 1}), (k, parity)
