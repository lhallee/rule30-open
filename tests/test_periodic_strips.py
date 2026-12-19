"""Tests of computations.periodic_strips: the C program and the light-speed rows against rows run with Rule 30 on
rings here (all rows of each small period, numpy), against `row_white_density.periodic_strip_min`, against the
column map written out with `rule`, and against the cycles of `space_time_periodic`."""

from __future__ import annotations

import itertools
import numpy as np

from fractions import Fraction

from computations import periodic_strips as ps
from computations import space_time_periodic as stp
from computations.row_white_density import periodic_strip_min


def rule(a: int, b: int, c: int) -> int:
    """Rule 30 on a cell and its two neighbors, written out as the independent check."""
    return a ^ (b | c)


def ring_least(p: int, s: int, L_max: int) -> tuple[Fraction, Fraction]:
    """The least white density of 2 and of 4 adjacent columns over the rows of period L <= L_max with
    Phi^p(x)_i = x_(i+s), every row of each period run with Rule 30 on its ring for p L steps, a full time period of
    every column, since Phi^(pL)(x) = shift_(sL)(x) = x there."""
    def step(x: np.ndarray) -> np.ndarray:
        return np.roll(x, 1, axis=1) ^ (x | np.roll(x, -1, axis=1))

    best2, best4 = Fraction(2), Fraction(2)
    for L in range(1, L_max + 1):
        rows = ((np.arange(1 << L)[:, None] >> np.arange(L)) & 1).astype(np.int8)  # (2^L, L)
        cur = rows
        for _ in range(p):
            cur = step(cur)
        rows = rows[(cur == np.roll(rows, -s, axis=1)).all(axis=1)]  # (solutions, L)
        cur, w = rows, np.zeros(rows.shape, dtype=np.int64)  # (solutions, L)
        for _ in range(p * L):
            w += 1 - cur
            cur = step(cur)
        if len(w):
            two = w + np.roll(w, -1, axis=1)  # (solutions, L)
            four = two + np.roll(two, -2, axis=1)  # (solutions, L)
            best2 = min(best2, Fraction(int(two.min()), 2 * p * L))
            best4 = min(best4, Fraction(int(four.min()), 4 * p * L))
    return best2, best4


def test_columns_against_column_map() -> None:
    """The cycles of the column map for P <= 5, with the left column found from Rule 30 itself."""
    for P in range(1, 6):
        words = list(itertools.product((0, 1), repeat=P))

        def left(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
            return tuple(b for t in range(P) for b in (0, 1) if rule(b, u[t], v[t]) == u[(t + 1) % P])

        best = {J: Fraction(2) for J in range(1, 7)}
        done: set = set()
        for start in itertools.product(words, repeat=2):
            path, pair = [], start
            while pair not in done and pair not in path:
                path.append(pair)
                pair = (left(*pair), pair[0])
            if pair in path:  # a new cycle: its columns, going left
                cols = [q[0] for q in path[path.index(pair):]]
                whites = [P - sum(c) for c in cols]
                for J, i in itertools.product(best, range(len(cols))):
                    best[J] = min(best[J], Fraction(sum(whites[(i + j) % len(cols)] for j in range(J)), J * P))
            done |= set(path)
        assert {J: d for J, (d, _) in ps.columns(P).items()} == best


def test_columns_against_space_time_periodic() -> None:
    """The least white density of J = 1 .. 6 adjacent columns for P = 6 .. 8, from the cycles that
    `space_time_periodic.cycles` finds by repeated squaring of its own column map."""
    for P in range(6, 9):
        f = stp.column_map(P)  # (4^P,)
        _, label = stp.cycles(P)  # (c,)
        best = {J: Fraction(2) for J in range(1, 7)}
        for start in set(label.tolist()):
            whites, state = [], start
            while True:
                whites.append(P - bin(state >> P).count("1"))
                state = int(f[state])
                if state == start:
                    break
            for J, i in itertools.product(best, range(len(whites))):
                best[J] = min(best[J], Fraction(sum(whites[(i + j) % len(whites)] for j in range(J)), J * P))
        assert {J: d for J, (d, _) in ps.columns(P).items()} == best


def test_rings_against_row_white_density() -> None:
    """The rings of n <= 7 cells against `row_white_density.periodic_strip_min`, which runs every row of each period
    until it repeats."""
    rings = [ps.ring(n) for n in range(1, 8)]
    assert abs(float(min(r[0] for r in rings)) - periodic_strip_min(2, 7)[0]) < 1e-12
    assert abs(float(min(r[1] for r in rings)) - periodic_strip_min(4, 7)[0]) < 1e-12
    assert rings[6][:2] == (Fraction(3, 8), Fraction(7, 16))


def test_slopes_against_rings() -> None:
    """Families whose rows have period at most 15, against all rows of period at most that run here."""
    for p, s in [(1, 2), (1, 3), (1, -3), (2, -1), (2, 1), (2, -4), (3, 2), (4, -3)]:
        pair, four, longest = ps.slope(p, s)
        assert longest <= 15
        assert (pair, four) == ring_least(p, s, longest)


def test_part_cycles() -> None:
    """A part that is not one simple cycle is reported as such, with no endless walk: the states 0, 1, 2 with the
    edges 0 -> 1, 1 -> 0, 1 -> 2, 2 -> 1, beside the simple cycle 3 -> 4 -> 3, the loop 5 -> 5 and the path 6 -> 7."""
    src = np.array([0, 1, 1, 2, 3, 4, 5, 6])  # (8,)
    dst = np.array([1, 0, 2, 1, 4, 3, 5, 7])  # (8,)
    assert sorted(ps.part_cycles(src, dst, 8)) == [(False, [0, 1, 2]), (True, [3, 4]), (True, [5])]


def test_light_speed_against_rings() -> None:
    """The rows moving right at the speed of light for p <= 5, against all rows of period at most 12 run here."""
    for p in range(1, 6):
        lengths, simple, pair, four = ps.light_speed(p)
        assert simple and max(lengths) <= 12
        assert (pair, four) == ring_least(p, -p, 12)
