"""Tests of computations.western_returns: the cells that the C program writes against rows stepped with `step`, the
waits and the latest coprime returns against direct searches over pairs of times, the continuing pairs against a count
over all pairs, and the returns after one step against rows with planted segments."""

from __future__ import annotations

import numpy as np

from computations import western_returns as wr
from computations.rule30 import step


def test_cells_against_step() -> None:
    """The 64 cells -63 .. 0 at each of the first 400 times."""
    n = 400
    cells = wr.seed_cells(n)  # (n,)
    row = 1 << n  # bit i = cell i - n
    for t in range(n):
        assert int(cells[t]) == (row >> (n - 63)) & ((1 << 64) - 1), t
        row = step(row)


def test_waits_against_pairs() -> None:
    """s_g(t) by a backward scan and W_g(T) by a search over pairs, on random words of three bits."""
    rng = np.random.default_rng(1)
    words = rng.integers(0, 8, size=160).astype(np.uint64)  # (160,)
    for g in (2, 3, 5):
        latest = wr.latest_coprime(words, g)  # (160,)
        for t in range(words.size):
            earlier = [s for s in range(t) if words[s] == words[t] and (t - s) % g]
            assert latest[t] == (earlier[-1] if earlier else -1), (g, t)
        wait = wr.waits(latest, 80)  # (81,)
        for T in range(81):
            t = next(t for t in range(T + 1, words.size)
                     if any(words[s] == words[t] and (t - s) % g for s in range(T, t)))
            assert wait[T] == t - T, (g, T)


def test_continuation_against_pairs() -> None:
    """The equal and continuing pairs of 5-cell western words over the first 300 times."""
    cells = wr.seed_cells(300)  # (300,)
    words = wr.west(cells, 5)  # (300,)
    pairs = [(s, t) for t in range(299) for s in range(t) if words[s] == words[t]]
    continuing = [(s, t) for s, t in pairs if words[s + 1] == words[t + 1]]
    assert wr.continuation(cells, 5) == (len(pairs), len(continuing))


def test_lag_one_against_planted_segments() -> None:
    """Rows with white, striped or random cells -20 .. 0: the 19-cell word returns after one step exactly for the
    white and striped ones, and `lag_one` names their kind."""
    rng = np.random.default_rng(2)
    plants = {"white": 0, "odd": sum(1 << (20 - j) for j in range(1, 21, 2)),
              "even": sum(1 << (20 - j) for j in range(0, 21, 2))}
    for trial in range(40):
        kind = ["white", "odd", "even", "random"][trial % 4]
        row = int(rng.integers(0, 1 << 62)) << 70 | int(rng.integers(0, 1 << 62))  # bit i = cell i - 100
        if kind != "random":
            cells = plants[kind] | (int(rng.integers(0, 2)) << 20 if kind == "odd" else 0)  # bit i = cell i - 20
            row = row & ~(((1 << 21) - 1) << 80) | cells << 80
        after = step(row)  # the next row, bit i = cell i - 100 again
        pair = np.array([(row >> 37) & ((1 << 64) - 1), (after >> 37) & ((1 << 64) - 1)], dtype=np.uint64)
        returns, kinds = wr.lag_one(pair)
        named = [name for name, times in kinds.items() if times.size]
        assert named == ([] if kind == "random" else [kind]), (trial, kind, named)
        assert returns.size == len(named), trial
