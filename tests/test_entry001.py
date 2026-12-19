"""Tests of computations.entry001: the C census against `period_three.trap_entries` and against the counts that
findings/columns/t001-census.md quotes from it, `next_row` and the runs of given halves, `direct_entry` and the coin
beyond the window against runs with `step` and Python integers, `hazard`, `latest_halves`, `entry_counts`, `at_most`
and `slowest` on hand-made cases, `reading_step` against a list of the white steps, the truncations against the
traps' states, and the walk on `n111` against a direct check of its law and of its strong connection."""

from __future__ import annotations

import numpy as np

from computations import entry001 as module
from computations import period_three
from computations.lock_chain import TrapTables
from computations.rule30 import step

MASK64 = (1 << 64) - 1


def reference_entry(traps: list[tuple[str, TrapTables]], half: int, phase: int, steps: int,
                    start: int = 0) -> tuple[int, int]:
    """The first step up to `steps` at which the half, driven by 001 from `phase` and stepped with `step` (the center
    at bit 0), is in one of the traps, and the trap's index; steps counted from `start`."""
    sets = [((1 << t["cells"]) - 1, {(label % 3, window) for label, window in t["states"]}) for _, t in traps]
    for s in range(steps + 1):
        p = (s + start + phase) % 3
        for k, (mask, states) in enumerate(sets):
            if (p, half & mask) in states:
                return s, k
        half = step(int(p == 2) | half << 1) >> 1
    return -1, -1


def xorshift(state: int) -> int:
    """One step of xorshift64 (shifts 13, 7, 17), the generator of the C program's coin."""
    state ^= (state << 13) & MASK64
    state ^= state >> 7
    return state ^ (state << 17) & MASK64


def reference_coin(traps: list[tuple[str, TrapTables]], half: int, phase: int, start: int, width: int, run: int,
                   steps: int, seed: int) -> tuple[int, int]:
    """The coin model of `module.coin_runs` with Python integers and `step`: the half stepped `start` times, then cells
    1 .. width stepped with cell width + 1 drawn from the run's xorshift64 stream, a bit at a time from the lowest."""
    for s in range(start):
        half = step(int((s + phase) % 3 == 2) | half << 1) >> 1
    window, mask = half & ((1 << width) - 1), (1 << width) - 1
    sets = [((1 << t["cells"]) - 1, {(label % 3, w) for label, w in t["states"]}) for _, t in traps]
    state = (seed * 0x9E3779B97F4A7C15 + (run + 1) * 0xD1B54A32D192ED03) & MASK64 or 1
    for _ in range(20):
        state = xorshift(state)
    bits, left = 0, 0
    for t in range(steps + 1):
        p = (t + start + phase) % 3
        for k, (m, states) in enumerate(sets):
            if (p, window & m) in states:
                return t, k
        if left == 0:
            state = xorshift(state)
            bits, left = state, 64
        coin, bits, left = bits & 1, bits >> 1, left - 1
        window = (step(int(p == 2) | window << 1 | coin << (width + 1)) >> 1) & mask
    return -1, -1


def test_census_against_trap_entries() -> None:
    """Every half of at most 7 cells from each phase, within 1,500 steps: the C census, run on the starts and spread
    to the rows that follow them, against `period_three.trap_entries`, which steps every half with numpy and looks for
    the kit's `t001` alone; the halves that enter, enter `t001W`."""
    entry, trap = module.census(7, 1500, threads=1)
    keys = period_three.trap_keys()
    entered = 0
    for phase in range(3):
        want = period_three.trap_entries(list(range(1 << 7)), phase, 1501, keys)  # (128,), steps 0 .. 1,500
        assert entry[phase].tolist() == want.tolist()
        assert ((trap[phase] == 0) == (want >= 0)).all() and ((trap[phase] == -1) == (want < 0)).all()
        entered += int((want >= 0).sum())
    assert entered > 0


def test_census_against_quoted_counts() -> None:
    """Every half of at most 8 cells, to the end: all 256 enter `t001` in each phase, the latest at steps 172,529,
    110,529 and 108,771, with medians 16,808, 17,330 and 20,307, as the census in Python found
    (findings/columns/t001-census.md)."""
    entry, trap = module.census(8, 200000, threads=1)
    rows = module.summary(entry, trap)
    assert [row["entered"] for row in rows] == [[256, 0, 0, 0]] * 3
    assert [row["latest"] for row in rows] == [172529, 110529, 108771]
    assert [row["median"] for row in rows] == [16808, 17330, 20307]


def test_expand_and_hazard() -> None:
    """`expand` on hand-made records: the rows of a start enter one step after another, the rows of the white half
    from phase 0 run through the white halves at phases 1 and 2, and an entry beyond the horizon is none; `hazard` of an
    exact geometric law is its rate."""
    records = np.array([[0, 0, 10, 0]], dtype=np.int64)  # (1, 4): the white half from phase 0 enters at step 10
    entry, trap = module.expand(2, records)
    assert entry[0, 0] == 10 and entry[1, 0] == 9 and entry[2, 0] == 8  # (2, 0) steps to (0, 1)
    assert entry[0, 1] == 7 and trap[0, 1] == 0
    entry, _ = module.expand(2, records, steps=8)
    assert entry[0, 0] == -1 and entry[1, 0] == -1 and entry[2, 0] == 8
    rate = 0.01
    out = np.round(1e6 * np.exp(-rate * np.arange(301))).astype(np.int64)  # (301,), out after step 16,000 + j
    counts = np.append(out[:-1] - out[1:], out[-1])  # (301,), entering at step 16,001 + j, the rest at 16,301
    entries = np.repeat(16001 + np.arange(301), counts).reshape(1, -1)  # (1, 10^6)
    for a, b, found, left in module.hazard(entries, (16000, 16100, 16300)):
        assert abs(found - rate) < 1e-6 and left == out[b - 16000], (a, b, found)
    (_, _, found, left), = module.hazard(entries, (16300, 16400))
    assert left == 0 and np.isnan(found)


def test_latest_rows_and_readings() -> None:
    """`next_row` against `step` with the center of the phase, `latest_halves` and `entry_counts` on a hand-made
    table with a tie, and `reading_step` against the white steps of 001 from phase 0 listed one by one."""
    rng = np.random.default_rng(3)
    for half in rng.integers(1 << 40, size=50).tolist():
        for phase in range(3):
            assert module.next_row(phase, half) == step(int(phase == 2) | half << 1) >> 1
    entry = np.array([[5, 9, 9, 1], [7, 3, 0, 2], [4, 4, 4, 4]])  # (3, 4)
    assert module.latest_halves(entry) == [(9, [1, 2]), (7, [0]), (4, [0, 1, 2, 3])]
    assert module.entry_counts(entry, 0, 2, 9) == [(5, 1), (9, 2)] and module.entry_counts(entry, 1, 1, 2) == [(2, 1)]
    white = [t for t in range(10000) if t % 3 != 2]
    assert all(module.reading_step(n) == white[n] for n in range(6600))
    assert (module.reading_step(2000), module.reading_step(6553)) == (3000, 9829)


def test_at_most() -> None:
    """`at_most` against the sum over every subset of four events of the chance that exactly those happen."""
    chances = np.array([0.1, 0.25, 0.5, 0.9])  # (4,)
    want = np.zeros(5)  # (5,)
    for subset in range(16):
        picked = [(subset >> j) & 1 for j in range(4)]
        want[sum(picked)] += np.prod([p if b else 1 - p for p, b in zip(chances.tolist(), picked, strict=True)])
    assert np.allclose(module.at_most(chances), np.cumsum(want), atol=1e-15)


def test_slowest_takes_ties() -> None:
    """`slowest` with `count` 2 on hand-made truncations: for each wide trap the halves in no trap with at most as many
    cells as the second fewest, ties included, and none in a trap or cut from another trap."""
    cells = [("trap001b", 5), ("trap001b", 3), ("trap001b", 4), ("trap001b", 4), ("trap001b", 2),
             ("trap001c", 9), ("trap001c", 8), ("trap001c", 7), ("trap001fifteen", 1), ("trap001c", 6)]
    found: list[module.Truncation] = [{"phase": 0, "half": (1 << k) - 1, "trap": name, "state": i, "cells": k}
                                      for i, (name, k) in enumerate(cells)]
    result = np.full((len(found), 2), -1, dtype=np.int64)  # (10, 2)
    result[4] = (7, 0)  # the half of 2 cells from trap001b is in a trap
    result[9] = (3, 3)  # the half of 6 cells from trap001c is in a trap
    assert module.slowest(found, result, count=2) == [1, 2, 3, 7, 6]
    assert module.slowest(found, result, count=10) == [1, 2, 3, 0, 7, 6, 5]


def test_truncations_and_halves() -> None:
    """The truncations: 520, 2,511 and 2,456 halves from `trap001fifteen`, `trap001b` and `trap001c`, each a state's
    window cut to its cells; and `run_halves` and `direct_entry` on every 200th of them, within 600 steps, against
    `reference_entry`, with the half of 37 cells that enters `trap001fifteen` at step 10."""
    found = module.truncations()
    assert [sum(1 for r in found if r["trap"] == name) for name in module.SOURCES] == [520, 2511, 2456]
    traps = module.four_traps()
    tables = dict(traps)
    assert all(r["half"] == tables[r["trap"]]["states"][r["state"]][1] & ((1 << r["cells"]) - 1)
               and r["phase"] == tables[r["trap"]]["states"][r["state"]][0] % 3 for r in found)
    cells = "1101101101011111000100000000101100001"  # cell 1 first
    short = next(r for r in found if (r["phase"], r["half"]) == (1, int(cells[::-1], 2)))
    picked = [short] + found[::200]
    out = module.run_halves([(r["phase"], r["half"]) for r in picked], 600, threads=1)
    want = [reference_entry(traps, r["half"], r["phase"], 600) for r in picked]
    assert [tuple(row) for row in out.tolist()] == want
    assert [module.direct_entry(r["phase"], r["half"], 600, traps) for r in picked] == want
    assert want[0] == (10, 1) and len({k for _, k in want}) >= 3


def test_coin_against_python() -> None:
    """`coin_runs` with `t001W` and `trap001fifteen` and a window of 60 cells, from the white half after 40 steps of the
    rule, against `reference_coin`: the same entry in each run; and `slow_coin` from two halves after 30 steps, each
    with its own seed, the same way."""
    traps = module.four_traps()[:2]
    out = module.coin_runs(0, 0, 40, 3, 30000, seed=5, threads=1, width=60, traps=traps)
    want = [reference_coin(traps, 0, 0, 40, 60, run, 30000, 5) for run in range(3)]
    assert [tuple(row) for row in out.tolist()] == want
    assert any(e >= 0 for e, _ in want)
    halves = [(0, 0), (2, 0b1011)]
    out = module.slow_coin(halves, 30, 2, 20000, seed=6, threads=1, width=60, traps=traps)
    want = [[reference_coin(traps, half, phase, 30, 60, run, 20000, 6 + j) for run in range(2)]
            for j, (phase, half) in enumerate(halves)]
    assert [[tuple(row) for row in runs] for runs in out.tolist()] == want
    assert all(any(e >= 0 for e, _ in runs) for runs in want) and any(e < 0 for runs in want for e, _ in runs)


def test_narrow_walk() -> None:
    """The walk on `n111`: every state reaches every other and is reached from it, the law is a fixed point of the
    walk stepped with `np.bincount`, and its share on the 21 states of `trap001b` cut to 111 cells is 1.256%."""
    succ, on, law = module.narrow_walk()
    n = len(succ)
    for edges in (succ, None):
        graph: list[list[int]] = [[] for _ in range(n)]
        for a in range(n):
            for b in succ[a].tolist():
                if edges is None:
                    graph[b].append(a)
                else:
                    graph[a].append(b)
        seen, todo = {0}, [0]
        while todo:
            for b in graph[todo.pop()]:
                if b not in seen:
                    seen.add(b)
                    todo.append(b)
        assert len(seen) == n
    moved = np.bincount(succ.ravel(), weights=np.repeat(law / 2, 2), minlength=n)  # (n,)
    assert np.allclose(moved, law, atol=1e-12) and law.min() > 0 and abs(law.sum() - 1) < 1e-12
    assert int(on.sum()) == 21 and round(100 * float(law[on].sum()), 3) == 1.256
    assert module.narrow_share() == (1, 21, float(law[on].sum()))
