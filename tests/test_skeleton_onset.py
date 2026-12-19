"""Tests of computations.skeleton_onset: the C cones against every row run cell by cell; the strip relaxation against a
naive greatest fixed point and naive backward layers, and against `reading_certificates.certificate`; what the free
column can do forever in the strip against a search of the graph of states from each state; the relaxation one period
at a time and the moves of the 4-cell prefixes against periods run cell by cell; the rank tables of PhaseZero001.lean
against the conditions of its `nodeOK`, with the windows stepped cell by cell; the module text against the template
filled with the tables and witnesses read from the file; the witnesses and random halves against direct runs; and the
spatially periodic halves against longer rows run cell by cell."""

from __future__ import annotations

import re
import numpy as np

from computations import skeleton_onset as so
from computations.reading_certificates import Spec, certificate, lean_tables
from tests.references import packed_fields


def cell_step(rows: np.ndarray, center: int, beyond: int = 0) -> np.ndarray:
    """One step of right halves stored cell by cell, cell j + 1 in column j, with the center `center` and the cell just
    beyond the array equal to `beyond`."""
    # rows: (n, L) uint8
    n = rows.shape[0]
    left = np.concatenate([np.full((n, 1), center, dtype=np.uint8), rows[:, :-1]], axis=1)  # (n, L)
    right = np.concatenate([rows[:, 1:], np.full((n, 1), beyond, dtype=np.uint8)], axis=1)  # (n, L)
    return left ^ (rows | right)  # (n, L)


def all_rows(length: int) -> np.ndarray:
    """Every row of `length` cells, row v with cell i + 1 equal to bit i of v."""
    v = np.arange(1 << length, dtype=np.int64)  # (n,)
    return ((v[:, None] >> np.arange(length)) & 1).astype(np.uint8)  # (n, length)


def pack(rows: np.ndarray) -> np.ndarray:
    """The rows as numbers, bit i the cell i + 1."""
    # rows: (n, L) uint8 -> (n,) int64
    return rows.astype(np.int64) @ (1 << np.arange(rows.shape[1], dtype=np.int64))


def test_cones_against_cell_steps() -> None:
    """The counts and least breaking rows of the C program to step 13, for both words, against every row of T + 1
    cells run cell by cell; a step with a breaking row has one three steps earlier, as the shift argument says."""
    tmax = 13
    for word, skeleton in so.SKELETONS.items():
        got = so.cones(word, tmax)
        expected = []
        for ph in range(3):
            for t in range(tmax + 1):
                p = (t + ph) % 3
                if skeleton[p] == "*":
                    continue
                rows = all_rows(t + 1)  # (2^(t + 1), t + 1)
                for s in range(t):
                    rows = cell_step(rows, int(word[(s + ph) % 3]))
                bad = np.flatnonzero(rows[:, 0] != int(skeleton[p]))
                expected.append((ph, t, p, 1 << (t + 1), len(bad), int(bad[0]) if len(bad) else -1))
        assert list(got) == expected
        broken = {(r[0], r[1]) for r in got if r[4] > 0}
        assert all((ph, t - 3) in broken for ph, t in broken if t >= 3)
    assert so.last_breaks("001", tmax) == {0: 12, 1: 11, 2: 13}


def naive_ranks(word: str, width: int) -> dict[tuple[int, int], int]:
    """The strip relaxation by sets: the greatest set of states on the skeleton that both successors keep, rank 0, and
    the backward layers; states without a rank are left out."""
    skeleton = so.SKELETONS[word]
    states = [(p, w) for p in range(3) for w in range(1 << width)]
    bits = all_rows(width)  # (n, width)
    succ = {}
    for p in range(3):
        nxt = [pack(cell_step(bits, int(word[p]), x)).tolist() for x in (0, 1)]
        for w in range(1 << width):
            succ[p, w] = [((p + 1) % 3, nxt[x][w]) for x in (0, 1)]
    keep = {(p, w) for p, w in states if skeleton[p] == "*" or w & 1 == int(skeleton[p])}
    while True:
        drop = {st for st in keep if any(nx not in keep for nx in succ[st])}
        if not drop:
            break
        keep -= drop
    layer, k = {st: 0 for st in keep}, 0
    while True:
        add = {st for st in states if st not in layer and all(nx in layer for nx in succ[st])}
        if not add:
            return layer
        k += 1
        layer.update({st: k for st in add})


def test_strip_ranks_against_naive_and_reading_certificates() -> None:
    """The good set and the ranks at width 7 for both words against the naive sets, and at width 9 for 001 against
    `reading_certificates.certificate` with the word 1 forbidden at phase 0, its good set at phase 0 the lift of A."""
    for word in so.SKELETONS:
        good, rank = so.strip_ranks(word, 7)
        layer = naive_ranks(word, 7)
        assert {(p, w) for p, w in zip(*np.nonzero(good), strict=True)} == {st for st, k in layer.items() if k == 0}
        assert all(rank[p, w] == layer.get((p, w), -1) for p in range(3) for w in range(1 << 7))
    good, rank = so.strip_ranks("001", 9)
    good_c, rank_c = certificate(Spec("001", (0,), 9, ("1",)))
    assert np.array_equal(good, good_c[:, :, 0]) and np.array_equal(rank, rank_c[:, :, 0])
    assert good[0].tolist() == [so.in_a(w & 15) for w in range(1 << 9)]  # at phase 0 the good set is the lift of A


def strip_graph(word: str, width: int) -> dict[tuple[int, int], list[tuple[int, int]]]:
    """The two successors of every state (phase, window of `width` cells) of the strip relaxation, stepped cell by
    cell with the cell beyond equal to 0 and to 1."""
    bits = all_rows(width)  # (n, width)
    succ = {}
    for p in range(3):
        nxt = [pack(cell_step(bits, int(word[p]), x)).tolist() for x in (0, 1)]
        for w in range(1 << width):
            succ[p, w] = [((p + 1) % 3, nxt[x][w]) for x in (0, 1)]
    return succ


def forever_sets(word: str, width: int) -> tuple[set[tuple[int, int]], set[tuple[int, int]]]:
    """By a search from each state: the states from which some path breaks the skeleton at infinitely many steps (it
    reaches a breaking state that reaches itself), and those from which some path keeps column 1 off the skeleton at
    every fixed step (inside the states off it or at a free phase, it reaches a state that reaches itself)."""
    skeleton = so.SKELETONS[word]
    succ = strip_graph(word, width)

    def reach(start: tuple[int, int], allowed: set[tuple[int, int]]) -> set[tuple[int, int]]:
        seen, todo = set(), [start]  # the states inside `allowed` reachable from `start` in one step or more
        while todo:
            for nx in succ[todo.pop()]:
                if nx in allowed and nx not in seen:
                    seen.add(nx)
                    todo.append(nx)
        return seen

    every = set(succ)
    off = {st for st in every if skeleton[st[0]] != "*" and st[1] & 1 != int(skeleton[st[0]])}
    loops = {st for st in off if st in reach(st, every)}
    breaks = {st for st in every if st in loops or reach(st, every) & loops}
    held = off | {st for st in every if skeleton[st[0]] == "*"}
    held_loops = {st for st in held if st in reach(st, held)}
    stays = {st for st in held if st in held_loops or reach(st, held) & held_loops}
    return breaks, stays


def test_strip_forever_against_search() -> None:
    """The forever sets of the strip relaxation at width 6, for both words, against the search of `forever_sets`; both
    lie inside the unranked states, which under 011 are exactly the states from which the free column can keep column
    1 off the skeleton forever, and under 001 those from which it can break the skeleton forever but not hold it
    off."""
    width = 6
    for word in so.SKELETONS:
        breaks, off = so.strip_forever(word, width)
        expected_breaks, expected_off = forever_sets(word, width)
        assert {(p, w) for p, w in zip(*np.nonzero(breaks), strict=True)} == expected_breaks
        assert {(p, w) for p, w in zip(*np.nonzero(off), strict=True)} == expected_off
        _, rank = so.strip_ranks(word, width)
        unranked = rank < 0  # (3, n)
        assert (breaks <= unranked).all() and (off <= breaks).all()
        assert np.array_equal(off if word == "011" else breaks, unranked) and unranked.any()
    assert not so.strip_forever("001", width)[1].any()


def period(rows: np.ndarray) -> np.ndarray:
    """Three steps of 001 from a first white step, cell by cell; the last three cells come out wrong."""
    for c in (0, 0, 1):
        rows = cell_step(rows, c)
    return rows


def test_periods_and_prefixes_against_cell_steps() -> None:
    """The relaxation one period at a time at width 7 against the naive sets with periods run cell by cell, its good
    set the lift of A; the moves of the 16 prefixes against periods of 7 cells; and the picture outside A of
    `PhaseZero001.md`, in which column 1 is never black at two first white steps in a row."""
    width = 7
    succ = pack(period(all_rows(width + 3))[:, :width]).reshape(8, 1 << width)  # (8, n): e = the cells beyond
    keep = {w for w in range(1 << width) if w & 1 == 0}
    while True:
        drop = {w for w in keep if any(int(v) not in keep for v in succ[:, w])}
        if not drop:
            break
        keep -= drop
    layer, k = {w: 0 for w in keep}, 0
    while True:
        add = {w for w in range(1 << width) if w not in layer and all(int(v) in layer for v in succ[:, w])}
        if not add:
            break
        k += 1
        layer.update({w: k for w in add})
    good, rank = so.period_ranks(width)
    assert set(np.flatnonzero(good).tolist()) == keep == {w for w in range(1 << width) if so.in_a(w & 15)}
    assert rank.tolist() == [layer.get(w, -1) for w in range(1 << width)]

    moved = pack(period(all_rows(7))[:, :4]).reshape(8, 16)  # (8, 16)
    moves = {pre: sorted(set(moved[:, pre].tolist())) for pre in range(16)}
    assert so.prefix_moves() == moves
    assert so.closure_a() == 56
    text = {pre: "".join(str(pre >> i & 1) for i in range(4)) for pre in range(16)}  # cells 1..4, cell 1 first
    named = {text[pre]: {text[v] for v in nxt} for pre, nxt in moves.items()}
    a = {text[pre] for pre in range(16) if so.in_a(pre)}
    assert all(named[s] <= a for s in a)
    assert named["0000"] == {"1000", "1110", "1001", "1011"}
    assert named["1110"] == {"0000", "0001"} and named["1101"] == {"0000"}
    assert all(named[s] <= a for s in ("1000", "1100", "1010", "1001", "1011", "1111"))
    assert all(v[0] == "0" for s in named if s[0] == "1" for v in named[s])  # black at phase 0, then white


def test_module_tables_certify_the_onset() -> None:
    """The rank tables of PhaseZero001.lean, read from the file, pass the module's `nodeOK` at all 3 * 2^13 states
    with the windows stepped cell by cell, and their largest ranks are 22, 21 and 23 by phase."""
    packed = lean_tables(so.LEAN_FILE)
    assert len(packed) == 3
    rank = np.array([packed_fields(v, so.BITS, 1 << so.WIDTH) for v in packed])  # (3, 8192)
    bits = all_rows(so.WIDTH)  # (8192, 13)
    white = bits[:, 0] == 0  # (8192,)
    for p in range(3):
        r = rank[p]  # (8192,)
        assert (r <= so.BOUND).all()
        for x in (0, 1):
            rn = rank[(p + 1) % 3][pack(cell_step(bits, int("001"[p]), x))]  # (8192,)
            assert ((r != 0) | ((rn == 0) & (white | (p != 0)))).all()
            assert ((r == 0) | (rn < r)).all()
    assert rank.max(axis=1).tolist() == [22, 21, 23]


def test_module_text_from_file() -> None:
    """PhaseZero001.lean is the template filled with its own tables and witnesses, one witness per phase at the steps
    21, 20, 22."""
    source = so.LEAN_FILE.read_text(encoding="utf-8")
    found = re.findall(r"def wit(\d) \(i : Nat\) : Bool := \((\d+) : Nat\)\.testBit i", source)
    wits = [(int(ph), so.SHARP[int(ph)], int(mask)) for ph, mask in found]
    assert [ph for ph, _, _ in wits] == [0, 1, 2]
    assert so.module_text(lean_tables(so.LEAN_FILE), wits) == source


def column_one_two(cells: np.ndarray, ph: int, steps: int) -> tuple[np.ndarray, np.ndarray]:
    """Columns 1 and 2 at the steps 0 .. steps - 1 of finite right halves driven by 001 from the phase ph, run cell by
    cell with enough white cells beyond that the support never reaches the end."""
    # cells: (n, m) uint8
    rows = np.concatenate([cells, np.zeros((cells.shape[0], steps + 2), dtype=np.uint8)], axis=1)  # (n, m + steps + 2)
    one, two = [], []
    for t in range(steps):
        one.append(rows[:, 0].copy())
        two.append(rows[:, 1].copy())
        rows = cell_step(rows, int("001"[(t + ph) % 3]))
    return np.array(one).T, np.array(two).T  # (n, steps), (n, steps)


def test_witnesses_and_random_halves() -> None:
    """The witnesses of the module have column 1 black at the first white steps 21, 20 and 22 and white at those from
    23 on; random halves of 40 cells have column 1 white at every first white step from 23 on and, one step later,
    equal to column 2."""
    source = so.LEAN_FILE.read_text(encoding="utf-8")
    for ph, mask in re.findall(r"def wit(\d) \(i : Nat\) : Bool := \((\d+) : Nat\)", source):
        ph, mask = int(ph), int(mask)
        cells = np.array([[mask >> i & 1 for i in range(1, mask.bit_length())]], dtype=np.uint8)  # (1, m)
        one, _ = column_one_two(cells, ph, 60)
        t = so.SHARP[ph]
        assert (t + ph) % 3 == 0 and one[0, t] == 1
        assert all(one[0, s] == 0 for s in range(23, 60) if (s + ph) % 3 == 0)
    rng = np.random.default_rng(30)
    cells = rng.integers(0, 2, size=(2000, 40), dtype=np.uint8)  # (2000, 40)
    for ph in range(3):
        one, two = column_one_two(cells, ph, 70)
        for t in range(23, 69):
            if (t + ph) % 3 == 0:
                assert not one[:, t].any() and np.array_equal(one[:, t + 1], two[:, t])


def test_periodic_runs_against_longer_rows() -> None:
    """Every spatially periodic half of period at most 6, from every phase, against rows of 34 more cells run cell by
    cell: the breaks in the last third and the last break, in runs of 18 steps for both words, where some halves break
    the skeleton in the last third, and of 90 steps for 001, where none breaks it from step 23 on."""
    for word, steps in (("001", 18), ("011", 18), ("001", 90)):
        skeleton = so.SKELETONS[word]
        pairs = [(q, pattern) for q in range(1, 7) for pattern in range(1 << q)]
        cells = np.array([[pattern >> (i % q) & 1 for i in range(steps + 34)] for q, pattern in pairs],
                         dtype=np.uint8)  # (pairs, steps + 34)
        breaks = np.zeros((len(pairs), 3), dtype=np.int64)  # (pairs, phases)
        last = np.full((len(pairs), 3), -1, dtype=np.int64)  # (pairs, phases)
        for ph in range(3):
            rows = cells  # (pairs, steps + 34)
            for t in range(steps):
                p = (t + ph) % 3
                if skeleton[p] != "*":
                    bad = rows[:, 0] != int(skeleton[p])  # (pairs,)
                    last[bad, ph] = t
                    if t >= 2 * steps // 3:
                        breaks[:, ph] += bad
                rows = cell_step(rows, int(word[p]))
        expected = [(q, pattern, ph, int(breaks[i, ph]), int(last[i, ph])) for i, (q, pattern) in enumerate(pairs)
                    for ph in range(3)]
        assert so.periodic_runs(word, 6, steps) == expected
        assert so.periodic_breaks(word, 6, steps) == [run[:4] for run in expected if run[3]]
        assert (breaks.sum() > 0) == (steps == 18)
    assert 0 < int(last.max()) < 23  # 001 in 90 steps: as `phase_zero_white` says, no break from step 23 on
