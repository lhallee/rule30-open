"""Tests of computations.ether_crossing: the crossing times of the C search against a breadth-first search in Python
over tuples of cells, the witness against the rule, the real halves against Python runs of the same halves (the same
xorshift generator), and the two edge facts of the entry on random rows, on the whole line and beside the drive."""

from __future__ import annotations

import random

from computations import ether_crossing as ec


MASK = (1 << 64) - 1


def rule(left: int, here: int, right: int) -> int:
    return left ^ (here | right)


def python_crossing(width: int, phase: int, real: bool) -> int | None:
    """The least number of steps from the ether on columns 1 .. `width` to a defect, with a free column W + 1 and
    column 1 white at phase 0 and black at phases 2 and 3; with `real`, a black free cell is followed by the complement
    of column W."""
    start = (tuple(ec.ether(6 + p, phase) for p in range(1, width + 1)), phase, None)
    frontier, seen, steps = [start], {start}, 0
    while frontier:
        steps += 1
        later = []
        for cells, now, memory in frontier:
            for free in (0, 1):
                if real and memory is not None and memory[1] == 1 and free == memory[0]:
                    continue
                padded = (1 if now == 3 else 0,) + cells + (free,)
                after = tuple(rule(padded[p - 1], padded[p], padded[p + 1]) for p in range(1, width + 1))
                phase_after = (now + 1) % 4
                if (phase_after == 0 and after[0]) or (phase_after in (2, 3) and not after[0]):
                    continue
                if phase_after == 1 and after[0]:
                    return steps
                state = (after, phase_after, (cells[-1], free) if real else None)
                if state not in seen:
                    seen.add(state)
                    later.append(state)
        frontier = later
    return None


def test_crossing_against_python() -> None:
    """The crossing times at widths 3 to 11 from each phase, with and without the real condition."""
    for width in range(3, 12):
        for phase in range(4):
            for real in (False, True):
                assert ec.crossing(width, phase, real).steps == python_crossing(width, phase, real), (width, phase)
    assert [ec.crossing(w).steps for w in (10, 17)] == [37, 81]


def test_witness_against_rule() -> None:
    """The witness at width 17 starts in the ether, follows the rule with its free cells, keeps column 1 in the
    skeleton language, and has its first defect at its last step, the crossing time; its left edge is the least column
    where it differs from the ether."""
    width = 17
    found = ec.witness(width)
    assert found is not None and found.steps == ec.crossing(width).steps == 81
    assert found.windows[0] == ec.ether_window(width, 0)
    for t in range(found.steps):
        cells = [1 if t % 4 == 3 else 0] + [(found.windows[t] >> j) & 1 for j in range(width)] + [found.inputs[t]]
        after = sum(rule(cells[x - 1], cells[x], cells[x + 1]) << (x - 1) for x in range(1, width + 1))
        assert after == found.windows[t + 1]
    for t, window in enumerate(found.windows):
        one = window & 1
        assert one == [0, int(t == found.steps), 1, 1][t % 4]
    edges = ec.left_edges(found)
    for t, window in enumerate(found.windows):
        differ = [p for p in range(1, width + 1) if (window >> (p - 1)) & 1 != ec.ether(6 + p, t)]
        assert edges[t] == (differ[0] if differ else None)


def python_halves(depth: int, extra: int, samples: int, limit: int, seed: int,
                  target: int) -> tuple[int, list[int], dict[int, int], list[list[int]]]:
    """The real halves of `ether_crossing.real_halves`, stepped as Python integers (bit p = column p) and compared
    with the ether's rows, column by column, as integers."""
    state = (seed * 2654435761 + 1) & MASK
    crossed, firsts, parked, fronts = 0, [], {}, []
    widest = depth + extra + limit + 1
    ether_rows = [sum(ec.ether(6 + p, phase) << p for p in range(1, widest + 1)) for phase in range(4)]
    for _ in range(samples):
        row = sum(ec.ether(6 + p, 0) << p for p in range(depth + 1))
        for p in range(depth + 1, depth + extra + 1):
            state ^= (state << 13) & MASK
            state ^= state >> 7
            state ^= (state << 17) & MASK
            row |= (state & 1) << p
        least, first, edges = depth + 1, None, []
        for t in range(limit):
            top = depth + extra + t + 1
            differ = (row ^ ether_rows[t % 4]) & ((1 << (top + 1)) - 2)  # columns 1 .. top
            edge = (differ & -differ).bit_length() - 1 if differ else -1
            edges.append(edge)
            if differ:
                least = min(least, edge)
            if t % 4 == 1 and (row >> 1) & 1:
                first = t
                break
            row = ((row << 1) ^ (row | (row >> 1))) & ~1 | (1 if (t + 1) % 4 == 3 else 0)
        if first is None:
            parked[least] = parked.get(least, 0) + 1
        else:
            crossed += 1
            firsts.append(first)
            if first == target:
                fronts.append(edges)
    return crossed, firsts, parked, fronts


def test_real_halves_against_python() -> None:
    """120 real halves with 10 cells of ether and 30 random cells, to 200 steps, against the same halves in Python."""
    found = ec.real_halves(10, 30, 120, 200, 5, 37)
    crossed, firsts, parked, fronts = python_halves(10, 30, 120, 200, 5, 37)
    assert found.crossed == crossed > 0
    assert found.first is not None
    assert (found.first[0], found.first[2]) == (min(firsts), max(firsts))
    assert abs(found.first[1] - sum(firsts) / len(firsts)) < 1e-3
    assert found.parked == parked
    assert found.fronts == fronts and fronts


def test_edge_facts() -> None:
    """On random rows that agree outside a window: the rightmost difference moves right by exactly one cell per step,
    and the leftmost difference moves left by one cell exactly when the background cell left of it is white."""
    rng = random.Random(11)
    size = 120
    for _ in range(400):
        background = rng.getrandbits(size)
        lo = rng.randrange(20, 60)
        hi = rng.randrange(lo, 90)
        noise = rng.getrandbits(hi - lo + 1) << lo
        noise |= (1 << lo) | (1 << hi)
        other = background ^ noise

        def step(row: int) -> int:
            return ((row << 1) ^ (row | (row >> 1))) & ((1 << size) - 1)

        diff = step(background) ^ step(other)
        assert diff.bit_length() - 1 == hi + 1  # the right edge moves right by exactly one
        left = (diff & -diff).bit_length() - 1  # the least cell of the new difference
        white = not (background >> (lo - 1)) & 1
        assert (left == lo - 1) == white
        assert left >= lo - 1


def test_edge_facts_beside_the_drive() -> None:
    """On random rows of a half driven by 0001 (bit 0 the drive, bit p column p) that differ on columns lo .. hi,
    lo >= 1: the rightmost difference moves right by exactly one cell; the leftmost moves left by one exactly when it
    is at column 2 or more and the cell left of it is white; and an edge at column 1 stays there or moves right."""
    rng = random.Random(12)
    at_one = 0
    for _ in range(600):
        phase = rng.randrange(4)
        background = (rng.getrandbits(60) << 1) | int(phase == 3)
        lo = rng.randrange(1, 6)
        hi = rng.randrange(lo, 40)
        noise = (rng.getrandbits(hi - lo + 1) << lo) | (1 << lo) | (1 << hi)
        other = background ^ noise

        def step(row: int) -> int:
            return (((row << 1) ^ (row | (row >> 1))) & ~1) | int((phase + 1) % 4 == 3)

        diff = step(background) ^ step(other)
        assert (diff & 1) == 0  # column 0 is the drive in both rows
        assert diff.bit_length() - 1 == hi + 1  # the right edge moves right by exactly one
        left = (diff & -diff).bit_length() - 1
        if lo >= 2:
            assert (left == lo - 1) == (((background >> (lo - 1)) & 1) == 0)
            assert left >= lo - 1
        else:
            at_one += 1
            assert left >= 1
    assert at_one > 50
