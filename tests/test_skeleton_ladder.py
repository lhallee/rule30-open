"""Tests of computations.skeleton_ladder: the C program's sets and components without a limit on column 1 against
`channel_ladder`, its sets with column 1 in the skeleton against a greatest-set computation in Python on all windows,
the core of a word against the same computation with the time counted modulo 4p, also for a word of 34 letters, the
sustained words against the cores, and the periodic chains against a search over all columns and against the ladder."""

from __future__ import annotations

import random
import subprocess

import pytest

from computations import channel_ladder as cl
from computations import skeleton_ladder as sl


def rule_step(window: int, width: int, phase: int, free: int) -> int:
    """One step of columns 1 .. `width` beside 0001 at `phase`, cell by cell, column x at bit x - 1."""
    cells = [1 if phase == 3 else 0] + [(window >> j) & 1 for j in range(width)] + [free]  # columns 0 .. W + 1
    return sum((cells[x - 1] ^ (cells[x] | cells[x + 1])) << (x - 1) for x in range(1, width + 1))


def greatest_set(nodes: set, moves: dict, every: bool) -> set:
    """The greatest subset of `nodes` in which each node has a predecessor and a successor (or, with `every`, all its
    successors) inside it; `moves` gives the successors of each node, kept or not."""
    kept = set(nodes)
    while True:
        heads = {m for n in kept for m in moves[n] if m in kept}
        after = {n for n in kept if n in heads
                 and (all(m in kept for m in moves[n]) if every else any(m in kept for m in moves[n]))}
        if after == kept:
            return kept
        kept = after


def skeleton_allowed(mode: int, window: int, phase: int) -> bool:
    """Column 1 in the skeleton language (mode 1) or the kit's `skel0001` (mode 2)."""
    c1, c2, c3 = window & 1, (window >> 1) & 1, (window >> 2) & 1
    if mode == 1:
        return (phase != 0 or c1 == 0) and (phase not in (2, 3) or c1 == 1)
    return bool([(not c1) and c3, c2, c1, c1 and not c2][phase])


def brute_set(mode: int, closure: int, width: int) -> set[tuple[int, int]]:
    """The set of `skeleton_ladder.dump` from all windows, by `greatest_set`."""
    nodes = {(k, w) for k in range(4) for w in range(1 << width) if skeleton_allowed(mode, w, k)}
    moves = {(k, w): [((k + 1) % 4, rule_step(w, width, k, x)) for x in (0, 1)] for k, w in nodes}
    return greatest_set(nodes, moves, closure == 1)


def brute_core(word: str, width: int) -> int:
    """The size of the core of `word` from all windows: labels modulo 4p, column 1 reading 0 b 1 1 with b = `word`."""
    period = 4 * len(word)
    reads = [[0, int(b), 1, 1] for b in word]
    nodes = {(label, w) for label in range(period) for w in range(1 << width)
             if (w & 1) == reads[label // 4][label % 4]}
    moves = {(label, w): [((label + 1) % period, rule_step(w, width, label % 4, x)) for x in (0, 1)]
             for label, w in nodes}
    return len(greatest_set(nodes, moves, False))


def test_mode_zero_against_channel_ladder() -> None:
    """Without a limit on column 1, the sets at widths 6 to 9 and their components (nodes, cyclic period, class test,
    terminal) equal those of `channel_ladder` from all windows; the C ladder widened from width 5 has the same sizes."""
    rungs = {r.width: r for r in sl.ladder(0, 0, 5, 9)}
    for width in range(6, 10):
        ladder = cl.full_sets("0001", width)
        nodes, comps = sl.dump(0, 0, width)
        expected = {(k, int(w)) for k in range(4) for w in ladder.sets[k]}
        assert set(nodes) == expected
        assert rungs[width].sizes == tuple(len(s) for s in ladder.sets)
        where = [(k, int(w)) for k in range(4) for w in ladder.sets[k]]  # global node id -> (phase, window)
        theirs = {(frozenset(where[i] for i in c.nodes.tolist()), c.cycle, c.passes, c.terminal)
                  for c in cl.classes(ladder, sl.WHITE_READS)}
        ours = {(frozenset(n for n, i in nodes.items() if i == j), c.cycle, c.passes, c.terminal)
                for j, c in enumerate(comps)}
        assert ours == theirs


def test_skeleton_modes_against_brute_force() -> None:
    """With column 1 in the skeleton language or in `skel0001`, with either closure, the sets at widths 5 to 9 equal
    the greatest sets computed in Python from all windows, all four are the same set, and its sizes, 25, 46, 81, 130
    and 214, are those of the ladder widened from width 5."""
    rungs = {r.width: r for r in sl.ladder(1, 0, 5, 9)}
    for width, size in zip(range(5, 10), (25, 46, 81, 130, 214)):
        found = set()
        for mode in (1, 2):
            for closure in (0, 1):
                nodes, _ = sl.dump(mode, closure, width)
                assert set(nodes) == brute_set(mode, closure, width)
                found.add(frozenset(nodes))
        assert len(found) == 1 and len(next(iter(found))) == size == sum(rungs[width].sizes)


def test_core_against_python() -> None:
    """The core sizes of 10, 100 and 1000 at widths 5 to 9, widened cell by cell in C, against the greatest sets in
    Python from all windows."""
    for word in ("10", "100", "1000"):
        for width, size in sl.core(word, 5, 9):
            assert size == brute_core(word, width), (word, width)


def test_long_word() -> None:
    """A word of 34 letters is read whole: the core of 1 0^33 at widths 5 and 6 against the greatest sets in Python.
    Longer words than the program holds, and longer periods than the ladder lists, are refused."""
    word = "1" + "0" * 33
    assert sl.core(word, 5, 6) == [(5, brute_core(word, 5)), (6, brute_core(word, 6))] == [(5, 360), (6, 554)]
    with pytest.raises(ValueError):
        sl.core("1" + "0" * 60, 5, 6)
    with pytest.raises(ValueError):
        sl.ladder(1, 0, 5, 5, period=31)
    with pytest.raises(ValueError):
        sl.ladder(1, 0, 5, 5, words=["10", "1" + "0" * 60])
    refused = subprocess.run([str(sl._binary()), "core", "1" + "0" * 60, "5", "6"], capture_output=True, text=True)
    assert refused.returncode == 2 and not refused.stdout


def test_sustained_words_against_cores() -> None:
    """Every word of period at most 6 is tested; a word stops being sustained at the width where its core becomes
    empty, and the words still sustained at width 12 have a core there. `death_mismatches` finds no disagreement, and
    finds one planted in the cores."""
    (*_, last) = rungs = sl.ladder(1, 0, 5, 12, period=6, test_from=5)
    dead = {word: rung.width for rung in rungs for word in rung.dead}
    assert set(dead) | set(last.sustained) == set(sl.words_up_to(6))
    assert not set(dead) & set(last.sustained)
    for word in sl.words_up_to(6):
        sizes = dict(sl.core(word, 5, 12))
        if word in dead:
            assert min(w for w, n in sizes.items() if n == 0) == dead[word], word
        else:
            assert sizes[12] > 0, word
    assert dead["10"] == 11 and dead["100"] == 8 and "1000" in last.sustained
    assert sl.death_mismatches(rungs, sl.core_deaths(6, 5, 12)) == []
    assert sl.death_mismatches(rungs, {**sl.core_deaths(6, 5, 12), "10": (12, 0)}) == ["10"]


def test_next_columns_against_all_columns() -> None:
    """The columns that keep the rule at a column, for period 8 and random columns, against all 256 columns."""
    rng = random.Random(4)
    period = 8
    for _ in range(200):
        left, here = rng.randrange(1 << period), rng.randrange(1 << period)
        good = [right for right in range(1 << period)
                if all(((here >> ((t + 1) % period)) & 1) == ((left >> t) & 1) ^ (((here >> t) | (right >> t)) & 1)
                       for t in range(period))]
        found = sl.next_columns(left, here, period)
        assert (found is None and not good) or sorted(found) == good


def test_chains_against_ladder() -> None:
    """The widest window with a play of period 4p, for 01 and 001, is the widest width at which the ladder sustains
    the word with a cycle of p blocks: 10 and 7 cells."""
    rungs = sl.ladder(1, 0, 5, 12, words=["10", "100"], test_from=5)
    for word, rotated in (("01", "10"), ("001", "100")):
        widest = max(r.width for r in rungs if r.sustained.get(rotated, (0, 0))[1] == len(word))
        assert sl.chains(word).width == widest
    assert sl.chains("01").width == 10 and sl.chains("001").width == 7
