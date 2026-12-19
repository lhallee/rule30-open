"""Tests of computations.white_start: the C program against the left half run with `step` in Python, word by word and
time by time, for every primitive word of length 1 to 11 with letter 0 black, and the single cell's own center column,
which passes every black-phase check."""

from __future__ import annotations

from collections import Counter

from computations import white_start as ws
from computations.cyclic_words import least_period
from computations.rule30 import center_column, step


def reference_failure(word: str, cap: int) -> int:
    """The first time at which a black-phase check fails, from a row whose bits 0 .. M - 1 are the cells -M .. -1 and
    bit M the center, stepped with `step`; M = cap + 2 keeps the black cells, at most -1 .. -t at time t, off the row's
    end."""
    M, P, row = cap + 2, len(word), 0
    for t in range(cap):
        letter, after = int(word[t % P]), int(word[(t + 1) % P])
        if letter and (row >> (M - 1)) & 1 == after:
            return t
        row = step(row | letter << M) & ((1 << M) - 1)
    return cap


def words(length: int) -> list[str]:
    """The primitive words of the given length with letter 0 black, letter 0 first."""
    out = []
    for value in range(1 << (length - 1)):
        word = "1" + "".join(str((value >> t) & 1) for t in range(length - 1))
        if least_period(word) == length:
            out.append(word)
    return out


def test_failures_against_python() -> None:
    """Every word of length 1 to 11: its first failure, the counts per time, and the words that fail last."""
    for length in range(1, 12):
        expected = {word: reference_failure(word, 64) for word in words(length)}
        assert ws.first_failure(list(expected), 64) == expected, length
        failures, survivors, longest = ws.survey(length, 64)
        assert Counter(expected.values()) == Counter({**failures, **({64: survivors} if survivors else {})}), length
        latest = max(expected.values())
        assert sorted(longest) == sorted(w for w, d in expected.items() if d == latest), length


def test_true_center_passes_every_check() -> None:
    """The single cell's left half is white at time 0, so its center column passes every check: its first 300 cells,
    read as one word, pass them through time 298 at least, and the program agrees with Python."""
    column = "".join(map(str, center_column(300)))
    assert ws.first_failure([column], 400)[column] == reference_failure(column, 400) >= 299
