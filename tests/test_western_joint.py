"""Tests of computations.western_joint: the pair-by-pair search against `computations.western_phases`, whose C program
`tests/test_western_phases.py` checks against a direct Python version, on every pair of phases of several blocks at
strips of up to 12 cells; the claim that a strip of K >= n cells answers depth n as a half-line does; and the two
separations at 13 cells."""

from __future__ import annotations

from computations import western_joint as wj
from computations import western_phases as wp


WORDS = ["101010100", "0010101011", "1101000", "11100100", "100100110000", *wj.UNSEPARATED]


def test_agrees_with_western_phases() -> None:
    for K, n in ((3, 12), (6, 19), (8, 40), (12, 63)):
        expected = wp.phase_pairs(K, n, WORDS)
        for word in WORDS:
            assert wj.living(word, K, n) == sorted(expected[word]), (word, K, n)


def test_death_steps() -> None:
    """A pair that dies after D steps intersects at depth D - 1 and not at depth D."""
    died = wj.deaths("1101111011100100", 13, 80, [(0, 9), (2, 11)])
    assert died == {(0, 9): 45, (2, 11): 59}
    for (p, q), step in died.items():
        assert (p, q) in wj.living("1101111011100100", 13, step - 1)
        assert (p, q) not in wj.living("1101111011100100", 13, step)


def test_wide_strips_agree_at_their_depth() -> None:
    """At depth n the outer input of a strip of K >= n cells never reaches cell 1, so every such K gives one answer."""
    for word in ("101010100", *wj.UNSEPARATED[:2]):
        answers = {K: wj.living(word, K, 11) for K in (11, 12, 14)}
        assert answers[11] == answers[12] == answers[14], word


def test_separations_at_13_cells() -> None:
    assert wj.living("1111010111100", 13, 60) == [(4, 8)]
    assert wj.living("1111010111100", 13, 61) == []
    assert wj.living("1101111011100100", 13, 58) == [(2, 11)]
    assert wj.living("1101111011100100", 13, 59) == []
    assert wj.living("1111010111100", 12, 200) == [(2, 6), (4, 8)]


def test_depth_19_with_20_cells() -> None:
    assert wj.living("1111010111100", 20, 19) == [(2, 6), (4, 8)]
