"""Tests of computations.pair_extensions: the lengths of the longest periodic extensions of the core pair against the
breadth-first search of `computations.pair_density` (`pair_density_extension.c`), the extensions and the strips of the
module PairLongExtensions against rows stepped with `step`, and the module against the text printed from its own
masks."""

from __future__ import annotations

from pathlib import Path

from computations import pair_density as pd
from computations import pair_extensions as pe
from computations.rule30 import step


ROOT = Path(__file__).resolve().parents[1]


def obeys_rule_30(columns: list[list[int]]) -> bool:
    """Whether the inner columns of a strip of period P, given as columns of P cells, obey Rule 30 at every time, the
    rows stepped with `step` (bit j of a row = column j)."""
    P, K = len(columns[0]), len(columns)
    rows = [sum(columns[j][t] << j for j in range(K)) for t in range(P)]
    inner = ((1 << (K - 1)) - 1) & ~1  # the columns 1 .. K - 2
    return all((step(rows[t]) ^ rows[(t + 1) % P]) & inner == 0 for t in range(P))


def reads_core_pair(columns: list[list[int]]) -> bool:
    P = len(columns[0])
    return all(columns[0][t] == int(pe.X[t % 9]) and columns[1][t] == int(pe.Y[t % 9]) for t in range(P))


def test_lengths_agree_with_breadth_first() -> None:
    for P in (9, 18, 27):
        assert pe.longest(P)[0] == pd.extension(P)[0]
    assert [pe.longest(P)[0] for P in (9, 18, 27, 36, 45, 54)] == [35, 39, 40, 87, 49, 88]


def test_extensions() -> None:
    """Each longest extension obeys Rule 30 inside, its last column has a right neighbor at every time (some cell to
    its right makes Rule 30 hold there), and one more column on the right ends it."""
    for P in (9, 18, 27, 36, 45, 54):
        K, words = pe.longest(P)
        columns = [[int(ch) for ch in word] for word in words]
        assert len(columns) == K and reads_core_pair(columns) and obeys_rule_30(columns)
        u, v = columns[-2], columns[-1]
        assert all(any(v[(t + 1) % P] == u[t] ^ (v[t] | w) for w in (0, 1)) for t in range(P))


def test_lean_module_is_printed_from_its_masks() -> None:
    text = (ROOT / "Rule30Open" / "Foundations" / "PairLongExtensions.lean").read_text()
    strips = pe.masks_in(text)
    assert sorted(strips) == list(pe.LEAN_PERIODS)
    assert pe.render(strips) == text
    for P, masks in strips.items():
        columns = [[(m >> t) & 1 for t in range(P)] for m in masks]
        assert reads_core_pair(columns) and obeys_rule_30(columns), P
    assert [len(strips[P]) for P in pe.LEAN_PERIODS] == [88, 89, 160, 120]
    for P in (36, 54):
        assert strips[P] == pe.strip_masks(P, pe.longest(P)[1])
