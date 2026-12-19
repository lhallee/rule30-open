"""Tests for computations/few_black.py: the death horizons against an exhaustive run of every start of up to 16 cells,
stepped as arrays of cells with the wall held white, the tree against the counts of the horizon table, the start that
attains the bound against a direct run, the certificate against the module `FewBlack.lean`, and the count of black
cells left of the center against rows of cells."""

from __future__ import annotations

import numpy as np

from pathlib import Path

from computations import few_black as fb


MODULE = Path(__file__).resolve().parent.parent / "Rule30Open" / "PeriodTwo" / "FewBlack.lean"


def first_white_all(width: int, steps: int) -> np.ndarray:
    """For every start of the given width (row r has depth k black when bit k - 1 of r is 1), the first even step
    below `steps` at which depth 1 is white, or `steps`, from rows of cells stepped with the wall at depth 0."""
    n = 1 << width
    cells = np.zeros((n, width + steps + 2), dtype=bool)  # (n, depths); column k is depth k, column 0 the wall
    rows = np.arange(n)  # (n,)
    for k in range(1, width + 1):
        cells[:, k] = (rows >> (k - 1)) & 1
    first = np.full(n, steps, dtype=np.int64)  # (n,)
    for t in range(steps):
        if t % 2 == 0:
            hit = (~cells[:, 1]) & (first == steps)
            first[hit] = t
        new = np.zeros_like(cells)
        new[:, 1:-1] = cells[:, 2:] ^ (cells[:, 1:-1] | cells[:, :-2])
        new[:, 0] = False
        cells = new
    return first


def test_horizons_against_exhaustive_run() -> None:
    """H(M) for M <= 5 is attained by starts of at most 13 cells, so it is the maximum over all starts of 16 cells;
    for every M <= 12 no start of 16 cells with at most M black cells passes H(M) - 1."""
    width, steps = 16, 40
    first = first_white_all(width, steps)
    counts = np.array([bin(r).count("1") for r in range(1 << width)])  # (2^width,)
    rows = fb.horizons(12)
    for m, h, start, _ in rows:
        reach = int(first[counts <= m].max())
        assert reach <= h - 1
        if m <= 5:
            assert reach == h - 1
            assert start.bit_length() <= width and first[start] == h - 1
    assert [h for _, h, _, _ in rows] == [1, 3, 7, 13, 17, 19, 25, 33, 49, 55, 65, 73, 83]


def test_tree_counts() -> None:
    """The module's tree for twelve black cells has one node per start counted in the table."""
    rows = fb.horizons(12)
    assert len(fb.tree_nodes(fb.HORIZON, fb.BLACK)) == sum(count for *_, count in rows) == 23513


def test_sharp_start() -> None:
    """The start that attains the bound has twelve black cells and dies at step 82, by a direct run of the cells."""
    start = fb.horizons(12)[12][2]
    assert bin(start).count("1") == 12
    cells = [0] + [(start >> k) & 1 for k in range(start.bit_length())] + [0] * 100  # depth k at index k
    for t in range(90):
        if t % 2 == 0 and cells[1] == 0:
            break
        cells = [0] + [cells[k + 1] ^ (cells[k] | cells[k - 1]) for k in range(1, len(cells) - 1)] + [0]
    assert t == 82


def test_certificate_in_module() -> None:
    """The cut written by the generator is the cut in the module: the list of roots and the check of one root."""
    text = MODULE.read_text()
    roots, top = fb.chunks(fb.HORIZON, fb.BLACK, fb.LIMIT)
    assert len(roots) == 56 and top == 22
    rem, y, nxt = roots[7]
    assert f"theorem cut_7 : tree {fb.HORIZON} {rem} {y} {nxt} = true := by\n  decide +kernel\n" in text
    entries = ", ".join(f"({r}, {z}, {n})" for r, z, n in roots)
    assert f"def cutRoots : List (Nat × Nat × Nat) := [{entries}]\n" in text


def test_left_black_against_cells() -> None:
    """The black cells left of the center, against rows of cells stepped by `rule30.spacetime` from one black cell."""
    from computations.rule30 import spacetime

    steps = 300
    cells = np.zeros(4 * steps + 3, dtype=bool)  # (n,); the center is cell 2 * steps + 1, exact for `steps` steps
    center = 2 * steps + 1
    cells[center] = True
    rows = spacetime(cells, steps)  # (steps + 1, n)
    for t in (0, 1, 2, 7, 64, 299, 300):
        assert fb.left_black(t) == int(rows[t, :center].sum())
