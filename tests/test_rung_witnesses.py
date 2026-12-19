"""Tests of computations.rung_witnesses: the C program's center cells against a row of Python integers stepped one step
at a time, the least witnesses of the first rung against direct scans of c and of gamma computed as iterated
differences, and the dyadic rays against a scan of every ray."""

from __future__ import annotations

import numpy as np

from computations import rung_witnesses
from computations.rule30 import step


QUOTED = [1, 1, 0, 1, 5, 0, 4, 0, 0, 3, 2, 4]  # the offsets of the restricted-models entry, k = 1 .. 12


def own_center_column(n: int) -> np.ndarray:
    """c(0) .. c(n - 1), from the seed at bit n stepped with `step`."""
    row, cells = 1 << n, np.zeros(n, dtype=np.uint8)  # (n,)
    for t in range(n):
        cells[t] = (row >> n) & 1
        row = step(row)
    return cells  # (n,)


def gamma_by_differences(cells: np.ndarray) -> np.ndarray:
    """gamma(n) as the n-th difference of c at 0 over GF(2), from the difference triangle."""
    # cells: (n,)
    row, out = cells.astype(np.uint8).copy(), np.zeros(len(cells), dtype=np.uint8)  # (n,), (n,)
    for i in range(len(cells)):
        out[i] = row[0]
        row = row[1:] ^ row[:-1]
    return out  # (n,)


def test_center_cells_against_stepped_rows() -> None:
    """The C program at lengths around word boundaries and on 3,000 cells."""
    reference = own_center_column(3000)  # (3000,)
    for n in (1, 2, 3, 63, 64, 65, 127, 129, 1000, 3000):
        assert np.array_equal(rung_witnesses.center_cells(n), reference[:n])


def test_rung_table_against_direct_scans() -> None:
    """The offsets on both sides for k <= 12 against a scan of c, a scan of gamma from the difference triangle, and the
    numbers the entry quotes."""
    n = rung_witnesses.cells_needed(12)
    column = rung_witnesses.center_cells(n)  # (n,)
    gamma = gamma_by_differences(column)  # (n,)
    table = rung_witnesses.rung_table(column, 12)
    for k, side_c, side_gamma in table:
        m = 2 ** (k - 1)
        while column[m] == column[m + 2**k]:
            m += 1
        j = 2**k
        while gamma[j] == gamma[j + 2 ** (k - 1)]:
            j += 1
        assert (side_c, side_gamma) == (m - 2 ** (k - 1), j - 2**k)
    assert [c for _, c, _ in table] == QUOTED


def test_ray_table_against_every_ray() -> None:
    """The rays with both colors, counted ray by ray, and the range of the second rung on 3,000 cells."""
    column = own_center_column(3000)  # (3000,)
    rays = rung_witnesses.ray_table(column, 10)
    for k, elements, flipping, _ in rays:
        low, period = 2 ** (k - 1), 2**k
        both = 0
        for r in range(period):
            ray = column[low + r : low + elements * period : period]  # (elements,)
            both += int(ray.min() != ray.max())
        assert both == flipping
    top = rung_witnesses.second_rung_range(rays)
    assert all(flipping == 2**k for k, _, flipping, _ in rays[:top])
    assert top == len(rays) or rays[top][2] < 2 ** (top + 1)
