"""Tests of computations.few_black_left: the C trees against the Python trees of the Lean generator for at most three
black cells, every statement and phase, and for LeftLatch on the blocks of period 3; the horizons for at most two
black cells against every start black at no more than two depths of a window wider than the horizon; the checker
against a run of the cells one by one beside the driver; numbers quoted by the entries; and the text the generator
writes against the modules."""

from __future__ import annotations

from itertools import combinations
from pathlib import Path

from computations import few_black_left as fbl


COLUMNS = Path(__file__).resolve().parent.parent / "Rule30Open" / "Columns"


def cell_run(name: str, phi: int, black: list[int], steps: int) -> int:
    """The first break of the start black at the depths `black` from the phase `phi`, by Rule 30 on a list of cells,
    depth 0 the driver, or `steps` if there is none before it."""
    p, drv, forbidden = fbl.SPECS[name]
    cells = [0] * (max([steps, *black]) + 3)  # cells[k] is the cell at depth k, 0 the driver
    for k in black:
        cells[k] = 1
    for t in range(steps):
        q = (phi + t) % p
        if cells[1] == forbidden[q]:
            return t
        cells[0] = drv[q]
        cells = [0] + [cells[k + 1] ^ (cells[k] | cells[k - 1]) for k in range(1, len(cells) - 1)] + [0]
    return steps


def test_c_against_python_trees() -> None:
    """H(M), N(M), the nodes and the steps of the C program equal those of the Python tree, M <= 3."""
    for name in fbl.SPECS:
        for phi in fbl.phases(name):
            rows = fbl.statement_rows(name, phi, 3)
            for m in range(4):
                t = fbl.statement_tree(name, phi, m)
                exact = sum(1 for node in t.nodes if node[0] == 0)
                assert rows[m][1:5] == (t.horizon, exact, len(t.nodes), t.work()), (name, phi, m)


def test_horizons_against_every_start() -> None:
    """H(M) for M <= 2 is one more than the latest first break of the starts black at no more than M depths of a
    window wider than H(M), so the light cone leaves out no start."""
    for name in fbl.SPECS:
        for phi in fbl.phases(name):
            p, d, v = fbl.rotated(name, phi)
            rows = fbl.statement_rows(name, phi, 2)
            width = rows[2][1] + 1
            for m in range(3):
                latest = max(fbl.first_break(p, d, v, sum(1 << (k - 1) for k in ks), fbl.CAP)
                             for j in range(m + 1) for ks in combinations(range(1, width + 1), j))
                assert latest + 1 == rows[m][1], (name, phi, m)


def test_checker_against_cells() -> None:
    """The checker on packed starts against a run of the cells one by one, on the witnesses of the C program."""
    for name in fbl.SPECS:
        for phi in fbl.phases(name):
            p, d, v = fbl.rotated(name, phi)
            for row in fbl.statement_rows(name, phi, 3):
                y = row[5]
                assert fbl.first_break(p, d, v, y, 60) == cell_run(name, phi, fbl.depths(y), 60) == row[1] - 1


def test_latch_c_against_python() -> None:
    """LeftLatch of the two blocks of period 3: the C program against the Python tree of `latch_break`, M <= 3."""
    for b in fbl.necklaces(3):
        for phi in range(3):
            rows = fbl.latch_rows(b, phi, 3)
            for m in range(4):
                t = fbl.Tree(lambda y: fbl.latch_break(fbl.packed(b), 3, phi, y, fbl.CAP), m)
                assert rows[m][1] == t.horizon and rows[m][3] == len(t.nodes), (b, phi, m)


def test_quoted_numbers() -> None:
    """The numbers the entries quote: 91 blocks; the tree of C3w w011 from phase 0 for 12 black cells has 1,620 nodes
    and horizon 51; the ether of period three cut to 12 depths has 6 black cells and breaks C3w w011 first at the
    steps 17, 16 and 12 from the phases 0, 1 and 2."""
    assert sum(len(fbl.necklaces(period)) for period in fbl.LATCH_PERIODS) == 91
    row = fbl.statement_rows("C3w011", 0, 12)[12]
    assert (row[1], row[3]) == (51, 1620)
    assert [fbl.ether3_breaks(phi, 12) for phi in range(3)] == [(6, 17), (6, 16), (6, 12)]


def test_generator_text_in_modules() -> None:
    """The text the generator writes for the smallest tree of FewBlack0001 and for the block 001 appears in the
    modules."""
    assert fbl.certificate_text("0001", 3, 16) in (COLUMNS / "FewBlack0001.lean").read_text()
    assert fbl.latch_block_text((0, 0, 1), fbl.LATCH_LEAN_BLACK) in (COLUMNS / "FewBlackLatchBlocks.lean").read_text()
