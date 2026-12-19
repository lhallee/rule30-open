"""Tests of computations.late_seed_scan: the C scan against plain runs of the cone (`late_seed_cut.centers_plain`) and
against the thresholds of the Lean module LateSeedCut, the flips and pairs of `info` against plain columns, the edge
modes against runs of the left cells driven by letters one setting at a time, and the first seeds and the classes left
against plain columns."""

from __future__ import annotations

from functools import cache

from computations import late_seed_cut as ls
from computations import late_seed_scan as lss


MASK64 = (1 << 64) - 1


def mix64(x: int) -> int:
    """The pseudorandom mixer of late_seed_scan.c (splitmix64), on unsigned 64-bit integers."""
    x = (x + 0x9E3779B97F4A7C15) & MASK64
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK64
    return x ^ (x >> 31)


@cache
def frame(s: int) -> int:
    """The single cell after s steps read from its left edge (`late_seed_cut.edge_frame`), kept."""
    return ls.edge_frame(s) if s == 0 else (frame(s - 1) << 2) ^ ((frame(s - 1) << 1) | frame(s - 1))


def edge_cell(s: int, j: int, edge: tuple | None, probe: int) -> int:
    """The cell at depth j of the single cell's left edge at time s, as an edge mode replaces it."""
    if j < 0:
        return 0
    if edge and edge[0] == "random":
        return 1 if j == 0 else mix64(edge[1] ^ (probe << 40) ^ (s << 20) ^ j) & 1
    if edge and edge[0] == "periodic" and j >= edge[1]:
        j = edge[1] + (j - edge[1]) % edge[2]
    if edge and edge[0] == "white" and j >= edge[1]:
        return 0
    return (frame(s) >> j) & 1


def letter_column(a: int, t: int, R: int, d: int, edge: tuple | None) -> int:
    """Bit P is the center for the setting P, the left cells run one step at a time with the letters of the seed (R, d)
    read off the (replaced) left edge until T1, white after (`aliceStep`, `lateCen_eq`)."""
    T1 = t - (a + 1) // 2
    mu = ls.seed_pos(a, t, R, d)
    letters = [edge_cell(u, 2 * u - mu, edge, 2 * R + d + 1) + 2 * edge_cell(u, 2 * u - mu + 1, edge, 2 * R + d + 1)
               if u <= T1 else 0 for u in range(t)]  # (t,)
    col = 0
    for P in range(1 << a):
        x = P
        for e in letters:
            x = ls.nstep((e << a) + x) % (1 << a)
        col |= (x & 1) << P
    return col


def least_from_columns(a: int, cols: list[int]) -> int | None:
    """The least level R at which the white column (first) and the seed columns (R, d) in order separate."""
    for R in range((len(cols) - 1) // 2):
        if ls.refine_masks(cols[:2 * R + 3], a):
            return R
    return None


def test_scan_against_plain_runs() -> None:
    """The least Rmax of the C program at every t is that of plain runs of the whole cone (`late_seed_cut.least_R`)."""
    for a in range(2, 5):
        least = lss.scan(a, 11, 2 * a + 6)
        assert list(least) == list(range(a + 1, 12))
        for t, R in least.items():
            assert R == ls.least_R(a, t, 2 * a + 6)


def test_thresholds_of_the_module() -> None:
    """t_A(a) and R_a read off the scan are the `lateStart` and `lateR` of LateSeedCut for a = 2 .. 6, and the scan
    reaches t0(R_a) + 7."""
    for a, expected in zip(range(2, 7), [(3, 0), (4, 1), (6, 3), (7, 4), (10, 7)]):
        t_a, r_a, _, t0, settled = lss.thresholds(a, lss.scan(a, 40, 2 * a + 6))
        assert (t_a, r_a) == expected and settled and t0 == lss.onset(a, r_a)


def test_info_against_plain_columns() -> None:
    """The flips and the colliding pairs after each probe are those of the columns of plain runs."""
    a, t, rcap = 5, 13, 6
    rows = lss.info(a, t, rcap)
    cols = [ls.centers_plain(a, t, r) for r in ls.probe_list(a, t, rcap)]  # (probes,) ints of 2^a bits
    for k, (R, d, flip, pairs) in enumerate(rows):
        groups: dict[tuple[int, ...], int] = {}
        for P in range(1 << a):
            key = tuple((c >> P) & 1 for c in cols[:k + 1])
            groups[key] = groups.get(key, 0) + 1
        assert pairs == sum(n * (n - 1) // 2 for n in groups.values())
        if k:
            assert (R, d) == ((k - 1) // 2, (k - 1) % 2)
            assert flip == bin(cols[k] ^ cols[0]).count("1")


def test_edge_modes_against_letter_runs() -> None:
    """With the left edge white beyond depth D0, depth-periodic, or random under every probe, the eight phases of the
    C program are the least levels of the left cells run one setting at a time with those letters; the true edge gives
    the plain runs."""
    a, rcap, tbase = 4, 5, 40
    for edge in [None, ("white", 2), ("white", 4), ("periodic", 3, 2), ("random", 7)]:
        got = lss.phase(a, rcap, tbase, edge)
        for t, R in zip(range(tbase, tbase + 8), got):
            cols = [ls.centers_plain(a, t, 0)] + [letter_column(a, t, r, d, edge)
                                                  for r in range(rcap + 1) for d in (0, 1)]
            assert R == least_from_columns(a, cols)
            if edge is None:
                assert R == ls.least_R(a, t, rcap)


def test_first_seeds_against_plain_columns() -> None:
    """(0,0) changes 2^ceil(a/2) answers, and (0,0) and (0,1) agree for even a and differ for odd a, at a few t, from
    the C program and from plain runs alike."""
    for a in range(2, 8):
        got = lss.first_seeds(a, 1, 2 * a + 5)
        assert min(got) == (a + 1) // 2 + 1
        for t in ((a + 1) // 2 + 1, a + 3, 2 * a + 5):
            white, s00, s01 = (ls.centers_plain(a, t, r) for r in ls.probe_list(a, t, 0))
            plain = (bin(white ^ s00).count("1"), s00 == s01)
            assert got[t] == plain == (2 ** ((a + 1) // 2), a % 2 == 0)


def test_last_classes_against_plain_columns() -> None:
    """The classes that the probes leave one level below the least are those of plain runs (a = 6, t = 18)."""
    a, t = 6, 18
    r_max = ls.least_R(a, t, 20) - 1
    cols = [ls.centers_plain(a, t, r) for r in ls.probe_list(a, t, r_max)]
    groups: dict[tuple[int, ...], list[int]] = {}
    for P in range(1 << a):
        groups.setdefault(tuple((c >> P) & 1 for c in cols), []).append(P)
    expected = sorted(g for g in groups.values() if len(g) > 1)
    assert expected and lss.last_classes(a, t, r_max) == expected
