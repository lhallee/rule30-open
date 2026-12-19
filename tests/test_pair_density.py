"""Tests of computations.pair_density: the Lean tables against brute-force checks of their step inequalities and against
the text of the Lean modules (the generated parts, not the whole modules), the critical graphs against Floyd-Warshall on
a strip graph built here cell by cell, the C programs against the Python lift and a breadth-first search written here,
and the column map against Rule 30 itself."""

from __future__ import annotations

import ast
import itertools
import re
import numpy as np

from pathlib import Path

from computations import pair_density as pd


LEAN = Path(__file__).resolve().parents[1] / "Rule30Open" / "Foundations"


def rule(a: int, b: int, c: int) -> int:
    """Rule 30 on a cell and its two neighbors, written out as the independent check."""
    return a ^ (b | c)


def lean_list(name: str, text: str) -> list:
    """The list literal of `def <name> : List ... := [...]` in a Lean module."""
    match = re.search(rf"def {name} : List [^\n]*?:=\s*(\[.*?\])", text, re.S)
    assert match is not None
    return list(ast.literal_eval(match.group(1)))


def strip_edges(J: int, k: int) -> list[tuple[int, int, int, int]]:
    """The edges (state, next state, white cells of the strip, right input) of G(J, k), cell a the most significant
    bit, built cell by cell with `rule`."""
    W = J + k
    out = []
    for s in range(1 << W):
        cells = [(s >> (W - 1 - j)) & 1 for j in range(W)]
        for fl, fr in itertools.product((0, 1), repeat=2):
            ext = [fl] + cells + [fr]
            nxt = sum(rule(ext[j], ext[j + 1], ext[j + 2]) << (W - 1 - j) for j in range(W))
            out.append((s, nxt, J - sum(cells[:J]), fr))
    return out


def zero_cycle_edges(J: int, k: int, A: int, B: int) -> set[tuple[int, int, int]] | None:
    """The edges of G(J, k) on cycles of weight 0 for the weight B * whites - A, by Floyd-Warshall; None when some
    cycle has negative weight."""
    edges = strip_edges(J, k)
    N = 1 << (J + k)
    dist = np.full((N, N), np.inf)  # (N, N)
    for s, d, w, _ in edges:
        dist[s, d] = min(dist[s, d], B * w - A)
    for m in range(N):
        dist = np.minimum(dist, dist[:, m:m + 1] + dist[m:m + 1, :])
    if (np.diag(dist) < 0).any():
        return None
    return {(s, d, fr) for s, d, w, fr in edges if B * w - A + dist[d, s] == 0}


def left_column(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    """The column left of the adjacent P-periodic columns u, v: at each time the one cell value that Rule 30 maps,
    with u and v, to the next cell of u."""
    P = len(u)
    w = tuple(b for t in range(P) for b in (0, 1) if rule(b, u[t], v[t]) == u[(t + 1) % P])
    assert len(w) == P
    return w


def test_quad_table() -> None:
    """quad_step over all 512 cases, the bound 15, and the table and the headline of QuadWhiteDensity.lean as the
    generator writes them."""
    table = pd.quad_table()
    for p in itertools.product((0, 1), repeat=9):
        nxt = [rule(p[j], p[j + 1], p[j + 2]) for j in range(7)]
        now = sum(c << (6 - j) for j, c in enumerate(p[1:8]))
        assert table[sum(c << (6 - j) for j, c in enumerate(nxt))] + 11 <= table[now] + 7 * (4 - sum(p[:4]))
    assert max(table) == 15
    text = (LEAN / "QuadWhiteDensity.lean").read_text()
    assert lean_list("tab4", text) == table
    fields = pd.quad_fields()
    assert "def tab4 : List Nat := " + fields["TABLE"] in text
    [statement] = [line for line in pd.QUAD.splitlines() if "quadW f a n + MAX" in line]
    assert pd.fill(statement, fields) == "    11 * n ≤ 7 * quadW f a n + 15 := by"
    assert pd.fill(statement, fields) in text


def test_stability_and_core() -> None:
    """The core against Floyd-Warshall, stab_step over all 256 cases, the least factor, the layering, and the tables
    and the headline of PairStability.lean as the generator writes them."""
    K, table, pairs = pd.stability()
    text = (LEAN / "PairStability.lean").read_text()
    assert (K, max(table)) == (2, 43)
    assert lean_list("tabS", text) == table
    assert lean_list("coreEdges", text) == pairs
    crit = zero_cycle_edges(2, 4, 10, 18)
    assert crit is not None and {(s, d) for s, d, _ in crit} == set(pairs) and len(pairs) == 15
    states = sorted({s for s, _ in pairs})
    assert lean_list("coreStates", text) == states and len(states) == 12
    core = set(pairs)
    for l, *p, r in itertools.product((0, 1), repeat=8):
        ext = [l] + p + [r]
        nxt = sum(rule(ext[j], ext[j + 1], ext[j + 2]) << (5 - j) for j in range(6))
        now = sum(c << (5 - j) for j, c in enumerate(p))
        assert table[nxt] + 20 + ((now, nxt) not in core) <= table[now] + 36 * (2 - p[0] - p[1])
    # no potential with K = 1: the weights 18 w - 10 - bad have a negative cycle
    N = 64
    dist = np.full((N, N), np.inf)  # (N, N)
    for s, d, w, _ in strip_edges(2, 4):
        dist[s, d] = min(dist[s, d], 18 * w - 10 - ((s, d) not in core))
    for m in range(N):
        dist = np.minimum(dist, dist[:, m:m + 1] + dist[m:m + 1, :])
    assert (np.diag(dist) < 0).any()
    layers = lean_list("layerTab", text)
    x, y = [int(c) for c in pd.X], [int(c) for c in pd.Y]
    assert all(layers[d] == (layers[s] + 1) % 9 for s, d in pairs)
    assert all((s >> 5, (s >> 4) & 1) == (x[layers[s]], y[layers[s]]) for s in states)
    fields = pd.stability_fields()
    for definition, key in [("def coreEdges : List (Nat × Nat) :=\n  ", "EDGES"), ("def tabS : List Nat := ", "TABLE"),
                            ("def layerTab : List Nat := ", "LAYERS"), ("def coreStates : List Nat := ", "STATES")]:
        assert definition + fields[key] in text
    [statement] = [line for line in pd.STABILITY.splitlines() if "badCount f a n ≤" in line]
    assert pd.fill(statement, fields) == "    20 * n + badCount f a n ≤ 36 * pairW f a n + 43 := by"
    assert pd.fill(statement, fields) in text
    assert all(a in pd.X + pd.X and b in pd.Y + pd.Y for a, b in pd.core_cycles())


def test_critical_against_floyd_warshall() -> None:
    """The critical graphs of small strip graphs, and the levels with a cycle below the mean."""
    for J, k, A, B in [(2, 4, 10, 18), (2, 5, 10, 18), (2, 6, 10, 18), (2, 2, 1, 2), (2, 3, 1, 2), (4, 4, 11, 7),
                       (4, 2, 3, 2), (2, 3, 10, 18), (4, 3, 11, 7)]:
        assert pd.critical(J, k, A, B) == zero_cycle_edges(J, k, A, B)
    assert pd.critical(2, 3, 10, 18) is None and pd.critical(4, 3, 11, 7) is None


def test_c_program_against_python() -> None:
    """pair_density.c against the Python lift and the direct critical graphs, with the projections."""
    for J, k0, k1, A, B in [(2, 4, 9, 10, 18), (4, 4, 6, 11, 7)]:
        levels = pd.strip_levels(J, k0, k1, A, B, (6, 8))
        crit = pd.critical(J, k0, A, B)
        assert crit is not None
        for k, rec in zip(range(k0, k1 + 1), levels):
            direct = pd.critical(J, k, A, B)
            assert crit == direct
            W = J + k
            assert rec["level"] == k and rec["states"] == len({e[0] for e in crit}) and rec["edges"] == len(crit)
            for m in (6, 8):
                assert rec["proj"][m] == len({e[0] >> (W - min(m, W)) for e in crit})
            crit = pd.lift_python(crit)
    assert pd.strip_levels(2, 3, 3, 10, 18) == []
    assert [rec["states"] for rec in pd.strip_levels(2, 0, 0, 1, 2) + pd.strip_levels(2, 3, 3, 1, 2)] == [2, 4]


def test_extension_against_breadth_first_search() -> None:
    """The longest periodic extension of period 9 against a search written here, and the extension of period 36."""
    P = 9
    x, y = pd.word(pd.X), pd.word(pd.Y)
    level, depths = {(x, y)}, []
    while level:
        nxt, valid = set(), 0
        for u, v in level:  # the columns w right of v: v(t + 1) = rule(u(t), v(t), w(t)) at every time
            options = [[b for b in (0, 1) if rule(u[t], v[t], b) == v[(t + 1) % P]] for t in range(P)]
            ext = {(v, w) for w in itertools.product(*options)}
            valid += bool(ext)
            nxt |= ext
        depths.append(valid)  # the pairs of this depth whose last column has a column to its right
        level = nxt
    longest, found, _ = pd.extension(9)
    assert longest == len(depths) == 35 and found == depths and found[-1] == 0
    cols = [tuple((c >> t) & 1 for t in range(36)) for c in pd.EXTENSION36]
    assert len(cols) == 87
    assert any(cols[0] == pd.word(pd.X[r:] + pd.X[:r]) * 4 and cols[1] == pd.word(pd.Y[r:] + pd.Y[:r]) * 4
               for r in range(9))
    for j in range(1, 86):
        assert all(cols[j][(t + 1) % 36] == rule(cols[j - 1][t], cols[j][t], cols[j + 1][t]) for t in range(36))
    assert all(any(rule(cols[85][t], cols[86][t], b) == cols[86][(t + 1) % 36] for b in (0, 1)) for t in range(36))
    assert 72 - sum(cols[0]) - sum(cols[1]) == 20
    assert pd.check_extension(pd.EXTENSION36, 36) == (20, 85)


def test_column_map_against_rule30() -> None:
    """The F-orbit of the core pair, with the left column found from Rule 30 itself: preperiod 12, cycle 135."""
    for r in range(9):
        pair = (pd.word(pd.X[r:] + pd.X[:r]), pd.word(pd.Y[r:] + pd.Y[:r]))
        seen: dict = {}
        while pair not in seen:
            seen[pair] = len(seen)
            assert pd.column_map(*pair) == (left_column(*pair), pair[0])
            pair = (left_column(*pair), pair[0])
        assert (seen[pair], len(seen) - seen[pair]) == (12, 135) == pd.preperiod(*next(iter(seen)))


def test_quad_words_against_closed_walks() -> None:
    """The four-column words of the closed walks of length 7 and 14 of the critical graph of G(4, 4) at 11/7."""
    crit = zero_cycle_edges(4, 4, 11, 7)
    assert crit is not None
    succ: dict[int, set[int]] = {}
    for s, d, _ in crit:
        succ.setdefault(s, set()).add(d)
    expected = {}
    for P in (7, 14):
        words = set()

        def walk(path: list[int]) -> None:
            if len(path) == P:
                if path[0] in succ[path[-1]]:
                    cols = [tuple((s >> (7 - j)) & 1 for s in path) for j in range(4)]
                    words.add(min(tuple(c[r:] + c[:r] for c in cols) for r in range(P)))
                return
            for d in succ[path[-1]]:
                walk(path + [d])

        for s in succ:
            walk([s])
        whites = {sum(P - sum(c) for c in w) for w in words}
        assert len(whites) == 1
        on_cycle = 0
        for w in words:
            pair, seen = (w[2], w[3]), set()
            while pair not in seen:
                seen.add(pair)
                pair = (left_column(*pair), pair[0])
            on_cycle += pair == (w[2], w[3])
        expected[P] = (len(words), whites.pop(), on_cycle)
    assert pd.quad_words(4, 14) == expected == {7: (1, 11, 0), 14: (3, 22, 0)}
