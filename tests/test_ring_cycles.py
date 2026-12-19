"""Tests for computations/ring_cycles.py: the C program against a walk of the functional graph in Python, the
power-of-two cycles on small rings, the closed walks of cyclic words that those cycles give, the cycles of the column
graph against Kosaraju's algorithm on all 4^L states, and the traveling wave of 128 cells."""

from computations import edge_periodic_points as epp
from computations import light_return_words as lrw
from computations import ring_cycles as rc


def own_step(u: int, P: int) -> int:
    """H on a P-bit integer, bit by bit."""
    out = 0
    for e in range(P):
        out |= (((u >> e) & 1) ^ (((u >> ((e - 1) % P)) & 1) | ((u >> ((e - 2) % P)) & 1))) << e
    return out


def own_cycles(P: int) -> list[list[int]]:
    """Every cycle of H on P cells, each as the list of its words, by following each word until a repeat."""
    owner: dict[int, int] = {}
    cycles = []
    for x in range(1 << P):
        y = x
        while y not in owner:
            owner[y] = x
            y = own_step(y, P)
        if owner[y] == x:
            cycle = [y]
            z = own_step(y, P)
            while z != y:
                cycle.append(z)
                z = own_step(z, P)
            cycles.append(cycle)
    return cycles


def word(u: int, P: int) -> str:
    return "".join(str((u >> e) & 1) for e in range(P))


def test_against_python_walk() -> None:
    for P in range(1, 13):
        cycles = own_cycles(P)
        lengths: dict[int, int] = {}
        for cycle in cycles:
            lengths[len(cycle)] = lengths.get(len(cycle), 0) + 1
        assert rc.ring_cycles(P) == lengths, P
        powers = sorted((len(c), word(min(c), P)) for c in cycles if len(c) & (len(c) - 1) == 0)
        assert sorted(rc.power_cycles(P)) == powers, P
        for cycle in cycles[:20]:
            assert all(rc.step(word(a, P), P) == word(b, P) for a, b in zip(cycle, cycle[1:] + cycle[:1]))


def test_power_cycles_to_18() -> None:
    for P in range(1, 19):
        expected = [(1, "0" * P)]
        if P % 4 == 0:
            expected.append((8, "1000" * (P // 4)))
        if P % 2 == 0:
            expected.append((2, "10" * (P // 2)))
        assert sorted(rc.power_cycles(P)) == sorted(expected), P


def test_closed_walks_of_cyclic_words() -> None:
    """A cycle of H of length dividing L on P cells is a closed walk of P states in the column graph of period L:
    W_e(t) is cell e of H^t(u), and the state (W_(e-1), W_e) has (W_e, W_(e+1)) among its children."""
    for u, P, period in (("1000", 4, 8), ("10", 2, 2), ("100010001000", 12, 8)):
        for L in (period, 2 * period, 4 * period):
            rows = [u]
            for _ in range(L - 1):
                rows.append(rc.step(rows[-1], P))
            assert rc.step(rows[-1], P) == u
            words = [sum(int(rows[t][e]) << t for t in range(L)) for e in range(P)]
            for e in range(P):
                state = (words[(e - 1) % P], words[e])
                assert (words[e], words[(e + 1) % P]) in lrw.children(state, L), (u, L, e)


def own_components(L: int) -> tuple[set[tuple[int, int]], list[list[tuple[int, int]]]]:
    """On all 4^L states, with the successors of `light_return_words.children`: the strongly connected components with
    a cycle, by Kosaraju's algorithm, and the states reachable from one of them that reach one of them."""
    N = 1 << L
    states = [(v, w) for v in range(N) for w in range(N)]
    succ = {s: lrw.children(s, L) for s in states}
    pred: dict[tuple[int, int], list[tuple[int, int]]] = {s: [] for s in states}
    for s in states:
        for t in succ[s]:
            pred[t].append(s)
    seen: set[tuple[int, int]] = set()
    finish: list[tuple[int, int]] = []
    for root in states:
        if root in seen:
            continue
        seen.add(root)
        work = [(root, 0)]
        while work:
            node, i = work.pop()
            if i < len(succ[node]):
                work.append((node, i + 1))
                child = succ[node][i]
                if child not in seen:
                    seen.add(child)
                    work.append((child, 0))
            else:
                finish.append(node)
    owner: dict[tuple[int, int], tuple[int, int]] = {}
    parts = []
    for root in reversed(finish):
        if root in owner:
            continue
        owner[root] = root
        part, todo = [root], [root]
        while todo:
            for q in pred[todo.pop()]:
                if q not in owner:
                    owner[q] = root
                    part.append(q)
                    todo.append(q)
        if len(part) > 1 or root in succ[root]:
            parts.append(sorted(part))

    def closure(start: list[tuple[int, int]], step: dict) -> set[tuple[int, int]]:
        found, todo = set(start), list(start)
        while todo:
            for q in step[todo.pop()]:
                if q not in found:
                    found.add(q)
                    todo.append(q)
        return found

    cyclic = [s for part in parts for s in part]
    core = closure(cyclic, succ) & closure(cyclic, pred)
    return core, sorted(parts, key=lambda part: (len(part), part))


def test_column_cycles_against_kosaraju() -> None:
    for L in (2, 4, 8):
        core, parts = own_components(L)
        assert rc.column_core(L) == core, L
        assert rc.column_cycles(L) == parts, L
    assert [len(part) for part in parts] == [1, 2, 4, 4]
    assert [sorted({rc.time_period(w, 8) for s in part for w in s}) for part in parts] == [[1], [2], [8], [8]]


def test_states_with_a_predecessor() -> None:
    """The C program indexes the states (v, w) with v inside the differences of w: 3^L + 1 of them for even L, and
    exactly the states with a predecessor."""
    for L in (2, 4, 6):
        N = 1 << L
        targets = {t for v in range(N) for w in range(N) for t in lrw.children((v, w), L)}
        inside = set()
        for w in range(N):
            dw = (((w >> 1) | (w << (L - 1))) ^ w) & (N - 1)
            inside |= {(v, w) for v in range(N) if v & ~dw == 0}
        assert targets == inside and len(inside) == 3 ** L + 1, L


WAVE = ("11001010111110000100011011011111100101110101101100110110001111010000011001110101001000000111100010100100111010"
        "011010001011000101")


def test_traveling_wave() -> None:
    """The cycle of 128 states of G_16: a word u of 128 cells, 65 black, least period 128, with H(u) equal to u moved 72
    cells (cell e of H(u) is cell e - 72 of u), so H^16(u) = u; its diagonals are a closed walk of 128 states of G_16
    that the start does not reach. Its mirror image moves 57 cells per step under Rule 30 itself."""
    P = len(WAVE)
    assert P == 128 and WAVE.count("1") == 65 and rc.primitive(WAVE)
    moved = WAVE[-72:] + WAVE[:-72]
    assert rc.step(WAVE, P) == moved
    rows = [WAVE]
    for _ in range(15):
        rows.append(rc.step(rows[-1], P))
    assert rc.step(rows[-1], P) == WAVE and len(set(rows)) == 16
    words = [sum(int(rows[t][e]) << t for t in range(16)) for e in range(P)]
    walk = [(words[(e - 1) % P], words[e]) for e in range(P)]
    assert len(set(walk)) == P
    assert all(walk[(e + 1) % P] in lrw.children(walk[e], 16) for e in range(P))
    reachable, _ = epp.state_graph(16)
    assert len(reachable) == 67 and not set(walk) & set(reachable)
    mirror = WAVE[::-1]
    rule30 = "".join(str(int(mirror[(e - 1) % P]) ^ (int(mirror[e]) | int(mirror[(e + 1) % P]))) for e in range(P))
    assert rule30 == mirror[-57:] + mirror[:-57]
