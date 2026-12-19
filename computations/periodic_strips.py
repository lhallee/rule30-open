"""The least white density of J adjacent columns over families of backgrounds of Rule 30 (orbits whose columns all
repeat in time; every background is also periodic in space, as `findings/columns/space-time-backgrounds.md` lists to
period 14), and over the rows that move at the speed of light to the right: the upper bounds on the least white density
of two and four adjacent columns that these families give.

- `columns`: the backgrounds of period P (every column repeats with a period dividing P), the cycles of the column map
  F(u, v) = (w, u), w(t) = u(t + 1) xor (u(t) or v(t)), on pairs of P-periodic words (`periodic_strips.c columns`).
  The least white cells of J = 1 .. 6 adjacent columns over one period, and the spatial period of a background
  attaining each. These are the cycles of `space_time_periodic.cycles`, found here with a bitmap of the visited pairs,
  which reaches P = 17 in 2 GB.
- `ring`: the backgrounds of spatial period dividing n, the cycles of Rule 30 on a ring of n cells (`periodic_strips.c
  ring`). The least white density of 2 and of 4 adjacent columns.
- `slope`: the rows with Phi^p(x) = shift_s(x), that is Phi^p(x)_i = x_(i+s), for s != 0, -p, as cycles of a map on
  words of cells (`periodic_strips.c slope`). Every such row is periodic in space, so its orbit is a background. The
  least white density of 2 and of 4 adjacent columns.
- `light_speed`: the rows with Phi^p(x)_i = x_(i-p), which move right at the speed of light. They are the bi-infinite
  paths of a de Bruijn graph on words of 2p - 1 cells (`part_cycles` gives its strongly connected parts with a
  cycle); when every such part is one simple cycle, these cycles are all the periodic rows. The least white density of
  2 and of 4 adjacent columns.

    python -m computations.periodic_strips columns 1 15          # time periods 1 .. 15: 40 s
    python -m computations.periodic_strips columns 16 17         # 16 and 17: about 6 minutes and 2 GB
    python -m computations.periodic_strips rings 1 31            # rings of 1 .. 31 cells: about 6 minutes
    python -m computations.periodic_strips slopes 22             # |s| > p, |s| + p <= 22: about 2 minutes
    python -m computations.periodic_strips subluminal 12         # 1 - p <= s <= p, s != 0, p <= 12: about 5 minutes
    python -m computations.periodic_strips light 8               # s = -p, p <= 8: 2 s
"""

from __future__ import annotations

import argparse
import itertools
import subprocess
import sys
import numpy as np

from fractions import Fraction
from functools import cache
from math import gcd
from pathlib import Path
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from tqdm.auto import tqdm


@cache
def _binary() -> Path:
    """computations/periodic_strips.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("periodic_strips", ("-O2",))


def _run(*args: object) -> list[str]:
    """The fields of the one line that periodic_strips.c prints."""
    out = subprocess.run([str(_binary()), *map(str, args)], check=True, capture_output=True, text=True).stdout
    return out.split()


def columns(P: int) -> dict[int, tuple[Fraction, int]]:
    """The backgrounds of period P (every column repeats with a period dividing P): for J = 1 .. 6, the least white
    density of J adjacent columns and the spatial period of a background attaining it."""
    fields = _run("columns", P)
    result = {}
    for i, f in enumerate(fields):
        if f.startswith("J") and "/" in fields[i + 1]:
            whites, cells = map(int, fields[i + 1].split("/"))
            result[int(f[1:])] = (Fraction(whites, cells), int(fields[i + 2][1:]))
    return result


def ring(n: int) -> tuple[Fraction, Fraction, int]:
    """The backgrounds of spatial period dividing n: the least white density of 2 and of 4 adjacent columns, and the
    number of cycles of Rule 30 on the ring of n cells."""
    fields = _run("ring", n)
    pair = Fraction(*map(int, fields[fields.index("pair") + 1].split("/")))
    four = Fraction(*map(int, fields[fields.index("four") + 1].split("/")))
    return pair, four, int(fields[fields.index("cycles") + 1])


def slope(p: int, s: int) -> tuple[Fraction, Fraction, int]:
    """The rows with Phi^p(x) = shift_s(x), s != 0, -p: the least white density of 2 and of 4 adjacent columns, and the
    longest row period."""
    fields = _run("slope", p, s)
    pair = Fraction(*map(int, fields[fields.index("pair") + 1].split("/")))
    four = Fraction(*map(int, fields[fields.index("four") + 1].split("/")))
    return pair, four, int(fields[fields.index("longest") + 1].rstrip(":"))


def _fp_center(cells: tuple[int, ...], p: int) -> int:
    """Phi^p on 2p + 1 cells: the middle cell after p steps."""
    c = list(cells)
    for _ in range(p):
        c = [c[i] ^ (c[i + 1] | c[i + 2]) for i in range(len(c) - 2)]
    return c[0]


def column_whites(row: tuple[int, ...], p: int, s: int) -> tuple[list[int], int]:
    """For a row of period L with Phi^p(row) = shift_s(row): the white cells of the columns 0 .. g - 1, g = gcd(s, L),
    over their time period p L / g (column j has the white count of column j mod g), and that period. Asserts the
    equation by running Rule 30 on the ring."""
    L = len(row)
    g = gcd(s, L) if s else L
    cur, wc = list(row), [0] * g
    for _ in range(p):
        for i in range(L):
            wc[i % g] += 1 - cur[i]
        cur = [cur[(i - 1) % L] ^ (cur[i] | cur[(i + 1) % L]) for i in range(L)]
    assert all(cur[i] == row[(i + s) % L] for i in range(L))
    return wc, p * (L // g)


def least_strips(wc: list[int], period: int) -> tuple[Fraction, Fraction]:
    """The least white density of 2 and of 4 adjacent columns, from the white counts of the columns of one spatial
    period over a common time period."""
    g = len(wc)
    pair = min(Fraction(wc[j] + wc[(j + 1) % g], 2 * period) for j in range(g))
    four = min(Fraction(sum(wc[(j + k) % g] for k in range(4)), 4 * period) for j in range(g))
    return pair, four


def part_cycles(src: np.ndarray, dst: np.ndarray, N: int) -> list[tuple[bool, list[int]]]:
    """The strongly connected parts with a cycle of the graph on the states 0 .. N - 1 with the edges src -> dst (no
    repeated edge): for each part, whether it is one simple cycle, and its states, in the order of the cycle when it
    is one and sorted otherwise. A part is one simple cycle exactly when it has as many edges as states: each of its
    states then has one edge out inside the part, and following these edges from any state comes back to it."""
    _, lab = connected_components(csr_matrix((np.ones(len(src)), (src, dst)), shape=(N, N)), directed=True,
                                  connection="strong")  # (N,)
    inside = lab[src] == lab[dst]  # (edges,)
    parts: dict[int, list[int]] = {}
    for e in np.flatnonzero(inside):
        parts.setdefault(int(lab[src[e]]), []).append(int(e))
    result = []
    for edges in parts.values():
        states = sorted({int(src[e]) for e in edges})
        if len(edges) != len(states):
            result.append((False, states))
            continue
        succ = {int(src[e]): int(dst[e]) for e in edges}
        cycle, v = [states[0]], succ[states[0]]
        while v != states[0]:
            cycle.append(v)
            v = succ[v]
        result.append((True, cycle))
    return result


def light_speed(p: int) -> tuple[list[int], bool, Fraction, Fraction]:
    """The rows with Phi^p(x)_i = x_(i-p). By left permutivity Phi^p(x)_i = x_(i-p) xor h(x_(i-p+1) .. x_(i+p)), so they
    are the rows all of whose words of 2p cells have h = 0: the bi-infinite paths of the graph on words of 2p - 1
    cells with an edge for each allowed word. Returns the lengths of the strongly connected parts with a cycle that
    are one simple cycle, whether every such part is one (then these cycles are all the periodic rows), and the least
    white density of 2 and of 4 adjacent columns over the rows of those cycles. A part that is not one simple cycle is
    left out of the lengths and the densities."""
    m = 2 * p - 1
    allowed = [w for w in itertools.product((0, 1), repeat=2 * p) if _fp_center((0,) + w, p) == 0]
    index = {v: i for i, v in enumerate(itertools.product((0, 1), repeat=m))}
    src = np.array([index[w[:-1]] for w in allowed])  # (edges,)
    dst = np.array([index[w[1:]] for w in allowed])  # (edges,)
    nodes = list(index)
    lengths, simple, best2, best4 = [], True, Fraction(1), Fraction(1)
    for one_cycle, cycle in part_cycles(src, dst, len(index)):
        if not one_cycle:
            simple = False
            continue
        lengths.append(len(cycle))
        row = tuple(nodes[v][0] for v in cycle)
        pair, four = least_strips(*column_whites(row, p, -p))
        best2, best4 = min(best2, pair), min(best4, four)
    return sorted(lengths), simple, best2, best4


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("columns", "rings", "slopes", "subluminal", "light"))
    parser.add_argument("numbers", nargs="+", type=int)
    args = parser.parse_args()
    if args.command == "columns":
        lo, hi = args.numbers[0], args.numbers[-1]
        overall: dict[int, Fraction] = {}
        for P in tqdm(range(lo, hi + 1), desc="periods", file=sys.stderr):
            res = columns(P)
            for J, (d, _) in res.items():
                overall[J] = min(overall.get(J, Fraction(1)), d)
            print(f"P={P}: " + ", ".join(f"J={J} {d} (spatial period {L})" for J, (d, L) in res.items()), flush=True)
        print(f"least over P = {lo} .. {hi}: " + ", ".join(f"J={J} {d}" for J, d in overall.items()))
    elif args.command == "rings":
        lo, hi = args.numbers[0], args.numbers[-1]
        b2, b4 = Fraction(1), Fraction(1)
        for n in tqdm(range(lo, hi + 1), desc="rings", file=sys.stderr):
            pair, four, cycles = ring(n)
            b2, b4 = min(b2, pair), min(b4, four)
            print(f"n={n}: cycles {cycles}, least pair {pair}, least four {four}", flush=True)
        print(f"least over n = {lo} .. {hi}: pair {b2}, four {b4}")
    elif args.command in ("slopes", "subluminal"):
        bound = args.numbers[0]
        if args.command == "slopes":  # |s| > p and |s| + p <= bound
            families = [(p, sign * a) for p in range(1, bound) for a in range(p + 1, bound - p + 1) for sign in (1, -1)]
        else:  # 1 - p <= s <= p, s != 0, p <= bound
            families = [(p, s) for p in range(1, bound + 1) for s in range(1 - p, p + 1) if s != 0]
        b2, b4 = (Fraction(2), (0, 0)), (Fraction(2), (0, 0))
        for p, s in tqdm(families, desc="families", file=sys.stderr):
            pair, four, _ = slope(p, s)
            b2, b4 = min(b2, (pair, (p, s))), min(b4, (four, (p, s)))
        print(f"{len(families)} families: least pair {b2[0]} (at p, s = {b2[1]}), least four {b4[0]} "
              f"(at p, s = {b4[1]})")
    elif args.command == "light":
        for p in range(1, args.numbers[0] + 1):
            lengths, simple, pair, four = light_speed(p)
            print(f"p={p}: simple cycles of lengths {lengths}, each part one simple cycle: {simple}, least pair {pair}, "
                  f"least four {four}" + ("" if simple else " (over the simple cycles only)"), flush=True)


if __name__ == "__main__":
    main()
