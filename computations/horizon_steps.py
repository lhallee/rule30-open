"""The increments of the horizons of the recursion on black cells for `Q01` and for its gap form, the excess of the
nodes of the tree of `few_black`, the growth of both trees, and the least weights of the prefixes of the kit's GE2,
quoted by the negative result `negative-results/period-two/horizon-steps.md`.

A start of the zero-boundary left half is packed into y, bit k - 1 = depth k, one step is
`held(y) = (y >> 1) ^ (y | (y << 1))`, and d(y) is the number of trace bits the acceptor takes before it rejects one:
the first white even step for `Q01` (`few_black.first_white`), `gap_mass.gap_len` for the gap form. The tree of
`few_black` and `gap_mass` has the root 0, and the children of y, whose black cells lie below bit `nxt`, are y + 2^b for
nxt <= b <= d(y); the horizon H(M) is one more than the largest d over the nodes with at most M black cells. The excess
of a node y with top bit b is d(y) - b - 1, and E(M) is the largest excess over the nodes with M black cells.

`k_tree` and `gap_tree` walk the trees depth first in `computations/horizon_steps.c` (the same trees as
`few_black.horizons` and `gap_mass.horizons`, which the tests compare), and `k_tree` also counts the nodes of each
excess. `ge2_prefixes` enumerates the seed prefixes whose trace prefix of length n = 2m satisfies the kit's
`GE2 (tr y) m` (kit main, `Rule30PeriodTwoWidth13`) and gives their number and least weight; the kit's open
`ConjS4GE2` says that the least weight w at every n = 2m >= 2 has n + 2 <= 4 w.

`stripe_deviation` is the first bit at which a start differs from the stripe, the start black at every odd depth,
which `held` fixes. `coin_growth`, `coin_density` and `coin_least` are the predictions of a model in which every seed
bit is a fair coin given the trace (a heuristic): a trace language with theta^n words of length n has trees that grow
by theta / (2 - theta) per black cell, and prefixes of length n whose least weight is about alpha n, with
h(alpha) = 1 - log2 theta for the binary entropy h; `coin_least` is the least weight the model expects among a given
number of prefixes. theta is sqrt 2 for `Q01`, `gap_theta` for the gap form and `ge2_theta` for GE2.

    python -m computations.horizon_steps k 20      # H(M), its increments, the nodes and E(M) to M = 20: about 25 s
    python -m computations.horizon_steps gap 75    # the same for the gap form to M = 75: about 20 s
    python -m computations.horizon_steps ge2 140   # the GE2 prefixes to length 140 and ConjS4GE2: about 50 s
    python -m computations.horizon_steps coin      # the fair-coin predictions: under a second
"""

from __future__ import annotations

import argparse
import math
import subprocess
import sys

import numpy as np

from functools import cache
from pathlib import Path

from tqdm.auto import tqdm


@cache
def _binary() -> Path:
    """computations/horizon_steps.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("horizon_steps", ("-O2", "-w"))


@cache
def _run(mode: str, value: int, progress: bool = False) -> tuple[tuple[str, ...], ...]:
    """The result lines of the C program, split into fields; with `progress`, its progress lines drive a bar on
    stderr."""
    command = [str(_binary()), mode, str(value)]
    proc = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
    assert proc.stdout is not None
    bar = tqdm(total=1000, desc=f"{mode} {value}", file=sys.stderr, disable=not progress, leave=False)
    lines = []
    for line in proc.stdout:
        fields = tuple(line.split())
        if fields[0] == "P":
            bar.update(int(fields[1]) - bar.n)
        else:
            lines.append(fields)
    bar.close()
    if proc.wait() != 0:
        raise subprocess.CalledProcessError(proc.returncode, command)
    return tuple(lines)


def k_tree(max_black: int,
           progress: bool = False) -> tuple[list[tuple[int, int, int, int]], dict[tuple[int, int], int]]:
    """The tree of `few_black` to `max_black` black cells: for M = 0 .. max_black, (M, H(M), the nodes with M black
    cells, E(M)), with E(0) = -1; and the number of nodes with M >= 1 black cells and excess e, keyed by (M, e)."""
    rows, excess = [], {}
    for fields in _run("k", max_black, progress):
        values = tuple(int(x) for x in fields[1:])
        if fields[0] == "M":
            rows.append(values)
        else:
            excess[values[0], values[1]] = values[2]
    return rows, excess


def gap_tree(max_black: int, progress: bool = False) -> list[tuple[int, int, int]]:
    """The tree of `gap_mass` to `max_black` black cells: for M = 0 .. max_black, (M, the least H with the kit's
    `NoMass M H`, the nodes with M black cells)."""
    return [tuple(int(x) for x in fields[1:]) for fields in _run("gap", max_black, progress)]


def ge2_prefixes(length: int, progress: bool = False) -> list[tuple[int, int, int]]:
    """For every even n <= length: (n, the seed prefixes y < 2^n with the kit's `GE2 (tr y) (n / 2)`, their least
    weight, or -1 if there is none)."""
    return [tuple(int(x) for x in fields[1:]) for fields in _run("ge2", length, progress)]


def increments(horizons: list[int]) -> list[int]:
    """The increments H(M) - H(M - 1) for M = 1, 2, ..."""
    return [b - a for a, b in zip(horizons, horizons[1:])]


def stripe_deviation(z: int) -> int:
    """The first bit at which the finite start z differs from the stripe, whose bits 0, 2, 4, ... are black."""
    width = z.bit_length() + 2
    stripe = int("01" * (width // 2 + 1), 2)  # bits 0, 2, 4, ... up to beyond the top of z
    diff = z ^ stripe
    return (diff & -diff).bit_length() - 1


def coin_growth(theta: float) -> float:
    """The growth per black cell of the tree of a trace language with theta^n words of length n, if every seed bit is a
    fair coin given the trace (a heuristic): the radius of convergence of sum_n theta^n ((1 + z) / 2)^n, inverted."""
    return theta / (2 - theta)


def coin_density(theta: float) -> float:
    """The least density alpha < 1/2 with binary entropy h(alpha) = 1 - log2 theta: in the fair-coin model the least
    weight of a prefix of length n is about alpha n (a heuristic)."""
    target = 1 - math.log2(theta)
    lo, hi = 1e-12, 0.5
    for _ in range(200):
        mid = (lo + hi) / 2
        entropy = -mid * math.log2(mid) - (1 - mid) * math.log2(1 - mid)
        lo, hi = (mid, hi) if entropy < target else (lo, mid)
    return (lo + hi) / 2


def coin_least(n: int, count: int) -> int:
    """The least weight w at which `count` prefixes of length n, every seed bit a fair coin, are expected to include
    one of weight at most w: the least w with count * P(Binomial(n, 1/2) <= w) >= 1 (a heuristic)."""
    w, below = 0, 1  # below = the number of binary words of length n and weight at most w
    while count * below < 2 ** n:
        w += 1
        below += math.comb(n, w)
    return w


def gap_theta() -> float:
    """The growth per trace bit of the gap acceptor's words: the square root of the lambda > 1 with
    lambda^5 = lambda^2 + 1, the growth per even step of words made of the blocks 110 and 11110."""
    lo, hi = 1.0, 2.0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mid ** 5 < mid ** 2 + 1 else (lo, mid)
    return math.sqrt((lo + hi) / 2)


GE2_PAIRS = ((2, 2), (2, 4), (2, 5), (3, 3), (3, 5), (4, 5), (5, 2), (5, 3), (5, 5))  # the kit's `pairOK 1`


def ge2_theta() -> float:
    """The growth per trace bit of the GE2 words: their white even steps are 2 to 5 pairs of steps apart, with
    consecutive gaps (p, g) among GE2_PAIRS, so the growth lambda per pair is 1 / x for the x at which the matrix
    x^g [(p, g) allowed] has spectral radius 1, and theta is its square root."""
    gaps = (2, 3, 4, 5)
    allowed = np.array([[float((p, g) in GE2_PAIRS) for g in gaps] for p in gaps])  # (4, 4)
    powers = np.array(gaps, dtype=float)  # (4,)

    def radius(x: float) -> float:
        return float(max(abs(np.linalg.eigvals(allowed * x ** powers))))

    lo, hi = 0.5, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if radius(mid) < 1 else (lo, mid)
    return math.sqrt(2 / (lo + hi))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", choices=("k", "gap", "ge2", "coin"))
    parser.add_argument("value", type=int, nargs="?", default=0, help="the black cells of a tree, or a length")
    args = parser.parse_args()
    if args.mode == "k":
        rows, excess = k_tree(args.value, progress=True)
        print("  M  H(M)  incr       nodes  growth  E(M)  2 log2 nodes")
        for i, (m, h, nodes, top) in enumerate(rows):
            incr = f"{h - rows[i - 1][1]:5d}" if i else "     "
            growth = f"{nodes / rows[i - 1][2]:7.4f}" if i else "       "
            print(f"{m:3d} {h:5d} {incr} {nodes:11d} {growth} {top:5d} {2 * math.log2(nodes):13.1f}")
        m = args.value
        ratios = [excess[m, e + 2] / excess[m, e] for e in range(0, 12, 2) if (m, e + 2) in excess]
        print(f"nodes with {m} black cells and excess e + 2, over those with excess e, e = 0, 2, ..., 10:",
              " ".join(f"{r:.4f}" for r in ratios))
    elif args.mode == "gap":
        rows = gap_tree(args.value, progress=True)
        print("  M  H(M)  incr     nodes  growth")
        for i, (m, h, nodes) in enumerate(rows):
            incr = f"{h - rows[i - 1][1]:5d}" if i else "     "
            growth = f"{nodes / rows[i - 1][2]:7.4f}" if i else "       "
            print(f"{m:3d} {h:5d} {incr} {nodes:9d} {growth}")
        print("largest increment:", max(increments([h for _, h, _ in rows])))
    elif args.mode == "ge2":
        rows = ge2_prefixes(args.value, progress=True)
        print("    n     prefixes  least weight w  4 w - n - 2  fair-coin w")
        for n, count, least in rows:
            print(f"{n:5d} {count:12d} {least:15d} {4 * least - n - 2:12d} {coin_least(n, count):12d}")
        margins = [4 * least - n - 2 for n, _, least in rows]
        print("ConjS4GE2 holds to length", args.value, ":", min(margins) >= 0)
    else:
        for name, theta in (("Q01", math.sqrt(2)), ("gap form", gap_theta()), ("GE2", ge2_theta())):
            alpha = coin_density(theta)
            print(f"{name}: theta = {theta:.6f} per trace bit, tree growth {coin_growth(theta):.5f} per black cell, "
                  f"least density {alpha:.4f}, horizon slope {1 / alpha:.3f}")
    sys.stdout.flush()


if __name__ == "__main__":
    main()
