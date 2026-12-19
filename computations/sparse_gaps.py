"""The gap-class certificates of `SparseGaps`, `SparseOnes` and `SparseZeros`, the parameters they need, and the blocks
`SparsePeriods` leaves.

A column reads a rare value `v` now and then and `!v` in between. The window of `K` cells right of it, with the cell
beyond them free, is held as a set of windows: a boolean array over the `2^K` windows, bit `x - 1` of a window for cell
`k + x`, as `codeFrom` packs it. `image` steps a set beside a column reading `c`. `gap_set` carries a set across a gap
of `g` steps of `!v`, with every gap of `N` steps or more in one class `N` whose set is closed under steps of `!v`.
`levels` follows a chain of rare times whose consecutive gaps together hold at least `M` steps, and `check` is
`SparseGaps.check`: the class-`N` sets are closed, and the first window cell after the chain is the function `want` of
the class of the last gap and of the steps since, wherever `need` holds. `first_cells` gives the values of that cell
that `want` must match, `undetermined` the pairs of classes at which it takes both values, and `scan` the parameters at
which it is determined. `at_any_top_class` tells when a failure at one top class is a failure at every top class.

`candidate_blocks` lists the pairs `(a, b)` of `SparsePeriods`: `0 < b`, `a <= b`, and `a + b + 2 <= P` or `a = b < P`,
for the bound `P` on the period, 27 with at most two 1s and 23 with at most two 0s. `excluded_by` names the uniform
exclusions in Lean, of the kit and of this repository, that rule out a block for the center column, and
`kit_two_zeros_bound` is the longest period with at most two 0s that the kit's long-runs criterion and Theorem B leave.

    python -m computations.sparse_gaps            # both certificates and their first-cell tables, under a second
    python -m computations.sparse_gaps --scan     # which widths, levels, bounds and top classes determine it, seconds
    python -m computations.sparse_gaps --blocks   # the blocks left for 1s and for 0s, the uniform exclusions that
                                                  # cover some of them, and the kit's bound for two 0s, under a second
"""

from __future__ import annotations

import argparse
import functools
import re
import sys
from collections.abc import Callable
from dataclasses import dataclass

import numpy as np
from tqdm.auto import tqdm


@dataclass(frozen=True)
class Certificate:
    """The arguments of one `SparseGaps.check`: the rare value, the width, the bound on two consecutive gaps, the top
    class, the closure fuel and the levels."""
    v: int
    K: int
    M: int
    N: int
    fuel: int
    L: int


# `SparseOnes.certificate`: `check true 12 26 18 64 4 (fun _ _ => true) want`.
ONES = Certificate(v=1, K=12, M=26, N=18, fuel=64, L=4)
# `SparseZeros.certificate`: `check false 7 22 23 64 1 (compat 22 23) want`.
ZEROS = Certificate(v=0, K=7, M=22, N=23, fuel=64, L=1)


def ones_want(h: int, i: int) -> int:
    """`SparseOnes.want`: the first window cell `i` steps of 0 after the last 1 of a chain whose last gap has class
    `h`."""
    return int(min(h, 2) <= i)


def zeros_want(h: int, i: int) -> int:
    """`SparseZeros.want`: the first window cell `i` steps of 1 after a 0, whatever the class `h` of the gap before."""
    return int(i % 2 == 0 and i <= 6)


def compat(M: int, N: int, h: int, g: int) -> bool:
    """`SparseGaps.compat`: gaps of classes `h` and `g` can together hold `M` steps."""
    return M <= h + g or h == N or g == N


def always(h: int, i: int) -> bool:
    """The `need` of `SparseOnes`: every class pair."""
    return True


@functools.cache
def step_table(K: int) -> np.ndarray:
    """The window after one step, indexed by the column's value, the free cell and the window."""
    windows = np.arange(1 << K, dtype=np.int64)  # (2^K,)
    bits = [(windows >> x) & 1 for x in range(K)]  # K x (2^K,)
    table = np.zeros((2, 2, 1 << K), dtype=np.int64)  # (2, 2, 2^K)
    for c in (0, 1):
        for u in (0, 1):
            for x in range(K):
                left = c if x == 0 else bits[x - 1]  # (2^K,) or a scalar
                right = u if x == K - 1 else bits[x + 1]  # (2^K,) or a scalar
                table[c, u] |= (left ^ (bits[x] | right)) << x
    table.setflags(write=False)
    return table


def image(K: int, c: int, X: np.ndarray) -> np.ndarray:
    """`SparseGaps.img`: the windows one step after those of `X`, beside a column reading `c`, for both free cells."""
    # X: (2^K,)
    table = step_table(K)  # (2, 2, 2^K)
    out = np.zeros(1 << K, dtype=bool)  # (2^K,)
    held = np.flatnonzero(X)  # (n,)
    out[table[c, 0, held]] = True
    out[table[c, 1, held]] = True
    return out


def run(K: int, c: int, n: int, X: np.ndarray) -> np.ndarray:
    """`SparseGaps.run`: `n` steps beside a column reading `c`."""
    # X: (2^K,)
    for _ in range(n):
        X = image(K, c, X)  # (2^K,)
    return X


def close(K: int, c: int, X: np.ndarray) -> tuple[np.ndarray, int]:
    """The least set that holds `X` and its own image beside a column reading `c`, and the rounds of `SparseGaps.close`
    that reach it."""
    # X: (2^K,)
    rounds = 0
    while True:
        Y = X | image(K, c, X)  # (2^K,)
        if np.array_equal(Y, X):
            return X, rounds
        X, rounds = Y, rounds + 1


def gap_set(cert: Certificate, Z: np.ndarray, g: int) -> tuple[np.ndarray, int]:
    """`SparseGaps.gapSet`: the windows at the next rare time after a gap of class `g` from the windows `Z`, and the
    closure rounds that class `N` takes."""
    # Z: (2^K,)
    X = image(cert.K, cert.v, Z)  # (2^K,)
    if g < cert.N:
        return run(cert.K, 1 - cert.v, g, X), 0
    return close(cert.K, 1 - cert.v, run(cert.K, 1 - cert.v, cert.N, X))


def union(cert: Certificate, W: list[np.ndarray], g: int) -> np.ndarray:
    """`SparseGaps.union`: the windows of the classes that fit the class `g`."""
    # W: (N + 1) x (2^K,)
    out = np.zeros(1 << cert.K, dtype=bool)  # (2^K,)
    for h in range(cert.N + 1):
        if compat(cert.M, cert.N, h, g):
            out |= W[h]
    return out


def levels(cert: Certificate, L: int) -> tuple[list[np.ndarray], int]:
    """`SparseGaps.level` at `L`: the windows at the last rare time of a chain of `L` gaps, by the class of the last
    gap, and the most closure rounds taken."""
    W = [np.ones(1 << cert.K, dtype=bool) for _ in range(cert.N + 1)]  # (N + 1) x (2^K,)
    most = 0
    for _ in range(L):
        nxt = []  # (N + 1) x (2^K,), filled class by class
        for g in range(cert.N + 1):
            S, rounds = gap_set(cert, union(cert, W, g), g)  # S: (2^K,)
            nxt.append(S)
            most = max(most, rounds)
        W = nxt
    return W, most


def first_cells(cert: Certificate, need: Callable[[int, int], bool]) -> tuple[dict[tuple[int, int], set[int]], int]:
    """The values of the first window cell `i` steps after the last rare time of a chain whose last gap has class `h`,
    for every pair `(h, i)` with `need h i`, and the most closure rounds taken."""
    W, most = levels(cert, cert.L)  # W: (N + 1) x (2^K,)
    cells = {}
    for h in range(cert.N + 1):
        for i in range(cert.N + 1):
            if need(h, i):
                S, rounds = gap_set(cert, W[h], i)  # S: (2^K,)
                most = max(most, rounds)
                cells[(h, i)] = set((np.flatnonzero(S) & 1).tolist())
    return cells, most


def check(cert: Certificate, need: Callable[[int, int], bool], want: Callable[[int, int], int]) -> bool:
    """`SparseGaps.check`: every closure ends within the fuel and the first window cell is `want h i` wherever
    `need h i`."""
    cells, most = first_cells(cert, need)
    return most < cert.fuel and all(values == {want(h, i)} for (h, i), values in cells.items())


def undetermined(cert: Certificate, need: Callable[[int, int], bool]) -> list[tuple[int, int]]:
    """The pairs `(h, i)` with `need h i` at which the first window cell takes both values."""
    cells, _ = first_cells(cert, need)
    return sorted(pair for pair, values in cells.items() if len(values) > 1)


def determined(cert: Certificate, need: Callable[[int, int], bool]) -> bool:
    """Whether the first window cell is one value at every needed pair, whatever that value is."""
    return not undetermined(cert, need)


def at_any_top_class(cert: Certificate, pairs: list[tuple[int, int]]) -> bool:
    """Whether both values at the pairs `pairs` mean both values at every top class: `N >= M` and some pair has
    `h < N` and `i < N`.

    Images, runs and closures commute with unions, the set of class `N` is the union of the sets after every gap of `N`
    steps or more, and with `N >= M` two classes fit exactly when gaps of those classes sum to at least `M`. So the sets
    are the unions, over the chains of gaps they stand for, of the windows reached from every window at the first rare
    time. Both values at classes `h, i < N` then come from chains of gaps `h` and `i` exactly, which the sets of every
    top class hold, at a pair that `compat` needs when `need` is `compat M N`, since `h + i >= M`."""
    return cert.N >= cert.M and any(h < cert.N and i < cert.N for h, i in pairs)


def table_rows(cert: Certificate, need: Callable[[int, int], bool]) -> list[str]:
    """One line per class `h` of the last gap: the first window cell at `i = 0 .. N` steps, `*` where both values occur
    and `.` where `need` leaves it out."""
    cells, _ = first_cells(cert, need)
    rows = []
    for h in range(cert.N + 1):
        marks = []
        for i in range(cert.N + 1):
            values = cells.get((h, i))
            marks.append("." if values is None else "*" if len(values) > 1 else str(values.pop()))
        rows.append(f"  h = {h:2d}: {''.join(marks)}")
    return rows


def scan() -> list[str]:
    """The widths, levels, bounds and top classes at which the first cell is determined, around the two certificates.
    A failure at a top class `N >= M` at classes below `N` is marked as a failure at every top class."""
    ones = [(f"ones K=12 L={L} M=26 N=18", Certificate(1, 12, 26, 18, 64, L), always) for L in (4, 5)]
    ones += [(f"ones K={K} L={L} M=26 N=30", Certificate(1, K, 26, 30, 64, L), always)
             for K in (10, 11) for L in (3, 4, 5)]
    ones += [("ones K=12 L=3 M=26 N=30", Certificate(1, 12, 26, 30, 64, 3), always)]
    ones += [(f"ones K=12 L={L} M={M} N=30", Certificate(1, 12, M, 30, 64, L), always)
             for M in (24, 25) for L in (4, 5)]
    ones += [(f"ones K=12 L=4 M=26 N={N}", Certificate(1, 12, 26, N, 64, 4), always) for N in (13, 15, 17)]
    zeros = [(f"zeros K={K} L=1 M=22 N=23", Certificate(0, K, 22, 23, 64, 1), functools.partial(compat, 22, 23))
             for K in (5, 6, 7, 9)]
    zeros += [(f"zeros K={K} L={L} M=21 N=23", Certificate(0, K, 21, 23, 64, L), functools.partial(compat, 21, 23))
              for K in range(7, 12) for L in (1, 2)]
    zeros += [(f"zeros K=7 L=1 M=22 N={N}", Certificate(0, 7, 22, N, 64, 1), functools.partial(compat, 22, N))
              for N in (15, 18)]
    lines = []
    for name, cert, need in tqdm(ones + zeros, desc="parameters", file=sys.stderr):
        pairs = undetermined(cert, need)
        verdict = ("determined" if not pairs else
                   "not determined at any top class" if at_any_top_class(cert, pairs) else "not determined")
        lines.append(f"{name}: {verdict}")
    return lines


def candidate_blocks(max_period: int) -> list[tuple[int, int]]:
    """The pairs `(a, b)` of the blocks `v (!v)^a v (!v)^b` that `SparsePeriods.few_ones` and `few_zeros` leave for a
    bound `max_period` on the period: `0 < b`, `a <= b`, and `a + b + 2 <= max_period` (two `v` in a period) or `a = b`
    and `a + 1 <= max_period` (one), each block once."""
    pairs = {(a, b) for a in range(max_period) for b in range(max(a, 1), max_period) if a + b + 2 <= max_period}
    pairs |= {(a, a) for a in range(1, max_period)}
    return sorted(pairs)


def block_word(v: int, a: int, b: int) -> str:
    """`SparsePeriods.pairBlock v a b` as a string of 0s and 1s."""
    w = str(1 - v)
    return str(v) + w * a + str(v) + w * b


def primitive_root(word: str) -> str:
    """The shortest word whose repetition is `word`."""
    return next(word[:p] for p in range(1, len(word) + 1)
                if len(word) % p == 0 and word[:p] * (len(word) // p) == word)


def cyclic_runs(word: str, letter: str) -> list[int]:
    """The lengths of the maximal runs of `letter` in `word` read cyclically; `word` holds the other letter."""
    start = word.index("0" if letter == "1" else "1")
    turned = word[start:] + word[:start]
    return [len(run) for run in turned.split("0" if letter == "1" else "1") if run]


# The thresholds of `TailFamilies14.tail_thresholds_column` for the tails with at most two 1s: no column repeats
# `0^q u` with `q` at least the threshold of `u`.
ONE_TAILS = {"1": 10, "11": 8, "101": 9, "1001": 16, "10001": 11, "100001": 17}

# `WallSegments.run_family_column`: no column repeats `1^a h 0^z t` with `a >= 9`, `h` one of `0` and `011`, and `t`
# one of the empty word and `10`.
WALL_FAMILY = re.compile(r"1{9,}(0|011)0*(10)?")


def long_runs(word: str) -> bool:
    """The kit's long-runs criterion, `Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs`: every run of 1s
    of the repeated word, read cyclically, has length at least 9, which a word without 1s meets. `word` holds a 0."""
    return all(r >= 9 for r in cyclic_runs(primitive_root(word), "1"))


def theorem_b(word: str) -> bool:
    """The kit's Theorem B, `Rule30FiniteBlackRuns.no_long_black_run`: some run of `r` 1s of the repeated word, of least
    period `P`, has `9 * ((P - r + 10) // 2) <= r`. `word` holds a 0."""
    root = primitive_root(word)
    return any(9 * ((len(root) - r + 10) // 2) <= r for r in cyclic_runs(root, "1"))


def tail_family(turns: set[str]) -> bool:
    """`TailFamilies14.tail_thresholds_column` for the tails of `ONE_TAILS`: one of the words `turns` is `0^q u` with
    `q` at least the threshold of `u`."""
    return any(w.endswith(u) and set(w[:len(w) - len(u)]) == {"0"} and len(w) - len(u) >= bound
               for w in turns for u, bound in ONE_TAILS.items())


def excluded_by(v: int, word: str) -> list[str]:
    """The uniform exclusions in Lean that rule out, for the center column, repeating `word`, a word with one or two
    `v` and at least one `!v`, each named by its module: for 1s the kit's `Rule30WhiteEndNine` (`1 0^q`, `q >= 9`) and
    `Rule30WhiteRunEight` (`0^r 1 1`, `r >= 8`) and this repository's `TailFamilies14` (`0^q u` for the tails `u` of
    `ONE_TAILS`); for 0s the kit's `Rule30FiniteBlackRuns`, by the long-runs criterion, which covers `0 1^k` for
    `k >= 9`, or by Theorem B, and this repository's `WallSegments`. All of them but the two kit modules for 1s hold for
    every column of every row with a leftmost 1. A word is matched in every rotation of its primitive root and of the
    root written twice, since the theorems hold from any time on."""
    root = primitive_root(word)
    turns = {w[r:] + w[:r] for w in (root, root * 2) for r in range(len(w))}
    names = []
    if v == 1:
        if any(re.fullmatch(r"10{9,}", w) for w in turns):
            names.append("Rule30WhiteEndNine")
        if any(re.fullmatch(r"0{8,}11", w) for w in turns):
            names.append("Rule30WhiteRunEight")
        if tail_family(turns):
            names.append("TailFamilies14")
    else:
        if long_runs(root) or theorem_b(root):
            names.append("Rule30FiniteBlackRuns")
        if any(WALL_FAMILY.fullmatch(w) for w in turns):
            names.append("WallSegments")
    return names


def kit_two_zeros_bound(limit: int) -> int:
    """The longest period, up to `limit`, of a word with one or two 0s that neither the kit's long-runs criterion nor
    its Theorem B rules out."""
    longest = 0
    for P in range(2, limit + 1):
        words = ["0" + "1" * (P - 1)] + ["0" + "1" * a + "0" + "1" * (P - 2 - a) for a in range((P - 2) // 2 + 1)]
        if any(not long_runs(w) and not theorem_b(w) for w in words):
            longest = P
    return longest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--scan", action="store_true", help="which parameters determine the first window cell")
    parser.add_argument("--blocks", action="store_true", help="the blocks left by SparsePeriods and their exclusions")
    args = parser.parse_args()
    if args.scan:
        print("\n".join(scan()))
        return
    if args.blocks:
        for name, v, bound in (("at most two 1s", 1, 27), ("at most two 0s", 0, 23)):
            pairs = candidate_blocks(bound)
            covered = 0
            print(f"{name}, period at most {bound}: {len(pairs)} blocks")
            for a, b in pairs:
                names = excluded_by(v, block_word(v, a, b))
                covered += bool(names)
                print(f"  ({a}, {b}) {block_word(v, a, b)}  {' '.join(names)}")
            print(f"  ruled out for the center column by these uniform exclusions: {covered} of {len(pairs)}")
        print(f"longest period with one or two 0s that the kit's long-runs criterion and Theorem B leave, "
              f"up to 200: {kit_two_zeros_bound(200)}")
        return
    for name, cert, need, want in (("SparseOnes", ONES, always, ones_want),
                                   ("SparseZeros", ZEROS, functools.partial(compat, ZEROS.M, ZEROS.N), zeros_want)):
        _, most = first_cells(cert, need)
        print(f"{name}.certificate {cert}: check {check(cert, need, want)}, at most {most} closure rounds")
        print("  first window cell by the class h of the last gap and the steps i since its end:")
        print("\n".join(table_rows(cert, need)))


if __name__ == "__main__":
    main()
