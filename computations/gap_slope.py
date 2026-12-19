"""The longest white runs of the sideways columns over the gap class, the quantities that the slope hypothesis of
`Rule30Open.PeriodTwo.GapSlope` bounds.

A column y, column -1 of a zero-boundary left half, is in a class from the double step s1 when it is black at the even
times from 2 s1 on and its complement at the odd times, u(s) = !y(2s + 1), obeys the class's law from s1 on with
u(s1) = 1. The classes are the kit's gap law (`gap`: u is a concatenation of the blocks A = 100 and B = 10000, the
black cells of u 3 or 5 apart, kit main `Rule30GateTrap.GapOK`), its refinement `twowords` (no two blocks AA or ABBA in
a row, kit main `Rule30GateTrapWords.TwoWordsOK`), and `binary` (no law, the constraint of the kit's `Q01`). The
sideways columns are col_0 = 0, col_1 = y and col_{j+1}(t) = col_j(t + 1) xor (col_j(t) or col_{j-1}(t)) (the kit's
`recon`), and col_k(t) reads y on [t, t + k).

- L_k is the longest white run of col_k over the columns of the class, at the times from 2 s1 on: a run of col_k
  that starts at a is a property of the window y[a, a + k - 1 + r), so L_k is a maximum over the windows of the
  class (the factors of its words, in either phase). `GapSlope.ZeroRunBound k R` holds exactly for R > L_k.
- L0_k is the same for the runs that start at 2 s1 (an even time, at a black cell of u), the white run that
  `GapSlope.FirstRunBound k R` bounds: it holds exactly for R > L0_k.

`parity_laws` lists the columns col_k that the class makes constant at the even or at the odd times, the laws behind
the kit's eight-column identity (`Rule30SpacingRenormalization.ninth_pair`).

`longest_runs` runs `gap_slope.c`, a depth-first search over the windows of length n = k - 1 with the class read by a
finite automaton on u (`automaton`, built from the blocks by a subset construction). A white cell col_k(a + i) forces
y(a + k - 1 + i), so the run from a is the number of forced values that the class accepts one after the other, found
in O(k / 64) word operations per value from two anti-diagonals of the window. `brute_longest` is an independent check:
it lists the windows of the class from concatenations of blocks and computes col_k on each by the recursion.

`table` prints L_k, L0_k, the number of windows of length k - 1 and an attaining window for each k, then `summary`
(the least-squares lines of L_k and L0_k over k >= 40 and the least intercepts of three lines above them) and
`window_summary` (the least-squares line of log2 of the window count and the slope of L_k that a fair coin predicts
from it, a heuristic).

    python -m computations.gap_slope table --cls gap --kmax 201        # L_k and L0_k, k = 2 .. 201: 7 min on one core
    python -m computations.gap_slope table --cls twowords --kmax 255   # the same for twowords: 3 s
    python -m computations.gap_slope table --cls binary --kmax 34 --cap 1000   # no law, the runs reach the cap: 1 s
    python -m computations.gap_slope check --cls gap --kmax 100        # the search against brute_longest: 3 min
    python -m computations.gap_slope check --cls twowords --kmax 140   # the same for twowords: 35 s
    python -m computations.gap_slope parity --cls gap --kmax 60        # the columns constant at a parity: 1 s
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import numpy as np

from dataclasses import dataclass
from functools import cache
from pathlib import Path
from tqdm.auto import tqdm


BLOCKS = {"A": 3, "B": 5}  # a black cell of u and the white cells after it: the gaps 3 and 5
FORBIDDEN = {"gap": (), "twowords": ("AA", "ABBA")}  # the block words that the block classes exclude
CLASSES = ("gap", "twowords", "binary")
CAP = 100_000  # the longest run followed before the search reports it as unbounded
FIT_FROM = 40  # the least k of the least-squares fits


@cache
def _binary() -> Path:
    """computations/gap_slope.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("gap_slope", ("-O2", "-w"))


def block_moves(cls: str, state: tuple[str, int], u: int) -> list[tuple[str, int]]:
    """The states of the block reader after the symbol u: a state is the last blocks read (as many as the longest
    excluded word less one) and the white cells left in the current block."""
    blocks, left = state
    if left > 0:
        return [(blocks, left - 1)] if u == 0 else []
    if u == 0:
        return []
    memory = max((len(word) for word in FORBIDDEN[cls]), default=1) - 1
    moves = []
    for block, gap in BLOCKS.items():
        read = blocks + block
        if not any(read.endswith(word) for word in FORBIDDEN[cls]):
            moves.append((read[-memory:] if memory else "", gap - 1))
    return moves


def automaton(cls: str, first: bool) -> tuple[int, tuple[tuple[int, int], ...]]:
    """A deterministic automaton on u for the class: its start state and, for each state, the states after u = 0 and
    u = 1 (-1 where the class stops). With `first` it reads u from a black cell at the start of the column (the windows
    of L0_k); otherwise it reads every factor of the class's words (those of L_k)."""
    if cls == "binary":
        return (0, ((-1, 1), (1, 1))) if first else (0, ((0, 0),))
    origin = ("", 0)
    reached, frontier = {origin}, [origin]
    while frontier:
        state = frontier.pop()
        for u in (0, 1):
            for nxt in block_moves(cls, state, u):
                if nxt not in reached:
                    reached.add(nxt)
                    frontier.append(nxt)
    assert all(block_moves(cls, s, 0) or block_moves(cls, s, 1) for s in reached), "a state with no way on"
    start = frozenset([origin] if first else reached)
    index, order, table = {start: 0}, [start], []
    for subset in order:  # the subset construction; `order` grows as new subsets appear
        row = []
        for u in (0, 1):
            image = frozenset(nxt for state in subset for nxt in block_moves(cls, state, u))
            if not image:
                row.append(-1)
                continue
            if image not in index:
                index[image] = len(order)
                order.append(image)
            row.append(index[image])
        table.append((row[0], row[1]))
    return 0, tuple(table)


@dataclass(frozen=True)
class Row:
    """One depth of the search: the windows of length k - 1, the longest run (CAP or the cap given when no bound was
    found), the windows that attain it, and the first of them as the parity of its first time and its values."""
    k: int
    windows: int
    longest: int
    attaining: int
    phase: int
    window: str


@cache
def longest_runs(cls: str, kmax: int, first: bool = False, cap: int = CAP, progress: bool = False) -> tuple[Row, ...]:
    """L_k (or, with `first`, L0_k) of the class for k = 2 .. kmax, by `gap_slope.c`. With `progress`, a bar over the
    share of the windows searched goes to stderr."""
    start, table = automaton(cls, first)
    command = [str(_binary()), str(kmax - 1), str(cap), "1" if first else "2", str(len(table)), str(start),
               *(str(state) for row in table for state in row)]
    proc = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
    assert proc.stdout is not None
    bar = tqdm(total=1000, desc=f"{cls} to k = {kmax}{' from 2 s1' if first else ''}", file=sys.stderr,
               disable=not progress, leave=False)
    rows = []
    for line in proc.stdout:
        fields = line.split()
        if fields[0] == "p":
            bar.update(int(fields[1]) - bar.n)
            continue
        k, windows, longest, attaining, phase = (int(x) for x in fields[:5])
        rows.append(Row(k, windows, longest, attaining, phase, fields[5] if len(fields) > 5 else ""))
    bar.close()
    if proc.wait() != 0:
        raise subprocess.CalledProcessError(proc.returncode, command)
    return tuple(rows)


def class_windows(cls: str, length: int, first: bool, phases: tuple[int, ...] = (0, 1)) -> set[int]:
    """The windows y[a, a + length) of the class as numbers, bit i being y(a + i), listed from concatenations of blocks
    rather than through the automaton: with `first` those that start at 2 s1, otherwise every window that starts at a
    time of one of the parities `phases`. Not for the binary class."""
    odd = (length + 1) // 2  # the most odd times a window of this length holds
    words = set()  # the words u of length `odd` as numbers, bit j being the j-th odd time
    stack = [("", 0, 0)]  # (all the blocks so far, the cells, their number)
    while stack:
        blocks, value, size = stack.pop()
        if size >= odd + (0 if first else 5):
            for offset in range(1 if first else 5):
                words.add((value >> offset) & ((1 << odd) - 1))
            continue
        for block, gap in BLOCKS.items():
            read = blocks + block
            if not any(word in read for word in FORBIDDEN[cls]):
                stack.append((read, value | (1 << size), size + gap))
    windows = set()
    for phase in ((0,) if first else phases):
        for u in words:
            y, j = 0, 0
            for i in range(length):
                if (phase + i) % 2 == 0:
                    y |= 1 << i
                else:
                    y |= (1 - ((u >> j) & 1)) << i
                    j += 1
            windows.add(y)
    return windows


def brute_longest(cls: str, k: int, first: bool = False, rmax: int = 200) -> int:
    """L_k (with `first`, L0_k) by brute force: the largest r such that some window of the class of length k - 1 + r
    has col_k white at its first r times, with col_k computed by the recursion on the whole window."""
    r = 0
    while r < rmax:
        length = k + r  # a run of r + 1 from time 0 reads y on [0, k + r)
        low = (1 << (r + 1)) - 1
        found = False
        for y in class_windows(cls, length, first):
            before, col = 0, y
            for _ in range(k - 1):
                before, col = col, (col >> 1) ^ (col | before)
            if col & low == 0:
                found = True
                break
        if not found:
            return r
        r += 1
    return rmax


def parity_laws(cls: str, kmax: int) -> list[tuple[int, int | None, int | None]]:
    """For k = 1 .. kmax, (k, the value of col_k at every even time, the value at every odd time), each None when the
    columns of the class take both values there. col_k(a) reads y on [a, a + k), so this is a check over the windows of
    length k that start at an even and at an odd time."""
    laws = []
    for k in tqdm(range(1, kmax + 1), desc="parity laws", file=sys.stderr, leave=False):
        values: list[int | None] = []
        for phase in (0, 1):
            seen = set()
            for y in class_windows(cls, k, False, (phase,)):
                before, col = 0, y
                for _ in range(k - 1):
                    before, col = col, (col >> 1) ^ (col | before)
                seen.add(col & 1)
            values.append(seen.pop() if len(seen) == 1 else None)
        laws.append((k, values[0], values[1]))
    return laws


def fit(rows: tuple[Row, ...], kmin: int = FIT_FROM, windows: bool = False) -> tuple[float, float]:
    """The least-squares line L = slope k + intercept through the depths k >= kmin, or with `windows` the line
    log2(windows) = slope k + intercept."""
    ks = np.array([row.k for row in rows if row.k >= kmin], dtype=float)  # (m,)
    values = [np.log2(row.windows) if windows else row.longest for row in rows if row.k >= kmin]
    ls = np.array(values, dtype=float)  # (m,)
    slope, intercept = np.polyfit(ks, ls, 1)
    return float(slope), float(intercept)


def window_summary(rows: tuple[Row, ...]) -> str:
    """The growth of the windows of length k - 1 and the slope of L_k that a fair coin predicts from it (a heuristic):
    with about 2^(h k) windows and each forced value accepted with probability 1/2, the longest run r has
    2^(h (k + r) - r) near 1, so r is near h k / (1 - h)."""
    if rows[-1].k < FIT_FROM + 10:
        return f"windows: too few depths beyond {FIT_FROM} for a fit"
    h, intercept = fit(rows, windows=True)
    return (f"windows of length k - 1: least squares over k >= {FIT_FROM}: log2 = {h:.4f} k + {intercept:.2f}; "
            f"the coin's slope of L_k, h / (1 - h) with h = {h:.4f}: {h / (1 - h):.3f}")


def summary(rows: tuple[Row, ...], name: str, cap: int) -> str:
    """The largest value, the least-squares slope and the least intercepts of the lines of slope 1/10, 3/20 and 1/4
    above the values."""
    if any(row.longest >= cap for row in rows):
        reached = [row.k for row in rows if row.longest >= cap]
        return f"{name}: the run reaches the cap {cap} at k = {reached}"
    top = max(rows, key=lambda row: row.longest)
    text = f"{name}: largest {top.longest} at k = {top.k}"
    if rows[-1].k >= FIT_FROM + 10:
        slope, intercept = fit(rows)
        text += f"; least squares over k >= {FIT_FROM}: {slope:.3f} k + {intercept:.2f}"
    for num, den in ((1, 10), (3, 20), (1, 4)):
        beta = max(row.longest - num * row.k / den for row in rows)
        text += f"; at most {'' if num == 1 else num}k/{den} + {beta:.2f}"
    return text


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", choices=["table", "check", "parity"])
    parser.add_argument("--cls", choices=CLASSES, default="gap", help="the class of columns")
    parser.add_argument("--kmax", type=int, default=60, help="the deepest column, at most 255")
    parser.add_argument("--cap", type=int, default=CAP, help="the longest run followed")
    args = parser.parse_args()

    if args.mode == "table":
        every = longest_runs(args.cls, args.kmax, False, args.cap, progress=True)
        start = longest_runs(args.cls, args.kmax, True, args.cap, progress=True)
        print(" k  windows  L_k  attaining  first window (phase: y)  L0_k")
        for row, row0 in zip(every, start, strict=True):
            print(f"{row.k:3d} {row.windows:11d} {row.longest:6d} {row.attaining:6d}  {row.phase}: {row.window}  "
                  f"{row0.longest}")
        print(summary(every, "L_k", args.cap))
        print(summary(start, "L0_k", args.cap))
        print(window_summary(every))
        same = [row.k for row, row0 in zip(every, start, strict=True) if row.longest == row0.longest]
        gap = max(row.longest - row0.longest for row, row0 in zip(every, start, strict=True))
        print(f"L0_k = L_k at {len(same)} of {len(every)} depths, and L_k - L0_k is at most {gap}")
    elif args.mode == "parity":
        assert args.cls != "binary", "the windows are listed for block classes only"
        laws = [(k, even, odd) for k, even, odd in parity_laws(args.cls, args.kmax) if (even, odd) != (None, None)]
        print(f"{args.cls}: the columns k <= {args.kmax} constant at the even or the odd times from 2 s1 on: "
              + "; ".join(f"col_{k}" + (f" = {even} at the even times" if even is not None else "")
                          + (f" = {odd} at the odd times" if odd is not None else "") for k, even, odd in laws))
    else:
        assert args.cls != "binary", "the brute force lists block classes only"
        every = longest_runs(args.cls, args.kmax, False, args.cap, progress=True)
        start = longest_runs(args.cls, args.kmax, True, args.cap, progress=True)
        bad = 0
        for row, row0 in tqdm(list(zip(every, start, strict=True)), desc="brute force", file=sys.stderr):
            bad += brute_longest(args.cls, row.k) != row.longest
            bad += brute_longest(args.cls, row.k, first=True) != row0.longest
        print(f"{args.cls}: the search and the brute force agree on L_k and L0_k for k = 2 .. {args.kmax} "
              f"with {bad} mismatches")


if __name__ == "__main__":
    main()
