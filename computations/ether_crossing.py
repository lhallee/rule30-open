"""Fronts through the aligned (6, 0) ether beside 0001: how soon a disturbance on the right can reach column 1 through
a layer of ether, with a free column and in real finite halves, quoted by negative-results/columns/ether-crossing.md.

A right half driven by 0001 (column 0 black exactly at phase 3, the phase t mod 4) carries the kit's ether with
alignment (6, 0) when column p reads the kit's ether column 6 + p at every phase; columns 1, 2 and 3 then read
B1 = 0011, B2 = 0110 and B3 = 1101 at phases 0 to 3. Once column 1 shows a block 0011 it stays in the skeleton
([SkeletonLock](../Rule30Open/Columns/SkeletonLock.md)): it reads 0 b 1 1 on every block, with one free bit b. A defect
is b = 1, column 1 black at phase 1, which the ether never shows. The C program `ether_crossing.c` does the work.

1. **Crossing times** (`crossing`): the window of columns 1 .. W starts as the ether at a phase, column W + 1 is free at
   every step, and column 1 is kept in the skeleton language (white at phase 0, black at phases 2 and 3). A
   breadth-first search over (window, phase) finds the least number of steps to a defect. For W >= 7, every right half
   driven by 0001 whose columns 1 .. W read the ether at a time t0 of that phase shows a block 0011 in column 1 before
   column W + 1 can reach it, so it stays in the skeleton, plays this game, and has no defect before t0 plus that
   number. With `real`, column W + 1 also keeps the one condition the rule puts on it alone: when it is black at t, at
   t + 1 it is the complement of column W at t.
2. **The witness** (`witness`, `left_edges`, `front_period`): one fastest play of the search, the left edge L(t) of
   its difference from the ether (the least column where its window differs from the ether), and the times t at
   which L(t + 44) = L(t) - 7.
3. **Real halves** (`real_halves`): the ether on columns 1 .. D at time 0 (phase 0), random cells on columns
   D + 1 .. D + K, white beyond, each run until its first defect or a step limit. Returned: how many have a defect,
   the least, mean and largest first-defect times, the least column that the difference from the ether reaches in the
   others, and the left edges of the halves whose first defect comes at a chosen time.
4. **Real fronts** (`fronts`): the real halves whose first defect comes exactly at the crossing time of width D,
   against the witness of width D: the times at which their left edges agree.

    python -m computations.ether_crossing depths --widths 3-26     # crossing times from the four phases: under 1 s
    python -m computations.ether_crossing crossing --widths 3-45   # from phase 0, free and real: 35 s, 0.6 GB
    python -m computations.ether_crossing crossing --widths 46-52 --free-only   # 3 min, 4.5 GB
    python -m computations.ether_crossing front --width 31         # the witness at width 31 and its period: under 1 s
    python -m computations.ether_crossing front --width 52         # the witness at width 52: about 1 min, 4.5 GB
    python -m computations.ether_crossing real                     # seven samples of real halves: 8 to 20 s
    python -m computations.ether_crossing fronts --depth 31 --samples 100000 --seed 31   # 7 to 15 s

The times are on four cores shared with other jobs, and they grow with the load.
"""

from __future__ import annotations

import argparse
import subprocess
import sys

from dataclasses import dataclass
from functools import cache
from pathlib import Path

from tqdm.auto import tqdm


ETHER = ("0011", "0110", "1101", "0101", "0011", "0001", "0001")  # the kit's ether columns, phases 0 .. 3
REAL_SAMPLES = (  # (D, K, halves, step limit, seed): the samples of `real`
    (10, 30, 2000, 600, 1), (17, 30, 2000, 800, 2), (24, 30, 2000, 1000, 3),
    (31, 40, 20000, 448, 31), (38, 40, 20000, 504, 38), (45, 40, 20000, 560, 45), (52, 40, 20000, 616, 52))


def ether(column: int, phase: int) -> int:
    """Cell `phase` (mod 4) of the kit's ether column `column` (mod 7)."""
    return int(ETHER[column % 7][phase % 4])


def ether_window(width: int, phase: int) -> int:
    """Columns 1 .. `width` of the (6, 0) ether at `phase`, column p at bit p - 1."""
    return sum(ether(6 + p, phase) << (p - 1) for p in range(1, width + 1))


def left_edge(difference: int) -> int | None:
    """The least column p >= 1 at which `difference` (column p at bit p - 1) is 1, None when it is 0."""
    return (difference & -difference).bit_length() if difference else None


@cache
def _binary() -> Path:
    """computations/ether_crossing.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("ether_crossing", ("-O2", "-w"))


def _lines(*arguments: object) -> list[list[str]]:
    """The output of the C program, split into fields."""
    command = [str(_binary()), *map(str, arguments)]
    out = subprocess.run(command, check=True, capture_output=True, text=True).stdout
    return [line.split() for line in out.splitlines()]


@dataclass(frozen=True)
class Crossing:
    """The least number of steps from the ether on columns 1 .. `width` to a defect, with a free column W + 1."""

    width: int
    phase: int  # the phase of the start
    real: bool  # whether the free column keeps the rule's condition on it
    steps: int | None  # None when no defect is reachable
    visited: int  # the states found before the search stopped


def crossing(width: int, phase: int = 0, real: bool = False) -> Crossing:
    """The crossing time of `width` cells of ether from `phase`."""
    assert 2 <= width <= 58
    (fields,) = _lines("bfs", width, phase, int(real))
    steps = int(fields[1])
    return Crossing(width, phase, real, steps if steps >= 0 else None, int(fields[2]))


@dataclass(frozen=True)
class Witness:
    """A fastest play from the ether on columns 1 .. `width` at phase `phase` to a defect."""

    width: int
    phase: int
    windows: list[int]  # times 0 .. steps, column p at bit p - 1
    inputs: list[int]  # times 0 .. steps - 1: the free cell, column W + 1, on the step from t to t + 1

    @property
    def steps(self) -> int:
        return len(self.windows) - 1


def witness(width: int, phase: int = 0) -> Witness | None:
    """The play the breadth-first search finds first, None when no defect is reachable."""
    lines = _lines("path", width, phase)
    if int(lines[0][1]) < 0:
        return None
    rows = [f for f in lines[1:] if f[0] == "R"]
    return Witness(width, phase, [int(f[3]) for f in rows], [int(f[4]) for f in rows[1:]])


def left_edges(found: Witness) -> list[int | None]:
    """The left edge L(t) of the witness's difference from the ether at each time, None where the window is the
    ether."""
    return [left_edge(w ^ ether_window(found.width, found.phase + t)) for t, w in enumerate(found.windows)]


def front_period(edges: list[int | None], period: int = 44, shift: int = 7) -> list[int]:
    """The times t at which L(t + period) = L(t) - shift, both defined."""
    return [t for t in range(len(edges) - period)
            if edges[t] is not None and edges[t + period] is not None and edges[t + period] == edges[t] - shift]


@dataclass(frozen=True)
class RealHalves:
    """Real finite halves: the ether on columns 1 .. `depth` at time 0, random cells on the next `extra` columns."""

    depth: int
    extra: int
    samples: int
    limit: int  # the steps run without a defect before a half counts as parked
    seed: int
    crossed: int  # the halves with a defect
    first: tuple[int, float, int] | None  # the least, mean and largest first-defect times
    parked: dict[int, int]  # the least column reached by the difference from the ether: the halves without a defect
    fronts: list[list[int]]  # L(0) .. L(target) of each half whose first defect comes at `target`


def real_halves(depth: int, extra: int, samples: int, limit: int, seed: int, target: int = -1) -> RealHalves:
    """Run `samples` real halves, with the C program's xorshift generator seeded by `seed`."""
    crossed, first, parked, fronts = 0, None, {}, []
    for fields in _lines("real", depth, extra, samples, limit, seed, target):
        if fields[0] == "H":
            crossed = int(fields[1])
            first = (int(fields[2]), float(fields[3]), int(fields[4])) if crossed else None
        elif fields[0] == "M":
            parked[int(fields[1])] = int(fields[2])
        else:
            fronts.append([int(x) for x in fields[1:]])
    return RealHalves(depth, extra, samples, limit, seed, crossed, first, parked, fronts)


def agreement(edges: list[int], reference: list[int | None]) -> tuple[int, int, int]:
    """For a real front and the witness's: the times at which the witness's edge is defined, those at which the two
    agree, and the length of the final run of agreement."""
    defined = [t for t, e in enumerate(reference) if e is not None]
    equal = [t for t in defined if edges[t] == reference[t]]
    run = 0
    for t in range(len(reference) - 1, -1, -1):
        if reference[t] is None or edges[t] != reference[t]:
            break
        run += 1
    return len(defined), len(equal), run


# ---- commands ----

def parse_widths(text: str) -> list[int]:
    """'3-26' or '10,17,24' to a list of widths."""
    if "-" in text:
        lo, hi = text.split("-")
        return list(range(int(lo), int(hi) + 1))
    return [int(x) for x in text.split(",")]


def run_depths(widths: list[int]) -> None:
    """The crossing times from each phase, free column, and whether the real condition changes them."""
    print("W: crossing time from phases 0, 1, 2, 3 (the same with the real condition unless marked)")
    for width in tqdm(widths, desc="widths", file=sys.stderr):
        free = [crossing(width, phase).steps for phase in range(4)]
        real = [crossing(width, phase, real=True).steps for phase in range(4)]
        marks = ["" if f == r else f" (real {r})" for f, r in zip(free, real)]
        print(f"{width}: " + ", ".join(f"{f}{m}" for f, m in zip(free, marks)))


def run_crossing(widths: list[int], free_only: bool) -> None:
    """The crossing times from phase 0, with the states visited."""
    for width in tqdm(widths, desc="widths", file=sys.stderr):
        for real in (False,) if free_only else (False, True):
            found = crossing(width, 0, real)
            print(f"W {width}{' real' if real else ''}: {found.steps} steps, {found.visited:,} states visited")


def run_front(width: int) -> None:
    """The witness at `width` from phase 0: its left edge every 4 steps and the times of period 44 and shift 7."""
    found = witness(width)
    assert found is not None
    edges = left_edges(found)
    print(f"witness of width {width}: a defect at step {found.steps}")
    print("L(t) at t = 0, 4, 8, ...:", [edges[t] for t in range(0, len(edges), 4)])
    good = front_period(edges)
    runs: list[list[int]] = []
    for t in good:
        if runs and runs[-1][1] == t - 1:
            runs[-1][1] = t
        else:
            runs.append([t, t])
    if not runs:
        print("L(t + 44) = L(t) - 7 at no time t")
        return
    print(f"L(t + 44) = L(t) - 7 at {len(good)} times t: at every t in "
          + ", ".join(f"{a} .. {b}" for a, b in runs) + ", so the edge repeats with period 44 and shift 7 on times "
          + ", ".join(f"{a} .. {b + 44}" for a, b in runs))


def run_real() -> None:
    """The seven samples of real halves."""
    for depth, extra, samples, limit, seed in tqdm(REAL_SAMPLES, desc="samples", file=sys.stderr):
        found = real_halves(depth, extra, samples, limit, seed)
        least, mean, most = found.first if found.first else (None, None, None)
        print(f"D {depth}, K {extra}, {samples} halves, {limit} steps, seed {seed}: {found.crossed} with a defect"
              + (f", first at least {least}, mean {mean:.1f}, largest {most}" if found.first else "")
              + "; the others reach at least column: "
              + ", ".join(f"{c} ({n})" for c, n in sorted(found.parked.items())))


def run_fronts(depth: int, extra: int, samples: int, seed: int) -> None:
    """The real halves whose first defect comes at the crossing time of `depth`, against the witness."""
    found = witness(depth)
    assert found is not None
    reference = left_edges(found)
    halves = real_halves(depth, extra, samples, 8 * depth + 200, seed, found.steps)
    defined = [t for t, e in enumerate(reference) if e is not None]
    print(f"D {depth}: crossing time {found.steps}; {halves.crossed} of {samples} halves have a defect, "
          f"{len(halves.fronts)} first at step {found.steps}")
    if defined:
        print(f"the witness's left edge is defined at {len(defined)} times, the first {defined[0]} and the last "
              f"{defined[-1]}")
    for edges in halves.fronts:
        defined, equal, run = agreement(edges, reference)
        print(f"  left edge equal to the witness's at {equal} of the {defined} times where the witness's is defined, "
              f"the last {run} steps without exception")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    one = sub.add_parser("depths")
    one.add_argument("--widths", default="3-26")
    two = sub.add_parser("crossing")
    two.add_argument("--widths", default="3-45")
    two.add_argument("--free-only", action="store_true")
    three = sub.add_parser("front")
    three.add_argument("--width", type=int, default=31)
    sub.add_parser("real")
    five = sub.add_parser("fronts")
    five.add_argument("--depth", type=int, default=31)
    five.add_argument("--extra", type=int, default=40)
    five.add_argument("--samples", type=int, default=100000)
    five.add_argument("--seed", type=int, default=31)
    args = parser.parse_args()
    if args.command == "depths":
        run_depths(parse_widths(args.widths))
    elif args.command == "crossing":
        run_crossing(parse_widths(args.widths), args.free_only)
    elif args.command == "front":
        run_front(args.width)
    elif args.command == "real":
        run_real()
    else:
        run_fronts(args.depth, args.extra, args.samples, args.seed)


if __name__ == "__main__":
    main()
