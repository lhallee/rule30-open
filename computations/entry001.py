"""Entry of right halves driven by 001 into the four traps for 001 of `Rule30Open.Columns.Traps001`: the census of every
right half of up to N cells, the truncations of the traps' states, which hold the slowest halves found, and a fair coin
beyond the window. The census is quoted in findings/columns/t001-census.md, the rest in
findings/columns/slow-halves-001.md.

A right half is the cells 1, 2, ... beside the center, bit i of a number being cell i + 1; driven by 001 from phase
ph, the center at step t is black exactly when (t + ph) % 3 == 2. A half is in a trap at step t when its first K cells
are the window of a state whose label is congruent to t + ph modulo 3, and it enters the first trap it is in; the
traps are closed and pairwise apart, so it stays in that one and never enters another. `computations/entry001.c` steps
whole rows, 64 cells to a word, and looks every row up in one hash table of the states of all four traps.

- `census`: every half of at most N cells from each phase. One step of a half of at most N - 1 cells from one phase
  is a half of at most N cells from the next, and the step is one-to-one on finite halves, so each half is, for some k,
  the row after k steps of exactly one start, a half that is no such step, and enters k steps before that start does,
  or at step 0. Only the 3 * 2^(N-1) starts are run (`census_records`), and `expand` gives every half its entry step.
  `check_census` steps the latest halves and a random sample directly, each from its own row, one row at a time with
  Python integers (`direct_entry`). `latest_halves` lists every half that enters at the latest step of its phase, and
  `next_row` is one step of a half. `hazard` is the rate of entry per step over stretches of steps, and
  `entry_counts` gives the number of halves that enter at each step of a range.
- `truncations`: each state of `trap001fifteen`, `trap001b` and `trap001c`, cut to its first k cells and white beyond,
  k = 0 .. K, driven from the phase of its label, each such half once. `run_halves` runs a list of halves, and
  `slowest` picks those with the fewest cells among the ones in no trap.
- `coin_runs`: a half run by the rule to a step, after which cells 1 .. 320 follow the rule and cell 321 is a fair coin
  flipped at every step: a heuristic for when a locked half would enter a trap. `slow_coin` runs it from each of a list
  of halves, and `at_most` is the chance that at most k of them enter, each at the share of its runs that do.
- `narrow_share`: `n111` of `Rule30Open.Columns.NarrowTrap001` (`narrow_traps.n111`) as a graph, its strongly connected
  components and, with a fair coin in cell 112, the share of the time its windows spend on those of `trap001b` cut to
  111 cells. `four_traps(narrow=True)` puts `n111` in place of `trap001b`.

    python -m computations.entry001 --census 10 --steps 400000   # every half of <= 10 cells, a few seconds
    python -m computations.entry001 --census 20 --steps 2000000 --threads 2 --save census20.txt
        # about 80 min of processor time, estimated; see the entry
    python -m computations.entry001 --census 20 --records census20.txt --check 1000   # from the saved starts, 2.5 min
    python -m computations.entry001 --truncations --steps 400000 --threads 2 --save trunc.txt   # about 30 minutes
    python -m computations.entry001 --slow trunc.txt --steps 3000000 --threads 2   # 22 halves, about 10 minutes
    python -m computations.entry001 --narrow trunc.txt --steps 700000 --threads 2   # against n111, 1.5 minutes
    python -m computations.entry001 --slow-coin trunc.txt --runs 40 --within 2600000 --threads 2   # about 8 minutes
    python -m computations.entry001 --coin trap001b 590 88 --runs 100 --steps 100000000 --seed 1   # 2.5 to 5 minutes
    python -m computations.entry001 --structure   # n111 as a graph, 1 s

Times are for 2 threads (`--threads`, the default) on a machine of 4 cores shared with other work.
"""

from __future__ import annotations

import argparse
import functools
import itertools
import subprocess
import sys
import time

from pathlib import Path
from typing import TypedDict

import numpy as np
from scipy.sparse import csr_matrix, identity
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import spsolve
from tqdm.auto import tqdm

from computations.lock_chain import TrapTables, traps001_tables
from computations.period_three import constant_rate


TRAPS = ("t001W", "trap001fifteen", "trap001b", "trap001c")  # the traps of Traps001, by index in the C program
SOURCES = ("trap001fifteen", "trap001b", "trap001c")  # the traps whose states are truncated
BOUNDS = (1300, 10000, 50000, 100000)  # the steps of the census table
HAZARD_EDGES = (1300, 2000, 3000, 4000, 6000, 8000, 10000, 12000, 16000, 25000, 50000, 75000, 100000, 125000,
                150000, 175000, 200000)  # the stretches of `hazard`
POOLED_EDGES = (4000, 100000, 175000)  # the two longer stretches over which `hazard` is also printed
READINGS = (2000, 6553)  # readings of cell 1 at the white steps; dcondrey/rule30's RESULTS.md fits its rate over them
GROUP_STEPS = (1255, 1273)  # phase 0 entry steps printed with their numbers of halves; the white half enters at 1,270
COIN_WIDTH = 320  # cells 1 .. 320 follow the rule in `coin_runs`, and cell 321 is the coin


class PhaseSummary(TypedDict):
    """The census from one phase (`summary`): halves, entered by trap index, entered by each step of BOUNDS, median,
    mean and latest entry step, the least half with the latest, `constant_rate`'s ratio and fraction out at step
    100,000, and the fraction out there."""

    phase: int
    halves: int
    entered: list[int]
    by: list[int]
    median: float
    mean: float
    latest: int
    slowest: int
    ratio: float
    fitted: float
    observed: float


class Truncation(TypedDict):
    """A state of a trap cut to its first `cells` cells, white beyond: its phase, the half, the trap, the state's index
    in the trap's tables and the cells kept."""

    phase: int
    half: int
    trap: str
    state: int
    cells: int


@functools.cache
def _binary() -> Path:
    """computations/entry001.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("entry001", ("-O3", "-march=native", "-fopenmp", "-w"))


def four_traps(narrow: bool = False) -> list[tuple[str, TrapTables]]:
    """The four traps for 001 of Traps001 in the order of TRAPS; with `narrow`, `n111` in place of `trap001b`."""
    traps = dict(traps001_tables())
    out = [(name, traps[name]) for name in TRAPS]
    if narrow:
        from computations.narrow_traps import n111
        out[2] = ("n111", n111())
    return out


def trap_input(traps: list[tuple[str, TrapTables]]) -> str:
    """The traps as the C program reads them: their number, then for each the window width and the number of states,
    and each state's label and window in hex (bit i is cell i + 1)."""
    lines = [str(len(traps))]
    for name, t in traps:
        assert t["word"] == "001", name
        lines.append(f"{t['cells']} {len(t['states'])}")
        lines += [f"{label} {window:x}" for label, window in t["states"]]
    return "\n".join(lines) + "\n"


def _run(args: list[str], text: str, total: int, desc: str, progress: bool) -> list[list[int]]:
    """Run the C program with `args` and `text` on stdin; the fields of its output lines, the progress lines ("P") left
    out, with a progress bar of `total` lines or progress counts."""
    command = [str(_binary()), *args]
    proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    assert proc.stdin is not None and proc.stdout is not None
    proc.stdin.write(text)
    proc.stdin.close()
    out: list[list[int]] = []
    with tqdm(total=total, desc=desc, file=sys.stderr, disable=not progress, leave=False) as bar:
        for line in proc.stdout:
            kind, *fields = line.split()
            if kind == "P":
                bar.update(int(fields[0]) - bar.n)
            elif kind == "E":
                raise ValueError(f"the half is in trap {fields[1]} at step {fields[0]}, before the coin starts")
            else:
                out.append([int(f) for f in fields])
                if kind != "C":
                    bar.update(1)
    if proc.wait() != 0:
        raise subprocess.CalledProcessError(proc.returncode, command)
    return out


def census_records(cells: int, steps: int, threads: int = 2, lo: int = 0, hi: int = -1,
                   traps: list[tuple[str, TrapTables]] | None = None, progress: bool = False) -> np.ndarray:
    """The starts of the census of halves of at most `cells` cells, those with index in [lo, hi) in the order of
    (phase, half), each run to step `steps`: rows (phase, half, entry step, trap index), entry and trap -1 for a half in
    no trap by then."""
    text = trap_input(traps or four_traps())
    count = (3 << (cells - 1)) if hi < 0 else hi - lo
    rows = _run(["census", str(cells), str(steps), str(lo), str(hi), str(threads)], text, count,
                f"starts of {cells} cells", progress)
    return np.array(rows, dtype=np.int64).reshape(-1, 4)  # (m, 4)


def expand(cells: int, records: np.ndarray, steps: int | None = None) -> tuple[np.ndarray, np.ndarray]:
    """Every half of at most `cells` cells from its start: the entry step and trap index of half R from phase ph at
    [ph, R], -1 for none, and -2 for a half that is no row of a start of `records`. With `steps`, an entry after `steps`
    is -1; the starts must then have been run `cells` + 2 steps further, the most steps from a start to a half."""
    # records: (m, 4), phase, half, entry, trap
    size = 1 << cells
    entry = np.full((3, size), -2, dtype=np.int64)  # (3, 2^cells)
    trap = np.full((3, size), -2, dtype=np.int64)  # (3, 2^cells)
    ph, half, first, which = (records[:, j].copy() for j in range(4))  # (m,) each
    for k in range(cells + 3):  # a start has at most cells + 3 rows in the census, the white half from phase 0
        on = half < size  # (m,)
        e = np.where(first[on] >= 0, np.maximum(first[on] - k, 0), -1)  # (o,)
        w = which[on]  # (o,)
        if steps is not None:
            late = e > steps  # (o,)
            e, w = np.where(late, -1, e), np.where(late, -1, w)
        entry[ph[on], half[on]] = e
        trap[ph[on], half[on]] = w
        center = (ph == 2).astype(np.int64)  # (m,)
        half = np.where(on, ((half << 1) | center) ^ (half | (half >> 1)), size)  # (m,), the next row of each start
        ph = (ph + 1) % 3
    return entry, trap  # (3, 2^cells), (3, 2^cells)


def census(cells: int, steps: int, threads: int = 2,
           progress: bool = False) -> tuple[np.ndarray, np.ndarray]:
    """The entry step and trap index of every half of at most `cells` cells from each phase, within `steps` steps, -1
    for none (`census_records` and `expand`)."""
    return expand(cells, census_records(cells, steps + cells + 2, threads, progress=progress), steps)


def read_records(paths: list[str]) -> np.ndarray:
    """Records of starts saved as lines "phase half entry trap", from several files."""
    rows = [np.loadtxt(path, dtype=np.int64, ndmin=2) for path in paths]
    return np.concatenate(rows).reshape(-1, 4)  # (m, 4)


def summary(entry: np.ndarray, trap: np.ndarray) -> list[PhaseSummary]:
    """The census by phase (PhaseSummary), as the table of findings/columns/t001-census.md reads it."""
    # entry, trap: (3, n)
    out: list[PhaseSummary] = []
    for ph in range(3):
        e = entry[ph]  # (n,)
        done = e[e >= 0]  # (d,)
        ratio, fitted = constant_rate(done) if len(done) == len(e) else (float("nan"), float("nan"))
        out.append({"phase": ph, "halves": len(e), "entered": [int((trap[ph] == k).sum()) for k in range(4)],
                    "by": [int((done <= b).sum()) for b in BOUNDS], "median": float(np.median(done)),
                    "mean": float(done.mean()), "latest": int(done.max()), "slowest": int(np.argmax(e)),
                    "ratio": ratio, "fitted": fitted, "observed": float((e > 100000).mean())})
    return out


def hazard(entry: np.ndarray, edges: tuple[int, ...] = HAZARD_EDGES) -> list[tuple[int, int, float, int]]:
    """The rate of entry over each stretch [a, b) between consecutive `edges`, all phases together: the chance per step
    that, held constant, takes the share of the halves still out at step a to the share still out at step b,
    -ln(S(b) / S(a)) / (b - a), as (a, b, rate, halves still out at b). An exponential law of entry has one rate. The
    rate is nan for a stretch with no half still out at its end."""
    # entry: (3, n) or any shape, every half entered
    out = []
    for a, b in itertools.pairwise(edges):
        before, after = int((entry > a).sum()), int((entry > b).sum())
        out.append((a, b, float(np.log(before / after) / (b - a)) if after else float("nan"), after))
    return out


def reading_step(n: int) -> int:
    """The step of reading n of cell 1 at the white steps of 001 from phase 0, two readings in each period of 3 steps,
    at the steps 3k and 3k + 1, counted from reading 0 at step 0."""
    return 3 * (n // 2) + n % 2


def entry_counts(entry: np.ndarray, phase: int, lo: int, hi: int) -> list[tuple[int, int]]:
    """The entry steps from `lo` to `hi` of the halves from `phase`, each with its number of halves."""
    # entry: (3, n)
    row = entry[phase]
    steps, counts = np.unique(row[(row >= lo) & (row <= hi)], return_counts=True)
    return list(zip(steps.tolist(), counts.tolist(), strict=True))


def latest_halves(entry: np.ndarray) -> list[tuple[int, list[int]]]:
    """For each phase, the latest entry step and every half that enters at that step, least first."""
    # entry: (3, n)
    return [(int(entry[ph].max()), np.flatnonzero(entry[ph] == entry[ph].max()).tolist()) for ph in range(3)]


def next_row(phase: int, half: int) -> int:
    """The row after one step of a half driven by 001 from `phase`: a half from the next phase."""
    return ((half << 1) | int(phase == 2)) ^ (half | (half >> 1))


def bits(half: int, cells: int) -> str:
    """Cells 1 .. `cells` of a half as 0 and 1, cell 1 first."""
    return "".join(str((half >> i) & 1) for i in range(cells))


def truncations(sources: tuple[str, ...] = SOURCES) -> list[Truncation]:
    """Each state of the traps named in `sources` cut to its first k cells, k = 0 .. K, white beyond, driven from the
    phase of its label: each pair of a phase and a half once, at its first place in the order of the traps, their
    states and k."""
    tables = dict(traps001_tables())
    seen: set[tuple[int, int]] = set()
    out: list[Truncation] = []
    for name in sources:
        t = tables[name]
        for s, (label, window) in enumerate(t["states"]):
            for k in range(t["cells"] + 1):
                key = (label % 3, window & ((1 << k) - 1))
                if key not in seen:
                    seen.add(key)
                    out.append({"phase": key[0], "half": key[1], "trap": name, "state": s, "cells": k})
    return out


def run_halves(halves: list[tuple[int, int]], steps: int, threads: int = 2,
               traps: list[tuple[str, TrapTables]] | None = None, progress: bool = False) -> np.ndarray:
    """For each pair (phase, half), the first step up to `steps` at which the half is in one of the traps (the four of
    Traps001 by default), and the trap's index; -1 and -1 if none."""
    text = trap_input(traps or four_traps()) + "".join(f"{ph} {half:x}\n" for ph, half in halves)
    rows = _run(["halves", str(steps), str(threads)], text, len(halves), f"{len(halves)} halves to {steps}", progress)
    out = np.full((len(halves), 2), -1, dtype=np.int64)  # (n, 2)
    for i, e, k in rows:
        out[i] = (e, k)
    return out  # (n, 2)


def direct_entry(phase: int, half: int, steps: int,
                 traps: list[tuple[str, TrapTables]] | None = None) -> tuple[int, int]:
    """`run_halves` for one half, done directly: the half stepped one row at a time with Python integers and looked up
    among the states of each trap (the four of Traps001 by default) at every step up to `steps`; the first step at
    which it is in one, and the trap's index, or -1 and -1."""
    sets = [((1 << t["cells"]) - 1, {(label % 3, window) for label, window in t["states"]})
            for _, t in traps or four_traps()]
    row = half
    for t in range(steps + 1):
        p = (t + phase) % 3
        for k, (mask, states) in enumerate(sets):
            if (p, row & mask) in states:
                return t, k
        row = ((row << 1) | int(p == 2)) ^ (row | (row >> 1))
    return -1, -1


def check_census(cells: int, entry: np.ndarray, trap: np.ndarray, count: int, seed: int = 1,
                 progress: bool = False) -> tuple[int, int]:
    """The census against `direct_entry`, which steps each half from its own row: the least half with the latest
    entry step of each phase and `count` halves drawn at random, each run to its entry step in `entry` (to step
    2,000,000 if it has none). The number of halves checked, and the number whose entry step or trap differs."""
    # entry, trap: (3, 2^cells)
    rng = np.random.default_rng(seed)
    picks = [(ph, int(np.argmax(entry[ph]))) for ph in range(3)]
    picks += list(zip(rng.integers(3, size=count).tolist(), rng.integers(1 << cells, size=count).tolist()))
    wrong = 0
    for ph, r in tqdm(picks, desc="halves stepped directly", disable=not progress, file=sys.stderr):
        want = (int(entry[ph, r]), int(trap[ph, r]))
        wrong += direct_entry(ph, r, want[0] if want[0] >= 0 else 2000000) != want
    return len(picks), wrong


def coin_runs(phase: int, half: int, start: int, runs: int, steps: int, seed: int = 1, threads: int = 2,
              width: int = COIN_WIDTH, traps: list[tuple[str, TrapTables]] | None = None,
              progress: bool = False) -> np.ndarray:
    """The coin heuristic: the half runs by the rule from `phase` to step `start`; from then on cells 1 .. `width`
    follow the rule and cell `width` + 1 is a fresh fair coin at every step. For each of `runs` runs (xorshift64 streams
    from `seed`), the first step at which cells 1 .. `width` are in one of the traps, counted from `start`, and the
    trap's index; -1 and -1 if none within `steps` steps."""
    text = trap_input(traps or four_traps()) + f"{half:x}\n"
    rows = _run(["coin", str(phase), str(start), str(width), str(runs), str(steps), str(seed), str(threads)], text,
                runs, f"{runs} coin runs", progress)
    out = np.full((runs, 2), -1, dtype=np.int64)  # (runs, 2)
    for r, e, k in rows:
        out[r] = (e, k)
    return out  # (runs, 2)


def slow_coin(halves: list[tuple[int, int]], start: int, runs: int, steps: int, seed: int = 1, threads: int = 2,
              width: int = COIN_WIDTH, traps: list[tuple[str, TrapTables]] | None = None,
              progress: bool = False) -> np.ndarray:
    """`coin_runs` from each pair (phase, half) of `halves`: `runs` runs from step `start`, each for at most `steps`
    steps, with the streams of the j-th half from seed + j. The entry step after `start` and the trap's index of run r
    of half j at [j, r], -1 and -1 if none."""
    out = np.full((len(halves), runs, 2), -1, dtype=np.int64)  # (h, runs, 2)
    for j, (phase, half) in enumerate(tqdm(halves, desc="halves", file=sys.stderr, disable=not progress)):
        out[j] = coin_runs(phase, half, start, runs, steps, seed + j, threads, width, traps)
    return out  # (h, runs, 2)


def at_most(chances: np.ndarray) -> np.ndarray:
    """For independent events with the given chances, the chance that at most k of them happen, for each k from 0 to
    their number (the Poisson binomial law, summed)."""
    # chances: (h,)
    law = np.zeros(len(chances) + 1)  # (h + 1,), the chance that exactly k happen
    law[0] = 1.0
    for p in chances.tolist():
        law[1:] = law[1:] * (1 - p) + law[:-1] * p
        law[0] *= 1 - p
    return np.cumsum(law)  # (h + 1,)


def narrow_walk() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """`n111` with a fair coin in cell 112: each state's moves under cell 112 white and black, whether its window is a
    state of `trap001b` cut to 111 cells at a label of the same phase, and the stationary law of the walk that takes
    each move with chance 1/2, the solution of law = law * walk with sum 1 (unique when the graph of the moves is one
    strongly connected component)."""
    from computations.narrow_traps import n111
    t, b = n111(), dict(traps001_tables())["trap001b"]
    n, mask = len(t["states"]), (1 << t["cells"]) - 1
    succ = np.array(t["successors"], dtype=np.int64).reshape(n, 2)  # (n, 2)
    cut = {(label % 3, window & mask) for label, window in b["states"]}
    on = np.array([(label % 3, window) in cut for label, window in t["states"]])  # (n,)
    walk = csr_matrix((np.full(2 * n, 0.5), (np.repeat(np.arange(n), 2), succ.ravel())), shape=(n, n))  # (n, n)
    system = (identity(n, format="csc") - walk.T.tocsc()).tolil()
    system[0, :] = np.ones(n)  # the law sums to 1, in place of one of the dependent equations
    rhs = np.zeros(n)  # (n,)
    rhs[0] = 1.0
    return succ, on, spsolve(system.tocsc(), rhs)  # (n, 2), (n,), (n,)


def narrow_share() -> tuple[int, int, float]:
    """`n111` as a graph, an edge from each state to each of its moves: the number of strongly connected components,
    the number of states on `trap001b` cut to 111 cells, and the long-run share of the time on them with a fair coin
    in cell 112 (`narrow_walk`)."""
    succ, on, law = narrow_walk()
    n = len(succ)
    graph = csr_matrix((np.ones(2 * n), (np.repeat(np.arange(n), 2), succ.ravel())), shape=(n, n))
    components, _ = connected_components(graph, directed=True, connection="strong")
    return int(components), int(on.sum()), float(law[on].sum())


def save_truncations(path: str, found: list[Truncation], result: np.ndarray) -> None:
    """Write the truncations and their entries, one line "phase half trap state cells entry trap" each."""
    # result: (n, 2)
    with open(path, "w", encoding="utf-8") as f:
        for r, (e, k) in zip(found, result.tolist(), strict=True):
            f.write(f"{r['phase']} {r['half']:x} {r['trap']} {r['state']} {r['cells']} {e} {k}\n")


def load_truncations(path: str) -> tuple[list[Truncation], np.ndarray]:
    """The truncations and their entries as `save_truncations` writes them."""
    found: list[Truncation] = []
    result = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            ph, half, name, s, k, e, w = line.split()
            found.append({"phase": int(ph), "half": int(half, 16), "trap": name, "state": int(s), "cells": int(k)})
            result.append((int(e), int(w)))
    return found, np.array(result, dtype=np.int64).reshape(-1, 2)  # (n, 2)


def slowest(found: list[Truncation], result: np.ndarray, count: int = 10) -> list[int]:
    """The indices of the truncations with the fewest cells among those in no trap in `result`: for each of `trap001b`
    and `trap001c`, every one whose last black cell is at most that of the `count`-th fewest, in the order of last
    black cell and then of index. Ties at the `count`-th are all taken, so a trap may give more than `count`."""
    # result: (n, 2)
    out = []
    for name in ("trap001b", "trap001c"):
        left = sorted((found[i]["half"].bit_length(), i) for i, r in enumerate(found)
                      if r["trap"] == name and result[i, 1] < 0)
        bound = left[min(count, len(left)) - 1][0] if left else 0
        out += [i for cells, i in left if cells <= bound]
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--census", type=int, default=0, help="every half of at most this many cells")
    parser.add_argument("--records", nargs="*", default=[], help="with --census, read the saved records of starts")
    parser.add_argument("--check", type=int, default=0,
                        help="with --census, step the latest halves and this many random ones directly")
    parser.add_argument("--truncations", action="store_true", help="the truncations of the traps' states")
    parser.add_argument("--slow", default="", help="the halves of a saved truncation run in no trap with fewest cells")
    parser.add_argument("--slow-coin", default="", help="the coin beyond the window from each half of --slow")
    parser.add_argument("--narrow", default="", help="those of a saved truncation run in no trap, against n111")
    parser.add_argument("--coin", nargs=3, default=None, metavar=("TRAP", "STATE", "CELLS"),
                        help="the coin beyond the window, from the truncation of a state to CELLS cells")
    parser.add_argument("--structure", action="store_true", help="n111 as a graph, and the coin in cell 112")
    parser.add_argument("--steps", type=int, default=400000)
    parser.add_argument("--start", type=int, default=400000,
                        help="with --coin or --slow-coin, the step at which the coin starts")
    parser.add_argument("--runs", type=int, default=100, help="with --coin or --slow-coin, the number of runs")
    parser.add_argument("--within", type=int, default=2600000,
                        help="with --coin, count the runs that enter within this many steps of the start; with "
                             "--slow-coin, run each for this many steps")
    parser.add_argument("--seed", type=int, default=1, help="with --coin, --slow-coin or --check, the seed")
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--save", default="", help="write the records of the starts, or the truncations' entries")
    args = parser.parse_args()
    started = time.perf_counter()

    if args.census:
        n = args.census
        if args.records:
            records = read_records(args.records)
            entry, trap = expand(n, records)
        else:
            records = census_records(n, args.steps + n + 2, args.threads, progress=True)
            entry, trap = expand(n, records, args.steps)
            if args.save:
                np.savetxt(args.save, records, fmt="%d")
        assert (entry >= -1).all(), "some half is no row of a start of the records"
        for row in summary(entry, trap):
            print(f"phase {row['phase']}: {row['halves']:,} halves; entered " + ", ".join(
                f"{name} {count:,}" for name, count in zip(TRAPS, row["entered"], strict=True)) + "; by step " +
                ", ".join(f"{b:,}: {c:,}" for b, c in zip(BOUNDS, row["by"], strict=True)) +
                f"; median {row['median']:,.1f}".removesuffix(".0") +
                f", mean {row['mean']:,.0f}, latest {row['latest']:,}")
            print(f"  constant rate after step 1,260: mean excess / median excess {row['ratio']:.3f} (1 / ln 2 = "
                  f"1.443); out at step 100,000: {100 * row['fitted']:.2f}% fitted, {100 * row['observed']:.2f}% "
                  f"observed")
        latest = latest_halves(entry)
        print("halves that enter at the latest step of their phase, cell 1 first:")
        for ph, (last, halves) in enumerate(latest):
            print(f"  phase {ph}, step {last:,}: " + ", ".join(bits(h, n) for h in halves))
            for h in halves:
                if next_row(ph, h) in latest[(ph + 1) % 3][1]:
                    print(f"    one step of {bits(h, n)} is {bits(next_row(ph, h), n)}, from phase {(ph + 1) % 3}")
        if (entry >= 0).all():
            print("rate of entry per step, all phases:")
            for a, b, rate, left in hazard(entry):
                if left == 0:
                    print(f"  every half has entered by step {b:,}")
                    break
                print(f"  [{a:,}, {b:,}) {rate * 1e5:.2f}e-5 ({left:,} out at {b:,})")
            pooled = hazard(entry, POOLED_EDGES)
            print("  pooled: " + ", ".join(
                f"[{a:,}, {b:,}) " + (f"{rate * 1e5:.2f}e-5" if left else "none out at its end")
                for a, b, rate, left in pooled))
            a, b = reading_step(READINGS[0]), reading_step(READINGS[1])
            print(f"  [{a:,}, {b:,}), the steps of readings {READINGS[0]:,} to {READINGS[1]:,} of cell 1 at the white "
                  f"steps: {hazard(entry, (a, b))[0][2] * 1e5:.2f}e-5 for all halves" + (
                      f", {hazard(entry[:1, :1 << 16], (a, b))[0][2] * 1e5:.2f}e-5 for those of at most 16 cells "
                      f"from phase 0" if n >= 16 else ""))
        lo, hi = GROUP_STEPS
        print(f"entry steps from {lo:,} to {hi:,} of the halves from phase 0, with their numbers of halves: "
              + ", ".join(f"{s:,}: {c:,}" for s, c in entry_counts(entry, 0, lo, hi)))
        print(f"distinct entry steps: {len(np.unique(entry[entry >= 0])):,}")
        if args.check:
            checked, wrong = check_census(n, entry, trap, args.check, args.seed, progress=True)
            print(f"stepped directly: {checked:,} halves, the least that enters at the latest step of each phase and "
                  f"{args.check:,} at random (seed {args.seed}); entry step or trap different for {wrong}")
    elif args.truncations:
        found = truncations()
        result = run_halves([(r["phase"], r["half"]) for r in found], args.steps, args.threads, progress=True)
        if args.save:
            save_truncations(args.save, found, result)
        print(f"{len(found)} truncations, run to step {args.steps:,}; entered, by the trap truncated:")
        for name in SOURCES:
            mine = [i for i, r in enumerate(found) if r["trap"] == name]
            print(f"  {name}: {len(mine)}: " + ", ".join(
                f"{label} {sum(1 for i in mine if result[i, 1] == k)}" for k, label in enumerate(TRAPS))
                  + f", none {sum(1 for i in mine if result[i, 1] < 0)}")
        left = [i for i in range(len(found)) if result[i, 1] < 0]
        last = [found[i]["half"].bit_length() for i in left]
        print(f"in no trap: {len(left)}, last black cell {min(last)} to {max(last)}")
        away = sorted((found[i]["half"].bit_length(), i) for i in range(len(found)) if result[i, 1] > 0)
        print("fewest cells among those in a trap other than t001W: " + "; ".join(
            f"{found[i]['trap']} state {found[i]['state']} cut to {found[i]['cells']} cells, "
            f"phase {found[i]['phase']}, enters {TRAPS[result[i, 1]]} at step {result[i, 0]}" for _, i in away[:3]))
    elif args.slow:
        found, result = load_truncations(args.slow)
        picked = slowest(found, result)
        out = run_halves([(found[i]["phase"], found[i]["half"]) for i in picked], args.steps, args.threads,
                         progress=True)
        print(f"{len(picked)} halves in no trap in the saved run, those with as few cells as the 10th fewest from each "
              f"of trap001b and trap001c, run to step {args.steps:,}:")
        for i, (e, k) in zip(picked, out.tolist(), strict=True):
            r = found[i]
            print(f"  {r['trap']} state {r['state']} cut to {r['cells']} cells ({r['half'].bit_length()} cells), "
                  f"phase {r['phase']}: " + (f"enters {TRAPS[k]} at step {e:,}" if k >= 0 else
                                             f"in no trap by step {args.steps:,}"))
        print(f"in a trap: {int((out[:, 1] >= 0).sum())}, in none: {int((out[:, 1] < 0).sum())}")
    elif args.slow_coin:
        found, result = load_truncations(args.slow_coin)
        picked = slowest(found, result)
        out = slow_coin([(found[i]["phase"], found[i]["half"]) for i in picked], args.start, args.runs, args.within,
                        args.seed, args.threads, progress=True)
        print(f"{len(picked)} halves of --slow, from step {args.start:,} with a coin in cell {COIN_WIDTH + 1}, "
              f"{args.runs} runs each of at most {args.within:,} steps (seed {args.seed} + the half's place):")
        for j, i in enumerate(picked):
            r, w = found[i], out[j, :, 1]
            print(f"  {r['trap']} state {r['state']} cut to {r['cells']} cells, phase {r['phase']}: "
                  + ", ".join(f"{TRAPS[k]} {int((w == k).sum())}" for k in range(4)) + f", none {int((w < 0).sum())}")
        w = out[:, :, 1]
        chances = (w >= 0).mean(axis=1)  # (h,), the share of each half's runs that enter
        print(f"runs that enter a trap: {int((w >= 0).sum())} of {w.size}, " + ", ".join(
            f"{TRAPS[k]} {int((w == k).sum())}" for k in range(4)) + "; the coin's expected number of the halves in "
              f"a trap by step {args.start + args.within:,}: {float(chances.sum()):.2f}")
        print("  with each half in a trap at the share of its runs that enter, independently, the chance that at most "
              "k are: " + ", ".join(f"k = {k}: {p:.3f}" for k, p in enumerate(at_most(chances)[:6])))
    elif args.narrow:
        found, result = load_truncations(args.narrow)
        left = [i for i in range(len(found)) if result[i, 1] < 0]
        narrow = four_traps(narrow=True)
        out = run_halves([(found[i]["phase"], found[i]["half"]) for i in left], args.steps, args.threads, narrow,
                         progress=True)
        names = [name for name, _ in narrow]
        e = out[:, 0]
        print(f"{len(left)} truncations in no trap of Traps001, run against {', '.join(names)} to step "
              f"{args.steps:,}: " + ", ".join(f"{name} {int((out[:, 1] == k).sum())}" for k, name in enumerate(names))
              + f", none {int((out[:, 1] < 0).sum())}")
        if (e >= 0).any():
            print(f"  entry steps: median {np.median(e[e >= 0]):,.0f}, latest {e.max():,}; "
                  f"by step 400,000: {int(((e >= 0) & (e <= 400000)).sum())}; after: "
                  + ", ".join(f"{x:,}" for x in sorted(e[e > 400000].tolist())))
    elif args.coin:
        name, s, k = args.coin[0], int(args.coin[1]), int(args.coin[2])
        label, window = dict(traps001_tables())[name]["states"][s]
        half = window & ((1 << k) - 1)
        out = coin_runs(label % 3, half, args.start, args.runs, args.steps, args.seed, args.threads, progress=True)
        e, w = out[:, 0], out[:, 1]
        print(f"{name} state {s} cut to {k} cells ({half.bit_length()} cells), phase {label % 3}, from step "
              f"{args.start:,} with a coin in cell {COIN_WIDTH + 1}, {args.runs} runs of at most {args.steps:,} steps: "
              + ", ".join(f"{TRAPS[j]} {int((w == j).sum())}" for j in range(4)) + f", none {int((w < 0).sum())}")
        if (e >= 0).any():
            done = e[e >= 0]
            print(f"  entry steps after the start: least {done.min():,}, median {np.median(done):,.0f}, "
                  f"mean {done.mean():,.0f}, greatest {done.max():,}; within {args.within:,}: "
                  f"{int((done <= args.within).sum())}")
    elif args.structure:
        components, on, share = narrow_share()
        print(f"n111: {components} strongly connected component(s); {on} states on trap001b cut to 111 cells; "
              f"with a fair coin in cell 112, the long-run share of time on them is {100 * share:.3f}%")
    else:
        parser.print_help()
        return
    print(f"({time.perf_counter() - started:.0f} s)")


if __name__ == "__main__":
    main()
