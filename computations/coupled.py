"""The one left half that keeps a prescribed center column against a given right half.

Fix the center column c and the right half R at time 0. The right half then evolves as the half driven by c (the kit's
`Rule30Ether.drv`), so its column 1 is known. The center's update c(t + 1) = x(t, -1) xor (c(t) or x(t, 1)) forces
column -1, and Rule 30 is permutive in its left input, so columns 0 and -1 rebuild every column to the left:
x(t, -j - 1) = x(t + 1, -j) xor (x(t, -j) or x(t, -j + 1)). The row at time 0 that results, Psi(R), is the only left
half, finite or not, that keeps the center on c at every time against R; for the alternating column it is the kit's
`Rule30PeriodTwoSideways.Psi`. A left half that first differs from Psi(R) at depth d keeps the center on c through time
d - 1 and leaves it at time d (the kit's `exact_death_center`), so a white run of Psi(R) is exactly how far a finite
left half can outlast its own width against R.

`empty` computes Psi of the empty right half for the alternating center, whose black cells the kit's open milestone
`CQ01Empty` asks to be infinitely many, and for the three period-four words, where it is eventually periodic. `all` does
the alternating center for every right half of at most `--cells` cells. `deep` computes Psi of the empty right half for
the alternating center with the C program `coupled_psi.c`, which steps the driven right half and then rebuilds the left
half column by column on 64-bit words cut to the light cone, and compares its white runs with those of a fair coin.

    python -m computations.coupled empty --depth 1048576   # about 2.5 min
    python -m computations.coupled all --cells 14 --depth 4096   # about 2 min
    python -m computations.coupled deep --depth 16777216   # about 30 min on one core
"""

from __future__ import annotations

import argparse
import math
import subprocess
import sys
import tempfile
import time
import numpy as np

from functools import cache
from pathlib import Path
from tqdm.auto import tqdm

from computations.absorption import ETHER


WORDS = ("01", "0001", "0011", "0111")


def number(digits: bytearray) -> int:
    """The number whose bit t is digits[t], given as the characters 0 and 1: read at once, rather than by setting one
    bit of a growing number per step, which takes time quadratic in the length."""
    return int(digits[::-1].decode(), 2) if digits else 0


def center(word: str, phase: int, steps: int) -> int:
    """The center column c(t) = word[(t + phase) mod len(word)] for t < steps, bit t being time t."""
    return number(bytearray(ord(word[(t + phase) % len(word)]) for t in range(steps)))


def drive_column(word: str, phase: int, right: int, steps: int) -> int:
    """Column 1 at times 0 .. steps - 1 of the right half `right` (bit i is column i + 1) driven by that center, bit t
    being time t. Cell i + 1 reaches column 1 only after i steps, so every 4,096 steps the row is cut to the cells
    that can still reach it before the end."""
    column, row = bytearray(steps), right  # column[t], the character of column 1 at time t
    for t in range(steps):
        if t % 4096 == 0:
            row &= (1 << (steps - t)) - 1  # bits 0 .. steps - t - 1, the cells that reach column 1 by time steps - 1
        column[t] = 48 | (row & 1)
        row = ((row << 1) | int(word[(t + phase) % len(word)])) ^ (row | (row >> 1))
    return number(column)


def psi(word: str, phase: int, right: int, depth: int) -> int:
    """Psi(R) at depths 1 .. `depth`, bit j being the cell at depth j + 1 (column -j - 1) at time 0. Column -j is known
    at the times below depth + 1 - j, so its cell at time 0 is known for every j up to `depth`."""
    c = center(word, phase, depth + 1)
    a = ((c >> 1) ^ (c | drive_column(word, phase, right, depth + 1))) & ((1 << depth) - 1)  # column -1, times < depth
    b, row = c, bytearray(depth)  # row[j], the character of the cell at depth j + 1
    for j in range(depth):
        row[j] = 48 | (a & 1)
        a, b = (a >> 1) ^ (a | b), a  # column -j - 2 from columns -j - 1 and -j
    return number(row)


def white_literals(depth: int) -> tuple[int, int]:
    """The numbers that `Rule30Open.PeriodTwo.WhiteRightHalf` checks: column -1 of the row that keeps the center
    alternating against the white right half at times 0 .. depth - 1 (`yLoop`), and that row at depths 1 .. depth as
    bits 1 .. depth (`psiLoop`), rebuilt column by column beside a white wall."""
    column = format(drive_column("10", 0, 0, depth), "b").zfill(depth)[::-1]  # column 1, character t at time t
    y = number(bytearray(49 if t % 2 == 0 or column[t] == "0" else 48 for t in range(depth)))
    prev, cur, bits = 0, y, bytearray(depth + 1)  # bits[k], the character of bit k
    bits[0] = 48
    for k in range(1, depth + 1):
        bits[k] = 48 | (cur & 1)
        prev, cur = cur, (cur >> 1) ^ (cur | prev)
    return y, number(bits)


def white_runs(row: int, depth: int) -> list[tuple[int, int]]:
    """The record white runs of a row read from depth 1 outward, as (length, first depth), among the runs that end in
    a black cell at depth at most `depth`."""
    bits = format(row, "b").zfill(depth)[::-1]  # depth 1 first
    records: list[tuple[int, int]] = []
    position = 1
    for run in bits.split("1")[:-1]:
        if not records or len(run) > records[-1][0]:
            records.append((len(run), position))
        position += len(run) + 1
    return records


def eventual_period(row: int, depth: int, max_period: int = 64) -> tuple[int, int] | None:
    """The least period p <= max_period with which the row repeats over its outer half, and the least depth from which
    it repeats with p (both up to `depth`), or None."""
    bits = format(row, "b").zfill(depth)[::-1]  # depth 1 first
    half = depth // 2
    for p in range(1, max_period + 1):
        if bits[half + p:] == bits[half:depth - p]:
            start = half
            while start > 0 and bits[start - 1] == bits[start - 1 + p]:
                start -= 1
            return start + 1, p
    return None


def ether_after(word: str, max_steps: int = 32) -> int | None:
    """The first step at which the infinite row repeating `word` (its letter j at depth j + 1) is a row of the kit's
    ether, or None within `max_steps`."""
    rows = {tuple(int(ETHER[(j + r) % 7][phase]) for j in range(7)) for phase in range(4) for r in range(7)}
    n = 7 * len(word)
    cells = [int(word[(n - 1 - i) % len(word)]) for i in range(n)]  # positions left to right, a whole number of periods
    for steps in range(max_steps + 1):
        if all(cells[i] == cells[i + 7] for i in range(n - 7)) and tuple(cells[:7]) in rows:
            return steps
        cells = [cells[i - 1] ^ (cells[i] | cells[(i + 1) % n]) for i in range(n)]
    return None


@cache
def _psi_program() -> Path:
    """computations/coupled_psi.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("coupled_psi", ("-O3", "-march=native", "-w"))


def deep_empty(depth: int, progress: bool = False) -> tuple[np.ndarray, np.ndarray]:
    """Column -1 of the row that keeps the center alternating 1, 0, 1, ... against the white right half at the times
    0 .. depth - 1, and Psi(empty) at the depths 0 .. depth (depth 0 is the wall, white), as arrays of 0 and 1, computed
    by `coupled_psi.c`. With `progress`, a bar over each of its two loops goes to stderr."""
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder) / "psi.bin"
        command = [str(_psi_program()), str(depth), str(out)]
        proc = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
        assert proc.stdout is not None
        bars = {name: tqdm(total=depth, desc=desc, file=sys.stderr, disable=not progress, leave=False)
                for name, desc in (("right", "right half"), ("side", "sideways"))}
        for line in proc.stdout:
            name, _, step = line.partition(" ")
            if name in bars:
                bars[name].update(int(step) - bars[name].n)
        for bar in bars.values():
            bar.close()
        if proc.wait() != 0:
            raise subprocess.CalledProcessError(proc.returncode, command)
        raw = np.fromfile(out, dtype=np.uint8)  # (ceil(depth / 8) + ceil((depth + 1) / 8),)
    head = (depth + 7) // 8
    y = np.unpackbits(raw[:head], bitorder="little")[:depth]  # (depth,)
    row = np.unpackbits(raw[head:], bitorder="little")[:depth + 1]  # (depth + 1,)
    return y, row


def run_lengths(row: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """The white runs of a row read from depth 1 outward that end in a black cell: their lengths and their first
    depths, in order. `row[d]` is the cell at depth d, and `row[0]`, the wall, is not read."""
    # row: (depth + 1,)
    blacks = np.flatnonzero(row[1:]) + 1  # (b,), the black depths
    lengths = np.diff(blacks, prepend=0) - 1  # (b,), the white run that ends at each black depth
    return lengths, blacks - lengths  # (b,), (b,)


def record_runs(lengths: np.ndarray, starts: np.ndarray) -> list[tuple[int, int]]:
    """The runs longer than every run before them, as (length, first depth), as `white_runs` gives them."""
    # lengths, starts: (b,)
    before = np.concatenate(([-1], np.maximum.accumulate(lengths)[:-1]))  # (b,), the longest run before each run
    return [(int(lengths[i]), int(starts[i])) for i in np.flatnonzero(lengths > before)]


def coin_counts(lengths: np.ndarray) -> list[tuple[int, int, float, float]]:
    """For each length L up to the longest run, (L, the runs of length L, the count nb 2^-(L + 1) that a fair coin
    gives over the same number nb of runs, and the z-score of the difference with the binomial deviation)."""
    # lengths: (b,)
    counts = np.bincount(lengths)  # (longest + 1,)
    table = []
    for length, count in enumerate(counts.tolist()):
        p = 2.0 ** -(length + 1)
        expected = len(lengths) * p
        table.append((length, count, expected, (count - expected) / math.sqrt(expected * (1 - p))))
    return table


def report_deep(depth: int, progress: bool = False) -> None:
    """Print the black cells, the record white runs and the comparison with a fair coin of Psi(empty) to `depth`."""
    _, row = deep_empty(depth, progress)
    lengths, starts = run_lengths(row)
    last = int(starts[-1] + lengths[-1])
    black = len(lengths)
    print(f"01 phase 1 (the center 1, 0, 1, ...): {black:,} black cells at depths 1 to {depth:,} (density "
          f"{black / last:.5f} up to the last), the last at {last:,}; record white runs (length, first depth): "
          f"{record_runs(lengths, starts)}")
    long_runs = [(int(lengths[i]), int(starts[i])) for i in np.flatnonzero(lengths >= 20)]
    print(f"white runs of length at least 20 (length, first depth): {long_runs}")
    table = coin_counts(lengths)
    worst = max(table[:19], key=lambda entry: abs(entry[3]))
    print(f"runs of each length L against a fair coin over {black:,} runs: |z| is largest at L = {worst[0]} among "
          f"L <= 18, z = {worst[3]:.2f}")
    print("runs of length at least L, observed and the fair coin's nb 2^-L: "
          + ", ".join(f"{L}: {int((lengths >= L).sum())} and {black * 2.0 ** -L:.2f}" for L in range(16, len(table))))
    longest = int(lengths.max())
    print(f"so up to depth {last:,} every black cell is followed by another within {longest + 1} depths, and some "
          f"black cell is not followed by another within {longest}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", choices=["empty", "all", "deep"])
    parser.add_argument("--depth", type=int, default=65536, help="depths of Psi computed")
    parser.add_argument("--cells", type=int, default=8, help="all: every right half of up to this many cells")
    args = parser.parse_args()

    started = time.perf_counter()
    if args.mode == "empty":
        for word in WORDS:
            for phase in range(len(word)):
                depth = args.depth if word == "01" else 4096
                row = psi(word, phase, 0, depth)
                if word != "01":
                    start, p = eventual_period(row, depth)
                    repeat = format(row, "b").zfill(depth)[::-1][start - 1:start - 1 + p]
                    print(f"{word} phase {phase}: periodic with period {p} from depth {start}, repeating {repeat}, "
                          f"a row of the ether after {ether_after(repeat)} steps")
                    continue
                runs = white_runs(row, args.depth)
                print(f"{word} phase {phase}: {row.bit_count()} black cells at depths 1 to {args.depth}, the last at "
                      f"{row.bit_length()}; record white runs (length, first depth): {runs}")
    elif args.mode == "deep":
        report_deep(args.depth, progress=True)
    else:
        for phase in range(2):
            longest, last = (0, 0), args.depth
            for right in tqdm(range(1 << args.cells), desc=f"phase {phase}", file=sys.stderr, leave=False):
                row = psi("01", phase, right, args.depth)
                runs = white_runs(row, args.depth)
                longest = max(longest, (runs[-1][0], right))
                last = min(last, row.bit_length())
            print(f"01 phase {phase}: over the right halves of at most {args.cells} cells, the longest white run of "
                  f"Psi is {longest[0]} (right half {longest[1]:b}), and every Psi has a black cell at depth "
                  f"{last} or beyond, so every left half of width W < {last} leaves the alternation by time "
                  f"W + {longest[0] + 1}")
    print(f"({time.perf_counter() - started:.0f} s)")


if __name__ == "__main__":
    main()
