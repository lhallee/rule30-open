"""Western returns along the orbit of the single black cell: the hypothesis `CoprimeReturns` of the kit's main branch
on the first 2^22 times, against words drawn independently and uniformly, which
`findings/columns/western-returns-orbit.md` quotes.

The western word of width n at time t is cells -1 .. -n. `CoprimeReturns` (`Rule30WesternPhaseReturns`, kit main
branch at 55fc21d) asks, for width 19, that after every cutoff T and for every g > 1 some times T <= s < t have equal
words and g not dividing t - s. For each t, `latest_coprime` finds the latest such s, s_g(t), by sorting the times by
word: within a word the times increase, and the latest earlier time of another residue mod g sits just before the run
of times that share the residue of t. With M(t) the largest s_g(t') over t' <= t, the least t that serves the cutoff T
is the least t with M(t) >= T, and `waits` returns W_g(T), that t minus T. For words drawn independently and uniformly
from 2^n values, a qualifying pair among m new words has probability about 1 - exp(-m^2 (1 - 1/g) / 2^(n+1)), so the
mean wait is about `birthday_mean(n, g)` = sqrt(pi 2^n / (2 (1 - 1/g))).

Pairs of equal words come in clusters: when w_s = w_t, the words at s + 1 and t + 1 are equal exactly when cell
-(n + 1) agrees at s and t and, where cell -1 is white, the centers agree too (Rule 30 is x' = l xor (c or r)), which
for cells that behave like fair coins happens with probability 1/2 * 3/4 = 3/8. `continuation` counts how often it
happens. A run of continuing pairs keeps its lag, so it serves a modulus g once, and runs of mean length 1 / (1 - f)
lengthen the waits by about sqrt(1 / (1 - f)), a heuristic. `lag_one` lists the returns after one step of the 19-cell
word, which `WesternReturns.western_lag_one` ties to white and striped segments of the 21 cells -20 .. 0.

The cells -63 .. 0 at every time come from `computations/western_cells.c`, a bit-sliced simulation of their past light
cone, about N^2 / 128 word operations for N times.

    python -m computations.western_returns                   # 2^22 times: 3 to 6 minutes and 0.8 GB
    python -m computations.western_returns --keep w.bin      # the same, keeping the cells in w.bin (32 MB)
    python -m computations.western_returns --load w.bin      # from kept cells: 2 to 3.5 minutes
"""

from __future__ import annotations

import argparse
import math
import os
import subprocess
import sys
import tempfile
import numpy as np

from functools import cache
from pathlib import Path
from tqdm.auto import tqdm


TIMES = 1 << 22
WIDTHS = {19: 4_000_000, 24: 4_000_000, 32: 3_500_000}  # width: the last cutoff of the statistics
MODULI = range(2, 17)


@cache
def _binary() -> Path:
    """computations/western_cells.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("western_cells", ("-O3", "-march=native"))


def read_cells(path: Path | str, times: int) -> np.ndarray:
    """The cells -63 .. 0 at the first `times` times, from a file of `western_cells`."""
    cells = np.fromfile(path, dtype="<u8", count=times)  # (times,)
    assert cells.size == times, f"{path} holds fewer than {times} times"
    return cells.astype(np.uint64)  # (times,)


def seed_cells(times: int, keep: Path | str | None = None, progress: bool = False) -> np.ndarray:
    """The cells -63 .. 0 of the single black cell at times 0 .. times - 1: bit b of entry t is cell b - 63 at time t,
    so the center is bit 63 and cell -j is bit 63 - j. `keep` names a file that keeps them, else a temporary file is
    used and removed."""
    if keep is None:
        handle, name = tempfile.mkstemp(suffix=".bin")
        os.close(handle)
    else:
        name = str(keep)
    try:
        command = [str(_binary()), str(times), name]
        proc = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
        assert proc.stdout is not None
        bar = tqdm(total=1000, desc=f"{times} times", file=sys.stderr, disable=not progress, leave=False)
        for line in proc.stdout:
            fields = line.split()
            if fields and fields[0] == "P":
                bar.update(int(fields[1]) - bar.n)
        bar.close()
        if proc.wait() != 0:
            raise subprocess.CalledProcessError(proc.returncode, command)
        return read_cells(name, times)  # (times,)
    finally:
        if keep is None:
            os.unlink(name)


def west(cells: np.ndarray, n: int) -> np.ndarray:
    """The western words of width n <= 62 from the cells -63 .. 0 (`seed_cells`): bit i is cell i - n, so bit n - 1 is
    cell -1."""
    # cells: (N,)
    return (cells >> np.uint64(63 - n)) & np.uint64((1 << n) - 1)  # (N,)


def latest_coprime(words: np.ndarray, g: int, order: np.ndarray | None = None) -> np.ndarray:
    """s_g(t) for every t: the latest s < t with words[s] = words[t] and g not dividing t - s, or -1 if none. `order`
    may give `np.argsort(words, kind="stable")`, to sort once for several moduli."""
    # words: (N,)
    if order is None:
        order = np.argsort(words, kind="stable")  # (N,) the times grouped by word, increasing within a word
    sorted_words = words[order]  # (N,)
    residue = order % g  # (N,)
    index = np.arange(order.size)  # (N,)
    new_word = np.ones(order.size, dtype=bool)  # (N,)
    new_word[1:] = sorted_words[1:] != sorted_words[:-1]
    new_run = new_word.copy()  # (N,) a new word, or a new residue within a word
    new_run[1:] |= residue[1:] != residue[:-1]
    word_start = np.maximum.accumulate(np.where(new_word, index, 0))  # (N,)
    run_start = np.maximum.accumulate(np.where(new_run, index, 0))  # (N,)
    found = np.where(run_start > word_start, order[np.maximum(run_start - 1, 0)], -1)  # (N,)
    latest = np.empty(order.size, dtype=np.int64)  # (N,)
    latest[order] = found
    return latest  # (N,)


def waits(latest: np.ndarray, cutoffs: int) -> np.ndarray:
    """W_g(T) for T = 0 .. cutoffs, from s_g (`latest_coprime`): the least t such that some s with T <= s < t has
    words[s] = words[t] and g not dividing t - s, minus T. Asserts that such a t exists for every cutoff."""
    # latest: (N,)
    reach = np.maximum.accumulate(latest)  # (N,) M(t)
    cut = np.arange(cutoffs + 1)  # (cutoffs + 1,)
    first = np.searchsorted(reach, cut, side="left")  # (cutoffs + 1,) the least t with M(t) >= T
    assert first[-1] < latest.size, f"no witness for the cutoff {cutoffs} among {latest.size} words"
    return first - cut  # (cutoffs + 1,)


def birthday_mean(n: int, g: int) -> float:
    """The mean wait for words drawn independently and uniformly from 2^n values."""
    return math.sqrt(math.pi * 2 ** n / (2 * (1 - 1 / g)))


def equal_pairs(values: np.ndarray) -> int:
    """The number of pairs i < j with values[i] = values[j]."""
    # values: (N,)
    ordered = np.sort(values)  # (N,)
    starts = np.flatnonzero(np.r_[True, ordered[1:] != ordered[:-1]])  # (k,)
    sizes = np.diff(np.r_[starts, ordered.size])  # (k,)
    return int((sizes * (sizes - 1) // 2).sum())


def continuation(cells: np.ndarray, n: int) -> tuple[int, int]:
    """Among the pairs s < t <= N - 2 with equal western words of width n <= 32, (how many, how many of them also have
    equal words at s + 1 and t + 1)."""
    words = west(cells, n)  # (N,)
    word_t, word_next = words[:-1], words[1:]  # (N - 1,)
    return equal_pairs(word_t), equal_pairs((word_t << np.uint64(n)) | word_next)


def lag_one(cells: np.ndarray) -> tuple[np.ndarray, dict[str, np.ndarray]]:
    """The times t <= N - 2 at which the 19-cell western word returns after one step, and the times at which the 21
    cells -20 .. 0 are white, black at the odd distances 1, 3, ..., 19 (cell 0 either), or black at the even distances
    0, 2, ..., 20: the four segments of a return after one step."""
    # cells: (N,)
    words = west(cells, 19)  # (N,)
    returns = np.flatnonzero(words[:-1] == words[1:])  # (r,)
    near = (cells[:-1] >> np.uint64(43)) & np.uint64((1 << 21) - 1)  # (N - 1,) bit i = cell i - 20
    odd = sum(1 << (20 - j) for j in range(1, 21, 2))  # cells -1, -3, ..., -19
    even = sum(1 << (20 - j) for j in range(0, 21, 2))  # cells 0, -2, ..., -20
    kinds = {"white": np.flatnonzero(near == 0),
             "odd": np.flatnonzero((near & np.uint64((1 << 20) - 1)) == odd),
             "even": np.flatnonzero(near == even)}
    return returns, kinds


def report_width(words: np.ndarray, n: int, cutoffs: int, label: str, verbose: bool = True) -> list[float]:
    """For each modulus g: the largest cutoff with a witness, and over the cutoffs T <= `cutoffs` (fewer if some g has
    no witness that late) the largest wait and the mean wait against the birthday mean; returns the ratios of the
    means to the birthday means."""
    order = np.argsort(words, kind="stable")  # (N,)
    latest = {g: latest_coprime(words, g, order) for g in tqdm(MODULI, desc=f"{label} {n}", file=sys.stderr,
                                                               leave=False)}
    last = {g: int(latest[g].max()) for g in MODULI}  # the largest cutoff with a witness
    cutoffs = min(cutoffs, *last.values())
    ratios = []
    for g in MODULI:
        wait = waits(latest[g], cutoffs)  # (cutoffs + 1,)
        worst = int(wait.argmax())
        ratios.append(wait.mean() / birthday_mean(n, g))
        if verbose:
            print(f"{label} n={n} g={g:2d}: every cutoff T <= {last[g]} has a witness; over T <= {cutoffs}: largest "
                  f"wait {int(wait[worst])} at T={worst}, mean {wait.mean():.1f}, birthday mean "
                  f"{birthday_mean(n, g):.1f}, ratio {ratios[-1]:.3f}")
    return ratios


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--times", type=int, default=TIMES, help="how many times of the orbit")
    parser.add_argument("--keep", help="a file to keep the cells in")
    parser.add_argument("--load", help="a file of cells written by --keep")
    args = parser.parse_args()

    if args.load:
        cells = read_cells(args.load, args.times)  # (N,)
    else:
        cells = seed_cells(args.times, keep=args.keep, progress=True)  # (N,)
    N = cells.size

    returns, kinds = lag_one(cells)
    segments = np.union1d(np.union1d(kinds["white"], kinds["odd"]), kinds["even"])  # (r,)
    runs = 1 + int(np.count_nonzero(np.diff(returns) > 1)) if returns.size else 0
    print(f"returns after one step of the 19-cell western word at times t < {N - 1}: {returns.size} in {runs} runs of "
          f"consecutive times, the same times as the white or striped 21-cell segments: "
          f"{np.array_equal(returns, segments)}; white {kinds['white'].size}, odd {kinds['odd'].size}, even "
          f"{kinds['even'].size} (uniform 21-cell words at each time: {(N - 1) * 4 / 2 ** 21:.1f}); times "
          f"{' '.join(map(str, returns))}")

    for n, cutoffs in WIDTHS.items():
        report_width(west(cells, n), n, cutoffs, "orbit")
    rng = np.random.default_rng(30)
    for seed in range(3):
        words = rng.integers(0, 1 << 19, size=N, dtype=np.uint64)  # (N,)
        ratios = report_width(words, 19, WIDTHS[19], f"uniform {seed}", verbose=False)
        print(f"uniform words, draw {seed}, n=19: mean wait over the birthday mean for g = 2 .. 16: "
              + " ".join(f"{r:.3f}" for r in ratios))
    for n in (19, 24):
        pairs, continuing = continuation(cells, n)
        f = continuing / pairs
        print(f"n={n}: pairs of equal words {pairs} (uniform words: {(N - 1) * (N - 2) / 2 / 2 ** n:.0f}), continuing "
              f"at the next step {continuing}, fraction {f:.4f} (3/8 = 0.375); mean run 1/(1-f) = {1 / (1 - f):.3f}, "
              f"sqrt {math.sqrt(1 / (1 - f)):.3f}")


if __name__ == "__main__":
    main()
