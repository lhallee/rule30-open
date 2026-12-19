"""Beside a white left half, how long a center column that repeats a word from time 0 passes the black-phase checks,
which `findings/columns/white-start-checks.md` quotes.

The center column reads a word w of length P from time 0, letter t mod P at time t, and the cells left of it are white
at time 0. Those cells then follow Rule 30 with the column as the right neighbor of cell -1, whatever lies right of the
column, and at every time t with w(t) = 1 Rule 30 at the center needs w(t + 1) = not (cell -1 at time t): the
black-phase check of the kit's main branch. `first_failure` gives the first time at which a check fails. A word whose
first letters are white leaves the half white until its first black letter, so the words with letter 0 black stand for
every phase. `computations/white_start.c` runs the half as bits, with both buffers white for every word.

    python -m computations.white_start                 # every primitive word of length 1 to 22: 2 to 4 s
    python -m computations.white_start --max-length 26 # to length 26: 27 to 45 s
"""

from __future__ import annotations

import argparse
import subprocess
import sys

from collections.abc import Sequence
from functools import cache
from pathlib import Path

from tqdm.auto import tqdm

from computations.rule30 import center_column


CAP = 4096


@cache
def _binary() -> Path:
    """computations/white_start.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("white_start", ("-O2",))


def _run(arguments: Sequence[str]) -> list[str]:
    """The output lines of the C program."""
    run = subprocess.run([str(_binary()), *arguments], stdout=subprocess.PIPE, text=True, check=True)
    return [line for line in run.stdout.split("\n") if line]


def first_failure(words: Sequence[str], cap: int = CAP) -> dict[str, int]:
    """For each word, letter 0 first, the first time at which a black-phase check fails, or `cap` if none fails before
    it."""
    found = {}
    for line in _run(["words", str(cap), *words]):
        tag, word, first = line.split()
        assert tag == "W"
        found[word] = int(first)
    return found


def survey(length: int, cap: int = CAP) -> tuple[dict[int, int], int, list[str]]:
    """Over the primitive words of the given length with letter 0 black: how many first fail at each time, how many
    fail no check before `cap`, and the words that fail last."""
    failures: dict[int, int] = {}
    survivors, longest = -1, []
    for line in _run(["all", str(length), str(length), str(cap)]):
        fields = line.split()
        assert int(fields[1]) == length
        if fields[0] == "F":
            failures[int(fields[2])] = int(fields[3])
        elif fields[0] == "S":
            survivors = int(fields[2])
        else:
            assert fields[0] == "M"
            longest.append(fields[3])
    return failures, survivors, longest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--max-length", type=int, default=22, help="the longest words, at most 30")
    args = parser.parse_args()

    latest = 0
    for P in tqdm(range(1, args.max_length + 1), desc="lengths", file=sys.stderr):
        failures, survivors, longest = survey(P)
        last = max(failures)
        latest = max(latest, last)
        bands = [sum(c for d, c in failures.items() if d < bound) for bound in (8, 16, 32, 64)]
        print(f"P={P}: {sum(failures.values()) + survivors} words with letter 0 black, {survivors} pass every check "
              f"to time {CAP}; first failure before time 8, 16, 32, 64: {', '.join(map(str, bands))}; the latest at "
              f"time {last}, for {' '.join(longest)}")
    print(f"every word of length 1 to {args.max_length} fails a check by time {latest}")

    column = "".join(map(str, center_column(1024)))
    print(f"control: the single cell's center column, its first 1024 cells read as one word, first fails at time "
          f"{first_failure([column])[column]}; its first P cells repeated, for P = 2 .. 22: "
          + " ".join(str(first_failure([column[:P]])[column[:P]]) for P in range(2, 23)))


if __name__ == "__main__":
    main()
