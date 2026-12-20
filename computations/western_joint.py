"""The kit's western phase test decided one pair of phases at a time, at strips wider than the 12 cells and depths
deeper than the 63 of `computations/western_phases.py`, for the four necklaces of period 11 to 16 that those sizes
leave unseparated (`findings/columns/western-phase-classes.md`).

The test and the phase divisor d are those of `computations/western_phases.py`: phases p < q intersect at (K, n)
when one western word of n cells is consistent with both beside an eastern strip of K cells, and
d = gcd(P, q - p over the intersecting pairs). `computations/western_joint.c` keeps, for one pair, the western words
consistent with both phases, one cell longer at each step, each with the two sets of strip states that the gates
allow; the pair dies at the step where none is left, and intersects at every depth below. A pair that dies at
(K, n) stays dead at every larger K and n, since the consistent words only shrink. At depth n a strip of K >= n
cells gives the answer of an eastern half-line, since the outer input reaches cell 1 only K steps later, so the
runs at (n + 1, n) decide depth n for every width.

    python -m computations.western_joint --narrow    # 1111010111100 and 1101111011100100 at 13 cells: under a second
    python -m computations.western_joint --exact 19  # the four at depth 19 with 20 cells: about 2 s
    python -m computations.western_joint --exact 23  # the four at depth 23 with 24 cells: about 45 s
    python -m computations.western_joint --wide      # 10110100000 at 28 cells and 1100111110110100 at 31: see below
    python -m computations.western_joint --periods   # periods 17 to 20 to 12 cells, the five left to 24 cells: about 50 s

`--periods` counts the necklaces of period 17 to 20 with d = 1 at the sizes of `western_phases.py --unseparated`
with `western_phases.c`, and runs the five left at (12, 63) at wider strips. `--wide` runs each of the two on the
pairs that live at (10, 63): about 70 s for 10110100000, and about 15 minutes and 2 GB for 1100111110110100, on one
core of a machine of 4 cores.
"""

from __future__ import annotations

import argparse
import math
import subprocess

from collections.abc import Sequence
from functools import cache
from pathlib import Path


# The four necklaces of period 11 to 16 whose phases strips of up to 12 cells do not separate at depth 63, letter 0
# first, as `western_phases.py --unseparated` prints them.
UNSEPARATED = ("10110100000", "1111010111100", "1101111011100100", "1100111110110100")
# The strip width at which the test separates the phases of each of the four, and the depth searched there.
WIDTHS = {"1111010111100": (13, 200), "1101111011100100": (13, 200), "10110100000": (28, 300),
         "1100111110110100": (31, 230)}
# The five necklaces of period 17 to 20 that strips of 12 cells leave unseparated at depth 63, with the strip width at
# which the test separates its phases; None for the one that keeps d = 1 at the widths tried.
LONG = {"11001010101000000": 20, "1011000111111100000": None, "1010101001001010000": 17,
        "1010010100101001000": 13, "10101000010101000000": 16}


@cache
def _binary() -> Path:
    """computations/western_joint.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("western_joint", ("-O2",))


def deaths(word: str, K: int, n: int, pairs: Sequence[tuple[int, int]] = (), cap: int = 64) -> dict:
    """For each pair p < q of phases of `word` (letter 0 first), every pair if none are given: the number of steps
    after which no western word is consistent with both at strip width K, or None if some word of n cells is."""
    arguments = [str(K), str(n), str(cap), word, *(f"{p},{q}" for p, q in pairs)]
    run = subprocess.run([str(_binary()), *arguments], stdout=subprocess.PIPE, text=True, check=True)
    found: dict[tuple[int, int], int | None] = {}
    for line in run.stdout.split("\n"):
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "pair":
            found[int(fields[1]), int(fields[2])] = int(fields[4]) if fields[3] == "died" else None
        else:
            assert fields[0] == "N" and int(fields[1]) == len(word)
            assert int(fields[2]) == divisor(len(word), found, n)
    return found


def divisor(P: int, died: dict, n: int) -> int:
    """gcd(P, q - p over the pairs that intersect at depth n), from the death steps of `deaths`."""
    return math.gcd(P, *(q - p for (p, q), step in died.items() if step is None or step > n))


def living(word: str, K: int, n: int) -> list[tuple[int, int]]:
    """The pairs of phases that intersect at (K, n)."""
    return [pair for pair, step in deaths(word, K, n).items() if step is None]


def separation_report(word: str) -> None:
    """The pairs that live at (10, 63), their death steps at the width that separates the phases, and d one step
    before and at the deepest death."""
    K, n = WIDTHS[word]
    pairs = living(word, 10, 63)
    died = deaths(word, K, n, pairs)
    last = max(step for step in died.values() if step is not None) if all(died.values()) else None
    print(f"{word} (P={len(word)}): pairs alive at K=10, n=63: {' '.join(f'{p},{q}' for p, q in pairs)}")
    print(f"  at K={K}: " + ", ".join(f"{p},{q} dies at {step}" if step else f"{p},{q} lives to {n}"
                                      for (p, q), step in died.items()))
    if last:
        print(f"  d={divisor(len(word), died, last - 1)} at n={last - 1}, d={divisor(len(word), died, last)} at "
              f"n={last}")


def periods_report() -> None:
    """The necklaces of period 17 to 20 with d = 1 at K = 6, n = 19, retested at (8, 40), (10, 63) and (12, 63) with
    `western_phases.c`, then the five left: d at the width that separates its phases, and one cell narrower at
    depth 400."""
    from computations import western_phases as wp
    left = []
    for P in range(17, 21):
        found = wp.divisors(6, 19, P, P)
        words = [word for word, d in found.items() if d == 1]
        counts = [len(words)]
        for K, n in ((8, 40), (10, 63), (12, 63)):
            pairs = wp.phase_pairs(K, n, words) if words else {}
            words = [word for word in words if wp.divisor(P, pairs[word]) == 1]
            counts.append(len(words))
        print(f"P={P}: {len(found)} necklaces; d=1 for {counts[0]} at K=6, n=19, {counts[1]} at K=8, n=40, "
              f"{counts[2]} at K=10, n=63 and {counts[3]} at K=12, n=63: {' '.join(words)}")
        left += words
    assert sorted(left) == sorted(LONG)
    for word, K in LONG.items():
        P = len(word)
        if K is None:
            alive = living(word, 24, 600)
            print(f"{word}: d={math.gcd(P, *(q - p for p, q in alive))} at K=24, n=600, pairs alive "
                  + " ".join(f"{p},{q}" for p, q in alive))
            continue
        died = deaths(word, K, 400, living(word, 12, 63))
        assert all(died.values())
        last = max(died.values())
        narrower = living(word, K - 1, 400)
        print(f"{word}: at K={K}, d={divisor(P, died, last - 1)} at n={last - 1} and d={divisor(P, died, last)} at "
              f"n={last}; at K={K - 1}, n=400, d={math.gcd(P, *(q - p for p, q in narrower))} with "
              f"{len(narrower)} pairs alive")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--narrow", action="store_true", help="the two necklaces separated at 13 cells")
    parser.add_argument("--exact", type=int, metavar="N", help="the four at depth N with N + 1 cells")
    parser.add_argument("--wide", action="store_true", help="the two necklaces separated at 28 and 31 cells")
    parser.add_argument("--periods", action="store_true", help="periods 17 to 20")
    args = parser.parse_args()
    if args.narrow:
        for word in UNSEPARATED[1:3]:
            separation_report(word)
        for word in UNSEPARATED[1:3]:
            K, n = 12, 400
            alive = living(word, K, n)
            print(f"{word} at K={K}, n={n}: d={math.gcd(len(word), *(q - p for p, q in alive))}, pairs alive "
                  + " ".join(f"{p},{q}" for p, q in alive))
    if args.exact:
        n = args.exact
        for word in UNSEPARATED:
            alive = living(word, n + 1, n)
            print(f"{word} at K={n + 1}, n={n}: d={math.gcd(len(word), *(q - p for p, q in alive))}, pairs alive "
                  + " ".join(f"{p},{q}" for p, q in alive))
    if args.wide:
        for word in (UNSEPARATED[0], UNSEPARATED[3]):
            separation_report(word)
    if args.periods:
        periods_report()


if __name__ == "__main__":
    main()
