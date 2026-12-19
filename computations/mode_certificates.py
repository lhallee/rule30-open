"""The kit's mode certificates (`Rule30WhiteEndNine.modeCert`) for the words 1 0^q, and why none exists for q = 8.

A mode certificate excludes the word w for the center column by following the strip of the K cells 1 .. K right of
the center through the periods of w, with cell K + 1 free (the kit's `stripStep`, `fimage`, `fiter`). Its set S0 must
contain `fiter K w k (fullSet K)`, every strip that some strip reaches after k periods, and at every white phase of w
but one (the label phase `pe`) the strips that S0 reaches must agree at cell 1 (`colC`). The labels and their
transitions come after that, so a white phase other than `pe` at which both colors of cell 1 occur rules the
certificate out, whatever its labels.

`limit_set(q, K)` follows the reachable strips of width K period by period until they stop shrinking, which gives the
smallest S0 any warm-up k can have, and `unforced(q, K, S)` lists the white phases at which cell 1 is not constant.
`driven_column(x, q, steps)` runs a right half x (bit i is cell i + 1) beside a center that repeats 1 0^q from time 0,
which is exactly what `fiter` over-approximates, and returns its cell 1 at every step: if both colors occur at a phase
at times from 9k on, that phase is unforced for the warm-up k at every width K.

    python -m computations.mode_certificates --limit 8 --widths 12,14,16,18,20,22,24   # q = 8, about 5 s
    python -m computations.mode_certificates --limit 9 --widths 12,14,16,18,20         # q = 9, the kit's case
    python -m computations.mode_certificates --white 8 --steps 1000000                 # the white half, about 50 s
"""

from __future__ import annotations

import argparse
import sys

import numpy as np

from tqdm.auto import tqdm


def word(q: int) -> list[int]:
    """The word 1 0^q, phase 0 first."""
    return [1] + [0] * q


def strip_successors(K: int) -> dict[tuple[int, int], np.ndarray]:
    """For the center cell a and the free cell z, the strip that every strip of K cells becomes in one step: the kit's
    `stripStep K a z r = (((r << 1) | a) ^ (r | (r >> 1) | (z << (K - 1)))) % 2^K`, bit i being cell i + 1."""
    r = np.arange(1 << K, dtype=np.int64)  # (2^K,)
    mask = (1 << K) - 1
    return {
        (a, z): ((((r << 1) | a) ^ (r | (r >> 1) | (z << (K - 1)))) & mask).astype(np.int32)  # (2^K,)
        for a in (0, 1)
        for z in (0, 1)
    }


def image(succ: dict[tuple[int, int], np.ndarray], a: int, S: np.ndarray) -> np.ndarray:
    """The kit's `fimage`: every strip one step after a strip of S, with the center a and either free cell."""
    # S: (2^K,) bool
    idx = np.flatnonzero(S)
    T = np.zeros_like(S)  # (2^K,)
    T[succ[(a, 0)][idx]] = True
    T[succ[(a, 1)][idx]] = True
    return T


def limit_set(q: int, K: int, max_periods: int = 1000) -> tuple[np.ndarray, list[int]]:
    """The strips reachable after k periods of 1 0^q, for k = 1, 2, ... until the set stops shrinking: that set, and
    its size after each period."""
    succ = strip_successors(K)
    S = np.ones(1 << K, dtype=bool)  # (2^K,), the kit's fullSet K
    sizes: list[int] = []
    for _ in range(max_periods):
        for a in word(q):
            S = image(succ, a, S)
        sizes.append(int(S.sum()))
        if len(sizes) >= 2 and sizes[-1] == sizes[-2]:
            return S, sizes
    raise ValueError(f"the reachable strips of width {K} still shrink after {max_periods} periods")


def unforced(q: int, K: int, S: np.ndarray) -> list[int]:
    """The white phases of 1 0^q at which the strips reached from S, phase by phase, do not agree at cell 1."""
    succ = strip_successors(K)
    cell1 = (np.arange(1 << K) & 1).astype(bool)  # (2^K,)
    out = []
    X = S
    for phase, a in enumerate(word(q)):
        if a == 0:
            values = cell1[X]
            if values.any() and not values.all():
                out.append(phase)
        X = image(succ, a, X)
    return out


def driven_column(x: int, q: int, steps: int, progress: bool = False) -> np.ndarray:
    """Cell 1 at steps 0 .. steps - 1 of the right half x (bit i is cell i + 1) beside a center that reads 1 0^q
    repeated from step 0."""
    w = word(q)
    out = np.zeros(steps, dtype=np.int8)  # (steps,)
    for t in tqdm(range(steps), desc="steps", file=sys.stderr, disable=not progress):
        out[t] = x & 1
        x = ((x << 1) | w[t % len(w)]) ^ (x | (x >> 1))
    return out


def last_colors(column: np.ndarray, q: int) -> list[tuple[int, int, int, int]]:
    """For every phase of 1 0^q: (phase, the number of steps at that phase with cell 1 black, the last step with cell 1
    white, the last step with cell 1 black), -1 for a color that never occurs."""
    # column: (steps,)
    n = q + 1
    rows = []
    for phase in range(n):
        times = np.arange(phase, len(column), n)  # (m,)
        vals = column[times]  # (m,)
        white = times[vals == 0]
        black = times[vals == 1]
        rows.append((phase, int(vals.sum()), int(white[-1]) if len(white) else -1, int(black[-1]) if len(black) else -1))
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--limit", type=int, help="q: the limit sets of the strips under 1 0^q")
    parser.add_argument("--widths", type=str, default="12,14,16", help="strip widths K, comma separated")
    parser.add_argument("--white", type=int, help="q: cell 1 of the white right half beside 1 0^q")
    parser.add_argument("--steps", type=int, default=100_000, help="steps of the white right half")
    args = parser.parse_args()
    if args.limit is not None:
        q = args.limit
        for K in (int(k) for k in args.widths.split(",")):
            S, sizes = limit_set(q, K)
            print(f"q = {q}, K = {K}: stable after {len(sizes) - 1} periods with {sizes[-1]} strips; "
                  f"white phases with both colors at cell 1: {unforced(q, K, S)}")
    if args.white is not None:
        q = args.white
        column = driven_column(0, q, args.steps, progress=True)
        print(f"white right half beside 1 0^{q}, {args.steps} steps: phase, black steps, last white, last black")
        for phase, black, last_white, last_black in last_colors(column, q):
            print(f"{phase:2d} {black:8d} {last_white:9d} {last_black:9d}")


if __name__ == "__main__":
    main()
