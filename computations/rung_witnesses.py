"""The first two rungs of one-tape time for the center column on long ranges: the least witnesses of the first rung on
both sides of the binomial transform, and the dyadic rays of the second rung, which the restricted-models entry and
`BinomialDuality` quote.

The first rung at level k asks for an m >= 2^(k-1) with c(m) != c(m + 2^k); `rung_table` gives, for each k, the offset
m - 2^(k-1) of the least one, and the offset of the least n >= 2^k with gamma(n + 2^(k-1)) != gamma(n), where gamma is
the binomial transform of c (`binomial_duality.rung_offset`), which `center_binomial_firstMismatch_iff` of
`BinomialDuality.lean` proves equal. The second rung asks that every ray {m >= 2^(k-1) : m = r mod 2^k} hold both
colors; `ray_table` counts, for each k, the rays that do within the cells computed
(`restricted_models.ray_flip_depths`), and `second_rung_range` gives the largest K with every ray of every level
k <= K two-colored, so that every machine computing c takes at least floor(log2 n) + 2 steps on every 1 <= n < 2^K.

The cells come from `computations/center_cells.c` (`center_cells`), a bit-sliced simulation of the past light cone of
the last cell, about N^2 / 128 word operations for N cells.

    python -m computations.rung_witnesses                        # 3 * 2^16 + 64 cells, k <= 17 (seconds)
    python -m computations.rung_witnesses --max-k 23 --keep c.bin   # 3 * 2^22 + 64 cells, about 20 minutes
    python -m computations.rung_witnesses --max-k 23 --load c.bin   # the same from the kept cells (seconds)
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
import time
import numpy as np

from functools import cache
from pathlib import Path
from tqdm.auto import tqdm

from computations.binomial_duality import binomial_transform, rung_offset
from computations.restricted_models import ray_flip_depths


@cache
def _binary() -> Path:
    """computations/center_cells.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("center_cells", ("-O3", "-march=native", "-w"))


def read_cells(path: Path | str, n: int) -> np.ndarray:
    """The first n cells of a file of `center_cells`: cell t is bit t % 8 of byte t / 8."""
    raw = np.fromfile(path, dtype=np.uint8, count=(n + 7) // 8)  # ((n + 7) / 8,)
    assert raw.size == (n + 7) // 8, f"{path} holds fewer than {n} cells"
    return np.unpackbits(raw, bitorder="little")[:n]  # (n,)


def center_cells(n: int, keep: Path | str | None = None, progress: bool = False) -> np.ndarray:
    """The first n cells of the center column of the single black cell, by the C program; `keep` names a file that
    keeps them, else a temporary file is used and removed."""
    if keep is None:
        handle, name = tempfile.mkstemp(suffix=".bin")
        os.close(handle)
    else:
        name = str(keep)
    try:
        command = [str(_binary()), str(n), name]
        proc = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
        assert proc.stdout is not None
        bar = tqdm(total=1000, desc=f"{n} cells", file=sys.stderr, disable=not progress, leave=False)
        for line in proc.stdout:
            fields = line.split()
            if fields and fields[0] == "P":
                bar.update(int(fields[1]) - bar.n)
        bar.close()
        if proc.wait() != 0:
            raise subprocess.CalledProcessError(proc.returncode, command)
        return read_cells(name, n)  # (n,)
    finally:
        if keep is None:
            os.unlink(name)


def cells_needed(max_k: int) -> int:
    """The cells that hold a witness of the first rung at every k <= max_k when the offsets stay below 64."""
    return 3 * 2 ** (max_k - 1) + 64


def rung_table(column: np.ndarray, max_k: int) -> list[tuple[int, int | None, int | None]]:
    """For k = 1 .. max_k, the triple (k, least offset on the side of c, least offset on the side of gamma), None where
    the data hold no witness; gamma(n) reads c(t) for t <= n only, so it is exact on the cells given."""
    # column: (N,)
    gamma = binomial_transform(column)  # (N,)
    return [(k, *rung_offset(column, gamma, k)) for k in range(1, max_k + 1)]


def ray_table(column: np.ndarray, max_k: int) -> list[tuple[int, int, int, int]]:
    """For k = 1 .. max_k, the tuple (k, elements of each ray in the data, rays with both colors among the 2^k,
    deepest first color change over the rays that change, -1 if none)."""
    # column: (N,)
    out = []
    for k, flipping, deepest in ray_flip_depths(max_k, column):
        elements = (len(column) - 2 ** (k - 1)) // 2**k
        out.append((k, elements, flipping, deepest))
    return out


def second_rung_range(rays: list[tuple[int, int, int, int]]) -> int:
    """The largest K such that every ray of every level k <= K holds both colors: every machine computing c then takes
    at least floor(log2 n) + 2 steps on every 1 <= n < 2^K."""
    top = 0
    for k, _, flipping, _ in rays:
        if flipping != 2**k:
            break
        top = k
    return top


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--max-k", type=int, default=17, help="the largest level k")
    parser.add_argument("--cells", type=int, default=0, help="cells to compute (default: 3 * 2^(max_k - 1) + 64)")
    parser.add_argument("--keep", type=str, default=None, help="keep the computed cells in this file")
    parser.add_argument("--load", type=str, default=None, help="read the cells from this file instead")
    args = parser.parse_args()

    n = args.cells or cells_needed(args.max_k)
    started = time.time()
    column = read_cells(args.load, n) if args.load else center_cells(n, args.keep, progress=True)  # (n,)
    print(f"{n} center cells, {int(column.sum())} black ({time.time() - started:.1f} s)")

    rungs = rung_table(column, args.max_k)
    print(f"1. least witness offsets of the first rung, k = 1 .. {args.max_k}: c side, then gamma side")
    print("   c:     " + " ".join(str(c) for _, c, _ in rungs))
    print("   gamma: " + " ".join(str(g) for _, _, g in rungs))
    print(f"   the two sides agree at every k: {all(c == g for _, c, g in rungs)};"
          f" a witness at every k: {all(c is not None for _, c, _ in rungs)}")

    rays = ray_table(column, args.max_k)
    print("2. dyadic rays: elements per ray, rays with both colors, deepest first change")
    for k, elements, flipping, deepest in rays:
        print(f"   k = {k:2d}: {elements} elements, {flipping} of {2**k} rays with both colors"
              + (f", deepest first change at element {deepest}" if flipping == 2**k else ""))
    top = second_rung_range(rays)
    print(f"   every ray of every level k <= {top} holds both colors: every machine computing c takes at least"
          f" floor(log2 n) + 2 steps on every 1 <= n < 2^{top}")


if __name__ == "__main__":
    main()
