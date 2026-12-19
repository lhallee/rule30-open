"""The tree of column walks of the right-edge map from its branch state, by a C program, for periods up to 512.

`computations/light_return_words.py` defines the tree T_L of walks of cyclic words from the branch state (P, P) and
counts it in Python to L = 64; the right-edge map Phi(y) = y xor (2y or 4y) has no periodic point of period dividing L
other than 0 and the shifts of +-1/3 exactly when T_L is finite, and its depth is the transient T_k of
`computations/edge_periodic_points.py` for L = 2^k. `computations/edge_tree.c` walks the same tree depth first on words
of up to eight 64-bit limbs, which reaches L = 128: 71,690,879 nodes, depth 2,032. With `orbit` it walks one path of
each orbit of the even time rotations, which map the tree to itself, and weights it by the size of its orbit; the
counts are the same (the tests compare the two), and at L = 128 it visits 1,121,550 paths instead of 71,690,879.

* `tree`: (nodes, leaves, depth) of T_L, or of its first levels with a depth limit, from the C program.
* `fertility`: the counts of Lemma 3 of `light_return_words` over T_L: inner nodes, those whose second word has odd
  weight, and violations.
* `visits`: the number of paths the walk visits, one per orbit with `orbit`.
* `deepest_walk`: the words W_2, W_3, ... of one deepest walk, with (W_1, W_2) = (P, P).
* `deepest_within`: the same for the part of the tree that the walk visits within a budget of paths, for trees too
  large to finish: T_256 is one, and its walk by orbits reaches depth 5,369 within 10^6 paths, 55,609 within 10^8 and
  80,191 within 10^9, far beyond the depth 2,032 of T_128.
* `walk_point`: the odd y modulo 2^n that the walk W_0 = 1...1, W_1 = P, W_2, ..., W_(n-1) spells, and whether
  Phi^L(y) = y modulo 2^n with bit e of Phi^t(y) equal to W_e(t), checked by applying Phi (independent of the tree).

    python -m computations.edge_tree --periods 2,4,8,16,32,64,128   # the trees to L = 128: a few seconds
    python -m computations.edge_tree --walk 128                      # the deepest walk of T_128, checked by Phi
    python -m computations.edge_tree --periods 128 --orbit           # the same tree by orbits: under a second
    python -m computations.edge_tree --walk 256 --orbit --budget 1000000000   # T_256 within 10^9 paths: about 40 s
"""

from __future__ import annotations

import argparse
import subprocess
import sys

from functools import cache
from pathlib import Path

import numpy as np

from tqdm.auto import tqdm


@cache
def _binary() -> Path:
    """computations/edge_tree.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("edge_tree", ("-O2", "-w"))


@cache
def _run(L: int, limit: int, walk: bool, orbit: bool, budget: int = 0) -> tuple[str, ...]:
    """The output lines of the C program; with budget > 0 it stops after visiting that many paths."""
    args = [str(_binary()), str(L), str(limit)] + (["walk"] if walk else []) + (["orbit"] if orbit else [])
    args += [f"budget={budget}"] if budget else []
    run = subprocess.run(args, stdout=subprocess.PIPE, text=True, check=True)
    return tuple(run.stdout.split("\n"))


def tree(L: int, limit: int = -1, orbit: bool = False) -> tuple[int, int, int]:
    """(nodes, leaves, depth) of the tree from (P, P) on words of length L; with limit >= 0 only its levels 0..limit."""
    fields = _run(L, limit, False, orbit)[0].split()
    return int(fields[1]), int(fields[3]), int(fields[5])


def fertility(L: int, orbit: bool = False) -> tuple[int, int, int]:
    """(inner nodes, inner nodes (u, v) with |v| odd, inner nodes violating Lemma 3) of the whole tree, as
    `light_return_words.fertility_counts` gives them."""
    fields = _run(L, -1, False, orbit)[0].split()
    return int(fields[7]), int(fields[9]), int(fields[11])


def visits(L: int, limit: int = -1, orbit: bool = False) -> int:
    """The number of paths the C program visits: every node of the tree, or one path of each orbit with `orbit`."""
    return int(_run(L, limit, False, orbit)[0].split()[13])


def deepest_walk(L: int, orbit: bool = False) -> list[int]:
    """The words W_2, W_3, ..., W_(2 + depth) of one deepest walk of the tree, bit t of a word being time t."""
    lines = _run(L, -1, True, orbit)
    return [int(line, 16) for line in lines[1:] if line]


def deepest_within(L: int, budget: int, orbit: bool = True) -> tuple[bool, list[int]]:
    """(stopped, words) after a walk of at most `budget` paths: whether the budget stopped the walk before the tree was
    complete, and the words W_2, W_3, ... of the first walk of the largest depth reached."""
    lines = _run(L, -1, True, orbit, budget)
    return lines[0].split()[15] == "1", [int(line, 16) for line in lines[1:] if line]


def alternating(L: int) -> int:
    """The word P = 0101... of length L (P(t) = t mod 2)."""
    return sum(1 << t for t in range(1, L, 2))


def walk_point(L: int, words: list[int]) -> tuple[int, int, bool]:
    """(y, n, ok) for the walk W_0 = 1...1, W_1 = P, then `words` (W_2 first): y has bit e equal to W_e(0), n is the
    number of words, and ok says that bit e of Phi^t(y) is W_e(t) for every e < n and t < L and that Phi^L(y) = y
    modulo 2^n, by applying Phi to y."""
    full = (1 << L) - 1
    column = [full, alternating(L)] + words
    n = len(column)
    width = (L + 7) // 8
    raw = np.frombuffer(b"".join(w.to_bytes(width, "little") for w in column), dtype=np.uint8)
    bits = np.unpackbits(raw.reshape(n, width), axis=1, bitorder="little")  # (n, 8 * width): bit e, t is W_e(t)
    rows = [int.from_bytes(np.packbits(bits[:, t], bitorder="little").tobytes(), "little") for t in range(L)]
    y = rows[0]  # bit e of rows[t] is W_e(t)
    mask = (1 << n) - 1
    z = y
    for t in range(L):
        if z != rows[t]:
            return y, n, False
        z = (z ^ ((z << 1) | (z << 2))) & mask
    return y, n, z == y


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--periods", type=str, default="", help="comma-separated word lengths L, at most 512")
    parser.add_argument("--walk", type=int, default=0, help="print and check the deepest walk for this L")
    parser.add_argument("--orbit", action="store_true", help="walk one path of each orbit of the even rotations")
    parser.add_argument("--budget", type=int, default=0, help="with --walk and --orbit: stop after this many paths")
    args = parser.parse_args()
    for L in tqdm([int(x) for x in args.periods.split(",") if x], desc="periods", file=sys.stderr):
        nodes, leaves, depth = tree(L, orbit=args.orbit)
        inner, odd, bad = fertility(L, orbit=args.orbit)
        tqdm.write(f"L = {L}: nodes {nodes:,}, leaves {leaves:,}, depth {depth:,}; inner nodes {inner:,}, "
                   f"with |v| odd {odd:,}, violations of Lemma 3 {bad}; paths visited {visits(L, orbit=args.orbit):,}")
    if args.walk and args.budget:
        stopped, words = deepest_within(args.walk, args.budget, orbit=args.orbit)
        y, n, ok = walk_point(args.walk, words)
        print(f"L = {args.walk}: within {args.budget:,} paths the walk {'stopped' if stopped else 'completed the tree'}"
              f"; its first walk of the largest depth has {len(words) - 1:,} edges from (P, P); the odd y it spells "
              f"modulo 2^{n:,} (y = {y % 8} modulo 8) has Phi^{args.walk}(y) = y modulo 2^{n:,} with every bit as the "
              f"walk says: {ok}")
    elif args.walk:
        words = deepest_walk(args.walk, orbit=args.orbit)
        y, n, ok = walk_point(args.walk, words)
        print(f"L = {args.walk}: deepest walk of {len(words) - 1} edges from (P, P); the odd y it spells modulo 2^{n} "
              f"has Phi^{args.walk}(y) = y modulo 2^{n} with every bit as the walk says: {ok}")
        last = (words[-2] if len(words) > 1 else alternating(args.walk)) | words[-1]
        print(f"the walk ends at a state whose right side has odd weight: {bin(last).count('1') % 2 == 1}")


if __name__ == "__main__":
    main()
