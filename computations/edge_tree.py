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
* `walk_in_tasks`: the walk by orbits split among threads with OpenMP tasks by the C program
  `computations/edge_tree_tasks.c`, with the counts of `tree` and `visits` when it completes (the tests compare them),
  and lower bounds for them when a time limit stops it first. On four threads, T_256 stopped after 7 h 45 min at
  1.23 * 10^12 paths, standing for 1.57 * 10^14 nodes, and depth 4,200,755.
* `walk_point`: the odd y modulo 2^n that the walk W_0 = 1...1, W_1 = P, W_2, ..., W_(n-1) spells, and whether
  Phi^L(y) = y modulo 2^n with bit e of Phi^t(y) equal to W_e(t), checked by applying Phi (independent of the tree).
* `doubling_subtrees`: the subtrees of T_L that start at a period doubling (a word that is not L/2-periodic under a
  state whose two words are), with their sizes, depths and numbers of roots; with T_(L/2) they make up T_L.
* `critical_tail`, `critical_tail_exact`: P(size >= s) for a critical binary Galton-Watson tree, in which each node has
  two children or none with probability 1/2: about sqrt(2 / (pi s)), and exactly from the Catalan numbers.
* `predicted_size`: a quantile of the size of T_(2L) if its doubling subtrees, one per orbit, were independent critical
  binary Galton-Watson trees (a heuristic): T_L plus L times the sum over the 2 leaves(T_L) / L orbits, whose sum of
  n sizes is about n^2 times a Levy variable of scale 1 (the stable law of index 1/2).
* `predicted_tail`: the chance under the same heuristic that T_(2L) has at least a given number of nodes.

    python -m computations.edge_tree --periods 2,4,8,16,32,64,128   # the trees to L = 128: a few seconds
    python -m computations.edge_tree --walk 128                      # the deepest walk of T_128, checked by Phi
    python -m computations.edge_tree --periods 128 --orbit           # the same tree by orbits: under a second
    python -m computations.edge_tree --walk 256 --orbit --budget 1000000000   # T_256 within 10^9 paths: about 40 s
    python -m computations.edge_tree --doublings 32,64,128          # doubling subtrees against the model: under a second
    python -m computations.edge_tree --tasks 256 --seconds 3600 --report 10000000000   # T_256 in threads: an hour
"""

from __future__ import annotations

import argparse
import math
import os
import subprocess
import sys

from functools import cache
from pathlib import Path
from typing import NamedTuple

import numpy as np

from tqdm.auto import tqdm


@cache
def _binary() -> Path:
    """computations/edge_tree.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("edge_tree", ("-O2", "-w"))


@cache
def _run(L: int, limit: int, walk: bool, orbit: bool, budget: int = 0, doublings: bool = False) -> tuple[str, ...]:
    """The output lines of the C program; with budget > 0 it stops after visiting that many paths."""
    args = [str(_binary()), str(L), str(limit)] + (["walk"] if walk else []) + (["orbit"] if orbit else [])
    args += [f"budget={budget}"] if budget else []
    args += ["doublings"] if doublings else []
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


@cache
def _tasks_binary() -> Path:
    """computations/edge_tree_tasks.c, compiled once with OpenMP and kept for later processes."""
    from computations.c_programs import compiled
    return compiled("edge_tree_tasks", ("-O2", "-fopenmp", "-w"))


class TaskWalk(NamedTuple):
    """The counts of a walk by orbits in threads: those of the whole tree when `stopped` is false, else lower bounds."""

    nodes: int
    leaves: int
    depth: int
    visited: int
    stopped: bool
    seconds: float


def walk_in_tasks(L: int, split: int = 1 << 22, seconds: float = 0, threads: int = 0, report: int = 0) -> TaskWalk:
    """The walk of T_L by orbits, split among threads with OpenMP tasks: a task gives away the shallowest second child
    waiting on its stack after every `split` paths it visits. It stops after about `seconds` seconds when that is
    positive; `threads` = 0 leaves the number of threads to OpenMP; with `report` > 0 the counts so far go to stderr
    after about every `report` paths."""
    args = [str(_tasks_binary()), str(L), f"split={split}"]
    args += [f"seconds={seconds}"] if seconds else []
    args += [f"report={report}"] if report else []
    env = {**os.environ, "OMP_NUM_THREADS": str(threads)} if threads else None
    fields = subprocess.run(args, stdout=subprocess.PIPE, text=True, check=True, env=env).stdout.split()
    value = dict(zip(fields[::2], fields[1::2]))
    return TaskWalk(int(value["nodes"]), int(value["leaves"]), int(value["depth"]), int(value["visited"]),
                    value["stopped"] == "1", float(value["seconds"]))


def alternating(L: int) -> int:
    """The word P = 0101... of length L (P(t) = t mod 2)."""
    return sum(1 << t for t in range(1, L, 2))


def doubling_subtrees(L: int, orbit: bool = True) -> list[tuple[int, int, int]]:
    """(size, depth, roots) for the subtrees of T_L, L divisible by 4, that start at a period doubling: the nodes whose
    word is not L/2-periodic while both words of the parent are. One entry stands for `roots` such subtrees, an orbit
    of the even rotations with `orbit`, a single one without."""
    lines = _run(L, -1, False, orbit, 0, True)
    return [(int(f[1]), int(f[2]), int(f[3])) for f in (line.split() for line in lines) if f and f[0] == "D"]


def critical_tail(s: float) -> float:
    """About P(size >= s) for a critical binary Galton-Watson tree, each node with two children or none with
    probability 1/2: sqrt(2 / (pi s)) for large s."""
    return math.sqrt(2 / (math.pi * s))


def critical_tail_exact(s: int) -> float:
    """P(size >= s) exactly for the same tree: its size is 2k + 1 with probability C_k / 2^(2k + 1), C_k the k-th
    Catalan number."""
    total, term = 0.0, 0.5  # term = C_k / 2^(2k + 1), from k = 0; the sizes 2k + 1 < s are those with k < s // 2
    for k in range(s // 2):
        total += term
        term *= 2 * (2 * k + 1) / (k + 2) / 4  # C_(k+1) = C_k 2 (2k + 1) / (k + 2)
    return 1.0 - total


def levy_quantile(q: float) -> float:
    """The q-quantile of the Levy law of scale 1, whose distribution function is erfc(1 / sqrt(2 y))."""
    lo, hi = 0.0, 10.0  # bisection on z = 1 / sqrt(2 y), where erfc(z) = q and erfc decreases
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if math.erfc(mid) > q else (lo, mid)
    return 1 / (2 * lo * lo)


def predicted_size(L: int, q: float) -> float:
    """The q-quantile of the size of T_(2L) under the heuristic of independent critical binary subtrees: T_L, copied,
    plus L times the sum of the sizes of the 2 leaves(T_L) / L orbits of doubling subtrees. A sum of n independent
    sizes with tail sqrt(2 / (pi s)) is about n^2 Y with Y of the Levy law of scale 1."""
    nodes, leaves, _ = tree(L, orbit=True)
    n = 2 * leaves / L
    return nodes + L * n * n * levy_quantile(q)


def predicted_tail(L: int, size: float) -> float:
    """The chance, under the heuristic of `predicted_size`, that T_(2L) has at least `size` nodes: P(Y >= y) =
    erf(1 / sqrt(2 y)) for the Levy variable Y and the y that gives `size`."""
    nodes, leaves, _ = tree(L, orbit=True)
    n = 2 * leaves / L
    y = (size - nodes) / (L * n * n)
    return 1.0 if y <= 0 else math.erf(1 / math.sqrt(2 * y))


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
    parser.add_argument("--doublings", type=str, default="", help="comma-separated L: doubling subtrees and the model")
    parser.add_argument("--tasks", type=int, default=0, help="walk the tree of this L by orbits in OpenMP threads")
    parser.add_argument("--seconds", type=float, default=0, help="with --tasks: stop after about this many seconds")
    parser.add_argument("--report", type=int, default=0, help="with --tasks: print the counts after every N paths")
    args = parser.parse_args()
    if args.tasks:
        run = walk_in_tasks(args.tasks, seconds=args.seconds, report=args.report)
        state = f"stopped after {run.seconds:,.0f} s" if run.stopped else f"complete in {run.seconds:,.0f} s"
        print(f"L = {args.tasks}: the walk by orbits in threads, {state}, visited {run.visited:,} paths, which stand "
              f"for {run.nodes:,} nodes and {run.leaves:,} leaves, and reached depth {run.depth:,}"
              + ("; these are lower bounds for the tree" if run.stopped else ""))
        if run.stopped and args.tasks % 4 == 0 and args.tasks <= 256:
            half = args.tasks // 2
            print(f"  heuristic chance that T_{args.tasks} has at least {run.nodes:.3e} nodes: "
                  f"{predicted_tail(half, run.nodes):.3f}; at least four times as many: "
                  f"{predicted_tail(half, 4 * run.nodes):.3f}")
    for L in [int(x) for x in args.doublings.split(",") if x]:
        subtrees = doubling_subtrees(L)
        roots = sum(m for _, _, m in subtrees)
        largest = max(subtrees)
        print(f"L = {L}: {roots:,} doubling subtrees in {len(subtrees):,} orbits, {sum(z * m for z, _, m in subtrees):,} "
              f"nodes in all; the largest has {largest[0]:,} nodes and depth {largest[1]:,}")
        for s in (11, 101, 1001, 10001, 100001):
            share = sum(m for z, _, m in subtrees if z >= s) / roots
            print(f"  share of size >= {s:>7,}: {share:.4f}, times sqrt(s) {share * math.sqrt(s):.3f}; critical binary "
                  f"tree {critical_tail_exact(s):.4f}, times sqrt(s) {critical_tail_exact(s) * math.sqrt(s):.3f}")
        low, mid, high = (predicted_size(L, q) for q in (0.25, 0.5, 0.75))
        print(f"  heuristic size of T_{2 * L}: quartiles {low:.2e}, {mid:.2e}, {high:.2e} nodes")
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
