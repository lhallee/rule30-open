"""The cycles of Rule 30 on rings in the frame that moves one cell per step, and the cycles of the column graph G_L.

On a ring of P cells the map H(u)_e = u_e xor (u_(e-1) or u_(e-2)), indices mod P, is Rule 30 seen from a frame that
moves one cell per step; it is also the right-edge map Phi(y) = y xor (2y or 4y) read on bits of a 2-adic integer that
repeat with period P. A cycle of H of length dividing L, read along the diagonals, is a cycle of P states of the column
graph G_L of `computations/edge_periodic_points.py` (`negative-results/frames/edge-periodic-classification.md`), and
every cycle of G_L arises so.

* `ring_cycles(P)`: the lengths of the cycles of H on P cells, with the number of cycles of each length, by
  `computations/ring_cycles.c`, which walks every word of the ring.
* `power_cycles(P)`: the cycles of power-of-two length, as (length, least word), the word a string with cell 0 first.
* `step(u, P)`: H on a word given as a string.
* `column_cycles(L)`: the cycles of G_L, as lists of states, for L <= 16, by `computations/column_cycles.c`, which
  keeps the states on walks infinite both ways among the 3^L + 1 states that have a predecessor, and then the strongly
  connected components of those states, in Python.

    python -m computations.ring_cycles --max 22      # rings of 1 to 22 cells: under a second
    python -m computations.ring_cycles --max 29      # to 29 cells: about half a minute and 2 GB of memory
    python -m computations.ring_cycles --columns 16  # the cycles of G_2 to G_16: about 10 s and 0.8 GB of memory
"""

from __future__ import annotations

import argparse
import subprocess

from functools import cache
from pathlib import Path

from tqdm.auto import tqdm


@cache
def _binary() -> Path:
    """computations/ring_cycles.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("ring_cycles", ("-O2",))


@cache
def _columns_binary() -> Path:
    """computations/column_cycles.c, compiled once and kept for later processes."""
    from computations.c_programs import compiled
    return compiled("column_cycles", ("-O2",))


@cache
def _run(P: int) -> tuple[str, ...]:
    """The output lines of the C program for one ring size."""
    run = subprocess.run([str(_binary()), str(P), str(P)], stdout=subprocess.PIPE, text=True, check=True)
    return tuple(line for line in run.stdout.split("\n") if line)


def ring_cycles(P: int) -> dict[int, int]:
    """The lengths of the cycles of H on a ring of P cells, each with the number of cycles of that length."""
    fields = _run(P)[-1].split()
    assert fields[0] == "P" and int(fields[1]) == P and fields[2] == "cycles" and fields[4] == "lengths"
    counts: dict[int, int] = {}
    for item in fields[5:]:
        length, count = item.split("x")
        counts[int(length)] = int(count)
    assert sum(counts.values()) == int(fields[3])
    return counts


def power_cycles(P: int) -> list[tuple[int, str]]:
    """The cycles of H on P cells whose length is a power of two, as (length, least word with cell 0 first), in the
    order of their least words read as integers."""
    found = []
    for line in _run(P)[:-1]:
        fields = line.split()
        assert fields[0] == "P" and int(fields[1]) == P and fields[2] == "power"
        found.append((int(fields[3]), fields[4]))
    return sorted(found, key=lambda item: int(item[1][::-1], 2))


def step(u: str, P: int) -> str:
    """H on a word of P cells given as a string, cell 0 first."""
    assert len(u) == P
    bits = [int(b) for b in u]
    return "".join(str(bits[e] ^ (bits[(e - 1) % P] | bits[(e - 2) % P])) for e in range(P))


State = tuple[int, int]  # (v, w), bit t of a word is time t


def column_core(L: int) -> set[State]:
    """The states of G_L on walks infinite both ways, from the C program."""
    run = subprocess.run([str(_columns_binary()), str(L)], stdout=subprocess.PIPE, text=True, check=True)
    lines = run.stdout.split("\n")
    assert lines[0] == f"L {L} core {len(lines) - 2}" and lines[-1] == ""
    return {(int(v), int(w)) for _, v, w in (line.split() for line in lines[1:-1])}


def successors(state: State, L: int) -> list[State]:
    """The two successors (w, x) and (w, not x) of (v, w) in G_L, or none when v or w has odd weight."""
    v, w = state
    g = v | w
    if bin(g).count("1") % 2:
        return []
    x, bit = 0, 0
    for t in range(L - 1):
        bit ^= (g >> t) & 1
        x |= bit << (t + 1)
    return [(w, x), (w, x ^ ((1 << L) - 1))]


def components(states: set[State], L: int) -> list[list[State]]:
    """The strongly connected components of G_L restricted to `states` that hold a cycle, by Tarjan's algorithm."""
    edges = {s: [t for t in successors(s, L) if t in states] for s in states}
    index: dict[State, int] = {}
    low: dict[State, int] = {}
    on_stack: set[State] = set()
    stack: list[State] = []
    found = []
    for root in sorted(states):
        if root in index:
            continue
        index[root] = low[root] = len(index)
        stack.append(root)
        on_stack.add(root)
        work = [(root, iter(edges[root]))]
        while work:
            node, it = work[-1]
            for child in it:
                if child not in index:
                    index[child] = low[child] = len(index)
                    stack.append(child)
                    on_stack.add(child)
                    work.append((child, iter(edges[child])))
                    break
                if child in on_stack:
                    low[node] = min(low[node], index[child])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[node])
                if low[node] == index[node]:
                    part = []
                    while True:
                        top = stack.pop()
                        on_stack.discard(top)
                        part.append(top)
                        if top == node:
                            break
                    if len(part) > 1 or part[0] in edges[part[0]]:
                        found.append(sorted(part))
    return sorted(found, key=lambda part: (len(part), part))


def column_cycles(L: int) -> list[list[State]]:
    """The strongly connected components of G_L that hold a cycle, each as its sorted states, smallest first."""
    return components(column_core(L), L)


def time_period(word: int, L: int) -> int:
    """The least period of an L-bit cyclic word."""
    return min(p for p in range(1, L + 1) if L % p == 0 and word == ((word >> p) | (word << (L - p))) & ((1 << L) - 1))


def primitive(word: str) -> bool:
    """Whether the word has least rotation period equal to its length."""
    P = len(word)
    return all(word != word[d:] + word[:d] for d in range(1, P) if P % d == 0)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--max", type=int, default=22, help="the largest ring, at most 31 (memory 2^P * 4 bytes)")
    parser.add_argument("--columns", type=int, default=0, help="list the cycles of G_L for L = 2, 4, ... up to this")
    args = parser.parse_args()
    if args.columns:
        L = 2
        while L <= args.columns:
            parts = column_cycles(L)
            tqdm.write(f"G_{L}: {len(column_core(L))} states on walks infinite both ways; {len(parts)} components "
                       f"with a cycle, of {[len(part) for part in parts]} states, their words of least period "
                       f"{[sorted({time_period(w, L) for state in part for w in state}) for part in parts]}")
            L *= 2
        return
    for P in tqdm(range(1, args.max + 1), desc="rings"):
        counts = ring_cycles(P)
        powers = power_cycles(P)
        own = [(length, word) for length, word in powers if primitive(word)]
        tqdm.write(f"P = {P:2d}: {sum(counts.values()):6,} cycles, lengths {sorted(counts)}; power-of-two cycles "
                   f"{[(length, word) for length, word in powers]}; of least period {P}: {own}")


if __name__ == "__main__":
    main()
