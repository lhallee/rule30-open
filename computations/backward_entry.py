"""Small finite right halves that enter a trap for a block, found backward from the trap's states, and the half of 25
cells that `Rule30Open.Columns.SmallHalf001` follows into `trap001fifteen`, away from the kit's trap `t001`.

A right half is cells 1, 2, ... beside the center, which the block drives: label l of a trap reads the block at phase l
modulo its period, and a half driven from phase φ is in the trap at step s when its first K cells are a state whose
label reads phase s + φ. A finite half with last black cell m >= 1 has at most one finite predecessor, with last black
cell m - 1, whose cells follow from the top by left-permutivity; it is one when the center it needs is the block's cell
at the phase before. Taking finite predecessors from a half, as long as there is one, ends at a half with none, its
start. `computations/backward_entry.c` does so from every state of the trap with every tail below 2^T beyond its window
(`search`): each start is a finite half that is in the trap after the steps back to it, and every finite half that is in
the trap at some step s with its last black cell plus s at most K + T is passed on the way, so the least last black cell
over the starts is the least over those halves. `first_entry` runs a half forward with Python integers and gives the
first step at which it is in a trap; `first_entries` does so for the four traps for 001 of `Rule30Open.Columns.Traps001`
in one run. For a trap for 001, `free_word` reads from its table of cell 1 the word that cell 1 of a half in it repeats
at the steps of phase 1, and `phase_zero` steps a half until its drive is at phase 0.

With T = 20 the least last black cell of a start for `trap001fifteen` is 25: no finite half whose last black cell
m is below 25 is in the trap at a step s with m + s <= 72, and one half of 25 cells is, 1000011000110001111101111 from
phase 1 (cell 1 first). At step 0 it is in none of the four traps; it enters `trap001fifteen` at step 31, where its
first 52 cells are state 85, and none of the other three within 20,000 steps. Two steps on it is a half of 27 cells
driven from phase 0. Cell 1 at the steps of phase 1 repeats 00011 in `trap001fifteen` and 0000011 in `t001`, up to
rotation.

    python -m computations.backward_entry --trap trap001fifteen --tail 20 --threads 2   # half of 25 cells, 25 to 80 s
    python -m computations.backward_entry --trap trap001fifteen --tail 12   # the same, shorter tails, 1 to 3 s
"""

from __future__ import annotations

import argparse
import functools
import subprocess
import sys

from pathlib import Path
from typing import TypedDict

from tqdm.auto import tqdm

from computations.lock_chain import TrapTables, traps001_tables


class Start(TypedDict):
    """A state of the trap with a tail beyond its window, and its start: the half with no finite predecessor at which
    finite predecessors taken from the state and tail end. It holds the start's last black cell, its drive phase, the
    steps from it to the state, the index of the state, the tail, and the start's cells as bits (bit i is cell i + 1).
    A half that is in the trap at several steps within the search is the start of several states and tails."""

    last: int
    phase: int
    steps: int
    state: int
    tail: int
    half: int


class Search(TypedDict):
    """The backward search (`search`): the least last black cell over the starts, the states and tails whose start has
    it, and the number of states and tails by the last black cell of their start."""

    least: int
    starts: list[Start]
    counts: dict[int, int]


@functools.cache
def _binary() -> Path:
    """computations/backward_entry.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("backward_entry", ("-O3", "-fopenmp", "-w"))


def trap_input(t: TrapTables) -> str:
    """The trap's states as the C program reads them: the window width and the number of states, then each state's
    label and window in hex (bit i is cell i + 1)."""
    lines = [f"{t['cells']} {len(t['states'])}"] + [f"{label} {window:x}" for label, window in t["states"]]
    return "\n".join(lines) + "\n"


def search(t: TrapTables, tail: int, threads: int = 2, progress: bool = False) -> Search:
    """Finite predecessors taken back from every state of the trap with every tail below 2^tail beyond its window, by
    computations/backward_entry.c on `threads` threads: the least last black cell of their starts, the states
    and tails whose start has it (each with the start, its phase and the steps), and the number of states and tails by
    the last black cell of their start."""
    command = [str(_binary()), t["word"], str(tail), str(threads)]
    proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    assert proc.stdin is not None and proc.stdout is not None
    proc.stdin.write(trap_input(t))
    proc.stdin.close()
    bar = tqdm(total=len(t["states"]), desc=f"states, tails < 2^{tail}", file=sys.stderr, disable=not progress,
               leave=False)
    starts: list[Start] = []
    counts: dict[int, int] = {}
    least = -1
    for line in proc.stdout:
        kind, *fields = line.split()
        if kind == "P":
            bar.update(int(fields[0]) - bar.n)
        elif kind == "S":
            last, phase, steps, state, tau = (int(f) for f in fields[:5])
            cells = fields[5] if last else ""
            starts.append({"last": last, "phase": phase, "steps": steps, "state": state, "tail": tau,
                           "half": sum(int(c) << i for i, c in enumerate(cells))})
        elif kind == "H":
            counts[int(fields[0])] = int(fields[1])
        elif kind == "B":
            least = int(fields[0])
    bar.close()
    if proc.wait() != 0:
        raise subprocess.CalledProcessError(proc.returncode, command)
    if len(starts) != counts.get(least, 0):  # the C program keeps at most 256 states and tails at the least
        raise ValueError(f"{counts.get(least, 0)} states and tails at the least, {len(starts)} listed")
    starts.sort(key=lambda r: (r["half"], r["phase"], r["steps"], r["state"], r["tail"]))
    return {"least": least, "starts": starts, "counts": counts}


def step_half(word: str, phase: int, row: int) -> int:
    """One step of a finite right half (bit i is cell i + 1) whose center is the block's cell at `phase`."""
    full = int(word[phase % len(word)]) | row << 1  # bit 0 the center, bit j cell j
    return ((full << 1) ^ (full | (full >> 1))) >> 1


def first_entry(t: TrapTables, half: int, phase: int, steps: int) -> tuple[int, int] | None:
    """The first step s <= `steps` at which the half, driven by the trap's block from `phase`, is in the trap, and the
    least index of a state whose window is its first cells and whose label reads phase s + `phase`; None if there is
    none."""
    period, mask = len(t["word"]), (1 << t["cells"]) - 1
    where: dict[tuple[int, int], int] = {}
    for i, (label, window) in enumerate(t["states"]):
        where.setdefault((label % period, window), i)
    row = half
    for s in range(steps + 1):
        i = where.get(((s + phase) % period, row & mask))
        if i is not None:
            return s, i
        row = step_half(t["word"], s + phase, row)
    return None


def named_trap(name: str) -> TrapTables:
    """One of the four traps for 001 of `Rule30Open.Columns.Traps001`, by its name there."""
    return dict(traps001_tables())[name]


def first_entries(half: int, phase: int, steps: int) -> dict[str, tuple[int, int] | None]:
    """For each of the four traps for 001 of `Rule30Open.Columns.Traps001`, by name, the first entry of the half,
    driven by 001 from `phase`, within `steps` steps (as `first_entry` gives it), from one run of the half."""
    wheres: dict[str, tuple[int, dict[tuple[int, int], int]]] = {}
    for name, t in traps001_tables():
        assert t["word"] == "001"
        where: dict[tuple[int, int], int] = {}
        for i, (label, window) in enumerate(t["states"]):
            where.setdefault((label % 3, window), i)
        wheres[name] = ((1 << t["cells"]) - 1, where)
    found: dict[str, tuple[int, int] | None] = {name: None for name in wheres}
    row = half
    for s in range(steps + 1):
        for name, (mask, where) in wheres.items():
            if found[name] is None and (i := where.get(((s + phase) % 3, row & mask))) is not None:
                found[name] = (s, i)
        row = step_half("001", s + phase, row)
    return found


def free_word(t: TrapTables) -> str:
    """For a trap for 001, cell 1 at its labels of phase 1 as the least rotation of its least period: the word that
    cell 1 of a half in the trap repeats at the steps of phase 1. A step of phase 0 has a white center, so cell 1 at a
    step of phase 1 is cell 2 at the step before whenever cell 1 is white at that step of phase 0."""
    assert t["word"] == "001"
    cells = "".join(str((t["first"] >> label) & 1) for label in range(1, t["modulus"], 3))
    period = next(p for p in range(1, len(cells) + 1) if len(cells) % p == 0 and cells == cells[p:] + cells[:p])
    return min(cells[r:] + cells[:r] for r in range(period))


def phase_zero(half: int, phase: int) -> tuple[int, int]:
    """The half after the steps that bring its drive by 001 from `phase` to phase 0, and that number of steps."""
    steps = (3 - phase) % 3
    for s in range(steps):
        half = step_half("001", phase + s, half)
    return half, steps


def bits(half: int, last: int) -> str:
    """Cells 1 .. last of a half as 0 and 1, cell 1 first."""
    return "".join(str((half >> i) & 1) for i in range(last))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--trap", default="trap001fifteen", help="a trap of Traps001: t001W, trap001fifteen, ...")
    parser.add_argument("--tail", type=int, default=20, help="the tails beyond the trap's window are below 2^tail")
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--horizon", type=int, default=20000,
                        help="steps to run each least half against the four traps for 001")
    args = parser.parse_args()

    t = named_trap(args.trap)
    found = search(t, args.tail, args.threads, progress=True)
    print(f"{args.trap}: {t['cells']} cells, {len(t['states'])} states, labels modulo {t['modulus']}; "
          f"tails below 2^{args.tail}")
    print(f"least last black cell of a start: {found['least']}")
    halves = sorted({(r["half"], r["phase"]) for r in found["starts"]})
    print(f"states and tails whose start has it: {len(found['starts'])}, distinct starts: {len(halves)}")
    for half, phase in halves:
        entry = first_entry(t, half, phase, t["cells"] + args.tail)
        assert entry is not None
        s, i = entry
        label = t["states"][i][0]
        print(f"  cells 1..{found['least']}: {bits(half, found['least'])} (bits {half}), phase {phase}: first in "
              f"{args.trap} at step {s}, state {i} with label {label}")
        if t["word"] == "001":
            at_zero = first_entries(half, phase, 0)
            print(f"  at step 0 in a trap of Traps001: {', '.join(k for k, v in at_zero.items() if v) or 'none'}")
            later = first_entries(half, phase, args.horizon)
            print(f"  first entries within {args.horizon} steps: " + ", ".join(
                f"{k} {'none' if v is None else f'step {v[0]}'}" for k, v in later.items()))
            row, steps = phase_zero(half, phase)
            print(f"  {steps} steps on, from phase 0: cells 1..{row.bit_length()}: {bits(row, row.bit_length())}")
    print("states and tails by the last black cell of their start: " + ", ".join(
        f"{m}: {c}" for m, c in sorted(found["counts"].items()) if m <= found["least"] + 15))
    if t["word"] == "001":
        for name in dict.fromkeys(("t001W", args.trap)):
            print(f"{name}: cell 1 at the steps of phase 1 repeats {free_word(named_trap(name))}, up to rotation")


if __name__ == "__main__":
    main()
