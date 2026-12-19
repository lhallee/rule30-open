"""The onset of the kit's skeletons beside a center column of least period three: from which step on every right half,
finite or not, has column 1 at the values that the kit's `skeleton_001` and `skeleton_011` fix, and the module
`Rule30Open.Columns.PhaseZero001`, which proves the onset for 001 in Lean.

Drive a right half with the center repeating a word w of period 3 from the start phase ph: the center reads
w[(t + ph) % 3] at step t (the kit's `wordAt3 w (t + ph)`), and a step is
a_i(t + 1) = a_{i-1}(t) xor (a_i(t) or a_{i+1}(t)) with a_0 the center. A skeleton fixes column 1 at some phases
p = (t + ph) % 3, written as three characters 0, 1 or * for p = 0, 1, 2: `0**` for 001 (white at phase 0, the first
white step; the kit's `skeleton_001`) and `*10` for 011 (black at phase 1, white at phase 2; the kit's
`skeleton_011`). The kit proves both for the single cell from some unknown step on, through masked Jen.

- `cones`, by the C program `computations/skeleton_onset.c`: column 1 at step T depends only on cells 1 .. T + 1 at
  step 0, so the 2^(T + 1) rows of T + 1 cells decide whether some right half breaks the skeleton at step T. It counts
  the rows that do at each step T <= tmax and start phase, and gives the least of them (bit i is cell i + 1).
- `strip_ranks`: the strip relaxation of width W, the kit's `stripStep` with column W + 1 free at every step. The good
  set is the greatest set of states (phase, window of columns 1..W) that both successors keep and on which column 1 is
  on the skeleton; a state outside it has rank k when both successors have rank below k. When every state has a rank,
  every right half is on the skeleton from the largest rank on.
- `strip_forever`: what the free column can do forever in the same relaxation: the states from which it can break the
  skeleton at infinitely many steps (it can reach a breaking state that lies on a cycle, by the strongly connected
  components of the graph of states), and those from which it can keep column 1 off the skeleton at every step that
  the skeleton fixes (the greatest set of such states in which every state has a successor).
- `period_ranks`: the same relaxation for 001 one period of three steps at a time, from the first white step, with the
  three columns beyond the window free in each period, so eight successors.
- `closure_a`, `prefix_moves`: the set A of columns 1..4 at a first white step of 001, x_1 = 0 and x_2 x_3 x_4 != 000,
  is closed over one period whatever lies beyond, checked step by step as the three cases of `PhaseZero001.md` say;
  and the moves of the 16 prefixes over one period with columns 5..7 free.
- `periodic_runs`, `periodic_breaks`: spatially periodic right halves, run exactly, with the last step at which
  they break the skeleton, and those that break it in the last third of a run.
- `module_text`: the Lean module, from the rank certificate of `reading_certificates.certificate` for 001 read at
  phase 0 with the word 1 forbidden (width 13, ranks of 5 bits, as `reading_certificates.tables` packs them) and the
  least rows of `cones` at the last first white steps before the onset.

    python -m computations.skeleton_onset cones 001 26     # 001: no row breaks it from steps 24, 23, 25 (about 7 s)
    python -m computations.skeleton_onset cones 011 30     # 011: rows break it at every fixed step (about 4 min)
    python -m computations.skeleton_onset strip 001 4 20   # 001: unranked states to width 10, ranks 22, 21, 23 from 12
    python -m computations.skeleton_onset strip 011 3 16   # 011: unranked states at every width, all off it forever
    python -m computations.skeleton_onset periods 4 16     # 001 by periods: acyclic from width 10, depth 8 from 11
    python -m computations.skeleton_onset prefixes         # the closure of A and the moves of the 4-cell prefixes
    python -m computations.skeleton_onset periodic 011 10 900   # period <= 10: none breaks it after step 30 (3 s)
    python -m computations.skeleton_onset lean > Rule30Open/Columns/PhaseZero001.lean   # the module, byte for byte
    python -m computations.skeleton_onset check            # PhaseZero001.lean is the module these print
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import numpy as np

from functools import cache
from pathlib import Path
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from tqdm.auto import tqdm

from computations.reading_certificates import Spec, certificate, lean_tables, tables
from computations.three_runs import step


SKELETONS = {"001": "0**", "011": "*10"}  # the kit's skeleton_001 and skeleton_011: column 1 at phases 0, 1, 2
WIDTH = 13  # the window of the module, columns 1..13, as ThreeRuns.win
BITS = 5  # bits per rank in the module's tables
BOUND = 23  # the largest rank of the module's certificate
SHARP = (21, 20, 22)  # the last first white steps before the onset, by start phase
LEAN_FILE = Path(__file__).resolve().parent.parent / "Rule30Open" / "Columns" / "PhaseZero001.lean"


# ---------------------------------------------------------------------------------------------------------------------
# Cones


@cache
def _binary() -> Path:
    """computations/skeleton_onset.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("skeleton_onset", ("-O2", "-w"))


_CONES: dict[tuple[str, int], tuple[tuple[int, int, int, int, int, int], ...]] = {}  # the cones already run


def cones(word: str, tmax: int, progress: bool = False) -> tuple[tuple[int, int, int, int, int, int], ...]:
    """For every start phase ph and step T <= tmax at which the skeleton of `word` fixes column 1:
    (ph, T, p = (T + ph) % 3, the rows of T + 1 cells, the rows whose column 1 at step T breaks the skeleton, the least
    of those as a number with bit i the cell i + 1, or -1). The result is kept for the same word and tmax, whatever
    `progress` is."""
    if (word, tmax) in _CONES:
        return _CONES[word, tmax]
    command = [str(_binary()), word, SKELETONS[word], str(tmax)]
    proc = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
    assert proc.stdout is not None
    total = sum(1 for ph in range(3) for t in range(tmax + 1) if SKELETONS[word][(t + ph) % 3] != "*")
    bar = tqdm(total=total, desc=f"cones of {word}", file=sys.stderr, disable=not progress, leave=False)
    out = []
    for line in proc.stdout:
        fields = line.split()
        if fields[0] == "C":
            out.append(tuple(int(x) for x in fields[1:]))
            bar.update()
    bar.close()
    if proc.wait() != 0:
        raise subprocess.CalledProcessError(proc.returncode, command)
    _CONES[word, tmax] = tuple(out)
    return _CONES[word, tmax]


def last_breaks(word: str, tmax: int) -> dict[int, int]:
    """For each start phase, the last step T <= tmax at which some row breaks the skeleton of `word`, or -1. Since the
    row at step 3 j is again a right half driven from the same start phase, no row breaks at a step T if none breaks
    at T - 3, so a start phase whose last fixed steps in range break no row is on the skeleton from the step after
    this one."""
    out = {}
    for ph in range(3):
        broken = [r[1] for r in cones(word, tmax) if r[0] == ph and r[4] > 0]
        out[ph] = max(broken) if broken else -1
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Relaxations


def skeleton_ok(word: str, width: int) -> np.ndarray:
    """ok[p, w]: column 1 of the window w (bit 0) is on the skeleton of `word` at phase p."""
    win = np.arange(1 << width, dtype=np.int64)  # (n,)
    ok = np.ones((3, 1 << width), dtype=bool)  # (3, n)
    for p, value in enumerate(SKELETONS[word]):
        if value != "*":
            ok[p] = (win & 1) == int(value)
    return ok  # (3, n)


def strip_moves(word: str, width: int) -> np.ndarray:
    """nxt[p, x, w]: the window of columns 1..width one step after the state (p, w) of the strip relaxation, with
    column width + 1 equal to x."""
    win = np.arange(1 << width, dtype=np.int64)  # (n,)
    return np.array([[step(win, width, int(word[p]), x) for x in (0, 1)] for p in range(3)])  # (3, 2, n)


def strip_ranks(word: str, width: int) -> tuple[np.ndarray, np.ndarray]:
    """The strip relaxation of width `width` for the skeleton of `word`: the good set and the rank of every state
    (phase, window), both of shape (3, 2^width), with rank -1 where none exists."""
    nxt = strip_moves(word, width)  # (3, 2, n)
    ok = skeleton_ok(word, width)  # (3, n)
    good = ok.copy()  # (3, n)
    while True:
        new = good & ok  # (3, n)
        for p in range(3):
            q = (p + 1) % 3
            new[p] &= good[q][nxt[p, 0]] & good[q][nxt[p, 1]]
        if np.array_equal(new, good):
            break
        good = new
    rank = np.where(good, 0, -1)  # (3, n)
    k = 0
    while True:
        done = rank >= 0  # (3, n)
        add = np.zeros_like(done)  # (3, n)
        for p in range(3):
            q = (p + 1) % 3
            add[p] = done[q][nxt[p, 0]] & done[q][nxt[p, 1]]
        add &= ~done
        if not add.any():
            return good, rank  # (3, n), (3, n)
        k += 1
        rank[add] = k


def strip_forever(word: str, width: int) -> tuple[np.ndarray, np.ndarray]:
    """What the free column can do forever in the strip relaxation of width `width` for the skeleton of `word`, both
    of shape (3, 2^width): `breaks`, the states from which it can break the skeleton at infinitely many steps, and
    `off`, those from which it can keep column 1 off the skeleton at every step that the skeleton fixes. A state with a
    rank is in neither, so `off` <= `breaks` <= the states without a rank."""
    n = 1 << width
    nxt = strip_moves(word, width)  # (3, 2, n)
    succ = np.array([((p + 1) % 3) * n + nxt[p] for p in range(3)]).transpose(1, 0, 2).reshape(2, 3 * n)  # (2, 3 n)
    broken = ~skeleton_ok(word, width).reshape(-1)  # (3 n,): column 1 off the skeleton at a phase that it fixes
    off = broken | np.repeat([c == "*" for c in SKELETONS[word]], n)  # (3 n,): off the skeleton or at a free phase
    while True:  # the greatest such set in which every state has a successor
        new = off & (off[succ[0]] | off[succ[1]])  # (3 n,)
        if np.array_equal(new, off):
            break
        off = new
    states = np.arange(3 * n)  # (3 n,)
    graph = csr_matrix((np.ones(6 * n, dtype=np.int8), (np.tile(states, 2), succ.reshape(-1))), shape=(3 * n, 3 * n))
    _, label = connected_components(graph, directed=True, connection="strong")  # (3 n,)
    size = np.bincount(label)  # (components,)
    cyclic = (size[label] > 1) | (succ[0] == states) | (succ[1] == states)  # (3 n,): the state lies on a cycle
    breaks = broken & cyclic  # (3 n,)
    while True:  # the states from which a breaking state on a cycle can be reached
        new = breaks | breaks[succ[0]] | breaks[succ[1]]  # (3 n,)
        if np.array_equal(new, breaks):
            break
        breaks = new
    return breaks.reshape(3, n), off.reshape(3, n)  # (3, n), (3, n)


def period_map(width: int) -> np.ndarray:
    """succ[e, w]: columns 1..width one period (three steps, the center 0, 0, 1) after the first white step with the
    window w of columns 1..width and the columns width + 1 .. width + 3 equal to the bits of e."""
    wide = width + 3
    x = np.arange(1 << wide, dtype=np.int64)  # (8 n,): x = w + e 2^width
    for c in (0, 0, 1):
        x = step(x, wide, c, 0)  # column wide + 1 reaches no column below width + 1 within three steps
    return (x & ((1 << width) - 1)).reshape(8, 1 << width)  # (8, n)


def period_ranks(width: int) -> tuple[np.ndarray, np.ndarray]:
    """The relaxation of 001 one period at a time, at width `width`: the greatest set of windows at the first white
    step that every period keeps and on which column 1 is white, and the rank of every window (-1 where none exists),
    as (2^width,)."""
    succ = period_map(width)  # (8, n)
    ok = (np.arange(1 << width) & 1) == 0  # (n,)
    good = ok.copy()  # (n,)
    while True:
        new = good & ok & good[succ].all(axis=0)  # (n,)
        if np.array_equal(new, good):
            break
        good = new
    rank = np.where(good, 0, -1)  # (n,)
    k = 0
    while True:
        add = (rank[succ] >= 0).all(axis=0) & (rank < 0)  # (n,)
        if not add.any():
            return good, rank  # (n,), (n,)
        k += 1
        rank[add] = k


def in_a(prefix: int) -> bool:
    """Whether columns 1..4 (bit i is column i + 1) are in A: x_1 = 0 and x_2 x_3 x_4 != 000."""
    return prefix & 1 == 0 and prefix >> 1 & 7 != 0


def prefix_moves() -> dict[int, list[int]]:
    """For each prefix of columns 1..4 at a first white step, the prefixes one period later over the eight values of
    columns 5..7."""
    succ = period_map(4)  # (8, 16)
    return {pre: sorted({int(v) for v in succ[:, pre]}) for pre in range(16)}


def closure_a() -> int:
    """Check every step of the hand proof that A is closed over one period (`PhaseZero001.md`) on all windows of
    seven cells with columns 1..4 in A, with x, y, z, w the rows at the first white step and one, two, three steps
    later. Returns the number of windows checked."""

    def run(cells: list[int], center: int) -> list[int]:
        row = [center] + cells + [0]
        return [row[i - 1] ^ (row[i] | row[i + 1]) for i in range(1, len(cells))]  # loses the last cell, unknown

    checked = 0
    for value in range(1 << 7):
        x = [value >> i & 1 for i in range(7)]  # x[i] is column i + 1
        if not in_a(value & 15):
            continue
        y = run(x, 0)  # columns 1..6
        z = run(y, 0)  # columns 1..5
        w = run(z, 1)  # columns 1..4
        assert y[0] == x[1] and y[1] == x[1] | x[2] and z[0] == x[1] | x[2] and w[0] == 1 - (z[0] | z[1])
        if x[1]:  # case (a)
            assert z[0] == 1 and z[1] == 0 and w[1] == 1 - z[2] and (z[2] == 0 or w[2] == 1)
        elif x[2]:  # case (b)
            assert y[:3] == [0, 1, 1] and z[:3] == [1, 1, 0] and w[1] == 0 and w[2] == 1 - z[3]
            assert z[3] == 0 or w[3] == 1
        else:  # case (c)
            assert y[:4] == [0, 0, 1, 1] and z[:3] == [0, 1, 1] and w[1] == 1
        assert w[0] == 0 and w[1:4] != [0, 0, 0]
        checked += 1
    return checked


# ---------------------------------------------------------------------------------------------------------------------
# Spatially periodic halves


def periodic_runs(word: str, max_period: int, steps: int,
                  progress: bool = False) -> list[tuple[int, int, int, int, int]]:
    """Every spatially periodic right half of period q <= max_period (bit i % q of the pattern is cell i + 1), from
    every start phase, run exactly for `steps` steps, as (q, pattern, start phase, the steps of the last third at
    which column 1 breaks the skeleton of `word`, the last step at which it does or -1). The row is cut beyond cell
    steps + 4, which reaches column 1 only after `steps`."""
    length = steps + 4
    mask = (1 << length) - 1
    skeleton = SKELETONS[word]
    out = []
    pairs = [(q, pattern) for q in range(1, max_period + 1) for pattern in range(1 << q)]
    for q, pattern in tqdm(pairs, desc=f"periodic halves of {word}", file=sys.stderr, disable=not progress):
        unit = sum(1 << i for i in range(q) if pattern >> i & 1)
        row0 = 0
        for i in range(0, length, q):
            row0 |= unit << i
        row0 &= mask
        for ph in range(3):
            row, breaks, last = row0, 0, -1
            for t in range(steps):
                p = (t + ph) % 3
                if skeleton[p] != "*" and row & 1 != int(skeleton[p]):
                    last = t
                    breaks += t >= 2 * steps // 3
                row = (((row << 1) | int(word[p])) ^ (row | (row >> 1))) & mask
            out.append((q, pattern, ph, breaks, last))
    return out


def periodic_breaks(word: str, max_period: int, steps: int,
                    progress: bool = False) -> list[tuple[int, int, int, int]]:
    """The spatially periodic right halves of `periodic_runs` that break the skeleton of `word` at some step of the
    last third, as (q, pattern, start phase, breaks)."""
    return [run[:4] for run in periodic_runs(word, max_period, steps, progress) if run[3]]


# ---------------------------------------------------------------------------------------------------------------------
# The Lean module


def module_certificate() -> tuple[np.ndarray, np.ndarray]:
    """The certificate of the module: the good set and the ranks of the states (phase, window of columns 1..13) for
    001 with column 1 white at phase 0, both of shape (3, 8192, 1), by `reading_certificates.certificate`."""
    return certificate(Spec("001", (0,), WIDTH, ("1",)))


def witnesses() -> list[tuple[int, int, int]]:
    """For each start phase, (the last first white step before the onset, the least row of the cones that has column 1
    black there, as a mask with bit i the cell i), from `cones`."""
    rows = cones("001", max(SHARP))
    out = []
    for ph, sharp in enumerate(SHARP):
        last = [r for r in rows if r[0] == ph and r[4] > 0][-1]
        assert last[1] == sharp
        out.append((ph, sharp, last[5] << 1))
    return out


def cell_list(mask: int) -> str:
    """The black cells of a mask (bit i is cell i) in words, runs of three or more as ranges: "5 to 9 and 12"."""
    cells = [i for i in range(mask.bit_length()) if mask >> i & 1]
    runs: list[list[int]] = []
    for c in cells:
        if runs and c == runs[-1][-1] + 1:
            runs[-1].append(c)
        else:
            runs.append([c])
    parts = []
    for run in runs:
        parts += [f"{run[0]} to {run[-1]}"] if len(run) >= 3 else [str(c) for c in run]
    return parts[0] if len(parts) == 1 else ", ".join(parts[:-1]) + " and " + parts[-1]


def module_text(packed: list[int], wits: list[tuple[int, int, int]]) -> str:
    """The text of PhaseZero001.lean for the three packed rank tables and the three witnesses (start phase, step,
    mask)."""
    table_lines = ",\n".join(f"  {hex(v)}" for v in packed)
    cells = "; ".join(f"cells {cell_list(mask)}" for _, _, mask in wits)
    wit_defs = "\n".join(f"def wit{ph} (i : Nat) : Bool := ({mask} : Nat).testBit i" for ph, _, mask in wits)
    sharp = []
    for ph, t, mask in wits:
        last = mask.bit_length() - 1
        sharp.append(
            f"theorem sharp{ph} : drv (ThreeRuns.ctr {ph}) wit{ph} {t} 1 = true := by\n"
            f"  rw [drv_one_of_wwin (ThreeRuns.ctr {ph}) wit{ph} {last} (wit_white {mask} {last} (by decide)) "
            f"{last + t} {t}\n    (by omega) (by omega)]\n"
            f"  decide +kernel\n")
    claims = " ∧\n    ".join(f"(({t} + {ph}) % 3 = 0 ∧ drv (ThreeRuns.ctr {ph}) wit{ph} {t} 1 = true)"
                               for ph, t, _ in wits)
    return (TEMPLATE.replace("@@TABLES@@", table_lines).replace("@@CELLS@@", cells).replace("@@WITS@@", wit_defs)
            .replace("@@SHARP@@", "\n".join(sharp)).replace("@@CLAIMS@@", claims))


def lean_module() -> str:
    """The module PhaseZero001.lean, after checking that the certificate is complete with largest rank 23."""
    _, rank = module_certificate()
    assert (rank >= 0).all() and int(rank.max()) == BOUND and rank.max() < 1 << BITS
    return module_text(tables(rank, BITS), witnesses())


TEMPLATE = r'''module

public import Rule30Open.Columns.ThreeRuns
public import Ruliology.CellularAutomata.Rule30EtherThreeLeft

/-!
# Under a center column repeating `001`, column 1 is white at every first white step from step 23 on

Let the center column repeat the block `001` and drive the right half, from any right half `R`, finite or not, and
any start phase `ph`: the kit's `Rule30Ether.drv` with the center `ThreeRuns.ctr ph`, black exactly at the steps `t`
with `(t + ph) % 3 = 2`. At the first white step of each period, a step `t` with `(t + ph) % 3 = 0`, column 1 is white
from step 23 on, and one step later it equals column 2 of that step. In each start phase the last first white step
before the bound is not forced, and from the start phase 2 it is step 22, so the bound cannot be lowered. For a row
whose center column repeats `001` from a time `T` this is column 1 white at the times `T + 3 k`, `k ≥ 8`, and column
`-1` then follows from the rule at column 0; for the single cell it is the kit's
`Rule30EtherThreeSkeleton.skeleton_001` with the time `T + 24`.

* `rankTabs`, `rk`, `nodeOK`, `partOK`: a rank certificate over the states (phase, window of columns 1..13). A state
  of rank 0 has column 1 white at phase 0 and goes to states of rank 0 for both values of column 14; a state of
  positive rank goes to states of smaller rank. Ranks are at most 23. `ok_0`, `ok_1`, `ok_2`, `parts_ok`: the kernel
  checks, one per phase.
* `rank_bound`: along the driven right half, the rank at time `t` is at most `23 - t`.
* `phase_zero_white`, `free_bit`: column 1 at the first white steps from step 23 on, and one step after them.
* `phase_zero_sharp`: the finite right halves `wit0`, `wit1`, `wit2` have column 1 black at the first white steps 21,
  20, 22 of the start phases 0, 1, 2, the last ones before the bound.
* `phase_zero_evolve`: for every row whose center column repeats `001` from a time `T`, column 1 is white at the times
  `T + 3 k`, `k ≥ 8`, and at `T + 3 k + 1` it equals column 2 at `T + 3 k`.
* `col_m1_evolve`: for every such row, from `T + 24` on, column `-1` is white, the complement of column 1 and black at
  the phases 0, 1, 2 of `001`.
* `skeleton_001_from`, `col_m1_001_from`: the kit's `skeleton_001` and `col_m1_001_skeleton` for the single cell,
  from the time `T + 24`.

Written by `python -m computations.skeleton_onset lean`.

The natural-language argument is `PhaseZero001.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace PhaseZero001

open Ruliology.CellularAutomata Rule30Jen Rule30Ether Rule30EtherThree Rule30StripCertificates

/-! ### The certificate: the ranks of the greatest closed good set, rank 0 for the set itself -/

/-- Rank tables: entry `p` packs the rank of window `w` at phase `p` in bits `5 w .. 5 w + 4`. -/
def rankTabs : List Nat := [
@@TABLES@@
]

/-- The rank of the state with phase `p` and window `w`. -/
def rk (p w : Nat) : Nat := (rankTabs.getD p 0 >>> (5 * w)) % 32

/-- The certificate at one state: the rank is at most 23; a state of rank 0 goes to states of rank 0 for both values
of column 14 and has column 1 white at phase 0; a state of positive rank goes to states of smaller rank. -/
def nodeOK (p w : Nat) : Bool :=
  let r := rk p w
  let r0 := rk ((p + 1) % 3) (ThreeRuns.wNext p w false)
  let r1 := rk ((p + 1) % 3) (ThreeRuns.wNext p w true)
  decide (r ≤ 23) && (r != 0 || (r0 == 0 && r1 == 0 && !(p == 0 && w.testBit 0))) &&
    (r == 0 || (decide (r0 < r) && decide (r1 < r)))

/-- The certificate at every window, for the phase `p`. -/
def partOK (p : Nat) : Bool := allBelowT (fun w => nodeOK p w) 8192

/-! ### The kernel checks, one per phase -/

theorem ok_0 : partOK 0 = true := by decide +kernel
theorem ok_1 : partOK 1 = true := by decide +kernel
theorem ok_2 : partOK 2 = true := by decide +kernel

theorem parts_ok : ∀ p, p < 3 → partOK p = true
  | 0, _ => ok_0
  | 1, _ => ok_1
  | 2, _ => ok_2
  | p + 3, h => absurd h (by omega)

theorem node_ok {p w : Nat} (hp : p < 3) (hw : w < 2 ^ 13) : nodeOK p w = true :=
  allBelowT_spec (parts_ok p hp) w (by have : (2 : Nat) ^ 13 = 8192 := rfl; omega)

theorem node_facts {p w : Nat} (h : nodeOK p w = true) (z : Bool) :
    rk p w ≤ 23 ∧
      (rk p w = 0 → rk ((p + 1) % 3) (ThreeRuns.wNext p w z) = 0 ∧ (p = 0 → w.testBit 0 = false)) ∧
      (rk p w ≠ 0 → rk ((p + 1) % 3) (ThreeRuns.wNext p w z) < rk p w) := by
  unfold nodeOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h23, hA⟩, hB⟩ := h
  refine ⟨h23, fun h0 => ?_, fun h0 => ?_⟩
  · rcases hA with hA | ⟨⟨r0, r1⟩, hbad⟩
    · exact absurd h0 hA
    · refine ⟨by cases z <;> assumption, fun hp => ?_⟩
      subst hp
      simpa using hbad
  · rcases hB with hB | ⟨r0, r1⟩
    · exact absurd hB h0
    · cases z <;> assumption

/-! ### Along the driven right half -/

section Driven

variable (R : Nat → Bool) (ph : Nat)

theorem state_ok (t : Nat) : nodeOK ((t + ph) % 3) (ThreeRuns.win (drv (ThreeRuns.ctr ph) R) t) = true :=
  node_ok (Nat.mod_lt _ (by decide)) (ThreeRuns.win_enc (drv_isR30 _ _) t).1

/-- **Rank bound.** Along the driven right half the rank at time `t` is at most `23 - t`. -/
theorem rank_bound : ∀ t, rk ((t + ph) % 3) (ThreeRuns.win (drv (ThreeRuns.ctr ph) R) t) ≤ 23 - t
  | 0 => (node_facts (state_ok R ph 0) false).1
  | t + 1 => by
    have ih := rank_bound t
    have hf := node_facts (state_ok R ph t) (drv (ThreeRuns.ctr ph) R t 14)
    rw [← ThreeRuns.win_succ] at hf
    have hp : (t + 1 + ph) % 3 = ((t + ph) % 3 + 1) % 3 := by omega
    rw [hp]
    by_cases h0 : rk ((t + ph) % 3) (ThreeRuns.win (drv (ThreeRuns.ctr ph) R) t) = 0
    · rw [(hf.2.1 h0).1]; exact Nat.zero_le _
    · have := hf.2.2 h0; omega

/-- **Phase-zero forcing.** For every right half and every start phase, column 1 is white at every step `t ≥ 23` at
which the center reads the first `0` of `001`. -/
theorem phase_zero_white (t : Nat) (ht : 23 ≤ t) (hp : (t + ph) % 3 = 0) :
    drv (ThreeRuns.ctr ph) R t 1 = false := by
  have h0 := rank_bound R ph t
  have hf := node_facts (state_ok R ph t) false
  have hb := (hf.2.1 (by omega)).2 hp
  rwa [encF_head (ThreeRuns.win_enc (drv_isR30 _ _) t) (by decide)] at hb

/-- **The free bit.** One step after such a step, column 1 is column 2 of the step before. -/
theorem free_bit (t : Nat) (ht : 23 ≤ t) (hp : (t + ph) % 3 = 0) :
    drv (ThreeRuns.ctr ph) R (t + 1) 1 = drv (ThreeRuns.ctr ph) R t 2 := by
  show Rule30Jen.rule (drv (ThreeRuns.ctr ph) R t 0) (drv (ThreeRuns.ctr ph) R t 1) (drv (ThreeRuns.ctr ph) R t 2) =
    drv (ThreeRuns.ctr ph) R t 2
  rw [drv_col0, phase_zero_white R ph t ht hp, ThreeRuns.ctr_eq, hp]
  cases drv (ThreeRuns.ctr ph) R t 2 <;> rfl

end Driven

/-! ### Sharpness: in every start phase the last first white step before the bound is not forced -/

/-- Cells beyond the light cone of a half supported in cells `1..m` are white. -/
theorem drv_white (c x : Nat → Bool) (m : Nat) (hx : ∀ i, m < i → x i = false) :
    ∀ t q, m + t < q → drv c x t q = false
  | 0, q, hq => by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [drv_init c x (q' + 1) (by omega)]
    exact hx _ (by omega)
  | t + 1, q, hq => by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    show Rule30Jen.rule (drv c x t q') (drv c x t (q' + 1)) (drv c x t (q' + 2)) = false
    rw [drv_white c x m hx t q' (by omega), drv_white c x m hx t (q' + 1) (by omega),
      drv_white c x m hx t (q' + 2) (by omega)]
    rfl

/-- The window of columns `1..b` of a finite half, stepped with the cell beyond held white. -/
def wwin (c x : Nat → Bool) (b : Nat) : Nat → Nat
  | 0 => ThreeRuns.pack (fun i => x (i + 1)) b
  | t + 1 => stripStep b (c t) false (wwin c x b t)

/-- While the half's light cone stays inside the window, `wwin` is its true window. -/
theorem wwin_enc (c x : Nat → Bool) (m : Nat) (hx : ∀ i, m < i → x i = false) (b : Nat) :
    ∀ t, m + t < b + 1 → EncF (drv c x) b t 0 (wwin c x b t)
  | 0, _ => ⟨ThreeRuns.pack_lt _ _, fun i hi => by
      show (ThreeRuns.pack (fun i => x (i + 1)) b).testBit i = drv c x 0 (0 + 1 + i)
      rw [ThreeRuns.testBit_pack, decide_eq_true hi, Bool.true_and, drv_init c x (0 + 1 + i) (by omega),
        show 0 + 1 + i = i + 1 by omega]⟩
  | t + 1, h => by
    have e := encF_step (drv_isR30 c x) (wwin_enc c x m hx b t (by omega))
    rw [drv_col0, drv_white c x m hx t (0 + 1 + b) (by omega)] at e
    exact e

/-- Column 1 of a finite half at step `T`, read from `wwin`. -/
theorem drv_one_of_wwin (c x : Nat → Bool) (m : Nat) (hx : ∀ i, m < i → x i = false) (b T : Nat)
    (hb : m + T < b + 1) (h0 : 0 < b) : drv c x T 1 = (wwin c x b T).testBit 0 :=
  (encF_head (wwin_enc c x m hx b T hb) h0).symm

/-- The witnesses for the start phases 0, 1, 2, as bit masks with bit `i` the cell `i`:
@@CELLS@@. -/
@@WITS@@

theorem wit_white (M m : Nat) (hM : M < 2 ^ (m + 1)) : ∀ i, m < i → (M : Nat).testBit i = false :=
  fun i hi => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hi))

@@SHARP@@
/-- **The bound is sharp.** In each start phase the last first white step before the bound 23 is one at which a
finite right half has column 1 black; from the start phase 2 it is step 22, so the bound cannot be lowered. -/
theorem phase_zero_sharp :
    @@CLAIMS@@ :=
  ⟨⟨rfl, sharp0⟩, ⟨rfl, sharp1⟩, ⟨rfl, sharp2⟩⟩

/-! ### For rows: the repository's `evolve` and the kit's single cell -/

/-- **For every row.** If the center column of a row repeats `001` from time `T` (black at the times `T + 3 i + 2`),
then column 1 is white at the times `T + 3 k` for every `k ≥ 8`, and column 1 at `T + 3 k + 1` is column 2 at
`T + 3 k`. -/
theorem phase_zero_evolve (init : Int → Bool) (T : Nat)
    (h : ∀ t, T ≤ t → evolve init t 0 = wordAt3 w001 (t - T)) (k : Nat) (hk : 8 ≤ k) :
    evolve init (T + 3 * k) 1 = false ∧ evolve init (T + 3 * k + 1) 1 = evolve init (T + 3 * k) 2 := by
  have e1 : evolve init (T + 3 * k) 1 = drv (ThreeRuns.ctr 0) (fun p => evolve init T (p : Int)) (3 * k) 1 :=
    ThreeRuns.evolve_eq_drv init T h (3 * k) 1
  have e2 : evolve init (T + (3 * k + 1)) 1 =
      drv (ThreeRuns.ctr 0) (fun p => evolve init T (p : Int)) (3 * k + 1) 1 :=
    ThreeRuns.evolve_eq_drv init T h (3 * k + 1) 1
  have e3 : evolve init (T + 3 * k) 2 = drv (ThreeRuns.ctr 0) (fun p => evolve init T (p : Int)) (3 * k) 2 :=
    ThreeRuns.evolve_eq_drv init T h (3 * k) 2
  refine ⟨?_, ?_⟩
  · rw [e1]; exact phase_zero_white _ 0 (3 * k) (by omega) (by omega)
  · rw [show T + 3 * k + 1 = T + (3 * k + 1) by omega, e2, e3]
    exact free_bit _ 0 (3 * k) (by omega) (by omega)

/-- **Column `-1` for every row.** If the center column of a row repeats `001` from time `T`, column `-1` reads
(white, not column 1, black) at the phases (0, 1, 2) of `001` from `T + 24` on: the rule at column 0 gives column `-1`
from columns 0 and 1 and column 0 one step later, and column 1 is white at phase 0. -/
theorem col_m1_evolve (init : Int → Bool) (T : Nat)
    (h : ∀ t, T ≤ t → evolve init t 0 = wordAt3 w001 (t - T)) (t : Nat) (ht : T + 24 ≤ t) :
    ((t - T) % 3 = 0 → evolve init t (-1) = false) ∧ ((t - T) % 3 = 1 → evolve init t (-1) = !evolve init t 1) ∧
      ((t - T) % 3 = 2 → evolve init t (-1) = true) := by
  have hw : ∀ n, wordAt3 w001 n = (n % 3 == 2) := fun n => ThreeRuns.ctr_eq 0 n
  have e := Rule30Open.left_cell init t 0
  rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega, h t (by omega), h (t + 1) (by omega),
    hw, hw] at e
  refine ⟨fun hφ => ?_, fun hφ => ?_, fun hφ => ?_⟩
  · have h1 := (phase_zero_evolve init T h ((t - T) / 3) (by omega)).1
    rw [show T + 3 * ((t - T) / 3) = t by omega] at h1
    rw [e, hφ, show (t + 1 - T) % 3 = 1 by omega, h1]
    rfl
  · rw [e, hφ, show (t + 1 - T) % 3 = 2 by omega]
    cases evolve init t 1 <;> rfl
  · rw [e, hφ, show (t + 1 - T) % 3 = 0 by omega]
    rfl

/-- **The kit's `skeleton_001` with its time.** For the single black cell: if the center column repeats `001` from
`T`, column 1 is white at every step `t ≥ T + 24` with `(t - T) % 3 = 0`. -/
theorem skeleton_001_from (T : Nat) (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T)) (t : Nat)
    (ht : T + 24 ≤ t) (hp : (t - T) % 3 = 0) : cell t 1 = false := by
  have hc : (fun s => cell (T + s) 0) = ThreeRuns.ctr 0 := by
    funext s
    rw [h (T + s) (by omega), show T + s - T = s + 0 by omega]
    rfl
  have e := cell_eq_drv T (t - T) 1
  rw [hc, show T + (t - T) = t by omega] at e
  have := phase_zero_white (fun p => cell T (p : Int)) 0 (t - T) (by omega) (by omega)
  rw [← e] at this
  exact this

/-- **Column `-1` with its time.** For the single black cell with the center repeating `001` from `T`, column `-1`
reads (white, not column 1, black) at the phases (0, 1, 2) of `001` from `T + 24` on. -/
theorem col_m1_001_from (T : Nat) (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T)) (t : Nat)
    (ht : T + 24 ≤ t) :
    ((t - T) % 3 = 0 → cell t (-1) = false) ∧ ((t - T) % 3 = 1 → cell t (-1) = !cell t 1) ∧
      ((t - T) % 3 = 2 → cell t (-1) = true) := by
  refine ⟨fun hφ => ?_, fun hφ => (Rule30EtherThree.col_m1_001 T h t (by omega)).2.1 hφ,
    fun hφ => (Rule30EtherThree.col_m1_001 T h t (by omega)).2.2 hφ⟩
  rw [(Rule30EtherThree.col_m1_001 T h t (by omega)).1 hφ]
  exact skeleton_001_from T h t ht hφ

end PhaseZero001
end Rule30Open
'''


# ---------------------------------------------------------------------------------------------------------------------
# Command line


def describe_cones(word: str, tmax: int) -> None:
    """Print the cones of `word` to `tmax`, the share of breaking rows, and the onset by start phase."""
    for ph, t, p, rows, breaking, least in cones(word, tmax, progress=True):
        text = "".join(str(least >> i & 1) for i in range(t + 1)) if least >= 0 else "-"
        print(f"start phase {ph}  T {t:2d}  p {p}  rows {rows:10d}  breaking {breaking:8d}  share {breaking / rows:.6f}"
              f"  least (cell 1 first) {text}")
    for ph, last in last_breaks(word, tmax).items():
        fixed = [r[1] for r in cones(word, tmax) if r[0] == ph]
        after = [t for t in fixed if t > last]
        print(f"start phase {ph}: the last step with a breaking row is {last}; "
              + (f"no row breaks it at the steps {after} after it" if after else "rows break it at the last step"))


def describe_strip(word: str, low: int, high: int) -> None:
    """Print, for each width and by the phase of the state: the good set, the unranked states, the largest rank, the
    states from which the free column can break the skeleton at infinitely many steps (`breaks forever`) and those from
    which it can keep column 1 off the skeleton at every step that the skeleton fixes (`off forever`); and for 001
    whether the good set at phase 0 is the lift of A."""
    for width in tqdm(range(low, high + 1), desc=f"strips of {word}", file=sys.stderr, leave=False):
        good, rank = strip_ranks(word, width)
        breaks, off = strip_forever(word, width)
        largest = [int(r[r >= 0].max()) if (r >= 0).any() else None for r in rank]
        lift = ""
        if word == "001" and width >= 4:
            in_lift = np.array([in_a(w & 15) for w in range(1 << width)])  # (n,)
            lift = f", at phase 0 the lift of A {bool(np.array_equal(good[0], in_lift))}"
        print(f"width {width:2d}: good {[int(g.sum()) for g in good]}, unranked {[int((r < 0).sum()) for r in rank]}, "
              f"largest rank {largest}, breaks forever {[int(b.sum()) for b in breaks]}, "
              f"off forever {[int(o.sum()) for o in off]}{lift}")


def describe_periods(low: int, high: int) -> None:
    """Print, for each width, the relaxation of 001 one period at a time: the good set, whether it is the lift of A,
    the unranked windows and the largest rank."""
    for width in range(low, high + 1):
        good, rank = period_ranks(width)
        lift = np.array([in_a(w & 15) for w in range(1 << width)])  # (n,)
        print(f"width {width:2d}: good {int(good.sum())}, the lift of A {bool(np.array_equal(good, lift))}, "
              f"unranked {int((rank < 0).sum())}, largest rank {int(rank[rank >= 0].max())}")


def describe_prefixes() -> None:
    """Print the closure check of A, the moves of the 16 prefixes and, in the relaxation one period at a time at
    width 11, the largest rank of each prefix and one longest path."""
    def text(v: int, n: int = 4) -> str:
        return "".join(str(v >> i & 1) for i in range(n))

    print(f"A is closed over one period: the three cases hold on all {closure_a()} windows of 7 cells in A")
    for pre, nxt in prefix_moves().items():
        marks = " ".join(text(v) + ("(A)" if in_a(v) else "") for v in nxt)
        print(f"{text(pre)} {'A' if in_a(pre) else '-'} -> {marks}")
    width = 11
    _, rank = period_ranks(width)
    succ = period_map(width)  # (8, n)
    print(f"width {width}: windows by rank {np.bincount(rank).tolist()}")
    for pre in range(16):
        sel = (np.arange(1 << width) & 15) == pre  # (n,)
        print(f"prefix {text(pre)}: largest rank {int(rank[sel].max())}")
    v = int(np.argmax(rank))
    print("a longest path, columns 1..11 at successive first white steps:")
    while True:
        print(f"  {text(v, width)} rank {int(rank[v])}")
        if rank[v] == 0:
            break
        v = max((int(u) for u in succ[:, v]), key=lambda u: int(rank[u]))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", choices=("cones", "strip", "periods", "prefixes", "periodic", "lean", "check"))
    parser.add_argument("args", nargs="*", help="cones WORD TMAX; strip WORD LOW HIGH; periods LOW HIGH; "
                                                "periodic WORD MAX_PERIOD STEPS")
    args = parser.parse_args()
    if args.mode == "cones":
        describe_cones(args.args[0], int(args.args[1]))
    elif args.mode == "strip":
        describe_strip(args.args[0], int(args.args[1]), int(args.args[2]))
    elif args.mode == "periods":
        describe_periods(int(args.args[0]), int(args.args[1]))
    elif args.mode == "prefixes":
        describe_prefixes()
    elif args.mode == "periodic":
        word, max_period, steps = args.args[0], int(args.args[1]), int(args.args[2])
        runs = periodic_runs(word, max_period, steps, progress=True)
        found = [run for run in runs if run[3]]
        print(f"{word}, {steps} steps: {len(runs)} runs, the periodic halves of period <= {max_period} from every "
              f"start phase; those that break the skeleton in the last third: {len(found)}")
        for q, pattern, ph, breaks, _ in found[:12]:
            text = "".join(str(pattern >> i & 1) for i in range(q))
            print(f"  period {q} pattern {text} start phase {ph} breaks {breaks}")
        q, pattern, ph, _, last = max(runs, key=lambda run: run[4])
        print(f"the last break of any of them is at step {last}, by period {q} pattern "
              f"{''.join(str(pattern >> i & 1) for i in range(q))} from start phase {ph}")
    elif args.mode == "lean":
        sys.stdout.write(lean_module())
    else:
        _, rank = module_certificate()
        same_tables = tables(rank, BITS) == lean_tables(LEAN_FILE)
        same_text = lean_module() == LEAN_FILE.read_text(encoding="utf-8")
        print("the tables of PhaseZero001.lean are these ranks" if same_tables else "the tables differ",
              file=sys.stderr)
        print("PhaseZero001.lean is the module this prints" if same_text else "the module text differs",
              file=sys.stderr)
        sys.exit(0 if same_tables and same_text else 1)


if __name__ == "__main__":
    main()
