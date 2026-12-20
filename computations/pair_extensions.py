"""The longest periodic extensions of the core pair x = 011111111, y = 110101010 of the two-column bound, for the
periods P = 9, 18, 27, ..., and the text of the Lean module PairLongExtensions, which checks four of them
(`findings/foundations/two-column-white-density.md`).

A periodic extension of period P of the core pair is a strip of columns of period P whose first two read x and y,
whose inner columns obey Rule 30 with their two neighbors and whose last column has a right neighbor at every time.
`computations/pair_extensions.c` finds the longest level by level in the column direction;
`computations/pair_density_extension.c`, which `pair_density.py right` runs, finds the same lengths breadth first
over pairs of columns. A longest extension of K columns, with one more column whose free cells are white, is a strip
of K + 1 columns that obeys Rule 30 in its columns 1 .. K - 1: the strips that the Lean module checks.

    python -m computations.pair_extensions 9 18 27 36 45 54 63 72   # the lengths: about 15 s
    python -m computations.pair_extensions 81 90 99 108 117         # about 15 minutes
    python -m computations.pair_extensions --lean > Rule30Open/Foundations/PairLongExtensions.lean   # about 15 s
"""

from __future__ import annotations

import argparse
import re
import subprocess

from functools import cache
from pathlib import Path


X, Y = "011111111", "110101010"  # time 0 first, 1 black
LEAN_PERIODS = (36, 54, 63, 72)  # the periods of the strips in PairLongExtensions
MAX_COLUMNS = 246                # the program keeps at most 244 columns right of x and y


@cache
def _binary() -> Path:
    """computations/pair_extensions.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("pair_extensions", ("-O2",))


@cache
def longest(P: int) -> tuple[int, tuple[str, ...]]:
    """The number of columns of the longest periodic extension of period P of the core pair, and one of them as
    columns of P letters, time 0 first."""
    run = subprocess.run([str(_binary()), X, Y, str(P), str(MAX_COLUMNS - 1)], stdout=subprocess.PIPE, text=True,
                         check=True)
    lines = run.stdout.split("\n")
    head = next(line for line in lines if line.startswith("longest"))
    assert "at least" not in head, f"the extensions of period {P} pass {MAX_COLUMNS} columns"
    K = int(head.split()[1])
    start = next(i for i, line in enumerate(lines) if line.startswith("extension"))
    assert lines[start].split() == ["extension", str(P), str(K)]
    columns = tuple(lines[start + 1:start + 1 + K])
    assert check(P, columns), P
    return K, columns


def check(P: int, columns: tuple[str, ...]) -> bool:
    """Whether the columns are a periodic extension of period P of the core pair, x and y at time 0: Rule 30 in the
    inner columns and a right neighbor at every time for the last."""
    c = [[int(ch) for ch in column] for column in columns]
    if any(len(column) != P for column in c) or len(c) < 2:
        return False
    if any(c[0][t] != int(X[t % 9]) or c[1][t] != int(Y[t % 9]) for t in range(P)):
        return False
    for j in range(1, len(c) - 1):
        if any(c[j][(t + 1) % P] != c[j - 1][t] ^ (c[j][t] | c[j + 1][t]) for t in range(P)):
            return False
    u, v = c[-2], c[-1]
    return all(not v[t] or v[(t + 1) % P] != u[t] for t in range(P))


def strip_masks(P: int, columns: tuple[str, ...]) -> list[int]:
    """The columns of the extension and one more to its right, white wherever the last column leaves it free, as
    P-bit masks, bit t the cell at time t."""
    c = [[int(ch) for ch in column] for column in columns]
    u, v = c[-2], c[-1]
    c.append([0 if v[t] else v[(t + 1) % P] ^ u[t] for t in range(P)])
    for j in range(1, len(c) - 1):
        assert all(c[j][(t + 1) % P] == c[j - 1][t] ^ (c[j][t] | c[j + 1][t]) for t in range(P))
    return [sum(bit << t for t, bit in enumerate(column)) for column in c]


HEADER = """module

public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Periodic extensions of the core pair of the periods {periods}

The core pair `x = 011111111`, `y = 110101010` (period 9, time 0 first, `1` black) attains the two-column white
density `5/18`. Each strip below is a time-periodic strip of columns whose columns `0, 1` read `x, y` and whose inner
columns obey Rule 30 at every time, a periodic extension of the core pair with one more column on its right:

{strips}

`check P n ms` tests the cells at the times `0 .. P - 1`; since the strips have period `P`, `strip_left` and
`strip_rule` carry the test to every time. The module is printed by `python -m computations.pair_extensions --lean`,
whose search also finds that each strip comes from a longest periodic extension of its period; only that they are
periodic extensions is checked here.

The natural-language argument is `PairLongExtensions.md`, beside this file.
-/

set_option Elab.async false

@[expose] public section

namespace Rule30Open

namespace PairLongExtensions

open Ruliology.CellularAutomata.Rule30Jen (rule)

/-- Column `x = 011111111` of the core pair at time `i` (`true` = black). -/
def xc (i : Nat) : Bool := i % 9 != 0

/-- Column `y = 110101010` of the core pair at time `i`. -/
def yc (i : Nat) : Bool := i % 9 == 0 || i % 9 == 1 || i % 9 == 3 || i % 9 == 5 || i % 9 == 7

/-- The cell at time `t` and column `j` of the `P`-periodic strip with column masks `ms` (bit `t` = time `t`). -/
def cell (P : Nat) (ms : List Nat) (t j : Nat) : Bool := (ms.getD j 0).testBit (t % P)

/-- At the times `0 .. P - 1`: the columns `0, 1` are `x, y`, and the columns `1 .. n` obey Rule 30. -/
def check (P n : Nat) (ms : List Nat) : Bool :=
  (List.range P).all fun r =>
    (cell P ms r 0 == xc r) && (cell P ms r 1 == yc r) &&
    (List.range n).all fun i =>
      cell P ms (r + 1) (i + 1) == rule (cell P ms r i) (cell P ms r (i + 1)) (cell P ms r (i + 2))

theorem cell_mod (P : Nat) (ms : List Nat) (t j : Nat) : cell P ms t j = cell P ms (t % P) j := by
  unfold cell
  rw [Nat.mod_mod]

theorem cell_succ_mod (P : Nat) (ms : List Nat) (t j : Nat) :
    cell P ms (t + 1) j = cell P ms (t % P + 1) j := by
  unfold cell
  congr 1
  rw [Nat.add_mod t 1 P, Nat.add_mod (t % P) 1 P, Nat.mod_mod]

theorem check_at {{P n : Nat}} {{ms : List Nat}} (hP : 0 < P) (h : check P n ms = true) (t : Nat) :
    (cell P ms (t % P) 0 == xc (t % P)) && (cell P ms (t % P) 1 == yc (t % P)) &&
    (List.range n).all (fun i => cell P ms (t % P + 1) (i + 1) ==
      rule (cell P ms (t % P) i) (cell P ms (t % P) (i + 1)) (cell P ms (t % P) (i + 2))) = true := by
  unfold check at h
  rw [List.all_eq_true] at h
  exact h (t % P) (List.mem_range.2 (Nat.mod_lt _ hP))

/-- The columns `0, 1` of a checked strip are `x, y` at every time (the period is a multiple of 9). -/
theorem strip_left {{P n : Nat}} {{ms : List Nat}} (hP : 0 < P) (h9 : 9 ∣ P) (h : check P n ms = true) (t : Nat) :
    cell P ms t 0 = xc t ∧ cell P ms t 1 = yc t := by
  have hr := check_at hP h t
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  have e : xc (t % P) = xc t := by unfold xc; rw [Nat.mod_mod_of_dvd t h9]
  have e' : yc (t % P) = yc t := by unfold yc; rw [Nat.mod_mod_of_dvd t h9]
  rw [cell_mod P ms t 0, cell_mod P ms t 1, ← e, ← e']
  exact ⟨hr.1.1, hr.1.2⟩

/-- A checked strip obeys Rule 30 in its columns `1 .. n` at every time. -/
theorem strip_rule {{P n : Nat}} {{ms : List Nat}} (hP : 0 < P) (h : check P n ms = true) (t j : Nat)
    (h1 : 1 ≤ j) (h2 : j ≤ n) :
    cell P ms (t + 1) j = rule (cell P ms t (j - 1)) (cell P ms t j) (cell P ms t (j + 1)) := by
  have hr := check_at hP h t
  simp only [Bool.and_eq_true] at hr
  have hi := List.all_eq_true.1 hr.2 (j - 1) (List.mem_range.2 (by omega))
  simp only [beq_iff_eq] at hi
  have ej : j - 1 + 1 = j := by omega
  have ej2 : j - 1 + 2 = j + 1 := by omega
  rw [ej, ej2] at hi
  rw [cell_succ_mod P ms t j, cell_mod P ms t (j - 1), cell_mod P ms t j, cell_mod P ms t (j + 1)]
  exact hi
"""

STRIP = """
/-- The {columns} columns of the {P}-periodic strip `ext{P}`, as {P}-bit masks. -/
def ext{P}_masks : List Nat := [{masks}]

/-- **Kernel computation**: the strip `ext{P}` starts with `x, y` and obeys Rule 30 in its columns `1 .. {n}`. -/
theorem ext{P}_check : check {P} {n} ext{P}_masks = true := by decide +kernel

/-- The columns `0, 1` of `ext{P}` are the core pair `x, y` at every time. -/
theorem ext{P}_left (t : Nat) : cell {P} ext{P}_masks t 0 = xc t ∧ cell {P} ext{P}_masks t 1 = yc t :=
  strip_left (by decide) ⟨{nine}, rfl⟩ ext{P}_check t

/-- **The {P}-periodic strip `ext{P}` of {columns} columns obeys Rule 30 in its columns `1 .. {n}` at every time.** -/
theorem ext{P}_rule (t j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ {n}) :
    cell {P} ext{P}_masks (t + 1) j =
      rule (cell {P} ext{P}_masks t (j - 1)) (cell {P} ext{P}_masks t j) (cell {P} ext{P}_masks t (j + 1)) :=
  strip_rule (by decide) ext{P}_check t j h1 h2
"""


def render(strips: dict[int, list[int]]) -> str:
    """The text of the Lean module for the strips, keyed by period, each a list of column masks."""
    periods = sorted(strips)
    named = ", ".join(str(P) for P in periods[:-1]) + f" and {periods[-1]}"
    listed = "\n".join(f"* `ext{P}`: period {P}, {len(strips[P])} columns `0 .. {len(strips[P]) - 1}`, Rule 30 in the "
                       f"columns `1 .. {len(strips[P]) - 2}`." for P in periods)
    text = HEADER.format(periods=named, strips=listed)
    for P in periods:
        ms = strips[P]
        text += STRIP.format(P=P, columns=len(ms), n=len(ms) - 2, nine=P // 9, masks=", ".join(map(str, ms)))
    return text + "\nend PairLongExtensions\n\nend Rule30Open\n"


def lean_module() -> str:
    """The module PairLongExtensions: a longest periodic extension of each period of `LEAN_PERIODS`."""
    return render({P: strip_masks(P, longest(P)[1]) for P in LEAN_PERIODS})


def masks_in(text: str) -> dict[int, list[int]]:
    """The column masks of the strips of a module text, keyed by period."""
    return {int(P): [int(m) for m in masks.split(", ")]
            for P, masks in re.findall(r"def ext(\d+)_masks : List Nat := \[([0-9, ]+)\]", text)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("periods", nargs="*", type=int, help="periods, multiples of 9")
    parser.add_argument("--lean", action="store_true", help="print the module PairLongExtensions")
    args = parser.parse_args()
    if args.lean:
        print(lean_module(), end="")
    for P in args.periods:
        print(f"P={P}: the longest periodic extension of the core pair has {longest(P)[0]} columns", flush=True)


if __name__ == "__main__":
    main()
