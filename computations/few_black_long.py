"""Starts of the zero-boundary left half with few black cells that keep depth 1 black for long, found by a beam search,
and the module `Rule30Open.PeriodTwo.FewBlackLong`, which checks two of them: 117 black cells to step 1000 and 232
black cells to step 2000.

A start of the zero-boundary left half (the kit's `Rule30ZeroBoundary.zrow`) is packed into an integer y whose bit
k - 1 is depth k, and one step is `held(y) = (y >> 1) ^ (y | (y << 1))` (`few_black.held`). The trace of y is bit 0 of
y, held(y), held(held(y)), ...; the trace at step t reads only the bits 0 .. t of y, so a seed prefix of length n fixes
the first n trace bits. A K-prefix of length n is a seed prefix whose trace is black at every even step below n. Taken
as a start, with every deeper cell white, a K-prefix of length n and weight w (number of black cells) keeps depth 1
black at every even step below n, so the horizon H(w) of `few_black` is larger than n.

`beam` runs `computations/few_black_long.c`: at each length it keeps the `width` K-prefixes of least weight (ties
broken by a seeded random key, then by the order in which the prefixes are made) and extends each by both values of the
next bit, computing the next trace bit from the antidiagonal of the space-time diagram in O(n) word operations. A beam
gives upper bounds on the least weight of a K-prefix of each length, so lower bounds on H; it is exact while it keeps
every K-prefix, through length 33 at width 2^16.

`lean_module` runs the beam at width 100,000 to length 2000 with seed 1 and prints the module from its prefixes of
least weight at lengths 1000 and 2000.

    python -m computations.few_black_long --table      # the least weight kept at every 100 steps to 2000: 2 to 3 min
    python -m computations.few_black_long --lean > Rule30Open/PeriodTwo/FewBlackLong.lean   # the module: 2 to 3 min
"""

from __future__ import annotations

import argparse
import subprocess
import sys

from functools import cache
from pathlib import Path

from tqdm.auto import tqdm

from computations.few_black import first_white


WIDTH = 100_000  # the prefixes kept at each length
LENGTH = 2000  # the length of the search
SEED = 1  # the seed of the random keys that break ties of weight
EVERY = 100  # the lengths whose first prefix the search prints
LENGTHS = (1000, 2000)  # the lengths whose prefixes the module checks


@cache
def _binary() -> Path:
    """computations/few_black_long.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("few_black_long", ("-O2", "-w"))


@cache
def beam(width: int, length: int, seed: int, every: int,
         progress: bool = False) -> tuple[dict[int, int], dict[int, tuple[int, ...]]]:
    """The beam search to `length`: the least weight kept at every even length, and the black bits (lowest first) of
    the first prefix kept at every even length that is a multiple of `every` or equal to `length`. With `progress`, a
    bar over the lengths goes to stderr."""
    command = [str(_binary()), str(width), str(length), str(seed), str(every)]
    proc = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
    assert proc.stdout is not None
    bar = tqdm(total=length, desc=f"beam to {length}", file=sys.stderr, disable=not progress, leave=False)
    least: dict[int, int] = {}
    prefixes: dict[int, tuple[int, ...]] = {}
    for line in proc.stdout:
        fields = line.split()
        if fields[0] == "L":
            least[int(fields[1])] = int(fields[2])
            bar.update(int(fields[1]) - bar.n)
        elif fields[0] == "W":
            bits = tuple(int(b) for b in fields[3].split(",") if b)
            if len(bits) != int(fields[2]):
                raise ValueError(f"the prefix of length {fields[1]} does not have weight {fields[2]}")
            prefixes[int(fields[1])] = bits
        else:
            raise ValueError(f"the search stopped: {line.strip()}")
    bar.close()
    if proc.wait() != 0:
        raise subprocess.CalledProcessError(proc.returncode, command)
    return least, prefixes


def start_of(bits: tuple[int, ...]) -> int:
    """The start black exactly at the given bits."""
    return sum(1 << b for b in bits)


HEAD = '''module

public import Rule30Open.PeriodTwo.FewBlack

/-!
# Starts with few black cells that keep depth `1` black for long: {w0} cells to step `{n0}`, {w1} to step `{n1}`

`FewBlack` proves `Q01` for every start of the zero-boundary left half (`Rule30ZeroBoundary.zrow`) with at most twelve
black cells: each has a white cell at depth `1` at some even step `< 83`, and `83` is the least such bound, the horizon
`H(12)`. This module shows two starts with more black cells that keep depth `1` black for far longer.

* **`DiesBefore M H`.** Every start black only at depths in a list of at most `M` entries has a white cell at depth `1`
  at some even step `< H`, so `H(M) ≤ H`. `FewBlack.q01_twelve_black` is `DiesBefore 12 83` (`diesBefore_twelve`).
* **`black_{w0}_to_{n0}`, `not_diesBefore_{w0}_{n0}`.** The start black exactly at the {w0} depths of `depths{n0}`, all
  at most `{t0}`, keeps depth `1` black at every even step `< {n0}`; so `DiesBefore {w0} {n0}` is false.
* **`black_{w1}_to_{n1}`, `not_diesBefore_{w1}_{n1}`.** The start black exactly at the {w1} depths of `depths{n1}`, all
  at most `{t1}`, keeps depth `1` black at every even step `< {n1}`; so `DiesBefore {w1} {n1}` is false.
* **The check.** `survives{n0}` and `survives{n1}` evaluate `FewBlack.firstEven` in the kernel, and
  `zrow_black_of_firstEven` turns a full run of `firstEven` into black cells of `zrow`.

The starts are printed by `python -m computations.few_black_long --lean`, from a beam search for seed prefixes with few
black cells.

The natural-language argument is `FewBlackLong.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlackLong

open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundarySmall FewBlack

/-! ### Black cells from a full run of `firstEven` -/

/-- **`DiesBefore M H`.** Every start black only at depths in a list of at most `M` entries has a white cell at depth
`1` at some even step `< H`. -/
def DiesBefore (M H : Nat) : Prop :=
  ∀ (L : Nat → Bool) (l : List Nat), l.length ≤ M → (∀ k, 1 ≤ k → L k = true → k ∈ l) →
    ∃ j, 2 * j < H ∧ zrow L (2 * j) 1 = false

/-- `FewBlack.q01_twelve_black` in this form. -/
theorem diesBefore_twelve : DiesBefore 12 83 := q01_twelve_black

/-- If `firstEven n t r = t + n`, bit `0` of `prun r i` is `1` at every `i < n` with `t + i` even. -/
theorem black_of_firstEven : ∀ n t r, firstEven n t r = t + n →
    ∀ i, i < n → (t + i) % 2 = 0 → prun r i % 2 = 1 := by
  intro n
  induction n with
  | zero => intro t r _ i hi; omega
  | succ n ih =>
    intro t r h i hi hev
    by_cases hc : (t % 2 == 0 && r % 2 == 0) = true
    · simp only [firstEven, hc, ↓reduceIte] at h; omega
    · have he : firstEven (n + 1) t r = firstEven n (t + 1) (pstep r) := by
        simp only [firstEven, hc, Bool.false_eq_true, ↓reduceIte]
      rw [he] at h
      cases i with
      | zero =>
        have hnot : ¬ (t % 2 = 0 ∧ r % 2 = 0) := by simpa using hc
        simp only [prun]; omega
      | succ i =>
        rw [prun_succ]
        exact ih (t + 1) (pstep r) (by omega) i (by omega) (by rw [show t + 1 + i = t + (i + 1) by omega]; exact hev)

/-- Depth `1` of the start `toFun r` is black at every even step `< n` when `firstEven n 0 r = n`. -/
theorem zrow_black_of_firstEven {n r : Nat} (h : firstEven n 0 r = n) :
    ∀ j, 2 * j < n → zrow (toFun r) (2 * j) 1 = true := by
  intro j hj
  rw [run_toFun]
  have hb := black_of_firstEven n 0 r (by simpa using h) (2 * j) hj (by omega)
  simp [toFun, Nat.testBit_zero, hb]

/-- The black depths of `toFun y` are exactly the entries of `l` once they are at depths up to `top`, beyond which `y`
is white and `l` has no entry. -/
theorem black_iff_of_le {y top : Nat} {l : List Nat} (hy : y < 2 ^ top) (hl : ∀ k ∈ l, k ≤ top)
    (h : ∀ k, k < top + 1 → 1 ≤ k → (toFun y k = true ↔ k ∈ l)) :
    ∀ k, 1 ≤ k → (toFun y k = true ↔ k ∈ l) := by
  intro k hk
  by_cases hkt : k ≤ top
  · exact h k (by omega) hk
  · rw [toFun_high hy (by omega)]
    exact ⟨fun h => Bool.noConfusion h, fun hm => absurd (hl k hm) hkt⟩

/-- A start black only at depths of `l` that keeps depth `1` black at every even step `< H` refutes
`DiesBefore l.length H`. -/
theorem not_diesBefore {y H : Nat} {l : List Nat} (hl : ∀ k, 1 ≤ k → toFun y k = true → k ∈ l)
    (h : ∀ j, 2 * j < H → zrow (toFun y) (2 * j) 1 = true) : ¬ DiesBefore l.length H := by
  intro hd
  obtain ⟨j, hj, hw⟩ := hd (toFun y) l (Nat.le_refl _) hl
  rw [h j hj] at hw
  exact Bool.noConfusion hw
'''

WITNESS = '''
/-! ### {w} black cells to step `{n}` -/

/-- A start with {w} black cells (bit `k - 1` is depth `k`). -/
def start{n} : Nat := {y}

/-- The depths of the black cells of `start{n}`. -/
def depths{n} : List Nat := {depths}

theorem survives{n} : firstEven {n} 0 start{n} = {n} := by decide +kernel

theorem depths{n}_low : ∀ k, k < {t} + 1 → 1 ≤ k → (toFun start{n} k = true ↔ k ∈ depths{n}) := by
  decide +kernel

theorem depths{n}_le : ∀ k ∈ depths{n}, k ≤ {t} := by decide +kernel

theorem start{n}_lt : start{n} < 2 ^ {t} := by decide +kernel

/-- **{w} black cells to step `{n}`.** The start `start{n}` is black exactly at the {w} depths of `depths{n}`, and it
keeps depth `1` black at every even step `< {n}`. -/
theorem black_{w}_to_{n} : depths{n}.length = {w} ∧
    (∀ k, 1 ≤ k → (toFun start{n} k = true ↔ k ∈ depths{n})) ∧
    ∀ j, 2 * j < {n} → zrow (toFun start{n}) (2 * j) 1 = true :=
  ⟨by decide +kernel, black_iff_of_le start{n}_lt depths{n}_le depths{n}_low, zrow_black_of_firstEven survives{n}⟩

/-- **`DiesBefore {w} {n}` is false**: some start with {w} black cells keeps depth `1` black at every even step
`< {n}`, so `H({w}) > {n}`. -/
theorem not_diesBefore_{w}_{n} : ¬ DiesBefore {w} {n} := by
  have h := not_diesBefore (fun k hk hy => (black_{w}_to_{n}.2.1 k hk).1 hy) black_{w}_to_{n}.2.2
  rwa [black_{w}_to_{n}.1] at h
'''

TAIL = '''
end FewBlackLong
end Rule30Open
'''


def fill(template: str, values: dict[str, object]) -> str:
    """The template with every `{key}` replaced by its value."""
    for key, value in values.items():
        template = template.replace("{" + key + "}", str(value))
    return template


def lean_witness(n: int, bits: tuple[int, ...]) -> str:
    """The section of the module that checks the start black exactly at `bits` to step n."""
    y = start_of(bits)
    if first_white(y, n) < n:
        raise ValueError(f"the start of length {n} turns depth 1 white before step {n}")
    depths = "[" + ", ".join(str(b + 1) for b in bits) + "]"
    return fill(WITNESS, {"w": len(bits), "n": n, "y": y, "depths": depths, "t": max(bits) + 1})


def lean_module(width: int = WIDTH, length: int = LENGTH, seed: int = SEED, lengths: tuple[int, int] = LENGTHS,
                progress: bool = False) -> str:
    """The text of `Rule30Open/PeriodTwo/FewBlackLong.lean`."""
    _, prefixes = beam(width, length, seed, EVERY, progress)
    (n0, b0), (n1, b1) = ((n, prefixes[n]) for n in lengths)
    head = fill(HEAD, {"n0": n0, "w0": len(b0), "t0": max(b0) + 1, "n1": n1, "w1": len(b1), "t1": max(b1) + 1})
    return head + lean_witness(n0, b0) + lean_witness(n1, b1) + TAIL


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--table", action="store_true", help="print the least weight kept at every 100 steps")
    parser.add_argument("--lean", action="store_true", help="print the module FewBlackLong.lean")
    args = parser.parse_args()
    if args.lean:
        sys.stdout.write(lean_module(progress=True))
        return
    if args.table:
        least, prefixes = beam(WIDTH, LENGTH, SEED, EVERY, progress=True)
        print("length n  least weight w kept  n / w   first white even step of its prefix as a start")
        for n in sorted(prefixes):
            y = start_of(prefixes[n])
            print(f"{n:8d} {least[n]:20d} {n / least[n]:6.2f}   {first_white(y, 4 * n)}")
        return
    parser.print_help()


if __name__ == "__main__":
    main()
