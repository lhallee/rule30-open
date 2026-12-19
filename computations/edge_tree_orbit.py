"""The branch tree of the right-edge map walked by orbits of rotations, cut into chunks for the Lean kernel, and the
module `Rule30Open.Frames.EdgeTreeOrbit`, which proves that a code of period dividing 128 is rain.

`computations/edge_tree.py` walks the tree T_L of light-return words from the branch state by orbits of the even time
rotations. The Lean checker `deadO` of the module walks the same orbits on bit masks: a state carries the rotation by
`s` that fixes its two columns (`s = 2` at the root), the next column has the two solutions `w0` (bit 0 white) and
`w1` (bit 0 black), and either the rotation fixes both, and both are walked with `s`, or it swaps them, and only `w0`
is walked, with `2s`. `orbit_walk` repeats that walk exactly, with the same masks, and records the size of every large
subtree under the path that reaches it: the bits of the path, one per level, `1` where the walk takes `w1`.

The kernel keeps every reduction of one theorem in memory, about 90 kB per node of the walk at period 128, so the walk
of 1,121,550 nodes is cut: `choose_cuts` cuts the largest subtrees of at most `BUDGET` nodes whose parent has more, until
the rest of the tree has at most `BUDGET` nodes. `cut_tree` arranges the cut paths as a tree (`CutTree` in the module),
so that the walk of the rest pays one step per level of that tree to skip them, and `chunks` groups consecutive cuts,
in the order of the tree's paths, into theorems of at most `BUDGET` nodes, counting the steps that reach each cut from
the root. `lean_module` prints the module: the checker, its soundness, the cut list and its tree, one theorem per
chunk, the walk of the rest, and the classification.

    python -m computations.edge_tree_orbit                 # the walk at period 128 and its cuts: a few seconds
    python -m computations.edge_tree_orbit --lean > Rule30Open/Frames/EdgeTreeOrbit.lean   # the module: a few seconds
"""

from __future__ import annotations

import argparse
import sys

from dataclasses import dataclass
from typing import Callable

from tqdm.auto import tqdm


K = 7  # the module's period is 2^K = 128
FUEL = 2033  # one more than the depth 2,032 of the tree
BUDGET = 30_000  # the most nodes walked in one kernel check
THRESHOLD = 100  # the smallest subtree whose size the walk records


def masks(k: int) -> tuple[Callable[[int], bool], Callable[[bool, int], int], Callable[[int, int], int]]:
    """The module's `parM k`, `integM k` and `rotM k` on numbers below 2^(2^k)."""
    width = 1 << k
    modulus = 1 << width
    full = modulus - 1

    def par(x: int) -> bool:
        return bin(x & full).count("1") % 2 == 1

    def integ(b: bool, g: int) -> int:
        x = g
        for j in range(k):
            x ^= x << (1 << j)
        return ((full if b else 0) ^ (x << 1)) % modulus

    def rot(s: int, x: int) -> int:
        r = s % width
        return ((x >> r) | (x << (width - r))) % modulus

    return par, integ, rot


def alt_mask(b: bool, n: int) -> int:
    """The module's `altMask b n`: n values alternating from b."""
    return sum(1 << i for i in range(n) if (i % 2 == 0) == b)


@dataclass(frozen=True)
class Walk:
    visits: int  # nodes of the walk, one per orbit
    depth: int  # the deepest level reached
    sizes: dict[tuple[int, int], int]  # (length, bits) of a path -> nodes of its subtree, for subtrees of >= threshold


def children(k: int, s: int, v: int, w: int) -> list[tuple[int, int, int]] | None:
    """The children (bit, s, next column) that `deadO` walks from the state (s, v, w), [] at a leaf, None when the
    rotation check fails."""
    par, integ, rot = masks(k)
    g = w | v
    if par(g):
        return []
    w0, w1 = integ(False, g), integ(True, g)
    r0, r1 = rot(s, w0), rot(s, w1)
    if r0 == w0 and r1 == w1:
        return [(0, s, w0), (1, s, w1)]
    if r0 == w1 and r1 == w0:
        return [(0, 2 * s, w0)]
    return None


def orbit_walk(k: int, fuel: int, threshold: int = 1, progress: bool = False) -> Walk:
    """The walk of `deadO k fuel 2` from (altMask false, altMask false), depth first, with the sizes of the subtrees of
    at least `threshold` nodes. Raises ValueError if the fuel runs out or a rotation check fails."""
    par, integ, rot = masks(k)
    root = alt_mask(False, 1 << k)
    # a frame: [fuel, s, v, w, length, bits, children or None, next child, subtree size]
    stack: list[list] = [[fuel, 2, root, root, 0, 0, None, 0, 1]]
    sizes: dict[tuple[int, int], int] = {}
    visits = depth = 0
    bar = tqdm(total=None, disable=not progress, desc="nodes", mininterval=1.0)
    while stack:
        top = stack[-1]
        if top[6] is None:
            visits += 1
            bar.update(1)
            n, s, v, w, length, bits = top[:6]
            depth = max(depth, length)
            if n == 0:
                raise ValueError("the fuel runs out")
            g = w | v
            if par(g):
                top[6] = []
            else:
                w0, w1 = integ(False, g), integ(True, g)
                r0, r1 = rot(s, w0), rot(s, w1)
                if r0 == w0 and r1 == w1:
                    top[6] = [(n - 1, s, w, w0, length + 1, bits), (n - 1, s, w, w1, length + 1, bits | 1 << length)]
                elif r0 == w1 and r1 == w0:
                    top[6] = [(n - 1, 2 * s, w, w0, length + 1, bits)]
                else:
                    raise ValueError("a rotation check fails")
        if top[7] < len(top[6]):
            child = top[6][top[7]]
            top[7] += 1
            stack.append([*child, None, 0, 1])
        else:
            stack.pop()
            if top[8] >= threshold:
                sizes[(top[4], top[5])] = top[8]
            if stack:
                stack[-1][8] += top[8]
    bar.close()
    return Walk(visits, depth, sizes)


def choose_cuts(walk: Walk, budget: int) -> list[tuple[tuple[int, int], int]]:
    """The cut subtrees, largest first: subtrees of at most `budget` nodes whose parent has more, until the rest of the
    walk has at most `budget` nodes. `walk.sizes` must hold every subtree of more than `budget` nodes and every subtree
    that is cut."""
    candidates = []
    for (length, bits), size in walk.sizes.items():
        if 0 < length and size <= budget:
            parent = (length - 1, bits & ((1 << (length - 1)) - 1))
            if walk.sizes.get(parent, 0) > budget:
                candidates.append((size, length, bits))
    candidates.sort(key=lambda c: (-c[0], c[1], c[2]))
    cuts, rest = [], walk.visits
    for size, length, bits in candidates:
        if rest <= budget:
            break
        cuts.append(((length, bits), size))
        rest -= size
    if rest > budget:
        raise ValueError("the rest of the walk does not fit in the budget")
    return cuts


def chunks(cuts: list[tuple[tuple[int, int], int]], budget: int) -> list[tuple[int, int]]:
    """Consecutive runs (start, count) of the cut list whose subtrees and paths from the root total at most `budget`
    nodes, each run as long as it can be."""
    runs, start, total = [], 0, 0
    for i, ((length, _), size) in enumerate(cuts):
        cost = size + length
        if i > start and total + cost > budget:
            runs.append((start, i - start))
            start, total = i, 0
        total += cost
    if start < len(cuts):
        runs.append((start, len(cuts) - start))
    return runs


def rest_size(walk: Walk, cuts: list[tuple[tuple[int, int], int]]) -> int:
    """Nodes of the walk outside the cut subtrees, each cut node itself left out too."""
    return walk.visits - sum(size for _, size in cuts)


Tree = tuple  # ("cut",), ("none",), ("seg", l, b, t) or ("fork", t0, t1), as the module's `CutTree`


def cut_tree(paths: list[tuple[int, int]]) -> Tree:
    """The tree of disjoint cut paths (length, bits), with the levels where the paths neither split nor end merged into
    segments."""
    if not paths:
        return ("none",)
    if any(length == 0 for length, _ in paths):
        assert len(paths) == 1, "a cut path ends inside another cut"
        return ("cut",)
    zero = [(length - 1, bits >> 1) for length, bits in paths if bits & 1 == 0]
    one = [(length - 1, bits >> 1) for length, bits in paths if bits & 1 == 1]
    if zero and one:
        return ("fork", cut_tree(zero), cut_tree(one))
    levels, bits, rest = 0, 0, paths
    while True:
        bits |= (rest[0][1] & 1) << levels
        levels += 1
        rest = [(length - 1, b >> 1) for length, b in rest]
        if any(length == 0 for length, _ in rest) or len({b & 1 for _, b in rest}) > 1:
            return ("seg", levels - 1, bits, cut_tree(rest))


def tree_paths(tree: Tree) -> list[tuple[int, int]]:
    """The module's `CutTree.paths`."""
    if tree[0] == "cut":
        return [(0, 0)]
    if tree[0] == "none":
        return []
    if tree[0] == "seg":
        _, levels, bits, below = tree
        return [(length + levels + 1, bits % (1 << (levels + 1)) + (1 << (levels + 1)) * b)
                for length, b in tree_paths(below)]
    return ([(length + 1, 2 * b) for length, b in tree_paths(tree[1])]
            + [(length + 1, 2 * b + 1) for length, b in tree_paths(tree[2])])


def lean_tree(tree: Tree) -> list[str]:
    """The tree as Lean definitions, one per fork, children first, the last one `cutTree`."""
    defs: list[str] = []

    def term(node: Tree) -> str:
        if node[0] == "cut":
            return ".cut"
        if node[0] == "none":
            return ".none"
        if node[0] == "seg":
            return f"(.seg {node[1]} {node[2]} {term(node[3])})"
        left, right = term(node[1]), term(node[2])
        name = f"cutTree_{len(defs)}"
        defs.append(f"def {name} : CutTree := .fork {left} {right}")
        return name

    root = term(tree)
    defs.append(f"/-- The tree of the cut paths. -/\ndef cutTree : CutTree := {root}")
    return defs


HEADER = r'''module

public import Rule30Open.Frames.EdgeTreeMask

/-!
# The branch tree walked by orbits of rotations, and period @@L@@ of the right-edge map

Rotating a code in time maps the branch tree of `EdgeTreeMask` to itself, so a walk needs only one walk of each orbit.
`rotM k s x` rotates the `2^k` low bits of `x` by `s`; on the column masks of a code of period `2^k` it gives the column
masks of the code `iter s c`, the code `s` steps later (`rot_col`). `deadO k n s v w` walks from a state whose two
columns are fixed by the rotation by `s`. The next column has two solutions, `w₀` from bit 0 white and `w₁` from bit 0
black. Either the rotation by `s` fixes both, and both are walked with `s` kept, or it swaps them, and then the walk
through `w₁` is the rotation of the walk through `w₀`, so only `w₀` is walked, with `2s`. The checker tests which case
holds, and fails if neither does.

* `deadO_sound`: **for every `k`, `s` and every code with `iter (2^k) c = c` whose columns `e` and `e + 1` are fixed by
  the rotation by `s`, `deadO k n s` is false at those columns.** Where the walk leaves out `w₁`, the proof follows the
  code `iter s c`, which takes `w₀` there.
* `deadOT_sound`: the walk `deadOT` skips a list of cut subtrees, given by their paths from the root (`follow`), and it
  and `deadO` at the end of every cut path give `deadO` at the root.
* `period_@@L@@`: **a code with bit 0 black and `iter @@L@@ c = c` is `rainA` or `rainB`**, from
  `EdgeTree.rain_or_branch`, `deadO_sound`, and kernel evaluations of the walk from the branch state
  `(altMask false @@L@@, altMask false @@L@@)` in @@NCHUNKS@@ chunks (`chunk_0` to `chunk_@@LASTCHUNK@@`) and the rest
  (`rest_dead`). A branch state that starts black is the one that starts white, one step later.
* `rain_of_period_@@L2@@`: **a code with bit 0 black and `iter L c = c`, with `L % @@L2@@ ≠ 0`, is `rainA` or
  `rainB`**, through `EdgeOddPeriods.pow_two_period`.
* `rain_of_return_@@L2@@`: **a row white right of a black cell `r` that returns after `L` steps moved `L` cells right,
  with `L % @@L2@@ ≠ 0`, has the code `rainA` or `rainB` at `r`.**

The cut list and the chunks are printed by `python -m computations.edge_tree_orbit --lean`.

The natural-language argument is `EdgeTreeOrbit.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks of the chunks would otherwise run in parallel and add up their memory.
set_option Elab.async false

namespace Rule30Open.Frames.EdgeTreeOrbit

open Rule30Open.Frames.EdgeTree
open Rule30Open.Frames.EdgeTreeMask
open Ruliology.CellularAutomata.Rule30FrozenRuler (iter iter_add)

/-- The `2^k` low bits of `x` rotated by `s`: bit `i < 2^k` of the result is bit `(i + s) % 2^k` of `x`. -/
def rotM (k s x : Nat) : Nat :=
  ((x >>> (s % 2 ^ k)) ||| (x <<< (2 ^ k - s % 2 ^ k))) % 2 ^ 2 ^ k

/-- True when no walk of columns of width `2^k` of length `fuel` starts at `(v, w)`, checked on one walk of each orbit
of the rotations by multiples of `s`. -/
def deadO (k : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n + 1, s, v, w =>
    if parM k (w ||| v) then true
    else if (rotM k s (integM k false (w ||| v)) == integM k false (w ||| v) &&
        rotM k s (integM k true (w ||| v)) == integM k true (w ||| v)) then
      deadO k n s w (integM k false (w ||| v)) && deadO k n s w (integM k true (w ||| v))
    else
      rotM k s (integM k false (w ||| v)) == integM k true (w ||| v) &&
        rotM k s (integM k true (w ||| v)) == integM k false (w ||| v) &&
        deadO k n (2 * s) w (integM k false (w ||| v))

/-- The state `(fuel, s, v, w)` at the end of the path of length `l` whose bit `i` is the choice at level `i` (`1` for
`w₁`; the bit is not read where the walk has one child). -/
def follow (k : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, _, n, s, v, w => (n, s, v, w)
  | l + 1, b, n, s, v, w =>
    if (rotM k s (integM k false (w ||| v)) == integM k false (w ||| v) &&
        rotM k s (integM k true (w ||| v)) == integM k true (w ||| v)) then
      follow k l (b / 2) (n - 1) s w (if b % 2 == 1 then integM k true (w ||| v) else integM k false (w ||| v))
    else follow k l (b / 2) (n - 1) (2 * s) w (integM k false (w ||| v))

/-- `deadO` at a state. -/
def deadOF (k : Nat) (x : Nat × Nat × Nat × Nat) : Bool := deadO k x.1 x.2.1 x.2.2.1 x.2.2.2

/-- The cut subtrees of a walk, as a tree of their paths: `cut` ends a path, `none` has no path below it, `seg l b t`
follows the bits of `b` (bit `i` at level `i`) for `l + 1` levels and then `t`, and `fork t₀ t₁` has paths below both
children, `t₀` below the solution from bit 0 white. -/
inductive CutTree where
  | cut : CutTree
  | none : CutTree
  | seg : Nat → Nat → CutTree → CutTree
  | fork : CutTree → CutTree → CutTree

namespace CutTree

/-- Whether a path ends here. -/
def isCut : CutTree → Bool
  | cut => true
  | _ => false

/-- Whether no path goes below. -/
def isNone : CutTree → Bool
  | none => true
  | _ => false

/-- The bit of the first level of a segment (`false` otherwise). -/
def firstBit : CutTree → Bool
  | seg _ b _ => b % 2 == 1
  | _ => false

/-- The paths below the child with bit `c`. -/
def down (c : Bool) : CutTree → CutTree
  | seg 0 b t => if (b % 2 == 1) == c then t else none
  | seg (l + 1) b t => if (b % 2 == 1) == c then seg l (b / 2) t else none
  | fork t₀ t₁ => if c then t₁ else t₀
  | _ => none

/-- The cut paths `(length, bits)`, as `follow` reads them. -/
def paths : CutTree → List (Nat × Nat)
  | cut => [(0, 0)]
  | none => []
  | seg l b t => t.paths.map fun p => (p.1 + (l + 1), b % 2 ^ (l + 1) + 2 ^ (l + 1) * p.2)
  | fork t₀ t₁ => t₀.paths.map (fun p => (p.1 + 1, 2 * p.2)) ++ t₁.paths.map (fun p => (p.1 + 1, 2 * p.2 + 1))

end CutTree

/-- `deadO`, skipping the subtrees at the ends of the paths of `t`. Where the walk has one child, the paths go on
through it whatever their bit. -/
def deadOT (k : Nat) : Nat → CutTree → Nat → Nat → Nat → Bool
  | 0, t, _, _, _ => t.isCut
  | n + 1, t, s, v, w =>
    if t.isCut then true
    else if t.isNone then deadO k (n + 1) s v w
    else if parM k (w ||| v) then true
    else if (rotM k s (integM k false (w ||| v)) == integM k false (w ||| v) &&
        rotM k s (integM k true (w ||| v)) == integM k true (w ||| v)) then
      deadOT k n (t.down false) s w (integM k false (w ||| v)) &&
        deadOT k n (t.down true) s w (integM k true (w ||| v))
    else
      rotM k s (integM k false (w ||| v)) == integM k true (w ||| v) &&
        rotM k s (integM k true (w ||| v)) == integM k false (w ||| v) &&
        deadOT k n (t.down t.firstBit) (2 * s) w (integM k false (w ||| v))
'''

PROOFS = r'''
/-! ### Rotations of a periodic code -/

theorem iter_period {k : Nat} {d : Nat → Bool} (hp : iter (2 ^ k) d = d) (q m : Nat) :
    iter (2 ^ k * q + m) d = iter m d := by
  rw [iter_add, LightReturnClassified.iter_mul_of d (2 ^ k) hp q]

theorem iter_shift_periodic {k : Nat} {d : Nat → Bool} (hp : iter (2 ^ k) d = d) (s : Nat) :
    iter (2 ^ k) (iter s d) = iter s d := by
  rw [← iter_add, show s + 2 ^ k = 2 ^ k + s from Nat.add_comm _ _, iter_add, hp]

/-- **Rotating the column masks of a periodic code** gives the column masks of the code `s` steps later. -/
theorem rot_col {k : Nat} {d : Nat → Bool} (hp : iter (2 ^ k) d = d) (s j : Nat) :
    rotM k s (mask (col d j) (2 ^ k)) = mask (col (iter s d) j) (2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hr : s % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hcol : col (iter s d) j i = col d j (s % 2 ^ k + i) := by
    show iter i (iter s d) j = iter (s % 2 ^ k + i) d j
    rw [← iter_add, show s + i = 2 ^ k * (s / 2 ^ k) + (s % 2 ^ k + i) by
      have := Nat.div_add_mod s (2 ^ k); omega, iter_period hp]
  unfold rotM
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, mask_testBit,
    mask_testBit, mask_testBit, hcol]
  by_cases hi : i < 2 ^ k
  · by_cases hw : s % 2 ^ k + i < 2 ^ k
    · have hn : ¬ (i ≥ 2 ^ k - s % 2 ^ k) := by omega
      simp [hi, hw, hn]
    · have hy : i ≥ 2 ^ k - s % 2 ^ k := by omega
      have hz : i - (2 ^ k - s % 2 ^ k) < 2 ^ k := by omega
      have hwrap : col d j (s % 2 ^ k + i) = col d j (i - (2 ^ k - s % 2 ^ k)) := by
        show iter (s % 2 ^ k + i) d j = iter (i - (2 ^ k - s % 2 ^ k)) d j
        rw [show s % 2 ^ k + i = 2 ^ k * 1 + (i - (2 ^ k - s % 2 ^ k)) by omega, iter_period hp]
      simp [hi, hw, hy, hz, hwrap]
  · simp [hi]

/-- Rotating twice by `s` is rotating by `2s`, on the column masks of a periodic code. -/
theorem rot_twice {k : Nat} {d : Nat → Bool} (hp : iter (2 ^ k) d = d) (s j : Nat) :
    rotM k (2 * s) (mask (col d j) (2 ^ k)) = rotM k s (rotM k s (mask (col d j) (2 ^ k))) := by
  rw [rot_col hp, rot_col hp, rot_col (iter_shift_periodic hp s), Nat.two_mul, iter_add]

/-! ### Soundness -/

/-- The next column of a periodic code: the parity check passes, and its mask is the solution from its bit 0. -/
theorem next_col (c : Nat → Bool) (k : Nat) (hp : iter (2 ^ k) c = c) (e : Nat) :
    parM k (mask (col c (e + 1)) (2 ^ k) ||| mask (col c e) (2 ^ k)) = false ∧
    mask (col c (e + 2)) (2 ^ k) =
      integM k (col c (e + 2) 0) (mask (col c (e + 1)) (2 ^ k) ||| mask (col c e) (2 ^ k)) := by
  have hg : mask (col c (e + 1)) (2 ^ k) ||| mask (col c e) (2 ^ k) =
      mask (fun i => col c (e + 1) i || col c e i) (2 ^ k) := mask_or _ _ _
  have step : ∀ i, col c (e + 2) (i + 1) = xor (col c (e + 2) i) (col c (e + 1) i || col c e i) :=
    fun i => col_succ c e i
  have close : col c (e + 2) (2 ^ k) = col c (e + 2) 0 := by
    show iter (2 ^ k) c (e + 2) = iter 0 c (e + 2)
    rw [hp]
    rfl
  have hx := integ_xr (col c (e + 2)) _ step (2 ^ k)
  rw [close] at hx
  refine ⟨?_, ?_⟩
  · rw [hg, parM_mask]
    revert hx
    generalize col c (e + 2) 0 = a
    generalize xr (fun i => col c (e + 1) i || col c e i) 0 (2 ^ k) = p
    cases a <;> cases p <;> decide
  · rw [hg]
    exact (integM_mask k (col c (e + 2)) _ step).symm

/-- **The walk by orbits is sound**: no code of period `2^k` has consecutive columns, fixed by the rotation by `s`,
at which `deadO k n s` holds. -/
theorem deadO_sound (k : Nat) : ∀ n s (c : Nat → Bool) e, iter (2 ^ k) c = c →
    rotM k s (mask (col c e) (2 ^ k)) = mask (col c e) (2 ^ k) →
    rotM k s (mask (col c (e + 1)) (2 ^ k)) = mask (col c (e + 1)) (2 ^ k) →
    deadO k n s (mask (col c e) (2 ^ k)) (mask (col c (e + 1)) (2 ^ k)) = true → False := by
  intro n
  induction n with
  | zero => intro s c e _ _ _ h; cases h
  | succ n ih =>
    intro s c e hp hv hw h
    obtain ⟨hpar, hX⟩ := next_col c k hp e
    have e2 : e + 1 + 1 = e + 2 := rfl
    simp only [deadO] at h
    rw [hpar] at h
    simp only [Bool.false_eq_true, ite_false] at h
    generalize hg : mask (col c (e + 1)) (2 ^ k) ||| mask (col c e) (2 ^ k) = g at h hX
    by_cases hc : (rotM k s (integM k false g) == integM k false g &&
        rotM k s (integM k true g) == integM k true g) = true
    · rw [ite_eq_left hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc h
      cases hb : col c (e + 2) 0
      · rw [hb] at hX
        apply ih s c (e + 1) hp hw
        · rw [e2, hX]; exact hc.1
        · rw [e2, hX]; exact h.1
      · rw [hb] at hX
        apply ih s c (e + 1) hp hw
        · rw [e2, hX]; exact hc.2
        · rw [e2, hX]; exact h.2
    · rw [ite_eq_right hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨r0, r1⟩, hd⟩ := h
      cases hb : col c (e + 2) 0
      · -- the code takes `w₀`, which the rotation by `2s` fixes
        rw [hb] at hX
        apply ih (2 * s) c (e + 1) hp
        · rw [rot_twice hp, hw, hw]
        · rw [e2, rot_twice hp, hX, r0, r1]
        · rw [e2, hX]; exact hd
      · -- the code takes `w₁`; the code `s` steps later takes `w₀`
        rw [hb] at hX
        have hp' := iter_shift_periodic hp s
        have c1 : mask (col (iter s c) (e + 1)) (2 ^ k) = mask (col c (e + 1)) (2 ^ k) := by
          rw [← rot_col hp, hw]
        have c2 : mask (col (iter s c) (e + 2)) (2 ^ k) = integM k false g := by
          rw [← rot_col hp, hX, r1]
        apply ih (2 * s) (iter s c) (e + 1) hp'
        · rw [rot_twice hp', c1, hw, hw]
        · rw [e2, rot_twice hp', c2, r0, r1]
        · rw [e2, c1, c2]; exact hd

theorem bit_div (q : Nat) (c : Bool) : (2 * q + (if c then 1 else 0)) / 2 = q := by
  cases c <;> simp <;> omega

theorem bit_mod (q : Nat) (c : Bool) : ((2 * q + (if c then 1 else 0)) % 2 == 1) = c := by
  cases c <;> simp <;> omega

/-- A path below a child, with the child's bit put in front, is a path of the tree. -/
theorem CutTree.mem_down (t : CutTree) (c : Bool) (hc : t.isCut = false) (hn : t.isNone = false) :
    ∀ p ∈ (t.down c).paths, (p.1 + 1, 2 * p.2 + (if c then 1 else 0)) ∈ t.paths := by
  intro p hp
  cases t with
  | cut => simp [isCut] at hc
  | none => simp [isNone] at hn
  | seg l b t =>
    have hb : ((b % 2 == 1) == c) = true → b % 2 = if c then 1 else 0 := by
      intro h; cases c <;> simp at h <;> simp <;> omega
    cases l with
    | zero =>
      simp only [down] at hp
      by_cases h : ((b % 2 == 1) == c) = true
      · rw [ite_eq_left h] at hp
        simp only [paths, List.mem_map]
        refine ⟨p, hp, ?_⟩
        have h1 := hb h
        simp only [Nat.zero_add, Nat.pow_one, Prod.mk.injEq]
        generalize (if c then 1 else 0) = x at h1 ⊢
        constructor <;> first | trivial | omega
      · rw [ite_eq_right h] at hp
        simp [paths] at hp
    | succ l =>
      simp only [down] at hp
      by_cases h : ((b % 2 == 1) == c) = true
      · rw [ite_eq_left h] at hp
        simp only [paths, List.mem_map] at hp ⊢
        obtain ⟨q, hq, rfl⟩ := hp
        refine ⟨q, hq, ?_⟩
        have h1 := hb h
        have h2 : b % 2 ^ (l + 1 + 1) = b % 2 + 2 * (b / 2 % 2 ^ (l + 1)) := by
          rw [Nat.pow_succ', Nat.mod_mul]
        have h3 : 2 ^ (l + 1 + 1) * q.2 = 2 * (2 ^ (l + 1) * q.2) := by
          rw [Nat.pow_succ', Nat.mul_assoc]
        simp only [Prod.mk.injEq]
        rw [h2, h3]
        generalize (if c then 1 else 0) = x at h1 ⊢
        generalize b / 2 % 2 ^ (l + 1) = y
        generalize 2 ^ (l + 1) * q.2 = z
        constructor <;> first | trivial | omega
      · rw [ite_eq_right h] at hp
        simp [paths] at hp
  | fork t₀ t₁ =>
    cases c with
    | false =>
      simp only [down, Bool.false_eq_true, ite_false] at hp
      simp only [paths, List.mem_append, List.mem_map]
      exact Or.inl ⟨p, hp, by simp⟩
    | true =>
      simp only [down, ite_true] at hp
      simp only [paths, List.mem_append, List.mem_map]
      exact Or.inr ⟨p, hp, by simp⟩

/-- **Cutting is sound**: the walk that skips the cut subtrees, and the walks of the cut subtrees, give the walk. -/
theorem deadOT_sound (k : Nat) : ∀ n t s v w, deadOT k n t s v w = true →
    (∀ p ∈ t.paths, deadOF k (follow k p.1 p.2 n s v w) = true) → deadO k n s v w = true := by
  intro n
  induction n with
  | zero =>
    intro t s v w h hc
    cases t with
    | cut => exact hc (0, 0) (by simp [CutTree.paths])
    | _ => simp [deadOT, CutTree.isCut] at h
  | succ n ih =>
    intro t s v w h hc
    cases hcut : t.isCut
    · cases hnone : t.isNone
      · simp only [deadOT, hcut, hnone, Bool.false_eq_true, ite_false] at h
        simp only [deadO]
        generalize hg : w ||| v = g at h ⊢
        by_cases hpar : parM k g = true
        · simp [hpar]
        rw [ite_eq_right hpar] at h ⊢
        by_cases hrot : (rotM k s (integM k false g) == integM k false g &&
            rotM k s (integM k true g) == integM k true g) = true
        · rw [ite_eq_left hrot] at h ⊢
          simp only [Bool.and_eq_true] at h ⊢
          have child : ∀ c : Bool, ∀ q ∈ (t.down c).paths,
              deadOF k (follow k q.1 q.2 n s w (if c then integM k true g else integM k false g)) = true := by
            intro c q hq
            have hf := hc _ (CutTree.mem_down t c hcut hnone q hq)
            simp only [follow, hg, hrot, ite_true, Nat.add_sub_cancel, bit_div, bit_mod] at hf
            exact hf
          exact ⟨ih _ _ _ _ h.1 (child false), ih _ _ _ _ h.2 (child true)⟩
        · rw [ite_eq_right hrot] at h ⊢
          simp only [Bool.and_eq_true] at h ⊢
          refine ⟨h.1, ih _ _ _ _ h.2 ?_⟩
          intro q hq
          have hf := hc _ (CutTree.mem_down t t.firstBit hcut hnone q hq)
          simp only [follow, hg, hrot, Bool.false_eq_true, ite_false, Nat.add_sub_cancel, bit_div] at hf
          exact hf
      · simp only [deadOT, hcut, hnone, Bool.false_eq_true, ite_false, ite_true] at h
        exact h
    · cases t with
      | cut => exact hc (0, 0) (by simp [CutTree.paths])
      | _ => simp [CutTree.isCut] at hcut

/-- Two consecutive runs of a list checked separately are checked together. -/
theorem all_of_runs {α : Type} (l : List α) (f : α → Bool) (a m : Nat) (h1 : ((l.drop a).take m).all f = true)
    (h2 : (l.drop (a + m)).all f = true) : (l.drop a).all f = true := by
  rw [← List.take_append_drop m (l.drop a), List.all_append, List.drop_drop, h1, h2]
  rfl
'''


def lean_cut_list(name: str, cuts: list[tuple[tuple[int, int], int]]) -> str:
    """The cut list as a Lean definition, one path (length, bits) per line."""
    lines = [f"/-- The {len(cuts)} cut paths `(length, bits)` from the branch state, in the order of `cutTree.paths`. -/",
             f"def {name} : List (Nat × Nat) := ["]
    for i, ((length, bits), _) in enumerate(cuts):
        lines.append(f"  ({length}, {bits}){',' if i + 1 < len(cuts) else ''}")
    lines.append("]")
    return "\n".join(lines)


def lean_module(k: int = K, fuel: int = FUEL, budget: int = BUDGET, progress: bool = False) -> str:
    """The module EdgeTreeOrbit.lean for period 2^k."""
    L = 1 << k
    walk = orbit_walk(k, fuel, threshold=THRESHOLD, progress=progress)
    chosen = choose_cuts(walk, budget)
    tree = cut_tree([path for path, _ in chosen])
    size = dict(chosen)
    cuts = [(path, size[path]) for path in tree_paths(tree)]  # the order of `CutTree.paths`
    assert sorted(cuts) == sorted(chosen)
    runs = chunks(cuts, budget)
    root = f"(altMask false {L}) (altMask false {L})"
    parts = [HEADER.replace("@@L@@", str(L)).replace("@@L2@@", str(2 * L))
             .replace("@@NCHUNKS@@", str(len(runs))).replace("@@LASTCHUNK@@", str(len(runs) - 1)), PROOFS]
    parts.append(f"/-! ### Period {L}: the walk from the branch state, in chunks -/\n")
    parts.append(lean_cut_list("cuts", cuts) + "\n")
    parts.append("\n\n".join(lean_tree(tree)) + "\n")
    parts.append("theorem cutTree_paths : cutTree.paths = cuts := by decide +kernel\n")
    parts.append(f"/-- The walk of the subtree at the end of a cut path is dead. -/\n"
                 f"def cutDead (p : Nat × Nat) : Bool := deadOF {k} (follow {k} p.1 p.2 {fuel} 2 {root})\n")
    for i, (start, count) in enumerate(runs):
        nodes = sum(size for _, size in cuts[start:start + count])
        which = f"Cut {start}" if count == 1 else f"Cuts {start} to {start + count - 1}"
        parts.append(f"/-- {which}: {nodes} nodes. -/\n"
                     f"theorem chunk_{i} : ((cuts.drop {start}).take {count}).all cutDead = true := by decide +kernel\n")
    chain = [f"theorem cuts_dead : cuts.all cutDead = true := by",
             f"  have h{len(runs)} : (cuts.drop {len(cuts)}).all cutDead = true := by decide"]
    for i in range(len(runs) - 1, -1, -1):
        start, count = runs[i]
        chain.append(f"  have h{i} := all_of_runs cuts cutDead {start} {count} chunk_{i} h{i + 1}")
    chain.append("  exact h0")
    parts.append("\n".join(chain) + "\n")
    parts.append(f"/-- The rest of the walk, {rest_size(walk, cuts)} nodes outside the cuts. -/\n"
                 f"theorem rest_dead : deadOT {k} {fuel} cutTree 2 {root} = true := by decide +kernel\n")
    parts.append(PERIOD.replace("@@K@@", str(k)).replace("@@L@@", str(L)).replace("@@FUEL@@", str(fuel))
                 .replace("@@ROOT@@", root))
    parts.append(return_theorem(k))
    parts.append("end Rule30Open.Frames.EdgeTreeOrbit\n")
    return "\n".join(parts)


PERIOD = r'''
/-- **The walk from the branch state that starts white dies within @@FUEL@@ steps.** -/
theorem root_dead : deadO @@K@@ @@FUEL@@ 2 @@ROOT@@ = true := by
  apply deadOT_sound @@K@@ @@FUEL@@ cutTree 2 _ _ rest_dead
  intro p hp
  rw [cutTree_paths] at hp
  exact (List.all_eq_true.mp cuts_dead) p hp

theorem rot_root : rotM @@K@@ 2 (altMask false @@L@@) = altMask false @@L@@ := by decide +kernel

/-- A branch state whose column starts white is dead. -/
theorem branch_white (c : Nat → Bool) (hp : iter @@L@@ c = c) (j : Nat) (ha : Alt (col c j))
    (he : col c (j + 1) = col c j) (hw : col c j 0 = false) : False := by
  have hm : mask (col c j) (2 ^ @@K@@) = altMask false (2 ^ @@K@@) := by rw [mask_alt _ ha, hw]
  have hm' : mask (col c (j + 1)) (2 ^ @@K@@) = altMask false (2 ^ @@K@@) := by rw [he]; exact hm
  apply deadO_sound @@K@@ @@FUEL@@ 2 c j hp
  · rw [hm]; exact rot_root
  · rw [hm']; exact rot_root
  · rw [hm, hm']; exact root_dead

/-- **Period @@L@@ of the right-edge map**: a code with bit 0 black and `iter @@L@@ c = c` is `rainA` or `rainB`. -/
theorem period_@@L@@ (c : Nat → Bool) (h0 : c 0 = true) (hp : iter @@L@@ c = c) :
    c = Rule30Open.Frames.EdgePeriodFour.rainA ∨ c = Rule30Open.Frames.EdgePeriodFour.rainB := by
  rcases rain_or_branch c h0 with hr | ⟨j, _, ha, he⟩
  · exact hr
  · exfalso
    cases hw : col c j 0
    · exact branch_white c hp j ha he hw
    · -- one step later the column starts white
      have hp' : iter (2 ^ @@K@@) (iter 1 c) = iter 1 c := iter_shift_periodic hp 1
      have hcol : ∀ e, col (iter 1 c) e = fun i => col c e (1 + i) := by
        intro e
        funext i
        show iter i (iter 1 c) e = iter (1 + i) c e
        rw [← iter_add]
      apply branch_white (iter 1 c) hp' j
      · intro i
        rw [hcol]
        exact ha (1 + i)
      · rw [hcol, hcol, he]
      · rw [hcol]
        show col c j (1 + 0) = false
        rw [ha 0, hw]
        rfl
'''


def factor_lines(k: int) -> list[str]:
    """The proof that a number `L` with `L % 2^(k+1) ≠ 0` is `2^a * q` with `a ≤ k` and `q` odd."""
    lines = [f"  have fac : ∃ a q : Nat, a ≤ {k} ∧ q % 2 = 1 ∧ L = 2 ^ a * q := by"]
    for a in range(k, 4, -1):
        lines.append(f"    by_cases h{a} : L % {1 << a} = 0")
        lines.append(f"    · exact ⟨{a}, L / {1 << a}, by omega, by omega, by show L = {1 << a} * (L / {1 << a}); omega⟩")
    lines += ["    · obtain ⟨a, q, ha, hq, e⟩ := LightReturnClassified.factor_of_mod L h5",
              "      exact ⟨a, q, by omega, hq, e⟩",
              "  obtain ⟨a, q, ha, hq, rfl⟩ := fac"]
    return lines


def return_theorem(k: int) -> str:
    """`rain_of_period_(2L)` and `rain_of_return_(2L)`: the factorization of a period or return time not divisible by
    2L, and the classification."""
    L = 1 << k
    lines = [f"/-- **A code with bit 0 black and `iter L c = c`, with `L % {2 * L} ≠ 0`, is `rainA` or `rainB`.** -/",
             f"theorem rain_of_period_{2 * L} (c : Nat → Bool) (h0 : c 0 = true) (L : Nat) (hL : L % {2 * L} ≠ 0)",
             "    (hp : iter L c = c) :",
             "    c = Rule30Open.Frames.EdgePeriodFour.rainA ∨ c = Rule30Open.Frames.EdgePeriodFour.rainB := by"]
    lines += factor_lines(k)
    lines += ["  have hi := Rule30Open.Frames.EdgeOddPeriods.pow_two_period c a q hq hp",
              f"  have eL : 2 ^ a * 2 ^ ({k} - a) = {L} := by",
              "    rw [← Nat.pow_add, Nat.add_sub_cancel' ha]",
              f"  have hL' := LightReturnClassified.iter_mul_of c (2 ^ a) hi (2 ^ ({k} - a))",
              "  rw [eL] at hL'",
              f"  exact period_{L} c h0 hL'", ""]
    lines += [f"/-- **A row white right of a black cell `r` that returns after `L` steps moved `L` cells right, with "
              f"`L % {2 * L} ≠ 0`,",
              "has the code `rainA` or `rainB` at `r`.** -/",
              f"theorem rain_of_return_{2 * L} (init : Int → Bool) (r : Int) (hr : ∀ p, r < p → init p = false)",
              f"    (h0 : init r = true) (L : Nat) (hL : L % {2 * L} ≠ 0)",
              "    (h : ∀ x, evolve init L (x + (L : Int)) = init x) :",
              "    LightReturnRows.codeAt init r = Rule30Open.Frames.EdgePeriodFour.rainA ∨",
              "      LightReturnRows.codeAt init r = Rule30Open.Frames.EdgePeriodFour.rainB := by"]
    lines += factor_lines(k)
    lines += ["  have hp := LightReturnRows.pow_two_return init r hr a q hq h",
              "  have hi := LightReturnRows.iter_code_of_return init r hr (2 ^ a) hp",
              f"  have eL : 2 ^ a * 2 ^ ({k} - a) = {L} := by",
              "    rw [← Nat.pow_add, Nat.add_sub_cancel' ha]",
              f"  have hL' := LightReturnClassified.iter_mul_of (LightReturnRows.codeAt init r) (2 ^ a) hi (2 ^ ({k} - a))",
              "  rw [eL] at hL'",
              "  have hc0 : LightReturnRows.codeAt init r 0 = true := by",
              "    show init (r - ((0 : Nat) : Int)) = true",
              "    simpa using h0",
              f"  exact period_{L} _ hc0 hL'", ""]
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--k", type=int, default=K, help="the period is 2^k")
    parser.add_argument("--fuel", type=int, default=FUEL, help="the fuel of the walk, one more than its depth")
    parser.add_argument("--budget", type=int, default=BUDGET, help="the most nodes in one kernel check")
    parser.add_argument("--lean", action="store_true", help="print the module EdgeTreeOrbit.lean")
    args = parser.parse_args()
    if args.lean:
        sys.stdout.write(lean_module(args.k, args.fuel, args.budget))
        return
    walk = orbit_walk(args.k, args.fuel, threshold=THRESHOLD, progress=True)
    cuts = choose_cuts(walk, args.budget)
    runs = chunks(cuts, args.budget)
    print(f"period {1 << args.k}: {walk.visits:,} nodes walked by orbits, depth {walk.depth:,}; "
          f"{len(cuts)} cuts in {len(runs)} chunks of at most {args.budget:,} nodes, "
          f"{rest_size(walk, cuts):,} nodes outside the cuts")


if __name__ == "__main__":
    main()
