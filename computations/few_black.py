"""Starts of the zero-boundary left half with few black cells: how long each keeps depth 1 black at the even steps,
and the module `Rule30Open.PeriodTwo.FewBlack`, which proves `Q01` for every start with at most twelve black cells.

A start of the zero-boundary left half (the kit's `Rule30ZeroBoundary.zrow`) is packed into an integer y whose bit
k - 1 is depth k, and one step is `held(y) = (y >> 1) ^ (y | (y << 1))` (the kit's `Rule30ZeroBoundarySmall.pstep`).
`first_white(y, horizon)` is the first even step t < horizon at which bit 0 of `held^t(y)` is 0, or `horizon` if there
is none; `Q01` says that it exists for every start with finitely many black cells.

Bit 0 at step t reads only the bits 0 .. t of y (the light cone), so a start y with its highest black cell at bit b
dies at the same step as y - 2^b when that step is below b. The starts with at most M black cells that matter therefore
form a tree: the children of y, whose cells are all below bit `nxt`, are y + 2^b for nxt <= b <= `first_white(y)`.
`tree_nodes` walks this tree, exactly as the module's `tree` does, and `horizons` reads the death horizon H(M), the
largest `first_white` over all starts with at most M black cells, plus one.

`chunks` cuts the tree for the module into subtrees of at most `limit` nodes, each a kernel check of its own, and
`lean_module` prints the module.

`left_black(step)` counts the black cells left of the center of the single cell's row at a step, the size of the
start that an alternation of the center column from that step would need.

    python -m computations.few_black --max-black 16       # the table of H(M) for M <= 16, about 10 s
    python -m computations.few_black --lean > Rule30Open/PeriodTwo/FewBlack.lean   # the module, about 1 s
    python -m computations.few_black --left-black 262123  # 131,229 black cells, about 6 s
"""

from __future__ import annotations

import argparse
import sys

from tqdm.auto import tqdm


HORIZON = 83  # the module's bound: every start with at most BLACK black cells turns depth 1 white at an even step < 83
BLACK = 12  # the module's number of black cells
LIMIT = 1500  # the most nodes in one kernel check of the module


def held(y: int) -> int:
    """One step of the zero-boundary left half on a packed start (the kit's `pstep`)."""
    return (y >> 1) ^ (y | (y << 1))


def first_white(y: int, horizon: int) -> int:
    """The first even step t < horizon with bit 0 of held^t(y) equal to 0, or `horizon` (the module's `firstEven`)."""
    for t in range(horizon):
        if t % 2 == 0 and y % 2 == 0:
            return t
        y = held(y)
    return horizon


def tree_nodes(horizon: int, black: int) -> list[tuple[int, int, int]]:
    """Every node (rem, y, nxt) of the module's `tree horizon black 0 0`, in depth-first order. Raises if some node
    survives to the horizon, where the tree check fails."""
    out: list[tuple[int, int, int]] = []
    stack = [(black, 0, 0)]
    while stack:
        rem, y, nxt = stack.pop()
        out.append((rem, y, nxt))
        td = first_white(y, horizon)
        if td >= horizon:
            raise ValueError(f"start {y:#x} survives to the horizon {horizon}")
        if rem > 0:
            for b in range(td, nxt - 1, -1):
                stack.append((rem - 1, y + (1 << b), b + 1))
    return out


def horizons(max_black: int, cap: int = 10_000, progress: bool = False) -> list[tuple[int, int, int, int]]:
    """For M = 0 .. max_black: (M, H(M), a start with at most M black cells that attains it, the number of tree nodes
    with exactly M black cells). H(M) - 1 is the largest first white even step over all starts with at most M black
    cells, of any width."""
    level = [0]
    best_t, best_y = first_white(0, cap), 0
    rows = [(0, best_t + 1, best_y, 1)]
    for m in tqdm(range(1, max_black + 1), desc="black cells", file=sys.stderr, disable=not progress):
        nxt_level = []
        for y in level:
            td = first_white(y, cap)
            for b in range(y.bit_length(), td + 1):
                child = y + (1 << b)
                tc = first_white(child, cap)
                if tc >= cap:
                    raise ValueError(f"start {child:#x} survives to {cap}")
                nxt_level.append(child)
                if tc > best_t:
                    best_t, best_y = tc, child
        level = nxt_level
        rows.append((m, best_t + 1, best_y, len(level)))
    return rows


def subtree_sizes(horizon: int, black: int) -> dict[tuple[int, int, int], int]:
    """The number of nodes of the subtree at every node of `tree horizon black 0 0`."""
    nodes = tree_nodes(horizon, black)
    size: dict[tuple[int, int, int], int] = {}
    for rem, y, nxt in reversed(nodes):
        total = 1
        if rem > 0:
            td = first_white(y, horizon)
            for b in range(nxt, td + 1):
                total += size[(rem - 1, y + (1 << b), b + 1)]
        size[(rem, y, nxt)] = total
    return size


def chunks(horizon: int, black: int, limit: int) -> tuple[list[tuple[int, int, int]], int]:
    """Roots of subtrees of at most `limit` nodes that cover the tree below a top part, and the size of the top part.
    A node is a root when its subtree fits; otherwise it stays in the top part and its children are examined."""
    size = subtree_sizes(horizon, black)
    roots: list[tuple[int, int, int]] = []
    top = 0
    stack = [(black, 0, 0)]
    while stack:
        node = stack.pop()
        if size[node] <= limit and node != (black, 0, 0):
            roots.append(node)
            continue
        top += 1
        rem, y, nxt = node
        td = first_white(y, horizon)
        for b in range(td, nxt - 1, -1):
            stack.append((rem - 1, y + (1 << b), b + 1))
    return roots, top


def survives(y: int, steps: int) -> bool:
    """Bit 0 of held^t(y) is 1 at every even t < steps."""
    return first_white(y, steps) >= steps


def left_black(step: int) -> int:
    """The number of black cells left of the center in the single cell's row at `step`."""
    row = 1 << step  # bit i is cell i - step, so the left edge stays at bit 0 or above
    for _ in range(step):
        row = (row << 1) ^ (row | (row >> 1))
    return (row & ((1 << step) - 1)).bit_count()


HEAD = '''module

public import Rule30Open.Foundations.Evolve
public import Ruliology.CellularAutomata.Rule30ZeroBoundarySmall

/-!
# `Q01` for every start with at most twelve black cells

The kit's `Q01` says that no finitely supported start of the zero-boundary left half (`Rule30ZeroBoundary.zrow`) keeps
depth `1` black at every even step. The kit proves it for every start of width at most `52`. This module proves it for
every start with at most twelve black cells, of any width.

* **`q01_twelve_black`.** Every start that is black only at depths in a list of at most twelve depths has a white cell
  at depth `1` at some even step `< 83`; so it is not in `X` (`not_inX_twelve_black`).
* **`twelve_black_sharp`.** The bound `83` is attained: a start with twelve black cells keeps depth `1` black at every
  even step `< 82`.
* **The light cone.** Depth `1` at step `t` reads the start only at depths `1, …, t + 1` (`zrow_light_cone`). So a start
  whose deepest black cell lies beyond the step at which the rest of it dies dies at that step too, and the starts with
  at most `M` black cells that matter form a finite tree (`tree`): the children of a node `y`, whose black cells lie
  below bit `nextB`, are `y + 2 ^ b` for `nextB ≤ b ≤ firstEven 83 0 y`. `tree_sound` proves that a passing tree
  covers every start, and the kernel checks the tree.
* **The cut.** The tree has 23,513 nodes, too many for one kernel check in 15 GB of memory, so `treeCut` stops at the
  roots listed in `cutRoots`, whose subtrees are checked one by one (`cut_<i>`); `tree_of_treeCut` joins them.

The data is printed by `python -m computations.few_black --lean`.

The natural-language argument is `FewBlack.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlack

open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundarySmall

/-! ### The first white even step -/

/-- `firstEven n t r`: the first step `t + i` with `i < n` that is even and at which bit `0` of `prun r i` is `0`, or
`t + n` if there is none. -/
def firstEven : Nat → Nat → Nat → Nat
  | 0, t, _ => t
  | n + 1, t, r => if t % 2 == 0 && r % 2 == 0 then t else firstEven n (t + 1) (pstep r)

theorem firstEven_spec : ∀ n t r, firstEven n t r < t + n →
    ∃ i, firstEven n t r = t + i ∧ i < n ∧ (t + i) % 2 = 0 ∧ prun r i % 2 = 0 := by
  intro n
  induction n with
  | zero => intro t r h; simp [firstEven] at h
  | succ n ih =>
    intro t r h
    by_cases hc : (t % 2 == 0 && r % 2 == 0) = true
    · have hc' : t % 2 = 0 ∧ r % 2 = 0 := by simpa using hc
      refine ⟨0, ?_, by omega, by simpa using hc'.1, by simpa [prun] using hc'.2⟩
      simp [firstEven, hc]
    · have he : firstEven (n + 1) t r = firstEven n (t + 1) (pstep r) := by
        simp only [firstEven, hc, Bool.false_eq_true, ↓reduceIte]
      rw [he] at h ⊢
      obtain ⟨i, h1, h2, h3, h4⟩ := ih (t + 1) (pstep r) (by omega)
      refine ⟨i + 1, by omega, by omega, by rw [show t + (i + 1) = t + 1 + i by omega]; exact h3, ?_⟩
      rw [prun_succ]; exact h4

/-- A start that agrees with `toFun y` at the depths `1, …, firstEven H 0 y + 1` dies before `H` when `y` does. -/
theorem dies_of_agree {H y : Nat} (hd : firstEven H 0 y < H) (L : Nat → Bool)
    (hL : ∀ k, 1 ≤ k → k ≤ firstEven H 0 y + 1 → L k = toFun y k) :
    ∃ j, 2 * j < H ∧ zrow L (2 * j) 1 = false := by
  obtain ⟨i, hi, hiH, hev, hbit⟩ := firstEven_spec H 0 y (by omega)
  rw [Nat.zero_add] at hi hev
  refine ⟨i / 2, by omega, ?_⟩
  rw [show 2 * (i / 2) = i by omega]
  rw [zrow_light_cone i 1 (L' := toFun y) (fun k h1 h2 => hL k h1 (by omega))]
  rw [run_toFun]
  simp [toFun, Nat.testBit_zero, hbit]

/-! ### Packed starts -/

theorem toFun_high {y nextB k : Nat} (hy : y < 2 ^ nextB) (hk : nextB < k) : toFun y k = false := by
  simp only [toFun, show k ≠ 0 by omega, ite_false]
  exact testBit_ge_of_lt hy (by omega)

theorem toFun_add_low {y b k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ b) :
    toFun (y + 2 ^ b) k = toFun y k := by
  simp only [toFun, show k ≠ 0 by omega, ite_false]
  rw [Nat.add_comm]
  exact Nat.testBit_two_pow_add_gt (by omega) y

theorem toFun_add_top {y b : Nat} (hy : y < 2 ^ b) : toFun (y + 2 ^ b) (b + 1) = true := by
  simp only [toFun, show b + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
  rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, testBit_ge_of_lt hy (Nat.le_refl b)]
  rfl

/-! ### Lists of depths -/

/-- The largest entry of a list of depths, `0` for the empty list. -/
def listMax (l : List Nat) : Nat := l.foldr max 0

theorem le_listMax : ∀ {l : List Nat} {k : Nat}, k ∈ l → k ≤ listMax l
  | a :: l, k, h => by
    simp only [listMax, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax h) (Nat.le_max_right _ _)

/-- The least depth above `a` at which a row is black, once some depth in `(a, a + n]` is black. -/
theorem exists_least (L : Nat → Bool) (a : Nat) : ∀ n, (∃ k, a < k ∧ k ≤ a + n ∧ L k = true) →
    ∃ k, a < k ∧ L k = true ∧ ∀ i, a < i → i < k → L i = false := by
  intro n
  induction n with
  | zero => rintro ⟨k, h1, h2, _⟩; omega
  | succ n ih =>
    rintro ⟨k, h1, h2, h3⟩
    by_cases hlow : ∃ k, a < k ∧ k ≤ a + n ∧ L k = true
    · exact ih hlow
    · refine ⟨k, h1, h3, fun i hi1 hi2 => ?_⟩
      cases hLi : L i with
      | false => rfl
      | true => exact absurd ⟨i, hi1, by omega, hLi⟩ hlow

/-! ### The tree -/

/-- `checkRange f start len`: `f b` for every `b` with `start ≤ b < start + len`. -/
def checkRange (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => f start && checkRange f (start + 1) len

theorem checkRange_mem {f : Nat → Bool} : ∀ {start len b : Nat}, checkRange f start len = true →
    start ≤ b → b < start + len → f b = true
  | _, 0, _, _, h1, h2 => by omega
  | start, len + 1, b, h, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hb : b = start
    · subst hb; exact h.1
    · exact checkRange_mem h.2 (by omega) (by omega)

theorem checkRange_imp {f g : Nat → Bool} (hfg : ∀ b, f b = true → g b = true) :
    ∀ {start len : Nat}, checkRange f start len = true → checkRange g start len = true
  | _, 0, _ => rfl
  | start, len + 1, h => by
    simp only [checkRange, Bool.and_eq_true] at h ⊢
    exact ⟨hfg _ h.1, checkRange_imp hfg h.2⟩

/-- **The tree.** A node is a start `y` with its black cells below bit `nextB` and room for `rem` more. It passes when
`y` dies before `H` and, if `rem > 0`, every child `y + 2 ^ b` with `nextB ≤ b ≤ firstEven H 0 y` passes. -/
def tree (H : Nat) : Nat → Nat → Nat → Bool
  | 0, y, _ => decide (firstEven H 0 y < H)
  | rem + 1, y, nextB =>
    decide (firstEven H 0 y < H) &&
      checkRange (fun b => tree H rem (y + 2 ^ b) (b + 1)) nextB (firstEven H 0 y + 1 - nextB)

/-- **Soundness of the tree.** If the node `(rem, y, nextB)` passes, every start that agrees with `y` at the depths
`1, …, nextB` and is black at no more than `rem` depths beyond them dies before `H`. -/
theorem tree_sound (H : Nat) : ∀ rem y nextB, tree H rem y nextB = true → y < 2 ^ nextB →
    ∀ (L : Nat → Bool) (l : List Nat), l.length ≤ rem →
    (∀ k, 1 ≤ k → k ≤ nextB → L k = toFun y k) →
    (∀ k, nextB < k → L k = true → k ∈ l) →
    ∃ j, 2 * j < H ∧ zrow L (2 * j) 1 = false := by
  intro rem
  induction rem with
  | zero =>
    intro y nextB ht hy L l hl hagree hblack
    have hd : firstEven H 0 y < H := by simpa [tree] using ht
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine dies_of_agree hd L (fun k hk1 _ => ?_)
    by_cases hk : k ≤ nextB
    · exact hagree k hk1 hk
    · cases hLk : L k with
      | false => exact (toFun_high hy (by omega)).symm
      | true => exact absurd (hblack k (by omega) hLk) (by simp)
  | succ rem ih =>
    intro y nextB ht hy L l hl hagree hblack
    simp only [tree, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hd, hrange⟩ := ht
    by_cases hsome : ∃ k, nextB < k ∧ k ≤ nextB + listMax l ∧ L k = true
    · obtain ⟨k0, hk0, hLk0, hleast⟩ := exists_least L nextB (listMax l) hsome
      obtain ⟨b, rfl⟩ : ∃ b, k0 = b + 1 := ⟨k0 - 1, by omega⟩
      have hyb : y < 2 ^ b := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
      by_cases hfar : firstEven H 0 y < b
      · refine dies_of_agree hd L (fun k hk1 hk2 => ?_)
        by_cases hk : k ≤ nextB
        · exact hagree k hk1 hk
        · rw [hleast k (by omega) (by omega), toFun_high hy (by omega)]
      · have hchild : tree H rem (y + 2 ^ b) (b + 1) = true :=
          checkRange_mem (f := fun b => tree H rem (y + 2 ^ b) (b + 1)) (b := b) hrange (by omega) (by omega)
        have hmem : b + 1 ∈ l := hblack (b + 1) hk0 hLk0
        refine ih (y + 2 ^ b) (b + 1) hchild (by rw [Nat.pow_succ]; omega) L (l.erase (b + 1))
          (by rw [List.length_erase_of_mem hmem]; omega) (fun k hk1 hk2 => ?_) (fun k hk hLk => ?_)
        · by_cases hk : k ≤ nextB
          · rw [hagree k hk1 hk, toFun_add_low hk1 (by omega)]
          · by_cases hkb : k = b + 1
            · subst hkb; rw [hLk0, toFun_add_top hyb]
            · rw [hleast k (by omega) (by omega), toFun_add_low hk1 (by omega),
                toFun_high hy (by omega)]
        · exact (List.mem_erase_of_ne (by omega)).2 (hblack k (by omega) hLk)
    · refine dies_of_agree hd L (fun k hk1 _ => ?_)
      by_cases hk : k ≤ nextB
      · exact hagree k hk1 hk
      · cases hLk : L k with
        | false => exact (toFun_high hy (by omega)).symm
        | true =>
          exact absurd ⟨k, by omega, by have := le_listMax (hblack k (by omega) hLk); omega, hLk⟩ hsome

/-! ### The cut -/

/-- `onList roots rem y nextB`: the node `(rem, y, nextB)` is one of `roots`. -/
def onList : List (Nat × Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | (r, z, n) :: rest, rem, y, nextB => (r == rem && z == y && n == nextB) || onList rest rem y nextB

theorem onList_mem : ∀ {roots : List (Nat × Nat × Nat)} {rem y nextB : Nat}, onList roots rem y nextB = true →
    (rem, y, nextB) ∈ roots
  | [], _, _, _, h => by simp [onList] at h
  | (r, z, n) :: rest, rem, y, nextB, h => by
    simp only [onList, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (onList_mem h)

/-- The tree with the subtrees at `roots` left out. -/
def treeCut (H : Nat) (roots : List (Nat × Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, y, _ => decide (firstEven H 0 y < H)
  | rem + 1, y, nextB =>
    onList roots (rem + 1) y nextB ||
      (decide (firstEven H 0 y < H) &&
        checkRange (fun b => treeCut H roots rem (y + 2 ^ b) (b + 1)) nextB (firstEven H 0 y + 1 - nextB))

/-- The cut tree and the trees at its roots make the whole tree. -/
theorem tree_of_treeCut (H : Nat) (roots : List (Nat × Nat × Nat))
    (hroots : ∀ p ∈ roots, tree H p.1 p.2.1 p.2.2 = true) :
    ∀ rem y nextB, treeCut H roots rem y nextB = true → tree H rem y nextB = true := by
  intro rem
  induction rem with
  | zero => intro y nextB h; simpa [treeCut, tree] using h
  | succ rem ih =>
    intro y nextB h
    simp only [treeCut, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hd, hr⟩
    · exact hroots _ (onList_mem h)
    · simp only [tree, Bool.and_eq_true]
      exact ⟨hd, checkRange_imp (fun b hb => ih _ _ hb) hr⟩
'''

TAIL = '''
/-! ### The theorems -/

/-- The whole tree passes. -/
theorem tree_twelve : tree 83 12 0 0 = true :=
  tree_of_treeCut 83 cutRoots cut_roots 12 0 0 cut_top

/-- **`Q01` for every start with at most twelve black cells.** A start of the zero-boundary left half that is black
only at depths in a list of at most twelve entries has a white cell at depth `1` at some even step `< 83`. -/
theorem q01_twelve_black (L : Nat → Bool) (l : List Nat) (hl : l.length ≤ 12)
    (hL : ∀ k, 1 ≤ k → L k = true → k ∈ l) : ∃ j, 2 * j < 83 ∧ zrow L (2 * j) 1 = false :=
  tree_sound 83 12 0 0 tree_twelve (by decide) L l hl (fun k h1 h2 => by omega)
    (fun k hk hLk => hL k (by omega) hLk)

/-- Such a start is not in `X`: no start with at most twelve black cells keeps depth `1` black at every even step. -/
theorem not_inX_twelve_black (L : Nat → Bool) (l : List Nat) (hl : l.length ≤ 12)
    (hL : ∀ k, 1 ≤ k → L k = true → k ∈ l) : ¬ InX L := by
  intro hX
  obtain ⟨j, _, hj⟩ := q01_twelve_black L l hl hL
  rw [hX j] at hj
  exact Bool.noConfusion hj

/-- A start with twelve black cells, at the depths of `sharpDepths`, that keeps depth `1` black up to step `81`. -/
def sharpStart : Nat := {sharp}

/-- The depths of the black cells of `sharpStart`. -/
def sharpDepths : List Nat := {depths}

theorem sharp_survives : firstEven 82 0 sharpStart = 82 := by decide +kernel

theorem sharp_depths (k : Nat) (hk : 1 ≤ k) (h : toFun sharpStart k = true) : k ∈ sharpDepths := by
  have hk' : k < {width} + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt fun hlt => by
    rw [toFun_high (nextB := {width}) (by decide) hlt] at h
    exact Bool.noConfusion h)
  have hall : ∀ k, k < {width} + 1 → 1 ≤ k → toFun sharpStart k = true → k ∈ sharpDepths := by
    decide +kernel
  exact hall k hk' hk h

/-- **The bound is attained.** The start `sharpStart`, black at the twelve depths of `sharpDepths`, keeps depth `1`
black at every even step `< 82`, so `83` cannot be lowered in `q01_twelve_black`. -/
theorem twelve_black_sharp : sharpDepths.length = 12 ∧
    (∀ k, 1 ≤ k → toFun sharpStart k = true → k ∈ sharpDepths) ∧
    ∀ j, 2 * j < 82 → zrow (toFun sharpStart) (2 * j) 1 = true := by
  refine ⟨by decide, sharp_depths, fun j hj => ?_⟩
  rw [run_toFun]
  have hnot : ∀ i, i < 82 → i % 2 = 0 → prun sharpStart i % 2 = 1 := by
    intro i hi he
    have key : ∀ n t r, firstEven n t r = t + n → ∀ i, i < n → (t + i) % 2 = 0 → prun r i % 2 = 1 := by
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
    exact key 82 0 sharpStart (by rw [sharp_survives]) i hi (by simpa using he)
  simp [toFun, Nat.testBit_zero, hnot (2 * j) hj (by omega)]

end FewBlack
end Rule30Open
'''


def lean_module(horizon: int = HORIZON, black: int = BLACK, limit: int = LIMIT) -> str:
    """The text of `Rule30Open/PeriodTwo/FewBlack.lean`."""
    roots, top = chunks(horizon, black, limit)
    parts = [HEAD, "\n/-! ### The certificate -/\n"]
    entries = ", ".join(f"({r}, {y}, {n})" for r, y, n in roots)
    parts.append(f"\n/-- The roots of the subtrees checked one by one ({len(roots)} roots; the top has {top} nodes). -/\n")
    parts.append(f"def cutRoots : List (Nat × Nat × Nat) := [{entries}]\n")
    for i, (r, y, n) in enumerate(roots):
        parts.append(f"\ntheorem cut_{i} : tree {horizon} {r} {y} {n} = true := by\n  decide +kernel\n")
    parts.append(f"\ntheorem cut_top : treeCut {horizon} cutRoots {black} 0 0 = true := by\n  decide +kernel\n")
    names = ", ".join(f"cut_{i}" for i in range(len(roots)))
    parts.append(
        "\ntheorem cut_roots : ∀ p ∈ cutRoots, tree " + str(horizon) + " p.1 p.2.1 p.2.2 = true := by\n"
        "  intro p hp\n"
        "  simp only [cutRoots, List.mem_cons, List.not_mem_nil, or_false] at hp\n"
        "  rcases hp with " + " | ".join("rfl" for _ in roots) + "\n"
        + "".join(f"  · exact cut_{i}\n" for i in range(len(roots)))
    )
    rows = horizons(black)
    sharp = rows[black][2]
    if first_white(sharp, 10_000) + 1 != horizon:
        raise ValueError("the extremal start does not attain the horizon")
    depths = [k + 1 for k in range(sharp.bit_length()) if sharp >> k & 1]
    tail = TAIL.replace("{sharp}", str(sharp)).replace("{depths}", "[" + ", ".join(map(str, depths)) + "]")
    tail = tail.replace("{width}", str(sharp.bit_length()))
    parts.append(tail)
    return "".join(parts)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--max-black", type=int, default=12, help="the table of H(M) for M up to this")
    parser.add_argument("--lean", action="store_true", help="print the module FewBlack.lean")
    parser.add_argument("--left-black", type=int, help="count the black cells left of the center at this step")
    args = parser.parse_args()
    if args.lean:
        sys.stdout.write(lean_module())
        return
    if args.left_black is not None:
        print(f"step {args.left_black}: {left_black(args.left_black)} black cells left of the center")
        return
    print("M  H(M)  starts with M black cells on the tree  a start attaining H(M) (bits, lowest first)")
    for m, h, y, count in horizons(args.max_black, progress=True):
        print(f"{m:2d} {h:5d} {count:10d}  {format(y, 'b')[::-1]}")


if __name__ == "__main__":
    main()
