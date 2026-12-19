"""The kit's mass recursion for the gap form of `Q01`: how long a start of the zero-boundary left half with few black
cells passes the gap acceptor, and the module `Rule30Open.PeriodTwo.GapMass`, which proves the kit's `NoMass 40 116`.

The kit's main branch (`Rule30ZeroCoastBridge`) reads a start y of the zero-boundary left half, packed so that bit
k - 1 is depth k, through its trace: bit 0 of y, F(y), F(F(y)), ..., with F(y) = (y >> 1) ^ (y | (y << 1)).
`SurvivesTo y H` says that the acceptor `accept` takes the first H symbols of the trace: the first symbol is 0, every
symbol at an odd index is 1, and the symbols at the even indices from 2 on follow the gate `gateNext`, whose age runs
through 0 .. 4 and allows a 0 only at age 2 or 4. `NoMass M H` says that no start with at most M black cells passes H
symbols, and `MassDiverges`, that every M has such an H, is equivalent to the kit's open `Q01Gap`.

`gap_len(y, n)` counts the symbols among the first n + 1 that the acceptor takes before it first rejects one (the
module's `gapLen`). The symbol at index t reads only the bits 0 .. t of y (the light cone), so a start y with its
highest black cell at bit b is rejected at the same index as y - 2^b when that index is below b. The starts with at
most M black cells that matter form a tree: the children of y, whose black cells lie below bit `nxt`, are y + 2^b for
nxt <= b <= gap_len(y). `tree_nodes` walks this tree, exactly as the module's `tree` does, and `horizons` reads the
least H with `NoMass M H`: the largest gap_len + 1 over all starts with at most M black cells.

`chunks` cuts the tree for the module into subtrees of at most `limit` nodes, each a kernel check of its own, and
`lean_module` prints the module.

    python -m computations.gap_mass --max-black 48   # the table of the least horizons for M <= 48, about 20 s
    python -m computations.gap_mass --lean > Rule30Open/PeriodTwo/GapMass.lean   # the module, about 1 s
"""

from __future__ import annotations

import argparse
import sys

from tqdm.auto import tqdm


HORIZON = 116  # the module's bound: no start with at most BLACK black cells passes 116 symbols
BLACK = 40  # the module's number of black cells
LIMIT = 1500  # the most nodes in one kernel check of the module

# The kit's gate: (age, the symbol is 0) -> the next age; a missing pair rejects.
GATE = {(0, False): 1, (1, False): 2, (2, False): 3, (2, True): 0, (3, False): 4, (4, True): 0}


def held(y: int) -> int:
    """One step of the zero-boundary left half on a packed start (the kit's `IntegerForm.F`)."""
    return (y >> 1) ^ (y | (y << 1))


def gap_len(y: int, n: int) -> int:
    """How many of the first n + 1 symbols of the trace of y the kit's `accept` takes before it rejects one (the
    module's `gapLen n y`)."""
    if y & 1:
        return 0
    y = held(y)
    count, odd, age = 1, True, 0  # the symbol at index `count` is next; at an odd index it must be 1
    while count <= n:
        bit = y & 1
        if odd:
            if not bit:
                return count
        else:
            nxt = GATE.get((age, bit == 0))
            if nxt is None:
                return count
            age = nxt
        odd = not odd
        y = held(y)
        count += 1
    return count


def tree_nodes(horizon: int, black: int) -> list[tuple[int, int, int]]:
    """Every node (rem, y, nxt) of the module's `tree horizon black 0 0`, in depth-first order. Raises if some node
    passes the horizon, where the tree check fails."""
    out: list[tuple[int, int, int]] = []
    stack = [(black, 0, 0)]
    while stack:
        rem, y, nxt = stack.pop()
        out.append((rem, y, nxt))
        d = gap_len(y, horizon - 1)
        if d >= horizon:
            raise ValueError(f"start {y:#x} passes the horizon {horizon}")
        if rem > 0:
            for b in range(d, nxt - 1, -1):
                stack.append((rem - 1, y + (1 << b), b + 1))
    return out


def horizons(max_black: int, cap: int = 10_000, progress: bool = False) -> list[tuple[int, int, int, int]]:
    """For M = 0 .. max_black: (M, the least H with `NoMass M H`, a start with at most M black cells that passes H - 1
    symbols, the number of tree nodes with exactly M black cells)."""
    level = [0]
    best_d, best_y = gap_len(0, cap), 0
    rows = [(0, best_d + 1, best_y, 1)]
    for m in tqdm(range(1, max_black + 1), desc="black cells", file=sys.stderr, disable=not progress):
        nxt_level = []
        for y in level:
            d = gap_len(y, cap)
            for b in range(y.bit_length(), d + 1):
                child = y + (1 << b)
                dc = gap_len(child, cap)
                if dc >= cap:
                    raise ValueError(f"start {child:#x} passes {cap} symbols")
                nxt_level.append(child)
                if dc > best_d:
                    best_d, best_y = dc, child
        level = nxt_level
        rows.append((m, best_d + 1, best_y, len(level)))
    return rows


def subtree_sizes(horizon: int, black: int) -> dict[tuple[int, int, int], int]:
    """The number of nodes of the subtree at every node of `tree horizon black 0 0`."""
    nodes = tree_nodes(horizon, black)
    size: dict[tuple[int, int, int], int] = {}
    for rem, y, nxt in reversed(nodes):
        total = 1
        if rem > 0:
            d = gap_len(y, horizon - 1)
            for b in range(nxt, d + 1):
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
        d = gap_len(y, horizon - 1)
        for b in range(d, nxt - 1, -1):
            stack.append((rem - 1, y + (1 << b), b + 1))
    return roots, top


def passes(y: int, symbols: int) -> bool:
    """The kit's `SurvivesTo y symbols`: the acceptor takes the first `symbols` symbols of the trace of y."""
    return symbols <= gap_len(y, symbols)


HEAD = '''module

/-!
# The kit's `NoMass 40 116`: the gap form of `Q01` for every start with at most forty black cells

The kit's main branch (`Rule30ZeroCoastBridge`, commit 319ab7f) reads a start `y` of the zero-boundary left half
through its trace, bit `0` of `y`, `F y`, `F (F y)`, …, and `SurvivesTo y H` says that its acceptor `accept`, a gate
whose age runs through `0, …, 4`, takes the first `H` symbols. `NoMass M H` says that no start with at most `M` black
cells survives to `H`; the kit proves `NoMass 0 2` and that `MassDiverges`, `NoMass M H` for some `H` at every `M`, is
equivalent to its open `Q01Gap`. The pinned kit has neither module, so `Rule30Open.ZeroCoastKit` restates the
definitions verbatim from that commit.

* **`noMass_forty : NoMass 40 116`.** No start with at most forty black cells, at any depths, survives to `116`.
* **`noMass_forty_sharp : ¬ NoMass 40 115`.** A start with forty black cells survives to `115`.
* **One pass.** `gapLen n y` runs the acceptor along the trace once and counts the symbols it takes before it first
  rejects one; `survivesTo_iff_le` proves `SurvivesTo y m ↔ m ≤ gapLen n y` for `m ≤ n + 1`.
* **The light cone.** Symbol `t` of the trace reads bits `0, …, t` of the start (`trace_eq_of_agree`). So a start
  whose highest black cell lies beyond the index at which the rest of it is rejected is rejected there too, and the
  starts with at most `M` black cells that matter form a finite tree (`tree`): the children of a node `y`, whose black
  cells lie below bit `nextB`, are `y + 2 ^ b` for `nextB ≤ b ≤ gapLen 115 y`. `tree_sound` proves that a passing
  tree covers every start, and the kernel checks the tree.
* **The cut.** The tree has {nodes} nodes, so `treeCut` stops at the roots listed in `cutRoots`, whose subtrees are
  checked one by one (`cut_<i>`); `tree_of_treeCut` joins them.

The data is printed by `python -m computations.gap_mass --lean`.

The natural-language argument is `GapMass.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace ZeroCoastKit

/-! ### The kit's definitions (kit main `Rule30ZeroBoundary.IntegerForm.F` and `Rule30ZeroCoastBridge`, verbatim) -/

def F (Y : Nat) : Nat := (Y >>> 1) ^^^ (Y ||| (Y <<< 1))

def trace : Nat → Nat → List Bool
  | _, 0 => []
  | y, H + 1 => y.testBit 0 :: trace (F y) H

def gateNext (a : Nat) (g : Bool) : Option Nat :=
  match a, g with
  | 0, false => some 1
  | 1, false => some 2
  | 2, false => some 3
  | 2, true  => some 0
  | 3, false => some 4
  | 4, true  => some 0
  | _, _     => none

def acceptRest : Bool → Nat → List Bool → Bool
  | _, _, [] => true
  | true, a, b :: rest => b && acceptRest false a rest
  | false, a, b :: rest =>
    match gateNext a (!b) with
    | none => false
    | some a' => acceptRest true a' rest

def accept : List Bool → Bool
  | [] => true
  | b :: rest => (!b) && acceptRest true 0 rest

def SurvivesTo (y H : Nat) : Prop :=
  accept (trace y H) = true

instance (y H : Nat) : Decidable (SurvivesTo y H) :=
  inferInstanceAs (Decidable (accept (trace y H) = true))

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + popcountAux fuel (n / 2)

def popcount (n : Nat) : Nat :=
  popcountAux n n

def NoMass (M H : Nat) : Prop :=
  ∀ y : Nat, popcount y ≤ M → ¬ SurvivesTo y H

def MassDiverges : Prop :=
  ∀ M : Nat, ∃ H : Nat, NoMass M H

end ZeroCoastKit

namespace GapMass

open ZeroCoastKit

/-! ### The acceptor in one pass -/

/-- `gapRest n flag a y`: how many of the first `n` symbols of the trace of `y` the acceptor takes from the state
`(flag, a)` before it first rejects one, or `n`. -/
def gapRest : Nat → Bool → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, true, a, y => if y.testBit 0 then gapRest n false a (F y) + 1 else 0
  | n + 1, false, a, y =>
    match gateNext a (!(y.testBit 0)) with
    | none => 0
    | some a' => gapRest n true a' (F y) + 1

theorem gapRest_spec : ∀ n flag a y m, m ≤ n →
    acceptRest flag a (trace y m) = decide (m ≤ gapRest n flag a y) := by
  intro n
  induction n with
  | zero =>
    intro flag a y m hm
    obtain rfl : m = 0 := by omega
    cases flag <;> simp [trace, acceptRest]
  | succ n ih =>
    intro flag a y m hm
    cases m with
    | zero => cases flag <;> simp [trace, acceptRest]
    | succ m =>
      cases flag with
      | true =>
        cases hb : y.testBit 0 with
        | true => simp [trace, acceptRest, gapRest, hb, ih false a (F y) m (by omega)]
        | false => simp [trace, acceptRest, gapRest, hb]
      | false =>
        simp only [trace, acceptRest, gapRest]
        have hcase : gateNext a (!y.testBit 0) = none ∨ ∃ a', gateNext a (!y.testBit 0) = some a' := by
          cases gateNext a (!y.testBit 0) <;> simp
        rcases hcase with hg | ⟨a', hg⟩
        · simp only [hg]; simp
        · simp only [hg]; simp [ih true a' (F y) m (by omega)]

/-- `gapLen n y`: how many of the first `n + 1` symbols of the trace of `y` the kit's `accept` takes before it first
rejects one, or `n + 1`. -/
def gapLen (n y : Nat) : Nat := if y.testBit 0 then 0 else gapRest n true 0 (F y) + 1

theorem survivesTo_iff_le (n y m : Nat) (hm : m ≤ n + 1) : SurvivesTo y m ↔ m ≤ gapLen n y := by
  unfold SurvivesTo
  cases m with
  | zero => simp [trace, accept]
  | succ m =>
    cases hb : y.testBit 0 with
    | true => simp [trace, accept, gapLen, hb]
    | false => simp [trace, accept, gapLen, hb, gapRest_spec n true 0 (F y) m (by omega)]

/-! ### The light cone -/

theorem testBit_F_of_agree {y z n : Nat} (h : ∀ k, k < n + 1 → z.testBit k = y.testBit k) :
    ∀ k, k < n → (F z).testBit k = (F y).testBit k := by
  intro k hk
  simp only [F, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  rw [h (1 + k) (by omega), h k (by omega), h (k - 1) (by omega)]

theorem trace_eq_of_agree : ∀ n (y z : Nat), (∀ k, k < n → z.testBit k = y.testBit k) →
    trace z n = trace y n := by
  intro n
  induction n with
  | zero => intro y z _; rfl
  | succ n ih =>
    intro y z h
    simp only [trace]
    rw [h 0 (by omega), ih (F y) (F z) (testBit_F_of_agree h)]

/-- A start that agrees with `y` at the bits `0, …, gapLen (H - 1) y` does not survive to `H` when `y` does not. -/
theorem dies_of_agree {H y z : Nat} (hd : gapLen (H - 1) y < H)
    (h : ∀ k, k ≤ gapLen (H - 1) y → z.testBit k = y.testBit k) : ¬ SurvivesTo z H := by
  intro hz
  have hzH : H ≤ gapLen (H - 1) z := (survivesTo_iff_le (H - 1) z H (by omega)).1 hz
  have hz' : SurvivesTo z (gapLen (H - 1) y + 1) :=
    (survivesTo_iff_le (H - 1) z _ (by omega)).2 (by omega)
  unfold SurvivesTo at hz'
  rw [trace_eq_of_agree _ y z (fun k hk => h k (by omega))] at hz'
  have := (survivesTo_iff_le (H - 1) y _ (by omega)).1 hz'
  omega

/-! ### Bits -/

theorem testBit_high {y n k : Nat} (hy : y < 2 ^ n) (hk : n ≤ k) : y.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hk))

theorem testBit_add_low {y b k : Nat} (hk : k < b) : (y + 2 ^ b).testBit k = y.testBit k := by
  rw [Nat.add_comm]
  exact Nat.testBit_two_pow_add_gt hk y

theorem testBit_add_top {y b : Nat} (hy : y < 2 ^ b) : (y + 2 ^ b).testBit b = true := by
  rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hy]
  rfl

/-! ### Lists of positions -/

/-- The largest entry of a list of positions, `0` for the empty list. -/
def listMax (l : List Nat) : Nat := l.foldr max 0

theorem le_listMax : ∀ {l : List Nat} {k : Nat}, k ∈ l → k ≤ listMax l
  | a :: l, k, h => by
    simp only [listMax, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax h) (Nat.le_max_right _ _)

/-- The least set bit at or above `a`, once some bit in `[a, a + n)` is set. -/
theorem exists_least (z a : Nat) : ∀ n, (∃ k, a ≤ k ∧ k < a + n ∧ z.testBit k = true) →
    ∃ k, a ≤ k ∧ z.testBit k = true ∧ ∀ i, a ≤ i → i < k → z.testBit i = false := by
  intro n
  induction n with
  | zero => rintro ⟨k, h1, h2, _⟩; omega
  | succ n ih =>
    rintro ⟨k, h1, h2, h3⟩
    by_cases hlow : ∃ k, a ≤ k ∧ k < a + n ∧ z.testBit k = true
    · exact ih hlow
    · refine ⟨k, h1, h3, fun i hi1 hi2 => ?_⟩
      cases hzi : z.testBit i with
      | false => rfl
      | true => exact absurd ⟨i, hi1, by omega, hzi⟩ hlow

/-- The set bits of a number lie in a list as long as its `popcount`. -/
theorem exists_list_popcountAux : ∀ fuel n, n ≤ fuel →
    ∃ l : List Nat, l.length = popcountAux fuel n ∧ ∀ k, n.testBit k = true → k ∈ l := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    exact ⟨[], rfl, fun k hk => by simp at hk⟩
  | succ fuel ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      exact ⟨[], by simp [popcountAux], fun k hk => by simp at hk⟩
    · obtain ⟨l, hlen, hmem⟩ := ih (n / 2) (by omega)
      refine ⟨(if n % 2 = 1 then [0] else []) ++ l.map (· + 1), ?_, fun k hk => ?_⟩
      · simp only [popcountAux, h0, ite_false, List.length_append, List.length_map, hlen]
        split <;> simp_all <;> omega
      · cases k with
        | zero =>
          have h1 : n % 2 = 1 := by simpa [Nat.testBit_zero] using hk
          simp [h1]
        | succ k =>
          have hk' : (n / 2).testBit k = true := by
            rw [← hk, Nat.testBit_succ]
          exact List.mem_append_right _ (List.mem_map.2 ⟨k, hmem k hk', rfl⟩)

theorem exists_list_popcount (n : Nat) :
    ∃ l : List Nat, l.length = popcount n ∧ ∀ k, n.testBit k = true → k ∈ l :=
  exists_list_popcountAux n n (Nat.le_refl n)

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
`y` does not survive to `H` and, if `rem > 0`, every child `y + 2 ^ b` with `nextB ≤ b ≤ gapLen (H - 1) y` passes. -/
def tree (H : Nat) : Nat → Nat → Nat → Bool
  | 0, y, _ => decide (gapLen (H - 1) y < H)
  | rem + 1, y, nextB =>
    decide (gapLen (H - 1) y < H) &&
      checkRange (fun b => tree H rem (y + 2 ^ b) (b + 1)) nextB (gapLen (H - 1) y + 1 - nextB)

/-- **Soundness of the tree.** If the node `(rem, y, nextB)` passes, no start that agrees with `y` below bit `nextB`
and has at most `rem` set bits from `nextB` on survives to `H`. -/
theorem tree_sound (H : Nat) : ∀ rem y nextB, tree H rem y nextB = true → y < 2 ^ nextB →
    ∀ (z : Nat) (l : List Nat), l.length ≤ rem →
    (∀ k, k < nextB → z.testBit k = y.testBit k) →
    (∀ k, nextB ≤ k → z.testBit k = true → k ∈ l) → ¬ SurvivesTo z H := by
  intro rem
  induction rem with
  | zero =>
    intro y nextB ht hy z l hl hagree hset
    have hd : gapLen (H - 1) y < H := by simpa [tree] using ht
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine dies_of_agree hd (fun k _ => ?_)
    by_cases hk : k < nextB
    · exact hagree k hk
    · cases hzk : z.testBit k with
      | false => exact (testBit_high hy (by omega)).symm
      | true => exact absurd (hset k (by omega) hzk) (by simp)
  | succ rem ih =>
    intro y nextB ht hy z l hl hagree hset
    simp only [tree, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hd, hrange⟩ := ht
    by_cases hsome : ∃ k, nextB ≤ k ∧ k < nextB + (listMax l + 1) ∧ z.testBit k = true
    · obtain ⟨b, hb, hzb, hleast⟩ := exists_least z nextB (listMax l + 1) hsome
      have hyb : y < 2 ^ b := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hb)
      by_cases hfar : gapLen (H - 1) y < b
      · refine dies_of_agree hd (fun k hk => ?_)
        by_cases hkn : k < nextB
        · exact hagree k hkn
        · rw [hleast k (by omega) (by omega), testBit_high hy (by omega)]
      · have hchild : tree H rem (y + 2 ^ b) (b + 1) = true :=
          checkRange_mem (f := fun b => tree H rem (y + 2 ^ b) (b + 1)) (b := b) hrange (by omega) (by omega)
        have hmem : b ∈ l := hset b hb hzb
        refine ih (y + 2 ^ b) (b + 1) hchild (by rw [Nat.pow_succ]; omega) z (l.erase b)
          (by rw [List.length_erase_of_mem hmem]; omega) (fun k hk => ?_) (fun k hk hzk => ?_)
        · by_cases hkn : k < nextB
          · rw [hagree k hkn, testBit_add_low (by omega)]
          · by_cases hkb : k = b
            · subst hkb; rw [hzb, testBit_add_top hyb]
            · rw [hleast k (by omega) (by omega), testBit_add_low (by omega), testBit_high hy (by omega)]
        · exact (List.mem_erase_of_ne (by omega)).2 (hset k (by omega) hzk)
    · refine dies_of_agree hd (fun k _ => ?_)
      by_cases hkn : k < nextB
      · exact hagree k hkn
      · cases hzk : z.testBit k with
        | false => exact (testBit_high hy (by omega)).symm
        | true =>
          exact absurd ⟨k, by omega, by have := le_listMax (hset k (by omega) hzk); omega, hzk⟩ hsome

/-- A passing tree from the empty start gives `NoMass`. -/
theorem noMass_of_tree {M H : Nat} (h : tree H M 0 0 = true) : NoMass M H := by
  intro z hz
  obtain ⟨l, hlen, hmem⟩ := exists_list_popcount z
  exact tree_sound H M 0 0 h (by decide) z l (by omega) (fun k hk => by omega) (fun k _ hk => hmem k hk)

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
  | 0, y, _ => decide (gapLen (H - 1) y < H)
  | rem + 1, y, nextB =>
    onList roots (rem + 1) y nextB ||
      (decide (gapLen (H - 1) y < H) &&
        checkRange (fun b => treeCut H roots rem (y + 2 ^ b) (b + 1)) nextB (gapLen (H - 1) y + 1 - nextB))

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

/-! ### The certificate -/

'''


TAIL = '''
/-- **The tree passes.** -/
theorem tree_forty : tree {horizon} {black} 0 0 = true :=
  tree_of_treeCut {horizon} cutRoots cut_roots {black} 0 0 cut_top

/-- **`NoMass {black} {horizon}`.** No start with at most {black} black cells, at any depths, survives to `{horizon}`. -/
theorem noMass_forty : NoMass {black} {horizon} :=
  noMass_of_tree tree_forty

/-- No start with at most `M ≤ {black}` black cells survives to `{horizon}`. -/
theorem noMass_le_forty {M : Nat} (hM : M ≤ {black}) : NoMass M {horizon} :=
  fun y hy => noMass_forty y (Nat.le_trans hy hM)

/-! ### The bound is sharp -/

/-- A start with {black} black cells, at bits up to {top}. -/
def sharpStart : Nat := {sharp}

theorem sharp_popcount : popcount sharpStart ≤ {black} := by
  decide +kernel

theorem sharp_survives : SurvivesTo sharpStart {before} := by
  decide +kernel

/-- **The bound `{horizon}` is sharp**: a start with {black} black cells survives to `{before}`. -/
theorem noMass_forty_sharp : ¬ NoMass {black} {before} :=
  fun h => h sharpStart sharp_popcount sharp_survives

end GapMass
end Rule30Open
'''


def lean_module(horizon: int = HORIZON, black: int = BLACK, limit: int = LIMIT) -> str:
    """The module `Rule30Open/PeriodTwo/GapMass.lean`."""
    roots, top = chunks(horizon, black, limit)
    nodes = len(tree_nodes(horizon, black))
    parts = [HEAD.replace("{nodes}", f"{nodes:,}")]
    parts.append(f"/-- The roots of the subtrees checked one by one ({len(roots)} roots; the top has {top} nodes). -/\n")
    entries = ", ".join(f"({r}, {y}, {n})" for r, y, n in roots)
    parts.append(f"def cutRoots : List (Nat × Nat × Nat) := [{entries}]\n")
    for i, (r, y, n) in enumerate(roots):
        parts.append(f"\ntheorem cut_{i} : tree {horizon} {r} {y} {n} = true := by\n  decide +kernel\n")
    parts.append(f"\ntheorem cut_top : treeCut {horizon} cutRoots {black} 0 0 = true := by\n  decide +kernel\n")
    cases = "\n".join(f"  · exact cut_{i}" for i in range(len(roots)))
    parts.append(
        "\ntheorem cut_roots : ∀ p ∈ cutRoots, tree {h} p.1 p.2.1 p.2.2 = true := by\n".replace("{h}", str(horizon))
        + "  intro p hp\n"
        + "  simp only [cutRoots, List.mem_cons, List.not_mem_nil, or_false] at hp\n"
        + "  rcases hp with " + " | ".join(["rfl"] * len(roots)) + "\n"
        + cases + "\n"
    )
    rows = horizons(black)
    _, h_least, sharp, _ = rows[-1]
    if h_least != horizon:
        raise ValueError(f"the least horizon for {black} black cells is {h_least}, not {horizon}")
    tail = TAIL.replace("{horizon}", str(horizon)).replace("{black}", str(black))
    tail = tail.replace("{before}", str(horizon - 1)).replace("{sharp}", str(sharp))
    tail = tail.replace("{top}", str(sharp.bit_length() - 1))
    parts.append(tail)
    return "".join(parts)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--max-black", type=int, default=BLACK, help="the table of least horizons for M up to this")
    parser.add_argument("--lean", action="store_true", help="print the module GapMass.lean")
    args = parser.parse_args()
    if args.lean:
        sys.stdout.write(lean_module())
        return
    print("M  least H  starts with M black cells on the tree  a start that passes H - 1 symbols (bits, lowest first)")
    for m, h, y, count in horizons(args.max_black, progress=True):
        print(f"{m:2d} {h:7d} {count:10d}  {format(y, 'b')[::-1]}")


if __name__ == "__main__":
    main()
