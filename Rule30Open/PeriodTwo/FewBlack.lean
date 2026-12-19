module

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

/-! ### The certificate -/

/-- The roots of the subtrees checked one by one (56 roots; the top has 22 nodes). -/
def cutRoots : List (Nat × Nat × Nat) := [(9, 7, 3), (8, 27, 5), (7, 107, 7), (7, 171, 8), (7, 299, 9), (7, 555, 10), (6, 3115, 12), (6, 5163, 13), (7, 203, 8), (6, 843, 10), (6, 1355, 11), (6, 2379, 12), (6, 4427, 13), (6, 8523, 14), (6, 16715, 15), (6, 33099, 16), (6, 65867, 17), (6, 131403, 18), (6, 262475, 19), (9, 19, 5), (7, 227, 8), (7, 355, 9), (6, 963, 10), (6, 1475, 11), (6, 2499, 12), (6, 4547, 13), (6, 8643, 14), (6, 16835, 15), (6, 33219, 16), (6, 65987, 17), (8, 323, 9), (8, 579, 10), (8, 1091, 11), (7, 6211, 13), (7, 10307, 14), (7, 18499, 15), (7, 12355, 14), (7, 20547, 15), (7, 36931, 16), (7, 69699, 17), (7, 61, 6), (7, 93, 7), (7, 157, 8), (6, 797, 10), (6, 1309, 11), (6, 2333, 12), (6, 4381, 13), (6, 8477, 14), (6, 16669, 15), (6, 33053, 16), (6, 65821, 17), (7, 117, 7), (7, 181, 8), (7, 309, 9), (7, 213, 8), (7, 341, 9)]

theorem cut_0 : tree 83 9 7 3 = true := by
  decide +kernel

theorem cut_1 : tree 83 8 27 5 = true := by
  decide +kernel

theorem cut_2 : tree 83 7 107 7 = true := by
  decide +kernel

theorem cut_3 : tree 83 7 171 8 = true := by
  decide +kernel

theorem cut_4 : tree 83 7 299 9 = true := by
  decide +kernel

theorem cut_5 : tree 83 7 555 10 = true := by
  decide +kernel

theorem cut_6 : tree 83 6 3115 12 = true := by
  decide +kernel

theorem cut_7 : tree 83 6 5163 13 = true := by
  decide +kernel

theorem cut_8 : tree 83 7 203 8 = true := by
  decide +kernel

theorem cut_9 : tree 83 6 843 10 = true := by
  decide +kernel

theorem cut_10 : tree 83 6 1355 11 = true := by
  decide +kernel

theorem cut_11 : tree 83 6 2379 12 = true := by
  decide +kernel

theorem cut_12 : tree 83 6 4427 13 = true := by
  decide +kernel

theorem cut_13 : tree 83 6 8523 14 = true := by
  decide +kernel

theorem cut_14 : tree 83 6 16715 15 = true := by
  decide +kernel

theorem cut_15 : tree 83 6 33099 16 = true := by
  decide +kernel

theorem cut_16 : tree 83 6 65867 17 = true := by
  decide +kernel

theorem cut_17 : tree 83 6 131403 18 = true := by
  decide +kernel

theorem cut_18 : tree 83 6 262475 19 = true := by
  decide +kernel

theorem cut_19 : tree 83 9 19 5 = true := by
  decide +kernel

theorem cut_20 : tree 83 7 227 8 = true := by
  decide +kernel

theorem cut_21 : tree 83 7 355 9 = true := by
  decide +kernel

theorem cut_22 : tree 83 6 963 10 = true := by
  decide +kernel

theorem cut_23 : tree 83 6 1475 11 = true := by
  decide +kernel

theorem cut_24 : tree 83 6 2499 12 = true := by
  decide +kernel

theorem cut_25 : tree 83 6 4547 13 = true := by
  decide +kernel

theorem cut_26 : tree 83 6 8643 14 = true := by
  decide +kernel

theorem cut_27 : tree 83 6 16835 15 = true := by
  decide +kernel

theorem cut_28 : tree 83 6 33219 16 = true := by
  decide +kernel

theorem cut_29 : tree 83 6 65987 17 = true := by
  decide +kernel

theorem cut_30 : tree 83 8 323 9 = true := by
  decide +kernel

theorem cut_31 : tree 83 8 579 10 = true := by
  decide +kernel

theorem cut_32 : tree 83 8 1091 11 = true := by
  decide +kernel

theorem cut_33 : tree 83 7 6211 13 = true := by
  decide +kernel

theorem cut_34 : tree 83 7 10307 14 = true := by
  decide +kernel

theorem cut_35 : tree 83 7 18499 15 = true := by
  decide +kernel

theorem cut_36 : tree 83 7 12355 14 = true := by
  decide +kernel

theorem cut_37 : tree 83 7 20547 15 = true := by
  decide +kernel

theorem cut_38 : tree 83 7 36931 16 = true := by
  decide +kernel

theorem cut_39 : tree 83 7 69699 17 = true := by
  decide +kernel

theorem cut_40 : tree 83 7 61 6 = true := by
  decide +kernel

theorem cut_41 : tree 83 7 93 7 = true := by
  decide +kernel

theorem cut_42 : tree 83 7 157 8 = true := by
  decide +kernel

theorem cut_43 : tree 83 6 797 10 = true := by
  decide +kernel

theorem cut_44 : tree 83 6 1309 11 = true := by
  decide +kernel

theorem cut_45 : tree 83 6 2333 12 = true := by
  decide +kernel

theorem cut_46 : tree 83 6 4381 13 = true := by
  decide +kernel

theorem cut_47 : tree 83 6 8477 14 = true := by
  decide +kernel

theorem cut_48 : tree 83 6 16669 15 = true := by
  decide +kernel

theorem cut_49 : tree 83 6 33053 16 = true := by
  decide +kernel

theorem cut_50 : tree 83 6 65821 17 = true := by
  decide +kernel

theorem cut_51 : tree 83 7 117 7 = true := by
  decide +kernel

theorem cut_52 : tree 83 7 181 8 = true := by
  decide +kernel

theorem cut_53 : tree 83 7 309 9 = true := by
  decide +kernel

theorem cut_54 : tree 83 7 213 8 = true := by
  decide +kernel

theorem cut_55 : tree 83 7 341 9 = true := by
  decide +kernel

theorem cut_top : treeCut 83 cutRoots 12 0 0 = true := by
  decide +kernel

theorem cut_roots : ∀ p ∈ cutRoots, tree 83 p.1 p.2.1 p.2.2 = true := by
  intro p hp
  simp only [cutRoots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2
  · exact cut_3
  · exact cut_4
  · exact cut_5
  · exact cut_6
  · exact cut_7
  · exact cut_8
  · exact cut_9
  · exact cut_10
  · exact cut_11
  · exact cut_12
  · exact cut_13
  · exact cut_14
  · exact cut_15
  · exact cut_16
  · exact cut_17
  · exact cut_18
  · exact cut_19
  · exact cut_20
  · exact cut_21
  · exact cut_22
  · exact cut_23
  · exact cut_24
  · exact cut_25
  · exact cut_26
  · exact cut_27
  · exact cut_28
  · exact cut_29
  · exact cut_30
  · exact cut_31
  · exact cut_32
  · exact cut_33
  · exact cut_34
  · exact cut_35
  · exact cut_36
  · exact cut_37
  · exact cut_38
  · exact cut_39
  · exact cut_40
  · exact cut_41
  · exact cut_42
  · exact cut_43
  · exact cut_44
  · exact cut_45
  · exact cut_46
  · exact cut_47
  · exact cut_48
  · exact cut_49
  · exact cut_50
  · exact cut_51
  · exact cut_52
  · exact cut_53
  · exact cut_54
  · exact cut_55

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
def sharpStart : Nat := 590331839448856201547

/-- The depths of the black cells of `sharpStart`. -/
def sharpDepths : List Nat := [1, 2, 4, 7, 9, 12, 17, 31, 35, 39, 56, 70]

theorem sharp_survives : firstEven 82 0 sharpStart = 82 := by decide +kernel

theorem sharp_depths (k : Nat) (hk : 1 ≤ k) (h : toFun sharpStart k = true) : k ∈ sharpDepths := by
  have hk' : k < 70 + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt fun hlt => by
    rw [toFun_high (nextB := 70) (by decide) hlt] at h
    exact Bool.noConfusion h)
  have hall : ∀ k, k < 70 + 1 → 1 ≤ k → toFun sharpStart k = true → k ∈ sharpDepths := by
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
