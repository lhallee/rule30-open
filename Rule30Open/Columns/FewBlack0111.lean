module

public import Rule30Open.Columns.FewBlackLeft
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton

/-!
# `C3 w0111` for every start with at most 16 black cells

The kit's `Rule30PeriodFourSkeleton.C3 w0111` says that no finitely supported left half keeps column `-1` equal to `(*, 0, 0, 1)` at the phases `(0, 1, 2, 3)` beside the driver `(0, 1, 1, 0)` for all large
steps. This module proves the statement for the starts black at no more than `M = 16` depths, at any depths:

* `from_phase`: from each start phase `φ < 4` such a start breaks the pattern, read from phase `φ` beside the
  kit's driver shifted by `φ`, at some step `< Hph φ`; the horizons `Hph φ` are 66, 51, 120 and 65.
* `sharp`: from each phase some start black at no more than `M` depths keeps the pattern at every step
  `< Hph φ - 1` and breaks it at step `Hph φ - 1`, so no horizon can be lowered.
* `restart`, `many_black`: a start that keeps the pattern from step `K` on has, at every step `K' ≥ K`, a black
  cell at a depth outside any list of `M` depths.
* `kit_form`: the kit's statement for the starts whose rows have at most `M` black cells at arbitrarily late
  steps.

The namespaces `P0`, `P1`, `P2`, `P3` check the tree of `FewBlackLeft.tree` from each phase, cut into a top part and groups of
subtrees, one `decide +kernel` per group. Written by `python -m computations.few_black_left lean 0111`.

The natural-language argument is `FewBlack0111.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlack0111

open Ruliology.CellularAutomata FewBlackLeft Rule30PeriodFourSkeleton
open Rule30Ether (wordAt w0001 w0011 w0111)

/-! ### From phase 0

The tree of the checker `(ff4 0 1 1 0 2 1 1 0 17 0)` with the horizon `66`: 3249 nodes and 113285 simulated steps,
cut into a top part of 1 node and 3 subtrees checked in 1 group. -/

namespace P0

def grp0 : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2), (15, 4, 3)]

theorem grp0_pass : (grp0.all fun p => tree (ff4 0 1 1 0 2 1 1 0 17 0) 66 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0]

def cutRoots : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2), (15, 4, 3)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff4 0 1 1 0 2 1 1 0 17 0) 66 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, trivial⟩

theorem cut_top : treeCut (ff4 0 1 1 0 2 1 1 0 17 0) 66 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 66. -/
theorem tree_pass : tree (ff4 0 1 1 0 2 1 1 0 17 0) 66 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 66 ≤ 4 * 17 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 65. -/
def sharpStart : Nat := 21111869943648804

def sharpDepths : List Nat := [3, 6, 10, 13, 17, 20, 24, 27, 31, 34, 38, 41, 49, 50, 52, 55]

theorem sharp_fail : (ff4 0 1 1 0 2 1 1 0 17 0) sharpStart = 65 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 55) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P0

/-! ### From phase 1

The tree of the checker `(ff4 1 1 0 0 1 1 0 2 13 0)` with the horizon `51`: 715 nodes and 20060 simulated steps,
cut into a top part of 1 node and 2 subtrees checked in 1 group. -/

namespace P1

def grp0 : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2)]

theorem grp0_pass : (grp0.all fun p => tree (ff4 1 1 0 0 1 1 0 2 13 0) 51 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0]

def cutRoots : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff4 1 1 0 0 1 1 0 2 13 0) 51 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, trivial⟩

theorem cut_top : treeCut (ff4 1 1 0 0 1 1 0 2 13 0) 51 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 51. -/
theorem tree_pass : tree (ff4 1 1 0 0 1 1 0 2 13 0) 51 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 51 ≤ 4 * 13 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 50. -/
def sharpStart : Nat := 140739152773374

def sharpDepths : List Nat := [2, 3, 4, 5, 6, 7, 8, 17, 19, 21, 22, 25, 26, 30, 31, 48]

theorem sharp_fail : (ff4 1 1 0 0 1 1 0 2 13 0) sharpStart = 50 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 48) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P1

/-! ### From phase 2

The tree of the checker `(ff4 1 0 0 1 1 0 2 1 30 0)` with the horizon `120`: 7095 nodes and 322141 simulated steps,
cut into a top part of 2 nodes and 14 subtrees checked in 3 groups. -/

namespace P2

def grp0 : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2), (15, 4, 3), (15, 8, 4), (15, 16, 5), (15, 32, 6), (14, 192, 8), (14, 320, 9), (14, 576, 10), (14, 1088, 11), (14, 2112, 12), (14, 4160, 13)]

theorem grp0_pass : (grp0.all fun p => tree (ff4 1 0 0 1 1 0 2 1 30 0) 120 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp1 : List (Nat × Nat × Nat) := [(14, 8256, 14)]

theorem grp1_pass : (grp1.all fun p => tree (ff4 1 0 0 1 1 0 2 1 30 0) 120 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp2 : List (Nat × Nat × Nat) := [(15, 128, 8)]

theorem grp2_pass : (grp2.all fun p => tree (ff4 1 0 0 1 1 0 2 1 30 0) 120 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0, grp1, grp2]

def cutRoots : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2), (15, 4, 3), (15, 8, 4), (15, 16, 5), (15, 32, 6), (14, 192, 8), (14, 320, 9), (14, 576, 10), (14, 1088, 11), (14, 2112, 12), (14, 4160, 13), (14, 8256, 14), (15, 128, 8)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff4 1 0 0 1 1 0 2 1 30 0) 120 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, ⟨grp1_pass, ⟨grp2_pass, trivial⟩⟩⟩

theorem cut_top : treeCut (ff4 1 0 0 1 1 0 2 1 30 0) 120 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 120. -/
theorem tree_pass : tree (ff4 1 0 0 1 1 0 2 1 30 0) 120 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 120 ≤ 4 * 30 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 119. -/
def sharpStart : Nat := 2616590542883692663196470591103040

def sharpDepths : List Nat := [7, 14, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 98, 105, 112]

theorem sharp_fail : (ff4 1 0 0 1 1 0 2 1 30 0) sharpStart = 119 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 112) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P2

/-! ### From phase 3

The tree of the checker `(ff4 0 0 1 1 0 2 1 1 17 0)` with the horizon `65`: 2625 nodes and 92717 simulated steps,
cut into a top part of 1 node and 1 subtree checked in 1 group. -/

namespace P3

def grp0 : List (Nat × Nat × Nat) := [(15, 1, 1)]

theorem grp0_pass : (grp0.all fun p => tree (ff4 0 0 1 1 0 2 1 1 17 0) 65 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0]

def cutRoots : List (Nat × Nat × Nat) := [(15, 1, 1)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff4 0 0 1 1 0 2 1 1 17 0) 65 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, trivial⟩

theorem cut_top : treeCut (ff4 0 0 1 1 0 2 1 1 17 0) 65 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 65. -/
theorem tree_pass : tree (ff4 0 0 1 1 0 2 1 1 17 0) 65 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 65 ≤ 4 * 17 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 64. -/
def sharpStart : Nat := 5666932599558369

def sharpDepths : List Nat := [1, 6, 7, 8, 13, 21, 24, 29, 32, 33, 34, 36, 42, 46, 51, 53]

theorem sharp_fail : (ff4 0 0 1 1 0 2 1 1 17 0) sharpStart = 64 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 53) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P3

/-! ### The kit's statement -/

/-- The number of black cells. -/
abbrev M : Nat := 16

/-- The horizon of each start phase. -/
def Hph (φ : Nat) : Nat := if φ = 0 then 66 else if φ = 1 then 51 else if φ = 2 then 120 else 65

/-- The largest horizon. -/
abbrev H : Nat := 120

theorem Hph_le (φ : Nat) : Hph φ ≤ H := by
  unfold Hph; split <;> (try split) <;> (try split) <;> decide

/-- The kit's driver as a schedule. -/
theorem drv (k : Nat) : wordAt (effWord w0111) k = decide (sched4 0 1 1 0 k = 1) := by
  rw [← sched4_mod]; unfold wordAt; rw [effWord_0111]
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;> rw [h] <;> rfl

/-- The driver of the checker from phase `φ` is the kit's driver shifted by `φ`. -/
theorem drv_shift (φ : Nat) :
    (fun t => decide (sched4 (sched4 0 1 1 0 φ) (sched4 0 1 1 0 (φ + 1)) (sched4 0 1 1 0 (φ + 2)) (sched4 0 1 1 0 (φ + 3)) t = 1)) = fun k => wordAt (effWord w0111) (φ + k) := by
  funext k; rw [drv, rot4 0 1 1 0 φ k]

/-- The kit's driver depends on the step modulo 4. -/
theorem drv_mod (K k : Nat) : wordAt (effWord w0111) (K % 4 + k) = wordAt (effWord w0111) (K + k) := by
  unfold wordAt; rw [show (K % 4 + k) % 4 = (K + k) % 4 by omega]

/-- The kit's pattern: at the kit phase `ψ` column `-1` breaks it exactly when it has the value
`sched4 2 1 1 0 ψ` (`2`: never). -/
theorem fits_false (ψ : Nat) (b : Bool) (h : b.toNat = sched4 2 1 1 0 ψ) :
    fits (colPattern w0111) (ψ % 4) b = false := by
  rw [fits_0011 w0111 (Or.inr rfl), ← sched4_mod] at *
  rcases (show ψ % 4 = 0 ∨ ψ % 4 = 1 ∨ ψ % 4 = 2 ∨ ψ % 4 = 3 by omega) with hψ | hψ | hψ | hψ <;> rw [hψ] at h ⊢ <;> cases b <;>
    simp_all [sched4]

theorem fits_true (ψ : Nat) (b : Bool) (h : b.toNat ≠ sched4 2 1 1 0 ψ) :
    fits (colPattern w0111) (ψ % 4) b = true := by
  rw [fits_0011 w0111 (Or.inr rfl), ← sched4_mod] at *
  rcases (show ψ % 4 = 0 ∨ ψ % 4 = 1 ∨ ψ % 4 = 2 ∨ ψ % 4 = 3 by omega) with hψ | hψ | hψ | hψ <;> rw [hψ] at h ⊢ <;> cases b <;>
    simp_all [sched4]

/-- **From step `0`, each phase.** Every start black at no more than `M` depths breaks the kit's pattern, read from
phase `φ` beside the kit's driver shifted by `φ`, at some step `< Hph φ`. -/
theorem from_phase (φ : Nat) (hφ : φ < 4) (s : Int → Bool) (l : List Nat) (hl : l.length ≤ M)
    (hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) :
    ∃ t, t < Hph φ ∧
      fits (colPattern w0111) ((φ + t) % 4) (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) (φ + k)) s t (-1)) = false := by
  rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 by omega) with rfl | rfl | rfl | rfl
  · obtain ⟨t, ht, h⟩ := few4 0 1 1 0 2 1 1 0 _ _ _ (by decide) P0.horizon_le
      P0.tree_pass s l hl hs
    rw [show (fun t => decide (sched4 0 1 1 0 t = 1)) = (fun k => wordAt (effWord w0111) (0 + k)) from
      drv_shift 0] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot4 2 1 1 0 0 t]; exact h)⟩
  · obtain ⟨t, ht, h⟩ := few4 1 1 0 0 1 1 0 2 _ _ _ (by decide) P1.horizon_le
      P1.tree_pass s l hl hs
    rw [show (fun t => decide (sched4 1 1 0 0 t = 1)) = (fun k => wordAt (effWord w0111) (1 + k)) from
      drv_shift 1] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot4 2 1 1 0 1 t]; exact h)⟩
  · obtain ⟨t, ht, h⟩ := few4 1 0 0 1 1 0 2 1 _ _ _ (by decide) P2.horizon_le
      P2.tree_pass s l hl hs
    rw [show (fun t => decide (sched4 1 0 0 1 t = 1)) = (fun k => wordAt (effWord w0111) (2 + k)) from
      drv_shift 2] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot4 2 1 1 0 2 t]; exact h)⟩
  · obtain ⟨t, ht, h⟩ := few4 0 0 1 1 0 2 1 1 _ _ _ (by decide) P3.horizon_le
      P3.tree_pass s l hl hs
    rw [show (fun t => decide (sched4 0 0 1 1 t = 1)) = (fun k => wordAt (effWord w0111) (3 + k)) from
      drv_shift 3] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot4 2 1 1 0 3 t]; exact h)⟩

/-- **Sharpness, each phase.** From each start phase `φ` some start black at no more than `M` depths keeps the kit's
pattern at every step `< Hph φ - 1` and breaks it at step `Hph φ - 1`. -/
theorem sharp (φ : Nat) (hφ : φ < 4) : ∃ (y : Nat) (l : List Nat), l.length = M ∧
    (∀ k : Nat, 1 ≤ k → ofNat y (-(k : Int)) = true → k ∈ l) ∧
    (∀ t, t < Hph φ - 1 →
      fits (colPattern w0111) ((φ + t) % 4) (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) (φ + k)) (ofNat y) t (-1)) = true) ∧
    fits (colPattern w0111) ((φ + (Hph φ - 1)) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) (φ + k)) (ofNat y) (Hph φ - 1) (-1)) = false := by
  rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 by omega) with rfl | rfl | rfl | rfl
  · obtain ⟨hok, hbad⟩ := keeps4 0 1 1 0 2 1 1 0 _ _ _ (by decide) P0.sharp_fail (by decide)
    rw [show (fun t => decide (sched4 0 1 1 0 t = 1)) = (fun k => wordAt (effWord w0111) (0 + k)) from
      drv_shift 0] at hok hbad
    exact ⟨P0.sharpStart, P0.sharpDepths, P0.sharp_length, P0.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot4 2 1 1 0 0 t]; exact hok t ht),
      fits_false _ _ (by rw [rot4 2 1 1 0 0 (Hph 0 - 1)]; exact hbad)⟩
  · obtain ⟨hok, hbad⟩ := keeps4 1 1 0 0 1 1 0 2 _ _ _ (by decide) P1.sharp_fail (by decide)
    rw [show (fun t => decide (sched4 1 1 0 0 t = 1)) = (fun k => wordAt (effWord w0111) (1 + k)) from
      drv_shift 1] at hok hbad
    exact ⟨P1.sharpStart, P1.sharpDepths, P1.sharp_length, P1.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot4 2 1 1 0 1 t]; exact hok t ht),
      fits_false _ _ (by rw [rot4 2 1 1 0 1 (Hph 1 - 1)]; exact hbad)⟩
  · obtain ⟨hok, hbad⟩ := keeps4 1 0 0 1 1 0 2 1 _ _ _ (by decide) P2.sharp_fail (by decide)
    rw [show (fun t => decide (sched4 1 0 0 1 t = 1)) = (fun k => wordAt (effWord w0111) (2 + k)) from
      drv_shift 2] at hok hbad
    exact ⟨P2.sharpStart, P2.sharpDepths, P2.sharp_length, P2.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot4 2 1 1 0 2 t]; exact hok t ht),
      fits_false _ _ (by rw [rot4 2 1 1 0 2 (Hph 2 - 1)]; exact hbad)⟩
  · obtain ⟨hok, hbad⟩ := keeps4 0 0 1 1 0 2 1 1 _ _ _ (by decide) P3.sharp_fail (by decide)
    rw [show (fun t => decide (sched4 0 0 1 1 t = 1)) = (fun k => wordAt (effWord w0111) (3 + k)) from
      drv_shift 3] at hok hbad
    exact ⟨P3.sharpStart, P3.sharpDepths, P3.sharp_length, P3.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot4 2 1 1 0 3 t]; exact hok t ht),
      fits_false _ _ (by rw [rot4 2 1 1 0 3 (Hph 3 - 1)]; exact hbad)⟩

/-- **The restart.** A start that keeps the kit's pattern from step `K` on has, at step `K`, a black cell at a depth
outside any list of `M` depths: its row at step `K` is a start read from phase `K % 4`. -/
theorem restart (s : Int → Bool) (K : Nat)
    (hK : ∀ k, K ≤ k → fits (colPattern w0111) (k % 4) (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s k (-1)) = true)
    (l : List Nat) (hl : l.length ≤ M) :
    ∃ k : Nat, 1 ≤ k ∧ Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s K (-(k : Int)) = true ∧ k ∉ l := by
  refine Classical.byContradiction fun hne => ?_
  have hs : ∀ k : Nat, 1 ≤ k →
      Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s K (-(k : Int)) = true → k ∈ l := by
    intro k hk hb
    exact Classical.byContradiction fun hk' => hne ⟨k, hk, hb, hk'⟩
  obtain ⟨t, -, ht⟩ := from_phase (K % 4) (Nat.mod_lt _ (by decide))
    (fun q => Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s K q) l hl hs
  have e := L_add (fun k => wordAt (effWord w0111) k) s K t (-1) (by decide)
  have drv_shift_K : (fun k => wordAt (effWord w0111) ((K % 4) + k)) = fun k => wordAt (effWord w0111) (K + k) := by
    funext k; exact drv_mod K k
  rw [drv_shift_K, ← e, show (K % 4 + t) % 4 = (K + t) % 4 by omega, hK (K + t) (by omega)] at ht
  exact Bool.noConfusion ht

/-- **Every step from the start of the pattern on.** A start that keeps the kit's pattern from step `K` on has more
than `M` black cells at every step `K' ≥ K`. -/
theorem many_black (s : Int → Bool) (K : Nat)
    (hK : ∀ k, K ≤ k → fits (colPattern w0111) (k % 4) (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s k (-1)) = true)
    (K' : Nat) (hK' : K ≤ K') (l : List Nat) (hl : l.length ≤ M) :
    ∃ k : Nat, 1 ≤ k ∧ Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s K' (-(k : Int)) = true ∧ k ∉ l :=
  restart s K' (fun k hk => hK k (by omega)) l hl

/-- **The kit's form.** A start whose rows have at most `M` black cells at arbitrarily late steps does not keep the
kit's pattern for all large steps. -/
theorem kit_form (s : Int → Bool)
    (hfew : ∀ K, ∃ K', K ≤ K' ∧ ∃ l : List Nat, l.length ≤ M ∧
      ∀ k : Nat, 1 ≤ k → Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s K' (-(k : Int)) = true → k ∈ l) :
    ¬ ∃ K, ∀ k, K ≤ k →
      fits (colPattern w0111) (k % 4) (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s k (-1)) = true := by
  rintro ⟨K, hK⟩
  obtain ⟨K', hKK', l, hl, hs⟩ := hfew K
  obtain ⟨k, hk, hb, hkl⟩ := many_black s K hK K' hKK' l hl
  exact hkl (hs k hk hb)

end FewBlack0111
end Rule30Open
