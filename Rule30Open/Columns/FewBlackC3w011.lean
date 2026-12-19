module

public import Rule30Open.Columns.FewBlackLeft
public import Ruliology.CellularAutomata.Rule30EtherThreeLeft

/-!
# `C3w w011` for every start with at most 16 black cells

The kit's `Rule30EtherThree.C3w w011` says that no finitely supported left half keeps column `-1` equal to `(*, 0, 1)` at the phases `(0, 1, 2)` beside the driver `(0, 1, 0)` for all large
steps. This module proves the statement for the starts black at no more than `M = 16` depths, at any depths:

* `from_phase`: from each start phase `φ < 3` such a start breaks the pattern, read from phase `φ` beside the
  kit's driver shifted by `φ`, at some step `< Hph φ`; the horizons `Hph φ` are 72, 82 and 67.
* `sharp`: from each phase some start black at no more than `M` depths keeps the pattern at every step
  `< Hph φ - 1` and breaks it at step `Hph φ - 1`, so no horizon can be lowered.
* `restart`, `many_black`: a start that keeps the pattern from step `K` on has, at every step `K' ≥ K`, a black
  cell at a depth outside any list of `M` depths.
* `kit_form`: the kit's statement for the starts whose rows have at most `M` black cells at arbitrarily late
  steps.

The namespaces `P0`, `P1`, `P2` check the tree of `FewBlackLeft.tree` from each phase, cut into a top part and groups of
subtrees, one `decide +kernel` per group. Written by `python -m computations.few_black_left lean C3w011`.

The natural-language argument is `FewBlackC3w011.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlackC3w011

open Ruliology.CellularAutomata FewBlackLeft Rule30EtherThree

/-! ### From phase 0

The tree of the checker `(ff3 0 1 0 2 1 0 24 0)` with the horizon `72`: 12965 nodes and 473607 simulated steps,
cut into a top part of 2 nodes and 8 subtrees checked in 4 groups. -/

namespace P0

def grp0 : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2), (15, 4, 3)]

theorem grp0_pass : (grp0.all fun p => tree (ff3 0 1 0 2 1 0 24 0) 72 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp1 : List (Nat × Nat × Nat) := [(15, 8, 4), (15, 16, 5)]

theorem grp1_pass : (grp1.all fun p => tree (ff3 0 1 0 2 1 0 24 0) 72 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp2 : List (Nat × Nat × Nat) := [(14, 96, 7), (14, 160, 8)]

theorem grp2_pass : (grp2.all fun p => tree (ff3 0 1 0 2 1 0 24 0) 72 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp3 : List (Nat × Nat × Nat) := [(14, 288, 9)]

theorem grp3_pass : (grp3.all fun p => tree (ff3 0 1 0 2 1 0 24 0) 72 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0, grp1, grp2, grp3]

def cutRoots : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2), (15, 4, 3), (15, 8, 4), (15, 16, 5), (14, 96, 7), (14, 160, 8), (14, 288, 9)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff3 0 1 0 2 1 0 24 0) 72 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, ⟨grp1_pass, ⟨grp2_pass, ⟨grp3_pass, trivial⟩⟩⟩⟩

theorem cut_top : treeCut (ff3 0 1 0 2 1 0 24 0) 72 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 72. -/
theorem tree_pass : tree (ff3 0 1 0 2 1 0 24 0) 72 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 72 ≤ 3 * 24 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 71. -/
def sharpStart : Nat := 295724392398319119648

def sharpDepths : List Nat := [6, 9, 11, 12, 14, 15, 16, 17, 20, 31, 34, 37, 44, 45, 60, 69]

theorem sharp_fail : (ff3 0 1 0 2 1 0 24 0) sharpStart = 71 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 69) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P0

/-! ### From phase 1

The tree of the checker `(ff3 1 0 0 1 0 2 28 0)` with the horizon `82`: 23958 nodes and 1006172 simulated steps,
cut into a top part of 15 nodes and 35 subtrees checked in 9 groups. -/

namespace P1

def grp0 : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2), (14, 12, 4), (14, 20, 5), (13, 100, 7), (12, 420, 9), (12, 676, 10), (12, 1188, 11), (12, 2212, 12), (11, 12452, 14), (11, 20644, 15), (11, 37028, 16), (11, 69796, 17), (11, 135332, 18), (11, 266404, 19)]

theorem grp0_pass : (grp0.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp1 : List (Nat × Nat × Nat) := [(11, 528548, 20), (14, 68, 7)]

theorem grp1_pass : (grp1.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp2 : List (Nat × Nat × Nat) := [(13, 388, 9), (12, 1668, 11), (12, 2692, 12), (12, 4740, 13)]

theorem grp2_pass : (grp2.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp3 : List (Nat × Nat × Nat) := [(12, 8836, 14), (15, 8, 4)]

theorem grp3_pass : (grp3.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp4 : List (Nat × Nat × Nat) := [(11, 496, 9), (11, 752, 10)]

theorem grp4_pass : (grp4.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp5 : List (Nat × Nat × Nat) := [(11, 1264, 11), (11, 976, 10), (11, 1488, 11), (11, 2512, 12), (11, 4560, 13)]

theorem grp5_pass : (grp5.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp6 : List (Nat × Nat × Nat) := [(11, 8656, 14), (11, 1744, 11)]

theorem grp6_pass : (grp6.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp7 : List (Nat × Nat × Nat) := [(11, 2768, 12), (11, 4816, 13)]

theorem grp7_pass : (grp7.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp8 : List (Nat × Nat × Nat) := [(11, 8912, 14)]

theorem grp8_pass : (grp8.all fun p => tree (ff3 1 0 0 1 0 2 28 0) 82 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0, grp1, grp2, grp3, grp4, grp5, grp6, grp7, grp8]

def cutRoots : List (Nat × Nat × Nat) := [(15, 1, 1), (15, 2, 2), (14, 12, 4), (14, 20, 5), (13, 100, 7), (12, 420, 9), (12, 676, 10), (12, 1188, 11), (12, 2212, 12), (11, 12452, 14), (11, 20644, 15), (11, 37028, 16), (11, 69796, 17), (11, 135332, 18), (11, 266404, 19), (11, 528548, 20), (14, 68, 7), (13, 388, 9), (12, 1668, 11), (12, 2692, 12), (12, 4740, 13), (12, 8836, 14), (15, 8, 4), (11, 496, 9), (11, 752, 10), (11, 1264, 11), (11, 976, 10), (11, 1488, 11), (11, 2512, 12), (11, 4560, 13), (11, 8656, 14), (11, 1744, 11), (11, 2768, 12), (11, 4816, 13), (11, 8912, 14)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff3 1 0 0 1 0 2 28 0) 82 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, ⟨grp1_pass, ⟨grp2_pass, ⟨grp3_pass, ⟨grp4_pass, ⟨grp5_pass, ⟨grp6_pass, ⟨grp7_pass, ⟨grp8_pass, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem cut_top : treeCut (ff3 1 0 0 1 0 2 28 0) 82 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 82. -/
theorem tree_pass : tree (ff3 1 0 0 1 0 2 28 0) 82 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 82 ≤ 3 * 28 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 81. -/
def sharpStart : Nat := 18462648578292638416

def sharpDepths : List Nat := [5, 7, 8, 10, 14, 15, 16, 26, 28, 37, 41, 48, 52, 53, 54, 65]

theorem sharp_fail : (ff3 1 0 0 1 0 2 28 0) sharpStart = 81 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 65) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P1

/-! ### From phase 2

The tree of the checker `(ff3 0 0 1 0 2 1 23 0)` with the horizon `67`: 11114 nodes and 409454 simulated steps,
cut into a top part of 3 nodes and 7 subtrees checked in 4 groups. -/

namespace P2

def grp0 : List (Nat × Nat × Nat) := [(14, 3, 2), (14, 5, 3)]

theorem grp0_pass : (grp0.all fun p => tree (ff3 0 0 1 0 2 1 23 0) 67 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp1 : List (Nat × Nat × Nat) := [(13, 25, 5), (13, 41, 6), (13, 73, 7)]

theorem grp1_pass : (grp1.all fun p => tree (ff3 0 0 1 0 2 1 23 0) 67 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp2 : List (Nat × Nat × Nat) := [(13, 137, 8)]

theorem grp2_pass : (grp2.all fun p => tree (ff3 0 0 1 0 2 1 23 0) 67 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp3 : List (Nat × Nat × Nat) := [(13, 265, 9)]

theorem grp3_pass : (grp3.all fun p => tree (ff3 0 0 1 0 2 1 23 0) 67 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0, grp1, grp2, grp3]

def cutRoots : List (Nat × Nat × Nat) := [(14, 3, 2), (14, 5, 3), (13, 25, 5), (13, 41, 6), (13, 73, 7), (13, 137, 8), (13, 265, 9)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff3 0 0 1 0 2 1 23 0) 67 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, ⟨grp1_pass, ⟨grp2_pass, ⟨grp3_pass, trivial⟩⟩⟩⟩

theorem cut_top : treeCut (ff3 0 0 1 0 2 1 23 0) 67 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 67. -/
theorem tree_pass : tree (ff3 0 0 1 0 2 1 23 0) 67 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 67 ≤ 3 * 23 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 66. -/
def sharpStart : Nat := 576470746767889289

def sharpDepths : List Nat := [1, 4, 8, 9, 10, 13, 17, 24, 27, 33, 34, 35, 37, 41, 44, 60]

theorem sharp_fail : (ff3 0 0 1 0 2 1 23 0) sharpStart = 66 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 60) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P2

/-! ### The kit's statement -/

/-- The number of black cells. -/
abbrev M : Nat := 16

/-- The horizon of each start phase. -/
def Hph (φ : Nat) : Nat := if φ = 0 then 72 else if φ = 1 then 82 else 67

/-- The largest horizon. -/
abbrev H : Nat := 82

theorem Hph_le (φ : Nat) : Hph φ ≤ H := by
  unfold Hph; split <;> (try split) <;> (try split) <;> decide

/-- The kit's driver as a schedule. -/
theorem drv (k : Nat) : wordAt3 (effWord3 w011) k = decide (sched3 0 1 0 k = 1) := by
  rw [← sched3_mod]; unfold wordAt3; rw [effWord3_011]
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h <;> rw [h] <;> rfl

/-- The driver of the checker from phase `φ` is the kit's driver shifted by `φ`. -/
theorem drv_shift (φ : Nat) :
    (fun t => decide (sched3 (sched3 0 1 0 φ) (sched3 0 1 0 (φ + 1)) (sched3 0 1 0 (φ + 2)) t = 1)) = fun k => wordAt3 (effWord3 w011) (φ + k) := by
  funext k; rw [drv, rot3 0 1 0 φ k]

/-- The kit's driver depends on the step modulo 3. -/
theorem drv_mod (K k : Nat) : wordAt3 (effWord3 w011) (K % 3 + k) = wordAt3 (effWord3 w011) (K + k) := by
  unfold wordAt3; rw [show (K % 3 + k) % 3 = (K + k) % 3 by omega]

/-- The kit's pattern: at the kit phase `ψ` column `-1` breaks it exactly when it has the value
`sched3 2 1 0 ψ` (`2`: never). -/
theorem fits_false (ψ : Nat) (b : Bool) (h : b.toNat = sched3 2 1 0 ψ) :
    fits3 (colPattern3 w011) (ψ % 3) b = false := by
  rw [fits3_011, ← sched3_mod] at *
  rcases (show ψ % 3 = 0 ∨ ψ % 3 = 1 ∨ ψ % 3 = 2 by omega) with hψ | hψ | hψ <;> rw [hψ] at h ⊢ <;> cases b <;>
    simp_all [sched3]

theorem fits_true (ψ : Nat) (b : Bool) (h : b.toNat ≠ sched3 2 1 0 ψ) :
    fits3 (colPattern3 w011) (ψ % 3) b = true := by
  rw [fits3_011, ← sched3_mod] at *
  rcases (show ψ % 3 = 0 ∨ ψ % 3 = 1 ∨ ψ % 3 = 2 by omega) with hψ | hψ | hψ <;> rw [hψ] at h ⊢ <;> cases b <;>
    simp_all [sched3]

/-- **From step `0`, each phase.** Every start black at no more than `M` depths breaks the kit's pattern, read from
phase `φ` beside the kit's driver shifted by `φ`, at some step `< Hph φ`. -/
theorem from_phase (φ : Nat) (hφ : φ < 3) (s : Int → Bool) (l : List Nat) (hl : l.length ≤ M)
    (hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) :
    ∃ t, t < Hph φ ∧
      fits3 (colPattern3 w011) ((φ + t) % 3) (Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) (φ + k)) s t (-1)) = false := by
  rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨t, ht, h⟩ := few3 0 1 0 2 1 0 _ _ _ (by decide) P0.horizon_le
      P0.tree_pass s l hl hs
    rw [show (fun t => decide (sched3 0 1 0 t = 1)) = (fun k => wordAt3 (effWord3 w011) (0 + k)) from
      drv_shift 0] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot3 2 1 0 0 t]; exact h)⟩
  · obtain ⟨t, ht, h⟩ := few3 1 0 0 1 0 2 _ _ _ (by decide) P1.horizon_le
      P1.tree_pass s l hl hs
    rw [show (fun t => decide (sched3 1 0 0 t = 1)) = (fun k => wordAt3 (effWord3 w011) (1 + k)) from
      drv_shift 1] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot3 2 1 0 1 t]; exact h)⟩
  · obtain ⟨t, ht, h⟩ := few3 0 0 1 0 2 1 _ _ _ (by decide) P2.horizon_le
      P2.tree_pass s l hl hs
    rw [show (fun t => decide (sched3 0 0 1 t = 1)) = (fun k => wordAt3 (effWord3 w011) (2 + k)) from
      drv_shift 2] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot3 2 1 0 2 t]; exact h)⟩

/-- **Sharpness, each phase.** From each start phase `φ` some start black at no more than `M` depths keeps the kit's
pattern at every step `< Hph φ - 1` and breaks it at step `Hph φ - 1`. -/
theorem sharp (φ : Nat) (hφ : φ < 3) : ∃ (y : Nat) (l : List Nat), l.length = M ∧
    (∀ k : Nat, 1 ≤ k → ofNat y (-(k : Int)) = true → k ∈ l) ∧
    (∀ t, t < Hph φ - 1 →
      fits3 (colPattern3 w011) ((φ + t) % 3) (Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) (φ + k)) (ofNat y) t (-1)) = true) ∧
    fits3 (colPattern3 w011) ((φ + (Hph φ - 1)) % 3)
      (Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) (φ + k)) (ofNat y) (Hph φ - 1) (-1)) = false := by
  rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨hok, hbad⟩ := keeps3 0 1 0 2 1 0 _ _ _ (by decide) P0.sharp_fail (by decide)
    rw [show (fun t => decide (sched3 0 1 0 t = 1)) = (fun k => wordAt3 (effWord3 w011) (0 + k)) from
      drv_shift 0] at hok hbad
    exact ⟨P0.sharpStart, P0.sharpDepths, P0.sharp_length, P0.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot3 2 1 0 0 t]; exact hok t ht),
      fits_false _ _ (by rw [rot3 2 1 0 0 (Hph 0 - 1)]; exact hbad)⟩
  · obtain ⟨hok, hbad⟩ := keeps3 1 0 0 1 0 2 _ _ _ (by decide) P1.sharp_fail (by decide)
    rw [show (fun t => decide (sched3 1 0 0 t = 1)) = (fun k => wordAt3 (effWord3 w011) (1 + k)) from
      drv_shift 1] at hok hbad
    exact ⟨P1.sharpStart, P1.sharpDepths, P1.sharp_length, P1.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot3 2 1 0 1 t]; exact hok t ht),
      fits_false _ _ (by rw [rot3 2 1 0 1 (Hph 1 - 1)]; exact hbad)⟩
  · obtain ⟨hok, hbad⟩ := keeps3 0 0 1 0 2 1 _ _ _ (by decide) P2.sharp_fail (by decide)
    rw [show (fun t => decide (sched3 0 0 1 t = 1)) = (fun k => wordAt3 (effWord3 w011) (2 + k)) from
      drv_shift 2] at hok hbad
    exact ⟨P2.sharpStart, P2.sharpDepths, P2.sharp_length, P2.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot3 2 1 0 2 t]; exact hok t ht),
      fits_false _ _ (by rw [rot3 2 1 0 2 (Hph 2 - 1)]; exact hbad)⟩

/-- **The restart.** A start that keeps the kit's pattern from step `K` on has, at step `K`, a black cell at a depth
outside any list of `M` depths: its row at step `K` is a start read from phase `K % 3`. -/
theorem restart (s : Int → Bool) (K : Nat)
    (hK : ∀ k, K ≤ k → fits3 (colPattern3 w011) (k % 3) (Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) k) s k (-1)) = true)
    (l : List Nat) (hl : l.length ≤ M) :
    ∃ k : Nat, 1 ≤ k ∧ Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) k) s K (-(k : Int)) = true ∧ k ∉ l := by
  refine Classical.byContradiction fun hne => ?_
  have hs : ∀ k : Nat, 1 ≤ k →
      Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) k) s K (-(k : Int)) = true → k ∈ l := by
    intro k hk hb
    exact Classical.byContradiction fun hk' => hne ⟨k, hk, hb, hk'⟩
  obtain ⟨t, -, ht⟩ := from_phase (K % 3) (Nat.mod_lt _ (by decide))
    (fun q => Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) k) s K q) l hl hs
  have e := L_add (fun k => wordAt3 (effWord3 w011) k) s K t (-1) (by decide)
  have drv_shift_K : (fun k => wordAt3 (effWord3 w011) ((K % 3) + k)) = fun k => wordAt3 (effWord3 w011) (K + k) := by
    funext k; exact drv_mod K k
  rw [drv_shift_K, ← e, show (K % 3 + t) % 3 = (K + t) % 3 by omega, hK (K + t) (by omega)] at ht
  exact Bool.noConfusion ht

/-- **Every step from the start of the pattern on.** A start that keeps the kit's pattern from step `K` on has more
than `M` black cells at every step `K' ≥ K`. -/
theorem many_black (s : Int → Bool) (K : Nat)
    (hK : ∀ k, K ≤ k → fits3 (colPattern3 w011) (k % 3) (Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) k) s k (-1)) = true)
    (K' : Nat) (hK' : K ≤ K') (l : List Nat) (hl : l.length ≤ M) :
    ∃ k : Nat, 1 ≤ k ∧ Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) k) s K' (-(k : Int)) = true ∧ k ∉ l :=
  restart s K' (fun k hk => hK k (by omega)) l hl

/-- **The kit's form.** A start whose rows have at most `M` black cells at arbitrarily late steps does not keep the
kit's pattern for all large steps. -/
theorem kit_form (s : Int → Bool)
    (hfew : ∀ K, ∃ K', K ≤ K' ∧ ∃ l : List Nat, l.length ≤ M ∧
      ∀ k : Nat, 1 ≤ k → Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) k) s K' (-(k : Int)) = true → k ∈ l) :
    ¬ ∃ K, ∀ k, K ≤ k →
      fits3 (colPattern3 w011) (k % 3) (Rule30DrivenLeft.L (fun k => wordAt3 (effWord3 w011) k) s k (-1)) = true := by
  rintro ⟨K, hK⟩
  obtain ⟨K', hKK', l, hl, hs⟩ := hfew K
  obtain ⟨k, hk, hb, hkl⟩ := many_black s K hK K' hKK' l hl
  exact hkl (hs k hk hb)

end FewBlackC3w011
end Rule30Open
