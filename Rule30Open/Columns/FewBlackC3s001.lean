module

public import Rule30Open.Columns.FewBlackLeft
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton

/-!
# `C3s001` for every start with at most 16 black cells

The kit's `Rule30EtherThree.C3s001` says that no finitely supported left half keeps column `-1` equal to `(0, *, 1)` at the phases `(0, 1, 2)` beside the zero driver for all large
steps. This module proves the statement for the starts black at no more than `M = 16` depths, at any depths:

* `from_phase`: from each start phase `φ < 3` such a start breaks the pattern, read from phase `φ` beside the
  kit's driver shifted by `φ`, at some step `< Hph φ`; the horizons `Hph φ` are 78, 92 and 67.
* `sharp`: from each phase some start black at no more than `M` depths keeps the pattern at every step
  `< Hph φ - 1` and breaks it at step `Hph φ - 1`, so no horizon can be lowered.
* `restart`, `many_black`: a start that keeps the pattern from step `K` on has, at every step `K' ≥ K`, a black
  cell at a depth outside any list of `M` depths.
* `kit_form`: the kit's statement for the starts whose rows have at most `M` black cells at arbitrarily late
  steps.

The namespaces `P0`, `P1`, `P2` check the tree of `FewBlackLeft.tree` from each phase, cut into a top part and groups of
subtrees, one `decide +kernel` per group. Written by `python -m computations.few_black_left lean C3s001`.

The natural-language argument is `FewBlackC3s001.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlackC3s001

open Ruliology.CellularAutomata FewBlackLeft Rule30EtherThree

/-! ### From phase 0

The tree of the checker `(ff3 0 0 0 1 2 0 26 0)` with the horizon `78`: 15263 nodes and 623518 simulated steps,
cut into a top part of 10 nodes and 25 subtrees checked in 6 groups. -/

namespace P0

def grp0 : List (Nat × Nat × Nat) := [(15, 1, 1), (12, 30, 5), (12, 46, 6)]

theorem grp0_pass : (grp0.all fun p => tree (ff3 0 0 0 1 2 0 26 0) 78 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp1 : List (Nat × Nat × Nat) := [(12, 78, 7), (13, 28, 5), (13, 44, 6), (13, 76, 7), (12, 396, 9), (12, 652, 10)]

theorem grp1_pass : (grp1.all fun p => tree (ff3 0 0 0 1 2 0 26 0) 78 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp2 : List (Nat × Nat × Nat) := [(12, 1164, 11), (11, 6284, 13)]

theorem grp2_pass : (grp2.all fun p => tree (ff3 0 0 0 1 2 0 26 0) 78 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp3 : List (Nat × Nat × Nat) := [(11, 10380, 14), (11, 18572, 15), (11, 34956, 16)]

theorem grp3_pass : (grp3.all fun p => tree (ff3 0 0 0 1 2 0 26 0) 78 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp4 : List (Nat × Nat × Nat) := [(11, 67724, 17), (11, 133260, 18), (12, 780, 10), (12, 1292, 11), (11, 6412, 13), (11, 10508, 14), (11, 18700, 15), (11, 35084, 16)]

theorem grp4_pass : (grp4.all fun p => tree (ff3 0 0 0 1 2 0 26 0) 78 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp5 : List (Nat × Nat × Nat) := [(11, 67852, 17), (11, 133388, 18), (11, 264460, 19)]

theorem grp5_pass : (grp5.all fun p => tree (ff3 0 0 0 1 2 0 26 0) 78 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0, grp1, grp2, grp3, grp4, grp5]

def cutRoots : List (Nat × Nat × Nat) := [(15, 1, 1), (12, 30, 5), (12, 46, 6), (12, 78, 7), (13, 28, 5), (13, 44, 6), (13, 76, 7), (12, 396, 9), (12, 652, 10), (12, 1164, 11), (11, 6284, 13), (11, 10380, 14), (11, 18572, 15), (11, 34956, 16), (11, 67724, 17), (11, 133260, 18), (12, 780, 10), (12, 1292, 11), (11, 6412, 13), (11, 10508, 14), (11, 18700, 15), (11, 35084, 16), (11, 67852, 17), (11, 133388, 18), (11, 264460, 19)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff3 0 0 0 1 2 0 26 0) 78 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, ⟨grp1_pass, ⟨grp2_pass, ⟨grp3_pass, ⟨grp4_pass, ⟨grp5_pass, trivial⟩⟩⟩⟩⟩⟩

theorem cut_top : treeCut (ff3 0 0 0 1 2 0 26 0) 78 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 78. -/
theorem tree_pass : tree (ff3 0 0 0 1 2 0 26 0) 78 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 78 ≤ 3 * 26 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 77. -/
def sharpStart : Nat := 147648267499659856140

def sharpDepths : List Nat := [3, 4, 9, 12, 19, 21, 25, 26, 29, 31, 35, 41, 43, 52, 57, 68]

theorem sharp_fail : (ff3 0 0 0 1 2 0 26 0) sharpStart = 77 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 68) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P0

/-! ### From phase 1

The tree of the checker `(ff3 0 0 0 2 0 1 31 0)` with the horizon `92`: 32322 nodes and 1370870 simulated steps,
cut into a top part of 11 nodes and 50 subtrees checked in 12 groups. -/

namespace P1

def grp0 : List (Nat × Nat × Nat) := [(14, 3, 2), (14, 5, 3), (14, 9, 4), (14, 17, 5)]

theorem grp0_pass : (grp0.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp1 : List (Nat × Nat × Nat) := [(13, 97, 7), (13, 161, 8), (13, 289, 9)]

theorem grp1_pass : (grp1.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp2 : List (Nat × Nat × Nat) := [(13, 545, 10), (13, 1057, 11), (13, 2081, 12), (13, 4129, 13), (12, 24609, 15), (10, 237601, 18), (10, 368673, 19), (10, 630817, 20), (10, 1155105, 21)]

theorem grp2_pass : (grp2.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp3 : List (Nat × Nat × Nat) := [(10, 2203681, 22), (10, 4300833, 23), (10, 8495137, 24), (10, 16883745, 25), (10, 33660961, 26), (10, 67215393, 27), (10, 134324257, 28), (10, 268541985, 29)]

theorem grp3_pass : (grp3.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp4 : List (Nat × Nat × Nat) := [(12, 73761, 17), (14, 6, 3)]

theorem grp4_pass : (grp4.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp5 : List (Nat × Nat × Nat) := [(14, 10, 4), (14, 18, 5), (14, 34, 6)]

theorem grp5_pass : (grp5.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp6 : List (Nat × Nat × Nat) := [(14, 66, 7), (14, 130, 8), (14, 258, 9), (13, 1538, 11), (13, 2562, 12)]

theorem grp6_pass : (grp6.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp7 : List (Nat × Nat × Nat) := [(13, 4610, 13), (13, 8706, 14)]

theorem grp7_pass : (grp7.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp8 : List (Nat × Nat × Nat) := [(13, 16898, 15), (13, 3074, 12)]

theorem grp8_pass : (grp8.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp9 : List (Nat × Nat × Nat) := [(13, 5122, 13), (13, 9218, 14), (12, 50178, 16), (12, 82946, 17)]

theorem grp9_pass : (grp9.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp10 : List (Nat × Nat × Nat) := [(11, 410626, 19), (11, 672770, 20), (11, 1197058, 21), (11, 2245634, 22), (11, 4342786, 23), (11, 8537090, 24), (11, 16925698, 25)]

theorem grp10_pass : (grp10.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp11 : List (Nat × Nat × Nat) := [(11, 33702914, 26)]

theorem grp11_pass : (grp11.all fun p => tree (ff3 0 0 0 2 0 1 31 0) 92 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0, grp1, grp2, grp3, grp4, grp5, grp6, grp7, grp8, grp9, grp10, grp11]

def cutRoots : List (Nat × Nat × Nat) := [(14, 3, 2), (14, 5, 3), (14, 9, 4), (14, 17, 5), (13, 97, 7), (13, 161, 8), (13, 289, 9), (13, 545, 10), (13, 1057, 11), (13, 2081, 12), (13, 4129, 13), (12, 24609, 15), (10, 237601, 18), (10, 368673, 19), (10, 630817, 20), (10, 1155105, 21), (10, 2203681, 22), (10, 4300833, 23), (10, 8495137, 24), (10, 16883745, 25), (10, 33660961, 26), (10, 67215393, 27), (10, 134324257, 28), (10, 268541985, 29), (12, 73761, 17), (14, 6, 3), (14, 10, 4), (14, 18, 5), (14, 34, 6), (14, 66, 7), (14, 130, 8), (14, 258, 9), (13, 1538, 11), (13, 2562, 12), (13, 4610, 13), (13, 8706, 14), (13, 16898, 15), (13, 3074, 12), (13, 5122, 13), (13, 9218, 14), (12, 50178, 16), (12, 82946, 17), (11, 410626, 19), (11, 672770, 20), (11, 1197058, 21), (11, 2245634, 22), (11, 4342786, 23), (11, 8537090, 24), (11, 16925698, 25), (11, 33702914, 26)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff3 0 0 0 2 0 1 31 0) 92 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, ⟨grp1_pass, ⟨grp2_pass, ⟨grp3_pass, ⟨grp4_pass, ⟨grp5_pass, ⟨grp6_pass, ⟨grp7_pass, ⟨grp8_pass, ⟨grp9_pass, ⟨grp10_pass, ⟨grp11_pass, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem cut_top : treeCut (ff3 0 0 0 2 0 1 31 0) 92 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 92. -/
theorem tree_pass : tree (ff3 0 0 0 2 0 1 31 0) 92 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 92 ≤ 3 * 31 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 91. -/
def sharpStart : Nat := 298611314812258501634

def sharpDepths : List Nat := [2, 11, 15, 18, 25, 29, 34, 35, 37, 38, 40, 48, 53, 61, 62, 69]

theorem sharp_fail : (ff3 0 0 0 2 0 1 31 0) sharpStart = 91 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 69) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P1

/-! ### From phase 2

The tree of the checker `(ff3 0 0 0 0 1 2 23 0)` with the horizon `67`: 10092 nodes and 367339 simulated steps,
cut into a top part of 5 nodes and 13 subtrees checked in 3 groups. -/

namespace P2

def grp0 : List (Nat × Nat × Nat) := [(12, 15, 4), (12, 23, 5), (12, 39, 6), (12, 71, 7), (12, 135, 8), (12, 263, 9)]

theorem grp0_pass : (grp0.all fun p => tree (ff3 0 0 0 0 1 2 23 0) 67 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp1 : List (Nat × Nat × Nat) := [(12, 519, 10), (13, 11, 4), (12, 51, 6), (12, 83, 7), (12, 147, 8)]

theorem grp1_pass : (grp1.all fun p => tree (ff3 0 0 0 0 1 2 23 0) 67 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp2 : List (Nat × Nat × Nat) := [(12, 275, 9), (12, 531, 10)]

theorem grp2_pass : (grp2.all fun p => tree (ff3 0 0 0 0 1 2 23 0) 67 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0, grp1, grp2]

def cutRoots : List (Nat × Nat × Nat) := [(12, 15, 4), (12, 23, 5), (12, 39, 6), (12, 71, 7), (12, 135, 8), (12, 263, 9), (12, 519, 10), (13, 11, 4), (12, 51, 6), (12, 83, 7), (12, 147, 8), (12, 275, 9), (12, 531, 10)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff3 0 0 0 0 1 2 23 0) 67 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, ⟨grp1_pass, ⟨grp2_pass, trivial⟩⟩⟩

theorem cut_top : treeCut (ff3 0 0 0 0 1 2 23 0) 67 cutRoots 16 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 16 black cells breaks the pattern before step 67. -/
theorem tree_pass : tree (ff3 0 0 0 0 1 2 23 0) 67 16 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 16 0 0
    cut_top

theorem horizon_le : 67 ≤ 3 * 23 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 66. -/
def sharpStart : Nat := 1153590628300196115

def sharpDepths : List Nat := [1, 2, 5, 9, 12, 16, 17, 19, 20, 32, 37, 40, 46, 47, 50, 61]

theorem sharp_fail : (ff3 0 0 0 0 1 2 23 0) sharpStart = 66 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 61) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 16 := rfl

end P2

/-! ### The kit's statement -/

/-- The number of black cells. -/
abbrev M : Nat := 16

/-- The horizon of each start phase. -/
def Hph (φ : Nat) : Nat := if φ = 0 then 78 else if φ = 1 then 92 else 67

/-- The largest horizon. -/
abbrev H : Nat := 92

theorem Hph_le (φ : Nat) : Hph φ ≤ H := by
  unfold Hph; split <;> (try split) <;> (try split) <;> decide

theorem sched_zero (t : Nat) : sched3 0 0 0 t = 0 := by
  unfold sched3; repeat (first | rfl | split)

/-- The kit's zero driver as a schedule. -/
theorem drv_shift (φ : Nat) : (fun t => decide (sched3 (sched3 0 0 0 φ) (sched3 0 0 0 (φ + 1)) (sched3 0 0 0 (φ + 2)) t = 1)) = fun _ => false := by
  funext t; simp [sched_zero]

/-- The kit's pattern: at the kit phase `ψ` column `-1` breaks it exactly when it has the value
`sched3 1 2 0 ψ` (`2`: never). -/
theorem fits_false (ψ : Nat) (b : Bool) (h : b.toNat = sched3 1 2 0 ψ) :
    fits3 colPattern001s (ψ % 3) b = false := by
  rw [fits3_001s, ← sched3_mod] at *
  rcases (show ψ % 3 = 0 ∨ ψ % 3 = 1 ∨ ψ % 3 = 2 by omega) with hψ | hψ | hψ <;> rw [hψ] at h ⊢ <;> cases b <;>
    simp_all [sched3]

theorem fits_true (ψ : Nat) (b : Bool) (h : b.toNat ≠ sched3 1 2 0 ψ) :
    fits3 colPattern001s (ψ % 3) b = true := by
  rw [fits3_001s, ← sched3_mod] at *
  rcases (show ψ % 3 = 0 ∨ ψ % 3 = 1 ∨ ψ % 3 = 2 by omega) with hψ | hψ | hψ <;> rw [hψ] at h ⊢ <;> cases b <;>
    simp_all [sched3]

/-- **From step `0`, each phase.** Every start black at no more than `M` depths breaks the kit's pattern, read from
phase `φ` beside the kit's driver shifted by `φ`, at some step `< Hph φ`. -/
theorem from_phase (φ : Nat) (hφ : φ < 3) (s : Int → Bool) (l : List Nat) (hl : l.length ≤ M)
    (hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) :
    ∃ t, t < Hph φ ∧
      fits3 colPattern001s ((φ + t) % 3) (Rule30DrivenLeft.L (fun _ => false) s t (-1)) = false := by
  rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨t, ht, h⟩ := few3 0 0 0 1 2 0 _ _ _ (by decide) P0.horizon_le
      P0.tree_pass s l hl hs
    rw [show (fun t => decide (sched3 0 0 0 t = 1)) = (fun _ => false) from
      drv_shift 0] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot3 1 2 0 0 t]; exact h)⟩
  · obtain ⟨t, ht, h⟩ := few3 0 0 0 2 0 1 _ _ _ (by decide) P1.horizon_le
      P1.tree_pass s l hl hs
    rw [show (fun t => decide (sched3 0 0 0 t = 1)) = (fun _ => false) from
      drv_shift 1] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot3 1 2 0 1 t]; exact h)⟩
  · obtain ⟨t, ht, h⟩ := few3 0 0 0 0 1 2 _ _ _ (by decide) P2.horizon_le
      P2.tree_pass s l hl hs
    rw [show (fun t => decide (sched3 0 0 0 t = 1)) = (fun _ => false) from
      drv_shift 2] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot3 1 2 0 2 t]; exact h)⟩

/-- **Sharpness, each phase.** From each start phase `φ` some start black at no more than `M` depths keeps the kit's
pattern at every step `< Hph φ - 1` and breaks it at step `Hph φ - 1`. -/
theorem sharp (φ : Nat) (hφ : φ < 3) : ∃ (y : Nat) (l : List Nat), l.length = M ∧
    (∀ k : Nat, 1 ≤ k → ofNat y (-(k : Int)) = true → k ∈ l) ∧
    (∀ t, t < Hph φ - 1 →
      fits3 colPattern001s ((φ + t) % 3) (Rule30DrivenLeft.L (fun _ => false) (ofNat y) t (-1)) = true) ∧
    fits3 colPattern001s ((φ + (Hph φ - 1)) % 3)
      (Rule30DrivenLeft.L (fun _ => false) (ofNat y) (Hph φ - 1) (-1)) = false := by
  rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨hok, hbad⟩ := keeps3 0 0 0 1 2 0 _ _ _ (by decide) P0.sharp_fail (by decide)
    rw [show (fun t => decide (sched3 0 0 0 t = 1)) = (fun _ => false) from
      drv_shift 0] at hok hbad
    exact ⟨P0.sharpStart, P0.sharpDepths, P0.sharp_length, P0.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot3 1 2 0 0 t]; exact hok t ht),
      fits_false _ _ (by rw [rot3 1 2 0 0 (Hph 0 - 1)]; exact hbad)⟩
  · obtain ⟨hok, hbad⟩ := keeps3 0 0 0 2 0 1 _ _ _ (by decide) P1.sharp_fail (by decide)
    rw [show (fun t => decide (sched3 0 0 0 t = 1)) = (fun _ => false) from
      drv_shift 1] at hok hbad
    exact ⟨P1.sharpStart, P1.sharpDepths, P1.sharp_length, P1.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot3 1 2 0 1 t]; exact hok t ht),
      fits_false _ _ (by rw [rot3 1 2 0 1 (Hph 1 - 1)]; exact hbad)⟩
  · obtain ⟨hok, hbad⟩ := keeps3 0 0 0 0 1 2 _ _ _ (by decide) P2.sharp_fail (by decide)
    rw [show (fun t => decide (sched3 0 0 0 t = 1)) = (fun _ => false) from
      drv_shift 2] at hok hbad
    exact ⟨P2.sharpStart, P2.sharpDepths, P2.sharp_length, P2.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot3 1 2 0 2 t]; exact hok t ht),
      fits_false _ _ (by rw [rot3 1 2 0 2 (Hph 2 - 1)]; exact hbad)⟩

/-- **The restart.** A start that keeps the kit's pattern from step `K` on has, at step `K`, a black cell at a depth
outside any list of `M` depths: its row at step `K` is a start read from phase `K % 3`. -/
theorem restart (s : Int → Bool) (K : Nat)
    (hK : ∀ k, K ≤ k → fits3 colPattern001s (k % 3) (Rule30DrivenLeft.L (fun _ => false) s k (-1)) = true)
    (l : List Nat) (hl : l.length ≤ M) :
    ∃ k : Nat, 1 ≤ k ∧ Rule30DrivenLeft.L (fun _ => false) s K (-(k : Int)) = true ∧ k ∉ l := by
  refine Classical.byContradiction fun hne => ?_
  have hs : ∀ k : Nat, 1 ≤ k →
      Rule30DrivenLeft.L (fun _ => false) s K (-(k : Int)) = true → k ∈ l := by
    intro k hk hb
    exact Classical.byContradiction fun hk' => hne ⟨k, hk, hb, hk'⟩
  obtain ⟨t, -, ht⟩ := from_phase (K % 3) (Nat.mod_lt _ (by decide))
    (fun q => Rule30DrivenLeft.L (fun _ => false) s K q) l hl hs
  have e := L_add (fun _ => false) s K t (-1) (by decide)
  rw [← e, show (K % 3 + t) % 3 = (K + t) % 3 by omega, hK (K + t) (by omega)] at ht
  exact Bool.noConfusion ht

/-- **Every step from the start of the pattern on.** A start that keeps the kit's pattern from step `K` on has more
than `M` black cells at every step `K' ≥ K`. -/
theorem many_black (s : Int → Bool) (K : Nat)
    (hK : ∀ k, K ≤ k → fits3 colPattern001s (k % 3) (Rule30DrivenLeft.L (fun _ => false) s k (-1)) = true)
    (K' : Nat) (hK' : K ≤ K') (l : List Nat) (hl : l.length ≤ M) :
    ∃ k : Nat, 1 ≤ k ∧ Rule30DrivenLeft.L (fun _ => false) s K' (-(k : Int)) = true ∧ k ∉ l :=
  restart s K' (fun k hk => hK k (by omega)) l hl

/-- **The kit's form.** A start whose rows have at most `M` black cells at arbitrarily late steps does not keep the
kit's pattern for all large steps. -/
theorem kit_form (s : Int → Bool)
    (hfew : ∀ K, ∃ K', K ≤ K' ∧ ∃ l : List Nat, l.length ≤ M ∧
      ∀ k : Nat, 1 ≤ k → Rule30DrivenLeft.L (fun _ => false) s K' (-(k : Int)) = true → k ∈ l) :
    ¬ ∃ K, ∀ k, K ≤ k →
      fits3 colPattern001s (k % 3) (Rule30DrivenLeft.L (fun _ => false) s k (-1)) = true := by
  rintro ⟨K, hK⟩
  obtain ⟨K', hKK', l, hl, hs⟩ := hfew K
  obtain ⟨k, hk, hb, hkl⟩ := many_black s K hK K' hKK' l hl
  exact hkl (hs k hk hb)

end FewBlackC3s001
end Rule30Open
