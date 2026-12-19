module

public import Rule30Open.Columns.FewBlackLeft
public import Ruliology.CellularAutomata.Rule30EtherThreeLeft

/-!
# `Q001` for every start with at most 8 black cells

The kit's `Rule30EtherThree.Q001` says that no start of the zero-driven left half with a leftmost black cell keeps
column `-1` black at every step `3 k`. This module proves it for the starts black at no more than `M = 8` depths,
at any depths:

* `few`: column `-1` is white at some step `3 k < 94`;
* `kit_form`: the kit's statement with the extra hypothesis of at most `M` black cells;
* `sharp`: the start black exactly at the depths 1, 2, 7, 12, 16, 21, 45, 88 keeps column `-1` black at every
  step `3 k < 93` and turns it white at step `93`, so `94` cannot be lowered.

The namespace `P0` checks the tree of `FewBlackLeft.tree`, cut into a top part and groups of subtrees, one
`decide +kernel` per group. Written by `python -m computations.few_black_left lean Q001`.

The natural-language argument is `FewBlackQ001.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlackQ001

open Ruliology.CellularAutomata FewBlackLeft Rule30EtherThree

/-! ### From phase 0

The tree of the checker `(ff3 0 0 0 0 2 2 32 0)` with the horizon `94`: 25080 nodes and 844662 simulated steps,
cut into a top part of 4 nodes and 25 subtrees checked in 8 groups. -/

namespace P0

def grp0 : List (Nat × Nat × Nat) := [(6, 3, 2), (5, 13, 4), (5, 21, 5)]

theorem grp0_pass : (grp0.all fun p => tree (ff3 0 0 0 0 2 2 32 0) 94 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp1 : List (Nat × Nat × Nat) := [(5, 37, 6), (5, 69, 7), (5, 133, 8), (5, 261, 9), (5, 517, 10)]

theorem grp1_pass : (grp1.all fun p => tree (ff3 0 0 0 0 2 2 32 0) 94 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp2 : List (Nat × Nat × Nat) := [(5, 1029, 11)]

theorem grp2_pass : (grp2.all fun p => tree (ff3 0 0 0 0 2 2 32 0) 94 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp3 : List (Nat × Nat × Nat) := [(5, 2053, 12), (5, 4101, 13), (5, 8197, 14)]

theorem grp3_pass : (grp3.all fun p => tree (ff3 0 0 0 0 2 2 32 0) 94 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp4 : List (Nat × Nat × Nat) := [(5, 16389, 15), (5, 32773, 16), (6, 9, 4), (5, 49, 6), (5, 81, 7), (5, 145, 8), (5, 273, 9), (5, 529, 10)]

theorem grp4_pass : (grp4.all fun p => tree (ff3 0 0 0 0 2 2 32 0) 94 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp5 : List (Nat × Nat × Nat) := [(5, 1041, 11), (5, 2065, 12), (5, 4113, 13)]

theorem grp5_pass : (grp5.all fun p => tree (ff3 0 0 0 0 2 2 32 0) 94 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp6 : List (Nat × Nat × Nat) := [(6, 33, 6)]

theorem grp6_pass : (grp6.all fun p => tree (ff3 0 0 0 0 2 2 32 0) 94 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def grp7 : List (Nat × Nat × Nat) := [(6, 65, 7)]

theorem grp7_pass : (grp7.all fun p => tree (ff3 0 0 0 0 2 2 32 0) 94 p.1 p.2.1 p.2.2) = true := by
  decide +kernel

def groups : List (List (Nat × Nat × Nat)) := [grp0, grp1, grp2, grp3, grp4, grp5, grp6, grp7]

def cutRoots : List (Nat × Nat × Nat) := [(6, 3, 2), (5, 13, 4), (5, 21, 5), (5, 37, 6), (5, 69, 7), (5, 133, 8), (5, 261, 9), (5, 517, 10), (5, 1029, 11), (5, 2053, 12), (5, 4101, 13), (5, 8197, 14), (5, 16389, 15), (5, 32773, 16), (6, 9, 4), (5, 49, 6), (5, 81, 7), (5, 145, 8), (5, 273, 9), (5, 529, 10), (5, 1041, 11), (5, 2065, 12), (5, 4113, 13), (6, 33, 6), (6, 65, 7)]

theorem cutRoots_eq : cutRoots = groups.flatten := by decide

theorem groups_pass : groupsPass (ff3 0 0 0 0 2 2 32 0) 94 groups := by
  unfold groups; simp only [groupsPass]
  exact ⟨grp0_pass, ⟨grp1_pass, ⟨grp2_pass, ⟨grp3_pass, ⟨grp4_pass, ⟨grp5_pass, ⟨grp6_pass, ⟨grp7_pass, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem cut_top : treeCut (ff3 0 0 0 0 2 2 32 0) 94 cutRoots 8 0 0 = true := by
  decide +kernel

/-- The whole tree passes: every start with at most 8 black cells breaks the pattern before step 94. -/
theorem tree_pass : tree (ff3 0 0 0 0 2 2 32 0) 94 8 0 0 = true :=
  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp)) 8 0 0
    cut_top

theorem horizon_le : 94 ≤ 3 * 32 := by decide

/-- A start black at the depths `sharpDepths` breaks the pattern first at step 93. -/
def sharpStart : Nat := 154742504910690126549518403

def sharpDepths : List Nat := [1, 2, 7, 12, 16, 21, 45, 88]

theorem sharp_fail : (ff3 0 0 0 0 2 2 32 0) sharpStart = 93 := by decide +kernel

theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=
  depths_of_ok (W := 88) (by decide) (by decide +kernel)

theorem sharp_length : sharpDepths.length = 8 := rfl

end P0

/-! ### The kit's statement -/

/-- The number of black cells. -/
abbrev M : Nat := 8

/-- The horizon. -/
abbrev H : Nat := 94

theorem sched_zero (t : Nat) : sched3 0 0 0 t = 0 := by
  unfold sched3; repeat (first | rfl | split)

theorem drv_zero : (fun t => decide (sched3 0 0 0 t = 1)) = fun _ => false := by
  funext t; simp [sched_zero]

/-- **Few black cells.** Every start black at no more than `M` depths has column `-1` white at some step `3 k < H`. -/
theorem few (s : Int → Bool) (l : List Nat) (hl : l.length ≤ M)
    (hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) :
    ∃ k, 3 * k < H ∧ Rule30DrivenLeft.L (fun _ => false) s (3 * k) (-1) = false := by
  obtain ⟨t, ht, h⟩ := few3 0 0 0 0 2 2 _ _ _ (by decide) P0.horizon_le P0.tree_pass s l hl hs
  rw [drv_zero] at h
  have key : t % 3 = 0 ∧ Rule30DrivenLeft.L (fun _ => false) s t (-1) = false := by
    unfold sched3 at h
    split at h
    · refine ⟨by assumption, ?_⟩
      cases hb : Rule30DrivenLeft.L (fun _ => false) s t (-1) <;> simp_all
    · split at h <;> (cases hb : Rule30DrivenLeft.L (fun _ => false) s t (-1) <;> simp_all)
  refine ⟨t / 3, by show 3 * (t / 3) < 94; omega, ?_⟩
  rw [show 3 * (t / 3) = t by omega]
  exact key.2

/-- **The kit's `Q001` for few black cells**: the kit's statement with the extra hypothesis that the start is black at
no more than `M` depths. -/
theorem kit_form : ∀ (m : Nat) (s : Int → Bool), 0 < m → (∀ p : Int, p < -(m : Int) → s p = false) →
    s (-(m : Int)) = true →
    (∃ l : List Nat, l.length ≤ M ∧ ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) →
    ¬ ∀ k, Rule30DrivenLeft.L (fun _ => false) s (3 * k) (-1) = true := by
  intro m s _ _ _ ⟨l, hl, hs⟩ hall
  obtain ⟨k, -, hk⟩ := few s l hl hs
  rw [hall k] at hk
  exact Bool.noConfusion hk

/-- **Sharpness.** The start `P0.sharpStart`, black exactly at the `M` depths of `P0.sharpDepths`, keeps column `-1`
black at every step `3 k < H - 1` and turns it white at step `H - 1 = 93`. -/
theorem sharp : P0.sharpDepths.length = M ∧
    (∀ k : Nat, 1 ≤ k → ofNat P0.sharpStart (-(k : Int)) = true → k ∈ P0.sharpDepths) ∧
    (∀ k, 3 * k < H - 1 →
      Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) (3 * k) (-1) = true) ∧
    Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) (3 * 31) (-1) = false ∧
      3 * 31 = H - 1 := by
  obtain ⟨hok, hbad⟩ := keeps3 0 0 0 0 2 2 _ _ _ (by decide) P0.sharp_fail (by decide)
  rw [drv_zero] at hok hbad
  refine ⟨P0.sharp_length, P0.sharp_depths, fun k hk => ?_, ?_, rfl⟩
  · have h := hok (3 * k) hk
    have e : sched3 0 2 2 (3 * k) = 0 := by unfold sched3; simp
    rw [e] at h
    cases hb : Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) (3 * k) (-1) <;> simp_all
  · have e : sched3 0 2 2 93 = 0 := by decide
    rw [e] at hbad
    show Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) 93 (-1) = false
    cases hb : Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) 93 (-1) <;> simp_all

end FewBlackQ001
end Rule30Open
