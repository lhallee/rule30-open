module

public import Ruliology.CellularAutomata.Rule30DrivenLeft

/-!
# Few black cells: the light-cone tree for the driven left half

The kit's left-half statements for the periods three and four (`Rule30EtherThree.C3s001`, `Rule30EtherThree.Q001`,
`Rule30EtherThree.C3w`, `Rule30PeriodFourSkeleton.C3`) ask about column `-1` of the left half run beside a periodic
driver column (`Rule30DrivenLeft.L`). This module holds what their few-black forms share.

* **The packed half** (`dstep`, `prunN`, `L_ofNat`): a start packed into a natural number, bit `j` the cell at depth
  `j + 1`, and the bridge to the kit's `Rule30DrivenLeft.L`.
* **The checkers** (`ff3`, `ff4`, `ff3_spec`, `ff4_spec`): the first step at which column `-1` has a forbidden value of
  a pattern of period three or four, beside a driver of the same period, by rounds of three or four steps.
* **The tree** (`tree`, `tree_sound`): column `-1` at step `t` reads the start only at the depths `1, …, t + 1` (the
  kit's `Rule30DrivenLeft.light_cone`), so the starts with at most `M` black cells that matter form a finite tree.
  `tree_sound` proves that a passing tree covers every start with at most `M` black cells, for any checker `F` that
  reports a step at which its start breaks the pattern and any failure predicate that respects the light cone.
* **The cut** (`treeCut`, `tree_of_treeCut`, `groupsPass`): a tree too large for one kernel check is checked as a top
  part and groups of subtrees.
* **The restart** (`L_add`): the driven half from time `K + t` is the half started from its row at time `K`, beside the
  shifted driver, so an eventual statement comes down to statements from step `0` at every phase.
* **Few black cells** (`few3`, `few4`): a passing tree for the checker of a schedule gives the few-black statement for
  every start black at no more than `M` depths; `keeps3`, `keeps4` and `depths_of_ok` serve the sharpness witnesses.

The natural-language argument is `FewBlackLeft.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open
namespace FewBlackLeft

open Ruliology.CellularAutomata Rule30Jen

/-! ### The packed half -/

/-- One step of the left half packed into `x` (bit `j` is the cell at depth `j + 1`, at position `-(j + 1)`), beside a
driver cell `c` (`0` or `1`) at position `0`. -/
def dstep (c x : Nat) : Nat := Nat.xor (Nat.shiftRight x 1) (Nat.lor (Nat.lor x (Nat.shiftLeft x 1)) c)

/-- The packed run beside the driver `d` (values `0` or `1`). -/
def prunN (d : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | t + 1 => dstep (d t) (prunN d x t)

/-- The start packed in `y`, as a function of positions: position `-(j + 1)` is bit `j`. -/
def ofNat (y : Nat) (p : Int) : Bool := if p < 0 then y.testBit ((-p).toNat - 1) else false

theorem ofNat_neg (y k : Nat) (hk : 1 ≤ k) : ofNat y (-(k : Int)) = y.testBit (k - 1) := by
  unfold ofNat
  rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem testBit_dstep (c x j : Nat) (hc : c ≤ 1) :
    (dstep c x).testBit j =
      rule (x.testBit (j + 1)) (x.testBit j) (if j = 0 then decide (c = 1) else x.testBit (j - 1)) := by
  have hd : dstep c x = (x >>> 1) ^^^ ((x ||| (x <<< 1)) ||| c) := rfl
  rw [hd]
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, rule]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · cases j with
    | zero => simp [Nat.add_comm]
    | succ j => simp [Nat.add_comm]
  · cases j with
    | zero => simp [Nat.add_comm]
    | succ j => simp [Nat.add_comm, Nat.testBit_succ]

/-- **The bridge.** The kit's driven left half from the start packed in `y`, beside the driver `d`, is the packed run. -/
theorem L_ofNat (d : Nat → Nat) (hd : ∀ t, d t ≤ 1) (y : Nat) : ∀ t j : Nat,
    Rule30DrivenLeft.L (fun t => decide (d t = 1)) (ofNat y) t (-((j + 1 : Nat) : Int)) = (prunN d y t).testBit j := by
  intro t
  induction t with
  | zero =>
    intro j
    rw [Rule30DrivenLeft.L_zero (by omega), ofNat_neg y (j + 1) (by omega)]
    rfl
  | succ t ih =>
    intro j
    rw [Rule30DrivenLeft.L_succ (by omega), prunN, testBit_dstep _ _ _ (hd t),
      show -((j + 1 : Nat) : Int) - 1 = -((j + 1 + 1 : Nat) : Int) by omega, ih (j + 1), ih j]
    congr 1
    cases j with
    | zero =>
      rw [show -((0 + 1 : Nat) : Int) + 1 = 0 by omega, Rule30DrivenLeft.L_col0]
      simp
    | succ i =>
      rw [show -((i + 1 + 1 : Nat) : Int) + 1 = -((i + 1 : Nat) : Int) by omega, ih i]
      simp

theorem prunN_add (d : Nat → Nat) (a : Nat) (hper : ∀ t, d (a + t) = d t) (x : Nat) :
    ∀ j, prunN d x (a + j) = prunN d (prunN d x a) j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    show dstep (d (a + j)) (prunN d x (a + j)) = dstep (d j) (prunN d (prunN d x a) j)
    rw [ih, hper]

theorem beq_land (x v : Nat) : Nat.beq (Nat.land x 1) v = decide (x % 2 = v) := by
  have h : Nat.land x 1 = x % 2 := Nat.and_one_is_mod x
  rw [h]
  cases h' : Nat.beq (x % 2) v
  · have := Nat.ne_of_beq_eq_false h'; simp [this]
  · have := Nat.eq_of_beq_eq_true h'; simp [this]

/-! ### The checker of period three -/

/-- A schedule of period three: `a0`, `a1`, `a2` at the steps `≡ 0, 1, 2 (mod 3)`. -/
def sched3 (a0 a1 a2 t : Nat) : Nat := if t % 3 = 0 then a0 else if t % 3 = 1 then a1 else a2

theorem sched3_add3 (a0 a1 a2 t : Nat) : sched3 a0 a1 a2 (3 + t) = sched3 a0 a1 a2 t := by
  unfold sched3; rw [show (3 + t) % 3 = t % 3 by omega]

/-- **The checker of period three.** From step `t`, in rounds of three steps with drivers `d0 d1 d2`, the first step at
which column `-1` (bit `0`) has the forbidden value `v0`, `v1` or `v2` of its step in the round (`2` for a free
reading), within `n` rounds; `t + 3 n` if there is none. Raw `Nat` operations and `Nat.rec` keep the kernel's
evaluation short. -/
noncomputable def ff3 (d0 d1 d2 v0 v1 v2 : Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun t _ => t)
    (fun _ rec t x =>
      cond (Nat.beq (Nat.land x 1) v0) t
        (cond (Nat.beq (Nat.land (dstep d0 x) 1) v1) (Nat.add t 1)
          (cond (Nat.beq (Nat.land (dstep d1 (dstep d0 x)) 1) v2) (Nat.add t 2)
            (rec (Nat.add t 3) (dstep d2 (dstep d1 (dstep d0 x))))))) n

theorem ff3_succ (d0 d1 d2 v0 v1 v2 n t x : Nat) : ff3 d0 d1 d2 v0 v1 v2 (n + 1) t x =
    cond (Nat.beq (Nat.land x 1) v0) t
        (cond (Nat.beq (Nat.land (dstep d0 x) 1) v1) (t + 1)
          (cond (Nat.beq (Nat.land (dstep d1 (dstep d0 x)) 1) v2) (t + 2)
            (ff3 d0 d1 d2 v0 v1 v2 n (t + 3) (dstep d2 (dstep d1 (dstep d0 x)))))) := rfl

/-- **The checker's meaning.** `ff3 … n t0 x = t0 + r`, where `r ≤ 3 n`, column `-1` of the run from `x` keeps its
allowed values at the steps before `r`, and has the forbidden value at step `r` when `r < 3 n`. -/
theorem ff3_spec (d0 d1 d2 v0 v1 v2 : Nat) : ∀ n t0 x, ∃ r, ff3 d0 d1 d2 v0 v1 v2 n t0 x = t0 + r ∧ r ≤ 3 * n ∧
    (∀ j, j < r → (prunN (sched3 d0 d1 d2) x j) % 2 ≠ sched3 v0 v1 v2 j) ∧
    (r < 3 * n → (prunN (sched3 d0 d1 d2) x r) % 2 = sched3 v0 v1 v2 r) := by
  intro n
  induction n with
  | zero => intro t0 x; exact ⟨0, rfl, by omega, fun j hj => by omega, fun h => by omega⟩
  | succ n ih =>
    intro t0 x
    have p1 : prunN (sched3 d0 d1 d2) x 1 = dstep d0 x := rfl
    have p2 : prunN (sched3 d0 d1 d2) x 2 = dstep d1 (dstep d0 x) := rfl
    have p3 : prunN (sched3 d0 d1 d2) x 3 = dstep d2 (dstep d1 (dstep d0 x)) := rfl
    have s0 : ∀ a0 a1 a2, sched3 a0 a1 a2 0 = a0 := fun _ _ _ => rfl
    have s1 : ∀ a0 a1 a2, sched3 a0 a1 a2 1 = a1 := fun _ _ _ => rfl
    have s2 : ∀ a0 a1 a2, sched3 a0 a1 a2 2 = a2 := fun _ _ _ => rfl
    rw [ff3_succ, beq_land, beq_land, beq_land]
    by_cases h0 : x % 2 = v0
    · simp only [h0, decide_true, Bool.cond_true]
      exact ⟨0, rfl, by omega, fun j hj => by omega, fun _ => by rw [s0]; exact h0⟩
    simp only [h0, decide_false, Bool.cond_false]
    by_cases h1 : dstep d0 x % 2 = v1
    · simp only [h1, decide_true, Bool.cond_true]
      refine ⟨1, rfl, by omega, fun j hj => ?_, fun _ => by rw [p1, s1]; exact h1⟩
      rw [show j = 0 by omega]; exact h0
    simp only [h1, decide_false, Bool.cond_false]
    by_cases h2 : dstep d1 (dstep d0 x) % 2 = v2
    · simp only [h2, decide_true, Bool.cond_true]
      refine ⟨2, rfl, by omega, fun j hj => ?_, fun _ => by rw [p2, s2]; exact h2⟩
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact h0
      · rw [p1, s1]; exact h1
    simp only [h2, decide_false, Bool.cond_false]
    obtain ⟨r, hr, hrn, hok, hbad⟩ := ih (t0 + 3) (dstep d2 (dstep d1 (dstep d0 x)))
    have hshift : ∀ j, prunN (sched3 d0 d1 d2) x (3 + j) =
        prunN (sched3 d0 d1 d2) (dstep d2 (dstep d1 (dstep d0 x))) j := by
      intro j; rw [prunN_add _ 3 (sched3_add3 d0 d1 d2), p3]
    refine ⟨3 + r, by rw [hr]; omega, by omega, fun j hj => ?_, fun hlt => ?_⟩
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | h3
      · exact h0
      · rw [p1, s1]; exact h1
      · rw [p2, s2]; exact h2
      · obtain ⟨i, rfl⟩ : ∃ i, j = 3 + i := ⟨j - 3, by omega⟩
        rw [hshift, sched3_add3]; exact hok i (by omega)
    · rw [hshift, sched3_add3]; exact hbad (by omega)

theorem sched3_mod (a0 a1 a2 t : Nat) : sched3 a0 a1 a2 (t % 3) = sched3 a0 a1 a2 t := by
  unfold sched3; rw [Nat.mod_mod]

/-- **Rotation.** The schedule read from phase `φ` is the schedule rotated by `φ`. -/
theorem rot3 (a0 a1 a2 φ t : Nat) : sched3 a0 a1 a2 (φ + t) =
    sched3 (sched3 a0 a1 a2 φ) (sched3 a0 a1 a2 (φ + 1)) (sched3 a0 a1 a2 (φ + 2)) t := by
  unfold sched3
  rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with ht | ht | ht <;>
  rcases (show φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2 by omega) with hφ | hφ | hφ <;>
  simp [ht, hφ, show (φ + 1) % 3 = (φ % 3 + 1) % 3 by omega, show (φ + 2) % 3 = (φ % 3 + 2) % 3 by omega,
    show (φ + t) % 3 = (φ % 3 + t % 3) % 3 by omega]

/-! ### The checker of period four -/

/-- A schedule of period four. -/
def sched4 (a0 a1 a2 a3 t : Nat) : Nat :=
  if t % 4 = 0 then a0 else if t % 4 = 1 then a1 else if t % 4 = 2 then a2 else a3

theorem sched4_add4 (a0 a1 a2 a3 t : Nat) : sched4 a0 a1 a2 a3 (4 + t) = sched4 a0 a1 a2 a3 t := by
  unfold sched4; rw [show (4 + t) % 4 = t % 4 by omega]

theorem sched4_mod (a0 a1 a2 a3 t : Nat) : sched4 a0 a1 a2 a3 (t % 4) = sched4 a0 a1 a2 a3 t := by
  unfold sched4; rw [Nat.mod_mod]

/-- **Rotation**, period four. -/
theorem rot4 (a0 a1 a2 a3 φ t : Nat) : sched4 a0 a1 a2 a3 (φ + t) =
    sched4 (sched4 a0 a1 a2 a3 φ) (sched4 a0 a1 a2 a3 (φ + 1)) (sched4 a0 a1 a2 a3 (φ + 2))
      (sched4 a0 a1 a2 a3 (φ + 3)) t := by
  unfold sched4
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with ht | ht | ht | ht <;>
  rcases (show φ % 4 = 0 ∨ φ % 4 = 1 ∨ φ % 4 = 2 ∨ φ % 4 = 3 by omega) with hφ | hφ | hφ | hφ <;>
  simp [ht, hφ, show (φ + 1) % 4 = (φ % 4 + 1) % 4 by omega, show (φ + 2) % 4 = (φ % 4 + 2) % 4 by omega,
    show (φ + 3) % 4 = (φ % 4 + 3) % 4 by omega, show (φ + t) % 4 = (φ % 4 + t % 4) % 4 by omega]

/-- **The checker of period four**, as `ff3` with rounds of four steps. -/
noncomputable def ff4 (d0 d1 d2 d3 v0 v1 v2 v3 : Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun t _ => t)
    (fun _ rec t x =>
      cond (Nat.beq (Nat.land x 1) v0) t
        (cond (Nat.beq (Nat.land (dstep d0 x) 1) v1) (Nat.add t 1)
          (cond (Nat.beq (Nat.land (dstep d1 (dstep d0 x)) 1) v2) (Nat.add t 2)
            (cond (Nat.beq (Nat.land (dstep d2 (dstep d1 (dstep d0 x))) 1) v3) (Nat.add t 3)
              (rec (Nat.add t 4) (dstep d3 (dstep d2 (dstep d1 (dstep d0 x))))))))) n

theorem ff4_succ (d0 d1 d2 d3 v0 v1 v2 v3 n t x : Nat) : ff4 d0 d1 d2 d3 v0 v1 v2 v3 (n + 1) t x =
    cond (Nat.beq (Nat.land x 1) v0) t
        (cond (Nat.beq (Nat.land (dstep d0 x) 1) v1) (t + 1)
          (cond (Nat.beq (Nat.land (dstep d1 (dstep d0 x)) 1) v2) (t + 2)
            (cond (Nat.beq (Nat.land (dstep d2 (dstep d1 (dstep d0 x))) 1) v3) (t + 3)
              (ff4 d0 d1 d2 d3 v0 v1 v2 v3 n (t + 4) (dstep d3 (dstep d2 (dstep d1 (dstep d0 x)))))))) := rfl

theorem ff4_spec (d0 d1 d2 d3 v0 v1 v2 v3 : Nat) : ∀ n t0 x, ∃ r,
    ff4 d0 d1 d2 d3 v0 v1 v2 v3 n t0 x = t0 + r ∧ r ≤ 4 * n ∧
    (∀ j, j < r → (prunN (sched4 d0 d1 d2 d3) x j) % 2 ≠ sched4 v0 v1 v2 v3 j) ∧
    (r < 4 * n → (prunN (sched4 d0 d1 d2 d3) x r) % 2 = sched4 v0 v1 v2 v3 r) := by
  intro n
  induction n with
  | zero => intro t0 x; exact ⟨0, rfl, by omega, fun j hj => by omega, fun h => by omega⟩
  | succ n ih =>
    intro t0 x
    have p1 : prunN (sched4 d0 d1 d2 d3) x 1 = dstep d0 x := rfl
    have p2 : prunN (sched4 d0 d1 d2 d3) x 2 = dstep d1 (dstep d0 x) := rfl
    have p3 : prunN (sched4 d0 d1 d2 d3) x 3 = dstep d2 (dstep d1 (dstep d0 x)) := rfl
    have p4 : prunN (sched4 d0 d1 d2 d3) x 4 = dstep d3 (dstep d2 (dstep d1 (dstep d0 x))) := rfl
    have s0 : ∀ a0 a1 a2 a3, sched4 a0 a1 a2 a3 0 = a0 := fun _ _ _ _ => rfl
    have s1 : ∀ a0 a1 a2 a3, sched4 a0 a1 a2 a3 1 = a1 := fun _ _ _ _ => rfl
    have s2 : ∀ a0 a1 a2 a3, sched4 a0 a1 a2 a3 2 = a2 := fun _ _ _ _ => rfl
    have s3 : ∀ a0 a1 a2 a3, sched4 a0 a1 a2 a3 3 = a3 := fun _ _ _ _ => rfl
    rw [ff4_succ, beq_land, beq_land, beq_land, beq_land]
    by_cases h0 : x % 2 = v0
    · simp only [h0, decide_true, Bool.cond_true]
      exact ⟨0, rfl, by omega, fun j hj => by omega, fun _ => by rw [s0]; exact h0⟩
    simp only [h0, decide_false, Bool.cond_false]
    by_cases h1 : dstep d0 x % 2 = v1
    · simp only [h1, decide_true, Bool.cond_true]
      refine ⟨1, rfl, by omega, fun j hj => ?_, fun _ => by rw [p1, s1]; exact h1⟩
      rw [show j = 0 by omega]; exact h0
    simp only [h1, decide_false, Bool.cond_false]
    by_cases h2 : dstep d1 (dstep d0 x) % 2 = v2
    · simp only [h2, decide_true, Bool.cond_true]
      refine ⟨2, rfl, by omega, fun j hj => ?_, fun _ => by rw [p2, s2]; exact h2⟩
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact h0
      · rw [p1, s1]; exact h1
    simp only [h2, decide_false, Bool.cond_false]
    by_cases h3 : dstep d2 (dstep d1 (dstep d0 x)) % 2 = v3
    · simp only [h3, decide_true, Bool.cond_true]
      refine ⟨3, rfl, by omega, fun j hj => ?_, fun _ => by rw [p3, s3]; exact h3⟩
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exact h0
      · rw [p1, s1]; exact h1
      · rw [p2, s2]; exact h2
    simp only [h3, decide_false, Bool.cond_false]
    obtain ⟨r, hr, hrn, hok, hbad⟩ := ih (t0 + 4) (dstep d3 (dstep d2 (dstep d1 (dstep d0 x))))
    have hshift : ∀ j, prunN (sched4 d0 d1 d2 d3) x (4 + j) =
        prunN (sched4 d0 d1 d2 d3) (dstep d3 (dstep d2 (dstep d1 (dstep d0 x)))) j := by
      intro j; rw [prunN_add _ 4 (sched4_add4 d0 d1 d2 d3), p4]
    refine ⟨4 + r, by rw [hr]; omega, by omega, fun j hj => ?_, fun hlt => ?_⟩
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | rfl | rfl | h4
      · exact h0
      · rw [p1, s1]; exact h1
      · rw [p2, s2]; exact h2
      · rw [p3, s3]; exact h3
      · obtain ⟨i, rfl⟩ : ∃ i, j = 4 + i := ⟨j - 4, by omega⟩
        rw [hshift, sched4_add4]; exact hok i (by omega)
    · rw [hshift, sched4_add4]; exact hbad (by omega)

/-! ### The tree -/

/-- `checkRange f start len`: `f b` for every `b` with `start ≤ b < start + len`. -/
noncomputable def checkRange (f : Nat → Bool) (start len : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ rec s => f s && rec (Nat.add s 1)) len start

theorem checkRange_succ (f : Nat → Bool) (start len : Nat) :
    checkRange f start (len + 1) = (f start && checkRange f (start + 1) len) := rfl

theorem checkRange_mem {f : Nat → Bool} : ∀ {len start b : Nat}, checkRange f start len = true →
    start ≤ b → b < start + len → f b = true
  | 0, _, _, _, h1, h2 => by omega
  | len + 1, start, b, h, h1, h2 => by
    rw [checkRange_succ, Bool.and_eq_true] at h
    by_cases hb : b = start
    · subst hb; exact h.1
    · exact checkRange_mem h.2 (by omega) (by omega)

theorem checkRange_imp {f g : Nat → Bool} (hfg : ∀ b, f b = true → g b = true) :
    ∀ {len start : Nat}, checkRange f start len = true → checkRange g start len = true
  | 0, _, _ => rfl
  | len + 1, start, h => by
    rw [checkRange_succ, Bool.and_eq_true] at h ⊢
    exact ⟨hfg _ h.1, checkRange_imp hfg h.2⟩

/-- **The tree.** A node is a start `y` with its black cells below bit `nextB` and room for `rem` more. It passes when
`F y < H` and, if `rem > 0`, every child `y + 2 ^ b` with `nextB ≤ b ≤ F y` passes. -/
noncomputable def tree (F : Nat → Nat) (H : Nat) (rem : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun y _ => Nat.blt (F y) H)
    (fun _ rec y nextB => Nat.blt (F y) H &&
      checkRange (fun b => rec (Nat.add y (Nat.pow 2 b)) (Nat.add b 1)) nextB
        (Nat.sub (Nat.add (F y) 1) nextB)) rem

theorem tree_zero (F : Nat → Nat) (H y nextB : Nat) : tree F H 0 y nextB = Nat.blt (F y) H := rfl

theorem tree_succ (F : Nat → Nat) (H rem y nextB : Nat) : tree F H (rem + 1) y nextB =
    (Nat.blt (F y) H && checkRange (fun b => tree F H rem (y + 2 ^ b) (b + 1)) nextB (F y + 1 - nextB)) := rfl

theorem ofNat_high {y nextB k : Nat} (hy : y < 2 ^ nextB) (hk : nextB < k) : ofNat y (-(k : Int)) = false := by
  rw [ofNat_neg y k (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))

theorem ofNat_add_low {y b k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ b) :
    ofNat (y + 2 ^ b) (-(k : Int)) = ofNat y (-(k : Int)) := by
  rw [ofNat_neg _ k hk1, ofNat_neg _ k hk1, Nat.add_comm]
  exact Nat.testBit_two_pow_add_gt (by omega) y

theorem ofNat_add_top {y b : Nat} (hy : y < 2 ^ b) : ofNat (y + 2 ^ b) (-((b + 1 : Nat) : Int)) = true := by
  rw [ofNat_neg _ (b + 1) (by omega), Nat.add_sub_cancel, Nat.add_comm, Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow hy]
  rfl

/-- The largest entry of a list of depths, `0` for the empty list. -/
def listMax (l : List Nat) : Nat := l.foldr max 0

theorem le_listMax : ∀ {l : List Nat} {k : Nat}, k ∈ l → k ≤ listMax l
  | a :: l, k, h => by
    simp only [listMax, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax h) (Nat.le_max_right _ _)

/-- The least depth above `a` at which a start is black, once some depth in `(a, a + n]` is black. -/
theorem exists_least (s : Int → Bool) (a : Nat) : ∀ n, (∃ k : Nat, a < k ∧ k ≤ a + n ∧ s (-(k : Int)) = true) →
    ∃ k : Nat, a < k ∧ s (-(k : Int)) = true ∧ ∀ i : Nat, a < i → i < k → s (-(i : Int)) = false := by
  intro n
  induction n with
  | zero => rintro ⟨k, h1, h2, _⟩; omega
  | succ n ih =>
    rintro ⟨k, h1, h2, h3⟩
    by_cases hlow : ∃ k : Nat, a < k ∧ k ≤ a + n ∧ s (-(k : Int)) = true
    · exact ih hlow
    · refine ⟨k, h1, h3, fun i hi1 hi2 => ?_⟩
      cases hsi : s (-(i : Int)) with
      | false => rfl
      | true => exact absurd ⟨i, hi1, by omega, hsi⟩ hlow

/-- **Soundness of the tree.** Let `Breaks s t` say that the start `s` breaks the pattern at step `t`, let it depend
only on the depths `1, …, t + 1` of the start (the light cone), and let `F y < H` mean that the start packed in `y`
breaks the pattern at step `F y`. If the node `(rem, y, nextB)` passes, every start that agrees with `y` at the depths
`1, …, nextB` and is black at no more than `rem` depths beyond them breaks the pattern at some step `< H`. -/
theorem tree_sound (F : Nat → Nat) (H : Nat) (Breaks : (Int → Bool) → Nat → Prop)
    (hF : ∀ y, F y < H → Breaks (ofNat y) (F y))
    (hcone : ∀ s s' t, (∀ k : Nat, 1 ≤ k → k ≤ t + 1 → s (-(k : Int)) = s' (-(k : Int))) →
      Breaks s t → Breaks s' t) :
    ∀ rem y nextB, tree F H rem y nextB = true → y < 2 ^ nextB →
    ∀ (s : Int → Bool) (l : List Nat), l.length ≤ rem →
    (∀ k : Nat, 1 ≤ k → k ≤ nextB → s (-(k : Int)) = ofNat y (-(k : Int))) →
    (∀ k : Nat, nextB < k → s (-(k : Int)) = true → k ∈ l) →
    ∃ t, t < H ∧ Breaks s t := by
  -- a start that agrees with `y` up to depth `F y + 1` breaks the pattern at `F y`
  have dies : ∀ y, F y < H → ∀ s : Int → Bool,
      (∀ k : Nat, 1 ≤ k → k ≤ F y + 1 → s (-(k : Int)) = ofNat y (-(k : Int))) → ∃ t, t < H ∧ Breaks s t := by
    intro y hy s hs
    exact ⟨F y, hy, hcone (ofNat y) s (F y) (fun k h1 h2 => (hs k h1 h2).symm) (hF y hy)⟩
  intro rem
  induction rem with
  | zero =>
    intro y nextB ht hy s l hl hagree hblack
    have hd : F y < H := by simpa [tree_zero] using ht
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine dies y hd s (fun k hk1 _ => ?_)
    by_cases hk : k ≤ nextB
    · exact hagree k hk1 hk
    · cases hsk : s (-(k : Int)) with
      | false => exact (ofNat_high hy (by omega)).symm
      | true => exact absurd (hblack k (by omega) hsk) (by simp)
  | succ rem ih =>
    intro y nextB ht hy s l hl hagree hblack
    rw [tree_succ, Bool.and_eq_true] at ht
    obtain ⟨hd', hrange⟩ := ht
    have hd : F y < H := by simpa using hd'
    by_cases hsome : ∃ k : Nat, nextB < k ∧ k ≤ nextB + listMax l ∧ s (-(k : Int)) = true
    · obtain ⟨k0, hk0, hsk0, hleast⟩ := exists_least s nextB (listMax l) hsome
      obtain ⟨b, rfl⟩ : ∃ b, k0 = b + 1 := ⟨k0 - 1, by omega⟩
      have hyb : y < 2 ^ b := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
      by_cases hfar : F y < b
      · refine dies y hd s (fun k hk1 hk2 => ?_)
        by_cases hk : k ≤ nextB
        · exact hagree k hk1 hk
        · rw [hleast k (by omega) (by omega), ofNat_high hy (by omega)]
      · have hchild : tree F H rem (y + 2 ^ b) (b + 1) = true :=
          checkRange_mem (f := fun b => tree F H rem (y + 2 ^ b) (b + 1)) (b := b) hrange (by omega) (by omega)
        have hmem : b + 1 ∈ l := hblack (b + 1) hk0 hsk0
        refine ih (y + 2 ^ b) (b + 1) hchild (by rw [Nat.pow_succ]; omega) s (l.erase (b + 1))
          (by rw [List.length_erase_of_mem hmem]; omega) (fun k hk1 hk2 => ?_) (fun k hk hsk => ?_)
        · by_cases hk : k ≤ nextB
          · rw [hagree k hk1 hk, ofNat_add_low hk1 (by omega)]
          · by_cases hkb : k = b + 1
            · subst hkb; rw [hsk0, ofNat_add_top hyb]
            · rw [hleast k (by omega) (by omega), ofNat_add_low hk1 (by omega), ofNat_high hy (by omega)]
        · exact (List.mem_erase_of_ne (by omega)).2 (hblack k (by omega) hsk)
    · refine dies y hd s (fun k hk1 _ => ?_)
      by_cases hk : k ≤ nextB
      · exact hagree k hk1 hk
      · cases hsk : s (-(k : Int)) with
        | false => exact (ofNat_high hy (by omega)).symm
        | true =>
          exact absurd ⟨k, by omega, by have := le_listMax (hblack k (by omega) hsk); omega, hsk⟩ hsome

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
noncomputable def treeCut (F : Nat → Nat) (H : Nat) (roots : List (Nat × Nat × Nat)) (rem : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun y _ => Nat.blt (F y) H)
    (fun r rec y nextB => onList roots (r + 1) y nextB ||
      (Nat.blt (F y) H &&
        checkRange (fun b => rec (Nat.add y (Nat.pow 2 b)) (Nat.add b 1)) nextB (Nat.sub (Nat.add (F y) 1) nextB)))
    rem

theorem treeCut_succ (F : Nat → Nat) (H : Nat) (roots : List (Nat × Nat × Nat)) (rem y nextB : Nat) :
    treeCut F H roots (rem + 1) y nextB = (onList roots (rem + 1) y nextB ||
      (Nat.blt (F y) H && checkRange (fun b => treeCut F H roots rem (y + 2 ^ b) (b + 1)) nextB (F y + 1 - nextB))) :=
  rfl

/-- The cut tree and the trees at its roots make the whole tree. -/
theorem tree_of_treeCut (F : Nat → Nat) (H : Nat) (roots : List (Nat × Nat × Nat))
    (hroots : ∀ p ∈ roots, tree F H p.1 p.2.1 p.2.2 = true) :
    ∀ rem y nextB, treeCut F H roots rem y nextB = true → tree F H rem y nextB = true := by
  intro rem
  induction rem with
  | zero => intro y nextB h; exact h
  | succ rem ih =>
    intro y nextB h
    rw [treeCut_succ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hd, hr⟩
    · exact hroots _ (onList_mem h)
    · rw [tree_succ, Bool.and_eq_true]
      exact ⟨hd, checkRange_imp (fun b hb => ih _ _ hb) hr⟩

/-- Roots checked in groups: every root of every group passes. -/
def groupsPass (F : Nat → Nat) (H : Nat) : List (List (Nat × Nat × Nat)) → Prop
  | [] => True
  | g :: gs => (g.all fun p => tree F H p.1 p.2.1 p.2.2) = true ∧ groupsPass F H gs

theorem groupsPass_mem (F : Nat → Nat) (H : Nat) : ∀ (gs : List (List (Nat × Nat × Nat))),
    groupsPass F H gs → ∀ p ∈ gs.flatten, tree F H p.1 p.2.1 p.2.2 = true
  | [], _, p, hp => by simp at hp
  | g :: gs, ⟨hg, hgs⟩, p, hp => by
    rw [List.flatten_cons, List.mem_append] at hp
    rcases hp with hp | hp
    · exact List.all_eq_true.1 hg p hp
    · exact groupsPass_mem F H gs hgs p hp

/-! ### The restart -/

/-- **The restart.** The driven half from time `K + t` is the half started from its row at time `K`, driven by the
shifted driver. -/
theorem L_add (c : Nat → Bool) (s : Int → Bool) (K : Nat) : ∀ (t : Nat) (p : Int), p ≤ 0 →
    Rule30DrivenLeft.L c s (K + t) p =
      Rule30DrivenLeft.L (fun k => c (K + k)) (fun q => Rule30DrivenLeft.L c s K q) t p := by
  intro t
  induction t with
  | zero =>
    intro p hp
    by_cases h : p < 0
    · rw [Rule30DrivenLeft.L_zero h]; rfl
    · rw [show p = 0 by omega, Rule30DrivenLeft.L_col0, Rule30DrivenLeft.L_col0]
  | succ t ih =>
    intro p hp
    by_cases h : p < 0
    · rw [show K + (t + 1) = (K + t) + 1 by omega, Rule30DrivenLeft.L_succ h, Rule30DrivenLeft.L_succ h,
        ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]
    · rw [show p = 0 by omega, Rule30DrivenLeft.L_col0, Rule30DrivenLeft.L_col0]

/-- Only the positions `p < 0` of a start matter. -/
theorem L_congr_neg (c : Nat → Bool) {s s' : Int → Bool} (h : ∀ p : Int, p < 0 → s p = s' p) :
    ∀ (t : Nat) (p : Int), Rule30DrivenLeft.L c s t p = Rule30DrivenLeft.L c s' t p := by
  intro t
  induction t with
  | zero =>
    intro p
    by_cases hp : p < 0
    · rw [Rule30DrivenLeft.L_zero hp, Rule30DrivenLeft.L_zero hp, h p hp]
    · simp [Rule30DrivenLeft.L, hp]
  | succ t ih =>
    intro p
    by_cases hp : p < 0
    · rw [Rule30DrivenLeft.L_succ hp, Rule30DrivenLeft.L_succ hp, ih, ih, ih]
    · simp [Rule30DrivenLeft.L, hp]

/-- Column `-1` at step `t` reads the start only at the depths `1, …, t + 1` (the kit's `light_cone`). -/
theorem col_cone (c : Nat → Bool) {s s' : Int → Bool} (t : Nat)
    (h : ∀ k : Nat, 1 ≤ k → k ≤ t + 1 → s (-(k : Int)) = s' (-(k : Int))) :
    Rule30DrivenLeft.L c s t (-1) = Rule30DrivenLeft.L c s' t (-1) := by
  have := Rule30DrivenLeft.light_cone (c := c) (s := s) (s' := s') (k := t)
    (fun p hp1 hp2 => by
      have := h (-p).toNat (by omega) (by omega)
      rwa [show (-(((-p).toNat : Nat) : Int)) = p by omega] at this) t (Nat.le_refl t) (-1) (by omega) (by omega)
  exact this

/-! ### The few-black theorem for a schedule of period three or four -/

/-- **Few black cells, period three.** If the tree passes for the checker `ff3 … n 0` and the horizon `H ≤ 3 n`, then
every start black at no more than `M` depths, run beside the driver of the schedule `d0 d1 d2`, gives column `-1`
the forbidden value of its step at some step `< H`. -/
theorem few3 (d0 d1 d2 v0 v1 v2 n H M : Nat) (hd : d0 ≤ 1 ∧ d1 ≤ 1 ∧ d2 ≤ 1) (hH : H ≤ 3 * n)
    (htree : tree (ff3 d0 d1 d2 v0 v1 v2 n 0) H M 0 0 = true)
    (s : Int → Bool) (l : List Nat) (hl : l.length ≤ M) (hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) :
    ∃ t, t < H ∧
      (Rule30DrivenLeft.L (fun t => decide (sched3 d0 d1 d2 t = 1)) s t (-1)).toNat = sched3 v0 v1 v2 t := by
  have hdle : ∀ t, sched3 d0 d1 d2 t ≤ 1 := by
    intro t; unfold sched3; split
    · omega
    · split <;> omega
  refine tree_sound (ff3 d0 d1 d2 v0 v1 v2 n 0) H
    (fun s t => (Rule30DrivenLeft.L (fun t => decide (sched3 d0 d1 d2 t = 1)) s t (-1)).toNat = sched3 v0 v1 v2 t)
    (fun y hy => ?_) (fun s s' t hag hb => ?_) M 0 0 htree (by decide) s l hl (fun k h1 h2 => by omega)
    (fun k _ hk => hs k (by omega) hk)
  · obtain ⟨r, hr, hrn, -, hbad⟩ := ff3_spec d0 d1 d2 v0 v1 v2 n 0 y
    rw [Nat.zero_add] at hr
    rw [hr] at hy ⊢
    have e := L_ofNat (sched3 d0 d1 d2) hdle y r 0
    rw [show ((0 + 1 : Nat) : Int) = 1 by rfl] at e
    show (Rule30DrivenLeft.L (fun t => decide (sched3 d0 d1 d2 t = 1)) (ofNat y) r (-1)).toNat = _
    rw [e, Nat.testBit_zero, ← hbad (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (prunN (sched3 d0 d1 d2) y r) with h | h <;> simp [h]
  · rw [← col_cone _ t hag]; exact hb

/-- **Few black cells, period four**, as `few3`. -/
theorem few4 (d0 d1 d2 d3 v0 v1 v2 v3 n H M : Nat) (hd : d0 ≤ 1 ∧ d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1) (hH : H ≤ 4 * n)
    (htree : tree (ff4 d0 d1 d2 d3 v0 v1 v2 v3 n 0) H M 0 0 = true)
    (s : Int → Bool) (l : List Nat) (hl : l.length ≤ M) (hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) :
    ∃ t, t < H ∧
      (Rule30DrivenLeft.L (fun t => decide (sched4 d0 d1 d2 d3 t = 1)) s t (-1)).toNat = sched4 v0 v1 v2 v3 t := by
  have hdle : ∀ t, sched4 d0 d1 d2 d3 t ≤ 1 := by
    intro t; unfold sched4; split
    · omega
    · split
      · omega
      · split <;> omega
  refine tree_sound (ff4 d0 d1 d2 d3 v0 v1 v2 v3 n 0) H
    (fun s t => (Rule30DrivenLeft.L (fun t => decide (sched4 d0 d1 d2 d3 t = 1)) s t (-1)).toNat =
      sched4 v0 v1 v2 v3 t)
    (fun y hy => ?_) (fun s s' t hag hb => ?_) M 0 0 htree (by decide) s l hl (fun k h1 h2 => by omega)
    (fun k _ hk => hs k (by omega) hk)
  · obtain ⟨r, hr, hrn, -, hbad⟩ := ff4_spec d0 d1 d2 d3 v0 v1 v2 v3 n 0 y
    rw [Nat.zero_add] at hr
    rw [hr] at hy ⊢
    have e := L_ofNat (sched4 d0 d1 d2 d3) hdle y r 0
    rw [show ((0 + 1 : Nat) : Int) = 1 by rfl] at e
    show (Rule30DrivenLeft.L (fun t => decide (sched4 d0 d1 d2 d3 t = 1)) (ofNat y) r (-1)).toNat = _
    rw [e, Nat.testBit_zero, ← hbad (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (prunN (sched4 d0 d1 d2 d3) y r) with h | h <;> simp [h]
  · rw [← col_cone _ t hag]; exact hb

/-- **A start that keeps the pattern** (for the sharpness witnesses): if the checker reports the step `r < 3 n`, the
start packed in `y` keeps every allowed value before `r`. -/
theorem keeps3 (d0 d1 d2 v0 v1 v2 n y r : Nat) (hd : d0 ≤ 1 ∧ d1 ≤ 1 ∧ d2 ≤ 1)
    (hr : ff3 d0 d1 d2 v0 v1 v2 n 0 y = r) (hrn : r < 3 * n) :
    (∀ t, t < r → (Rule30DrivenLeft.L (fun t => decide (sched3 d0 d1 d2 t = 1)) (ofNat y) t (-1)).toNat ≠
      sched3 v0 v1 v2 t) ∧
    (Rule30DrivenLeft.L (fun t => decide (sched3 d0 d1 d2 t = 1)) (ofNat y) r (-1)).toNat = sched3 v0 v1 v2 r := by
  have hdle : ∀ t, sched3 d0 d1 d2 t ≤ 1 := by
    intro t; unfold sched3; split
    · omega
    · split <;> omega
  obtain ⟨r', hr', hrn', hok, hbad⟩ := ff3_spec d0 d1 d2 v0 v1 v2 n 0 y
  rw [hr, Nat.zero_add] at hr'
  subst hr'
  have key : ∀ t, (Rule30DrivenLeft.L (fun t => decide (sched3 d0 d1 d2 t = 1)) (ofNat y) t (-1)).toNat =
      prunN (sched3 d0 d1 d2) y t % 2 := by
    intro t
    have e := L_ofNat (sched3 d0 d1 d2) hdle y t 0
    rw [show ((0 + 1 : Nat) : Int) = 1 by rfl] at e
    rw [e, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (prunN (sched3 d0 d1 d2) y t) with h | h <;> simp [h]
  exact ⟨fun t ht => by rw [key]; exact hok t ht, by rw [key]; exact hbad hrn⟩

/-- `keeps3` for period four. -/
theorem keeps4 (d0 d1 d2 d3 v0 v1 v2 v3 n y r : Nat) (hd : d0 ≤ 1 ∧ d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1)
    (hr : ff4 d0 d1 d2 d3 v0 v1 v2 v3 n 0 y = r) (hrn : r < 4 * n) :
    (∀ t, t < r → (Rule30DrivenLeft.L (fun t => decide (sched4 d0 d1 d2 d3 t = 1)) (ofNat y) t (-1)).toNat ≠
      sched4 v0 v1 v2 v3 t) ∧
    (Rule30DrivenLeft.L (fun t => decide (sched4 d0 d1 d2 d3 t = 1)) (ofNat y) r (-1)).toNat =
      sched4 v0 v1 v2 v3 r := by
  have hdle : ∀ t, sched4 d0 d1 d2 d3 t ≤ 1 := by
    intro t; unfold sched4; split
    · omega
    · split
      · omega
      · split <;> omega
  obtain ⟨r', hr', hrn', hok, hbad⟩ := ff4_spec d0 d1 d2 d3 v0 v1 v2 v3 n 0 y
  rw [hr, Nat.zero_add] at hr'
  subst hr'
  have key : ∀ t, (Rule30DrivenLeft.L (fun t => decide (sched4 d0 d1 d2 d3 t = 1)) (ofNat y) t (-1)).toNat =
      prunN (sched4 d0 d1 d2 d3) y t % 2 := by
    intro t
    have e := L_ofNat (sched4 d0 d1 d2 d3) hdle y t 0
    rw [show ((0 + 1 : Nat) : Int) = 1 by rfl] at e
    rw [e, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (prunN (sched4 d0 d1 d2 d3) y t) with h | h <;> simp [h]
  exact ⟨fun t ht => by rw [key]; exact hok t ht, by rw [key]; exact hbad hrn⟩

/-- Every black cell of the start packed in `y < 2 ^ W` lies at a depth of the list `l` (checked by the kernel for a
witness). -/
def depthsOK (W y : Nat) (l : List Nat) : Bool :=
  (List.range W).all fun j => !y.testBit j || l.contains (j + 1)

theorem depths_of_ok {W y : Nat} {l : List Nat} (hy : y < 2 ^ W) (h : depthsOK W y l = true) :
    ∀ k : Nat, 1 ≤ k → ofNat y (-(k : Int)) = true → k ∈ l := by
  intro k hk hb
  rw [ofNat_neg y k hk] at hb
  by_cases hkW : k ≤ W
  · have := List.all_eq_true.1 h (k - 1) (List.mem_range.2 (by omega))
    rw [show k - 1 + 1 = k by omega, hb] at this
    simpa using this
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))] at hb
    cases hb

end FewBlackLeft
end Rule30Open
