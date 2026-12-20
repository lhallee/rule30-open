module

public import Ruliology.CellularAutomata.Rule30FiniteClockCertificate
public import Ruliology.CellularAutomata.Rule30Jen

/-!
# No two phases of seven blocks share the strict west

The kit's main branch (`Rule30WesternPhaseAmbiguity`) puts two phases of the block `001010101`, which it calls a clock,
above one infinite strict west, the cells left of column `0`, by making the readings at site `-1` coincide at every
date: the cell at `-1`, and the OR of the cells at `-1` and `0`. For seven blocks this cannot happen.

* `no_violation`: equal readings at site `-1` at date `t` and Rule 30 at site `0` force three conditions on the centers
  `c`, `c'` of the two histories: `c t = 1, c' t = 0 → c (t + 1) = 0`; `c t = 0, c' t = 1 → c' (t + 1) = 0`; and
  `c t = c' t = 1 → c (t + 1) = c' (t + 1)`.
* `phases_congruent`: if every two distinct phases of a block violate them at some date of the period (`separated`),
  two Rule 30 histories whose centers repeat the block from the phases `p` and `q`, with equal readings at site `-1` at
  every date, have `p ≡ q` modulo the period.
* `readings_of_west`: two histories that agree on the strict west at every date have equal readings at site `-1`.
* `clocks_separated` (`decide +kernel`): the check passes for the blocks 10110100000, 1111010111100,
  1101111011100100, 1100111110110100, 11001010101000000, 11010101101001000 and 1011000111111100000 (time first);
  `not_sep_kit`: it fails for `001010101`, as it must.
* `no_shared_west`: for each of the seven blocks, two Rule 30 histories whose centers repeat it from the phases `p`
  and `q` and that agree on the strict west at every date have `p ≡ q` modulo the period.

Histories are arrays `u : Nat → Int → Bool` with `IsR30 u`, the body of `Rule30CoincidentForks.IsR30` on the kit's main
branch, and a block of period `P` is read with the kit's `Rule30FiniteClockCertificate.pat`,
`pat P a t = a.testBit (t % P)`, time zero in the low bit.

The natural-language argument is `NoSharedReadings.md`, beside this file.
-/

set_option Elab.async false

@[expose] public section

namespace Rule30Open

namespace NoSharedReadings

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30FiniteClockCertificate (pat)

/-- A spacetime array that obeys Rule 30 everywhere (the body of `Rule30CoincidentForks.IsR30` on the kit's main branch). -/
def IsR30 (u : Nat → Int → Bool) : Prop :=
  ∀ t p, u (t + 1) p = rule (u t (p - 1)) (u t p) (u t (p + 1))

/-- One date violates the three conditions forced by equal readings at site -1. The center is `c` now and `n` next
on one side, and `c'` and `n'` on the other. -/
def violates (c c' n n' : Bool) : Bool :=
  (c && !c' && n) || (!c && c' && n') || (c && c' && (n != n'))

/-- Equal readings at site -1 at date `t` (equal cells at -1, equal ORs of -1 and 0) and Rule 30 at site 0 rule
out a violation at `t`. -/
theorem no_violation {x y : Nat → Int → Bool} (hx : IsR30 x) (hy : IsR30 y) (t : Nat)
    (hr : x t (-1) = y t (-1)) (ho : (x t (-1) || x t 0) = (y t (-1) || y t 0)) :
    violates (x t 0) (y t 0) (x (t + 1) 0) (y (t + 1) 0) = false := by
  have ex := hx t 0
  have ey := hy t 0
  rw [show (0 : Int) - 1 = -1 from rfl, show (0 : Int) + 1 = 1 from rfl] at ex ey
  rw [ex, ey]
  rw [← hr] at ho ⊢
  revert ho
  cases x t (-1) <;> cases x t 0 <;> cases y t 0 <;> cases x t 1 <;> cases y t 1 <;> decide

/-- Some date of the period violates the conditions for the phase pair `(a, b)`. -/
def bad (P w a b : Nat) : Bool :=
  (List.range P).any fun t =>
    violates (pat P w (a + t)) (pat P w (b + t)) (pat P w (a + (t + 1))) (pat P w (b + (t + 1)))

/-- Every two distinct phases of the block have a violating date. -/
def separated (P w : Nat) : Bool :=
  (List.range P).all fun a => (List.range P).all fun b => (a == b) || bad P w a b

theorem pat_mod (P w p k : Nat) : pat P w (p % P + k) = pat P w (p + k) := by
  unfold pat
  rw [Nat.mod_add_mod]

/-- If the finite check passes, two Rule 30 histories whose centers read the block at phases `p` and `q` for all
dates, and whose readings at site -1 coincide at every date, have congruent phases. -/
theorem phases_congruent {P w : Nat} (hP : 0 < P) (hsep : separated P w = true)
    {x y : Nat → Int → Bool} (hx : IsR30 x) (hy : IsR30 y) {p q : Nat}
    (cx : ∀ t, x t 0 = pat P w (p + t)) (cy : ∀ t, y t 0 = pat P w (q + t))
    (hr : ∀ t, x t (-1) = y t (-1)) (ho : ∀ t, (x t (-1) || x t 0) = (y t (-1) || y t 0)) :
    p % P = q % P := by
  have ha := List.mem_range.mpr (Nat.mod_lt p hP)
  have hb := List.mem_range.mpr (Nat.mod_lt q hP)
  have h := List.all_eq_true.mp (List.all_eq_true.mp hsep (p % P) ha) (q % P) hb
  rcases Bool.or_eq_true_iff.mp h with he | hbad
  · exact beq_iff_eq.mp he
  · exfalso
    obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hbad
    have nv := no_violation hx hy t (hr t) (ho t)
    rw [cx t, cy t, cx (t + 1), cy (t + 1), ← pat_mod P w p t, ← pat_mod P w q t,
      ← pat_mod P w p (t + 1), ← pat_mod P w q (t + 1)] at nv
    rw [nv] at ht
    exact Bool.false_ne_true ht

/-- Sharing the strict west at every date gives equal readings at site -1. -/
theorem readings_of_west {x y : Nat → Int → Bool} (hx : IsR30 x) (hy : IsR30 y)
    (hw : ∀ t (i : Int), i < 0 → x t i = y t i) (t : Nat) :
    x t (-1) = y t (-1) ∧ (x t (-1) || x t 0) = (y t (-1) || y t 0) := by
  have r1 := hw t (-1) (by decide)
  have r2 := hw t (-2) (by decide)
  have r3 := hw (t + 1) (-1) (by decide)
  have ex := hx t (-1)
  have ey := hy t (-1)
  rw [show (-1 : Int) - 1 = -2 from rfl, show (-1 : Int) + 1 = 0 from rfl] at ex ey
  refine ⟨r1, ?_⟩
  rw [ex, ey, r1, r2] at r3
  unfold rule at r3
  rw [r1]
  revert r3
  cases y t (-2) <;> cases y t (-1) <;> cases x t 0 <;> cases y t 0 <;> decide

/-! ## The blocks (time-first words, time zero in the low bit) -/

/-- The four blocks of period 11 to 16 whose phases no strip of up to 12 cells separates at depth 63, then three blocks
of periods 17 and 19 that a strip of 10 cells leaves unseparated at depth 63, as time-first words: 10110100000,
1111010111100, 1101111011100100, 1100111110110100, 11001010101000000, 11010101101001000 and 1011000111111100000. -/
def clocks : List (Nat × Nat) :=
  [(11, 0x2d), (13, 0x7af), (16, 0x277b), (16, 0x2df3), (17, 0x553), (17, 0x25ab), (19, 0x3f8d)]

theorem clocks_separated : clocks.all (fun c => decide (0 < c.1) && separated c.1 c.2) = true := by
  decide +kernel

/-- The check fails for the block 001010101 of the kit's ambiguity theorem (`pat 9 0x154`), as it must. -/
theorem not_sep_kit : separated 9 0x154 = false := by decide +kernel

/-- For each listed block, two Rule 30 histories whose centers read the block at phases `p` and `q` and that
share the strict west at every date have congruent phases. The same holds under the weaker hypothesis that only the
readings at site -1 coincide (`phases_congruent`). -/
theorem no_shared_west {P w : Nat} (hc : (P, w) ∈ clocks)
    {x y : Nat → Int → Bool} (hx : IsR30 x) (hy : IsR30 y) {p q : Nat}
    (cx : ∀ t, x t 0 = pat P w (p + t)) (cy : ∀ t, y t 0 = pat P w (q + t))
    (hw : ∀ t (i : Int), i < 0 → x t i = y t i) :
    p % P = q % P := by
  have h := List.all_eq_true.mp clocks_separated (P, w) hc
  obtain ⟨hpos, hsep⟩ := Bool.and_eq_true_iff.mp h
  exact phases_congruent (of_decide_eq_true hpos) hsep hx hy cx cy
    (fun t => (readings_of_west hx hy hw t).1) (fun t => (readings_of_west hx hy hw t).2)

end NoSharedReadings

end Rule30Open
