module

public import Ruliology.CellularAutomata.Rule30StripCertificateTable
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30WhiteEndNine
public import Rule30Open.Columns.SparsePeriods
public import Rule30Open.Columns.BitBlocks19Wide
public import Rule30Open.Columns.BitBlocks20Mid
public import Rule30Open.Columns.BitBlocks21Mid
public import Rule30Open.Columns.BitBlocksLocal
public import Rule30Open.Columns.BitGame
public import Rule30Open.Columns.BitPhases20
public import Rule30Open.Columns.BitPhases21
public import Rule30Open.Columns.ClassBlocks17Split
public import Rule30Open.Columns.ClassBlocks17Wide
public import Rule30Open.Columns.ClassBlocks18
public import Rule30Open.Columns.ClassBlocks18Split
public import Rule30Open.Columns.GameBlocks
public import Rule30Open.Columns.GameBlocksLong
public import Rule30Open.Columns.SparseLocalA
public import Rule30Open.Columns.SparseLocalB
public import Rule30Open.Columns.SparseLocalC
public import Rule30Open.Columns.SparseLocalD
public import Rule30Open.Columns.SparseLocalE
public import Rule30Open.Columns.SparseLocalF
public import Rule30Open.Columns.SparseLocalG
public import Rule30Open.Columns.SparseLocalH
public import Rule30Open.Columns.SparseLocalI
public import Rule30Open.Columns.TailFamilies14
public import Rule30Open.Columns.WallSets

/-!
# A center column with at most two 1s in a period repeats one of 71 blocks, and one with at most two 0s one of 54

`SparsePeriods.center_few_ones` and `center_few_zeros` reduce an eventually periodic center column with at most two 1s
(two 0s) in a period to one of 195 blocks `pairBlock true a b` (143 blocks `pairBlock false a b`). The exclusions in
Lean of this repository and of the pinned kit rule out all but the pairs of `remainingOnes` and `remainingZeros`:

* `ones_a_b`, `zeros_a_b`: the exclusion of each other pair, by the theorem its docstring names, after `shift_form`
  turns the block into the form of that theorem, a rotation or, for a block with one 1 or one 0, a word of half its
  length, and `ew_of_shift` back into the kit's form for the kit's theorems.
* `coverOnes`, `coverZeros`: every pair of `SparsePeriods` is in `remainingOnes` or `excludedOnes` (`remainingZeros` or
  `excludedZeros`).
* `center_sparse_ones`: if the center column repeats with period `P > 0` from `T` on and reads 1 at most twice in a
  period, it is eventually `pairBlock true a b` for a pair `(a, b)` of `remainingOnes` (71 pairs), with
  `a + b + 2 = P`, or `a = b` and `a + 1 = P`.
* `center_sparse_zeros`: the same for at most two 0s, with `remainingZeros` (54 pairs).

The lemmas and the lists come from `computations/sparse_remaining.py`.

The natural-language argument is `SparseRemaining.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open

namespace SparseRemaining

open Ruliology.CellularAutomata SparsePeriods
open Rule30StripCertificateTable (wordOf)

/-- The center column is the kit's cell `0`. -/
theorem center_eq_cell (t : Nat) : Rule30Prize.center t = Rule30Jen.cell t 0 := by
  rw [← evolve_single_center, evolve_single_eq_cell]

/-- **From an eventual word to the shift form of a rotation.** If the center column repeats `w` and `w` read from `0`
is `w'` read from `r`, cyclically with the length `m` of `w'`, which divides that of `w`, then the center column reads
`w'` from some phase from some time on. -/
theorem shift_form {w w' : List Bool} (k r : Nat) (hk : 0 < k) (hpos : 0 < w'.length)
    (hlen : w.length = k * w'.length)
    (hrot : ∀ i, i < w.length → w.getD i false = w'.getD ((i + r) % w'.length) false)
    (h : Rule30StripCertificates.EventuallyWord w) :
    ∃ T shift, ∀ t, T ≤ t → Rule30Prize.center t = w'.getD ((t + shift) % w'.length) false := by
  obtain ⟨T, hT⟩ := h
  have hwpos : 0 < w.length := by rw [hlen]; exact Nat.mul_pos hk hpos
  have hdvd : w'.length ∣ w.length := ⟨k, by rw [hlen, Nat.mul_comm]⟩
  have hle : T ≤ w'.length * T := Nat.le_mul_of_pos_left T hpos
  refine ⟨T, w'.length * T - T + r, fun t ht => ?_⟩
  rw [center_eq_cell, hT t ht, hrot _ (Nat.mod_lt _ hwpos), Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd,
    ← Nat.add_mod, show t + (w'.length * T - T + r) = (t - T + r) + w'.length * T by omega,
    Nat.add_mul_mod_self_left]

/-- **From the shift form back to an eventual word**, for the kit's exclusions stated with `EventuallyWord`. -/
theorem ew_of_shift {w : List Bool} (hpos : 0 < w.length)
    (h : ∃ T shift, ∀ t, T ≤ t → Rule30Prize.center t = w.getD ((t + shift) % w.length) false) :
    Rule30StripCertificates.EventuallyWord w := by
  obtain ⟨T, shift, hT⟩ := h
  refine ⟨T + (w.length - (T + shift) % w.length), fun t ht => ?_⟩
  rw [← center_eq_cell, hT t (by omega)]
  have hlt := Nat.mod_lt (T + shift) hpos
  have hd := Nat.div_add_mod (T + shift) w.length
  rw [show t + shift = (t - (T + (w.length - (T + shift) % w.length))) +
      w.length * ((T + shift) / w.length + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left]

/-! ### 1s -/

/-- `pairBlock true 0 6`, by the kit's `Rule30StripCertificates.not_eventually_00000011`. -/
theorem ones_0_6 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 6) := by
  intro h
  refine Rule30StripCertificates.not_eventually_00000011 (ew_of_shift (by decide) ?_)
  exact shift_form (w' := [false, false, false, false, false, false, true, true]) 1 6
    (by decide) (by decide) (by decide) (by decide +kernel) h

/-- `pairBlock true 0 8`, by `tail_thresholds_column` of TailFamilies14, `0^8 11`. -/
theorem ones_0_8 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 8) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 8 false ++ [true, true]) 1 8
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 8 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 9`, by `tail_thresholds_column` of TailFamilies14, `0^9 11`. -/
theorem ones_0_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 9) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 9 false ++ [true, true]) 1 9
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 9 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 10`, by `tail_thresholds_column` of TailFamilies14, `0^10 11`. -/
theorem ones_0_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 10) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 10 false ++ [true, true]) 1 10
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 10 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 11`, by `tail_thresholds_column` of TailFamilies14, `0^11 11`. -/
theorem ones_0_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 11 false ++ [true, true]) 1 11
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 11 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 12`, by `tail_thresholds_column` of TailFamilies14, `0^12 11`. -/
theorem ones_0_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 12 false ++ [true, true]) 1 12
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 12 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 13`, by `tail_thresholds_column` of TailFamilies14, `0^13 11`. -/
theorem ones_0_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 13 false ++ [true, true]) 1 13
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 13 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 14`, by `tail_thresholds_column` of TailFamilies14, `0^14 11`. -/
theorem ones_0_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 14 false ++ [true, true]) 1 14
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 14 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 15`, by `tail_thresholds_column` of TailFamilies14, `0^15 11`. -/
theorem ones_0_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 15 false ++ [true, true]) 1 15
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 15 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 16`, by `tail_thresholds_column` of TailFamilies14, `0^16 11`. -/
theorem ones_0_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 16 false ++ [true, true]) 1 16
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 16 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 17`, by `tail_thresholds_column` of TailFamilies14, `0^17 11`. -/
theorem ones_0_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 17 false ++ [true, true]) 1 17
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 17 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 18`, by `tail_thresholds_column` of TailFamilies14, `0^18 11`. -/
theorem ones_0_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 18 false ++ [true, true]) 1 18
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 18 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 19`, by `tail_thresholds_column` of TailFamilies14, `0^19 11`. -/
theorem ones_0_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 19) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 19 false ++ [true, true]) 1 19
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 19 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 20`, by `tail_thresholds_column` of TailFamilies14, `0^20 11`. -/
theorem ones_0_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 20) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 20 false ++ [true, true]) 1 20
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 20 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 21`, by `tail_thresholds_column` of TailFamilies14, `0^21 11`. -/
theorem ones_0_21 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 21) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 21 false ++ [true, true]) 1 21
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 21 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 22`, by `tail_thresholds_column` of TailFamilies14, `0^22 11`. -/
theorem ones_0_22 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 22) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 22 false ++ [true, true]) 1 22
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 22 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 23`, by `tail_thresholds_column` of TailFamilies14, `0^23 11`. -/
theorem ones_0_23 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 23) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 23 false ++ [true, true]) 1 23
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 23 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 24`, by `tail_thresholds_column` of TailFamilies14, `0^24 11`. -/
theorem ones_0_24 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 24) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 24 false ++ [true, true]) 1 24
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 24 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 0 25`, by `tail_thresholds_column` of TailFamilies14, `0^25 11`. -/
theorem ones_0_25 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 0 25) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 25 false ++ [true, true]) 1 25
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, true], 8) (by decide +kernel) 25 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 9`, by `tail_thresholds_column` of TailFamilies14, `0^9 101`. -/
theorem ones_1_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 9) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 9 false ++ [true, false, true]) 1 9
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 9 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 10`, by `tail_thresholds_column` of TailFamilies14, `0^10 101`. -/
theorem ones_1_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 10) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 10 false ++ [true, false, true]) 1 10
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 10 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 11`, by `tail_thresholds_column` of TailFamilies14, `0^11 101`. -/
theorem ones_1_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 11 false ++ [true, false, true]) 1 11
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 11 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 12`, by `tail_thresholds_column` of TailFamilies14, `0^12 101`. -/
theorem ones_1_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 12 false ++ [true, false, true]) 1 12
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 12 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 13`, by `tail_thresholds_column` of TailFamilies14, `0^13 101`. -/
theorem ones_1_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 13 false ++ [true, false, true]) 1 13
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 13 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 14`, by `tail_thresholds_column` of TailFamilies14, `0^14 101`. -/
theorem ones_1_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 14 false ++ [true, false, true]) 1 14
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 14 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 15`, by `tail_thresholds_column` of TailFamilies14, `0^15 101`. -/
theorem ones_1_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 15 false ++ [true, false, true]) 1 15
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 15 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 16`, by `tail_thresholds_column` of TailFamilies14, `0^16 101`. -/
theorem ones_1_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 16 false ++ [true, false, true]) 1 16
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 16 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 17`, by `tail_thresholds_column` of TailFamilies14, `0^17 101`. -/
theorem ones_1_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 17 false ++ [true, false, true]) 1 17
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 17 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 18`, by `tail_thresholds_column` of TailFamilies14, `0^18 101`. -/
theorem ones_1_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 18 false ++ [true, false, true]) 1 18
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 18 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 19`, by `tail_thresholds_column` of TailFamilies14, `0^19 101`. -/
theorem ones_1_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 19) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 19 false ++ [true, false, true]) 1 19
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 19 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 20`, by `tail_thresholds_column` of TailFamilies14, `0^20 101`. -/
theorem ones_1_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 20) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 20 false ++ [true, false, true]) 1 20
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 20 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 21`, by `tail_thresholds_column` of TailFamilies14, `0^21 101`. -/
theorem ones_1_21 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 21) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 21 false ++ [true, false, true]) 1 21
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 21 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 22`, by `tail_thresholds_column` of TailFamilies14, `0^22 101`. -/
theorem ones_1_22 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 22) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 22 false ++ [true, false, true]) 1 22
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 22 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 23`, by `tail_thresholds_column` of TailFamilies14, `0^23 101`. -/
theorem ones_1_23 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 23) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 23 false ++ [true, false, true]) 1 23
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 23 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 1 24`, by `tail_thresholds_column` of TailFamilies14, `0^24 101`. -/
theorem ones_1_24 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 1 24) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 24 false ++ [true, false, true]) 1 24
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, true], 9) (by decide +kernel) 24 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 2 16`, by `tail_thresholds_column` of TailFamilies14, `0^16 1001`. -/
theorem ones_2_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 2 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 16 false ++ [true, false, false, true]) 1 16
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, true], 16) (by decide +kernel) 16 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 2 17`, by `tail_thresholds_column` of TailFamilies14, `0^17 1001`. -/
theorem ones_2_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 2 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 17 false ++ [true, false, false, true]) 1 17
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, true], 16) (by decide +kernel) 17 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 2 18`, by `tail_thresholds_column` of TailFamilies14, `0^18 1001`. -/
theorem ones_2_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 2 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 18 false ++ [true, false, false, true]) 1 18
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, true], 16) (by decide +kernel) 18 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 2 19`, by `tail_thresholds_column` of TailFamilies14, `0^19 1001`. -/
theorem ones_2_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 2 19) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 19 false ++ [true, false, false, true]) 1 19
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, true], 16) (by decide +kernel) 19 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 2 20`, by `tail_thresholds_column` of TailFamilies14, `0^20 1001`. -/
theorem ones_2_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 2 20) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 20 false ++ [true, false, false, true]) 1 20
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, true], 16) (by decide +kernel) 20 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 2 21`, by `tail_thresholds_column` of TailFamilies14, `0^21 1001`. -/
theorem ones_2_21 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 2 21) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 21 false ++ [true, false, false, true]) 1 21
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, true], 16) (by decide +kernel) 21 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 2 22`, by `tail_thresholds_column` of TailFamilies14, `0^22 1001`. -/
theorem ones_2_22 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 2 22) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 22 false ++ [true, false, false, true]) 1 22
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, true], 16) (by decide +kernel) 22 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 2 23`, by `tail_thresholds_column` of TailFamilies14, `0^23 1001`. -/
theorem ones_2_23 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 2 23) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 23 false ++ [true, false, false, true]) 1 23
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, true], 16) (by decide +kernel) 23 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 9`, by `center_not_restBlocks` of BitGame. -/
theorem ones_3_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 9) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 14 0b00000000010001) 1 9
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_restBlocks ((14, 0b00000000010001), (14, 89, 4, 300)) (by decide +kernel) T shift hT

/-- `pairBlock true 3 10`, by `center_not_gameBlocks16` of GameBlocksLong. -/
theorem ones_3_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 10) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 15 0b000000000010001) 1 10
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_gameBlocks16 (15, 0b000000000010001) (by decide +kernel) T shift hT

/-- `pairBlock true 3 11`, by `tail_thresholds_column` of TailFamilies14, `0^11 10001`. -/
theorem ones_3_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 11 false ++ [true, false, false, false, true]) 1 11
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 11 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 12`, by `tail_thresholds_column` of TailFamilies14, `0^12 10001`. -/
theorem ones_3_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 12 false ++ [true, false, false, false, true]) 1 12
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 12 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 13`, by `tail_thresholds_column` of TailFamilies14, `0^13 10001`. -/
theorem ones_3_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 13 false ++ [true, false, false, false, true]) 1 13
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 13 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 14`, by `tail_thresholds_column` of TailFamilies14, `0^14 10001`. -/
theorem ones_3_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 14 false ++ [true, false, false, false, true]) 1 14
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 14 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 15`, by `tail_thresholds_column` of TailFamilies14, `0^15 10001`. -/
theorem ones_3_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 15 false ++ [true, false, false, false, true]) 1 15
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 15 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 16`, by `tail_thresholds_column` of TailFamilies14, `0^16 10001`. -/
theorem ones_3_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 16 false ++ [true, false, false, false, true]) 1 16
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 16 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 17`, by `tail_thresholds_column` of TailFamilies14, `0^17 10001`. -/
theorem ones_3_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 17 false ++ [true, false, false, false, true]) 1 17
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 17 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 18`, by `tail_thresholds_column` of TailFamilies14, `0^18 10001`. -/
theorem ones_3_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 18 false ++ [true, false, false, false, true]) 1 18
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 18 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 19`, by `tail_thresholds_column` of TailFamilies14, `0^19 10001`. -/
theorem ones_3_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 19) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 19 false ++ [true, false, false, false, true]) 1 19
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 19 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 20`, by `tail_thresholds_column` of TailFamilies14, `0^20 10001`. -/
theorem ones_3_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 20) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 20 false ++ [true, false, false, false, true]) 1 20
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 20 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 21`, by `tail_thresholds_column` of TailFamilies14, `0^21 10001`. -/
theorem ones_3_21 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 21) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 21 false ++ [true, false, false, false, true]) 1 21
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 21 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 3 22`, by `tail_thresholds_column` of TailFamilies14, `0^22 10001`. -/
theorem ones_3_22 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 3 22) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 22 false ++ [true, false, false, false, true]) 1 22
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, true], 11) (by decide +kernel) 22 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 4 15`, by `center_not_blocksLocal` of BitBlocksLocal. -/
theorem ones_4_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 4 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 21 0b000000000000000100001) 1 15
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocksLocal ((21, 0b000000000000000100001), 16) (by decide +kernel) T shift hT

/-- `pairBlock true 4 17`, by `tail_thresholds_column` of TailFamilies14, `0^17 100001`. -/
theorem ones_4_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 4 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 17 false ++ [true, false, false, false, false, true]) 1 17
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, false, true], 17) (by decide +kernel) 17 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 4 18`, by `tail_thresholds_column` of TailFamilies14, `0^18 100001`. -/
theorem ones_4_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 4 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 18 false ++ [true, false, false, false, false, true]) 1 18
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, false, true], 17) (by decide +kernel) 18 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 4 19`, by `tail_thresholds_column` of TailFamilies14, `0^19 100001`. -/
theorem ones_4_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 4 19) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 19 false ++ [true, false, false, false, false, true]) 1 19
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, false, true], 17) (by decide +kernel) 19 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 4 20`, by `tail_thresholds_column` of TailFamilies14, `0^20 100001`. -/
theorem ones_4_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 4 20) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 20 false ++ [true, false, false, false, false, true]) 1 20
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, false, true], 17) (by decide +kernel) 20 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 4 21`, by `tail_thresholds_column` of TailFamilies14, `0^21 100001`. -/
theorem ones_4_21 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 4 21) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 21 false ++ [true, false, false, false, false, true]) 1 21
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true, false, false, false, false, true], 17) (by decide +kernel) 21 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 5 10`, by `center_not_00000000001000001` of ClassBlocks17Wide. -/
theorem ones_5_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 10) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 17 0b00000000001000001) 1 10
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_00000000001000001 T shift hT

/-- `pairBlock true 5 11`, by `center_not_000000000001000001` of ClassBlocks18Split. -/
theorem ones_5_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 18 0b000000000001000001) 1 11
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_000000000001000001 T shift hT

/-- `pairBlock true 5 13`, by `center_not_blocksPhases20` of BitPhases20. -/
theorem ones_5_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 20 0b00000000000001000001) 1 13
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocksPhases20 ((20, 0b00000000000001000001), 13) (by decide +kernel) T shift hT

/-- `pairBlock true 5 14`, by `center_not_blocksPhases21` of BitPhases21. -/
theorem ones_5_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 21 0b000000000000001000001) 1 14
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocksPhases21 ((21, 0b000000000000001000001), 13) (by decide +kernel) T shift hT

/-- `pairBlock true 5 15`, by `center_not_sparseLocalA` of SparseLocalA. -/
theorem ones_5_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 22 0b0000000000000001000001) 1 15
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalA ((22, 0b0000000000000001000001), 10) (by decide +kernel) T shift hT

/-- `pairBlock true 5 16`, by `center_not_sparseLocalA` of SparseLocalA. -/
theorem ones_5_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 23 0b00000000000000001000001) 1 16
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalA ((23, 0b00000000000000001000001), 10) (by decide +kernel) T shift hT

/-- `pairBlock true 5 17`, by `center_not_sparseLocalA` of SparseLocalA. -/
theorem ones_5_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 24 0b000000000000000001000001) 1 17
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalA ((24, 0b000000000000000001000001), 10) (by decide +kernel) T shift hT

/-- `pairBlock true 5 18`, by `center_not_sparseLocalA` of SparseLocalA. -/
theorem ones_5_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 25 0b0000000000000000001000001) 1 18
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalA ((25, 0b0000000000000000001000001), 10) (by decide +kernel) T shift hT

/-- `pairBlock true 5 19`, by `center_not_sparseLocalB` of SparseLocalB. -/
theorem ones_5_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 19) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 26 0b00000000000000000001000001) 1 19
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalB ((26, 0b00000000000000000001000001), 10) (by decide +kernel) T shift hT

/-- `pairBlock true 5 20`, by `center_not_sparseLocalB` of SparseLocalB. -/
theorem ones_5_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 5 20) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 27 0b000000000000000000001000001) 1 20
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalB ((27, 0b000000000000000000001000001), 10) (by decide +kernel) T shift hT

/-- `pairBlock true 6 17`, by `center_not_sparseLocalB` of SparseLocalB. -/
theorem ones_6_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 6 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 25 0b0000000000000000010000001) 1 17
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalB ((25, 0b0000000000000000010000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 6 18`, by `center_not_sparseLocalB` of SparseLocalB. -/
theorem ones_6_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 6 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 26 0b00000000000000000010000001) 1 18
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalB ((26, 0b00000000000000000010000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 6 19`, by `center_not_sparseLocalC` of SparseLocalC. -/
theorem ones_6_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 6 19) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 27 0b000000000000000000010000001) 1 19
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalC ((27, 0b000000000000000000010000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 7 7`, by `center_not_gameBlocks` of GameBlocks. -/
theorem ones_7_7 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 7) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 8 0b00000001) 2 7
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_gameBlocks (8, 0b00000001) (by decide +kernel) T shift hT

/-- `pairBlock true 7 9`, by `center_not_000000000100000001` of ClassBlocks18. -/
theorem ones_7_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 9) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 18 0b000000000100000001) 1 9
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_000000000100000001 T shift hT

/-- `pairBlock true 7 10`, by `center_not_blocks19Wide` of BitBlocks19Wide. -/
theorem ones_7_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 10) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 19 0b0000000000100000001) 1 10
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocks19Wide ((19, 0b0000000000100000001), (8, 34, 2, 300)) (by decide +kernel) T shift hT

/-- `pairBlock true 7 11`, by `center_not_blocks20Mid` of BitBlocks20Mid. -/
theorem ones_7_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 20 0b00000000000100000001) 1 11
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocks20Mid ((20, 0b00000000000100000001), (8, 30, 1, 300)) (by decide +kernel) T shift hT

/-- `pairBlock true 7 12`, by `center_not_blocks21Mid` of BitBlocks21Mid. -/
theorem ones_7_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 21 0b000000000000100000001) 1 12
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocks21Mid ((21, 0b000000000000100000001), (8, 30, 1, 300)) (by decide +kernel) T shift hT

/-- `pairBlock true 7 13`, by `center_not_sparseLocalC` of SparseLocalC. -/
theorem ones_7_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 22 0b0000000000000100000001) 1 13
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalC ((22, 0b0000000000000100000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 7 14`, by `center_not_sparseLocalC` of SparseLocalC. -/
theorem ones_7_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 23 0b00000000000000100000001) 1 14
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalC ((23, 0b00000000000000100000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 7 15`, by `center_not_sparseLocalC` of SparseLocalC. -/
theorem ones_7_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 24 0b000000000000000100000001) 1 15
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalC ((24, 0b000000000000000100000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 7 16`, by `center_not_sparseLocalD` of SparseLocalD. -/
theorem ones_7_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 25 0b0000000000000000100000001) 1 16
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalD ((25, 0b0000000000000000100000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 7 17`, by `center_not_sparseLocalD` of SparseLocalD. -/
theorem ones_7_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 26 0b00000000000000000100000001) 1 17
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalD ((26, 0b00000000000000000100000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 7 18`, by `center_not_sparseLocalD` of SparseLocalD. -/
theorem ones_7_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 7 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 27 0b000000000000000000100000001) 1 18
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalD ((27, 0b000000000000000000100000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 8 10`, by `center_not_blocksLocal` of BitBlocksLocal. -/
theorem ones_8_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 8 10) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 20 0b00000000001000000001) 1 10
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocksLocal ((20, 0b00000000001000000001), 16) (by decide +kernel) T shift hT

/-- `pairBlock true 8 15`, by `center_not_blocksLocal` of BitBlocksLocal. -/
theorem ones_8_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 8 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 25 0b0000000000000001000000001) 1 15
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocksLocal ((25, 0b0000000000000001000000001), 15) (by decide +kernel) T shift hT

/-- `pairBlock true 8 17`, by `center_not_sparseLocalD` of SparseLocalD. -/
theorem ones_8_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 8 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 27 0b000000000000000001000000001) 1 17
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalD ((27, 0b000000000000000001000000001), 9) (by decide +kernel) T shift hT

/-- `pairBlock true 9 9`, by the kit's `Rule30WhiteEndNine.not_eventually_white_end_ge9`. -/
theorem ones_9_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 9 9) := by
  intro h
  refine Rule30WhiteEndNine.not_eventually_white_end_ge9 9 (by decide) (ew_of_shift (by decide) ?_)
  exact shift_form (w' := true :: List.replicate 9 false) 2 0
    (by decide) (by decide) (by decide) (by decide +kernel) h

/-- `pairBlock true 9 10`, by `center_not_blocks21Mid` of BitBlocks21Mid. -/
theorem ones_9_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 9 10) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 21 0b000000000010000000001) 1 10
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocks21Mid ((21, 0b000000000010000000001), (8, 48, 1, 300)) (by decide +kernel) T shift hT

/-- `pairBlock true 9 11`, by `center_not_sparseLocalE` of SparseLocalE. -/
theorem ones_9_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 9 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 22 0b0000000000010000000001) 1 11
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalE ((22, 0b0000000000010000000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 9 12`, by `center_not_sparseLocalE` of SparseLocalE. -/
theorem ones_9_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 9 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 23 0b00000000000010000000001) 1 12
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalE ((23, 0b00000000000010000000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 9 13`, by `center_not_sparseLocalE` of SparseLocalE. -/
theorem ones_9_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 9 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 24 0b000000000000010000000001) 1 13
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalE ((24, 0b000000000000010000000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 9 14`, by `center_not_sparseLocalE` of SparseLocalE. -/
theorem ones_9_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 9 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 25 0b0000000000000010000000001) 1 14
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalE ((25, 0b0000000000000010000000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 9 15`, by `center_not_sparseLocalF` of SparseLocalF. -/
theorem ones_9_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 9 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 26 0b00000000000000010000000001) 1 15
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalF ((26, 0b00000000000000010000000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 9 16`, by `center_not_sparseLocalF` of SparseLocalF. -/
theorem ones_9_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 9 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 27 0b000000000000000010000000001) 1 16
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalF ((27, 0b000000000000000010000000001), 8) (by decide +kernel) T shift hT

/-- `pairBlock true 10 10`, by `tail_thresholds_column` of TailFamilies14, `0^10 1`. -/
theorem ones_10_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 10 10) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 10 false ++ [true]) 2 10
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 10 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 10 11`, by `center_not_sparseLocalF` of SparseLocalF. -/
theorem ones_10_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 10 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 23 0b00000000000100000000001) 1 11
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalF ((23, 0b00000000000100000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 10 12`, by `center_not_sparseLocalF` of SparseLocalF. -/
theorem ones_10_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 10 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 24 0b000000000000100000000001) 1 12
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalF ((24, 0b000000000000100000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 10 13`, by `center_not_sparseLocalG` of SparseLocalG. -/
theorem ones_10_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 10 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 25 0b0000000000000100000000001) 1 13
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalG ((25, 0b0000000000000100000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 10 14`, by `center_not_sparseLocalG` of SparseLocalG. -/
theorem ones_10_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 10 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 26 0b00000000000000100000000001) 1 14
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalG ((26, 0b00000000000000100000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 10 15`, by `center_not_sparseLocalG` of SparseLocalG. -/
theorem ones_10_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 10 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 27 0b000000000000000100000000001) 1 15
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalG ((27, 0b000000000000000100000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 11 11`, by `tail_thresholds_column` of TailFamilies14, `0^11 1`. -/
theorem ones_11_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 11 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 11 false ++ [true]) 2 11
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 11 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 11 12`, by `center_not_sparseLocalG` of SparseLocalG. -/
theorem ones_11_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 11 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 25 0b0000000000001000000000001) 1 12
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalG ((25, 0b0000000000001000000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 11 13`, by `center_not_sparseLocalH` of SparseLocalH. -/
theorem ones_11_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 11 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 26 0b00000000000001000000000001) 1 13
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalH ((26, 0b00000000000001000000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 11 14`, by `center_not_sparseLocalH` of SparseLocalH. -/
theorem ones_11_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 11 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 27 0b000000000000001000000000001) 1 14
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalH ((27, 0b000000000000001000000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 12 12`, by `tail_thresholds_column` of TailFamilies14, `0^12 1`. -/
theorem ones_12_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 12 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 12 false ++ [true]) 2 12
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 12 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 12 13`, by `center_not_sparseLocalH` of SparseLocalH. -/
theorem ones_12_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 12 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 27 0b000000000000010000000000001) 1 13
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalH ((27, 0b000000000000010000000000001), 6) (by decide +kernel) T shift hT

/-- `pairBlock true 13 13`, by `tail_thresholds_column` of TailFamilies14, `0^13 1`. -/
theorem ones_13_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 13 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 13 false ++ [true]) 2 13
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 13 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 14 14`, by `tail_thresholds_column` of TailFamilies14, `0^14 1`. -/
theorem ones_14_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 14 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 14 false ++ [true]) 2 14
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 14 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 15 15`, by `tail_thresholds_column` of TailFamilies14, `0^15 1`. -/
theorem ones_15_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 15 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 15 false ++ [true]) 2 15
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 15 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 16 16`, by `tail_thresholds_column` of TailFamilies14, `0^16 1`. -/
theorem ones_16_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 16 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 16 false ++ [true]) 2 16
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 16 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 17 17`, by `tail_thresholds_column` of TailFamilies14, `0^17 1`. -/
theorem ones_17_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 17 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 17 false ++ [true]) 2 17
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 17 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 18 18`, by `tail_thresholds_column` of TailFamilies14, `0^18 1`. -/
theorem ones_18_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 18 18) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 18 false ++ [true]) 2 18
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 18 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 19 19`, by `tail_thresholds_column` of TailFamilies14, `0^19 1`. -/
theorem ones_19_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 19 19) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 19 false ++ [true]) 2 19
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 19 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 20 20`, by `tail_thresholds_column` of TailFamilies14, `0^20 1`. -/
theorem ones_20_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 20 20) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 20 false ++ [true]) 2 20
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 20 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 21 21`, by `tail_thresholds_column` of TailFamilies14, `0^21 1`. -/
theorem ones_21_21 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 21 21) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 21 false ++ [true]) 2 21
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 21 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 22 22`, by `tail_thresholds_column` of TailFamilies14, `0^22 1`. -/
theorem ones_22_22 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 22 22) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 22 false ++ [true]) 2 22
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 22 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 23 23`, by `tail_thresholds_column` of TailFamilies14, `0^23 1`. -/
theorem ones_23_23 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 23 23) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 23 false ++ [true]) 2 23
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 23 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 24 24`, by `tail_thresholds_column` of TailFamilies14, `0^24 1`. -/
theorem ones_24_24 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 24 24) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 24 false ++ [true]) 2 24
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 24 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 25 25`, by `tail_thresholds_column` of TailFamilies14, `0^25 1`. -/
theorem ones_25_25 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 25 25) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 25 false ++ [true]) 2 25
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 25 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- `pairBlock true 26 26`, by `tail_thresholds_column` of TailFamilies14, `0^26 1`. -/
theorem ones_26_26 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock true 26 26) := by
  intro h
  obtain ⟨T, shift, hT⟩ :=
    shift_form (w' := List.replicate 26 false ++ [true]) 2 26
      (by decide) (by decide) (by decide) (by decide +kernel) h
  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))
    ([true], 10) (by decide +kernel) 26 (by decide) 0 T shift fun t ht => by
      rw [evolve_single_center]
      exact hT t ht

/-- The pairs `(a, b)` of `pairBlock true a b` that no exclusion in Lean rules out. -/
def remainingOnes : List (Nat × Nat) := [
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
  (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14),
  (2, 15), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10),
  (4, 11), (4, 12), (4, 13), (4, 14), (4, 16), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 12), (6, 6), (6, 7),
  (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (6, 14), (6, 15), (6, 16), (7, 8), (8, 8), (8, 9), (8, 11),
  (8, 12), (8, 13), (8, 14), (8, 16)]

/-- The pairs `(a, b)` excluded above. -/
def excludedOnes : List (Nat × Nat) := [
  (0, 6), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19),
  (0, 20), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15),
  (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (2, 16), (2, 17), (2, 18),
  (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16),
  (3, 17), (3, 18), (3, 19), (3, 20), (3, 21), (3, 22), (4, 15), (4, 17), (4, 18), (4, 19), (4, 20), (4, 21),
  (5, 10), (5, 11), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (5, 19), (5, 20), (6, 17), (6, 18),
  (6, 19), (7, 7), (7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14), (7, 15), (7, 16), (7, 17), (7, 18), (8, 10),
  (8, 15), (8, 17), (9, 9), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (9, 16), (10, 10), (10, 11),
  (10, 12), (10, 13), (10, 14), (10, 15), (11, 11), (11, 12), (11, 13), (11, 14), (12, 12), (12, 13), (13, 13),
  (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24),
  (25, 25), (26, 26)]

theorem excludedOnes_not : ∀ e ∈ excludedOnes,
    ¬ Rule30StripCertificates.EventuallyWord (pairBlock true e.1 e.2) := by
  intro e he
  simp only [excludedOnes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ones_0_6
  · exact ones_0_8
  · exact ones_0_9
  · exact ones_0_10
  · exact ones_0_11
  · exact ones_0_12
  · exact ones_0_13
  · exact ones_0_14
  · exact ones_0_15
  · exact ones_0_16
  · exact ones_0_17
  · exact ones_0_18
  · exact ones_0_19
  · exact ones_0_20
  · exact ones_0_21
  · exact ones_0_22
  · exact ones_0_23
  · exact ones_0_24
  · exact ones_0_25
  · exact ones_1_9
  · exact ones_1_10
  · exact ones_1_11
  · exact ones_1_12
  · exact ones_1_13
  · exact ones_1_14
  · exact ones_1_15
  · exact ones_1_16
  · exact ones_1_17
  · exact ones_1_18
  · exact ones_1_19
  · exact ones_1_20
  · exact ones_1_21
  · exact ones_1_22
  · exact ones_1_23
  · exact ones_1_24
  · exact ones_2_16
  · exact ones_2_17
  · exact ones_2_18
  · exact ones_2_19
  · exact ones_2_20
  · exact ones_2_21
  · exact ones_2_22
  · exact ones_2_23
  · exact ones_3_9
  · exact ones_3_10
  · exact ones_3_11
  · exact ones_3_12
  · exact ones_3_13
  · exact ones_3_14
  · exact ones_3_15
  · exact ones_3_16
  · exact ones_3_17
  · exact ones_3_18
  · exact ones_3_19
  · exact ones_3_20
  · exact ones_3_21
  · exact ones_3_22
  · exact ones_4_15
  · exact ones_4_17
  · exact ones_4_18
  · exact ones_4_19
  · exact ones_4_20
  · exact ones_4_21
  · exact ones_5_10
  · exact ones_5_11
  · exact ones_5_13
  · exact ones_5_14
  · exact ones_5_15
  · exact ones_5_16
  · exact ones_5_17
  · exact ones_5_18
  · exact ones_5_19
  · exact ones_5_20
  · exact ones_6_17
  · exact ones_6_18
  · exact ones_6_19
  · exact ones_7_7
  · exact ones_7_9
  · exact ones_7_10
  · exact ones_7_11
  · exact ones_7_12
  · exact ones_7_13
  · exact ones_7_14
  · exact ones_7_15
  · exact ones_7_16
  · exact ones_7_17
  · exact ones_7_18
  · exact ones_8_10
  · exact ones_8_15
  · exact ones_8_17
  · exact ones_9_9
  · exact ones_9_10
  · exact ones_9_11
  · exact ones_9_12
  · exact ones_9_13
  · exact ones_9_14
  · exact ones_9_15
  · exact ones_9_16
  · exact ones_10_10
  · exact ones_10_11
  · exact ones_10_12
  · exact ones_10_13
  · exact ones_10_14
  · exact ones_10_15
  · exact ones_11_11
  · exact ones_11_12
  · exact ones_11_13
  · exact ones_11_14
  · exact ones_12_12
  · exact ones_12_13
  · exact ones_13_13
  · exact ones_14_14
  · exact ones_15_15
  · exact ones_16_16
  · exact ones_17_17
  · exact ones_18_18
  · exact ones_19_19
  · exact ones_20_20
  · exact ones_21_21
  · exact ones_22_22
  · exact ones_23_23
  · exact ones_24_24
  · exact ones_25_25
  · exact ones_26_26

/-- Every pair of `SparsePeriods` is remaining or excluded. -/
theorem coverOnes : ∀ a ∈ List.range 27, ∀ b ∈ List.range 27,
    (a ≤ b ∧ 0 < b ∧ (a + b + 2 ≤ 27 ∨ a = b ∧ a + 1 ≤ 27)) →
    (a, b) ∈ remainingOnes ∨ (a, b) ∈ excludedOnes := by
  decide +kernel

/-! ### 0s -/

/-- `pairBlock false 0 8`, by the kit's `Rule30StripCertificateTable.not_eventually_certTable`. -/
theorem zeros_0_8 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 8) := by
  intro h
  refine Rule30StripCertificateTable.not_eventually_certTable (10, 255, 8, 4) (by decide +kernel)
    (ew_of_shift (by decide) ?_)
  exact shift_form (w' := wordOf 10 255) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h

/-- `pairBlock false 0 9`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 9) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 9) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 10`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 10) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 10) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 12`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 12) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 12) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 13`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 13) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 13) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 14`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 14) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 14) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 15`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 15) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 15) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 16`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 16) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 16) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 17`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 17) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 17) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 18`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 18) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 18) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 19`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 19) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 19) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 20`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 20) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 20) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 0 21`, by `WallSets.center_wall_set_block`. -/
theorem zeros_0_21 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 0 21) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 0 21) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 8`, by the kit's `Rule30StripCertificateTable.not_eventually_certTable`. -/
theorem zeros_1_8 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 8) := by
  intro h
  refine Rule30StripCertificateTable.not_eventually_certTable (11, 767, 5, 2) (by decide +kernel)
    (ew_of_shift (by decide) ?_)
  exact shift_form (w' := wordOf 11 767) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h

/-- `pairBlock false 1 9`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 9) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 9) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 10`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 10) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 10) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 12`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 12) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 12) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 13`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 13) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 13) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 14`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 14) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 14) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 15`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 15) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 15) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 16`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 16) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 16) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 17`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 17) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 17) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 18`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 18) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 18) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 19`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 19) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 19) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 1 20`, by `WallSets.center_wall_set_block`. -/
theorem zeros_1_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 1 20) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 1 20) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 9`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 9) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 9) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 10`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 10) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 10) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 12`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 12) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 12) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 13`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 13) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 13) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 14`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 14) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 14) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 15`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 15) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 15) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 16`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 16) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 16) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 17`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 17) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 17) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 18`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 18) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 18) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 2 19`, by `WallSets.center_wall_set_block`. -/
theorem zeros_2_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 2 19) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 2 19) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 9`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 9) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 9) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 10`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 10) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 10) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 12`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 12) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 12) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 13`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 13) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 13) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 14`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 14) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 14) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 15`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 15) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 15) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 16`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 16) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 16) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 17`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 17) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 17) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 3 18`, by `WallSets.center_wall_set_block`. -/
theorem zeros_3_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 3 18) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 3 18) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 4 11`, by `center_not_01111011111111111` of ClassBlocks17Split. -/
theorem zeros_4_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 4 11) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 17 0b01111011111111111) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_01111011111111111 T shift hT

/-- `pairBlock false 4 12`, by `center_not_011110111111111111` of ClassBlocks18Split. -/
theorem zeros_4_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 4 12) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 18 0b011110111111111111) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_011110111111111111 T shift hT

/-- `pairBlock false 4 13`, by `center_not_blocks19Wide` of BitBlocks19Wide. -/
theorem zeros_4_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 4 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 19 0b0111101111111111111) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocks19Wide ((19, 0b0111101111111111111), (8, 34, 1, 300)) (by decide +kernel) T shift hT

/-- `pairBlock false 4 14`, by `center_not_blocksPhases20` of BitPhases20. -/
theorem zeros_4_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 4 14) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 20 0b01111011111111111111) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocksPhases20 ((20, 0b01111011111111111111), 14) (by decide +kernel) T shift hT

/-- `pairBlock false 4 15`, by `center_not_blocks21Mid` of BitBlocks21Mid. -/
theorem zeros_4_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 4 15) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 21 0b011110111111111111111) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_blocks21Mid ((21, 0b011110111111111111111), (7, 30, 0, 300)) (by decide +kernel) T shift hT

/-- `pairBlock false 4 16`, by `center_not_sparseLocalH` of SparseLocalH. -/
theorem zeros_4_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 4 16) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 22 0b0111101111111111111111) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalH ((22, 0b0111101111111111111111), 7) (by decide +kernel) T shift hT

/-- `pairBlock false 4 17`, by `center_not_sparseLocalI` of SparseLocalI. -/
theorem zeros_4_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 4 17) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 23 0b01111011111111111111111) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalI ((23, 0b01111011111111111111111), 7) (by decide +kernel) T shift hT

/-- `pairBlock false 5 9`, by `WallSets.center_wall_set_block`. -/
theorem zeros_5_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 5 9) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 5 9) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 5 10`, by `WallSets.center_wall_set_block`. -/
theorem zeros_5_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 5 10) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 5 10) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 5 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_5_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 5 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 5 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 5 12`, by `WallSets.center_wall_set_block`. -/
theorem zeros_5_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 5 12) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 5 12) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 5 13`, by `WallSets.center_wall_set_block`. -/
theorem zeros_5_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 5 13) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 5 13) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 5 14`, by `WallSets.center_wall_set_block`. -/
theorem zeros_5_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 5 14) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 5 14) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 5 15`, by `WallSets.center_wall_set_block`. -/
theorem zeros_5_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 5 15) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 5 15) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 5 16`, by `WallSets.center_wall_set_block`. -/
theorem zeros_5_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 5 16) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 5 16) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 7 7`, by the kit's `Rule30StripCertificates.not_eventually_01111111`. -/
theorem zeros_7_7 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 7 7) := by
  intro h
  refine Rule30StripCertificates.not_eventually_01111111 (ew_of_shift (by decide) ?_)
  exact shift_form (w' := [false, true, true, true, true, true, true, true]) 2 0
    (by decide) (by decide) (by decide) (by decide +kernel) h

/-- `pairBlock false 7 9`, by `WallSets.center_wall_set_block`. -/
theorem zeros_7_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 7 9) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 7 9) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 7 10`, by `WallSets.center_wall_set_block`. -/
theorem zeros_7_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 7 10) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 7 10) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 7 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_7_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 7 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 7 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 7 12`, by `WallSets.center_wall_set_block`. -/
theorem zeros_7_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 7 12) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 7 12) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 7 13`, by `WallSets.center_wall_set_block`. -/
theorem zeros_7_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 7 13) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 7 13) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 7 14`, by `WallSets.center_wall_set_block`. -/
theorem zeros_7_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 7 14) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 7 14) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 8 13`, by `center_not_sparseLocalI` of SparseLocalI. -/
theorem zeros_8_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 8 13) := by
  intro h
  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf 23 0b01111111101111111111111) 1 0
    (by decide) (by decide) (by decide) (by decide +kernel) h
  rw [Rule30StripCertificateTable.wordOf_length] at hT
  exact center_not_sparseLocalI ((23, 0b01111111101111111111111), 8) (by decide +kernel) T shift hT

/-- `pairBlock false 9 9`, by `WallSets.center_wall_set_block`. -/
theorem zeros_9_9 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 9 9) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 9 9) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 9 10`, by `WallSets.center_wall_set_block`. -/
theorem zeros_9_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 9 10) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 9 10) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 9 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_9_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 9 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 9 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 9 12`, by `WallSets.center_wall_set_block`. -/
theorem zeros_9_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 9 12) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 9 12) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 10 10`, by `WallSets.center_wall_set_block`. -/
theorem zeros_10_10 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 10 10) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 10 10) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 10 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_10_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 10 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 10 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 11 11`, by `WallSets.center_wall_set_block`. -/
theorem zeros_11_11 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 11 11) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 11 11) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 12 12`, by `WallSets.center_wall_set_block`. -/
theorem zeros_12_12 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 12 12) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 12 12) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 13 13`, by `WallSets.center_wall_set_block`. -/
theorem zeros_13_13 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 13 13) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 13 13) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 14 14`, by `WallSets.center_wall_set_block`. -/
theorem zeros_14_14 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 14 14) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 14 14) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 15 15`, by `WallSets.center_wall_set_block`. -/
theorem zeros_15_15 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 15 15) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 15 15) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 16 16`, by `WallSets.center_wall_set_block`. -/
theorem zeros_16_16 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 16 16) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 16 16) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 17 17`, by `WallSets.center_wall_set_block`. -/
theorem zeros_17_17 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 17 17) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 17 17) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 18 18`, by `WallSets.center_wall_set_block`. -/
theorem zeros_18_18 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 18 18) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 18 18) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 19 19`, by `WallSets.center_wall_set_block`. -/
theorem zeros_19_19 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 19 19) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 19 19) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 20 20`, by `WallSets.center_wall_set_block`. -/
theorem zeros_20_20 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 20 20) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 20 20) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 21 21`, by `WallSets.center_wall_set_block`. -/
theorem zeros_21_21 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 21 21) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 21 21) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- `pairBlock false 22 22`, by `WallSets.center_wall_set_block`. -/
theorem zeros_22_22 : ¬ Rule30StripCertificates.EventuallyWord (pairBlock false 22 22) := by
  intro h
  obtain ⟨T, hT⟩ := h
  exact center_wall_set_block T (pairBlock false 22 22) (by decide +kernel) fun t ht => by
    rw [center_eq_cell, hT t ht]
    rfl

/-- The pairs `(a, b)` of `pairBlock false a b` that no exclusion in Lean rules out. -/
def remainingZeros : List (Nat × Nat) := [
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
  (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 4),
  (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 5), (5, 6), (5, 7), (5, 8), (6, 6), (6, 7), (6, 8), (6, 9),
  (6, 10), (6, 11), (6, 12), (6, 13), (6, 14), (6, 15), (7, 8), (8, 8), (8, 9), (8, 10), (8, 11), (8, 12)]

/-- The pairs `(a, b)` excluded above. -/
def excludedZeros : List (Nat × Nat) := [
  (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19), (0, 20),
  (0, 21), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19),
  (1, 20), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (2, 16), (2, 17), (2, 18), (2, 19), (3, 9),
  (3, 10), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16), (3, 17), (3, 18), (4, 11), (4, 12), (4, 13),
  (4, 14), (4, 15), (4, 16), (4, 17), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (7, 7),
  (7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14), (8, 13), (9, 9), (9, 10), (9, 11), (9, 12), (10, 10),
  (10, 11), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20),
  (21, 21), (22, 22)]

theorem excludedZeros_not : ∀ e ∈ excludedZeros,
    ¬ Rule30StripCertificates.EventuallyWord (pairBlock false e.1 e.2) := by
  intro e he
  simp only [excludedZeros, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zeros_0_8
  · exact zeros_0_9
  · exact zeros_0_10
  · exact zeros_0_11
  · exact zeros_0_12
  · exact zeros_0_13
  · exact zeros_0_14
  · exact zeros_0_15
  · exact zeros_0_16
  · exact zeros_0_17
  · exact zeros_0_18
  · exact zeros_0_19
  · exact zeros_0_20
  · exact zeros_0_21
  · exact zeros_1_8
  · exact zeros_1_9
  · exact zeros_1_10
  · exact zeros_1_11
  · exact zeros_1_12
  · exact zeros_1_13
  · exact zeros_1_14
  · exact zeros_1_15
  · exact zeros_1_16
  · exact zeros_1_17
  · exact zeros_1_18
  · exact zeros_1_19
  · exact zeros_1_20
  · exact zeros_2_9
  · exact zeros_2_10
  · exact zeros_2_11
  · exact zeros_2_12
  · exact zeros_2_13
  · exact zeros_2_14
  · exact zeros_2_15
  · exact zeros_2_16
  · exact zeros_2_17
  · exact zeros_2_18
  · exact zeros_2_19
  · exact zeros_3_9
  · exact zeros_3_10
  · exact zeros_3_11
  · exact zeros_3_12
  · exact zeros_3_13
  · exact zeros_3_14
  · exact zeros_3_15
  · exact zeros_3_16
  · exact zeros_3_17
  · exact zeros_3_18
  · exact zeros_4_11
  · exact zeros_4_12
  · exact zeros_4_13
  · exact zeros_4_14
  · exact zeros_4_15
  · exact zeros_4_16
  · exact zeros_4_17
  · exact zeros_5_9
  · exact zeros_5_10
  · exact zeros_5_11
  · exact zeros_5_12
  · exact zeros_5_13
  · exact zeros_5_14
  · exact zeros_5_15
  · exact zeros_5_16
  · exact zeros_7_7
  · exact zeros_7_9
  · exact zeros_7_10
  · exact zeros_7_11
  · exact zeros_7_12
  · exact zeros_7_13
  · exact zeros_7_14
  · exact zeros_8_13
  · exact zeros_9_9
  · exact zeros_9_10
  · exact zeros_9_11
  · exact zeros_9_12
  · exact zeros_10_10
  · exact zeros_10_11
  · exact zeros_11_11
  · exact zeros_12_12
  · exact zeros_13_13
  · exact zeros_14_14
  · exact zeros_15_15
  · exact zeros_16_16
  · exact zeros_17_17
  · exact zeros_18_18
  · exact zeros_19_19
  · exact zeros_20_20
  · exact zeros_21_21
  · exact zeros_22_22

/-- Every pair of `SparsePeriods` is remaining or excluded. -/
theorem coverZeros : ∀ a ∈ List.range 23, ∀ b ∈ List.range 23,
    (a ≤ b ∧ 0 < b ∧ (a + b + 2 ≤ 23 ∨ a = b ∧ a + 1 ≤ 23)) →
    (a, b) ∈ remainingZeros ∨ (a, b) ∈ excludedZeros := by
  decide +kernel

/-- **At most two 1s in a period.** If the center column repeats with period `P > 0` from `T` on and reads 1 at most
twice in a period, it is eventually `pairBlock true a b`, that is `1 0^a 1 0^b` repeated, for a pair `(a, b)` of
`remainingOnes`, with `a + b + 2 = P`, or `a = b` and `a + 1 = P`. -/
theorem center_sparse_ones (T P : Nat) (hP : 0 < P)
    (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t)
    (hfew : (List.range P).countP (fun r => Rule30Prize.center (T + r)) ≤ 2) :
    ∃ a b, (a, b) ∈ remainingOnes ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧
      Rule30StripCertificates.EventuallyWord (pairBlock true a b) := by
  obtain ⟨hle, a, b, hab, hb, hP', hw⟩ := center_few_ones T P hP hper hfew
  refine ⟨a, b, ?_, hP', hw⟩
  rcases coverOnes a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega)) ⟨hab, hb, by omega⟩ with
    h | h
  · exact h
  · exact absurd hw (excludedOnes_not (a, b) h)

/-- **At most two 0s in a period.** The same with `pairBlock false a b`, `0 1^a 0 1^b` repeated, for a pair of
`remainingZeros`. -/
theorem center_sparse_zeros (T P : Nat) (hP : 0 < P)
    (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t)
    (hfew : (List.range P).countP (fun r => !Rule30Prize.center (T + r)) ≤ 2) :
    ∃ a b, (a, b) ∈ remainingZeros ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧
      Rule30StripCertificates.EventuallyWord (pairBlock false a b) := by
  obtain ⟨hle, a, b, hab, hb, hP', hw⟩ := center_few_zeros T P hP hper hfew
  refine ⟨a, b, ?_, hP', hw⟩
  rcases coverZeros a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega)) ⟨hab, hb, by omega⟩ with
    h | h
  · exact h
  · exact absurd hw (excludedZeros_not (a, b) h)

end SparseRemaining

end Rule30Open
