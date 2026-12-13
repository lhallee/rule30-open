module

public import Rule30Open.Foundations.PairWhiteDensity
public import Rule30Open.Foundations.Evolve

/-!
# An orbit with white density three tenths in two adjacent columns

The repeating row `110100111100010` moves three cells to the left at each
step (`shift`). Its first two columns have exactly `3 * n / 5` white cells
through the first `n` rows, with integer division (`pair_count`). Any uniform
lower bound on pair density is at most three tenths (`pair_ceiling`).

The natural-language argument is `PairWhiteOrbit.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open.PairWhiteOrbit

open PairWhiteDensity

/-- The word starts at position zero and repeats in both directions. -/
def row (x : Int) : Bool :=
  match (x % 15).toNat with
  | 0 | 1 | 3 | 6 | 7 | 8 | 9 | 13 => true
  | _ => false

private theorem residue (x y : Int) (h : x % 15 = y % 15) : row x = row y := by
  unfold row
  rw [h]

/-- One update shifts the word left by three cells. -/
theorem shift (x : Int) : rule30 (row (x - 1)) (row x) (row (x + 1)) = row (x + 3) := by
  have table : ∀ i : Fin 15, let y := (i.val : Int)
      rule30 (row (y - 1)) (row y) (row (y + 1)) = row (y + 3) := by decide
  let i : Fin 15 := ⟨(x % 15).toNat, by omega⟩
  have hi : (i.val : Int) = x % 15 := by dsimp [i]; omega
  rw [residue (x - 1) (i.val - 1 : Int) (by omega),
      residue x (i.val : Int) (by omega),
      residue (x + 1) (i.val + 1 : Int) (by omega),
      residue (x + 3) (i.val + 3 : Int) (by omega)]
  exact table i

theorem orbit (t : Nat) (x : Int) : evolve row t x = row (x + 3 * (t : Int)) := by
  induction t generalizing x with
  | zero => simp [evolve]
  | succ t ih =>
    simp only [evolve, ih]
    rw [show x - 1 + 3 * (t : Int) = x + 3 * t - 1 by omega,
        show x + 1 + 3 * (t : Int) = x + 3 * t + 1 by omega, shift]
    congr 1
    omega

theorem period (t : Nat) : evolve row (t + 5) = evolve row t := by
  funext x
  rw [orbit, orbit]
  apply residue
  omega

/-- At times congruent to zero or two both cells are black.
At the other three times exactly one cell is white. -/
private theorem increment (t : Nat) :
    wh (evolve row t 0) + wh (evolve row t (0 + 1)) =
      (3 * (t + 1)) / 5 - (3 * t) / 5 := by
  rw [orbit, orbit]
  rw [residue (0 + 3 * (t : Int)) (3 * ((t % 5 : Nat) : Int)) (by omega),
      residue (0 + 1 + 3 * (t : Int)) (1 + 3 * ((t % 5 : Nat) : Int)) (by omega)]
  have h : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> rw [h] <;> simp [wh, row] <;> omega

/-- Exact white count in columns zero and one for every prefix of time. -/
theorem pair_count (n : Nat) : pairW (evolve row) 0 n = 3 * n / 5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairW, ih, Nat.add_assoc, increment]
    omega

/-- There are three white cells out of ten per complete period. -/
theorem pair_periods (k : Nat) : pairW (evolve row) 0 (5 * k) = 3 * k := by
  rw [pair_count]
  omega

/-- Any rational lower bound on the white density of every pair, even
with a fixed additive slack in the count, has numerator at most three
tenths of the denominator. -/
theorem pair_ceiling {p q C : Nat}
    (bound : ∀ (init : Int → Bool) (a : Int) (n : Nat),
      p * (2 * n) ≤ q * pairW (evolve init) a n + C) :
    10 * p ≤ 3 * q := by
  have h := bound row 0 (5 * (C + 1))
  rw [pair_periods] at h
  have lhs : p * (2 * (5 * (C + 1))) = (10 * p) * (C + 1) := by
    rw [show 10 = 2 * 5 by rfl]
    ac_rfl
  have rhs : q * (3 * (C + 1)) = (3 * q) * (C + 1) := by ac_rfl
  rw [lhs, rhs] at h
  by_cases hle : 10 * p ≤ 3 * q
  · exact hle
  · have hlt : 3 * q + 1 ≤ 10 * p := by omega
    have scaled := Nat.mul_le_mul_right (C + 1) hlt
    rw [Nat.add_mul, Nat.one_mul] at scaled
    omega

end Rule30Open.PairWhiteOrbit
