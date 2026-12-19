module

public import Rule30Open.Foundations.PairWhiteDensity

/-!
# Two adjacent columns of an orbit can be only 3/10 white

The row `q = (100010110100111)^∞`, of period 15, satisfies `step q = q (· + 3)`: Rule 30 moves it
three cells (`q15_step`). So `f t p = q (p + 3 t)` is an orbit (`orbit_isOrbit`), and column `j` of it
reads the cells `q (j + 3 t)`, which run through the five cells `≡ j (mod 3)` of a period. The
columns `0, 1` read `1, 0, 1, 1, 1` and `0, 1, 1, 0, 1` (black is `1`): three white cells in every
ten, so exactly `3 n` white cells at the times `0 .. 5 n - 1` (`pair_three_tenths`).

So the least lower white density of two adjacent columns over all orbits, which
`PairWhiteDensity.pair_white` bounds below by `5/18`, is at most `3/10`
(`pair_density_le_three_tenths`).

The natural-language argument is `PairThreeTenths.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open
namespace PairThreeTenths

open Ruliology.CellularAutomata.Rule30Jen
open PairWhiteDensity (wh step IsOrbit pairW)

/-- One period of the row, cells `0 .. 14` (`true` is black). -/
def word : List Bool :=
  [true, false, false, false, true, false, true, true, false, true, false, false, true, true, true]

/-- The row `(100010110100111)^∞`. -/
def q15 (p : Int) : Bool := word.getD (p % 15).toNat false

/-- **Rule 30 moves the row three cells**: `step q15 p = q15 (p + 3)`. -/
theorem q15_step (p : Int) : step q15 p = q15 (p + 3) := by
  have h : p % 15 = 0 ∨ p % 15 = 1 ∨ p % 15 = 2 ∨ p % 15 = 3 ∨ p % 15 = 4 ∨ p % 15 = 5 ∨
      p % 15 = 6 ∨ p % 15 = 7 ∨ p % 15 = 8 ∨ p % 15 = 9 ∨ p % 15 = 10 ∨ p % 15 = 11 ∨
      p % 15 = 12 ∨ p % 15 = 13 ∨ p % 15 = 14 := by omega
  have e1 : (p - 1) % 15 = (p % 15 + 14) % 15 := by omega
  have e2 : (p + 1) % 15 = (p % 15 + 1) % 15 := by omega
  have e3 : (p + 3) % 15 = (p % 15 + 3) % 15 := by omega
  simp only [step, q15, e1, e2, e3]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- The orbit of the row: `orbit t p = q15 (p + 3 t)`. -/
def orbit (t : Nat) (p : Int) : Bool := q15 (p + 3 * (t : Int))

/-- **It is an orbit of Rule 30.** -/
theorem orbit_isOrbit : IsOrbit orbit := by
  intro t
  funext p
  show q15 (p + 3 * ((t + 1 : Nat) : Int)) = step (orbit t) p
  have h := q15_step (p + 3 * (t : Int))
  have e : p + 3 * ((t + 1 : Nat) : Int) = p + 3 * (t : Int) + 3 := by omega
  rw [e, ← h]
  simp only [step, orbit]
  have e1 : p - 1 + 3 * (t : Int) = p + 3 * (t : Int) - 1 := by omega
  have e2 : p + 1 + 3 * (t : Int) = p + 3 * (t : Int) + 1 := by omega
  rw [e1, e2]

/-- The cells of the row repeat with period 15. -/
theorem q15_periodic (p : Int) (n : Nat) : q15 (p + 15 * (n : Int)) = q15 p := by
  have e : (p + 15 * (n : Int)) % 15 = p % 15 := by omega
  simp only [q15, e]

/-- Five consecutive times of the columns `0, 1`: three white cells. -/
theorem block (n : Nat) :
    wh (orbit (5 * n) 0) + wh (orbit (5 * n) (0 + 1)) +
    wh (orbit (5 * n + 1) 0) + wh (orbit (5 * n + 1) (0 + 1)) +
    wh (orbit (5 * n + 2) 0) + wh (orbit (5 * n + 2) (0 + 1)) +
    wh (orbit (5 * n + 3) 0) + wh (orbit (5 * n + 3) (0 + 1)) +
    wh (orbit (5 * n + 4) 0) + wh (orbit (5 * n + 4) (0 + 1)) = 3 := by
  simp only [orbit]
  have r : ∀ k : Nat, ∀ c : Int, k < 5 →
      q15 (c + 3 * ((5 * n + k : Nat) : Int)) = q15 (c + 3 * (k : Int)) := by
    intro k c _
    have e : c + 3 * ((5 * n + k : Nat) : Int) = c + 3 * (k : Int) + 15 * (n : Int) := by omega
    rw [e, q15_periodic]
  have r0 : ∀ c : Int, q15 (c + 3 * ((5 * n : Nat) : Int)) = q15 (c + 3 * ((0 : Nat) : Int)) := by
    intro c
    have e : c + 3 * ((5 * n : Nat) : Int) = c + 3 * ((0 : Nat) : Int) + 15 * (n : Int) := by omega
    rw [e, q15_periodic]
  rw [r0 0, r0 (0 + 1), r 1 0 (by omega), r 1 (0 + 1) (by omega), r 2 0 (by omega),
    r 2 (0 + 1) (by omega), r 3 0 (by omega), r 3 (0 + 1) (by omega), r 4 0 (by omega),
    r 4 (0 + 1) (by omega)]
  decide

/-- **The columns `0, 1` of the orbit of `(100010110100111)^∞` have exactly `3 n` white cells at the
times `0 .. 5 n - 1`**, white density `3/10`. -/
theorem pair_three_tenths : ∀ n, pairW orbit 0 (5 * n) = 3 * n
  | 0 => rfl
  | n + 1 => by
    have ih := pair_three_tenths n
    have hb := block n
    have e : 5 * (n + 1) = 5 * n + 4 + 1 := by omega
    rw [e]
    simp only [pairW]
    omega

/-- **The least lower white density of two adjacent columns over all orbits is at most 3/10**: some
orbit has two adjacent columns with exactly `3 n` white cells among their `10 n` cells at the times
`0 .. 5 n - 1`, for every `n`. -/
theorem pair_density_le_three_tenths :
    ∃ f : Nat → Int → Bool, IsOrbit f ∧ ∀ n, pairW f 0 (5 * n) = 3 * n :=
  ⟨orbit, orbit_isOrbit, pair_three_tenths⟩

end PairThreeTenths
end Rule30Open
