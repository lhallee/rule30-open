module

public import Rule30Open.Columns.SparseGaps

/-!
# A period of 28 or more holds at least three 1s

If a column of the orbit of a row with a leftmost 1 repeats with period `P ≥ 28` from some time on, a period holds at
least three 1s (`three_ones`); for the center column, `center_three_ones`. The theorem and its method, a window of 12
cells carried across four gaps between 1s, are from skryl/rule30, which states it for every column of every row with a
leftmost 1 (`Rule30.Center.Two.at_least_three` in `Rule30/CenterTwo.lean`) and for the center column; this proof is
written separately, on rule30-open's bit-game image (`SparseGaps`).

The certificate (`certificate`, decided in the kernel): with windows of 12 cells, gaps of 18 steps or more merged into
one class, and any two consecutive gaps together at least 26 steps, four levels of gap sets fix the first window cell
after the last 1. So if column `k` reads 1 at `x 0 < ⋯ < x 4`, 0 strictly between consecutive ones, and
`x (i + 2) - x i ≥ 28`, then at every later time `t` with 0s strictly between `x 4` and `t`, cell `k + 1` reads 1
exactly when `t - x 4 - 1 ≥ min (x 4 - x 3 - 1) 2` (`after_four`).

A column with period `P ≥ 28` and at most two 1s in a period has such chains before every late time, so column `k + 1`
then repeats with period `P` too, and Jen's theorem (`adjacent_columns`) excludes the pair; with no 1 at all the column
is constant (`no_constant_column`).

The natural-language argument is `SparseOnes.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

namespace SparseOnes

open Ruliology.CellularAutomata SparseGaps

/-- The first window cell after a chain of 1s whose last gap has class `h`, `i` steps of 0 after its last 1: it is 1
from step `min h 2` on. -/
def want (h i : Nat) : Bool := decide (min h 2 ≤ i)

set_option maxHeartbeats 0 in
/-- **The certificate**: windows of 12 cells, gap classes `0, …, 18` (class 18 for every gap of 18 steps or more),
consecutive gaps together at least 26 steps, four levels, closures within 64 rounds. -/
theorem certificate : check true 12 26 18 64 4 (fun _ _ => true) want = true := by decide +kernel

/-- **The first cell after four gaps.** If column `k` reads 1 at `x 0 < ⋯ < x 4`, 0 strictly between consecutive ones,
with `x (i + 2) - x i ≥ 28`, then at every time `t > x 4` with 0s strictly between `x 4` and `t`, cell `k + 1` reads 1
exactly when `t - x 4 - 1 ≥ min (x 4 - x 3 - 1) 2`. -/
theorem after_four (init : Int → Bool) (k : Int) (x : Nat → Nat) (hx : Chain init k true 26 4 x) (t : Nat)
    (ht : x 4 < t) (hmid : ∀ s, x 4 < s → s < t → evolve init s k = false) :
    evolve init t (k + 1) = decide (min (x 4 - x 3 - 1) 2 ≤ t - x 4 - 1) := by
  rw [final_sound init k 12 (by decide) true 26 18 64 4 _ want certificate (by decide) x hx t ht hmid rfl]
  unfold want
  rw [show (4 : Nat) - 1 = 3 from rfl, decide_eq_decide]
  omega

/-- **Three 1s.** In the orbit of a row with a leftmost 1, a column that repeats with period `P ≥ 28` from time `T` on
reads 1 at least three times in `T, …, T + P - 1`. -/
theorem three_ones (init : Int → Bool) (m : Int) (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false)
    (k : Int) (T P : Nat) (hP : 28 ≤ P) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k) :
    3 ≤ (List.range P).countP (fun r => evolve init (T + r) k) := by
  rw [countP_true]
  refine Nat.le_of_not_lt fun hlt => ?_
  rcases Nat.eq_zero_or_pos (count init k true T P) with h0 | hpos
  · exact no_constant_column init m hm hz k T false (never_of_zero true hper (by omega) h0)
  · have hrep := first_repeats init k 12 (by decide) true 26 18 64 4 want certificate (by decide) T P (by omega) hper
      (rare_everywhere true hper hpos) (rare_sparse true hper (by omega))
    exact adjacent_columns init m hm hz k (T + (4 + 1) * P) P (by omega) (fun t ht => hper t (by omega)) hrep

/-- Official form: if the center column repeats with period `P ≥ 28` from time `T` on, a period holds at least three
1s. -/
theorem center_three_ones (T P : Nat) (hP : 28 ≤ P)
    (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t) :
    3 ≤ (List.range P).countP (fun r => Rule30Prize.center (T + r)) := by
  have h := three_ones single 0 rfl (fun x hx => decide_eq_false (by omega)) 0 T P hP fun t ht => by
    rw [evolve_single_center, evolve_single_center]
    exact hper t ht
  have e : (fun r => evolve single (T + r) 0) = fun r => Rule30Prize.center (T + r) :=
    funext fun r => evolve_single_center (T + r)
  rwa [e] at h

end SparseOnes

end Rule30Open
