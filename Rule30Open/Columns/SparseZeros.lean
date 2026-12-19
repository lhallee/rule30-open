module

public import Rule30Open.Columns.SparseGaps

/-!
# A period of 24 or more holds at least three 0s

If a column of the orbit of a row with a leftmost 1 repeats with period `P ≥ 24` from some time on, a period holds at
least three 0s (`three_zeros`); for the center column, `center_three_zeros`. The theorem and its method are from
skryl/rule30, which states it for every column of every row with a leftmost 1 (`Rule30.Center.Zeros.weight_bound` with
`k = 0`, in `Rule30/CenterZeros.lean`) and for the center column: a window of 7 cells carried across the 23 steps before
a 0 fixes the cell beside the column at that 0 when those steps hold at most one other 0, and with left permutivity this
contradicts a fact of Jen's type, that the column on its left fails to repeat at arbitrarily late times. This proof is
written separately, on rule30-open's bit-game image (`SparseGaps`).

The certificate (`certificate`, decided in the kernel): with windows of 7 cells, gaps of 23 steps or more merged into
one class, and two consecutive gaps between 0s together at least 22 steps, one level of gap sets fixes the window cell
beside the column after two 0s. So if column `k` reads 0 at `d < e`, and 1 strictly between `d` and `e` and strictly
between `e` and a time `t ≥ d + 24`, then cell `k + 1` at `t` reads 1 exactly when `t - e - 1` is even and at most 6
(`after_two`).

A column with period `P ≥ 24` and at most two 0s in a period has such triples at every late 0, so cell `k + 1` repeats
with period `P` at the 0s of column `k`. Column `k - 1` is `c(t + 1, k) xor (c(t, k) or c(t, k + 1))`, which then
repeats with period `P` too, and Jen's theorem (`adjacent_columns`) excludes columns `k - 1` and `k`; with no 0 at all
the column is constant (`no_constant_column`).

The natural-language argument is `SparseZeros.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

namespace SparseZeros

open Ruliology.CellularAutomata SparseGaps

/-- The window cell beside the column at a 0, `i` steps of 1 after the 0 before it: 1 exactly when `i` is even and at
most 6. -/
def want (_ i : Nat) : Bool := decide (i % 2 = 0 ∧ i ≤ 6)

set_option maxHeartbeats 0 in
/-- **The certificate**: windows of 7 cells, gap classes `0, …, 23` (class 23 for every gap of 23 steps or more),
consecutive gaps together at least 22 steps, one level, closures within 64 rounds; checked where the classes of the
last two gaps fit. -/
theorem certificate : check false 7 22 23 64 1 (compat 22 23) want = true := by decide +kernel

/-- **The cell beside the column after two 0s.** If column `k` reads 0 at `d < e`, and 1 strictly between `d` and `e`
and strictly between `e` and a time `t ≥ d + 24`, then cell `k + 1` at `t` reads 1 exactly when `t - e - 1` is even and
at most 6. -/
theorem after_two (init : Int → Bool) (k : Int) (d e t : Nat) (hde : d < e) (het : e < t) (hfar : d + 24 ≤ t)
    (hd : evolve init d k = false) (he : evolve init e k = false)
    (hmid1 : ∀ s, d < s → s < e → evolve init s k = true) (hmid2 : ∀ s, e < s → s < t → evolve init s k = true) :
    evolve init t (k + 1) = decide ((t - e - 1) % 2 = 0 ∧ t - e - 1 ≤ 6) := by
  let x : Nat → Nat := fun i => if i = 0 then d else e
  have hx : Chain init k false 22 1 x :=
    { rare := fun i hi => by
        rcases Nat.lt_or_eq_of_le hi with h | h
        · rw [show i = 0 by omega]; exact hd
        · rw [h]; exact he
      lt := fun i hi => by rw [show i = 0 by omega]; exact hde
      mid := fun i hi s h1 h2 => by
        rw [show i = 0 by omega] at h1 h2
        exact hmid1 s h1 h2
      sum := fun i hi => absurd hi (by omega) }
  have hfit : compat 22 23 (min (x 1 - x (1 - 1) - 1) 23) (min (t - x 1 - 1) 23) = true :=
    compat_of_sum (show 22 ≤ e - d - 1 + (t - e - 1) by omega)
  rw [final_sound init k 7 (by decide) false 22 23 64 1 _ want certificate (by decide) x hx t het hmid2 hfit]
  unfold want
  rw [decide_eq_decide]
  show min (t - e - 1) 23 % 2 = 0 ∧ min (t - e - 1) 23 ≤ 6 ↔ (t - e - 1) % 2 = 0 ∧ t - e - 1 ≤ 6
  omega

/-- **Three 0s.** In the orbit of a row with a leftmost 1, a column that repeats with period `P ≥ 24` from time `T` on
reads 0 at least three times in `T, …, T + P - 1`. -/
theorem three_zeros (init : Int → Bool) (m : Int) (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false)
    (k : Int) (T P : Nat) (hP : 24 ≤ P) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k) :
    3 ≤ (List.range P).countP (fun r => !evolve init (T + r) k) := by
  rw [countP_false]
  refine Nat.le_of_not_lt fun hlt => ?_
  rcases Nat.eq_zero_or_pos (count init k false T P) with h0 | hpos
  · exact no_constant_column init m hm hz k T true (never_of_zero false hper (by omega) h0)
  · have hrep := first_repeats_rare init k 7 (by decide) false 22 23 64 1 want certificate (by decide) T P (by omega)
      hper (rare_everywhere false hper hpos) (rare_sparse false hper (by omega))
    refine adjacent_columns init m hm hz (k - 1) (T + (1 + 1) * P) P (by omega) (fun t ht => ?_) (fun t ht => ?_)
    · rw [left_cell init (t + P) k, left_cell init t k, show t + P + 1 = t + 1 + P by omega,
        hper (t + 1) (by omega), hper t (by omega)]
      cases hv : evolve init t k
      · rw [hrep t ht hv]
      · rfl
    · rw [show k - 1 + 1 = k by omega]
      exact hper t (by omega)

/-- Official form: if the center column repeats with period `P ≥ 24` from time `T` on, a period holds at least three
0s. -/
theorem center_three_zeros (T P : Nat) (hP : 24 ≤ P)
    (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t) :
    3 ≤ (List.range P).countP (fun r => !Rule30Prize.center (T + r)) := by
  have h := three_zeros single 0 rfl (fun x hx => decide_eq_false (by omega)) 0 T P hP fun t ht => by
    rw [evolve_single_center, evolve_single_center]
    exact hper t ht
  have e : (fun r => !evolve single (T + r) 0) = fun r => !Rule30Prize.center (T + r) :=
    funext fun r => by rw [evolve_single_center (T + r)]
  rwa [e] at h

end SparseZeros

end Rule30Open
