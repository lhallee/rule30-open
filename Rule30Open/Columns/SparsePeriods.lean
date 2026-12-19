module

public import Rule30Open.Columns.SparseOnes
public import Rule30Open.Columns.SparseZeros

/-!
# Columns with at most two 1s, or two 0s, in a period

A column that repeats with period `P` from time `T` on, and reads a value `v` once or twice in `T, …, T + P - 1`,
repeats from some time on the block `v (!v)^a v (!v)^b` (`pairBlock`) with `a ≤ b`: with two `v` in a period the block
is one period, `a + b + 2 = P`; with one, it is `v (!v)^a` written twice, `a = b` and `a + 1 = P` (`reduce`).

In the orbit of a row with a leftmost 1 a column is never constant (`no_constant_column`), and a period of 28 or more
holds three 1s (`SparseOnes.three_ones`), a period of 24 or more three 0s (`SparseZeros.three_zeros`). So a column
with at most two 1s in a period `P` has `P ≤ 27` and repeats `pairBlock true a b` with `b > 0` from some time on
(`few_ones`), and a column with at most two 0s in a period has `P ≤ 23` and repeats `pairBlock false a b` with `b > 0`
(`few_zeros`). For the center column, in the kit's `EventuallyWord` form: `center_few_ones` and `center_few_zeros`.
Either way the column repeats one of finitely many blocks: 195 for 1s and 143 for 0s
(`computations/sparse_gaps.py --blocks`).

The natural-language argument is `SparsePeriods.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

namespace SparsePeriods

open Ruliology.CellularAutomata SparseGaps

/-! ### The blocks -/

/-- The block `v (!v)^a v (!v)^b`. -/
def pairBlock (v : Bool) (a b : Nat) : List Bool :=
  v :: (List.replicate a (!v) ++ v :: List.replicate b (!v))

theorem pairBlock_length (v : Bool) (a b : Nat) : (pairBlock v a b).length = a + b + 2 := by
  simp [pairBlock]; omega

/-- The letters of the block: `v` at `0` and at `a + 1`, `!v` elsewhere. -/
theorem pairBlock_getD (v : Bool) (a b r : Nat) (hr : r < a + b + 2) :
    (pairBlock v a b).getD r false = if r = 0 ∨ r = a + 1 then v else !v := by
  unfold pairBlock
  rw [List.getD_eq_getElem?_getD]
  rcases r with _ | s
  · simp
  · rw [List.getElem?_cons_succ]
    rcases Nat.lt_trichotomy s a with h | h | h
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left h,
        ite_eq_right (by omega)]
      rfl
    · subst h
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self, List.getElem?_cons_zero,
        ite_eq_left (by omega)]
      rfl
    · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        show s - a = (s - a - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_replicate,
        ite_eq_left (by omega), ite_eq_right (by omega)]
      rfl

/-! ### Repeating a block -/

/-- Column `k` repeats the block `w` from time `t0` on, with the first letter of `w` at `t0`. -/
def Repeats (init : Int → Bool) (k : Int) (w : List Bool) (t0 : Nat) : Prop :=
  ∀ t, t0 ≤ t → evolve init t k = w.getD ((t - t0) % w.length) false

/-- A column with period `w.length` from `t0` on that reads `w` on `t0, …, t0 + w.length - 1` repeats `w` from `t0`. -/
theorem repeats_of_window (init : Int → Bool) (k : Int) (w : List Bool) (t0 : Nat) (hw : 0 < w.length)
    (hper : ∀ t, t0 ≤ t → evolve init (t + w.length) k = evolve init t k)
    (hwin : ∀ r, r < w.length → evolve init (t0 + r) k = w.getD r false) : Repeats init k w t0 := by
  intro t ht
  have e : t = t0 + (t - t0) % w.length + (t - t0) / w.length * w.length := by
    have := Nat.mod_add_div (t - t0) w.length
    rw [Nat.mul_comm] at this
    omega
  have h1 := per_iter hper ((t - t0) / w.length) (t0 + (t - t0) % w.length) (by omega)
  rw [← e] at h1
  rw [h1]
  exact hwin _ (Nat.mod_lt _ hw)

/-- The repeated block in the kit's form for the center column. -/
theorem eventuallyWord_of_repeats (w : List Bool) (t0 : Nat) (h : Repeats single 0 w t0) :
    Rule30StripCertificates.EventuallyWord w :=
  ⟨t0, fun t ht => by rw [← congrFun (evolve_single_eq_cell t) 0]; exact h t ht⟩

/-- The block `v v` repeated is the constant column `v`. -/
theorem repeats_constant {init : Int → Bool} {k : Int} {v : Bool} {t0 : Nat}
    (h : Repeats init k (pairBlock v 0 0) t0) : ∀ t, t0 ≤ t → evolve init t k = v := by
  intro t ht
  rw [h t ht, pairBlock_length, pairBlock_getD v 0 0 _ (Nat.mod_lt _ (by omega))]
  exact ite_eq_left (by omega)

/-! ### The reduction -/

/-- **One or two `v` in a period.** If column `k` repeats with period `P` from `T` on and reads `v` once or twice in
`T, …, T + P - 1`, it repeats `pairBlock v a b` from some `t0 ≥ T` on, with `a ≤ b`, and `a + b + 2 = P`, or `a = b`
and `a + 1 = P`. -/
theorem reduce (init : Int → Bool) (k : Int) (v : Bool) (T P : Nat)
    (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k)
    (hpos : 1 ≤ count init k v T P) (hfew : count init k v T P ≤ 2) :
    ∃ a b t0, T ≤ t0 ∧ a ≤ b ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧ Repeats init k (pairBlock v a b) t0 := by
  obtain ⟨s, hs1, hs2, hsv⟩ := count_pos init k v T P hpos
  have hcs := count_window v hper (s - T)
  rw [show T + (s - T) = s by omega] at hcs
  have hsplit := count_split init k v s P s (Nat.le_refl s) (by omega) hsv
  have h0 : count init k v s (s - s) = 0 := by rw [Nat.sub_self]; rfl
  rw [h0, Nat.zero_add, show s + P - s - 1 = P - 1 by omega] at hsplit
  -- the value one period on
  have hback : ∀ u, s + P ≤ u → evolve init u k = evolve init (u - P) k := fun u hu => by
    have := hper (u - P) (by omega)
    rwa [show u - P + P = u by omega] at this
  rcases Nat.eq_zero_or_pos (count init k v (s + 1) (P - 1)) with hr | hr
  · -- one `v` in a period: the block `v (!v)^(P - 1)` written twice
    have hne := count_zero_of_ne init k v (s + 1) (P - 1) hr
    have hval : ∀ u, s ≤ u → u < s + 2 * P → evolve init u k = if u = s ∨ u = s + P then v else !v := by
      intro u hu1 hu2
      by_cases hu : u < s + P
      · by_cases hus : u = s
        · rw [ite_eq_left (Or.inl hus), hus, hsv]
        · rw [ite_eq_right (by omega)]
          exact eq_not_of_ne (hne u (by omega) (by omega))
      · rw [hback u (by omega)]
        by_cases hus : u = s + P
        · rw [ite_eq_left (Or.inr hus), show u - P = s by omega, hsv]
        · rw [ite_eq_right (by omega)]
          exact eq_not_of_ne (hne (u - P) (by omega) (by omega))
    refine ⟨P - 1, P - 1, s, hs1, Nat.le_refl _, Or.inr ⟨rfl, by omega⟩, ?_⟩
    have hlen : (pairBlock v (P - 1) (P - 1)).length = 2 * P := by rw [pairBlock_length]; omega
    refine repeats_of_window init k _ s (by omega) (fun t ht => ?_) (fun r hr' => ?_)
    · rw [hlen]
      exact per_iter hper 2 t (by omega)
    · rw [hlen] at hr'
      rw [pairBlock_getD v _ _ r (by omega), hval (s + r) (by omega) (by omega)]
      by_cases h : r = 0 ∨ r = P - 1 + 1
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  · -- two `v` in a period, at `s` and `s'`
    obtain ⟨s', hs'1, hs'2, hs'v⟩ := count_pos init k v (s + 1) (P - 1) hr
    have hother : ∀ u, s < u → u < s + P → u ≠ s' → evolve init u k = !v := by
      intro u hu1 hu2 hus'
      refine eq_not_of_ne fun huv => ?_
      rcases Nat.lt_or_gt_of_ne hus' with h | h
      · have := count_three init k v s P s u s' (Nat.le_refl s) hu1 h (by omega) hsv huv hs'v
        omega
      · have := count_three init k v s P s s' u (Nat.le_refl s) (by omega) h (by omega) hsv hs'v huv
        omega
    have hval : ∀ u, s ≤ u → u < s + 2 * P →
        evolve init u k = if u = s ∨ u = s' ∨ u = s + P ∨ u = s' + P then v else !v := by
      intro u hu1 hu2
      by_cases hu : u < s + P
      · by_cases hus : u = s
        · rw [ite_eq_left (Or.inl hus), hus, hsv]
        · by_cases hus' : u = s'
          · rw [ite_eq_left (Or.inr (Or.inl hus')), hus', hs'v]
          · rw [ite_eq_right (by omega)]
            exact hother u (by omega) hu hus'
      · rw [hback u (by omega)]
        by_cases hus : u = s + P
        · rw [ite_eq_left (Or.inr (Or.inr (Or.inl hus))), show u - P = s by omega, hsv]
        · by_cases hus' : u = s' + P
          · rw [ite_eq_left (Or.inr (Or.inr (Or.inr hus'))), show u - P = s' by omega, hs'v]
          · rw [ite_eq_right (by omega)]
            exact hother (u - P) (by omega) (by omega) (by omega)
    by_cases hab : s' - s - 1 ≤ s + P - s' - 1
    · refine ⟨s' - s - 1, s + P - s' - 1, s, hs1, hab, Or.inl (by omega), ?_⟩
      have hlen : (pairBlock v (s' - s - 1) (s + P - s' - 1)).length = P := by rw [pairBlock_length]; omega
      refine repeats_of_window init k _ s (by omega) (fun t ht => ?_) (fun r hr' => ?_)
      · rw [hlen]; exact hper t (by omega)
      · rw [hlen] at hr'
        rw [pairBlock_getD v _ _ r (by omega), hval (s + r) (by omega) (by omega)]
        by_cases h : r = 0 ∨ r = s' - s - 1 + 1
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    · refine ⟨s + P - s' - 1, s' - s - 1, s', by omega, by omega, Or.inl (by omega), ?_⟩
      have hlen : (pairBlock v (s + P - s' - 1) (s' - s - 1)).length = P := by rw [pairBlock_length]; omega
      refine repeats_of_window init k _ s' (by omega) (fun t ht => ?_) (fun r hr' => ?_)
      · rw [hlen]; exact hper t (by omega)
      · rw [hlen] at hr'
        rw [pairBlock_getD v _ _ r (by omega), hval (s' + r) (by omega) (by omega)]
        by_cases h : r = 0 ∨ r = s + P - s' - 1 + 1
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ### At most two 1s, or two 0s -/

/-- **At most two 1s in a period.** In the orbit of a row with a leftmost 1, if column `k` repeats with period `P > 0`
from `T` on and reads 1 at most twice in `T, …, T + P - 1`, then `P ≤ 27`, and from some `t0 ≥ T` on the column
repeats `1 0^a 1 0^b` with `a ≤ b`, `b > 0`, and `a + b + 2 = P`, or `a = b` and `a + 1 = P`. -/
theorem few_ones (init : Int → Bool) (m : Int) (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false)
    (k : Int) (T P : Nat) (hP : 0 < P) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k)
    (hfew : (List.range P).countP (fun r => evolve init (T + r) k) ≤ 2) :
    P ≤ 27 ∧ ∃ a b t0, T ≤ t0 ∧ a ≤ b ∧ 0 < b ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧
      Repeats init k (pairBlock true a b) t0 := by
  refine ⟨Nat.le_of_not_lt fun hlt => ?_, ?_⟩
  · have := SparseOnes.three_ones init m hm hz k T P (by omega) hper
    omega
  · rw [countP_true] at hfew
    rcases Nat.eq_zero_or_pos (count init k true T P) with h0 | hpos
    · exact (no_constant_column init m hm hz k T false (never_of_zero true hper hP h0)).elim
    · obtain ⟨a, b, t0, hT, hab, hP', hrep⟩ := reduce init k true T P hper hpos hfew
      refine ⟨a, b, t0, hT, hab, Nat.pos_of_ne_zero fun hb => ?_, hP', hrep⟩
      obtain rfl : a = 0 := by omega
      subst hb
      exact no_constant_column init m hm hz k t0 true (repeats_constant hrep)

/-- **At most two 0s in a period.** In the orbit of a row with a leftmost 1, if column `k` repeats with period `P > 0`
from `T` on and reads 0 at most twice in `T, …, T + P - 1`, then `P ≤ 23`, and from some `t0 ≥ T` on the column
repeats `0 1^a 0 1^b` with `a ≤ b`, `b > 0`, and `a + b + 2 = P`, or `a = b` and `a + 1 = P`. -/
theorem few_zeros (init : Int → Bool) (m : Int) (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false)
    (k : Int) (T P : Nat) (hP : 0 < P) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k)
    (hfew : (List.range P).countP (fun r => !evolve init (T + r) k) ≤ 2) :
    P ≤ 23 ∧ ∃ a b t0, T ≤ t0 ∧ a ≤ b ∧ 0 < b ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧
      Repeats init k (pairBlock false a b) t0 := by
  refine ⟨Nat.le_of_not_lt fun hlt => ?_, ?_⟩
  · have := SparseZeros.three_zeros init m hm hz k T P (by omega) hper
    omega
  · rw [countP_false] at hfew
    rcases Nat.eq_zero_or_pos (count init k false T P) with h0 | hpos
    · exact (no_constant_column init m hm hz k T true (never_of_zero false hper hP h0)).elim
    · obtain ⟨a, b, t0, hT, hab, hP', hrep⟩ := reduce init k false T P hper hpos hfew
      refine ⟨a, b, t0, hT, hab, Nat.pos_of_ne_zero fun hb => ?_, hP', hrep⟩
      obtain rfl : a = 0 := by omega
      subst hb
      exact no_constant_column init m hm hz k t0 false (repeats_constant hrep)

/-- The center column's period hypothesis as one of column 0 of the single cell. -/
theorem single_period {T P : Nat} (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t) :
    ∀ t, T ≤ t → evolve single (t + P) 0 = evolve single t 0 := fun t ht => by
  rw [evolve_single_center, evolve_single_center]
  exact hper t ht

/-- **Official form for 1s**: if the center column repeats with period `P > 0` from `T` on with at most two 1s in a
period, then `P ≤ 27` and the center column is eventually `1 0^a 1 0^b` with `a ≤ b`, `b > 0`, and `a + b + 2 = P`, or
`a = b` and `a + 1 = P`. -/
theorem center_few_ones (T P : Nat) (hP : 0 < P)
    (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t)
    (hfew : (List.range P).countP (fun r => Rule30Prize.center (T + r)) ≤ 2) :
    P ≤ 27 ∧ ∃ a b, a ≤ b ∧ 0 < b ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧
      Rule30StripCertificates.EventuallyWord (pairBlock true a b) := by
  have e : (fun r => evolve single (T + r) 0) = fun r => Rule30Prize.center (T + r) :=
    funext fun r => evolve_single_center (T + r)
  obtain ⟨hle, a, b, t0, -, hab, hb, hP', hrep⟩ :=
    few_ones single 0 rfl (fun x hx => decide_eq_false (by omega)) 0 T P hP (single_period hper) (by rwa [e])
  exact ⟨hle, a, b, hab, hb, hP', eventuallyWord_of_repeats _ t0 hrep⟩

/-- **Official form for 0s**: if the center column repeats with period `P > 0` from `T` on with at most two 0s in a
period, then `P ≤ 23` and the center column is eventually `0 1^a 0 1^b` with `a ≤ b`, `b > 0`, and `a + b + 2 = P`, or
`a = b` and `a + 1 = P`. -/
theorem center_few_zeros (T P : Nat) (hP : 0 < P)
    (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t)
    (hfew : (List.range P).countP (fun r => !Rule30Prize.center (T + r)) ≤ 2) :
    P ≤ 23 ∧ ∃ a b, a ≤ b ∧ 0 < b ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧
      Rule30StripCertificates.EventuallyWord (pairBlock false a b) := by
  have e : (fun r => !evolve single (T + r) 0) = fun r => !Rule30Prize.center (T + r) :=
    funext fun r => by rw [evolve_single_center (T + r)]
  obtain ⟨hle, a, b, t0, -, hab, hb, hP', hrep⟩ :=
    few_zeros single 0 rfl (fun x hx => decide_eq_false (by omega)) 0 T P hP (single_period hper) (by rwa [e])
  exact ⟨hle, a, b, hab, hb, hP', eventuallyWord_of_repeats _ t0 hrep⟩

end SparsePeriods

end Rule30Open
