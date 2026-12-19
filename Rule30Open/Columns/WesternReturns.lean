module

public import Rule30Open.Foundations.Official

/-!
# Western words that return after one step, and the segments of returns after `l` steps

Fix a column `k` of any row and a width `n`. The western word at time `t` is the `n` cells left of the column, at
sites `k - 1, …, k - n`. It returns after `l` steps when it is the same at times `t` and `t + l`, and the segment of
the return is the `n + 2l` cells at sites `k - n - l, …, k + l - 1` at time `t`: the western word with `l` cells on
each side.

* `lag_one_return`: the western word returns after one step exactly when the `n + 2` cells at sites
  `k - n - 1, …, k` at time `t` are all white, or black exactly at the odd distances `1, 3, 5, …` from the column
  (the column cell either color), or black exactly at the even distances `0, 2, 4, …`. Reading `b j` for the cell
  `j` places left of the column, the return at distance `j` says `b (j + 1) = if b j then false else b (j - 1)`, so
  the segment follows from `b 0` and `b 1`.
* `western_lag_one`: the single seed's 19-cell western words (sites `-1, …, -19`) return after one step exactly when
  the 21 cells at sites `-20, …, 0` form one of those four segments.
* `return_segment_unique`: Rule 30 is left-permutive, and iterating that (`diff_at_lag`), if the western words of two
  rows both return after `l ≥ 1` steps and the rows agree on the `2l` cells `k - l, …, k + l - 1`, they agree on the
  whole segment `k - n - l, …, k + l - 1`. `orbit_return_segment_unique` is the same for two times of two orbits.
* `return_segment_exists`: every choice of the `2l` cells `k - l, …, k + l - 1` extends to a row whose western word
  returns after `l` steps, changing only the cells `k - n - l, …, k - l - 1`. With `return_segment_unique`, the
  segments of returns after `l` steps are exactly `4 ^ l`, one for each choice of those `2l` cells.
* `coprime_returns_of_segments`: if the 21 cells at sites `-20, …, 0` of the single seed are white or striped at
  arbitrarily late times, then after every cutoff and for every `g > 1` two times `s < t` have the same 19-cell
  western word and `g` does not divide `t - s`: a return after one step serves every `g`. The conclusion is the body
  of the kit's `Rule30WesternPhaseReturns.CoprimeReturns` on its main branch, with `Recurrent.west` written out.

The kit's `Rule30Equivalents.PeriodicPoints` has the whole-row forms: the three rows fixed by one step
(`evol_one_eq_self_iff`), two rows that return after `k` steps and agree on `2k` adjacent cells agree left of them
(`eq_of_recurs_of_eq_on`), at most `4 ^ k` rows return after `k` steps (`ncard_recurs_le`), and `F^k` is
left-permutive (`evol_ne_of_ne_left`). Here only the `n` western cells return.

The natural-language argument is `WesternReturns.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

namespace WesternReturns

open Ruliology.CellularAutomata

/-! ### Returns after one step -/

/-- The return equation at distance `j` determines the next cell to the left. -/
theorem next_of_fixed (p q r : Bool) (h : xor r (q || p) = q) : r = (if q then false else p) := by
  cases p <;> cases q <;> cases r <;> simp_all

/-- The four segments, as functions of the column cell `x` and its left neighbor `y`. -/
def sol (x y : Bool) (j : Nat) : Bool :=
  if j = 0 then x else if y then decide (j % 2 = 1) else if x then decide (j % 2 = 0) else false

theorem sol_zero (x y : Bool) : sol x y 0 = x := by simp [sol]

theorem sol_one (x y : Bool) : sol x y 1 = y := by cases x <;> cases y <;> simp [sol]

theorem sol_white (j : Nat) : sol false false j = false := by simp [sol]

theorem sol_odd (x : Bool) (j : Nat) (hj : 1 ≤ j) : sol x true j = decide (j % 2 = 1) := by
  have : j ≠ 0 := by omega
  simp [sol, this]

theorem sol_even (j : Nat) : sol true false j = decide (j % 2 = 0) := by
  unfold sol; by_cases h : j = 0 <;> simp [h]

theorem sol_step (x y : Bool) (j : Nat) (hj : 1 ≤ j) :
    sol x y (j + 1) = (if sol x y j then false else sol x y (j - 1)) := by
  have hj0 : j ≠ 0 := by omega
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have a : (j + 1) % 2 = 1 := by omega
    have c : j - 1 ≠ 0 := by omega
    have b : (j - 1) % 2 = 1 := by omega
    cases x <;> cases y <;> simp [sol, h, a, b, c, hj0]
  · have a : (j + 1) % 2 = 0 := by omega
    by_cases c : j - 1 = 0
    · cases x <;> cases y <;> simp [sol, h, a, c, hj0]
    · have b : (j - 1) % 2 = 0 := by omega
      cases x <;> cases y <;> simp [sol, h, a, b, c, hj0]

/-- The return equations at distances `1, …, n` force `b j = sol (b 0) (b 1) j` for every `j ≤ n + 1`. -/
theorem eq_sol (b : Nat → Bool) (n : Nat)
    (h : ∀ j, 1 ≤ j → j ≤ n → xor (b (j + 1)) (b j || b (j - 1)) = b j) :
    ∀ j, j ≤ n + 1 → b j = sol (b 0) (b 1) j := by
  have key : ∀ m, m ≤ n → b m = sol (b 0) (b 1) m ∧ b (m + 1) = sol (b 0) (b 1) (m + 1) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨(sol_zero _ _).symm, (sol_one _ _).symm⟩
    | succ m ih =>
      intro hm
      obtain ⟨h0, h1⟩ := ih (by omega)
      refine ⟨h1, ?_⟩
      have hr := next_of_fixed _ _ _ (h (m + 1) (by omega) hm)
      rw [hr, sol_step _ _ (m + 1) (by omega), h1, show m + 1 - 1 = m by omega, h0]
  intro j hj
  rcases Nat.eq_zero_or_pos j with hz | hp
  · subst hz; exact (key 0 (by omega)).1
  · exact (key (j - 1) (by omega)).2 |> fun h' => by rw [show j - 1 + 1 = j by omega] at h'; exact h'

/-- Each segment `sol x y` satisfies the return equations. -/
theorem sol_fixed (x y : Bool) (j : Nat) (hj : 1 ≤ j) :
    xor (sol x y (j + 1)) (sol x y j || sol x y (j - 1)) = sol x y j := by
  rw [sol_step x y j hj]
  cases hs : sol x y j <;> simp

/-- On a sequence: the return equations at distances `1, …, n` hold exactly for the four segments. -/
theorem fixed_iff (b : Nat → Bool) (n : Nat) :
    (∀ j, 1 ≤ j → j ≤ n → xor (b (j + 1)) (b j || b (j - 1)) = b j) ↔
      ((∀ j, j ≤ n + 1 → b j = false) ∨
       (∀ j, 1 ≤ j → j ≤ n + 1 → b j = decide (j % 2 = 1)) ∨
       (∀ j, j ≤ n + 1 → b j = decide (j % 2 = 0))) := by
  constructor
  · intro h
    have hs := eq_sol b n h
    cases hx : b 0 <;> cases hy : b 1
    · left; intro j hj; rw [hs j hj, hx, hy]; exact sol_white j
    · right; left; intro j h1 hj; rw [hs j hj, hx, hy]; exact sol_odd _ j h1
    · right; right; intro j hj; rw [hs j hj, hx, hy]; exact sol_even j
    · right; left; intro j h1 hj; rw [hs j hj, hx, hy]; exact sol_odd _ j h1
  · intro hp j h1 hj
    have hb : ∀ i, i ≤ n + 1 → b i = sol (b 0) (b 1) i := by
      rcases hp with hw | hodd | heven
      · intro i hi; rw [hw i hi, hw 0 (by omega), hw 1 (by omega), sol_white]
      · intro i hi
        have h1' : b 1 = true := by rw [hodd 1 (by omega) (by omega)]; decide
        rw [h1']
        rcases Nat.eq_zero_or_pos i with hz | hpos
        · subst hz; rw [sol_zero]
        · rw [hodd i (by omega) hi, sol_odd _ i hpos]
      · intro i hi
        have h0' : b 0 = true := by rw [heven 0 (by omega)]; decide
        have h1' : b 1 = false := by rw [heven 1 (by omega)]; decide
        rw [h0', h1', heven i hi, sol_even]
    rw [hb (j + 1) (by omega), hb j (by omega), hb (j - 1) (by omega)]
    exact sol_fixed _ _ j h1

/-- **Returns after one step.** The `n` cells left of column `k` are the same at times `t` and `t + 1` exactly when
the `n + 2` cells at sites `k - n - 1, …, k` at time `t` are all white, or black exactly at the odd distances from the
column (the column cell free), or black exactly at the even distances. -/
theorem lag_one_return (init : Int → Bool) (t : Nat) (k : Int) (n : Nat) :
    (∀ j : Nat, 1 ≤ j → j ≤ n → evolve init (t + 1) (k - j) = evolve init t (k - j)) ↔
      ((∀ j : Nat, j ≤ n + 1 → evolve init t (k - j) = false) ∨
       (∀ j : Nat, 1 ≤ j → j ≤ n + 1 → evolve init t (k - j) = decide (j % 2 = 1)) ∨
       (∀ j : Nat, j ≤ n + 1 → evolve init t (k - j) = decide (j % 2 = 0))) := by
  have hstep : ∀ j : Nat, 1 ≤ j → evolve init (t + 1) (k - j) =
      xor (evolve init t (k - ((j + 1 : Nat) : Int))) (evolve init t (k - j) ||
        evolve init t (k - ((j - 1 : Nat) : Int))) := by
    intro j hj
    show rule30 (evolve init t (k - j - 1)) (evolve init t (k - j)) (evolve init t (k - j + 1)) = _
    rw [show k - (j : Int) - 1 = k - ((j + 1 : Nat) : Int) by omega,
      show k - (j : Int) + 1 = k - ((j - 1 : Nat) : Int) by omega]
    rfl
  have := fixed_iff (fun j : Nat => evolve init t (k - j)) n
  rw [← this]
  constructor
  · intro h j h1 hj; rw [← hstep j h1]; exact h j h1 hj
  · intro h j h1 hj; rw [hstep j h1]; exact h j h1 hj

/-- The single seed's 19-cell western words (sites `-1, …, -19`) return after one step exactly when the 21 cells at
sites `-20, …, 0` form one of the four segments. -/
theorem western_lag_one (t : Nat) :
    (∀ j : Nat, 1 ≤ j → j ≤ 19 → evolve single (t + 1) (-(j : Int)) = evolve single t (-(j : Int))) ↔
      ((∀ j : Nat, j ≤ 20 → evolve single t (-(j : Int)) = false) ∨
       (∀ j : Nat, 1 ≤ j → j ≤ 20 → evolve single t (-(j : Int)) = decide (j % 2 = 1)) ∨
       (∀ j : Nat, j ≤ 20 → evolve single t (-(j : Int)) = decide (j % 2 = 0))) := by
  simpa only [Int.zero_sub] using lag_one_return single t 0 19

/-! ### Returns after `l` steps -/

/-- Running `t` steps and then `s` steps is running `t + s` steps. -/
theorem evolve_add (init : Int → Bool) (t s : Nat) : evolve (evolve init t) s = evolve init (t + s) := by
  induction s with
  | zero => rfl
  | succ s ih => funext x; show rule30 _ _ _ = rule30 _ _ _; rw [ih]; rfl

/-- The light cone: cell `z` at time `l` depends only on the cells `z - l, …, z + l` at time `0` (the kit's
`Rule30LightCone.evol_window`). -/
theorem cone (l : Nat) : ∀ (x y : Int → Bool) (z : Int),
    (∀ w : Int, z - l ≤ w → w ≤ z + l → x w = y w) → evolve x l z = evolve y l z := by
  induction l with
  | zero => intro x y z h; exact h z (by omega) (by omega)
  | succ l ih =>
    intro x y z h
    show rule30 (evolve x l (z - 1)) (evolve x l z) (evolve x l (z + 1)) =
      rule30 (evolve y l (z - 1)) (evolve y l z) (evolve y l (z + 1))
    rw [ih x y (z - 1) (fun w h1 h2 => h w (by omega) (by omega)),
      ih x y z (fun w h1 h2 => h w (by omega) (by omega)),
      ih x y (z + 1) (fun w h1 h2 => h w (by omega) (by omega))]

/-- Iterated left-permutivity (the kit's `Rule30Equivalents.PeriodicPoints.evol_ne_of_ne_left`): if two rows agree
on `z - l + 1, …, z + l`, their cells `z` at time `l` differ exactly as their cells `z - l` at time `0` do. -/
theorem diff_at_lag (l : Nat) : ∀ (x y : Int → Bool) (z : Int),
    (∀ w : Int, z - l < w → w ≤ z + l → x w = y w) →
      xor (evolve x l z) (evolve y l z) = xor (x (z - l)) (y (z - l)) := by
  induction l with
  | zero => intro x y z _; rw [show z - ((0 : Nat) : Int) = z by omega]; rfl
  | succ l ih =>
    intro x y z h
    show xor (rule30 (evolve x l (z - 1)) (evolve x l z) (evolve x l (z + 1)))
      (rule30 (evolve y l (z - 1)) (evolve y l z) (evolve y l (z + 1))) = _
    rw [cone l x y z (fun w h1 h2 => h w (by omega) (by omega)),
      cone l x y (z + 1) (fun w h1 h2 => h w (by omega) (by omega))]
    have e := ih x y (z - 1) (fun w h1 h2 => h w (by omega) (by omega))
    rw [show z - 1 - (l : Int) = z - ((l + 1 : Nat) : Int) by omega] at e
    rw [← e]
    unfold rule30
    generalize evolve x l (z - 1) = a
    generalize evolve y l (z - 1) = b
    generalize (evolve y l z || evolve y l (z + 1)) = c
    cases a <;> cases b <;> cases c <;> rfl

/-- **The segment of a return is fixed by its right end.** If in two rows the `n` cells left of column `k` return
after `l ≥ 1` steps, and the rows agree on the `2l` cells `k - l, …, k + l - 1`, then they agree on the whole
segment `k - n - l, …, k + l - 1`. -/
theorem return_segment_unique (x y : Int → Bool) (k : Int) (n l : Nat) (hl : 1 ≤ l)
    (hx : ∀ j : Nat, 1 ≤ j → j ≤ n → evolve x l (k - j) = x (k - j))
    (hy : ∀ j : Nat, 1 ≤ j → j ≤ n → evolve y l (k - j) = y (k - j))
    (hr : ∀ w : Int, k - l ≤ w → w ≤ k + l - 1 → x w = y w) :
    ∀ w : Int, k - n - l ≤ w → w ≤ k + l - 1 → x w = y w := by
  have key : ∀ j : Nat, j ≤ n → ∀ w : Int, k - j - l ≤ w → w ≤ k + l - 1 → x w = y w := by
    intro j
    induction j with
    | zero => intro _ w h1 h2; exact hr w (by omega) h2
    | succ j ih =>
      intro hj w h1 h2
      by_cases hw : k - j - l ≤ w
      · exact ih (by omega) w hw h2
      · have hw' : w = k - ((j + 1 : Nat) : Int) - l := by omega
        have e := diff_at_lag l x y (k - ((j + 1 : Nat) : Int))
          (fun v h3 h4 => ih (by omega) v (by omega) (by omega))
        rw [hx (j + 1) (by omega) hj, hy (j + 1) (by omega) hj,
          ih (by omega) (k - ((j + 1 : Nat) : Int)) (by omega) (by omega)] at e
        rw [hw']
        cases hxv : x (k - ((j + 1 : Nat) : Int) - l) <;> cases hyv : y (k - ((j + 1 : Nat) : Int) - l) <;>
          simp_all
  exact key n (by omega)

/-- On orbits: two times `t`, `t'` of the orbits of `x` and `y` whose western words return after `l` steps and whose
`2l` cells `k - l, …, k + l - 1` agree have the same segment of `n + 2l` cells. -/
theorem orbit_return_segment_unique (x y : Int → Bool) (t t' : Nat) (k : Int) (n l : Nat) (hl : 1 ≤ l)
    (hx : ∀ j : Nat, 1 ≤ j → j ≤ n → evolve x (t + l) (k - j) = evolve x t (k - j))
    (hy : ∀ j : Nat, 1 ≤ j → j ≤ n → evolve y (t' + l) (k - j) = evolve y t' (k - j))
    (hr : ∀ w : Int, k - l ≤ w → w ≤ k + l - 1 → evolve x t w = evolve y t' w) :
    ∀ w : Int, k - n - l ≤ w → w ≤ k + l - 1 → evolve x t w = evolve y t' w :=
  return_segment_unique (evolve x t) (evolve y t') k n l hl
    (fun j h1 h2 => by rw [evolve_add]; exact hx j h1 h2)
    (fun j h1 h2 => by rw [evolve_add]; exact hy j h1 h2) hr

/-! ### Every right end occurs -/

/-- The row `x` with cell `p` flipped. -/
def flipAt (x : Int → Bool) (p : Int) (w : Int) : Bool := if w = p then !x w else x w

theorem flipAt_ne (x : Int → Bool) {p w : Int} (h : w ≠ p) : flipAt x p w = x w := by
  unfold flipAt
  rw [ite_eq_right h]

theorem flipAt_self (x : Int → Bool) (p : Int) : flipAt x p p = !x p := by
  unfold flipAt
  rw [ite_eq_left rfl]

/-- The row `y` with the cells `k - l - 1, …, k - l - m` set, one after the other, so that the cells
`k - 1, …, k - m` return after `l` steps: the cell `k - j - l` is flipped when cell `k - j` does not return. -/
def adjust (y : Int → Bool) (k : Int) (l : Nat) : Nat → Int → Bool
  | 0 => y
  | m + 1 =>
    if evolve (adjust y k l m) l (k - ((m + 1 : Nat) : Int)) = adjust y k l m (k - ((m + 1 : Nat) : Int)) then
      adjust y k l m
    else flipAt (adjust y k l m) (k - ((m + 1 : Nat) : Int) - l)

theorem adjust_succ (y : Int → Bool) (k : Int) (l m : Nat) :
    adjust y k l (m + 1) =
      if evolve (adjust y k l m) l (k - ((m + 1 : Nat) : Int)) = adjust y k l m (k - ((m + 1 : Nat) : Int)) then
        adjust y k l m
      else flipAt (adjust y k l m) (k - ((m + 1 : Nat) : Int) - l) := rfl

/-- Step `m + 1` of `adjust` changes at most the cell `k - (m + 1) - l`. -/
theorem adjust_succ_of_ne (y : Int → Bool) (k : Int) (l m : Nat) (w : Int)
    (hw : w ≠ k - ((m + 1 : Nat) : Int) - l) : adjust y k l (m + 1) w = adjust y k l m w := by
  rw [adjust_succ]
  split
  · rfl
  · exact flipAt_ne _ hw

/-- `adjust` changes only cells left of `k - m' - l` after step `m'`. -/
theorem adjust_stable (y : Int → Bool) (k : Int) (l m : Nat) :
    ∀ m' : Nat, m' ≤ m → ∀ w : Int, k - m' - l ≤ w → adjust y k l m w = adjust y k l m' w := by
  induction m with
  | zero => intro m' hm w _; rw [show m' = 0 by omega]
  | succ m ih =>
    intro m' hm w hw
    rcases Nat.lt_or_ge m' (m + 1) with h | h
    · rw [adjust_succ_of_ne y k l m w (by omega), ih m' (by omega) w hw]
    · rw [show m' = m + 1 by omega]

/-- `adjust` changes no cell from `k - l` on. -/
theorem adjust_right (y : Int → Bool) (k : Int) (l m : Nat) (w : Int) (hw : k - l ≤ w) :
    adjust y k l m w = y w := by
  rw [adjust_stable y k l m 0 (by omega) w (by omega)]
  rfl

/-- `adjust` changes no cell left of `k - m - l`. -/
theorem adjust_left (y : Int → Bool) (k : Int) (l m : Nat) (w : Int) (hw : w < k - m - l) :
    adjust y k l m w = y w := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adjust_succ_of_ne y k l m w (by omega)]; exact ih (by omega)

/-- After `m` steps of `adjust`, the cells `k - 1, …, k - m` return after `l ≥ 1` steps. -/
theorem adjust_returns (y : Int → Bool) (k : Int) (l : Nat) (hl : 1 ≤ l) :
    ∀ m j : Nat, 1 ≤ j → j ≤ m → evolve (adjust y k l m) l (k - j) = adjust y k l m (k - j) := by
  intro m
  induction m with
  | zero => intro j h1 h2; omega
  | succ m ih =>
    intro j h1 h2
    rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · -- the cone of cell `k - j` at time `l` holds no cell that step `m + 1` changes
      have same : ∀ w : Int, k - j - l ≤ w → adjust y k l (m + 1) w = adjust y k l m w :=
        fun w hw => adjust_succ_of_ne y k l m w (by omega)
      rw [cone l (adjust y k l (m + 1)) (adjust y k l m) (k - j) (fun w h3 _ => same w (by omega)),
        ih j h1 (by omega), same (k - j) (by omega)]
    · obtain rfl : j = m + 1 := by omega
      rw [adjust_succ]
      split
      · assumption
      · rename_i hne
        have e := diff_at_lag l (adjust y k l m) (flipAt (adjust y k l m) (k - ((m + 1 : Nat) : Int) - l))
          (k - ((m + 1 : Nat) : Int)) (fun w h3 _ => (flipAt_ne _ (by omega)).symm)
        rw [flipAt_self] at e
        rw [flipAt_ne _ (show k - ((m + 1 : Nat) : Int) ≠ k - ((m + 1 : Nat) : Int) - l by omega)]
        revert e hne
        generalize evolve (adjust y k l m) l (k - ((m + 1 : Nat) : Int)) = a
        generalize evolve (flipAt (adjust y k l m) (k - ((m + 1 : Nat) : Int) - l)) l (k - ((m + 1 : Nat) : Int)) = b
        generalize adjust y k l m (k - ((m + 1 : Nat) : Int)) = c
        generalize adjust y k l m (k - ((m + 1 : Nat) : Int) - l) = d
        cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- **Every right end occurs.** Every row `y` agrees, outside the cells `k - n - l, …, k - l - 1`, with a row whose
`n` cells left of column `k` return after `l ≥ 1` steps. So every choice of the `2l` cells `k - l, …, k + l - 1` is
the right end of the segment of a return after `l` steps, and by `return_segment_unique` of exactly one. The cells are
set one at a time, as the kit's `Rule30Equivalents.Genericity.exists_extend` sets the cells of a row to realize a
center column. -/
theorem return_segment_exists (y : Int → Bool) (k : Int) (n l : Nat) (hl : 1 ≤ l) :
    ∃ x : Int → Bool, (∀ w : Int, (w < k - n - l ∨ k - l ≤ w) → x w = y w) ∧
      ∀ j : Nat, 1 ≤ j → j ≤ n → evolve x l (k - j) = x (k - j) := by
  refine ⟨adjust y k l n, ?_, adjust_returns y k l hl n⟩
  intro w hw
  rcases hw with hw | hw
  · exact adjust_left y k l n w hw
  · exact adjust_right y k l n w hw

/-! ### The kit's return hypothesis -/

/-- **Late white or striped segments give coprime returns.** If at arbitrarily late times the 21 cells at sites
`-20, …, 0` of the single seed are all white, or striped, then after every cutoff `T` and for every `g > 1` two times
`T ≤ s < t` have the same 19-cell western word, read with the kit's `Rule30Jen.cell` at sites `-(j + 1)`, and `g` does
not divide `t - s`. This is the body of `Rule30WesternPhaseReturns.CoprimeReturns` on the kit's main branch. -/
theorem coprime_returns_of_segments
    (h : ∀ T : Nat, ∃ s : Nat, T ≤ s ∧
      ((∀ j : Nat, j ≤ 20 → evolve single s (-(j : Int)) = false) ∨
       (∀ j : Nat, 1 ≤ j → j ≤ 20 → evolve single s (-(j : Int)) = decide (j % 2 = 1)) ∨
       (∀ j : Nat, j ≤ 20 → evolve single s (-(j : Int)) = decide (j % 2 = 0)))) :
    ∀ T g : Nat, 1 < g → ∃ s t : Nat, T ≤ s ∧ s < t ∧
      (∀ j : Nat, j < 19 → Rule30Jen.cell s (-(j : Int) - 1) = Rule30Jen.cell t (-(j : Int) - 1)) ∧
      ¬ g ∣ t - s := by
  intro T g hg
  obtain ⟨s, hs, hw⟩ := h T
  refine ⟨s, s + 1, hs, by omega, ?_, ?_⟩
  · intro j hj
    have e := (western_lag_one s).2 hw (j + 1) (by omega) (by omega)
    rw [evolve_single_eq_cell, evolve_single_eq_cell] at e
    rw [show -(j : Int) - 1 = -((j + 1 : Nat) : Int) by omega]
    exact e.symm
  · rw [show s + 1 - s = 1 by omega]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega

end WesternReturns

end Rule30Open
