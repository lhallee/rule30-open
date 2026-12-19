module

public import Rule30Open.Foundations.Official

/-!
# Rows of Rule 30 packed into natural numbers, and the step laws a kernel run of a light cone needs

`enc f lo W` packs the cells `f lo, …, f (lo + W - 1)` into the bits `0, …, W - 1` of a natural number.

* `shr_iter_mod`, for every row `init`: from a packed window `enc (evolve init s) lo W`, `j` applications of
  `shrStep x = x ^^^ ((x >>> 1) ||| (x >>> 2))`, cut to `W - 2j` bits, give the packed window
  `enc (evolve init (s + j)) (lo + j) (W - 2j)`. The past light cone of a window loses one cell a side per step.
* `exp_iter`, for every row `init` white outside `[lo, lo + w]`: the row stays white outside
  `[lo - s, lo + w + s]` at time `s` (`evolve_white_outside`), and `j` applications of
  `expStep x = (x <<< 2) ^^^ ((x <<< 1) ||| x)` take the packed row `enc (evolve init s) (lo - s) (w + 2s + 1)` to
  the packed row at time `s + j`.
* `expLoop_eq`, `shrLoop_eq`: loops of eight steps per round that force each round's value with `Nat.ble 0`, as the
  kit's `Rule30Window.centerLoop` does, so that the kernel evaluates them on literals as it goes.
* `row_next`, `win_next`: the checkpoint forms of the two laws. For a row white outside `[lo, lo + w]`, if `m` rounds
  of `expLoop` take the packed row at time `s` to `R'`, then `R'` is the packed row at time `s + 8m`. For every row,
  if `m` rounds of `shrLoop`, cut to `W - 16m` bits, take the packed window `enc (evolve init s) lo W` to `R'`, then
  `R'` is the packed window `enc (evolve init (s + 8m)) (lo + 8m) (W - 16m)`.
* For the single black cell, `singleRow s` is the packed row at time `s` (cells `-s, …, s`) and `coneWin s d` the
  packed window `[-d, d]` of row `s`. `single_row_next` and `cone_win_next` move a checkpoint forward: if the kernel
  checks that a loop of `m` rounds takes one literal to the next, the next literal is the packed row or window `8m`
  steps later. `center_of_row` and `center_of_cone_win` read the official center cell off a bit.

A certificate built on these laws asserts only equalities between concrete numbers, each checked by `decide +kernel`;
`CenterRung18` is one.

The natural-language argument is `PackedCone.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

namespace PackedCone

open Ruliology.CellularAutomata

/-! ### Packed windows -/

/-- Pack `f lo, …, f (lo + W - 1)` into the bits `0, …, W - 1`. -/
def enc (f : Int → Bool) (lo : Int) : Nat → Nat
  | 0 => 0
  | W + 1 => enc f lo W ||| (if f (lo + (W : Int)) then 2 ^ W else 0)

theorem testBit_enc (f : Int → Bool) (lo : Int) :
    ∀ W b, (enc f lo W).testBit b = (decide (b < W) && f (lo + (b : Int)))
  | 0, b => by simp [enc]
  | W + 1, b => by
    rw [enc, Nat.testBit_or, testBit_enc f lo W b]
    by_cases hb : b = W
    · subst hb
      have h1 : decide (b < b) = false := decide_eq_false (Nat.lt_irrefl b)
      have h2 : decide (b < b + 1) = true := decide_eq_true (Nat.lt_succ_self b)
      rw [h1, h2]
      cases f (lo + (b : Int)) <;> simp
    · have h3 : (if f (lo + (W : Int)) then 2 ^ W else 0).testBit b = false := by
        split
        · rw [Nat.testBit_two_pow]
          exact decide_eq_false (fun h => hb h.symm)
        · exact Nat.zero_testBit b
      rw [h3, Bool.or_false]
      by_cases hl : b < W
      · rw [decide_eq_true hl, decide_eq_true (by omega : b < W + 1)]
      · rw [decide_eq_false hl, decide_eq_false (by omega : ¬ b < W + 1)]

/-- One step on a whole row, the left end at bit 0. -/
def expStep (x : Nat) : Nat := (x <<< 2) ^^^ ((x <<< 1) ||| x)

/-- One step on a window of the past light cone, which loses one cell on each side. -/
def shrStep (x : Nat) : Nat := x ^^^ ((x >>> 1) ||| (x >>> 2))

/-- `n` applications of `f`. -/
def iterN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterN f n (f x)

theorem iterN_add (f : Nat → Nat) (n : Nat) : ∀ k x, iterN f (n + k) x = iterN f n (iterN f k x)
  | 0, _ => rfl
  | k + 1, x => by
    show iterN f (n + k) (f x) = iterN f n (iterN f k (f x))
    exact iterN_add f n k (f x)

theorem iterN_succ' (f : Nat → Nat) : ∀ n x, iterN f (n + 1) x = f (iterN f n x)
  | 0, _ => rfl
  | n + 1, x => by
    show iterN f (n + 1) (f x) = f (iterN f n (f x))
    exact iterN_succ' f n (f x)

/-! ### The two step laws -/

/-- **A row white outside `[lo, lo + w]` is white outside `[lo - t, lo + w + t]` at time `t`.** -/
theorem evolve_white_outside {init : Int → Bool} {lo : Int} {w : Nat}
    (h : ∀ p, (p < lo ∨ lo + w < p) → init p = false) :
    ∀ (t : Nat) (p : Int), (p < lo - t ∨ lo + w + t < p) → evolve init t p = false
  | 0, p, hp => h p (by omega)
  | t + 1, p, hp => by
    show rule30 (evolve init t (p - 1)) (evolve init t p) (evolve init t (p + 1)) = false
    rcases hp with hp | hp
    · rw [evolve_white_outside h t (p - 1) (Or.inl (by omega)), evolve_white_outside h t p (Or.inl (by omega)),
        evolve_white_outside h t (p + 1) (Or.inl (by omega))]
      rfl
    · rw [evolve_white_outside h t (p - 1) (Or.inr (by omega)), evolve_white_outside h t p (Or.inr (by omega)),
        evolve_white_outside h t (p + 1) (Or.inr (by omega))]
      rfl

/-- **One step of the whole row**, for a row white outside `[lo, lo + w]`. -/
theorem exp_step {init : Int → Bool} {lo : Int} {w : Nat}
    (h : ∀ p, (p < lo ∨ lo + w < p) → init p = false) (s : Nat) :
    expStep (enc (evolve init s) (lo - s) (w + 2 * s + 1)) =
      enc (evolve init (s + 1)) (lo - ((s + 1 : Nat) : Int)) (w + 2 * (s + 1) + 1) := by
  have hw := evolve_white_outside h s
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_enc]
  simp only [expStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_enc]
  by_cases hb : b < w + 2 * (s + 1) + 1
  · rw [decide_eq_true hb, Bool.true_and]
    show _ = rule30 (evolve init s (lo - ((s + 1 : Nat) : Int) + (b : Int) - 1))
      (evolve init s (lo - ((s + 1 : Nat) : Int) + (b : Int)))
      (evolve init s (lo - ((s + 1 : Nat) : Int) + (b : Int) + 1))
    -- the three parents
    have hL : (decide (b ≥ 2) && (decide (b - 2 < w + 2 * s + 1) &&
        evolve init s (lo - (s : Int) + ((b - 2 : Nat) : Int)))) =
        evolve init s (lo - ((s + 1 : Nat) : Int) + (b : Int) - 1) := by
      by_cases h2 : b ≥ 2
      · rw [decide_eq_true h2, decide_eq_true (by omega : b - 2 < w + 2 * s + 1), Bool.true_and, Bool.true_and]
        congr 1
        omega
      · rw [decide_eq_false h2, Bool.false_and]
        exact (hw _ (Or.inl (by omega))).symm
    have hC : (decide (b ≥ 1) && (decide (b - 1 < w + 2 * s + 1) &&
        evolve init s (lo - (s : Int) + ((b - 1 : Nat) : Int)))) =
        evolve init s (lo - ((s + 1 : Nat) : Int) + (b : Int)) := by
      by_cases h1 : b ≥ 1
      · rw [decide_eq_true h1, Bool.true_and]
        by_cases h3 : b - 1 < w + 2 * s + 1
        · rw [decide_eq_true h3, Bool.true_and]
          congr 1
          omega
        · rw [decide_eq_false h3, Bool.false_and]
          exact (hw _ (Or.inr (by omega))).symm
      · rw [decide_eq_false h1, Bool.false_and]
        exact (hw _ (Or.inl (by omega))).symm
    have hR : (decide (b < w + 2 * s + 1) && evolve init s (lo - (s : Int) + (b : Int))) =
        evolve init s (lo - ((s + 1 : Nat) : Int) + (b : Int) + 1) := by
      by_cases h4 : b < w + 2 * s + 1
      · rw [decide_eq_true h4, Bool.true_and]
        congr 1
        omega
      · rw [decide_eq_false h4, Bool.false_and]
        exact (hw _ (Or.inr (by omega))).symm
    rw [hL, hC, hR]
    rfl
  · rw [decide_eq_false hb, Bool.false_and]
    have e1 : decide (b - 2 < w + 2 * s + 1) = false := decide_eq_false (by omega)
    have e2 : decide (b - 1 < w + 2 * s + 1) = false := decide_eq_false (by omega)
    have e3 : decide (b < w + 2 * s + 1) = false := decide_eq_false (by omega)
    rw [e1, e2, e3]
    simp

/-- **`j` steps of the whole row**, for a row white outside `[lo, lo + w]`. -/
theorem exp_iter {init : Int → Bool} {lo : Int} {w : Nat}
    (h : ∀ p, (p < lo ∨ lo + w < p) → init p = false) (j : Nat) : ∀ s,
    iterN expStep j (enc (evolve init s) (lo - s) (w + 2 * s + 1)) =
      enc (evolve init (s + j)) (lo - ((s + j : Nat) : Int)) (w + 2 * (s + j) + 1) := by
  induction j with
  | zero => intro s; rfl
  | succ j ih =>
    intro s
    show iterN expStep j (expStep (enc (evolve init s) (lo - s) (w + 2 * s + 1))) = _
    rw [exp_step h, ih (s + 1), show s + 1 + j = s + (j + 1) by omega]

/-- **`j` steps of a window**, for every row, read below `W - 2j`. -/
theorem shr_iter (init : Int → Bool) (s : Nat) (lo : Int) (W : Nat) : ∀ j b, b + 2 * j < W →
    (iterN shrStep j (enc (evolve init s) lo W)).testBit b = evolve init (s + j) (lo + (j : Int) + (b : Int)) := by
  intro j
  induction j with
  | zero =>
    intro b hb
    show (enc (evolve init s) lo W).testBit b = _
    rw [testBit_enc, decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega
  | succ j ih =>
    intro b hb
    rw [iterN_succ']
    simp only [shrStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
    rw [ih b (by omega), ih (1 + b) (by omega), ih (2 + b) (by omega), show s + (j + 1) = (s + j) + 1 by omega]
    show _ = rule30 (evolve init (s + j) (lo + ((j + 1 : Nat) : Int) + (b : Int) - 1))
      (evolve init (s + j) (lo + ((j + 1 : Nat) : Int) + (b : Int)))
      (evolve init (s + j) (lo + ((j + 1 : Nat) : Int) + (b : Int) + 1))
    have e1 : lo + (j : Int) + (b : Int) = lo + ((j + 1 : Nat) : Int) + (b : Int) - 1 := by omega
    have e2 : lo + (j : Int) + ((1 + b : Nat) : Int) = lo + ((j + 1 : Nat) : Int) + (b : Int) := by omega
    have e3 : lo + (j : Int) + ((2 + b : Nat) : Int) = lo + ((j + 1 : Nat) : Int) + (b : Int) + 1 := by omega
    rw [e1, e2, e3]
    rfl

/-- **`j` steps of a window, cut to `W - 2j` bits**, for every row. -/
theorem shr_iter_mod (init : Int → Bool) (s : Nat) (lo : Int) (W j : Nat) (hj : 2 * j ≤ W) :
    iterN shrStep j (enc (evolve init s) lo W) % 2 ^ (W - 2 * j) =
      enc (evolve init (s + j)) (lo + (j : Int)) (W - 2 * j) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow, testBit_enc]
  by_cases hb : b < W - 2 * j
  · rw [decide_eq_true hb, Bool.true_and, Bool.true_and, shr_iter init s lo W j b (by omega)]
  · rw [decide_eq_false hb, Bool.false_and, Bool.false_and]

/-! ### The forced loops the kernel runs -/

/-- Eight steps of the whole row. -/
def exp8 (x : Nat) : Nat :=
  expStep (expStep (expStep (expStep (expStep (expStep (expStep (expStep x)))))))

/-- Eight steps of a window. -/
def shr8 (x : Nat) : Nat :=
  shrStep (shrStep (shrStep (shrStep (shrStep (shrStep (shrStep (shrStep x)))))))

/-- `m` rounds of eight whole-row steps, each round's value forced. -/
def expLoop : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => if Nat.ble 0 (exp8 x) = true then expLoop m (exp8 x) else 0

/-- `m` rounds of eight window steps, each round's value forced. -/
def shrLoop : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => if Nat.ble 0 (shr8 x) = true then shrLoop m (shr8 x) else 0

theorem expLoop_eq : ∀ m x, expLoop m x = iterN expStep (8 * m) x
  | 0, _ => rfl
  | m + 1, x => by
    rw [expLoop, ite_eq_left (Nat.ble_eq_true_of_le (Nat.zero_le _)), expLoop_eq m (exp8 x),
      show 8 * (m + 1) = 8 * m + 8 by omega, iterN_add]
    rfl

theorem shrLoop_eq : ∀ m x, shrLoop m x = iterN shrStep (8 * m) x
  | 0, _ => rfl
  | m + 1, x => by
    rw [shrLoop, ite_eq_left (Nat.ble_eq_true_of_le (Nat.zero_le _)), shrLoop_eq m (shr8 x),
      show 8 * (m + 1) = 8 * m + 8 by omega, iterN_add]
    rfl

/-! ### Checkpoints for every row -/

/-- A whole-row checkpoint: `m` rounds from the packed row at `s` give the packed row at `s + 8m`. -/
theorem row_next {init : Int → Bool} {lo : Int} {w : Nat} (h : ∀ p, (p < lo ∨ lo + w < p) → init p = false)
    {s m R R' : Nat} (hR : enc (evolve init s) (lo - s) (w + 2 * s + 1) = R) (hm : expLoop m R = R') :
    enc (evolve init (s + 8 * m)) (lo - ((s + 8 * m : Nat) : Int)) (w + 2 * (s + 8 * m) + 1) = R' := by
  rw [← hm, expLoop_eq, ← hR, exp_iter h]

/-- A window checkpoint: `m` rounds from the window `[lo, lo + W)` at `s`, cut to `W - 16m` bits, give the window
`[lo + 8m, lo + W - 8m)` at `s + 8m`. -/
theorem win_next {init : Int → Bool} {s m W R R' : Nat} {lo : Int} (hR : enc (evolve init s) lo W = R)
    (hm : 16 * m ≤ W) (h : shrLoop m R % 2 ^ (W - 16 * m) = R') :
    enc (evolve init (s + 8 * m)) (lo + ((8 * m : Nat) : Int)) (W - 16 * m) = R' := by
  rw [← h, shrLoop_eq, ← hR, show 16 * m = 2 * (8 * m) by omega]
  exact (shr_iter_mod init s lo W (8 * m) (by omega)).symm

/-! ### The single black cell -/

/-- The packed row of the single black cell at time `s`: cells `-s, …, s` in bits `0, …, 2s`. -/
def singleRow (s : Nat) : Nat := enc (evolve single s) (-(s : Int)) (2 * s + 1)

/-- The packed window `[-d, d]` of the single black cell's row at time `s`. -/
def coneWin (s d : Nat) : Nat := enc (evolve single s) (-(d : Int)) (2 * d + 1)

theorem single_white_outside : ∀ p : Int, (p < 0 ∨ 0 + ((0 : Nat) : Int) < p) → single p = false := by
  intro p hp
  exact decide_eq_false (by omega)

/-- The row at time 0 is the single black cell. -/
theorem single_row_zero : singleRow 0 = 1 := by
  apply Nat.eq_of_testBit_eq
  intro b
  unfold singleRow
  rw [testBit_enc]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · decide
  · rw [decide_eq_false (by omega), Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))).symm

/-- **A checkpoint of the single black cell's row**: if `m` rounds take the packed row at `s` to `R'`, then `R'` is
the packed row at `s + 8m`. -/
theorem single_row_next {s s' m R R' : Nat} (hs : s + 8 * m = s') (hR : singleRow s = R) (hm : expLoop m R = R') :
    singleRow s' = R' := by
  subst hs
  have e := row_next single_white_outside (s := s) (m := m) (R := R) (R' := R') (by
    rw [← hR]
    unfold singleRow
    congr 1 <;> omega) hm
  rw [← e]
  unfold singleRow
  congr 1 <;> omega

/-- The whole row at time `s` is the window `[-s, s]`. -/
theorem cone_win_of_row {s R : Nat} (hR : singleRow s = R) : coneWin s s = R := hR

/-- **A checkpoint of the light cone of `(s + d, 0)`**: if `m` rounds from the window `[-d, d]` at `s`, cut to
`W' = 2d' + 1` bits, give `R'`, where `d = d' + 8m`, then `R'` is the window `[-d', d']` at `s + 8m`. -/
theorem cone_win_next {s s' d d' m W' R R' : Nat} (hs : s + 8 * m = s') (hd : d' + 8 * m = d)
    (hW : 2 * d' + 1 = W') (hR : coneWin s d = R) (hm : shrLoop m R % 2 ^ W' = R') : coneWin s' d' = R' := by
  subst hs hd hW
  have hW : 2 * d' + 1 = 2 * (d' + 8 * m) + 1 - 16 * m := by omega
  rw [hW] at hm
  have e := win_next hR (by omega) hm
  rw [← e]
  unfold coneWin
  congr 1 <;> omega

/-- **The center cell off a packed row**: bit `s` of the packed row at time `s` is the official `c(s)`. -/
theorem center_of_row {s R : Nat} (hR : singleRow s = R) : Rule30Prize.center s = R.testBit s := by
  rw [← evolve_single_center, ← hR]
  unfold singleRow
  rw [testBit_enc, decide_eq_true (by omega), Bool.true_and]
  congr 1
  omega

/-- **The center cell off a window**: bit `d` of the window `[-d, d]` at time `s` is the official `c(s)`. -/
theorem center_of_cone_win {s d R : Nat} (hR : coneWin s d = R) : Rule30Prize.center s = R.testBit d := by
  rw [← evolve_single_center, ← hR]
  unfold coneWin
  rw [testBit_enc, decide_eq_true (by omega), Bool.true_and]
  congr 1
  omega

end PackedCone

end Rule30Open
