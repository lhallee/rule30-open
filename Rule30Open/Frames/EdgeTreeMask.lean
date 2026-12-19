module

public import Rule30Open.Frames.EdgeTreeCheck

/-!
# The branch tree on bit masks, sound for every power-of-two period, and the period-64 instance

`EdgeTreeCheck` explores the branch tree with columns read as lists. Here the first `2^k` values of a column are the
bits of one number (`mask`, value `i` at bit `i`), so that the kernel's accelerated arithmetic on numbers does the work.
The parity of a word is bit 0 of `foldR k`, which XORs the word with itself shifted right by `2^(k-1), ..., 2, 1`, and
bit `j` of `foldL k`, which XORs it with itself shifted left by `1, 2, ..., 2^(k-1)`, is the parity of its bits
`0, ..., j`; the next column is that prefix parity moved up one bit, complemented when it starts black (`integM`).

* `deadM k n v w`: true when every walk of columns of width `2^k` from `(v, w)` stops within `n` steps.
* `deadM_sound`: **for every `k` and every code with `iter (2^k) c = c`, no pair of consecutive columns is dead.**
* `period_64`: **a code with bit 0 black and `iter 64 c = c` is `rainA` or `rainB`**, from `EdgeTree.rain_or_branch`,
  `deadM_sound` and a kernel evaluation of `deadM 6 104` at the two branch states.
* `rain_of_return_128`: **a row white right of a black cell `r` that returns after `L` steps moved `L` cells right,
  with `L % 128 ≠ 0`, has the code `rainA` or `rainB` at `r`.**

The natural-language argument is `EdgeTreeMask.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open.Frames.EdgeTreeMask

open Rule30Open.Frames.EdgeTree
open Rule30Open.Frames.EdgeTreeCheck
open Ruliology.CellularAutomata.Rule30FrozenRuler (iter)

/-- The first `n` values of a sequence as the bits of a number: value `i` is bit `i`. -/
def mask (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if f 0 then 1 else 0) + 2 * mask (fun i => f (i + 1)) n

/-- `n` values alternating from `b`, as the bits of a number. -/
def altMask : Bool → Nat → Nat
  | _, 0 => 0
  | b, n + 1 => (if b then 1 else 0) + 2 * altMask (!b) n

/-- A number XOR itself shifted right by `s`. -/
def xs (s x : Nat) : Nat := x ^^^ (x >>> s)

/-- A number XOR itself shifted left by `s`. -/
def xl (s x : Nat) : Nat := x ^^^ (x <<< s)

/-- `xs` by `2^(k-1), ..., 2, 1` in turn. -/
def foldR : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => foldR k (xs (2 ^ k) x)

/-- `xl` by `1, 2, ..., 2^(k-1)` in turn. -/
def foldL : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => xl (2 ^ k) (foldL k x)

/-- The parity of bits `0, ..., 2^k - 1` of `x` (`parM_eq`). -/
def parM (k x : Nat) : Bool := foldR k x % 2 == 1

/-- The `2^k` values that start at `b` and flip after each set bit of `g`, as a number (`integM_testBit`). -/
def integM (k : Nat) (b : Bool) (g : Nat) : Nat :=
  ((if b then 2 ^ 2 ^ k - 1 else 0) ^^^ (foldL k g <<< 1)) % 2 ^ 2 ^ k

/-- True when no walk of columns of width `2^k` of length `fuel` starts at the pair `(v, w)`. -/
def deadM (k : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, v, w =>
    if parM k (w ||| v) then true
    else deadM k n w (integM k false (w ||| v)) && deadM k n w (integM k true (w ||| v))

/-! ### Parities of windows -/

/-- `f i` XOR `f (i + 1)` XOR ... XOR `f (i + n - 1)`. -/
def xr (f : Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => xor (f i) (xr f (i + 1) n)

/-- `f j` XOR `f (j - 1)` XOR ... over the first `n` of the positions `j, j - 1, ..., 0`. -/
def pw (f : Nat → Bool) (j : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => xor (pw f j n) (decide (n ≤ j) && f (j - n))

theorem xr_add (f : Nat → Bool) : ∀ a b i, xr f i (a + b) = xor (xr f i a) (xr f (i + a) b) := by
  intro a
  induction a with
  | zero => intro b i; simp [xr]
  | succ a ih =>
    intro b i
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [xr]
    rw [ih b (i + 1), Bool.xor_assoc, show i + 1 + a = i + (a + 1) by omega]

theorem xr_one (f : Nat → Bool) (i : Nat) : xr f i 1 = f i := by
  simp [xr]

theorem xr_succ (f : Nat → Bool) (i n : Nat) : xr f i (n + 1) = xor (xr f i n) (f (i + n)) := by
  rw [xr_add f n 1 i, xr_one]

theorem xr_congr (f g : Nat → Bool) :
    ∀ n i, (∀ j, i ≤ j → j < i + n → f j = g j) → xr f i n = xr g i n := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i h
    simp only [xr]
    rw [h i (Nat.le_refl i) (by omega), ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]

theorem xr_xor (f g : Nat → Bool) :
    ∀ n i, xr (fun j => xor (f j) (g j)) i n = xor (xr f i n) (xr g i n) := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    simp only [xr]
    rw [ih (i + 1)]
    generalize f i = a
    generalize g i = b
    generalize xr f (i + 1) n = c
    generalize xr g (i + 1) n = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xr_shift (f : Nat → Bool) (s : Nat) : ∀ n i, xr (fun j => f (s + j)) i n = xr f (s + i) n := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    simp only [xr]
    rw [ih (i + 1), Nat.add_assoc]

theorem pw_add (f : Nat → Bool) (j a : Nat) :
    ∀ b, pw f j (a + b) = xor (pw f j a) (decide (a ≤ j) && pw f (j - a) b) := by
  intro b
  induction b with
  | zero => simp [pw]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [pw]
    rw [ih]
    by_cases h : a ≤ j
    · by_cases h1 : a + b ≤ j
      · have h2 : b ≤ j - a := by omega
        simp only [h, h1, h2, decide_true, Bool.true_and, show j - (a + b) = j - a - b by omega,
          Bool.xor_assoc]
      · have h2 : ¬ b ≤ j - a := by omega
        simp [h, h1, h2]
    · have h1 : ¬ a + b ≤ j := by omega
      simp [h, h1]

theorem pw_tail (f : Nat → Bool) (j : Nat) : ∀ m, pw f j (j + 1 + m) = pw f j (j + 1) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    show xor (pw f j (j + 1 + m)) (decide (j + 1 + m ≤ j) && f (j - (j + 1 + m))) = pw f j (j + 1)
    rw [ih]
    simp [show ¬ (j + 1 + m ≤ j) by omega]

theorem pw_shift (f : Nat → Bool) (j : Nat) :
    ∀ n, n ≤ j + 1 → pw f (j + 1) n = pw (fun u => f (u + 1)) j n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [pw]
    rw [ih (by omega)]
    have h1 : n ≤ j + 1 := by omega
    have h2 : n ≤ j := by omega
    simp only [h1, h2, decide_true, Bool.true_and, show j + 1 - n = j - n + 1 by omega]

theorem pw_full (f : Nat → Bool) (j : Nat) : pw f j (j + 1) = xr f 0 (j + 1) := by
  induction j generalizing f with
  | zero => simp [pw, xr]
  | succ j ih =>
    show xor (pw f (j + 1) (j + 1)) (decide (j + 1 ≤ j + 1) && f (j + 1 - (j + 1))) =
      xor (f 0) (xr f 1 (j + 1))
    rw [pw_shift f j (j + 1) (Nat.le_refl _), ih (fun u => f (u + 1))]
    have hs : (fun u => f (u + 1)) = (fun u => f (1 + u)) := by
      funext u
      rw [Nat.add_comm]
    rw [hs, xr_shift f 1 (j + 1) 0]
    simp [Bool.xor_comm]

theorem pw_big (f : Nat → Bool) (j n : Nat) (h : j < n) : pw f j n = xr f 0 (j + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
  rw [pw_tail, pw_full]

/-! ### The folds -/

theorem xs_testBit (s x j : Nat) : (xs s x).testBit j = xor (x.testBit j) (x.testBit (s + j)) := by
  simp [xs, Nat.testBit_xor, Nat.testBit_shiftRight]

theorem xl_testBit (s x j : Nat) :
    (xl s x).testBit j = xor (x.testBit j) (decide (j ≥ s) && x.testBit (j - s)) := by
  simp [xl, Nat.testBit_xor, Nat.testBit_shiftLeft]

theorem foldR_testBit (k : Nat) : ∀ x i, (foldR k x).testBit i = xr x.testBit i (2 ^ k) := by
  induction k with
  | zero =>
    intro x i
    show x.testBit i = xr x.testBit i 1
    rw [xr_one]
  | succ k ih =>
    intro x i
    simp only [foldR]
    rw [ih]
    have hfun : (xs (2 ^ k) x).testBit = fun j => xor (x.testBit j) (x.testBit (2 ^ k + j)) := by
      funext j
      exact xs_testBit _ _ _
    rw [hfun, xr_xor, xr_shift (fun j => x.testBit j) (2 ^ k), Nat.pow_succ, Nat.mul_two, xr_add,
      Nat.add_comm (2 ^ k) i]

theorem foldL_testBit (x k : Nat) : ∀ j, (foldL k x).testBit j = pw x.testBit j (2 ^ k) := by
  induction k with
  | zero => intro j; simp [foldL, pw]
  | succ k ih =>
    intro j
    simp only [foldL]
    rw [xl_testBit, ih, ih, Nat.pow_succ, Nat.mul_two, pw_add]

theorem parM_eq (k x : Nat) : parM k x = xr x.testBit 0 (2 ^ k) := by
  rw [← foldR_testBit, Nat.testBit_zero]
  unfold parM
  cases h : foldR k x % 2 == 1 <;> simp_all

theorem integM_testBit (k : Nat) (b : Bool) (g i : Nat) :
    (integM k b g).testBit i = (decide (i < 2 ^ k) && xor b (xr g.testBit 0 i)) := by
  unfold integM
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i < 2 ^ k
  · simp only [hi, decide_true, Bool.true_and]
    have hb : (if b then 2 ^ 2 ^ k - 1 else 0).testBit i = b := by
      cases b
      · simp
      · simp [Nat.testBit_two_pow_sub_one, hi]
    rw [hb]
    cases i with
    | zero => simp [xr]
    | succ i =>
      have h1 : i + 1 - 1 = i := by omega
      have h2 : decide (i + 1 ≥ 1) = true := by simp
      rw [h1, h2, Bool.true_and, foldL_testBit, pw_big _ _ _ (by omega)]
  · simp [hi]

/-! ### Masks of columns -/

theorem mask_testBit (n : Nat) : ∀ (f : Nat → Bool) i, (mask f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => intro f i; simp [mask]
  | succ n ih =>
    intro f i
    cases i with
    | zero =>
      simp only [mask, Nat.testBit_zero]
      cases f 0 <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_add_one]
      have hd : (mask f (n + 1)) / 2 = mask (fun j => f (j + 1)) n := by
        simp only [mask]
        cases f 0 <;> simp <;> omega
      rw [hd, ih]
      simp

theorem mask_or (f g : Nat → Bool) (n : Nat) : mask f n ||| mask g n = mask (fun i => f i || g i) n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, mask_testBit, mask_testBit, mask_testBit]
  cases decide (i < n) <;> simp

theorem integ_xr (x g : Nat → Bool) (h : ∀ i, x (i + 1) = xor (x i) (g i)) :
    ∀ i, x i = xor (x 0) (xr g 0 i) := by
  intro i
  induction i with
  | zero => simp [xr]
  | succ i ih => rw [h i, ih, xr_succ, Nat.zero_add, Bool.xor_assoc]

theorem parM_mask (k : Nat) (g : Nat → Bool) : parM k (mask g (2 ^ k)) = xr g 0 (2 ^ k) := by
  rw [parM_eq]
  apply xr_congr
  intro j _ hj
  rw [mask_testBit]
  simp [show j < 2 ^ k by omega]

theorem integM_mask (k : Nat) (x g : Nat → Bool) (h : ∀ i, x (i + 1) = xor (x i) (g i)) :
    integM k (x 0) (mask g (2 ^ k)) = mask x (2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [integM_testBit, mask_testBit]
  by_cases hi : i < 2 ^ k
  · simp only [hi, decide_true, Bool.true_and]
    rw [integ_xr x g h i]
    congr 1
    apply xr_congr
    intro j _ hj
    rw [mask_testBit]
    simp [show j < 2 ^ k by omega]
  · simp [hi]

theorem mask_alt (f : Nat → Bool) (hf : Alt f) (n : Nat) : mask f n = altMask (f 0) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    show (if f 0 then 1 else 0) + 2 * mask (fun i => f (i + 1)) n =
      (if f 0 then 1 else 0) + 2 * altMask (!f 0) n
    rw [ih (fun i => f (i + 1)) (fun i => hf (i + 1)), hf 0]

/-! ### Soundness -/

theorem deadM_sound (c : Nat → Bool) (k : Nat) (hp : iter (2 ^ k) c = c) :
    ∀ n e, deadM k n (mask (col c e) (2 ^ k)) (mask (col c (e + 1)) (2 ^ k)) = true → False := by
  intro n
  induction n with
  | zero => intro e h; cases h
  | succ n ih =>
    intro e h
    have hg : mask (col c (e + 1)) (2 ^ k) ||| mask (col c e) (2 ^ k) =
        mask (fun i => col c (e + 1) i || col c e i) (2 ^ k) := mask_or _ _ _
    have step : ∀ i, col c (e + 2) (i + 1) = xor (col c (e + 2) i) (col c (e + 1) i || col c e i) :=
      fun i => col_succ c e i
    have close : col c (e + 2) (2 ^ k) = col c (e + 2) 0 := by
      show iter (2 ^ k) c (e + 2) = iter 0 c (e + 2)
      rw [hp]
      rfl
    have hx := integ_xr (col c (e + 2)) _ step (2 ^ k)
    rw [close] at hx
    have hpar : parM k (mask (fun i => col c (e + 1) i || col c e i) (2 ^ k)) = false := by
      rw [parM_mask]
      revert hx
      generalize col c (e + 2) 0 = a
      generalize xr (fun i => col c (e + 1) i || col c e i) 0 (2 ^ k) = p
      cases a <;> cases p <;> decide
    have hint := integM_mask k (col c (e + 2)) _ step
    simp only [deadM] at h
    rw [hg, hpar] at h
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    cases hx0 : col c (e + 2) 0
    · rw [hx0] at hint
      rw [hint] at h
      exact ih (e + 1) h.1
    · rw [hx0] at hint
      rw [hint] at h
      exact ih (e + 1) h.2

/-! ### Period 64 -/

theorem deadM_false : deadM 6 104 (altMask false 64) (altMask false 64) = true := by decide +kernel

theorem deadM_true : deadM 6 104 (altMask true 64) (altMask true 64) = true := by decide +kernel

theorem period_64 (c : Nat → Bool) (h0 : c 0 = true) (hp : iter 64 c = c) :
    c = Rule30Open.Frames.EdgePeriodFour.rainA ∨ c = Rule30Open.Frames.EdgePeriodFour.rainB := by
  rcases rain_or_branch c h0 with hr | ⟨j, _, ha, he⟩
  · exact hr
  · exfalso
    apply deadM_sound c 6 hp 104 j
    rw [he, mask_alt _ ha]
    cases col c j 0
    · exact deadM_false
    · exact deadM_true

theorem rain_of_return_128 (init : Int → Bool) (r : Int) (hr : ∀ p, r < p → init p = false)
    (h0 : init r = true) (L : Nat) (hL : L % 128 ≠ 0)
    (h : ∀ x, evolve init L (x + (L : Int)) = init x) :
    LightReturnRows.codeAt init r = Rule30Open.Frames.EdgePeriodFour.rainA ∨
      LightReturnRows.codeAt init r = Rule30Open.Frames.EdgePeriodFour.rainB := by
  have fac : ∃ a q : Nat, a ≤ 6 ∧ q % 2 = 1 ∧ L = 2 ^ a * q := by
    by_cases h6 : L % 64 = 0
    · exact ⟨6, L / 64, by omega, by omega, by show L = 64 * (L / 64); omega⟩
    by_cases h5 : L % 32 = 0
    · exact ⟨5, L / 32, by omega, by omega, by show L = 32 * (L / 32); omega⟩
    · obtain ⟨a, q, ha, hq, e⟩ := LightReturnClassified.factor_of_mod L h5
      exact ⟨a, q, by omega, hq, e⟩
  obtain ⟨a, q, ha, hq, rfl⟩ := fac
  have hp := LightReturnRows.pow_two_return init r hr a q hq h
  have hi := LightReturnRows.iter_code_of_return init r hr (2 ^ a) hp
  have e64 : 2 ^ a * 2 ^ (6 - a) = 64 := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' ha]
  have h64 := LightReturnClassified.iter_mul_of (LightReturnRows.codeAt init r) (2 ^ a) hi (2 ^ (6 - a))
  rw [e64] at h64
  have hc0 : LightReturnRows.codeAt init r 0 = true := by
    show init (r - ((0 : Nat) : Int)) = true
    simpa using h0
  exact period_64 _ hc0 h64

end Rule30Open.Frames.EdgeTreeMask
