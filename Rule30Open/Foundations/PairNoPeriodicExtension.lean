module

public import Rule30Open.Foundations.PairWhiteDensity

/-!
# The core pair of the two-column bound has no time-periodic right extension

The two-column bound `10 n ≤ 18 W + 18` (`PairWhiteDensity.pair_white`) is attained in density only along the
9-periodic core pair

  `x = 011111111`, `y = 110101010`  (`0` white, `1` black; column `a` is `x`, column `a + 1` is `y`).

Whether some orbit has these two columns at all times is open. This module proves:

* `no_periodic_right_extension`: in an orbit whose columns `a, a + 1` read `x, y` (from any phase `k`) at all
  times, the columns `a, a + 1, a + 2, ...` do not share a time period;
* `no_eventually_periodic_right_extension`: the same when `x, y` and the common period only hold from some time on.

Rule 30 solved for its left cell gives the column map `(u, v) ↦ (leftCol u v, u)`, with
`(c_j, c_{j+1}) = colMap (c_{j+1}, c_{j+2})` for the columns `c_j` of the orbit (`c_0 = x`, `c_1 = y`). If all
columns had the period `P`, two pairs `(c_J, c_{J+1})`, `(c_{J'}, c_{J'+1})`, `J < J'`, would coincide
(pigeonhole on the `4^P` periodic pairs), so `(x, y) = colMap^[J' - J] (x, y)`. On 9-periodic columns the orbit
of `(x, y)` under the column map has preperiod 12 and cycle length 135 and never returns to `(x, y)` (`cycle`,
`noRet_146`: kernel computations).

The natural-language argument is `PairNoPeriodicExtension.md`, beside this file.
-/

set_option Elab.async false

@[expose] public section

namespace Rule30Open

namespace PairNoPeriodicExtension

open Ruliology.CellularAutomata.Rule30Jen
open Rule30Open.PairWhiteDensity

/-- Column `x = 011111111` of the core pair at time `i` (`true` = black). -/
def xc (i : Nat) : Bool := i % 9 != 0

/-- Column `y = 110101010` of the core pair at time `i`. -/
def yc (i : Nat) : Bool := i % 9 == 0 || i % 9 == 1 || i % 9 == 3 || i % 9 == 5 || i % 9 == 7

/-- `n`-fold iteration. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iter f n (f a)

theorem iter_add {α : Type} (f : α → α) (m : Nat) : ∀ n a, iter f (m + n) a = iter f m (iter f n a)
  | 0, _ => rfl
  | n + 1, a => by
    show iter f (m + n) (f a) = iter f m (iter f n (f a))
    exact iter_add f m n (f a)

/-- The column to the left of two columns `u, v`: Rule 30 solved for its left cell. -/
def leftCol (u v : Nat → Bool) : Nat → Bool := fun t => xor (u (t + 1)) (u t || v t)

/-- The column map `(u, v) ↦ (leftCol u v, u)`. -/
def colMap (p : (Nat → Bool) × (Nat → Bool)) : (Nat → Bool) × (Nat → Bool) := (leftCol p.1 p.2, p.1)

/-- A 9-periodic column: its cells at the phases `0 .. 8`. -/
structure W9 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
deriving DecidableEq

/-- The cell of a 9-periodic column at phase `r` (`r < 9`). -/
def W9.get (w : W9) : Nat → Bool
  | 0 => w.b0
  | 1 => w.b1
  | 2 => w.b2
  | 3 => w.b3
  | 4 => w.b4
  | 5 => w.b5
  | 6 => w.b6
  | 7 => w.b7
  | _ => w.b8

/-- The column map on 9-periodic columns. -/
def wMap (p : W9 × W9) : W9 × W9 :=
  (⟨xor p.1.b1 (p.1.b0 || p.2.b0), xor p.1.b2 (p.1.b1 || p.2.b1), xor p.1.b3 (p.1.b2 || p.2.b2),
    xor p.1.b4 (p.1.b3 || p.2.b3), xor p.1.b5 (p.1.b4 || p.2.b4), xor p.1.b6 (p.1.b5 || p.2.b5),
    xor p.1.b7 (p.1.b6 || p.2.b6), xor p.1.b8 (p.1.b7 || p.2.b7), xor p.1.b0 (p.1.b8 || p.2.b8)⟩, p.1)

/-- The core pair `(x, y)` at phase 0. -/
def core : W9 × W9 :=
  (⟨false, true, true, true, true, true, true, true, true⟩,
   ⟨true, true, false, true, false, true, false, true, false⟩)

/-- The 9-periodic column `w` read from phase `k`. -/
def seqW (w : W9) (k : Nat) : Nat → Bool := fun t => w.get ((t + k) % 9)

theorem cases9 {r : Nat} (h : r < 9) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega

theorem xc_eq (k t : Nat) : xc (t + k) = seqW core.1 k t := by
  unfold xc seqW
  have h : (t + k) % 9 < 9 := Nat.mod_lt _ (by omega)
  generalize (t + k) % 9 = r at h ⊢
  rcases cases9 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem yc_eq (k t : Nat) : yc (t + k) = seqW core.2 k t := by
  unfold yc seqW
  have h : (t + k) % 9 < 9 := Nat.mod_lt _ (by omega)
  generalize (t + k) % 9 = r at h ⊢
  rcases cases9 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The column map commutes with reading 9-periodic columns. -/
theorem colMap_seqW (u v : W9) (k : Nat) :
    colMap (seqW u k, seqW v k) = (seqW (wMap (u, v)).1 k, seqW (wMap (u, v)).2 k) := by
  refine Prod.ext ?_ rfl
  funext t
  show xor (u.get ((t + 1 + k) % 9)) (u.get ((t + k) % 9) || v.get ((t + k) % 9)) =
    (wMap (u, v)).1.get ((t + k) % 9)
  have h1 : (t + 1 + k) % 9 = ((t + k) % 9 + 1) % 9 := by omega
  rw [h1]
  have h : (t + k) % 9 < 9 := Nat.mod_lt _ (by omega)
  generalize (t + k) % 9 = r at h ⊢
  rcases cases9 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem colMap_iter (k : Nat) : ∀ (n : Nat) (p : W9 × W9),
    iter colMap n (seqW p.1 k, seqW p.2 k) = (seqW (iter wMap n p).1 k, seqW (iter wMap n p).2 k)
  | 0, _ => rfl
  | n + 1, p => by
    show iter colMap n (colMap (seqW p.1 k, seqW p.2 k)) = (seqW (iter wMap n (wMap p)).1 k,
      seqW (iter wMap n (wMap p)).2 k)
    rw [colMap_seqW]
    exact colMap_iter k n (wMap p)

theorem seqW_inj {u v : W9} {k : Nat} (h : seqW u k = seqW v k) : u = v := by
  have hg : ∀ r, r < 9 → u.get r = v.get r := by
    intro r hr
    have h' := congrFun h (9 - k % 9 + r)
    unfold seqW at h'
    have e : (9 - k % 9 + r + k) % 9 = r := by omega
    rwa [e] at h'
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8⟩ := u
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
  have h0 := hg 0 (by omega)
  have h1 := hg 1 (by omega)
  have h2 := hg 2 (by omega)
  have h3 := hg 3 (by omega)
  have h4 := hg 4 (by omega)
  have h5 := hg 5 (by omega)
  have h6 := hg 6 (by omega)
  have h7 := hg 7 (by omega)
  have h8 := hg 8 (by omega)
  simp only [W9.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8
  rfl

/-- Walks `n` steps of the column map from `q` and checks that the core pair is never met. -/
def noRet : Nat → W9 × W9 → Bool
  | 0, _ => true
  | n + 1, q => !(decide (wMap q = core)) && noRet n (wMap q)

/-- **Kernel computation**: the first 146 images of the core pair differ from it. -/
theorem noRet_146 : noRet 146 core = true := by decide +kernel

/-- **Kernel computation**: preperiod 12, cycle length 135. -/
theorem cycle : iter wMap 147 core = iter wMap 12 core := by decide +kernel

theorem noRet_spec : ∀ (n : Nat) (q : W9 × W9), noRet n q = true →
    ∀ d, 1 ≤ d → d ≤ n → iter wMap d q ≠ core
  | 0, _, _, d, h1, h2 => by omega
  | n + 1, q, h, d, h1, h2 => by
    simp only [noRet, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨hq, hn⟩ := h
    rcases Nat.lt_or_ge d 2 with hd | hd
    · have e : d = 1 := by omega
      subst e
      exact hq
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      exact noRet_spec n (wMap q) hn d' (by omega) (by omega)

theorem iter_reduce (n : Nat) : iter wMap (n + 147) core = iter wMap (n + 12) core := by
  rw [iter_add, iter_add, cycle]

/-- The column map never brings the core pair back to itself. -/
theorem never_returns (d : Nat) (hd : 1 ≤ d) : iter wMap d core ≠ core := by
  by_cases h : d ≤ 146
  · exact noRet_spec 146 core noRet_146 d hd h
  · have e : d = (d - 147) + 147 := by omega
    rw [e, iter_reduce]
    exact never_returns (d - 147 + 12) (by omega)
termination_by d
decreasing_by omega

theorem periodic_mod {g : Nat → Bool} {P : Nat} (hP : 0 < P) (h : ∀ t, g (t + P) = g t) (t : Nat) :
    g t = g (t % P) := by
  by_cases ht : t < P
  · rw [Nat.mod_eq_of_lt ht]
  · have e : t = (t - P) + P := by omega
    rw [e, h, Nat.add_mod_right]
    exact periodic_mod hP h (t - P)
termination_by t
decreasing_by omega

/-- \`1\` for a black cell. -/
def bitv (b : Bool) : Nat := if b then 1 else 0

/-- Binary code of the cells \`g 0 .. g (n - 1)\`. -/
def enc (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * enc g n + bitv (g n)

theorem bitv_le (b : Bool) : bitv b ≤ 1 := by cases b <;> decide

theorem enc_lt (g : Nat → Bool) : ∀ n, enc g n < 2 ^ n
  | 0 => by show 0 < 1; exact Nat.one_pos
  | n + 1 => by
    have ih := enc_lt g n
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hb := bitv_le (g n)
    show 2 * enc g n + bitv (g n) < 2 ^ (n + 1)
    rw [e]
    omega

theorem enc_inj (g h : Nat → Bool) : ∀ n, enc g n = enc h n → ∀ i, i < n → g i = h i
  | 0, _, i, hi => by omega
  | n + 1, e, i, hi => by
    have e' : 2 * enc g n + bitv (g n) = 2 * enc h n + bitv (h n) := e
    have hb1 := bitv_le (g n)
    have hb2 := bitv_le (h n)
    have hb : bitv (g n) = bitv (h n) := by omega
    have ha : enc g n = enc h n := by omega
    by_cases hin : i < n
    · exact enc_inj g h n ha i hin
    · have hi' : i = n := by omega
      subst hi'
      cases hg : g i <;> cases hh : h i
      · rfl
      · rw [hg, hh] at hb; exact absurd hb (by decide)
      · rw [hg, hh] at hb; exact absurd hb (by decide)
      · rfl

/-- Pigeonhole: `M + 1` values below `M` repeat. -/
theorem pigeon : ∀ (M : Nat) (g : Nat → Nat), (∀ i, i ≤ M → g i < M) → ∃ i j, i < j ∧ j ≤ M ∧ g i = g j
  | 0, g, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | M + 1, g, h => by
    by_cases hv : ∃ i, i ≤ M ∧ g i = g (M + 1)
    · obtain ⟨i, hi, e⟩ := hv
      exact ⟨i, M + 1, by omega, Nat.le_refl _, e⟩
    · have hv' : ∀ i, i ≤ M → g i ≠ g (M + 1) := fun i hi e => hv ⟨i, hi, e⟩
      have h' : ∀ i, i ≤ M → (fun i => if g i > g (M + 1) then g i - 1 else g i) i < M := by
        intro i hi
        have a1 := h i (by omega)
        have a2 := h (M + 1) (Nat.le_refl _)
        have a3 := hv' i hi
        show (if g i > g (M + 1) then g i - 1 else g i) < M
        split <;> omega
      obtain ⟨i, j, hij, hj, e⟩ := pigeon M _ h'
      refine ⟨i, j, hij, by omega, ?_⟩
      have a1 := hv' i (by omega)
      have a2 := hv' j hj
      have e2 : (if g i > g (M + 1) then g i - 1 else g i) = (if g j > g (M + 1) then g j - 1 else g j) := e
      split at e2 <;> split at e2 <;> omega

theorem xor_rule (l c r : Bool) : l = xor (rule l c r) (c || r) := by
  cases l <;> cases c <;> cases r <;> rfl

/-- **No time-periodic right extension.** If the columns `a, a + 1` of an orbit read the core pair `x, y` from
phase `k` at all times, the columns `a, a + 1, a + 2, ...` do not share a time period. -/
theorem no_periodic_right_extension (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) (k P : Nat) (hP : 0 < P)
    (hx : ∀ t, f t a = xc (t + k)) (hy : ∀ t, f t (a + 1) = yc (t + k))
    (hper : ∀ j : Nat, ∀ t, f (t + P) (a + j) = f t (a + j)) : False := by
  let col : Nat → Nat → Bool := fun j t => f t (a + j)
  have hrule : ∀ j, colMap (col (j + 1), col (j + 1 + 1)) = (col j, col (j + 1)) := by
    intro j
    refine Prod.ext ?_ rfl
    funext t
    show xor (f (t + 1) (a + ↑(j + 1))) (f t (a + ↑(j + 1)) || f t (a + ↑(j + 1 + 1))) = f t (a + ↑j)
    have h := congrFun (hf t) (a + ↑(j + 1))
    simp only [step] at h
    have e1 : a + ↑(j + 1) - 1 = a + ↑j := by omega
    have e2 : a + ↑(j + 1) + 1 = a + ↑(j + 1 + 1) := by omega
    rw [e1, e2] at h
    rw [h]
    exact (xor_rule _ _ _).symm
  have hiter : ∀ J, iter colMap J (col J, col (J + 1)) = (col 0, col 1) := by
    intro J
    induction J with
    | zero => rfl
    | succ J ih =>
      show iter colMap J (colMap (col (J + 1), col (J + 1 + 1))) = (col 0, col 1)
      rw [hrule J]
      exact ih
  have hcore : (col 0, col 1) = (seqW core.1 k, seqW core.2 k) := by
    refine Prod.ext ?_ ?_
    · funext t
      show f t (a + ↑(0 : Nat)) = _
      rw [show a + ↑(0 : Nat) = a by omega, hx, xc_eq]
    · funext t
      show f t (a + ↑(1 : Nat)) = _
      rw [show a + ↑(1 : Nat) = a + 1 by omega, hy, yc_eq]
  have hmod : ∀ j t, col j t = col j (t % P) := fun j => periodic_mod hP (fun t => hper j t)
  have key : ∀ J J', J < J' → col J = col J' → col (J + 1) = col (J' + 1) → False := by
    intro J J' hlt e0 e1
    obtain ⟨d, rfl⟩ : ∃ d, J' = d + J := ⟨J' - J, by omega⟩
    have h1 := hiter (d + J)
    rw [← e0, ← e1, iter_add, hiter J, hcore, colMap_iter] at h1
    have ha := seqW_inj (congrArg Prod.fst h1)
    have hb := seqW_inj (congrArg Prod.snd h1)
    exact never_returns d (by omega) (Prod.ext ha hb)
  -- the pair (c_J, c_{J+1}) on the times 0 .. P - 1, as one function on 0 .. 2 P - 1
  let pf : Nat → Nat → Bool := fun J i => if i < P then col J i else col (J + 1) (i - P)
  obtain ⟨J, J', hlt, _, heq⟩ := pigeon (2 ^ (2 * P)) (fun J => enc (pf J) (2 * P))
    (fun J _ => enc_lt (pf J) (2 * P))
  have hagree := enc_inj (pf J) (pf J') (2 * P) heq
  have e0 : col J = col J' := by
    funext t
    rw [hmod J t, hmod J' t]
    have hl : t % P < P := Nat.mod_lt _ hP
    have := hagree (t % P) (by omega)
    simp only [pf, hl, ↓reduceIte] at this
    exact this
  have e1 : col (J + 1) = col (J' + 1) := by
    funext t
    rw [hmod (J + 1) t, hmod (J' + 1) t]
    have hl : t % P < P := Nat.mod_lt _ hP
    have := hagree (t % P + P) (by omega)
    have hn : ¬ (t % P + P < P) := by omega
    simp only [pf, hn, ↓reduceIte, Nat.add_sub_cancel] at this
    exact this
  exact key J J' hlt e0 e1

/-- **No eventually periodic right extension.** If from time `T` on the columns `a, a + 1` of an orbit read the
core pair from phase `k`, the columns `a, a + 1, a + 2, ...` are not eventually periodic with a common period. -/
theorem no_eventually_periodic_right_extension (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) (k P T : Nat)
    (hP : 0 < P) (hx : ∀ t, T ≤ t → f t a = xc (t + k)) (hy : ∀ t, T ≤ t → f t (a + 1) = yc (t + k))
    (hper : ∀ j : Nat, ∀ t, T ≤ t → f (t + P) (a + j) = f t (a + j)) : False := by
  refine no_periodic_right_extension (fun t => f (t + T)) ?_ a (T + k) P hP ?_ ?_ ?_
  · intro t
    show f (t + 1 + T) = step (f (t + T))
    rw [show t + 1 + T = t + T + 1 by omega]
    exact hf (t + T)
  · intro t
    show f (t + T) a = xc (t + (T + k))
    rw [hx (t + T) (by omega), show t + T + k = t + (T + k) by omega]
  · intro t
    show f (t + T) (a + 1) = yc (t + (T + k))
    rw [hy (t + T) (by omega), show t + T + k = t + (T + k) by omega]
  · intro j t
    show f (t + P + T) (a + j) = f (t + T) (a + j)
    rw [show t + P + T = t + T + P by omega]
    exact hper j (t + T) (by omega)

end PairNoPeriodicExtension

end Rule30Open
