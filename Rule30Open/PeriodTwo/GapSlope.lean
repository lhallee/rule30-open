module

public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# `Q01Gap` and `CQ01Empty` from a slope bound on the white runs of the sideways columns

A column `y` of the zero-boundary left half (its column `-1`) is in the class of a law `P` from the double step `s1`
(`ClassCol P y s1`) when it is black at the even times from `2 s1` on, white at `2 s1 + 1`, and the complement of its
values at the odd times, `fun s => !y (2 * s + 1)`, satisfies `P` from `s1` on. The kit's `recon y k` is column `k` of
the history that `y` rebuilds sideways beside the white wall. `FirstRunBound P k R` says that column `k` of every column
of the class has a black cell among the first `R` times from `2 s1`, and `FirstSlope P`, the slope hypothesis, that for
every `C` some `k` and `R` with `C + R ≤ k` have `FirstRunBound P k R`. `ZeroRunBound P k R` and `Slope P` ask the same
of every window of `R` times from `2 s1` on. The slope hypothesis is open for `GapOK` and for `TwoWordsOK`.

* **The reduction.** `Q01Class_of_firstSlope`: `FirstSlope P` implies `Q01Class P`, that no finitely supported
  constrained start has free bits whose complement satisfies `P` from some step on. The kit's main branch states two
  such classes, `GapOK` (each black cell followed by the next at distance `3` or `5`) and its refinement `TwoWordsOK`,
  with the open `Q01Gap` and `Q01TwoWords`; the pinned kit has neither, so `Rule30Open.GateTrapKit` restates them
  verbatim. `Q01Gap_of_firstSlope` and `Q01TwoWords_of_firstSlope` are the two instances.
* **`CQ01Empty`.** `CQ01Empty_of_firstSlope` and `CQ01Empty_of_twoWordsSlope`: with the law of the free bits of
  `Psi empty` from the step `146` (`156`) on, which kit main proves (`Rule30GateTrap.u_empty_gaps`,
  `Rule30GateTrapWords.TwoWordsOK_of_entry`) and which is a hypothesis here, the slope hypothesis gives `CQ01Empty`.
* **Regeneration.** `regeneration`: one bound `FirstRunBound P k R0` puts a black cell of `Psi R` at a depth in
  `(d, k + 2 s1 + R0)` whenever `d + 2 s1 + R0 ≤ k`, for every right half `R` whose `u R` is black at `s1` and
  satisfies `P` from `s1` on.
* **Linear bounds.** `firstSlope_of_linear`: bounds `p k / q + β` with `p < q` at every depth `k ≥ k0` give
  `FirstSlope P`. Column `0` is white, so no bound holds at depth `0` for a class with a column
  (`not_firstRunBound_zero`), and the hypothesis can hold only with `k0 ≥ 1`; at the depths `1` and `2` the bound `1`
  holds for every law (`firstRunBound_one`, `firstRunBound_two`).
* **Without a law.** `Free`, the class with no law, has `Q01Class Free ↔ Q01` (`Q01Class_free_iff`), and the slope
  hypothesis is false for it (`not_firstSlope_free`), so the route needs a law of the free bits.
  `FirstRunBound Free k R` is false at every depth `k ≥ 3` other than `6` (`not_firstRunBound_free`) and
  `ZeroRunBound Free k R` at every depth `k ≥ 2` (`not_zeroRunBound_free`, so `not_slope_free`), for every `R`:
  column `k` of the alternating column is white at every time for odd `k ≥ 3`, and column `k` of the column white
  only at time `1` is white at every time for `k = 4` and every even `k ≥ 8`, and at every time from `2` on for every
  even `k`.

The natural-language argument is `GapSlope.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

namespace GateTrapKit

open Ruliology.CellularAutomata Rule30ZeroBoundary

/-! ### The kit's definitions (kit main `Rule30GateTrap` and `Rule30GateTrapWords`, commit 319ab7f, verbatim) -/

def GapOK (g : Nat → Bool) (s : Nat) : Prop :=
  g s = true → (g (s + 1) = false ∧ g (s + 2) = false ∧ g (s + 3) = true) ∨
    (g (s + 1) = false ∧ g (s + 2) = false ∧ g (s + 3) = false ∧ g (s + 4) = false ∧
      g (s + 5) = true)

def Q01Gap : Prop := ∀ L : Nat → Bool, FinSupp L → InX L →
  ¬ ∃ s0, ∀ s, s0 ≤ s → GapOK (fun s => !zrow L (2 * s + 1) 1) s

def gapWord : List Nat → List Bool
  | [] => [true]
  | g :: gs => true :: (List.replicate (g - 1) false ++ gapWord gs)

def Reads (v : Nat → Bool) (s : Nat) (w : List Bool) : Prop :=
  ∀ i, i < w.length → v (s + i) = w.getD i false

def TwoWordsOK (g : Nat → Bool) (s : Nat) : Prop :=
  GapOK g s ∧ ¬ Reads g s (gapWord [3, 3]) ∧ ¬ Reads g s (gapWord [3, 5, 5, 3])

def Q01TwoWords : Prop := ∀ L : Nat → Bool, FinSupp L → InX L →
  ¬ ∃ s0, ∀ s, s0 ≤ s → TwoWordsOK (fun s => !zrow L (2 * s + 1) 1) s

end GateTrapKit

namespace GapSlope

open Ruliology.CellularAutomata Rule30Jen Rule30ZeroBoundary Rule30PeriodTwoSideways GateTrapKit

/-! ### Classes of columns and the slope hypothesis -/

/-- A law of the free bits: a property of the complement `g` of the free bits at the double step `s`. -/
abbrev Law := (Nat → Bool) → Nat → Prop

/-- A column `-1` of the class of `P` from the double step `s1`. -/
def ClassCol (P : Law) (y : Nat → Bool) (s1 : Nat) : Prop :=
  (∀ s, s1 ≤ s → y (2 * s) = true) ∧ y (2 * s1 + 1) = false ∧
    ∀ s, s1 ≤ s → P (fun s => !y (2 * s + 1)) s

/-- Column `k` of every column of the class has a black cell among the first `R` times from `2 s1`. -/
def FirstRunBound (P : Law) (k R : Nat) : Prop :=
  ∀ y s1, ClassCol P y s1 → ∃ i, i < R ∧ recon y k (2 * s1 + i) = true

/-- Column `k` of every column of the class has a black cell in every window of `R` times from `2 s1` on. -/
def ZeroRunBound (P : Law) (k R : Nat) : Prop :=
  ∀ y s1, ClassCol P y s1 → ∀ a, 2 * s1 ≤ a → ∃ i, i < R ∧ recon y k (a + i) = true

/-- **The slope hypothesis** (open for `GapOK` and `TwoWordsOK`). -/
def FirstSlope (P : Law) : Prop := ∀ C, ∃ k R, C + R ≤ k ∧ FirstRunBound P k R

/-- The slope hypothesis for every window. -/
def Slope (P : Law) : Prop := ∀ C, ∃ k R, C + R ≤ k ∧ ZeroRunBound P k R

/-- The form of `Q01` for the class of `P`. -/
def Q01Class (P : Law) : Prop := ∀ L : Nat → Bool, FinSupp L → InX L →
  ¬ ∃ s0, ∀ s, s0 ≤ s → P (fun s => !zrow L (2 * s + 1) 1) s

theorem Q01Class_gap : Q01Class GapOK = Q01Gap := rfl

theorem Q01Class_twoWords : Q01Class TwoWordsOK = Q01TwoWords := rfl

theorem firstRunBound_of_zeroRunBound {P : Law} {k R : Nat} (h : ZeroRunBound P k R) : FirstRunBound P k R :=
  fun y s1 hy => h y s1 hy (2 * s1) (Nat.le_refl _)

theorem firstSlope_of_slope {P : Law} (h : Slope P) : FirstSlope P := fun C => by
  obtain ⟨k, R, hkR, hb⟩ := h C
  exact ⟨k, R, hkR, firstRunBound_of_zeroRunBound hb⟩

/-- Column `0` is white, so no bound holds at depth `0` for a class with a column. -/
theorem not_firstRunBound_zero {P : Law} {y : Nat → Bool} {s1 : Nat} (hy : ClassCol P y s1) (R : Nat) :
    ¬ FirstRunBound P 0 R := by
  intro h
  obtain ⟨i, _, hi⟩ := h y s1 hy
  rw [recon] at hi
  exact absurd hi (by decide)

/-- Column `1` is the column itself, black at `2 s1`. -/
theorem firstRunBound_one (P : Law) : FirstRunBound P 1 1 := fun y s1 hy =>
  ⟨0, Nat.one_pos, by rw [recon, Nat.add_zero]; exact hy.1 s1 (Nat.le_refl _)⟩

/-- Column `2` is black at `2 s1`, where it is `y (2 s1 + 1) ⊕ y (2 s1)`, white against black. -/
theorem firstRunBound_two (P : Law) : FirstRunBound P 2 1 := fun y s1 hy => by
  refine ⟨0, Nat.one_pos, ?_⟩
  show xor (y (2 * s1 + 1)) (y (2 * s1) || false) = true
  rw [hy.2.1, hy.1 s1 (Nat.le_refl _)]
  rfl

/-! ### The reduction -/

/-- **The reduction.** A finitely supported start of width `W` has column `k` white at the times below `k - W` (the
light cone), so the run of column `k` from the first double step `s1 ≥ s0` at which the free bit is white is at least
`k - W - 2 s1` long; the slope hypothesis gives a depth where it is shorter. If no such `s1` exists, the free bits are
eventually black, which Jen's theorem excludes. -/
theorem Q01Class_of_firstSlope (P : Law) (h : FirstSlope P) : Q01Class P := by
  intro L hfin hX hex
  obtain ⟨s0, hP⟩ := hex
  obtain ⟨W, hW⟩ := hfin
  by_cases hall : ∀ s, s0 ≤ s → zrow L (2 * s + 1) 1 = true
  · apply free_not_eventuallyPeriodic ⟨W, hW⟩ hX
    refine ⟨s0, 1, Nat.one_pos, fun s hs => ?_⟩
    show zrow L (2 * (s + 1) + 1) 1 = zrow L (2 * s + 1) 1
    rw [hall s hs, hall (s + 1) (by omega)]
  · have hex1 : ∃ s1, s0 ≤ s1 ∧ zrow L (2 * s1 + 1) 1 = false := by
      refine Classical.byContradiction fun hno => hall fun s hs => ?_
      cases hb : zrow L (2 * s + 1) 1
      · exact absurd ⟨s, hs, hb⟩ hno
      · rfl
    obtain ⟨s1, hs1, hy⟩ := hex1
    obtain ⟨k, R, hkR, hb⟩ := h (W + 2 * s1)
    have hcol : ClassCol P (fun t => zrow L t 1) s1 :=
      ⟨fun s _ => hX s, hy, fun s hs => hP s (by omega)⟩
    obtain ⟨i, hi, hrec⟩ := hb _ s1 hcol
    rw [← history_eq_recon L k (2 * s1 + i), zrow_fin hW (2 * s1 + i) k (by omega)] at hrec
    exact absurd hrec (by decide)

/-- **`Q01Gap` from the slope hypothesis of the gap class.** -/
theorem Q01Gap_of_firstSlope (h : FirstSlope GapOK) : Q01Gap :=
  Q01Class_of_firstSlope GapOK h

/-- **`Q01TwoWords` from the slope hypothesis of its class.** -/
theorem Q01TwoWords_of_firstSlope (h : FirstSlope TwoWordsOK) : Q01TwoWords :=
  Q01Class_of_firstSlope TwoWordsOK h

/-! ### `CQ01Empty` -/

/-- The free bits of `Psi R` are the complement of `u R`. -/
theorem free_compl_eq (R : Nat → Bool) : (fun s => !zrow (Psi R) (2 * s + 1) 1) = u R := by
  funext s
  rw [Psi_free]
  show (!!u R s) = u R s
  cases u R s <;> rfl

/-- `Psi R` is not finitely supported once `u R` satisfies the law from some step on. -/
theorem not_finSupp_Psi_of_firstSlope (P : Law) (h : FirstSlope P) (R : Nat → Bool) {s0 : Nat}
    (hP : ∀ s, s0 ≤ s → P (u R) s) : ¬ FinSupp (Psi R) := by
  intro hfin
  refine Q01Class_of_firstSlope P h _ hfin (Psi_inX R) ⟨s0, fun s hs => ?_⟩
  rw [free_compl_eq]
  exact hP s hs

/-- **`CQ01Empty` from the slope hypothesis of the gap class**, given the gap law of `u empty` from `146` on, which
is kit main's `Rule30GateTrap.u_empty_gaps`. -/
theorem CQ01Empty_of_firstSlope (h : FirstSlope GapOK) (hgaps : ∀ s, 146 ≤ s → GapOK (u empty) s) :
    CQ01Empty :=
  not_finSupp_Psi_of_firstSlope GapOK h empty hgaps

/-- **`CQ01Empty` from the slope hypothesis of the class `TwoWordsOK`**, given the law of `u empty` from `156` on,
which is kit main's `Rule30GateTrapWords.TwoWordsOK_of_entry` with `Rule30GateTrap.entry_empty`. -/
theorem CQ01Empty_of_twoWordsSlope (h : FirstSlope TwoWordsOK)
    (hwords : ∀ s, 156 ≤ s → TwoWordsOK (u empty) s) : CQ01Empty :=
  not_finSupp_Psi_of_firstSlope TwoWordsOK h empty hwords

/-! ### Regeneration and linear bounds -/

/-- **Regeneration from one bound.** If `Psi R` were white at every depth in `(d, k + 2 s1 + R0)`, the start cut at
depth `d` would have the same column `-1` at the times that column `k` reads at `2 s1, …, 2 s1 + R0 - 1`, and its
column `k` is white there by the light cone. -/
theorem regeneration (P : Law) {R : Nat → Bool} {s1 k R0 d : Nat} (hb : FirstRunBound P k R0)
    (h1 : u R s1 = true) (hP : ∀ s, s1 ≤ s → P (u R) s) (hk : d + 2 * s1 + R0 ≤ k) :
    ∃ j, d < j ∧ j < k + 2 * s1 + R0 ∧ Psi R j = true := by
  refine Classical.byContradiction fun hno => ?_
  have hz : ∀ j, d < j → j < k + 2 * s1 + R0 → Psi R j = false := by
    intro j hj1 hj2
    cases hPsi : Psi R j
    · rfl
    · exact absurd ⟨j, hj1, hj2, hPsi⟩ hno
  have hagree : ∀ t, t + 2 ≤ k + 2 * s1 + R0 →
      zrow (truncate (Psi R) d) t 1 = zrow (Psi R) t 1 := by
    intro t ht
    apply zrow_light_cone t 1
    intro i _ hi2
    unfold truncate
    by_cases hid : i ≤ d
    · simp [hid]
    · rw [hz i (by omega) (by omega)]
      simp
  have hcol : ClassCol P (fun t => zrow (Psi R) t 1) s1 := by
    refine ⟨fun s _ => Psi_inX R s, ?_, fun s hs => ?_⟩
    · show zrow (Psi R) (2 * s1 + 1) 1 = false
      rw [Psi_free]
      show (!u R s1) = false
      rw [h1]; rfl
    · rw [free_compl_eq]
      exact hP s hs
  obtain ⟨i, hi, hrec⟩ := hb _ s1 hcol
  have e : recon (fun t => zrow (truncate (Psi R) d) t 1) k (2 * s1 + i) =
      recon (fun t => zrow (Psi R) t 1) k (2 * s1 + i) :=
    recon_local k (2 * s1 + i) fun j hj => hagree _ (by omega)
  rw [← e, ← history_eq_recon (truncate (Psi R) d) k (2 * s1 + i),
    zrow_fin (truncate_fin (Psi R) d) (2 * s1 + i) k (by omega)] at hrec
  exact absurd hrec (by decide)

/-- **Linear bounds give the slope hypothesis.** The bounds are asked from a depth `k0` on (none holds at depth `0`,
`not_firstRunBound_zero`). At the depth `k = q (C + β + k0)`, which is at least `k0`, the bound is
`p (C + β + k0) + β`. -/
theorem firstSlope_of_linear (P : Law) {p q β k0 : Nat} (hpq : p < q)
    (hb : ∀ k, k0 ≤ k → FirstRunBound P k (p * k / q + β)) : FirstSlope P := by
  intro C
  refine ⟨q * (C + β + k0), p * (q * (C + β + k0)) / q + β, ?_, hb _ ?_⟩
  · have e : p * (q * (C + β + k0)) / q = p * (C + β + k0) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_div_cancel_left _ (by omega)
    have h1 : (p + 1) * (C + β + k0) ≤ q * (C + β + k0) := Nat.mul_le_mul_right _ hpq
    rw [Nat.succ_mul] at h1
    rw [e]
    omega
  · have h1 : 1 * (C + β + k0) ≤ q * (C + β + k0) := Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Without a law -/

/-- The class with no law. -/
def Free : Law := fun _ _ => True

/-- Its form of `Q01` is the kit's `Q01`. -/
theorem Q01Class_free_iff : Q01Class Free ↔ Q01 :=
  ⟨fun h L hfin hX => h L hfin hX ⟨0, fun _ _ => trivial⟩, fun h L hfin hX _ => h L hfin hX⟩

/-- The all-black column (the stripe's column `-1`) rebuilds the stripe. -/
theorem recon_allBlack (k t : Nat) : recon (fun _ => true) k t = stripe k := by
  have e : (fun t => zrow stripe t 1) = fun _ => true := funext fun t => by rw [zrow_stripe]; rfl
  have := history_eq_recon stripe k t
  rw [e, zrow_stripe] at this
  exact this.symm

/-- The alternating column `1, 0, 1, 0, …`. -/
def altY (t : Nat) : Bool := t % 2 == 0

/-- Column `k + 2` of the alternating column is black exactly when `k` is even. -/
theorem recon_alt : ∀ k t, recon altY (k + 2) t = (k % 2 == 0) := by
  have key : ∀ k, (∀ t, recon altY (k + 2) t = (k % 2 == 0)) ∧
      (∀ t, recon altY (k + 3) t = ((k + 1) % 2 == 0)) := by
    intro k
    induction k with
    | zero =>
      have h2 : ∀ t, recon altY 2 t = true := by
        intro t
        rw [recon_two]
        show xor (altY (t + 1)) (altY t || false) = true
        unfold altY
        rcases Nat.mod_two_eq_zero_or_one t with h | h
        · have : (t + 1) % 2 = 1 := by omega
          simp [h, this]
        · have : (t + 1) % 2 = 0 := by omega
          simp [h, this]
      refine ⟨h2, fun t => ?_⟩
      rw [recon_two, h2, h2]
      rfl
    | succ k ih =>
      refine ⟨ih.2, fun t => ?_⟩
      rw [show k + 1 + 3 = (k + 2) + 2 by omega, recon_two, show k + 2 + 1 = k + 3 by omega,
        ih.2, ih.2, ih.1]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h' : (k + 1) % 2 = 1 := by omega
        have h'' : (k + 1 + 1) % 2 = 0 := by omega
        simp [h, h', h'']
      · have h' : (k + 1) % 2 = 0 := by omega
        have h'' : (k + 1 + 1) % 2 = 1 := by omega
        simp [h, h', h'']
  exact fun k t => (key k).1 t

/-- The alternating column is in the class with no law from `0`. -/
theorem classCol_altY : ClassCol Free altY 0 :=
  ⟨fun s _ => by unfold altY; simp, by decide, fun _ _ => trivial⟩

/-- The column white at time `1` and black at every other time. -/
def oneWhite (t : Nat) : Bool := !(t == 1)

theorem classCol_oneWhite : ClassCol Free oneWhite 0 :=
  ⟨fun s _ => by unfold oneWhite; simp; omega, by decide, fun _ _ => trivial⟩

/-- From time `2` on, the columns of `oneWhite` are those of the stripe. -/
theorem recon_oneWhite (k t : Nat) (ht : 2 ≤ t) : recon oneWhite k t = stripe k := by
  rw [← recon_allBlack k t]
  exact recon_local k t fun j _ => by unfold oneWhite; simp; omega

/-- At the times `0` and `1`, column `k` of `oneWhite` is black at every odd `k ≥ 7` and white at every even
`k ≥ 8`: at the time `1` the recursion reads the stripe at time `2`, and both steps of two depths keep the pattern. -/
theorem recon_oneWhite_start : ∀ m, (recon oneWhite (2 * m + 7) 0 = true ∧ recon oneWhite (2 * m + 7) 1 = true) ∧
    (recon oneWhite (2 * m + 8) 0 = false ∧ recon oneWhite (2 * m + 8) 1 = false) := by
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨⟨a7, b7⟩, a8, b8⟩ := ih
    have s8 : recon oneWhite (2 * m + 8) 2 = false := by
      rw [recon_oneWhite _ _ (Nat.le_refl _), stripe_even (by omega)]
    have s9 : recon oneWhite (2 * m + 9) 2 = true := by
      rw [recon_oneWhite _ _ (Nat.le_refl _)]
      unfold stripe
      simp
    have a9 : recon oneWhite (2 * m + 9) 0 = true := by
      rw [show 2 * m + 9 = (2 * m + 7) + 2 by omega, recon_two, show 2 * m + 7 + 1 = 2 * m + 8 by omega, b8, a8, a7]
      rfl
    have b9 : recon oneWhite (2 * m + 9) 1 = true := by
      rw [show 2 * m + 9 = (2 * m + 7) + 2 by omega, recon_two, show 2 * m + 7 + 1 = 2 * m + 8 by omega, s8, b8, b7]
      rfl
    have a10 : recon oneWhite (2 * m + 10) 0 = false := by
      rw [show 2 * m + 10 = (2 * m + 8) + 2 by omega, recon_two, show 2 * m + 8 + 1 = 2 * m + 9 by omega, b9, a9,
        a8]
      rfl
    have b10 : recon oneWhite (2 * m + 10) 1 = false := by
      rw [show 2 * m + 10 = (2 * m + 8) + 2 by omega, recon_two, show 2 * m + 8 + 1 = 2 * m + 9 by omega, s9, b9,
        b8]
      rfl
    rw [show 2 * (m + 1) + 7 = 2 * m + 9 by omega, show 2 * (m + 1) + 8 = 2 * m + 10 by omega]
    exact ⟨⟨a9, b9⟩, a10, b10⟩

/-- Column `k` of `oneWhite` is white at every time for `k = 4` and for every even `k ≥ 8`. -/
theorem recon_oneWhite_white {k : Nat} (hk : k = 4 ∨ 8 ≤ k) (he : k % 2 = 0) (t : Nat) :
    recon oneWhite k t = false := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · rcases hk with rfl | hk
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 8 := ⟨(k - 8) / 2, by omega⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact (recon_oneWhite_start m).2.1
      · exact (recon_oneWhite_start m).2.2
  · rw [recon_oneWhite k t ht, stripe_even he]

/-- **Without a law, no window bound holds at any depth `k ≥ 2`.** -/
theorem not_zeroRunBound_free {k : Nat} (hk : 2 ≤ k) (R : Nat) : ¬ ZeroRunBound Free k R := by
  intro h
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · obtain ⟨i, _, hb⟩ := h oneWhite 0 classCol_oneWhite 2 (by omega)
    rw [recon_oneWhite k (2 + i) (by omega), stripe_even he] at hb
    exact absurd hb (by decide)
  · obtain ⟨i, _, hb⟩ := h altY 0 classCol_altY 0 (Nat.le_refl _)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [recon_alt] at hb
    have : j % 2 = 1 := by omega
    simp [this] at hb

/-- **Without a law the slope hypothesis for every window is false.** -/
theorem not_slope_free : ¬ Slope Free := by
  intro h
  obtain ⟨k, R, hkR, hb⟩ := h 2
  exact not_zeroRunBound_free (by omega) R hb

/-- Without a law, no first-run bound holds at any odd depth `k ≥ 3`. -/
theorem not_firstRunBound_free_odd {k : Nat} (hk : 3 ≤ k) (ho : k % 2 = 1) (R : Nat) :
    ¬ FirstRunBound Free k R := by
  intro h
  obtain ⟨i, _, hb⟩ := h altY 0 classCol_altY
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [recon_alt] at hb
  have : j % 2 = 1 := by omega
  simp [this] at hb

/-- **Without a law, no first-run bound holds at any depth `k ≥ 3` other than `6`.** -/
theorem not_firstRunBound_free {k : Nat} (hk : 3 ≤ k) (h6 : k ≠ 6) (R : Nat) : ¬ FirstRunBound Free k R := by
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · intro h
    obtain ⟨i, _, hb⟩ := h oneWhite 0 classCol_oneWhite
    rw [recon_oneWhite_white (by omega) he] at hb
    exact absurd hb (by decide)
  · exact not_firstRunBound_free_odd hk ho R

/-- **Without a law the slope hypothesis is false**: every depth `k ≥ 7` is beyond the reach of every bound. -/
theorem not_firstSlope_free : ¬ FirstSlope Free := by
  intro h
  obtain ⟨k, R, hkR, hb⟩ := h 7
  exact not_firstRunBound_free (by omega) (by omega) R hb

/-! ### The gap class is not empty -/

/-- The column whose free bits are the complement of `(100)^∞`, from `0`, is in the gap class. -/
theorem gapCol_example : ClassCol GapOK (fun t => if t % 2 = 0 then true else !(t / 2 % 3 == 0)) 0 := by
  refine ⟨fun s _ => by simp, by decide, fun s _ => ?_⟩
  intro h
  left
  have hs : (2 * s + 1) % 2 = 1 := by omega
  have hd : ∀ m, (2 * (s + m) + 1) / 2 = s + m := fun m => by omega
  simp only [hs] at h
  simp at h
  have h1 : (2 * (s + 1) + 1) % 2 = 1 := by omega
  have h2 : (2 * (s + 2) + 1) % 2 = 1 := by omega
  have h3 : (2 * (s + 3) + 1) % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3, hd] <;> omega

end GapSlope

end Rule30Open
