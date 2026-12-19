module

public import Rule30Open.Columns.FewBlackLeft
public import Rule30Open.Columns.LeftLatch

/-!
# Few black cells for `LeftLatch b`

`LeftLatch b` (`Rule30Open/Columns/LeftLatch.lean`) says that no finitely supported half `u`, run by `kickOrbit`
beside a center that repeats the block `b` from phase `φ`, keeps the conditions `Keeps` (the check at a 1 of the
block, the cell `a` right of the center shown at a 0, and its latch) at every step, for any sequence `a`. This module
reduces the statement for the halves with few black cells, at any cells, to the tree of `FewBlackLeft.tree`, block by
block and phase by phase.

* **The packed kicked half** (`kstepN`, `testBit_kstepN`): one step of `kickOrbit` on a half packed into a natural
  number.
* **The greedy checker** (`lf`): it runs the half and the cell right of the center, taken white wherever the
  conditions leave it free, and returns the first step at which the conditions fail. `lf_sound`: if it stops at step
  `r`, no sequence `a` keeps the conditions through step `r`. A white `a(t)` adds no condition, and every `a` that
  keeps the conditions is black wherever the greedy one is (the state `f` of `lf_sound`).
* **The light cone** (`kickOrbit_cone`, `fails_cone`): the conditions through step `t` read the half only at the cells
  `0, …, t`.
* **Few black cells** (`fewLatch`, `LeftLatchFew`, `leftLatchFew_of`): if the tree passes for the checker of the block
  from every phase below its period, no half black at no more than `M` depths keeps the conditions for ever, from any
  phase (`keeps_mod` reduces every phase to one below the period). `leftLatchFew_of_leftLatch`: `LeftLatch b` gives
  `LeftLatchFew b M` for every `M`.

The natural-language argument is `FewBlackLatch.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open
namespace FewBlackLatch

open FewBlackLeft

/-! ### The packed kicked half -/

/-- One step of the half packed into `x` (bit `j` is cell `j`): `held`, with cell `0` flipped by the kick `k`
(`0` or `1`). -/
def kstepN (k x : Nat) : Nat := Nat.xor (Nat.xor (Nat.shiftRight x 1) (Nat.lor x (Nat.shiftLeft x 1))) k

theorem testBit_kstepN (k x j : Nat) (hk : k ≤ 1) :
    (kstepN k x).testBit j = kickStep (decide (k = 1)) (fun i => x.testBit i) j := by
  have hd : kstepN k x = ((x >>> 1) ^^^ (x ||| (x <<< 1))) ^^^ k := rfl
  rw [hd]
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  cases j with
  | zero => rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [kickStep, held]
  | succ j =>
    rw [show 1 + (j + 1) = j + 2 by omega, show j + 1 - 1 = j by omega]
    have hk0 : k.testBit (j + 1) = false := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simp
      · rw [Nat.testBit_succ]; simp
    rw [hk0]
    simp [kickStep, held]

/-- Bit `q` of `B`, as `0` or `1`. -/
def bitN (B q : Nat) : Nat := Nat.land (Nat.shiftRight B q) 1

theorem bitN_eq (B q : Nat) : bitN B q = if B.testBit q then 1 else 0 := by
  have h1 : bitN B q = (B >>> q) % 2 := by
    show (B >>> q) &&& 1 = _
    rw [Nat.and_one_is_mod]
  have h2 := Nat.testBit_zero (B >>> q)
  rw [Nat.testBit_shiftRight, Nat.add_zero] at h2
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one (B >>> q) with h | h <;> simp [h]

theorem bitN_le (B q : Nat) : bitN B q ≤ 1 := by
  rw [bitN_eq]; split <;> omega

theorem cond_beq {α : Type} (a b : Nat) (x y : α) : cond (Nat.beq a b) x y = if a = b then x else y := by
  cases h : Nat.beq a b
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]; rfl
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]; rfl

/-! ### The greedy checker -/

/-- The checker for the block packed in `B` (bit `q` is `b q`), of period `P`, from phase `φ`: `n` steps of the half
`x` from step `t`, with the state `f` of the cell right of the center (`0` free, `1` forced white, `2` forced black by
its latch). At a 1 of the block it checks cell `0` against the negation of the next value of the block, and the cell
right of the center keeps its forced value or is taken white; at a 0 of the block that cell is shown, and must agree
with its forced value. It returns the first step at which the conditions fail, or `t + n`. -/
noncomputable def lf (B P φ : Nat) (n : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun t _ _ => t)
    (fun _ rec t x f =>
      cond (Nat.beq (bitN B (Nat.mod (Nat.add t φ) P)) 1)
        (cond (Nat.beq (Nat.land x 1) (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P))) t
          (rec (Nat.add t 1) (kstepN (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P)) x) (cond (Nat.beq f 2) 1 0)))
        (cond (Nat.beq f 0)
          (rec (Nat.add t 1) (kstepN 0 x)
            (cond (Nat.beq (Nat.xor (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P)) (Nat.land x 1)) 1) 2 0))
          (cond (Nat.beq (Nat.xor (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P)) (Nat.land x 1)) (Nat.sub f 1))
            (rec (Nat.add t 1) (kstepN 0 x)
              (cond (Nat.beq (Nat.xor (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P)) (Nat.land x 1)) 1) 2 0))
            t))) n

theorem lf_zero (B P φ t x f : Nat) : lf B P φ 0 t x f = t := rfl

theorem lf_succ (B P φ n t x f : Nat) : lf B P φ (n + 1) t x f =
    cond (Nat.beq (bitN B (Nat.mod (Nat.add t φ) P)) 1)
        (cond (Nat.beq (Nat.land x 1) (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P))) t
          (lf B P φ n (t + 1) (kstepN (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P)) x) (cond (Nat.beq f 2) 1 0)))
        (cond (Nat.beq f 0)
          (lf B P φ n (t + 1) (kstepN 0 x)
            (cond (Nat.beq (Nat.xor (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P)) (Nat.land x 1)) 1) 2 0))
          (cond (Nat.beq (Nat.xor (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P)) (Nat.land x 1)) (Nat.sub f 1))
            (lf B P φ n (t + 1) (kstepN 0 x)
              (cond (Nat.beq (Nat.xor (bitN B (Nat.mod (Nat.add (Nat.add t φ) 1) P)) (Nat.land x 1)) 1) 2 0))
            t)) := rfl

theorem lf_ge (B P φ : Nat) : ∀ n t x f, t ≤ lf B P φ n t x f := by
  intro n
  induction n with
  | zero => intro t x f; exact Nat.le_refl t
  | succ n ih =>
    intro t x f
    rw [lf_succ]
    simp only [cond_beq]
    repeat' split
    all_goals first | exact Nat.le_refl t | exact Nat.le_trans (Nat.le_succ t) (ih _ _ _)

/-- `B` packs the block `b`, of length `P`. -/
def Packs (b : List Bool) (B P : Nat) : Prop := b.length = P ∧ 0 < P ∧ ∀ q, q < P → readAt b q = B.testBit q

theorem readAt_mod (b : List Bool) (t : Nat) : readAt b t = readAt b (t % b.length) := by
  unfold readAt; rw [Nat.mod_mod]

theorem readAt_bit {b : List Bool} {B P : Nat} (h : Packs b B P) (t : Nat) :
    readAt b t = decide (bitN B (t % P) = 1) := by
  obtain ⟨hl, hP, hq⟩ := h
  rw [readAt_mod, hl, hq _ (Nat.mod_lt _ hP), bitN_eq]
  cases B.testBit (t % P) <;> simp

/-! ### Soundness of the checker -/

theorem kick_step {b : List Bool} {φ : Nat} {u : Nat → Bool} {t0 x : Nat}
    (hx : ∀ j, kickOrbit b φ u t0 j = x.testBit j) (k : Nat) (hk : k ≤ 1)
    (hkick : (readAt b (t0 + φ) && readAt b (t0 + φ + 1)) = decide (k = 1)) :
    ∀ j, kickOrbit b φ u (t0 + 1) j = (kstepN k x).testBit j := by
  intro j
  rw [testBit_kstepN k x j hk]
  show kickStep (readAt b (t0 + φ) && readAt b (t0 + φ + 1)) (kickOrbit b φ u t0) j = _
  rw [hkick, show kickOrbit b φ u t0 = fun i => x.testBit i from funext hx]

theorem xor_bits (bn u0 : Nat) (hb : bn ≤ 1) (hu : u0 ≤ 1) :
    Nat.xor bn u0 = if xor (decide (bn = 1)) (decide (u0 = 1)) then 1 else 0 := by
  rcases (show bn = 0 ∨ bn = 1 by omega) with rfl | rfl <;>
    rcases (show u0 = 0 ∨ u0 = 1 by omega) with rfl | rfl <;> decide

/-- **Soundness of the greedy checker.** If the half at step `t0` is packed in `x`, every `a` that keeps the conditions
before `t0` has the value forced by `f ≤ 2` at `t0`, and the checker stops at a step `r < t0 + n`, then no `a` that
keeps the conditions before `t0` keeps them through step `r`. -/
theorem lf_sound {b : List Bool} {B P : Nat} (h : Packs b B P) (φ : Nat) (u : Nat → Bool) :
    ∀ n t0 x f, (∀ j, kickOrbit b φ u t0 j = x.testBit j) → f ≤ 2 →
      (∀ a : Nat → Bool, (∀ t, t < t0 → Keeps b φ u a t) → (f = 1 → a t0 = false) ∧ (f = 2 → a t0 = true)) →
      lf B P φ n t0 x f < t0 + n →
      ∀ a : Nat → Bool, (∀ t, t < t0 → Keeps b φ u a t) → ¬ ∀ t, t ≤ lf B P φ n t0 x f → Keeps b φ u a t := by
  intro n
  induction n with
  | zero => intro t0 x f _ _ _ hlt; rw [lf_zero] at hlt; omega
  | succ n ih =>
    intro t0 x f hx hf2 hf hlt a ha hall
    obtain ⟨k1, k2, k3⟩ : Keeps b φ u a t0 := hall t0 (lf_ge B P φ (n + 1) t0 x f)
    have hbt : readAt b (t0 + φ) = decide (bitN B (Nat.mod (Nat.add t0 φ) P) = 1) := readAt_bit h (t0 + φ)
    have hbn : readAt b (t0 + φ + 1) = decide (bitN B (Nat.mod (Nat.add (Nat.add t0 φ) 1) P) = 1) :=
      readAt_bit h (t0 + φ + 1)
    have hu0 : kickOrbit b φ u t0 0 = decide (Nat.land x 1 = 1) := by
      rw [hx 0, Nat.testBit_zero]
      show decide (x % 2 = 1) = decide (x &&& 1 = 1)
      rw [Nat.and_one_is_mod]
    have hu0le : Nat.land x 1 ≤ 1 := by
      show x &&& 1 ≤ 1
      rw [Nat.and_one_is_mod]; omega
    have hbtle := bitN_le B (Nat.mod (Nat.add t0 φ) P)
    have hbnle := bitN_le B (Nat.mod (Nat.add (Nat.add t0 φ) 1) P)
    -- the run after `t0`
    have next : ∀ (k f' : Nat), k ≤ 1 → f' ≤ 2 →
        (readAt b (t0 + φ) && readAt b (t0 + φ + 1)) = decide (k = 1) →
        (∀ a' : Nat → Bool, (∀ t, t < t0 + 1 → Keeps b φ u a' t) → (f' = 1 → a' (t0 + 1) = false) ∧
          (f' = 2 → a' (t0 + 1) = true)) →
        lf B P φ n (t0 + 1) (kstepN k x) f' < t0 + 1 + n →
        (∀ t, t ≤ lf B P φ n (t0 + 1) (kstepN k x) f' → Keeps b φ u a t) → False := by
      intro k f' hk hf' hkick hinv hlt' hall'
      exact ih (t0 + 1) (kstepN k x) f' (kick_step hx k hk hkick) hf' hinv hlt' a
        (fun t ht => if h' : t < t0 then ha t h' else by rw [show t = t0 by omega]; exact ⟨k1, k2, k3⟩) hall'
    rw [lf_succ] at hlt hall
    simp only [cond_beq] at hlt hall
    generalize bitN B (Nat.mod (Nat.add t0 φ) P) = bt at hbt hbtle hlt hall
    generalize bitN B (Nat.mod (Nat.add (Nat.add t0 φ) 1) P) = bn at hbn hbnle hlt hall
    generalize Nat.land x 1 = u0 at hu0 hu0le hlt hall
    rcases (show bt = 0 ∨ bt = 1 by omega) with rfl | rfl
    · -- a 0 of the block: the cell right of the center is shown
      have hlatch : ∀ a' : Nat → Bool, Keeps b φ u a' t0 →
          a' t0 = xor (decide (bn = 1)) (decide (u0 = 1)) := by
        intro a' ha'
        rw [← hbn, ← hu0]; exact ha'.2.1 (by rw [hbt]; rfl)
      have hshow := hlatch a ⟨k1, k2, k3⟩
      have hinv : ∀ a' : Nat → Bool, (∀ t, t < t0 + 1 → Keeps b φ u a' t) →
          ((if Nat.xor bn u0 = 1 then 2 else 0) = 1 → a' (t0 + 1) = false) ∧
          ((if Nat.xor bn u0 = 1 then 2 else 0) = 2 → a' (t0 + 1) = true) := by
        intro a' ha'
        refine ⟨fun h1 => by split at h1 <;> omega, fun h2 => ?_⟩
        have hx1 : Nat.xor bn u0 = 1 := by split at h2 <;> first | assumption | omega
        have hs : a' t0 = true := by
          rw [hlatch a' (ha' t0 (by omega))]
          have e := xor_bits bn u0 hbnle hu0le
          rw [hx1] at e
          revert e
          cases xor (decide (bn = 1)) (decide (u0 = 1)) <;> decide
        rw [(ha' t0 (by omega)).2.2 hs, hbt]; rfl
      have hkick0 : (readAt b (t0 + φ) && readAt b (t0 + φ + 1)) = decide (0 = 1) := by rw [hbt]; rfl
      have hf'le : (if Nat.xor bn u0 = 1 then 2 else 0) ≤ 2 := by split <;> omega
      rw [ite_eq_right (by omega : ¬ (0 : Nat) = 1)] at hlt hall
      split at hlt
      · rename_i hf0
        rw [ite_eq_left hf0] at hall
        exact next 0 _ (by omega) hf'le hkick0 hinv (by omega) hall
      · rename_i hf0
        rw [ite_eq_right hf0] at hall
        split at hlt
        · rename_i hagree
          rw [ite_eq_left hagree] at hall
          exact next 0 _ (by omega) hf'le hkick0 hinv (by omega) hall
        · -- the shown value contradicts the forced one
          rename_i hdis
          rcases (show f = 1 ∨ f = 2 by omega) with rfl | rfl
          · have h1 := (hf a ha).1 rfl
            rw [hshow] at h1
            exact hdis (by rw [xor_bits bn u0 hbnle hu0le, h1]; decide)
          · have h1 := (hf a ha).2 rfl
            rw [hshow] at h1
            exact hdis (by rw [xor_bits bn u0 hbnle hu0le, h1]; decide)
    · -- a 1 of the block: the check
      rw [ite_eq_left rfl] at hlt hall
      split at hlt
      · -- the check fails at `t0`
        rename_i hfail
        have hc := k1 (by rw [hbt]; rfl)
        rw [hu0, hbn, hfail] at hc
        rcases (show bn = 0 ∨ bn = 1 by omega) with rfl | rfl <;> simp at hc
      · rename_i hok
        rw [ite_eq_right hok] at hall
        have hkick1 : (readAt b (t0 + φ) && readAt b (t0 + φ + 1)) = decide (bn = 1) := by
          rw [hbt, hbn]; simp
        refine next bn _ hbnle (by split <;> omega) hkick1 (fun a' ha' => ⟨fun h1 => ?_, fun h2 => ?_⟩)
          (by omega) hall
        · have hf2' : f = 2 := by split at h1 <;> first | assumption | omega
          have ha1 : a' t0 = true := (hf a' (fun t ht => ha' t (by omega))).2 hf2'
          rw [(ha' t0 (by omega)).2.2 ha1, hbt]; rfl
        · split at h2 <;> omega

/-! ### The light cone -/

theorem kickOrbit_cone (b : List Bool) (φ : Nat) (u u' : Nat → Bool) :
    ∀ t j, (∀ i, i ≤ j + t → u i = u' i) → kickOrbit b φ u t j = kickOrbit b φ u' t j := by
  intro t
  induction t with
  | zero => intro j hag; exact hag j (by omega)
  | succ t ih =>
    intro j hag
    show kickStep _ (kickOrbit b φ u t) j = kickStep _ (kickOrbit b φ u' t) j
    cases j with
    | zero =>
      simp only [kickStep, held]
      rw [ih 1 (fun i hi => hag i (by omega)), ih 0 (fun i hi => hag i (by omega))]
    | succ j =>
      simp only [kickStep, held]
      rw [ih (j + 2) (fun i hi => hag i (by omega)), ih (j + 1) (fun i hi => hag i (by omega)),
        ih j (fun i hi => hag i (by omega))]

/-- No cell right of the center keeps the conditions through step `t`. -/
def Fails (b : List Bool) (φ : Nat) (u : Nat → Bool) (t : Nat) : Prop :=
  ∀ a : Nat → Bool, ¬ ∀ t', t' ≤ t → Keeps b φ u a t'

theorem fails_cone (b : List Bool) (φ : Nat) (u u' : Nat → Bool) (t : Nat) (hag : ∀ i, i ≤ t → u i = u' i)
    (hf : Fails b φ u t) : Fails b φ u' t := by
  intro a ha
  apply hf a
  intro t' ht'
  have e : kickOrbit b φ u t' 0 = kickOrbit b φ u' t' 0 :=
    kickOrbit_cone b φ u u' t' 0 (fun i hi => hag i (by omega))
  have k := ha t' ht'
  unfold Keeps at k ⊢
  rw [e]; exact k

/-! ### Few black cells -/

/-- **Few black cells.** If the tree passes for the checker of the block packed in `B` from phase `φ`, with fuel
`n ≥ H`, then no half black at no more than `M` depths (cell `j`, at depth `j + 1`, black only if `j + 1 ∈ l`) keeps
the conditions of `LeftLatch b` from phase `φ` with any cell right of the center: it fails before step `H`. -/
theorem fewLatch {b : List Bool} {B P : Nat} (h : Packs b B P) (φ n H M : Nat) (hH : H ≤ n)
    (htree : tree (fun y => lf B P φ n 0 y 0) H M 0 0 = true)
    (u : Nat → Bool) (l : List Nat) (hl : l.length ≤ M) (hu : ∀ j, u j = true → j + 1 ∈ l) :
    ∃ t, t < H ∧ Fails b φ u t := by
  let s : Int → Bool := fun p => if p < 0 then u ((-p).toNat - 1) else false
  have hsu : ∀ j : Nat, s (-((j + 1 : Nat) : Int)) = u j := by
    intro j
    show (if -((j + 1 : Nat) : Int) < 0 then u ((-(-((j + 1 : Nat) : Int))).toNat - 1) else false) = u j
    rw [ite_eq_left (by omega)]
    exact congrArg u (by omega)
  have hsfun : (fun j : Nat => s (-((j + 1 : Nat) : Int))) = u := funext hsu
  have hF : ∀ y, lf B P φ n 0 y 0 < H →
      Fails b φ (fun j : Nat => ofNat y (-((j + 1 : Nat) : Int))) (lf B P φ n 0 y 0) := by
    intro y hy
    have e : (fun j : Nat => ofNat y (-((j + 1 : Nat) : Int))) = fun j => y.testBit j := by
      funext j; rw [ofNat_neg y (j + 1) (by omega)]; rfl
    rw [e]
    intro a ha
    exact lf_sound h φ (fun j => y.testBit j) n 0 y 0 (fun j => rfl) (by omega)
      (fun a _ => ⟨fun h1 => by omega, fun h2 => by omega⟩) (by omega) a (fun t ht => absurd ht (by omega)) ha
  have hcone : ∀ (s s' : Int → Bool) (t : Nat),
      (∀ k : Nat, 1 ≤ k → k ≤ t + 1 → s (-(k : Int)) = s' (-(k : Int))) →
      Fails b φ (fun j : Nat => s (-((j + 1 : Nat) : Int))) t →
      Fails b φ (fun j : Nat => s' (-((j + 1 : Nat) : Int))) t :=
    fun s s' t hag hb => fails_cone b φ _ _ t (fun i hi => hag (i + 1) (by omega) (by omega)) hb
  have hs : ∀ k : Nat, 0 < k → s (-(k : Int)) = true → k ∈ l := by
    intro k hk hb
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hsu j] at hb
    exact hu j hb
  obtain ⟨t, ht, hb⟩ := tree_sound (fun y => lf B P φ n 0 y 0) H
    (fun s t => Fails b φ (fun j : Nat => s (-((j + 1 : Nat) : Int))) t) hF hcone M 0 0 htree (by decide) s l hl
    (fun k h1 h2 => by omega) hs
  refine ⟨t, ht, ?_⟩
  have hb' : Fails b φ (fun j : Nat => s (-((j + 1 : Nat) : Int))) t := hb
  rw [hsfun] at hb'
  exact hb'

/-- The phase only matters modulo the period. -/
theorem keeps_mod (b : List Bool) (φ : Nat) (u a : Nat → Bool) (t : Nat) :
    Keeps b φ u a t ↔ Keeps b (φ % b.length) u a t := by
  have hr : ∀ s, readAt b (s + φ) = readAt b (s + φ % b.length) := by
    intro s; rw [readAt_mod, readAt_mod b (s + φ % b.length), Nat.add_mod_mod]
  have hk : ∀ s, kickOrbit b φ u s = kickOrbit b (φ % b.length) u s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      show kickStep _ (kickOrbit b φ u s) = kickStep _ (kickOrbit b (φ % b.length) u s)
      rw [ih, hr s, show s + φ + 1 = (s + 1) + φ by omega, hr (s + 1),
        show s + 1 + φ % b.length = s + φ % b.length + 1 by omega]
  unfold Keeps
  rw [hk t, hr t, show t + φ + 1 = (t + 1) + φ by omega, hr (t + 1),
    show t + 1 + φ % b.length = t + φ % b.length + 1 by omega]

/-! ### The statement for few black cells -/

/-- `LeftLatch b` for the halves black at no more than `M` depths, at any depths: from any phase, no such half keeps
the conditions at every step with any cell right of the center. -/
def LeftLatchFew (b : List Bool) (M : Nat) : Prop :=
  ∀ φ : Nat, ∀ u : Nat → Bool, (∃ l : List Nat, l.length ≤ M ∧ ∀ j, u j = true → j + 1 ∈ l) →
    ¬ ∃ a : Nat → Bool, ∀ t, Keeps b φ u a t

/-- `LeftLatch b` gives `LeftLatchFew b M` for every `M`: a half with finitely many black cells is finitely
supported. -/
theorem leftLatchFew_of_leftLatch (b : List Bool) (hb : LeftLatch b) (M : Nat) : LeftLatchFew b M := by
  intro φ u ⟨l, _, hu⟩
  refine hb φ u ⟨listMax l, fun j hj => ?_⟩
  cases h : u j
  · rfl
  · have := le_listMax (hu j h); omega

/-- **From the certificates of the phases below the period to every phase.** -/
theorem leftLatchFew_of {b : List Bool} {B P : Nat} (h : Packs b B P) (M : Nat)
    (cert : ∀ φ, φ < P → ∃ n H, H ≤ n ∧ tree (fun y => lf B P φ n 0 y 0) H M 0 0 = true) :
    LeftLatchFew b M := by
  intro φ u ⟨l, hl, hu⟩ ⟨a, ha⟩
  obtain ⟨n, H, hH, ht⟩ := cert (φ % P) (Nat.mod_lt _ h.2.1)
  obtain ⟨t, -, hf⟩ := fewLatch h (φ % P) n H M hH ht u l hl hu
  apply hf a
  intro t' _
  have := (keeps_mod b φ u a t').1 (ha t')
  rwa [h.1] at this

end FewBlackLatch
end Rule30Open
