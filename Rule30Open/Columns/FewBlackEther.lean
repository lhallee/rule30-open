module

public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton

/-!
# The ether keeps the period-four patterns for ever, and its truncations bound the few-black horizons

The kit's ether has spatial period 7 and temporal period 4. On the ring of 7 cells the single black cell has period 4
(`0001000 → 0011100 → 0100110 → 1111011 → 0001000`), and a left half that repeats a row of that orbit with period 7
stays 7-periodic beside a driver that gives column `-1` the value the ring gives it (`ring_solution`). The infinite
start `prog a`, black exactly at the depths `a + 7 j`, keeps the patterns of the kit's `C3` statements for ever in four
cases:

* `eternal_0001`: `C3 w0001` from phase `0` with `a = 4`; `kit_0001` is the kit's eventual form, from `K = 0`.
* `eternal_0011_p0`, `eternal_0011_p1`: `C3 w0011` from the phases `0` and `1` with `a = 5` and `a = 6`; `kit_0011` is
  the kit's eventual form of the first.
* `eternal_0111_p2`: `C3 w0111` from phase `2` with `a = 7`.

Column `-1` at step `t` reads the start only at the depths `1, …, t + 1` (the kit's `Rule30DrivenLeft.light_cone`), so
the truncation `progT a M`, black at the `M` depths `a, a + 7, …, a + 7 (M - 1)`, keeps the pattern at every step
`t` with `t + 1 < 7 M + a` (`lower_0001`, `lower_0011_p0`, `lower_0011_p1`, `lower_0111_p2`), and no horizon below
`7 M + a` bounds the starts with `M` black cells in those phases (`no_horizon_0001`, `no_horizon_0011_p0`,
`no_horizon_0011_p1`, `no_horizon_0111_p2`), for every `M`.

The natural-language argument is `FewBlackEther.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open
namespace FewBlackEther

open Ruliology.CellularAutomata Rule30Jen Rule30PeriodFourSkeleton
open Rule30Ether (wordAt w0001 w0011 w0111)

/-- A table of period 4 in `t` and 7 in `i`: `tbl` lists the rows `t % 4 = 0, 1, 2, 3`, seven cells each. -/
def tab (tbl : List Bool) (t i : Nat) : Bool := tbl.getD ((t % 4) * 7 + i % 7) false

/-- **The ring solution.** If a table `R` follows rule 30 on the ring of 7 cells, and at every step the driver gives
column `-1` the value the ring gives it, then a start equal to row `0` of `R` repeated with period 7 evolves as `R`. -/
theorem ring_solution (c : Nat → Bool) (s : Int → Bool) (R : Nat → Nat → Bool)
    (h0 : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = R 0 ((k - 1) % 7))
    (hstep : ∀ t j, R (t + 1) (j % 7) = rule (R t ((j + 1) % 7)) (R t (j % 7)) (R t ((j + 6) % 7)))
    (hbdry : ∀ t, R (t + 1) 0 = rule (R t 1) (R t 0) (c t)) :
    ∀ t (k : Nat), 1 ≤ k → Rule30DrivenLeft.L c s t (-(k : Int)) = R t ((k - 1) % 7) := by
  intro t
  induction t with
  | zero => intro k hk; rw [Rule30DrivenLeft.L_zero (by omega)]; exact h0 k hk
  | succ t ih =>
    intro k hk
    rw [Rule30DrivenLeft.L_succ (by omega)]
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · rw [show (-((1 : Nat) : Int)) - 1 = -((2 : Nat) : Int) by omega,
        show (-((1 : Nat) : Int)) + 1 = 0 by omega, ih 2 (by omega), ih 1 (by omega), Rule30DrivenLeft.L_col0]
      exact (hbdry t).symm
    · rw [show (-((k : Nat) : Int)) - 1 = -((k + 1 : Nat) : Int) by omega,
        show (-((k : Nat) : Int)) + 1 = -((k - 1 : Nat) : Int) by omega,
        ih (k + 1) (by omega), ih k (by omega), ih (k - 1) (by omega), hstep t (k - 1),
        show (k - 1 + 1) % 7 = (k + 1 - 1) % 7 by omega, show (k - 1 + 6) % 7 = (k - 1 - 1) % 7 by omega]

/-- The start black exactly at the depths `k ≥ 1` with `k ≡ a (mod 7)` (`1 ≤ a ≤ 7`). -/
def prog (a : Nat) (p : Int) : Bool := if p < 0 then decide (((-p).toNat + 7 - a) % 7 = 0) else false

theorem prog_neg (a k : Nat) (hk : 1 ≤ k) : prog a (-(k : Int)) = decide ((k + 7 - a) % 7 = 0) := by
  unfold prog
  rw [ite_eq_left (by omega), show (-(-(k : Int))).toNat = k by omega]

/-- Its truncation to the depths below `a + 7 M`: black exactly at `a, a + 7, …, a + 7 (M - 1)`. -/
def progT (a M : Nat) (p : Int) : Bool := prog a p && decide ((-p).toNat < a + 7 * M)

/-- The rows of the single black cell on the ring of 7 cells (depths 1 to 7), rotated so that it starts at `a`. -/
def tbl4 : List Bool := [false, false, false, true, false, false, false,
  false, false, true, true, true, false, false,
  false, true, false, false, true, true, false,
  true, true, true, true, false, true, true]
def tbl5 : List Bool := [false, false, false, false, true, false, false,
  false, false, false, true, true, true, false,
  false, false, true, false, false, true, true,
  true, true, true, true, true, false, true]
def tbl6 : List Bool := [false, false, false, false, false, true, false,
  false, false, false, false, true, true, true,
  true, false, false, true, false, false, true,
  true, true, true, true, true, true, false]
def tbl7 : List Bool := [false, false, false, false, false, false, true,
  true, false, false, false, false, true, true,
  true, true, false, false, true, false, false,
  false, true, true, true, true, true, true]

theorem tab_congr (tbl : List Bool) {t t' i i' : Nat} (ht : t % 4 = t' % 4) (hi : i % 7 = i' % 7) :
    tab tbl t i = tab tbl t' i' := by
  unfold tab; rw [ht, hi]

theorem tab_step (tbl : List Bool) (h : ∀ u, u < 4 → ∀ j, j < 7 →
    tab tbl (u + 1) j = rule (tab tbl u ((j + 1) % 7)) (tab tbl u j) (tab tbl u ((j + 6) % 7))) :
    ∀ t j, tab tbl (t + 1) (j % 7) = rule (tab tbl t ((j + 1) % 7)) (tab tbl t (j % 7)) (tab tbl t ((j + 6) % 7)) := by
  intro t j
  have e := h (t % 4) (Nat.mod_lt _ (by decide)) (j % 7) (Nat.mod_lt _ (by decide))
  rw [tab_congr tbl (t := t + 1) (t' := t % 4 + 1) (i := j % 7) (i' := j % 7) (by omega) rfl,
    tab_congr tbl (t := t) (t' := t % 4) (i := (j + 1) % 7) (i' := (j % 7 + 1) % 7) (by omega) (by omega),
    tab_congr tbl (t := t) (t' := t % 4) (i := j % 7) (i' := j % 7) (by omega) rfl,
    tab_congr tbl (t := t) (t' := t % 4) (i := (j + 6) % 7) (i' := (j % 7 + 6) % 7) (by omega) (by omega)]
  exact e

theorem tab_mod (tbl : List Bool) (t i : Nat) : tab tbl t i = tab tbl (t % 4) i := by
  unfold tab; rw [Nat.mod_mod]

/-- The driver from phase `φ`: `wordAt (effWord w) (φ + t)` depends on `t % 4`. -/
theorem drv_mod (w : List Bool) (φ t : Nat) : wordAt (effWord w) (φ + t) = wordAt (effWord w) (φ + t % 4) := by
  unfold wordAt; rw [show (φ + t % 4) % 4 = (φ + t) % 4 by omega]

/-- The whole argument for one case, from finite checks over one period. -/
theorem eternal (w tbl : List Bool) (φ a : Nat) (ha : 1 ≤ a ∧ a ≤ 7)
    (h0 : ∀ j, j < 7 → decide ((j + 1 + 7 - a) % 7 = 0) = tab tbl 0 j)
    (hs : ∀ u, u < 4 → ∀ j, j < 7 →
      tab tbl (u + 1) j = rule (tab tbl u ((j + 1) % 7)) (tab tbl u j) (tab tbl u ((j + 6) % 7)))
    (hb : ∀ u, u < 4 → tab tbl (u + 1) 0 = rule (tab tbl u 1) (tab tbl u 0) (wordAt (effWord w) (φ + u)))
    (hp : ∀ u, u < 4 → fits (colPattern w) ((φ + u) % 4) (tab tbl u 0) = true) :
    ∀ t, fits (colPattern w) ((φ + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w) (φ + k)) (prog a) t (-1)) = true := by
  have sol := ring_solution (fun k => wordAt (effWord w) (φ + k)) (prog a) (tab tbl)
    (fun k hk => by
      rw [prog_neg a k hk]
      have e := h0 ((k - 1) % 7) (Nat.mod_lt _ (by decide))
      rw [show ((k - 1) % 7 + 1 + 7 - a) % 7 = (k + 7 - a) % 7 by omega] at e
      exact e)
    (tab_step tbl hs)
    (fun t => by
      show tab tbl (t + 1) 0 = rule (tab tbl t 1) (tab tbl t 0) (wordAt (effWord w) (φ + t))
      rw [tab_congr tbl (t := t + 1) (t' := t % 4 + 1) (i := 0) (i' := 0) (by omega) rfl,
        tab_congr tbl (t := t) (t' := t % 4) (i := 1) (i' := 1) (by omega) rfl,
        tab_congr tbl (t := t) (t' := t % 4) (i := 0) (i' := 0) (by omega) rfl, drv_mod w φ t]
      exact hb (t % 4) (Nat.mod_lt _ (by decide)))
  intro t
  rw [show (-1 : Int) = -((1 : Nat) : Int) by rfl, sol t 1 (by omega), tab_mod,
    show (φ + t) % 4 = (φ + t % 4) % 4 by omega]
  exact hp (t % 4) (Nat.mod_lt _ (by decide))

/-- The `M`-term truncation keeps the pattern while the light cone of column `-1` stays above depth `a + 7 M`. -/
theorem lower (w : List Bool) (φ a M : Nat) (ha : 1 ≤ a ∧ a ≤ 7)
    (hall : ∀ t, fits (colPattern w) ((φ + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w) (φ + k)) (prog a) t (-1)) = true) :
    ((List.range M).map fun i => a + 7 * i).length = M ∧
    (∀ k : Nat, 1 ≤ k → progT a M (-(k : Int)) = true → k ∈ (List.range M).map fun i => a + 7 * i) ∧
    ∀ t, t + 1 < 7 * M + a → fits (colPattern w) ((φ + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w) (φ + k)) (progT a M) t (-1)) = true := by
  refine ⟨by simp, fun k hk hb => ?_, fun t ht => ?_⟩
  · unfold progT at hb
    rw [prog_neg a k hk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      show (-(-(k : Int))).toNat = k by omega] at hb
    obtain ⟨h1, h2⟩ := hb
    rw [List.mem_map]
    exact ⟨(k - a) / 7, List.mem_range.2 (by omega), by omega⟩
  · have e := Rule30DrivenLeft.light_cone (c := fun k => wordAt (effWord w) (φ + k)) (s := progT a M)
      (s' := prog a) (k := t) (fun p hp1 hp2 => by
        unfold progT
        rw [show decide ((-p).toNat < a + 7 * M) = true by simp; omega, Bool.and_true]) t (Nat.le_refl t) (-1)
      (by omega) (by omega)
    rw [e]
    exact hall t

/-! ### The four cases -/

theorem eternal_0001 : ∀ t, fits (colPattern w0001) ((0 + t) % 4)
    (Rule30DrivenLeft.L (fun k => wordAt (effWord w0001) (0 + k)) (prog 4) t (-1)) = true :=
  eternal w0001 tbl4 0 4 (by omega) (by decide) (by decide) (by decide) (by decide)

theorem eternal_0011_p0 : ∀ t, fits (colPattern w0011) ((0 + t) % 4)
    (Rule30DrivenLeft.L (fun k => wordAt (effWord w0011) (0 + k)) (prog 5) t (-1)) = true :=
  eternal w0011 tbl5 0 5 (by omega) (by decide) (by decide) (by decide) (by decide)

theorem eternal_0011_p1 : ∀ t, fits (colPattern w0011) ((1 + t) % 4)
    (Rule30DrivenLeft.L (fun k => wordAt (effWord w0011) (1 + k)) (prog 6) t (-1)) = true :=
  eternal w0011 tbl6 1 6 (by omega) (by decide) (by decide) (by decide) (by decide)

theorem eternal_0111_p2 : ∀ t, fits (colPattern w0111) ((2 + t) % 4)
    (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) (2 + k)) (prog 7) t (-1)) = true :=
  eternal w0111 tbl7 2 7 (by omega) (by decide) (by decide) (by decide) (by decide)

/-- **Finiteness is essential in `C3 w0001`**, in the kit's own form: the infinite start `prog 4` keeps the pattern
from `K = 0` on. -/
theorem kit_0001 : ∃ K, ∀ k, K ≤ k →
    fits (colPattern w0001) (k % 4) (Rule30DrivenLeft.L (fun k => wordAt (effWord w0001) k) (prog 4) k (-1)) = true :=
  ⟨0, fun k _ => by simpa using eternal_0001 k⟩

/-- **Finiteness is essential in `C3 w0011`**, in the kit's own form (`prog 5`). -/
theorem kit_0011 : ∃ K, ∀ k, K ≤ k →
    fits (colPattern w0011) (k % 4) (Rule30DrivenLeft.L (fun k => wordAt (effWord w0011) k) (prog 5) k (-1)) = true :=
  ⟨0, fun k _ => by simpa using eternal_0011_p0 k⟩

/-- **Linear lower bounds for every `M`.** The `M`-term truncation keeps the pattern at every step `t < 7 M + a - 1`. -/
theorem lower_0001 (M : Nat) :
    ((List.range M).map fun i => 4 + 7 * i).length = M ∧
    (∀ k : Nat, 1 ≤ k → progT 4 M (-(k : Int)) = true → k ∈ (List.range M).map fun i => 4 + 7 * i) ∧
    ∀ t, t + 1 < 7 * M + 4 → fits (colPattern w0001) ((0 + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0001) (0 + k)) (progT 4 M) t (-1)) = true :=
  lower w0001 0 4 M (by omega) eternal_0001
theorem lower_0011_p0 (M : Nat) :
    ((List.range M).map fun i => 5 + 7 * i).length = M ∧
    (∀ k : Nat, 1 ≤ k → progT 5 M (-(k : Int)) = true → k ∈ (List.range M).map fun i => 5 + 7 * i) ∧
    ∀ t, t + 1 < 7 * M + 5 → fits (colPattern w0011) ((0 + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0011) (0 + k)) (progT 5 M) t (-1)) = true :=
  lower w0011 0 5 M (by omega) eternal_0011_p0
theorem lower_0011_p1 (M : Nat) :
    ((List.range M).map fun i => 6 + 7 * i).length = M ∧
    (∀ k : Nat, 1 ≤ k → progT 6 M (-(k : Int)) = true → k ∈ (List.range M).map fun i => 6 + 7 * i) ∧
    ∀ t, t + 1 < 7 * M + 6 → fits (colPattern w0011) ((1 + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0011) (1 + k)) (progT 6 M) t (-1)) = true :=
  lower w0011 1 6 M (by omega) eternal_0011_p1
theorem lower_0111_p2 (M : Nat) :
    ((List.range M).map fun i => 7 + 7 * i).length = M ∧
    (∀ k : Nat, 1 ≤ k → progT 7 M (-(k : Int)) = true → k ∈ (List.range M).map fun i => 7 + 7 * i) ∧
    ∀ t, t + 1 < 7 * M + 7 → fits (colPattern w0111) ((2 + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) (2 + k)) (progT 7 M) t (-1)) = true :=
  lower w0111 2 7 M (by omega) eternal_0111_p2

/-- **No horizon below `7 M + a`.** If the infinite start `prog a` keeps the pattern from phase `φ` for ever, then for
every `M` some start black at no more than `M` depths keeps it at every step `t` with `t + 1 < 7 M + a`. -/
theorem no_horizon (w : List Bool) (φ a M : Nat) (ha : 1 ≤ a ∧ a ≤ 7)
    (hall : ∀ t, fits (colPattern w) ((φ + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w) (φ + k)) (prog a) t (-1)) = true) :
    ¬ ∀ (s : Int → Bool) (l : List Nat), l.length ≤ M → (∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) →
      ∃ t, t + 1 < 7 * M + a ∧ fits (colPattern w) ((φ + t) % 4)
        (Rule30DrivenLeft.L (fun k => wordAt (effWord w) (φ + k)) s t (-1)) = false := by
  intro h
  obtain ⟨hlen, hdep, hkeep⟩ := lower w φ a M ha hall
  obtain ⟨t, ht, hf⟩ := h (progT a M) _ (Nat.le_of_eq hlen) hdep
  rw [hkeep t ht] at hf
  exact Bool.noConfusion hf

theorem no_horizon_0001 (M : Nat) : ¬ ∀ (s : Int → Bool) (l : List Nat), l.length ≤ M →
    (∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) →
    ∃ t, t + 1 < 7 * M + 4 ∧ fits (colPattern w0001) ((0 + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0001) (0 + k)) s t (-1)) = false :=
  no_horizon w0001 0 4 M (by omega) eternal_0001

theorem no_horizon_0011_p0 (M : Nat) : ¬ ∀ (s : Int → Bool) (l : List Nat), l.length ≤ M →
    (∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) →
    ∃ t, t + 1 < 7 * M + 5 ∧ fits (colPattern w0011) ((0 + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0011) (0 + k)) s t (-1)) = false :=
  no_horizon w0011 0 5 M (by omega) eternal_0011_p0

theorem no_horizon_0011_p1 (M : Nat) : ¬ ∀ (s : Int → Bool) (l : List Nat), l.length ≤ M →
    (∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) →
    ∃ t, t + 1 < 7 * M + 6 ∧ fits (colPattern w0011) ((1 + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0011) (1 + k)) s t (-1)) = false :=
  no_horizon w0011 1 6 M (by omega) eternal_0011_p1

theorem no_horizon_0111_p2 (M : Nat) : ¬ ∀ (s : Int → Bool) (l : List Nat), l.length ≤ M →
    (∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) →
    ∃ t, t + 1 < 7 * M + 7 ∧ fits (colPattern w0111) ((2 + t) % 4)
      (Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) (2 + k)) s t (-1)) = false :=
  no_horizon w0111 2 7 M (by omega) eternal_0111_p2

end FewBlackEther
end Rule30Open
