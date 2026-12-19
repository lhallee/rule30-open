module

public import Rule30Open.Columns.Traps001
public import Ruliology.CellularAutomata.Rule30EtherThreeReach

/-!
# A right half of 25 cells that never enters the kit's trap for `001`

The kit reduces `001` to entry into its trap `t001` (`Rule30EtherThree.AbsorptionT t001`): every finitely supported
right half driven by `001`, from any phase, eventually has its first 47 cells in a state of `t001` whose label reads
the drive's phase. [Traps001](Traps001.md) refutes this with a half of 48 cells that starts in `trap001fifteen`. Here a
half of 25 cells refutes it: cells 1 to 25 read `1000011000110001111101111`, cell 1 first, white beyond, driven from
phase 1. At step 31 its first 52 cells are state 85 of `trap001fifteen`, the trap keeps them there, and a half in both
traps at one step would contradict their separation (`fifteen_apart_t001` of Traps001).

* `stays`: once a driven half is in a closed set, it stays in it at every later step, its label advancing with the
  phase. It is the kit's `PTrap.invariant` for a set of windows of WordTraps that passes only `closedCheck`, and the
  induction of `never_enters_fwd` of Traps001 from any step and any state.
* `half25`, `x25`, `drive25`, `half25_window`, `half25_enters_fifteen`: the half, its cells, its drive, and its entry
  into `trap001fifteen` at step 31, a kernel run of 31 steps of the kit's `rowN`.
* `half25_never_enters_t001`, `not_absorptionT_t001_25`: it never has its first 47 cells in a state of `t001` whose
  label reads the drive's phase, so the kit's statement fails at this half.

The half comes from the backward search of `python -m computations.backward_entry`. The natural-language argument is
`SmallHalf001.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open.SmallHalf001

open Ruliology.CellularAutomata Rule30Open BitGame

/-- **A closed set keeps a half that is in it.** Once the first `S.K` cells of a driven half are a state of a closed set
whose label reads the drive's phase, they are a state of it, with a label of the right phase, at every later step. This
is the kit's `Rule30EtherThree.PTrap.invariant` for a `WTrap` that passes only `closedCheck`, with any block. -/
theorem stays (S : WTrap) (hS : S.closedCheck = true) (c x : Nat → Bool) (φ : Nat)
    (hc : ∀ t, c t = S.b.getD ((t + φ) % S.b.length) false) (s0 j0 : Nat) (hj0 : j0 < S.n)
    (henc0 : Rule30EtherThree.EncF (Rule30Ether.drv c x) S.K s0 0 (S.st j0))
    (hlab0 : S.lab j0 % S.b.length = (s0 + φ) % S.b.length) :
    ∀ s, ∃ j, j < S.n ∧ Rule30EtherThree.EncF (Rule30Ether.drv c x) S.K (s0 + s) 0 (S.st j) ∧
      S.lab j % S.b.length = (s0 + s + φ) % S.b.length := by
  unfold WTrap.closedCheck at hS
  rw [Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨hm, hall⟩ := hS
  have hdvd : S.b.length ∣ S.m := Nat.dvd_of_mod_eq_zero hm
  have hok : ∀ j, j < S.n → S.lab j < S.m ∧ S.edgeOK j false = true ∧ S.edgeOK j true = true := by
    intro j hj
    have h := Rule30EtherThree.allBelowT_spec hall j hj
    unfold WTrap.closedOK at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hedge : ∀ j, j < S.n → ∀ z : Bool, S.nxt j z < S.n ∧
      S.st (S.nxt j z) = GameMask.move S.K (col S.b (S.lab j)) z (S.st j) ∧
      S.lab (S.nxt j z) = (S.lab j + 1) % S.m := by
    intro j hj z
    have h : S.edgeOK j z = true := by
      cases z
      · exact (hok j hj).2.1
      · exact (hok j hj).2.2
    unfold WTrap.edgeOK at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  intro s
  induction s with
  | zero => exact ⟨j0, hj0, henc0, by rw [Nat.add_zero]; exact hlab0⟩
  | succ s ih =>
    obtain ⟨j, hj, henc, hlab⟩ := ih
    obtain ⟨hn, hst, hl⟩ := hedge j hj (Rule30Ether.drv c x (s0 + s) (0 + 1 + S.K))
    refine ⟨_, hn, ?_, ?_⟩
    · have hcol : col S.b (S.lab j) = Rule30Ether.drv c x (s0 + s) 0 := by
        rw [Rule30Ether.drv_col0, hc]
        unfold col
        rw [bit_eq_getD, hlab]
      rw [hst, GameMask.move_eq, hcol, ← Nat.add_assoc]
      exact Rule30EtherThree.encF_step (Rule30Ether.drv_isR30 c x) henc
    · rw [hl, Nat.mod_mod_of_dvd _ hdvd, ← Nat.mod_add_mod, hlab, Nat.mod_add_mod,
        show s0 + s + φ + 1 = s0 + (s + 1) + φ by omega]

/-- The half: cells 1 to 25 are `1000011000110001111101111`, cell 1 first, as the bits of a number (bit `i` is cell
`i + 1`). -/
def half25 : Nat := 32476257

/-- The half as a function of the cell: cell `p` is bit `p - 1`, white beyond cell 25. The drive sets cell 0, so its
value here is never read. -/
def x25 (p : Nat) : Bool := half25.testBit (p - 1)

/-- The drive of the kit's `AbsorptionT` from phase 1: the center at step `t` reads `001` at `t + 1`. -/
def drive25 (t : Nat) : Bool := Rule30EtherThree.wordAt3 Rule30EtherThree.w001 (t + 1)

theorem x25_white : ∀ p, 25 < p → x25 p = false := fun p hp =>
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show half25 < 2 ^ 25 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **The computation**: at step 31 the first 52 cells of the half are state 85 of `trap001fifteen`. -/
theorem half25_window : Rule30EtherThree.rowN drive25 half25 31 % 2 ^ 52 = trap001fifteen.st 85 := by
  decide +kernel

/-- The label of state 85 reads the drive's phase at step 31. -/
theorem half25_label : trap001fifteen.lab 85 % trap001fifteen.b.length = (31 + 1) % trap001fifteen.b.length := by
  decide +kernel

/-- **The half enters `trap001fifteen` at step 31.** -/
theorem half25_enters_fifteen :
    Rule30EtherThree.EncF (Rule30Ether.drv drive25 x25) trap001fifteen.K 31 0 (trap001fifteen.st 85) := by
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), fun i hi => ?_⟩
  have hi' : i < 52 := hi
  rw [← half25_window, Nat.testBit_mod_two_pow, decide_eq_true hi', Bool.true_and, Rule30EtherThree.rowN_eq_drv,
    show 0 + 1 + i = i + 1 by omega]
  rfl

/-- **The half of 25 cells never enters `t001`**: at no step are its first 47 cells a state of the kit's trap whose
label reads the drive's phase. From a step at which it would be, `t001` would keep it, `trap001fifteen` keeps it from
step 31, and at a step after both its first 52 cells would be a state of `trap001fifteen` whose first 47 cells are a
state of `t001` with a label of the same phase, which `fifteen_apart_t001` excludes. -/
theorem half25_never_enters_t001 (t1 i : Nat) (hi : i < Rule30EtherThree.t001.n)
    (hph : (t1 + 1) % 3 = Rule30EtherThree.t001.lab i % 3) :
    ¬ Rule30EtherThree.EncF (Rule30Ether.drv drive25 x25) Rule30EtherThree.t001.b t1 0
      (Rule30EtherThree.t001.st i) := by
  intro hr
  have h15 := stays trap001fifteen trap001fifteen_closed drive25 x25 1 (fun _ => rfl) 31 85 (by decide)
    half25_enters_fifteen half25_label
  have hC := stays t001W t001W_closed drive25 x25 1 (fun _ => rfl) t1 i hi hr hph.symm
  obtain ⟨j, hj, hencS, hlabS⟩ := h15 (max t1 31 - 31)
  obtain ⟨k, hk, hencC, hlabC⟩ := hC (max t1 31 - t1)
  rw [show 31 + (max t1 31 - 31) = max t1 31 by omega] at hencS hlabS
  rw [show t1 + (max t1 31 - t1) = max t1 31 by omega] at hencC hlabC
  have hcut : trap001fifteen.st j % 2 ^ t001W.K = t001W.st k := by
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q < t001W.K
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hq, Bool.true_and, hencS.2 q (by
        have : t001W.K ≤ trap001fifteen.K := by decide
        omega), hencC.2 q hq]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hencC.1 (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hphase : t001W.lab k % t001W.b.length = trap001fifteen.lab j % trap001fifteen.b.length := by
    rw [hlabC, hlabS]
    rfl
  have h := Rule30EtherThree.allBelowT_spec (Rule30EtherThree.allBelowT_spec fifteen_apart_t001 k hk) j hj
  simp [hcut, hphase] at h

/-- **The kit's `AbsorptionT t001` is false, at a half of 25 cells**: the half `x25`, white beyond cell 25, driven from
phase 1, never enters `t001`. -/
theorem not_absorptionT_t001_25 : ¬ Rule30EtherThree.AbsorptionT Rule30EtherThree.t001 := fun h => by
  obtain ⟨t1, i, hi, hph, hr⟩ := h x25 25 x25_white 1
  exact half25_never_enters_t001 t1 i hi hph hr

end Rule30Open.SmallHalf001
