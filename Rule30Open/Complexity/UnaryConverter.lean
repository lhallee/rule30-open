module

public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# The unary sandwich in Lean: `U_O ↔ B_O`, and `U_O → Problem3`

The kit states Prize Problem 3 for one-tape machines that read the binary digits of `n` (`Rule30Problem3.Machine`),
and its equivalent forms (`OneTapeGap`, on Mathlib) prove that Problem 1 holds if and only if no one-tape machine that
reads `1ⁿ` decides `c(n)` in time `o(n log n)`. This module joins the two inputs in core Lean, following the unary
sandwich (`findings/complexity/unary-sandwich.md`): both converters as concrete tables with their exact step counts,
both composites (items 2 (a) and 2 (b)), and `U_O ↔ B_O ⟹ Problem3`.

* `UMachine`, `UCfg.step`, `UMachine.run`, `UMachine.DecidesInTime`: the unary model of `OneTapeGap`, in core Lean: a
  head on a two-way infinite tape, a blank and an input symbol, the input `1ⁿ` on the cells `0, …, n - 1`, halting
  states that are never left, and `DecidesInTime M f T`: at step `T n` the state is halting, and accepting iff `f n`.
  `TM`: such a machine with the states `Fin q` and the symbols `Fin s`, which is `OneTapeGap.TM` up to renaming
  (a finite type is in bijection with some `Fin k`, and renaming keeps every run, `run_relabel`; `uOInj_iff_uO`).
* `UO`: no `TM` decides the center column within `A · (n + 1) · (log₂ (n + 1) + 1)` steps, for any `A`;
  `BO`: no machine of the kit computes it within `C · (n + 1) · (log₂ (n + 1) + 1)` steps.
* From unary to binary, item 2 (a). `unaryOfKit M`: for a machine `M` of the kit, the unary machine that first runs the
  converter `u2b` of the finding, which turns `1ⁿ` into the binary digits of `n` by repeated halving, and then runs
  `M`, entering a halting state with `M`'s answer where `M` halts. `u2b_phase`: after exactly
  `u2bTime n = (ℓ + 1) (2 n + ℓ + 2)` steps, `ℓ` the number of digits of `n`, it is in `M`'s start state on cell `0`
  with exactly the kit's input `n` on the tape, and `u2b_conv_state`: at every earlier step it is in a state of the
  converter. `decidesInTime_unaryOfKit`: `Computes M f T` gives `DecidesInTime (unaryOfKit M) f (u2bTime + T)`;
  `unaryTM` renames it to a `TM`.
* From binary to unary, item 2 (b). `binaryOfUnary U`: for a `TM` `U`, the machine of the kit that first runs the
  converter `b2u` of the finding, which turns the kit's digits of `n` into `1ⁿ` by counting down, and then runs `U`.
  `b2u_phase`: after exactly `b2uTime n` steps it is in `U`'s start state on cell `0` with `1ⁿ` on the tape, and
  `b2uTime_eq`: `b2uTime n = 2 (n + 1) (ℓ + 3) - 2 s(n) - 4`, `s(n)` the number of ones among the digits of `n`
  (through Legendre's formula `sumTz_add_popcount`). `computes_binaryOfUnary`: `DecidesInTime U f T` gives
  `Computes (binaryOfUnary U) f (b2uTime + T + 1)`.
* `u2bTime_le`, `b2uTime_le`: each converter takes at most `7 (n + 1) (log₂ (n + 1) + 1)` steps, and
  `u2bTime_le_nlog`: `u2bTime n ≤ 10 n (log₂ n + 1) + 2`. `bO_of_uO : UO → BO`, `uO_of_bO : BO → UO`,
  `uO_iff_bO : UO ↔ BO`, `problem3_of_bO : BO → Problem3`, and `problem3_of_uO : UO → Problem3`.

The converter `u2b`. A cell of the unary region `0, …, n - 1` is `cell live out`: a one (`live`) or a crossed-out one,
with an output digit `out` or none. Pass `k` starts on cell `0` in `scan false false`; it walks right to the blank at
cell `n`, crossing out the first, third, fifth, … of the live cells and keeping their parity, which is digit `k` of `n`
(the uniform rule `scan p seen, cell l o ↦ scan (p ^^ l) (seen || l), cell (l && p) o`); walks back to the blank at
cell `-1` (`back`); walks right over the cells that carry digits and writes digit `k` on cell `k` (`slot`); and walks
back to cell `0` (`back2`). After `k` passes the cell `j` is live iff `2 ^ k ∣ j + 1` and carries digit `j` of `n` iff
`j < k` (`regTape`, `liveAfter`, `outAfter`), so the pass that finds no live cell is pass `ℓ`; it hands over to
`clean`, which walks left turning the digit cells into the kit's digits and every other cell into a blank, and enters
`M`'s start state on cell `0`. Pass `k < ℓ` takes `2 n + 2 k + 4` steps (`pass`), the last pass with the clean-up
`2 n + 2` (`final_pass`).

The converter `b2u`. The digits of `n` form a counter of `ℓ` digits on the cells `r, …, r + ℓ - 1`, with ones on the
cells `0, …, r - 1` (`segTape`). Round `r`, with the counter `v = n - r ≥ 1`, subtracts one (`dec` turns the `tz v`
trailing zeros into ones and the lowest one into a zero), walks back to the cell before the counter (`lsb`), writes a
one in place of the lowest digit (`pick`), carries the counter one cell right (`shift`), and walks back to the last
one (`ret`): `2 tz v + 2 ℓ + 3` steps (`b2u_round`). When the counter is zero, `dec` runs off its end, `erase` wipes
it, and `home` walks back over the ones: `n + 2 ℓ + 2` steps (`b2u_final`).

`lean_shaped_tables.py` runs both tables in Python and checks them against `computations/unary_sandwich.py`.

The natural-language argument is `UnaryConverter.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open.UnaryConverter

open Ruliology.CellularAutomata Rule30Problem3

/-! ### The unary model -/

/-- A deterministic one-tape machine with arbitrary types of states and symbols, as `OneTapeGap.Machine`: a blank and
an input symbol, a start state, halting states and accepting states, and a transition that writes a symbol and moves
the head by at most one cell. -/
structure UMachine where
  /-- States. -/
  Q : Type
  /-- Tape symbols. -/
  Γ : Type
  /-- The blank symbol. -/
  blank : Γ
  /-- The input symbol. -/
  one : Γ
  /-- The start state. -/
  start : Q
  /-- Halting states. -/
  halt : Q → Bool
  /-- Accepting states. -/
  accept : Q → Bool
  /-- New state, written symbol, and head move. -/
  δ : Q → Γ → Q × Γ × Move

/-- A configuration: state, head position, tape. -/
structure UCfg (M : UMachine) where
  q : M.Q
  h : Int
  tape : Int → M.Γ

namespace UCfg

variable {M : UMachine}

/-- One step; a halting state stays put. -/
def step (c : UCfg M) : UCfg M :=
  if M.halt c.q then c else
    ⟨(M.δ c.q (c.tape c.h)).1, (M.δ c.q (c.tape c.h)).2.2.apply c.h,
      fun i => if i = c.h then (M.δ c.q (c.tape c.h)).2.1 else c.tape i⟩

/-- `k` steps from `c`. -/
def iter (c : UCfg M) : Nat → UCfg M
  | 0 => c
  | k + 1 => (c.iter k).step

theorem iter_zero (c : UCfg M) : c.iter 0 = c := rfl

theorem iter_succ (c : UCfg M) (k : Nat) : c.iter (k + 1) = (c.iter k).step := rfl

/-- Steps compose. -/
theorem iter_add (c : UCfg M) (a b : Nat) : c.iter (a + b) = (c.iter a).iter b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, iter_succ, ih, iter_succ]

/-- `a` steps to `d`, then `b` more. -/
theorem iter_add_of_eq {c d : UCfg M} {a : Nat} (h : c.iter a = d) (b : Nat) : c.iter (a + b) = d.iter b := by
  rw [iter_add, h]

/-- A halting configuration stays put. -/
theorem step_of_halt {c : UCfg M} (h : M.halt c.q = true) : c.step = c := by
  simp [step, h]

theorem iter_of_halt {c : UCfg M} (h : M.halt c.q = true) (k : Nat) : c.iter k = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, step_of_halt h]

/-- A step from a state that does not halt, on the scanned symbol `a`, by the transition `(st', a', d)`. -/
theorem step_go {st : M.Q} (hst : M.halt st = false) {st' : M.Q} {a a' : M.Γ} {d : Move}
    (hδ : M.δ st a = (st', a', d)) (h : Int) (τ : Int → M.Γ) (hτ : τ h = a) :
    (⟨st, h, τ⟩ : UCfg M).step = ⟨st', d.apply h, fun i => if i = h then a' else τ i⟩ := by
  subst hτ
  simp only [step, hst, Bool.false_eq_true, ↓reduceIte, hδ]

/-- A state that moves right over every symbol with `P`, writing it back, walks `k` cells over such symbols. -/
theorem walk_right (st : M.Q) (hst : M.halt st = false) (P : M.Γ → Prop)
    (hP : ∀ a, P a → M.δ st a = (st, a, .right)) (h : Int) (τ : Int → M.Γ) (k : Nat)
    (hpath : ∀ j : Nat, j < k → P (τ (h + j))) :
    (⟨st, h, τ⟩ : UCfg M).iter k = ⟨st, h + k, τ⟩ := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter_succ, ih fun j hj => hpath j (by omega), step_go hst (hP _ (hpath k (by omega))) (h + k) τ rfl]
    have htape : (fun i => if i = h + (k : Int) then τ (h + k) else τ i) = τ := by
      funext i
      split <;> simp_all
    rw [htape]
    simp only [Move.apply]
    congr 1
    omega

/-- The same to the left. -/
theorem walk_left (st : M.Q) (hst : M.halt st = false) (P : M.Γ → Prop)
    (hP : ∀ a, P a → M.δ st a = (st, a, .left)) (h : Int) (τ : Int → M.Γ) (k : Nat)
    (hpath : ∀ j : Nat, j < k → P (τ (h - j))) :
    (⟨st, h, τ⟩ : UCfg M).iter k = ⟨st, h - k, τ⟩ := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter_succ, ih fun j hj => hpath j (by omega), step_go hst (hP _ (hpath k (by omega))) (h - k) τ rfl]
    have htape : (fun i => if i = h - (k : Int) then τ (h - k) else τ i) = τ := by
      funext i
      split <;> simp_all
    rw [htape]
    simp only [Move.apply]
    congr 1
    omega

/-- A state that moves left over every symbol with `P`, writing `g` of it, rewrites the `k` cells it passes. -/
theorem walk_left_map (st : M.Q) (hst : M.halt st = false) (P : M.Γ → Prop) (g : M.Γ → M.Γ)
    (hP : ∀ a, P a → M.δ st a = (st, g a, .left)) (h : Int) (τ : Int → M.Γ) (k : Nat)
    (hpath : ∀ j : Nat, j < k → P (τ (h - j))) :
    (⟨st, h, τ⟩ : UCfg M).iter k = ⟨st, h - k, fun i => if h - k < i ∧ i ≤ h then g (τ i) else τ i⟩ := by
  induction k with
  | zero =>
    rw [iter_zero]
    congr 1
    · omega
    · funext i
      split
      · omega
      · rfl
  | succ k ih =>
    rw [iter_succ, ih fun j hj => hpath j (by omega)]
    have hread : (fun i => if h - (k : Int) < i ∧ i ≤ h then g (τ i) else τ i) (h - k) = τ (h - k) := by
      simp only
      split
      · omega
      · rfl
    rw [step_go hst (hP _ (hpath k (by omega))) (h - k) _ hread]
    simp only [Move.apply]
    congr 1
    · omega
    · funext i
      by_cases hi : i = h - k
      · subst hi
        simp only [↓reduceIte]
        split
        · rfl
        · omega
      · simp only [hi, ↓reduceIte]
        split
        · split
          · rfl
          · omega
        · split
          · omega
          · rfl

end UCfg

namespace UMachine

/-- The input `1ⁿ` on the cells `0, …, n - 1`, blanks elsewhere, with the head on cell `0` in the start state. -/
def init (M : UMachine) (n : Nat) : UCfg M :=
  ⟨M.start, 0, fun i => if 0 ≤ i ∧ i < n then M.one else M.blank⟩

/-- The run on `1ⁿ`: the configuration after `t` steps. -/
def run (M : UMachine) (n t : Nat) : UCfg M := (M.init n).iter t

/-- `M` decides `f` within time `T`: on input `1ⁿ` it is in a halting state at step `T n`, an accepting one iff
`f n` (`OneTapeGap.DecidesInTime`). -/
def DecidesInTime (M : UMachine) (f : Nat → Bool) (T : Nat → Nat) : Prop :=
  ∀ n, M.halt (M.run n (T n)).q = true ∧ M.accept (M.run n (T n)).q = f n

/-- A run that has halted stays put. -/
theorem run_add_of_halt {M : UMachine} {n t : Nat} (h : M.halt (M.run n t).q = true) (k : Nat) :
    M.run n (t + k) = M.run n t := by
  unfold run
  rw [UCfg.iter_add]
  exact UCfg.iter_of_halt h k

/-- More time does no harm. -/
theorem DecidesInTime.mono {M : UMachine} {f : Nat → Bool} {T T' : Nat → Nat} (h : M.DecidesInTime f T)
    (hT : ∀ n, T n ≤ T' n) : M.DecidesInTime f T' := fun n => by
  have e := run_add_of_halt (h n).1 (T' n - T n)
  rw [Nat.add_sub_cancel' (hT n)] at e
  rw [e]
  exact h n

end UMachine

/-- A deterministic one-tape Turing machine on unary input with finitely many states and tape symbols: the states
`Fin q` and the symbols `Fin s`, with a blank, an input symbol and a start state. This is `OneTapeGap.TM` with its
finite types renamed to `Fin` types. -/
structure TM where
  /-- The number of states. -/
  q : Nat
  /-- The number of tape symbols. -/
  s : Nat
  /-- The blank symbol. -/
  blank : Fin s
  /-- The input symbol. -/
  one : Fin s
  /-- The start state. -/
  start : Fin q
  /-- Halting states. -/
  halt : Fin q → Bool
  /-- Accepting states. -/
  accept : Fin q → Bool
  /-- New state, written symbol, and head move. -/
  δ : Fin q → Fin s → Fin q × Fin s × Move

/-- The machine of a `TM`. -/
abbrev TM.toUMachine (M : TM) : UMachine where
  Q := Fin M.q
  Γ := Fin M.s
  blank := M.blank
  one := M.one
  start := M.start
  halt := M.halt
  accept := M.accept
  δ := M.δ

/-- **`U_O`**: no one-tape machine on unary input decides the center column in time `O(n log n)`, that is within
`A · (n + 1) · (log₂ (n + 1) + 1)` steps for some constant `A`. -/
def UO : Prop :=
  ¬ ∃ (M : TM) (A : Nat),
    M.toUMachine.DecidesInTime Rule30Prize.center fun n => A * (n + 1) * (Nat.log2 (n + 1) + 1)

/-- **`B_O`**: no machine of the kit's binary model computes the center column in time `O(n log n)`, that is within
`C · (n + 1) · (log₂ (n + 1) + 1)` steps for some constant `C`. -/
def BO : Prop :=
  ¬ ∃ (M : Machine) (C : Nat), Computes M Rule30Prize.center fun n => C * (n + 1) * (Nat.log2 (n + 1) + 1)

/-! ### Renaming states and symbols -/

/-- The `TM` of a machine whose states and symbols are coded into `Fin q` and `Fin s`; `dQ`, `dΓ` decode. -/
def relabel (G : UMachine) (q s : Nat) (eQ : G.Q → Fin q) (dQ : Fin q → G.Q) (eΓ : G.Γ → Fin s)
    (dΓ : Fin s → G.Γ) : TM where
  q := q
  s := s
  blank := eΓ G.blank
  one := eΓ G.one
  start := eQ G.start
  halt := fun p => G.halt (dQ p)
  accept := fun p => G.accept (dQ p)
  δ := fun p a => ((G.δ (dQ p) (dΓ a)).1 |> eQ, (G.δ (dQ p) (dΓ a)).2.1 |> eΓ, (G.δ (dQ p) (dΓ a)).2.2)

/-- **Renaming keeps every run**: the renamed machine runs through the codes of the configurations of `G`. -/
theorem run_relabel (G : UMachine) {q s : Nat} {eQ : G.Q → Fin q} {dQ : Fin q → G.Q} {eΓ : G.Γ → Fin s}
    {dΓ : Fin s → G.Γ} (hQ : ∀ x, dQ (eQ x) = x) (hΓ : ∀ x, dΓ (eΓ x) = x) (n t : Nat) :
    (relabel G q s eQ dQ eΓ dΓ).toUMachine.run n t =
      ⟨eQ (G.run n t).q, (G.run n t).h, fun i => eΓ ((G.run n t).tape i)⟩ := by
  induction t with
  | zero =>
    show (⟨eQ G.start, 0, fun i => if 0 ≤ i ∧ i < n then eΓ G.one else eΓ G.blank⟩ :
      UCfg (relabel G q s eQ dQ eΓ dΓ).toUMachine) = _
    simp only [UMachine.run, UMachine.init, UCfg.iter_zero]
    congr 1
    funext i
    exact (apply_ite eΓ _ _ _).symm
  | succ t ih =>
    simp only [UMachine.run, UCfg.iter_succ] at ih ⊢
    rw [ih]
    generalize (G.init n).iter t = c
    by_cases hh : G.halt c.q = true
    · have h1 : (relabel G q s eQ dQ eΓ dΓ).toUMachine.halt (eQ c.q) = true := by
        show G.halt (dQ (eQ c.q)) = true
        rw [hQ]
        exact hh
      rw [UCfg.step_of_halt h1, UCfg.step_of_halt hh]
    · have hh' : G.halt c.q = false := by simpa using hh
      simp only [UCfg.step, TM.toUMachine, relabel, hQ, hΓ, hh', Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      split <;> rfl

/-- Renaming keeps deciding. -/
theorem decidesInTime_relabel {G : UMachine} {q s : Nat} {eQ : G.Q → Fin q} {dQ : Fin q → G.Q}
    {eΓ : G.Γ → Fin s} {dΓ : Fin s → G.Γ} (hQ : ∀ x, dQ (eQ x) = x) (hΓ : ∀ x, dΓ (eΓ x) = x)
    {f : Nat → Bool} {T : Nat → Nat} (h : G.DecidesInTime f T) :
    (relabel G q s eQ dQ eΓ dΓ).toUMachine.DecidesInTime f T := fun n => by
  rw [run_relabel G hQ hΓ]
  show G.halt (dQ (eQ _)) = true ∧ G.accept (dQ (eQ _)) = f n
  rw [hQ]
  exact h n

/-! ### The composite machine: `u2b`, then a machine of the kit -/

/-- The states of `unaryOfKit M` for a machine `M` with the states `Fin (q + 1)`: the states of the converter `u2b`
(`scan p seen` with the parity of the live cells met and whether one was met, `back d` and `slot d` carrying a digit,
`back2`, `clean`), the states of `M`, and one halting state per answer. -/
inductive CState (q : Nat)
  | scan (p seen : Bool)
  | back (d : Bool)
  | slot (d : Bool)
  | back2
  | clean
  | kit (p : Fin (q + 1))
  | done (b : Bool)

/-- The symbols of `unaryOfKit M` for a machine `M` with the symbols `Fin (s + 3)`: those of `M`, whose blank is the
blank, and the cells of the unary region, `cell live out`: a one if `live`, a crossed-out one otherwise, with the
output digit `out` or none. The input symbol is `cell true none`. -/
inductive CSym (s : Nat)
  | kit (a : Fin (s + 3))
  | cell (live : Bool) (out : Option Bool)

/-- The blank: the kit's blank. -/
def CSym.blank {s : Nat} : CSym s := .kit ⟨0, by omega⟩

/-- The number of the kit's symbol for an output digit: `1` for the digit `0`, `2` for the digit `1`, the blank `0`
for none. -/
def outNum : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

theorem outNum_lt (o : Option Bool) : outNum o < 3 := by
  rcases o with _ | _ | _ <;> decide

/-- The kit's symbol for an output digit. -/
def outCode {s : Nat} (o : Option Bool) : Fin (s + 3) := ⟨outNum o, by have := outNum_lt o; omega⟩

/-- What a state of `M` reads: its own symbols, and the blank for a cell of the unary region (never met on a run). -/
def readKit {s : Nat} : CSym s → Fin (s + 3)
  | .kit a => a
  | .cell _ _ => ⟨0, by omega⟩

/-- The transition table of `unaryOfKit M`. The scan of a pass is the uniform rule
`scan p seen, cell l o ↦ scan (p ^^ l) (seen || l), cell (l && p) o`: a live cell met at even parity is crossed out,
and the parity counts the live cells. The rows `slot d, kit a` and `kit p, cell l o` are never used on a run. -/
def cδ (M : Machine) : CState M.q → CSym M.s → CState M.q × CSym M.s × Move
  | .scan p seen, .kit a => (if seen then .back p else .clean, .kit a, .left)
  | .scan p seen, .cell l o => (.scan (p ^^ l) (seen || l), .cell (l && p) o, .right)
  | .back d, .kit a => (.slot d, .kit a, .right)
  | .back d, .cell l o => (.back d, .cell l o, .left)
  | .slot d, .kit a => (.slot d, .kit a, .right)
  | .slot d, .cell l none => (.back2, .cell l (some d), .left)
  | .slot d, .cell l (some e) => (.slot d, .cell l (some e), .right)
  | .back2, .kit a => (.scan false false, .kit a, .right)
  | .back2, .cell l o => (.back2, .cell l o, .left)
  | .clean, .kit a => (.kit ⟨0, Nat.succ_pos _⟩, .kit a, .right)
  | .clean, .cell _ o => (.clean, .kit (outCode o), .left)
  | .kit p, x =>
    match M.δ p (readKit x) with
    | .inl b => (.done b, x, .stay)
    | .inr (p', a', d) => (.kit p', .kit a', d)
  | .done b, x => (.done b, x, .stay)

/-- The halting states `done b`. -/
def CState.isDone {q : Nat} : CState q → Bool
  | .done _ => true
  | _ => false

/-- The answer of a halting state. -/
def CState.answer {q : Nat} : CState q → Bool
  | .done b => b
  | _ => false

/-- The states of the converter. -/
def CState.isConv {q : Nat} : CState q → Bool
  | .kit _ => false
  | .done _ => false
  | _ => true

/-- **The composite** `U_M`: the converter `u2b`, then `M`; where `M` halts with `b` it enters `done b`. -/
abbrev unaryOfKit (M : Machine) : UMachine where
  Q := CState M.q
  Γ := CSym M.s
  blank := CSym.blank
  one := .cell true none
  start := .scan false false
  halt := CState.isDone
  accept := CState.answer
  δ := cδ M

/-! ### The tapes of the converter -/

/-- The unary region `0, …, n - 1`, the cell `j` live as `live j` and carrying `out j`; blanks elsewhere. -/
def regTape {s : Nat} (n : Nat) (live : Nat → Bool) (out : Nat → Option Bool) (i : Int) : CSym s :=
  if 0 ≤ i ∧ i < n then .cell (live i.toNat) (out i.toNat) else CSym.blank

/-- After `k` passes the cell `j` is live iff `2 ^ k ∣ j + 1`. -/
def liveAfter (k j : Nat) : Bool := decide (2 ^ k ∣ j + 1)

/-- After `k` passes the cell `j` carries digit `j` of `n` iff `j < k`. -/
def outAfter (n k j : Nat) : Option Bool := if j < k then some (n.testBit j) else none

theorem regTape_in {s n : Nat} {live : Nat → Bool} {out : Nat → Option Bool} {j : Nat} (hj : j < n) :
    (regTape n live out (j : Int) : CSym s) = .cell (live j) (out j) := by
  unfold regTape
  rw [ite_eq_left (by omega), Int.toNat_natCast]

theorem regTape_out {s n : Nat} {live : Nat → Bool} {out : Nat → Option Bool} {i : Int}
    (hi : i < 0 ∨ (n : Int) ≤ i) : (regTape n live out i : CSym s) = CSym.blank := by
  unfold regTape
  rw [ite_eq_right (by omega)]

theorem regTape_congr {s n : Nat} {live live' : Nat → Bool} {out out' : Nat → Option Bool}
    (hl : ∀ j, j < n → live j = live' j) (ho : ∀ j, j < n → out j = out' j) :
    (regTape n live out : Int → CSym s) = regTape n live' out' := by
  funext i
  unfold regTape
  split
  · rw [hl _ (by omega), ho _ (by omega)]
  · rfl

/-- Writing a cell of the region changes `live` and `out` at that cell. -/
theorem regTape_update {s n : Nat} {live : Nat → Bool} {out : Nat → Option Bool} {j : Nat} (hj : j < n)
    (l : Bool) (o : Option Bool) :
    (fun i => if i = (j : Int) then CSym.cell l o else (regTape n live out i : CSym s)) =
      regTape n (fun x => if x = j then l else live x) (fun x => if x = j then o else out x) := by
  funext i
  unfold regTape
  by_cases hi : i = (j : Int)
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left (by omega), Int.toNat_natCast]
    simp
  · rw [ite_eq_right hi]
    split
    · have hne : i.toNat ≠ j := by omega
      simp [hne]
    · rfl

/-- Writing back the scanned symbol leaves the tape unchanged. -/
theorem update_self {α : Type} (τ : Int → α) (h : Int) (a : α) (ha : τ h = a) :
    (fun i => if i = h then a else τ i) = τ := by
  funext i
  by_cases hi : i = h
  · rw [ite_eq_left hi, hi, ha]
  · rw [ite_eq_right hi]

/-! ### Halving: the arithmetic of a scan -/

theorem parity_succ (j m : Nat) :
    (decide (j / m % 2 = 1) ^^ decide (m ∣ j + 1)) = decide ((j + 1) / m % 2 = 1) := by
  by_cases h : m ∣ j + 1
  · rw [Nat.succ_div_of_dvd h, decide_eq_true h]
    rcases Nat.mod_two_eq_zero_or_one (j / m) with h2 | h2
    · rw [decide_eq_false (by omega), decide_eq_true (by omega)]
      rfl
    · rw [decide_eq_true h2, decide_eq_false (by omega)]
      rfl
  · rw [Nat.succ_div_of_not_dvd h, decide_eq_false h, Bool.xor_false]

theorem seen_succ (j m : Nat) :
    (decide (m ≤ j) || decide (m ∣ j + 1)) = decide (m ≤ j + 1) := by
  by_cases h : m ∣ j + 1
  · rw [decide_eq_true h, Bool.or_true, decide_eq_true (Nat.le_of_dvd (by omega) h)]
  · have hne : m ≠ j + 1 := fun e => h (e ▸ Nat.dvd_refl _)
    rw [decide_eq_false h, Bool.or_false]
    exact decide_eq_decide.mpr ⟨fun h1 => by omega, fun h1 => by omega⟩

theorem live_succ (j k : Nat) :
    (liveAfter k j && decide (j / 2 ^ k % 2 = 1)) = liveAfter (k + 1) j := by
  unfold liveAfter
  by_cases h : 2 ^ k ∣ j + 1
  · obtain ⟨c, hc⟩ := h
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : (j + 1) / 2 ^ k = c := by rw [hc, Nat.mul_div_cancel_left c hpos]
    have hdiv' : j / 2 ^ k + 1 = c := by
      rw [← hdiv, Nat.succ_div_of_dvd ⟨c, hc⟩]
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.mul_zero] at hc
        omega
      · exact h0
    have hiff : 2 ^ (k + 1) ∣ j + 1 ↔ 2 ∣ c := by
      rw [hc, Nat.pow_succ]
      exact Nat.mul_dvd_mul_iff_left hpos
    rw [decide_eq_true ⟨c, hc⟩, Bool.true_and]
    exact decide_eq_decide.mpr ⟨fun h1 => hiff.mpr (by omega), fun h1 => by have := hiff.mp h1; omega⟩
  · rw [decide_eq_false h, Bool.false_and]
    refine (decide_eq_false fun h1 => h ?_).symm
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ k)) h1

theorem parity_step (j k : Nat) :
    (decide (j / 2 ^ k % 2 = 1) ^^ liveAfter k j) = decide ((j + 1) / 2 ^ k % 2 = 1) :=
  parity_succ j (2 ^ k)

theorem seen_step (j k : Nat) : (decide (2 ^ k ≤ j) || liveAfter k j) = decide (2 ^ k ≤ j + 1) :=
  seen_succ j (2 ^ k)

/-! ### The converter, pass by pass -/

section Converter

variable {M : Machine}

theorem cδ_scan_cell (p seen l : Bool) (o : Option Bool) :
    cδ M (.scan p seen) (.cell l o) = (.scan (p ^^ l) (seen || l), .cell (l && p) o, .right) := rfl

theorem cδ_scan_blank_true (p : Bool) : cδ M (.scan p true) CSym.blank = (.back p, CSym.blank, .left) := rfl

theorem cδ_scan_blank_false (p : Bool) : cδ M (.scan p false) CSym.blank = (.clean, CSym.blank, .left) := rfl

theorem cδ_back_cell (d l : Bool) (o : Option Bool) : cδ M (.back d) (.cell l o) = (.back d, .cell l o, .left) :=
  rfl

theorem cδ_back_blank (d : Bool) : cδ M (.back d) CSym.blank = (.slot d, CSym.blank, .right) := rfl

theorem cδ_slot_some (d l e : Bool) :
    cδ M (.slot d) (.cell l (some e)) = (.slot d, .cell l (some e), .right) := rfl

theorem cδ_slot_none (d l : Bool) : cδ M (.slot d) (.cell l none) = (.back2, .cell l (some d), .left) := rfl

theorem cδ_back2_cell (l : Bool) (o : Option Bool) : cδ M .back2 (.cell l o) = (.back2, .cell l o, .left) := rfl

theorem cδ_back2_blank : cδ M .back2 CSym.blank = (.scan false false, CSym.blank, .right) := rfl

theorem cδ_clean_cell (l : Bool) (o : Option Bool) : cδ M .clean (.cell l o) = (.clean, .kit (outCode o), .left) :=
  rfl

theorem cδ_clean_blank : cδ M .clean CSym.blank = (.kit ⟨0, Nat.succ_pos _⟩, CSym.blank, .right) := rfl

/-- The live cells during the scan of pass `k` with the head on cell `j`: those left of the head are halved. -/
def scanLive (k j x : Nat) : Bool := if x < j then liveAfter (k + 1) x else liveAfter k x

/-- **The scan of pass `k`**, from cell `0` to cell `j ≤ n`: the state carries the parity of the live cells met and
whether one was met, and every live cell met at even parity is crossed out. -/
theorem scan_walk (n k j : Nat) (hj : j ≤ n) :
    (⟨CState.scan false false, 0, regTape n (liveAfter k) (outAfter n k)⟩ : UCfg (unaryOfKit M)).iter j =
      ⟨CState.scan (decide (j / 2 ^ k % 2 = 1)) (decide (2 ^ k ≤ j)), j,
        regTape n (scanLive k j) (outAfter n k)⟩ := by
  induction j with
  | zero =>
    have hl : scanLive k 0 = liveAfter k := by
      funext x
      simp [scanLive]
    have hp : decide (2 ^ k ≤ 0) = false := decide_eq_false (by have := Nat.two_pow_pos k; omega)
    rw [UCfg.iter_zero, hl, Nat.zero_div, hp]
    rfl
  | succ j ih =>
    rw [UCfg.iter_succ, ih (by omega)]
    have hread : (regTape n (scanLive k j) (outAfter n k) (j : Int) : CSym M.s) =
        .cell (liveAfter k j) (outAfter n k j) := by
      rw [regTape_in (by omega)]
      simp [scanLive]
    rw [UCfg.step_go (M := unaryOfKit M) rfl (cδ_scan_cell _ _ _ _) (j : Int) _ hread,
      regTape_update (by omega), parity_step, seen_step, live_succ]
    congr 1
    apply regTape_congr
    · intro x hx
      simp only [scanLive]
      by_cases hxj : x = j
      · subst hxj
        simp
      · have h1 : x < j + 1 ↔ x < j := by omega
        simp [hxj, h1]
    · intro x hx
      by_cases hxj : x = j <;> simp [hxj]

theorem regTape_isCell {s n : Nat} {live : Nat → Bool} {out : Nat → Option Bool} {i : Int} (h0 : 0 ≤ i)
    (hn : i < n) : ∃ l o, (regTape n live out i : CSym s) = .cell l o :=
  ⟨_, _, by unfold regTape; rw [ite_eq_left ⟨h0, hn⟩]⟩

/-- The scan of a pass that finds a live cell, `2 ^ k ≤ n`: at the blank at cell `n` it turns back with digit `k`
of `n`, in `n + 1` steps. -/
theorem scan_to_back (n k : Nat) (hk : 2 ^ k ≤ n) :
    (⟨CState.scan false false, 0, regTape n (liveAfter k) (outAfter n k)⟩ : UCfg (unaryOfKit M)).iter (n + 1) =
      ⟨CState.back (n.testBit k), (n : Int) - 1, regTape n (liveAfter (k + 1)) (outAfter n k)⟩ := by
  have hhalf : (regTape n (scanLive k n) (outAfter n k) : Int → CSym M.s) =
      regTape n (liveAfter (k + 1)) (outAfter n k) :=
    regTape_congr (fun x hx => by simp [scanLive, hx]) (fun _ _ => rfl)
  have hb : (regTape n (liveAfter (k + 1)) (outAfter n k) (n : Int) : CSym M.s) = CSym.blank :=
    regTape_out (by omega)
  rw [UCfg.iter_succ, scan_walk n k n (Nat.le_refl n), hhalf, decide_eq_true hk,
    UCfg.step_go (M := unaryOfKit M) rfl (cδ_scan_blank_true _) _ _ hb, update_self _ _ _ hb,
    ← Nat.testBit_eq_decide_div_mod_eq]
  rfl

/-- The scan of the pass that finds no live cell, `n < 2 ^ k`: at the blank at cell `n` it hands over to `clean`, in
`n + 1` steps. -/
theorem scan_to_clean (n k : Nat) (hk : n < 2 ^ k) :
    (⟨CState.scan false false, 0, regTape n (liveAfter k) (outAfter n k)⟩ : UCfg (unaryOfKit M)).iter (n + 1) =
      ⟨CState.clean, (n : Int) - 1, regTape n (liveAfter (k + 1)) (outAfter n k)⟩ := by
  have hhalf : (regTape n (scanLive k n) (outAfter n k) : Int → CSym M.s) =
      regTape n (liveAfter (k + 1)) (outAfter n k) :=
    regTape_congr (fun x hx => by simp [scanLive, hx]) (fun _ _ => rfl)
  have hb : (regTape n (liveAfter (k + 1)) (outAfter n k) (n : Int) : CSym M.s) = CSym.blank :=
    regTape_out (by omega)
  rw [UCfg.iter_succ, scan_walk n k n (Nat.le_refl n), hhalf, decide_eq_false (Nat.not_le.mpr hk),
    UCfg.step_go (M := unaryOfKit M) rfl (cδ_scan_blank_false _) _ _ hb, update_self _ _ _ hb]
  rfl

/-- A state that walks left over the cells of the region and turns right at the blank before cell `0`: from cell
`m - 1`, `m ≤ n`, it reaches cell `0` in `m + 1` steps. -/
theorem return_walk (st st2 : CState M.q) (hst : CState.isDone st = false)
    (hcell : ∀ l o, cδ M st (.cell l o) = (st, .cell l o, .left))
    (hblank : cδ M st CSym.blank = (st2, CSym.blank, .right)) (n m : Nat) (hm : m ≤ n)
    (live : Nat → Bool) (out : Nat → Option Bool) :
    (⟨st, (m : Int) - 1, regTape n live out⟩ : UCfg (unaryOfKit M)).iter (m + 1) =
      ⟨st2, 0, regTape n live out⟩ := by
  have h1 := UCfg.walk_left (M := unaryOfKit M) st hst (fun a => ∃ l o, a = CSym.cell l o)
    (by rintro a ⟨l, o, rfl⟩; exact hcell l o) ((m : Int) - 1) (regTape n live out) m
    (fun j hj => by
      obtain ⟨l, o, h⟩ := regTape_isCell (s := M.s) (live := live) (out := out)
        (show 0 ≤ (m : Int) - 1 - j by omega) (show (m : Int) - 1 - j < n by omega)
      exact ⟨l, o, h⟩)
  have hb : (regTape n live out ((m : Int) - 1 - m) : CSym M.s) = CSym.blank := regTape_out (by omega)
  rw [UCfg.iter_succ, h1, UCfg.step_go (M := unaryOfKit M) hst hblank _ _ hb, update_self _ _ _ hb]
  congr 1
  simp only [Move.apply]
  omega

/-- `slot d` walks right over the `k` cells that carry digits and writes `d` on cell `k < n`, in `k + 1` steps. -/
theorem slot_walk (n k : Nat) (hk : k < n) (d : Bool) (live : Nat → Bool) :
    (⟨CState.slot d, 0, regTape n live (outAfter n k)⟩ : UCfg (unaryOfKit M)).iter (k + 1) =
      ⟨CState.back2, (k : Int) - 1, regTape n (fun x => if x = k then live k else live x)
        (fun x => if x = k then some d else outAfter n k x)⟩ := by
  have h1 := UCfg.walk_right (M := unaryOfKit M) (CState.slot d) rfl (fun a => ∃ l e, a = CSym.cell l (some e))
    (by rintro a ⟨l, e, rfl⟩; exact cδ_slot_some d l e) 0 (regTape n live (outAfter n k)) k
    (fun j hj => ⟨live j, n.testBit j, by
      rw [show (0 : Int) + j = (j : Int) by omega, regTape_in (by omega)]
      simp [outAfter, hj]⟩)
  have hk' : (regTape n live (outAfter n k) (k : Int) : CSym M.s) = .cell (live k) none := by
    rw [regTape_in hk]
    simp [outAfter]
  rw [UCfg.iter_succ, h1, Int.zero_add, UCfg.step_go (M := unaryOfKit M) rfl (cδ_slot_none d (live k)) _ _ hk',
    regTape_update hk]
  rfl

/-- **Pass `k`** of `u2b`, for `2 ^ k ≤ n`: in `2 n + 2 k + 4` steps the live cells are halved and digit `k` of `n`
is written on cell `k`. -/
theorem pass (n k : Nat) (hk : 2 ^ k ≤ n) :
    (⟨CState.scan false false, 0, regTape n (liveAfter k) (outAfter n k)⟩ : UCfg (unaryOfKit M)).iter
        (2 * n + 2 * k + 4) =
      ⟨CState.scan false false, 0, regTape n (liveAfter (k + 1)) (outAfter n (k + 1))⟩ := by
  have hkn : k < n := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hk
  have e : 2 * n + 2 * k + 4 = (n + 1) + (n + 1) + (k + 1) + (k + 1) := by omega
  have hlive : (fun x => if x = k then liveAfter (k + 1) k else liveAfter (k + 1) x) = liveAfter (k + 1) := by
    funext x
    by_cases hx : x = k
    · rw [ite_eq_left hx, hx]
    · rw [ite_eq_right hx]
  have hout : (fun x => if x = k then some (n.testBit k) else outAfter n k x) = outAfter n (k + 1) := by
    funext x
    unfold outAfter
    by_cases hx : x = k
    · rw [ite_eq_left hx, hx, ite_eq_left (by omega)]
    · rw [ite_eq_right hx]
      by_cases hx' : x < k
      · rw [ite_eq_left hx', ite_eq_left (by omega)]
      · rw [ite_eq_right hx', ite_eq_right (by omega)]
  have h1 := UCfg.iter_add_of_eq (scan_to_back (M := M) n k hk) (n + 1)
  rw [return_walk (.back _) (.slot _) rfl (cδ_back_cell _) (cδ_back_blank _) n n (Nat.le_refl n)] at h1
  have h2 := UCfg.iter_add_of_eq h1 (k + 1)
  rw [slot_walk n k hkn, hlive, hout] at h2
  have h3 := UCfg.iter_add_of_eq h2 (k + 1)
  rw [return_walk .back2 (.scan false false) rfl cδ_back2_cell cδ_back2_blank n k (Nat.le_of_lt hkn)] at h3
  rw [e]
  exact h3

/-- What `clean` writes on a cell of the region: the kit's digit for an output digit, and the blank otherwise. -/
def cleanSym {s : Nat} : CSym s → CSym s
  | .cell _ o => .kit (outCode o)
  | .kit a => .kit a

/-- The tape after the clean-up: the kit's symbols for the output digits on the region, blanks elsewhere. -/
def cleanTape {s : Nat} (n : Nat) (out : Nat → Option Bool) (i : Int) : CSym s :=
  if 0 ≤ i ∧ i < n then .kit (outCode (out i.toNat)) else CSym.blank

/-- **The last pass**, for `n < 2 ^ k`: the scan finds no live cell, and `clean` walks left over the region turning
it into the kit's symbols, reaching the blank at cell `-1` after `2 n + 1` steps, and enters `M`'s start state on
cell `0` at step `2 n + 2`. -/
theorem final_pass (n k : Nat) (hk : n < 2 ^ k) :
    (⟨CState.scan false false, 0, regTape n (liveAfter k) (outAfter n k)⟩ : UCfg (unaryOfKit M)).iter
        (2 * n + 1) = ⟨CState.clean, -1, cleanTape n (outAfter n k)⟩ ∧
    (⟨CState.scan false false, 0, regTape n (liveAfter k) (outAfter n k)⟩ : UCfg (unaryOfKit M)).iter
        (2 * n + 2) = ⟨CState.kit ⟨0, Nat.succ_pos _⟩, 0, cleanTape n (outAfter n k)⟩ := by
  have h1 := UCfg.walk_left_map (M := unaryOfKit M) CState.clean rfl (fun a => ∃ l o, a = CSym.cell l o) cleanSym
    (by rintro a ⟨l, o, rfl⟩; exact cδ_clean_cell l o) ((n : Int) - 1)
    (regTape n (liveAfter (k + 1)) (outAfter n k)) n
    (fun j hj => by
      obtain ⟨l, o, h⟩ := regTape_isCell (s := M.s) (live := liveAfter (k + 1)) (out := outAfter n k)
        (show 0 ≤ (n : Int) - 1 - j by omega) (show (n : Int) - 1 - j < n by omega)
      exact ⟨l, o, h⟩)
  have htape : (fun i => if (n : Int) - 1 - n < i ∧ i ≤ (n : Int) - 1 then
      cleanSym (regTape n (liveAfter (k + 1)) (outAfter n k) i : CSym M.s)
      else regTape n (liveAfter (k + 1)) (outAfter n k) i) = cleanTape n (outAfter n k) := by
    funext i
    unfold cleanTape
    by_cases hi : 0 ≤ i ∧ i < n
    · rw [ite_eq_left (by omega), ite_eq_left hi]
      unfold regTape
      rw [ite_eq_left hi]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right hi, regTape_out (by omega)]
  have e1 : (n : Int) - 1 - n = -1 := by omega
  have h2 : (⟨CState.scan false false, 0, regTape n (liveAfter k) (outAfter n k)⟩ :
      UCfg (unaryOfKit M)).iter (2 * n + 1) = ⟨CState.clean, -1, cleanTape n (outAfter n k)⟩ := by
    rw [show 2 * n + 1 = (n + 1) + n by omega, UCfg.iter_add, scan_to_clean n k hk, h1, htape, e1]
  refine ⟨h2, ?_⟩
  have hb : (cleanTape n (outAfter n k) (-1) : CSym M.s) = CSym.blank := by
    unfold cleanTape
    rw [ite_eq_right (by omega)]
  rw [UCfg.iter_succ, h2, UCfg.step_go (M := unaryOfKit M) rfl cδ_clean_blank _ _ hb, update_self _ _ _ hb]
  rfl

/-! ### All passes -/

/-- The number `ℓ` of binary digits of `n`: `0` for `n = 0`, else `log₂ n + 1`. -/
def numDigits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem lt_numDigits_iff (n i : Nat) : i < numDigits n ↔ 2 ^ i ≤ n := by
  unfold numDigits
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    have h1 : i < n.log2 + 1 ↔ i ≤ n.log2 := by omega
    rw [h1]
    exact Nat.le_log2 hn

theorem numDigits_le (n : Nat) : numDigits n ≤ n := by
  unfold numDigits
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have h : n.log2 < n := (Nat.log2_lt hn).2 Nat.lt_two_pow_self
    omega

theorem lt_two_pow_numDigits (n : Nat) : n < 2 ^ numDigits n := by
  unfold numDigits
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact Nat.lt_log2_self

/-- The steps of the first `k` passes: `Σ_{j < k} (2 n + 2 j + 4) = k (2 n + k + 3)`. -/
def passesTime (n k : Nat) : Nat := k * (2 * n + k + 3)

theorem passesTime_succ (n k : Nat) : passesTime n (k + 1) = passesTime n k + (2 * n + 2 * k + 4) := by
  unfold passesTime
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

/-- **The first `k ≤ ℓ` passes** take `k (2 n + k + 3)` steps; after them the cell `j` is live iff `2 ^ k ∣ j + 1`
and carries digit `j` of `n` iff `j < k`. -/
theorem passes (n k : Nat) (hk : k ≤ numDigits n) :
    (unaryOfKit M).run n (passesTime n k) =
      ⟨CState.scan false false, 0, regTape n (liveAfter k) (outAfter n k)⟩ := by
  induction k with
  | zero =>
    rw [show passesTime n 0 = 0 from Nat.zero_mul _]
    show (⟨CState.scan false false, 0, fun i => if 0 ≤ i ∧ i < n then CSym.cell true none else CSym.blank⟩ :
      UCfg (unaryOfKit M)) = _
    congr 1
    funext i
    unfold regTape liveAfter outAfter
    split
    · simp
    · rfl
  | succ k ih =>
    have h2k : 2 ^ k ≤ n := (lt_numDigits_iff n k).1 (by omega)
    rw [passesTime_succ, UMachine.run, UCfg.iter_add, ← UMachine.run, ih (by omega), pass n k h2k]

/-- The exact time of the converter: `ℓ (2 n + ℓ + 3)` for the passes that write the digits, and `2 n + 2` for the
last pass with the clean-up. -/
def u2bTime (n : Nat) : Nat := passesTime n (numDigits n) + (2 * n + 2)

/-- `u2bTime n = (ℓ + 1) (2 n + ℓ + 2) = 2 n (ℓ + 1) + ℓ² + 3 ℓ + 2`, the count of the finding. -/
theorem u2bTime_eq (n : Nat) : u2bTime n = (numDigits n + 1) * (2 * n + numDigits n + 2) := by
  unfold u2bTime passesTime
  generalize numDigits n = l
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

/-- A configuration of `M` as one of `unaryOfKit M`. -/
def emb (c : Cfg M) : UCfg (unaryOfKit M) := ⟨CState.kit c.state, c.head, fun i => CSym.kit (c.tape i)⟩

/-- The clean-up leaves exactly the kit's input `n`. -/
theorem cleanTape_numDigits (n : Nat) :
    (cleanTape n (outAfter n (numDigits n)) : Int → CSym M.s) = fun i => CSym.kit ((M.init n).tape i) := by
  funext i
  unfold cleanTape Machine.init outAfter
  simp only
  by_cases hi : 0 ≤ i ∧ i < n
  · rw [ite_eq_left hi]
    by_cases hd : i.toNat < numDigits n
    · have h2 : 2 ^ i.toNat ≤ n := (lt_numDigits_iff n i.toNat).1 hd
      rw [ite_eq_left hd, ite_eq_left ⟨hi.1, h2⟩]
      cases n.testBit i.toNat <;> rfl
    · have h2 : ¬ 2 ^ i.toNat ≤ n := fun h => hd ((lt_numDigits_iff n i.toNat).2 h)
      rw [ite_eq_right hd, ite_eq_right (fun h => h2 h.2)]
      rfl
  · rw [ite_eq_right hi]
    have h2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := by
      rintro ⟨h0, h1⟩
      have : i.toNat < 2 ^ i.toNat := Nat.lt_two_pow_self
      omega
    rw [ite_eq_right h2]
    rfl

/-- **The converter**: from `1ⁿ`, after exactly `u2bTime n` steps the composite is in `M`'s start state on cell `0`
with exactly the kit's input `n` on the tape, the configuration `M.init n`. -/
theorem u2b_phase (n : Nat) : (unaryOfKit M).run n (u2bTime n) = emb (M.init n) := by
  rw [u2bTime, UMachine.run, UCfg.iter_add, ← UMachine.run, passes n (numDigits n) (Nat.le_refl _),
    (final_pass n (numDigits n) (lt_two_pow_numDigits n)).2, cleanTape_numDigits]
  rfl

/-- One step before, the converter is in `clean` on the blank at cell `-1`. -/
theorem u2b_last (n : Nat) : ((unaryOfKit M).run n (passesTime n (numDigits n) + (2 * n + 1))).q = CState.clean := by
  rw [UMachine.run, UCfg.iter_add, ← UMachine.run, passes n (numDigits n) (Nat.le_refl _),
    (final_pass n (numDigits n) (lt_two_pow_numDigits n)).1]

/-- From a state of `M` or a halting state the composite never returns to the converter. -/
theorem isConv_step {c : UCfg (unaryOfKit M)} (h : CState.isConv c.q = false) :
    CState.isConv c.step.q = false := by
  obtain ⟨q, hd, τ⟩ := c
  cases q with
  | kit p =>
    simp only [UCfg.step, unaryOfKit, CState.isDone, Bool.false_eq_true, ↓reduceIte, cδ]
    cases M.δ p (readKit (τ hd)) <;> rfl
  | done b => rfl
  | _ => simp [CState.isConv] at h

theorem isConv_iter {c : UCfg (unaryOfKit M)} (h : CState.isConv c.q = false) (k : Nat) :
    CState.isConv (c.iter k).q = false := by
  induction k with
  | zero => exact h
  | succ k ih => exact isConv_step ih

/-- **The converter takes exactly `u2bTime n` steps**: before that step the composite is in a state of the converter
at every step. -/
theorem u2b_conv_state (n t : Nat) (ht : t < u2bTime n) : CState.isConv ((unaryOfKit M).run n t).q = true := by
  have hlast := u2b_last (M := M) n
  have ht' : t ≤ passesTime n (numDigits n) + (2 * n + 1) := by unfold u2bTime at ht; omega
  cases hc : CState.isConv ((unaryOfKit M).run n t).q with
  | true => rfl
  | false =>
    have := isConv_iter hc (passesTime n (numDigits n) + (2 * n + 1) - t)
    rw [UMachine.run, ← UCfg.iter_add, Nat.add_sub_cancel' ht', ← UMachine.run, hlast] at this
    cases this

/-! ### Then the kit's machine -/

theorem step_emb_inr {c c' : Cfg M} (h : c.step = .inr c') : (emb c).step = emb c' := by
  unfold Cfg.step at h
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at h; cases h
  | inr r =>
    obtain ⟨p, a, d⟩ := r
    rw [hδ] at h
    cases h
    simp only [emb, UCfg.step, unaryOfKit, CState.isDone, Bool.false_eq_true, ↓reduceIte, cδ, readKit, hδ]
    congr 1
    funext i
    split <;> rfl

theorem step_emb_inl {c : Cfg M} {b : Bool} (h : c.step = .inl b) : (emb c).step.q = CState.done b := by
  unfold Cfg.step at h
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b' =>
    rw [hδ] at h
    cases h
    simp only [emb, UCfg.step, unaryOfKit, CState.isDone, Bool.false_eq_true, ↓reduceIte, cδ, readKit, hδ]
  | inr r =>
    obtain ⟨p, a, d⟩ := r
    rw [hδ] at h
    cases h

/-- **The composite follows `M`**: `t` steps after the converter, it is in `M`'s configuration after `t` steps, or in
the halting state of `M`'s answer once `M` has halted. -/
theorem kit_phase (n : Nat) : ∀ t,
    (∀ c, M.run n t = .inr c → (unaryOfKit M).run n (u2bTime n + t) = emb c) ∧
    (∀ b, M.run n t = .inl b → ((unaryOfKit M).run n (u2bTime n + t)).q = CState.done b)
  | 0 => ⟨fun c h => by cases h; exact u2b_phase n, fun b h => by cases h⟩
  | t + 1 => by
    obtain ⟨ih1, ih2⟩ := kit_phase n t
    have hsucc : (unaryOfKit M).run n (u2bTime n + (t + 1)) = ((unaryOfKit M).run n (u2bTime n + t)).step := by
      rw [← Nat.add_assoc]
      rfl
    constructor
    · intro c' h
      cases hr : M.run n t with
      | inl b => simp [Machine.run, hr] at h
      | inr c =>
        have hs : c.step = .inr c' := by simpa [Machine.run, hr] using h
        rw [hsucc, ih1 c hr, step_emb_inr hs]
    · intro b h
      cases hr : M.run n t with
      | inl b' =>
        have hb : b' = b := by simpa [Machine.run, hr] using h
        subst hb
        have hq := ih2 b' hr
        rw [hsucc, UCfg.step_of_halt (by rw [hq]; rfl), hq]
      | inr c =>
        have hs : c.step = .inl b := by simpa [Machine.run, hr] using h
        rw [hsucc, ih1 c hr]
        exact step_emb_inl hs

/-- **Item 2 (a) of the unary sandwich**: if `M` computes `f` within `T` on the binary digits of `n`, the composite
decides `f` on `1ⁿ` within `u2bTime n + T n` steps. -/
theorem decidesInTime_unaryOfKit {f : Nat → Bool} {T : Nat → Nat} (h : Computes M f T) :
    (unaryOfKit M).DecidesInTime f fun n => u2bTime n + T n := fun n => by
  have hq := (kit_phase (M := M) n (T n)).2 (f n) (h n)
  simp only [unaryOfKit]
  rw [hq]
  exact ⟨rfl, rfl⟩

end Converter

/-! ### The composite as a `TM` -/

/-- The code of a state of the composite: the ten states of the converter and the two halting states first, then the
states of `M`. -/
def CState.code {q : Nat} : CState q → Fin (q + 13)
  | .scan p seen => ⟨(if p then 1 else 0) + (if seen then 2 else 0), by split <;> split <;> omega⟩
  | .back d => ⟨if d then 5 else 4, by split <;> omega⟩
  | .slot d => ⟨if d then 7 else 6, by split <;> omega⟩
  | .back2 => ⟨8, by omega⟩
  | .clean => ⟨9, by omega⟩
  | .done b => ⟨if b then 11 else 10, by split <;> omega⟩
  | .kit p => ⟨12 + p.val, by omega⟩

def CState.decode {q : Nat} (x : Fin (q + 13)) : CState q :=
  if h : x.val < 12 then
    match x.val with
    | 0 => .scan false false
    | 1 => .scan true false
    | 2 => .scan false true
    | 3 => .scan true true
    | 4 => .back false
    | 5 => .back true
    | 6 => .slot false
    | 7 => .slot true
    | 8 => .back2
    | 9 => .clean
    | 10 => .done false
    | _ => .done true
  else .kit ⟨x.val - 12, by omega⟩

theorem CState.decode_code {q : Nat} (x : CState q) : CState.decode x.code = x := by
  cases x with
  | scan p seen => cases p <;> cases seen <;> rfl
  | back d => cases d <;> rfl
  | slot d => cases d <;> rfl
  | back2 => rfl
  | clean => rfl
  | done b => cases b <;> rfl
  | kit p =>
    unfold CState.decode CState.code
    rw [dite_eq_right (show ¬ 12 + p.val < 12 by omega)]
    congr 1
    exact Fin.ext (by simp)

/-- The code of a symbol of the composite: the symbols of `M` first, then the six cells of the unary region. -/
def CSym.code {s : Nat} : CSym s → Fin (s + 9)
  | .kit a => ⟨a.val, by omega⟩
  | .cell l o => ⟨s + 3 + ((if l then 3 else 0) + outNum o), by have := outNum_lt o; split <;> omega⟩

def CSym.decode {s : Nat} (x : Fin (s + 9)) : CSym s :=
  if h : x.val < s + 3 then .kit ⟨x.val, h⟩ else
    match x.val - (s + 3) with
    | 0 => .cell false none
    | 1 => .cell false (some false)
    | 2 => .cell false (some true)
    | 3 => .cell true none
    | 4 => .cell true (some false)
    | _ => .cell true (some true)

theorem CSym.decode_code {s : Nat} (x : CSym s) : CSym.decode x.code = x := by
  cases x with
  | kit a =>
    unfold CSym.decode CSym.code
    rw [dite_eq_left a.isLt]
  | cell l o =>
    unfold CSym.decode CSym.code
    rw [dite_eq_right (show ¬ s + 3 + ((if l then 3 else 0) + outNum o) < s + 3 by omega), Nat.add_sub_cancel_left]
    cases l <;> rcases o with _ | _ | _ <;> rfl

/-- **The composite `U_M` as a one-tape machine with finitely many states and symbols**: `q + 13` states and `s + 9`
symbols for a machine `M` of the kit with `q + 1` states and `s + 3` symbols. -/
def unaryTM (M : Machine) : TM :=
  relabel (unaryOfKit M) (M.q + 13) (M.s + 9) CState.code CState.decode CSym.code CSym.decode

/-- **Item 2 (a) of the unary sandwich**: `Computes M f T` implies `DecidesInTime (unaryTM M) f (u2bTime + T)`. -/
theorem decidesInTime_unaryTM {M : Machine} {f : Nat → Bool} {T : Nat → Nat} (h : Computes M f T) :
    (unaryTM M).toUMachine.DecidesInTime f fun n => u2bTime n + T n :=
  decidesInTime_relabel CState.decode_code CSym.decode_code (decidesInTime_unaryOfKit h)

/-! ### The bound and the sandwich -/

theorem numDigits_le_log2_succ (n : Nat) : numDigits n ≤ Nat.log2 (n + 1) + 1 := by
  unfold numDigits
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have : n.log2 ≤ (n + 1).log2 :=
      (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le hn) (Nat.le_succ n))
    omega

theorem log2_succ_lt (n : Nat) : Nat.log2 (n + 1) < n + 1 := (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self

/-- **The converter takes time `O(n log n)`**: `u2bTime n ≤ 6 (n + 1) (log₂ (n + 1) + 1)`. -/
theorem u2bTime_le (n : Nat) : u2bTime n ≤ 6 * (n + 1) * (Nat.log2 (n + 1) + 1) := by
  rw [u2bTime_eq]
  have h1 := numDigits_le_log2_succ n
  have h2 := log2_succ_lt n
  generalize numDigits n = l at h1
  generalize Nat.log2 (n + 1) = L at h1 h2
  have h3 : l + 1 ≤ 2 * (L + 1) := by omega
  have h4 : 2 * n + l + 2 ≤ 3 * (n + 1) := by omega
  calc (l + 1) * (2 * n + l + 2) ≤ (2 * (L + 1)) * (3 * (n + 1)) := Nat.mul_le_mul h3 h4
    _ = 6 * (n + 1) * (L + 1) := by
      rw [Nat.mul_mul_mul_comm, Nat.mul_comm (L + 1) (n + 1), ← Nat.mul_assoc]

/-- **`B_O` implies the kit's Problem 3**: time `C (n + 1)` is time `C (n + 1) (log₂ (n + 1) + 1)`. -/
theorem problem3_of_bO (h : BO) : Problem3 := by
  rintro ⟨M, C, hM⟩
  refine h ⟨M, C, hM.mono fun n => ?_⟩
  have := Nat.mul_le_mul_left (C * (n + 1)) (show 1 ≤ Nat.log2 (n + 1) + 1 by omega)
  rwa [Nat.mul_one] at this

/-- **`U_O` implies `B_O`**: a machine of the kit within `C (n + 1) (log₂ (n + 1) + 1)` steps gives, after the
converter, a unary machine within `(C + 6) (n + 1) (log₂ (n + 1) + 1)` steps. -/
theorem bO_of_uO (h : UO) : BO := by
  rintro ⟨M, C, hM⟩
  refine h ⟨unaryTM M, C + 6, (decidesInTime_unaryTM hM).mono fun n => ?_⟩
  have := u2bTime_le n
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- **No unary decider in time `O(n log n)` implies the kit's Problem 3.** -/
theorem problem3_of_uO (h : UO) : Problem3 := problem3_of_bO (bO_of_uO h)

/-! ### The statements in other forms -/

/-- The converter's time in the form `a · n · (log₂ n + 1) + b`, with the leading constant `2` of the finding:
`u2bTime n ≤ 2 n (log₂ n + 1) + 8 n + 2`. -/
theorem u2bTime_le_log2 (n : Nat) : u2bTime n ≤ 2 * n * (Nat.log2 n + 1) + 8 * n + 2 := by
  rw [u2bTime_eq]
  by_cases hn : n = 0
  · subst hn
    simp [numDigits]
  · have hl : numDigits n = n.log2 + 1 := by simp [numDigits, hn]
    rw [hl]
    have hsq : ∀ m : Nat, (m + 2) * (m + 3) ≤ 6 * 2 ^ m := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
        rw [Nat.pow_succ]
        simp only [Nat.add_mul, Nat.mul_add] at ih ⊢
        omega
    have h2 : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn
    have h3 := hsq n.log2
    generalize n.log2 = L at h2 h3
    have e1 : 2 * n + (L + 1) + 2 = 2 * n + (L + 3) := by omega
    have e2 : (L + 1 + 1) * (2 * n) = 2 * n * (L + 1) + 2 * n := by rw [Nat.mul_comm, Nat.mul_succ]
    have e3 : (L + 1 + 1) * (L + 3) = (L + 2) * (L + 3) := rfl
    rw [e1, Nat.mul_add, e2, e3]
    omega

/-- The bound in the form `a · n · (log₂ n + 1) + b`: `u2bTime n ≤ 10 n (log₂ n + 1) + 2`. -/
theorem u2bTime_le_nlog (n : Nat) : u2bTime n ≤ 10 * n * (Nat.log2 n + 1) + 2 := by
  have h1 := u2bTime_le_log2 n
  have h2 : n ≤ n * (Nat.log2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e1 : 2 * n * (Nat.log2 n + 1) = 2 * (n * (Nat.log2 n + 1)) := Nat.mul_assoc 2 n _
  have e2 : 10 * n * (Nat.log2 n + 1) = 10 * (n * (Nat.log2 n + 1)) := Nat.mul_assoc 10 n _
  omega

theorem log2_succ_le_numDigits (n : Nat) : Nat.log2 (n + 1) ≤ numDigits n := by
  unfold numDigits
  by_cases hn : n = 0
  · subst hn
    decide
  · simp only [hn, ↓reduceIte]
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : n + 1 < 2 ^ (n.log2 + 1 + 1) := by rw [Nat.pow_succ]; omega
    have := (Nat.log2_lt (show n + 1 ≠ 0 by omega)).2 h2
    omega

/-- `U_O` with the finding's bound `C (n + 1) (ℓ + 1)`, `ℓ` the number of digits of `n`. -/
def UODigits : Prop :=
  ¬ ∃ (M : TM) (C : Nat), M.toUMachine.DecidesInTime Rule30Prize.center fun n => C * (n + 1) * (numDigits n + 1)

/-- The two bounds give the same `U_O`: `log₂ (n + 1) + 1 ≤ ℓ + 1 ≤ 2 (log₂ (n + 1) + 1)`. -/
theorem uO_iff_uODigits : UO ↔ UODigits := by
  constructor
  · rintro h ⟨M, C, hM⟩
    refine h ⟨M, 2 * C, hM.mono fun n => ?_⟩
    have h1 := numDigits_le_log2_succ n
    calc C * (n + 1) * (numDigits n + 1) ≤ C * (n + 1) * (2 * (Nat.log2 (n + 1) + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * C * (n + 1) * (Nat.log2 (n + 1) + 1) := by
        rw [Nat.mul_left_comm, Nat.mul_assoc 2 C, Nat.mul_assoc 2 (C * (n + 1))]
  · rintro h ⟨M, A, hM⟩
    exact h ⟨M, A, hM.mono fun n => Nat.mul_le_mul_left _ (by have := log2_succ_le_numDigits n; omega)⟩

/-- `U_O` for machines with arbitrary types of states and symbols that inject into `Fin` types: the form of
`OneTapeGap.TM`, whose `Fintype` instances give such injections, in core Lean. -/
def UOInj : Prop :=
  ¬ ∃ (G : UMachine) (q s : Nat) (eQ : G.Q → Fin q) (eΓ : G.Γ → Fin s) (A : Nat),
    (∀ x y, eQ x = eQ y → x = y) ∧ (∀ x y, eΓ x = eΓ y → x = y) ∧
    G.DecidesInTime Rule30Prize.center fun n => A * (n + 1) * (Nat.log2 (n + 1) + 1)

/-- **`U_O` does not depend on how the finite types are given**: renaming states and symbols to `Fin` types
(`relabel`, with decoders chosen by `Classical.choose`) keeps deciding. -/
theorem uOInj_iff_uO : UOInj ↔ UO := by
  constructor
  · rintro h ⟨M, A, hM⟩
    exact h ⟨M.toUMachine, M.q, M.s, id, id, A, fun _ _ e => e, fun _ _ e => e, hM⟩
  · rintro h ⟨G, q, s, eQ, eΓ, A, hQ, hΓ, hG⟩
    have : ∀ y : Fin q, Decidable (∃ x, eQ x = y) := fun _ => Classical.propDecidable _
    have : ∀ y : Fin s, Decidable (∃ x, eΓ x = y) := fun _ => Classical.propDecidable _
    let dQ : Fin q → G.Q := fun y => if hy : ∃ x, eQ x = y then Classical.choose hy else G.start
    let dΓ : Fin s → G.Γ := fun y => if hy : ∃ x, eΓ x = y then Classical.choose hy else G.blank
    have hdQ : ∀ x, dQ (eQ x) = x := fun x => by
      have hy : ∃ x', eQ x' = eQ x := ⟨x, rfl⟩
      simp only [dQ, dite_eq_left hy]
      exact hQ _ _ (Classical.choose_spec hy)
    have hdΓ : ∀ x, dΓ (eΓ x) = x := fun x => by
      have hy : ∃ x', eΓ x' = eΓ x := ⟨x, rfl⟩
      simp only [dΓ, dite_eq_left hy]
      exact hΓ _ _ (Classical.choose_spec hy)
    exact h ⟨relabel G q s eQ dQ eΓ dΓ, A, decidesInTime_relabel hdQ hdΓ hG⟩


/-! ### From binary to unary input: the converter `b2u` and the composite `B_U`

The converse direction of the sandwich (item 2 (b) of the finding): a machine of the kit that rewrites the binary digits
of `n` into `1ⁿ` and then runs a unary machine `U`. The digits of `n` form a counter of `ℓ` digits on the cells
`r, …, r + ℓ - 1`, with ones on the cells `0, …, r - 1`. Round `r` (counter `v = n - r ≥ 1`) subtracts one from the
counter (`dec`, over the `tz v` trailing zeros and the lowest one), walks back to the cell before the counter (`lsb`),
writes a one in place of the counter's lowest digit (`pick`), carries the counter one cell right (`shift`), and walks
back to the last one (`ret`): `2 tz v + 2 ℓ + 3` steps (`b2u_round`). When the counter is zero, `dec` runs off its end,
`erase` wipes it and `home` walks back over the ones: `n + 2 ℓ + 2` steps (`b2u_final`). Then the machine runs `U` on
`1ⁿ`, reading a one as `U`'s input symbol and the kit's blank as `U`'s blank, and halts with `U`'s answer one step after
`U` enters a halting state (`computes_binaryOfUnary`).
-/

/-- The number of trailing zeros of `v`: the position of its lowest set bit (`0` for `v = 0`). -/
def tz (v : Nat) : Nat :=
  if h : v = 0 then 0 else if v % 2 = 1 then 0 else tz (v / 2) + 1
termination_by v
decreasing_by omega

/-- Bit `tz v` of a positive `v` is set, and the bits below it are clear. -/
theorem tz_spec (v : Nat) (hv : v ≠ 0) :
    v.testBit (tz v) = true ∧ ∀ i, i < tz v → v.testBit i = false := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [tz, dite_eq_right hv]
    by_cases hodd : v % 2 = 1
    · rw [ite_eq_left hodd]
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      rw [Nat.testBit_zero]
      exact decide_eq_true hodd
    · rw [ite_eq_right hodd]
      obtain ⟨h1, h2⟩ := ih (v / 2) (by omega) (by omega)
      refine ⟨?_, fun i hi => ?_⟩
      · rw [Nat.testBit_add_one]
        exact h1
      · cases i with
        | zero =>
          rw [Nat.testBit_zero]
          exact decide_eq_false hodd
        | succ i =>
          rw [Nat.testBit_add_one]
          exact h2 i (by omega)

theorem tz_lt {v ℓ : Nat} (hv : v ≠ 0) (hvl : v < 2 ^ ℓ) : tz v < ℓ := by
  have h1 := Nat.ge_two_pow_of_testBit (tz_spec v hv).1
  refine Nat.lt_of_not_le fun hle => ?_
  have h2 : 2 ^ ℓ ≤ 2 ^ tz v := Nat.pow_le_pow_right (by omega) hle
  omega

/-- The bits of `m - 1`, for `m` with lowest set bit `j` (as in `QuadraticTime`). -/
theorem testBit_pred {m j : Nat} (hj : m.testBit j = true) (hlow : ∀ i, i < j → m.testBit i = false) (i : Nat) :
    (m - 1).testBit i = if i < j then true else if i = j then false else m.testBit i := by
  induction j generalizing m i with
  | zero =>
    have hodd : m % 2 = 1 := by
      rw [Nat.testBit_zero] at hj
      exact of_decide_eq_true hj
    cases i with
    | zero =>
      have h0 : (m - 1) % 2 = 0 := by omega
      simp [Nat.testBit_zero, h0]
    | succ i =>
      have hdiv : (m - 1) / 2 = m / 2 := by omega
      simp only [Nat.testBit_add_one, hdiv]
      simp
  | succ j ih =>
    have heven : m % 2 = 0 := by
      have h0 := hlow 0 (by omega)
      rw [Nat.testBit_zero] at h0
      have := of_decide_eq_false h0
      omega
    have hm2 : 2 ≤ m := by
      have hne : m ≠ 0 := by
        intro h
        rw [h, Nat.zero_testBit] at hj
        exact Bool.false_ne_true hj
      omega
    have hj' : (m / 2).testBit j = true := by
      rw [← Nat.testBit_add_one]
      exact hj
    have hlow' : ∀ i, i < j → (m / 2).testBit i = false := by
      intro i hi
      rw [← Nat.testBit_add_one]
      exact hlow (i + 1) (by omega)
    have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
    cases i with
    | zero =>
      have h0 : (m - 1) % 2 = 1 := by omega
      simp [Nat.testBit_zero, h0]
    | succ i =>
      rw [Nat.testBit_add_one, hdiv, ih hj' hlow' i, Nat.testBit_add_one]
      simp

/-- The states of `binaryOfUnary U`: the converter's, then those of `U`. -/
inductive BState (q : Nat) where
  /-- Subtract one from the counter, walking right over its trailing zeros. -/
  | dec
  /-- Walk left to the cell before the counter. -/
  | lsb
  /-- Write a one in place of the counter's lowest digit, and carry that digit. -/
  | pick
  /-- Carry the digit `d` one cell right. -/
  | shift (d : Bool)
  /-- Walk left to the last one. -/
  | ret
  /-- The counter has run out: wipe it, walking left. -/
  | erase
  /-- Walk left over the ones. -/
  | home
  /-- A state of `U`. -/
  | tm (p : Fin q)

/-- The symbols of `binaryOfUnary U`: the kit's blank and digits, a one of the unary input, and the symbols of `U`. -/
inductive BSym (s : Nat) where
  | blank
  | d0
  | d1
  | one
  | tm (a : Fin s)

/-- The digit symbol of a bit. -/
def bdigit {s : Nat} (b : Bool) : BSym s := if b then .d1 else .d0

/-- What `U` reads on a cell: its own symbols, its input symbol on a one, its blank elsewhere. -/
def BSym.toU (U : TM) : BSym U.s → Fin U.s
  | .tm a => a
  | .one => U.one
  | _ => U.blank

/-- The table of `binaryOfUnary U`: `.inl b` halts with the answer `b`. -/
def btrans (U : TM) : BState U.q → BSym U.s → Bool ⊕ (BState U.q × BSym U.s × Move)
  | .dec, .d0 => .inr (.dec, .d1, .right)
  | .dec, .d1 => .inr (.lsb, .d0, .left)
  | .dec, .blank => .inr (.erase, .blank, .left)
  | .lsb, .d0 => .inr (.lsb, .d0, .left)
  | .lsb, .d1 => .inr (.lsb, .d1, .left)
  | .lsb, .one => .inr (.pick, .one, .right)
  | .lsb, .blank => .inr (.pick, .blank, .right)
  | .pick, .d0 => .inr (.shift false, .one, .right)
  | .pick, .d1 => .inr (.shift true, .one, .right)
  | .shift d, .d0 => .inr (.shift false, bdigit d, .right)
  | .shift d, .d1 => .inr (.shift true, bdigit d, .right)
  | .shift d, .blank => .inr (.ret, bdigit d, .left)
  | .ret, .d0 => .inr (.ret, .d0, .left)
  | .ret, .d1 => .inr (.ret, .d1, .left)
  | .ret, .one => .inr (.dec, .one, .right)
  | .erase, .d0 => .inr (.erase, .blank, .left)
  | .erase, .d1 => .inr (.erase, .blank, .left)
  | .erase, .one => .inr (.home, .one, .left)
  | .erase, .blank => .inr (.tm U.start, .blank, .right)
  | .home, .one => .inr (.home, .one, .left)
  | .home, .blank => .inr (.tm U.start, .blank, .right)
  | .tm p, x =>
    if U.halt p then .inl (U.accept p) else
      .inr (.tm (U.δ p (BSym.toU U x)).1, .tm (U.δ p (BSym.toU U x)).2.1, (U.δ p (BSym.toU U x)).2.2)
  | _, _ => .inl false

/-- The code of a state: the converter's first, the start state `dec` as `0`, then the states of `U`. -/
def BState.code {q : Nat} : BState q → Fin (q + 7 + 1)
  | .dec => ⟨0, by omega⟩
  | .lsb => ⟨1, by omega⟩
  | .pick => ⟨2, by omega⟩
  | .shift d => ⟨if d then 4 else 3, by split <;> omega⟩
  | .ret => ⟨5, by omega⟩
  | .erase => ⟨6, by omega⟩
  | .home => ⟨7, by omega⟩
  | .tm p => ⟨8 + p.val, by omega⟩

def BState.decode {q : Nat} (x : Fin (q + 7 + 1)) : BState q :=
  if h : x.val < 8 then
    match x.val with
    | 0 => .dec
    | 1 => .lsb
    | 2 => .pick
    | 3 => .shift false
    | 4 => .shift true
    | 5 => .ret
    | 6 => .erase
    | _ => .home
  else .tm ⟨x.val - 8, by omega⟩

theorem BState.decode_code {q : Nat} (x : BState q) : BState.decode x.code = x := by
  cases x with
  | shift d => cases d <;> rfl
  | tm p =>
    unfold BState.decode BState.code
    rw [dite_eq_right (show ¬ 8 + p.val < 8 by omega)]
    congr 1
    exact Fin.ext (by simp)
  | _ => rfl

/-- The code of a symbol: the kit's blank and digits as `0, 1, 2`, then a one, then the symbols of `U`. -/
def BSym.code {s : Nat} : BSym s → Fin (s + 1 + 3)
  | .blank => ⟨0, by omega⟩
  | .d0 => ⟨1, by omega⟩
  | .d1 => ⟨2, by omega⟩
  | .one => ⟨3, by omega⟩
  | .tm a => ⟨4 + a.val, by omega⟩

def BSym.decode {s : Nat} (x : Fin (s + 1 + 3)) : BSym s :=
  if h : x.val < 4 then
    match x.val with
    | 0 => .blank
    | 1 => .d0
    | 2 => .d1
    | _ => .one
  else .tm ⟨x.val - 4, by omega⟩

theorem BSym.decode_code {s : Nat} (x : BSym s) : BSym.decode x.code = x := by
  cases x with
  | tm a =>
    unfold BSym.decode BSym.code
    rw [dite_eq_right (show ¬ 4 + a.val < 4 by omega)]
    congr 1
    exact Fin.ext (by simp)
  | _ => rfl

/-- **The composite `B_U`** in the kit's model, for a unary machine `U` with `q` states and `s` symbols: `q + 8` states
and `s + 4` symbols, the table `btrans U` through the codes. -/
abbrev binaryOfUnary (U : TM) : Machine where
  q := U.q + 7
  s := U.s + 1
  δ := fun p a =>
    match btrans U (BState.decode p) (BSym.decode a) with
    | .inl b => .inl b
    | .inr (p', a', d) => .inr (p'.code, a'.code, d)

/-! #### Runs of a machine of the kit from any configuration -/

/-- `k` steps of a machine of the kit from `c`: the answer if it has halted, the configuration otherwise. -/
def kiter {M : Machine} (c : Cfg M) : Nat → Bool ⊕ Cfg M
  | 0 => .inr c
  | k + 1 =>
    match kiter c k with
    | .inl b => .inl b
    | .inr d => d.step

theorem kiter_succ_of_inr {M : Machine} {c d : Cfg M} {k : Nat} (h : kiter c k = .inr d) :
    kiter c (k + 1) = d.step := by
  simp only [kiter, h]

theorem kiter_succ_of_inl {M : Machine} {c : Cfg M} {k : Nat} {b : Bool} (h : kiter c k = .inl b) :
    kiter c (k + 1) = .inl b := by
  simp only [kiter, h]

theorem kiter_add_of_inr {M : Machine} {c d : Cfg M} {k : Nat} (h : kiter c k = .inr d) (j : Nat) :
    kiter c (k + j) = kiter d j := by
  induction j with
  | zero => simpa [kiter] using h
  | succ j ih =>
    have hk : k + (j + 1) = (k + j) + 1 := rfl
    rw [hk]
    simp only [kiter, ih]

theorem kiter_trans {M : Machine} {c d e : Cfg M} {a b : Nat} (h1 : kiter c a = .inr d) (h2 : kiter d b = .inr e) :
    kiter c (a + b) = .inr e := by
  rw [kiter_add_of_inr h1, h2]

/-- The kit's run is `kiter` from the kit's initial configuration. -/
theorem run_eq_kiter (M : Machine) (n t : Nat) : M.run n t = kiter (M.init n) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Machine.run, ih, kiter]
    rcases kiter (M.init n) t with b | c <;> rfl

/-- The configuration of `binaryOfUnary U` in state `st`, head at `h`, with the tape `τ` read through the codes. -/
def bcfg (U : TM) (st : BState U.q) (h : Int) (τ : Int → BSym U.s) : Cfg (binaryOfUnary U) :=
  ⟨st.code, h, fun i => (τ i).code⟩

/-! #### Tapes of the converter -/

/-- Ones on the cells `0, …, r - 1`, the symbols `D 0, …, D (a - 1)` on the cells `r, …, r + a - 1`, and blanks
elsewhere. -/
def segTape {s : Nat} (r a : Nat) (D : Nat → BSym s) (i : Int) : BSym s :=
  if 0 ≤ i ∧ i < r then .one else if (r : Int) ≤ i ∧ i < r + a then D (i - r).toNat else .blank

/-- The digits of `v`, least significant first. -/
def bdigits {s : Nat} (v k : Nat) : BSym s := bdigit (v.testBit k)

/-- `1ⁿ`, the tape that `U` starts on. -/
def onesTape {s : Nat} (n : Nat) : Int → BSym s := segTape n 0 fun _ => .blank

/-- Close the goals left by splitting the case distinctions of tapes. -/
macro "tape_cases" : tactic =>
  `(tactic| ((repeat' split) <;>
    first | rfl | omega | (subst_vars; rfl) | (congr 1; omega) | (congr 2; omega)))

section SegTape

variable {s r a : Nat} {D D' : Nat → BSym s}

theorem segTape_read' {i : Int} {k : Nat} (hk : k < a) (hi : i = (r : Int) + k) : segTape r a D i = D k := by
  subst hi
  unfold segTape
  tape_cases

theorem segTape_one {i : Int} (h0 : 0 ≤ i) (hi : i < r) : segTape r a D i = .one := by
  unfold segTape
  tape_cases

theorem segTape_blank_out {i : Int} (h : i < 0 ∨ (r : Int) + a ≤ i) : segTape r a D i = .blank := by
  unfold segTape
  tape_cases

theorem segTape_congr (hD : ∀ k, k < a → D k = D' k) (i : Int) : segTape r a D i = segTape r a D' i := by
  unfold segTape
  repeat' split
  all_goals first | rfl | omega | exact hD _ (by omega)

/-- Writing `x` on cell `r + k` of the segment. -/
theorem segTape_write {h : Int} {k : Nat} (hk : k < a) (hh : h = (r : Int) + k) (x : BSym s) (i : Int) :
    (if i = h then x else segTape r a D i) = segTape r a (fun k' => if k' = k then x else D k') i := by
  subst hh
  unfold segTape
  dsimp only
  tape_cases

/-- Writing `x` on the cell after the segment. -/
theorem segTape_extend {h : Int} (hh : h = (r : Int) + a) (x : BSym s) (i : Int) :
    (if i = h then x else segTape r a D i) = segTape r (a + 1) (fun k => if k = a then x else D k) i := by
  subst hh
  unfold segTape
  dsimp only
  tape_cases

/-- Writing a one on the first cell of the segment. -/
theorem segTape_pick {h : Int} (hh : h = (r : Int)) (i : Int) :
    (if i = h then BSym.one else segTape r (a + 1) D i) = segTape (r + 1) a (fun k => D (k + 1)) i := by
  subst hh
  unfold segTape
  dsimp only
  tape_cases

/-- Wiping the last cell of the segment. -/
theorem segTape_shrink {h : Int} (hh : h = (r : Int) + a) (i : Int) :
    (if i = h then BSym.blank else segTape r (a + 1) D i) = segTape r a D i := by
  subst hh
  unfold segTape
  tape_cases

end SegTape

section B2U

variable {U : TM}

theorem bcfg_congr {st : BState U.q} {h h' : Int} {τ τ' : Int → BSym U.s} (hh : h = h') (hτ : ∀ i, τ i = τ' i) :
    bcfg U st h τ = bcfg U st h' τ' := by
  rw [hh, funext hτ]

/-- A step that moves: the table says `.inr (st', a', d)` on the scanned symbol. -/
theorem bstep_go {st st' : BState U.q} {a a' : BSym U.s} {d : Move} (htr : btrans U st a = .inr (st', a', d))
    (h : Int) (τ : Int → BSym U.s) (hτ : τ h = a) :
    (bcfg U st h τ).step = .inr (bcfg U st' (d.apply h) fun i => if i = h then a' else τ i) := by
  subst hτ
  simp only [Cfg.step, bcfg, binaryOfUnary, BState.decode_code, BSym.decode_code, htr]
  congr
  funext i
  by_cases hi : i = h <;> simp [hi]

/-- A step that halts: the table says `.inl b` on the scanned symbol. -/
theorem bstep_halt {st : BState U.q} {a : BSym U.s} {b : Bool} (htr : btrans U st a = .inl b) (h : Int)
    (τ : Int → BSym U.s) (hτ : τ h = a) : (bcfg U st h τ).step = .inl b := by
  subst hτ
  simp only [Cfg.step, bcfg, binaryOfUnary, BState.decode_code, BSym.decode_code, htr]

/-- One step, from an explicit configuration to an explicit one. -/
theorem bstep_one {st st' : BState U.q} {a a' : BSym U.s} {d : Move} (htr : btrans U st a = .inr (st', a', d))
    {h h' : Int} (hh : d.apply h = h') {τ τ' : Int → BSym U.s} (hτ : τ h = a)
    (hτ' : ∀ i, (if i = h then a' else τ i) = τ' i) : kiter (bcfg U st h τ) 1 = .inr (bcfg U st' h' τ') := by
  show (bcfg U st h τ).step = _
  rw [bstep_go htr h τ hτ]
  exact congrArg Sum.inr (bcfg_congr hh hτ')

/-- One step that writes back the symbol it reads. -/
theorem bstep_stay {st st' : BState U.q} {a : BSym U.s} {d : Move} (htr : btrans U st a = .inr (st', a, d))
    {h h' : Int} (hh : d.apply h = h') (τ : Int → BSym U.s) (hτ : τ h = a) :
    kiter (bcfg U st h τ) 1 = .inr (bcfg U st' h' τ) :=
  bstep_one htr hh hτ fun i => by
    by_cases hi : i = h
    · rw [ite_eq_left hi, hi, hτ]
    · rw [ite_eq_right hi]

/-- A state that moves left over every symbol with `P`, writing it back, walks `k` cells over such symbols. -/
theorem bwalk_left (st : BState U.q) (P : BSym U.s → Prop) (hP : ∀ a, P a → btrans U st a = .inr (st, a, .left))
    (h : Int) (τ : Int → BSym U.s) (k : Nat) (hpath : ∀ j : Nat, j < k → P (τ (h - j))) :
    kiter (bcfg U st h τ) k = .inr (bcfg U st (h - k) τ) := by
  induction k with
  | zero => exact congrArg Sum.inr (bcfg_congr (by omega) fun _ => rfl)
  | succ k ih =>
    exact kiter_trans (ih fun j hj => hpath j (by omega))
      (bstep_stay (hP _ (hpath k (by omega))) (by simp only [Move.apply]; omega) τ rfl)

theorem btrans_dec_d0 : btrans U .dec .d0 = .inr (.dec, .d1, .right) := rfl
theorem btrans_dec_d1 : btrans U .dec .d1 = .inr (.lsb, .d0, .left) := rfl
theorem btrans_dec_blank : btrans U .dec .blank = .inr (.erase, .blank, .left) := rfl
theorem btrans_lsb_digit (e : Bool) : btrans U .lsb (bdigit e) = .inr (.lsb, bdigit e, .left) := by
  cases e <;> rfl
theorem btrans_lsb_one : btrans U .lsb .one = .inr (.pick, .one, .right) := rfl
theorem btrans_lsb_blank : btrans U .lsb .blank = .inr (.pick, .blank, .right) := rfl
theorem btrans_pick_digit (e : Bool) : btrans U .pick (bdigit e) = .inr (.shift e, .one, .right) := by
  cases e <;> rfl
theorem btrans_shift_digit (d e : Bool) : btrans U (.shift d) (bdigit e) = .inr (.shift e, bdigit d, .right) := by
  cases e <;> rfl
theorem btrans_shift_blank (d : Bool) : btrans U (.shift d) .blank = .inr (.ret, bdigit d, .left) := rfl
theorem btrans_ret_digit (e : Bool) : btrans U .ret (bdigit e) = .inr (.ret, bdigit e, .left) := by
  cases e <;> rfl
theorem btrans_ret_one : btrans U .ret .one = .inr (.dec, .one, .right) := rfl
theorem btrans_erase_d1 : btrans U .erase .d1 = .inr (.erase, .blank, .left) := rfl
theorem btrans_erase_one : btrans U .erase .one = .inr (.home, .one, .left) := rfl
theorem btrans_erase_blank : btrans U .erase .blank = .inr (.tm U.start, .blank, .right) := rfl
theorem btrans_home_one : btrans U .home .one = .inr (.home, .one, .left) := rfl
theorem btrans_home_blank : btrans U .home .blank = .inr (.tm U.start, .blank, .right) := rfl
theorem btrans_tm (p : Fin U.q) (x : BSym U.s) : btrans U (.tm p) x = if U.halt p then .inl (U.accept p) else
    .inr (.tm (U.δ p (BSym.toU U x)).1, .tm (U.δ p (BSym.toU U x)).2.1, (U.δ p (BSym.toU U x)).2.2) := rfl

/-! #### One round, the last round, and all rounds -/

/-- The counter while `dec` walks over its trailing zeros: the first `j` digits turned into ones. -/
def decD {s : Nat} (v j k : Nat) : BSym s := if k < j then .d1 else bdigit (v.testBit k)

/-- The counter while `shift` carries it: the first `j` digits of `w` already moved one cell right. -/
def shiftD {s : Nat} (w j k : Nat) : BSym s := if k < j then bdigit (w.testBit k) else bdigit (w.testBit (k + 1))

/-- `dec` turns `j` trailing zeros of the counter into ones. -/
theorem dec_walk (ℓ r v j : Nat) (hj : j ≤ ℓ) (hlow : ∀ i, i < j → v.testBit i = false) :
    kiter (bcfg U .dec r (segTape r ℓ (bdigits v))) j =
      .inr (bcfg U .dec ((r : Int) + j) (segTape r ℓ (decD v j))) := by
  induction j with
  | zero =>
    exact congrArg Sum.inr (bcfg_congr (by omega) fun i => segTape_congr (fun k _ => by
      dsimp only [decD, bdigits]
      rw [ite_eq_right (Nat.not_lt_zero k)]) i)
  | succ j ih =>
    have hread : segTape r ℓ (decD v j) ((r : Int) + j) = (BSym.d0 : BSym U.s) := by
      refine (segTape_read' (k := j) (by omega) rfl).trans ?_
      unfold decD
      rw [ite_eq_right (Nat.lt_irrefl j), hlow j (by omega)]
      rfl
    exact kiter_trans (ih (by omega) fun i hi => hlow i (by omega))
      (bstep_one btrans_dec_d0 (by simp only [Move.apply]; omega) hread fun i =>
        (segTape_write (k := j) (by omega) rfl _ i).trans (segTape_congr (fun k _ => by
          dsimp only [decD]
          tape_cases) i))

/-- `shift` carries `j` digits of the counter one cell right. -/
theorem shift_walk (m r w j : Nat) (hj : j ≤ m) :
    kiter (bcfg U (.shift (w.testBit 0)) ((r : Int) + 1) (segTape (r + 1) m (shiftD w 0))) j =
      .inr (bcfg U (.shift (w.testBit j)) ((r : Int) + 1 + j) (segTape (r + 1) m (shiftD w j))) := by
  induction j with
  | zero => exact congrArg Sum.inr (bcfg_congr (by omega) fun _ => rfl)
  | succ j ih =>
    have hread : segTape (r + 1) m (shiftD w j) ((r : Int) + 1 + j) = (bdigit (w.testBit (j + 1)) : BSym U.s) := by
      refine (segTape_read' (k := j) (by omega) (by omega)).trans ?_
      unfold shiftD
      rw [ite_eq_right (Nat.lt_irrefl j)]
    exact kiter_trans (ih (by omega))
      (bstep_one (btrans_shift_digit _ _) (by simp only [Move.apply]; omega) hread fun i =>
        (segTape_write (k := j) (by omega) (by omega) _ i).trans (segTape_congr (fun k _ => by
          dsimp only [shiftD]
          tape_cases) i))

/-- **Round `r`**: from the counter `v ≥ 1` of `m + 1` digits on the cells `r, …` to the counter `v - 1` on the cells
`r + 1, …`, with a one on cell `r`, in `2 tz v + 2 (m + 1) + 3` steps. -/
theorem b2u_round (m r v : Nat) (hv : v ≠ 0) (hvl : v < 2 ^ (m + 1)) :
    kiter (bcfg U .dec r (segTape r (m + 1) (bdigits v))) (2 * tz v + 2 * (m + 1) + 3) =
      .inr (bcfg U .dec ((r + 1 : Nat) : Int) (segTape (r + 1) (m + 1) (bdigits (v - 1)))) := by
  obtain ⟨hz1, hz2⟩ := tz_spec v hv
  have hz : tz v < m + 1 := tz_lt hv hvl
  -- `dec` walks over the trailing zeros, turning them into ones
  have h1 := dec_walk (U := U) (m + 1) r v (tz v) (by omega) hz2
  -- `dec` turns the lowest one into a zero and turns back
  have h2 : kiter (bcfg U .dec ((r : Int) + tz v) (segTape r (m + 1) (decD v (tz v)))) 1 =
      .inr (bcfg U .lsb ((r : Int) + tz v - 1) (segTape r (m + 1) (bdigits (v - 1)))) := by
    have hread : segTape r (m + 1) (decD v (tz v)) ((r : Int) + tz v) = (BSym.d1 : BSym U.s) := by
      refine (segTape_read' (k := tz v) hz rfl).trans ?_
      unfold decD
      rw [ite_eq_right (Nat.lt_irrefl _), hz1]
      rfl
    exact bstep_one btrans_dec_d1 rfl hread fun i =>
      (segTape_write (k := tz v) hz rfl _ i).trans (segTape_congr (fun k _ => by
        dsimp only [decD, bdigits]
        rw [testBit_pred hz1 hz2 k]
        tape_cases) i)
  -- `lsb` walks back to the cell before the counter
  have h3 : kiter (bcfg U .lsb ((r : Int) + tz v - 1) (segTape r (m + 1) (bdigits (v - 1)))) (tz v + 1) =
      .inr (bcfg U .pick r (segTape r (m + 1) (bdigits (v - 1)))) := by
    have hw := bwalk_left (U := U) .lsb (fun a => ∃ e, a = bdigit e)
      (fun a ⟨e, he⟩ => by subst he; exact btrans_lsb_digit e)
      ((r : Int) + tz v - 1) (segTape r (m + 1) (bdigits (v - 1))) (tz v) fun j hj =>
        ⟨(v - 1).testBit (tz v - 1 - j), segTape_read' (k := tz v - 1 - j) (by omega) (by omega)⟩
    refine kiter_trans hw ?_
    rcases Nat.eq_zero_or_pos r with hr | hr
    · exact bstep_stay btrans_lsb_blank (by simp only [Move.apply]; omega) _ (segTape_blank_out (by omega))
    · exact bstep_stay btrans_lsb_one (by simp only [Move.apply]; omega) _ (segTape_one (by omega) (by omega))
  -- `pick` writes a one in place of the lowest digit and carries the digit
  have h4 : kiter (bcfg U .pick r (segTape r (m + 1) (bdigits (v - 1)))) 1 =
      .inr (bcfg U (.shift ((v - 1).testBit 0)) ((r : Int) + 1) (segTape (r + 1) m (shiftD (v - 1) 0))) :=
    bstep_one (btrans_pick_digit _) rfl (segTape_read' (k := 0) (by omega) (by omega)) fun i =>
      (segTape_pick rfl i).trans (segTape_congr (fun k _ => by
        dsimp only [shiftD, bdigits]
        rw [ite_eq_right (Nat.not_lt_zero k)]) i)
  -- `shift` carries the counter one cell right
  have h5 := shift_walk (U := U) m r (v - 1) m (Nat.le_refl m)
  have h6 : kiter (bcfg U (.shift ((v - 1).testBit m)) ((r : Int) + 1 + m) (segTape (r + 1) m (shiftD (v - 1) m))) 1 =
      .inr (bcfg U .ret ((r : Int) + m) (segTape (r + 1) (m + 1) (bdigits (v - 1)))) :=
    bstep_one (btrans_shift_blank _) (by simp only [Move.apply]; omega) (segTape_blank_out (by omega)) fun i =>
      (segTape_extend (by omega) _ i).trans (segTape_congr (fun k _ => by
        dsimp only [shiftD, bdigits]
        tape_cases) i)
  -- `ret` walks back to the last one, and `dec` starts the next round
  have h7 : kiter (bcfg U .ret ((r : Int) + m) (segTape (r + 1) (m + 1) (bdigits (v - 1)))) (m + 1) =
      .inr (bcfg U .dec ((r + 1 : Nat) : Int) (segTape (r + 1) (m + 1) (bdigits (v - 1)))) := by
    have hw := bwalk_left (U := U) .ret (fun a => ∃ e, a = bdigit e)
      (fun a ⟨e, he⟩ => by subst he; exact btrans_ret_digit e)
      ((r : Int) + m) (segTape (r + 1) (m + 1) (bdigits (v - 1))) m fun j hj =>
        ⟨(v - 1).testBit (m - 1 - j), segTape_read' (k := m - 1 - j) (by omega) (by omega)⟩
    exact kiter_trans hw
      (bstep_stay btrans_ret_one (by simp only [Move.apply]; omega) _ (segTape_one (by omega) (by omega)))
  have e : 2 * tz v + 2 * (m + 1) + 3 = tz v + 1 + (tz v + 1) + 1 + (m + 1) + (m + 1) := by omega
  rw [e]
  exact kiter_trans (kiter_trans (kiter_trans (kiter_trans (kiter_trans h1 h2) h3) h4) (kiter_trans h5 h6)) h7

/-- `erase` wipes `a` ones of the used-up counter, walking left. -/
theorem erase_walk (n a : Nat) (E : Nat → BSym U.s) (hE : ∀ k, k < a → E k = .d1) :
    kiter (bcfg U .erase ((n : Int) + a - 1) (segTape n a E)) a =
      .inr (bcfg U .erase ((n : Int) - 1) (segTape n 0 E)) := by
  induction a with
  | zero => exact congrArg Sum.inr (bcfg_congr (by omega) fun _ => rfl)
  | succ a ih =>
    have h1 : kiter (bcfg U .erase ((n : Int) + (a + 1 : Nat) - 1) (segTape n (a + 1) E)) 1 =
        .inr (bcfg U .erase ((n : Int) + a - 1) (segTape n a E)) :=
      bstep_one btrans_erase_d1 (by simp only [Move.apply]; omega)
        ((segTape_read' (k := a) (by omega) (by omega)).trans (hE a (by omega)))
        fun i => segTape_shrink (by omega) i
    have h := kiter_trans h1 (ih fun k hk => hE k (by omega))
    rwa [Nat.add_comm 1 a] at h

/-- **The last round**: the counter is zero; `dec` runs off its end, `erase` wipes it, `home` walks back over the ones,
and `U` starts on `1ⁿ`, in `n + 2 ℓ + 2` steps. -/
theorem b2u_final (n ℓ : Nat) :
    kiter (bcfg U .dec n (segTape n ℓ (bdigits 0))) (n + 2 * ℓ + 2) =
      .inr (bcfg U (.tm U.start) 0 (onesTape n)) := by
  have h1 := dec_walk (U := U) ℓ n 0 ℓ (Nat.le_refl ℓ) fun i _ => Nat.zero_testBit i
  have h2 : kiter (bcfg U .dec ((n : Int) + ℓ) (segTape n ℓ (decD 0 ℓ))) 1 =
      .inr (bcfg U .erase ((n : Int) + ℓ - 1) (segTape n ℓ (decD 0 ℓ))) :=
    bstep_stay btrans_dec_blank rfl _ (segTape_blank_out (by omega))
  have h3 := erase_walk (U := U) n ℓ (decD 0 ℓ) fun k hk => by
    unfold decD
    rw [ite_eq_left hk]
  have hones : ∀ i, segTape n 0 (decD 0 ℓ) i = (onesTape n i : BSym U.s) :=
    fun i => segTape_congr (fun k hk => absurd hk (Nat.not_lt_zero k)) i
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no ones: `erase` meets the blank on cell `-1`
    have h4 := bstep_stay (U := U) btrans_erase_blank (h := (n : Int) - 1) (h' := 0)
      (by simp only [Move.apply]; omega) (segTape n 0 (decD 0 ℓ)) (segTape_blank_out (by omega))
    have h := kiter_trans (kiter_trans (kiter_trans h1 h2) h3) h4
    rw [show n + 2 * ℓ + 2 = ℓ + 1 + ℓ + 1 by omega]
    exact h.trans (congrArg Sum.inr (bcfg_congr rfl hones))
  · -- `erase` meets the last one, and `home` walks over the ones to cell `-1`
    have h4 := bstep_stay (U := U) btrans_erase_one (h := (n : Int) - 1) (h' := (n : Int) - 2)
      (by simp only [Move.apply]; omega) (segTape n 0 (decD 0 ℓ)) (segTape_one (by omega) (by omega))
    have h5 := bwalk_left (U := U) .home (fun a => a = .one) (fun a ha => by subst ha; exact btrans_home_one)
      ((n : Int) - 2) (segTape n 0 (decD 0 ℓ)) (n - 1) fun j hj => segTape_one (by omega) (by omega)
    have h6 := bstep_stay (U := U) btrans_home_blank (h := (n : Int) - 2 - ((n - 1 : Nat) : Int)) (h' := 0)
      (by simp only [Move.apply]; omega) (segTape n 0 (decD 0 ℓ)) (segTape_blank_out (by omega))
    have h := kiter_trans (kiter_trans (kiter_trans (kiter_trans (kiter_trans h1 h2) h3) h4) h5) h6
    rw [show n + 2 * ℓ + 2 = ℓ + 1 + ℓ + 1 + (n - 1) + 1 by omega]
    exact h.trans (congrArg Sum.inr (bcfg_congr rfl hones))

/-- The time of the first `r` rounds on the input `n`. -/
def roundsTime (n : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => roundsTime n r + (2 * tz (n - r) + 2 * numDigits n + 3)

/-- After `r` rounds: ones on the cells `0, …, r - 1` and the counter `n - r` on the cells `r, …`. -/
theorem b2u_rounds (n r : Nat) (hr : r ≤ n) :
    kiter (bcfg U .dec 0 (segTape 0 (numDigits n) (bdigits n))) (roundsTime n r) =
      .inr (bcfg U .dec r (segTape r (numDigits n) (bdigits (n - r)))) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hpos : 0 < numDigits n := (lt_numDigits_iff n 0).2 (by rw [Nat.pow_zero]; omega)
    obtain ⟨m, hm⟩ : ∃ m, numDigits n = m + 1 := ⟨numDigits n - 1, by omega⟩
    have hround := b2u_round (U := U) m r (n - r) (by omega)
      (by rw [← hm]; exact Nat.lt_of_le_of_lt (Nat.sub_le n r) (lt_two_pow_numDigits n))
    rw [← hm, show n - r - 1 = n - (r + 1) by omega] at hround
    exact kiter_trans (ih (by omega)) hround

/-- The converter's time on the input `n`: the rounds, then the last round. -/
def b2uTime (n : Nat) : Nat := roundsTime n n + (n + 2 * numDigits n + 2)

/-- The kit's initial configuration for `n` is round `0`. -/
theorem binit_eq (n : Nat) :
    (binaryOfUnary U).init n = bcfg U .dec 0 (segTape 0 (numDigits n) (bdigits n)) := by
  unfold Machine.init bcfg
  have htape : ∀ i : Int, (if 0 ≤ i ∧ 2 ^ i.toNat ≤ n then
      (if n.testBit i.toNat then (⟨2, by omega⟩ : Fin ((binaryOfUnary U).s + 3)) else ⟨1, by omega⟩)
      else ⟨0, by omega⟩) = (segTape 0 (numDigits n) (bdigits n) i : BSym U.s).code := by
    intro i
    by_cases h0 : 0 ≤ i
    · have hlen : i < (numDigits n : Int) ↔ 2 ^ i.toNat ≤ n := by
        rw [← lt_numDigits_iff n i.toNat]
        omega
      by_cases h2 : 2 ^ i.toNat ≤ n
      · have hd : (segTape 0 (numDigits n) (bdigits n) i : BSym U.s) = bdigits n i.toNat :=
          segTape_read' (by have := hlen.2 h2; omega) (by omega)
        rw [ite_eq_left (And.intro h0 h2), hd]
        unfold bdigits bdigit
        cases n.testBit i.toNat <;> rfl
      · have hd : (segTape 0 (numDigits n) (bdigits n) i : BSym U.s) = .blank :=
          segTape_blank_out (by have := hlen; omega)
        rw [ite_eq_right (fun h => h2 h.2), hd]
        rfl
    · have hd : (segTape 0 (numDigits n) (bdigits n) i : BSym U.s) = .blank := segTape_blank_out (by omega)
      rw [ite_eq_right (fun h => h0 h.1), hd]
      rfl
  exact congrArg (Cfg.mk _ 0) (funext htape)

/-- **The converter `b2u`**: from the kit's input `n`, after exactly `b2uTime n` steps the composite is in `U`'s start
state on cell `0` with `1ⁿ` on the tape. -/
theorem b2u_kiter (n : Nat) :
    kiter ((binaryOfUnary U).init n) (b2uTime n) = .inr (bcfg U (.tm U.start) 0 (onesTape n)) := by
  rw [binit_eq]
  have hr := b2u_rounds (U := U) n n (Nat.le_refl n)
  rw [Nat.sub_self] at hr
  exact kiter_trans hr (b2u_final n (numDigits n))

theorem b2u_phase (n : Nat) :
    (binaryOfUnary U).run n (b2uTime n) = .inr (bcfg U (.tm U.start) 0 (onesTape n)) := by
  rw [run_eq_kiter]
  exact b2u_kiter n

/-! #### The simulation of `U` -/

/-- `d` simulates `c`: `U`'s state and head, and a tape that `U` reads as `c`'s. -/
def BSim (U : TM) (c : UCfg U.toUMachine) (d : Cfg (binaryOfUnary U)) : Prop :=
  ∃ τ : Int → BSym U.s, (∀ i, BSym.toU U (τ i) = c.tape i) ∧ d = bcfg U (.tm c.q) c.h τ

theorem bsim_step {c : UCfg U.toUMachine} {d : Cfg (binaryOfUnary U)} (hs : BSim U c d) :
    (U.halt c.q = true ∧ d.step = .inl (U.accept c.q)) ∨
      (U.halt c.q = false ∧ ∃ d', d.step = .inr d' ∧ BSim U c.step d') := by
  obtain ⟨τ, hτ, rfl⟩ := hs
  cases hh : U.halt c.q with
  | true =>
    refine Or.inl ⟨rfl, bstep_halt ?_ c.h τ rfl⟩
    rw [btrans_tm, hh]
    rfl
  | false =>
    generalize hr : U.δ c.q (c.tape c.h) = r
    rcases r with ⟨p', a', mv⟩
    have hc : c.step = ⟨p', mv.apply c.h, fun i => if i = c.h then a' else c.tape i⟩ :=
      UCfg.step_go (M := U.toUMachine) hh hr c.h c.tape rfl
    refine Or.inr ⟨rfl, _, bstep_go (st' := .tm p') (a' := .tm a') (d := mv) ?_ c.h τ rfl, ?_⟩
    · rw [btrans_tm, hh, hτ c.h, hr]
      rfl
    · rw [hc]
      refine ⟨_, fun i => ?_, rfl⟩
      show BSym.toU U (if i = c.h then BSym.tm a' else τ i) = if i = c.h then a' else c.tape i
      by_cases hi : i = c.h
      · rw [ite_eq_left hi, ite_eq_left hi]
        rfl
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact hτ i

theorem bsim_run {c : UCfg U.toUMachine} {d : Cfg (binaryOfUnary U)} (hs : BSim U c d) (t : Nat) :
    (∃ d', kiter d t = .inr d' ∧ BSim U (c.iter t) d') ∨
      (U.halt (c.iter t).q = true ∧ kiter d t = .inl (U.accept (c.iter t).q)) := by
  induction t with
  | zero => exact Or.inl ⟨d, rfl, hs⟩
  | succ t ih =>
    rcases ih with ⟨d', hk, hs'⟩ | ⟨hh, hk⟩
    · rcases bsim_step hs' with ⟨hh, hstep⟩ | ⟨_, d'', hstep, hs''⟩
      · have hfix : (c.iter t).step = c.iter t := UCfg.step_of_halt hh
        right
        rw [UCfg.iter_succ, hfix, kiter_succ_of_inr hk, hstep]
        exact ⟨hh, rfl⟩
      · left
        refine ⟨d'', ?_, ?_⟩
        · rw [kiter_succ_of_inr hk, hstep]
        · rw [UCfg.iter_succ]
          exact hs''
    · have hfix : (c.iter t).step = c.iter t := UCfg.step_of_halt hh
      right
      rw [UCfg.iter_succ, hfix, kiter_succ_of_inl hk]
      exact ⟨hh, rfl⟩

/-- **Item 2 (b) of the unary sandwich**: `DecidesInTime U f T` gives
`Computes (binaryOfUnary U) f (b2uTime + T + 1)`. -/
theorem computes_binaryOfUnary {f : Nat → Bool} {T : Nat → Nat} (h : U.toUMachine.DecidesInTime f T) :
    Computes (binaryOfUnary U) f fun n => b2uTime n + (T n + 1) := by
  intro n
  obtain ⟨hh, ha⟩ := h n
  have hs : BSim U (U.toUMachine.init n) (bcfg U (.tm U.start) 0 (onesTape n)) := by
    refine ⟨onesTape n, fun i => ?_, rfl⟩
    show BSym.toU U (onesTape n i) = (if 0 ≤ i ∧ i < n then U.one else U.blank)
    unfold onesTape segTape
    tape_cases
  show (binaryOfUnary U).run n (b2uTime n + (T n + 1)) = .inl (f n)
  rw [run_eq_kiter, kiter_add_of_inr (b2u_kiter n)]
  rcases bsim_run hs (T n) with ⟨d', hk, hs'⟩ | ⟨_, hk⟩
  · rw [kiter_succ_of_inr hk]
    rcases bsim_step hs' with ⟨_, hstep⟩ | ⟨hh', _⟩
    · rw [hstep]
      exact congrArg Sum.inl ha
    · exact absurd (hh.symm.trans hh') (by decide)
  · rw [kiter_succ_of_inl hk]
    exact congrArg Sum.inl ha

end B2U

/-! #### The bound, and `U_O ↔ B_O` -/

theorem roundsTime_le (n r : Nat) (hr : r ≤ n) : roundsTime n r ≤ r * (4 * numDigits n + 1) := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hz : tz (n - r) < numDigits n :=
      tz_lt (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le n r) (lt_two_pow_numDigits n))
    have e : (r + 1) * (4 * numDigits n + 1) = r * (4 * numDigits n + 1) + (4 * numDigits n + 1) :=
      Nat.succ_mul r _
    have := ih (by omega)
    show roundsTime n r + (2 * tz (n - r) + 2 * numDigits n + 3) ≤ _
    omega

/-- **The converter's bound**: `b2uTime n + 1 ≤ 7 (n + 1) (log₂ (n + 1) + 1)`. -/
theorem b2uTime_le (n : Nat) : b2uTime n + 1 ≤ 7 * (n + 1) * (Nat.log2 (n + 1) + 1) := by
  have h1 := roundsTime_le n n (Nat.le_refl n)
  have h2 := numDigits_le_log2_succ n
  have e1 : n * (4 * numDigits n + 3) = n * (4 * numDigits n + 1) + 2 * n := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have h3 : (n + 1) * (4 * numDigits n + 3) ≤ (n + 1) * (7 * (Nat.log2 (n + 1) + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : (n + 1) * (4 * numDigits n + 3) = n * (4 * numDigits n + 3) + (4 * numDigits n + 3) :=
    Nat.succ_mul n _
  have e3 : 7 * (n + 1) * (Nat.log2 (n + 1) + 1) = (n + 1) * (7 * (Nat.log2 (n + 1) + 1)) := by
    rw [Nat.mul_comm 7 (n + 1), Nat.mul_assoc]
  unfold b2uTime
  omega

/-- **`B_O → U_O`**: a unary decider within `A (n + 1) (log₂ (n + 1) + 1)` steps gives a machine of the kit within
`(A + 7) (n + 1) (log₂ (n + 1) + 1)` steps. -/
theorem uO_of_bO (h : BO) : UO := by
  rintro ⟨U, A, hU⟩
  refine h ⟨binaryOfUnary U, A + 7, (computes_binaryOfUnary hU).mono fun n => ?_⟩
  have := b2uTime_le n
  show b2uTime n + (A * (n + 1) * (Nat.log2 (n + 1) + 1) + 1) ≤ (A + 7) * (n + 1) * (Nat.log2 (n + 1) + 1)
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- **The unary sandwich**: `U_O ↔ B_O`. -/
theorem uO_iff_bO : UO ↔ BO := ⟨bO_of_uO, uO_of_bO⟩


/-! #### The exact time of `b2u`: Legendre's formula -/

/-- The number of ones among the binary digits of `n`. -/
def popcount (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n
decreasing_by omega

theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount, dite_eq_left rfl]

theorem popcount_odd (m : Nat) : popcount (2 * m + 1) = popcount m + 1 := by
  have h : popcount (2 * m + 1) =
      if h : 2 * m + 1 = 0 then 0 else (2 * m + 1) % 2 + popcount ((2 * m + 1) / 2) := by rw [popcount]
  rw [h, dite_eq_right (by omega), show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
  omega

theorem popcount_even (m : Nat) : popcount (2 * m) = popcount m := by
  by_cases hm : m = 0
  · subst hm
    rw [Nat.mul_zero]
  · have h : popcount (2 * m) = if h : 2 * m = 0 then 0 else 2 * m % 2 + popcount (2 * m / 2) := by rw [popcount]
    rw [h, dite_eq_right (by omega), show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]
    omega

theorem tz_odd (m : Nat) : tz (2 * m + 1) = 0 := by
  have h : tz (2 * m + 1) =
      if h : 2 * m + 1 = 0 then 0 else if (2 * m + 1) % 2 = 1 then 0 else tz ((2 * m + 1) / 2) + 1 := by rw [tz]
  rw [h, dite_eq_right (by omega), ite_eq_left (by omega)]

theorem tz_even (m : Nat) (hm : m ≠ 0) : tz (2 * m) = tz m + 1 := by
  have h : tz (2 * m) = if h : 2 * m = 0 then 0 else if 2 * m % 2 = 1 then 0 else tz (2 * m / 2) + 1 := by rw [tz]
  rw [h, dite_eq_right (by omega), ite_eq_right (by omega), show 2 * m / 2 = m by omega]

/-- Adding one clears the trailing ones: `tz (n + 1) + s (n + 1) = s n + 1`. -/
theorem tz_add_popcount (n : Nat) : tz (n + 1) + popcount (n + 1) = popcount n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rcases hm with rfl | rfl
    · rw [tz_odd, popcount_odd, popcount_even]
      omega
    · have e : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [e, tz_even (m + 1) (by omega), popcount_even, popcount_odd]
      have := ih m (by omega)
      omega

/-- `tz 1 + ⋯ + tz n`. -/
def sumTz : Nat → Nat
  | 0 => 0
  | n + 1 => sumTz n + tz (n + 1)

/-- **Legendre's formula** for `2`: `tz 1 + ⋯ + tz n = n - s(n)`. -/
theorem sumTz_add_popcount (n : Nat) : sumTz n + popcount n = n := by
  induction n with
  | zero =>
    rw [popcount_zero]
    rfl
  | succ n ih =>
    show sumTz n + tz (n + 1) + popcount (n + 1) = n + 1
    have := tz_add_popcount n
    omega

theorem roundsTime_add (n r : Nat) (hr : r ≤ n) :
    roundsTime n r + 2 * sumTz (n - r) = 2 * sumTz n + r * (2 * numDigits n + 3) := by
  induction r with
  | zero => simp [roundsTime]
  | succ r ih =>
    have hs : sumTz (n - r) = sumTz (n - (r + 1)) + tz (n - r) := by
      have e : n - r = n - (r + 1) + 1 := by omega
      rw [e]
      rfl
    have e : (r + 1) * (2 * numDigits n + 3) = r * (2 * numDigits n + 3) + (2 * numDigits n + 3) :=
      Nat.succ_mul r _
    have := ih (by omega)
    show roundsTime n r + (2 * tz (n - r) + 2 * numDigits n + 3) + 2 * sumTz (n - (r + 1)) = _
    omega

/-- **The exact time of `b2u`**, the finding's `b(n) = 2 (n + 1) (ℓ + 3) - 2 s(n) - 4` with `s(n)` the number of
ones among the digits of `n`. -/
theorem b2uTime_eq (n : Nat) : b2uTime n + 2 * popcount n + 4 = 2 * (n + 1) * (numDigits n + 3) := by
  have h1 := roundsTime_add n n (Nat.le_refl n)
  have h2 := sumTz_add_popcount n
  rw [Nat.sub_self] at h1
  have h0 : sumTz 0 = 0 := rfl
  have e1 : n * (2 * numDigits n + 3) = 2 * (n * numDigits n) + 3 * n := by
    rw [Nat.mul_add, Nat.mul_left_comm]
    omega
  have e3 : n * (numDigits n + 3) = n * numDigits n + 3 * n := by
    rw [Nat.mul_add]
    omega
  have e2 : 2 * (n + 1) * (numDigits n + 3) = 2 * (n * numDigits n) + 6 * n + 2 * numDigits n + 6 := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    omega
  unfold b2uTime
  omega
end Rule30Open.UnaryConverter
