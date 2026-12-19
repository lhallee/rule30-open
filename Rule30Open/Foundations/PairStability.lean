module

public import Rule30Open.Foundations.PairWhiteDensity

/-!
# Two adjacent columns near the white density 5/18 follow one periodic pair

`PairWhiteDensity.pair_white` gives `10 n ≤ 18 W + 18` for the white cells `W` of two adjacent
columns `a, a + 1` at the times `0 .. n - 1`. Here every step at which the state of the cells
`a .. a + 5` does not move along one of 15 core edges costs extra, and along core edges the pair
is the pair of period 9

  `x = 011111111`, `y = 110101010`  (`1` black, time `0` first; column `a` reads `x`, column `a + 1` reads `y`).

* `pair_stability`: `20 n + B ≤ 36 W + 43`, where `B` counts the steps `t < n` that do not move along a
  core edge (`badCount`).
* `core_run`: along `m ≥ 1` consecutive steps on core edges from the time `t`, the columns `a, a + 1`
  at the times `t .. t + m` read `x, y` from one phase on.

The core edges are the edges of the strip graph of the cells `a .. a + 5` (`PairWhiteDensity.md`) on
its cycles of mean exactly `5/18` per cell, layered modulo 9 (`core_edge_layer`, `core_state_pair`).
The tables are printed with this module by `python -m computations.pair_density --lean PairStability`.
So if `W ≤ 5 n / 9 + ε n`, all but at most `36 ε n + 43` of the steps are on core edges, and
along each run of steps on core edges the pair reads `(x, y)`.

The natural-language argument is `PairStability.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace PairStability

open Ruliology.CellularAutomata.Rule30Jen
open PairWhiteDensity (wh bit IsOrbit nxt pairW)

/-- The index of six cells, the first the most significant bit. -/
def idx6 (c0 c1 c2 c3 c4 c5 : Bool) : Nat :=
  32 * bit c0 + 16 * bit c1 + 8 * bit c2 + 4 * bit c3 + 2 * bit c4 + bit c5

/-- The core edges, as pairs (index of the state now, index of the state next) of states of the cells
`a .. a + 5`. -/
def coreEdges : List (Nat × Nat) :=
  [(16, 57), (32, 16), (34, 54), (34, 55), (35, 54), (36, 62), (36, 63), (39, 60), (54, 36), (55, 36), (57, 39),
   (60, 34), (60, 35), (62, 32), (63, 32)]

/-- `1` for a step that is not a core edge. -/
def bad (i j : Nat) : Nat := if (i, j) ∈ coreEdges then 0 else 1

/-- The potential of the state of the cells `a .. a + 5`, shortest paths for the weights
`K (18 (white cells of a, a + 1) - 10) - bad` with `K = 2`. -/
def tabS : List Nat := [8, 6, 16, 16, 12, 12, 22, 20, 3, 3, 18, 3, 18, 18, 0, 18, 25, 24, 43, 21, 43, 43, 32, 32, 40,
  40, 43, 39, 36, 27, 28, 28, 9, 6, 17, 17, 13, 12, 22, 21, 3, 3, 18, 3, 18, 18, 0, 18, 24, 24, 43, 21, 43, 43, 33,
  33, 40, 41, 43, 39, 37, 27, 29, 29]

/-- The potential of six cells. -/
def phi6 (c0 c1 c2 c3 c4 c5 : Bool) : Nat := tabS.getD (idx6 c0 c1 c2 c3 c4 c5) 0

theorem phi6_le (c0 c1 c2 c3 c4 c5 : Bool) : phi6 c0 c1 c2 c3 c4 c5 ≤ 43 := by
  revert c0 c1 c2 c3 c4 c5
  decide

/-- **One step**: `phi(next) + 20 + bad ≤ phi(now) + 36 (white cells of a, a + 1)` for all values of
the cells `a - 1 .. a + 6` (256 cases). -/
theorem stab_step (l p0 p1 p2 p3 p4 p5 r : Bool) :
    phi6 (rule l p0 p1) (rule p0 p1 p2) (rule p1 p2 p3) (rule p2 p3 p4) (rule p3 p4 p5) (rule p4 p5 r) + 20 +
        bad (idx6 p0 p1 p2 p3 p4 p5)
          (idx6 (rule l p0 p1) (rule p0 p1 p2) (rule p1 p2 p3) (rule p2 p3 p4) (rule p3 p4 p5) (rule p4 p5 r)) ≤
      phi6 p0 p1 p2 p3 p4 p5 + 36 * (wh p0 + wh p1) := by
  revert l p0 p1 p2 p3 p4 p5 r
  decide

/-- The index of the state of the cells `a .. a + 5` at the time `t`. -/
def stateAt (f : Nat → Int → Bool) (a : Int) (t : Nat) : Nat :=
  idx6 (f t a) (f t (a + 1)) (f t (a + 2)) (f t (a + 3)) (f t (a + 4)) (f t (a + 5))

/-- The number of steps `t < n` that do not move along a core edge. -/
def badCount (f : Nat → Int → Bool) (a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => badCount f a n + bad (stateAt f a n) (stateAt f a (n + 1))

/-- The potential of the state at the time `n`. -/
def phiW (f : Nat → Int → Bool) (a : Int) (n : Nat) : Nat :=
  phi6 (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4)) (f n (a + 5))

theorem stab_aux (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) :
    ∀ n, 20 * n + badCount f a n + phiW f a n ≤ phiW f a 0 + 36 * pairW f a n
  | 0 => by simp [badCount, pairW]
  | n + 1 => by
    have ih := stab_aux f hf a n
    have h := stab_step (f n (a - 1)) (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4))
      (f n (a + 5)) (f n (a + 6))
    have e0 := nxt f hf n (a - 1) a (a + 1) a (by omega) (by omega) (by omega)
    have e1 := nxt f hf n a (a + 1) (a + 2) (a + 1) (by omega) (by omega) (by omega)
    have e2 := nxt f hf n (a + 1) (a + 2) (a + 3) (a + 2) (by omega) (by omega) (by omega)
    have e3 := nxt f hf n (a + 2) (a + 3) (a + 4) (a + 3) (by omega) (by omega) (by omega)
    have e4 := nxt f hf n (a + 3) (a + 4) (a + 5) (a + 4) (by omega) (by omega) (by omega)
    have e5 := nxt f hf n (a + 4) (a + 5) (a + 6) (a + 5) (by omega) (by omega) (by omega)
    have hp : phiW f a (n + 1) = phi6 (rule (f n (a - 1)) (f n a) (f n (a + 1)))
        (rule (f n a) (f n (a + 1)) (f n (a + 2))) (rule (f n (a + 1)) (f n (a + 2)) (f n (a + 3)))
        (rule (f n (a + 2)) (f n (a + 3)) (f n (a + 4))) (rule (f n (a + 3)) (f n (a + 4)) (f n (a + 5)))
        (rule (f n (a + 4)) (f n (a + 5)) (f n (a + 6))) := by
      unfold phiW; rw [e0, e1, e2, e3, e4, e5]
    have hw : stateAt f a (n + 1) = idx6 (rule (f n (a - 1)) (f n a) (f n (a + 1)))
        (rule (f n a) (f n (a + 1)) (f n (a + 2))) (rule (f n (a + 1)) (f n (a + 2)) (f n (a + 3)))
        (rule (f n (a + 2)) (f n (a + 3)) (f n (a + 4))) (rule (f n (a + 3)) (f n (a + 4)) (f n (a + 5)))
        (rule (f n (a + 4)) (f n (a + 5)) (f n (a + 6))) := by
      unfold stateAt; rw [e0, e1, e2, e3, e4, e5]
    have hq : phiW f a n = phi6 (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4))
        (f n (a + 5)) := rfl
    have hwn : stateAt f a n = idx6 (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4))
        (f n (a + 5)) := rfl
    simp only [badCount, pairW]
    rw [hw, hwn]
    omega

/-- **Stability of 5/18**: for every orbit, every column `a` and every `n`, `20 n + B ≤ 36 W + 43`,
where `W` counts the white cells of the columns `a, a + 1` at the times `0 .. n - 1` and `B` the steps
among them that do not move along a core edge. -/
theorem pair_stability (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) (n : Nat) :
    20 * n + badCount f a n ≤ 36 * pairW f a n + 43 := by
  have h := stab_aux f hf a n
  have : phiW f a 0 ≤ 43 := phi6_le _ _ _ _ _ _
  omega

/-! ### Along core edges the pair is `(x, y)` -/

/-- The pair of period 9: column `a` reads `x = 011111111`, column `a + 1` reads `y = 110101010`
(`true` is black). -/
def xs : List Bool := [false, true, true, true, true, true, true, true, true]
def ys : List Bool := [true, true, false, true, false, true, false, true, false]

/-- The phase of a core state (the other entries are not used). -/
def layerTab : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 8, 0, 4, 4, 6, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 1, 0, 0, 3, 0, 7, 7]

def layerOf (i : Nat) : Nat := layerTab.getD i 0 % 9

/-- The core states. -/
def coreStates : List Nat := [16, 32, 34, 35, 36, 39, 54, 55, 57, 60, 62, 63]

/-- **Core edges go from one phase to the next.** -/
theorem core_edge_layer : ∀ e ∈ coreEdges, layerOf e.2 = (layerOf e.1 + 1) % 9 := by decide

theorem core_edge_states : ∀ e ∈ coreEdges, e.1 ∈ coreStates ∧ e.2 ∈ coreStates := by decide

/-- **A core state of phase `l` has the cells `x(l), y(l)` in the columns `a, a + 1`.** -/
theorem core_state_pair (c0 c1 c2 c3 c4 c5 : Bool) :
    idx6 c0 c1 c2 c3 c4 c5 ∈ coreStates →
      c0 = xs.getD (layerOf (idx6 c0 c1 c2 c3 c4 c5)) false ∧
        c1 = ys.getD (layerOf (idx6 c0 c1 c2 c3 c4 c5)) false := by
  revert c0 c1 c2 c3 c4 c5
  decide

theorem mem_of_bad_zero {i j : Nat} (h : bad i j = 0) : (i, j) ∈ coreEdges := by
  unfold bad at h
  split at h
  · assumption
  · exact absurd h (by decide)

/-- Along `m ≥ 1` consecutive steps on core edges from the time `t` the states stay in the core and their phase
advances by one per step. -/
theorem core_run_layer (f : Nat → Int → Bool) (a : Int) (t m : Nat) (hm : 1 ≤ m)
    (h : ∀ k, k < m → bad (stateAt f a (t + k)) (stateAt f a (t + k + 1)) = 0) :
    ∀ k, k ≤ m → stateAt f a (t + k) ∈ coreStates ∧
      layerOf (stateAt f a (t + k)) = (layerOf (stateAt f a t) + k) % 9
  | 0, _ => by
    refine ⟨?_, ?_⟩
    · have e := mem_of_bad_zero (h 0 (by omega))
      exact (core_edge_states _ e).1
    · have : layerOf (stateAt f a t) < 9 := Nat.mod_lt _ (by decide)
      simp only [Nat.add_zero]
      omega
  | k + 1, hk => by
    have ih := core_run_layer f a t m hm h k (by omega)
    have e := mem_of_bad_zero (h k (by omega))
    have hs := (core_edge_states _ e).2
    have hl := core_edge_layer _ e
    simp only at hs hl
    refine ⟨hs, ?_⟩
    show layerOf (stateAt f a (t + k + 1)) = _
    rw [hl, ih.2]
    omega

/-- **Core runs follow `(x, y)`**: along `m ≥ 1` consecutive steps on core edges from the time `t`, the
columns `a, a + 1` at the times `t .. t + m` are `x, y` read from the phase of the state at the time `t`. -/
theorem core_run (f : Nat → Int → Bool) (a : Int) (t m : Nat) (hm : 1 ≤ m)
    (h : ∀ k, k < m → bad (stateAt f a (t + k)) (stateAt f a (t + k + 1)) = 0) (k : Nat) (hk : k ≤ m) :
    f (t + k) a = xs.getD ((layerOf (stateAt f a t) + k) % 9) false ∧
      f (t + k) (a + 1) = ys.getD ((layerOf (stateAt f a t) + k) % 9) false := by
  have hr := core_run_layer f a t m hm h k hk
  have hp := core_state_pair (f (t + k) a) (f (t + k) (a + 1)) (f (t + k) (a + 2)) (f (t + k) (a + 3))
    (f (t + k) (a + 4)) (f (t + k) (a + 5)) hr.1
  have e : stateAt f a (t + k) = idx6 (f (t + k) a) (f (t + k) (a + 1)) (f (t + k) (a + 2)) (f (t + k) (a + 3))
    (f (t + k) (a + 4)) (f (t + k) (a + 5)) := rfl
  rw [← e, hr.2] at hp
  exact hp

end PairStability
end Rule30Open
