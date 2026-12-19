module

public import Rule30Open.Foundations.PairWhiteDensity

/-!
# Four adjacent columns of every orbit are at least 11/28 white

In every orbit of Rule 30 (any initial row), the columns `a .. a + 3` have `W` white cells at the
times `0 .. n - 1` with `11 n ≤ 7 W + 15` (`quad_white`), so lower white density at least `11/28`.
The proof is the one of `PairWhiteDensity.pair_white` with four columns and four more to their right:
a table `psi7` on the seven cells `a + 1 .. a + 7`, with values in `[0, 15]`, satisfies

  `psi7(next) + 11 ≤ psi7(now) + 7 (white cells of a .. a + 3 now)`

for every value of the nine cells `a .. a + 8` (`quad_step`, 512 cases by `decide`), and the sum over
the times telescopes (`quad_aux`). The table is the shortest-path potential of the strip graph at
the cycle mean `11/7` white cells per step, printed with this module by
`python -m computations.pair_density --lean QuadWhiteDensity`.

The natural-language argument is `QuadWhiteDensity.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace QuadWhiteDensity

open Ruliology.CellularAutomata.Rule30Jen
open PairWhiteDensity (wh bit IsOrbit nxt)

/-- The potential of the cells `a + 1 .. a + 7`, indexed with cell `a + 1` as the most significant bit. -/
def tab4 : List Nat := [0, 0, 0, 4, 0, 0, 1, 0, 2, 2, 8, 2, 8, 8, 3, 3, 8, 8, 8, 8, 9, 9, 11, 9, 11, 11, 15, 11, 11,
  10, 10, 10, 6, 6, 8, 8, 7, 7, 10, 9, 5, 5, 8, 5, 8, 8, 5, 8, 9, 9, 15, 9, 15, 15, 11, 11, 13, 13, 12, 13, 12, 10,
  10, 10, 7, 7, 7, 10, 7, 7, 8, 7, 9, 9, 15, 9, 10, 10, 10, 10, 15, 15, 15, 15, 15, 15, 15, 15, 13, 13, 12, 15, 12,
  12, 15, 12, 13, 13, 15, 15, 14, 14, 15, 15, 12, 12, 15, 12, 15, 15, 12, 15, 13, 13, 14, 14, 12, 12, 12, 12, 11, 11,
  15, 11, 15, 15, 11, 11]

/-- The potential of seven cells. -/
def psi7 (c1 c2 c3 c4 c5 c6 c7 : Bool) : Nat :=
  tab4.getD (64 * bit c1 + 32 * bit c2 + 16 * bit c3 + 8 * bit c4 + 4 * bit c5 + 2 * bit c6 + bit c7) 0

theorem psi7_le (c1 c2 c3 c4 c5 c6 c7 : Bool) : psi7 c1 c2 c3 c4 c5 c6 c7 ≤ 15 := by
  revert c1 c2 c3 c4 c5 c6 c7
  decide

/-- **One step for four columns**: `psi(next) + 11 ≤ psi(now) + 7 (white cells of a .. a + 3)`, whatever
the cells `a` (beyond its white count) and `a + 8` are. -/
theorem quad_step (p0 p1 p2 p3 p4 p5 p6 p7 r : Bool) :
    psi7 (rule p0 p1 p2) (rule p1 p2 p3) (rule p2 p3 p4) (rule p3 p4 p5) (rule p4 p5 p6) (rule p5 p6 p7)
        (rule p6 p7 r) + 11 ≤
      psi7 p1 p2 p3 p4 p5 p6 p7 + 7 * (wh p0 + wh p1 + wh p2 + wh p3) := by
  revert p0 p1 p2 p3 p4 p5 p6 p7 r
  decide

/-- White cells of the columns `a .. a + 3` at the times `0 .. n - 1`. -/
def quadW (f : Nat → Int → Bool) (a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => quadW f a n + wh (f n a) + wh (f n (a + 1)) + wh (f n (a + 2)) + wh (f n (a + 3))

/-- The potential of the row at time `n`. -/
def pot4 (f : Nat → Int → Bool) (a : Int) (n : Nat) : Nat :=
  psi7 (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4)) (f n (a + 5)) (f n (a + 6)) (f n (a + 7))

theorem quad_aux (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) :
    ∀ n, 11 * n + pot4 f a n ≤ pot4 f a 0 + 7 * quadW f a n
  | 0 => by simp [quadW]
  | n + 1 => by
    have ih := quad_aux f hf a n
    have h := quad_step (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4)) (f n (a + 5))
      (f n (a + 6)) (f n (a + 7)) (f n (a + 8))
    have e1 := nxt f hf n a (a + 1) (a + 2) (a + 1) (by omega) (by omega) (by omega)
    have e2 := nxt f hf n (a + 1) (a + 2) (a + 3) (a + 2) (by omega) (by omega) (by omega)
    have e3 := nxt f hf n (a + 2) (a + 3) (a + 4) (a + 3) (by omega) (by omega) (by omega)
    have e4 := nxt f hf n (a + 3) (a + 4) (a + 5) (a + 4) (by omega) (by omega) (by omega)
    have e5 := nxt f hf n (a + 4) (a + 5) (a + 6) (a + 5) (by omega) (by omega) (by omega)
    have e6 := nxt f hf n (a + 5) (a + 6) (a + 7) (a + 6) (by omega) (by omega) (by omega)
    have e7 := nxt f hf n (a + 6) (a + 7) (a + 8) (a + 7) (by omega) (by omega) (by omega)
    have hp : pot4 f a (n + 1) = psi7 (rule (f n a) (f n (a + 1)) (f n (a + 2)))
        (rule (f n (a + 1)) (f n (a + 2)) (f n (a + 3)))
        (rule (f n (a + 2)) (f n (a + 3)) (f n (a + 4)))
        (rule (f n (a + 3)) (f n (a + 4)) (f n (a + 5)))
        (rule (f n (a + 4)) (f n (a + 5)) (f n (a + 6)))
        (rule (f n (a + 5)) (f n (a + 6)) (f n (a + 7)))
        (rule (f n (a + 6)) (f n (a + 7)) (f n (a + 8))) := by
      unfold pot4; rw [e1, e2, e3, e4, e5, e6, e7]
    have hq : pot4 f a n = psi7 (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4))
        (f n (a + 5)) (f n (a + 6)) (f n (a + 7)) := rfl
    simp only [quadW]
    omega

/-- **Every four adjacent columns of every orbit**: `11 n ≤ 7 W + 15`, so the strip has lower white
density at least `11/28`. -/
theorem quad_white (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) (n : Nat) :
    11 * n ≤ 7 * quadW f a n + 15 := by
  have h := quad_aux f hf a n
  have : pot4 f a 0 ≤ 15 := psi7_le _ _ _ _ _ _ _
  omega

end QuadWhiteDensity
end Rule30Open
