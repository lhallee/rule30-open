module

public import Rule30Open.Complexity.BinomialDuality
public import Rule30Open.Foundations.Official
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30FiniteDiagonals
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
# The binomial transform in time turns Rule 30 into Rule 90 plus an OR-convolution

For `f : ℕ → Bool`, `zeta f n` is the XOR of `f t` over the `t` whose binary digits are digits of `n`
(`BinomialDuality.zeta`, an involution). For a row `init`, `gammaCol init i = zeta (fun t => evolve init t i)` is the
transform in time of column `i`; for the single black cell, column `0` gives `BinomialDuality.gamma`
(`gammaCol_single_zero`).

* `zeta_orConv`: the transform turns the OR-convolution `orConv F G n`, the XOR of `F u && G v` over the pairs
  `u ||| v = n`, into the pointwise product; `zeta_mul`: so it turns the pointwise product into the OR-convolution,
  `zeta (f && g) = orConv (zeta f) (zeta g)`; `zeta_xor`: it is linear over GF(2).
* `gamma_domain_step`: for every row, the transformed columns satisfy
  `gammaCol init i (n + 1) = gammaCol init (i - 1) n ⊕ gammaCol init (i + 1) n ⊕
  orConv (gammaCol init i) (gammaCol init (i + 1)) n`: Rule 90 plus an OR-convolution, since Rule 30 is
  `l ⊕ c ⊕ r ⊕ (c && r)` over GF(2) and the transform of the shift in time is the difference
  (`binomial_shift_one`).
  `gamma_domain_left`: the recursion solved for the left neighbor, so the transformed system is left-permutive.
* `gammaCol_eq_false_of_lt`, `gammaCol_left_edge`: the light cone and its black edge survive the transform, on the
  left for every row with a leftmost black cell `lo` (`gammaCol x p n = false` for `p < lo - n`, and
  `gammaCol x (lo - n) n = true`); `gammaCol_eq_false_of_gt`, `gammaCol_right_edge`: on the right for every row with
  a rightmost black cell. `gamma_jen_of_leftmost`: so does Jen's theorem, for every row with a leftmost black cell no
  two different transformed columns are both eventually periodic. For the single black cell: `gammaCol_eq_false`,
  `gammaCol_natAbs` (`gammaCol single i n = false` for `n < |i|`, and `gammaCol single i |i| = true`) and
  `gamma_jen`.
* `gamma_realize`: the kit's realization survives too, every sequence is the transformed column `0` of a row with any
  given right half. `gamma_seed_perturbation`: and so does the kit's seed perturbation, for every `n` some row agrees
  with the single black cell from `-n` on, has transformed column `0` equal to `gamma` up to `n`, and that column has
  the period `2^L` for every `2^L > n`.
* `zeta_run150`, `zeta_run90`: the transform in time of the pattern of the kit's Rule 150 from one black cell is the
  pattern of its Rule 90, and the reverse (`Rule30Realization.run`), so the linear part of the transformed Rule 30 is
  the transform of Rule 150, whose center column is eventually white (`zeta_run150_center`).
* `fixed_transient_iff`, `transient_one_iff`: a family "c has no period `2^a` from `2^m`, for every `a`", with the
  transient `2^m` fixed, says that `gamma` has no eventual period `2^m`; for `m = 0`, that `gamma` is not eventually
  constant.

The natural-language argument is `GammaDomain.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

namespace GammaDomain

open Ruliology.CellularAutomata Rule30Jen BinomialDuality

/-! ### Finite XOR sums -/

theorem xorSum_xor (f g : Nat → Bool) :
    ∀ k, xorSum (fun t => xor (f t) (g t)) k = xor (xorSum f k) (xorSum g k)
  | 0 => rfl
  | k + 1 => by
    show xor (xorSum (fun t => xor (f t) (g t)) k) (xor (f k) (g k)) =
      xor (xor (xorSum f k) (f k)) (xor (xorSum g k) (g k))
    rw [xorSum_xor f g k]
    cases xorSum f k <;> cases xorSum g k <;> cases f k <;> cases g k <;> rfl

theorem xorSum_and_left (a : Bool) (f : Nat → Bool) :
    ∀ k, xorSum (fun t => a && f t) k = (a && xorSum f k)
  | 0 => by cases a <;> rfl
  | k + 1 => by
    show xor (xorSum (fun t => a && f t) k) (a && f k) = (a && xor (xorSum f k) (f k))
    rw [xorSum_and_left a f k]
    cases a <;> cases xorSum f k <;> cases f k <;> rfl

theorem xorSum_and_right (f : Nat → Bool) (b : Bool) :
    ∀ k, xorSum (fun t => f t && b) k = (xorSum f k && b)
  | 0 => by cases b <;> rfl
  | k + 1 => by
    show xor (xorSum (fun t => f t && b) k) (f k && b) = (xor (xorSum f k) (f k) && b)
    rw [xorSum_and_right f b k]
    cases b <;> cases xorSum f k <;> cases f k <;> rfl

/-- Finite XOR sums commute. -/
theorem xorSum_comm (F : Nat → Nat → Bool) :
    ∀ m k, xorSum (fun u => xorSum (fun v => F u v) k) m =
      xorSum (fun v => xorSum (fun u => F u v) m) k
  | 0, k => (xorSum_false k).symm
  | m + 1, k => by
    show xor (xorSum (fun u => xorSum (fun v => F u v) k) m) (xorSum (fun v => F m v) k) =
      xorSum (fun v => xor (xorSum (fun u => F u v) m) (F m v)) k
    rw [xorSum_comm F m k]
    exact (xorSum_xor (fun v => xorSum (fun u => F u v) m) (fun v => F m v) k).symm

theorem xorSum_extend (f : Nat → Bool) (k : Nat) :
    ∀ d, (∀ t, k ≤ t → t < k + d → f t = false) → xorSum f (k + d) = xorSum f k
  | 0, _ => rfl
  | d + 1, h => by
    show xor (xorSum f (k + d)) (f (k + d)) = xorSum f k
    rw [xorSum_extend f k d (fun t h1 h2 => h t h1 (by omega)), h (k + d) (by omega) (by omega)]
    cases xorSum f k <;> rfl

/-- Terms that vanish beyond `k` do not change the sum. -/
theorem xorSum_eq_of_le (f : Nat → Bool) {k N : Nat} (hk : k ≤ N)
    (h : ∀ t, k ≤ t → t < N → f t = false) : xorSum f N = xorSum f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact xorSum_extend f k d h

/-- A sum with one possibly nonzero term. -/
theorem xorSum_single (x : Nat) (a : Bool) :
    ∀ N, xorSum (fun w => decide (w = x) && a) N = (decide (x < N) && a)
  | 0 => by
    show false = (decide (x < 0) && a)
    simp
  | N + 1 => by
    show xor (xorSum (fun w => decide (w = x) && a) N) (decide (N = x) && a) = (decide (x < N + 1) && a)
    rw [xorSum_single x a N]
    by_cases h : N = x
    · subst h
      simp
    · have e : (x < N + 1) ↔ (x < N) := by omega
      simp [h, e]

/-! ### The OR-convolution -/

/-- `orConv F G n`: the XOR of `F u && G v` over the pairs `u ||| v = n`. -/
def orConv (F G : Nat → Bool) (n : Nat) : Bool :=
  xorSum (fun u => xorSum (fun v => decide (u ||| v = n) && (F u && G v)) (n + 1)) (n + 1)

/-- The ranges of the OR-convolution at `w` can be widened to any `N > w`. -/
theorem orConv_wide (F G : Nat → Bool) {w N : Nat} (hw : w < N) :
    orConv F G w = xorSum (fun u => xorSum (fun v => decide (u ||| v = w) && (F u && G v)) N) N := by
  have inner : ∀ u, xorSum (fun v => decide (u ||| v = w) && (F u && G v)) N =
      xorSum (fun v => decide (u ||| v = w) && (F u && G v)) (w + 1) := fun u =>
    xorSum_eq_of_le _ (by omega) fun v h1 _ => by
      have hne : u ||| v ≠ w := fun h => by
        have := @Nat.right_le_or u v
        omega
      rw [decide_eq_false hne, Bool.false_and]
  have outer : xorSum (fun u => xorSum (fun v => decide (u ||| v = w) && (F u && G v)) N) N =
      xorSum (fun u => xorSum (fun v => decide (u ||| v = w) && (F u && G v)) N) (w + 1) :=
    xorSum_eq_of_le _ (by omega) fun u h1 _ => by
      refine (xorSum_congr (g' := fun _ => false) fun v _ => ?_).trans (xorSum_false N)
      have hne : u ||| v ≠ w := fun h => by
        have := @Nat.left_le_or u v
        omega
      rw [decide_eq_false hne, Bool.false_and]
  rw [outer]
  unfold orConv
  exact xorSum_congr fun u _ => (inner u).symm

/-- **The transform diagonalizes the OR-convolution**: `zeta (orConv F G) = zeta F && zeta G`. -/
theorem zeta_orConv (F G : Nat → Bool) (n : Nat) :
    zeta (orConv F G) n = (zeta F n && zeta G n) := by
  have h1 : zeta (orConv F G) n = xorSum (fun w => xorSum (fun u => xorSum (fun v =>
      decide (w &&& n = w) && (decide (u ||| v = w) && (F u && G v))) (n + 1)) (n + 1)) (n + 1) := by
    unfold zeta
    apply xorSum_congr
    intro w hw
    rw [orConv_wide F G hw, ← xorSum_and_left]
    apply xorSum_congr
    intro u _
    rw [← xorSum_and_left]
  have h2 : ∀ u v, xorSum (fun w => decide (w &&& n = w) && (decide (u ||| v = w) && (F u && G v)))
      (n + 1) = ((decide (u &&& n = u) && F u) && (decide (v &&& n = v) && G v)) := by
    intro u v
    have e : (fun w => decide (w &&& n = w) && (decide (u ||| v = w) && (F u && G v))) =
        fun w => decide (w = u ||| v) && (decide ((u ||| v) &&& n = u ||| v) && (F u && G v)) := by
      funext w
      by_cases h : w = u ||| v
      · subst h
        simp
      · rw [decide_eq_false h, decide_eq_false (show ¬(u ||| v = w) from fun h' => h h'.symm)]
        simp
    rw [e, xorSum_single]
    have hsub : (u ||| v) &&& n = u ||| v ↔ (u &&& n = u ∧ v &&& n = v) := by
      simp only [land_eq_self_iff, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · intro h
        exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
      · rintro ⟨hu, hv⟩ i (hi | hi)
        · exact hu i hi
        · exact hv i hi
    by_cases hs : (u ||| v) &&& n = u ||| v
    · have hlt : u ||| v < n + 1 := by
        have := @Nat.and_le_right (u ||| v) n
        omega
      obtain ⟨hu, hv⟩ := hsub.1 hs
      simp [hs, hlt, hu, hv]
    · by_cases hu : u &&& n = u
      · have hv : ¬ v &&& n = v := fun hv => hs (hsub.2 ⟨hu, hv⟩)
        simp [hs, hu, hv]
      · simp [hs, hu]
  have h3 : xorSum (fun w => xorSum (fun u => xorSum (fun v =>
      decide (w &&& n = w) && (decide (u ||| v = w) && (F u && G v))) (n + 1)) (n + 1)) (n + 1) =
      xorSum (fun u => xorSum (fun v => xorSum (fun w =>
      decide (w &&& n = w) && (decide (u ||| v = w) && (F u && G v))) (n + 1)) (n + 1)) (n + 1) := by
    rw [xorSum_comm (fun w u => xorSum (fun v =>
      decide (w &&& n = w) && (decide (u ||| v = w) && (F u && G v))) (n + 1))]
    exact xorSum_congr fun u _ => xorSum_comm (fun w v =>
      decide (w &&& n = w) && (decide (u ||| v = w) && (F u && G v))) (n + 1) (n + 1)
  have h4 : ∀ u, xorSum (fun v => xorSum (fun w =>
      decide (w &&& n = w) && (decide (u ||| v = w) && (F u && G v))) (n + 1)) (n + 1) =
      ((decide (u &&& n = u) && F u) && xorSum (fun v => decide (v &&& n = v) && G v) (n + 1)) := by
    intro u
    rw [← xorSum_and_left]
    exact xorSum_congr fun v _ => h2 u v
  rw [h1, h3, xorSum_congr (k := n + 1) fun u _ => h4 u, xorSum_and_right]
  rfl

/-- **The transform turns products into OR-convolutions**: `zeta (f && g) = orConv (zeta f) (zeta g)`. -/
theorem zeta_mul (f g : Nat → Bool) (n : Nat) :
    zeta (fun t => f t && g t) n = orConv (zeta f) (zeta g) n := by
  have e : zeta (orConv (zeta f) (zeta g)) = fun t => f t && g t := by
    funext t
    rw [zeta_orConv, binomial_involutive_apply, binomial_involutive_apply]
  rw [← e, binomial_involutive]

/-- The transform is linear over GF(2). -/
theorem zeta_xor (f g : Nat → Bool) (n : Nat) :
    zeta (fun t => xor (f t) (g t)) n = xor (zeta f n) (zeta g n) := by
  unfold zeta
  rw [← xorSum_xor]
  exact xorSum_congr fun t _ => Bool.and_xor_distrib_left _ _ _

/-! ### Rule 30 in the transformed domain -/

/-- The binomial transform in time of column `i` of Rule 30 from the row `init`. -/
def gammaCol (init : Int → Bool) (i : Int) : Nat → Bool := zeta (fun t => evolve init t i)

/-- At `n = 0` the transformed column holds the initial cell. -/
theorem gammaCol_zero (init : Int → Bool) (i : Int) : gammaCol init i 0 = init i :=
  zeta_zero (fun t => evolve init t i)

/-- For the single black cell, the transformed column `0` is `gamma`, the transform of the official center column. -/
theorem gammaCol_single_zero : gammaCol single 0 = gamma := by
  unfold gammaCol gamma
  congr 1
  funext t
  exact evolve_single_center t

/-- **Rule 30 in the transformed domain is Rule 90 plus an OR-convolution**, for every row. -/
theorem gamma_domain_step (init : Int → Bool) (i : Int) (n : Nat) :
    gammaCol init i (n + 1) = xor (xor (gammaCol init (i - 1) n) (gammaCol init (i + 1) n))
      (orConv (gammaCol init i) (gammaCol init (i + 1)) n) := by
  have hs : zeta (fun t => evolve init (t + 1) i) n =
      xor (zeta (fun t => evolve init t i) (n + 1)) (zeta (fun t => evolve init t i) n) :=
    binomial_shift_one (fun t => evolve init t i) n
  have hcell : (fun t => evolve init (t + 1) i) = fun t =>
      xor (xor (xor (evolve init t (i - 1)) (evolve init t i)) (evolve init t (i + 1)))
        (evolve init t i && evolve init t (i + 1)) := by
    funext t
    show rule30 (evolve init t (i - 1)) (evolve init t i) (evolve init t (i + 1)) = _
    unfold rule30
    cases evolve init t (i - 1) <;> cases evolve init t i <;> cases evolve init t (i + 1) <;> rfl
  rw [hcell, zeta_xor, zeta_xor, zeta_xor, zeta_mul] at hs
  unfold gammaCol
  revert hs
  generalize orConv (zeta fun t => evolve init t i) (zeta fun t => evolve init t (i + 1)) n = C
  generalize zeta (fun t => evolve init t (i - 1)) n = X
  generalize zeta (fun t => evolve init t (i + 1)) n = Y
  generalize zeta (fun t => evolve init t i) (n + 1) = b
  generalize zeta (fun t => evolve init t i) n = a
  cases X <;> cases Y <;> cases a <;> cases b <;> cases C <;> decide

/-- **Left permutivity survives the transform**: column `i - 1` from columns `i` and `i + 1`. -/
theorem gamma_domain_left (init : Int → Bool) (i : Int) (n : Nat) :
    gammaCol init (i - 1) n = xor (xor (gammaCol init i (n + 1)) (gammaCol init (i + 1) n))
      (orConv (gammaCol init i) (gammaCol init (i + 1)) n) := by
  rw [gamma_domain_step init i n]
  cases gammaCol init (i - 1) n <;> cases gammaCol init (i + 1) n <;>
    cases orConv (gammaCol init i) (gammaCol init (i + 1)) n <;> rfl

/-! ### The light cone, its edges and Jen's theorem -/

/-- The kit's Rule 30 from an arbitrary row (`Rule30Realization.evol`) is `evolve`. -/
theorem evol_eq_evolve (x : Int → Bool) : ∀ t p, Rule30Realization.evol x t p = evolve x t p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (Rule30Realization.evol x t (p - 1)) (Rule30Realization.evol x t p) (Rule30Realization.evol x t (p + 1)) =
      rule30 (evolve x t (p - 1)) (evolve x t p) (evolve x t (p + 1))
    rw [evol_eq_evolve x t (p - 1), evol_eq_evolve x t p, evol_eq_evolve x t (p + 1)]
    rfl

/-- The transform at `n` of a sequence that is white before `n` is its value at `n`. -/
theorem zeta_eq_of_prefix {f : Nat → Bool} {n : Nat} (h : ∀ t, t < n → f t = false) : zeta f n = f n := by
  have hpre : xorSum (fun t => decide (t &&& n = t) && f t) n = false := by
    refine (xorSum_congr (g' := fun _ => false) fun t ht => ?_).trans (xorSum_false _)
    rw [h t ht, Bool.and_false]
  show xor (xorSum (fun t => decide (t &&& n = t) && f t) n) (decide (n &&& n = n) && f n) = f n
  rw [hpre, Nat.and_self]
  simp

/-- **The left half of the light cone in the transformed domain**: for every row white left of `lo`,
`gammaCol x p n = false` for `p < lo - n` (the kit's `Rule30FiniteConfigs.evol_eq_false_of_lt`). -/
theorem gammaCol_eq_false_of_lt {x : Int → Bool} {lo : Int} (hzero : ∀ p, p < lo → x p = false)
    (n : Nat) (p : Int) (h : p < lo - n) : gammaCol x p n = false :=
  binomial_eq_false_of_prefix (g := fun t => evolve x t p) (N := n + 1) (fun t ht => by
    show evolve x t p = false
    rw [← evol_eq_evolve]
    exact Rule30FiniteConfigs.evol_eq_false_of_lt hzero t p (by omega)) n (by omega)

/-- **The right half of the light cone in the transformed domain**: for every row white right of `hi`,
`gammaCol x p n = false` for `p > hi + n` (the kit's `Rule30FiniteDiagonals.evol_eq_false_of_gt`). -/
theorem gammaCol_eq_false_of_gt {x : Int → Bool} {hi : Int} (hright : ∀ p, hi < p → x p = false)
    (n : Nat) (p : Int) (h : hi + n < p) : gammaCol x p n = false :=
  binomial_eq_false_of_prefix (g := fun t => evolve x t p) (N := n + 1) (fun t ht => by
    show evolve x t p = false
    rw [← evol_eq_evolve]
    exact Rule30FiniteDiagonals.evol_eq_false_of_gt hright t p (by omega)) n (by omega)

/-- **The black left edge in the transformed domain**: for every row with leftmost black cell `lo`,
`gammaCol x (lo - n) n = true` (the kit's `Rule30FiniteConfigs.evol_left_edge`). -/
theorem gammaCol_left_edge {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (n : Nat) : gammaCol x (lo - n) n = true := by
  have hpre : ∀ t, t < n → evolve x t (lo - n) = false := fun t ht => by
    rw [← evol_eq_evolve]
    exact Rule30FiniteConfigs.evol_eq_false_of_lt hzero t _ (by omega)
  show zeta (fun t => evolve x t (lo - n)) n = true
  rw [zeta_eq_of_prefix hpre]
  show evolve x n (lo - n) = true
  rw [← evol_eq_evolve]
  exact Rule30FiniteConfigs.evol_left_edge hlo hzero n

/-- **The black right edge in the transformed domain**: for every row with rightmost black cell `hi`,
`gammaCol x (hi + n) n = true` (the kit's `Rule30ZeroBoundaryBarriers.right_edge`). -/
theorem gammaCol_right_edge {x : Int → Bool} {hi : Int} (hhi : x hi = true) (hright : ∀ p, hi < p → x p = false)
    (n : Nat) : gammaCol x (hi + n) n = true := by
  have hpre : ∀ t, t < n → evolve x t (hi + n) = false := fun t ht => by
    rw [← evol_eq_evolve]
    exact Rule30FiniteDiagonals.evol_eq_false_of_gt hright t _ (by omega)
  show zeta (fun t => evolve x t (hi + n)) n = true
  rw [zeta_eq_of_prefix hpre]
  show evolve x n (hi + n) = true
  rw [← evol_eq_evolve]
  exact (Rule30ZeroBoundaryBarriers.right_edge hhi hright n).1

/-- **Jen's theorem in the transformed domain**: for every row with a leftmost black cell, no two different
transformed columns are both eventually periodic, since the transform keeps eventual periodicity
(`binomial_eventuallyPeriodic_iff`) and the kit's `Rule30FiniteConfigs.jen` holds for the columns. -/
theorem gamma_jen_of_leftmost {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (j k : Int) (hjk : j ≠ k) :
    ¬ (EventuallyPeriodic (gammaCol x j) ∧ EventuallyPeriodic (gammaCol x k)) := by
  have e : ∀ i, EventuallyPeriodic (gammaCol x i) ↔
      EventuallyPeriodic (fun t => Rule30Realization.evol x t i) := by
    intro i
    unfold gammaCol
    rw [binomial_eventuallyPeriodic_iff]
    have hf : (fun t => evolve x t i) = fun t => Rule30Realization.evol x t i :=
      funext fun t => (evol_eq_evolve x t i).symm
    rw [hf]
  rw [e j, e k]
  exact Rule30FiniteConfigs.jen hlo hzero j k hjk

theorem single_white_left (p : Int) (h : p < 0) : single p = false := decide_eq_false (by omega)

theorem single_white_right (p : Int) (h : 0 < p) : single p = false := decide_eq_false (by omega)

/-- **The light cone of the single black cell in the transformed domain**: `gammaCol single i n = false` for
`n < |i|`. -/
theorem gammaCol_eq_false (i : Int) (n : Nat) (h : n < i.natAbs) : gammaCol single i n = false := by
  by_cases hi : 0 ≤ i
  · exact gammaCol_eq_false_of_gt (hi := 0) single_white_right n i (by omega)
  · exact gammaCol_eq_false_of_lt (lo := 0) single_white_left n i (by omega)

/-- **The edges of the single black cell in the transformed domain**: `gammaCol single i |i| = true`. -/
theorem gammaCol_natAbs (i : Int) : gammaCol single i i.natAbs = true := by
  by_cases hi : 0 ≤ i
  · have e := gammaCol_right_edge (x := single) (hi := 0) (by decide) single_white_right i.natAbs
    rwa [show (0 : Int) + (i.natAbs : Int) = i by omega] at e
  · have e := gammaCol_left_edge (x := single) (lo := 0) (by decide) single_white_left i.natAbs
    rwa [show (0 : Int) - (i.natAbs : Int) = i by omega] at e

/-- **Jen's theorem for the single black cell in the transformed domain.** -/
theorem gamma_jen (j k : Int) (hjk : j ≠ k) :
    ¬ (EventuallyPeriodic (gammaCol single j) ∧ EventuallyPeriodic (gammaCol single k)) :=
  gamma_jen_of_leftmost (lo := 0) (by decide) single_white_left j k hjk

/-! ### Realization -/

/-- **Every transformed column is realizable**: for every right half `R` (cells `p ≥ 1`) and every `g : ℕ → Bool`,
some row agrees with `R` on `p ≥ 1` and has transformed column `0` equal to `g`: the kit's `realize` for the column
`zeta g`. -/
theorem gamma_realize (R : Int → Bool) (g : Nat → Bool) :
    ∃ x : Int → Bool, (∀ p, 1 ≤ p → x p = R p) ∧ gammaCol x 0 = g := by
  obtain ⟨h1, h2⟩ := Rule30Realization.realize R (zeta g)
  refine ⟨Rule30Realization.conf R (zeta g), h1, ?_⟩
  have hc : (fun t => evolve (Rule30Realization.conf R (zeta g)) t 0) = zeta g :=
    funext fun t => (evol_eq_evolve _ t 0).symm.trans (h2 t)
  unfold gammaCol
  rw [hc]
  exact binomial_involutive g

/-- **The seed perturbation in the transformed domain**: for every `n` some row agrees with the single black cell on
every cell from `-n` on, has transformed column `0` equal to `gamma` up to `n`, and that column has the period `2^L`
for every `2^L > n`: the kit's `seed_perturbation` with `binomial_support_iff`. -/
theorem gamma_seed_perturbation (n : Nat) :
    ∃ x : Int → Bool, (∀ p : Int, -(n : Int) ≤ p → x p = single p) ∧
      (∀ m, m ≤ n → gammaCol x 0 m = gamma m) ∧
      ∀ L, n < 2 ^ L → ∀ m, gammaCol x 0 (m + 2 ^ L) = gammaCol x 0 m := by
  obtain ⟨x, hx, hpre, hpost⟩ := Rule30Realization.seed_perturbation n
  refine ⟨x, hx, fun m hm => ?_, fun L hL => ?_⟩
  · unfold gammaCol gamma zeta
    apply xorSum_congr
    intro t ht
    show (decide (t &&& m = t) && evolve x t 0) = (decide (t &&& m = t) && Rule30Prize.center t)
    rw [← evol_eq_evolve, hpre t (by omega)]
    rfl
  · unfold gammaCol
    exact (binomial_support_iff _ L).1 fun t ht => by
      show evolve x t 0 = false
      rw [← evol_eq_evolve]
      exact hpost t (by omega)

/-! ### Rules 150 and 90 trade places -/

open Rule30Realization in
/-- **The transform in time of Rule 150 is Rule 90**: for the kit's patterns from one black cell,
`zeta (t ↦ run g150 t i) = (n ↦ run g90 n i)` in every column `i`. -/
theorem zeta_run150 : ∀ (n : Nat) (i : Int), zeta (fun t => run g150 t i) n = run g90 n i
  | 0, i => zeta_zero (fun t => run g150 t i)
  | n + 1, i => by
    have hs := binomial_shift_one (fun t => run g150 t i) n
    have hrun : (fun t => run g150 (t + 1) i) =
        fun t => xor (xor (run g150 t (i - 1)) (run g150 t i)) (run g150 t (i + 1)) := by
      funext t
      show xor (run g150 t (i - 1)) (xor (run g150 t i) (run g150 t (i + 1))) = _
      cases run g150 t (i - 1) <;> cases run g150 t i <;> cases run g150 t (i + 1) <;> rfl
    rw [hrun, zeta_xor, zeta_xor, zeta_run150 n (i - 1), zeta_run150 n i, zeta_run150 n (i + 1)] at hs
    show _ = xor (run g90 n (i - 1)) (run g90 n (i + 1))
    revert hs
    generalize zeta (fun t => run g150 t i) (n + 1) = b
    generalize run g90 n (i - 1) = x
    generalize run g90 n i = y
    generalize run g90 n (i + 1) = z
    cases b <;> cases x <;> cases y <;> cases z <;> decide

open Rule30Realization in
/-- **The transform in time of Rule 90 is Rule 150**, by the involution. -/
theorem zeta_run90 (n : Nat) (i : Int) : zeta (fun t => run g90 t i) n = run g150 n i := by
  have e : (fun t => run g90 t i) = zeta (fun t => run g150 t i) := funext fun t => (zeta_run150 t i).symm
  rw [e, binomial_involutive_apply]

open Rule30Realization in
/-- The transformed center column of Rule 150 is `1, 0, 0, …`, Rule 90's center column (the kit's `center90`). -/
theorem zeta_run150_center : ∀ n, zeta (fun t => run g150 t 0) n = decide (n = 0)
  | 0 => by rw [zeta_run150]; rfl
  | n + 1 => by rw [zeta_run150, center90]; rfl

/-! ### Families of the first rung with a fixed transient -/

/-- **A fixed transient `2^m` is dual to a fixed period `2^m` of `gamma`**: `c` is `2^a`-periodic from `2^m` for
some `a` iff `gamma` has the eventual period `2^m`. So "for every `a`, `c` is not `2^a`-periodic from `2^m`" says
that `gamma` has no eventual period `2^m`. -/
theorem fixed_transient_iff (m : Nat) :
    (∃ a, ∀ t, 2 ^ m ≤ t → Rule30Prize.center (t + 2 ^ a) = Rule30Prize.center t) ↔
      ∃ T, ∀ n, T ≤ n → gamma (n + 2 ^ m) = gamma n := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨2 ^ a, (center_binomial_period_iff a m).1 ha⟩
  · rintro ⟨T, hT⟩
    refine ⟨T, (center_binomial_period_iff T m).2 fun n hn => hT n ?_⟩
    have := Nat.lt_two_pow_self (n := T)
    omega

/-- **The transient-1 family**: `c` restricted to `t ≥ 1` is purely periodic with a period that is a power of two
iff `gamma` is eventually constant. -/
theorem transient_one_iff :
    (∃ a, ∀ t, 1 ≤ t → Rule30Prize.center (t + 2 ^ a) = Rule30Prize.center t) ↔
      ∃ N b, ∀ n, N ≤ n → gamma n = b := by
  have h := fixed_transient_iff 0
  simp only [Nat.pow_zero] at h
  rw [h]
  constructor
  · rintro ⟨T, hT⟩
    have hk : ∀ k, gamma (T + k) = gamma T := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact (hT (T + k) (by omega)).trans ih
    refine ⟨T, gamma T, fun n hn => ?_⟩
    have := hk (n - T)
    rwa [show T + (n - T) = n by omega] at this
  · rintro ⟨N, b, hb⟩
    exact ⟨N, fun n hn => (hb (n + 1) (by omega)).trans (hb n hn).symm⟩

end GammaDomain

end Rule30Open
