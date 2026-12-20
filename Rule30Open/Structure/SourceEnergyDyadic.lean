module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# The source-energy hypothesis gives density 1/2 on every class mod 2^a and mod 3 · 2^a, hence Problem 1

The kit's main branch (module `Rule30SourceEnergy`, not in the pinned commit) derives Problem 2 from
one estimate, `SourceEnergySmallO`: `Esrc n = o(2^n n²)`, where for `N = 2^n`, the `n` shifts
`S n = {0, 1, 2, 4, …, 2^(n-2)}` and the signs `z t = (-1)^(center t)` extended by `0` outside
`[0, N)`, `Esrc n = Σ_{u<N} (Σ_{s ∈ S n} z(u + s))²`. This module restates those definitions, for
every sequence `c : Nat → Bool` (`EsrcOf c`, `SourceEnergySmallOOf c`), with the main branch's
finite sums `rsum`, its `ones`, `DensityHalf` and `subseq`, and proves that the estimate gives much
more than Problem 2:

* `weighted_transfer_of`: for `a < n`, `M ≤ 2^n` and every weight `f` of period `2^a` with values
  in `[-1, 1]`, `(n - a) |Σ_{t<M} z(t) f(t)| ≤ √(M · Esrc n) + a M + 2^n`, in the square-root-free
  form "if `X = (n - a) |Σ_{t<M} z(t) f(t)| - a M - 2^n ≥ 0` then `X² ≤ M · Esrc n`".
* `dyadic_densityHalf_of`: under the estimate, a sequence has density `1/2` along every progression
  `r + 2^a k`; `densityHalf_of` is the case `a = 0`.
* `not_eventuallyPeriodic_of_dyadic`: density `1/2` on the class of `0` mod every power of two
  excludes every eventual period, since an eventual period `2^a m` with `m` odd gives that class
  the odd eventual period `m`.
* `problems_of_sourceEnergySmallO`: on the center column, the estimate implies `Problem1` and
  `Problem2`, as the pinned kit states them.
* `three_dyadic_densityHalf_of`: the classes mod `3 · 2^a` have density `1/2` too, by the same
  integer method: the shifts `2^j`, `j ≥ a`, alternate between the residues `2^a` and `2 · 2^a`
  mod `3 · 2^a`.
* `sourceEnergy_strictly_stronger`: as a property of sequences the estimate is strictly stronger
  than density `1/2`: the sequence `t mod 2` (`parity`) has density `1/2`, but
  `4 Esrc n ≥ 3 · 2^n (n - 2)²` (`parity_energy`).

The proof of the transfer is the proof of the main branch's `sum_Z_close` with a weight. Summing
`Z(u) f(u)` over `u < M` counts, for each shift `s`, the sum `Σ_{u<M} z(u + s) f(u)`. For `s = 0`
and `s = 2^j` with `j ≥ a` (there are `n - a` of them) the weight is unchanged by the shift, so the
inner sum is `Σ_{t<M} z(t) f(t)` up to `2 s` (`shift_close`); the `a` shifts `2^j`, `j < a`,
contribute at most `M` each (`sum_ZOf_mul_close`). Cauchy–Schwarz with `f² ≤ 1` bounds the total
by `√(M · Esrc n)` (`sum_ZOf_mul_sq_le`). For the classes, take `f` the indicator of
`t ≡ r (mod 2^a)` and `M = T 2^a`: the weighted sum is `T - 2 · ones (subseq c (2^a) r) T`
(`class_sum`, `sum_subseq`), and at the dyadic scale `n` of `M` the transfer and the estimate with
`k = 2^a m` leave no room for `m |2 ones - T| > T` once `n ≥ 2a + 2a k + 4k` (`arith_dyadic`).

Nothing here bounds `Esrc` on the center column: the estimate is open, and with it Problems 1
and 2. What is proved is that the source-energy route to Problem 2 contains Problem 1.

The natural-language argument is `SourceEnergyDyadic.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open
namespace SourceEnergyDyadic

open Ruliology.CellularAutomata

/-! ## Finite sums -/

/-- `rsum k f = f 0 + f 1 + ⋯ + f (k - 1)`, the finite sum of the kit's main branch
(`Rule30SourceEnergy.rsum`). -/
def rsum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => rsum k f + f k

@[simp] theorem rsum_zero (f : Nat → Int) : rsum 0 f = 0 := rfl

theorem rsum_succ (k : Nat) (f : Nat → Int) : rsum (k + 1) f = rsum k f + f k := rfl

theorem rsum_add (k : Nat) (f g : Nat → Int) :
    rsum k (fun i => f i + g i) = rsum k f + rsum k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; omega

theorem rsum_mul (k : Nat) (c : Int) (f : Nat → Int) :
    rsum k (fun i => c * f i) = c * rsum k f := by
  induction k with
  | zero => simp
  | succ k ih => rw [rsum_succ, rsum_succ, ih, Int.mul_add]

theorem rsum_congr (k : Nat) {f g : Nat → Int} (h : ∀ i, i < k → f i = g i) :
    rsum k f = rsum k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rsum_succ, rsum_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem rsum_const (k : Nat) (c : Int) : rsum k (fun _ => c) = k * c := by
  induction k with
  | zero => simp
  | succ k ih => rw [rsum_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem rsum_comm (a b : Nat) (g : Nat → Nat → Int) :
    rsum a (fun u => rsum b (fun j => g u j)) = rsum b (fun j => rsum a (fun u => g u j)) := by
  induction a with
  | zero => simp only [rsum_zero]; rw [rsum_const, Int.mul_zero]
  | succ a ih =>
    rw [rsum_succ, ih, ← rsum_add]
    exact rsum_congr b (fun _ _ => (rsum_succ a _).symm)

theorem rsum_split (s M : Nat) (f : Nat → Int) :
    rsum (s + M) f = rsum s f + rsum M (fun u => f (s + u)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [← Nat.add_assoc, rsum_succ, ih, rsum_succ]; omega

theorem rsum_nonneg (k : Nat) {f : Nat → Int} (h : ∀ i, i < k → 0 ≤ f i) : 0 ≤ rsum k f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    rw [rsum_succ]; omega

theorem rsum_le_rsum (k : Nat) {f g : Nat → Int} (h : ∀ i, i < k → f i ≤ g i) :
    rsum k f ≤ rsum k g := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    rw [rsum_succ, rsum_succ]; omega

theorem rsum_mono_len {a b : Nat} (hab : a ≤ b) {f : Nat → Int} (h : ∀ i, 0 ≤ f i) :
    rsum a f ≤ rsum b f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have := rsum_nonneg d (f := fun u => f (a + u)) (fun i _ => h (a + i))
  rw [rsum_split]; omega

theorem rsum_abs_le (k : Nat) {f : Nat → Int} (h : ∀ i, -1 ≤ f i ∧ f i ≤ 1) :
    -(k : Int) ≤ rsum k f ∧ rsum k f ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := h k
    rw [rsum_succ, Int.natCast_succ]; omega

/-- Cauchy–Schwarz for finite sums: `(Σ f)² ≤ k Σ f²`, from `0 ≤ Σ (k f(i) - Σ f)² = k (k Σ f² - (Σ f)²)`. -/
theorem cauchy_schwarz (k : Nat) (f : Nat → Int) :
    rsum k f ^ 2 ≤ k * rsum k (fun i => f i ^ 2) := by
  generalize hS : rsum k f = S
  generalize hQ : rsum k (fun i => f i ^ 2) = Q
  have hexp : rsum k (fun i => ((k : Int) * f i - S) ^ 2) = (k : Int) * ((k : Int) * Q - S ^ 2) := by
    have e : ∀ i, ((k : Int) * f i - S) ^ 2
        = ((k : Int) ^ 2 * f i ^ 2 + (-2 * (k : Int) * S) * f i) + S ^ 2 := by
      intro i; grind
    rw [rsum_congr k (fun i _ => e i), rsum_add, rsum_add, rsum_mul, rsum_mul, rsum_const, hS, hQ]
    grind
  have hnn : 0 ≤ rsum k (fun i => ((k : Int) * f i - S) ^ 2) :=
    rsum_nonneg k (fun i _ => Int.sq_nonneg _)
  rw [hexp] at hnn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [← hS]; simp
  · have hk' : (0 : Int) < k := by omega
    have := Int.le_of_mul_le_mul_left (a := (k : Int)) (b := 0) (c := (k : Int) * Q - S ^ 2)
      (by rw [Int.mul_zero]; exact hnn) hk'
    omega

theorem list_sum_map_range (k : Nat) (f : Nat → Int) :
    ((List.range k).map f).sum = rsum k f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [rsum_succ]

/-! ## Densities and progressions, as on the kit's main branch -/


/-- The number of ones of `c` among its first `T` terms (the main branch's `Rule30P2Bridge.ones`). -/
def ones (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | T + 1 => ones c T + (if c T then 1 else 0)

/-- Density `1/2`, with integers (the main branch's `Rule30P2Bridge.DensityHalf`): for every `m`,
eventually `m · |2 · ones c T - T| ≤ T`. -/
def DensityHalf (c : Nat → Bool) : Prop :=
  ∀ m : Nat, ∃ T0 : Nat, ∀ T : Nat, T0 ≤ T →
    m * (2 * (ones c T : Int) - (T : Int)).natAbs ≤ T

/-- The progression `k ↦ f (r + k d)` (the main branch's `Rule30LeftAntiPeriod.subseq`). -/
def subseq (f : Nat → Bool) (d r k : Nat) : Bool :=
  f (r + k * d)

theorem subseq_one_zero (f : Nat → Bool) : subseq f 1 0 = f := by
  funext k; simp [subseq]

theorem ones_le (c : Nat → Bool) (T : Nat) : ones c T ≤ T := by
  induction T with
  | zero => exact Nat.le_refl 0
  | succ T ih => unfold ones; split <;> omega

/-! ## The source energy of a sequence -/

/-- The shift set `S n = {0, 1, 2, 4, …, 2^(n-2)}` of the kit's main branch (`Rule30SourceEnergy.S`). -/
def S (n : Nat) : List Nat := 0 :: (List.range (n - 1)).map (2 ^ ·)

/-- The sign word of a sequence `c`: `-1` where `c` is black (`true`), `1` where it is white
(the main branch's `z`, for any sequence). -/
def zOf (c : Nat → Bool) (t : Nat) : Int := if c t then -1 else 1

/-- The zero extension of `zOf c` outside `[0, N)` (the main branch's `zext`). -/
def zextOf (c : Nat → Bool) (N : Nat) (u : Int) : Int := if 0 ≤ u ∧ u < N then zOf c u.toNat else 0

/-- The shifted sum over the shift set (the main branch's `Z`). -/
def ZOf (c : Nat → Bool) (N n : Nat) (u : Int) : Int :=
  ((S n).map (fun s : Nat => zextOf c N (u + s))).sum

/-- The source energy of a sequence (the main branch's `Esrc`). -/
def EsrcOf (c : Nat → Bool) (n : Nat) : Int := rsum (2 ^ n) (fun u => ZOf c (2 ^ n) n u ^ 2)

/-- The estimate `Esrc n = o(2^n n²)`, with integers, for any sequence (the main branch's
`SourceEnergySmallO`, which is the case of the center column). -/
def SourceEnergySmallOOf (c : Nat → Bool) : Prop :=
  ∀ k : Nat, 0 < k → ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n →
    (k : Int) ^ 2 * EsrcOf c n * 8 ≤ 2 ^ n * (n : Int) ^ 2

/-- The main branch's `SourceEnergySmallO`: the estimate on the center column. -/
def SourceEnergySmallO : Prop := SourceEnergySmallOOf Rule30Prize.center

theorem zOf_bound (c : Nat → Bool) (t : Nat) : -1 ≤ zOf c t ∧ zOf c t ≤ 1 := by
  unfold zOf; split <;> omega

theorem zextOf_bound (c : Nat → Bool) (N : Nat) (u : Int) : -1 ≤ zextOf c N u ∧ zextOf c N u ≤ 1 := by
  unfold zextOf
  split
  · exact zOf_bound c _
  · omega

theorem zextOf_of_lt (c : Nat → Bool) (N t : Nat) (ht : t < N) : zextOf c N (t : Int) = zOf c t := by
  unfold zextOf; simp [ht]

/-- The main branch's `Z_eq`, for any sequence. -/
theorem ZOf_eq (c : Nat → Bool) (N n : Nat) (u : Int) :
    ZOf c N n u = zextOf c N u + rsum (n - 1) (fun j => zextOf c N (u + ((2 ^ j : Nat) : Int))) := by
  unfold ZOf S
  rw [List.map_cons, List.sum_cons, List.map_map, ← list_sum_map_range]
  simp only [Int.natCast_zero, Int.add_zero]
  rfl

/-! ## Bounds on finite sums -/

theorem rsum_mul_right (k : Nat) (g : Nat → Int) (x : Int) :
    rsum k g * x = rsum k (fun i => g i * x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [rsum_succ, rsum_succ, Int.add_mul, ih]

/-- Values in `[-1, 1]` are closed under products. -/
theorem mul_bound {x y : Int} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    -1 ≤ x * y ∧ x * y ≤ 1 := by
  have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl | rfl <;> omega

/-- A weight in `[-1, 1]` does not increase a square. -/
theorem mul_sq_le {x y : Int} (hy : -1 ≤ y ∧ y ≤ 1) : (x * y) ^ 2 ≤ x ^ 2 := by
  have : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases this with rfl | rfl | rfl
  · have : (x * -1) ^ 2 = x ^ 2 := by grind
    omega
  · have := Int.sq_nonneg x
    simp only [Int.mul_zero]
    omega
  · simp only [Int.mul_one]
    omega

/-- Sums of terms in `[-B, B]`. -/
theorem rsum_abs_le_mul (k : Nat) (B : Int) {g : Nat → Int} (h : ∀ i, i < k → -B ≤ g i ∧ g i ≤ B) :
    -(k * B) ≤ rsum k g ∧ rsum k g ≤ k * B := by
  have h1 := rsum_le_rsum k (f := g) (g := fun _ => B) (fun i hi => (h i hi).2)
  have h2 := rsum_le_rsum k (f := fun _ => -B) (g := g) (fun i hi => (h i hi).1)
  rw [rsum_const] at h1 h2
  have : (k : Int) * -B = -(k * B) := by grind
  omega

/-- **Shifting a window of a bounded word**: `Σ_{u<M} g(u + s)` differs from `Σ_{u<M} g(u)`
by at most `2 s` (the main branch's `shift_sum_close`, for any word with values in `[-1, 1]`). -/
theorem shift_close (g : Nat → Int) (hg : ∀ t, -1 ≤ g t ∧ g t ≤ 1) (M s : Nat) :
    -(2 * s : Int) ≤ rsum M (fun u => g (u + s)) - rsum M g ∧
    rsum M (fun u => g (u + s)) - rsum M g ≤ 2 * s := by
  have e1 := rsum_split s M g
  have e2 := rsum_split M s g
  rw [Nat.add_comm s M] at e1
  have hc : rsum M (fun u => g (s + u)) = rsum M (fun u => g (u + s)) :=
    rsum_congr _ (fun i _ => by rw [Nat.add_comm])
  rw [hc] at e1
  have b1 := rsum_abs_le s (f := g) hg
  have b2 := rsum_abs_le s (f := fun u => g (M + u)) (fun i => hg _)
  omega

/-- The shifts `2^(a+i)`, `i < k`, each carry the sum `P` up to `2 · 2^(a+i)`; together, up to
`2^(a+k+1) - 2^(a+1)`. -/
theorem tail_close (T : Nat → Int) (P : Int) (a : Nat)
    (hT : ∀ j, a ≤ j → -(2 * 2 ^ j : Int) ≤ T j - P ∧ T j - P ≤ 2 * 2 ^ j) :
    ∀ k : Nat, -((2 : Int) ^ (a + k + 1) - 2 ^ (a + 1)) ≤ rsum k (fun i => T (a + i)) - k * P ∧
      rsum k (fun i => T (a + i)) - k * P ≤ (2 : Int) ^ (a + k + 1) - 2 ^ (a + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := tail_close T P a hT k
    have h := hT (a + k) (by omega)
    rw [rsum_succ]
    have e1 : (2 : Int) ^ (a + (k + 1) + 1) = 2 * 2 ^ (a + k + 1) := by
      rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega, Int.pow_succ]; omega
    have e2 : (2 : Int) ^ (a + k + 1) = 2 * 2 ^ (a + k) := by rw [Int.pow_succ]; omega
    have e3 : ((k + 1 : Nat) : Int) * P = k * P + P := by push_cast; grind
    rw [e1, e3]
    constructor <;> omega

/-! ## The weighted transfer -/

/-- Periodic weights repeat along multiples of the period. -/
theorem per_mul {f : Nat → Int} {p : Nat} (hper : ∀ t, f (t + p) = f t) (t m : Nat) :
    f (t + m * p) = f t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]

theorem per_pow {f : Nat → Int} {a : Nat} (hper : ∀ t, f (t + 2 ^ a) = f t) (t j : Nat) (hj : a ≤ j) :
    f (t + 2 ^ j) = f t := by
  have : 2 ^ j = 2 ^ (j - a) * 2 ^ a := by rw [← Nat.pow_add]; congr 1; omega
  rw [this, per_mul hper]

/-- Summing the weighted shifted sums: `Σ_{u<M} Z(u) f(u)` splits over the shifts. -/
theorem sum_ZOf_mul (c : Nat → Bool) (N n M : Nat) (f : Nat → Int) :
    rsum M (fun u => ZOf c N n u * f u)
      = rsum M (fun u => zextOf c N u * f u)
        + rsum (n - 1) (fun j => rsum M (fun u => zextOf c N ((u : Int) + ((2 ^ j : Nat) : Int)) * f u)) := by
  rw [← rsum_comm, ← rsum_add]
  refine rsum_congr _ (fun u _ => ?_)
  rw [ZOf_eq, Int.add_mul, rsum_mul_right]

/-- **Weighted shift closeness** (the main branch's `sum_Z_close` with a weight): for `a < n`, `M ≤ 2^n`
and a weight `f` of period `2^a` with values in `[-1, 1]`,
`|Σ_{u<M} Z(u) f(u) - (n - a) Σ_{t<M} z(t) f(t)| ≤ a M + 2^n`. -/
theorem sum_ZOf_mul_close (c : Nat → Bool) {n a M : Nat} (f : Nat → Int) (ha : a < n) (hM : M ≤ 2 ^ n)
    (hper : ∀ t, f (t + 2 ^ a) = f t) (hf : ∀ t, -1 ≤ f t ∧ f t ≤ 1) :
    -((a * M : Int) + 2 ^ n) ≤ rsum M (fun u => ZOf c (2 ^ n) n u * f u)
        - ((n - a : Nat) : Int) * rsum M (fun t => zOf c t * f t) ∧
      rsum M (fun u => ZOf c (2 ^ n) n u * f u)
        - ((n - a : Nat) : Int) * rsum M (fun t => zOf c t * f t) ≤ (a * M : Int) + 2 ^ n := by
  -- the word `g t = z(t) f(t)`, zero-extended past `2^n`
  let g : Nat → Int := fun t => zextOf c (2 ^ n) (t : Int) * f t
  have hg : ∀ t, -1 ≤ g t ∧ g t ≤ 1 := fun t => mul_bound (zextOf_bound _ _ _) (hf t)
  have hP : rsum M g = rsum M (fun t => zOf c t * f t) :=
    rsum_congr _ (fun t ht => by simp only [g]; rw [zextOf_of_lt c _ t (by omega)])
  let T : Nat → Int := fun j => rsum M (fun u => zextOf c (2 ^ n) ((u : Int) + ((2 ^ j : Nat) : Int)) * f u)
  -- the shifts `2^j`, `j ≥ a`: the weight is unchanged by the shift
  have hT : ∀ j, a ≤ j → -(2 * 2 ^ j : Int) ≤ T j - rsum M g ∧ T j - rsum M g ≤ 2 * 2 ^ j := by
    intro j hj
    have e : T j = rsum M (fun u => g (u + 2 ^ j)) := by
      refine rsum_congr _ (fun u _ => ?_)
      simp only [g]
      rw [per_pow hper u j hj]
      push_cast
      rfl
    rw [e]
    have := shift_close g hg M (2 ^ j)
    push_cast at this
    exact this
  -- the shifts `2^j`, `j < a`: at most `M` each
  have hlow : -((a : Int) * M) ≤ rsum a T ∧ rsum a T ≤ (a : Int) * M :=
    rsum_abs_le_mul a M (fun j _ => by
      have := rsum_abs_le M (f := fun u => zextOf c (2 ^ n) ((u : Int) + ((2 ^ j : Nat) : Int)) * f u)
        (fun u => mul_bound (zextOf_bound _ _ _) (hf u))
      exact this)
  have hhigh := tail_close T (rsum M g) a hT (n - 1 - a)
  have hsplit : rsum (n - 1) T = rsum a T + rsum (n - 1 - a) (fun i => T (a + i)) := by
    rw [← rsum_split]; congr 1; omega
  have hsum := sum_ZOf_mul c (2 ^ n) n M f
  have hpow : (2 : Int) ^ (a + (n - 1 - a) + 1) = 2 ^ n := by congr 1; omega
  have hpos : (0 : Int) < 2 ^ (a + 1) := Int.pow_pos (by omega)
  have hna : ((n - a : Nat) : Int) = ((n - 1 - a : Nat) : Int) + 1 := by omega
  rw [hpow] at hhigh
  change rsum M (fun u => ZOf c (2 ^ n) n u * f u) = rsum M g + rsum (n - 1) T at hsum
  rw [hsum, hsplit, ← hP, hna]
  have e : (((n - 1 - a : Nat) : Int) + 1) * rsum M g = ((n - 1 - a : Nat) : Int) * rsum M g + rsum M g := by
    grind
  rw [e]
  have : (a : Int) * M = (a * M : Int) := rfl
  constructor <;> omega

/-- Cauchy–Schwarz for the weighted shifted sums: `(Σ_{u<M} Z(u) f(u))² ≤ M · Esrc n` for
`M ≤ 2^n` and a weight with values in `[-1, 1]`. -/
theorem sum_ZOf_mul_sq_le (c : Nat → Bool) {n M : Nat} (f : Nat → Int) (hM : M ≤ 2 ^ n)
    (hf : ∀ t, -1 ≤ f t ∧ f t ≤ 1) :
    rsum M (fun u => ZOf c (2 ^ n) n u * f u) ^ 2 ≤ M * EsrcOf c n := by
  have hCS := cauchy_schwarz M (fun u => ZOf c (2 ^ n) n u * f u)
  have h1 : rsum M (fun u => (ZOf c (2 ^ n) n u * f u) ^ 2) ≤ rsum M (fun u => ZOf c (2 ^ n) n u ^ 2) :=
    rsum_le_rsum M (fun u _ => mul_sq_le (hf u))
  have h2 : rsum M (fun u => ZOf c (2 ^ n) n u ^ 2) ≤ EsrcOf c n :=
    rsum_mono_len hM (fun i => Int.sq_nonneg _)
  have h3 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h1 h2) (show (0 : Int) ≤ M by omega)
  exact Int.le_trans hCS h3

/-- **The weighted transfer**, for any sequence `c`: for `a < n`, `M ≤ 2^n` and every weight `f` of
period `2^a` with values in `[-1, 1]`, with `X = (n - a) |Σ_{t<M} z(t) f(t)| - a M - 2^n`:
if `X ≥ 0` then `X² ≤ M · Esrc n`. That is,
`(n - a) |Σ_{t<M} z(t) f(t)| ≤ √(M · Esrc n) + a M + 2^n`. -/
theorem weighted_transfer_of (c : Nat → Bool) {n a M : Nat} (f : Nat → Int) (ha : a < n) (hM : M ≤ 2 ^ n)
    (hper : ∀ t, f (t + 2 ^ a) = f t) (hf : ∀ t, -1 ≤ f t ∧ f t ≤ 1)
    (hX : 0 ≤ ((n - a : Nat) : Int) * ((rsum M (fun t => zOf c t * f t)).natAbs : Int) - a * M - 2 ^ n) :
    (((n - a : Nat) : Int) * ((rsum M (fun t => zOf c t * f t)).natAbs : Int) - a * M - 2 ^ n) ^ 2
      ≤ M * EsrcOf c n := by
  have hclose := sum_ZOf_mul_close c f ha hM hper hf
  have hsq := sum_ZOf_mul_sq_le c f hM hf
  generalize rsum M (fun u => ZOf c (2 ^ n) n u * f u) = Y at hclose hsq
  generalize rsum M (fun t => zOf c t * f t) = P at hclose hX ⊢
  generalize hX' : ((n - a : Nat) : Int) * (P.natAbs : Int) - a * M - 2 ^ n = X at hX ⊢
  have hnn : (0 : Int) ≤ ((n - a : Nat) : Int) := by omega
  rcases Int.natAbs_eq P with h | h
  · -- `P ≥ 0`: `X ≤ Y`
    have e : ((n - a : Nat) : Int) * P = ((n - a : Nat) : Int) * (P.natAbs : Int) := by rw [← h]
    have hXY : X ≤ Y := by omega
    have := Int.mul_self_le_mul_self hX hXY
    have e1 : X ^ 2 = X * X := by grind
    have e2 : Y ^ 2 = Y * Y := by grind
    omega
  · -- `P < 0`: `X ≤ -Y`
    have e : ((n - a : Nat) : Int) * P = -(((n - a : Nat) : Int) * (P.natAbs : Int)) := by
      rw [← Int.mul_neg, ← h]
    have hXY : X ≤ -Y := by omega
    have := Int.mul_self_le_mul_self hX hXY
    have e1 : X ^ 2 = X * X := by grind
    have e2 : Y ^ 2 = -Y * -Y := by grind
    omega

/-! ## Classes modulo `p` -/

/-- The indicator of the class `t ≡ r (mod p)`. -/
def classInd (p r t : Nat) : Int := if t % p = r then 1 else 0

theorem classInd_per (p r t : Nat) : classInd p r (t + p) = classInd p r t := by
  unfold classInd; rw [Nat.add_mod_right]

theorem classInd_bound (p r t : Nat) : -1 ≤ classInd p r t ∧ classInd p r t ≤ 1 := by
  unfold classInd; split <;> omega

/-- Sums over `T` blocks of length `p`. -/
theorem rsum_blocks (p T : Nat) (g : Nat → Int) :
    rsum (T * p) g = rsum T (fun k => rsum p (fun i => g (k * p + i))) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Nat.succ_mul, rsum_split, ih, rsum_succ]

/-- A sum with one nonzero term. -/
theorem rsum_delta (p r : Nat) (x : Int) (hr : r < p) :
    rsum p (fun i => if i = r then x else 0) = x := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [rsum_succ]
    by_cases h : r < p
    · rw [ih h]; simp [show p ≠ r by omega]
    · have hr' : r = p := by omega
      subst hr'
      have : rsum r (fun i => if i = r then x else 0) = 0 := by
        rw [rsum_congr r (g := fun _ => 0) (fun i hi => by simp [show i ≠ r by omega]), rsum_const]
        simp
      rw [this]; simp

/-- **The class sum**: `Σ_{t < T p} z(t) [t ≡ r (mod p)] = Σ_{k<T} z(r + k p)`. -/
theorem class_sum (c : Nat → Bool) (p r T : Nat) (hr : r < p) :
    rsum (T * p) (fun t => zOf c t * classInd p r t) = rsum T (fun k => zOf c (r + k * p)) := by
  rw [rsum_blocks]
  refine rsum_congr _ (fun k _ => ?_)
  have h : ∀ i, i < p → zOf c (k * p + i) * classInd p r (k * p + i)
      = if i = r then zOf c (r + k * p) else 0 := by
    intro i hi
    have hm : (k * p + i) % p = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    unfold classInd
    rw [hm]
    by_cases hir : i = r
    · subst hir; simp [Nat.add_comm]
    · simp [hir]
  rw [rsum_congr p h, rsum_delta p r _ hr]

/-- The signed count along a progression: `Σ_{k<T} z(r + k p) = T - 2 · ones (subseq c p r) T`. -/
theorem sum_subseq (c : Nat → Bool) (p r T : Nat) :
    rsum T (fun k => zOf c (r + k * p)) = (T : Int) - 2 * (ones (subseq c p r) T : Int) := by
  induction T with
  | zero => simp [ones]
  | succ T ih =>
    rw [rsum_succ, ih]
    simp only [ones, subseq, zOf]
    by_cases h : c (r + T * p) = true
    · simp only [h, ite_true]; push_cast; omega
    · simp only [h, ite_false, Bool.false_eq_true]; push_cast; omega

/-! ## The arithmetic of the contradiction -/

/-- The final integer arithmetic: with `X = d A - a M - N`, the hypotheses
`K A > M`, `X ≥ 0 → X² ≤ M E`, `8 K² E ≤ N n²`, `N < 2 M` and `n ≥ 2a + 2aK + 4K` are
inconsistent. -/
theorem arith_dyadic (K n d a M N A E : Int) (hK : 1 ≤ K) (ha : 0 ≤ a) (hd : d + a = n)
    (hn : 2 * a + 2 * (a * K) + 4 * K ≤ n) (hM : 1 ≤ M) (hN : N < 2 * M) (hA : M + 1 ≤ K * A)
    (hXE : 0 ≤ d * A - a * M - N → (d * A - a * M - N) ^ 2 ≤ M * E)
    (hE : K ^ 2 * E * 8 ≤ N * n ^ 2) : False := by
  generalize hX : d * A - a * M - N = X at hXE
  have hd0 : 0 ≤ d := by
    have : 0 ≤ a * K := Int.mul_nonneg ha (by omega)
    omega
  have e1 : K * X = d * (K * A) - (a * K) * M - K * N := by rw [← hX]; grind
  have h1 : d * (M + 1) ≤ d * (K * A) := Int.mul_le_mul_of_nonneg_left hA hd0
  have h2 : K * N < K * (2 * M) := Int.mul_lt_mul_of_pos_left hN (by omega)
  have e2 : d * (M + 1) = d * M + d := by grind
  have e3 : K * (2 * M) = 2 * (K * M) := by grind
  have e4 : (d - a * K - 2 * K) * M = d * M - (a * K) * M - 2 * (K * M) := by grind
  have h3 : (d - a * K - 2 * K) * M < K * X := by omega
  have hc : 0 ≤ d - a * K - 2 * K := by
    have : 0 ≤ a * K := Int.mul_nonneg ha (by omega)
    omega
  have h4 : 0 ≤ (d - a * K - 2 * K) * M := Int.mul_nonneg hc (by omega)
  have hX0 : 0 < X := by
    have : K * 0 < K * X := by rw [Int.mul_zero]; omega
    exact Int.lt_of_mul_lt_mul_left this (by omega)
  have hXE' := hXE (by omega)
  have hK2 : 0 ≤ K ^ 2 := Int.sq_nonneg K
  have h5 : 4 * K ^ 2 * X ^ 2 ≤ 4 * K ^ 2 * (M * E) :=
    Int.mul_le_mul_of_nonneg_left hXE' (by omega)
  have h6 : M * (K ^ 2 * E * 8) ≤ M * (N * n ^ 2) := Int.mul_le_mul_of_nonneg_left hE (by omega)
  have hn0 : 0 < n := by
    have : 0 ≤ a * K := Int.mul_nonneg ha (by omega)
    omega
  have h7 : M * (N * n ^ 2) < M * (2 * M * n ^ 2) := by
    apply Int.mul_lt_mul_of_pos_left _ (by omega)
    apply Int.mul_lt_mul_of_pos_right hN
    exact Int.pow_pos hn0
  have h8 : M * n ≤ M * (2 * (d - a * K - 2 * K)) := by
    apply Int.mul_le_mul_of_nonneg_left _ (by omega)
    omega
  have e5 : M * (2 * (d - a * K - 2 * K)) = 2 * ((d - a * K - 2 * K) * M) := by grind
  have h9 : M * n < 2 * K * X := by
    have : 2 * K * X = 2 * (K * X) := by grind
    omega
  have hMn : 0 ≤ M * n := Int.mul_nonneg (by omega) (by omega)
  have h10 := Int.mul_self_lt_mul_self hMn h9
  grind

/-! ## Density one half on every dyadic class -/

/-- **`SourceEnergySmallO` gives density `1/2` on every class mod `2^a`**, for any sequence. -/
theorem dyadic_densityHalf_of (c : Nat → Bool) (hSE : SourceEnergySmallOOf c) (a r : Nat)
    (hr : r < 2 ^ a) : DensityHalf (subseq c (2 ^ a) r) := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun T _ => by simp⟩
  have hK : 0 < 2 ^ a * m := Nat.mul_pos (Nat.two_pow_pos a) hm
  obtain ⟨n0, hn0⟩ := hSE (2 ^ a * m) hK
  refine ⟨2 ^ (n0 + 2 * a + 2 * (a * (2 ^ a * m)) + 4 * (2 ^ a * m) + 1) + 1, fun T hT => ?_⟩
  generalize hKdef : 2 ^ a * m = K at hK hn0 hT
  generalize hB : n0 + 2 * a + 2 * (a * K) + 4 * K + 1 = B at hT
  have hBpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  -- the length `M = T 2^a` and its dyadic scale `n`
  have hMT : T ≤ T * 2 ^ a := Nat.le_mul_of_pos_right T (Nat.two_pow_pos a)
  generalize hMdef : T * 2 ^ a = M at hMT
  have hM1 : M - 1 ≠ 0 := by omega
  have hlo : 2 ^ (M - 1).log2 ≤ M - 1 := Nat.log2_self_le hM1
  have hhi : M - 1 < 2 ^ ((M - 1).log2 + 1) := Nat.lt_log2_self
  have hBn : B ≤ (M - 1).log2 := (Nat.le_log2 hM1).2 (by omega)
  generalize hn : (M - 1).log2 = n' at hlo hhi hBn
  have hpow : 2 ^ (n' + 1) = 2 * 2 ^ n' := by rw [Nat.pow_succ]; omega
  -- the class sum and the transfer at scale `n' + 1`
  have hcs := class_sum c (2 ^ a) r T hr
  have hss := sum_subseq c (2 ^ a) r T
  rw [hMdef] at hcs
  have htr := weighted_transfer_of c (n := n' + 1) (a := a) (M := M) (classInd (2 ^ a) r)
    (by omega) (by omega) (classInd_per _ _) (classInd_bound _ _)
  have hE := hn0 (n' + 1) (by omega)
  rw [hcs, hss] at htr
  -- conclude by contradiction
  apply Nat.le_of_not_lt
  intro hlt
  generalize hA : (2 * (ones (subseq c (2 ^ a) r) T : Int) - (T : Int)).natAbs = A at hlt
  have hA' : ((T : Int) - 2 * (ones (subseq c (2 ^ a) r) T : Int)).natAbs = A := by
    rw [← hA, ← Int.natAbs_neg]; congr 1; omega
  rw [hA'] at htr
  have hKA : M + 1 ≤ K * A := by
    have := Nat.mul_le_mul_left (2 ^ a) (show T + 1 ≤ m * A by omega)
    rw [← hKdef, ← hMdef]
    have e : 2 ^ a * (m * A) = 2 ^ a * m * A := by rw [Nat.mul_assoc]
    have e2 : 2 ^ a * (T + 1) = T * 2 ^ a + 2 ^ a := by rw [Nat.mul_add, Nat.mul_comm]; omega
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  have hcast : (((n' + 1 - a : Nat) : Int)) + (a : Int) = ((n' + 1 : Nat) : Int) := by omega
  refine arith_dyadic (K : Int) ((n' + 1 : Nat) : Int) ((n' + 1 - a : Nat) : Int) (a : Int) (M : Int)
    ((2 : Int) ^ (n' + 1)) (A : Int) (EsrcOf c (n' + 1)) (by omega) (by omega) hcast ?_ (by omega) ?_ ?_
    htr ?_
  · push_cast; omega
  · have : ((2 ^ (n' + 1) : Nat) : Int) < 2 * (M : Int) := by omega
    push_cast at this; exact this
  · exact_mod_cast hKA
  · push_cast at hE ⊢; exact hE

/-- **`SourceEnergySmallO` gives density `1/2`**, for any sequence (the case `a = 0`; for the
center column this is the main branch's `problem2_of_source_energy`). -/
theorem densityHalf_of (c : Nat → Bool) (hSE : SourceEnergySmallOOf c) : DensityHalf c := by
  have h := dyadic_densityHalf_of c hSE 0 0 (by decide)
  rwa [Nat.pow_zero, subseq_one_zero] at h

/-! ## Density one half and eventual periods -/

/-- The ones of a sequence with eventual period `m` from `K`, over `q` whole periods. -/
theorem ones_periods (d : Nat → Bool) {K m : Nat} (hper : ∀ k, K ≤ k → d (k + m) = d k) (q : Nat) :
    (ones d (K + q * m) : Int) = ones d K + q * ((ones d (K + m) : Int) - ones d K) := by
  have hwin : ∀ j, (ones d (K + j + m) : Int) - ones d (K + j)
      = (ones d (K + m) : Int) - ones d K := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show K + (j + 1) + m = (K + j + m) + 1 by omega, show K + (j + 1) = (K + j) + 1 by omega,
        ones, ones, show K + j + m = (K + j) + m by omega, hper (K + j) (by omega)]
      push_cast
      omega
  induction q with
  | zero => simp
  | succ q ih =>
    have := hwin (q * m)
    rw [show K + (q + 1) * m = K + q * m + m by rw [Nat.succ_mul]; omega]
    push_cast
    rw [Int.add_mul, Int.one_mul]
    omega

/-- **A sequence with an odd eventual period does not have density `1/2`**: over whole periods
`2 · ones - T` moves by the odd number `2 w - m ≠ 0` per period. -/
theorem not_densityHalf_of_odd_period (d : Nat → Bool) {K m : Nat} (hm : m % 2 = 1)
    (hper : ∀ k, K ≤ k → d (k + m) = d k) : ¬ DensityHalf d := by
  intro h
  obtain ⟨T0, hT0⟩ := h (m + 1)
  have hq := ones_periods d hper (m * K + 2 * K + T0 + 1)
  have hA := ones_le d K
  generalize hW : (ones d (K + m) : Int) - ones d K = W at hq
  generalize hqdef : m * K + 2 * K + T0 + 1 = q at hq
  have hT := hT0 (K + q * m) (by
    have : q ≤ q * m := Nat.le_mul_of_pos_right q (by omega)
    omega)
  generalize hN : (2 * (ones d (K + q * m) : Int) - ((K + q * m : Nat) : Int)).natAbs = N at hT
  -- `2 W - m` is odd, so it is at least 1 or at most -1
  have hE : 1 ≤ 2 * W - m ∨ 2 * W - m ≤ -1 := by omega
  -- `N ≥ q - K`
  have hNq : q ≤ N + K := by
    have hqE : ∀ E : Int, 1 ≤ E → (q : Int) ≤ q * E := fun E hE => by
      have := Int.mul_le_mul_of_nonneg_left hE (show (0 : Int) ≤ q by omega)
      rwa [Int.mul_one] at this
    have hX : 2 * (ones d (K + q * m) : Int) - ((K + q * m : Nat) : Int)
        = (2 * (ones d K : Int) - K) + q * (2 * W - m) := by
      rw [hq]; push_cast; grind
    rcases hE with hE | hE
    · have := hqE _ hE
      omega
    · have := hqE (-(2 * W - m)) (by omega)
      rw [Int.mul_neg] at this
      omega
  -- then `(m + 1)(q - K) ≤ K + q m`, impossible for `q = m K + 2 K + T0 + 1`
  have h1 : (m + 1) * (q - K) ≤ K + q * m :=
    Nat.le_trans (Nat.mul_le_mul_left (m + 1) (by omega)) hT
  have h2 : (m + 1) * (q - K) = m * q + q - (m * K + K) := by
    rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
  rw [h2, Nat.mul_comm q m] at h1
  omega

/-- Every positive number is a power of two times an odd number. -/
theorem exists_two_pow_mul_odd {P : Nat} (hP : 0 < P) : ∃ a m, m % 2 = 1 ∧ P = 2 ^ a * m := by
  induction P using Nat.strongRecOn with
  | _ P ih =>
    rcases Nat.mod_two_eq_zero_or_one P with h | h
    · obtain ⟨a, m, hm, e⟩ := ih (P / 2) (by omega) (by omega)
      exact ⟨a + 1, m, hm, by rw [Nat.pow_succ]; grind⟩
    · exact ⟨0, P, h, by simp⟩

/-- **Density `1/2` on the classes of `0` mod every power of two excludes every eventual period**:
an eventual period `2^a m`, `m` odd, gives the class of `0` mod `2^a` the odd eventual period `m`. -/
theorem not_eventuallyPeriodic_of_dyadic (c : Nat → Bool) (h : ∀ a, DensityHalf (subseq c (2 ^ a) 0)) :
    ¬ Rule30Jen.EventuallyPeriodic c := by
  rintro ⟨T, P, hP, hper⟩
  obtain ⟨a, m, hm, rfl⟩ := exists_two_pow_mul_odd hP
  refine not_densityHalf_of_odd_period (subseq c (2 ^ a) 0) (K := T) hm (fun k hk => ?_) (h a)
  have hk' : k ≤ k * 2 ^ a := Nat.le_mul_of_pos_right k (Nat.two_pow_pos a)
  have e : 0 + (k + m) * 2 ^ a = (0 + k * 2 ^ a) + 2 ^ a * m := by
    rw [Nat.add_mul, Nat.mul_comm m]; omega
  unfold subseq
  rw [e, hper _ (by omega)]

/-- The ones of the center column are the kit's `blackCount`. -/
theorem ones_center (n : Nat) : ones Rule30Prize.center n = Rule30Prize.blackCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Rule30Prize.blackCount at ih ⊢
    rw [ones, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : Rule30Prize.center n <;> simp [h]

/-- Density `1/2` of the center column is the kit's `Problem2`. -/
theorem problem2_of_densityHalf (h : DensityHalf Rule30Prize.center) : Rule30Prize.Problem2 := by
  intro k _
  obtain ⟨T0, hT0⟩ := h k
  exact ⟨T0, fun n hn => by have := hT0 n hn; rwa [ones_center] at this⟩

/-! ## The center column -/

/-- **The weighted transfer for the center column** (item 3 of the finding, integer form): for
`a < n`, `M ≤ 2^n` and every `f : Nat → Int` of period `2^a` with values in `[-1, 1]`, with
`X = (n - a) |Σ_{t<M} z(t) f(t)| - a M - 2^n`: if `X ≥ 0` then `X² ≤ M · Esrc n`. -/
theorem weighted_transfer {n a M : Nat} (f : Nat → Int) (ha : a < n) (hM : M ≤ 2 ^ n)
    (hper : ∀ t, f (t + 2 ^ a) = f t) (hf : ∀ t, -1 ≤ f t ∧ f t ≤ 1)
    (hX : 0 ≤ ((n - a : Nat) : Int) * ((rsum M (fun t => zOf Rule30Prize.center t * f t)).natAbs : Int)
      - a * M - 2 ^ n) :
    (((n - a : Nat) : Int) * ((rsum M (fun t => zOf Rule30Prize.center t * f t)).natAbs : Int)
      - a * M - 2 ^ n) ^ 2 ≤ M * EsrcOf Rule30Prize.center n :=
  weighted_transfer_of Rule30Prize.center f ha hM hper hf hX

/-- **Density `1/2` on every dyadic class of the center column**: under `SourceEnergySmallO`, for
every `a` and `r < 2^a`, the cells `center (r + k 2^a)` have density `1/2`. -/
theorem dyadic_densityHalf (h : SourceEnergySmallO) (a r : Nat) (hr : r < 2 ^ a) :
    DensityHalf (subseq Rule30Prize.center (2 ^ a) r) :=
  dyadic_densityHalf_of Rule30Prize.center h a r hr

/-- **`SourceEnergySmallO` implies Problem 1**: the center column is not eventually periodic. -/
theorem problem1_of_sourceEnergySmallO (h : SourceEnergySmallO) : Rule30Prize.Problem1 :=
  not_eventuallyPeriodic_of_dyadic Rule30Prize.center fun a =>
    dyadic_densityHalf h a 0 (Nat.two_pow_pos a)

/-- **`SourceEnergySmallO` implies Problems 1 and 2**, as the pinned kit states them. -/
theorem problems_of_sourceEnergySmallO (h : SourceEnergySmallO) :
    Rule30Prize.Problem1 ∧ Rule30Prize.Problem2 :=
  ⟨problem1_of_sourceEnergySmallO h, problem2_of_densityHalf (densityHalf_of Rule30Prize.center h)⟩

/-! ## The hypothesis is strictly stronger than density one half -/

/-- The parity sequence `t mod 2`: black at the odd times. -/
def parity (t : Nat) : Bool := decide (t % 2 = 1)

theorem zOf_parity_add_one (t : Nat) : zOf parity (t + 1) = -zOf parity t := by
  unfold zOf parity
  by_cases h : t % 2 = 1
  · simp [h, show ¬ (t + 1) % 2 = 1 by omega]
  · simp [h, show (t + 1) % 2 = 1 by omega]

theorem zOf_parity_add_two_pow (t i : Nat) : zOf parity (t + 2 ^ (i + 1)) = zOf parity t := by
  unfold zOf parity
  have e : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
  have : (t + 2 ^ (i + 1)) % 2 = t % 2 := by rw [e]; omega
  rw [this]

/-- For `t mod 2` and `u < 3 · 2^(n-2)`, every shift is in range and `Z(u) = (n - 2) z(u)`. -/
theorem ZOf_parity (n u : Nat) (hn : 2 ≤ n) (hu : u < 3 * 2 ^ (n - 2)) :
    ZOf parity (2 ^ n) n u = ((n - 2 : Nat) : Int) * zOf parity u := by
  have hN : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show n = n - 2 + 2 by omega, Nat.pow_add]; simp; omega
  rw [ZOf_eq, zextOf_of_lt _ _ _ (by omega), show n - 1 = 1 + (n - 2) by omega, rsum_split]
  have h1 : rsum 1 (fun j => zextOf parity (2 ^ n) ((u : Int) + ((2 ^ j : Nat) : Int))) = -zOf parity u := by
    simp only [rsum_succ, rsum_zero, Int.zero_add, Nat.pow_zero]
    rw [show ((u : Int) + ((1 : Nat) : Int)) = ((u + 1 : Nat) : Int) by push_cast; rfl,
      zextOf_of_lt _ _ _ (by omega), zOf_parity_add_one]
  have h2 : rsum (n - 2) (fun i => zextOf parity (2 ^ n) ((u : Int) + ((2 ^ (1 + i) : Nat) : Int)))
      = rsum (n - 2) (fun _ => zOf parity u) := by
    refine rsum_congr _ (fun i hi => ?_)
    have hle : 2 ^ (1 + i) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [show ((u : Int) + ((2 ^ (1 + i) : Nat) : Int)) = ((u + 2 ^ (i + 1) : Nat) : Int) by
        push_cast; rw [Nat.add_comm 1 i], zextOf_of_lt _ _ _ (by rw [Nat.add_comm i 1]; omega),
      zOf_parity_add_two_pow]
  rw [h1, h2, rsum_const]
  grind

/-- **Item 5 of the finding, in integer form**: for `c(t) = t mod 2`,
`Esrc n ≥ (3/4) · 2^n · (n - 2)²`. -/
theorem parity_energy (n : Nat) (hn : 2 ≤ n) :
    3 * 2 ^ n * ((n : Int) - 2) ^ 2 ≤ 4 * EsrcOf parity n := by
  have hN : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show n = n - 2 + 2 by omega, Nat.pow_add]; simp; omega
  have h1 : rsum (3 * 2 ^ (n - 2)) (fun u => ZOf parity (2 ^ n) n u ^ 2) ≤ EsrcOf parity n :=
    rsum_mono_len (by omega) (fun i => Int.sq_nonneg _)
  have h2 : rsum (3 * 2 ^ (n - 2)) (fun u => ZOf parity (2 ^ n) n u ^ 2)
      = rsum (3 * 2 ^ (n - 2)) (fun _ => ((n : Int) - 2) ^ 2) := by
    refine rsum_congr _ (fun u hu => ?_)
    rw [ZOf_parity n u hn hu]
    have hz : zOf parity u * zOf parity u = 1 := by unfold zOf; split <;> rfl
    have hc : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
    rw [hc]
    grind
  rw [h2, rsum_const] at h1
  have hQ : (2 : Int) ^ n = 4 * (2 : Int) ^ (n - 2) := by
    have : ((2 ^ n : Nat) : Int) = ((4 * 2 ^ (n - 2) : Nat) : Int) := by rw [hN]
    push_cast at this; exact this
  push_cast at h1
  rw [hQ]
  generalize (2 : Int) ^ (n - 2) = Q at h1 ⊢
  generalize ((n : Int) - 2) ^ 2 = s at h1 ⊢
  generalize EsrcOf parity n = E at h1 ⊢
  have e : 3 * (4 * Q) * s = 4 * (3 * Q * s) := by grind
  omega

/-- `t mod 2` fails the hypothesis: `8 · Esrc n > 2^n n²` for every `n ≥ 4`. -/
theorem not_sourceEnergySmallOOf_parity : ¬ SourceEnergySmallOOf parity := by
  intro h
  obtain ⟨n0, hn0⟩ := h 1 (by decide)
  have hE := hn0 (n0 + 4) (by omega)
  have hP := parity_energy (n0 + 4) (by omega)
  generalize EsrcOf parity (n0 + 4) = E at hE hP
  have hpos : (0 : Int) < 2 ^ (n0 + 4) := Int.pow_pos (by decide)
  generalize (2 : Int) ^ (n0 + 4) = Q at hE hP hpos
  push_cast at hE hP
  -- `n² < 6 (n - 2)²` for `n ≥ 4`
  have hq : ((n0 : Int) + 4) ^ 2 < 6 * ((n0 : Int) + 4 - 2) ^ 2 := by
    have : 0 ≤ (n0 : Int) * n0 := Int.mul_nonneg (by omega) (by omega)
    grind
  have := Int.mul_lt_mul_of_pos_left hq hpos
  grind

/-- The parity sequence has density `1/2`. -/
theorem densityHalf_parity : DensityHalf parity := by
  have hones : ∀ T, ones parity T = T / 2 := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      simp only [ones, ih, parity]
      by_cases h : T % 2 = 1
      · simp [h]; omega
      · simp [h]; omega
  intro m
  refine ⟨m, fun T hT => ?_⟩
  rw [hones]
  have : (2 * ((T / 2 : Nat) : Int) - (T : Int)).natAbs ≤ 1 := by omega
  have := Nat.mul_le_mul_left m this
  omega

/-- **The hypothesis is strictly stronger than density `1/2`**, as a property of sequences:
it implies density `1/2` for every sequence, and `t mod 2` has density `1/2` but fails it. -/
theorem sourceEnergy_strictly_stronger :
    (∀ c : Nat → Bool, SourceEnergySmallOOf c → DensityHalf c) ∧
      DensityHalf parity ∧ ¬ SourceEnergySmallOOf parity :=
  ⟨densityHalf_of, densityHalf_parity, not_sourceEnergySmallOOf_parity⟩

/-! ## Classes modulo `3 · 2^a`

The same method reaches the classes mod `3 · 2^a`. A weight of period `3 · 2^a` is moved by the
shift `2^j`, `j ≥ a`, by `2 · 2^a` when `j - a` is even and by `2^a` when it is odd (`rho3`), so
`Σ_{u<M} Z(u) [u ≡ r]` is, up to `2^n` and the `a` short shifts (at most `a M`),
`W_r + ⌊(n-a)/2⌋ W_{r-2·2^a} + ⌊(n-1-a)/2⌋ W_{r-2^a}`, with `W_i` the signed count on the class `i`
(`sum_ZOf_mul_close_mod3`). The three classes `r, r - 2^a, r - 2 · 2^a` make up the class of `r`
mod `2^a` (`classInd_three_mul_sum`, by the Chinese remainder theorem on one block, `eq_of_mod_eq`),
which the dyadic transfer controls, so
`(n - a - 4) |W_r| ≤ 2 |Σ Z [u ≡ r]| + |Σ Z [u ≡ r mod 2^a]| + 3 · 2^n + 3 a M + 4 M` (`linear_mod3`),
and both sums are at most `√(M · Esrc n)`. -/

/-- Moving the shift onto the weight: for a weight of period `q` and `s + ρ` a multiple of `q`,
`Σ_{u<M} z(u + s) f(u)` is `Σ_{t<M} z(t) f(t + ρ)` up to `2 s`. -/
theorem shift_weight_close (c : Nat → Bool) {N M : Nat} (hM : M ≤ N) (f : Nat → Int) {q s ρ : Nat}
    (hper : ∀ t, f (t + q) = f t) (hf : ∀ t, -1 ≤ f t ∧ f t ≤ 1) (hdvd : ∃ m, s + ρ = m * q) :
    -(2 * s : Int) ≤ rsum M (fun u => zextOf c N ((u : Int) + ((s : Nat) : Int)) * f u)
        - rsum M (fun t => zOf c t * f (t + ρ)) ∧
      rsum M (fun u => zextOf c N ((u : Int) + ((s : Nat) : Int)) * f u)
        - rsum M (fun t => zOf c t * f (t + ρ)) ≤ 2 * s := by
  obtain ⟨m, hm⟩ := hdvd
  let g : Nat → Int := fun t => zextOf c N (t : Int) * f (t + ρ)
  have hg : ∀ t, -1 ≤ g t ∧ g t ≤ 1 := fun t => mul_bound (zextOf_bound _ _ _) (hf _)
  have e1 : rsum M (fun u => zextOf c N ((u : Int) + ((s : Nat) : Int)) * f u)
      = rsum M (fun u => g (u + s)) := by
    refine rsum_congr _ (fun u _ => ?_)
    simp only [g]
    have : f u = f (u + s + ρ) := by rw [Nat.add_assoc, hm, per_mul hper]
    rw [this]; push_cast; rfl
  have e2 : rsum M g = rsum M (fun t => zOf c t * f (t + ρ)) :=
    rsum_congr _ (fun t ht => by simp only [g]; rw [zextOf_of_lt c _ t (by omega)])
  rw [e1, ← e2]
  exact shift_close g hg M s

theorem pow_two_mod_three (j : Nat) : 2 ^ j % 3 = if j % 2 = 0 then 1 else 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ]
    by_cases h : j % 2 = 0
    · rw [ite_eq_left h] at ih; rw [ite_eq_right (by omega)]; omega
    · rw [ite_eq_right h] at ih; rw [ite_eq_left (by omega)]; omega

/-- The shift `2^j` moves a weight of period `3` by `2` (`j` even) or `1` (`j` odd). -/
def rho3 (j : Nat) : Nat := if j % 2 = 0 then 2 else 1

theorem rho3_dvd (j : Nat) : ∃ m, 2 ^ j + rho3 j = m * 3 := by
  have h := pow_two_mod_three j
  refine ⟨(2 ^ j + rho3 j) / 3, ?_⟩
  unfold rho3
  by_cases hj : j % 2 = 0
  · rw [ite_eq_left hj] at h ⊢; omega
  · rw [ite_eq_right hj] at h ⊢; omega

/-- Grouping the shifts `2^(a+i)`, `i < k`, by parity: `(k + 1)/2` of them move a weight of period
`3 · 2^a` by `2 · 2^a` and `k/2` by `2^a`, up to `2 · 2^a (2^k - 1)` in all. -/
theorem tail_mod3 (T : Nat → Int) (V1 V2 B : Int)
    (hT : ∀ i, -(2 * (B * 2 ^ i) : Int) ≤ T i - (if i % 2 = 0 then V2 else V1) ∧
      T i - (if i % 2 = 0 then V2 else V1) ≤ 2 * (B * 2 ^ i)) :
    ∀ k : Nat, -(2 * (B * (2 ^ k - 1)) : Int) ≤ rsum k T - ((k + 1) / 2 : Nat) * V2 - (k / 2 : Nat) * V1 ∧
      rsum k T - ((k + 1) / 2 : Nat) * V2 - (k / 2 : Nat) * V1 ≤ 2 * (B * (2 ^ k - 1))
  | 0 => by simp
  | k + 1 => by
    have ih := tail_mod3 T V1 V2 B hT k
    have h := hT k
    rw [rsum_succ]
    have e1 : B * ((2 : Int) ^ (k + 1) - 1) = B * (2 ^ k - 1) + B * 2 ^ k := by
      rw [Int.pow_succ]; grind
    rw [e1]
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk] at h
      have a1 : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
      have a2 : (k + 1) / 2 = k / 2 := by omega
      rw [a2] at ih
      rw [a1, a2]
      have e2 : (((k / 2 + 1 : Nat) : Int)) * V2 = ((k / 2 : Nat) : Int) * V2 + V2 := by push_cast; grind
      rw [e2]
      constructor <;> omega
    · rw [ite_eq_right hk] at h
      have a1 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
      have a2 : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [a1]
      rw [a2] at ih ⊢
      have e2 : (((k / 2 + 1 : Nat) : Int)) * V1 = ((k / 2 : Nat) : Int) * V1 + V1 := by push_cast; grind
      rw [e2]
      constructor <;> omega

/-- **The weighted shifted sums for a weight of period `3 · 2^a`**: with
`V ρ = Σ_{t<M} z(t) f(t + ρ)` and `L` the part of the shifts `2^j`, `j < a` (at most `a M`),
`|Σ_{u<M} Z(u) f(u) - V 0 - L - ⌊(n-a)/2⌋ V (2 · 2^a) - ⌊(n-1-a)/2⌋ V (2^a)| ≤ 2^n`,
for `a < n` and `M ≤ 2^n`. -/
theorem sum_ZOf_mul_close_mod3 (c : Nat → Bool) {n a M : Nat} (f : Nat → Int) (ha : a < n) (hM : M ≤ 2 ^ n)
    (hper : ∀ t, f (t + 3 * 2 ^ a) = f t) (hf : ∀ t, -1 ≤ f t ∧ f t ≤ 1) :
    ∃ L : Int, -((a : Int) * M) ≤ L ∧ L ≤ (a : Int) * M ∧
      -(2 ^ n : Int) ≤ rsum M (fun u => ZOf c (2 ^ n) n u * f u) - rsum M (fun t => zOf c t * f t) - L
        - (((n - a) / 2 : Nat) : Int) * rsum M (fun t => zOf c t * f (t + 2 * 2 ^ a))
        - (((n - 1 - a) / 2 : Nat) : Int) * rsum M (fun t => zOf c t * f (t + 2 ^ a)) ∧
      rsum M (fun u => ZOf c (2 ^ n) n u * f u) - rsum M (fun t => zOf c t * f t) - L
        - (((n - a) / 2 : Nat) : Int) * rsum M (fun t => zOf c t * f (t + 2 * 2 ^ a))
        - (((n - 1 - a) / 2 : Nat) : Int) * rsum M (fun t => zOf c t * f (t + 2 ^ a)) ≤ 2 ^ n := by
  let T : Nat → Int := fun j => rsum M (fun u => zextOf c (2 ^ n) ((u : Int) + ((2 ^ j : Nat) : Int)) * f u)
  refine ⟨rsum a T, ?_⟩
  have hlow : -((a : Int) * M) ≤ rsum a T ∧ rsum a T ≤ (a : Int) * M :=
    rsum_abs_le_mul a M (fun j _ =>
      rsum_abs_le M (f := fun u => zextOf c (2 ^ n) ((u : Int) + ((2 ^ j : Nat) : Int)) * f u)
        (fun u => mul_bound (zextOf_bound _ _ _) (hf u)))
  have hsum := sum_ZOf_mul c (2 ^ n) n M f
  have hP : rsum M (fun u => zextOf c (2 ^ n) u * f u) = rsum M (fun t => zOf c t * f t) :=
    rsum_congr _ (fun t ht => by rw [zextOf_of_lt c _ t (by omega)])
  have hT := tail_mod3 (fun i => T (a + i))
    (rsum M (fun t => zOf c t * f (t + 2 ^ a))) (rsum M (fun t => zOf c t * f (t + 2 * 2 ^ a))) (2 ^ a)
    (fun i => by
      have hd : ∃ m, 2 ^ (a + i) + 2 ^ a * rho3 i = m * (3 * 2 ^ a) := by
        obtain ⟨m, hm⟩ := rho3_dvd i
        refine ⟨m, ?_⟩
        rw [Nat.pow_add, ← Nat.mul_add, hm]
        grind
      have := shift_weight_close c hM f (q := 3 * 2 ^ a) (s := 2 ^ (a + i)) (ρ := 2 ^ a * rho3 i) hper hf hd
      have e : (2 : Int) * ((2 : Int) ^ a * 2 ^ i) = 2 * ((2 ^ (a + i) : Nat) : Int) := by
        push_cast; rw [Int.pow_add]
      unfold rho3 at this
      simp only [T]
      by_cases hi : i % 2 = 0
      · rw [ite_eq_left hi] at this ⊢
        rw [Nat.mul_comm (2 ^ a) 2] at this
        rw [e]; exact this
      · rw [ite_eq_right hi] at this ⊢
        rw [Nat.mul_one] at this
        rw [e]; exact this) (n - 1 - a)
  have hsplit : rsum (n - 1) T = rsum a T + rsum (n - 1 - a) (fun i => T (a + i)) := by
    rw [← rsum_split]; congr 1; omega
  change rsum M (fun u => ZOf c (2 ^ n) n u * f u) = rsum M (fun u => zextOf c (2 ^ n) u * f u)
    + rsum (n - 1) T at hsum
  rw [hsum, hP, hsplit]
  have e1 : (n - 1 - a + 1) / 2 = (n - a) / 2 := by congr 1; omega
  rw [e1] at hT
  have e2 : (2 : Int) ^ a * ((2 : Int) ^ (n - 1 - a) - 1) * 2 + 2 ^ (a + 1) = 2 ^ n := by
    have : (2 : Int) ^ n = 2 ^ a * 2 ^ (n - 1 - a) * 2 := by
      rw [← Int.pow_add, ← Int.pow_succ]; congr 1; omega
    rw [this, Int.pow_succ]; grind
  have hpos : (0 : Int) < 2 ^ (a + 1) := Int.pow_pos (by omega)
  refine ⟨hlow.1, hlow.2, ?_, ?_⟩ <;> omega

/-- CRT on one block: numbers below `3 p`, `p` prime to `3`, that agree mod `p` and mod `3` are equal. -/
theorem eq_of_mod_eq (p i r : Nat) (hp3 : p % 3 = 1 ∨ p % 3 = 2) (hi : i < 3 * p) (hr : r < 3 * p)
    (h1 : i % p = r % p) (h2 : i % 3 = r % 3) : i = r := by
  have hp : 0 < p := by omega
  have ei := Nat.div_add_mod i p
  have er := Nat.div_add_mod r p
  have hi3 : i / p < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hr3 : r / p < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
  have hw : i % p < p := Nat.mod_lt _ hp
  generalize i / p = u at ei hi3
  generalize r / p = v at er hr3
  generalize i % p = w at ei h1 hw
  generalize r % p = w' at er h1
  subst h1
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;> omega

/-- The three classes `r`, `r - p`, `r - 2p` mod `3 p` make up the class of `r` mod `p`. -/
theorem classInd_three_mul_sum (p r t : Nat) (hp3 : p % 3 = 1 ∨ p % 3 = 2) (hr : r < 3 * p) :
    classInd (3 * p) r t + classInd (3 * p) r (t + p) + classInd (3 * p) r (t + 2 * p)
      = classInd p (r % p) t := by
  have hp : 0 < p := by omega
  have hiff : ∀ x, x % (3 * p) = r ↔ (x % p = r % p ∧ x % 3 = r % 3) := by
    intro x
    have m1 : x % (3 * p) % p = x % p := Nat.mod_mod_of_dvd x ⟨3, by rw [Nat.mul_comm]⟩
    have m2 : x % (3 * p) % 3 = x % 3 := Nat.mod_mod_of_dvd x ⟨p, rfl⟩
    constructor
    · intro h; rw [← h, m1, m2]; exact ⟨rfl, rfl⟩
    · intro ⟨h1, h2⟩
      exact eq_of_mod_eq p _ r hp3 (Nat.mod_lt _ (by omega)) hr (by rw [m1, h1]) (by rw [m2, h2])
  have hm1 : (t + p) % p = t % p := Nat.add_mod_right t p
  have hm2 : (t + 2 * p) % p = t % p := Nat.add_mul_mod_self_right t 2 p
  unfold classInd
  simp only [hiff, hm1, hm2]
  by_cases h1 : t % p = r % p
  · simp only [h1, true_and]
    by_cases a0 : t % 3 = r % 3 <;> by_cases a1 : (t + p) % 3 = r % 3 <;>
      by_cases a2 : (t + 2 * p) % 3 = r % 3 <;> simp only [a0, a1, a2, ite_true, ite_false] <;> omega
  · simp [h1]

/-- The linear step for the classes mod `3 · 2^a`. -/
theorem linear_mod3 (n a Ne No N M Y Ya V0 V1 V2 L Da y b A : Int)
    (hNe : Ne + No + 1 + a = n) (hdel : Ne = No ∨ Ne = No + 1)
    (h3 : -N ≤ Y - V0 - L - Ne * V2 - No * V1 ∧ Y - V0 - L - Ne * V2 - No * V1 ≤ N)
    (hL : -(a * M) ≤ L ∧ L ≤ a * M)
    (hYa : -(a * M + N) ≤ Ya - (n - a) * Da ∧ Ya - (n - a) * Da ≤ a * M + N)
    (hD : V0 + V1 + V2 = Da) (hV2 : -M ≤ V2 ∧ V2 ≤ M) (hD1 : -M ≤ Da ∧ Da ≤ M)
    (hy : Y = y ∨ Y = -y) (hb : Ya = b ∨ Ya = -b) (hy0 : 0 ≤ y) (hb0 : 0 ≤ b)
    (hA : V0 = A ∨ V0 = -A) (hA0 : 0 ≤ A) :
    (n - a - 4) * A ≤ 2 * y + b + 3 * N + 3 * (a * M) + 4 * M := by
  have hid : 2 * ((No - 1) * V0) = 2 * (Y - V0 - L - Ne * V2 - No * V1) + 2 * L - 2 * Y + (n - a) * Da
      - (1 + (Ne - No)) * Da + 2 * ((Ne - No) * V2) := by
    subst hNe hD
    grind
  have hb2 : 2 * ((No - 1) * V0) ≤ 2 * y + b + 3 * N + 3 * (a * M) + 4 * M ∧
      -(2 * y + b + 3 * N + 3 * (a * M) + 4 * M) ≤ 2 * ((No - 1) * V0) := by
    rcases hdel with h | h
    · have e1 : (1 + (Ne - No)) * Da = Da := by rw [h]; grind
      have e2 : (Ne - No) * V2 = 0 := by rw [h]; grind
      rw [e1, e2] at hid
      constructor <;> omega
    · have e1 : (1 + (Ne - No)) * Da = 2 * Da := by rw [h]; grind
      have e2 : (Ne - No) * V2 = V2 := by rw [h]; grind
      rw [e1, e2] at hid
      constructor <;> omega
  have hle : (n - a - 4) * A ≤ 2 * ((No - 1) * A) := by
    have h1 : n - a - 4 ≤ 2 * (No - 1) := by omega
    have := Int.mul_le_mul_of_nonneg_right h1 hA0
    grind
  rcases hA with h | h
  · rw [h] at hb2; omega
  · rw [h, Int.mul_neg] at hb2; omega

/-- The final integer arithmetic for the classes mod `3 · 2^a`. -/
theorem arith_mod3 (K n a M N A y b E : Int) (hK : 1 ≤ K) (ha : 0 ≤ a)
    (hn : 2 * a + 6 + 14 * K + 4 * (a * K) ≤ n) (hM : 1 ≤ M) (hN : N < 2 * M)
    (hP : (n - a - 4) * A ≤ 2 * y + b + 3 * N + 3 * (a * M) + 4 * M)
    (hKA : M + 1 ≤ K * A) (hyE : y ^ 2 ≤ M * E) (hbE : b ^ 2 ≤ M * E)
    (hE : (6 * K) ^ 2 * E * 8 ≤ N * n ^ 2) : False := by
  have haK : 0 ≤ a * K := Int.mul_nonneg ha (by omega)
  generalize hX : (n - a - 4) * A - (10 * M + 3 * (a * M)) = X
  have hXQ : X ≤ 2 * y + b := by omega
  have h1 : (n - a - 4) * (M + 1) ≤ (n - a - 4) * (K * A) := Int.mul_le_mul_of_nonneg_left hKA (by omega)
  have e1 : K * X = (n - a - 4) * (K * A) - 10 * (K * M) - 3 * ((a * K) * M) := by rw [← hX]; grind
  have e2 : (n - a - 4) * (M + 1) = (n - a - 4) * M + (n - a - 4) := by grind
  have e3 : (n - a - 4 - 10 * K - 3 * (a * K)) * M = (n - a - 4) * M - 10 * (K * M) - 3 * ((a * K) * M) := by
    grind
  have h3 : (n - a - 4 - 10 * K - 3 * (a * K)) * M < K * X := by omega
  have h4 : 0 ≤ (n - a - 4 - 10 * K - 3 * (a * K)) * M := Int.mul_nonneg (by omega) (by omega)
  have hX0 : 0 < X := by
    have : K * 0 < K * X := by rw [Int.mul_zero]; omega
    exact Int.lt_of_mul_lt_mul_left this (by omega)
  have hXQ2 := Int.mul_self_le_mul_self (by omega) hXQ
  have hab : 2 * (y * b) ≤ y * y + b * b := by
    have := Int.sq_nonneg (y - b)
    grind
  have hQ : (2 * y + b) * (2 * y + b) ≤ 9 * (M * E) := by
    have e : (2 * y + b) * (2 * y + b) = 4 * (y * y) + 4 * (y * b) + b * b := by grind
    have ea : y ^ 2 = y * y := by grind
    have eb : b ^ 2 = b * b := by grind
    omega
  have hK2 : 0 ≤ K * K := Int.mul_nonneg (by omega) (by omega)
  have h5 : 16 * (K * K) * (X * X) ≤ 16 * (K * K) * (9 * (M * E)) :=
    Int.mul_le_mul_of_nonneg_left (Int.le_trans hXQ2 hQ) (by omega)
  have h6 : M * ((6 * K) ^ 2 * E * 8) ≤ M * (N * n ^ 2) := Int.mul_le_mul_of_nonneg_left hE (by omega)
  have hn0 : 0 < n := by omega
  have h7 : M * (N * n ^ 2) < M * (2 * M * n ^ 2) := by
    apply Int.mul_lt_mul_of_pos_left _ (by omega)
    apply Int.mul_lt_mul_of_pos_right hN
    exact Int.pow_pos hn0
  have h8 : M * n ≤ M * (4 * (n - a - 4 - 10 * K - 3 * (a * K))) := by
    apply Int.mul_le_mul_of_nonneg_left _ (by omega)
    omega
  have e5 : M * (4 * (n - a - 4 - 10 * K - 3 * (a * K))) = 4 * ((n - a - 4 - 10 * K - 3 * (a * K)) * M) := by
    grind
  have h9 : M * n < 4 * K * X := by
    have : 4 * K * X = 4 * (K * X) := by grind
    omega
  have hMn : 0 ≤ M * n := Int.mul_nonneg (by omega) (by omega)
  have h10 := Int.mul_self_lt_mul_self hMn h9
  grind

/-- **`SourceEnergySmallO` gives density `1/2` on every class mod `3 · 2^a`**, for any sequence. -/
theorem three_dyadic_densityHalf_of (c : Nat → Bool) (hSE : SourceEnergySmallOOf c) (a r : Nat)
    (hr : r < 3 * 2 ^ a) : DensityHalf (subseq c (3 * 2 ^ a) r) := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun T _ => by simp⟩
  have hp3 : 2 ^ a % 3 = 1 ∨ 2 ^ a % 3 = 2 := by
    have := pow_two_mod_three a
    split at this <;> omega
  have hpa : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hK : 0 < 6 * (3 * 2 ^ a * m) := by
    have := Nat.mul_pos (Nat.mul_pos (show 0 < 3 by decide) (Nat.two_pow_pos a)) hm
    omega
  obtain ⟨n0, hn0⟩ := hSE (6 * (3 * 2 ^ a * m)) hK
  refine ⟨2 ^ (n0 + 2 * a + 6 + 14 * (3 * 2 ^ a * m) + 4 * (a * (3 * 2 ^ a * m)) + 1) + 1, fun T hT => ?_⟩
  generalize hKdef : 3 * 2 ^ a * m = K at hK hn0 hT
  generalize hB : n0 + 2 * a + 6 + 14 * K + 4 * (a * K) + 1 = B at hT
  have hBpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hMT : T ≤ T * (3 * 2 ^ a) := Nat.le_mul_of_pos_right T (by omega)
  generalize hMdef : T * (3 * 2 ^ a) = M at hMT
  have hM1 : M - 1 ≠ 0 := by omega
  have hlo : 2 ^ (M - 1).log2 ≤ M - 1 := Nat.log2_self_le hM1
  have hhi : M - 1 < 2 ^ ((M - 1).log2 + 1) := Nat.lt_log2_self
  have hBn : B ≤ (M - 1).log2 := (Nat.le_log2 hM1).2 (by omega)
  generalize hn : (M - 1).log2 = n' at hlo hhi hBn
  have hpow : 2 ^ (n' + 1) = 2 * 2 ^ n' := by rw [Nat.pow_succ]; omega
  have hMn : M ≤ 2 ^ (n' + 1) := by omega
  have han : a < n' + 1 := by omega
  -- the class sum
  have hcs := class_sum c (3 * 2 ^ a) r T hr
  have hss := sum_subseq c (3 * 2 ^ a) r T
  rw [hMdef] at hcs
  -- the estimates at scale `n' + 1`
  obtain ⟨L, hL1, hL2, h3⟩ := sum_ZOf_mul_close_mod3 c (n := n' + 1) (a := a) (M := M)
    (classInd (3 * 2 ^ a) r) han hMn (classInd_per _ r) (classInd_bound _ r)
  have hY := sum_ZOf_mul_sq_le c (n := n' + 1) (M := M) (classInd (3 * 2 ^ a) r) hMn (classInd_bound _ r)
  have h0 := sum_ZOf_mul_close c (n := n' + 1) (a := a) (M := M) (classInd (2 ^ a) (r % 2 ^ a)) han hMn
    (classInd_per _ _) (classInd_bound _ _)
  have hY0 := sum_ZOf_mul_sq_le c (n := n' + 1) (M := M) (classInd (2 ^ a) (r % 2 ^ a)) hMn
    (classInd_bound _ _)
  have hE := hn0 (n' + 1) (by omega)
  -- the three classes mod `3 · 2^a` make up the class mod `2^a`
  have hD : rsum M (fun t => zOf c t * classInd (3 * 2 ^ a) r t)
      + rsum M (fun t => zOf c t * classInd (3 * 2 ^ a) r (t + 2 ^ a))
      + rsum M (fun t => zOf c t * classInd (3 * 2 ^ a) r (t + 2 * 2 ^ a))
      = rsum M (fun t => zOf c t * classInd (2 ^ a) (r % 2 ^ a) t) := by
    rw [← rsum_add, ← rsum_add]
    refine rsum_congr _ (fun t _ => ?_)
    rw [← classInd_three_mul_sum (2 ^ a) r t hp3 hr]
    grind
  have hV2 := rsum_abs_le M (f := fun t => zOf c t * classInd (3 * 2 ^ a) r (t + 2 * 2 ^ a))
    (fun t => mul_bound (zOf_bound _ _) (classInd_bound _ _ _))
  have hD1 := rsum_abs_le M (f := fun t => zOf c t * classInd (2 ^ a) (r % 2 ^ a) t)
    (fun t => mul_bound (zOf_bound _ _) (classInd_bound _ _ _))
  rw [hcs, hss] at h3 hD
  -- conclude by contradiction
  apply Nat.le_of_not_lt
  intro hlt
  generalize hA : (2 * (ones (subseq c (3 * 2 ^ a) r) T : Int) - (T : Int)).natAbs = A at hlt
  have hKA : M + 1 ≤ K * A := by
    have := Nat.mul_le_mul_left (3 * 2 ^ a) (show T + 1 ≤ m * A by omega)
    rw [← hKdef, ← hMdef]
    have e : 3 * 2 ^ a * (m * A) = 3 * 2 ^ a * m * A := (Nat.mul_assoc (3 * 2 ^ a) m A).symm
    have e2 : 3 * 2 ^ a * (T + 1) = T * (3 * 2 ^ a) + 3 * 2 ^ a := by rw [Nat.mul_add, Nat.mul_comm]; omega
    omega
  generalize hV0 : (T : Int) - 2 * (ones (subseq c (3 * 2 ^ a) r) T : Int) = V0 at h3 hD
  have hA' : V0.natAbs = A := by
    rw [← hA, ← hV0, ← Int.natAbs_neg]; congr 1; omega
  generalize rsum M (fun u => ZOf c (2 ^ (n' + 1)) (n' + 1) u * classInd (3 * 2 ^ a) r u) = Y at h3 hY
  generalize rsum M (fun u => ZOf c (2 ^ (n' + 1)) (n' + 1) u * classInd (2 ^ a) (r % 2 ^ a) u) = Ya at h0 hY0
  generalize rsum M (fun t => zOf c t * classInd (3 * 2 ^ a) r (t + 2 * 2 ^ a)) = V2 at h3 hD hV2
  generalize rsum M (fun t => zOf c t * classInd (3 * 2 ^ a) r (t + 2 ^ a)) = V1 at h3 hD
  generalize rsum M (fun t => zOf c t * classInd (2 ^ a) (r % 2 ^ a) t) = Da at h0 hD hD1
  generalize EsrcOf c (n' + 1) = E at hY hY0 hE
  have hNe : (n' + 1 - a) / 2 + (n' + 1 - 1 - a) / 2 + 1 + a = n' + 1 := by omega
  have hdel : (n' + 1 - a) / 2 = (n' + 1 - 1 - a) / 2 ∨ (n' + 1 - a) / 2 = (n' + 1 - 1 - a) / 2 + 1 := by
    omega
  generalize (n' + 1 - 1 - a) / 2 = No at hNe hdel h3
  generalize (n' + 1 - a) / 2 = Ne at hNe hdel h3
  have hcast : (((n' + 1 - a : Nat) : Int)) = ((n' + 1 : Nat) : Int) - (a : Int) := by omega
  rw [hcast] at h0
  have hYa := Int.natAbs_eq Y
  have hY0a := Int.natAbs_eq Ya
  have hV0a : V0 = (A : Int) ∨ V0 = -(A : Int) := by rw [← hA']; exact Int.natAbs_eq V0
  have hlin := linear_mod3 ((n' + 1 : Nat) : Int) (a : Int) (Ne : Int) (No : Int) ((2 : Int) ^ (n' + 1)) M Y Ya
    V0 V1 V2 L Da (Y.natAbs : Int) (Ya.natAbs : Int) (A : Int) (by omega) (by omega) h3 ⟨hL1, hL2⟩ h0 hD hV2 hD1
    hYa hY0a (by omega) (by omega) hV0a (by omega)
  have hsq : ∀ x : Int, ((x.natAbs : Int)) ^ 2 = x ^ 2 := fun x => by
    have : (x.natAbs : Int) = x ∨ (x.natAbs : Int) = -x := by omega
    rcases this with h | h
    · rw [h]
    · rw [h]; grind
  have hcK : ((a * K : Nat) : Int) = (a : Int) * (K : Int) := by push_cast; rfl
  refine arith_mod3 (K : Int) ((n' + 1 : Nat) : Int) (a : Int) M ((2 : Int) ^ (n' + 1)) (A : Int) (Y.natAbs : Int)
    (Ya.natAbs : Int) E (by omega) (by omega) (by omega) (by omega) ?_ hlin
    (by exact_mod_cast hKA) (by rw [hsq]; exact hY) (by rw [hsq]; exact hY0) ?_
  · have : ((2 ^ (n' + 1) : Nat) : Int) < 2 * (M : Int) := by omega
    push_cast at this; exact this
  · push_cast at hE ⊢; exact hE

/-- **Density `1/2` on every class mod `3`** (the case `a = 0`), for any sequence. -/
theorem mod3_densityHalf_of (c : Nat → Bool) (hSE : SourceEnergySmallOOf c) (r : Nat) (hr : r < 3) :
    DensityHalf (subseq c 3 r) := by
  have := three_dyadic_densityHalf_of c hSE 0 r (by simpa using hr)
  simpa using this


/-- **Density `1/2` on every class mod `3 · 2^a` of the center column**, under `SourceEnergySmallO`. -/
theorem three_dyadic_densityHalf (h : SourceEnergySmallO) (a r : Nat)
    (hr : r < 3 * 2 ^ a) : DensityHalf (subseq Rule30Prize.center (3 * 2 ^ a) r) :=
  three_dyadic_densityHalf_of Rule30Prize.center h a r hr

/-- **Density `1/2` on every class mod `3` of the center column**, under `SourceEnergySmallO`. -/
theorem mod3_densityHalf (h : SourceEnergySmallO) (r : Nat) (hr : r < 3) :
    DensityHalf (subseq Rule30Prize.center 3 r) :=
  mod3_densityHalf_of Rule30Prize.center h r hr

end SourceEnergyDyadic
end Rule30Open
