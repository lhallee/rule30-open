module

public import Rule30Open.Columns.BitGame

/-!
# The window beside a column whose rare value comes in gaps

Let column `k` read a rare value `v` now and then and `!v` in between. Keep the window of `K` cells right of it,
`k + 1, …, k + K`, with the cell beyond them free, as a set of windows: one number with a bit for each window, stepped
by rule30-open's bit-game image `post` on a one-phase block (`img`, `img_sound`). Along a gap of `!v` the set is
stepped once per step (`run`); a gap of `N` steps or more is merged into one class `N`, whose set is the set after `N`
steps closed under further steps of `!v` (`close`, `closed`), so one set holds the window after every longer gap
(`gapSet`, `gap_sound`).

The certificate is a recursion over consecutive gaps (`level`). Level `j + 1` holds, for each class `g` of a gap, the
set after a gap of class `g` from the union of the level-`j` sets of the classes `h` that a gap before it can have
when two consecutive gaps together hold at least `M` steps (`compat`, `union`). Along a chain of rare times whose
consecutive gaps obey that bound (`Chain`), the window at the last one lies in the level set of its gap's class
(`chain_sound`), and `check` asks the kernel whether the first window cell is then a fixed function `want` of the last
gap's class and of the time since (`final_sound`).

For a column that repeats a block with one or two rare values in a period `P`, every window of `P` steps holds one or
two of them, so any three consecutive rare times span at least `P` steps; chains of any length end shortly before
every late time (`chain_exists`), and moving a chain by `P` gives a chain (`Chain.shift`). With a check that needs
every pair of classes, column `k + 1` then repeats with period `P` (`first_repeats`); with the fit `compat M N`, it
repeats at the rare times of column `k` (`first_repeats_rare`). `SparseOnes` and `SparseZeros` apply this to the rare
values 1 and 0.

Carrying sets of windows across a chain of gaps whose consecutive pairs are bounded below is the method of
skryl/rule30 (`Rule30/CenterTwo.lean`) for four gaps between 1s; here it is written on the bit-game image, for either
rare value, with the gaps in classes and a closed top class.

The natural-language argument is `SparseGaps.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

namespace SparseGaps

open BitGame

/-! ### One step and runs of steps -/

/-- The image of a set of windows of `K` cells beside a column reading `c`: the bit-game image `post` on the block
`[c]` of one phase. -/
def img (K : Nat) (c : Bool) (X : Nat) : Nat := post [c] K X

/-- **One step**: a set that holds the window at time `t` has, in its image beside column `k`'s value at `t`, the
window at time `t + 1`. -/
theorem img_sound (init : Int → Bool) (k : Int) (t K : Nat) (hK : 1 ≤ K) (X : Nat)
    (hX : X.testBit (codeFrom init t (k + 1) K) = true) :
    (img K (evolve init t k) X).testBit (codeFrom init (t + 1) (k + 1) K) = true := by
  have hr := codeFrom_lt init t K (k + 1)
  have h := post_sound [evolve init t k] K hK X 0 (codeFrom init t (k + 1) K) (evolve init t (k + 1 + K))
    (Nat.succ_pos 0) hr (by rw [Nat.zero_mul, Nat.zero_add]; exact hX)
  have e1 : (0 + 1) % [evolve init t k].length * 2 ^ (K + 2) = 0 := by simp
  rw [e1, Nat.zero_add] at h
  have e2 : codeFrom init (t + 1) (k + 1) K =
      GameMask.move K (col [evolve init t k] 0) (evolve init t (k + 1 + K)) (codeFrom init t (k + 1) K) := by
    rw [codeFrom_succ, GameMask.move_eq, show k + 1 - 1 = k by omega]
    rfl
  rw [e2]
  exact h

/-- `n` steps of a set of windows beside a column reading `c` at each step. -/
def run (K : Nat) (c : Bool) : Nat → Nat → Nat
  | 0, X => X
  | n + 1, X => run K c n (img K c X)

/-- **A run**: while column `k` reads `c`, `n` steps of a set that holds the window hold the window `n` steps
later. -/
theorem run_sound (init : Int → Bool) (k : Int) (K : Nat) (hK : 1 ≤ K) (c : Bool) :
    ∀ (n t X : Nat), (∀ s, s < n → evolve init (t + s) k = c) →
      X.testBit (codeFrom init t (k + 1) K) = true → (run K c n X).testBit (codeFrom init (t + n) (k + 1) K) = true
  | 0, _, _, _, hX => hX
  | n + 1, t, X, hc, hX => by
    have h1 := img_sound init k t K hK X hX
    rw [show evolve init t k = c by have := hc 0 (by omega); rwa [Nat.add_zero] at this] at h1
    have := run_sound init k K hK c n (t + 1) (img K c X)
      (fun s hs => by rw [show t + 1 + s = t + (s + 1) by omega]; exact hc (s + 1) (by omega)) h1
    rwa [show t + 1 + n = t + (n + 1) by omega] at this

/-! ### Closed sets -/

/-- `S` holds its own image beside a column reading `c`. -/
def closed (K : Nat) (c : Bool) (S : Nat) : Bool := Nat.beq (Nat.lor S (img K c S)) S

theorem closed_spec {K : Nat} {c : Bool} {S : Nat} (h : closed K c S = true) (r : Nat)
    (hr : (img K c S).testBit r = true) : S.testBit r = true := by
  have e : S ||| img K c S = S := Nat.eq_of_beq_eq_true h
  rw [← e, Nat.testBit_or, hr, Bool.or_true]

/-- **A closed set keeps the window** while column `k` reads `c`. -/
theorem closed_stays (init : Int → Bool) (k : Int) (K : Nat) (hK : 1 ≤ K) (c : Bool) (S : Nat)
    (hS : closed K c S = true) :
    ∀ (n t : Nat), (∀ s, s < n → evolve init (t + s) k = c) →
      S.testBit (codeFrom init t (k + 1) K) = true → S.testBit (codeFrom init (t + n) (k + 1) K) = true
  | 0, _, _, h => h
  | n + 1, t, hc, h => by
    have h1 := img_sound init k t K hK S h
    rw [show evolve init t k = c by have := hc 0 (by omega); rwa [Nat.add_zero] at this] at h1
    have := closed_stays init k K hK c S hS n (t + 1)
      (fun s hs => by rw [show t + 1 + s = t + (s + 1) by omega]; exact hc (s + 1) (by omega)) (closed_spec hS _ h1)
    rwa [show t + 1 + n = t + (n + 1) by omega] at this

/-- The set `X` with its images added, for at most `fuel` rounds or until it holds its own image. -/
def close (K : Nat) (c : Bool) : Nat → Nat → Nat
  | 0, X => X
  | n + 1, X => cond (Nat.beq (Nat.lor X (img K c X)) X) X (close K c n (Nat.lor X (img K c X)))

theorem close_mem (K : Nat) (c : Bool) : ∀ (n X r : Nat), X.testBit r = true → (close K c n X).testBit r = true
  | 0, _, _, h => h
  | n + 1, X, r, h => by
    show (cond (Nat.beq (Nat.lor X (img K c X)) X) X (close K c n (Nat.lor X (img K c X)))).testBit r = true
    cases Nat.beq (Nat.lor X (img K c X)) X
    · exact close_mem K c n _ r (by show (X ||| img K c X).testBit r = true; rw [Nat.testBit_or, h, Bool.true_or])
    · exact h

/-! ### Gaps -/

/-- The windows at the next time column `k` reads `v`, after it reads `v` with its window in `Z` and then `!v` for `g`
steps. A class `g ≥ N` stands for every gap of `N` steps or more: the set after `N` steps, closed under steps of `!v`
within `fuel` rounds. -/
def gapSet (v : Bool) (K N fuel Z g : Nat) : Nat :=
  if g < N then run K (!v) g (img K v Z) else close K (!v) fuel (run K (!v) N (img K v Z))

/-- **A gap**: if column `k` reads `v` at `x` with its window in `Z`, and `!v` for the next `g` steps, the window at
`x + 1 + g` lies in the set of the class `min g N`, provided the set of class `N` is closed when `g ≥ N`. -/
theorem gap_sound (init : Int → Bool) (k : Int) (K : Nat) (hK : 1 ≤ K) (v : Bool) (N fuel Z x g : Nat)
    (hx : evolve init x k = v) (hmid : ∀ s, s < g → evolve init (x + 1 + s) k = !v)
    (hZ : Z.testBit (codeFrom init x (k + 1) K) = true)
    (hcl : N ≤ g → closed K (!v) (gapSet v K N fuel Z N) = true) :
    (gapSet v K N fuel Z (min g N)).testBit (codeFrom init (x + 1 + g) (k + 1) K) = true := by
  have h1 := img_sound init k x K hK Z hZ
  rw [hx] at h1
  by_cases hg : g < N
  · rw [Nat.min_eq_left (Nat.le_of_lt hg)]
    unfold gapSet
    rw [ite_eq_left hg]
    exact run_sound init k K hK (!v) g (x + 1) _ hmid h1
  · rw [Nat.min_eq_right (by omega)]
    have hcl' := hcl (by omega)
    unfold gapSet at hcl' ⊢
    rw [ite_eq_right (Nat.lt_irrefl N)] at hcl' ⊢
    have h2 := run_sound init k K hK (!v) N (x + 1) _ (fun s hs => hmid s (by omega)) h1
    have h3 := close_mem K (!v) fuel _ _ h2
    have := closed_stays init k K hK (!v) _ hcl' (g - N) (x + 1 + N)
      (fun s hs => by rw [show x + 1 + N + s = x + 1 + (N + s) by omega]; exact hmid (N + s) (by omega)) h3
    rwa [show x + 1 + N + (g - N) = x + 1 + g by omega] at this

/-! ### Levels -/

/-- The classes `h` and `g` of two consecutive gaps fit a bound `M` on their sum: some gaps of these classes have a
sum of at least `M`. -/
def compat (M N h g : Nat) : Bool := Nat.ble M (h + g) || Nat.beq h N || Nat.beq g N

theorem compat_of_sum {M N a b : Nat} (h : M ≤ a + b) : compat M N (min a N) (min b N) = true := by
  unfold compat
  by_cases ha : a < N
  · by_cases hb : b < N
    · rw [Nat.min_eq_left (Nat.le_of_lt ha), Nat.min_eq_left (Nat.le_of_lt hb)]
      simp [Nat.ble_eq, h]
    · rw [Nat.min_eq_right (show N ≤ b by omega)]
      simp
  · rw [Nat.min_eq_right (show N ≤ a by omega)]
    simp

theorem compat_top (M N g : Nat) : compat M N N g = true := by
  unfold compat; simp

/-- The union of the sets `W.getD h 0` over the classes `h ≤ N` that fit the class `g`. -/
def union (M N : Nat) (W : List Nat) (g : Nat) : Nat :=
  (List.range (N + 1)).foldr (fun h acc => cond (compat M N h g) (Nat.lor (W.getD h 0) acc) acc) 0

theorem foldr_mem (M N : Nat) (W : List Nat) (g r : Nat) : ∀ (l : List Nat) (h : Nat), h ∈ l →
    compat M N h g = true → (W.getD h 0).testBit r = true →
      (l.foldr (fun h acc => cond (compat M N h g) (Nat.lor (W.getD h 0) acc) acc) 0).testBit r = true
  | [], _, hm, _, _ => absurd hm (List.not_mem_nil)
  | a :: l, h, hm, hc, hW => by
    show (cond (compat M N a g) (Nat.lor (W.getD a 0) (l.foldr _ 0)) (l.foldr _ 0)).testBit r = true
    rcases List.mem_cons.mp hm with rfl | hl
    · rw [hc]
      show ((W.getD h 0) ||| _).testBit r = true
      rw [Nat.testBit_or, hW, Bool.true_or]
    · have ih := foldr_mem M N W g r l h hl hc hW
      cases compat M N a g
      · exact ih
      · show ((W.getD a 0) ||| _).testBit r = true
        rw [Nat.testBit_or, ih, Bool.or_true]

theorem union_mem {M N : Nat} {W : List Nat} {g h r : Nat} (hh : h ≤ N) (hc : compat M N h g = true)
    (hW : (W.getD h 0).testBit r = true) : (union M N W g).testBit r = true :=
  foldr_mem M N W g r _ h (List.mem_range.mpr (by omega)) hc hW

/-- The next level: for each class `g ≤ N`, the set after a gap of class `g` from the union of the sets of `W` at the
classes that fit `g`. -/
def nextLevel (v : Bool) (K M N fuel : Nat) (W : List Nat) : List Nat :=
  (List.range (N + 1)).map fun g => gapSet v K N fuel (union M N W g) g

/-- Level `j`: for each class `g ≤ N`, a set that holds the window at the `j`-th rare time of a chain whose last gap
has class `g`. Level 0 is every window. -/
def level (v : Bool) (K M N fuel : Nat) : Nat → List Nat
  | 0 => List.replicate (N + 1) (full 1 K)
  | j + 1 => nextLevel v K M N fuel (level v K M N fuel j)

theorem level_succ_getD (v : Bool) (K M N fuel j g : Nat) (hg : g ≤ N) :
    (level v K M N fuel (j + 1)).getD g 0 = gapSet v K N fuel (union M N (level v K M N fuel j) g) g := by
  show (nextLevel v K M N fuel (level v K M N fuel j)).getD g 0 = _
  unfold nextLevel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem level_zero_mem (v : Bool) (K M N fuel r : Nat) (hr : r < 2 ^ K) :
    ((level v K M N fuel 0).getD N 0).testBit r = true := by
  show ((List.replicate (N + 1) (full 1 K)).getD N 0).testBit r = true
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega)]
  show (full 1 K).testBit r = true
  rw [full_testBit]
  exact decide_eq_true (by
    have : 2 ^ K ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega)

/-! ### Chains of rare times -/

/-- Times `x 0 < x 1 < ⋯ < x L` at which column `k` reads `v`, with `!v` strictly between consecutive ones, and every
two consecutive gaps together at least `M` steps: `x (i + 2) - x i ≥ M + 2`. -/
structure Chain (init : Int → Bool) (k : Int) (v : Bool) (M L : Nat) (x : Nat → Nat) : Prop where
  rare : ∀ i, i ≤ L → evolve init (x i) k = v
  lt : ∀ i, i < L → x i < x (i + 1)
  mid : ∀ i, i < L → ∀ s, x i < s → s < x (i + 1) → evolve init s k = !v
  sum : ∀ i, i + 2 ≤ L → M + 2 ≤ x (i + 2) - x i

/-- The closure checks the levels need: the set of class `N` of each level `1, …, L` is closed. -/
def levelsClosed (v : Bool) (K M N fuel : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => levelsClosed v K M N fuel j && closed K (!v) ((level v K M N fuel (j + 1)).getD N 0)

theorem levelsClosed_spec {v : Bool} {K M N fuel : Nat} :
    ∀ {L : Nat}, levelsClosed v K M N fuel L = true → ∀ j, j < L →
      closed K (!v) ((level v K M N fuel (j + 1)).getD N 0) = true
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | L + 1, h, j, hj => by
    simp only [levelsClosed, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact levelsClosed_spec h.1 j hlt
    · exact heq ▸ h.2

/-- A gap of the chain as a run of steps: column `k` reads `!v` at `x + 1 + s` for `s < y - x - 1`. -/
theorem mid_run {init : Int → Bool} {k : Int} {v : Bool} {x y : Nat} (hxy : x < y)
    (hmid : ∀ s, x < s → s < y → evolve init s k = !v) : ∀ s, s < y - x - 1 → evolve init (x + 1 + s) k = !v :=
  fun s hs => hmid _ (by omega) (by omega)

/-- **Along a chain the window lies in the level sets**: at `x j` it lies in the set of level `j` at the class of the
gap that ends there. -/
theorem chain_sound (init : Int → Bool) (k : Int) (K : Nat) (hK : 1 ≤ K) (v : Bool) (M N fuel L : Nat)
    (hcl : levelsClosed v K M N fuel L = true) (x : Nat → Nat) (hx : Chain init k v M L x) :
    ∀ j, 1 ≤ j → j ≤ L →
      ((level v K M N fuel j).getD (min (x j - x (j - 1) - 1) N) 0).testBit (codeFrom init (x j) (k + 1) K) = true := by
  intro j hj1 hjL
  induction j with
  | zero => omega
  | succ j ih =>
    have hlt := hx.lt j (by omega)
    have hg : x (j + 1) = x j + 1 + (x (j + 1) - x j - 1) := by omega
    have hZ : (union M N (level v K M N fuel j) (min (x (j + 1) - x j - 1) N)).testBit
        (codeFrom init (x j) (k + 1) K) = true := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        exact union_mem (h := N) (Nat.le_refl N) (compat_top M N _)
          (level_zero_mem v K M N fuel _ (codeFrom_lt init _ K (k + 1)))
      · have hprev := ih (by omega) (by omega)
        have hs := hx.sum (j - 1) (by omega)
        rw [show j - 1 + 2 = j + 1 by omega] at hs
        have hlt' := hx.lt (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at hlt'
        exact union_mem (Nat.min_le_right _ _) (compat_of_sum (by omega)) hprev
    rw [level_succ_getD v K M N fuel j _ (Nat.min_le_right _ _), show j + 1 - 1 = j by omega]
    have := gap_sound init k K hK v N fuel _ (x j) (x (j + 1) - x j - 1) (hx.rare j (by omega))
      (mid_run hlt (hx.mid j (by omega))) hZ (fun hN => by
        have e := level_succ_getD v K M N fuel j N (Nat.le_refl N)
        rw [show min (x (j + 1) - x j - 1) N = N from Nat.min_eq_right hN, ← e]
        exact levelsClosed_spec hcl j (by omega))
    rwa [← hg] at this

/-! ### The first cell -/

/-- Every window of `X` has first cell `b`. -/
def firstIs (K : Nat) (b : Bool) (X : Nat) : Bool := Nat.beq (Nat.land X (cond b (nip 1 K 0) (ip 1 K 0))) 0

theorem firstIs_spec {K : Nat} {b : Bool} {X : Nat} (h : firstIs K b X = true) (r : Nat) (hr : r < 2 ^ K)
    (hX : X.testBit r = true) : r.testBit 0 = b := by
  have e : X &&& cond b (nip 1 K 0) (ip 1 K 0) = 0 := Nat.eq_of_beq_eq_true h
  have hr' : r < 1 * 2 ^ (K + 2) := by
    have : 2 ^ K ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have := congrArg (fun n => n.testBit r) e
  simp only [Nat.testBit_and, hX, Bool.true_and, Nat.zero_testBit] at this
  cases b
  · simp only [Bool.cond_false, ip_testBit 1 K 0 r (by omega), decide_eq_true hr', Bool.true_and] at this
    exact this
  · simp only [Bool.cond_true, nip_testBit 1 K 0 r (by omega), decide_eq_true hr', Bool.true_and,
      Bool.not_eq_false'] at this
    exact this

/-- **The check.** The class-`N` sets of levels `1, …, L` are closed; and for every class `h ≤ N` of the last gap of a
chain and every class `i ≤ N` of the number of `!v` steps since its last rare time with `need h i`, the windows have
first cell `want h i`, with the class-`N` set of each such run closed. -/
def check (v : Bool) (K M N fuel L : Nat) (need want : Nat → Nat → Bool) : Bool :=
  levelsClosed v K M N fuel L &&
    (List.range (N + 1)).all fun h =>
      closed K (!v) (gapSet v K N fuel ((level v K M N fuel L).getD h 0) N) &&
        (List.range (N + 1)).all fun i =>
          !need h i || firstIs K (want h i) (gapSet v K N fuel ((level v K M N fuel L).getD h 0) i)

/-- **The first cell after a chain.** If the check passes, `x` is a chain with `L ≥ 1` rare times after the first,
and column `k` reads `!v` strictly between `x L` and `t`, then cell `k + 1` at `t` is `want` of the class of the last
gap and the class of `t - x L - 1`, wherever `need` holds there. -/
theorem final_sound (init : Int → Bool) (k : Int) (K : Nat) (hK : 1 ≤ K) (v : Bool) (M N fuel L : Nat)
    (need want : Nat → Nat → Bool) (hc : check v K M N fuel L need want = true) (hL : 1 ≤ L) (x : Nat → Nat)
    (hx : Chain init k v M L x) (t : Nat) (ht : x L < t) (hmid : ∀ s, x L < s → s < t → evolve init s k = !v)
    (hneed : need (min (x L - x (L - 1) - 1) N) (min (t - x L - 1) N) = true) :
    evolve init t (k + 1) = want (min (x L - x (L - 1) - 1) N) (min (t - x L - 1) N) := by
  unfold check at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hlev, hall⟩ := hc
  have hh : min (x L - x (L - 1) - 1) N < N + 1 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
  have hi : min (t - x L - 1) N < N + 1 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
  obtain ⟨hclosed, hfirst⟩ := hall _ hh
  have hmem := chain_sound init k K hK v M N fuel L hlev x hx L hL (Nat.le_refl L)
  have hgap := gap_sound init k K hK v N fuel _ (x L) (t - x L - 1) (hx.rare L (Nat.le_refl L)) (mid_run ht hmid)
    hmem (fun _ => hclosed)
  rw [show x L + 1 + (t - x L - 1) = t by omega] at hgap
  have hf := hfirst _ hi
  rw [hneed, Bool.not_true, Bool.false_or] at hf
  have := firstIs_spec hf _ (codeFrom_lt init t K (k + 1)) hgap
  rw [testBit_codeFrom, decide_eq_true (by omega), Bool.true_and, show k + 1 + ((0 : Nat) : Int) = k + 1 by omega]
    at this
  exact this

/-! ### Columns that repeat -/

/-- The number of times among `x, …, x + n - 1` at which column `k` reads `v`. -/
def count (init : Int → Bool) (k : Int) (v : Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count init k v x n + if evolve init (x + n) k = v then 1 else 0

theorem count_add (init : Int → Bool) (k : Int) (v : Bool) (x m : Nat) :
    ∀ n, count init k v x (m + n) = count init k v x m + count init k v (x + m) n
  | 0 => rfl
  | n + 1 => by
    show count init k v x (m + n) + (if evolve init (x + (m + n)) k = v then 1 else 0) =
      count init k v x m + (count init k v (x + m) n + if evolve init (x + m + n) k = v then 1 else 0)
    rw [count_add init k v x m n, show x + (m + n) = x + m + n by omega, Nat.add_assoc]

theorem count_one (init : Int → Bool) (k : Int) (v : Bool) (x : Nat) :
    count init k v x 1 = if evolve init x k = v then 1 else 0 := by
  show 0 + (if evolve init (x + 0) k = v then 1 else 0) = _
  rw [Nat.zero_add, Nat.add_zero]

/-- The count over `[T, T + P)` is the count the headline theorems state, for `v = true`. -/
theorem countP_true (init : Int → Bool) (k : Int) (T : Nat) :
    ∀ P, (List.range P).countP (fun r => evolve init (T + r) k) = count init k true T P
  | 0 => rfl
  | P + 1 => by
    rw [List.range_succ, List.countP_append, countP_true init k T P]
    show _ = count init k true T P + if evolve init (T + P) k = true then 1 else 0
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]

/-- The same for `v = false`. -/
theorem countP_false (init : Int → Bool) (k : Int) (T : Nat) :
    ∀ P, (List.range P).countP (fun r => !evolve init (T + r) k) = count init k false T P
  | 0 => rfl
  | P + 1 => by
    rw [List.range_succ, List.countP_append, countP_false init k T P]
    show _ = count init k false T P + if evolve init (T + P) k = false then 1 else 0
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    cases evolve init (T + P) k <;> rfl

/-- A count of at least one has a time that reads `v`. -/
theorem count_pos (init : Int → Bool) (k : Int) (v : Bool) (x : Nat) :
    ∀ n, 1 ≤ count init k v x n → ∃ s, x ≤ s ∧ s < x + n ∧ evolve init s k = v
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | n + 1, h => by
    by_cases hv : evolve init (x + n) k = v
    · exact ⟨x + n, by omega, by omega, hv⟩
    · have h' : 1 ≤ count init k v x n := by
        have e : count init k v x (n + 1) = count init k v x n + if evolve init (x + n) k = v then 1 else 0 := rfl
        rw [e, ite_eq_right hv, Nat.add_zero] at h
        exact h
      obtain ⟨s, h1, h2, h3⟩ := count_pos init k v x n h'
      exact ⟨s, h1, by omega, h3⟩

/-- A time reading `v` adds one to every count over a range that holds it. -/
theorem count_split (init : Int → Bool) (k : Int) (v : Bool) (x n s : Nat) (h1 : x ≤ s) (h2 : s < x + n)
    (hv : evolve init s k = v) :
    count init k v x n = count init k v x (s - x) + 1 + count init k v (s + 1) (x + n - s - 1) := by
  have e1 := count_add init k v x (s - x) (1 + (x + n - s - 1))
  have e2 := count_add init k v (x + (s - x)) 1 (x + n - s - 1)
  rw [show s - x + (1 + (x + n - s - 1)) = n by omega] at e1
  rw [e1, e2, show x + (s - x) = s by omega, count_one, ite_eq_left hv, Nat.add_assoc]

/-- Three times that read `v` within a range count three. -/
theorem count_three (init : Int → Bool) (k : Int) (v : Bool) (x n a b c : Nat) (ha : x ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < x + n) (va : evolve init a k = v) (vb : evolve init b k = v) (vc : evolve init c k = v) :
    3 ≤ count init k v x n := by
  rw [count_split init k v x n a ha (by omega) va]
  rw [count_split init k v (a + 1) (x + n - a - 1) b (by omega) (by omega) vb]
  rw [count_split init k v (b + 1) (a + 1 + (x + n - a - 1) - b - 1) c (by omega) (by omega) vc]
  omega

theorem count_zero_of_ne (init : Int → Bool) (k : Int) (v : Bool) (x : Nat) :
    ∀ n, count init k v x n = 0 → ∀ s, x ≤ s → s < x + n → evolve init s k ≠ v := by
  intro n h s h1 h2 hv
  have := count_split init k v x n s h1 h2 hv
  omega

theorem eq_not_of_ne {a v : Bool} (h : a ≠ v) : a = !v := by
  cases a <;> cases v <;> simp_all

section Periodic

variable {init : Int → Bool} {k : Int} {T P : Nat}

theorem per_iter (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k) :
    ∀ q t, T ≤ t → evolve init (t + q * P) k = evolve init t k
  | 0, t, _ => by rw [Nat.zero_mul, Nat.add_zero]
  | q + 1, t, ht => by
    rw [Nat.succ_mul, ← Nat.add_assoc, hper (t + q * P) (by omega), per_iter hper q t ht]

/-- Every window of `P` steps from `T` on counts the same. -/
theorem count_window (v : Bool) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k) :
    ∀ d, count init k v (T + d) P = count init k v T P
  | 0 => rfl
  | d + 1 => by
    have e1 := count_add init k v (T + d) 1 P
    have e2 := count_add init k v (T + d) P 1
    rw [Nat.add_comm 1 P, count_one] at e1
    rw [count_one, hper (T + d) (by omega)] at e2
    have ih := count_window v hper d
    rw [show T + (d + 1) = T + d + 1 by omega]
    generalize (if evolve init (T + d) k = v then 1 else 0) = a at e1 e2
    omega

/-- A column that repeats reads every value it reads after `T` in every window of `P` steps from `T` on, if it reads
it in the first. -/
theorem rare_everywhere (v : Bool) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k)
    (hpos : 1 ≤ count init k v T P) : ∀ x, T ≤ x → ∃ s, x ≤ s ∧ s < x + P ∧ evolve init s k = v := by
  intro x hx
  have := count_window v hper (x - T)
  rw [show T + (x - T) = x by omega] at this
  exact count_pos init k v x P (by omega)

/-- A column that repeats and reads `v` at most twice in a period never reads it three times within `P` steps from
`T` on. -/
theorem rare_sparse (v : Bool) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k)
    (hfew : count init k v T P ≤ 2) : ∀ a b c, T ≤ a → a < b → b < c → c < a + P → evolve init a k = v →
      evolve init b k = v → evolve init c k = v → False := by
  intro a b c ha hab hbc hc va vb vc
  have h3 := count_three init k v a P a b c (Nat.le_refl a) hab hbc hc va vb vc
  have := count_window v hper (a - T)
  rw [show T + (a - T) = a by omega] at this
  omega

/-- A column that repeats and never reads `v` in its first period never reads it from `T` on. -/
theorem never_of_zero (v : Bool) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k) (hP : 0 < P)
    (h0 : count init k v T P = 0) : ∀ t, T ≤ t → evolve init t k = !v := by
  intro t ht
  have e : t = T + (t - T) % P + ((t - T) / P) * P := by
    have := Nat.mod_add_div (t - T) P
    rw [Nat.mul_comm] at this
    omega
  rw [e, per_iter hper _ _ (by omega)]
  exact eq_not_of_ne (count_zero_of_ne init k v T P h0 (T + (t - T) % P) (by omega)
    (by have := Nat.mod_lt (t - T) hP; omega))

end Periodic

/-! ### Chains before late times -/

/-- **The last rare time before `t`**: if column `k` reads `v` at some `s < t`, it reads `v` at a last time `e` before
`t`, and `!v` strictly between `e` and `t`. -/
theorem last_rare (init : Int → Bool) (k : Int) (v : Bool) : ∀ (t s : Nat), s < t → evolve init s k = v →
    ∃ e, s ≤ e ∧ e < t ∧ evolve init e k = v ∧ ∀ u, e < u → u < t → evolve init u k = !v
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | t + 1, s, hs, hv => by
    by_cases ht : evolve init t k = v
    · exact ⟨t, by omega, by omega, ht, fun u h1 h2 => absurd h2 (by omega)⟩
    · have hst : s < t := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
        · exact h
        · exact absurd (h ▸ hv) ht
      obtain ⟨e, h1, h2, h3, h4⟩ := last_rare init k v t s hst hv
      refine ⟨e, h1, by omega, h3, fun u hu1 hu2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu2 with h | h
      · exact h4 u hu1 h
      · subst h
        exact eq_not_of_ne ht

theorem Chain.mono {init : Int → Bool} {k : Int} {v : Bool} {M L : Nat} {x : Nat → Nat}
    (hx : Chain init k v M L x) : ∀ i, i ≤ L → x 0 ≤ x i
  | 0, _ => Nat.le_refl _
  | i + 1, hi => Nat.le_trans (Chain.mono hx i (by omega)) (Nat.le_of_lt (hx.lt i (by omega)))

/-- **Chains before every late time.** Let column `k` repeat with period `P ≥ M + 2` from `T` on, reading `v` in every
window of `P` steps but never three times within one. Then before every time `t ≥ T + (L + 1) P` ends a chain
`x 0 < ⋯ < x L` from `T` on, with `!v` strictly between `x L` and `t`. -/
theorem chain_exists {init : Int → Bool} {k : Int} {v : Bool} {M T P : Nat} (hMP : M + 2 ≤ P)
    (hone : ∀ x, T ≤ x → ∃ s, x ≤ s ∧ s < x + P ∧ evolve init s k = v)
    (htwo : ∀ a b c, T ≤ a → a < b → b < c → c < a + P → evolve init a k = v → evolve init b k = v →
      evolve init c k = v → False) :
    ∀ L t, T + (L + 1) * P ≤ t → ∃ x : Nat → Nat, Chain init k v M L x ∧ T ≤ x 0 ∧ x L < t ∧ t ≤ x L + P ∧
      ∀ s, x L < s → s < t → evolve init s k = !v := by
  intro L
  induction L with
  | zero =>
    intro t ht
    obtain ⟨s, hs1, hs2, hs3⟩ := hone (t - P) (by omega)
    obtain ⟨e, he1, he2, he3, he4⟩ := last_rare init k v t s (by omega) hs3
    refine ⟨fun _ => e, ⟨fun _ _ => he3, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (by omega)⟩, by show T ≤ e; omega, he2,
      by show t ≤ e + P; omega, he4⟩
  | succ L ih =>
    intro t ht
    rw [Nat.succ_mul] at ht
    obtain ⟨s, hs1, hs2, hs3⟩ := hone (t - P) (by omega)
    obtain ⟨e, he1, he2, he3, he4⟩ := last_rare init k v t s (by omega) hs3
    obtain ⟨y, hy, hy0, hyL, hyP, hymid⟩ := ih e (by omega)
    let x : Nat → Nat := fun i => if i = L + 1 then e else y i
    have hxi : ∀ i, i ≤ L → x i = y i := fun i hi => by
      show (if i = L + 1 then e else y i) = y i
      rw [ite_eq_right (by omega)]
    have hxL : x (L + 1) = e := by show (if L + 1 = L + 1 then e else y (L + 1)) = e; rw [ite_eq_left rfl]
    have hTy : ∀ i, i ≤ L → T ≤ y i := fun i hi => Nat.le_trans hy0 (hy.mono i hi)
    refine ⟨x, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi u h1 h2 => ?_, fun i hi => ?_⟩, ?_, ?_, ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hi with h | h
      · rw [hxi i (by omega)]; exact hy.rare i (by omega)
      · rw [h, hxL]; exact he3
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · rw [hxi i (by omega), hxi (i + 1) (by omega)]; exact hy.lt i h
      · rw [h, hxi L (Nat.le_refl L), hxL]; exact hyL
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · rw [hxi i (by omega)] at h1
        rw [hxi (i + 1) (by omega)] at h2
        exact hy.mid i h u h1 h2
      · subst h
        rw [hxi i (Nat.le_refl i)] at h1
        rw [hxL] at h2
        exact hymid u h1 h2
    · by_cases h : i + 2 = L + 1
      · have hi' : i + 1 = L := by omega
        rw [show i + 2 = L + 1 by omega, hxL, hxi i (by omega)]
        have hlt1 := hy.lt i (by omega)
        rw [hi'] at hlt1
        refine Nat.le_of_not_lt fun hlt => htwo (y i) (y L) e (hTy i (by omega)) hlt1 hyL ?_
          (hy.rare i (by omega)) (hy.rare L (Nat.le_refl L)) he3
        omega
      · rw [hxi (i + 2) (by omega), hxi i (by omega)]
        exact hy.sum i (by omega)
    · rw [hxi 0 (by omega)]; exact hy0
    · rw [hxL]; exact he2
    · rw [hxL]; omega
    · intro u h1 h2
      rw [hxL] at h1
      exact he4 u h1 h2

/-- **A chain moved by a period is a chain**, from `T` on. -/
theorem Chain.shift {init : Int → Bool} {k : Int} {v : Bool} {M L T P : Nat} {x : Nat → Nat}
    (hx : Chain init k v M L x) (hT : T ≤ x 0) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k) :
    Chain init k v M L (fun i => x i + P) where
  rare i hi := by
    show evolve init (x i + P) k = v
    rw [hper _ (Nat.le_trans hT (hx.mono i hi))]; exact hx.rare i hi
  lt i hi := by show x i + P < x (i + 1) + P; have := hx.lt i hi; omega
  mid i hi s h1 h2 := by
    have h1' : x i + P < s := h1
    have h2' : s < x (i + 1) + P := h2
    rw [show s = s - P + P by omega, hper _ (by have := hx.mono i (by omega); omega)]
    exact hx.mid i hi (s - P) (by omega) (by omega)
  sum i hi := by show M + 2 ≤ x (i + 2) + P - (x i + P); have := hx.sum i hi; omega

/-! ### The first cell repeats -/

/-- **The first cell repeats at every late time** when the check needs nothing: if column `k` repeats with period
`P ≥ M + 2` from `T` on, reads `v` in every window of `P` steps but never three times within one, and `check` passes
with `need` always true and `L ≥ 1` levels, then column `k + 1` repeats with period `P` from `T + (L + 1) P` on. -/
theorem first_repeats (init : Int → Bool) (k : Int) (K : Nat) (hK : 1 ≤ K) (v : Bool) (M N fuel L : Nat)
    (want : Nat → Nat → Bool) (hc : check v K M N fuel L (fun _ _ => true) want = true) (hL : 1 ≤ L) (T P : Nat)
    (hMP : M + 2 ≤ P) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k)
    (hone : ∀ x, T ≤ x → ∃ s, x ≤ s ∧ s < x + P ∧ evolve init s k = v)
    (htwo : ∀ a b c, T ≤ a → a < b → b < c → c < a + P → evolve init a k = v → evolve init b k = v →
      evolve init c k = v → False) :
    ∀ t, T + (L + 1) * P ≤ t → evolve init (t + P) (k + 1) = evolve init t (k + 1) := by
  intro t ht
  obtain ⟨x, hx, hx0, hxt, -, hmid⟩ := chain_exists (M := M) hMP hone htwo L t ht
  have h1 := final_sound init k K hK v M N fuel L _ want hc hL x hx t hxt hmid rfl
  have h2 := final_sound init k K hK v M N fuel L _ want hc hL _ (hx.shift hx0 hper) (t + P) (by
    show x L + P < t + P; omega) (fun s h1 h2 => by
      have h1' : x L + P < s := h1
      rw [show s = s - P + P by omega, hper _ (by have := hx.mono L (Nat.le_refl L); omega)]
      exact hmid (s - P) (by omega) (by omega)) rfl
  rw [h1, h2]
  show want (min (x L + P - (x (L - 1) + P) - 1) N) (min (t + P - (x L + P) - 1) N) =
    want (min (x L - x (L - 1) - 1) N) (min (t - x L - 1) N)
  have := hx.mono (L - 1) (by omega)
  rw [show x L + P - (x (L - 1) + P) = x L - x (L - 1) by omega, show t + P - (x L + P) = t - x L by omega]

/-- **The first cell repeats at every late rare time** when the check needs the classes to fit: as `first_repeats`,
with `need` the fit `compat M N`, at the times `t` at which column `k` reads `v`. -/
theorem first_repeats_rare (init : Int → Bool) (k : Int) (K : Nat) (hK : 1 ≤ K) (v : Bool) (M N fuel L : Nat)
    (want : Nat → Nat → Bool) (hc : check v K M N fuel L (compat M N) want = true) (hL : 1 ≤ L) (T P : Nat)
    (hMP : M + 2 ≤ P) (hper : ∀ t, T ≤ t → evolve init (t + P) k = evolve init t k)
    (hone : ∀ x, T ≤ x → ∃ s, x ≤ s ∧ s < x + P ∧ evolve init s k = v)
    (htwo : ∀ a b c, T ≤ a → a < b → b < c → c < a + P → evolve init a k = v → evolve init b k = v →
      evolve init c k = v → False) :
    ∀ t, T + (L + 1) * P ≤ t → evolve init t k = v → evolve init (t + P) (k + 1) = evolve init t (k + 1) := by
  intro t ht hv
  obtain ⟨x, hx, hx0, hxt, -, hmid⟩ := chain_exists (M := M) hMP hone htwo L t ht
  have hprev := hx.lt (L - 1) (by omega)
  rw [show L - 1 + 1 = L by omega] at hprev
  have hfar : x (L - 1) + P ≤ t := Nat.le_of_not_lt fun hlt =>
    htwo (x (L - 1)) (x L) t (Nat.le_trans hx0 (hx.mono _ (by omega))) hprev hxt hlt (hx.rare _ (by omega))
      (hx.rare L (Nat.le_refl L)) hv
  have hfit : compat M N (min (x L - x (L - 1) - 1) N) (min (t - x L - 1) N) = true :=
    compat_of_sum (by omega)
  have h1 := final_sound init k K hK v M N fuel L _ want hc hL x hx t hxt hmid hfit
  have e1 : x L + P - (x (L - 1) + P) = x L - x (L - 1) := by omega
  have e2 : t + P - (x L + P) = t - x L := by omega
  have h2 := final_sound init k K hK v M N fuel L _ want hc hL _ (hx.shift hx0 hper) (t + P) (by
    show x L + P < t + P; omega) (fun s h1 h2 => by
      have h1' : x L + P < s := h1
      rw [show s = s - P + P by omega, hper _ (by have := hx.mono L (Nat.le_refl L); omega)]
      exact hmid (s - P) (by omega) (by omega)) (by
      show compat M N (min (x L + P - (x (L - 1) + P) - 1) N) (min (t + P - (x L + P) - 1) N) = true
      rw [e1, e2]; exact hfit)
  rw [h1, h2]
  show want (min (x L + P - (x (L - 1) + P) - 1) N) (min (t + P - (x L + P) - 1) N) =
    want (min (x L - x (L - 1) - 1) N) (min (t - x L - 1) N)
  rw [e1, e2]

end SparseGaps

end Rule30Open
