module

/-!
# The kit's `NoMass 40 116`: the gap form of `Q01` for every start with at most forty black cells

The kit's main branch (`Rule30ZeroCoastBridge`, commit 319ab7f) reads a start `y` of the zero-boundary left half
through its trace, bit `0` of `y`, `F y`, `F (F y)`, …, and `SurvivesTo y H` says that its acceptor `accept`, a gate
whose age runs through `0, …, 4`, takes the first `H` symbols. `NoMass M H` says that no start with at most `M` black
cells survives to `H`; the kit proves `NoMass 0 2` and that `MassDiverges`, `NoMass M H` for some `H` at every `M`, is
equivalent to its open `Q01Gap`. The pinned kit has neither module, so `Rule30Open.ZeroCoastKit` restates the
definitions verbatim from that commit.

* **`noMass_forty : NoMass 40 116`.** No start with at most forty black cells, at any depths, survives to `116`.
* **`noMass_forty_sharp : ¬ NoMass 40 115`.** A start with forty black cells survives to `115`.
* **One pass.** `gapLen n y` runs the acceptor along the trace once and counts the symbols it takes before it first
  rejects one; `survivesTo_iff_le` proves `SurvivesTo y m ↔ m ≤ gapLen n y` for `m ≤ n + 1`.
* **The light cone.** Symbol `t` of the trace reads bits `0, …, t` of the start (`trace_eq_of_agree`). So a start
  whose highest black cell lies beyond the index at which the rest of it is rejected is rejected there too, and the
  starts with at most `M` black cells that matter form a finite tree (`tree`): the children of a node `y`, whose black
  cells lie below bit `nextB`, are `y + 2 ^ b` for `nextB ≤ b ≤ gapLen 115 y`. `tree_sound` proves that a passing
  tree covers every start, and the kernel checks the tree.
* **The cut.** The tree has 14,436 nodes, so `treeCut` stops at the roots listed in `cutRoots`, whose subtrees are
  checked one by one (`cut_<i>`); `tree_of_treeCut` joins them.

The data is printed by `python -m computations.gap_mass --lean`.

The natural-language argument is `GapMass.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace ZeroCoastKit

/-! ### The kit's definitions (kit main `Rule30ZeroBoundary.IntegerForm.F` and `Rule30ZeroCoastBridge`, verbatim) -/

def F (Y : Nat) : Nat := (Y >>> 1) ^^^ (Y ||| (Y <<< 1))

def trace : Nat → Nat → List Bool
  | _, 0 => []
  | y, H + 1 => y.testBit 0 :: trace (F y) H

def gateNext (a : Nat) (g : Bool) : Option Nat :=
  match a, g with
  | 0, false => some 1
  | 1, false => some 2
  | 2, false => some 3
  | 2, true  => some 0
  | 3, false => some 4
  | 4, true  => some 0
  | _, _     => none

def acceptRest : Bool → Nat → List Bool → Bool
  | _, _, [] => true
  | true, a, b :: rest => b && acceptRest false a rest
  | false, a, b :: rest =>
    match gateNext a (!b) with
    | none => false
    | some a' => acceptRest true a' rest

def accept : List Bool → Bool
  | [] => true
  | b :: rest => (!b) && acceptRest true 0 rest

def SurvivesTo (y H : Nat) : Prop :=
  accept (trace y H) = true

instance (y H : Nat) : Decidable (SurvivesTo y H) :=
  inferInstanceAs (Decidable (accept (trace y H) = true))

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + popcountAux fuel (n / 2)

def popcount (n : Nat) : Nat :=
  popcountAux n n

def NoMass (M H : Nat) : Prop :=
  ∀ y : Nat, popcount y ≤ M → ¬ SurvivesTo y H

def MassDiverges : Prop :=
  ∀ M : Nat, ∃ H : Nat, NoMass M H

end ZeroCoastKit

namespace GapMass

open ZeroCoastKit

/-! ### The acceptor in one pass -/

/-- `gapRest n flag a y`: how many of the first `n` symbols of the trace of `y` the acceptor takes from the state
`(flag, a)` before it first rejects one, or `n`. -/
def gapRest : Nat → Bool → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, true, a, y => if y.testBit 0 then gapRest n false a (F y) + 1 else 0
  | n + 1, false, a, y =>
    match gateNext a (!(y.testBit 0)) with
    | none => 0
    | some a' => gapRest n true a' (F y) + 1

theorem gapRest_spec : ∀ n flag a y m, m ≤ n →
    acceptRest flag a (trace y m) = decide (m ≤ gapRest n flag a y) := by
  intro n
  induction n with
  | zero =>
    intro flag a y m hm
    obtain rfl : m = 0 := by omega
    cases flag <;> simp [trace, acceptRest]
  | succ n ih =>
    intro flag a y m hm
    cases m with
    | zero => cases flag <;> simp [trace, acceptRest]
    | succ m =>
      cases flag with
      | true =>
        cases hb : y.testBit 0 with
        | true => simp [trace, acceptRest, gapRest, hb, ih false a (F y) m (by omega)]
        | false => simp [trace, acceptRest, gapRest, hb]
      | false =>
        simp only [trace, acceptRest, gapRest]
        have hcase : gateNext a (!y.testBit 0) = none ∨ ∃ a', gateNext a (!y.testBit 0) = some a' := by
          cases gateNext a (!y.testBit 0) <;> simp
        rcases hcase with hg | ⟨a', hg⟩
        · simp only [hg]; simp
        · simp only [hg]; simp [ih true a' (F y) m (by omega)]

/-- `gapLen n y`: how many of the first `n + 1` symbols of the trace of `y` the kit's `accept` takes before it first
rejects one, or `n + 1`. -/
def gapLen (n y : Nat) : Nat := if y.testBit 0 then 0 else gapRest n true 0 (F y) + 1

theorem survivesTo_iff_le (n y m : Nat) (hm : m ≤ n + 1) : SurvivesTo y m ↔ m ≤ gapLen n y := by
  unfold SurvivesTo
  cases m with
  | zero => simp [trace, accept]
  | succ m =>
    cases hb : y.testBit 0 with
    | true => simp [trace, accept, gapLen, hb]
    | false => simp [trace, accept, gapLen, hb, gapRest_spec n true 0 (F y) m (by omega)]

/-! ### The light cone -/

theorem testBit_F_of_agree {y z n : Nat} (h : ∀ k, k < n + 1 → z.testBit k = y.testBit k) :
    ∀ k, k < n → (F z).testBit k = (F y).testBit k := by
  intro k hk
  simp only [F, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  rw [h (1 + k) (by omega), h k (by omega), h (k - 1) (by omega)]

theorem trace_eq_of_agree : ∀ n (y z : Nat), (∀ k, k < n → z.testBit k = y.testBit k) →
    trace z n = trace y n := by
  intro n
  induction n with
  | zero => intro y z _; rfl
  | succ n ih =>
    intro y z h
    simp only [trace]
    rw [h 0 (by omega), ih (F y) (F z) (testBit_F_of_agree h)]

/-- A start that agrees with `y` at the bits `0, …, gapLen (H - 1) y` does not survive to `H` when `y` does not. -/
theorem dies_of_agree {H y z : Nat} (hd : gapLen (H - 1) y < H)
    (h : ∀ k, k ≤ gapLen (H - 1) y → z.testBit k = y.testBit k) : ¬ SurvivesTo z H := by
  intro hz
  have hzH : H ≤ gapLen (H - 1) z := (survivesTo_iff_le (H - 1) z H (by omega)).1 hz
  have hz' : SurvivesTo z (gapLen (H - 1) y + 1) :=
    (survivesTo_iff_le (H - 1) z _ (by omega)).2 (by omega)
  unfold SurvivesTo at hz'
  rw [trace_eq_of_agree _ y z (fun k hk => h k (by omega))] at hz'
  have := (survivesTo_iff_le (H - 1) y _ (by omega)).1 hz'
  omega

/-! ### Bits -/

theorem testBit_high {y n k : Nat} (hy : y < 2 ^ n) (hk : n ≤ k) : y.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hk))

theorem testBit_add_low {y b k : Nat} (hk : k < b) : (y + 2 ^ b).testBit k = y.testBit k := by
  rw [Nat.add_comm]
  exact Nat.testBit_two_pow_add_gt hk y

theorem testBit_add_top {y b : Nat} (hy : y < 2 ^ b) : (y + 2 ^ b).testBit b = true := by
  rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hy]
  rfl

/-! ### Lists of positions -/

/-- The largest entry of a list of positions, `0` for the empty list. -/
def listMax (l : List Nat) : Nat := l.foldr max 0

theorem le_listMax : ∀ {l : List Nat} {k : Nat}, k ∈ l → k ≤ listMax l
  | a :: l, k, h => by
    simp only [listMax, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax h) (Nat.le_max_right _ _)

/-- The least set bit at or above `a`, once some bit in `[a, a + n)` is set. -/
theorem exists_least (z a : Nat) : ∀ n, (∃ k, a ≤ k ∧ k < a + n ∧ z.testBit k = true) →
    ∃ k, a ≤ k ∧ z.testBit k = true ∧ ∀ i, a ≤ i → i < k → z.testBit i = false := by
  intro n
  induction n with
  | zero => rintro ⟨k, h1, h2, _⟩; omega
  | succ n ih =>
    rintro ⟨k, h1, h2, h3⟩
    by_cases hlow : ∃ k, a ≤ k ∧ k < a + n ∧ z.testBit k = true
    · exact ih hlow
    · refine ⟨k, h1, h3, fun i hi1 hi2 => ?_⟩
      cases hzi : z.testBit i with
      | false => rfl
      | true => exact absurd ⟨i, hi1, by omega, hzi⟩ hlow

/-- The set bits of a number lie in a list as long as its `popcount`. -/
theorem exists_list_popcountAux : ∀ fuel n, n ≤ fuel →
    ∃ l : List Nat, l.length = popcountAux fuel n ∧ ∀ k, n.testBit k = true → k ∈ l := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    exact ⟨[], rfl, fun k hk => by simp at hk⟩
  | succ fuel ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      exact ⟨[], by simp [popcountAux], fun k hk => by simp at hk⟩
    · obtain ⟨l, hlen, hmem⟩ := ih (n / 2) (by omega)
      refine ⟨(if n % 2 = 1 then [0] else []) ++ l.map (· + 1), ?_, fun k hk => ?_⟩
      · simp only [popcountAux, h0, ite_false, List.length_append, List.length_map, hlen]
        split <;> simp_all <;> omega
      · cases k with
        | zero =>
          have h1 : n % 2 = 1 := by simpa [Nat.testBit_zero] using hk
          simp [h1]
        | succ k =>
          have hk' : (n / 2).testBit k = true := by
            rw [← hk, Nat.testBit_succ]
          exact List.mem_append_right _ (List.mem_map.2 ⟨k, hmem k hk', rfl⟩)

theorem exists_list_popcount (n : Nat) :
    ∃ l : List Nat, l.length = popcount n ∧ ∀ k, n.testBit k = true → k ∈ l :=
  exists_list_popcountAux n n (Nat.le_refl n)

/-! ### The tree -/

/-- `checkRange f start len`: `f b` for every `b` with `start ≤ b < start + len`. -/
def checkRange (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => f start && checkRange f (start + 1) len

theorem checkRange_mem {f : Nat → Bool} : ∀ {start len b : Nat}, checkRange f start len = true →
    start ≤ b → b < start + len → f b = true
  | _, 0, _, _, h1, h2 => by omega
  | start, len + 1, b, h, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hb : b = start
    · subst hb; exact h.1
    · exact checkRange_mem h.2 (by omega) (by omega)

theorem checkRange_imp {f g : Nat → Bool} (hfg : ∀ b, f b = true → g b = true) :
    ∀ {start len : Nat}, checkRange f start len = true → checkRange g start len = true
  | _, 0, _ => rfl
  | start, len + 1, h => by
    simp only [checkRange, Bool.and_eq_true] at h ⊢
    exact ⟨hfg _ h.1, checkRange_imp hfg h.2⟩

/-- **The tree.** A node is a start `y` with its black cells below bit `nextB` and room for `rem` more. It passes when
`y` does not survive to `H` and, if `rem > 0`, every child `y + 2 ^ b` with `nextB ≤ b ≤ gapLen (H - 1) y` passes. -/
def tree (H : Nat) : Nat → Nat → Nat → Bool
  | 0, y, _ => decide (gapLen (H - 1) y < H)
  | rem + 1, y, nextB =>
    decide (gapLen (H - 1) y < H) &&
      checkRange (fun b => tree H rem (y + 2 ^ b) (b + 1)) nextB (gapLen (H - 1) y + 1 - nextB)

/-- **Soundness of the tree.** If the node `(rem, y, nextB)` passes, no start that agrees with `y` below bit `nextB`
and has at most `rem` set bits from `nextB` on survives to `H`. -/
theorem tree_sound (H : Nat) : ∀ rem y nextB, tree H rem y nextB = true → y < 2 ^ nextB →
    ∀ (z : Nat) (l : List Nat), l.length ≤ rem →
    (∀ k, k < nextB → z.testBit k = y.testBit k) →
    (∀ k, nextB ≤ k → z.testBit k = true → k ∈ l) → ¬ SurvivesTo z H := by
  intro rem
  induction rem with
  | zero =>
    intro y nextB ht hy z l hl hagree hset
    have hd : gapLen (H - 1) y < H := by simpa [tree] using ht
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine dies_of_agree hd (fun k _ => ?_)
    by_cases hk : k < nextB
    · exact hagree k hk
    · cases hzk : z.testBit k with
      | false => exact (testBit_high hy (by omega)).symm
      | true => exact absurd (hset k (by omega) hzk) (by simp)
  | succ rem ih =>
    intro y nextB ht hy z l hl hagree hset
    simp only [tree, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hd, hrange⟩ := ht
    by_cases hsome : ∃ k, nextB ≤ k ∧ k < nextB + (listMax l + 1) ∧ z.testBit k = true
    · obtain ⟨b, hb, hzb, hleast⟩ := exists_least z nextB (listMax l + 1) hsome
      have hyb : y < 2 ^ b := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hb)
      by_cases hfar : gapLen (H - 1) y < b
      · refine dies_of_agree hd (fun k hk => ?_)
        by_cases hkn : k < nextB
        · exact hagree k hkn
        · rw [hleast k (by omega) (by omega), testBit_high hy (by omega)]
      · have hchild : tree H rem (y + 2 ^ b) (b + 1) = true :=
          checkRange_mem (f := fun b => tree H rem (y + 2 ^ b) (b + 1)) (b := b) hrange (by omega) (by omega)
        have hmem : b ∈ l := hset b hb hzb
        refine ih (y + 2 ^ b) (b + 1) hchild (by rw [Nat.pow_succ]; omega) z (l.erase b)
          (by rw [List.length_erase_of_mem hmem]; omega) (fun k hk => ?_) (fun k hk hzk => ?_)
        · by_cases hkn : k < nextB
          · rw [hagree k hkn, testBit_add_low (by omega)]
          · by_cases hkb : k = b
            · subst hkb; rw [hzb, testBit_add_top hyb]
            · rw [hleast k (by omega) (by omega), testBit_add_low (by omega), testBit_high hy (by omega)]
        · exact (List.mem_erase_of_ne (by omega)).2 (hset k (by omega) hzk)
    · refine dies_of_agree hd (fun k _ => ?_)
      by_cases hkn : k < nextB
      · exact hagree k hkn
      · cases hzk : z.testBit k with
        | false => exact (testBit_high hy (by omega)).symm
        | true =>
          exact absurd ⟨k, by omega, by have := le_listMax (hset k (by omega) hzk); omega, hzk⟩ hsome

/-- A passing tree from the empty start gives `NoMass`. -/
theorem noMass_of_tree {M H : Nat} (h : tree H M 0 0 = true) : NoMass M H := by
  intro z hz
  obtain ⟨l, hlen, hmem⟩ := exists_list_popcount z
  exact tree_sound H M 0 0 h (by decide) z l (by omega) (fun k hk => by omega) (fun k _ hk => hmem k hk)

/-! ### The cut -/

/-- `onList roots rem y nextB`: the node `(rem, y, nextB)` is one of `roots`. -/
def onList : List (Nat × Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | (r, z, n) :: rest, rem, y, nextB => (r == rem && z == y && n == nextB) || onList rest rem y nextB

theorem onList_mem : ∀ {roots : List (Nat × Nat × Nat)} {rem y nextB : Nat}, onList roots rem y nextB = true →
    (rem, y, nextB) ∈ roots
  | [], _, _, _, h => by simp [onList] at h
  | (r, z, n) :: rest, rem, y, nextB, h => by
    simp only [onList, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (onList_mem h)

/-- The tree with the subtrees at `roots` left out. -/
def treeCut (H : Nat) (roots : List (Nat × Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, y, _ => decide (gapLen (H - 1) y < H)
  | rem + 1, y, nextB =>
    onList roots (rem + 1) y nextB ||
      (decide (gapLen (H - 1) y < H) &&
        checkRange (fun b => treeCut H roots rem (y + 2 ^ b) (b + 1)) nextB (gapLen (H - 1) y + 1 - nextB))

/-- The cut tree and the trees at its roots make the whole tree. -/
theorem tree_of_treeCut (H : Nat) (roots : List (Nat × Nat × Nat))
    (hroots : ∀ p ∈ roots, tree H p.1 p.2.1 p.2.2 = true) :
    ∀ rem y nextB, treeCut H roots rem y nextB = true → tree H rem y nextB = true := by
  intro rem
  induction rem with
  | zero => intro y nextB h; simpa [treeCut, tree] using h
  | succ rem ih =>
    intro y nextB h
    simp only [treeCut, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hd, hr⟩
    · exact hroots _ (onList_mem h)
    · simp only [tree, Bool.and_eq_true]
      exact ⟨hd, checkRange_imp (fun b hb => ih _ _ hb) hr⟩

/-! ### The certificate -/

/-- The roots of the subtrees checked one by one (64 roots; the top has 48 nodes). -/
def cutRoots : List (Nat × Nat × Nat) := [(39, 1, 1), (37, 14, 4), (36, 54, 6), (35, 214, 8), (34, 854, 10), (34, 1366, 11), (34, 2390, 12), (34, 4438, 13), (34, 8534, 14), (34, 16726, 15), (28, 4161878, 22), (26, 31424854, 25), (26, 48202070, 26), (26, 81756502, 27), (26, 148865366, 28), (25, 819954006, 30), (25, 1356824918, 31), (25, 2430566742, 32), (25, 4578050390, 33), (25, 8873017686, 34), (25, 17462952278, 35), (25, 34642821462, 36), (25, 69002559830, 37), (25, 137722036566, 38), (26, 551518550, 30), (26, 1088389462, 31), (28, 10453334, 24), (33, 164182, 18), (31, 1868118, 21), (29, 15499606, 24), (29, 23888214, 25), (29, 40665430, 26), (26, 1013743958, 30), (26, 1550614870, 31), (25, 6919323990, 33), (24, 28394160470, 35), (23, 114293506390, 37), (23, 183012983126, 38), (29, 141328726, 28), (27, 1886159190, 31), (26, 7254868310, 33), (26, 11549835606, 34), (36, 150, 8), (35, 790, 10), (35, 1302, 11), (35, 2326, 12), (32, 61718, 16), (31, 225558, 18), (29, 1929494, 21), (26, 32338198, 25), (26, 49115414, 26), (31, 618774, 20), (31, 1143062, 21), (35, 8470, 14), (34, 49430, 16), (34, 82198, 17), (32, 934166, 20), (30, 7749910, 23), (28, 62275862, 26), (27, 230048022, 28), (26, 901136662, 30), (26, 1438007574, 31), (25, 6806716694, 33), (25, 11101683990, 34)]

theorem cut_0 : tree 116 39 1 1 = true := by
  decide +kernel

theorem cut_1 : tree 116 37 14 4 = true := by
  decide +kernel

theorem cut_2 : tree 116 36 54 6 = true := by
  decide +kernel

theorem cut_3 : tree 116 35 214 8 = true := by
  decide +kernel

theorem cut_4 : tree 116 34 854 10 = true := by
  decide +kernel

theorem cut_5 : tree 116 34 1366 11 = true := by
  decide +kernel

theorem cut_6 : tree 116 34 2390 12 = true := by
  decide +kernel

theorem cut_7 : tree 116 34 4438 13 = true := by
  decide +kernel

theorem cut_8 : tree 116 34 8534 14 = true := by
  decide +kernel

theorem cut_9 : tree 116 34 16726 15 = true := by
  decide +kernel

theorem cut_10 : tree 116 28 4161878 22 = true := by
  decide +kernel

theorem cut_11 : tree 116 26 31424854 25 = true := by
  decide +kernel

theorem cut_12 : tree 116 26 48202070 26 = true := by
  decide +kernel

theorem cut_13 : tree 116 26 81756502 27 = true := by
  decide +kernel

theorem cut_14 : tree 116 26 148865366 28 = true := by
  decide +kernel

theorem cut_15 : tree 116 25 819954006 30 = true := by
  decide +kernel

theorem cut_16 : tree 116 25 1356824918 31 = true := by
  decide +kernel

theorem cut_17 : tree 116 25 2430566742 32 = true := by
  decide +kernel

theorem cut_18 : tree 116 25 4578050390 33 = true := by
  decide +kernel

theorem cut_19 : tree 116 25 8873017686 34 = true := by
  decide +kernel

theorem cut_20 : tree 116 25 17462952278 35 = true := by
  decide +kernel

theorem cut_21 : tree 116 25 34642821462 36 = true := by
  decide +kernel

theorem cut_22 : tree 116 25 69002559830 37 = true := by
  decide +kernel

theorem cut_23 : tree 116 25 137722036566 38 = true := by
  decide +kernel

theorem cut_24 : tree 116 26 551518550 30 = true := by
  decide +kernel

theorem cut_25 : tree 116 26 1088389462 31 = true := by
  decide +kernel

theorem cut_26 : tree 116 28 10453334 24 = true := by
  decide +kernel

theorem cut_27 : tree 116 33 164182 18 = true := by
  decide +kernel

theorem cut_28 : tree 116 31 1868118 21 = true := by
  decide +kernel

theorem cut_29 : tree 116 29 15499606 24 = true := by
  decide +kernel

theorem cut_30 : tree 116 29 23888214 25 = true := by
  decide +kernel

theorem cut_31 : tree 116 29 40665430 26 = true := by
  decide +kernel

theorem cut_32 : tree 116 26 1013743958 30 = true := by
  decide +kernel

theorem cut_33 : tree 116 26 1550614870 31 = true := by
  decide +kernel

theorem cut_34 : tree 116 25 6919323990 33 = true := by
  decide +kernel

theorem cut_35 : tree 116 24 28394160470 35 = true := by
  decide +kernel

theorem cut_36 : tree 116 23 114293506390 37 = true := by
  decide +kernel

theorem cut_37 : tree 116 23 183012983126 38 = true := by
  decide +kernel

theorem cut_38 : tree 116 29 141328726 28 = true := by
  decide +kernel

theorem cut_39 : tree 116 27 1886159190 31 = true := by
  decide +kernel

theorem cut_40 : tree 116 26 7254868310 33 = true := by
  decide +kernel

theorem cut_41 : tree 116 26 11549835606 34 = true := by
  decide +kernel

theorem cut_42 : tree 116 36 150 8 = true := by
  decide +kernel

theorem cut_43 : tree 116 35 790 10 = true := by
  decide +kernel

theorem cut_44 : tree 116 35 1302 11 = true := by
  decide +kernel

theorem cut_45 : tree 116 35 2326 12 = true := by
  decide +kernel

theorem cut_46 : tree 116 32 61718 16 = true := by
  decide +kernel

theorem cut_47 : tree 116 31 225558 18 = true := by
  decide +kernel

theorem cut_48 : tree 116 29 1929494 21 = true := by
  decide +kernel

theorem cut_49 : tree 116 26 32338198 25 = true := by
  decide +kernel

theorem cut_50 : tree 116 26 49115414 26 = true := by
  decide +kernel

theorem cut_51 : tree 116 31 618774 20 = true := by
  decide +kernel

theorem cut_52 : tree 116 31 1143062 21 = true := by
  decide +kernel

theorem cut_53 : tree 116 35 8470 14 = true := by
  decide +kernel

theorem cut_54 : tree 116 34 49430 16 = true := by
  decide +kernel

theorem cut_55 : tree 116 34 82198 17 = true := by
  decide +kernel

theorem cut_56 : tree 116 32 934166 20 = true := by
  decide +kernel

theorem cut_57 : tree 116 30 7749910 23 = true := by
  decide +kernel

theorem cut_58 : tree 116 28 62275862 26 = true := by
  decide +kernel

theorem cut_59 : tree 116 27 230048022 28 = true := by
  decide +kernel

theorem cut_60 : tree 116 26 901136662 30 = true := by
  decide +kernel

theorem cut_61 : tree 116 26 1438007574 31 = true := by
  decide +kernel

theorem cut_62 : tree 116 25 6806716694 33 = true := by
  decide +kernel

theorem cut_63 : tree 116 25 11101683990 34 = true := by
  decide +kernel

theorem cut_top : treeCut 116 cutRoots 40 0 0 = true := by
  decide +kernel

theorem cut_roots : ∀ p ∈ cutRoots, tree 116 p.1 p.2.1 p.2.2 = true := by
  intro p hp
  simp only [cutRoots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2
  · exact cut_3
  · exact cut_4
  · exact cut_5
  · exact cut_6
  · exact cut_7
  · exact cut_8
  · exact cut_9
  · exact cut_10
  · exact cut_11
  · exact cut_12
  · exact cut_13
  · exact cut_14
  · exact cut_15
  · exact cut_16
  · exact cut_17
  · exact cut_18
  · exact cut_19
  · exact cut_20
  · exact cut_21
  · exact cut_22
  · exact cut_23
  · exact cut_24
  · exact cut_25
  · exact cut_26
  · exact cut_27
  · exact cut_28
  · exact cut_29
  · exact cut_30
  · exact cut_31
  · exact cut_32
  · exact cut_33
  · exact cut_34
  · exact cut_35
  · exact cut_36
  · exact cut_37
  · exact cut_38
  · exact cut_39
  · exact cut_40
  · exact cut_41
  · exact cut_42
  · exact cut_43
  · exact cut_44
  · exact cut_45
  · exact cut_46
  · exact cut_47
  · exact cut_48
  · exact cut_49
  · exact cut_50
  · exact cut_51
  · exact cut_52
  · exact cut_53
  · exact cut_54
  · exact cut_55
  · exact cut_56
  · exact cut_57
  · exact cut_58
  · exact cut_59
  · exact cut_60
  · exact cut_61
  · exact cut_62
  · exact cut_63

/-- **The tree passes.** -/
theorem tree_forty : tree 116 40 0 0 = true :=
  tree_of_treeCut 116 cutRoots cut_roots 40 0 0 cut_top

/-- **`NoMass 40 116`.** No start with at most 40 black cells, at any depths, survives to `116`. -/
theorem noMass_forty : NoMass 40 116 :=
  noMass_of_tree tree_forty

/-- No start with at most `M ≤ 40` black cells survives to `116`. -/
theorem noMass_le_forty {M : Nat} (hM : M ≤ 40) : NoMass M 116 :=
  fun y hy => noMass_forty y (Nat.le_trans hy hM)

/-! ### The bound is sharp -/

/-- A start with 40 black cells, at bits up to 107. -/
def sharpStart : Nat := 163541967751413117730116442489174

theorem sharp_popcount : popcount sharpStart ≤ 40 := by
  decide +kernel

theorem sharp_survives : SurvivesTo sharpStart 115 := by
  decide +kernel

/-- **The bound `116` is sharp**: a start with 40 black cells survives to `115`. -/
theorem noMass_forty_sharp : ¬ NoMass 40 115 :=
  fun h => h sharpStart sharp_popcount sharp_survives

end GapMass
end Rule30Open
