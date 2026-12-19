module

public import Rule30Open.Columns.ColumnOneBlocks
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton

/-!
# Beside 0001, the skeleton of column 1 is absorbing for every right half, and a lock on the skeleton alone excludes 0001

Take any rule-30 evolution `F` of the columns `p ≥ 0` (`Rule30Ether.IsR30`) whose column `0` repeats `0001` from a
time `T` on, and call `a_n = colOneVal F (4n)` the value of column `1` on block `n`, the times `4n` to `4n + 3`
(`ColumnOneBlocks`: column `1` reads `0^a 1^(4-a)` on each block, and consecutive values follow a graph of 13 edges).

* `skeleton_absorbing`: once a block with `T ≤ 4n` reads `0011` (`a_n = 2`), every later block reads `0011` or `0111`,
  and every `0111` block is followed by `0011`. The graph alone allows `1 → 3` and `1 → 4`; a `0111` block right after
  a `0011` block leaves columns `1` to `4` reading `0, 1, 1, 1` (`sk_A`), and that row forces the next block to be
  `0011` (`sk_B`).
* `skeleton_columns`: on every later block, with `b` the cell of column `1` at phase 1 and `b'` the same cell on the
  next block, column `2` reads `b, 1, ¬b, 0`; column `3` reads `1, 1, 0, ¬b'` and column `4` at phase 2 reads `b'` when
  `b = 0`, and column `3` reads `1, 0, 1, 1` and `b' = 0` when `b = 1`.
* `column_one_trichotomy`: from some block on, column `1` is in the skeleton, or reads `0001` on every block, or walks
  in the values `{0, 1, 4}` along the five edges `0 → 1, 0 → 4, 1 → 4, 4 → 0, 4 → 1`.
* `drv_skeleton_absorbing`: the first two for the kit's driven half `drv (wordAt w0001) x`, for every `x`.
* `SkelLock`: every finitely supported right half driven by `0001` whose column `1` shows a `0011` block has its free
  bit `b` eventually periodic, or some column `q ≥ 1` eventually periodic. `lock_imp_skelLock`: the kit's
  `Rule30Ether.Lock` for `0001` (restated as `KitLock`, since the pinned kit lacks it) implies `SkelLock`.
  `skelLock_iff_lit`: the hypothesis can equally be that column `1` reads `0 b 1 1` from some block on, with no two
  consecutive `b = 1`. `skelLock_excludes`, `center_not_0001_of_skelLock`: `SkelLock` excludes `0001` repeated as a
  tail of the center column, for every transient.

**Method.** The three checks read the light cone of columns `1` to `8` at a block start, as `ColumnOneBlocks` does, and
`checks_all` evaluates them on all `2^8` rows (`decide +kernel`). The rest is induction over blocks. The exclusion
follows the kit's `lock_excludes`: the kit's `skeleton_0001` and `no11_0001` put the true right half in the skeleton,
then a periodic `b` gives masked Jen its period at the white times of the center, and a periodic column gives Jen one.

The natural-language argument is `SkeletonLock.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open.SkeletonLock

open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen Ruliology.CellularAutomata.Rule30Ether
  Ruliology.CellularAutomata.Rule30StripCertificates

/-- Cell `q` (column `q + 1`) of the cone of the row `r` at step `k`. -/
def cq (r : List Bool) (k q : Nat) : Bool := (cobRows r k).getD q false

/-- A `0011` block followed by a `0111` block leaves `0, 1, 1, 1` in columns 1 to 4 at the start of the second. -/
def checkA (r : List Bool) : Bool :=
  !((cobCol1 r 0).count false == 2 && (cobCol1 r 4).count false == 1) ||
   (cq r 4 0 == false && cq r 4 1 == true && cq r 4 2 == true && cq r 4 3 == true)

/-- Columns 1 to 4 reading `0, 1, 1, 1` at a block start force the block `0111`, the next block `0011`,
column 2 `1100` and column 3 `1011` on the block. -/
def checkB (r : List Bool) : Bool :=
  !(r.getD 0 false == false && r.getD 1 false == true && r.getD 2 false == true && r.getD 3 false == true) ||
   ((cobCol1 r 0).count false == 1 && (cobCol1 r 4).count false == 2 &&
    cq r 0 1 == true && cq r 1 1 == true && cq r 2 1 == false && cq r 3 1 == false &&
    cq r 0 2 == true && cq r 1 2 == false && cq r 2 2 == true && cq r 3 2 == true)

/-- On a `0011` block, column 2 reads `0110`, column 3 reads `1, 1, 0, ¬b'` and column 4 at phase 2 reads `b'`,
where `b'` is column 1 at phase 1 of the next block. -/
def checkC (r : List Bool) : Bool :=
  !((cobCol1 r 0).count false == 2) ||
   (cq r 0 1 == false && cq r 1 1 == true && cq r 2 1 == true && cq r 3 1 == false &&
    cq r 0 2 == true && cq r 1 2 == true && cq r 2 2 == false && cq r 3 2 == !(cq r 5 0) &&
    cq r 2 3 == cq r 5 0)

/-- The three checks on every row of 8 cells (kernel evaluation, 256 rows). -/
theorem checks_all : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (checkA [b0, b1, b2, b3, b4, b5, b6, b7] && checkB [b0, b1, b2, b3, b4, b5, b6, b7] &&
      checkC [b0, b1, b2, b3, b4, b5, b6, b7]) = true := by
  decide +kernel

/-! ### Back to the evolution -/

section Cone

variable {F : Nat → Nat → Bool} (hF : IsR30 F) {t0 : Nat}
  (hd : ∀ k, k ≤ 6 → F (t0 + k) 0 = wordAt w0001 k)
include hF hd

omit hF hd in
theorem checks_F : checkA (rowOf F t0 0 8) = true ∧ checkB (rowOf F t0 0 8) = true ∧
    checkC (rowOf F t0 0 8) = true := by
  have h := checks_all (F t0 1) (F t0 2) (F t0 3) (F t0 4) (F t0 5) (F t0 6) (F t0 7) (F t0 8)
  rw [← cob_row8] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem cq_cell (k q : Nat) (hk : k ≤ 7) (hq : q + k < 8) :
    F (t0 + k) (q + 1) = cq (rowOf F t0 0 8) k q :=
  cob_cell hF hd (t0 + k) k (q + 1) q rfl rfl hk hq

/-- **A `0011` block followed by `0111`** leaves `0, 1, 1, 1` in columns 1 to 4 four steps later. -/
theorem sk_A (h2 : colOneVal F t0 = 2) (h1 : colOneVal F (t0 + 4) = 1) :
    F (t0 + 4) 1 = false ∧ F (t0 + 4) 2 = true ∧ F (t0 + 4) 3 = true ∧ F (t0 + 4) 4 = true := by
  have h := (checks_F (F := F) (t0 := t0)).1
  unfold colOneVal at h2 h1
  rw [colOneWord_cone0 hF hd] at h2
  rw [colOneWord_cone4 hF hd] at h1
  unfold checkA at h
  rw [h2, h1] at h
  simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cq_cell hF hd 4 0 (by omega) (by omega)]; exact e0
  · rw [cq_cell hF hd 4 1 (by omega) (by omega)]; exact e1
  · rw [cq_cell hF hd 4 2 (by omega) (by omega)]; exact e2
  · rw [cq_cell hF hd 4 3 (by omega) (by omega)]; exact e3

/-- **`0, 1, 1, 1` in columns 1 to 4 at a block start** force the block `0111`, then `0011`, with column 2
reading `1100` and column 3 reading `1011` on the block. -/
theorem sk_B (h : F t0 1 = false ∧ F t0 2 = true ∧ F t0 3 = true ∧ F t0 4 = true) :
    colOneVal F t0 = 1 ∧ colOneVal F (t0 + 4) = 2 ∧
    (F t0 2 = true ∧ F (t0 + 1) 2 = true ∧ F (t0 + 2) 2 = false ∧ F (t0 + 3) 2 = false) ∧
    (F t0 3 = true ∧ F (t0 + 1) 3 = false ∧ F (t0 + 2) 3 = true ∧ F (t0 + 3) 3 = true) := by
  have hB := (checks_F (F := F) (t0 := t0)).2.1
  have hr : rowOf F t0 0 8 = [F t0 1, F t0 2, F t0 3, F t0 4, F t0 5, F t0 6, F t0 7, F t0 8] := cob_row8 F t0
  have hpre : ((rowOf F t0 0 8).getD 0 false == false && (rowOf F t0 0 8).getD 1 false == true &&
      (rowOf F t0 0 8).getD 2 false == true && (rowOf F t0 0 8).getD 3 false == true) = true := by
    rw [hr]; simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  unfold checkB at hB
  rw [hpre] at hB
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨v0, v1⟩, a0⟩, a1⟩, a2⟩, a3⟩, b0⟩, b1⟩, b2⟩, b3⟩ := hB
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold colOneVal; rw [colOneWord_cone0 hF hd]; exact v0
  · unfold colOneVal; rw [colOneWord_cone4 hF hd]; exact v1
  · rw [show t0 = t0 + 0 by omega, cq_cell hF hd 0 1 (by omega) (by omega)]; exact a0
  · rw [cq_cell hF hd 1 1 (by omega) (by omega)]; exact a1
  · rw [cq_cell hF hd 2 1 (by omega) (by omega)]; exact a2
  · rw [cq_cell hF hd 3 1 (by omega) (by omega)]; exact a3
  · rw [show t0 = t0 + 0 by omega, cq_cell hF hd 0 2 (by omega) (by omega)]; exact b0
  · rw [cq_cell hF hd 1 2 (by omega) (by omega)]; exact b1
  · rw [cq_cell hF hd 2 2 (by omega) (by omega)]; exact b2
  · rw [cq_cell hF hd 3 2 (by omega) (by omega)]; exact b3

/-- **On a `0011` block** column 2 reads `0110`, column 3 reads `1, 1, 0, ¬b'` and column 4 at phase 2 reads `b'`,
with `b'` the cell of column 1 at phase 1 of the next block. -/
theorem sk_C (h2 : colOneVal F t0 = 2) :
    (F t0 2 = false ∧ F (t0 + 1) 2 = true ∧ F (t0 + 2) 2 = true ∧ F (t0 + 3) 2 = false) ∧
    (F t0 3 = true ∧ F (t0 + 1) 3 = true ∧ F (t0 + 2) 3 = false ∧ F (t0 + 3) 3 = !F (t0 + 5) 1) ∧
    F (t0 + 2) 4 = F (t0 + 5) 1 := by
  have hC := (checks_F (F := F) (t0 := t0)).2.2
  unfold colOneVal at h2
  rw [colOneWord_cone0 hF hd] at h2
  unfold checkC at hC
  rw [h2] at hC
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, b0⟩, b1⟩, b2⟩, b3⟩, c2⟩ := hC
  have e5 : F (t0 + 5) 1 = cq (rowOf F t0 0 8) 5 0 := cq_cell hF hd 5 0 (by omega) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show t0 = t0 + 0 by omega, cq_cell hF hd 0 1 (by omega) (by omega)]; exact a0
  · rw [cq_cell hF hd 1 1 (by omega) (by omega)]; exact a1
  · rw [cq_cell hF hd 2 1 (by omega) (by omega)]; exact a2
  · rw [cq_cell hF hd 3 1 (by omega) (by omega)]; exact a3
  · rw [show t0 = t0 + 0 by omega, cq_cell hF hd 0 2 (by omega) (by omega)]; exact b0
  · rw [cq_cell hF hd 1 2 (by omega) (by omega)]; exact b1
  · rw [cq_cell hF hd 2 2 (by omega) (by omega)]; exact b2
  · rw [cq_cell hF hd 3 2 (by omega) (by omega), e5]; exact b3
  · rw [cq_cell hF hd 2 3 (by omega) (by omega), e5]; exact c2

end Cone

/-! ### The skeleton is absorbing -/

/-- The edges of the graph out of `2` go to `1` or `2`. -/
theorem edge_from_two : ∀ e ∈ cobEdges, e.1 = 2 → e.2 = 1 ∨ e.2 = 2 := by decide

theorem cobWord_two : cobWord 2 = [false, false, true, true] := rfl
theorem cobWord_one : cobWord 1 = [false, true, true, true] := rfl

/-- The edges of the block graph inside `{0, 1, 4}`. -/
def walk014 : List (Nat × Nat) := [(0, 1), (0, 4), (1, 4), (4, 0), (4, 1)]

theorem edge_014 : ∀ e ∈ cobEdges, e.1 ≠ 2 → e.1 ≠ 3 → e.2 ≠ 2 → e.2 ≠ 3 → e ∈ walk014 := by decide

theorem edge_from_three : ∀ e ∈ cobEdges, e.1 = 3 → e.2 = 2 ∨ e.2 = 3 := by decide

section Absorbing

variable {F : Nat → Nat → Bool} (hF : IsR30 F) {T : Nat} (hc : ∀ t, T ≤ t → F t 0 = wordAt w0001 t)
include hF hc

/-- The invariant behind `skeleton_absorbing`: from a `0011` block on, every block is `0011`, or `0111` right after
a `0011`. -/
theorem absorbing_inv (n : Nat) (hn : T ≤ 4 * n) (h2 : colOneVal F (4 * n) = 2) :
    ∀ k, colOneVal F (4 * (n + k)) = 2 ∨
      (1 ≤ k ∧ colOneVal F (4 * (n + k) - 4) = 2 ∧ colOneVal F (4 * (n + k)) = 1) := by
  intro k
  induction k with
  | zero => left; simpa using h2
  | succ k ih =>
    have hd := cob_drive_shift hc (n + k) (by omega)
    rcases ih with h | ⟨hk, hp, h1⟩
    · have he := col_one_block_edge hF hd
      rcases edge_from_two _ he h with e | e
      · right
        refine ⟨by omega, ?_, ?_⟩
        · rw [show 4 * (n + (k + 1)) - 4 = 4 * (n + k) by omega]; exact h
        · rw [show 4 * (n + (k + 1)) = 4 * (n + k) + 4 by omega]; exact e
      · left; rw [show 4 * (n + (k + 1)) = 4 * (n + k) + 4 by omega]; exact e
    · have hdp := cob_drive_shift hc (n + k - 1) (by omega)
      have hpp : colOneVal F (4 * (n + k - 1)) = 2 := by
        rw [show 4 * (n + k - 1) = 4 * (n + k) - 4 by omega]; exact hp
      have h1' : colOneVal F (4 * (n + k - 1) + 4) = 1 := by
        rw [show 4 * (n + k - 1) + 4 = 4 * (n + k) by omega]; exact h1
      have hA := sk_A hF hdp hpp h1'
      rw [show 4 * (n + k - 1) + 4 = 4 * (n + k) by omega] at hA
      have hB := sk_B hF hd hA
      left
      rw [show 4 * (n + (k + 1)) = 4 * (n + k) + 4 by omega]; exact hB.2.1

/-- **The skeleton is absorbing.** Once column 1 shows a `0011` block (at a block `n` with `T ≤ 4n`), every later
block is `0011` or `0111`, and every `0111` block is followed by `0011`. -/
theorem skeleton_absorbing (n : Nat) (hn : T ≤ 4 * n) (h2 : colOneVal F (4 * n) = 2) :
    ∀ m, n ≤ m → (colOneVal F (4 * m) = 1 ∨ colOneVal F (4 * m) = 2) ∧
      (colOneVal F (4 * m) = 1 → colOneVal F (4 * m + 4) = 2) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  rcases absorbing_inv hF hc n hn h2 k with h | ⟨hk, hp, h1⟩
  · exact ⟨Or.inr h, fun h' => absurd (h.symm.trans h') (by decide)⟩
  · refine ⟨Or.inl h1, fun _ => ?_⟩
    have hd := cob_drive_shift hc (n + k) (by omega)
    have hdp := cob_drive_shift hc (n + k - 1) (by omega)
    have hpp : colOneVal F (4 * (n + k - 1)) = 2 := by
      rw [show 4 * (n + k - 1) = 4 * (n + k) - 4 by omega]; exact hp
    have h1' : colOneVal F (4 * (n + k - 1) + 4) = 1 := by
      rw [show 4 * (n + k - 1) + 4 = 4 * (n + k) by omega]; exact h1
    have hA := sk_A hF hdp hpp h1'
    rw [show 4 * (n + k - 1) + 4 = 4 * (n + k) by omega] at hA
    exact (sk_B hF hd hA).2.1

/-- **Columns 1 to 4 in the skeleton.** From a `0011` block on, with `b = F (4m + 1) 1`: column 1 reads
`0, b, 1, 1`; column 2 reads `b, 1, ¬b, 0`; if `b = 0`, column 3 reads `1, 1, 0, ¬b'` and column 4 at phase 2 reads
`b'`, with `b' = F (4m + 5) 1`; if `b = 1`, column 3 reads `1, 0, 1, 1` and `b' = 0`. -/
theorem skeleton_columns (n : Nat) (hn : T ≤ 4 * n) (h2 : colOneVal F (4 * n) = 2) (m : Nat) (hm : n ≤ m) :
    colOneWord F (4 * m) = [false, F (4 * m + 1) 1, true, true] ∧
    (F (4 * m) 2 = F (4 * m + 1) 1 ∧ F (4 * m + 1) 2 = true ∧ F (4 * m + 2) 2 = !F (4 * m + 1) 1 ∧
      F (4 * m + 3) 2 = false) ∧
    (F (4 * m + 1) 1 = false →
      F (4 * m) 3 = true ∧ F (4 * m + 1) 3 = true ∧ F (4 * m + 2) 3 = false ∧
      F (4 * m + 3) 3 = !F (4 * m + 5) 1 ∧ F (4 * m + 2) 4 = F (4 * m + 5) 1) ∧
    (F (4 * m + 1) 1 = true →
      F (4 * m) 3 = true ∧ F (4 * m + 1) 3 = false ∧ F (4 * m + 2) 3 = true ∧ F (4 * m + 3) 3 = true ∧
      F (4 * m + 5) 1 = false) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  have hd := cob_drive_shift hc (n + k) (by omega)
  rcases absorbing_inv hF hc n hn h2 k with h | ⟨hk, hp, h1⟩
  · have hw := col_one_block_form hF hd
    rw [h, cobWord_two] at hw
    simp only [colOneWord, List.cons.injEq, and_true] at hw
    obtain ⟨w0, w1, w2, w3⟩ := hw
    obtain ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩, e4⟩ := sk_C hF hd h
    rw [show 4 * (n + k) + 5 = 4 * (n + k) + 4 + 1 by omega] at d3 e4 ⊢
    refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, fun _ => ⟨d0, d1, d2, d3, e4⟩, fun hb => ?_⟩
    · simp only [colOneWord, w0, w1, w2, w3]
    · rw [c0, w1]
    · exact c1
    · rw [c2, w1]; rfl
    · exact c3
    · rw [w1] at hb; exact absurd hb (by decide)
  · have hdp := cob_drive_shift hc (n + k - 1) (by omega)
    have hpp : colOneVal F (4 * (n + k - 1)) = 2 := by
      rw [show 4 * (n + k - 1) = 4 * (n + k) - 4 by omega]; exact hp
    have h1' : colOneVal F (4 * (n + k - 1) + 4) = 1 := by
      rw [show 4 * (n + k - 1) + 4 = 4 * (n + k) by omega]; exact h1
    have hA := sk_A hF hdp hpp h1'
    rw [show 4 * (n + k - 1) + 4 = 4 * (n + k) by omega] at hA
    obtain ⟨_, v1, ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩ := sk_B hF hd hA
    have hw := col_one_block_form hF hd
    rw [h1, cobWord_one] at hw
    simp only [colOneWord, List.cons.injEq, and_true] at hw
    obtain ⟨w0, w1, w2, w3⟩ := hw
    have hd4 := cob_drive_shift hc (n + k + 1) (by omega)
    have hw4 := col_one_block_form hF hd4
    rw [show 4 * (n + k + 1) = 4 * (n + k) + 4 by omega, v1, cobWord_two] at hw4
    simp only [colOneWord, List.cons.injEq, and_true] at hw4
    obtain ⟨_, x1, _, _⟩ := hw4
    refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, fun hb => ?_, fun _ => ⟨b0, b1, b2, b3, ?_⟩⟩
    · simp only [colOneWord, w0, w1, w2, w3]
    · rw [a0, w1]
    · exact a1
    · rw [a2, w1]; rfl
    · exact a3
    · rw [w1] at hb; exact absurd hb (by decide)
    · rw [show 4 * (n + k) + 5 = 4 * (n + k) + 4 + 1 by omega]; exact x1


/-- **Eventual trichotomy for every half driven by `0001`.** From some block on, column 1 is in the skeleton (blocks
`0011` and `0111`, every `0111` followed by `0011`), or reads `0001` on every block (value 3), or walks in `{0, 1, 4}`
along the five edges `0 → 1, 0 → 4, 1 → 4, 4 → 0, 4 → 1`. -/
theorem column_one_trichotomy :
    ∃ n0, T ≤ 4 * n0 ∧
      ((∀ m, n0 ≤ m → (colOneVal F (4 * m) = 1 ∨ colOneVal F (4 * m) = 2) ∧
          (colOneVal F (4 * m) = 1 → colOneVal F (4 * m + 4) = 2)) ∨
       (∀ m, n0 ≤ m → colOneVal F (4 * m) = 3) ∨
       (∀ m, n0 ≤ m → (colOneVal F (4 * m), colOneVal F (4 * m + 4)) ∈ walk014)) := by
  have hn1 : T ≤ 4 * ((T + 3) / 4) := by omega
  rcases Classical.em (∃ n, (T + 3) / 4 ≤ n ∧ colOneVal F (4 * n) = 2) with ⟨n, hn, h⟩ | h2
  · exact ⟨n, by omega, Or.inl (skeleton_absorbing hF hc n (by omega) h)⟩
  have n2 : ∀ n, (T + 3) / 4 ≤ n → colOneVal F (4 * n) ≠ 2 := fun n hn h => h2 ⟨n, hn, h⟩
  rcases Classical.em (∃ n, (T + 3) / 4 ≤ n ∧ colOneVal F (4 * n) = 3) with ⟨n, hn, h⟩ | h3
  · refine ⟨n, by omega, Or.inr (Or.inl ?_)⟩
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    clear hm
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have he := (column_one_blocks hF hc (n + k) (by omega)).2.1
      have ne2 := n2 (n + (k + 1)) (by omega)
      rw [show 4 * (n + (k + 1)) = 4 * (n + k) + 4 by omega] at ne2 ⊢
      rcases edge_from_three _ he ih with e | e
      · exact absurd e ne2
      · exact e
  have n3 : ∀ n, (T + 3) / 4 ≤ n → colOneVal F (4 * n) ≠ 3 := fun n hn h => h3 ⟨n, hn, h⟩
  refine ⟨(T + 3) / 4, hn1, Or.inr (Or.inr ?_)⟩
  intro m hm
  have he := (column_one_blocks hF hc m (by omega)).2.1
  have a2 := n2 (m + 1) (by omega)
  have a3 := n3 (m + 1) (by omega)
  rw [show 4 * (m + 1) = 4 * m + 4 by omega] at a2 a3
  exact edge_014 _ he (n2 m hm) (n3 m hm) a2 a3

end Absorbing

/-! ### For the kit's driven half -/

/-- **The skeleton is absorbing for every right half driven by `0001`**, finite or not. -/
theorem drv_skeleton_absorbing (x : Nat → Bool) (n : Nat)
    (h2 : colOneVal (drv (wordAt w0001) x) (4 * n) = 2) (m : Nat) (hm : n ≤ m) :
    let F := drv (wordAt w0001) x
    ((colOneVal F (4 * m) = 1 ∨ colOneVal F (4 * m) = 2) ∧
      (colOneVal F (4 * m) = 1 → colOneVal F (4 * m + 4) = 2)) ∧
    colOneWord F (4 * m) = [false, F (4 * m + 1) 1, true, true] ∧
    (F (4 * m) 2 = F (4 * m + 1) 1 ∧ F (4 * m + 1) 2 = true ∧ F (4 * m + 2) 2 = !F (4 * m + 1) 1 ∧
      F (4 * m + 3) 2 = false) ∧
    (F (4 * m + 1) 1 = false →
      F (4 * m) 3 = true ∧ F (4 * m + 1) 3 = true ∧ F (4 * m + 2) 3 = false ∧
      F (4 * m + 3) 3 = !F (4 * m + 5) 1 ∧ F (4 * m + 2) 4 = F (4 * m + 5) 1) ∧
    (F (4 * m + 1) 1 = true →
      F (4 * m) 3 = true ∧ F (4 * m + 1) 3 = false ∧ F (4 * m + 2) 3 = true ∧ F (4 * m + 3) 3 = true ∧
      F (4 * m + 5) 1 = false) :=
  ⟨skeleton_absorbing (drv_isR30 _ x) (drv_w0001_col0 x) n (Nat.zero_le _) h2 m hm,
    skeleton_columns (drv_isR30 _ x) (drv_w0001_col0 x) n (Nat.zero_le _) h2 m hm⟩

/-! ### A weaker sufficient condition than the kit's `Lock` -/

/-- The kit's `Rule30Ether.Lock`, which its main branch adds after the pinned commit, restated word for word: every
finitely supported right half driven by `w^∞` has column 1 eventually periodic at the white times of the driver, with a
period `4Q`, or some column `q ≥ 1` eventually periodic. -/
def KitLock (w : List Bool) : Prop :=
  ∀ (x : Nat → Bool) (n : Nat), (∀ p, n < p → x p = false) →
    (∃ N Q, 0 < Q ∧ ∀ t, N ≤ t → wordAt w t = false →
        drv (wordAt w) x (t + 4 * Q) 1 = drv (wordAt w) x t 1) ∨
    (∃ q, 1 ≤ q ∧ EventuallyPeriodic (fun t => drv (wordAt w) x t q))

/-- **SkelLock** for `0001`: every finitely supported right half driven by `0001` whose column 1 shows a `0011`
block has its free bits `b_k` (column 1 at phase 1 of block `k`) eventually periodic, or some column `q ≥ 1`
eventually periodic. -/
def SkelLock : Prop :=
  ∀ (x : Nat → Bool) (n : Nat), (∀ p, n < p → x p = false) →
    (∃ m, colOneVal (drv (wordAt w0001) x) (4 * m) = 2) →
    (∃ N Q, 0 < Q ∧ ∀ k, N ≤ k →
        drv (wordAt w0001) x (4 * (k + Q) + 1) 1 = drv (wordAt w0001) x (4 * k + 1) 1) ∨
    (∃ q, 1 ≤ q ∧ EventuallyPeriodic (fun t => drv (wordAt w0001) x t q))

/-- The literal form: column 1 reads `0 b_k 1 1` from some block on, with no two consecutive `b_k = 1`. -/
def SkelLockLit : Prop :=
  ∀ (x : Nat → Bool) (n : Nat), (∀ p, n < p → x p = false) →
    (∃ n0, ∀ k, n0 ≤ k →
      colOneWord (drv (wordAt w0001) x) (4 * k) = [false, drv (wordAt w0001) x (4 * k + 1) 1, true, true] ∧
      (drv (wordAt w0001) x (4 * k + 1) 1 = true → drv (wordAt w0001) x (4 * k + 5) 1 = false)) →
    (∃ N Q, 0 < Q ∧ ∀ k, N ≤ k →
        drv (wordAt w0001) x (4 * (k + Q) + 1) 1 = drv (wordAt w0001) x (4 * k + 1) 1) ∨
    (∃ q, 1 ≤ q ∧ EventuallyPeriodic (fun t => drv (wordAt w0001) x t q))

theorem colOneVal_of_word {F : Nat → Nat → Bool} {t : Nat} (h : colOneWord F t = [false, false, true, true]) :
    colOneVal F t = 2 := by
  unfold colOneVal; rw [h]; rfl

/-- The two hypotheses are the same: a `0011` block, or column 1 in the skeleton language from some block on. -/
theorem skelLock_iff_lit : SkelLock ↔ SkelLockLit := by
  constructor
  · intro hS x n hx ⟨n0, h0⟩
    refine hS x n hx ?_
    by_cases hb : drv (wordAt w0001) x (4 * n0 + 1) 1 = true
    · have hn := (h0 n0 (Nat.le_refl _)).2 hb
      have hw := (h0 (n0 + 1) (by omega)).1
      rw [show 4 * (n0 + 1) + 1 = 4 * n0 + 5 by omega, hn] at hw
      exact ⟨n0 + 1, colOneVal_of_word hw⟩
    · have hw := (h0 n0 (Nat.le_refl _)).1
      rw [Bool.not_eq_true] at hb
      rw [hb] at hw
      exact ⟨n0, colOneVal_of_word hw⟩
  · intro hL x n hx ⟨m, hm⟩
    refine hL x n hx ⟨m, fun k hk => ?_⟩
    obtain ⟨_, hw, _, _, h1⟩ := drv_skeleton_absorbing x m hm k hk
    exact ⟨hw, fun hb => (h1 hb).2.2.2.2⟩

/-- **The kit's `Lock w0001` implies `SkelLock`**: `SkelLock` is the weaker statement. -/
theorem lock_imp_skelLock (hL : KitLock w0001) : SkelLock := by
  intro x n hx _
  rcases hL x n hx with ⟨N, Q, hQ, h⟩ | h
  · refine Or.inl ⟨N, Q, hQ, fun k hk => ?_⟩
    have hw : wordAt w0001 (4 * k + 1) = false := by
      unfold wordAt; rw [show (4 * k + 1) % 4 = 1 by omega]; rfl
    rw [show 4 * (k + Q) + 1 = 4 * k + 1 + 4 * Q by omega]
    exact h (4 * k + 1) (by omega) hw
  · exact Or.inr h

/-- **`SkelLock` excludes `0001` repeated as a tail of the center column**, for every transient. The kit's
skeleton (`skeleton_0001`, `no11_0001`) puts a `0011` block in column 1 of the true right half; then a periodic
`b` makes column 1 periodic at the white times of the center, against masked Jen, and a periodic column `q ≥ 1`
contradicts Jen. -/
theorem skelLock_excludes (hS : SkelLock) : ¬ ∃ T, ∀ t, T ≤ t → cell t 0 = wordAt w0001 (t - T) := by
  rintro ⟨T, hT⟩
  have hc : (fun t => cell (T + t) 0) = wordAt w0001 := by
    funext t; rw [hT (T + t) (by omega)]; congr 1; omega
  have hfin : ∀ p, T < p → (fun p : Nat => cell T (p : Int)) p = false :=
    fun p hp => Rule30Diagonals.cell_eq_false_of_gt T p (by omega)
  have hcell : ∀ t q : Nat,
      cell (T + t) (q : Int) = drv (wordAt w0001) (fun p => cell T (p : Int)) t q := by
    intro t q; rw [cell_eq_drv T t q, hc]
  have hK : ∀ t, T ≤ t → cell t 0 = Rule30PeriodFourSkeleton.K0001.wAt ((t - T) % 4) := by
    intro t ht
    rw [hT t ht, Rule30PeriodFourSkeleton.wAt_0001 _ (Nat.mod_lt _ (by decide)),
      Rule30PeriodFourSkeleton.wordAt_0001]
  obtain ⟨T1, hT1, hsk⟩ := Rule30PeriodFourSkeleton.skeleton_0001 T hK
  obtain ⟨T2, hT2, hno⟩ := Rule30PeriodFourSkeleton.no11_0001 T hK
  have one : ((1 : Nat) : Int) = 1 := rfl
  -- column 1 of the true half at the three fixed phases, from `T1` on
  have ph0 : ∀ u, T1 ≤ T + u → u % 4 = 0 → drv (wordAt w0001) (fun p => cell T (p : Int)) u 1 = false := by
    intro u hu hp
    rw [← hcell, one]
    exact ((hsk (T + u) hu).1 (by rw [show T + u - T = u by omega]; exact hp)).1
  have ph2 : ∀ u, T1 ≤ T + u → u % 4 = 2 → drv (wordAt w0001) (fun p => cell T (p : Int)) u 1 = true := by
    intro u hu hp
    rw [← hcell, one]
    exact (hsk (T + u) hu).2.2.1 (by rw [show T + u - T = u by omega]; exact hp)
  have ph3 : ∀ u, T1 ≤ T + u → u % 4 = 3 → drv (wordAt w0001) (fun p => cell T (p : Int)) u 1 = true := by
    intro u hu hp
    rw [← hcell, one]
    exact ((hsk (T + u) hu).2.2.2 (by rw [show T + u - T = u by omega]; exact hp)).1
  have hblk : ∃ m, colOneVal (drv (wordAt w0001) (fun p => cell T (p : Int))) (4 * m) = 2 := by
    by_cases hb : drv (wordAt w0001) (fun p => cell T (p : Int)) (4 * (T1 + T2) + 1) 1 = true
    · have hz : drv (wordAt w0001) (fun p => cell T (p : Int)) (4 * (T1 + T2) + 5) 1 = false := by
        have h1 : cell (T + (4 * (T1 + T2) + 1)) 1 = true := by rw [← one, hcell]; exact hb
        have := hno (T + (4 * (T1 + T2) + 1)) (by omega)
          (by rw [show T + (4 * (T1 + T2) + 1) - T = 4 * (T1 + T2) + 1 by omega]; omega) h1
        rw [← one, show T + (4 * (T1 + T2) + 1) + 4 = T + (4 * (T1 + T2) + 5) by omega, hcell] at this
        exact this
      refine ⟨T1 + T2 + 1, colOneVal_of_word ?_⟩
      simp only [colOneWord]
      rw [show 4 * (T1 + T2 + 1) + 1 = 4 * (T1 + T2) + 5 by omega, hz,
        ph0 _ (by omega) (by omega), ph2 _ (by omega) (by omega), ph3 _ (by omega) (by omega)]
    · rw [Bool.not_eq_true] at hb
      refine ⟨T1 + T2, colOneVal_of_word ?_⟩
      simp only [colOneWord]
      rw [hb, ph0 _ (by omega) (by omega), ph2 _ (by omega) (by omega), ph3 _ (by omega) (by omega)]
  have hper0 : ∀ t, T ≤ t → ∀ m, cell (t + 4 * m) 0 = cell t 0 := by
    intro t ht m
    rw [hT t ht, hT (t + 4 * m) (by omega)]
    unfold wordAt
    rw [show (t + 4 * m - T) % 4 = (t - T) % 4 by omega]
  rcases hS _ T hfin hblk with ⟨N, Q, hQ, hN⟩ | ⟨q, hq, hqp⟩
  · refine Rule30MaskedJen.masked_jen 0 (T := T + T1 + 4 * N) (P := 4 * Q) (by omega)
      (fun t ht => hper0 t (by omega) Q) ?_
    intro t ht hw
    obtain ⟨u, rfl⟩ : ∃ u, t = T + u := ⟨t - T, by omega⟩
    have hwu : u % 4 ≠ 3 := by
      intro h3
      rw [hT (T + u) (by omega), show T + u - T = u by omega] at hw
      unfold wordAt at hw; rw [h3] at hw; exact absurd hw (by decide)
    show cell (T + u + 4 * Q) (0 + 1) = cell (T + u) (0 + 1)
    rw [show (0 : Int) + 1 = ((1 : Nat) : Int) by rfl, show T + u + 4 * Q = T + (u + 4 * Q) by omega,
      hcell, hcell]
    have h4 : (u + 4 * Q) % 4 = u % 4 := by omega
    rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2) with h | h | h
    · rw [ph0 _ (by omega) (by omega), ph0 _ (by omega) h]
    · obtain ⟨k, rfl⟩ : ∃ k, u = 4 * k + 1 := ⟨u / 4, by omega⟩
      rw [show 4 * k + 1 + 4 * Q = 4 * (k + Q) + 1 by omega]
      exact hN k (by omega)
    · rw [ph2 _ (by omega) (by omega), ph2 _ (by omega) h]
  · apply jen 0 (q : Int) (by omega)
    refine ⟨⟨T, 4, by decide, fun t ht => by simpa using hper0 t ht 1⟩, ?_⟩
    obtain ⟨N, P, hP, hNP⟩ := hqp
    refine ⟨T + N, P, hP, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = T + u := ⟨t - T, by omega⟩
    show cell (T + u + P) (q : Int) = cell (T + u) (q : Int)
    rw [show T + u + P = T + (u + P) by omega, hcell, hcell]
    exact hNP u (by omega)

/-- **`SkelLock` excludes `0001` as a tail of the center column**, stated for `Rule30Prize.center`, in every
rotation. -/
theorem center_not_0001_of_skelLock (hS : SkelLock) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center t = wordAt w0001 (t - T) :=
  skelLock_excludes hS

end Rule30Open.SkeletonLock
