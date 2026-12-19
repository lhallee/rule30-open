module

public import Rule30Open.PeriodTwo.FewBlack

/-!
# Starts with few black cells that keep depth `1` black for long: 117 cells to step `1000`, 232 to step `2000`

`FewBlack` proves `Q01` for every start of the zero-boundary left half (`Rule30ZeroBoundary.zrow`) with at most twelve
black cells: each has a white cell at depth `1` at some even step `< 83`, and `83` is the least such bound, the horizon
`H(12)`. This module shows two starts with more black cells that keep depth `1` black for far longer.

* **`DiesBefore M H`.** Every start black only at depths in a list of at most `M` entries has a white cell at depth `1`
  at some even step `< H`, so `H(M) ≤ H`. `FewBlack.q01_twelve_black` is `DiesBefore 12 83` (`diesBefore_twelve`).
* **`black_117_to_1000`, `not_diesBefore_117_1000`.** The start black exactly at the 117 depths of `depths1000`, all
  at most `977`, keeps depth `1` black at every even step `< 1000`; so `DiesBefore 117 1000` is false.
* **`black_232_to_2000`, `not_diesBefore_232_2000`.** The start black exactly at the 232 depths of `depths2000`, all
  at most `1991`, keeps depth `1` black at every even step `< 2000`; so `DiesBefore 232 2000` is false.
* **The check.** `survives1000` and `survives2000` evaluate `FewBlack.firstEven` in the kernel, and
  `zrow_black_of_firstEven` turns a full run of `firstEven` into black cells of `zrow`.

The starts are printed by `python -m computations.few_black_long --lean`, from a beam search for seed prefixes with few
black cells.

The natural-language argument is `FewBlackLong.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlackLong

open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundarySmall FewBlack

/-! ### Black cells from a full run of `firstEven` -/

/-- **`DiesBefore M H`.** Every start black only at depths in a list of at most `M` entries has a white cell at depth
`1` at some even step `< H`. -/
def DiesBefore (M H : Nat) : Prop :=
  ∀ (L : Nat → Bool) (l : List Nat), l.length ≤ M → (∀ k, 1 ≤ k → L k = true → k ∈ l) →
    ∃ j, 2 * j < H ∧ zrow L (2 * j) 1 = false

/-- `FewBlack.q01_twelve_black` in this form. -/
theorem diesBefore_twelve : DiesBefore 12 83 := q01_twelve_black

/-- If `firstEven n t r = t + n`, bit `0` of `prun r i` is `1` at every `i < n` with `t + i` even. -/
theorem black_of_firstEven : ∀ n t r, firstEven n t r = t + n →
    ∀ i, i < n → (t + i) % 2 = 0 → prun r i % 2 = 1 := by
  intro n
  induction n with
  | zero => intro t r _ i hi; omega
  | succ n ih =>
    intro t r h i hi hev
    by_cases hc : (t % 2 == 0 && r % 2 == 0) = true
    · simp only [firstEven, hc, ↓reduceIte] at h; omega
    · have he : firstEven (n + 1) t r = firstEven n (t + 1) (pstep r) := by
        simp only [firstEven, hc, Bool.false_eq_true, ↓reduceIte]
      rw [he] at h
      cases i with
      | zero =>
        have hnot : ¬ (t % 2 = 0 ∧ r % 2 = 0) := by simpa using hc
        simp only [prun]; omega
      | succ i =>
        rw [prun_succ]
        exact ih (t + 1) (pstep r) (by omega) i (by omega) (by rw [show t + 1 + i = t + (i + 1) by omega]; exact hev)

/-- Depth `1` of the start `toFun r` is black at every even step `< n` when `firstEven n 0 r = n`. -/
theorem zrow_black_of_firstEven {n r : Nat} (h : firstEven n 0 r = n) :
    ∀ j, 2 * j < n → zrow (toFun r) (2 * j) 1 = true := by
  intro j hj
  rw [run_toFun]
  have hb := black_of_firstEven n 0 r (by simpa using h) (2 * j) hj (by omega)
  simp [toFun, Nat.testBit_zero, hb]

/-- The black depths of `toFun y` are exactly the entries of `l` once they are at depths up to `top`, beyond which `y`
is white and `l` has no entry. -/
theorem black_iff_of_le {y top : Nat} {l : List Nat} (hy : y < 2 ^ top) (hl : ∀ k ∈ l, k ≤ top)
    (h : ∀ k, k < top + 1 → 1 ≤ k → (toFun y k = true ↔ k ∈ l)) :
    ∀ k, 1 ≤ k → (toFun y k = true ↔ k ∈ l) := by
  intro k hk
  by_cases hkt : k ≤ top
  · exact h k (by omega) hk
  · rw [toFun_high hy (by omega)]
    exact ⟨fun h => Bool.noConfusion h, fun hm => absurd (hl k hm) hkt⟩

/-- A start black only at depths of `l` that keeps depth `1` black at every even step `< H` refutes
`DiesBefore l.length H`. -/
theorem not_diesBefore {y H : Nat} {l : List Nat} (hl : ∀ k, 1 ≤ k → toFun y k = true → k ∈ l)
    (h : ∀ j, 2 * j < H → zrow (toFun y) (2 * j) 1 = true) : ¬ DiesBefore l.length H := by
  intro hd
  obtain ⟨j, hj, hw⟩ := hd (toFun y) l (Nat.le_refl _) hl
  rw [h j hj] at hw
  exact Bool.noConfusion hw

/-! ### 117 black cells to step `1000` -/

/-- A start with 117 black cells (bit `k - 1` is depth `k`). -/
def start1000 : Nat := 1037934575885612553374202088181693417108199466917557132813720682238679810592298245867833969733409997436999882140324517010061939188784646998375386380863316429817846836737652285663674765303161784274418882276714463000790128433994474331839785846305956339321292673942806773103722628536357601968915939

/-- The depths of the black cells of `start1000`. -/
def depths1000 : List Nat := [1, 2, 6, 7, 8, 9, 11, 24, 25, 37, 46, 60, 67, 79, 85, 92, 102, 104, 108, 117, 121, 131, 144, 156, 166, 173, 182, 185, 191, 194, 210, 219, 221, 222, 235, 246, 262, 268, 269, 278, 287, 302, 310, 311, 314, 335, 341, 345, 355, 367, 397, 398, 402, 409, 411, 423, 431, 441, 468, 479, 491, 500, 511, 514, 521, 529, 543, 544, 545, 555, 574, 580, 581, 585, 591, 592, 613, 616, 620, 639, 648, 654, 665, 707, 708, 719, 726, 733, 737, 738, 756, 758, 770, 781, 783, 794, 800, 804, 806, 809, 841, 842, 844, 845, 856, 879, 902, 912, 924, 930, 951, 955, 962, 964, 974, 976, 977]

theorem survives1000 : firstEven 1000 0 start1000 = 1000 := by decide +kernel

theorem depths1000_low : ∀ k, k < 977 + 1 → 1 ≤ k → (toFun start1000 k = true ↔ k ∈ depths1000) := by
  decide +kernel

theorem depths1000_le : ∀ k ∈ depths1000, k ≤ 977 := by decide +kernel

theorem start1000_lt : start1000 < 2 ^ 977 := by decide +kernel

/-- **117 black cells to step `1000`.** The start `start1000` is black exactly at the 117 depths of `depths1000`, and it
keeps depth `1` black at every even step `< 1000`. -/
theorem black_117_to_1000 : depths1000.length = 117 ∧
    (∀ k, 1 ≤ k → (toFun start1000 k = true ↔ k ∈ depths1000)) ∧
    ∀ j, 2 * j < 1000 → zrow (toFun start1000) (2 * j) 1 = true :=
  ⟨by decide +kernel, black_iff_of_le start1000_lt depths1000_le depths1000_low, zrow_black_of_firstEven survives1000⟩

/-- **`DiesBefore 117 1000` is false**: some start with 117 black cells keeps depth `1` black at every even step
`< 1000`, so `H(117) > 1000`. -/
theorem not_diesBefore_117_1000 : ¬ DiesBefore 117 1000 := by
  have h := not_diesBefore (fun k hk hy => (black_117_to_1000.2.1 k hk).1 hy) black_117_to_1000.2.2
  rwa [black_117_to_1000.1] at h

/-! ### 232 black cells to step `2000` -/

/-- A start with 232 black cells (bit `k - 1` is depth `k`). -/
def start2000 : Nat := 112136680418854046433040084962522474414815947839680297778453964552089185519204970104548214049923054794434687035382772013572440394826009941937969644207317271051967055738954042080088255448428739987926615139478700173450943950603646329261998048136777323142501932317785905053511522425196767964180785387399082318329463711513232685041387680231019375461704432093904907787232055665630271940798240973371126036105500159720644862315360856861279110000670475186853180886122130689890467649461205655066246065381707248281748073402848036925984974298024402267404721584235304350316892898434276003000497884494297181455829

/-- The depths of the black cells of `start2000`. -/
def depths2000 : List Nat := [1, 3, 5, 7, 8, 9, 11, 24, 25, 37, 46, 60, 67, 79, 85, 92, 102, 104, 108, 117, 121, 131, 144, 156, 166, 173, 182, 185, 191, 194, 210, 219, 221, 222, 235, 246, 262, 268, 269, 278, 287, 302, 310, 311, 314, 335, 341, 345, 355, 367, 397, 398, 402, 409, 411, 423, 431, 441, 468, 479, 491, 500, 511, 514, 521, 529, 543, 544, 545, 555, 574, 580, 581, 585, 591, 592, 613, 616, 620, 639, 648, 654, 665, 707, 708, 719, 726, 733, 737, 738, 756, 758, 770, 781, 783, 794, 800, 804, 806, 809, 841, 842, 844, 845, 856, 879, 902, 921, 925, 929, 937, 938, 941, 951, 960, 964, 965, 978, 985, 989, 1001, 1005, 1015, 1028, 1034, 1038, 1057, 1066, 1085, 1086, 1106, 1109, 1121, 1124, 1127, 1130, 1143, 1151, 1170, 1183, 1189, 1198, 1212, 1216, 1221, 1226, 1227, 1240, 1242, 1245, 1258, 1273, 1276, 1278, 1293, 1297, 1321, 1349, 1353, 1376, 1380, 1381, 1386, 1393, 1397, 1401, 1405, 1411, 1421, 1433, 1438, 1452, 1453, 1466, 1470, 1486, 1511, 1536, 1545, 1549, 1557, 1570, 1580, 1583, 1588, 1591, 1603, 1611, 1621, 1628, 1630, 1631, 1638, 1642, 1646, 1660, 1675, 1688, 1690, 1695, 1698, 1710, 1732, 1736, 1739, 1746, 1748, 1769, 1777, 1780, 1786, 1801, 1804, 1828, 1839, 1842, 1845, 1850, 1863, 1866, 1870, 1885, 1893, 1894, 1911, 1913, 1918, 1928, 1939, 1974, 1978, 1991]

theorem survives2000 : firstEven 2000 0 start2000 = 2000 := by decide +kernel

theorem depths2000_low : ∀ k, k < 1991 + 1 → 1 ≤ k → (toFun start2000 k = true ↔ k ∈ depths2000) := by
  decide +kernel

theorem depths2000_le : ∀ k ∈ depths2000, k ≤ 1991 := by decide +kernel

theorem start2000_lt : start2000 < 2 ^ 1991 := by decide +kernel

/-- **232 black cells to step `2000`.** The start `start2000` is black exactly at the 232 depths of `depths2000`, and it
keeps depth `1` black at every even step `< 2000`. -/
theorem black_232_to_2000 : depths2000.length = 232 ∧
    (∀ k, 1 ≤ k → (toFun start2000 k = true ↔ k ∈ depths2000)) ∧
    ∀ j, 2 * j < 2000 → zrow (toFun start2000) (2 * j) 1 = true :=
  ⟨by decide +kernel, black_iff_of_le start2000_lt depths2000_le depths2000_low, zrow_black_of_firstEven survives2000⟩

/-- **`DiesBefore 232 2000` is false**: some start with 232 black cells keeps depth `1` black at every even step
`< 2000`, so `H(232) > 2000`. -/
theorem not_diesBefore_232_2000 : ¬ DiesBefore 232 2000 := by
  have h := not_diesBefore (fun k hk hy => (black_232_to_2000.2.1 k hk).1 hy) black_232_to_2000.2.2
  rwa [black_232_to_2000.1] at h

end FewBlackLong
end Rule30Open
