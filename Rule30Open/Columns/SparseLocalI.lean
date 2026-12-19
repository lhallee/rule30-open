module

public import Rule30Open.Columns.LocalPhases

/-!
# The game decided phase by phase on the tables of one block excludes 0 1^4 0 1^17 and 0 1^8 0 1^13

[LocalPhases](LocalPhases.md) checks the finite game in the kernel one phase at a time, with the images of each phase
computed on the tables of one block (`localCheck`), and `column_not_local_list` turns a list of blocks whose phases all
pass into exclusions. Here the checks run on the blocks 0 1^4 0 1^17 and 0 1^8 0 1^13, which the game excludes at 7 and
8 cells and at no smaller width. The checks and their parameters come from `computations/local_phases.py`.

* `w<block>_<φ>`: the check of phase `φ`, with its own numbers of images and rounds; `w<block>` gathers the phases.
* `sparseLocalI`: the blocks, each as its least rotation, with the width of their checks.
* `column_not_sparseLocalI`: no column of the orbit of a row with a leftmost 1 eventually repeats any of them, in any
  rotation. `center_not_sparseLocalI`, `not_eventually_sparseLocalI`: the same for the center column of the single cell,
  and in the kit's form `EventuallyWord`.

The natural-language argument is `SparseLocalI.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open

open Ruliology.CellularAutomata BitGame

open Rule30StripCertificateTable (wordOf)

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_0 : localCheck (wordOf 23 0b01111011111111111111111) 7 9 0 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_1 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_2 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_3 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_4 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_5 : localCheck (wordOf 23 0b01111011111111111111111) 7 20 0 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_6 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_7 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_8 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_9 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_10 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_11 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_12 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_13 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_14 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_15 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_16 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_17 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_18 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_19 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_20 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_21 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 21 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111011111111111111111_22 : localCheck (wordOf 23 0b01111011111111111111111) 7 0 0 300 22 = true := by
  decide +kernel

/-- Every phase of `01111011111111111111111` at width 7. -/
theorem w01111011111111111111111 : ∀ φ, φ < 23 → ∃ D rounds fuel,
    localCheck (wordOf 23 0b01111011111111111111111) 7 D rounds fuel φ = true
  | 0, _ => ⟨9, 0, 300, w01111011111111111111111_0⟩
  | 1, _ => ⟨0, 0, 300, w01111011111111111111111_1⟩
  | 2, _ => ⟨0, 0, 300, w01111011111111111111111_2⟩
  | 3, _ => ⟨0, 0, 300, w01111011111111111111111_3⟩
  | 4, _ => ⟨0, 0, 300, w01111011111111111111111_4⟩
  | 5, _ => ⟨20, 0, 300, w01111011111111111111111_5⟩
  | 6, _ => ⟨0, 0, 300, w01111011111111111111111_6⟩
  | 7, _ => ⟨0, 0, 300, w01111011111111111111111_7⟩
  | 8, _ => ⟨0, 0, 300, w01111011111111111111111_8⟩
  | 9, _ => ⟨0, 0, 300, w01111011111111111111111_9⟩
  | 10, _ => ⟨0, 0, 300, w01111011111111111111111_10⟩
  | 11, _ => ⟨0, 0, 300, w01111011111111111111111_11⟩
  | 12, _ => ⟨0, 0, 300, w01111011111111111111111_12⟩
  | 13, _ => ⟨0, 0, 300, w01111011111111111111111_13⟩
  | 14, _ => ⟨0, 0, 300, w01111011111111111111111_14⟩
  | 15, _ => ⟨0, 0, 300, w01111011111111111111111_15⟩
  | 16, _ => ⟨0, 0, 300, w01111011111111111111111_16⟩
  | 17, _ => ⟨0, 0, 300, w01111011111111111111111_17⟩
  | 18, _ => ⟨0, 0, 300, w01111011111111111111111_18⟩
  | 19, _ => ⟨0, 0, 300, w01111011111111111111111_19⟩
  | 20, _ => ⟨0, 0, 300, w01111011111111111111111_20⟩
  | 21, _ => ⟨0, 0, 300, w01111011111111111111111_21⟩
  | 22, _ => ⟨0, 0, 300, w01111011111111111111111_22⟩
  | _ + 23, h => absurd h (by omega)

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_0 : localCheck (wordOf 23 0b01111111101111111111111) 8 9 0 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_1 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_2 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_3 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_4 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_5 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_6 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_7 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_8 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_9 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 1 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_10 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_11 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_12 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_13 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_14 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_15 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_16 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_17 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_18 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_19 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_20 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_21 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 21 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w01111111101111111111111_22 : localCheck (wordOf 23 0b01111111101111111111111) 8 0 0 300 22 = true := by
  decide +kernel

/-- Every phase of `01111111101111111111111` at width 8. -/
theorem w01111111101111111111111 : ∀ φ, φ < 23 → ∃ D rounds fuel,
    localCheck (wordOf 23 0b01111111101111111111111) 8 D rounds fuel φ = true
  | 0, _ => ⟨9, 0, 300, w01111111101111111111111_0⟩
  | 1, _ => ⟨0, 0, 300, w01111111101111111111111_1⟩
  | 2, _ => ⟨0, 0, 300, w01111111101111111111111_2⟩
  | 3, _ => ⟨0, 0, 300, w01111111101111111111111_3⟩
  | 4, _ => ⟨0, 0, 300, w01111111101111111111111_4⟩
  | 5, _ => ⟨0, 0, 300, w01111111101111111111111_5⟩
  | 6, _ => ⟨0, 0, 300, w01111111101111111111111_6⟩
  | 7, _ => ⟨0, 0, 300, w01111111101111111111111_7⟩
  | 8, _ => ⟨0, 0, 300, w01111111101111111111111_8⟩
  | 9, _ => ⟨0, 1, 300, w01111111101111111111111_9⟩
  | 10, _ => ⟨0, 0, 300, w01111111101111111111111_10⟩
  | 11, _ => ⟨0, 0, 300, w01111111101111111111111_11⟩
  | 12, _ => ⟨0, 0, 300, w01111111101111111111111_12⟩
  | 13, _ => ⟨0, 0, 300, w01111111101111111111111_13⟩
  | 14, _ => ⟨0, 0, 300, w01111111101111111111111_14⟩
  | 15, _ => ⟨0, 0, 300, w01111111101111111111111_15⟩
  | 16, _ => ⟨0, 0, 300, w01111111101111111111111_16⟩
  | 17, _ => ⟨0, 0, 300, w01111111101111111111111_17⟩
  | 18, _ => ⟨0, 0, 300, w01111111101111111111111_18⟩
  | 19, _ => ⟨0, 0, 300, w01111111101111111111111_19⟩
  | 20, _ => ⟨0, 0, 300, w01111111101111111111111_20⟩
  | 21, _ => ⟨0, 0, 300, w01111111101111111111111_21⟩
  | 22, _ => ⟨0, 0, 300, w01111111101111111111111_22⟩
  | _ + 23, h => absurd h (by omega)

/-- The blocks of this module, each as its least rotation `wordOf n bits`, with the width of its checks. -/
def sparseLocalI : List ((Nat × Nat) × Nat) := [
    ((23, 0b01111011111111111111111), 7), ((23, 0b01111111101111111111111), 8)]

theorem sparseLocalI_phases : ∀ e ∈ sparseLocalI, ∀ φ, φ < e.1.1 → ∃ D rounds fuel,
    localCheck (wordOf e.1.1 e.1.2) e.2 D rounds fuel φ = true := by
  intro e he
  simp only [sparseLocalI, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact w01111011111111111111111
  · exact w01111111101111111111111

theorem sparseLocalI_pos : ∀ e ∈ sparseLocalI, 1 ≤ e.2 ∧ 1 ≤ e.1.1 := by decide

/-- **No column repeats a block of `sparseLocalI`**: in the orbit of a row with a leftmost 1, no column reads the block
`wordOf n bits` from any time `T` on, from any phase. -/
theorem column_not_sparseLocalI (e : (Nat × Nat) × Nat) (he : e ∈ sparseLocalI) (init : Int → Bool) (m : Int)
    (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false) (k : Int) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → evolve init t k = (wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) : False :=
  column_not_local_list sparseLocalI sparseLocalI_pos sparseLocalI_phases e he init m hm hz k T shift h

/-- **The center column does not eventually repeat a block of `sparseLocalI`**, from any time on and in any
rotation. -/
theorem center_not_sparseLocalI (e : (Nat × Nat) × Nat) (he : e ∈ sparseLocalI) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → Rule30Prize.center t = (wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) :
    False :=
  center_not_local_list sparseLocalI sparseLocalI_pos sparseLocalI_phases e he T shift h

/-- The same in the kit's form `Rule30StripCertificates.EventuallyWord`. -/
theorem not_eventually_sparseLocalI (e : (Nat × Nat) × Nat) (he : e ∈ sparseLocalI) :
    ¬ Rule30StripCertificates.EventuallyWord (wordOf e.1.1 e.1.2) :=
  local_list_not_eventually sparseLocalI sparseLocalI_pos sparseLocalI_phases e he

end Rule30Open
