module

public import Rule30Open.Columns.LocalPhases

/-!
# The game decided phase by phase on the tables of one block excludes 1 0^8 1 0^10, 1 0^4 1 0^15 and 1 0^8 1 0^15

[LocalPhases](LocalPhases.md) checks the finite game in the kernel one phase at a time, with the images of each phase
computed on the tables of one block (`localCheck`), and `column_not_local_list` turns a list of blocks whose phases all
pass into exclusions. Here the checks run on the blocks 1 0^8 1 0^10, 1 0^4 1 0^15 and 1 0^8 1 0^15, which the game
excludes at 16, 16 and 15 cells and at no smaller width. The checks and their parameters come from
`computations/local_phases.py`.

* `w<block>_<φ>`: the check of phase `φ`, with its own numbers of images and rounds; `w<block>` gathers the phases.
* `blocksLocal`: the blocks, each as its least rotation, with the width of their checks.
* `column_not_blocksLocal`: no column of the orbit of a row with a leftmost 1 eventually repeats any of them, in any
  rotation. `center_not_blocksLocal`, `not_eventually_blocksLocal`: the same for the center column of the single cell,
  and in the kit's form `EventuallyWord`.

The natural-language argument is `BitBlocksLocal.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open

open Ruliology.CellularAutomata BitGame

open Rule30StripCertificateTable (wordOf)

set_option maxHeartbeats 0 in
theorem w00000000001000000001_0 : localCheck (wordOf 20 0b00000000001000000001) 16 18 0 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_1 : localCheck (wordOf 20 0b00000000001000000001) 16 30 0 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_2 : localCheck (wordOf 20 0b00000000001000000001) 16 82 0 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_3 : localCheck (wordOf 20 0b00000000001000000001) 16 83 0 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_4 : localCheck (wordOf 20 0b00000000001000000001) 16 84 0 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_5 : localCheck (wordOf 20 0b00000000001000000001) 16 85 0 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_6 : localCheck (wordOf 20 0b00000000001000000001) 16 86 0 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_7 : localCheck (wordOf 20 0b00000000001000000001) 16 87 0 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_8 : localCheck (wordOf 20 0b00000000001000000001) 16 17 0 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_9 : localCheck (wordOf 20 0b00000000001000000001) 16 18 0 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_10 : localCheck (wordOf 20 0b00000000001000000001) 16 0 0 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_11 : localCheck (wordOf 20 0b00000000001000000001) 16 18 0 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_12 : localCheck (wordOf 20 0b00000000001000000001) 16 92 0 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_13 : localCheck (wordOf 20 0b00000000001000000001) 16 53 0 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_14 : localCheck (wordOf 20 0b00000000001000000001) 16 54 0 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_15 : localCheck (wordOf 20 0b00000000001000000001) 16 55 0 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_16 : localCheck (wordOf 20 0b00000000001000000001) 16 56 0 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_17 : localCheck (wordOf 20 0b00000000001000000001) 16 17 0 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_18 : localCheck (wordOf 20 0b00000000001000000001) 16 18 0 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000001000000001_19 : localCheck (wordOf 20 0b00000000001000000001) 16 0 0 300 19 = true := by
  decide +kernel

/-- Every phase of `00000000001000000001` at width 16. -/
theorem w00000000001000000001 : ∀ φ, φ < 20 → ∃ D rounds fuel,
    localCheck (wordOf 20 0b00000000001000000001) 16 D rounds fuel φ = true
  | 0, _ => ⟨18, 0, 300, w00000000001000000001_0⟩
  | 1, _ => ⟨30, 0, 300, w00000000001000000001_1⟩
  | 2, _ => ⟨82, 0, 300, w00000000001000000001_2⟩
  | 3, _ => ⟨83, 0, 300, w00000000001000000001_3⟩
  | 4, _ => ⟨84, 0, 300, w00000000001000000001_4⟩
  | 5, _ => ⟨85, 0, 300, w00000000001000000001_5⟩
  | 6, _ => ⟨86, 0, 300, w00000000001000000001_6⟩
  | 7, _ => ⟨87, 0, 300, w00000000001000000001_7⟩
  | 8, _ => ⟨17, 0, 300, w00000000001000000001_8⟩
  | 9, _ => ⟨18, 0, 300, w00000000001000000001_9⟩
  | 10, _ => ⟨0, 0, 300, w00000000001000000001_10⟩
  | 11, _ => ⟨18, 0, 300, w00000000001000000001_11⟩
  | 12, _ => ⟨92, 0, 300, w00000000001000000001_12⟩
  | 13, _ => ⟨53, 0, 300, w00000000001000000001_13⟩
  | 14, _ => ⟨54, 0, 300, w00000000001000000001_14⟩
  | 15, _ => ⟨55, 0, 300, w00000000001000000001_15⟩
  | 16, _ => ⟨56, 0, 300, w00000000001000000001_16⟩
  | 17, _ => ⟨17, 0, 300, w00000000001000000001_17⟩
  | 18, _ => ⟨18, 0, 300, w00000000001000000001_18⟩
  | 19, _ => ⟨0, 0, 300, w00000000001000000001_19⟩
  | _ + 20, h => absurd h (by omega)

set_option maxHeartbeats 0 in
theorem w000000000000000100001_0 : localCheck (wordOf 21 0b000000000000000100001) 16 30 0 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_1 : localCheck (wordOf 21 0b000000000000000100001) 16 31 0 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_2 : localCheck (wordOf 21 0b000000000000000100001) 16 74 0 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_3 : localCheck (wordOf 21 0b000000000000000100001) 16 75 0 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_4 : localCheck (wordOf 21 0b000000000000000100001) 16 76 0 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_5 : localCheck (wordOf 21 0b000000000000000100001) 16 56 0 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_6 : localCheck (wordOf 21 0b000000000000000100001) 16 36 0 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_7 : localCheck (wordOf 21 0b000000000000000100001) 16 25 0 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_8 : localCheck (wordOf 21 0b000000000000000100001) 16 26 0 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_9 : localCheck (wordOf 21 0b000000000000000100001) 16 27 0 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_10 : localCheck (wordOf 21 0b000000000000000100001) 16 23 0 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_11 : localCheck (wordOf 21 0b000000000000000100001) 16 20 0 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_12 : localCheck (wordOf 21 0b000000000000000100001) 16 21 0 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_13 : localCheck (wordOf 21 0b000000000000000100001) 16 22 0 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_14 : localCheck (wordOf 21 0b000000000000000100001) 16 23 0 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_15 : localCheck (wordOf 21 0b000000000000000100001) 16 0 0 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_16 : localCheck (wordOf 21 0b000000000000000100001) 16 25 0 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_17 : localCheck (wordOf 21 0b000000000000000100001) 16 26 0 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_18 : localCheck (wordOf 21 0b000000000000000100001) 16 27 0 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_19 : localCheck (wordOf 21 0b000000000000000100001) 16 28 0 300 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100001_20 : localCheck (wordOf 21 0b000000000000000100001) 16 0 0 300 20 = true := by
  decide +kernel

/-- Every phase of `000000000000000100001` at width 16. -/
theorem w000000000000000100001 : ∀ φ, φ < 21 → ∃ D rounds fuel,
    localCheck (wordOf 21 0b000000000000000100001) 16 D rounds fuel φ = true
  | 0, _ => ⟨30, 0, 300, w000000000000000100001_0⟩
  | 1, _ => ⟨31, 0, 300, w000000000000000100001_1⟩
  | 2, _ => ⟨74, 0, 300, w000000000000000100001_2⟩
  | 3, _ => ⟨75, 0, 300, w000000000000000100001_3⟩
  | 4, _ => ⟨76, 0, 300, w000000000000000100001_4⟩
  | 5, _ => ⟨56, 0, 300, w000000000000000100001_5⟩
  | 6, _ => ⟨36, 0, 300, w000000000000000100001_6⟩
  | 7, _ => ⟨25, 0, 300, w000000000000000100001_7⟩
  | 8, _ => ⟨26, 0, 300, w000000000000000100001_8⟩
  | 9, _ => ⟨27, 0, 300, w000000000000000100001_9⟩
  | 10, _ => ⟨23, 0, 300, w000000000000000100001_10⟩
  | 11, _ => ⟨20, 0, 300, w000000000000000100001_11⟩
  | 12, _ => ⟨21, 0, 300, w000000000000000100001_12⟩
  | 13, _ => ⟨22, 0, 300, w000000000000000100001_13⟩
  | 14, _ => ⟨23, 0, 300, w000000000000000100001_14⟩
  | 15, _ => ⟨0, 0, 300, w000000000000000100001_15⟩
  | 16, _ => ⟨25, 0, 300, w000000000000000100001_16⟩
  | 17, _ => ⟨26, 0, 300, w000000000000000100001_17⟩
  | 18, _ => ⟨27, 0, 300, w000000000000000100001_18⟩
  | 19, _ => ⟨28, 0, 300, w000000000000000100001_19⟩
  | 20, _ => ⟨0, 0, 300, w000000000000000100001_20⟩
  | _ + 21, h => absurd h (by omega)

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_0 : localCheck (wordOf 25 0b0000000000000001000000001) 15 18 0 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_1 : localCheck (wordOf 25 0b0000000000000001000000001) 15 33 0 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_2 : localCheck (wordOf 25 0b0000000000000001000000001) 15 11 1 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_3 : localCheck (wordOf 25 0b0000000000000001000000001) 15 12 1 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_4 : localCheck (wordOf 25 0b0000000000000001000000001) 15 13 1 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_5 : localCheck (wordOf 25 0b0000000000000001000000001) 15 42 1 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_6 : localCheck (wordOf 25 0b0000000000000001000000001) 15 43 1 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_7 : localCheck (wordOf 25 0b0000000000000001000000001) 15 16 1 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_8 : localCheck (wordOf 25 0b0000000000000001000000001) 15 17 0 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_9 : localCheck (wordOf 25 0b0000000000000001000000001) 15 18 0 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_10 : localCheck (wordOf 25 0b0000000000000001000000001) 15 19 0 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_11 : localCheck (wordOf 25 0b0000000000000001000000001) 15 18 0 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_12 : localCheck (wordOf 25 0b0000000000000001000000001) 15 19 0 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_13 : localCheck (wordOf 25 0b0000000000000001000000001) 15 20 0 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_14 : localCheck (wordOf 25 0b0000000000000001000000001) 15 21 0 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_15 : localCheck (wordOf 25 0b0000000000000001000000001) 15 0 0 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_16 : localCheck (wordOf 25 0b0000000000000001000000001) 15 23 0 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_17 : localCheck (wordOf 25 0b0000000000000001000000001) 15 24 0 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_18 : localCheck (wordOf 25 0b0000000000000001000000001) 15 25 0 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_19 : localCheck (wordOf 25 0b0000000000000001000000001) 15 26 0 300 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_20 : localCheck (wordOf 25 0b0000000000000001000000001) 15 27 0 300 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_21 : localCheck (wordOf 25 0b0000000000000001000000001) 15 28 0 300 21 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_22 : localCheck (wordOf 25 0b0000000000000001000000001) 15 17 0 300 22 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_23 : localCheck (wordOf 25 0b0000000000000001000000001) 15 18 0 300 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000001000000001_24 : localCheck (wordOf 25 0b0000000000000001000000001) 15 0 0 300 24 = true := by
  decide +kernel

/-- Every phase of `0000000000000001000000001` at width 15. -/
theorem w0000000000000001000000001 : ∀ φ, φ < 25 → ∃ D rounds fuel,
    localCheck (wordOf 25 0b0000000000000001000000001) 15 D rounds fuel φ = true
  | 0, _ => ⟨18, 0, 300, w0000000000000001000000001_0⟩
  | 1, _ => ⟨33, 0, 300, w0000000000000001000000001_1⟩
  | 2, _ => ⟨11, 1, 300, w0000000000000001000000001_2⟩
  | 3, _ => ⟨12, 1, 300, w0000000000000001000000001_3⟩
  | 4, _ => ⟨13, 1, 300, w0000000000000001000000001_4⟩
  | 5, _ => ⟨42, 1, 300, w0000000000000001000000001_5⟩
  | 6, _ => ⟨43, 1, 300, w0000000000000001000000001_6⟩
  | 7, _ => ⟨16, 1, 300, w0000000000000001000000001_7⟩
  | 8, _ => ⟨17, 0, 300, w0000000000000001000000001_8⟩
  | 9, _ => ⟨18, 0, 300, w0000000000000001000000001_9⟩
  | 10, _ => ⟨19, 0, 300, w0000000000000001000000001_10⟩
  | 11, _ => ⟨18, 0, 300, w0000000000000001000000001_11⟩
  | 12, _ => ⟨19, 0, 300, w0000000000000001000000001_12⟩
  | 13, _ => ⟨20, 0, 300, w0000000000000001000000001_13⟩
  | 14, _ => ⟨21, 0, 300, w0000000000000001000000001_14⟩
  | 15, _ => ⟨0, 0, 300, w0000000000000001000000001_15⟩
  | 16, _ => ⟨23, 0, 300, w0000000000000001000000001_16⟩
  | 17, _ => ⟨24, 0, 300, w0000000000000001000000001_17⟩
  | 18, _ => ⟨25, 0, 300, w0000000000000001000000001_18⟩
  | 19, _ => ⟨26, 0, 300, w0000000000000001000000001_19⟩
  | 20, _ => ⟨27, 0, 300, w0000000000000001000000001_20⟩
  | 21, _ => ⟨28, 0, 300, w0000000000000001000000001_21⟩
  | 22, _ => ⟨17, 0, 300, w0000000000000001000000001_22⟩
  | 23, _ => ⟨18, 0, 300, w0000000000000001000000001_23⟩
  | 24, _ => ⟨0, 0, 300, w0000000000000001000000001_24⟩
  | _ + 25, h => absurd h (by omega)

/-- The blocks of this module, each as its least rotation `wordOf n bits`, with the width of its checks. -/
def blocksLocal : List ((Nat × Nat) × Nat) := [
    ((20, 0b00000000001000000001), 16), ((21, 0b000000000000000100001), 16), ((25, 0b0000000000000001000000001), 15)]

theorem blocksLocal_phases : ∀ e ∈ blocksLocal, ∀ φ, φ < e.1.1 → ∃ D rounds fuel,
    localCheck (wordOf e.1.1 e.1.2) e.2 D rounds fuel φ = true := by
  intro e he
  simp only [blocksLocal, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact w00000000001000000001
  · exact w000000000000000100001
  · exact w0000000000000001000000001

theorem blocksLocal_pos : ∀ e ∈ blocksLocal, 1 ≤ e.2 ∧ 1 ≤ e.1.1 := by decide

/-- **No column repeats a block of `blocksLocal`**: in the orbit of a row with a leftmost 1, no column reads the block
`wordOf n bits` from any time `T` on, from any phase. -/
theorem column_not_blocksLocal (e : (Nat × Nat) × Nat) (he : e ∈ blocksLocal) (init : Int → Bool) (m : Int)
    (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false) (k : Int) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → evolve init t k = (wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) : False :=
  column_not_local_list blocksLocal blocksLocal_pos blocksLocal_phases e he init m hm hz k T shift h

/-- **The center column does not eventually repeat a block of `blocksLocal`**, from any time on and in any
rotation. -/
theorem center_not_blocksLocal (e : (Nat × Nat) × Nat) (he : e ∈ blocksLocal) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → Rule30Prize.center t = (wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) :
    False :=
  center_not_local_list blocksLocal blocksLocal_pos blocksLocal_phases e he T shift h

/-- The same in the kit's form `Rule30StripCertificates.EventuallyWord`. -/
theorem not_eventually_blocksLocal (e : (Nat × Nat) × Nat) (he : e ∈ blocksLocal) :
    ¬ Rule30StripCertificates.EventuallyWord (wordOf e.1.1 e.1.2) :=
  local_list_not_eventually blocksLocal blocksLocal_pos blocksLocal_phases e he

end Rule30Open
