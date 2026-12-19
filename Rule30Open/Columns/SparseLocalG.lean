module

public import Rule30Open.Columns.LocalPhases

/-!
# The game decided phase by phase on the tables of one block excludes 1 0^10 1 0^13, 1 0^10 1 0^14, 1 0^10 1 0^15 and 1 0^11 1 0^12

[LocalPhases](LocalPhases.md) checks the finite game in the kernel one phase at a time, with the images of each phase
computed on the tables of one block (`localCheck`), and `column_not_local_list` turns a list of blocks whose phases all
pass into exclusions. Here the checks run on the blocks 1 0^10 1 0^13, 1 0^10 1 0^14, 1 0^10 1 0^15 and 1 0^11 1 0^12,
which the game excludes at 6 cells and at no smaller width. The checks and their parameters come from
`computations/local_phases.py`.

* `w<block>_<φ>`: the check of phase `φ`, with its own numbers of images and rounds; `w<block>` gathers the phases.
* `sparseLocalG`: the blocks, each as its least rotation, with the width of their checks.
* `column_not_sparseLocalG`: no column of the orbit of a row with a leftmost 1 eventually repeats any of them, in any
  rotation. `center_not_sparseLocalG`, `not_eventually_sparseLocalG`: the same for the center column of the single cell,
  and in the kit's form `EventuallyWord`.

The natural-language argument is `SparseLocalG.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open

open Ruliology.CellularAutomata BitGame

open Rule30StripCertificateTable (wordOf)

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_0 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_1 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_2 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_3 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_4 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_5 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_6 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_7 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_8 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_9 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_10 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_11 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_12 : localCheck (wordOf 25 0b0000000000000100000000001) 6 1 1 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_13 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 0 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_14 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_15 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_16 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_17 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_18 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_19 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_20 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_21 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 21 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_22 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 1 300 22 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_23 : localCheck (wordOf 25 0b0000000000000100000000001) 6 1 1 300 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000000100000000001_24 : localCheck (wordOf 25 0b0000000000000100000000001) 6 0 0 300 24 = true := by
  decide +kernel

/-- Every phase of `0000000000000100000000001` at width 6. -/
theorem w0000000000000100000000001 : ∀ φ, φ < 25 → ∃ D rounds fuel,
    localCheck (wordOf 25 0b0000000000000100000000001) 6 D rounds fuel φ = true
  | 0, _ => ⟨0, 1, 300, w0000000000000100000000001_0⟩
  | 1, _ => ⟨0, 1, 300, w0000000000000100000000001_1⟩
  | 2, _ => ⟨0, 1, 300, w0000000000000100000000001_2⟩
  | 3, _ => ⟨0, 1, 300, w0000000000000100000000001_3⟩
  | 4, _ => ⟨0, 1, 300, w0000000000000100000000001_4⟩
  | 5, _ => ⟨0, 1, 300, w0000000000000100000000001_5⟩
  | 6, _ => ⟨0, 1, 300, w0000000000000100000000001_6⟩
  | 7, _ => ⟨0, 1, 300, w0000000000000100000000001_7⟩
  | 8, _ => ⟨0, 1, 300, w0000000000000100000000001_8⟩
  | 9, _ => ⟨0, 1, 300, w0000000000000100000000001_9⟩
  | 10, _ => ⟨0, 1, 300, w0000000000000100000000001_10⟩
  | 11, _ => ⟨0, 1, 300, w0000000000000100000000001_11⟩
  | 12, _ => ⟨1, 1, 300, w0000000000000100000000001_12⟩
  | 13, _ => ⟨0, 0, 300, w0000000000000100000000001_13⟩
  | 14, _ => ⟨0, 1, 300, w0000000000000100000000001_14⟩
  | 15, _ => ⟨0, 1, 300, w0000000000000100000000001_15⟩
  | 16, _ => ⟨0, 1, 300, w0000000000000100000000001_16⟩
  | 17, _ => ⟨0, 1, 300, w0000000000000100000000001_17⟩
  | 18, _ => ⟨0, 1, 300, w0000000000000100000000001_18⟩
  | 19, _ => ⟨0, 1, 300, w0000000000000100000000001_19⟩
  | 20, _ => ⟨0, 1, 300, w0000000000000100000000001_20⟩
  | 21, _ => ⟨0, 1, 300, w0000000000000100000000001_21⟩
  | 22, _ => ⟨0, 1, 300, w0000000000000100000000001_22⟩
  | 23, _ => ⟨1, 1, 300, w0000000000000100000000001_23⟩
  | 24, _ => ⟨0, 0, 300, w0000000000000100000000001_24⟩
  | _ + 25, h => absurd h (by omega)

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_0 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_1 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_2 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_3 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_4 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_5 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_6 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_7 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_8 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_9 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_10 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_11 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_12 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_13 : localCheck (wordOf 26 0b00000000000000100000000001) 6 1 1 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_14 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 0 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_15 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_16 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_17 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_18 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_19 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_20 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_21 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 21 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_22 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 22 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_23 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 1 300 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_24 : localCheck (wordOf 26 0b00000000000000100000000001) 6 1 1 300 24 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w00000000000000100000000001_25 : localCheck (wordOf 26 0b00000000000000100000000001) 6 0 0 300 25 = true := by
  decide +kernel

/-- Every phase of `00000000000000100000000001` at width 6. -/
theorem w00000000000000100000000001 : ∀ φ, φ < 26 → ∃ D rounds fuel,
    localCheck (wordOf 26 0b00000000000000100000000001) 6 D rounds fuel φ = true
  | 0, _ => ⟨0, 1, 300, w00000000000000100000000001_0⟩
  | 1, _ => ⟨0, 1, 300, w00000000000000100000000001_1⟩
  | 2, _ => ⟨0, 1, 300, w00000000000000100000000001_2⟩
  | 3, _ => ⟨0, 1, 300, w00000000000000100000000001_3⟩
  | 4, _ => ⟨0, 1, 300, w00000000000000100000000001_4⟩
  | 5, _ => ⟨0, 1, 300, w00000000000000100000000001_5⟩
  | 6, _ => ⟨0, 1, 300, w00000000000000100000000001_6⟩
  | 7, _ => ⟨0, 1, 300, w00000000000000100000000001_7⟩
  | 8, _ => ⟨0, 1, 300, w00000000000000100000000001_8⟩
  | 9, _ => ⟨0, 1, 300, w00000000000000100000000001_9⟩
  | 10, _ => ⟨0, 1, 300, w00000000000000100000000001_10⟩
  | 11, _ => ⟨0, 1, 300, w00000000000000100000000001_11⟩
  | 12, _ => ⟨0, 1, 300, w00000000000000100000000001_12⟩
  | 13, _ => ⟨1, 1, 300, w00000000000000100000000001_13⟩
  | 14, _ => ⟨0, 0, 300, w00000000000000100000000001_14⟩
  | 15, _ => ⟨0, 1, 300, w00000000000000100000000001_15⟩
  | 16, _ => ⟨0, 1, 300, w00000000000000100000000001_16⟩
  | 17, _ => ⟨0, 1, 300, w00000000000000100000000001_17⟩
  | 18, _ => ⟨0, 1, 300, w00000000000000100000000001_18⟩
  | 19, _ => ⟨0, 1, 300, w00000000000000100000000001_19⟩
  | 20, _ => ⟨0, 1, 300, w00000000000000100000000001_20⟩
  | 21, _ => ⟨0, 1, 300, w00000000000000100000000001_21⟩
  | 22, _ => ⟨0, 1, 300, w00000000000000100000000001_22⟩
  | 23, _ => ⟨0, 1, 300, w00000000000000100000000001_23⟩
  | 24, _ => ⟨1, 1, 300, w00000000000000100000000001_24⟩
  | 25, _ => ⟨0, 0, 300, w00000000000000100000000001_25⟩
  | _ + 26, h => absurd h (by omega)

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_0 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_1 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_2 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_3 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_4 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_5 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_6 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_7 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_8 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_9 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_10 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_11 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_12 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_13 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_14 : localCheck (wordOf 27 0b000000000000000100000000001) 6 1 1 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_15 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 0 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_16 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_17 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_18 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_19 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_20 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_21 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 21 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_22 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 22 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_23 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_24 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 1 300 24 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_25 : localCheck (wordOf 27 0b000000000000000100000000001) 6 1 1 300 25 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w000000000000000100000000001_26 : localCheck (wordOf 27 0b000000000000000100000000001) 6 0 0 300 26 = true := by
  decide +kernel

/-- Every phase of `000000000000000100000000001` at width 6. -/
theorem w000000000000000100000000001 : ∀ φ, φ < 27 → ∃ D rounds fuel,
    localCheck (wordOf 27 0b000000000000000100000000001) 6 D rounds fuel φ = true
  | 0, _ => ⟨0, 1, 300, w000000000000000100000000001_0⟩
  | 1, _ => ⟨0, 1, 300, w000000000000000100000000001_1⟩
  | 2, _ => ⟨0, 1, 300, w000000000000000100000000001_2⟩
  | 3, _ => ⟨0, 1, 300, w000000000000000100000000001_3⟩
  | 4, _ => ⟨0, 1, 300, w000000000000000100000000001_4⟩
  | 5, _ => ⟨0, 1, 300, w000000000000000100000000001_5⟩
  | 6, _ => ⟨0, 1, 300, w000000000000000100000000001_6⟩
  | 7, _ => ⟨0, 1, 300, w000000000000000100000000001_7⟩
  | 8, _ => ⟨0, 1, 300, w000000000000000100000000001_8⟩
  | 9, _ => ⟨0, 1, 300, w000000000000000100000000001_9⟩
  | 10, _ => ⟨0, 1, 300, w000000000000000100000000001_10⟩
  | 11, _ => ⟨0, 1, 300, w000000000000000100000000001_11⟩
  | 12, _ => ⟨0, 1, 300, w000000000000000100000000001_12⟩
  | 13, _ => ⟨0, 1, 300, w000000000000000100000000001_13⟩
  | 14, _ => ⟨1, 1, 300, w000000000000000100000000001_14⟩
  | 15, _ => ⟨0, 0, 300, w000000000000000100000000001_15⟩
  | 16, _ => ⟨0, 1, 300, w000000000000000100000000001_16⟩
  | 17, _ => ⟨0, 1, 300, w000000000000000100000000001_17⟩
  | 18, _ => ⟨0, 1, 300, w000000000000000100000000001_18⟩
  | 19, _ => ⟨0, 1, 300, w000000000000000100000000001_19⟩
  | 20, _ => ⟨0, 1, 300, w000000000000000100000000001_20⟩
  | 21, _ => ⟨0, 1, 300, w000000000000000100000000001_21⟩
  | 22, _ => ⟨0, 1, 300, w000000000000000100000000001_22⟩
  | 23, _ => ⟨0, 1, 300, w000000000000000100000000001_23⟩
  | 24, _ => ⟨0, 1, 300, w000000000000000100000000001_24⟩
  | 25, _ => ⟨1, 1, 300, w000000000000000100000000001_25⟩
  | 26, _ => ⟨0, 0, 300, w000000000000000100000000001_26⟩
  | _ + 27, h => absurd h (by omega)

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_0 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_1 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_2 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_3 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_4 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_5 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_6 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_7 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_8 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_9 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_10 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_11 : localCheck (wordOf 25 0b0000000000001000000000001) 6 1 1 300 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_12 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 0 300 12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_13 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_14 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_15 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_16 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_17 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_18 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 18 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_19 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_20 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_21 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 21 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_22 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 1 300 22 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_23 : localCheck (wordOf 25 0b0000000000001000000000001) 6 1 1 300 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w0000000000001000000000001_24 : localCheck (wordOf 25 0b0000000000001000000000001) 6 0 0 300 24 = true := by
  decide +kernel

/-- Every phase of `0000000000001000000000001` at width 6. -/
theorem w0000000000001000000000001 : ∀ φ, φ < 25 → ∃ D rounds fuel,
    localCheck (wordOf 25 0b0000000000001000000000001) 6 D rounds fuel φ = true
  | 0, _ => ⟨0, 1, 300, w0000000000001000000000001_0⟩
  | 1, _ => ⟨0, 1, 300, w0000000000001000000000001_1⟩
  | 2, _ => ⟨0, 1, 300, w0000000000001000000000001_2⟩
  | 3, _ => ⟨0, 1, 300, w0000000000001000000000001_3⟩
  | 4, _ => ⟨0, 1, 300, w0000000000001000000000001_4⟩
  | 5, _ => ⟨0, 1, 300, w0000000000001000000000001_5⟩
  | 6, _ => ⟨0, 1, 300, w0000000000001000000000001_6⟩
  | 7, _ => ⟨0, 1, 300, w0000000000001000000000001_7⟩
  | 8, _ => ⟨0, 1, 300, w0000000000001000000000001_8⟩
  | 9, _ => ⟨0, 1, 300, w0000000000001000000000001_9⟩
  | 10, _ => ⟨0, 1, 300, w0000000000001000000000001_10⟩
  | 11, _ => ⟨1, 1, 300, w0000000000001000000000001_11⟩
  | 12, _ => ⟨0, 0, 300, w0000000000001000000000001_12⟩
  | 13, _ => ⟨0, 1, 300, w0000000000001000000000001_13⟩
  | 14, _ => ⟨0, 1, 300, w0000000000001000000000001_14⟩
  | 15, _ => ⟨0, 1, 300, w0000000000001000000000001_15⟩
  | 16, _ => ⟨0, 1, 300, w0000000000001000000000001_16⟩
  | 17, _ => ⟨0, 1, 300, w0000000000001000000000001_17⟩
  | 18, _ => ⟨0, 1, 300, w0000000000001000000000001_18⟩
  | 19, _ => ⟨0, 1, 300, w0000000000001000000000001_19⟩
  | 20, _ => ⟨0, 1, 300, w0000000000001000000000001_20⟩
  | 21, _ => ⟨0, 1, 300, w0000000000001000000000001_21⟩
  | 22, _ => ⟨0, 1, 300, w0000000000001000000000001_22⟩
  | 23, _ => ⟨1, 1, 300, w0000000000001000000000001_23⟩
  | 24, _ => ⟨0, 0, 300, w0000000000001000000000001_24⟩
  | _ + 25, h => absurd h (by omega)

/-- The blocks of this module, each as its least rotation `wordOf n bits`, with the width of its checks. -/
def sparseLocalG : List ((Nat × Nat) × Nat) := [
    ((25, 0b0000000000000100000000001), 6), ((26, 0b00000000000000100000000001), 6),
    ((27, 0b000000000000000100000000001), 6), ((25, 0b0000000000001000000000001), 6)]

theorem sparseLocalG_phases : ∀ e ∈ sparseLocalG, ∀ φ, φ < e.1.1 → ∃ D rounds fuel,
    localCheck (wordOf e.1.1 e.1.2) e.2 D rounds fuel φ = true := by
  intro e he
  simp only [sparseLocalG, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact w0000000000000100000000001
  · exact w00000000000000100000000001
  · exact w000000000000000100000000001
  · exact w0000000000001000000000001

theorem sparseLocalG_pos : ∀ e ∈ sparseLocalG, 1 ≤ e.2 ∧ 1 ≤ e.1.1 := by decide

/-- **No column repeats a block of `sparseLocalG`**: in the orbit of a row with a leftmost 1, no column reads the block
`wordOf n bits` from any time `T` on, from any phase. -/
theorem column_not_sparseLocalG (e : (Nat × Nat) × Nat) (he : e ∈ sparseLocalG) (init : Int → Bool) (m : Int)
    (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false) (k : Int) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → evolve init t k = (wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) : False :=
  column_not_local_list sparseLocalG sparseLocalG_pos sparseLocalG_phases e he init m hm hz k T shift h

/-- **The center column does not eventually repeat a block of `sparseLocalG`**, from any time on and in any
rotation. -/
theorem center_not_sparseLocalG (e : (Nat × Nat) × Nat) (he : e ∈ sparseLocalG) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → Rule30Prize.center t = (wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) :
    False :=
  center_not_local_list sparseLocalG sparseLocalG_pos sparseLocalG_phases e he T shift h

/-- The same in the kit's form `Rule30StripCertificates.EventuallyWord`. -/
theorem not_eventually_sparseLocalG (e : (Nat × Nat) × Nat) (he : e ∈ sparseLocalG) :
    ¬ Rule30StripCertificates.EventuallyWord (wordOf e.1.1 e.1.2) :=
  local_list_not_eventually sparseLocalG sparseLocalG_pos sparseLocalG_phases e he

end Rule30Open
