module

public import Rule30Open.Columns.FewBlackLatch

/-!
# `LeftLatch` for few black cells at the periods 3, 5, 6, 7 and 9

`lockFree` lists the 91 primitive blocks of the periods 3, 5, 6, 7 and 9 with both colors, one per rotation
class. For each block, every half black at no more than 6 depths, at any depths, fails the conditions of
`LeftLatch b` from every phase (`leftLatchFew_lockFree`): one `decide +kernel` per block and phase checks the tree of
`FewBlackLatch.lf`. Written by `python -m computations.few_black_left lean-latch`.

The natural-language argument is `FewBlackLatchBlocks.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlackLatch

open FewBlackLeft

/-- The block `001`, packed in `4` (bit `q` is phase `q`). -/
def b001 : List Bool := [false, false, true]

theorem packs001 : Packs b001 4 3 := ⟨rfl, by decide, by decide⟩

theorem tree001p0 : tree (fun y => lf 4 3 0 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001p1 : tree (fun y => lf 4 3 1 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree001p2 : tree (fun y => lf 4 3 2 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001` for the halves with at most 6 black cells.** -/
theorem few001 : LeftLatchFew b001 6 :=
  leftLatchFew_of packs001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 by omega) with rfl | rfl | rfl
    · exact ⟨30, 30, Nat.le_refl _, tree001p0⟩
    · exact ⟨39, 39, Nat.le_refl _, tree001p1⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001p2⟩

/-- The block `011`, packed in `6` (bit `q` is phase `q`). -/
def b011 : List Bool := [false, true, true]

theorem packs011 : Packs b011 6 3 := ⟨rfl, by decide, by decide⟩

theorem tree011p0 : tree (fun y => lf 6 3 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree011p1 : tree (fun y => lf 6 3 1 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree011p2 : tree (fun y => lf 6 3 2 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 011` for the halves with at most 6 black cells.** -/
theorem few011 : LeftLatchFew b011 6 :=
  leftLatchFew_of packs011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 by omega) with rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree011p0⟩
    · exact ⟨28, 28, Nat.le_refl _, tree011p1⟩
    · exact ⟨27, 27, Nat.le_refl _, tree011p2⟩

/-- The block `00001`, packed in `16` (bit `q` is phase `q`). -/
def b00001 : List Bool := [false, false, false, false, true]

theorem packs00001 : Packs b00001 16 5 := ⟨rfl, by decide, by decide⟩

theorem tree00001p0 : tree (fun y => lf 16 5 0 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree00001p1 : tree (fun y => lf 16 5 1 42 0 y 0) 42 6 0 0 = true := by
  decide +kernel

theorem tree00001p2 : tree (fun y => lf 16 5 2 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree00001p3 : tree (fun y => lf 16 5 3 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree00001p4 : tree (fun y => lf 16 5 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 00001` for the halves with at most 6 black cells.** -/
theorem few00001 : LeftLatchFew b00001 6 :=
  leftLatchFew_of packs00001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨29, 29, Nat.le_refl _, tree00001p0⟩
    · exact ⟨42, 42, Nat.le_refl _, tree00001p1⟩
    · exact ⟨27, 27, Nat.le_refl _, tree00001p2⟩
    · exact ⟨28, 28, Nat.le_refl _, tree00001p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree00001p4⟩

/-- The block `00011`, packed in `24` (bit `q` is phase `q`). -/
def b00011 : List Bool := [false, false, false, true, true]

theorem packs00011 : Packs b00011 24 5 := ⟨rfl, by decide, by decide⟩

theorem tree00011p0 : tree (fun y => lf 24 5 0 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree00011p1 : tree (fun y => lf 24 5 1 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree00011p2 : tree (fun y => lf 24 5 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree00011p3 : tree (fun y => lf 24 5 3 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree00011p4 : tree (fun y => lf 24 5 4 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 00011` for the halves with at most 6 black cells.** -/
theorem few00011 : LeftLatchFew b00011 6 :=
  leftLatchFew_of packs00011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨25, 25, Nat.le_refl _, tree00011p0⟩
    · exact ⟨38, 38, Nat.le_refl _, tree00011p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree00011p2⟩
    · exact ⟨27, 27, Nat.le_refl _, tree00011p3⟩
    · exact ⟨19, 19, Nat.le_refl _, tree00011p4⟩

/-- The block `00101`, packed in `20` (bit `q` is phase `q`). -/
def b00101 : List Bool := [false, false, true, false, true]

theorem packs00101 : Packs b00101 20 5 := ⟨rfl, by decide, by decide⟩

theorem tree00101p0 : tree (fun y => lf 20 5 0 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree00101p1 : tree (fun y => lf 20 5 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree00101p2 : tree (fun y => lf 20 5 2 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree00101p3 : tree (fun y => lf 20 5 3 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree00101p4 : tree (fun y => lf 20 5 4 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 00101` for the halves with at most 6 black cells.** -/
theorem few00101 : LeftLatchFew b00101 6 :=
  leftLatchFew_of packs00101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨30, 30, Nat.le_refl _, tree00101p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree00101p1⟩
    · exact ⟨24, 24, Nat.le_refl _, tree00101p2⟩
    · exact ⟨23, 23, Nat.le_refl _, tree00101p3⟩
    · exact ⟨38, 38, Nat.le_refl _, tree00101p4⟩

/-- The block `00111`, packed in `28` (bit `q` is phase `q`). -/
def b00111 : List Bool := [false, false, true, true, true]

theorem packs00111 : Packs b00111 28 5 := ⟨rfl, by decide, by decide⟩

theorem tree00111p0 : tree (fun y => lf 28 5 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree00111p1 : tree (fun y => lf 28 5 1 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree00111p2 : tree (fun y => lf 28 5 2 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree00111p3 : tree (fun y => lf 28 5 3 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree00111p4 : tree (fun y => lf 28 5 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 00111` for the halves with at most 6 black cells.** -/
theorem few00111 : LeftLatchFew b00111 6 :=
  leftLatchFew_of packs00111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree00111p0⟩
    · exact ⟨24, 24, Nat.le_refl _, tree00111p1⟩
    · exact ⟨22, 22, Nat.le_refl _, tree00111p2⟩
    · exact ⟨27, 27, Nat.le_refl _, tree00111p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree00111p4⟩

/-- The block `01011`, packed in `26` (bit `q` is phase `q`). -/
def b01011 : List Bool := [false, true, false, true, true]

theorem packs01011 : Packs b01011 26 5 := ⟨rfl, by decide, by decide⟩

theorem tree01011p0 : tree (fun y => lf 26 5 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree01011p1 : tree (fun y => lf 26 5 1 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree01011p2 : tree (fun y => lf 26 5 2 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree01011p3 : tree (fun y => lf 26 5 3 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree01011p4 : tree (fun y => lf 26 5 4 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 01011` for the halves with at most 6 black cells.** -/
theorem few01011 : LeftLatchFew b01011 6 :=
  leftLatchFew_of packs01011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree01011p0⟩
    · exact ⟨23, 23, Nat.le_refl _, tree01011p1⟩
    · exact ⟨35, 35, Nat.le_refl _, tree01011p2⟩
    · exact ⟨26, 26, Nat.le_refl _, tree01011p3⟩
    · exact ⟨28, 28, Nat.le_refl _, tree01011p4⟩

/-- The block `01111`, packed in `30` (bit `q` is phase `q`). -/
def b01111 : List Bool := [false, true, true, true, true]

theorem packs01111 : Packs b01111 30 5 := ⟨rfl, by decide, by decide⟩

theorem tree01111p0 : tree (fun y => lf 30 5 0 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree01111p1 : tree (fun y => lf 30 5 1 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree01111p2 : tree (fun y => lf 30 5 2 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree01111p3 : tree (fun y => lf 30 5 3 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree01111p4 : tree (fun y => lf 30 5 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 01111` for the halves with at most 6 black cells.** -/
theorem few01111 : LeftLatchFew b01111 6 :=
  leftLatchFew_of packs01111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨14, 14, Nat.le_refl _, tree01111p0⟩
    · exact ⟨18, 18, Nat.le_refl _, tree01111p1⟩
    · exact ⟨22, 22, Nat.le_refl _, tree01111p2⟩
    · exact ⟨22, 22, Nat.le_refl _, tree01111p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree01111p4⟩

/-- The block `000001`, packed in `32` (bit `q` is phase `q`). -/
def b000001 : List Bool := [false, false, false, false, false, true]

theorem packs000001 : Packs b000001 32 6 := ⟨rfl, by decide, by decide⟩

theorem tree000001p0 : tree (fun y => lf 32 6 0 48 0 y 0) 48 6 0 0 = true := by
  decide +kernel

theorem tree000001p1 : tree (fun y => lf 32 6 1 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000001p2 : tree (fun y => lf 32 6 2 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree000001p3 : tree (fun y => lf 32 6 3 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree000001p4 : tree (fun y => lf 32 6 4 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000001p5 : tree (fun y => lf 32 6 5 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000001` for the halves with at most 6 black cells.** -/
theorem few000001 : LeftLatchFew b000001 6 :=
  leftLatchFew_of packs000001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨48, 48, Nat.le_refl _, tree000001p0⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000001p1⟩
    · exact ⟨38, 38, Nat.le_refl _, tree000001p2⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000001p3⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000001p4⟩
    · exact ⟨20, 20, Nat.le_refl _, tree000001p5⟩

/-- The block `000011`, packed in `48` (bit `q` is phase `q`). -/
def b000011 : List Bool := [false, false, false, false, true, true]

theorem packs000011 : Packs b000011 48 6 := ⟨rfl, by decide, by decide⟩

theorem tree000011p0 : tree (fun y => lf 48 6 0 57 0 y 0) 57 6 0 0 = true := by
  decide +kernel

theorem tree000011p1 : tree (fun y => lf 48 6 1 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000011p2 : tree (fun y => lf 48 6 2 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree000011p3 : tree (fun y => lf 48 6 3 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000011p4 : tree (fun y => lf 48 6 4 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000011p5 : tree (fun y => lf 48 6 5 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000011` for the halves with at most 6 black cells.** -/
theorem few000011 : LeftLatchFew b000011 6 :=
  leftLatchFew_of packs000011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨57, 57, Nat.le_refl _, tree000011p0⟩
    · exact ⟨37, 37, Nat.le_refl _, tree000011p1⟩
    · exact ⟨36, 36, Nat.le_refl _, tree000011p2⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000011p3⟩
    · exact ⟨37, 37, Nat.le_refl _, tree000011p4⟩
    · exact ⟨17, 17, Nat.le_refl _, tree000011p5⟩

/-- The block `000101`, packed in `40` (bit `q` is phase `q`). -/
def b000101 : List Bool := [false, false, false, true, false, true]

theorem packs000101 : Packs b000101 40 6 := ⟨rfl, by decide, by decide⟩

theorem tree000101p0 : tree (fun y => lf 40 6 0 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree000101p1 : tree (fun y => lf 40 6 1 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree000101p2 : tree (fun y => lf 40 6 2 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000101p3 : tree (fun y => lf 40 6 3 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000101p4 : tree (fun y => lf 40 6 4 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000101p5 : tree (fun y => lf 40 6 5 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000101` for the halves with at most 6 black cells.** -/
theorem few000101 : LeftLatchFew b000101 6 :=
  leftLatchFew_of packs000101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨38, 38, Nat.le_refl _, tree000101p0⟩
    · exact ⟨35, 35, Nat.le_refl _, tree000101p1⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000101p2⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000101p3⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000101p4⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000101p5⟩

/-- The block `000111`, packed in `56` (bit `q` is phase `q`). -/
def b000111 : List Bool := [false, false, false, true, true, true]

theorem packs000111 : Packs b000111 56 6 := ⟨rfl, by decide, by decide⟩

theorem tree000111p0 : tree (fun y => lf 56 6 0 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000111p1 : tree (fun y => lf 56 6 1 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000111p2 : tree (fun y => lf 56 6 2 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000111p3 : tree (fun y => lf 56 6 3 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000111p4 : tree (fun y => lf 56 6 4 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000111p5 : tree (fun y => lf 56 6 5 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000111` for the halves with at most 6 black cells.** -/
theorem few000111 : LeftLatchFew b000111 6 :=
  leftLatchFew_of packs000111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨34, 34, Nat.le_refl _, tree000111p0⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000111p1⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000111p2⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000111p3⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000111p4⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000111p5⟩

/-- The block `001011`, packed in `52` (bit `q` is phase `q`). -/
def b001011 : List Bool := [false, false, true, false, true, true]

theorem packs001011 : Packs b001011 52 6 := ⟨rfl, by decide, by decide⟩

theorem tree001011p0 : tree (fun y => lf 52 6 0 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree001011p1 : tree (fun y => lf 52 6 1 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree001011p2 : tree (fun y => lf 52 6 2 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree001011p3 : tree (fun y => lf 52 6 3 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree001011p4 : tree (fun y => lf 52 6 4 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree001011p5 : tree (fun y => lf 52 6 5 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001011` for the halves with at most 6 black cells.** -/
theorem few001011 : LeftLatchFew b001011 6 :=
  leftLatchFew_of packs001011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨23, 23, Nat.le_refl _, tree001011p0⟩
    · exact ⟨20, 20, Nat.le_refl _, tree001011p1⟩
    · exact ⟨18, 18, Nat.le_refl _, tree001011p2⟩
    · exact ⟨33, 33, Nat.le_refl _, tree001011p3⟩
    · exact ⟨23, 23, Nat.le_refl _, tree001011p4⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001011p5⟩

/-- The block `001101`, packed in `44` (bit `q` is phase `q`). -/
def b001101 : List Bool := [false, false, true, true, false, true]

theorem packs001101 : Packs b001101 44 6 := ⟨rfl, by decide, by decide⟩

theorem tree001101p0 : tree (fun y => lf 44 6 0 46 0 y 0) 46 6 0 0 = true := by
  decide +kernel

theorem tree001101p1 : tree (fun y => lf 44 6 1 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree001101p2 : tree (fun y => lf 44 6 2 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree001101p3 : tree (fun y => lf 44 6 3 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree001101p4 : tree (fun y => lf 44 6 4 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree001101p5 : tree (fun y => lf 44 6 5 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001101` for the halves with at most 6 black cells.** -/
theorem few001101 : LeftLatchFew b001101 6 :=
  leftLatchFew_of packs001101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨46, 46, Nat.le_refl _, tree001101p0⟩
    · exact ⟨25, 25, Nat.le_refl _, tree001101p1⟩
    · exact ⟨37, 37, Nat.le_refl _, tree001101p2⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001101p3⟩
    · exact ⟨36, 36, Nat.le_refl _, tree001101p4⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001101p5⟩

/-- The block `001111`, packed in `60` (bit `q` is phase `q`). -/
def b001111 : List Bool := [false, false, true, true, true, true]

theorem packs001111 : Packs b001111 60 6 := ⟨rfl, by decide, by decide⟩

theorem tree001111p0 : tree (fun y => lf 60 6 0 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001111p1 : tree (fun y => lf 60 6 1 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree001111p2 : tree (fun y => lf 60 6 2 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree001111p3 : tree (fun y => lf 60 6 3 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree001111p4 : tree (fun y => lf 60 6 4 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001111p5 : tree (fun y => lf 60 6 5 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001111` for the halves with at most 6 black cells.** -/
theorem few001111 : LeftLatchFew b001111 6 :=
  leftLatchFew_of packs001111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, 27, Nat.le_refl _, tree001111p0⟩
    · exact ⟨14, 14, Nat.le_refl _, tree001111p1⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001111p2⟩
    · exact ⟨15, 15, Nat.le_refl _, tree001111p3⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001111p4⟩
    · exact ⟨18, 18, Nat.le_refl _, tree001111p5⟩

/-- The block `010111`, packed in `58` (bit `q` is phase `q`). -/
def b010111 : List Bool := [false, true, false, true, true, true]

theorem packs010111 : Packs b010111 58 6 := ⟨rfl, by decide, by decide⟩

theorem tree010111p0 : tree (fun y => lf 58 6 0 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree010111p1 : tree (fun y => lf 58 6 1 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree010111p2 : tree (fun y => lf 58 6 2 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree010111p3 : tree (fun y => lf 58 6 3 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree010111p4 : tree (fun y => lf 58 6 4 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree010111p5 : tree (fun y => lf 58 6 5 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 010111` for the halves with at most 6 black cells.** -/
theorem few010111 : LeftLatchFew b010111 6 :=
  leftLatchFew_of packs010111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨14, 14, Nat.le_refl _, tree010111p0⟩
    · exact ⟨35, 35, Nat.le_refl _, tree010111p1⟩
    · exact ⟨24, 24, Nat.le_refl _, tree010111p2⟩
    · exact ⟨15, 15, Nat.le_refl _, tree010111p3⟩
    · exact ⟨16, 16, Nat.le_refl _, tree010111p4⟩
    · exact ⟨22, 22, Nat.le_refl _, tree010111p5⟩

/-- The block `011111`, packed in `62` (bit `q` is phase `q`). -/
def b011111 : List Bool := [false, true, true, true, true, true]

theorem packs011111 : Packs b011111 62 6 := ⟨rfl, by decide, by decide⟩

theorem tree011111p0 : tree (fun y => lf 62 6 0 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree011111p1 : tree (fun y => lf 62 6 1 13 0 y 0) 13 6 0 0 = true := by
  decide +kernel

theorem tree011111p2 : tree (fun y => lf 62 6 2 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree011111p3 : tree (fun y => lf 62 6 3 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree011111p4 : tree (fun y => lf 62 6 4 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree011111p5 : tree (fun y => lf 62 6 5 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 011111` for the halves with at most 6 black cells.** -/
theorem few011111 : LeftLatchFew b011111 6 :=
  leftLatchFew_of packs011111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨16, 16, Nat.le_refl _, tree011111p0⟩
    · exact ⟨13, 13, Nat.le_refl _, tree011111p1⟩
    · exact ⟨20, 20, Nat.le_refl _, tree011111p2⟩
    · exact ⟨20, 20, Nat.le_refl _, tree011111p3⟩
    · exact ⟨20, 20, Nat.le_refl _, tree011111p4⟩
    · exact ⟨18, 18, Nat.le_refl _, tree011111p5⟩

/-- The block `0000001`, packed in `64` (bit `q` is phase `q`). -/
def b0000001 : List Bool := [false, false, false, false, false, false, true]

theorem packs0000001 : Packs b0000001 64 7 := ⟨rfl, by decide, by decide⟩

theorem tree0000001p0 : tree (fun y => lf 64 7 0 42 0 y 0) 42 6 0 0 = true := by
  decide +kernel

theorem tree0000001p1 : tree (fun y => lf 64 7 1 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree0000001p2 : tree (fun y => lf 64 7 2 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree0000001p3 : tree (fun y => lf 64 7 3 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree0000001p4 : tree (fun y => lf 64 7 4 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0000001p5 : tree (fun y => lf 64 7 5 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree0000001p6 : tree (fun y => lf 64 7 6 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0000001` for the halves with at most 6 black cells.** -/
theorem few0000001 : LeftLatchFew b0000001 6 :=
  leftLatchFew_of packs0000001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨42, 42, Nat.le_refl _, tree0000001p0⟩
    · exact ⟨34, 34, Nat.le_refl _, tree0000001p1⟩
    · exact ⟨27, 27, Nat.le_refl _, tree0000001p2⟩
    · exact ⟨31, 31, Nat.le_refl _, tree0000001p3⟩
    · exact ⟨24, 24, Nat.le_refl _, tree0000001p4⟩
    · exact ⟨31, 31, Nat.le_refl _, tree0000001p5⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0000001p6⟩

/-- The block `0000011`, packed in `96` (bit `q` is phase `q`). -/
def b0000011 : List Bool := [false, false, false, false, false, true, true]

theorem packs0000011 : Packs b0000011 96 7 := ⟨rfl, by decide, by decide⟩

theorem tree0000011p0 : tree (fun y => lf 96 7 0 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree0000011p1 : tree (fun y => lf 96 7 1 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree0000011p2 : tree (fun y => lf 96 7 2 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree0000011p3 : tree (fun y => lf 96 7 3 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree0000011p4 : tree (fun y => lf 96 7 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree0000011p5 : tree (fun y => lf 96 7 5 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree0000011p6 : tree (fun y => lf 96 7 6 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0000011` for the halves with at most 6 black cells.** -/
theorem few0000011 : LeftLatchFew b0000011 6 :=
  leftLatchFew_of packs0000011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨33, 33, Nat.le_refl _, tree0000011p0⟩
    · exact ⟨40, 40, Nat.le_refl _, tree0000011p1⟩
    · exact ⟨36, 36, Nat.le_refl _, tree0000011p2⟩
    · exact ⟨34, 34, Nat.le_refl _, tree0000011p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree0000011p4⟩
    · exact ⟨26, 26, Nat.le_refl _, tree0000011p5⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0000011p6⟩

/-- The block `0000101`, packed in `80` (bit `q` is phase `q`). -/
def b0000101 : List Bool := [false, false, false, false, true, false, true]

theorem packs0000101 : Packs b0000101 80 7 := ⟨rfl, by decide, by decide⟩

theorem tree0000101p0 : tree (fun y => lf 80 7 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0000101p1 : tree (fun y => lf 80 7 1 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree0000101p2 : tree (fun y => lf 80 7 2 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree0000101p3 : tree (fun y => lf 80 7 3 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree0000101p4 : tree (fun y => lf 80 7 4 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0000101p5 : tree (fun y => lf 80 7 5 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree0000101p6 : tree (fun y => lf 80 7 6 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0000101` for the halves with at most 6 black cells.** -/
theorem few0000101 : LeftLatchFew b0000101 6 :=
  leftLatchFew_of packs0000101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree0000101p0⟩
    · exact ⟨30, 30, Nat.le_refl _, tree0000101p1⟩
    · exact ⟨26, 26, Nat.le_refl _, tree0000101p2⟩
    · exact ⟨27, 27, Nat.le_refl _, tree0000101p3⟩
    · exact ⟨24, 24, Nat.le_refl _, tree0000101p4⟩
    · exact ⟨35, 35, Nat.le_refl _, tree0000101p5⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0000101p6⟩

/-- The block `0000111`, packed in `112` (bit `q` is phase `q`). -/
def b0000111 : List Bool := [false, false, false, false, true, true, true]

theorem packs0000111 : Packs b0000111 112 7 := ⟨rfl, by decide, by decide⟩

theorem tree0000111p0 : tree (fun y => lf 112 7 0 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree0000111p1 : tree (fun y => lf 112 7 1 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0000111p2 : tree (fun y => lf 112 7 2 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree0000111p3 : tree (fun y => lf 112 7 3 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree0000111p4 : tree (fun y => lf 112 7 4 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree0000111p5 : tree (fun y => lf 112 7 5 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree0000111p6 : tree (fun y => lf 112 7 6 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0000111` for the halves with at most 6 black cells.** -/
theorem few0000111 : LeftLatchFew b0000111 6 :=
  leftLatchFew_of packs0000111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨26, 26, Nat.le_refl _, tree0000111p0⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0000111p1⟩
    · exact ⟨23, 23, Nat.le_refl _, tree0000111p2⟩
    · exact ⟨28, 28, Nat.le_refl _, tree0000111p3⟩
    · exact ⟨15, 15, Nat.le_refl _, tree0000111p4⟩
    · exact ⟨26, 26, Nat.le_refl _, tree0000111p5⟩
    · exact ⟨24, 24, Nat.le_refl _, tree0000111p6⟩

/-- The block `0001001`, packed in `72` (bit `q` is phase `q`). -/
def b0001001 : List Bool := [false, false, false, true, false, false, true]

theorem packs0001001 : Packs b0001001 72 7 := ⟨rfl, by decide, by decide⟩

theorem tree0001001p0 : tree (fun y => lf 72 7 0 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree0001001p1 : tree (fun y => lf 72 7 1 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree0001001p2 : tree (fun y => lf 72 7 2 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree0001001p3 : tree (fun y => lf 72 7 3 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0001001p4 : tree (fun y => lf 72 7 4 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree0001001p5 : tree (fun y => lf 72 7 5 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree0001001p6 : tree (fun y => lf 72 7 6 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0001001` for the halves with at most 6 black cells.** -/
theorem few0001001 : LeftLatchFew b0001001 6 :=
  leftLatchFew_of packs0001001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨40, 40, Nat.le_refl _, tree0001001p0⟩
    · exact ⟨33, 33, Nat.le_refl _, tree0001001p1⟩
    · exact ⟨37, 37, Nat.le_refl _, tree0001001p2⟩
    · exact ⟨24, 24, Nat.le_refl _, tree0001001p3⟩
    · exact ⟨35, 35, Nat.le_refl _, tree0001001p4⟩
    · exact ⟨30, 30, Nat.le_refl _, tree0001001p5⟩
    · exact ⟨18, 18, Nat.le_refl _, tree0001001p6⟩

/-- The block `0001011`, packed in `104` (bit `q` is phase `q`). -/
def b0001011 : List Bool := [false, false, false, true, false, true, true]

theorem packs0001011 : Packs b0001011 104 7 := ⟨rfl, by decide, by decide⟩

theorem tree0001011p0 : tree (fun y => lf 104 7 0 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0001011p1 : tree (fun y => lf 104 7 1 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree0001011p2 : tree (fun y => lf 104 7 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0001011p3 : tree (fun y => lf 104 7 3 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree0001011p4 : tree (fun y => lf 104 7 4 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree0001011p5 : tree (fun y => lf 104 7 5 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree0001011p6 : tree (fun y => lf 104 7 6 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0001011` for the halves with at most 6 black cells.** -/
theorem few0001011 : LeftLatchFew b0001011 6 :=
  leftLatchFew_of packs0001011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨25, 25, Nat.le_refl _, tree0001011p0⟩
    · exact ⟨27, 27, Nat.le_refl _, tree0001011p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0001011p2⟩
    · exact ⟨36, 36, Nat.le_refl _, tree0001011p3⟩
    · exact ⟨31, 31, Nat.le_refl _, tree0001011p4⟩
    · exact ⟨23, 23, Nat.le_refl _, tree0001011p5⟩
    · exact ⟨20, 20, Nat.le_refl _, tree0001011p6⟩

/-- The block `0001101`, packed in `88` (bit `q` is phase `q`). -/
def b0001101 : List Bool := [false, false, false, true, true, false, true]

theorem packs0001101 : Packs b0001101 88 7 := ⟨rfl, by decide, by decide⟩

theorem tree0001101p0 : tree (fun y => lf 88 7 0 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree0001101p1 : tree (fun y => lf 88 7 1 44 0 y 0) 44 6 0 0 = true := by
  decide +kernel

theorem tree0001101p2 : tree (fun y => lf 88 7 2 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree0001101p3 : tree (fun y => lf 88 7 3 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree0001101p4 : tree (fun y => lf 88 7 4 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree0001101p5 : tree (fun y => lf 88 7 5 41 0 y 0) 41 6 0 0 = true := by
  decide +kernel

theorem tree0001101p6 : tree (fun y => lf 88 7 6 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0001101` for the halves with at most 6 black cells.** -/
theorem few0001101 : LeftLatchFew b0001101 6 :=
  leftLatchFew_of packs0001101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨35, 35, Nat.le_refl _, tree0001101p0⟩
    · exact ⟨44, 44, Nat.le_refl _, tree0001101p1⟩
    · exact ⟨40, 40, Nat.le_refl _, tree0001101p2⟩
    · exact ⟨32, 32, Nat.le_refl _, tree0001101p3⟩
    · exact ⟨17, 17, Nat.le_refl _, tree0001101p4⟩
    · exact ⟨41, 41, Nat.le_refl _, tree0001101p5⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0001101p6⟩

/-- The block `0001111`, packed in `120` (bit `q` is phase `q`). -/
def b0001111 : List Bool := [false, false, false, true, true, true, true]

theorem packs0001111 : Packs b0001111 120 7 := ⟨rfl, by decide, by decide⟩

theorem tree0001111p0 : tree (fun y => lf 120 7 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0001111p1 : tree (fun y => lf 120 7 1 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree0001111p2 : tree (fun y => lf 120 7 2 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree0001111p3 : tree (fun y => lf 120 7 3 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree0001111p4 : tree (fun y => lf 120 7 4 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree0001111p5 : tree (fun y => lf 120 7 5 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree0001111p6 : tree (fun y => lf 120 7 6 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0001111` for the halves with at most 6 black cells.** -/
theorem few0001111 : LeftLatchFew b0001111 6 :=
  leftLatchFew_of packs0001111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree0001111p0⟩
    · exact ⟨30, 30, Nat.le_refl _, tree0001111p1⟩
    · exact ⟨28, 28, Nat.le_refl _, tree0001111p2⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0001111p3⟩
    · exact ⟨23, 23, Nat.le_refl _, tree0001111p4⟩
    · exact ⟨32, 32, Nat.le_refl _, tree0001111p5⟩
    · exact ⟨18, 18, Nat.le_refl _, tree0001111p6⟩

/-- The block `0010011`, packed in `100` (bit `q` is phase `q`). -/
def b0010011 : List Bool := [false, false, true, false, false, true, true]

theorem packs0010011 : Packs b0010011 100 7 := ⟨rfl, by decide, by decide⟩

theorem tree0010011p0 : tree (fun y => lf 100 7 0 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree0010011p1 : tree (fun y => lf 100 7 1 41 0 y 0) 41 6 0 0 = true := by
  decide +kernel

theorem tree0010011p2 : tree (fun y => lf 100 7 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0010011p3 : tree (fun y => lf 100 7 3 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree0010011p4 : tree (fun y => lf 100 7 4 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree0010011p5 : tree (fun y => lf 100 7 5 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree0010011p6 : tree (fun y => lf 100 7 6 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0010011` for the halves with at most 6 black cells.** -/
theorem few0010011 : LeftLatchFew b0010011 6 :=
  leftLatchFew_of packs0010011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨20, 20, Nat.le_refl _, tree0010011p0⟩
    · exact ⟨41, 41, Nat.le_refl _, tree0010011p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0010011p2⟩
    · exact ⟨34, 34, Nat.le_refl _, tree0010011p3⟩
    · exact ⟨31, 31, Nat.le_refl _, tree0010011p4⟩
    · exact ⟨30, 30, Nat.le_refl _, tree0010011p5⟩
    · exact ⟨38, 38, Nat.le_refl _, tree0010011p6⟩

/-- The block `0010101`, packed in `84` (bit `q` is phase `q`). -/
def b0010101 : List Bool := [false, false, true, false, true, false, true]

theorem packs0010101 : Packs b0010101 84 7 := ⟨rfl, by decide, by decide⟩

theorem tree0010101p0 : tree (fun y => lf 84 7 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0010101p1 : tree (fun y => lf 84 7 1 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree0010101p2 : tree (fun y => lf 84 7 2 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree0010101p3 : tree (fun y => lf 84 7 3 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree0010101p4 : tree (fun y => lf 84 7 4 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0010101p5 : tree (fun y => lf 84 7 5 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree0010101p6 : tree (fun y => lf 84 7 6 47 0 y 0) 47 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0010101` for the halves with at most 6 black cells.** -/
theorem few0010101 : LeftLatchFew b0010101 6 :=
  leftLatchFew_of packs0010101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree0010101p0⟩
    · exact ⟨32, 32, Nat.le_refl _, tree0010101p1⟩
    · exact ⟨31, 31, Nat.le_refl _, tree0010101p2⟩
    · exact ⟨36, 36, Nat.le_refl _, tree0010101p3⟩
    · exact ⟨24, 24, Nat.le_refl _, tree0010101p4⟩
    · exact ⟨27, 27, Nat.le_refl _, tree0010101p5⟩
    · exact ⟨47, 47, Nat.le_refl _, tree0010101p6⟩

/-- The block `0010111`, packed in `116` (bit `q` is phase `q`). -/
def b0010111 : List Bool := [false, false, true, false, true, true, true]

theorem packs0010111 : Packs b0010111 116 7 := ⟨rfl, by decide, by decide⟩

theorem tree0010111p0 : tree (fun y => lf 116 7 0 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree0010111p1 : tree (fun y => lf 116 7 1 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree0010111p2 : tree (fun y => lf 116 7 2 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree0010111p3 : tree (fun y => lf 116 7 3 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0010111p4 : tree (fun y => lf 116 7 4 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree0010111p5 : tree (fun y => lf 116 7 5 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree0010111p6 : tree (fun y => lf 116 7 6 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0010111` for the halves with at most 6 black cells.** -/
theorem few0010111 : LeftLatchFew b0010111 6 :=
  leftLatchFew_of packs0010111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨21, 21, Nat.le_refl _, tree0010111p0⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0010111p1⟩
    · exact ⟨28, 28, Nat.le_refl _, tree0010111p2⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0010111p3⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0010111p4⟩
    · exact ⟨30, 30, Nat.le_refl _, tree0010111p5⟩
    · exact ⟨19, 19, Nat.le_refl _, tree0010111p6⟩

/-- The block `0011011`, packed in `108` (bit `q` is phase `q`). -/
def b0011011 : List Bool := [false, false, true, true, false, true, true]

theorem packs0011011 : Packs b0011011 108 7 := ⟨rfl, by decide, by decide⟩

theorem tree0011011p0 : tree (fun y => lf 108 7 0 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree0011011p1 : tree (fun y => lf 108 7 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree0011011p2 : tree (fun y => lf 108 7 2 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree0011011p3 : tree (fun y => lf 108 7 3 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree0011011p4 : tree (fun y => lf 108 7 4 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree0011011p5 : tree (fun y => lf 108 7 5 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree0011011p6 : tree (fun y => lf 108 7 6 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0011011` for the halves with at most 6 black cells.** -/
theorem few0011011 : LeftLatchFew b0011011 6 :=
  leftLatchFew_of packs0011011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨39, 39, Nat.le_refl _, tree0011011p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree0011011p1⟩
    · exact ⟨37, 37, Nat.le_refl _, tree0011011p2⟩
    · exact ⟨28, 28, Nat.le_refl _, tree0011011p3⟩
    · exact ⟨31, 31, Nat.le_refl _, tree0011011p4⟩
    · exact ⟨36, 36, Nat.le_refl _, tree0011011p5⟩
    · exact ⟨24, 24, Nat.le_refl _, tree0011011p6⟩

/-- The block `0011101`, packed in `92` (bit `q` is phase `q`). -/
def b0011101 : List Bool := [false, false, true, true, true, false, true]

theorem packs0011101 : Packs b0011101 92 7 := ⟨rfl, by decide, by decide⟩

theorem tree0011101p0 : tree (fun y => lf 92 7 0 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree0011101p1 : tree (fun y => lf 92 7 1 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0011101p2 : tree (fun y => lf 92 7 2 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0011101p3 : tree (fun y => lf 92 7 3 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree0011101p4 : tree (fun y => lf 92 7 4 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0011101p5 : tree (fun y => lf 92 7 5 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree0011101p6 : tree (fun y => lf 92 7 6 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0011101` for the halves with at most 6 black cells.** -/
theorem few0011101 : LeftLatchFew b0011101 6 :=
  leftLatchFew_of packs0011101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨26, 26, Nat.le_refl _, tree0011101p0⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0011101p1⟩
    · exact ⟨24, 24, Nat.le_refl _, tree0011101p2⟩
    · exact ⟨30, 30, Nat.le_refl _, tree0011101p3⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0011101p4⟩
    · exact ⟨26, 26, Nat.le_refl _, tree0011101p5⟩
    · exact ⟨19, 19, Nat.le_refl _, tree0011101p6⟩

/-- The block `0011111`, packed in `124` (bit `q` is phase `q`). -/
def b0011111 : List Bool := [false, false, true, true, true, true, true]

theorem packs0011111 : Packs b0011111 124 7 := ⟨rfl, by decide, by decide⟩

theorem tree0011111p0 : tree (fun y => lf 124 7 0 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree0011111p1 : tree (fun y => lf 124 7 1 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree0011111p2 : tree (fun y => lf 124 7 2 11 0 y 0) 11 6 0 0 = true := by
  decide +kernel

theorem tree0011111p3 : tree (fun y => lf 124 7 3 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0011111p4 : tree (fun y => lf 124 7 4 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree0011111p5 : tree (fun y => lf 124 7 5 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree0011111p6 : tree (fun y => lf 124 7 6 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0011111` for the halves with at most 6 black cells.** -/
theorem few0011111 : LeftLatchFew b0011111 6 :=
  leftLatchFew_of packs0011111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨21, 21, Nat.le_refl _, tree0011111p0⟩
    · exact ⟨16, 16, Nat.le_refl _, tree0011111p1⟩
    · exact ⟨11, 11, Nat.le_refl _, tree0011111p2⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0011111p3⟩
    · exact ⟨15, 15, Nat.le_refl _, tree0011111p4⟩
    · exact ⟨23, 23, Nat.le_refl _, tree0011111p5⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0011111p6⟩

/-- The block `0101011`, packed in `106` (bit `q` is phase `q`). -/
def b0101011 : List Bool := [false, true, false, true, false, true, true]

theorem packs0101011 : Packs b0101011 106 7 := ⟨rfl, by decide, by decide⟩

theorem tree0101011p0 : tree (fun y => lf 106 7 0 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree0101011p1 : tree (fun y => lf 106 7 1 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree0101011p2 : tree (fun y => lf 106 7 2 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree0101011p3 : tree (fun y => lf 106 7 3 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree0101011p4 : tree (fun y => lf 106 7 4 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree0101011p5 : tree (fun y => lf 106 7 5 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0101011p6 : tree (fun y => lf 106 7 6 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0101011` for the halves with at most 6 black cells.** -/
theorem few0101011 : LeftLatchFew b0101011 6 :=
  leftLatchFew_of packs0101011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨28, 28, Nat.le_refl _, tree0101011p0⟩
    · exact ⟨19, 19, Nat.le_refl _, tree0101011p1⟩
    · exact ⟨33, 33, Nat.le_refl _, tree0101011p2⟩
    · exact ⟨28, 28, Nat.le_refl _, tree0101011p3⟩
    · exact ⟨29, 29, Nat.le_refl _, tree0101011p4⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0101011p5⟩
    · exact ⟨29, 29, Nat.le_refl _, tree0101011p6⟩

/-- The block `0101111`, packed in `122` (bit `q` is phase `q`). -/
def b0101111 : List Bool := [false, true, false, true, true, true, true]

theorem packs0101111 : Packs b0101111 122 7 := ⟨rfl, by decide, by decide⟩

theorem tree0101111p0 : tree (fun y => lf 122 7 0 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree0101111p1 : tree (fun y => lf 122 7 1 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree0101111p2 : tree (fun y => lf 122 7 2 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree0101111p3 : tree (fun y => lf 122 7 3 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree0101111p4 : tree (fun y => lf 122 7 4 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree0101111p5 : tree (fun y => lf 122 7 5 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree0101111p6 : tree (fun y => lf 122 7 6 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0101111` for the halves with at most 6 black cells.** -/
theorem few0101111 : LeftLatchFew b0101111 6 :=
  leftLatchFew_of packs0101111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨18, 18, Nat.le_refl _, tree0101111p0⟩
    · exact ⟨17, 17, Nat.le_refl _, tree0101111p1⟩
    · exact ⟨23, 23, Nat.le_refl _, tree0101111p2⟩
    · exact ⟨24, 24, Nat.le_refl _, tree0101111p3⟩
    · exact ⟨17, 17, Nat.le_refl _, tree0101111p4⟩
    · exact ⟨28, 28, Nat.le_refl _, tree0101111p5⟩
    · exact ⟨20, 20, Nat.le_refl _, tree0101111p6⟩

/-- The block `0110111`, packed in `118` (bit `q` is phase `q`). -/
def b0110111 : List Bool := [false, true, true, false, true, true, true]

theorem packs0110111 : Packs b0110111 118 7 := ⟨rfl, by decide, by decide⟩

theorem tree0110111p0 : tree (fun y => lf 118 7 0 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree0110111p1 : tree (fun y => lf 118 7 1 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree0110111p2 : tree (fun y => lf 118 7 2 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree0110111p3 : tree (fun y => lf 118 7 3 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree0110111p4 : tree (fun y => lf 118 7 4 13 0 y 0) 13 6 0 0 = true := by
  decide +kernel

theorem tree0110111p5 : tree (fun y => lf 118 7 5 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree0110111p6 : tree (fun y => lf 118 7 6 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0110111` for the halves with at most 6 black cells.** -/
theorem few0110111 : LeftLatchFew b0110111 6 :=
  leftLatchFew_of packs0110111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨26, 26, Nat.le_refl _, tree0110111p0⟩
    · exact ⟨25, 25, Nat.le_refl _, tree0110111p1⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0110111p2⟩
    · exact ⟨21, 21, Nat.le_refl _, tree0110111p3⟩
    · exact ⟨13, 13, Nat.le_refl _, tree0110111p4⟩
    · exact ⟨32, 32, Nat.le_refl _, tree0110111p5⟩
    · exact ⟨21, 21, Nat.le_refl _, tree0110111p6⟩

/-- The block `0111111`, packed in `126` (bit `q` is phase `q`). -/
def b0111111 : List Bool := [false, true, true, true, true, true, true]

theorem packs0111111 : Packs b0111111 126 7 := ⟨rfl, by decide, by decide⟩

theorem tree0111111p0 : tree (fun y => lf 126 7 0 12 0 y 0) 12 6 0 0 = true := by
  decide +kernel

theorem tree0111111p1 : tree (fun y => lf 126 7 1 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree0111111p2 : tree (fun y => lf 126 7 2 12 0 y 0) 12 6 0 0 = true := by
  decide +kernel

theorem tree0111111p3 : tree (fun y => lf 126 7 3 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree0111111p4 : tree (fun y => lf 126 7 4 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree0111111p5 : tree (fun y => lf 126 7 5 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree0111111p6 : tree (fun y => lf 126 7 6 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 0111111` for the halves with at most 6 black cells.** -/
theorem few0111111 : LeftLatchFew b0111111 6 :=
  leftLatchFew_of packs0111111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨12, 12, Nat.le_refl _, tree0111111p0⟩
    · exact ⟨18, 18, Nat.le_refl _, tree0111111p1⟩
    · exact ⟨12, 12, Nat.le_refl _, tree0111111p2⟩
    · exact ⟨16, 16, Nat.le_refl _, tree0111111p3⟩
    · exact ⟨15, 15, Nat.le_refl _, tree0111111p4⟩
    · exact ⟨23, 23, Nat.le_refl _, tree0111111p5⟩
    · exact ⟨22, 22, Nat.le_refl _, tree0111111p6⟩

/-- The block `000000001`, packed in `256` (bit `q` is phase `q`). -/
def b000000001 : List Bool := [false, false, false, false, false, false, false, false, true]

theorem packs000000001 : Packs b000000001 256 9 := ⟨rfl, by decide, by decide⟩

theorem tree000000001p0 : tree (fun y => lf 256 9 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree000000001p1 : tree (fun y => lf 256 9 1 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000000001p2 : tree (fun y => lf 256 9 2 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000000001p3 : tree (fun y => lf 256 9 3 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000000001p4 : tree (fun y => lf 256 9 4 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000000001p5 : tree (fun y => lf 256 9 5 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000000001p6 : tree (fun y => lf 256 9 6 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000000001p7 : tree (fun y => lf 256 9 7 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000000001p8 : tree (fun y => lf 256 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000000001` for the halves with at most 6 black cells.** -/
theorem few000000001 : LeftLatchFew b000000001 6 :=
  leftLatchFew_of packs000000001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree000000001p0⟩
    · exact ⟨34, 34, Nat.le_refl _, tree000000001p1⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000000001p2⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000000001p3⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000000001p4⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000000001p5⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000000001p6⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000000001p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000000001p8⟩

/-- The block `000000011`, packed in `384` (bit `q` is phase `q`). -/
def b000000011 : List Bool := [false, false, false, false, false, false, false, true, true]

theorem packs000000011 : Packs b000000011 384 9 := ⟨rfl, by decide, by decide⟩

theorem tree000000011p0 : tree (fun y => lf 384 9 0 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000000011p1 : tree (fun y => lf 384 9 1 46 0 y 0) 46 6 0 0 = true := by
  decide +kernel

theorem tree000000011p2 : tree (fun y => lf 384 9 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000000011p3 : tree (fun y => lf 384 9 3 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree000000011p4 : tree (fun y => lf 384 9 4 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree000000011p5 : tree (fun y => lf 384 9 5 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000000011p6 : tree (fun y => lf 384 9 6 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000000011p7 : tree (fun y => lf 384 9 7 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000000011p8 : tree (fun y => lf 384 9 8 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000000011` for the halves with at most 6 black cells.** -/
theorem few000000011 : LeftLatchFew b000000011 6 :=
  leftLatchFew_of packs000000011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨33, 33, Nat.le_refl _, tree000000011p0⟩
    · exact ⟨46, 46, Nat.le_refl _, tree000000011p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000000011p2⟩
    · exact ⟨35, 35, Nat.le_refl _, tree000000011p3⟩
    · exact ⟨36, 36, Nat.le_refl _, tree000000011p4⟩
    · exact ⟨37, 37, Nat.le_refl _, tree000000011p5⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000000011p6⟩
    · exact ⟨37, 37, Nat.le_refl _, tree000000011p7⟩
    · exact ⟨17, 17, Nat.le_refl _, tree000000011p8⟩

/-- The block `000000101`, packed in `320` (bit `q` is phase `q`). -/
def b000000101 : List Bool := [false, false, false, false, false, false, true, false, true]

theorem packs000000101 : Packs b000000101 320 9 := ⟨rfl, by decide, by decide⟩

theorem tree000000101p0 : tree (fun y => lf 320 9 0 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000000101p1 : tree (fun y => lf 320 9 1 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000000101p2 : tree (fun y => lf 320 9 2 42 0 y 0) 42 6 0 0 = true := by
  decide +kernel

theorem tree000000101p3 : tree (fun y => lf 320 9 3 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000000101p4 : tree (fun y => lf 320 9 4 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree000000101p5 : tree (fun y => lf 320 9 5 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000000101p6 : tree (fun y => lf 320 9 6 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000000101p7 : tree (fun y => lf 320 9 7 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree000000101p8 : tree (fun y => lf 320 9 8 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000000101` for the halves with at most 6 black cells.** -/
theorem few000000101 : LeftLatchFew b000000101 6 :=
  leftLatchFew_of packs000000101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, 27, Nat.le_refl _, tree000000101p0⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000000101p1⟩
    · exact ⟨42, 42, Nat.le_refl _, tree000000101p2⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000000101p3⟩
    · exact ⟨39, 39, Nat.le_refl _, tree000000101p4⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000000101p5⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000000101p6⟩
    · exact ⟨35, 35, Nat.le_refl _, tree000000101p7⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000000101p8⟩

/-- The block `000000111`, packed in `448` (bit `q` is phase `q`). -/
def b000000111 : List Bool := [false, false, false, false, false, false, true, true, true]

theorem packs000000111 : Packs b000000111 448 9 := ⟨rfl, by decide, by decide⟩

theorem tree000000111p0 : tree (fun y => lf 448 9 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree000000111p1 : tree (fun y => lf 448 9 1 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000000111p2 : tree (fun y => lf 448 9 2 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000000111p3 : tree (fun y => lf 448 9 3 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000000111p4 : tree (fun y => lf 448 9 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000000111p5 : tree (fun y => lf 448 9 5 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000000111p6 : tree (fun y => lf 448 9 6 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree000000111p7 : tree (fun y => lf 448 9 7 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000000111p8 : tree (fun y => lf 448 9 8 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000000111` for the halves with at most 6 black cells.** -/
theorem few000000111 : LeftLatchFew b000000111 6 :=
  leftLatchFew_of packs000000111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree000000111p0⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000000111p1⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000000111p2⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000000111p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000000111p4⟩
    · exact ⟨37, 37, Nat.le_refl _, tree000000111p5⟩
    · exact ⟨24, 24, Nat.le_refl _, tree000000111p6⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000000111p7⟩
    · exact ⟨24, 24, Nat.le_refl _, tree000000111p8⟩

/-- The block `000001001`, packed in `288` (bit `q` is phase `q`). -/
def b000001001 : List Bool := [false, false, false, false, false, true, false, false, true]

theorem packs000001001 : Packs b000001001 288 9 := ⟨rfl, by decide, by decide⟩

theorem tree000001001p0 : tree (fun y => lf 288 9 0 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000001001p1 : tree (fun y => lf 288 9 1 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000001001p2 : tree (fun y => lf 288 9 2 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000001001p3 : tree (fun y => lf 288 9 3 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000001001p4 : tree (fun y => lf 288 9 4 46 0 y 0) 46 6 0 0 = true := by
  decide +kernel

theorem tree000001001p5 : tree (fun y => lf 288 9 5 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree000001001p6 : tree (fun y => lf 288 9 6 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree000001001p7 : tree (fun y => lf 288 9 7 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000001001p8 : tree (fun y => lf 288 9 8 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000001001` for the halves with at most 6 black cells.** -/
theorem few000001001 : LeftLatchFew b000001001 6 :=
  leftLatchFew_of packs000001001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨37, 37, Nat.le_refl _, tree000001001p0⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000001001p1⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000001001p2⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000001001p3⟩
    · exact ⟨46, 46, Nat.le_refl _, tree000001001p4⟩
    · exact ⟨20, 20, Nat.le_refl _, tree000001001p5⟩
    · exact ⟨36, 36, Nat.le_refl _, tree000001001p6⟩
    · exact ⟨37, 37, Nat.le_refl _, tree000001001p7⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000001001p8⟩

/-- The block `000001011`, packed in `416` (bit `q` is phase `q`). -/
def b000001011 : List Bool := [false, false, false, false, false, true, false, true, true]

theorem packs000001011 : Packs b000001011 416 9 := ⟨rfl, by decide, by decide⟩

theorem tree000001011p0 : tree (fun y => lf 416 9 0 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000001011p1 : tree (fun y => lf 416 9 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000001011p2 : tree (fun y => lf 416 9 2 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000001011p3 : tree (fun y => lf 416 9 3 48 0 y 0) 48 6 0 0 = true := by
  decide +kernel

theorem tree000001011p4 : tree (fun y => lf 416 9 4 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree000001011p5 : tree (fun y => lf 416 9 5 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000001011p6 : tree (fun y => lf 416 9 6 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree000001011p7 : tree (fun y => lf 416 9 7 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000001011p8 : tree (fun y => lf 416 9 8 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000001011` for the halves with at most 6 black cells.** -/
theorem few000001011 : LeftLatchFew b000001011 6 :=
  leftLatchFew_of packs000001011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨29, 29, Nat.le_refl _, tree000001011p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000001011p1⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000001011p2⟩
    · exact ⟨48, 48, Nat.le_refl _, tree000001011p3⟩
    · exact ⟨35, 35, Nat.le_refl _, tree000001011p4⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000001011p5⟩
    · exact ⟨24, 24, Nat.le_refl _, tree000001011p6⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000001011p7⟩
    · exact ⟨15, 15, Nat.le_refl _, tree000001011p8⟩

/-- The block `000001101`, packed in `352` (bit `q` is phase `q`). -/
def b000001101 : List Bool := [false, false, false, false, false, true, true, false, true]

theorem packs000001101 : Packs b000001101 352 9 := ⟨rfl, by decide, by decide⟩

theorem tree000001101p0 : tree (fun y => lf 352 9 0 45 0 y 0) 45 6 0 0 = true := by
  decide +kernel

theorem tree000001101p1 : tree (fun y => lf 352 9 1 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree000001101p2 : tree (fun y => lf 352 9 2 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000001101p3 : tree (fun y => lf 352 9 3 43 0 y 0) 43 6 0 0 = true := by
  decide +kernel

theorem tree000001101p4 : tree (fun y => lf 352 9 4 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree000001101p5 : tree (fun y => lf 352 9 5 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000001101p6 : tree (fun y => lf 352 9 6 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree000001101p7 : tree (fun y => lf 352 9 7 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree000001101p8 : tree (fun y => lf 352 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000001101` for the halves with at most 6 black cells.** -/
theorem few000001101 : LeftLatchFew b000001101 6 :=
  leftLatchFew_of packs000001101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨45, 45, Nat.le_refl _, tree000001101p0⟩
    · exact ⟨38, 38, Nat.le_refl _, tree000001101p1⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000001101p2⟩
    · exact ⟨43, 43, Nat.le_refl _, tree000001101p3⟩
    · exact ⟨35, 35, Nat.le_refl _, tree000001101p4⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000001101p5⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000001101p6⟩
    · exact ⟨36, 36, Nat.le_refl _, tree000001101p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000001101p8⟩

/-- The block `000001111`, packed in `480` (bit `q` is phase `q`). -/
def b000001111 : List Bool := [false, false, false, false, false, true, true, true, true]

theorem packs000001111 : Packs b000001111 480 9 := ⟨rfl, by decide, by decide⟩

theorem tree000001111p0 : tree (fun y => lf 480 9 0 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000001111p1 : tree (fun y => lf 480 9 1 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000001111p2 : tree (fun y => lf 480 9 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000001111p3 : tree (fun y => lf 480 9 3 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree000001111p4 : tree (fun y => lf 480 9 4 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree000001111p5 : tree (fun y => lf 480 9 5 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree000001111p6 : tree (fun y => lf 480 9 6 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree000001111p7 : tree (fun y => lf 480 9 7 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree000001111p8 : tree (fun y => lf 480 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000001111` for the halves with at most 6 black cells.** -/
theorem few000001111 : LeftLatchFew b000001111 6 :=
  leftLatchFew_of packs000001111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨32, 32, Nat.le_refl _, tree000001111p0⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000001111p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000001111p2⟩
    · exact ⟨20, 20, Nat.le_refl _, tree000001111p3⟩
    · exact ⟨20, 20, Nat.le_refl _, tree000001111p4⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000001111p5⟩
    · exact ⟨16, 16, Nat.le_refl _, tree000001111p6⟩
    · exact ⟨24, 24, Nat.le_refl _, tree000001111p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000001111p8⟩

/-- The block `000010001`, packed in `272` (bit `q` is phase `q`). -/
def b000010001 : List Bool := [false, false, false, false, true, false, false, false, true]

theorem packs000010001 : Packs b000010001 272 9 := ⟨rfl, by decide, by decide⟩

theorem tree000010001p0 : tree (fun y => lf 272 9 0 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000010001p1 : tree (fun y => lf 272 9 1 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree000010001p2 : tree (fun y => lf 272 9 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000010001p3 : tree (fun y => lf 272 9 3 42 0 y 0) 42 6 0 0 = true := by
  decide +kernel

theorem tree000010001p4 : tree (fun y => lf 272 9 4 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree000010001p5 : tree (fun y => lf 272 9 5 44 0 y 0) 44 6 0 0 = true := by
  decide +kernel

theorem tree000010001p6 : tree (fun y => lf 272 9 6 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree000010001p7 : tree (fun y => lf 272 9 7 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000010001p8 : tree (fun y => lf 272 9 8 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000010001` for the halves with at most 6 black cells.** -/
theorem few000010001 : LeftLatchFew b000010001 6 :=
  leftLatchFew_of packs000010001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨32, 32, Nat.le_refl _, tree000010001p0⟩
    · exact ⟨36, 36, Nat.le_refl _, tree000010001p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000010001p2⟩
    · exact ⟨42, 42, Nat.le_refl _, tree000010001p3⟩
    · exact ⟨20, 20, Nat.le_refl _, tree000010001p4⟩
    · exact ⟨44, 44, Nat.le_refl _, tree000010001p5⟩
    · exact ⟨39, 39, Nat.le_refl _, tree000010001p6⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000010001p7⟩
    · exact ⟨20, 20, Nat.le_refl _, tree000010001p8⟩

/-- The block `000010011`, packed in `400` (bit `q` is phase `q`). -/
def b000010011 : List Bool := [false, false, false, false, true, false, false, true, true]

theorem packs000010011 : Packs b000010011 400 9 := ⟨rfl, by decide, by decide⟩

theorem tree000010011p0 : tree (fun y => lf 400 9 0 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000010011p1 : tree (fun y => lf 400 9 1 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree000010011p2 : tree (fun y => lf 400 9 2 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000010011p3 : tree (fun y => lf 400 9 3 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree000010011p4 : tree (fun y => lf 400 9 4 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree000010011p5 : tree (fun y => lf 400 9 5 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree000010011p6 : tree (fun y => lf 400 9 6 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree000010011p7 : tree (fun y => lf 400 9 7 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000010011p8 : tree (fun y => lf 400 9 8 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000010011` for the halves with at most 6 black cells.** -/
theorem few000010011 : LeftLatchFew b000010011 6 :=
  leftLatchFew_of packs000010011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨31, 31, Nat.le_refl _, tree000010011p0⟩
    · exact ⟨40, 40, Nat.le_refl _, tree000010011p1⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000010011p2⟩
    · exact ⟨40, 40, Nat.le_refl _, tree000010011p3⟩
    · exact ⟨20, 20, Nat.le_refl _, tree000010011p4⟩
    · exact ⟨39, 39, Nat.le_refl _, tree000010011p5⟩
    · exact ⟨35, 35, Nat.le_refl _, tree000010011p6⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000010011p7⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000010011p8⟩

/-- The block `000010101`, packed in `336` (bit `q` is phase `q`). -/
def b000010101 : List Bool := [false, false, false, false, true, false, true, false, true]

theorem packs000010101 : Packs b000010101 336 9 := ⟨rfl, by decide, by decide⟩

theorem tree000010101p0 : tree (fun y => lf 336 9 0 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000010101p1 : tree (fun y => lf 336 9 1 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000010101p2 : tree (fun y => lf 336 9 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000010101p3 : tree (fun y => lf 336 9 3 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000010101p4 : tree (fun y => lf 336 9 4 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000010101p5 : tree (fun y => lf 336 9 5 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree000010101p6 : tree (fun y => lf 336 9 6 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000010101p7 : tree (fun y => lf 336 9 7 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000010101p8 : tree (fun y => lf 336 9 8 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000010101` for the halves with at most 6 black cells.** -/
theorem few000010101 : LeftLatchFew b000010101 6 :=
  leftLatchFew_of packs000010101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨25, 25, Nat.le_refl _, tree000010101p0⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000010101p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000010101p2⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000010101p3⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000010101p4⟩
    · exact ⟨35, 35, Nat.le_refl _, tree000010101p5⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000010101p6⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000010101p7⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000010101p8⟩

/-- The block `000010111`, packed in `464` (bit `q` is phase `q`). -/
def b000010111 : List Bool := [false, false, false, false, true, false, true, true, true]

theorem packs000010111 : Packs b000010111 464 9 := ⟨rfl, by decide, by decide⟩

theorem tree000010111p0 : tree (fun y => lf 464 9 0 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree000010111p1 : tree (fun y => lf 464 9 1 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000010111p2 : tree (fun y => lf 464 9 2 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000010111p3 : tree (fun y => lf 464 9 3 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree000010111p4 : tree (fun y => lf 464 9 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000010111p5 : tree (fun y => lf 464 9 5 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000010111p6 : tree (fun y => lf 464 9 6 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000010111p7 : tree (fun y => lf 464 9 7 47 0 y 0) 47 6 0 0 = true := by
  decide +kernel

theorem tree000010111p8 : tree (fun y => lf 464 9 8 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000010111` for the halves with at most 6 black cells.** -/
theorem few000010111 : LeftLatchFew b000010111 6 :=
  leftLatchFew_of packs000010111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨35, 35, Nat.le_refl _, tree000010111p0⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000010111p1⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000010111p2⟩
    · exact ⟨17, 17, Nat.le_refl _, tree000010111p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000010111p4⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000010111p5⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000010111p6⟩
    · exact ⟨47, 47, Nat.le_refl _, tree000010111p7⟩
    · exact ⟨24, 24, Nat.le_refl _, tree000010111p8⟩

/-- The block `000011001`, packed in `304` (bit `q` is phase `q`). -/
def b000011001 : List Bool := [false, false, false, false, true, true, false, false, true]

theorem packs000011001 : Packs b000011001 304 9 := ⟨rfl, by decide, by decide⟩

theorem tree000011001p0 : tree (fun y => lf 304 9 0 47 0 y 0) 47 6 0 0 = true := by
  decide +kernel

theorem tree000011001p1 : tree (fun y => lf 304 9 1 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree000011001p2 : tree (fun y => lf 304 9 2 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree000011001p3 : tree (fun y => lf 304 9 3 47 0 y 0) 47 6 0 0 = true := by
  decide +kernel

theorem tree000011001p4 : tree (fun y => lf 304 9 4 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000011001p5 : tree (fun y => lf 304 9 5 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000011001p6 : tree (fun y => lf 304 9 6 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000011001p7 : tree (fun y => lf 304 9 7 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000011001p8 : tree (fun y => lf 304 9 8 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000011001` for the halves with at most 6 black cells.** -/
theorem few000011001 : LeftLatchFew b000011001 6 :=
  leftLatchFew_of packs000011001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨47, 47, Nat.le_refl _, tree000011001p0⟩
    · exact ⟨40, 40, Nat.le_refl _, tree000011001p1⟩
    · exact ⟨39, 39, Nat.le_refl _, tree000011001p2⟩
    · exact ⟨47, 47, Nat.le_refl _, tree000011001p3⟩
    · exact ⟨37, 37, Nat.le_refl _, tree000011001p4⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000011001p5⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000011001p6⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000011001p7⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000011001p8⟩

/-- The block `000011011`, packed in `432` (bit `q` is phase `q`). -/
def b000011011 : List Bool := [false, false, false, false, true, true, false, true, true]

theorem packs000011011 : Packs b000011011 432 9 := ⟨rfl, by decide, by decide⟩

theorem tree000011011p0 : tree (fun y => lf 432 9 0 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree000011011p1 : tree (fun y => lf 432 9 1 41 0 y 0) 41 6 0 0 = true := by
  decide +kernel

theorem tree000011011p2 : tree (fun y => lf 432 9 2 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree000011011p3 : tree (fun y => lf 432 9 3 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000011011p4 : tree (fun y => lf 432 9 4 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000011011p5 : tree (fun y => lf 432 9 5 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000011011p6 : tree (fun y => lf 432 9 6 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000011011p7 : tree (fun y => lf 432 9 7 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000011011p8 : tree (fun y => lf 432 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000011011` for the halves with at most 6 black cells.** -/
theorem few000011011 : LeftLatchFew b000011011 6 :=
  leftLatchFew_of packs000011011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨36, 36, Nat.le_refl _, tree000011011p0⟩
    · exact ⟨41, 41, Nat.le_refl _, tree000011011p1⟩
    · exact ⟨38, 38, Nat.le_refl _, tree000011011p2⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000011011p3⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000011011p4⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000011011p5⟩
    · exact ⟨34, 34, Nat.le_refl _, tree000011011p6⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000011011p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000011011p8⟩

/-- The block `000011101`, packed in `368` (bit `q` is phase `q`). -/
def b000011101 : List Bool := [false, false, false, false, true, true, true, false, true]

theorem packs000011101 : Packs b000011101 368 9 := ⟨rfl, by decide, by decide⟩

theorem tree000011101p0 : tree (fun y => lf 368 9 0 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000011101p1 : tree (fun y => lf 368 9 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000011101p2 : tree (fun y => lf 368 9 2 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000011101p3 : tree (fun y => lf 368 9 3 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000011101p4 : tree (fun y => lf 368 9 4 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000011101p5 : tree (fun y => lf 368 9 5 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree000011101p6 : tree (fun y => lf 368 9 6 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree000011101p7 : tree (fun y => lf 368 9 7 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000011101p8 : tree (fun y => lf 368 9 8 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000011101` for the halves with at most 6 black cells.** -/
theorem few000011101 : LeftLatchFew b000011101 6 :=
  leftLatchFew_of packs000011101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨28, 28, Nat.le_refl _, tree000011101p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000011101p1⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000011101p2⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000011101p3⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000011101p4⟩
    · exact ⟨38, 38, Nat.le_refl _, tree000011101p5⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000011101p6⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000011101p7⟩
    · exact ⟨24, 24, Nat.le_refl _, tree000011101p8⟩

/-- The block `000011111`, packed in `496` (bit `q` is phase `q`). -/
def b000011111 : List Bool := [false, false, false, false, true, true, true, true, true]

theorem packs000011111 : Packs b000011111 496 9 := ⟨rfl, by decide, by decide⟩

theorem tree000011111p0 : tree (fun y => lf 496 9 0 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree000011111p1 : tree (fun y => lf 496 9 1 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000011111p2 : tree (fun y => lf 496 9 2 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree000011111p3 : tree (fun y => lf 496 9 3 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree000011111p4 : tree (fun y => lf 496 9 4 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree000011111p5 : tree (fun y => lf 496 9 5 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000011111p6 : tree (fun y => lf 496 9 6 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree000011111p7 : tree (fun y => lf 496 9 7 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree000011111p8 : tree (fun y => lf 496 9 8 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000011111` for the halves with at most 6 black cells.** -/
theorem few000011111 : LeftLatchFew b000011111 6 :=
  leftLatchFew_of packs000011111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨23, 23, Nat.le_refl _, tree000011111p0⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000011111p1⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000011111p2⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000011111p3⟩
    · exact ⟨14, 14, Nat.le_refl _, tree000011111p4⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000011111p5⟩
    · exact ⟨18, 18, Nat.le_refl _, tree000011111p6⟩
    · exact ⟨18, 18, Nat.le_refl _, tree000011111p7⟩
    · exact ⟨15, 15, Nat.le_refl _, tree000011111p8⟩

/-- The block `000100011`, packed in `392` (bit `q` is phase `q`). -/
def b000100011 : List Bool := [false, false, false, true, false, false, false, true, true]

theorem packs000100011 : Packs b000100011 392 9 := ⟨rfl, by decide, by decide⟩

theorem tree000100011p0 : tree (fun y => lf 392 9 0 41 0 y 0) 41 6 0 0 = true := by
  decide +kernel

theorem tree000100011p1 : tree (fun y => lf 392 9 1 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000100011p2 : tree (fun y => lf 392 9 2 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000100011p3 : tree (fun y => lf 392 9 3 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree000100011p4 : tree (fun y => lf 392 9 4 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000100011p5 : tree (fun y => lf 392 9 5 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree000100011p6 : tree (fun y => lf 392 9 6 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000100011p7 : tree (fun y => lf 392 9 7 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000100011p8 : tree (fun y => lf 392 9 8 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000100011` for the halves with at most 6 black cells.** -/
theorem few000100011 : LeftLatchFew b000100011 6 :=
  leftLatchFew_of packs000100011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨41, 41, Nat.le_refl _, tree000100011p0⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000100011p1⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000100011p2⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000100011p3⟩
    · exact ⟨37, 37, Nat.le_refl _, tree000100011p4⟩
    · exact ⟨39, 39, Nat.le_refl _, tree000100011p5⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000100011p6⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000100011p7⟩
    · exact ⟨17, 17, Nat.le_refl _, tree000100011p8⟩

/-- The block `000100101`, packed in `328` (bit `q` is phase `q`). -/
def b000100101 : List Bool := [false, false, false, true, false, false, true, false, true]

theorem packs000100101 : Packs b000100101 328 9 := ⟨rfl, by decide, by decide⟩

theorem tree000100101p0 : tree (fun y => lf 328 9 0 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree000100101p1 : tree (fun y => lf 328 9 1 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000100101p2 : tree (fun y => lf 328 9 2 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000100101p3 : tree (fun y => lf 328 9 3 41 0 y 0) 41 6 0 0 = true := by
  decide +kernel

theorem tree000100101p4 : tree (fun y => lf 328 9 4 42 0 y 0) 42 6 0 0 = true := by
  decide +kernel

theorem tree000100101p5 : tree (fun y => lf 328 9 5 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000100101p6 : tree (fun y => lf 328 9 6 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000100101p7 : tree (fun y => lf 328 9 7 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000100101p8 : tree (fun y => lf 328 9 8 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000100101` for the halves with at most 6 black cells.** -/
theorem few000100101 : LeftLatchFew b000100101 6 :=
  leftLatchFew_of packs000100101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨36, 36, Nat.le_refl _, tree000100101p0⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000100101p1⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000100101p2⟩
    · exact ⟨41, 41, Nat.le_refl _, tree000100101p3⟩
    · exact ⟨42, 42, Nat.le_refl _, tree000100101p4⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000100101p5⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000100101p6⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000100101p7⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000100101p8⟩

/-- The block `000100111`, packed in `456` (bit `q` is phase `q`). -/
def b000100111 : List Bool := [false, false, false, true, false, false, true, true, true]

theorem packs000100111 : Packs b000100111 456 9 := ⟨rfl, by decide, by decide⟩

theorem tree000100111p0 : tree (fun y => lf 456 9 0 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000100111p1 : tree (fun y => lf 456 9 1 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000100111p2 : tree (fun y => lf 456 9 2 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree000100111p3 : tree (fun y => lf 456 9 3 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree000100111p4 : tree (fun y => lf 456 9 4 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree000100111p5 : tree (fun y => lf 456 9 5 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000100111p6 : tree (fun y => lf 456 9 6 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree000100111p7 : tree (fun y => lf 456 9 7 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree000100111p8 : tree (fun y => lf 456 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000100111` for the halves with at most 6 black cells.** -/
theorem few000100111 : LeftLatchFew b000100111 6 :=
  leftLatchFew_of packs000100111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨26, 26, Nat.le_refl _, tree000100111p0⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000100111p1⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000100111p2⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000100111p3⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000100111p4⟩
    · exact ⟨34, 34, Nat.le_refl _, tree000100111p5⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000100111p6⟩
    · exact ⟨36, 36, Nat.le_refl _, tree000100111p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000100111p8⟩

/-- The block `000101001`, packed in `296` (bit `q` is phase `q`). -/
def b000101001 : List Bool := [false, false, false, true, false, true, false, false, true]

theorem packs000101001 : Packs b000101001 296 9 := ⟨rfl, by decide, by decide⟩

theorem tree000101001p0 : tree (fun y => lf 296 9 0 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000101001p1 : tree (fun y => lf 296 9 1 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000101001p2 : tree (fun y => lf 296 9 2 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000101001p3 : tree (fun y => lf 296 9 3 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000101001p4 : tree (fun y => lf 296 9 4 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000101001p5 : tree (fun y => lf 296 9 5 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000101001p6 : tree (fun y => lf 296 9 6 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000101001p7 : tree (fun y => lf 296 9 7 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000101001p8 : tree (fun y => lf 296 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000101001` for the halves with at most 6 black cells.** -/
theorem few000101001 : LeftLatchFew b000101001 6 :=
  leftLatchFew_of packs000101001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨33, 33, Nat.le_refl _, tree000101001p0⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000101001p1⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000101001p2⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000101001p3⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000101001p4⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000101001p5⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000101001p6⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000101001p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000101001p8⟩

/-- The block `000101011`, packed in `424` (bit `q` is phase `q`). -/
def b000101011 : List Bool := [false, false, false, true, false, true, false, true, true]

theorem packs000101011 : Packs b000101011 424 9 := ⟨rfl, by decide, by decide⟩

theorem tree000101011p0 : tree (fun y => lf 424 9 0 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000101011p1 : tree (fun y => lf 424 9 1 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000101011p2 : tree (fun y => lf 424 9 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000101011p3 : tree (fun y => lf 424 9 3 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000101011p4 : tree (fun y => lf 424 9 4 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree000101011p5 : tree (fun y => lf 424 9 5 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree000101011p6 : tree (fun y => lf 424 9 6 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000101011p7 : tree (fun y => lf 424 9 7 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000101011p8 : tree (fun y => lf 424 9 8 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000101011` for the halves with at most 6 black cells.** -/
theorem few000101011 : LeftLatchFew b000101011 6 :=
  leftLatchFew_of packs000101011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨31, 31, Nat.le_refl _, tree000101011p0⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000101011p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000101011p2⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000101011p3⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000101011p4⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000101011p5⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000101011p6⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000101011p7⟩
    · exact ⟨18, 18, Nat.le_refl _, tree000101011p8⟩

/-- The block `000101101`, packed in `360` (bit `q` is phase `q`). -/
def b000101101 : List Bool := [false, false, false, true, false, true, true, false, true]

theorem packs000101101 : Packs b000101101 360 9 := ⟨rfl, by decide, by decide⟩

theorem tree000101101p0 : tree (fun y => lf 360 9 0 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000101101p1 : tree (fun y => lf 360 9 1 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree000101101p2 : tree (fun y => lf 360 9 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000101101p3 : tree (fun y => lf 360 9 3 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree000101101p4 : tree (fun y => lf 360 9 4 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000101101p5 : tree (fun y => lf 360 9 5 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000101101p6 : tree (fun y => lf 360 9 6 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree000101101p7 : tree (fun y => lf 360 9 7 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000101101p8 : tree (fun y => lf 360 9 8 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000101101` for the halves with at most 6 black cells.** -/
theorem few000101101 : LeftLatchFew b000101101 6 :=
  leftLatchFew_of packs000101101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨30, 30, Nat.le_refl _, tree000101101p0⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000101101p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000101101p2⟩
    · exact ⟨24, 24, Nat.le_refl _, tree000101101p3⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000101101p4⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000101101p5⟩
    · exact ⟨17, 17, Nat.le_refl _, tree000101101p6⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000101101p7⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000101101p8⟩

/-- The block `000101111`, packed in `488` (bit `q` is phase `q`). -/
def b000101111 : List Bool := [false, false, false, true, false, true, true, true, true]

theorem packs000101111 : Packs b000101111 488 9 := ⟨rfl, by decide, by decide⟩

theorem tree000101111p0 : tree (fun y => lf 488 9 0 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000101111p1 : tree (fun y => lf 488 9 1 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree000101111p2 : tree (fun y => lf 488 9 2 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree000101111p3 : tree (fun y => lf 488 9 3 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree000101111p4 : tree (fun y => lf 488 9 4 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree000101111p5 : tree (fun y => lf 488 9 5 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000101111p6 : tree (fun y => lf 488 9 6 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree000101111p7 : tree (fun y => lf 488 9 7 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000101111p8 : tree (fun y => lf 488 9 8 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000101111` for the halves with at most 6 black cells.** -/
theorem few000101111 : LeftLatchFew b000101111 6 :=
  leftLatchFew_of packs000101111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨33, 33, Nat.le_refl _, tree000101111p0⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000101111p1⟩
    · exact ⟨15, 15, Nat.le_refl _, tree000101111p2⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000101111p3⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000101111p4⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000101111p5⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000101111p6⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000101111p7⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000101111p8⟩

/-- The block `000110011`, packed in `408` (bit `q` is phase `q`). -/
def b000110011 : List Bool := [false, false, false, true, true, false, false, true, true]

theorem packs000110011 : Packs b000110011 408 9 := ⟨rfl, by decide, by decide⟩

theorem tree000110011p0 : tree (fun y => lf 408 9 0 45 0 y 0) 45 6 0 0 = true := by
  decide +kernel

theorem tree000110011p1 : tree (fun y => lf 408 9 1 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000110011p2 : tree (fun y => lf 408 9 2 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000110011p3 : tree (fun y => lf 408 9 3 44 0 y 0) 44 6 0 0 = true := by
  decide +kernel

theorem tree000110011p4 : tree (fun y => lf 408 9 4 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000110011p5 : tree (fun y => lf 408 9 5 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree000110011p6 : tree (fun y => lf 408 9 6 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000110011p7 : tree (fun y => lf 408 9 7 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000110011p8 : tree (fun y => lf 408 9 8 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000110011` for the halves with at most 6 black cells.** -/
theorem few000110011 : LeftLatchFew b000110011 6 :=
  leftLatchFew_of packs000110011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨45, 45, Nat.le_refl _, tree000110011p0⟩
    · exact ⟨34, 34, Nat.le_refl _, tree000110011p1⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000110011p2⟩
    · exact ⟨44, 44, Nat.le_refl _, tree000110011p3⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000110011p4⟩
    · exact ⟨40, 40, Nat.le_refl _, tree000110011p5⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000110011p6⟩
    · exact ⟨34, 34, Nat.le_refl _, tree000110011p7⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000110011p8⟩

/-- The block `000110101`, packed in `344` (bit `q` is phase `q`). -/
def b000110101 : List Bool := [false, false, false, true, true, false, true, false, true]

theorem packs000110101 : Packs b000110101 344 9 := ⟨rfl, by decide, by decide⟩

theorem tree000110101p0 : tree (fun y => lf 344 9 0 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree000110101p1 : tree (fun y => lf 344 9 1 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000110101p2 : tree (fun y => lf 344 9 2 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000110101p3 : tree (fun y => lf 344 9 3 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000110101p4 : tree (fun y => lf 344 9 4 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree000110101p5 : tree (fun y => lf 344 9 5 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree000110101p6 : tree (fun y => lf 344 9 6 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree000110101p7 : tree (fun y => lf 344 9 7 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000110101p8 : tree (fun y => lf 344 9 8 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000110101` for the halves with at most 6 black cells.** -/
theorem few000110101 : LeftLatchFew b000110101 6 :=
  leftLatchFew_of packs000110101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨37, 37, Nat.le_refl _, tree000110101p0⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000110101p1⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000110101p2⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000110101p3⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000110101p4⟩
    · exact ⟨38, 38, Nat.le_refl _, tree000110101p5⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000110101p6⟩
    · exact ⟨34, 34, Nat.le_refl _, tree000110101p7⟩
    · exact ⟨21, 21, Nat.le_refl _, tree000110101p8⟩

/-- The block `000110111`, packed in `472` (bit `q` is phase `q`). -/
def b000110111 : List Bool := [false, false, false, true, true, false, true, true, true]

theorem packs000110111 : Packs b000110111 472 9 := ⟨rfl, by decide, by decide⟩

theorem tree000110111p0 : tree (fun y => lf 472 9 0 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000110111p1 : tree (fun y => lf 472 9 1 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree000110111p2 : tree (fun y => lf 472 9 2 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000110111p3 : tree (fun y => lf 472 9 3 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000110111p4 : tree (fun y => lf 472 9 4 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree000110111p5 : tree (fun y => lf 472 9 5 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000110111p6 : tree (fun y => lf 472 9 6 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000110111p7 : tree (fun y => lf 472 9 7 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree000110111p8 : tree (fun y => lf 472 9 8 13 0 y 0) 13 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000110111` for the halves with at most 6 black cells.** -/
theorem few000110111 : LeftLatchFew b000110111 6 :=
  leftLatchFew_of packs000110111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨32, 32, Nat.le_refl _, tree000110111p0⟩
    · exact ⟨39, 39, Nat.le_refl _, tree000110111p1⟩
    · exact ⟨34, 34, Nat.le_refl _, tree000110111p2⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000110111p3⟩
    · exact ⟨32, 32, Nat.le_refl _, tree000110111p4⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000110111p5⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000110111p6⟩
    · exact ⟨34, 34, Nat.le_refl _, tree000110111p7⟩
    · exact ⟨13, 13, Nat.le_refl _, tree000110111p8⟩

/-- The block `000111001`, packed in `312` (bit `q` is phase `q`). -/
def b000111001 : List Bool := [false, false, false, true, true, true, false, false, true]

theorem packs000111001 : Packs b000111001 312 9 := ⟨rfl, by decide, by decide⟩

theorem tree000111001p0 : tree (fun y => lf 312 9 0 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree000111001p1 : tree (fun y => lf 312 9 1 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000111001p2 : tree (fun y => lf 312 9 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree000111001p3 : tree (fun y => lf 312 9 3 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree000111001p4 : tree (fun y => lf 312 9 4 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree000111001p5 : tree (fun y => lf 312 9 5 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000111001p6 : tree (fun y => lf 312 9 6 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000111001p7 : tree (fun y => lf 312 9 7 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000111001p8 : tree (fun y => lf 312 9 8 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000111001` for the halves with at most 6 black cells.** -/
theorem few000111001 : LeftLatchFew b000111001 6 :=
  leftLatchFew_of packs000111001 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨24, 24, Nat.le_refl _, tree000111001p0⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000111001p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree000111001p2⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000111001p3⟩
    · exact ⟨40, 40, Nat.le_refl _, tree000111001p4⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000111001p5⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000111001p6⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000111001p7⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000111001p8⟩

/-- The block `000111011`, packed in `440` (bit `q` is phase `q`). -/
def b000111011 : List Bool := [false, false, false, true, true, true, false, true, true]

theorem packs000111011 : Packs b000111011 440 9 := ⟨rfl, by decide, by decide⟩

theorem tree000111011p0 : tree (fun y => lf 440 9 0 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree000111011p1 : tree (fun y => lf 440 9 1 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000111011p2 : tree (fun y => lf 440 9 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000111011p3 : tree (fun y => lf 440 9 3 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree000111011p4 : tree (fun y => lf 440 9 4 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree000111011p5 : tree (fun y => lf 440 9 5 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000111011p6 : tree (fun y => lf 440 9 6 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000111011p7 : tree (fun y => lf 440 9 7 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree000111011p8 : tree (fun y => lf 440 9 8 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000111011` for the halves with at most 6 black cells.** -/
theorem few000111011 : LeftLatchFew b000111011 6 :=
  leftLatchFew_of packs000111011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨38, 38, Nat.le_refl _, tree000111011p0⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000111011p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000111011p2⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000111011p3⟩
    · exact ⟨31, 31, Nat.le_refl _, tree000111011p4⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000111011p5⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000111011p6⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000111011p7⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000111011p8⟩

/-- The block `000111101`, packed in `376` (bit `q` is phase `q`). -/
def b000111101 : List Bool := [false, false, false, true, true, true, true, false, true]

theorem packs000111101 : Packs b000111101 376 9 := ⟨rfl, by decide, by decide⟩

theorem tree000111101p0 : tree (fun y => lf 376 9 0 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000111101p1 : tree (fun y => lf 376 9 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000111101p2 : tree (fun y => lf 376 9 2 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree000111101p3 : tree (fun y => lf 376 9 3 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000111101p4 : tree (fun y => lf 376 9 4 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree000111101p5 : tree (fun y => lf 376 9 5 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree000111101p6 : tree (fun y => lf 376 9 6 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree000111101p7 : tree (fun y => lf 376 9 7 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree000111101p8 : tree (fun y => lf 376 9 8 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000111101` for the halves with at most 6 black cells.** -/
theorem few000111101 : LeftLatchFew b000111101 6 :=
  leftLatchFew_of packs000111101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨25, 25, Nat.le_refl _, tree000111101p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000111101p1⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000111101p2⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000111101p3⟩
    · exact ⟨28, 28, Nat.le_refl _, tree000111101p4⟩
    · exact ⟨33, 33, Nat.le_refl _, tree000111101p5⟩
    · exact ⟨22, 22, Nat.le_refl _, tree000111101p6⟩
    · exact ⟨26, 26, Nat.le_refl _, tree000111101p7⟩
    · exact ⟨23, 23, Nat.le_refl _, tree000111101p8⟩

/-- The block `000111111`, packed in `504` (bit `q` is phase `q`). -/
def b000111111 : List Bool := [false, false, false, true, true, true, true, true, true]

theorem packs000111111 : Packs b000111111 504 9 := ⟨rfl, by decide, by decide⟩

theorem tree000111111p0 : tree (fun y => lf 504 9 0 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree000111111p1 : tree (fun y => lf 504 9 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree000111111p2 : tree (fun y => lf 504 9 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000111111p3 : tree (fun y => lf 504 9 3 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree000111111p4 : tree (fun y => lf 504 9 4 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree000111111p5 : tree (fun y => lf 504 9 5 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree000111111p6 : tree (fun y => lf 504 9 6 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree000111111p7 : tree (fun y => lf 504 9 7 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree000111111p8 : tree (fun y => lf 504 9 8 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 000111111` for the halves with at most 6 black cells.** -/
theorem few000111111 : LeftLatchFew b000111111 6 :=
  leftLatchFew_of packs000111111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨23, 23, Nat.le_refl _, tree000111111p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree000111111p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000111111p2⟩
    · exact ⟨18, 18, Nat.le_refl _, tree000111111p3⟩
    · exact ⟨19, 19, Nat.le_refl _, tree000111111p4⟩
    · exact ⟨27, 27, Nat.le_refl _, tree000111111p5⟩
    · exact ⟨18, 18, Nat.le_refl _, tree000111111p6⟩
    · exact ⟨25, 25, Nat.le_refl _, tree000111111p7⟩
    · exact ⟨16, 16, Nat.le_refl _, tree000111111p8⟩

/-- The block `001001011`, packed in `420` (bit `q` is phase `q`). -/
def b001001011 : List Bool := [false, false, true, false, false, true, false, true, true]

theorem packs001001011 : Packs b001001011 420 9 := ⟨rfl, by decide, by decide⟩

theorem tree001001011p0 : tree (fun y => lf 420 9 0 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001001011p1 : tree (fun y => lf 420 9 1 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree001001011p2 : tree (fun y => lf 420 9 2 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001001011p3 : tree (fun y => lf 420 9 3 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001001011p4 : tree (fun y => lf 420 9 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001001011p5 : tree (fun y => lf 420 9 5 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree001001011p6 : tree (fun y => lf 420 9 6 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree001001011p7 : tree (fun y => lf 420 9 7 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree001001011p8 : tree (fun y => lf 420 9 8 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001001011` for the halves with at most 6 black cells.** -/
theorem few001001011 : LeftLatchFew b001001011 6 :=
  leftLatchFew_of packs001001011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨30, 30, Nat.le_refl _, tree001001011p0⟩
    · exact ⟨39, 39, Nat.le_refl _, tree001001011p1⟩
    · exact ⟨32, 32, Nat.le_refl _, tree001001011p2⟩
    · exact ⟨32, 32, Nat.le_refl _, tree001001011p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001001011p4⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001001011p5⟩
    · exact ⟨36, 36, Nat.le_refl _, tree001001011p6⟩
    · exact ⟨35, 35, Nat.le_refl _, tree001001011p7⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001001011p8⟩

/-- The block `001001101`, packed in `356` (bit `q` is phase `q`). -/
def b001001101 : List Bool := [false, false, true, false, false, true, true, false, true]

theorem packs001001101 : Packs b001001101 356 9 := ⟨rfl, by decide, by decide⟩

theorem tree001001101p0 : tree (fun y => lf 356 9 0 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001001101p1 : tree (fun y => lf 356 9 1 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree001001101p2 : tree (fun y => lf 356 9 2 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree001001101p3 : tree (fun y => lf 356 9 3 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree001001101p4 : tree (fun y => lf 356 9 4 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree001001101p5 : tree (fun y => lf 356 9 5 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001001101p6 : tree (fun y => lf 356 9 6 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001001101p7 : tree (fun y => lf 356 9 7 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree001001101p8 : tree (fun y => lf 356 9 8 41 0 y 0) 41 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001001101` for the halves with at most 6 black cells.** -/
theorem few001001101 : LeftLatchFew b001001101 6 :=
  leftLatchFew_of packs001001101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨30, 30, Nat.le_refl _, tree001001101p0⟩
    · exact ⟨35, 35, Nat.le_refl _, tree001001101p1⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001001101p2⟩
    · exact ⟨37, 37, Nat.le_refl _, tree001001101p3⟩
    · exact ⟨35, 35, Nat.le_refl _, tree001001101p4⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001001101p5⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001001101p6⟩
    · exact ⟨36, 36, Nat.le_refl _, tree001001101p7⟩
    · exact ⟨41, 41, Nat.le_refl _, tree001001101p8⟩

/-- The block `001001111`, packed in `484` (bit `q` is phase `q`). -/
def b001001111 : List Bool := [false, false, true, false, false, true, true, true, true]

theorem packs001001111 : Packs b001001111 484 9 := ⟨rfl, by decide, by decide⟩

theorem tree001001111p0 : tree (fun y => lf 484 9 0 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree001001111p1 : tree (fun y => lf 484 9 1 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001001111p2 : tree (fun y => lf 484 9 2 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree001001111p3 : tree (fun y => lf 484 9 3 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001001111p4 : tree (fun y => lf 484 9 4 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree001001111p5 : tree (fun y => lf 484 9 5 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree001001111p6 : tree (fun y => lf 484 9 6 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree001001111p7 : tree (fun y => lf 484 9 7 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001001111p8 : tree (fun y => lf 484 9 8 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001001111` for the halves with at most 6 black cells.** -/
theorem few001001111 : LeftLatchFew b001001111 6 :=
  leftLatchFew_of packs001001111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨25, 25, Nat.le_refl _, tree001001111p0⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001001111p1⟩
    · exact ⟨15, 15, Nat.le_refl _, tree001001111p2⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001001111p3⟩
    · exact ⟨17, 17, Nat.le_refl _, tree001001111p4⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001001111p5⟩
    · exact ⟨18, 18, Nat.le_refl _, tree001001111p6⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001001111p7⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001001111p8⟩

/-- The block `001010011`, packed in `404` (bit `q` is phase `q`). -/
def b001010011 : List Bool := [false, false, true, false, true, false, false, true, true]

theorem packs001010011 : Packs b001010011 404 9 := ⟨rfl, by decide, by decide⟩

theorem tree001010011p0 : tree (fun y => lf 404 9 0 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree001010011p1 : tree (fun y => lf 404 9 1 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree001010011p2 : tree (fun y => lf 404 9 2 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree001010011p3 : tree (fun y => lf 404 9 3 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree001010011p4 : tree (fun y => lf 404 9 4 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001010011p5 : tree (fun y => lf 404 9 5 37 0 y 0) 37 6 0 0 = true := by
  decide +kernel

theorem tree001010011p6 : tree (fun y => lf 404 9 6 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree001010011p7 : tree (fun y => lf 404 9 7 41 0 y 0) 41 6 0 0 = true := by
  decide +kernel

theorem tree001010011p8 : tree (fun y => lf 404 9 8 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001010011` for the halves with at most 6 black cells.** -/
theorem few001010011 : LeftLatchFew b001010011 6 :=
  leftLatchFew_of packs001010011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨31, 31, Nat.le_refl _, tree001010011p0⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001010011p1⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001010011p2⟩
    · exact ⟨38, 38, Nat.le_refl _, tree001010011p3⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001010011p4⟩
    · exact ⟨37, 37, Nat.le_refl _, tree001010011p5⟩
    · exact ⟨39, 39, Nat.le_refl _, tree001010011p6⟩
    · exact ⟨41, 41, Nat.le_refl _, tree001010011p7⟩
    · exact ⟨36, 36, Nat.le_refl _, tree001010011p8⟩

/-- The block `001010101`, packed in `340` (bit `q` is phase `q`). -/
def b001010101 : List Bool := [false, false, true, false, true, false, true, false, true]

theorem packs001010101 : Packs b001010101 340 9 := ⟨rfl, by decide, by decide⟩

theorem tree001010101p0 : tree (fun y => lf 340 9 0 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001010101p1 : tree (fun y => lf 340 9 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree001010101p2 : tree (fun y => lf 340 9 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree001010101p3 : tree (fun y => lf 340 9 3 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree001010101p4 : tree (fun y => lf 340 9 4 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree001010101p5 : tree (fun y => lf 340 9 5 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree001010101p6 : tree (fun y => lf 340 9 6 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001010101p7 : tree (fun y => lf 340 9 7 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001010101p8 : tree (fun y => lf 340 9 8 45 0 y 0) 45 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001010101` for the halves with at most 6 black cells.** -/
theorem few001010101 : LeftLatchFew b001010101 6 :=
  leftLatchFew_of packs001010101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, 27, Nat.le_refl _, tree001010101p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001010101p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree001010101p2⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001010101p3⟩
    · exact ⟨35, 35, Nat.le_refl _, tree001010101p4⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001010101p5⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001010101p6⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001010101p7⟩
    · exact ⟨45, 45, Nat.le_refl _, tree001010101p8⟩

/-- The block `001010111`, packed in `468` (bit `q` is phase `q`). -/
def b001010111 : List Bool := [false, false, true, false, true, false, true, true, true]

theorem packs001010111 : Packs b001010111 468 9 := ⟨rfl, by decide, by decide⟩

theorem tree001010111p0 : tree (fun y => lf 468 9 0 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001010111p1 : tree (fun y => lf 468 9 1 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree001010111p2 : tree (fun y => lf 468 9 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001010111p3 : tree (fun y => lf 468 9 3 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree001010111p4 : tree (fun y => lf 468 9 4 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree001010111p5 : tree (fun y => lf 468 9 5 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree001010111p6 : tree (fun y => lf 468 9 6 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001010111p7 : tree (fun y => lf 468 9 7 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree001010111p8 : tree (fun y => lf 468 9 8 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001010111` for the halves with at most 6 black cells.** -/
theorem few001010111 : LeftLatchFew b001010111 6 :=
  leftLatchFew_of packs001010111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨32, 32, Nat.le_refl _, tree001010111p0⟩
    · exact ⟨21, 21, Nat.le_refl _, tree001010111p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001010111p2⟩
    · exact ⟨17, 17, Nat.le_refl _, tree001010111p3⟩
    · exact ⟨23, 23, Nat.le_refl _, tree001010111p4⟩
    · exact ⟨25, 25, Nat.le_refl _, tree001010111p5⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001010111p6⟩
    · exact ⟨36, 36, Nat.le_refl _, tree001010111p7⟩
    · exact ⟨36, 36, Nat.le_refl _, tree001010111p8⟩

/-- The block `001011011`, packed in `436` (bit `q` is phase `q`). -/
def b001011011 : List Bool := [false, false, true, false, true, true, false, true, true]

theorem packs001011011 : Packs b001011011 436 9 := ⟨rfl, by decide, by decide⟩

theorem tree001011011p0 : tree (fun y => lf 436 9 0 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001011011p1 : tree (fun y => lf 436 9 1 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001011011p2 : tree (fun y => lf 436 9 2 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree001011011p3 : tree (fun y => lf 436 9 3 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree001011011p4 : tree (fun y => lf 436 9 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001011011p5 : tree (fun y => lf 436 9 5 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree001011011p6 : tree (fun y => lf 436 9 6 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001011011p7 : tree (fun y => lf 436 9 7 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001011011p8 : tree (fun y => lf 436 9 8 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001011011` for the halves with at most 6 black cells.** -/
theorem few001011011 : LeftLatchFew b001011011 6 :=
  leftLatchFew_of packs001011011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨32, 32, Nat.le_refl _, tree001011011p0⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001011011p1⟩
    · exact ⟨25, 25, Nat.le_refl _, tree001011011p2⟩
    · exact ⟨21, 21, Nat.le_refl _, tree001011011p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001011011p4⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001011011p5⟩
    · exact ⟨32, 32, Nat.le_refl _, tree001011011p6⟩
    · exact ⟨32, 32, Nat.le_refl _, tree001011011p7⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001011011p8⟩

/-- The block `001011101`, packed in `372` (bit `q` is phase `q`). -/
def b001011101 : List Bool := [false, false, true, false, true, true, true, false, true]

theorem packs001011101 : Packs b001011101 372 9 := ⟨rfl, by decide, by decide⟩

theorem tree001011101p0 : tree (fun y => lf 372 9 0 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree001011101p1 : tree (fun y => lf 372 9 1 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree001011101p2 : tree (fun y => lf 372 9 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001011101p3 : tree (fun y => lf 372 9 3 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree001011101p4 : tree (fun y => lf 372 9 4 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree001011101p5 : tree (fun y => lf 372 9 5 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree001011101p6 : tree (fun y => lf 372 9 6 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree001011101p7 : tree (fun y => lf 372 9 7 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree001011101p8 : tree (fun y => lf 372 9 8 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001011101` for the halves with at most 6 black cells.** -/
theorem few001011101 : LeftLatchFew b001011101 6 :=
  leftLatchFew_of packs001011101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨22, 22, Nat.le_refl _, tree001011101p0⟩
    · exact ⟨18, 18, Nat.le_refl _, tree001011101p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001011101p2⟩
    · exact ⟨24, 24, Nat.le_refl _, tree001011101p3⟩
    · exact ⟨20, 20, Nat.le_refl _, tree001011101p4⟩
    · exact ⟨25, 25, Nat.le_refl _, tree001011101p5⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001011101p6⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001011101p7⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001011101p8⟩

/-- The block `001011111`, packed in `500` (bit `q` is phase `q`). -/
def b001011111 : List Bool := [false, false, true, false, true, true, true, true, true]

theorem packs001011111 : Packs b001011111 500 9 := ⟨rfl, by decide, by decide⟩

theorem tree001011111p0 : tree (fun y => lf 500 9 0 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001011111p1 : tree (fun y => lf 500 9 1 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree001011111p2 : tree (fun y => lf 500 9 2 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree001011111p3 : tree (fun y => lf 500 9 3 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree001011111p4 : tree (fun y => lf 500 9 4 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree001011111p5 : tree (fun y => lf 500 9 5 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree001011111p6 : tree (fun y => lf 500 9 6 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree001011111p7 : tree (fun y => lf 500 9 7 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001011111p8 : tree (fun y => lf 500 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001011111` for the halves with at most 6 black cells.** -/
theorem few001011111 : LeftLatchFew b001011111 6 :=
  leftLatchFew_of packs001011111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨26, 26, Nat.le_refl _, tree001011111p0⟩
    · exact ⟨14, 14, Nat.le_refl _, tree001011111p1⟩
    · exact ⟨18, 18, Nat.le_refl _, tree001011111p2⟩
    · exact ⟨20, 20, Nat.le_refl _, tree001011111p3⟩
    · exact ⟨14, 14, Nat.le_refl _, tree001011111p4⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001011111p5⟩
    · exact ⟨21, 21, Nat.le_refl _, tree001011111p6⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001011111p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001011111p8⟩

/-- The block `001100111`, packed in `460` (bit `q` is phase `q`). -/
def b001100111 : List Bool := [false, false, true, true, false, false, true, true, true]

theorem packs001100111 : Packs b001100111 460 9 := ⟨rfl, by decide, by decide⟩

theorem tree001100111p0 : tree (fun y => lf 460 9 0 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree001100111p1 : tree (fun y => lf 460 9 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree001100111p2 : tree (fun y => lf 460 9 2 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree001100111p3 : tree (fun y => lf 460 9 3 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001100111p4 : tree (fun y => lf 460 9 4 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001100111p5 : tree (fun y => lf 460 9 5 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree001100111p6 : tree (fun y => lf 460 9 6 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree001100111p7 : tree (fun y => lf 460 9 7 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001100111p8 : tree (fun y => lf 460 9 8 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001100111` for the halves with at most 6 black cells.** -/
theorem few001100111 : LeftLatchFew b001100111 6 :=
  leftLatchFew_of packs001100111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨35, 35, Nat.le_refl _, tree001100111p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001100111p1⟩
    · exact ⟨38, 38, Nat.le_refl _, tree001100111p2⟩
    · exact ⟨32, 32, Nat.le_refl _, tree001100111p3⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001100111p4⟩
    · exact ⟨34, 34, Nat.le_refl _, tree001100111p5⟩
    · exact ⟨23, 23, Nat.le_refl _, tree001100111p6⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001100111p7⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001100111p8⟩

/-- The block `001101011`, packed in `428` (bit `q` is phase `q`). -/
def b001101011 : List Bool := [false, false, true, true, false, true, false, true, true]

theorem packs001101011 : Packs b001101011 428 9 := ⟨rfl, by decide, by decide⟩

theorem tree001101011p0 : tree (fun y => lf 428 9 0 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001101011p1 : tree (fun y => lf 428 9 1 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001101011p2 : tree (fun y => lf 428 9 2 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree001101011p3 : tree (fun y => lf 428 9 3 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree001101011p4 : tree (fun y => lf 428 9 4 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001101011p5 : tree (fun y => lf 428 9 5 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree001101011p6 : tree (fun y => lf 428 9 6 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001101011p7 : tree (fun y => lf 428 9 7 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001101011p8 : tree (fun y => lf 428 9 8 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001101011` for the halves with at most 6 black cells.** -/
theorem few001101011 : LeftLatchFew b001101011 6 :=
  leftLatchFew_of packs001101011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨30, 30, Nat.le_refl _, tree001101011p0⟩
    · exact ⟨32, 32, Nat.le_refl _, tree001101011p1⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001101011p2⟩
    · exact ⟨24, 24, Nat.le_refl _, tree001101011p3⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001101011p4⟩
    · exact ⟨24, 24, Nat.le_refl _, tree001101011p5⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001101011p6⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001101011p7⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001101011p8⟩

/-- The block `001101101`, packed in `364` (bit `q` is phase `q`). -/
def b001101101 : List Bool := [false, false, true, true, false, true, true, false, true]

theorem packs001101101 : Packs b001101101 364 9 := ⟨rfl, by decide, by decide⟩

theorem tree001101101p0 : tree (fun y => lf 364 9 0 40 0 y 0) 40 6 0 0 = true := by
  decide +kernel

theorem tree001101101p1 : tree (fun y => lf 364 9 1 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001101101p2 : tree (fun y => lf 364 9 2 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree001101101p3 : tree (fun y => lf 364 9 3 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree001101101p4 : tree (fun y => lf 364 9 4 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001101101p5 : tree (fun y => lf 364 9 5 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree001101101p6 : tree (fun y => lf 364 9 6 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree001101101p7 : tree (fun y => lf 364 9 7 41 0 y 0) 41 6 0 0 = true := by
  decide +kernel

theorem tree001101101p8 : tree (fun y => lf 364 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001101101` for the halves with at most 6 black cells.** -/
theorem few001101101 : LeftLatchFew b001101101 6 :=
  leftLatchFew_of packs001101101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨40, 40, Nat.le_refl _, tree001101101p0⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001101101p1⟩
    · exact ⟨31, 31, Nat.le_refl _, tree001101101p2⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001101101p3⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001101101p4⟩
    · exact ⟨29, 29, Nat.le_refl _, tree001101101p5⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001101101p6⟩
    · exact ⟨41, 41, Nat.le_refl _, tree001101101p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001101101p8⟩

/-- The block `001101111`, packed in `492` (bit `q` is phase `q`). -/
def b001101111 : List Bool := [false, false, true, true, false, true, true, true, true]

theorem packs001101111 : Packs b001101111 492 9 := ⟨rfl, by decide, by decide⟩

theorem tree001101111p0 : tree (fun y => lf 492 9 0 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree001101111p1 : tree (fun y => lf 492 9 1 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree001101111p2 : tree (fun y => lf 492 9 2 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001101111p3 : tree (fun y => lf 492 9 3 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree001101111p4 : tree (fun y => lf 492 9 4 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree001101111p5 : tree (fun y => lf 492 9 5 47 0 y 0) 47 6 0 0 = true := by
  decide +kernel

theorem tree001101111p6 : tree (fun y => lf 492 9 6 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree001101111p7 : tree (fun y => lf 492 9 7 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001101111p8 : tree (fun y => lf 492 9 8 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001101111` for the halves with at most 6 black cells.** -/
theorem few001101111 : LeftLatchFew b001101111 6 :=
  leftLatchFew_of packs001101111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨33, 33, Nat.le_refl _, tree001101111p0⟩
    · exact ⟨24, 24, Nat.le_refl _, tree001101111p1⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001101111p2⟩
    · exact ⟨24, 24, Nat.le_refl _, tree001101111p3⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001101111p4⟩
    · exact ⟨47, 47, Nat.le_refl _, tree001101111p5⟩
    · exact ⟨21, 21, Nat.le_refl _, tree001101111p6⟩
    · exact ⟨32, 32, Nat.le_refl _, tree001101111p7⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001101111p8⟩

/-- The block `001110101`, packed in `348` (bit `q` is phase `q`). -/
def b001110101 : List Bool := [false, false, true, true, true, false, true, false, true]

theorem packs001110101 : Packs b001110101 348 9 := ⟨rfl, by decide, by decide⟩

theorem tree001110101p0 : tree (fun y => lf 348 9 0 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree001110101p1 : tree (fun y => lf 348 9 1 39 0 y 0) 39 6 0 0 = true := by
  decide +kernel

theorem tree001110101p2 : tree (fun y => lf 348 9 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001110101p3 : tree (fun y => lf 348 9 3 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree001110101p4 : tree (fun y => lf 348 9 4 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree001110101p5 : tree (fun y => lf 348 9 5 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree001110101p6 : tree (fun y => lf 348 9 6 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree001110101p7 : tree (fun y => lf 348 9 7 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree001110101p8 : tree (fun y => lf 348 9 8 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001110101` for the halves with at most 6 black cells.** -/
theorem few001110101 : LeftLatchFew b001110101 6 :=
  leftLatchFew_of packs001110101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨25, 25, Nat.le_refl _, tree001110101p0⟩
    · exact ⟨39, 39, Nat.le_refl _, tree001110101p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001110101p2⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001110101p3⟩
    · exact ⟨34, 34, Nat.le_refl _, tree001110101p4⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001110101p5⟩
    · exact ⟨32, 32, Nat.le_refl _, tree001110101p6⟩
    · exact ⟨23, 23, Nat.le_refl _, tree001110101p7⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001110101p8⟩

/-- The block `001110111`, packed in `476` (bit `q` is phase `q`). -/
def b001110111 : List Bool := [false, false, true, true, true, false, true, true, true]

theorem packs001110111 : Packs b001110111 476 9 := ⟨rfl, by decide, by decide⟩

theorem tree001110111p0 : tree (fun y => lf 476 9 0 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree001110111p1 : tree (fun y => lf 476 9 1 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree001110111p2 : tree (fun y => lf 476 9 2 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree001110111p3 : tree (fun y => lf 476 9 3 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree001110111p4 : tree (fun y => lf 476 9 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001110111p5 : tree (fun y => lf 476 9 5 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree001110111p6 : tree (fun y => lf 476 9 6 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree001110111p7 : tree (fun y => lf 476 9 7 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree001110111p8 : tree (fun y => lf 476 9 8 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001110111` for the halves with at most 6 black cells.** -/
theorem few001110111 : LeftLatchFew b001110111 6 :=
  leftLatchFew_of packs001110111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨18, 18, Nat.le_refl _, tree001110111p0⟩
    · exact ⟨25, 25, Nat.le_refl _, tree001110111p1⟩
    · exact ⟨16, 16, Nat.le_refl _, tree001110111p2⟩
    · exact ⟨33, 33, Nat.le_refl _, tree001110111p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001110111p4⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001110111p5⟩
    · exact ⟨17, 17, Nat.le_refl _, tree001110111p6⟩
    · exact ⟨23, 23, Nat.le_refl _, tree001110111p7⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001110111p8⟩

/-- The block `001111011`, packed in `444` (bit `q` is phase `q`). -/
def b001111011 : List Bool := [false, false, true, true, true, true, false, true, true]

theorem packs001111011 : Packs b001111011 444 9 := ⟨rfl, by decide, by decide⟩

theorem tree001111011p0 : tree (fun y => lf 444 9 0 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree001111011p1 : tree (fun y => lf 444 9 1 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree001111011p2 : tree (fun y => lf 444 9 2 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001111011p3 : tree (fun y => lf 444 9 3 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree001111011p4 : tree (fun y => lf 444 9 4 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree001111011p5 : tree (fun y => lf 444 9 5 31 0 y 0) 31 6 0 0 = true := by
  decide +kernel

theorem tree001111011p6 : tree (fun y => lf 444 9 6 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree001111011p7 : tree (fun y => lf 444 9 7 35 0 y 0) 35 6 0 0 = true := by
  decide +kernel

theorem tree001111011p8 : tree (fun y => lf 444 9 8 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001111011` for the halves with at most 6 black cells.** -/
theorem few001111011 : LeftLatchFew b001111011 6 :=
  leftLatchFew_of packs001111011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨33, 33, Nat.le_refl _, tree001111011p0⟩
    · exact ⟨20, 20, Nat.le_refl _, tree001111011p1⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001111011p2⟩
    · exact ⟨20, 20, Nat.le_refl _, tree001111011p3⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001111011p4⟩
    · exact ⟨31, 31, Nat.le_refl _, tree001111011p5⟩
    · exact ⟨21, 21, Nat.le_refl _, tree001111011p6⟩
    · exact ⟨35, 35, Nat.le_refl _, tree001111011p7⟩
    · exact ⟨21, 21, Nat.le_refl _, tree001111011p8⟩

/-- The block `001111101`, packed in `380` (bit `q` is phase `q`). -/
def b001111101 : List Bool := [false, false, true, true, true, true, true, false, true]

theorem packs001111101 : Packs b001111101 380 9 := ⟨rfl, by decide, by decide⟩

theorem tree001111101p0 : tree (fun y => lf 380 9 0 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree001111101p1 : tree (fun y => lf 380 9 1 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree001111101p2 : tree (fun y => lf 380 9 2 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree001111101p3 : tree (fun y => lf 380 9 3 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree001111101p4 : tree (fun y => lf 380 9 4 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree001111101p5 : tree (fun y => lf 380 9 5 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree001111101p6 : tree (fun y => lf 380 9 6 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree001111101p7 : tree (fun y => lf 380 9 7 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree001111101p8 : tree (fun y => lf 380 9 8 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001111101` for the halves with at most 6 black cells.** -/
theorem few001111101 : LeftLatchFew b001111101 6 :=
  leftLatchFew_of packs001111101 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨18, 18, Nat.le_refl _, tree001111101p0⟩
    · exact ⟨26, 26, Nat.le_refl _, tree001111101p1⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001111101p2⟩
    · exact ⟨30, 30, Nat.le_refl _, tree001111101p3⟩
    · exact ⟨21, 21, Nat.le_refl _, tree001111101p4⟩
    · exact ⟨22, 22, Nat.le_refl _, tree001111101p5⟩
    · exact ⟨19, 19, Nat.le_refl _, tree001111101p6⟩
    · exact ⟨20, 20, Nat.le_refl _, tree001111101p7⟩
    · exact ⟨17, 17, Nat.le_refl _, tree001111101p8⟩

/-- The block `001111111`, packed in `508` (bit `q` is phase `q`). -/
def b001111111 : List Bool := [false, false, true, true, true, true, true, true, true]

theorem packs001111111 : Packs b001111111 508 9 := ⟨rfl, by decide, by decide⟩

theorem tree001111111p0 : tree (fun y => lf 508 9 0 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree001111111p1 : tree (fun y => lf 508 9 1 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

theorem tree001111111p2 : tree (fun y => lf 508 9 2 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree001111111p3 : tree (fun y => lf 508 9 3 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree001111111p4 : tree (fun y => lf 508 9 4 11 0 y 0) 11 6 0 0 = true := by
  decide +kernel

theorem tree001111111p5 : tree (fun y => lf 508 9 5 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree001111111p6 : tree (fun y => lf 508 9 6 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree001111111p7 : tree (fun y => lf 508 9 7 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree001111111p8 : tree (fun y => lf 508 9 8 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 001111111` for the halves with at most 6 black cells.** -/
theorem few001111111 : LeftLatchFew b001111111 6 :=
  leftLatchFew_of packs001111111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨21, 21, Nat.le_refl _, tree001111111p0⟩
    · exact ⟨23, 23, Nat.le_refl _, tree001111111p1⟩
    · exact ⟨14, 14, Nat.le_refl _, tree001111111p2⟩
    · exact ⟨28, 28, Nat.le_refl _, tree001111111p3⟩
    · exact ⟨11, 11, Nat.le_refl _, tree001111111p4⟩
    · exact ⟨27, 27, Nat.le_refl _, tree001111111p5⟩
    · exact ⟨20, 20, Nat.le_refl _, tree001111111p6⟩
    · exact ⟨17, 17, Nat.le_refl _, tree001111111p7⟩
    · exact ⟨14, 14, Nat.le_refl _, tree001111111p8⟩

/-- The block `010101011`, packed in `426` (bit `q` is phase `q`). -/
def b010101011 : List Bool := [false, true, false, true, false, true, false, true, true]

theorem packs010101011 : Packs b010101011 426 9 := ⟨rfl, by decide, by decide⟩

theorem tree010101011p0 : tree (fun y => lf 426 9 0 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree010101011p1 : tree (fun y => lf 426 9 1 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree010101011p2 : tree (fun y => lf 426 9 2 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree010101011p3 : tree (fun y => lf 426 9 3 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree010101011p4 : tree (fun y => lf 426 9 4 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree010101011p5 : tree (fun y => lf 426 9 5 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree010101011p6 : tree (fun y => lf 426 9 6 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree010101011p7 : tree (fun y => lf 426 9 7 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree010101011p8 : tree (fun y => lf 426 9 8 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 010101011` for the halves with at most 6 black cells.** -/
theorem few010101011 : LeftLatchFew b010101011 6 :=
  leftLatchFew_of packs010101011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨38, 38, Nat.le_refl _, tree010101011p0⟩
    · exact ⟨30, 30, Nat.le_refl _, tree010101011p1⟩
    · exact ⟨33, 33, Nat.le_refl _, tree010101011p2⟩
    · exact ⟨28, 28, Nat.le_refl _, tree010101011p3⟩
    · exact ⟨26, 26, Nat.le_refl _, tree010101011p4⟩
    · exact ⟨16, 16, Nat.le_refl _, tree010101011p5⟩
    · exact ⟨21, 21, Nat.le_refl _, tree010101011p6⟩
    · exact ⟨28, 28, Nat.le_refl _, tree010101011p7⟩
    · exact ⟨23, 23, Nat.le_refl _, tree010101011p8⟩

/-- The block `010101111`, packed in `490` (bit `q` is phase `q`). -/
def b010101111 : List Bool := [false, true, false, true, false, true, true, true, true]

theorem packs010101111 : Packs b010101111 490 9 := ⟨rfl, by decide, by decide⟩

theorem tree010101111p0 : tree (fun y => lf 490 9 0 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree010101111p1 : tree (fun y => lf 490 9 1 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree010101111p2 : tree (fun y => lf 490 9 2 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree010101111p3 : tree (fun y => lf 490 9 3 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree010101111p4 : tree (fun y => lf 490 9 4 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree010101111p5 : tree (fun y => lf 490 9 5 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree010101111p6 : tree (fun y => lf 490 9 6 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree010101111p7 : tree (fun y => lf 490 9 7 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree010101111p8 : tree (fun y => lf 490 9 8 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 010101111` for the halves with at most 6 black cells.** -/
theorem few010101111 : LeftLatchFew b010101111 6 :=
  leftLatchFew_of packs010101111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨29, 29, Nat.le_refl _, tree010101111p0⟩
    · exact ⟨17, 17, Nat.le_refl _, tree010101111p1⟩
    · exact ⟨14, 14, Nat.le_refl _, tree010101111p2⟩
    · exact ⟨20, 20, Nat.le_refl _, tree010101111p3⟩
    · exact ⟨22, 22, Nat.le_refl _, tree010101111p4⟩
    · exact ⟨24, 24, Nat.le_refl _, tree010101111p5⟩
    · exact ⟨16, 16, Nat.le_refl _, tree010101111p6⟩
    · exact ⟨20, 20, Nat.le_refl _, tree010101111p7⟩
    · exact ⟨25, 25, Nat.le_refl _, tree010101111p8⟩

/-- The block `010110111`, packed in `474` (bit `q` is phase `q`). -/
def b010110111 : List Bool := [false, true, false, true, true, false, true, true, true]

theorem packs010110111 : Packs b010110111 474 9 := ⟨rfl, by decide, by decide⟩

theorem tree010110111p0 : tree (fun y => lf 474 9 0 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree010110111p1 : tree (fun y => lf 474 9 1 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree010110111p2 : tree (fun y => lf 474 9 2 34 0 y 0) 34 6 0 0 = true := by
  decide +kernel

theorem tree010110111p3 : tree (fun y => lf 474 9 3 33 0 y 0) 33 6 0 0 = true := by
  decide +kernel

theorem tree010110111p4 : tree (fun y => lf 474 9 4 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree010110111p5 : tree (fun y => lf 474 9 5 30 0 y 0) 30 6 0 0 = true := by
  decide +kernel

theorem tree010110111p6 : tree (fun y => lf 474 9 6 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree010110111p7 : tree (fun y => lf 474 9 7 38 0 y 0) 38 6 0 0 = true := by
  decide +kernel

theorem tree010110111p8 : tree (fun y => lf 474 9 8 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 010110111` for the halves with at most 6 black cells.** -/
theorem few010110111 : LeftLatchFew b010110111 6 :=
  leftLatchFew_of packs010110111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨17, 17, Nat.le_refl _, tree010110111p0⟩
    · exact ⟨19, 19, Nat.le_refl _, tree010110111p1⟩
    · exact ⟨34, 34, Nat.le_refl _, tree010110111p2⟩
    · exact ⟨33, 33, Nat.le_refl _, tree010110111p3⟩
    · exact ⟨25, 25, Nat.le_refl _, tree010110111p4⟩
    · exact ⟨30, 30, Nat.le_refl _, tree010110111p5⟩
    · exact ⟨16, 16, Nat.le_refl _, tree010110111p6⟩
    · exact ⟨38, 38, Nat.le_refl _, tree010110111p7⟩
    · exact ⟨27, 27, Nat.le_refl _, tree010110111p8⟩

/-- The block `010111011`, packed in `442` (bit `q` is phase `q`). -/
def b010111011 : List Bool := [false, true, false, true, true, true, false, true, true]

theorem packs010111011 : Packs b010111011 442 9 := ⟨rfl, by decide, by decide⟩

theorem tree010111011p0 : tree (fun y => lf 442 9 0 32 0 y 0) 32 6 0 0 = true := by
  decide +kernel

theorem tree010111011p1 : tree (fun y => lf 442 9 1 25 0 y 0) 25 6 0 0 = true := by
  decide +kernel

theorem tree010111011p2 : tree (fun y => lf 442 9 2 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree010111011p3 : tree (fun y => lf 442 9 3 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree010111011p4 : tree (fun y => lf 442 9 4 36 0 y 0) 36 6 0 0 = true := by
  decide +kernel

theorem tree010111011p5 : tree (fun y => lf 442 9 5 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree010111011p6 : tree (fun y => lf 442 9 6 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree010111011p7 : tree (fun y => lf 442 9 7 17 0 y 0) 17 6 0 0 = true := by
  decide +kernel

theorem tree010111011p8 : tree (fun y => lf 442 9 8 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 010111011` for the halves with at most 6 black cells.** -/
theorem few010111011 : LeftLatchFew b010111011 6 :=
  leftLatchFew_of packs010111011 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨32, 32, Nat.le_refl _, tree010111011p0⟩
    · exact ⟨25, 25, Nat.le_refl _, tree010111011p1⟩
    · exact ⟨22, 22, Nat.le_refl _, tree010111011p2⟩
    · exact ⟨21, 21, Nat.le_refl _, tree010111011p3⟩
    · exact ⟨36, 36, Nat.le_refl _, tree010111011p4⟩
    · exact ⟨22, 22, Nat.le_refl _, tree010111011p5⟩
    · exact ⟨29, 29, Nat.le_refl _, tree010111011p6⟩
    · exact ⟨17, 17, Nat.le_refl _, tree010111011p7⟩
    · exact ⟨27, 27, Nat.le_refl _, tree010111011p8⟩

/-- The block `010111111`, packed in `506` (bit `q` is phase `q`). -/
def b010111111 : List Bool := [false, true, false, true, true, true, true, true, true]

theorem packs010111111 : Packs b010111111 506 9 := ⟨rfl, by decide, by decide⟩

theorem tree010111111p0 : tree (fun y => lf 506 9 0 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree010111111p1 : tree (fun y => lf 506 9 1 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree010111111p2 : tree (fun y => lf 506 9 2 13 0 y 0) 13 6 0 0 = true := by
  decide +kernel

theorem tree010111111p3 : tree (fun y => lf 506 9 3 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree010111111p4 : tree (fun y => lf 506 9 4 27 0 y 0) 27 6 0 0 = true := by
  decide +kernel

theorem tree010111111p5 : tree (fun y => lf 506 9 5 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

theorem tree010111111p6 : tree (fun y => lf 506 9 6 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree010111111p7 : tree (fun y => lf 506 9 7 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree010111111p8 : tree (fun y => lf 506 9 8 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 010111111` for the halves with at most 6 black cells.** -/
theorem few010111111 : LeftLatchFew b010111111 6 :=
  leftLatchFew_of packs010111111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨15, 15, Nat.le_refl _, tree010111111p0⟩
    · exact ⟨20, 20, Nat.le_refl _, tree010111111p1⟩
    · exact ⟨13, 13, Nat.le_refl _, tree010111111p2⟩
    · exact ⟨26, 26, Nat.le_refl _, tree010111111p3⟩
    · exact ⟨27, 27, Nat.le_refl _, tree010111111p4⟩
    · exact ⟨22, 22, Nat.le_refl _, tree010111111p5⟩
    · exact ⟨14, 14, Nat.le_refl _, tree010111111p6⟩
    · exact ⟨18, 18, Nat.le_refl _, tree010111111p7⟩
    · exact ⟨24, 24, Nat.le_refl _, tree010111111p8⟩

/-- The block `011011111`, packed in `502` (bit `q` is phase `q`). -/
def b011011111 : List Bool := [false, true, true, false, true, true, true, true, true]

theorem packs011011111 : Packs b011011111 502 9 := ⟨rfl, by decide, by decide⟩

theorem tree011011111p0 : tree (fun y => lf 502 9 0 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree011011111p1 : tree (fun y => lf 502 9 1 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree011011111p2 : tree (fun y => lf 502 9 2 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree011011111p3 : tree (fun y => lf 502 9 3 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree011011111p4 : tree (fun y => lf 502 9 4 14 0 y 0) 14 6 0 0 = true := by
  decide +kernel

theorem tree011011111p5 : tree (fun y => lf 502 9 5 19 0 y 0) 19 6 0 0 = true := by
  decide +kernel

theorem tree011011111p6 : tree (fun y => lf 502 9 6 10 0 y 0) 10 6 0 0 = true := by
  decide +kernel

theorem tree011011111p7 : tree (fun y => lf 502 9 7 29 0 y 0) 29 6 0 0 = true := by
  decide +kernel

theorem tree011011111p8 : tree (fun y => lf 502 9 8 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 011011111` for the halves with at most 6 black cells.** -/
theorem few011011111 : LeftLatchFew b011011111 6 :=
  leftLatchFew_of packs011011111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨18, 18, Nat.le_refl _, tree011011111p0⟩
    · exact ⟨29, 29, Nat.le_refl _, tree011011111p1⟩
    · exact ⟨16, 16, Nat.le_refl _, tree011011111p2⟩
    · exact ⟨21, 21, Nat.le_refl _, tree011011111p3⟩
    · exact ⟨14, 14, Nat.le_refl _, tree011011111p4⟩
    · exact ⟨19, 19, Nat.le_refl _, tree011011111p5⟩
    · exact ⟨10, 10, Nat.le_refl _, tree011011111p6⟩
    · exact ⟨29, 29, Nat.le_refl _, tree011011111p7⟩
    · exact ⟨18, 18, Nat.le_refl _, tree011011111p8⟩

/-- The block `011101111`, packed in `494` (bit `q` is phase `q`). -/
def b011101111 : List Bool := [false, true, true, true, false, true, true, true, true]

theorem packs011101111 : Packs b011101111 494 9 := ⟨rfl, by decide, by decide⟩

theorem tree011101111p0 : tree (fun y => lf 494 9 0 16 0 y 0) 16 6 0 0 = true := by
  decide +kernel

theorem tree011101111p1 : tree (fun y => lf 494 9 1 28 0 y 0) 28 6 0 0 = true := by
  decide +kernel

theorem tree011101111p2 : tree (fun y => lf 494 9 2 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree011101111p3 : tree (fun y => lf 494 9 3 24 0 y 0) 24 6 0 0 = true := by
  decide +kernel

theorem tree011101111p4 : tree (fun y => lf 494 9 4 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree011101111p5 : tree (fun y => lf 494 9 5 20 0 y 0) 20 6 0 0 = true := by
  decide +kernel

theorem tree011101111p6 : tree (fun y => lf 494 9 6 21 0 y 0) 21 6 0 0 = true := by
  decide +kernel

theorem tree011101111p7 : tree (fun y => lf 494 9 7 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree011101111p8 : tree (fun y => lf 494 9 8 22 0 y 0) 22 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 011101111` for the halves with at most 6 black cells.** -/
theorem few011101111 : LeftLatchFew b011101111 6 :=
  leftLatchFew_of packs011101111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨16, 16, Nat.le_refl _, tree011101111p0⟩
    · exact ⟨28, 28, Nat.le_refl _, tree011101111p1⟩
    · exact ⟨24, 24, Nat.le_refl _, tree011101111p2⟩
    · exact ⟨24, 24, Nat.le_refl _, tree011101111p3⟩
    · exact ⟨18, 18, Nat.le_refl _, tree011101111p4⟩
    · exact ⟨20, 20, Nat.le_refl _, tree011101111p5⟩
    · exact ⟨21, 21, Nat.le_refl _, tree011101111p6⟩
    · exact ⟨26, 26, Nat.le_refl _, tree011101111p7⟩
    · exact ⟨22, 22, Nat.le_refl _, tree011101111p8⟩

/-- The block `011111111`, packed in `510` (bit `q` is phase `q`). -/
def b011111111 : List Bool := [false, true, true, true, true, true, true, true, true]

theorem packs011111111 : Packs b011111111 510 9 := ⟨rfl, by decide, by decide⟩

theorem tree011111111p0 : tree (fun y => lf 510 9 0 15 0 y 0) 15 6 0 0 = true := by
  decide +kernel

theorem tree011111111p1 : tree (fun y => lf 510 9 1 26 0 y 0) 26 6 0 0 = true := by
  decide +kernel

theorem tree011111111p2 : tree (fun y => lf 510 9 2 12 0 y 0) 12 6 0 0 = true := by
  decide +kernel

theorem tree011111111p3 : tree (fun y => lf 510 9 3 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree011111111p4 : tree (fun y => lf 510 9 4 13 0 y 0) 13 6 0 0 = true := by
  decide +kernel

theorem tree011111111p5 : tree (fun y => lf 510 9 5 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree011111111p6 : tree (fun y => lf 510 9 6 11 0 y 0) 11 6 0 0 = true := by
  decide +kernel

theorem tree011111111p7 : tree (fun y => lf 510 9 7 18 0 y 0) 18 6 0 0 = true := by
  decide +kernel

theorem tree011111111p8 : tree (fun y => lf 510 9 8 23 0 y 0) 23 6 0 0 = true := by
  decide +kernel

/-- **`LeftLatch 011111111` for the halves with at most 6 black cells.** -/
theorem few011111111 : LeftLatchFew b011111111 6 :=
  leftLatchFew_of packs011111111 6 fun φ hφ => by
    rcases (show φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4 ∨ φ = 5 ∨ φ = 6 ∨ φ = 7 ∨ φ = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨15, 15, Nat.le_refl _, tree011111111p0⟩
    · exact ⟨26, 26, Nat.le_refl _, tree011111111p1⟩
    · exact ⟨12, 12, Nat.le_refl _, tree011111111p2⟩
    · exact ⟨18, 18, Nat.le_refl _, tree011111111p3⟩
    · exact ⟨13, 13, Nat.le_refl _, tree011111111p4⟩
    · exact ⟨18, 18, Nat.le_refl _, tree011111111p5⟩
    · exact ⟨11, 11, Nat.le_refl _, tree011111111p6⟩
    · exact ⟨18, 18, Nat.le_refl _, tree011111111p7⟩
    · exact ⟨23, 23, Nat.le_refl _, tree011111111p8⟩

/-- The primitive blocks of the periods 3, 5, 6, 7 and 9 with both colors, one per rotation class. -/
def lockFree : List (List Bool) := [b001, b011, b00001, b00011, b00101, b00111, b01011, b01111, b000001, b000011, b000101, b000111, b001011, b001101, b001111, b010111, b011111, b0000001, b0000011, b0000101, b0000111, b0001001, b0001011, b0001101, b0001111, b0010011, b0010101, b0010111, b0011011, b0011101, b0011111, b0101011, b0101111, b0110111, b0111111, b000000001, b000000011, b000000101, b000000111, b000001001, b000001011, b000001101, b000001111, b000010001, b000010011, b000010101, b000010111, b000011001, b000011011, b000011101, b000011111, b000100011, b000100101, b000100111, b000101001, b000101011, b000101101, b000101111, b000110011, b000110101, b000110111, b000111001, b000111011, b000111101, b000111111, b001001011, b001001101, b001001111, b001010011, b001010101, b001010111, b001011011, b001011101, b001011111, b001100111, b001101011, b001101101, b001101111, b001110101, b001110111, b001111011, b001111101, b001111111, b010101011, b010101111, b010110111, b010111011, b010111111, b011011111, b011101111, b011111111]

theorem lockFree_length : lockFree.length = 91 := rfl

/-- **`LeftLatch` at the periods 3, 5, 6, 7 and 9 for the halves with at most 6 black cells.** -/
theorem leftLatchFew_lockFree : ∀ b ∈ lockFree, LeftLatchFew b 6 :=
  List.forall_mem_cons.2 ⟨few001, List.forall_mem_cons.2 ⟨few011, List.forall_mem_cons.2 ⟨few00001, List.forall_mem_cons.2 ⟨few00011, List.forall_mem_cons.2 ⟨few00101, List.forall_mem_cons.2 ⟨few00111, List.forall_mem_cons.2 ⟨few01011, List.forall_mem_cons.2 ⟨few01111, List.forall_mem_cons.2 ⟨few000001, List.forall_mem_cons.2 ⟨few000011, List.forall_mem_cons.2 ⟨few000101, List.forall_mem_cons.2 ⟨few000111, List.forall_mem_cons.2 ⟨few001011, List.forall_mem_cons.2 ⟨few001101, List.forall_mem_cons.2 ⟨few001111, List.forall_mem_cons.2 ⟨few010111, List.forall_mem_cons.2 ⟨few011111, List.forall_mem_cons.2 ⟨few0000001, List.forall_mem_cons.2 ⟨few0000011, List.forall_mem_cons.2 ⟨few0000101, List.forall_mem_cons.2 ⟨few0000111, List.forall_mem_cons.2 ⟨few0001001, List.forall_mem_cons.2 ⟨few0001011, List.forall_mem_cons.2 ⟨few0001101, List.forall_mem_cons.2 ⟨few0001111, List.forall_mem_cons.2 ⟨few0010011, List.forall_mem_cons.2 ⟨few0010101, List.forall_mem_cons.2 ⟨few0010111, List.forall_mem_cons.2 ⟨few0011011, List.forall_mem_cons.2 ⟨few0011101, List.forall_mem_cons.2 ⟨few0011111, List.forall_mem_cons.2 ⟨few0101011, List.forall_mem_cons.2 ⟨few0101111, List.forall_mem_cons.2 ⟨few0110111, List.forall_mem_cons.2 ⟨few0111111, List.forall_mem_cons.2 ⟨few000000001, List.forall_mem_cons.2 ⟨few000000011, List.forall_mem_cons.2 ⟨few000000101, List.forall_mem_cons.2 ⟨few000000111, List.forall_mem_cons.2 ⟨few000001001, List.forall_mem_cons.2 ⟨few000001011, List.forall_mem_cons.2 ⟨few000001101, List.forall_mem_cons.2 ⟨few000001111, List.forall_mem_cons.2 ⟨few000010001, List.forall_mem_cons.2 ⟨few000010011, List.forall_mem_cons.2 ⟨few000010101, List.forall_mem_cons.2 ⟨few000010111, List.forall_mem_cons.2 ⟨few000011001, List.forall_mem_cons.2 ⟨few000011011, List.forall_mem_cons.2 ⟨few000011101, List.forall_mem_cons.2 ⟨few000011111, List.forall_mem_cons.2 ⟨few000100011, List.forall_mem_cons.2 ⟨few000100101, List.forall_mem_cons.2 ⟨few000100111, List.forall_mem_cons.2 ⟨few000101001, List.forall_mem_cons.2 ⟨few000101011, List.forall_mem_cons.2 ⟨few000101101, List.forall_mem_cons.2 ⟨few000101111, List.forall_mem_cons.2 ⟨few000110011, List.forall_mem_cons.2 ⟨few000110101, List.forall_mem_cons.2 ⟨few000110111, List.forall_mem_cons.2 ⟨few000111001, List.forall_mem_cons.2 ⟨few000111011, List.forall_mem_cons.2 ⟨few000111101, List.forall_mem_cons.2 ⟨few000111111, List.forall_mem_cons.2 ⟨few001001011, List.forall_mem_cons.2 ⟨few001001101, List.forall_mem_cons.2 ⟨few001001111, List.forall_mem_cons.2 ⟨few001010011, List.forall_mem_cons.2 ⟨few001010101, List.forall_mem_cons.2 ⟨few001010111, List.forall_mem_cons.2 ⟨few001011011, List.forall_mem_cons.2 ⟨few001011101, List.forall_mem_cons.2 ⟨few001011111, List.forall_mem_cons.2 ⟨few001100111, List.forall_mem_cons.2 ⟨few001101011, List.forall_mem_cons.2 ⟨few001101101, List.forall_mem_cons.2 ⟨few001101111, List.forall_mem_cons.2 ⟨few001110101, List.forall_mem_cons.2 ⟨few001110111, List.forall_mem_cons.2 ⟨few001111011, List.forall_mem_cons.2 ⟨few001111101, List.forall_mem_cons.2 ⟨few001111111, List.forall_mem_cons.2 ⟨few010101011, List.forall_mem_cons.2 ⟨few010101111, List.forall_mem_cons.2 ⟨few010110111, List.forall_mem_cons.2 ⟨few010111011, List.forall_mem_cons.2 ⟨few010111111, List.forall_mem_cons.2 ⟨few011011111, List.forall_mem_cons.2 ⟨few011101111, List.forall_mem_cons.2 ⟨few011111111, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end FewBlackLatch
end Rule30Open
