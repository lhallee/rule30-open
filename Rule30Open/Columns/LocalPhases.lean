module

public import Rule30Open.Columns.BitPhases

/-!
# The game decided phase by phase with the images of one block

[BitPhases](BitPhases.md) checks the finite game in the kernel one phase at a time (`phaseCheck`), but it takes the
images of every node on the tables of all the phases of the block side by side (`reach`), so at `K` cells and period
`P` each image is a number of `P * 2 ^ (K + 2)` bits. One step of the game moves the nodes of each phase to the next
phase and nowhere else, so the nodes of phase `φ` after `D` images are `D` images of tables of one block, taken along
the phases `φ - D, …, φ - 1`. `reachAt` computes them that way, on numbers of `2 ^ (K + 2)` bits.

* `reachAt`, `localCheck`: the images of one block, and the check of `phaseCheck` with them in place of `reach`.
* `play_reachAt`: `n` steps after the column starts repeating the block, the node of the real row lies in `n` images
  of the block of its phase.
* `held_column`: the argument of `phases_column` from any tables that hold the late nodes of the real row at their
  phase and whose refinement empties one side.
* `local_column`, `center_not_local`, `local_not_eventuallyWord`: `phases_column` and its corollaries with
  `localCheck`; `column_not_local_list`, `center_not_local_list`, `local_list_not_eventually`: the same for every entry
  of a list of blocks.

The natural-language argument is `LocalPhases.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open

open Ruliology.CellularAutomata

namespace BitGame

/-- `n` images of every node on the one block of phase `φ`: the image, under the step of the phase before,
`(φ + P - 1) % P`, of `n - 1` images on the block of that phase. -/
def reachAt (b : List Bool) (K : Nat) : Nat → Nat → Nat
  | 0, _ => full 1 K
  | n + 1, φ => post [col b ((φ + b.length - 1) % b.length)] K (reachAt b K n ((φ + b.length - 1) % b.length))

/-- The check of `phaseCheck` at phase `φ`, with the `D` images of `reachAt`, moved to the block of `φ`, in place of
those of `reach`. -/
def localCheck (b : List Bool) (K D rounds fuel φ : Nat) : Bool :=
  let m := Nat.shiftLeft (reachAt b K D φ) (Nat.mul φ (2 ^ (K + 2)))
  refine b K fuel φ rounds (Nat.land m (Nat.xor (full b.length K) (valMask b K))) (Nat.land m (valMask b K))

/-- The phase before the phase after `x` is `x`. -/
theorem pred_phase {P x : Nat} (hP : 0 < P) (hx : x < P) : ((x + 1) % P + P - 1) % P = x := by
  rcases Nat.lt_or_ge (x + 1) P with h | h
  · rw [Nat.mod_eq_of_lt h, show x + 1 + P - 1 = x + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · rw [show x + 1 = P by omega, Nat.mod_self, show 0 + P - 1 = x by omega, Nat.mod_eq_of_lt hx]

/-- **After `n` steps the play is in `n` images of the block of its phase.** If column `k` repeats `b` from time `T`,
the cells `k + 1, …, k + K` at any time `t ≥ T + n` form a node of `reachAt b K n` at the phase of `t`. -/
theorem play_reachAt (init : Int → Bool) (b : List Bool) (K : Nat) (hK : 1 ≤ K) (k : Int) (T shift : Nat)
    (hP : 0 < b.length) (h : ∀ t : Nat, T ≤ t → evolve init t k = col b (t + shift)) :
    ∀ n t, T + n ≤ t → (reachAt b K n ((t + shift) % b.length)).testBit (codeFrom init t (k + 1) K) = true := by
  intro n
  induction n with
  | zero =>
    intro t _
    show (full 1 K).testBit _ = true
    rw [full_testBit, Nat.one_mul]
    exact decide_eq_true (Nat.lt_of_lt_of_le (codeFrom_lt init t K (k + 1))
      (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ n ih =>
    intro t ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hph : (t' + 1 + shift) % b.length = ((t' + shift) % b.length + 1) % b.length := by
      rw [mod_succ_mod, show t' + 1 + shift = t' + shift + 1 by omega]
    have hprev : ((t' + 1 + shift) % b.length + b.length - 1) % b.length = (t' + shift) % b.length := by
      rw [hph]; exact pred_phase hP (Nat.mod_lt _ hP)
    have hc : col b ((t' + shift) % b.length) = evolve init t' k := by
      rw [h t' (by omega)]; unfold col; rw [Nat.mod_mod]
    have hcode : codeFrom init (t' + 1) (k + 1) K = GameMask.move K (col [col b ((t' + shift) % b.length)] 0)
        (evolve init t' (k + 1 + K)) (codeFrom init t' (k + 1) K) := by
      rw [codeFrom_succ, GameMask.move_eq, show k + 1 - 1 = k by omega]
      show _ = Rule30StripCertificates.stripStep K (col b ((t' + shift) % b.length)) _ _
      rw [hc]
    show (post [col b (((t' + 1 + shift) % b.length + b.length - 1) % b.length)] K
      (reachAt b K n (((t' + 1 + shift) % b.length + b.length - 1) % b.length))).testBit _ = true
    rw [hprev, hcode]
    have hs := post_sound [col b ((t' + shift) % b.length)] K hK (reachAt b K n ((t' + shift) % b.length)) 0
      (codeFrom init t' (k + 1) K) (evolve init t' (k + 1 + K)) (by simp) (codeFrom_lt init t' K (k + 1))
      (by rw [Nat.zero_mul, Nat.zero_add]; exact ih t' (by omega))
    have e : (0 + 1) % [col b ((t' + shift) % b.length)].length = 0 := by simp
    rwa [e, Nat.zero_mul, Nat.zero_add] at hs

end BitGame

open BitGame

/-- **The argument of `phases_column`, from any tables that hold the play.** If column `k` of the orbit of a row with a
leftmost 1 repeats `b` from time `T`, it is impossible that at each phase `φ` some table `M` holds the node of the real
row at every late time of phase `φ` and the refinement of `M`, split by the value of the column left of `k`, empties
one side within some rounds and fuel. -/
theorem held_column (init : Int → Bool) (m : Int) (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false)
    (b : List Bool) (K : Nat) (hK : 1 ≤ K) (hP : 1 ≤ b.length) (k : Int) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → evolve init t k = col b (t + shift))
    (hall : ∀ φ, φ < b.length → ∃ M rounds fuel,
      (∃ N, ∀ t, N ≤ t → (t + shift) % b.length = φ → M.testBit (pos init b K k shift t) = true) ∧
      refine b K fuel φ rounds (Nat.land M (Nat.xor (full b.length K) (valMask b K))) (Nat.land M (valMask b K)) =
        true) :
    False := by
  have hB := Nat.two_pow_pos (K + 2)
  have hKB : 2 ^ K < 2 ^ (K + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  let phase : Nat → Nat := fun t => (t + shift) % b.length
  let code : Nat → Nat := fun t => codeFrom init t (k + 1) K
  have hcode : ∀ t, code t < 2 ^ K := fun t => codeFrom_lt init t K (k + 1)
  have hpos : ∀ t, pos init b K k shift t = phase t * 2 ^ (K + 2) + code t := fun t => rfl
  -- the column left of `k` is the value of the node
  have hleft : ∀ t, T ≤ t → evolve init t (k - 1) = value b (phase t) (code t) := fun t ht => by
    rw [left_cell init t k, h (t + 1) (by omega), h t ht]
    unfold value col
    have e1 : (t + 1 + shift) % b.length = (phase t + 1) % b.length := by
      show _ = ((t + shift) % b.length + 1) % b.length
      rw [mod_succ_mod, show t + 1 + shift = t + shift + 1 by omega]
    have e2 : (t + shift) % b.length = phase t % b.length := by
      show _ = (t + shift) % b.length % b.length; rw [Nat.mod_mod]
    rw [e1, e2, testBit_codeFrom, decide_eq_true (by omega), Bool.true_and, show k + 1 + ((0 : Nat) : Int) = k + 1 by
      omega]
  -- at each phase the value is eventually constant
  have hconst : ∀ φ, φ < b.length → ∃ N, ∀ t1 t2, N ≤ t1 → N ≤ t2 → phase t1 = φ → phase t2 = φ →
      value b φ (code t1) = value b φ (code t2) := by
    intro φ hφ
    obtain ⟨M, rounds, fuel, ⟨N0, hN0⟩, hφc⟩ := hall φ hφ
    refine Classical.byContradiction fun hno => ?_
    -- otherwise both values recur at phase `φ`
    have hrec : ∀ v : Bool, ∀ N, ∃ t, N ≤ t ∧ phase t = φ ∧ value b φ (code t) = v := by
      intro v N
      refine Classical.byContradiction fun hn => hno ⟨N + T + 1, fun t1 t2 h1 h2 e1 e2 => ?_⟩
      have a1 : value b φ (code t1) = !v := by
        cases hv : value b φ (code t1)
        · cases v
          · exact absurd ⟨t1, by omega, e1, hv⟩ hn
          · rfl
        · cases v
          · rfl
          · exact absurd ⟨t1, by omega, e1, hv⟩ hn
      have a2 : value b φ (code t2) = !v := by
        cases hv : value b φ (code t2)
        · cases v
          · exact absurd ⟨t2, by omega, e2, hv⟩ hn
          · rfl
        · cases v
          · rfl
          · exact absurd ⟨t2, by omega, e2, hv⟩ hn
      rw [a1, a2]
    -- a node of each value is visited again and again
    have hvisit : ∀ v : Bool, ∃ r, r < 2 ^ K ∧ value b φ r = v ∧ ∀ N, ∃ t, N ≤ t ∧ phase t = φ ∧ code t = r := by
      intro v
      obtain ⟨r, hr, hr'⟩ := pigeonhole (fun t => phase t = φ ∧ value b φ (code t) = v) code (2 ^ K)
        (fun N => by obtain ⟨t, ht, e, ev⟩ := hrec v N; exact ⟨t, ht, ⟨e, ev⟩, hcode t⟩)
      refine ⟨r, hr, ?_, fun N => ?_⟩
      · obtain ⟨t, -, ⟨-, ev⟩, ec⟩ := hr' 0
        rw [← ec]; exact ev
      · obtain ⟨t, ht, ⟨e, -⟩, ec⟩ := hr' N
        exact ⟨t, ht, e, ec⟩
    obtain ⟨ra, hra, va, visA⟩ := hvisit false
    obtain ⟨rb, hrb, vb, visB⟩ := hvisit true
    have hraB : ra < 2 ^ (K + 2) := by omega
    have hrbB : rb < 2 ^ (K + 2) := by omega
    -- visits as positions, in either order
    have order : ∀ r r', (∀ N, ∃ t, N ≤ t ∧ phase t = φ ∧ code t = r) → (∀ N, ∃ t, N ≤ t ∧ phase t = φ ∧ code t = r') →
        ∀ N, ∃ t1 t2, N ≤ t1 ∧ t1 < t2 ∧ pos init b K k shift t1 = φ * 2 ^ (K + 2) + r ∧
          pos init b K k shift t2 = φ * 2 ^ (K + 2) + r' := fun r r' hr hr' N => by
      obtain ⟨t1, ht1, e1, c1⟩ := hr N
      obtain ⟨t2, ht2, e2, c2⟩ := hr' (t1 + 1)
      exact ⟨t1, t2, ht1, by omega, by rw [hpos, e1, c1], by rw [hpos, e2, c2]⟩
    have hrefine := refine_sound init b K hK k T shift hP h fuel φ _ _ (order ra rb visA visB)
      (order rb ra visB visA) rounds
    -- the two nodes start in their sides, since `M` holds every late visit
    obtain ⟨tA, htA, eA, cA⟩ := visA N0
    obtain ⟨tB, htB, eB, cB⟩ := visB N0
    have hMA := hN0 tA htA eA
    have hMB := hN0 tB htB eB
    rw [hpos, eA, cA] at hMA
    rw [hpos, eB, cB] at hMB
    have hgA := blk_lt hφ hraB
    have hgB := blk_lt hφ hrbB
    have hdivA : (φ * 2 ^ (K + 2) + ra) / 2 ^ (K + 2) = φ := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hraB, Nat.add_zero]
    have hdivB : (φ * 2 ^ (K + 2) + rb) / 2 ^ (K + 2) = φ := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hrbB, Nat.add_zero]
    have hvalA : value b φ (φ * 2 ^ (K + 2) + ra) = value b φ ra := by
      unfold value; rw [testBit_zero_blk]
    have hvalB : value b φ (φ * 2 ^ (K + 2) + rb) = value b φ rb := by
      unfold value; rw [testBit_zero_blk]
    have hfalse := hrefine (Nat.land M (Nat.xor (full b.length K) (valMask b K))) (Nat.land M (valMask b K))
      (by
        show (M &&& (full b.length K ^^^ valMask b K)).testBit _ = true
        rw [Nat.testBit_and, Nat.testBit_xor, hMA, full_testBit, valMask_testBit _ _ _ hgA, hdivA, hvalA, va,
          decide_eq_true hgA]
        rfl)
      (by
        show (M &&& valMask b K).testBit _ = true
        rw [Nat.testBit_and, hMB, valMask_testBit _ _ _ hgB, hdivB, hvalB, vb]
        rfl)
    rw [hφc] at hfalse
    exact Bool.noConfusion hfalse
  -- one bound for every phase
  obtain ⟨N, hN⟩ := common_bound (fun φ N => ∀ t1 t2, N ≤ t1 → N ≤ t2 → phase t1 = φ → phase t2 = φ →
      value b φ (code t1) = value b φ (code t2))
    (fun φ N N' hle hR t1 t2 h1 h2 => hR t1 t2 (by omega) (by omega)) b.length hconst
  have hphase : ∀ t, phase (t + b.length) = phase t := fun t => by
    show (t + b.length + shift) % b.length = (t + shift) % b.length
    rw [show t + b.length + shift = t + shift + b.length by omega, Nat.add_mod_right]
  exact adjacent_columns init m hm hz (k - 1) (N + T) b.length hP
    (fun t ht => by
      rw [hleft (t + b.length) (by omega), hleft t (by omega), hphase t]
      exact hN (phase t) (Nat.mod_lt _ hP) _ _ (by omega) (by omega) (hphase t) rfl)
    (fun t ht => by
      rw [show k - 1 + 1 = k by omega, h (t + b.length) (by omega), h t (by omega)]
      unfold col
      rw [show t + b.length + shift = t + shift + b.length by omega, Nat.add_mod_right])

/-- **`phases_column` with `localCheck`.** No column of the orbit of a row with a leftmost 1 repeats a block, from any
time on and in any rotation, if at each phase some number of images, rounds and fuel make `localCheck` succeed. -/
theorem local_column (init : Int → Bool) (m : Int) (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false)
    (b : List Bool) (K : Nat) (hK : 1 ≤ K) (hP : 1 ≤ b.length)
    (hall : ∀ φ, φ < b.length → ∃ D rounds fuel, localCheck b K D rounds fuel φ = true) (k : Int) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → evolve init t k = col b (t + shift)) : False :=
  held_column init m hm hz b K hK hP k T shift h fun φ hφ => by
    obtain ⟨D, rounds, fuel, hc⟩ := hall φ hφ
    refine ⟨Nat.shiftLeft (reachAt b K D φ) (Nat.mul φ (2 ^ (K + 2))), rounds, fuel, ⟨T + D, fun t ht e => ?_⟩, hc⟩
    have hJ := play_reachAt init b K hK k T shift hP h D t ht
    rw [e] at hJ
    show (reachAt b K D φ <<< (φ * 2 ^ (K + 2))).testBit
      ((t + shift) % b.length * 2 ^ (K + 2) + codeFrom init t (k + 1) K) = true
    rw [e, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, hJ]
    simp

/-- **The center column does not repeat a block whose phases all pass `localCheck`**, from any time on and in any
phase. -/
theorem center_not_local (b : List Bool) (K : Nat) (hK : 1 ≤ K) (hP : 1 ≤ b.length)
    (hall : ∀ φ, φ < b.length → ∃ D rounds fuel, localCheck b K D rounds fuel φ = true)
    (T shift : Nat) (h : ∀ t : Nat, T ≤ t → Rule30Prize.center t = b.getD ((t + shift) % b.length) false) : False :=
  local_column single 0 rfl (fun x hx => decide_eq_false (by omega)) b K hK hP hall 0 T shift fun t ht => by
    rw [evolve_single_center, h t ht]
    unfold col
    rw [bit_eq_getD]

/-- The same in the kit's form `Rule30StripCertificates.EventuallyWord`. -/
theorem local_not_eventuallyWord (b : List Bool) (K : Nat) (hK : 1 ≤ K) (hP : 1 ≤ b.length)
    (hall : ∀ φ, φ < b.length → ∃ D rounds fuel, localCheck b K D rounds fuel φ = true) :
    ¬ Rule30StripCertificates.EventuallyWord b := by
  rintro ⟨T, hT⟩
  refine center_not_local b K hK hP hall T (b.length * T - T) fun t ht => ?_
  rw [← evolve_single_center, evolve_single_eq_cell]
  show Rule30Jen.cell t 0 = _
  have hLT : T ≤ b.length * T := Nat.le_mul_of_pos_left T hP
  rw [hT t ht, show t + (b.length * T - T) = t - T + b.length * T by omega, Nat.add_mul_mod_self_left]

/-- For every entry `((n, bits), K)` of a list whose phases all pass at width `K`, no column of the orbit of a row with
a leftmost 1 repeats the block `wordOf n bits`, from any time on and read from any phase. -/
theorem column_not_local_list (L : List ((Nat × Nat) × Nat))
    (hpos : ∀ e ∈ L, 1 ≤ e.2 ∧ 1 ≤ e.1.1)
    (hL : ∀ e ∈ L, ∀ φ, φ < e.1.1 → ∃ D rounds fuel,
      localCheck (Rule30StripCertificateTable.wordOf e.1.1 e.1.2) e.2 D rounds fuel φ = true)
    (e : (Nat × Nat) × Nat) (he : e ∈ L) (init : Int → Bool) (m : Int) (hm : init m = true)
    (hz : ∀ x : Int, x < m → init x = false) (k : Int) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → evolve init t k =
      (Rule30StripCertificateTable.wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) : False := by
  have hlen := Rule30StripCertificateTable.wordOf_length e.1.1 e.1.2
  refine local_column init m hm hz _ e.2 (hpos e he).1 (by rw [hlen]; exact (hpos e he).2)
    (fun φ hφ => hL e he φ (by rw [hlen] at hφ; exact hφ)) k T shift fun t ht => ?_
  rw [h t ht]
  unfold col
  rw [bit_eq_getD, hlen]

/-- Every entry of a list of blocks with widths whose phases all pass excludes its block for the center column. -/
theorem center_not_local_list (L : List ((Nat × Nat) × Nat))
    (hpos : ∀ e ∈ L, 1 ≤ e.2 ∧ 1 ≤ e.1.1)
    (hL : ∀ e ∈ L, ∀ φ, φ < e.1.1 → ∃ D rounds fuel,
      localCheck (Rule30StripCertificateTable.wordOf e.1.1 e.1.2) e.2 D rounds fuel φ = true)
    (e : (Nat × Nat) × Nat) (he : e ∈ L) (T shift : Nat)
    (h : ∀ t : Nat, T ≤ t → Rule30Prize.center t =
      (Rule30StripCertificateTable.wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) : False := by
  have hlen := Rule30StripCertificateTable.wordOf_length e.1.1 e.1.2
  refine center_not_local _ e.2 (hpos e he).1 (by rw [hlen]; exact (hpos e he).2)
    (fun φ hφ => hL e he φ (by rw [hlen] at hφ; exact hφ)) T shift fun t ht => ?_
  rw [h t ht, hlen]

/-- The same in the kit's form. -/
theorem local_list_not_eventually (L : List ((Nat × Nat) × Nat))
    (hpos : ∀ e ∈ L, 1 ≤ e.2 ∧ 1 ≤ e.1.1)
    (hL : ∀ e ∈ L, ∀ φ, φ < e.1.1 → ∃ D rounds fuel,
      localCheck (Rule30StripCertificateTable.wordOf e.1.1 e.1.2) e.2 D rounds fuel φ = true)
    (e : (Nat × Nat) × Nat) (he : e ∈ L) :
    ¬ Rule30StripCertificates.EventuallyWord (Rule30StripCertificateTable.wordOf e.1.1 e.1.2) := by
  have hlen := Rule30StripCertificateTable.wordOf_length e.1.1 e.1.2
  exact local_not_eventuallyWord _ e.2 (hpos e he).1 (by rw [hlen]; exact (hpos e he).2)
    (fun φ hφ => hL e he φ (by rw [hlen] at hφ; exact hφ))

end Rule30Open
