module

public import Rule30Open.Complexity.LateSeedCut

/-!
# Late seeds need at least `(a - 3)/2` levels for every `a`, and `t ≥ a - 1` for every `a ≥ 3`

`LateSep a Rmax t` of [LateSeedCut](LateSeedCut.lean) says that the white completion and the late seeds `(R, d)` with
`R ≤ Rmax`, `d ≤ 1` and `R + d + ⌈a/2⌉ ≤ t` give every two settings of the `a` leftmost cells of the cone different
centers after `t` steps. Number the probes `i = 0` (white) and `i = 2R + d + 1` (`probeAt`); every probe has a number
below `2 Rmax + 3` and below `2 (t - ⌈a/2⌉) + 2` (`probe_index`). Separated settings have pairwise different lists of
answers (`answers`), so `2 ^ a` is at most the number of Boolean lists of that length (`two_pow_le_of_sep`):

* `lateSep_count`: separation needs `a ≤ 2 Rmax + 3`, for every `a`, `Rmax` and `t`;
* `lateSep_time`, `lateSep_time_le`: separation needs `a ≤ 2 (t - ⌈a/2⌉) + 2`, so `a ≤ t + 1` once `⌈a/2⌉ ≤ t`.

`lateCen_succ` is the exact reduction from `a + 1` cells to `a` cells: the setting `2 ^ a b + P` of `a + 1` cells with
the completion `r` has the center of the setting `P` of `a` cells with the completion `2 r + b`, so the cell next to the
cut joins the completion.

The natural-language argument is `LateSeedCount.md`, beside this file.
-/

@[expose] public section

namespace Rule30Open.LateSeedCount

/-- All Boolean lists of length `n`. -/
def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).map (false :: ·) ++ (boolLists n).map (true :: ·)

theorem length_boolLists : ∀ n, (boolLists n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [boolLists, List.length_append, List.length_map, length_boolLists n, Nat.pow_succ]
    omega

theorem mem_boolLists : ∀ l : List Bool, l ∈ boolLists l.length
  | [] => by simp [boolLists]
  | b :: l => by
    have ih := mem_boolLists l
    cases b <;> simp [boolLists, ih]

theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, h, hf => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj h.2 (fun u hu v hv e =>
      hf u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) e)⟩
    intro hm
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
    have : y = x := hf y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hxy
    exact h.1 (this ▸ hy)

/-- Probe number `i`: the white completion for `i = 0`, the late seed `(R, d)` for `i = 2 R + d + 1`. -/
def probeAt (a t i : Nat) : Nat := if i = 0 then 0 else 2 ^ seedPos a t ((i - 1) / 2) ((i - 1) % 2)

/-- The answers of the first `m` probes for the setting `P`. -/
def answers (a t m P : Nat) : List Bool := (List.range m).map (fun i => lateCen a t (probeAt a t i) P)

theorem length_answers (a t m P : Nat) : (answers a t m P).length = m := by
  simp [answers]

/-- Every probe of `LateSep a Rmax t` has a number below `2 Rmax + 3` and below `2 (t - ⌈a/2⌉) + 2`. -/
theorem probe_index (a Rmax t r : Nat) (h : LateProbe a Rmax t r) :
    ∃ i, i < 2 * Rmax + 3 ∧ i < 2 * (t - (a + 1) / 2) + 2 ∧ r = probeAt a t i := by
  rcases h with rfl | ⟨R, d, hR, hd, ht, rfl⟩
  · exact ⟨0, by omega, by omega, by simp [probeAt]⟩
  · refine ⟨2 * R + d + 1, by omega, by omega, ?_⟩
    unfold probeAt
    rw [show (2 * R + d + 1 - 1) / 2 = R by omega, show (2 * R + d + 1 - 1) % 2 = d by omega]
    simp

/-- **Counting.** If every probe has a number below `m`, separation needs `2 ^ a ≤ 2 ^ m`. -/
theorem two_pow_le_of_sep (a Rmax t m : Nat) (hsep : LateSep a Rmax t)
    (hm : ∀ r, LateProbe a Rmax t r → ∃ i, i < m ∧ r = probeAt a t i) : 2 ^ a ≤ 2 ^ m := by
  have hinj : ∀ P, P < 2 ^ a → ∀ Q, Q < 2 ^ a → answers a t m P = answers a t m Q → P = Q := by
    intro P hP Q hQ he
    by_cases hPQ : P = Q
    · exact hPQ
    · obtain ⟨r, hr, hd⟩ := hsep P Q hP hQ hPQ
      obtain ⟨i, hi, rfl⟩ := hm r hr
      exact absurd (List.map_inj_left.mp he i (List.mem_range.mpr hi)) hd
  have hnd : ((List.range (2 ^ a)).map (answers a t m)).Nodup :=
    nodup_map_of_inj List.nodup_range
      (fun x hx y hy e => hinj x (List.mem_range.mp hx) y (List.mem_range.mp hy) e)
  have hsub : (List.range (2 ^ a)).map (answers a t m) ⊆ boolLists m := by
    intro l hl
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp hl
    have h := mem_boolLists (answers a t m P)
    rwa [length_answers] at h
  have h := hnd.length_le_of_subset hsub
  rwa [List.length_map, List.length_range, length_boolLists] at h

/-- **At least `(a - 3)/2` levels of late seeds**, for every `a`. -/
theorem lateSep_count (a Rmax t : Nat) (h : LateSep a Rmax t) : a ≤ 2 * Rmax + 3 := by
  have h2 := two_pow_le_of_sep a Rmax t (2 * Rmax + 3) h (fun r hr => by
    obtain ⟨i, hi, _, he⟩ := probe_index a Rmax t r hr
    exact ⟨i, hi, he⟩)
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h2

/-- **The probes inside the cone**: separation needs `a ≤ 2 (t - ⌈a/2⌉) + 2`, for every `a`. -/
theorem lateSep_time (a Rmax t : Nat) (h : LateSep a Rmax t) : a ≤ 2 * (t - (a + 1) / 2) + 2 := by
  have h2 := two_pow_le_of_sep a Rmax t (2 * (t - (a + 1) / 2) + 2) h (fun r hr => by
    obtain ⟨i, _, hi, he⟩ := probe_index a Rmax t r hr
    exact ⟨i, hi, he⟩)
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h2

/-- **Not before `t = a - 1`**: once the cone holds a late seed (`⌈a/2⌉ ≤ t`), separation needs `a ≤ t + 1`. -/
theorem lateSep_time_le (a Rmax t : Nat) (h : LateSep a Rmax t) (ht : (a + 1) / 2 ≤ t) : a ≤ t + 1 := by
  have := lateSep_time a Rmax t h
  omega

/-- **The cell next to the cut joins the completion.** The center for `a + 1` cells with the setting `2 ^ a b + P` and
the completion `r` is the center for `a` cells with the setting `P` and the completion `2 r + b` (for `P < 2 ^ a` and
`b ≤ 1` this splits the `a + 1` cells into the `a` left cells and the cell next to the cut). -/
theorem lateCen_succ (a t r P b : Nat) :
    lateCen (a + 1) t r (2 ^ a * b + P) = lateCen a t (2 * r + b) P := by
  unfold lateCen
  have : 2 ^ (a + 1) * r + (2 ^ a * b + P) = 2 ^ a * (2 * r + b) + P := by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [this]

end Rule30Open.LateSeedCount
