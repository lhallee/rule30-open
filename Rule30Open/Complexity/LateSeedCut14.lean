module

public import Rule30Open.Complexity.LateSeedCut

/-!
# Late seeds separate the 14 leftmost cells of the cone at every `t ≥ 24`

The kernel checks of [LateSeedCut](LateSeedCut.lean) for `a = 14`. The low `J = 43` bits of the single cell's left edge
repeat with period 8 from `s0 = 57` on (`edge_period_43`), `lateCheck 14 t 20` passes at every `t` from 24 to
`t0 + 7 = 92`, where `t0 = s0 + 20 + 1 + ⌈14/2⌉ = 85` (`late_checks_14_0` to `late_checks_14_68`, one value of `t`
each), and `lateSep_all` gives every `t ≥ 24` (`lateSep_14`). The row statements follow from `late_seed_cut_of_sep` and
`late_seed_width_of_sep` (`late_seed_cut_14`, `late_seed_width_14`).

The module is printed by `python -m computations.late_seed_cut --module 14 24 20`. The natural-language argument is
`LateSeedCut14.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open

theorem edge_period_43 : edgeFrame (57 + 8) % 2 ^ 43 = edgeFrame 57 % 2 ^ 43 := by
  decide +kernel

theorem late_checks_14_0 : (List.range' 24 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_1 : (List.range' 25 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_2 : (List.range' 26 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_3 : (List.range' 27 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_4 : (List.range' 28 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_5 : (List.range' 29 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_6 : (List.range' 30 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_7 : (List.range' 31 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_8 : (List.range' 32 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_9 : (List.range' 33 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_10 : (List.range' 34 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_11 : (List.range' 35 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_12 : (List.range' 36 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_13 : (List.range' 37 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_14 : (List.range' 38 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_15 : (List.range' 39 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_16 : (List.range' 40 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_17 : (List.range' 41 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_18 : (List.range' 42 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_19 : (List.range' 43 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_20 : (List.range' 44 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_21 : (List.range' 45 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_22 : (List.range' 46 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_23 : (List.range' 47 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_24 : (List.range' 48 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_25 : (List.range' 49 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_26 : (List.range' 50 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_27 : (List.range' 51 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_28 : (List.range' 52 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_29 : (List.range' 53 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_30 : (List.range' 54 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_31 : (List.range' 55 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_32 : (List.range' 56 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_33 : (List.range' 57 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_34 : (List.range' 58 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_35 : (List.range' 59 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_36 : (List.range' 60 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_37 : (List.range' 61 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_38 : (List.range' 62 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_39 : (List.range' 63 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_40 : (List.range' 64 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_41 : (List.range' 65 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_42 : (List.range' 66 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_43 : (List.range' 67 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_44 : (List.range' 68 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_45 : (List.range' 69 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_46 : (List.range' 70 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_47 : (List.range' 71 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_48 : (List.range' 72 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_49 : (List.range' 73 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_50 : (List.range' 74 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_51 : (List.range' 75 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_52 : (List.range' 76 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_53 : (List.range' 77 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_54 : (List.range' 78 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_55 : (List.range' 79 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_56 : (List.range' 80 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_57 : (List.range' 81 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_58 : (List.range' 82 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_59 : (List.range' 83 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_60 : (List.range' 84 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_61 : (List.range' 85 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_62 : (List.range' 86 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_63 : (List.range' 87 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_64 : (List.range' 88 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_65 : (List.range' 89 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_66 : (List.range' 90 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_67 : (List.range' 91 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14_68 : (List.range' 92 1).all (fun t => lateCheck 14 t 20) = true := by
  decide +kernel

theorem late_checks_14 : ∀ t, 24 ≤ t → t < 93 → lateCheck 14 t 20 = true := by
  intro t h1 h2
  by_cases c0 : t < 25
  · exact checks_of_all 14 20 24 1 late_checks_14_0 t (by omega) (by omega)
  by_cases c1 : t < 26
  · exact checks_of_all 14 20 25 1 late_checks_14_1 t (by omega) (by omega)
  by_cases c2 : t < 27
  · exact checks_of_all 14 20 26 1 late_checks_14_2 t (by omega) (by omega)
  by_cases c3 : t < 28
  · exact checks_of_all 14 20 27 1 late_checks_14_3 t (by omega) (by omega)
  by_cases c4 : t < 29
  · exact checks_of_all 14 20 28 1 late_checks_14_4 t (by omega) (by omega)
  by_cases c5 : t < 30
  · exact checks_of_all 14 20 29 1 late_checks_14_5 t (by omega) (by omega)
  by_cases c6 : t < 31
  · exact checks_of_all 14 20 30 1 late_checks_14_6 t (by omega) (by omega)
  by_cases c7 : t < 32
  · exact checks_of_all 14 20 31 1 late_checks_14_7 t (by omega) (by omega)
  by_cases c8 : t < 33
  · exact checks_of_all 14 20 32 1 late_checks_14_8 t (by omega) (by omega)
  by_cases c9 : t < 34
  · exact checks_of_all 14 20 33 1 late_checks_14_9 t (by omega) (by omega)
  by_cases c10 : t < 35
  · exact checks_of_all 14 20 34 1 late_checks_14_10 t (by omega) (by omega)
  by_cases c11 : t < 36
  · exact checks_of_all 14 20 35 1 late_checks_14_11 t (by omega) (by omega)
  by_cases c12 : t < 37
  · exact checks_of_all 14 20 36 1 late_checks_14_12 t (by omega) (by omega)
  by_cases c13 : t < 38
  · exact checks_of_all 14 20 37 1 late_checks_14_13 t (by omega) (by omega)
  by_cases c14 : t < 39
  · exact checks_of_all 14 20 38 1 late_checks_14_14 t (by omega) (by omega)
  by_cases c15 : t < 40
  · exact checks_of_all 14 20 39 1 late_checks_14_15 t (by omega) (by omega)
  by_cases c16 : t < 41
  · exact checks_of_all 14 20 40 1 late_checks_14_16 t (by omega) (by omega)
  by_cases c17 : t < 42
  · exact checks_of_all 14 20 41 1 late_checks_14_17 t (by omega) (by omega)
  by_cases c18 : t < 43
  · exact checks_of_all 14 20 42 1 late_checks_14_18 t (by omega) (by omega)
  by_cases c19 : t < 44
  · exact checks_of_all 14 20 43 1 late_checks_14_19 t (by omega) (by omega)
  by_cases c20 : t < 45
  · exact checks_of_all 14 20 44 1 late_checks_14_20 t (by omega) (by omega)
  by_cases c21 : t < 46
  · exact checks_of_all 14 20 45 1 late_checks_14_21 t (by omega) (by omega)
  by_cases c22 : t < 47
  · exact checks_of_all 14 20 46 1 late_checks_14_22 t (by omega) (by omega)
  by_cases c23 : t < 48
  · exact checks_of_all 14 20 47 1 late_checks_14_23 t (by omega) (by omega)
  by_cases c24 : t < 49
  · exact checks_of_all 14 20 48 1 late_checks_14_24 t (by omega) (by omega)
  by_cases c25 : t < 50
  · exact checks_of_all 14 20 49 1 late_checks_14_25 t (by omega) (by omega)
  by_cases c26 : t < 51
  · exact checks_of_all 14 20 50 1 late_checks_14_26 t (by omega) (by omega)
  by_cases c27 : t < 52
  · exact checks_of_all 14 20 51 1 late_checks_14_27 t (by omega) (by omega)
  by_cases c28 : t < 53
  · exact checks_of_all 14 20 52 1 late_checks_14_28 t (by omega) (by omega)
  by_cases c29 : t < 54
  · exact checks_of_all 14 20 53 1 late_checks_14_29 t (by omega) (by omega)
  by_cases c30 : t < 55
  · exact checks_of_all 14 20 54 1 late_checks_14_30 t (by omega) (by omega)
  by_cases c31 : t < 56
  · exact checks_of_all 14 20 55 1 late_checks_14_31 t (by omega) (by omega)
  by_cases c32 : t < 57
  · exact checks_of_all 14 20 56 1 late_checks_14_32 t (by omega) (by omega)
  by_cases c33 : t < 58
  · exact checks_of_all 14 20 57 1 late_checks_14_33 t (by omega) (by omega)
  by_cases c34 : t < 59
  · exact checks_of_all 14 20 58 1 late_checks_14_34 t (by omega) (by omega)
  by_cases c35 : t < 60
  · exact checks_of_all 14 20 59 1 late_checks_14_35 t (by omega) (by omega)
  by_cases c36 : t < 61
  · exact checks_of_all 14 20 60 1 late_checks_14_36 t (by omega) (by omega)
  by_cases c37 : t < 62
  · exact checks_of_all 14 20 61 1 late_checks_14_37 t (by omega) (by omega)
  by_cases c38 : t < 63
  · exact checks_of_all 14 20 62 1 late_checks_14_38 t (by omega) (by omega)
  by_cases c39 : t < 64
  · exact checks_of_all 14 20 63 1 late_checks_14_39 t (by omega) (by omega)
  by_cases c40 : t < 65
  · exact checks_of_all 14 20 64 1 late_checks_14_40 t (by omega) (by omega)
  by_cases c41 : t < 66
  · exact checks_of_all 14 20 65 1 late_checks_14_41 t (by omega) (by omega)
  by_cases c42 : t < 67
  · exact checks_of_all 14 20 66 1 late_checks_14_42 t (by omega) (by omega)
  by_cases c43 : t < 68
  · exact checks_of_all 14 20 67 1 late_checks_14_43 t (by omega) (by omega)
  by_cases c44 : t < 69
  · exact checks_of_all 14 20 68 1 late_checks_14_44 t (by omega) (by omega)
  by_cases c45 : t < 70
  · exact checks_of_all 14 20 69 1 late_checks_14_45 t (by omega) (by omega)
  by_cases c46 : t < 71
  · exact checks_of_all 14 20 70 1 late_checks_14_46 t (by omega) (by omega)
  by_cases c47 : t < 72
  · exact checks_of_all 14 20 71 1 late_checks_14_47 t (by omega) (by omega)
  by_cases c48 : t < 73
  · exact checks_of_all 14 20 72 1 late_checks_14_48 t (by omega) (by omega)
  by_cases c49 : t < 74
  · exact checks_of_all 14 20 73 1 late_checks_14_49 t (by omega) (by omega)
  by_cases c50 : t < 75
  · exact checks_of_all 14 20 74 1 late_checks_14_50 t (by omega) (by omega)
  by_cases c51 : t < 76
  · exact checks_of_all 14 20 75 1 late_checks_14_51 t (by omega) (by omega)
  by_cases c52 : t < 77
  · exact checks_of_all 14 20 76 1 late_checks_14_52 t (by omega) (by omega)
  by_cases c53 : t < 78
  · exact checks_of_all 14 20 77 1 late_checks_14_53 t (by omega) (by omega)
  by_cases c54 : t < 79
  · exact checks_of_all 14 20 78 1 late_checks_14_54 t (by omega) (by omega)
  by_cases c55 : t < 80
  · exact checks_of_all 14 20 79 1 late_checks_14_55 t (by omega) (by omega)
  by_cases c56 : t < 81
  · exact checks_of_all 14 20 80 1 late_checks_14_56 t (by omega) (by omega)
  by_cases c57 : t < 82
  · exact checks_of_all 14 20 81 1 late_checks_14_57 t (by omega) (by omega)
  by_cases c58 : t < 83
  · exact checks_of_all 14 20 82 1 late_checks_14_58 t (by omega) (by omega)
  by_cases c59 : t < 84
  · exact checks_of_all 14 20 83 1 late_checks_14_59 t (by omega) (by omega)
  by_cases c60 : t < 85
  · exact checks_of_all 14 20 84 1 late_checks_14_60 t (by omega) (by omega)
  by_cases c61 : t < 86
  · exact checks_of_all 14 20 85 1 late_checks_14_61 t (by omega) (by omega)
  by_cases c62 : t < 87
  · exact checks_of_all 14 20 86 1 late_checks_14_62 t (by omega) (by omega)
  by_cases c63 : t < 88
  · exact checks_of_all 14 20 87 1 late_checks_14_63 t (by omega) (by omega)
  by_cases c64 : t < 89
  · exact checks_of_all 14 20 88 1 late_checks_14_64 t (by omega) (by omega)
  by_cases c65 : t < 90
  · exact checks_of_all 14 20 89 1 late_checks_14_65 t (by omega) (by omega)
  by_cases c66 : t < 91
  · exact checks_of_all 14 20 90 1 late_checks_14_66 t (by omega) (by omega)
  by_cases c67 : t < 92
  · exact checks_of_all 14 20 91 1 late_checks_14_67 t (by omega) (by omega)
  exact checks_of_all 14 20 92 1 late_checks_14_68 t (by omega) (by omega)

/-- **The 14 leftmost cells, every `t ≥ 24`.** The white completion and the late seeds `(R, d)` with
`R ≤ 20` separate the `2 ^ 14` settings. -/
theorem lateSep_14 : ∀ t, 24 ≤ t → LateSep 14 20 t :=
  lateSep_all 14 20 43 8 57 24 (by decide) (by decide) edge_period_43 (by decide) (by decide)
    (fun t h1 h2 => late_checks_14 t h1 (by omega))

/-- **Late seeds separate the 14 leftmost cells of the cone, for every `t ≥ 24`**: two rows that differ somewhere on
the cells `-t .. -t + 13` have different centers after `t` steps for the white completion from `-t + 14` on, or for
the completion white except one black cell at `t - 2R - d` with `R ≤ 20`, `d ≤ 1`. -/
theorem late_seed_cut_14 (t : Nat) (ht : 24 ≤ t) (x y : Int → Bool) (i : Int) (hi1 : -(t : Int) ≤ i)
    (hi2 : i < -(t : Int) + 14) (hne : x i ≠ y i) :
    evolve (spliceAt (-(t : Int) + 14) x (fun _ => false)) t 0 ≠
        evolve (spliceAt (-(t : Int) + 14) y (fun _ => false)) t 0 ∨
      ∃ R d : Nat, R ≤ 20 ∧ d ≤ 1 ∧ R + d + (14 + 1) / 2 ≤ t ∧
        evolve (spliceAt (-(t : Int) + 14) x (fun j => single (j - ((t : Int) - (14 % 2 : Nat) - 2 * R - d)))) t 0 ≠
        evolve (spliceAt (-(t : Int) + 14) y (fun j => single (j - ((t : Int) - (14 % 2 : Nat) - 2 * R - d)))) t 0 :=
  late_seed_cut_of_sep 14 20 t (lateSep_14 t ht) x y i hi1 hi2 hne

/-- **Width `2 ^ 14` at level 14, every `t ≥ 24`.** Every factorization of the center after `t` steps through
states at the cut after the 14 leftmost cells of the cone has at least `2 ^ 14` states. -/
theorem late_seed_width_14 (t : Nat) (ht : 24 ≤ t) {S : Type}
    (F : (Int → Bool) → S) (G : S → (Int → Bool) → Bool)
    (hFG : ∀ x z : Int → Bool, evolve (spliceAt (-(t : Int) + 14) x z) t 0 = G (F x) z) :
    ∀ P Q : Nat, P < 2 ^ 14 → Q < 2 ^ 14 → F (rowN P (-(t : Int))) = F (rowN Q (-(t : Int))) → P = Q :=
  late_seed_width_of_sep 14 20 t (lateSep_14 t ht) F G hFG

end Rule30Open
