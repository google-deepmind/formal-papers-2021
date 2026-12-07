module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "g-invariant on unary Hermitian
   lattices over imaginary quadratic fields with class number 2 or 3", arXiv:2111.10825v3,
   https://arxiv.org/abs/2111.10825v3, DOI: https://doi.org/10.1016/j.jalgebra.2022.12.007.
   Original paper copyright (c) 2021 Jingbo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2111_10825.CaseEngines

import PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber

/-!
# Class Number Three Classification: Cases 15–16 (`d ∈ {883, 907}`)

Complete classifications of the representable unary Hermitian lattice sets `𝔖_d(1)` and exact
values of the unary `g`-invariant `g_d(1)` for the final two imaginary quadratic fields of class
number three (`d ∈ {883, 907}`) from Section 4 of Jingbo Liu, *g-invariant on unary Hermitian
lattices over imaginary quadratic fields with class number 2 or 3* (`arXiv:2111.10825v3`), proved
under standard Lean axioms. In particular, `d = 907` yields the unique class-number-3 exception
`g_{907}(1) = 5 > m_{907} = 4`, witnessed by the non-free unary lattice `L₂^{81} ∈ 𝔖_{907}(1)`.

## Main declarations

- Excluded parameter lists: `Papers.arxiv_2111_10825.excl_883`,
  `Papers.arxiv_2111_10825.excl_907`.
- Conjugate non-principal ideal class representatives and specifications:
  `Papers.arxiv_2111_10825.idealTwo_883`, `idealTwo_883_def`,
  `Papers.arxiv_2111_10825.idealThree_883`, `idealThree_883_def`,
  `Papers.arxiv_2111_10825.idealTwoThree_883_spec`,
  `Papers.arxiv_2111_10825.idealTwo_907`, `idealTwo_907_def`,
  `Papers.arxiv_2111_10825.idealThree_907`, `idealThree_907_def`,
  `Papers.arxiv_2111_10825.idealTwoThree_907_spec`.
- Rank-5 lower-bound witness for `ℚ(√(-907))`:
  `Papers.arxiv_2111_10825.lattice_907_81_not_representedBy_le_four`.
- Full classifications of `𝔖_d(1)` and unary `g`-invariants:
  `Papers.arxiv_2111_10825.case_883_summary`, `Papers.arxiv_2111_10825.gInvariantUnary_883`,
  `Papers.arxiv_2111_10825.case_907_summary`, `Papers.arxiv_2111_10825.gInvariantUnary_907`.

## Source correspondence

- `main.tex` (Section 4, Theorem 4.2, Table 2):
  - Case 15 (`d = 883`, lines 1968–2121): `excl_883`, `idealTwo_883`, `idealThree_883`,
    `idealTwoThree_883_spec`, `case_883_summary`, `gInvariantUnary_883`.
  - Case 16 (`d = 907`, lines 2122–2246): `excl_907`, `idealTwo_907`, `idealThree_907`,
    `idealTwoThree_907_spec`, `lattice_907_81_not_representedBy_le_four`, `case_907_summary`,
    `gInvariantUnary_907`.

## Formalization notes

None.
-/

public section

open Module Submodule
open PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber
open scoped NumberField nonZeroDivisors Pointwise

namespace Papers.arxiv_2111_10825

/-! ### Shared Proof Helpers -/

section SharedHelpers

private lemma not_isSquare_thirteen : ¬ IsSquare ((13 : ℕ) : ℤ) := by
  rintro ⟨a, ha⟩
  have hnat : (13 : ℕ) = a.natAbs ^ 2 := by
    have h1 : ((13 : ℕ) : ℤ) = ((a.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq, sq]
      exact ha
    exact_mod_cast h1
  have hlt : a.natAbs < 4 := by nlinarith
  interval_cases a.natAbs <;> omega

private lemma idealTwoThree_spec_of_thirteen {d : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberThreeRadicands) (hd4 : d % 4 = 3)
    (s q u v w : ℤ)
    (hnorm : quadNormInt d s 1 = (13 : ℤ) * q)
    (hbez : u * (13 : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + 1 else 2 * s) = 1)
    (hlt : (13 : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    let hsf := squarefree_of_mem_classNumberThreeRadicands hd_mem
    let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
      Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
    let I₃ : Ideal (𝓞 (ImagQuadField d)) :=
      Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}
    I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      I₃ ≠ ⊥ ∧
      I₃ * conjIdeal I₃ = Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField d))} := by
  have hsf := squarefree_of_mem_classNumberThreeRadicands hd_mem
  have hk : 0 < (13 : ℕ) := by decide
  obtain ⟨hne₂, hprod₂⟩ := mul_conjIdeal_span_pair_eq hsf hk s 1 q u v w hnorm hbez
  have hnp := not_isPrincipal_of_mul_conjIdeal_eq hsf hk hprod₂ not_isSquare_thirteen hlt
  obtain ⟨hne₃, hprod₃⟩ := conjIdeal_ne_bot_and_mul_eq hsf hd4 hk s hne₂ hprod₂
  exact ⟨hne₂, hprod₂, hnp, hne₃, hprod₃⟩

private lemma classNumberThree_table_case_of_rank {d k g minR : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberThreeRadicands) (hd4 : d % 4 = 3) (hd28 : 28 ≤ d)
    (hk : 0 < k) (hg4 : 4 ≤ g) {s q u v w : ℤ} {I₂ I₃ : Ideal (𝓞 (ImagQuadField d))}
    (hI₂_eq : I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)),
      mkInt (squarefree_of_mem_classNumberThreeRadicands hd_mem) s 1})
    (hI₃_eq : I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)),
      mkInt (squarefree_of_mem_classNumberThreeRadicands hd_mem) (-(s + 1)) 1})
    (hspec : I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      I₃ ≠ ⊥ ∧
      I₃ * conjIdeal I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))})
    (hnorm : quadNormInt d s 1 = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + 1 else 2 * s) = 1)
    {excl : List ℕ}
    (shifts : List (ℕ × ℤ × ℤ)) (threeSqTbl smallTbl : List (ℕ × List (ℤ × ℤ)))
    (hcheck : checkExcludedByClosure d k minR s 1 excl = true)
    (htbl3 : checkThreeSqExcTable d k s 1 false threeSqTbl = true)
    (hshifts : checkResidueShifts d k s 1 shifts = true)
    (hsmall : checkWitnessTable d k g s 1 smallTbl = true)
    (hcov : checkSmallRangeCovered k minR excl false shifts smallTbl = true)
    (hlower : ∀ m : ℕ, 1 ≤ m → m < g →
      ∃ Λ : BundledUnaryLattice d, IsInUnaryRepSet d Λ ∧
        ¬ IsRepresentedBy Λ.hermitian Λ.lattice (orthonormalSpace d m) (orthonormalLattice d m)) :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hspec.1 hk hr hspec.2.1) ↔
        minR ≤ r ∧ r ∉ excl) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hspec.2.2.2.1 hk hr hspec.2.2.2.2) ↔
        minR ≤ r ∧ r ∉ excl) ∧
    (∀ Λ : BundledUnaryLattice d,
      IsInUnaryRepSet d Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ minR ≤ r₂ ∧ r₂ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₂ : ℚ) / (k : ℚ))) (modelUnaryLattice I₂)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ minR ≤ r₃ ∧ r₃ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₃ : ℚ) / (k : ℚ))) (modelUnaryLattice I₃))) ∧
    gInvariantUnary d = g := by
  have hsf := squarefree_of_mem_classNumberThreeRadicands hd_mem
  have hm := minUniversalNormCount_mod_four_eq_three_four hd4 hd28
  have hmg : minUniversalNormCount d ≤ g := by omega
  exact classNumberThree_case_summary hsf hd4
    (classNumber_eq_three_of_mem_classNumberThreeRadicands hd_mem) hk hI₂_eq hI₃_eq
    hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2 hspec.2.2.1 hmg
    (fun _ hr hmin hexcl ↦
      rep_of_residue_shifts_and_tables hd4 hk hg4 hmg htbl3 hshifts hsmall hcov hr hmin hexcl)
    (fun _ hr hnot ↦
      not_isInUnaryRepSet_of_checkExcludedByClosure hsf hk hnorm hbez hI₂_eq hspec.1 hspec.2.1
        hcheck hr hnot)
    hlower

end SharedHelpers

/-! ### Case 15: `d = 883` -/

section Case883

/-- Excluded parameter values `r ≥ 13` for the non-principal ideal classes of `ℚ(√(-883))`. -/
@[expose] def excl_883 : List ℕ :=
  [14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 32, 33, 35, 36, 37, 38, 40, 41, 45, 49, 50,
    53, 54, 66]

/-- Non-principal ideal `𝔘_2 = (13, (1 + √(-883)) / 2)` of `𝓞(ℚ(√(-883)))`. -/
noncomputable def idealTwo_883 : Ideal (𝓞 (ImagQuadField 883)) :=
  Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 883)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_883`. -/
theorem idealTwo_883_def (hsf : Squarefree 883) :
    idealTwo_883 = Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 883)), mkInt hsf 0 1} := by
  rw [idealTwo_883]

/-- Conjugate non-principal ideal `𝔘_3 = (13, -1 + (1 + √(-883)) / 2)` of `𝓞(ℚ(√(-883)))`. -/
noncomputable def idealThree_883 : Ideal (𝓞 (ImagQuadField 883)) :=
  Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 883)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_883`. -/
theorem idealThree_883_def (hsf : Squarefree 883) :
    idealThree_883 = Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 883)), mkInt hsf (-1) 1} := by
  rw [idealThree_883]

/-- `idealTwo_883` and `idealThree_883` are nonzero conjugate non-principal ideals of norm `13`. -/
theorem idealTwoThree_883_spec :
    idealTwo_883 ≠ ⊥ ∧
      idealTwo_883 * conjIdeal idealTwo_883 = Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 883))} ∧
      ¬ idealTwo_883.IsPrincipal ∧
      idealThree_883 ≠ ⊥ ∧
      idealThree_883 * conjIdeal idealThree_883 =
        Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 883))} :=
  idealTwoThree_spec_of_thirteen (d := 883) (by simp) (by decide) 0 17 0 0 1
    (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{883}(1)` and exact value `g_{883}(1) = 4` for `ℚ(√(-883))`. -/
theorem case_883_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 883
        (bundledModelUnaryLattice idealTwoThree_883_spec.1 (by decide) hr
          idealTwoThree_883_spec.2.1) ↔
        13 ≤ r ∧ r ∉ excl_883) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 883
        (bundledModelUnaryLattice idealTwoThree_883_spec.2.2.2.1 (by decide) hr
          idealTwoThree_883_spec.2.2.2.2) ↔
        13 ≤ r ∧ r ∉ excl_883) ∧
    (∀ Λ : BundledUnaryLattice 883,
      IsInUnaryRepSet 883 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 883 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 13 ≤ r₂ ∧ r₂ ∉ excl_883 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 883 ((r₂ : ℚ) / (13 : ℚ))) (modelUnaryLattice idealTwo_883)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 13 ≤ r₃ ∧ r₃ ∉ excl_883 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 883 ((r₃ : ℚ) / (13 : ℚ))) (modelUnaryLattice idealThree_883))) ∧
    gInvariantUnary 883 = 4 :=
  classNumberThree_table_case_of_rank (g := 4) (by simp) (by decide) (by decide) (by decide)
    le_rfl rfl rfl idealTwoThree_883_spec (q := 17) (u := 0) (v := 0) (w := 1)
    (by decide) (by decide)
    [(79, -11, -2), (67, -25, -1), (29, -12, -1), (17, 1, -1), (31, 14, -1), (71, 27, -1),
      (124, 28, -2), (229, 53, -1), (191, 41, -2), (153, 3, -3), (284, 54, -2), (116, -24, -2)]
    [(7, [(-12, -1), (14, -1), (14, -1)]), (15, [(27, -1), (28, -2)]),
      (23, [(14, -1), (-50, -2)]), (28, [(1, -1), (66, -1)]), (31, [(67, -2)]),
      (39, [(28, -2), (-63, -2)]), (47, [(28, -2), (31, -5)]), (55, [(2, -2), (-90, -1)]),
      (60, [(-10, -3), (69, -4)]), (63, [(30, -4), (31, -5)]), (71, [(83, -5)]),
      (79, [(-86, -5)]), (87, [(-26, 0), (118, -1)]), (92, [(1, -1), (-114, -3)]),
      (95, [(-11, -2), (34, -8)]), (103, [(-78, 0), (-19, -7)]), (111, [(-24, -2), (131, -1)]),
      (112, [(2, -2), (132, -2)]), (119, [(28, -2), (-127, -3)]), (124, [(134, -4)]),
      (127, [(-34, -5), (-18, -8)]), (135, [(-26, 0), (-3, -10)]), (143, [(2, -2), (-69, -9)]),
      (151, [(-24, -2), (49, -10)]), (156, [(-11, -2), (124, -7)]),
      (159, [(15, -2), (112, -8)]), (167, [(-26, 0), (-137, -6)]),
      (175, [(2, -2), (50, -11)]), (183, [(-26, 0), (-54, -11)]),
      (188, [(-39, 0), (-54, -11)]), (191, [(150, -7)]), (199, [(-121, -9)]),
      (207, [(-11, -2), (114, -10)]), (215, [(14, -1), (-178, -4)]),
      (220, [(1, -1), (127, -10)])]
    [(34, [(1, -1), (1, -1)]), (46, [(1, -1), (-12, -1)]),
      (47, [(-13, 0), (1, -1), (1, -1)]), (48, [(1, -1), (14, -1)]),
      (51, [(1, -1), (1, -1), (1, -1)]), (58, [(-12, -1), (-12, -1)]),
      (59, [(-13, 0), (1, -1), (-12, -1)]), (60, [(-12, -1), (14, -1)]),
      (61, [(-13, 0), (1, -1), (14, -1)]), (62, [(14, -1), (14, -1)]),
      (63, [(1, -1), (1, -1), (-12, -1)]), (64, [(-13, 0), (1, -1), (1, -1), (1, -1)]),
      (72, [(-13, 0), (-13, 0), (1, -1), (-12, -1)]), (73, [(-13, 0), (-12, -1), (14, -1)]),
      (74, [(-13, 0), (-13, 0), (1, -1), (14, -1)]), (75, [(-13, 0), (14, -1), (14, -1)]),
      (76, [(-13, 0), (1, -1), (1, -1), (-12, -1)]), (77, [(1, -1), (-12, -1), (14, -1)]),
      (85, [(1, -1), (2, -2)]), (86, [(1, -1), (1, -1), (-26, 0)]),
      (87, [(-12, -1), (-12, -1), (-12, -1)]), (88, [(1, -1), (27, -1)]),
      (89, [(-12, -1), (-12, -1), (14, -1)]), (90, [(-13, 0), (1, -1), (-12, -1), (14, -1)]),
      (98, [(14, -1), (-25, -1)]), (99, [(14, -1), (2, -2)]), (100, [(1, -1), (15, -2)]),
      (101, [(-13, 0), (1, -1), (27, -1)]), (102, [(14, -1), (27, -1)]),
      (103, [(1, -1), (1, -1), (1, -1), (-26, 0)]), (111, [(-13, 0), (14, -1), (-25, -1)]),
      (112, [(-12, -1), (15, -2)]), (113, [(-13, 0), (1, -1), (15, -2)]),
      (114, [(14, -1), (15, -2)]), (115, [(-13, 0), (14, -1), (27, -1)]),
      (125, [(-13, 0), (-12, -1), (15, -2)]), (126, [(-12, -1), (-12, -1), (2, -2)]),
      (127, [(-13, 0), (14, -1), (15, -2)]), (128, [(-12, -1), (14, -1), (2, -2)]),
      (138, [(-25, -1), (27, -1)]), (139, [(2, -2), (27, -1)]),
      (140, [(1, -1), (-26, 0), (27, -1)]), (141, [(1, -1), (28, -2)]),
      (151, [(2, -2), (15, -2)]), (152, [(-13, 0), (2, -2), (27, -1)]),
      (154, [(1, -1), (40, -1)]), (164, [(-13, 0), (2, -2), (15, -2)]),
      (165, [(1, -1), (1, -1), (-38, -1)]), (167, [(-13, 0), (1, -1), (40, -1)]),
      (177, [(1, -1), (-12, -1), (-38, -1)]), (178, [(14, -1), (14, -1), (-24, -2)]),
      (180, [(1, -1), (-10, -3)]), (190, [(-26, 0), (-25, -1), (27, -1)]),
      (193, [(-13, 0), (1, -1), (-10, -3)]), (203, [(-11, -2), (28, -2)]),
      (206, [(1, -1), (-26, 0), (40, -1)]), (216, [(1, -1), (-23, -3)]),
      (219, [(1, -1), (27, -1), (-38, -1)]), (232, [(-11, -2), (3, -3)]),
      (245, [(-13, 0), (-11, -2), (3, -3)]), (258, [(-12, -1), (53, -1)]),
      (271, [(-13, 0), (-12, -1), (53, -1)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun _ hm hlt ↦ gInvariantUnary_ge_minUniversalNormCount
      (squarefree_of_mem_classNumberThreeRadicands (by simp)) hm
      (by rw [minUniversalNormCount_mod_four_eq_three_four (by decide) (by decide)]; exact hlt))

/-- Exact unary `g`-invariant for `ℚ(√(-883))`: `g_{883}(1) = 4`. -/
theorem gInvariantUnary_883 : gInvariantUnary 883 = 4 :=
  case_883_summary.2.2.2

end Case883

/-! ### Case 16: `d = 907` -/

section Case907

/-- Excluded parameter values `r ≥ 13` for the non-principal ideal classes of `ℚ(√(-907))`. -/
@[expose] def excl_907 : List ℕ :=
  [14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 37, 40, 43, 44, 47, 48,
    50, 56, 63]

/-- Non-principal ideal `𝔘_2 = (13, 4 + (1 + √(-907)) / 2)` of `𝓞(ℚ(√(-907)))`. -/
noncomputable def idealTwo_907 : Ideal (𝓞 (ImagQuadField 907)) :=
  Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 907)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 4 1}

/-- Generator characterization of `idealTwo_907`. -/
theorem idealTwo_907_def (hsf : Squarefree 907) :
    idealTwo_907 = Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 907)), mkInt hsf 4 1} := by
  rw [idealTwo_907]

/-- Conjugate non-principal ideal `𝔘_3 = (13, -5 + (1 + √(-907)) / 2)` of `𝓞(ℚ(√(-907)))`. -/
noncomputable def idealThree_907 : Ideal (𝓞 (ImagQuadField 907)) :=
  Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 907)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-5) 1}

/-- Generator characterization of `idealThree_907`. -/
theorem idealThree_907_def (hsf : Squarefree 907) :
    idealThree_907 = Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 907)), mkInt hsf (-5) 1} := by
  rw [idealThree_907]

/-- `idealTwo_907` and `idealThree_907` are nonzero conjugate non-principal ideals of norm `13`. -/
theorem idealTwoThree_907_spec :
    idealTwo_907 ≠ ⊥ ∧
      idealTwo_907 * conjIdeal idealTwo_907 = Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 907))} ∧
      ¬ idealTwo_907.IsPrincipal ∧
      idealThree_907 ≠ ⊥ ∧
      idealThree_907 * conjIdeal idealThree_907 =
        Ideal.span {((13 : ℕ) : 𝓞 (ImagQuadField 907))} :=
  idealTwoThree_spec_of_thirteen (d := 907) (by simp) (by decide) 4 19 3 (-2) 0
    (by decide) (by decide) (by decide)

/-- The non-free unary lattice `L₂^{81} = 𝔘_2 v_2^{81}` over `ℚ(√(-907))` lies in `𝔖_{907}(1)`
(represented by `I_5`) and is not represented by `I_m` for any `m ≤ 4`. -/
theorem lattice_907_81_not_representedBy_le_four :
    IsInUnaryRepSet 907
      (bundledModelUnaryLattice idealTwoThree_907_spec.1 (by decide)
        (by decide : 0 < 81) idealTwoThree_907_spec.2.1) ∧
    ∀ m : ℕ, m ≤ 4 →
      ¬ IsRepresentedBy
          (bundledModelUnaryLattice idealTwoThree_907_spec.1 (by decide)
            (by decide : 0 < 81) idealTwoThree_907_spec.2.1).hermitian
          (bundledModelUnaryLattice idealTwoThree_907_spec.1 (by decide)
            (by decide : 0 < 81) idealTwoThree_907_spec.2.1).lattice
          (orthonormalSpace 907 m) (orthonormalLattice 907 m) :=
  ⟨isInUnaryRepSet_of_exists_valid_norm_sum
      (squarefree_of_mem_classNumberThreeRadicands (by simp))
      (by decide) (by decide) rfl idealTwoThree_907_spec.1 idealTwoThree_907_spec.2.1
      (m := 5) (by decide)
      (exists_valid_norm_sum_of_checkCoordWitness
        (w := [(-13, 0), (-13, 0), (-13, 0), (5, -1), (-8, -1)]) (by decide)
        (by decide +kernel)),
    not_isRepresentedBy_le_four_of_check
      (squarefree_of_mem_classNumberThreeRadicands (by simp))
      (by decide) (by decide) (q := 19) (u := 3) (v := -2) (w := 0)
      (by decide) (by decide) rfl idealTwoThree_907_spec.1 idealTwoThree_907_spec.2.1
      (by decide +kernel)⟩

/-- Complete classification of `𝔖_{907}(1)` and exact value `g_{907}(1) = 5` for `ℚ(√(-907))`. -/
theorem case_907_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 907
        (bundledModelUnaryLattice idealTwoThree_907_spec.1 (by decide) hr
          idealTwoThree_907_spec.2.1) ↔
        13 ≤ r ∧ r ∉ excl_907) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 907
        (bundledModelUnaryLattice idealTwoThree_907_spec.2.2.2.1 (by decide) hr
          idealTwoThree_907_spec.2.2.2.2) ↔
        13 ≤ r ∧ r ∉ excl_907) ∧
    (∀ Λ : BundledUnaryLattice 907,
      IsInUnaryRepSet 907 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 907 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 13 ≤ r₂ ∧ r₂ ∉ excl_907 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 907 ((r₂ : ℚ) / (13 : ℚ))) (modelUnaryLattice idealTwo_907)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 13 ≤ r₃ ∧ r₃ ∉ excl_907 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 907 ((r₃ : ℚ) / (13 : ℚ))) (modelUnaryLattice idealThree_907))) ∧
    gInvariantUnary 907 = 5 :=
  classNumberThree_table_case_of_rank (g := 5) (by simp) (by decide) (by decide) (by decide)
    (by decide) rfl rfl idealTwoThree_907_spec (q := 19) (u := 3) (v := -2) (w := 0)
    (by decide) (by decide)
    [(53, -21, -1), (41, 18, -1), (107, 23, -2), (212, -42, -2), (109, -34, -1), (19, 5, -1),
      (163, 44, -1), (164, 36, -2), (139, -29, -2), (23, -8, -1), (76, 10, -2), (207, -24, -3)]
    [(7, [(5, -1), (5, -1), (-21, -1)]), (15, [(-13, 0), (-13, 0), (-11, -3)]),
      (23, [(-60, -1)]), (28, [(-21, -1), (-55, -2)]), (31, [(-16, -2), (-55, -2)]),
      (39, [(-3, -2), (-68, -2)]), (47, [(-13, 0), (-8, -1), (-40, -5)]),
      (55, [(10, -2), (-9, -6)]), (60, [(18, -1), (-35, -6)]), (63, [(-16, -2), (64, -5)]),
      (71, [(109, -1)]), (79, [(36, -2), (77, -5)]), (87, [(-8, -1), (82, -6)]),
      (92, [(-120, -2)]), (95, [(5, -1), (40, -8)]), (103, [(-42, -2), (-56, -7)]),
      (111, [(5, -1), (124, -4)]), (112, [(23, -2), (-51, -8)]), (119, [(-3, -2), (108, -6)]),
      (124, [(18, -1), (100, -7)]), (127, [(-24, -3), (-100, -6)]),
      (135, [(-8, -1), (-146, -2)]), (143, [(-26, 0), (-131, -5)]),
      (151, [(-47, -1), (24, -10)]), (156, [(5, -1), (126, -7)]),
      (159, [(-37, -3), (-90, -8)]), (167, [(-26, 0), (16, -11)]),
      (175, [(-26, 0), (147, -6)]), (183, [(-16, -2), (89, -10)]),
      (188, [(2, -3), (89, -10)]), (191, [(-93, -10)]), (199, [(-78, 0), (16, -11)]),
      (207, [(-180, -3)]), (215, [(-26, 0), (136, -9)]), (220, [(-39, 0), (136, -9)]),
      (223, [(-8, -1), (192, -2)])]
    [(38, [(5, -1), (5, -1)]), (42, [(5, -1), (-8, -1)]), (46, [(-8, -1), (-8, -1)]),
      (51, [(-13, 0), (5, -1), (5, -1)]), (55, [(-13, 0), (5, -1), (-8, -1)]),
      (57, [(5, -1), (5, -1), (5, -1)]), (59, [(-13, 0), (-8, -1), (-8, -1)]),
      (60, [(5, -1), (18, -1)]), (61, [(5, -1), (5, -1), (-8, -1)]),
      (64, [(-8, -1), (18, -1)]), (68, [(-13, 0), (-13, 0), (5, -1), (-8, -1)]),
      (69, [(-8, -1), (-8, -1), (-8, -1)]), (70, [(-13, 0), (5, -1), (5, -1), (5, -1)]),
      (72, [(5, -1), (-21, -1)]), (73, [(-13, 0), (5, -1), (18, -1)]),
      (74, [(-13, 0), (5, -1), (5, -1), (-8, -1)]), (77, [(-13, 0), (-8, -1), (18, -1)]),
      (81, [(-13, 0), (-13, 0), (-13, 0), (5, -1), (-8, -1)]), (82, [(18, -1), (18, -1)]),
      (83, [(5, -1), (-8, -1), (18, -1)]), (85, [(-13, 0), (5, -1), (-21, -1)]),
      (86, [(-13, 0), (-13, 0), (5, -1), (18, -1)]), (87, [(-8, -1), (-8, -1), (18, -1)]),
      (90, [(5, -1), (-3, -2)]), (94, [(-8, -1), (-3, -2)]), (95, [(5, -1), (10, -2)]),
      (96, [(-13, 0), (5, -1), (-8, -1), (18, -1)]), (98, [(-8, -1), (-8, -1), (-26, 0)]),
      (99, [(-8, -1), (10, -2)]), (100, [(-13, 0), (-8, -1), (-8, -1), (18, -1)]),
      (103, [(-13, 0), (5, -1), (-3, -2)]), (108, [(5, -1), (31, -1)]),
      (111, [(5, -1), (-16, -2)]), (112, [(-8, -1), (31, -1)]),
      (113, [(5, -1), (-8, -1), (-3, -2)]), (116, [(-8, -1), (18, -1), (-26, 0)]),
      (121, [(-13, 0), (5, -1), (31, -1)]), (124, [(-21, -1), (-3, -2)]),
      (125, [(-13, 0), (-8, -1), (31, -1)]), (126, [(5, -1), (23, -2)]),
      (129, [(-21, -1), (10, -2)]), (134, [(5, -1), (-8, -1), (-16, -2)]),
      (137, [(-13, 0), (-21, -1), (-3, -2)]), (138, [(-8, -1), (-8, -1), (-16, -2)]),
      (142, [(-21, -1), (31, -1)]), (147, [(-3, -2), (10, -2)]),
      (150, [(18, -1), (-34, -1)]), (151, [(5, -1), (-8, -1), (-34, -1)]),
      (155, [(-13, 0), (-21, -1), (31, -1)]), (160, [(-21, -1), (23, -2)]),
      (168, [(10, -2), (-16, -2)]), (173, [(-13, 0), (-21, -1), (23, -2)]),
      (181, [(31, -1), (-16, -2)]), (186, [(-8, -1), (44, -1)]),
      (194, [(-8, -1), (15, -3)]), (199, [(-16, -2), (23, -2)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun m _ hlt ↦ ⟨_, lattice_907_81_not_representedBy_le_four.1,
      lattice_907_81_not_representedBy_le_four.2 m (by omega)⟩)

/-- Exact unary `g`-invariant for `ℚ(√(-907))`: `g_{907}(1) = 5`. -/
theorem gInvariantUnary_907 : gInvariantUnary 907 = 5 :=
  case_907_summary.2.2.2

end Case907

end Papers.arxiv_2111_10825
