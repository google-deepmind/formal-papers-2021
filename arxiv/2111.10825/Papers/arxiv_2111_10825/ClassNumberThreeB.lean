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
# Class Number Three Classification: Cases 11–14 (`d ∈ {379, 499, 547, 643}`)

Complete classifications of the representable unary Hermitian lattice sets `𝔖_d(1)` and exact
values of the unary `g`-invariant `g_d(1)` for Cases 11–14 of imaginary quadratic fields of class
number three (`d ∈ {379, 499, 547, 643}`) from Section 4 of Jingbo Liu, *g-invariant on unary
Hermitian lattices over imaginary quadratic fields with class number 2 or 3* (`arXiv:2111.10825v3`),
proved under standard Lean axioms.

## Main declarations

- Excluded parameter lists: `Papers.arxiv_2111_10825.excl_379`, `excl_499`, `excl_547`,
  `excl_643`.
- Conjugate non-principal ideal class representatives and specifications:
  `Papers.arxiv_2111_10825.idealTwo_<d>`, `idealTwo_<d>_def`,
  `Papers.arxiv_2111_10825.idealThree_<d>`, `idealThree_<d>_def`,
  `Papers.arxiv_2111_10825.idealTwoThree_<d>_spec` for each `d ∈ {379, 499, 547, 643}`.
- Full classifications of `𝔖_d(1)` and unary `g`-invariants:
  `Papers.arxiv_2111_10825.case_<d>_summary` and
  `Papers.arxiv_2111_10825.gInvariantUnary_<d>` for each `d ∈ {379, 499, 547, 643}`.

## Source correspondence

- `main.tex` (Section 4, Theorem 4.2, Table 2):
  - Case 11 (`d = 379`, lines 1754–1786): `excl_379`, `idealTwo_379`, `idealThree_379`,
    `idealTwoThree_379_spec`, `case_379_summary`, `gInvariantUnary_379`.
  - Case 12 (`d = 499`, lines 1787–1820): `excl_499`, `idealTwo_499`, `idealThree_499`,
    `idealTwoThree_499_spec`, `case_499_summary`, `gInvariantUnary_499`.
  - Case 13 (`d = 547`, lines 1821–1920): `excl_547`, `idealTwo_547`, `idealThree_547`,
    `idealTwoThree_547_spec`, `case_547_summary`, `gInvariantUnary_547`.
  - Case 14 (`d = 643`, lines 1921–1967): `excl_643`, `idealTwo_643`, `idealThree_643`,
    `idealTwoThree_643_spec`, `case_643_summary`, `gInvariantUnary_643`.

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

private lemma not_isSquare_int_of_small {k : ℕ} (hk : k = 5 ∨ k = 7 ∨ k = 11) :
    ¬ IsSquare (k : ℤ) := by
  rintro ⟨a, ha⟩
  have hnat : k = a.natAbs ^ 2 := by
    have h1 : (k : ℤ) = ((a.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq, sq]
      exact ha
    exact_mod_cast h1
  have hk11 : k ≤ 11 := by omega
  have hlt : a.natAbs < 4 := by nlinarith
  interval_cases a.natAbs <;> omega

private lemma idealTwoThree_spec_of_params {d k : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberThreeRadicands) (hd4 : d % 4 = 3) (hk : 0 < k)
    (s q u v w : ℤ)
    (hnorm : quadNormInt d s 1 = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + 1 else 2 * s) = 1)
    (hnsq : k = 5 ∨ k = 7 ∨ k = 11)
    (hlt : (k : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    let hsf := squarefree_of_mem_classNumberThreeRadicands hd_mem
    let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
      Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
    let I₃ : Ideal (𝓞 (ImagQuadField d)) :=
      Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}
    I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      I₃ ≠ ⊥ ∧
      I₃ * conjIdeal I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} := by
  have hsf := squarefree_of_mem_classNumberThreeRadicands hd_mem
  obtain ⟨hne₂, hprod₂⟩ := mul_conjIdeal_span_pair_eq hsf hk s 1 q u v w hnorm hbez
  have hnp := not_isPrincipal_of_mul_conjIdeal_eq hsf hk hprod₂
    (not_isSquare_int_of_small hnsq) hlt
  obtain ⟨hne₃, hprod₃⟩ := conjIdeal_ne_bot_and_mul_eq hsf hd4 hk s hne₂ hprod₂
  exact ⟨hne₂, hprod₂, hnp, hne₃, hprod₃⟩

private lemma classNumberThree_table_case {d k minR : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberThreeRadicands) (hd4 : d % 4 = 3) (hd28 : 28 ≤ d)
    (hk : 0 < k) {s q u v w : ℤ} {I₂ I₃ : Ideal (𝓞 (ImagQuadField d))}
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
    (hsmall : checkWitnessTable d k 4 s 1 smallTbl = true)
    (hcov : checkSmallRangeCovered k minR excl false shifts smallTbl = true) :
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
    gInvariantUnary d = 4 := by
  have hsf := squarefree_of_mem_classNumberThreeRadicands hd_mem
  have hm := minUniversalNormCount_mod_four_eq_three_four hd4 hd28
  exact classNumberThree_case_summary hsf hd4
    (classNumber_eq_three_of_mem_classNumberThreeRadicands hd_mem) hk hI₂_eq hI₃_eq
    hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2 hspec.2.2.1 hm.le
    (fun _ hr hmin hexcl ↦
      rep_of_residue_shifts_and_tables hd4 hk le_rfl hm.le htbl3 hshifts hsmall hcov hr hmin hexcl)
    (fun _ hr hnot ↦
      not_isInUnaryRepSet_of_checkExcludedByClosure hsf hk hnorm hbez hI₂_eq hspec.1 hspec.2.1
        hcheck hr hnot)
    (fun _ hm' hlt ↦ gInvariantUnary_ge_minUniversalNormCount hsf hm' (hm.symm ▸ hlt))

end SharedHelpers

/-! ### Case 11: `d = 379` -/

section Case379

/-- Excluded parameter values `r ≥ 5` for the non-principal ideal classes of `ℚ(√(-379))`. -/
@[expose] def excl_379 : List ℕ :=
  [6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 21, 22, 26, 27, 31, 32, 36]

/-- Non-principal ideal `𝔘_2 = (5, (1 + √(-379)) / 2)` of `𝓞(ℚ(√(-379)))`. -/
noncomputable def idealTwo_379 : Ideal (𝓞 (ImagQuadField 379)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 379)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_379`. -/
theorem idealTwo_379_def (hsf : Squarefree 379) :
    idealTwo_379 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 379)), mkInt hsf 0 1} := by
  rw [idealTwo_379]

/-- Conjugate non-principal ideal `𝔘_3 = (5, -1 + (1 + √(-379)) / 2)` of `𝓞(ℚ(√(-379)))`. -/
noncomputable def idealThree_379 : Ideal (𝓞 (ImagQuadField 379)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 379)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_379`. -/
theorem idealThree_379_def (hsf : Squarefree 379) :
    idealThree_379 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 379)), mkInt hsf (-1) 1} := by
  rw [idealThree_379]

/-- `idealTwo_379` and `idealThree_379` are nonzero conjugate non-principal ideals of norm `5`. -/
theorem idealTwoThree_379_spec :
    idealTwo_379 ≠ ⊥ ∧
      idealTwo_379 * conjIdeal idealTwo_379 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 379))} ∧
      ¬ idealTwo_379.IsPrincipal ∧
      idealThree_379 ≠ ⊥ ∧
      idealThree_379 * conjIdeal idealThree_379 =
        Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 379))} :=
  idealTwoThree_spec_of_params (d := 379) (k := 5) (by simp) (by decide) (by decide) 0 19 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{379}(1)` and exact value `g_{379}(1) = 4` for `ℚ(√(-379))`. -/
theorem case_379_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 379
        (bundledModelUnaryLattice idealTwoThree_379_spec.1 (by decide) hr
          idealTwoThree_379_spec.2.1) ↔
        5 ≤ r ∧ r ∉ excl_379) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 379
        (bundledModelUnaryLattice idealTwoThree_379_spec.2.2.2.1 (by decide) hr
          idealTwoThree_379_spec.2.2.2.2) ↔
        5 ≤ r ∧ r ∉ excl_379) ∧
    (∀ Λ : BundledUnaryLattice 379,
      IsInUnaryRepSet 379 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 379 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 5 ≤ r₂ ∧ r₂ ∉ excl_379 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 379 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_379)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 5 ≤ r₃ ∧ r₃ ∉ excl_379 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 379 ((r₃ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealThree_379))) ∧
    gInvariantUnary 379 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_379_spec (q := 19) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(41, 11, -1), (37, -9, -1), (23, -4, -1), (19, 1, -1)]
    [(7, [(-5, 0), (-5, 0), (6, -1)]), (15, [(-5, 0), (6, -1), (-15, 0)]), (23, [(-13, -2)]),
      (28, [(6, -1), (-13, -2)]), (31, [(2, -2), (-3, -2)]), (39, [(-20, 0), (-13, -2)]),
      (47, [(-5, 0), (-5, 0), (18, -3)]), (55, [(-19, -1), (-30, 0)]),
      (60, [(1, -1), (-22, -3)]), (63, [(2, -2), (-17, -3)]), (71, [(-10, 0), (37, -2)]),
      (79, [(-32, -3)]), (87, [(-10, 0), (-44, -1)]), (92, [(-26, -4)])]
    []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-379))`: `g_{379}(1) = 4`. -/
theorem gInvariantUnary_379 : gInvariantUnary 379 = 4 :=
  case_379_summary.2.2.2

end Case379

/-! ### Case 12: `d = 499` -/

section Case499

/-- Excluded parameter values `r ≥ 5` for the non-principal ideal classes of `ℚ(√(-499))`. -/
@[expose] def excl_499 : List ℕ :=
  [6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 32, 33, 37, 38, 42]

/-- Non-principal ideal `𝔘_2 = (5, (1 + √(-499)) / 2)` of `𝓞(ℚ(√(-499)))`. -/
noncomputable def idealTwo_499 : Ideal (𝓞 (ImagQuadField 499)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 499)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_499`. -/
theorem idealTwo_499_def (hsf : Squarefree 499) :
    idealTwo_499 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 499)), mkInt hsf 0 1} := by
  rw [idealTwo_499]

/-- Conjugate non-principal ideal `𝔘_3 = (5, -1 + (1 + √(-499)) / 2)` of `𝓞(ℚ(√(-499)))`. -/
noncomputable def idealThree_499 : Ideal (𝓞 (ImagQuadField 499)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 499)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_499`. -/
theorem idealThree_499_def (hsf : Squarefree 499) :
    idealThree_499 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 499)), mkInt hsf (-1) 1} := by
  rw [idealThree_499]

/-- `idealTwo_499` and `idealThree_499` are nonzero conjugate non-principal ideals of norm `5`. -/
theorem idealTwoThree_499_spec :
    idealTwo_499 ≠ ⊥ ∧
      idealTwo_499 * conjIdeal idealTwo_499 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 499))} ∧
      ¬ idealTwo_499.IsPrincipal ∧
      idealThree_499 ≠ ⊥ ∧
      idealThree_499 * conjIdeal idealThree_499 =
        Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 499))} :=
  idealTwoThree_spec_of_params (d := 499) (k := 5) (by simp) (by decide) (by decide) 0 25 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{499}(1)` and exact value `g_{499}(1) = 4` for `ℚ(√(-499))`. -/
theorem case_499_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 499
        (bundledModelUnaryLattice idealTwoThree_499_spec.1 (by decide) hr
          idealTwoThree_499_spec.2.1) ↔
        5 ≤ r ∧ r ∉ excl_499) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 499
        (bundledModelUnaryLattice idealTwoThree_499_spec.2.2.2.1 (by decide) hr
          idealTwoThree_499_spec.2.2.2.2) ↔
        5 ≤ r ∧ r ∉ excl_499) ∧
    (∀ Λ : BundledUnaryLattice 499,
      IsInUnaryRepSet 499 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 499 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 5 ≤ r₂ ∧ r₂ ∉ excl_499 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 499 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_499)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 5 ≤ r₃ ∧ r₃ ∉ excl_499 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 499 ((r₃ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealThree_499))) ∧
    gInvariantUnary 499 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_499_spec (q := 25) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(31, 6, -1), (47, 11, -1), (43, -9, -1), (29, -4, -1)]
    [(7, [(-5, 0), (-5, 0), (1, -1)]), (15, [(-5, 0), (1, -1), (-15, 0)]),
      (23, [(-5, 0), (-9, -1), (-14, -1)]), (28, [(6, -1), (21, -1)]), (31, [(26, -1)]),
      (39, [(-5, 0), (-15, 0), (-24, -1)]), (47, [(27, -2)]), (55, [(-3, -2), (-18, -2)]),
      (60, [(-14, -1), (8, -3)]), (63, [(11, -1), (-28, -2)]), (71, [(-10, 0), (-22, -3)]),
      (79, [(-3, -2), (32, -2)]), (87, [(6, -1), (-38, -2)]), (92, [(16, -1), (-27, -3)]),
      (95, [(11, -1), (14, -4)]), (103, [(-49, -1)]), (111, [(-10, 0), (51, -1)]),
      (112, [(1, -1), (51, -1)]), (119, [(-20, 0), (-49, -1)]), (124, [(52, -2)])]
    []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-499))`: `g_{499}(1) = 4`. -/
theorem gInvariantUnary_499 : gInvariantUnary 499 = 4 :=
  case_499_summary.2.2.2

end Case499

/-! ### Case 13: `d = 547` -/

section Case547

/-- Excluded parameter values `r ≥ 11` for the non-principal ideal classes of `ℚ(√(-547))`. -/
@[expose] def excl_547 : List ℕ :=
  [12, 14, 15, 16, 17, 18, 20, 21, 23, 25, 27, 28, 31, 34, 36]

/-- Non-principal ideal `𝔘_2 = (11, 2 + (1 + √(-547)) / 2)` of `𝓞(ℚ(√(-547)))`. -/
noncomputable def idealTwo_547 : Ideal (𝓞 (ImagQuadField 547)) :=
  Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 547)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 2 1}

/-- Generator characterization of `idealTwo_547`. -/
theorem idealTwo_547_def (hsf : Squarefree 547) :
    idealTwo_547 = Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 547)), mkInt hsf 2 1} := by
  rw [idealTwo_547]

/-- Conjugate non-principal ideal `𝔘_3 = (11, -3 + (1 + √(-547)) / 2)` of `𝓞(ℚ(√(-547)))`. -/
noncomputable def idealThree_547 : Ideal (𝓞 (ImagQuadField 547)) :=
  Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 547)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-3) 1}

/-- Generator characterization of `idealThree_547`. -/
theorem idealThree_547_def (hsf : Squarefree 547) :
    idealThree_547 = Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 547)), mkInt hsf (-3) 1} := by
  rw [idealThree_547]

/-- `idealTwo_547` and `idealThree_547` are nonzero conjugate non-principal ideals of norm `11`. -/
theorem idealTwoThree_547_spec :
    idealTwo_547 ≠ ⊥ ∧
      idealTwo_547 * conjIdeal idealTwo_547 = Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 547))} ∧
      ¬ idealTwo_547.IsPrincipal ∧
      idealThree_547 ≠ ⊥ ∧
      idealThree_547 * conjIdeal idealThree_547 =
        Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 547))} :=
  idealTwoThree_spec_of_params (d := 547) (k := 11) (by simp) (by decide) (by decide) 2 13 6 (-5) 0
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{547}(1)` and exact value `g_{547}(1) = 4` for `ℚ(√(-547))`. -/
theorem case_547_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 547
        (bundledModelUnaryLattice idealTwoThree_547_spec.1 (by decide) hr
          idealTwoThree_547_spec.2.1) ↔
        11 ≤ r ∧ r ∉ excl_547) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 547
        (bundledModelUnaryLattice idealTwoThree_547_spec.2.2.2.1 (by decide) hr
          idealTwoThree_547_spec.2.2.2.2) ↔
        11 ≤ r ∧ r ∉ excl_547) ∧
    (∀ Λ : BundledUnaryLattice 547,
      IsInUnaryRepSet 547 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 547 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 11 ≤ r₂ ∧ r₂ ∉ excl_547 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 547 ((r₂ : ℚ) / (11 : ℚ))) (modelUnaryLattice idealTwo_547)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 11 ≤ r₃ ∧ r₃ ∉ excl_547 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 547 ((r₃ : ℚ) / (11 : ℚ))) (modelUnaryLattice idealThree_547))) ∧
    gInvariantUnary 547 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_547_spec (q := 13) (u := 6) (v := -5) (w := 0) (by decide) (by decide)
    [(67, 25, -1), (13, 3, -1), (47, -19, -1), (169, -41, -1), (181, 39, -2),
      (116, 28, -2), (29, 14, -1), (19, -8, -1), (53, -5, -2), (76, -16, -2)]
    [(7, [(-11, 0), (3, -1), (-5, -2)]), (15, [(-22, 0), (-27, -2)]),
      (23, [(-22, 0), (47, -1)]), (28, [(-19, -1), (42, -3)]), (31, [(17, -2), (50, -2)]),
      (39, [(6, -2), (61, -2)]), (47, [(-74, -1)]), (55, [(-30, -1), (72, -2)]),
      (60, [(14, -1), (-12, -7)]), (63, [(-27, -2), (40, -6)]), (71, [(14, -1), (-76, -4)]),
      (79, [(17, -2), (2, -8)]), (87, [(28, -2), (54, -7)]), (92, [(-27, -2), (-99, 0)]),
      (95, [(-2, -3), (-70, -6)]), (103, [(-22, 0), (-81, -6)]), (111, [(-5, -2), (68, -8)]),
      (112, [(-8, -1), (-78, -7)]), (119, [(47, -1), (-110, 0)]), (124, [(-27, -2), (87, -7)]),
      (127, [(-61, -9)]), (135, [(-22, 0), (114, -5)])]
    [(26, [(3, -1), (3, -1)]), (32, [(3, -1), (-8, -1)]), (37, [(-11, 0), (3, -1), (3, -1)]),
      (38, [(-8, -1), (-8, -1)]), (39, [(3, -1), (3, -1), (3, -1)]), (42, [(3, -1), (14, -1)]),
      (43, [(-11, 0), (3, -1), (-8, -1)]), (45, [(3, -1), (3, -1), (-8, -1)]),
      (48, [(-8, -1), (14, -1)]), (49, [(-11, 0), (-8, -1), (-8, -1)]),
      (50, [(-11, 0), (3, -1), (3, -1), (3, -1)]), (54, [(-11, 0), (-11, 0), (3, -1), (-8, -1)]),
      (56, [(-11, 0), (3, -1), (3, -1), (-8, -1)]), (59, [(-11, 0), (-8, -1), (14, -1)]),
      (60, [(3, -1), (-19, -1)]), (61, [(3, -1), (-8, -1), (14, -1)]), (65, [(3, -1), (6, -2)]),
      (70, [(3, -1), (3, -1), (-22, 0)]), (71, [(-8, -1), (6, -2)]), (72, [(-8, -1), (-5, -2)]),
      (81, [(14, -1), (6, -2)]), (82, [(14, -1), (-5, -2)]),
      (83, [(-11, 0), (-8, -1), (-5, -2)]), (92, [(-8, -1), (17, -2)]),
      (93, [(-11, 0), (14, -1), (-5, -2)]), (94, [(-19, -1), (-19, -1)]),
      (103, [(-11, 0), (-8, -1), (17, -2)]), (104, [(6, -2), (6, -2)]),
      (105, [(14, -1), (-16, -2)]), (114, [(-19, -1), (25, -1)]),
      (115, [(-11, 0), (6, -2), (6, -2)]), (125, [(6, -2), (17, -2)]),
      (126, [(3, -1), (-2, -3)]), (136, [(-8, -1), (9, -3)]),
      (137, [(-11, 0), (3, -1), (-2, -3)]), (147, [(-11, 0), (-8, -1), (9, -3)]),
      (148, [(3, -1), (-8, -1), (28, -2)]), (158, [(3, -1), (14, -1), (28, -2)]),
      (159, [(3, -1), (-8, -1), (36, -1)]), (170, [(-5, -2), (9, -3)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-547))`: `g_{547}(1) = 4`. -/
theorem gInvariantUnary_547 : gInvariantUnary 547 = 4 :=
  case_547_summary.2.2.2

end Case547

/-! ### Case 14: `d = 643` -/

section Case643

/-- Excluded parameter values `r ≥ 7` for the non-principal ideal classes of `ℚ(√(-643))`. -/
@[expose] def excl_643 : List ℕ :=
  [8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 32, 33, 34, 39, 40, 41, 47,
    48, 55]

/-- Non-principal ideal `𝔘_2 = (7, (1 + √(-643)) / 2)` of `𝓞(ℚ(√(-643)))`. -/
noncomputable def idealTwo_643 : Ideal (𝓞 (ImagQuadField 643)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 643)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_643`. -/
theorem idealTwo_643_def (hsf : Squarefree 643) :
    idealTwo_643 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 643)), mkInt hsf 0 1} := by
  rw [idealTwo_643]

/-- Conjugate non-principal ideal `𝔘_3 = (7, -1 + (1 + √(-643)) / 2)` of `𝓞(ℚ(√(-643)))`. -/
noncomputable def idealThree_643 : Ideal (𝓞 (ImagQuadField 643)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 643)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_643`. -/
theorem idealThree_643_def (hsf : Squarefree 643) :
    idealThree_643 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 643)), mkInt hsf (-1) 1} := by
  rw [idealThree_643]

/-- `idealTwo_643` and `idealThree_643` are nonzero conjugate non-principal ideals of norm `7`. -/
theorem idealTwoThree_643_spec :
    idealTwo_643 ≠ ⊥ ∧
      idealTwo_643 * conjIdeal idealTwo_643 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 643))} ∧
      ¬ idealTwo_643.IsPrincipal ∧
      idealThree_643 ≠ ⊥ ∧
      idealThree_643 * conjIdeal idealThree_643 =
        Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 643))} :=
  idealTwoThree_spec_of_params (d := 643) (k := 7) (by simp) (by decide) (by decide) 0 23 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{643}(1)` and exact value `g_{643}(1) = 4` for `ℚ(√(-643))`. -/
theorem case_643_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 643
        (bundledModelUnaryLattice idealTwoThree_643_spec.1 (by decide) hr
          idealTwoThree_643_spec.2.1) ↔
        7 ≤ r ∧ r ∉ excl_643) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 643
        (bundledModelUnaryLattice idealTwoThree_643_spec.2.2.2.1 (by decide) hr
          idealTwoThree_643_spec.2.2.2.2) ↔
        7 ≤ r ∧ r ∉ excl_643) ∧
    (∀ Λ : BundledUnaryLattice 643,
      IsInUnaryRepSet 643 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 643 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 7 ≤ r₂ ∧ r₂ ∉ excl_643 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 643 ((r₂ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealTwo_643)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 7 ≤ r₃ ∧ r₃ ∉ excl_643 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 643 ((r₃ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealThree_643))) ∧
    gInvariantUnary 643 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_643_spec (q := 23) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(29, -6, -1), (23, 1, -1), (31, 8, -1), (53, 15, -1), (89, 22, -1), (83, -20, -1)]
    [(7, [(-13, -1)]), (15, [(-7, 0), (-13, -1), (-13, -1)]), (23, [(23, -2)]),
      (28, [(-26, -2)]), (31, [(10, -3)]), (39, [(-28, 0), (23, -2)]),
      (47, [(-28, 0), (10, -3)]), (55, [(-6, -1), (44, -2)]), (60, [(1, -1), (38, -3)]),
      (63, [(-39, -3)]), (71, [(-13, -1), (-56, 0)]), (79, [(-6, -1), (-54, -2)]),
      (87, [(-14, 0), (-62, -1)]), (92, [(46, -4)]), (95, [(10, -3), (-56, 0)]),
      (103, [(-33, -2), (-24, -4)]), (111, [(16, -2), (26, -5)]), (112, [(-52, -4)]),
      (119, [(-13, -1), (-52, -4)]), (124, [(20, -6)]), (127, [(2, -2), (-37, -5)]),
      (135, [(-14, 0), (-75, -2)]), (143, [(-14, 0), (-29, -6)]), (151, [(-6, -1), (-66, -4)]),
      (156, [(-6, -1), (61, -5)]), (159, [(2, -2), (-74, -3)])]
    [(46, [(1, -1), (1, -1)]), (54, [(1, -1), (8, -1)]), (61, [(-7, 0), (1, -1), (8, -1)]),
      (62, [(8, -1), (8, -1)]), (68, [(-7, 0), (-7, 0), (1, -1), (8, -1)]),
      (69, [(-7, 0), (8, -1), (8, -1)]), (75, [(1, -1), (1, -1), (-6, -1)]),
      (76, [(1, -1), (15, -1)]), (82, [(-6, -1), (15, -1)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-643))`: `g_{643}(1) = 4`. -/
theorem gInvariantUnary_643 : gInvariantUnary 643 = 4 :=
  case_643_summary.2.2.2

end Case643

end Papers.arxiv_2111_10825
