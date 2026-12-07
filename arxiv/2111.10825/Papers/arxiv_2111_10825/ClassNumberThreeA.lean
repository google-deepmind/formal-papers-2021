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
import PaperLib.NumberTheory.QuadraticForm.UniversalMixedSums

/-!
# Class Number Three Classification: Cases 1–10 (`23 ≤ d ≤ 331`)

Complete classifications of the representable unary Hermitian lattice sets `𝔖_d(1)` and exact
values of the unary `g`-invariant `g_d(1)` for the first ten imaginary quadratic fields of class
number three (`d ∈ {23, 31, 59, 83, 107, 139, 211, 283, 307, 331}`) from Section 4 of Jingbo Liu,
*g-invariant on unary Hermitian lattices over imaginary quadratic fields with class number 2 or 3*
(`arXiv:2111.10825v3`), proved under standard Lean axioms.

## Main declarations

- Excluded parameter lists: `Papers.arxiv_2111_10825.excl_23`, `excl_31`, `excl_59`, `excl_83`,
  `excl_107`, `excl_139`, `excl_211`, `excl_283`, `excl_307`, `excl_331`.
- Conjugate non-principal ideal class representatives and specifications:
  `Papers.arxiv_2111_10825.idealTwo_<d>`, `idealTwo_<d>_def`,
  `Papers.arxiv_2111_10825.idealThree_<d>`, `idealThree_<d>_def`,
  `Papers.arxiv_2111_10825.idealTwoThree_<d>_spec` for each
  `d ∈ {23, 31, 59, 83, 107, 139, 211, 283, 307, 331}`.
- Full classifications of `𝔖_d(1)` and unary `g`-invariants:
  `Papers.arxiv_2111_10825.case_<d>_summary` and
  `Papers.arxiv_2111_10825.gInvariantUnary_<d>` for each
  `d ∈ {23, 31, 59, 83, 107, 139, 211, 283, 307, 331}`.

## Source correspondence

- `main.tex` (Section 4, Theorem 4.2, Table 2):
  - Case 1 (`d = 23`, lines 1364–1394): `excl_23`, `idealTwo_23`, `idealThree_23`,
    `idealTwoThree_23_spec`, `case_23_summary`, `gInvariantUnary_23`.
  - Case 2 (`d = 31`, lines 1396–1422): `excl_31`, `idealTwo_31`, `idealThree_31`,
    `idealTwoThree_31_spec`, `case_31_summary`, `gInvariantUnary_31`.
  - Case 3 (`d = 59`, lines 1424–1464): `excl_59`, `idealTwo_59`, `idealThree_59`,
    `idealTwoThree_59_spec`, `case_59_summary`, `gInvariantUnary_59`.
  - Case 4 (`d = 83`, lines 1488–1515): `excl_83`, `idealTwo_83`, `idealThree_83`,
    `idealTwoThree_83_spec`, `case_83_summary`, `gInvariantUnary_83`.
  - Case 5 (`d = 107`, lines 1517–1543): `excl_107`, `idealTwo_107`, `idealThree_107`,
    `idealTwoThree_107_spec`, `case_107_summary`, `gInvariantUnary_107`.
  - Case 6 (`d = 139`, lines 1545–1578): `excl_139`, `idealTwo_139`, `idealThree_139`,
    `idealTwoThree_139_spec`, `case_139_summary`, `gInvariantUnary_139`.
  - Case 7 (`d = 211`, lines 1580–1613): `excl_211`, `idealTwo_211`, `idealThree_211`,
    `idealTwoThree_211_spec`, `case_211_summary`, `gInvariantUnary_211`.
  - Case 8 (`d = 283`, lines 1615–1660): `excl_283`, `idealTwo_283`, `idealThree_283`,
    `idealTwoThree_283_spec`, `case_283_summary`, `gInvariantUnary_283`.
  - Case 9 (`d = 307`, lines 1662–1718): `excl_307`, `idealTwo_307`, `idealThree_307`,
    `idealTwoThree_307_spec`, `case_307_summary`, `gInvariantUnary_307`.
  - Case 10 (`d = 331`, lines 1720–1752): `excl_331`, `idealTwo_331`, `idealThree_331`,
    `idealTwoThree_331_spec`, `case_331_summary`, `gInvariantUnary_331`.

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

private lemma not_isSquare_int_of_small {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7) :
    ¬ IsSquare (k : ℤ) := by
  rintro ⟨a, ha⟩
  have hnat : k = a.natAbs ^ 2 := by
    have h1 : (k : ℤ) = ((a.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq, sq]
      exact ha
    exact_mod_cast h1
  have hk7 : k ≤ 7 := by omega
  have hlt : a.natAbs < 3 := by nlinarith
  interval_cases a.natAbs <;> omega

private lemma idealTwoThree_spec_of_params {d k : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberThreeRadicands) (hd4 : d % 4 = 3) (hk : 0 < k)
    (s q u v w : ℤ)
    (hnorm : quadNormInt d s 1 = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + 1 else 2 * s) = 1)
    (hnsq : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7)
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

private lemma classNumberThree_summary_of_check {d k g minR : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberThreeRadicands) (hd4 : d % 4 = 3) (hk : 0 < k)
    {s q u v w : ℤ} {I₂ I₃ : Ideal (𝓞 (ImagQuadField d))}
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
    (hg_eq : minUniversalNormCount d = g)
    {excl : List ℕ}
    (hcheck : checkExcludedByClosure d k minR s 1 excl = true)
    (hrep₂ : ∀ r : ℕ, 0 < r → minR ≤ r → r ∉ excl →
      ∃ a b : Fin g → ℤ,
        (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
          (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ)) :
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
    gInvariantUnary d = g :=
  have hsf := squarefree_of_mem_classNumberThreeRadicands hd_mem
  classNumberThree_case_summary hsf hd4
    (classNumber_eq_three_of_mem_classNumberThreeRadicands hd_mem) hk hI₂_eq hI₃_eq
    hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2 hspec.2.2.1 hg_eq.le hrep₂
    (fun _ hr hnot ↦
      not_isInUnaryRepSet_of_checkExcludedByClosure hsf hk hnorm hbez hI₂_eq hspec.1 hspec.2.1
        hcheck hr hnot)
    (fun _ hm hlt ↦ gInvariantUnary_ge_minUniversalNormCount hsf hm (hg_eq.symm ▸ hlt))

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
  have hm := minUniversalNormCount_mod_four_eq_three_four hd4 hd28
  exact classNumberThree_summary_of_check hd_mem hd4 hk hI₂_eq hI₃_eq hspec hnorm hbez hm hcheck
    fun _ hr hmin hexcl ↦
      rep_of_residue_shifts_and_tables hd4 hk le_rfl hm.le htbl3 hshifts hsmall hcov hr hmin hexcl

end SharedHelpers

/-! ### Case 1: `d = 23` -/

section Case23

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal classes of `ℚ(√(-23))`. -/
@[expose] def excl_23 : List ℕ :=
  []

/-- Non-principal ideal `𝔘_2 = (2, (1 + √(-23)) / 2)` of `𝓞(ℚ(√(-23)))`. -/
noncomputable def idealTwo_23 : Ideal (𝓞 (ImagQuadField 23)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 23)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_23`. -/
theorem idealTwo_23_def (hsf : Squarefree 23) :
    idealTwo_23 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 23)), mkInt hsf 0 1} := by
  rw [idealTwo_23]

/-- Conjugate non-principal ideal `𝔘_3 = (2, -1 + (1 + √(-23)) / 2)` of `𝓞(ℚ(√(-23)))`. -/
noncomputable def idealThree_23 : Ideal (𝓞 (ImagQuadField 23)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 23)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_23`. -/
theorem idealThree_23_def (hsf : Squarefree 23) :
    idealThree_23 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 23)), mkInt hsf (-1) 1} := by
  rw [idealThree_23]

/-- `idealTwo_23` and `idealThree_23` are nonzero conjugate non-principal ideals of norm `2`. -/
theorem idealTwoThree_23_spec :
    idealTwo_23 ≠ ⊥ ∧
      idealTwo_23 * conjIdeal idealTwo_23 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 23))} ∧
      ¬ idealTwo_23.IsPrincipal ∧
      idealThree_23 ≠ ⊥ ∧
      idealThree_23 * conjIdeal idealThree_23 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 23))} :=
  idealTwoThree_spec_of_params (d := 23) (k := 2) (by simp) (by decide) (by decide) 0 3 0 0 1
    (by decide) (by decide) (by decide) (by decide)

private lemma rep_23 {r : ℕ} (hr : 0 < r) (hmin : 2 ≤ r) :
    ∃ a b : Fin 3 → ℤ,
      (∀ ℓ, IsValidIdealCoord 23 2 0 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 23 (a ℓ) (b ℓ)) = 2 * (r : ℤ) := by
  have hm := minUniversalNormCount_mod_four_eq_three_three (d := 23)
    (by decide) (by decide) (by decide)
  by_cases hdvd : 2 ∣ r
  · exact hm ▸ exists_valid_norm_sum_of_dvd hr hdvd 0 1
  · have hcases : r = 3 ∨ r = 5 ∨ 7 ≤ r := by omega
    rcases hcases with rfl | rfl | hge7
    · exact exists_valid_norm_sum_of_checkCoordWitness (w := [(1, -1)])
        (by decide) (by decide +kernel)
    · exact exists_valid_norm_sum_of_checkCoordWitness (w := [(1, -1), (2, 0)])
        (by decide) (by decide +kernel)
    · obtain ⟨x, y, z, hxyz⟩ :=
        Nat.exists_two_mul_sq_add_add_three_mul_sq_add_add_three_mul_sq_add (r - 7)
      refine ⟨![2 * x + 1, -2 - y, -2 - z], ![-1, y, z], ?_, ?_⟩
      · intro ℓ
        rw [isValidIdealCoord_of_mod_four_eq_three (by decide)]
        have h6 : (1 + ((23 : ℕ) : ℤ)) / 4 = 6 := by decide
        rw [h6]
        fin_cases ℓ
        · exact ⟨⟨3, by change 0 * (2 * x + 1) - 6 * 1 * (-1) = 2 * 3; ring⟩,
            ⟨x, by change 1 * (2 * x + 1) + (0 + 1) * (-1) = 2 * x; ring⟩⟩
        · exact ⟨⟨-3 * y, by change 0 * (-2 - y) - 6 * 1 * y = 2 * (-3 * y); ring⟩,
            ⟨-1, by change 1 * (-2 - y) + (0 + 1) * y = 2 * (-1); ring⟩⟩
        · exact ⟨⟨-3 * z, by change 0 * (-2 - z) - 6 * 1 * z = 2 * (-3 * z); ring⟩,
            ⟨-1, by change 1 * (-2 - z) + (0 + 1) * z = 2 * (-1); ring⟩⟩
      · simp only [Fin.sum_univ_three, quadNormInt_of_mod_four_eq_three (d := 23) (by decide),
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h6 : (1 + ((23 : ℕ) : ℤ)) / 4 = 6 := by decide
        have hr7 : ((r - 7 : ℕ) : ℤ) = (r : ℤ) - 7 := by omega
        rw [h6]
        linear_combination 2 * hxyz + 2 * hr7

/-- Complete classification of `𝔖_{23}(1)` and exact value `g_{23}(1) = 3` for `ℚ(√(-23))`. -/
theorem case_23_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 23
        (bundledModelUnaryLattice idealTwoThree_23_spec.1 (by decide) hr
          idealTwoThree_23_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_23) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 23
        (bundledModelUnaryLattice idealTwoThree_23_spec.2.2.2.1 (by decide) hr
          idealTwoThree_23_spec.2.2.2.2) ↔
        2 ≤ r ∧ r ∉ excl_23) ∧
    (∀ Λ : BundledUnaryLattice 23,
      IsInUnaryRepSet 23 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 23 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_23 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 23 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_23)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 2 ≤ r₃ ∧ r₃ ∉ excl_23 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 23 ((r₃ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealThree_23))) ∧
    gInvariantUnary 23 = 3 :=
  classNumberThree_summary_of_check (by simp) (by decide) (by decide) rfl rfl
    idealTwoThree_23_spec (q := 3) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    (minUniversalNormCount_mod_four_eq_three_three (by decide) (by decide) (by decide))
    (by decide +kernel) fun _ hr hmin _ ↦ rep_23 hr hmin

/-- Exact unary `g`-invariant for `ℚ(√(-23))`: `g_{23}(1) = 3`. -/
theorem gInvariantUnary_23 : gInvariantUnary 23 = 3 :=
  case_23_summary.2.2.2

end Case23

/-! ### Case 2: `d = 31` -/

section Case31

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal classes of `ℚ(√(-31))`. -/
@[expose] def excl_31 : List ℕ :=
  [3]

/-- Non-principal ideal `𝔘_2 = (2, (1 + √(-31)) / 2)` of `𝓞(ℚ(√(-31)))`. -/
noncomputable def idealTwo_31 : Ideal (𝓞 (ImagQuadField 31)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 31)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_31`. -/
theorem idealTwo_31_def (hsf : Squarefree 31) :
    idealTwo_31 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 31)), mkInt hsf 0 1} := by
  rw [idealTwo_31]

/-- Conjugate non-principal ideal `𝔘_3 = (2, -1 + (1 + √(-31)) / 2)` of `𝓞(ℚ(√(-31)))`. -/
noncomputable def idealThree_31 : Ideal (𝓞 (ImagQuadField 31)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 31)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_31`. -/
theorem idealThree_31_def (hsf : Squarefree 31) :
    idealThree_31 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 31)), mkInt hsf (-1) 1} := by
  rw [idealThree_31]

/-- `idealTwo_31` and `idealThree_31` are nonzero conjugate non-principal ideals of norm `2`. -/
theorem idealTwoThree_31_spec :
    idealTwo_31 ≠ ⊥ ∧
      idealTwo_31 * conjIdeal idealTwo_31 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 31))} ∧
      ¬ idealTwo_31.IsPrincipal ∧
      idealThree_31 ≠ ⊥ ∧
      idealThree_31 * conjIdeal idealThree_31 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 31))} :=
  idealTwoThree_spec_of_params (d := 31) (k := 2) (by simp) (by decide) (by decide) 0 4 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{31}(1)` and exact value `g_{31}(1) = 4` for `ℚ(√(-31))`. -/
theorem case_31_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 31
        (bundledModelUnaryLattice idealTwoThree_31_spec.1 (by decide) hr
          idealTwoThree_31_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_31) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 31
        (bundledModelUnaryLattice idealTwoThree_31_spec.2.2.2.1 (by decide) hr
          idealTwoThree_31_spec.2.2.2.2) ↔
        2 ≤ r ∧ r ∉ excl_31) ∧
    (∀ Λ : BundledUnaryLattice 31,
      IsInUnaryRepSet 31 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 31 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_31 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 31 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_31)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 2 ≤ r₃ ∧ r₃ ∉ excl_31 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 31 ((r₃ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealThree_31))) ∧
    gInvariantUnary 31 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_31_spec (q := 4) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(5, -1, -1)]
    [(7, [(5, -1)])]
    []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-31))`: `g_{31}(1) = 4`. -/
theorem gInvariantUnary_31 : gInvariantUnary 31 = 4 :=
  case_31_summary.2.2.2

end Case31

/-! ### Case 3: `d = 59` -/

section Case59

/-- Excluded parameter values `r ≥ 3` for the non-principal ideal classes of `ℚ(√(-59))`. -/
@[expose] def excl_59 : List ℕ :=
  [4]

/-- Non-principal ideal `𝔘_2 = (3, (1 + √(-59)) / 2)` of `𝓞(ℚ(√(-59)))`. -/
noncomputable def idealTwo_59 : Ideal (𝓞 (ImagQuadField 59)) :=
  Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 59)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_59`. -/
theorem idealTwo_59_def (hsf : Squarefree 59) :
    idealTwo_59 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 59)), mkInt hsf 0 1} := by
  rw [idealTwo_59]

/-- Conjugate non-principal ideal `𝔘_3 = (3, -1 + (1 + √(-59)) / 2)` of `𝓞(ℚ(√(-59)))`. -/
noncomputable def idealThree_59 : Ideal (𝓞 (ImagQuadField 59)) :=
  Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 59)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_59`. -/
theorem idealThree_59_def (hsf : Squarefree 59) :
    idealThree_59 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 59)), mkInt hsf (-1) 1} := by
  rw [idealThree_59]

/-- `idealTwo_59` and `idealThree_59` are nonzero conjugate non-principal ideals of norm `3`. -/
theorem idealTwoThree_59_spec :
    idealTwo_59 ≠ ⊥ ∧
      idealTwo_59 * conjIdeal idealTwo_59 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 59))} ∧
      ¬ idealTwo_59.IsPrincipal ∧
      idealThree_59 ≠ ⊥ ∧
      idealThree_59 * conjIdeal idealThree_59 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 59))} :=
  idealTwoThree_spec_of_params (d := 59) (k := 3) (by simp) (by decide) (by decide) 0 5 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{59}(1)` and exact value `g_{59}(1) = 4` for `ℚ(√(-59))`. -/
theorem case_59_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 59
        (bundledModelUnaryLattice idealTwoThree_59_spec.1 (by decide) hr
          idealTwoThree_59_spec.2.1) ↔
        3 ≤ r ∧ r ∉ excl_59) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 59
        (bundledModelUnaryLattice idealTwoThree_59_spec.2.2.2.1 (by decide) hr
          idealTwoThree_59_spec.2.2.2.2) ↔
        3 ≤ r ∧ r ∉ excl_59) ∧
    (∀ Λ : BundledUnaryLattice 59,
      IsInUnaryRepSet 59 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 59 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 3 ≤ r₂ ∧ r₂ ∉ excl_59 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 59 ((r₂ : ℚ) / (3 : ℚ))) (modelUnaryLattice idealTwo_59)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 3 ≤ r₃ ∧ r₃ ∉ excl_59 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 59 ((r₃ : ℚ) / (3 : ℚ))) (modelUnaryLattice idealThree_59))) ∧
    gInvariantUnary 59 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_59_spec (q := 5) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(7, -2, -1), (5, 1, -1)]
    [(7, [(-1, -2)])]
    []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-59))`: `g_{59}(1) = 4`. -/
theorem gInvariantUnary_59 : gInvariantUnary 59 = 4 :=
  case_59_summary.2.2.2

end Case59

/-! ### Case 4: `d = 83` -/

section Case83

/-- Excluded parameter values `r ≥ 3` for the non-principal ideal classes of `ℚ(√(-83))`. -/
@[expose] def excl_83 : List ℕ :=
  [4, 5, 8]

/-- Non-principal ideal `𝔘_2 = (3, (1 + √(-83)) / 2)` of `𝓞(ℚ(√(-83)))`. -/
noncomputable def idealTwo_83 : Ideal (𝓞 (ImagQuadField 83)) :=
  Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 83)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_83`. -/
theorem idealTwo_83_def (hsf : Squarefree 83) :
    idealTwo_83 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 83)), mkInt hsf 0 1} := by
  rw [idealTwo_83]

/-- Conjugate non-principal ideal `𝔘_3 = (3, -1 + (1 + √(-83)) / 2)` of `𝓞(ℚ(√(-83)))`. -/
noncomputable def idealThree_83 : Ideal (𝓞 (ImagQuadField 83)) :=
  Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 83)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_83`. -/
theorem idealThree_83_def (hsf : Squarefree 83) :
    idealThree_83 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 83)), mkInt hsf (-1) 1} := by
  rw [idealThree_83]

/-- `idealTwo_83` and `idealThree_83` are nonzero conjugate non-principal ideals of norm `3`. -/
theorem idealTwoThree_83_spec :
    idealTwo_83 ≠ ⊥ ∧
      idealTwo_83 * conjIdeal idealTwo_83 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 83))} ∧
      ¬ idealTwo_83.IsPrincipal ∧
      idealThree_83 ≠ ⊥ ∧
      idealThree_83 * conjIdeal idealThree_83 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 83))} :=
  idealTwoThree_spec_of_params (d := 83) (k := 3) (by simp) (by decide) (by decide) 0 7 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{83}(1)` and exact value `g_{83}(1) = 4` for `ℚ(√(-83))`. -/
theorem case_83_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 83
        (bundledModelUnaryLattice idealTwoThree_83_spec.1 (by decide) hr
          idealTwoThree_83_spec.2.1) ↔
        3 ≤ r ∧ r ∉ excl_83) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 83
        (bundledModelUnaryLattice idealTwoThree_83_spec.2.2.2.1 (by decide) hr
          idealTwoThree_83_spec.2.2.2.2) ↔
        3 ≤ r ∧ r ∉ excl_83) ∧
    (∀ Λ : BundledUnaryLattice 83,
      IsInUnaryRepSet 83 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 83 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 3 ≤ r₂ ∧ r₂ ∉ excl_83 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 83 ((r₂ : ℚ) / (3 : ℚ))) (modelUnaryLattice idealTwo_83)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 3 ≤ r₃ ∧ r₃ ∉ excl_83 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 83 ((r₃ : ℚ) / (3 : ℚ))) (modelUnaryLattice idealThree_83))) ∧
    gInvariantUnary 83 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_83_spec (q := 7) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(7, 1, -1), (11, 4, -1)]
    [(7, [(7, -1)]), (15, [(-2, -1), (-4, -2)])]
    []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-83))`: `g_{83}(1) = 4`. -/
theorem gInvariantUnary_83 : gInvariantUnary 83 = 4 :=
  case_83_summary.2.2.2

end Case83

/-! ### Case 5: `d = 107` -/

section Case107

/-- Excluded parameter values `r ≥ 3` for the non-principal ideal classes of `ℚ(√(-107))`. -/
@[expose] def excl_107 : List ℕ :=
  [4, 5, 7, 8, 10]

/-- Non-principal ideal `𝔘_2 = (3, (1 + √(-107)) / 2)` of `𝓞(ℚ(√(-107)))`. -/
noncomputable def idealTwo_107 : Ideal (𝓞 (ImagQuadField 107)) :=
  Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 107)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_107`. -/
theorem idealTwo_107_def (hsf : Squarefree 107) :
    idealTwo_107 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 107)), mkInt hsf 0 1} := by
  rw [idealTwo_107]

/-- Conjugate non-principal ideal `𝔘_3 = (3, -1 + (1 + √(-107)) / 2)` of `𝓞(ℚ(√(-107)))`. -/
noncomputable def idealThree_107 : Ideal (𝓞 (ImagQuadField 107)) :=
  Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 107)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_107`. -/
theorem idealThree_107_def (hsf : Squarefree 107) :
    idealThree_107 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 107)), mkInt hsf (-1) 1} := by
  rw [idealThree_107]

/-- `idealTwo_107` and `idealThree_107` are nonzero conjugate non-principal ideals of norm `3`. -/
theorem idealTwoThree_107_spec :
    idealTwo_107 ≠ ⊥ ∧
      idealTwo_107 * conjIdeal idealTwo_107 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 107))} ∧
      ¬ idealTwo_107.IsPrincipal ∧
      idealThree_107 ≠ ⊥ ∧
      idealThree_107 * conjIdeal idealThree_107 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 107))} :=
  idealTwoThree_spec_of_params (d := 107) (k := 3) (by simp) (by decide) (by decide) 0 9 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{107}(1)` and exact value `g_{107}(1) = 4` for `ℚ(√(-107))`. -/
theorem case_107_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 107
        (bundledModelUnaryLattice idealTwoThree_107_spec.1 (by decide) hr
          idealTwoThree_107_spec.2.1) ↔
        3 ≤ r ∧ r ∉ excl_107) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 107
        (bundledModelUnaryLattice idealTwoThree_107_spec.2.2.2.1 (by decide) hr
          idealTwoThree_107_spec.2.2.2.2) ↔
        3 ≤ r ∧ r ∉ excl_107) ∧
    (∀ Λ : BundledUnaryLattice 107,
      IsInUnaryRepSet 107 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 107 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 3 ≤ r₂ ∧ r₂ ∉ excl_107 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 107 ((r₂ : ℚ) / (3 : ℚ))) (modelUnaryLattice idealTwo_107)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 3 ≤ r₃ ∧ r₃ ∉ excl_107 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 107 ((r₃ : ℚ) / (3 : ℚ))) (modelUnaryLattice idealThree_107))) ∧
    gInvariantUnary 107 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_107_spec (q := 9) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(13, 4, -1), (11, -2, -1)]
    [(7, [(1, -1), (-6, 0)]), (15, [(1, -1), (2, -2)]), (23, [(11, -2)])]
    []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-107))`: `g_{107}(1) = 4`. -/
theorem gInvariantUnary_107 : gInvariantUnary 107 = 4 :=
  case_107_summary.2.2.2

end Case107

/-! ### Case 6: `d = 139` -/

section Case139

/-- Excluded parameter values `r ≥ 5` for the non-principal ideal classes of `ℚ(√(-139))`. -/
@[expose] def excl_139 : List ℕ :=
  [6, 8, 9]

/-- Non-principal ideal `𝔘_2 = (5, (1 + √(-139)) / 2)` of `𝓞(ℚ(√(-139)))`. -/
noncomputable def idealTwo_139 : Ideal (𝓞 (ImagQuadField 139)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 139)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_139`. -/
theorem idealTwo_139_def (hsf : Squarefree 139) :
    idealTwo_139 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 139)), mkInt hsf 0 1} := by
  rw [idealTwo_139]

/-- Conjugate non-principal ideal `𝔘_3 = (5, -1 + (1 + √(-139)) / 2)` of `𝓞(ℚ(√(-139)))`. -/
noncomputable def idealThree_139 : Ideal (𝓞 (ImagQuadField 139)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 139)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_139`. -/
theorem idealThree_139_def (hsf : Squarefree 139) :
    idealThree_139 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 139)), mkInt hsf (-1) 1} := by
  rw [idealThree_139]

/-- `idealTwo_139` and `idealThree_139` are nonzero conjugate non-principal ideals of norm `5`. -/
theorem idealTwoThree_139_spec :
    idealTwo_139 ≠ ⊥ ∧
      idealTwo_139 * conjIdeal idealTwo_139 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 139))} ∧
      ¬ idealTwo_139.IsPrincipal ∧
      idealThree_139 ≠ ⊥ ∧
      idealThree_139 * conjIdeal idealThree_139 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 139))} :=
  idealTwoThree_spec_of_params (d := 139) (k := 5) (by simp) (by decide) (by decide) 0 7 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{139}(1)` and exact value `g_{139}(1) = 4` for `ℚ(√(-139))`. -/
theorem case_139_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 139
        (bundledModelUnaryLattice idealTwoThree_139_spec.1 (by decide) hr
          idealTwoThree_139_spec.2.1) ↔
        5 ≤ r ∧ r ∉ excl_139) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 139
        (bundledModelUnaryLattice idealTwoThree_139_spec.2.2.2.1 (by decide) hr
          idealTwoThree_139_spec.2.2.2.2) ↔
        5 ≤ r ∧ r ∉ excl_139) ∧
    (∀ Λ : BundledUnaryLattice 139,
      IsInUnaryRepSet 139 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 139 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 5 ≤ r₂ ∧ r₂ ∉ excl_139 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 139 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_139)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 5 ≤ r₃ ∧ r₃ ∉ excl_139 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 139 ((r₃ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealThree_139))) ∧
    gInvariantUnary 139 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_139_spec (q := 7) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(11, -4, -1), (7, 1, -1), (13, 6, -1), (29, 11, -1)]
    [(7, [(7, -2)]), (15, [(-10, 0), (16, -1)]), (23, [(7, -2), (-20, 0)]),
      (28, [(14, -4)]), (31, [(23, -3)])]
    [(14, [(1, -1), (1, -1)]), (19, [(-5, 0), (1, -1), (1, -1)]), (24, [(-4, -1), (6, -1)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-139))`: `g_{139}(1) = 4`. -/
theorem gInvariantUnary_139 : gInvariantUnary 139 = 4 :=
  case_139_summary.2.2.2

end Case139

/-! ### Case 7: `d = 211` -/

section Case211

/-- Excluded parameter values `r ≥ 5` for the non-principal ideal classes of `ℚ(√(-211))`. -/
@[expose] def excl_211 : List ℕ :=
  [6, 7, 8, 9, 12, 14, 17]

/-- Non-principal ideal `𝔘_2 = (5, 1 + (1 + √(-211)) / 2)` of `𝓞(ℚ(√(-211)))`. -/
noncomputable def idealTwo_211 : Ideal (𝓞 (ImagQuadField 211)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 211)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_211`. -/
theorem idealTwo_211_def (hsf : Squarefree 211) :
    idealTwo_211 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 211)), mkInt hsf 1 1} := by
  rw [idealTwo_211]

/-- Conjugate non-principal ideal `𝔘_3 = (5, -2 + (1 + √(-211)) / 2)` of `𝓞(ℚ(√(-211)))`. -/
noncomputable def idealThree_211 : Ideal (𝓞 (ImagQuadField 211)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 211)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-2) 1}

/-- Generator characterization of `idealThree_211`. -/
theorem idealThree_211_def (hsf : Squarefree 211) :
    idealThree_211 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 211)), mkInt hsf (-2) 1} := by
  rw [idealThree_211]

/-- `idealTwo_211` and `idealThree_211` are nonzero conjugate non-principal ideals of norm `5`. -/
theorem idealTwoThree_211_spec :
    idealTwo_211 ≠ ⊥ ∧
      idealTwo_211 * conjIdeal idealTwo_211 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 211))} ∧
      ¬ idealTwo_211.IsPrincipal ∧
      idealThree_211 ≠ ⊥ ∧
      idealThree_211 * conjIdeal idealThree_211 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 211))} :=
  idealTwoThree_spec_of_params (d := 211) (k := 5) (by simp) (by decide) (by decide) 1 11 (-2) 1 0
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{211}(1)` and exact value `g_{211}(1) = 4` for `ℚ(√(-211))`. -/
theorem case_211_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 211
        (bundledModelUnaryLattice idealTwoThree_211_spec.1 (by decide) hr
          idealTwoThree_211_spec.2.1) ↔
        5 ≤ r ∧ r ∉ excl_211) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 211
        (bundledModelUnaryLattice idealTwoThree_211_spec.2.2.2.1 (by decide) hr
          idealTwoThree_211_spec.2.2.2.2) ↔
        5 ≤ r ∧ r ∉ excl_211) ∧
    (∀ Λ : BundledUnaryLattice 211,
      IsInUnaryRepSet 211 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 211 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 5 ≤ r₂ ∧ r₂ ∉ excl_211 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 211 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_211)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 5 ≤ r₃ ∧ r₃ ∉ excl_211 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 211 ((r₃ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealThree_211))) ∧
    gInvariantUnary 211 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_211_spec (q := 11) (u := -2) (v := 1) (w := 0) (by decide) (by decide)
    [(11, 2, -1), (37, 12, -1), (13, -3, -1), (19, 7, -1)]
    [(7, [(-5, 0), (-5, 0), (-8, -1)]), (15, [(-10, 0), (9, -2)]),
      (23, [(-10, 0), (1, -3)]), (28, [(7, -1), (-23, -1)]),
      (31, [(-6, -2), (22, -1)]), (39, [(7, -1), (8, -4)]), (47, [(-33, -1)])]
    [(22, [(2, -1), (2, -1)]), (27, [(-5, 0), (2, -1), (2, -1)]), (32, [(-3, -1), (7, -1)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-211))`: `g_{211}(1) = 4`. -/
theorem gInvariantUnary_211 : gInvariantUnary 211 = 4 :=
  case_211_summary.2.2.2

end Case211

/-! ### Case 8: `d = 283` -/

section Case283

/-- Excluded parameter values `r ≥ 7` for the non-principal ideal classes of `ℚ(√(-283))`. -/
@[expose] def excl_283 : List ℕ :=
  [8, 9, 10, 12, 15, 16, 17, 19]

/-- Non-principal ideal `𝔘_2 = (7, 2 + (1 + √(-283)) / 2)` of `𝓞(ℚ(√(-283)))`. -/
noncomputable def idealTwo_283 : Ideal (𝓞 (ImagQuadField 283)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 283)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 2 1}

/-- Generator characterization of `idealTwo_283`. -/
theorem idealTwo_283_def (hsf : Squarefree 283) :
    idealTwo_283 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 283)), mkInt hsf 2 1} := by
  rw [idealTwo_283]

/-- Conjugate non-principal ideal `𝔘_3 = (7, -3 + (1 + √(-283)) / 2)` of `𝓞(ℚ(√(-283)))`. -/
noncomputable def idealThree_283 : Ideal (𝓞 (ImagQuadField 283)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 283)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-3) 1}

/-- Generator characterization of `idealThree_283`. -/
theorem idealThree_283_def (hsf : Squarefree 283) :
    idealThree_283 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 283)), mkInt hsf (-3) 1} := by
  rw [idealThree_283]

/-- `idealTwo_283` and `idealThree_283` are nonzero conjugate non-principal ideals of norm `7`. -/
theorem idealTwoThree_283_spec :
    idealTwo_283 ≠ ⊥ ∧
      idealTwo_283 * conjIdeal idealTwo_283 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 283))} ∧
      ¬ idealTwo_283.IsPrincipal ∧
      idealThree_283 ≠ ⊥ ∧
      idealThree_283 * conjIdeal idealThree_283 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 283))} :=
  idealTwoThree_spec_of_params (d := 283) (k := 7) (by simp) (by decide) (by decide) 2 11 (-3) 2 0
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{283}(1)` and exact value `g_{283}(1) = 4` for `ℚ(√(-283))`. -/
theorem case_283_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 283
        (bundledModelUnaryLattice idealTwoThree_283_spec.1 (by decide) hr
          idealTwoThree_283_spec.2.1) ↔
        7 ≤ r ∧ r ∉ excl_283) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 283
        (bundledModelUnaryLattice idealTwoThree_283_spec.2.2.2.1 (by decide) hr
          idealTwoThree_283_spec.2.2.2.2) ↔
        7 ≤ r ∧ r ∉ excl_283) ∧
    (∀ Λ : BundledUnaryLattice 283,
      IsInUnaryRepSet 283 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 283 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 7 ≤ r₂ ∧ r₂ ∉ excl_283 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 283 ((r₂ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealTwo_283)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 7 ≤ r₃ ∧ r₃ ∉ excl_283 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 283 ((r₃ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealThree_283))) ∧
    gInvariantUnary 283 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_283_spec (q := 11) (u := -3) (v := 2) (w := 0) (by decide) (by decide)
    [(29, -11, -1), (23, 10, -1), (52, -8, -2), (11, 3, -1), (61, 13, -2), (13, -4, -1)]
    [(7, [(17, -1)]), (15, [(-4, -1), (20, -2)]), (23, [(-32, -1)]), (28, [(34, -2)]),
      (31, [(-1, -2), (12, -4)]), (39, [(-11, -1), (26, -4)]),
      (47, [(-15, -2), (-42, 0)]), (55, [(-11, -1), (48, -2)]),
      (60, [(-7, 0), (36, -5)]), (63, [(51, -3)])]
    [(22, [(3, -1), (3, -1)]), (24, [(3, -1), (-4, -1)]), (26, [(-4, -1), (-4, -1)]),
      (31, [(-7, 0), (3, -1), (-4, -1)]), (33, [(-7, 0), (-4, -1), (-4, -1)]),
      (38, [(-7, 0), (-7, 0), (3, -1), (-4, -1)]), (40, [(3, -1), (-11, -1)]),
      (45, [(3, -1), (3, -1), (10, -1)]), (47, [(-7, 0), (3, -1), (-11, -1)]),
      (54, [(-4, -1), (-1, -2)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-283))`: `g_{283}(1) = 4`. -/
theorem gInvariantUnary_283 : gInvariantUnary 283 = 4 :=
  case_283_summary.2.2.2

end Case283

/-! ### Case 9: `d = 307` -/

section Case307

/-- Excluded parameter values `r ≥ 7` for the non-principal ideal classes of `ℚ(√(-307))`. -/
@[expose] def excl_307 : List ℕ :=
  [8, 9, 10, 12, 13, 15, 16, 20, 23, 27]

/-- Non-principal ideal `𝔘_2 = (7, (1 + √(-307)) / 2)` of `𝓞(ℚ(√(-307)))`. -/
noncomputable def idealTwo_307 : Ideal (𝓞 (ImagQuadField 307)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 307)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_307`. -/
theorem idealTwo_307_def (hsf : Squarefree 307) :
    idealTwo_307 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 307)), mkInt hsf 0 1} := by
  rw [idealTwo_307]

/-- Conjugate non-principal ideal `𝔘_3 = (7, -1 + (1 + √(-307)) / 2)` of `𝓞(ℚ(√(-307)))`. -/
noncomputable def idealThree_307 : Ideal (𝓞 (ImagQuadField 307)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 307)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-1) 1}

/-- Generator characterization of `idealThree_307`. -/
theorem idealThree_307_def (hsf : Squarefree 307) :
    idealThree_307 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 307)), mkInt hsf (-1) 1} := by
  rw [idealThree_307]

/-- `idealTwo_307` and `idealThree_307` are nonzero conjugate non-principal ideals of norm `7`. -/
theorem idealTwoThree_307_spec :
    idealTwo_307 ≠ ⊥ ∧
      idealTwo_307 * conjIdeal idealTwo_307 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 307))} ∧
      ¬ idealTwo_307.IsPrincipal ∧
      idealThree_307 ≠ ⊥ ∧
      idealThree_307 * conjIdeal idealThree_307 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 307))} :=
  idealTwoThree_spec_of_params (d := 307) (k := 7) (by simp) (by decide) (by decide) 0 11 0 0 1
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{307}(1)` and exact value `g_{307}(1) = 4` for `ℚ(√(-307))`. -/
theorem case_307_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 307
        (bundledModelUnaryLattice idealTwoThree_307_spec.1 (by decide) hr
          idealTwoThree_307_spec.2.1) ↔
        7 ≤ r ∧ r ∉ excl_307) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 307
        (bundledModelUnaryLattice idealTwoThree_307_spec.2.2.2.1 (by decide) hr
          idealTwoThree_307_spec.2.2.2.2) ↔
        7 ≤ r ∧ r ∉ excl_307) ∧
    (∀ Λ : BundledUnaryLattice 307,
      IsInUnaryRepSet 307 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 307 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 7 ≤ r₂ ∧ r₂ ∉ excl_307 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 307 ((r₂ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealTwo_307)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 7 ≤ r₃ ∧ r₃ ∉ excl_307 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 307 ((r₃ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealThree_307))) ∧
    gInvariantUnary 307 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_307_spec (q := 11) (u := 0) (v := 0) (w := 1) (by decide) (by decide)
    [(71, -20, -1), (37, -13, -1), (17, -6, -1), (11, 1, -1), (19, 8, -1), (41, 15, -1)]
    [(7, [(-5, -2)]), (15, [(-14, 0), (22, -1)]), (23, [(-14, 0), (17, -3)]),
      (28, [(-10, -4)]), (31, [(15, -1), (4, -4)]), (39, [(2, -2), (37, -2)]),
      (47, [(22, -1), (-42, 0)]), (55, [(22, -1), (44, -2)]),
      (60, [(1, -1), (13, -6)]), (63, [(-15, -6)]), (71, [(-37, -5)])]
    [(22, [(1, -1), (1, -1)]), (29, [(-7, 0), (1, -1), (1, -1)]), (30, [(1, -1), (8, -1)]),
      (34, [(-6, -1), (-6, -1)]), (36, [(-6, -1), (8, -1)]),
      (43, [(-7, 0), (-6, -1), (8, -1)]), (50, [(1, -1), (1, -1), (-14, 0)]),
      (57, [(8, -1), (8, -1), (8, -1)]), (64, [(1, -1), (9, -2)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-307))`: `g_{307}(1) = 4`. -/
theorem gInvariantUnary_307 : gInvariantUnary 307 = 4 :=
  case_307_summary.2.2.2

end Case307

/-! ### Case 10: `d = 331` -/

section Case331

/-- Excluded parameter values `r ≥ 5` for the non-principal ideal classes of `ℚ(√(-331))`. -/
@[expose] def excl_331 : List ℕ :=
  [6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 21, 23, 26, 28, 33]

/-- Non-principal ideal `𝔘_2 = (5, 1 + (1 + √(-331)) / 2)` of `𝓞(ℚ(√(-331)))`. -/
noncomputable def idealTwo_331 : Ideal (𝓞 (ImagQuadField 331)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 331)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_331`. -/
theorem idealTwo_331_def (hsf : Squarefree 331) :
    idealTwo_331 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 331)), mkInt hsf 1 1} := by
  rw [idealTwo_331]

/-- Conjugate non-principal ideal `𝔘_3 = (5, -2 + (1 + √(-331)) / 2)` of `𝓞(ℚ(√(-331)))`. -/
noncomputable def idealThree_331 : Ideal (𝓞 (ImagQuadField 331)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 331)),
    mkInt (squarefree_of_mem_classNumberThreeRadicands (by simp)) (-2) 1}

/-- Generator characterization of `idealThree_331`. -/
theorem idealThree_331_def (hsf : Squarefree 331) :
    idealThree_331 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 331)), mkInt hsf (-2) 1} := by
  rw [idealThree_331]

/-- `idealTwo_331` and `idealThree_331` are nonzero conjugate non-principal ideals of norm `5`. -/
theorem idealTwoThree_331_spec :
    idealTwo_331 ≠ ⊥ ∧
      idealTwo_331 * conjIdeal idealTwo_331 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 331))} ∧
      ¬ idealTwo_331.IsPrincipal ∧
      idealThree_331 ≠ ⊥ ∧
      idealThree_331 * conjIdeal idealThree_331 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 331))} :=
  idealTwoThree_spec_of_params (d := 331) (k := 5) (by simp) (by decide) (by decide) 1 17 7 (-2) 0
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification of `𝔖_{331}(1)` and exact value `g_{331}(1) = 4` for `ℚ(√(-331))`. -/
theorem case_331_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 331
        (bundledModelUnaryLattice idealTwoThree_331_spec.1 (by decide) hr
          idealTwoThree_331_spec.2.1) ↔
        5 ≤ r ∧ r ∉ excl_331) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 331
        (bundledModelUnaryLattice idealTwoThree_331_spec.2.2.2.1 (by decide) hr
          idealTwoThree_331_spec.2.2.2.2) ↔
        5 ≤ r ∧ r ∉ excl_331) ∧
    (∀ Λ : BundledUnaryLattice 331,
      IsInUnaryRepSet 331 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 331 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 5 ≤ r₂ ∧ r₂ ∉ excl_331 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 331 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_331)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ 5 ≤ r₃ ∧ r₃ ∉ excl_331 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 331 ((r₃ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealThree_331))) ∧
    gInvariantUnary 331 = 4 :=
  classNumberThree_table_case (by simp) (by decide) (by decide) (by decide) rfl rfl
    idealTwoThree_331_spec (q := 17) (u := 7) (v := -2) (w := 0) (by decide) (by decide)
    [(31, -8, -1), (17, 2, -1), (43, 12, -1), (19, -3, -1)]
    [(7, [(-5, 0), (-5, 0), (7, -1)]), (15, [(-5, 0), (2, -1), (-13, -1)]),
      (23, [(-10, 0), (-11, -2)]), (28, [(-8, -1), (22, -1)]), (31, [(-4, -3)]),
      (39, [(4, -2), (-23, -1)]), (47, [(-10, 0), (32, -1)]), (55, [(-11, -2), (-30, 0)]),
      (60, [(2, -1), (37, -1)]), (63, [(-8, -1), (34, -2)]), (71, [(39, -2)]),
      (79, [(-43, -1)])]
    [(38, [(-3, -1), (-3, -1)])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact unary `g`-invariant for `ℚ(√(-331))`: `g_{331}(1) = 4`. -/
theorem gInvariantUnary_331 : gInvariantUnary 331 = 4 :=
  case_331_summary.2.2.2

end Case331

end Papers.arxiv_2111_10825
