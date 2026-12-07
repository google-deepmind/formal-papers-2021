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
import PaperLib.NumberTheory.QuadraticForm.HermiteFifteen
import PaperLib.NumberTheory.QuadraticForm.UniversalMixedSums

/-!
# Class Number Two Classification: Cases 1–10 (`d ∈ {5, 6, 10, 13, 15, 22, 35, 37, 51, 58}`)

Complete classifications of the representable unary Hermitian lattice sets `𝔖_d(1)` and exact
values of the unary `g`-invariant `g_d(1)` for the first ten imaginary quadratic fields of class
number two (`d ∈ {5, 6, 10, 13, 15, 22, 35, 37, 51, 58}`) from Section 3 of Jingbo Liu,
*g-invariant on unary Hermitian lattices over imaginary quadratic fields with class number 2 or 3*
(`arXiv:2111.10825v3`), proved under standard Lean axioms.

## Main declarations

- Excluded parameter lists: `Papers.arxiv_2111_10825.excl_5`, `excl_6`, `excl_10`, `excl_13`,
  `excl_15`, `excl_22`, `excl_35`, `excl_37`, `excl_51`, `excl_58`.
- Non-principal ideal class representatives and specifications:
  `Papers.arxiv_2111_10825.idealTwo_<d>`, `idealTwo_<d>_def`, `idealTwo_<d>_spec` for each
  `d ∈ {5, 6, 10, 13, 15, 22, 35, 37, 51, 58}`.
- Full classifications of `𝔖_d(1)` and unary `g`-invariants:
  `Papers.arxiv_2111_10825.case_<d>_summary` and
  `Papers.arxiv_2111_10825.gInvariantUnary_<d>` for each
  `d ∈ {5, 6, 10, 13, 15, 22, 35, 37, 51, 58}`.

## Source correspondence

- `main.tex` (Section 3, Theorem 3.1):
  - Case 1 (`d = 5`, lines 462–488): `excl_5`, `idealTwo_5`, `idealTwo_5_spec`, `case_5_summary`,
    `gInvariantUnary_5`.
  - Case 2 (`d = 6`, lines 491–513): `excl_6`, `idealTwo_6`, `idealTwo_6_spec`, `case_6_summary`,
    `gInvariantUnary_6`.
  - Case 3 (`d = 10`, lines 516–537): `excl_10`, `idealTwo_10`, `idealTwo_10_spec`,
    `case_10_summary`, `gInvariantUnary_10`.
  - Case 4 (`d = 13`, lines 540–566): `excl_13`, `idealTwo_13`, `idealTwo_13_spec`,
    `case_13_summary`, `gInvariantUnary_13`.
  - Case 5 (`d = 15`, lines 569–597): `excl_15`, `idealTwo_15`, `idealTwo_15_spec`,
    `case_15_summary`, `gInvariantUnary_15`.
  - Case 6 (`d = 22`, lines 600–621): `excl_22`, `idealTwo_22`, `idealTwo_22_spec`,
    `case_22_summary`, `gInvariantUnary_22`.
  - Case 7 (`d = 35`, lines 624–664): `excl_35`, `idealTwo_35`, `idealTwo_35_spec`,
    `case_35_summary`, `gInvariantUnary_35`.
  - Case 8 (`d = 37`, lines 667–693): `excl_37`, `idealTwo_37`, `idealTwo_37_spec`,
    `case_37_summary`, `gInvariantUnary_37`.
  - Case 9 (`d = 51`, lines 696–744): `excl_51`, `idealTwo_51`, `idealTwo_51_spec`,
    `case_51_summary`, `gInvariantUnary_51`.
  - Case 10 (`d = 58`, lines 747–768): `excl_58`, `idealTwo_58`, `idealTwo_58_spec`,
    `case_58_summary`, `gInvariantUnary_58`.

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

private lemma not_isSquare_two : ¬ IsSquare (2 : ℤ) := by
  rintro ⟨a, ha⟩
  have h : a ≤ -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ 2 ≤ a := by omega
  rcases h with h | rfl | rfl | rfl | h <;> nlinarith

private lemma not_isSquare_five : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨a, ha⟩
  have h : a ≤ -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a := by omega
  rcases h with h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith

private lemma idealTwo_spec_of_params {d k : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberTwoRadicands) (hk : 0 < k) (s t q u v w : ℤ)
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    (hnsq : ¬ IsSquare (k : ℤ))
    (hlt : (k : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    let hsf := squarefree_of_mem_classNumberTwoRadicands hd_mem
    let I : Ideal (𝓞 (ImagQuadField d)) :=
      Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s t}
    I ≠ ⊥ ∧ I * conjIdeal I = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧ ¬ I.IsPrincipal := by
  have hsf := squarefree_of_mem_classNumberTwoRadicands hd_mem
  obtain ⟨hne, hprod⟩ := mul_conjIdeal_span_pair_eq hsf hk s t q u v w hnorm hbez
  exact ⟨hne, hprod, not_isPrincipal_of_mul_conjIdeal_eq hsf hk hprod hnsq hlt⟩

private lemma classNumberTwo_summary_of_check {d k g minR : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberTwoRadicands) (hk : 0 < k)
    {s t q u v w : ℤ} {I₂ : Ideal (𝓞 (ImagQuadField d))}
    (hI_eq : I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)),
      mkInt (squarefree_of_mem_classNumberTwoRadicands hd_mem) s t})
    (hspec : I₂ ≠ ⊥ ∧ I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal)
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    (hg_eq : minUniversalNormCount d = g)
    {excl : List ℕ}
    (hcheck : checkExcludedByClosure d k minR s t excl = true)
    (hrep : ∀ r : ℕ, 0 < r → minR ≤ r → r ∉ excl →
      ∃ a b : Fin g → ℤ,
        (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
          (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ)) :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hspec.1 hk hr hspec.2.1) ↔
        minR ≤ r ∧ r ∉ excl) ∧
    (∀ Λ : BundledUnaryLattice d,
      IsInUnaryRepSet d Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ minR ≤ r₂ ∧ r₂ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₂ : ℚ) / (k : ℚ))) (modelUnaryLattice I₂))) ∧
    gInvariantUnary d = g :=
  classNumberTwo_case_summary (squarefree_of_mem_classNumberTwoRadicands hd_mem)
    (classNumber_eq_two_of_mem_classNumberTwoRadicands hd_mem) hk hI_eq hspec.1 hspec.2.1
    hspec.2.2 hg_eq hrep fun _ hr hnot ↦
      not_isInUnaryRepSet_of_checkExcludedByClosure
        (squarefree_of_mem_classNumberTwoRadicands hd_mem) hk hnorm hbez hI_eq hspec.1
        hspec.2.1 hcheck hr hnot

private lemma odd_ge_of_not_mem_excl {r₀ r : ℕ} {excl : List ℕ}
    (hcov : ((List.range r₀).all fun n ↦ decide (n < 2) || n % 2 == 0 || excl.contains n) = true)
    (hmin : 2 ≤ r) (hexcl : r ∉ excl) (hodd : r % 2 = 1) : r₀ ≤ r := by
  by_contra hlt
  have hlt' : r < r₀ := by omega
  simp only [List.all_eq_true] at hcov
  have hr := hcov r (List.mem_range.mpr hlt')
  have h1 : decide (r < 2) = false := decide_eq_false (by omega)
  have h2 : (r % 2 == 0) = false := beq_false_of_ne (by omega)
  simp only [h1, h2, Bool.false_or, List.contains_iff_mem] at hr
  exact hexcl hr

private lemma rep_k_two_shifted_four_squares {d r₀ : ℕ} {excl : List ℕ}
    (hd4 : d % 4 ≠ 3) (hmg : minUniversalNormCount d = 4)
    (hvalid0 : isValidCoordBool d 2 0 1 0 1 = true)
    (hnorm0 : quadNormInt d 0 1 = 2 * (r₀ : ℤ))
    (hr₀_odd : r₀ % 2 = 1)
    (hcov : ((List.range r₀).all fun n ↦ decide (n < 2) || n % 2 == 0 || excl.contains n) = true)
    {r : ℕ} (hr : 0 < r) (hmin : 2 ≤ r) (hexcl : r ∉ excl) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d 2 0 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = 2 * (r : ℤ) := by
  by_cases heven : 2 ∣ r
  · exact hmg ▸ exists_valid_norm_sum_of_dvd hr heven 0 1
  · have hodd : r % 2 = 1 := by omega
    have hge : r₀ ≤ r := odd_ge_of_not_mem_excl hcov hmin hexcl hodd
    exact rep_of_shifted_four_squares 0 1 0 1 r₀ r
      ((isValidCoordBool_eq_true_iff d 2 0 1 0 1).mp hvalid0) (Or.inr ⟨hd4, rfl⟩) hnorm0 hge
      ⟨(r - r₀) / 2, by omega⟩

private lemma rep_k_two_shifted_twoT_sq_sq {d g r₀ : ℕ} {excl : List ℕ}
    (hd4 : d % 4 ≠ 3) (hmg : minUniversalNormCount d = g) (hg3 : 3 ≤ g)
    (hvalid1 : isValidCoordBool d 2 1 1 1 1 = true)
    (hnorm1 : quadNormInt d 1 1 = 2 * (r₀ : ℤ))
    (hr₀_odd : r₀ % 2 = 1)
    (hcov : ((List.range r₀).all fun n ↦ decide (n < 2) || n % 2 == 0 || excl.contains n) = true)
    {r : ℕ} (hr : 0 < r) (hmin : 2 ≤ r) (hexcl : r ∉ excl) :
    ∃ a b : Fin g → ℤ,
      (∀ ℓ, IsValidIdealCoord d 2 1 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = 2 * (r : ℤ) := by
  by_cases heven : 2 ∣ r
  · exact hmg ▸ exists_valid_norm_sum_of_dvd hr heven 1 1
  · have hodd : r % 2 = 1 := by omega
    have hge : r₀ ≤ r := odd_ge_of_not_mem_excl hcov hmin hexcl hodd
    have hlin : ((if d % 4 = 3 then 2 * (1 : ℤ) + 1 else 2 * 1) = (2 : ℤ)) ∨
        ((if d % 4 = 3 then 2 * (1 : ℤ) + 1 else 2 * 1) = -(2 : ℤ)) :=
      Or.inl (by simp [hd4])
    exact exists_valid_norm_sum_mono hg3
      (rep_of_shifted_twoT_sq_sq 1 1 1 1 r₀ r
        ((isValidCoordBool_eq_true_iff d 2 1 1 1 1).mp hvalid1) hlin hnorm1 hge
        ⟨(r - r₀) / 2, by omega⟩)

end SharedHelpers

/-! ### Case 1: `d = 5` -/

section Case5

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal class of `ℚ(√(-5))`. -/
@[expose] def excl_5 : List ℕ :=
  []

/-- Non-principal ideal `𝔘_2 = (2, 1 + √(-5))` of `𝓞(ℚ(√(-5)))`. -/
noncomputable def idealTwo_5 : Ideal (𝓞 (ImagQuadField 5)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 5)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_5`. -/
theorem idealTwo_5_def (hsf : Squarefree 5) :
    idealTwo_5 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 5)), mkInt hsf 1 1} := by
  rw [idealTwo_5]

/-- `idealTwo_5` is nonzero, satisfies `idealTwo_5 * conjIdeal idealTwo_5 = (2)`, and is not
principal. -/
theorem idealTwo_5_spec :
    idealTwo_5 ≠ ⊥ ∧
      idealTwo_5 * conjIdeal idealTwo_5 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 5))} ∧
      ¬ idealTwo_5.IsPrincipal :=
  idealTwo_spec_of_params (d := 5) (k := 2) (by simp) (by decide) 1 1 3 (-1) 1 0
    (by decide) (by decide) not_isSquare_two (by decide)

/-- Complete classification of `𝔖_5(1)` and exact value `g_5(1) = 3` for `ℚ(√(-5))`. -/
theorem case_5_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 5
        (bundledModelUnaryLattice idealTwo_5_spec.1 (by decide) hr idealTwo_5_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_5) ∧
    (∀ Λ : BundledUnaryLattice 5,
      IsInUnaryRepSet 5 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 5 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_5 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 5 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_5))) ∧
    gInvariantUnary 5 = 3 := by
  have hm := minUniversalNormCount_mod_four_ne_three_three (d := 5)
    (by decide) (by decide) (by decide)
  exact classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_5_spec
    (q := 3) (u := -1) (v := 1) (w := 0) (by decide) (by decide) hm (by decide +kernel)
    fun _ hr hmin hexcl ↦ rep_k_two_shifted_twoT_sq_sq (r₀ := 3) (by decide) hm le_rfl
      (by decide) (by decide) (by decide) (by decide +kernel) hr hmin hexcl

/-- Exact unary `g`-invariant for `ℚ(√(-5))`: `g_5(1) = 3`. -/
theorem gInvariantUnary_5 : gInvariantUnary 5 = 3 :=
  case_5_summary.2.2

end Case5

/-! ### Case 2: `d = 6` -/

section Case6

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal class of `ℚ(√(-6))`. -/
@[expose] def excl_6 : List ℕ :=
  []

/-- Non-principal ideal `𝔘_2 = (2, √(-6))` of `𝓞(ℚ(√(-6)))`. -/
noncomputable def idealTwo_6 : Ideal (𝓞 (ImagQuadField 6)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 6)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_6`. -/
theorem idealTwo_6_def (hsf : Squarefree 6) :
    idealTwo_6 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 6)), mkInt hsf 0 1} := by
  rw [idealTwo_6]

/-- `idealTwo_6` is nonzero, satisfies `idealTwo_6 * conjIdeal idealTwo_6 = (2)`, and is not
principal. -/
theorem idealTwo_6_spec :
    idealTwo_6 ≠ ⊥ ∧
      idealTwo_6 * conjIdeal idealTwo_6 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 6))} ∧
      ¬ idealTwo_6.IsPrincipal :=
  idealTwo_spec_of_params (d := 6) (k := 2) (by simp) (by decide) 0 1 3 (-1) 1 0
    (by decide) (by decide) not_isSquare_two (by decide)

private lemma rep_6 {r : ℕ} (hr : 0 < r) (hmin : 2 ≤ r) :
    ∃ a b : Fin 3 → ℤ,
      (∀ ℓ, IsValidIdealCoord 6 2 0 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 6 (a ℓ) (b ℓ)) = 2 * (r : ℤ) := by
  by_cases heven : 2 ∣ r
  · exact (minUniversalNormCount_mod_four_ne_three_three (d := 6)
      (by decide) (by decide) (by decide)) ▸ exists_valid_norm_sum_of_dvd hr heven 0 1
  · have hodd : r % 2 = 1 := by omega
    have hge3 : 3 ≤ r := by omega
    obtain ⟨x, y, z, w, hxyzw⟩ := Nat.exists_sum_three_sq_add_six_mul_sq ((r - 3) / 2)
    have hval : ∀ u v : ℤ, IsValidIdealCoord 6 2 0 1 (2 * u) v := fun u v ↦ by
      rw [isValidIdealCoord_of_mod_four_ne_three (by decide)]
      exact ⟨⟨-3 * v, by ring⟩, ⟨u, by ring⟩⟩
    refine ⟨![2 * x, 2 * y, 2 * z], ![1, 2 * w, 0], ?_, ?_⟩
    · intro ℓ
      fin_cases ℓ <;> exact hval _ _
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        quadNormInt_of_mod_four_ne_three (d := 6) (by decide)]
      have hr_eq : (r : ℤ) = 2 * (((r - 3) / 2 : ℕ) : ℤ) + 3 := by omega
      linear_combination 4 * hxyzw - 2 * hr_eq

/-- Complete classification of `𝔖_6(1)` and exact value `g_6(1) = 3` for `ℚ(√(-6))`. -/
theorem case_6_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 6
        (bundledModelUnaryLattice idealTwo_6_spec.1 (by decide) hr idealTwo_6_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_6) ∧
    (∀ Λ : BundledUnaryLattice 6,
      IsInUnaryRepSet 6 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 6 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_6 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 6 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_6))) ∧
    gInvariantUnary 6 = 3 :=
  classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_6_spec
    (q := 3) (u := -1) (v := 1) (w := 0) (by decide) (by decide)
    (minUniversalNormCount_mod_four_ne_three_three (by decide) (by decide) (by decide))
    (by decide +kernel) fun _ hr hmin _ ↦ rep_6 hr hmin

/-- Exact unary `g`-invariant for `ℚ(√(-6))`: `g_6(1) = 3`. -/
theorem gInvariantUnary_6 : gInvariantUnary 6 = 3 :=
  case_6_summary.2.2

end Case6

/-! ### Case 3: `d = 10` -/

section Case10

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal class of `ℚ(√(-10))`. -/
@[expose] def excl_10 : List ℕ :=
  [3]

/-- Non-principal ideal `𝔘_2 = (2, √(-10))` of `𝓞(ℚ(√(-10)))`. -/
noncomputable def idealTwo_10 : Ideal (𝓞 (ImagQuadField 10)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 10)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_10`. -/
theorem idealTwo_10_def (hsf : Squarefree 10) :
    idealTwo_10 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 10)), mkInt hsf 0 1} := by
  rw [idealTwo_10]

/-- `idealTwo_10` is nonzero, satisfies `idealTwo_10 * conjIdeal idealTwo_10 = (2)`, and is not
principal. -/
theorem idealTwo_10_spec :
    idealTwo_10 ≠ ⊥ ∧
      idealTwo_10 * conjIdeal idealTwo_10 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 10))} ∧
      ¬ idealTwo_10.IsPrincipal :=
  idealTwo_spec_of_params (d := 10) (k := 2) (by simp) (by decide) 0 1 5 (-2) 1 0
    (by decide) (by decide) not_isSquare_two (by decide)

/-- Complete classification of `𝔖_{10}(1)` and exact value `g_{10}(1) = 4` for `ℚ(√(-10))`. -/
theorem case_10_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 10
        (bundledModelUnaryLattice idealTwo_10_spec.1 (by decide) hr idealTwo_10_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_10) ∧
    (∀ Λ : BundledUnaryLattice 10,
      IsInUnaryRepSet 10 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 10 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_10 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 10 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_10))) ∧
    gInvariantUnary 10 = 4 := by
  have hm := minUniversalNormCount_mod_four_ne_three_four (d := 10) (by decide) (by decide)
  exact classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_10_spec
    (q := 5) (u := -2) (v := 1) (w := 0) (by decide) (by decide) hm (by decide +kernel)
    fun _ hr hmin hexcl ↦ rep_k_two_shifted_four_squares (r₀ := 5) (by decide) hm
      (by decide) (by decide) (by decide) (by decide +kernel) hr hmin hexcl

/-- Exact unary `g`-invariant for `ℚ(√(-10))`: `g_{10}(1) = 4`. -/
theorem gInvariantUnary_10 : gInvariantUnary 10 = 4 :=
  case_10_summary.2.2

end Case10

/-! ### Case 4: `d = 13` -/

section Case13

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal class of `ℚ(√(-13))`. -/
@[expose] def excl_13 : List ℕ :=
  [3, 5]

/-- Non-principal ideal `𝔘_2 = (2, 1 + √(-13))` of `𝓞(ℚ(√(-13)))`. -/
noncomputable def idealTwo_13 : Ideal (𝓞 (ImagQuadField 13)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 13)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_13`. -/
theorem idealTwo_13_def (hsf : Squarefree 13) :
    idealTwo_13 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 13)), mkInt hsf 1 1} := by
  rw [idealTwo_13]

/-- `idealTwo_13` is nonzero, satisfies `idealTwo_13 * conjIdeal idealTwo_13 = (2)`, and is not
principal. -/
theorem idealTwo_13_spec :
    idealTwo_13 ≠ ⊥ ∧
      idealTwo_13 * conjIdeal idealTwo_13 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 13))} ∧
      ¬ idealTwo_13.IsPrincipal :=
  idealTwo_spec_of_params (d := 13) (k := 2) (by simp) (by decide) 1 1 7 (-3) 1 0
    (by decide) (by decide) not_isSquare_two (by decide)

/-- Complete classification of `𝔖_{13}(1)` and exact value `g_{13}(1) = 4` for `ℚ(√(-13))`. -/
theorem case_13_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 13
        (bundledModelUnaryLattice idealTwo_13_spec.1 (by decide) hr idealTwo_13_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_13) ∧
    (∀ Λ : BundledUnaryLattice 13,
      IsInUnaryRepSet 13 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 13 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_13 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 13 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_13))) ∧
    gInvariantUnary 13 = 4 := by
  have hm := minUniversalNormCount_mod_four_ne_three_four (d := 13) (by decide) (by decide)
  exact classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_13_spec
    (q := 7) (u := -3) (v := 1) (w := 0) (by decide) (by decide) hm (by decide +kernel)
    fun _ hr hmin hexcl ↦ rep_k_two_shifted_twoT_sq_sq (r₀ := 7) (by decide) hm (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) hr hmin hexcl

/-- Exact unary `g`-invariant for `ℚ(√(-13))`: `g_{13}(1) = 4`. -/
theorem gInvariantUnary_13 : gInvariantUnary 13 = 4 :=
  case_13_summary.2.2

end Case13

/-! ### Case 5: `d = 15` -/

section Case15

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal class of `ℚ(√(-15))`. -/
@[expose] def excl_15 : List ℕ :=
  []

/-- Non-principal ideal `𝔘_2 = (2, 1 + (1 + √(-15)) / 2)` of `𝓞(ℚ(√(-15)))`. -/
noncomputable def idealTwo_15 : Ideal (𝓞 (ImagQuadField 15)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 15)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_15`. -/
theorem idealTwo_15_def (hsf : Squarefree 15) :
    idealTwo_15 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 15)), mkInt hsf 1 1} := by
  rw [idealTwo_15]

/-- `idealTwo_15` is nonzero, satisfies `idealTwo_15 * conjIdeal idealTwo_15 = (2)`, and is not
principal. -/
theorem idealTwo_15_spec :
    idealTwo_15 ≠ ⊥ ∧
      idealTwo_15 * conjIdeal idealTwo_15 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 15))} ∧
      ¬ idealTwo_15.IsPrincipal :=
  idealTwo_spec_of_params (d := 15) (k := 2) (by simp) (by decide) 1 1 3 (-1) 1 0
    (by decide) (by decide) not_isSquare_two (by decide)

private lemma rep_15 {r : ℕ} (hr : 0 < r) (hmin : 2 ≤ r) :
    ∃ a b : Fin 3 → ℤ,
      (∀ ℓ, IsValidIdealCoord 15 2 1 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 15 (a ℓ) (b ℓ)) = 2 * (r : ℤ) := by
  by_cases heven : 2 ∣ r
  · exact (minUniversalNormCount_mod_four_eq_three_three (d := 15)
      (by decide) (by decide) (by decide)) ▸ exists_valid_norm_sum_of_dvd hr heven 1 1
  · have hodd : r % 2 = 1 := by omega
    have hge3 : 3 ≤ r := by omega
    obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, ha₁, ha₂, ha₃, hsum⟩ :=
      Nat.exists_sum_three_quadNormFifteen_half hodd hge3
    have hval : ∀ u v : ℤ, 2 ∣ u → IsValidIdealCoord 15 2 1 1 u v := by
      rintro _ v ⟨u', rfl⟩
      rw [isValidIdealCoord_of_mod_four_eq_three (by decide)]
      refine ⟨⟨u' - 2 * v, ?_⟩, ⟨u' + v, ?_⟩⟩ <;> norm_num <;> ring
    refine ⟨![a₁, a₂, a₃], ![b₁, b₂, b₃], ?_, ?_⟩
    · intro ℓ
      fin_cases ℓ
      · exact hval a₁ b₁ ha₁
      · exact hval a₂ b₂ ha₂
      · exact hval a₃ b₃ ha₃
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        quadNormInt_of_mod_four_eq_three (d := 15) (by decide)]
      norm_num at hsum ⊢
      exact hsum

/-- Complete classification of `𝔖_{15}(1)` and exact value `g_{15}(1) = 3` for `ℚ(√(-15))`. -/
theorem case_15_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 15
        (bundledModelUnaryLattice idealTwo_15_spec.1 (by decide) hr idealTwo_15_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_15) ∧
    (∀ Λ : BundledUnaryLattice 15,
      IsInUnaryRepSet 15 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 15 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_15 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 15 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_15))) ∧
    gInvariantUnary 15 = 3 :=
  classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_15_spec
    (q := 3) (u := -1) (v := 1) (w := 0) (by decide) (by decide)
    (minUniversalNormCount_mod_four_eq_three_three (by decide) (by decide) (by decide))
    (by decide +kernel) fun _ hr hmin _ ↦ rep_15 hr hmin

/-- Exact unary `g`-invariant for `ℚ(√(-15))`: `g_{15}(1) = 3`. -/
theorem gInvariantUnary_15 : gInvariantUnary 15 = 3 :=
  case_15_summary.2.2

end Case15

/-! ### Case 6: `d = 22` -/

section Case22

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal class of `ℚ(√(-22))`. -/
@[expose] def excl_22 : List ℕ :=
  [3, 5, 7, 9]

/-- Non-principal ideal `𝔘_2 = (2, √(-22))` of `𝓞(ℚ(√(-22)))`. -/
noncomputable def idealTwo_22 : Ideal (𝓞 (ImagQuadField 22)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 22)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_22`. -/
theorem idealTwo_22_def (hsf : Squarefree 22) :
    idealTwo_22 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 22)), mkInt hsf 0 1} := by
  rw [idealTwo_22]

/-- `idealTwo_22` is nonzero, satisfies `idealTwo_22 * conjIdeal idealTwo_22 = (2)`, and is not
principal. -/
theorem idealTwo_22_spec :
    idealTwo_22 ≠ ⊥ ∧
      idealTwo_22 * conjIdeal idealTwo_22 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 22))} ∧
      ¬ idealTwo_22.IsPrincipal :=
  idealTwo_spec_of_params (d := 22) (k := 2) (by simp) (by decide) 0 1 11 (-5) 1 0
    (by decide) (by decide) not_isSquare_two (by decide)

/-- Complete classification of `𝔖_{22}(1)` and exact value `g_{22}(1) = 4` for `ℚ(√(-22))`. -/
theorem case_22_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 22
        (bundledModelUnaryLattice idealTwo_22_spec.1 (by decide) hr idealTwo_22_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_22) ∧
    (∀ Λ : BundledUnaryLattice 22,
      IsInUnaryRepSet 22 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 22 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_22 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 22 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_22))) ∧
    gInvariantUnary 22 = 4 := by
  have hm := minUniversalNormCount_mod_four_ne_three_four (d := 22) (by decide) (by decide)
  exact classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_22_spec
    (q := 11) (u := -5) (v := 1) (w := 0) (by decide) (by decide) hm (by decide +kernel)
    fun _ hr hmin hexcl ↦ rep_k_two_shifted_four_squares (r₀ := 11) (by decide) hm
      (by decide) (by decide) (by decide) (by decide +kernel) hr hmin hexcl

/-- Exact unary `g`-invariant for `ℚ(√(-22))`: `g_{22}(1) = 4`. -/
theorem gInvariantUnary_22 : gInvariantUnary 22 = 4 :=
  case_22_summary.2.2

end Case22

/-! ### Case 7: `d = 35` -/

section Case35

/-- Excluded parameter values `r ≥ 3` for the non-principal ideal class of `ℚ(√(-35))`. -/
@[expose] def excl_35 : List ℕ :=
  [4]

/-- Non-principal ideal `𝔘_2 = (5, 2 + (1 + √(-35)) / 2)` of `𝓞(ℚ(√(-35)))`. -/
noncomputable def idealTwo_35 : Ideal (𝓞 (ImagQuadField 35)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 35)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 2 1}

/-- Generator characterization of `idealTwo_35`. -/
theorem idealTwo_35_def (hsf : Squarefree 35) :
    idealTwo_35 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 35)), mkInt hsf 2 1} := by
  rw [idealTwo_35]

/-- `idealTwo_35` is nonzero, satisfies `idealTwo_35 * conjIdeal idealTwo_35 = (5)`, and is not
principal. -/
theorem idealTwo_35_spec :
    idealTwo_35 ≠ ⊥ ∧
      idealTwo_35 * conjIdeal idealTwo_35 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 35))} ∧
      ¬ idealTwo_35.IsPrincipal :=
  idealTwo_spec_of_params (d := 35) (k := 5) (by simp) (by decide) 2 1 3 (-1) 2 0
    (by decide) (by decide) not_isSquare_five (by decide)

private lemma rep_35 {r : ℕ} (hr : 0 < r) (hmin : 3 ≤ r) (hexcl : r ∉ excl_35) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord 35 5 2 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 35 (a ℓ) (b ℓ)) = 5 * (r : ℤ) := by
  have hv21 : IsValidIdealCoord 35 5 2 1 2 1 :=
    (isValidCoordBool_eq_true_iff 35 5 2 1 2 1).mp (by decide)
  have hlin21 : ((if 35 % 4 = 3 then 2 * (2 : ℤ) + 1 else 2 * 2) = (5 : ℤ)) ∨
      ((if 35 % 4 = 3 then 2 * (2 : ℤ) + 1 else 2 * 2) = -(5 : ℤ)) := Or.inl (by decide)
  have hmod5 : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  rcases hmod5 with h | h | h | h | h
  · exact (minUniversalNormCount_mod_four_eq_three_four (d := 35) (by decide) (by decide)) ▸
      exists_valid_norm_sum_of_dvd hr (Nat.dvd_of_mod_eq_zero h) 2 1
  · exact exists_valid_norm_sum_mono (by decide : 3 ≤ 4)
      (rep_of_shifted_twoT_twoT_sq 2 1 2 1 2 1 3 3 r hv21 hv21 hlin21 hlin21
        (by decide) (by decide) (by omega) ⟨(r - 6) / 5, by omega⟩)
  · exact rep_of_shifted_four_squares 2 1 (-1) 2 7 r
      ((isValidCoordBool_eq_true_iff 35 5 2 1 (-1) 2).mp (by decide))
      (Or.inl ⟨by decide, by decide⟩) (by decide) (by omega) ⟨(r - 7) / 5, by omega⟩
  · exact exists_valid_norm_sum_mono (by decide : 3 ≤ 4)
      (rep_of_shifted_twoT_sq_sq 2 1 2 1 3 r hv21 hlin21 (by decide)
        (by omega) ⟨(r - 3) / 5, by omega⟩)
  · have hne4 : r ≠ 4 := fun h4 ↦ hexcl (by simp [excl_35, h4])
    exact rep_of_const_add_shifted_twoT_twoT_sq 2 1 2 1 2 1 2 1 3 3 3 r
      hv21 hv21 hv21 hlin21 hlin21 (by decide) (by decide) (by decide)
      (by omega) ⟨(r - 9) / 5, by omega⟩

/-- Complete classification of `𝔖_{35}(1)` and exact value `g_{35}(1) = 4` for `ℚ(√(-35))`. -/
theorem case_35_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 35
        (bundledModelUnaryLattice idealTwo_35_spec.1 (by decide) hr idealTwo_35_spec.2.1) ↔
        3 ≤ r ∧ r ∉ excl_35) ∧
    (∀ Λ : BundledUnaryLattice 35,
      IsInUnaryRepSet 35 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 35 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 3 ≤ r₂ ∧ r₂ ∉ excl_35 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 35 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_35))) ∧
    gInvariantUnary 35 = 4 :=
  classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_35_spec
    (q := 3) (u := -1) (v := 2) (w := 0) (by decide) (by decide)
    (minUniversalNormCount_mod_four_eq_three_four (by decide) (by decide))
    (by decide +kernel) fun _ hr hmin hexcl ↦ rep_35 hr hmin hexcl

/-- Exact unary `g`-invariant for `ℚ(√(-35))`: `g_{35}(1) = 4`. -/
theorem gInvariantUnary_35 : gInvariantUnary 35 = 4 :=
  case_35_summary.2.2

end Case35

/-! ### Case 8: `d = 37` -/

section Case37

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal class of `ℚ(√(-37))`. -/
@[expose] def excl_37 : List ℕ :=
  [3, 5, 7, 9, 11, 13, 15, 17]

/-- Non-principal ideal `𝔘_2 = (2, 1 + √(-37))` of `𝓞(ℚ(√(-37)))`. -/
noncomputable def idealTwo_37 : Ideal (𝓞 (ImagQuadField 37)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 37)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_37`. -/
theorem idealTwo_37_def (hsf : Squarefree 37) :
    idealTwo_37 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 37)), mkInt hsf 1 1} := by
  rw [idealTwo_37]

/-- `idealTwo_37` is nonzero, satisfies `idealTwo_37 * conjIdeal idealTwo_37 = (2)`, and is not
principal. -/
theorem idealTwo_37_spec :
    idealTwo_37 ≠ ⊥ ∧
      idealTwo_37 * conjIdeal idealTwo_37 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 37))} ∧
      ¬ idealTwo_37.IsPrincipal :=
  idealTwo_spec_of_params (d := 37) (k := 2) (by simp) (by decide) 1 1 19 (-9) 1 0
    (by decide) (by decide) not_isSquare_two (by decide)

/-- Complete classification of `𝔖_{37}(1)` and exact value `g_{37}(1) = 4` for `ℚ(√(-37))`. -/
theorem case_37_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 37
        (bundledModelUnaryLattice idealTwo_37_spec.1 (by decide) hr idealTwo_37_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_37) ∧
    (∀ Λ : BundledUnaryLattice 37,
      IsInUnaryRepSet 37 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 37 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_37 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 37 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_37))) ∧
    gInvariantUnary 37 = 4 := by
  have hm := minUniversalNormCount_mod_four_ne_three_four (d := 37) (by decide) (by decide)
  exact classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_37_spec
    (q := 19) (u := -9) (v := 1) (w := 0) (by decide) (by decide) hm (by decide +kernel)
    fun _ hr hmin hexcl ↦ rep_k_two_shifted_twoT_sq_sq (r₀ := 19) (by decide) hm (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) hr hmin hexcl

/-- Exact unary `g`-invariant for `ℚ(√(-37))`: `g_{37}(1) = 4`. -/
theorem gInvariantUnary_37 : gInvariantUnary 37 = 4 :=
  case_37_summary.2.2

end Case37

/-! ### Case 9: `d = 51` -/

section Case51

/-- Excluded parameter values `r ≥ 3` for the non-principal ideal class of `ℚ(√(-51))`. -/
@[expose] def excl_51 : List ℕ :=
  [4, 7]

/-- Non-principal ideal `𝔘_2 = (5, 1 + (1 + √(-51)) / 2)` of `𝓞(ℚ(√(-51)))`. -/
noncomputable def idealTwo_51 : Ideal (𝓞 (ImagQuadField 51)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 51)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_51`. -/
theorem idealTwo_51_def (hsf : Squarefree 51) :
    idealTwo_51 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 51)), mkInt hsf 1 1} := by
  rw [idealTwo_51]

/-- `idealTwo_51` is nonzero, satisfies `idealTwo_51 * conjIdeal idealTwo_51 = (5)`, and is not
principal. -/
theorem idealTwo_51_spec :
    idealTwo_51 ≠ ⊥ ∧
      idealTwo_51 * conjIdeal idealTwo_51 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 51))} ∧
      ¬ idealTwo_51.IsPrincipal :=
  idealTwo_spec_of_params (d := 51) (k := 5) (by simp) (by decide) 1 1 3 (-1) 2 0
    (by decide) (by decide) not_isSquare_five (by decide)

private lemma rep_51 {r : ℕ} (hr : 0 < r) (hmin : 3 ≤ r) (hexcl : r ∉ excl_51) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord 51 5 1 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 51 (a ℓ) (b ℓ)) = 5 * (r : ℤ) :=
  rep_of_residue_shifts_and_tables (by decide) (by decide) le_rfl
    (minUniversalNormCount_mod_four_eq_three_four (d := 51) (by decide) (by decide)).le
    (skipSeven := false)
    (shifts := [(11, -1, -2), (12, 4, -2), (3, 2, -1), (29, -4, -3)])
    (threeSqTbl := [(7, [(4, -2), (1, -3)])])
    (smallTbl := [(6, [(2, -1), (2, -1)]), (9, [(2, -1), (2, -1), (2, -1)]),
      (14, [(2, -1), (-1, -2)]), (19, [(2, -1), (-3, -1), (-1, -2)]),
      (24, [(4, -2), (4, -2)])])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hr hmin hexcl

/-- Complete classification of `𝔖_{51}(1)` and exact value `g_{51}(1) = 4` for `ℚ(√(-51))`. -/
theorem case_51_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 51
        (bundledModelUnaryLattice idealTwo_51_spec.1 (by decide) hr idealTwo_51_spec.2.1) ↔
        3 ≤ r ∧ r ∉ excl_51) ∧
    (∀ Λ : BundledUnaryLattice 51,
      IsInUnaryRepSet 51 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 51 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 3 ≤ r₂ ∧ r₂ ∉ excl_51 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 51 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_51))) ∧
    gInvariantUnary 51 = 4 :=
  classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_51_spec
    (q := 3) (u := -1) (v := 2) (w := 0) (by decide) (by decide)
    (minUniversalNormCount_mod_four_eq_three_four (by decide) (by decide))
    (by decide +kernel) fun _ hr hmin hexcl ↦ rep_51 hr hmin hexcl

/-- Exact unary `g`-invariant for `ℚ(√(-51))`: `g_{51}(1) = 4`. -/
theorem gInvariantUnary_51 : gInvariantUnary 51 = 4 :=
  case_51_summary.2.2

end Case51

/-! ### Case 10: `d = 58` -/

section Case58

/-- Excluded parameter values `r ≥ 2` for the non-principal ideal class of `ℚ(√(-58))`. -/
@[expose] def excl_58 : List ℕ :=
  [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27]

/-- Non-principal ideal `𝔘_2 = (2, √(-58))` of `𝓞(ℚ(√(-58)))`. -/
noncomputable def idealTwo_58 : Ideal (𝓞 (ImagQuadField 58)) :=
  Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 58)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 0 1}

/-- Generator characterization of `idealTwo_58`. -/
theorem idealTwo_58_def (hsf : Squarefree 58) :
    idealTwo_58 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 58)), mkInt hsf 0 1} := by
  rw [idealTwo_58]

/-- `idealTwo_58` is nonzero, satisfies `idealTwo_58 * conjIdeal idealTwo_58 = (2)`, and is not
principal. -/
theorem idealTwo_58_spec :
    idealTwo_58 ≠ ⊥ ∧
      idealTwo_58 * conjIdeal idealTwo_58 = Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField 58))} ∧
      ¬ idealTwo_58.IsPrincipal :=
  idealTwo_spec_of_params (d := 58) (k := 2) (by simp) (by decide) 0 1 29 (-14) 1 0
    (by decide) (by decide) not_isSquare_two (by decide)

/-- Complete classification of `𝔖_{58}(1)` and exact value `g_{58}(1) = 4` for `ℚ(√(-58))`. -/
theorem case_58_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 58
        (bundledModelUnaryLattice idealTwo_58_spec.1 (by decide) hr idealTwo_58_spec.2.1) ↔
        2 ≤ r ∧ r ∉ excl_58) ∧
    (∀ Λ : BundledUnaryLattice 58,
      IsInUnaryRepSet 58 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 58 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 2 ≤ r₂ ∧ r₂ ∉ excl_58 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 58 ((r₂ : ℚ) / (2 : ℚ))) (modelUnaryLattice idealTwo_58))) ∧
    gInvariantUnary 58 = 4 := by
  have hm := minUniversalNormCount_mod_four_ne_three_four (d := 58) (by decide) (by decide)
  exact classNumberTwo_summary_of_check (by simp) (by decide) rfl idealTwo_58_spec
    (q := 29) (u := -14) (v := 1) (w := 0) (by decide) (by decide) hm (by decide +kernel)
    fun _ hr hmin hexcl ↦ rep_k_two_shifted_four_squares (r₀ := 29) (by decide) hm
      (by decide) (by decide) (by decide) (by decide +kernel) hr hmin hexcl

/-- Exact unary `g`-invariant for `ℚ(√(-58))`: `g_{58}(1) = 4`. -/
theorem gInvariantUnary_58 : gInvariantUnary 58 = 4 :=
  case_58_summary.2.2

end Case58

end Papers.arxiv_2111_10825
