module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hüseyin Talha Şenyaşa and Gökhan Torun, "Golden states in resource theory of superposition",
arXiv:2111.05690 (v2), https://arxiv.org/abs/2111.05690, Phys. Rev. A 105, 042410 (2022),
DOI: 10.1103/PhysRevA.105.042410. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2111_05690.GeneralDimension

/-!
# Maximal Superposition States for Three-Dimensional (Qutrit) Systems

Formalizes maximal superposition states, Gram determinant criteria, $l_1$-norm optimality, and
tabulated golden-unit families for three-dimensional systems:

## Main declarations

- Qutrit Gram determinant and linear independence: `superpositionGramMatrix_fin_three_det`,
  `linearIndependent_fin_three_iff_det_pos`, `linearIndependent_fin_three_iff_inner_ineq`,
  `qutrit_equal_inner_det`, `qutrit_signed_inner_det`.
- Equal and signed real inner-product families: `psi3Plus`, `ketVec_psi3Plus`, `psi3Minus`,
  `ketVec_psi3Minus`, `qutrit_equal_inner_eigensystem`, `qutrit_equal_inner_maximal`,
  `qutrit_signed_inner_eigensystem`, `qutrit_signed_inner_maximal`.
- Qutrit $l_1$-norm optimality and $s = 0$ limit: `l1Superposition_psi3Plus`,
  `l1Superposition_psi3Minus`, `l1Superposition_psi3Plus_le`, `l1Superposition_psi3Minus_le`,
  `psi3Plus_zero_unitary_equiv_psi3Minus_zero`.
- Nine-family qutrit golden units and complex conjugate setting: `IsQutritGoldenUnit`,
  `table1_row1_maximal` through `table1_row9_maximal`, `table1_row9_conj_maximal`,
  `exists_table1_basis`.

## Source correspondence

Formalizes the positive results of Section IV.B (``,
``, ``, ``, and lines 469–530)
and line 640 of Section IV.C of `arXiv:2111.05690v2`.

## Formalization Notes

See `Papers/arxiv_2111_05690/QutritNonexistence.lean`,
`Papers/arxiv_2111_05690/QutritDegeneracy.lean`, and `README.md#formalization-notes` for the
signed-setting eigenvector sign note, the $s = 1/2$ complex witness and nonexistence proof, and
the $d = 3$ eigenvalue-degeneracy and spectral parametrization analysis.
-/

@[expose] public section

open Module
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2111_05690

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
    rfl
  exact h

/-! ### Qutrit Gram Determinant and Linear Independence -/

section QutritDeterminant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact $3 \times 3$ Gram matrix determinant formula for three unit vectors:
`det G = 1 - |s₀₁|² - |s₀₂|² - |s₁₂|² + 2 * Re(s₀₁ * s₀₂* * s₁₂)`. -/
theorem superpositionGramMatrix_fin_three_det (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1) :
    (superpositionGramMatrix c).det =
      ((1 - ‖⟪c 0, c 1⟫_ℂ‖ ^ 2 - ‖⟪c 0, c 2⟫_ℂ‖ ^ 2 - ‖⟪c 1, c 2⟫_ℂ‖ ^ 2 +
        2 * (⟪c 0, c 1⟫_ℂ * star ⟪c 0, c 2⟫_ℂ * ⟪c 1, c 2⟫_ℂ).re : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three,
    superpositionGramMatrix_diag_eq_one c hc 0,
    superpositionGramMatrix_diag_eq_one c hc 1,
    superpositionGramMatrix_diag_eq_one c hc 2,
    superpositionGramMatrix_apply, superpositionGramMatrix_apply,
    superpositionGramMatrix_apply, superpositionGramMatrix_apply,
    superpositionGramMatrix_apply, superpositionGramMatrix_apply,
    ← inner_conj_symm (c 1) (c 0), ← inner_conj_symm (c 2) (c 0),
    ← inner_conj_symm (c 2) (c 1)]
  set a : ℂ := ⟪c 0, c 1⟫_ℂ
  set b : ℂ := ⟪c 0, c 2⟫_ℂ
  set d : ℂ := ⟪c 1, c 2⟫_ℂ
  have ha : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_ofReal_norm_sq a
  have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_ofReal_norm_sq b
  have hd : star d * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_ofReal_norm_sq d
  have hre : a * star b * d + star a * b * star d =
      ((2 * (a * star b * d).re : ℝ) : ℂ) := by
    have hconj : star a * b * star d = star (a * star b * d) := by
      simp only [star_mul, star_star]
      ring
    rw [hconj]
    change a * star b * d + starRingEnd ℂ (a * star b * d) = _
    rw [Complex.add_conj, Complex.ofReal_mul]
  change 1 * 1 * 1 - 1 * d * star d - a * star a * 1 + a * d * star b +
      b * star a * star d - b * 1 * star b = _
  have hlhs : 1 * 1 * 1 - 1 * d * star d - a * star a * 1 + a * d * star b +
      b * star a * star d - b * 1 * star b =
      1 - star a * a - star b * b - star d * d +
        (a * star b * d + star a * b * star d) := by ring
  rw [hlhs, ha, hb, hd, hre]
  push_cast
  ring

/-- A qutrit family `c : Fin 3 → H` is linearly independent iff its Gram determinant has positive
real part. -/
theorem linearIndependent_fin_three_iff_det_pos (c : Fin 3 → H) :
    LinearIndependent ℂ c ↔ 0 < RCLike.re (superpositionGramMatrix c).det := by
  set G := superpositionGramMatrix c
  set hG := isHermitian_superpositionGramMatrix c
  have hdet : RCLike.re G.det = ∏ k : Fin 3, hG.eigenvalues k := by
    have h1 : G.det = ((∏ k : Fin 3, hG.eigenvalues k : ℝ) : ℂ) := by
      rw [hG.det_eq_prod_eigenvalues, Complex.ofReal_prod]
      rfl
    rw [h1]
    exact Complex.ofReal_re _
  rw [← Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℂ) (v := c), ← superpositionGramMatrix_def,
    hG.posDef_iff_eigenvalues_pos, hdet]
  refine ⟨fun h ↦ Finset.prod_pos fun k _ ↦ h k, fun hpos k ↦ ?_⟩
  have hnn := (posSemidef_superpositionGramMatrix c).eigenvalues_nonneg k
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hprod0 : ∏ j : Fin 3, hG.eigenvalues j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) h0.symm
  linarith

/-- Necessary and sufficient determinant inequality for linear independence of three unit vectors.
-/
theorem linearIndependent_fin_three_iff_inner_ineq (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1) :
    LinearIndependent ℂ c ↔
      0 < 1 - ‖⟪c 0, c 1⟫_ℂ‖ ^ 2 - ‖⟪c 0, c 2⟫_ℂ‖ ^ 2 - ‖⟪c 1, c 2⟫_ℂ‖ ^ 2 +
        2 * (⟪c 0, c 1⟫_ℂ * star ⟪c 0, c 2⟫_ℂ * ⟪c 1, c 2⟫_ℂ).re := by
  rw [linearIndependent_fin_three_iff_det_pos, superpositionGramMatrix_fin_three_det c hc]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

/-- Determinant `1 - 3 s² + 2 s³` and linear-independence range `s ∈ (-1/2, 1)` for equal real
qutrit inner products. -/
theorem qutrit_equal_inner_det (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1) {s : ℝ}
    (hs : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ)) :
    (superpositionGramMatrix c).det = ((1 - 3 * s ^ 2 + 2 * s ^ 3 : ℝ) : ℂ) ∧
      (LinearIndependent ℂ c ↔ -1 / 2 < s ∧ s < 1) := by
  have h01 := hs 0 1 (by decide)
  have h02 := hs 0 2 (by decide)
  have h12 := hs 1 2 (by decide)
  have hdet : (superpositionGramMatrix c).det = ((1 - 3 * s ^ 2 + 2 * s ^ 3 : ℝ) : ℂ) := by
    rw [superpositionGramMatrix_fin_three_det c hc, h01, h02, h12, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    ring
  have hs_abs : |s| ≤ 1 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (c 0) (c 1)
    rw [h01, Complex.norm_real, Real.norm_eq_abs, hc 0, hc 1, mul_one] at hcs
    exact hcs
  have hiff : LinearIndependent ℂ c ↔ -1 / 2 < s ∧ s < 1 := by
    rw [linearIndependent_fin_three_iff_det_pos, hdet]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hfac : 1 - 3 * s ^ 2 + 2 * s ^ 3 = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    rw [hfac]
    constructor
    · intro hpos
      have hs_le : s ≤ 1 := (abs_le.mp hs_abs).2
      have hne1 : s ≠ 1 := fun h1 ↦ by subst h1; norm_num at hpos
      have hsq_pos : 0 < (1 - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne1))
      have h12s : 0 < 1 + 2 * s := by nlinarith
      exact ⟨by linarith, lt_of_le_of_ne hs_le hne1⟩
    · rintro ⟨hs_gt, hs_lt⟩
      exact mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
  exact ⟨hdet, hiff⟩

/-- Determinant `1 - 3 s² - 2 s³` and linear-independence range `s ∈ (-1, 1/2)` for the signed
qutrit inner-product setting `⟪c 0, c 1⟫ = -s`, `⟪c 0, c 2⟫ = ⟪c 1, c 2⟫ = s`. -/
theorem qutrit_signed_inner_det (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1) {s : ℝ}
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) :
    (superpositionGramMatrix c).det = ((1 - 3 * s ^ 2 - 2 * s ^ 3 : ℝ) : ℂ) ∧
      (LinearIndependent ℂ c ↔ -1 < s ∧ s < 1 / 2) := by
  have hdet : (superpositionGramMatrix c).det = ((1 - 3 * s ^ 2 - 2 * s ^ 3 : ℝ) : ℂ) := by
    rw [superpositionGramMatrix_fin_three_det c hc, h01, h02, h12, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.star_def, Complex.conj_ofReal, neg_mul, neg_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
    congr 1
    ring
  have hs_abs : |s| ≤ 1 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (c 0) (c 2)
    rw [h02, Complex.norm_real, Real.norm_eq_abs, hc 0, hc 2, mul_one] at hcs
    exact hcs
  have hiff : LinearIndependent ℂ c ↔ -1 < s ∧ s < 1 / 2 := by
    rw [linearIndependent_fin_three_iff_det_pos, hdet]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hfac : 1 - 3 * s ^ 2 - 2 * s ^ 3 = (1 + s) ^ 2 * (1 - 2 * s) := by ring
    rw [hfac]
    constructor
    · intro hpos
      have hs_ge : -1 ≤ s := (abs_le.mp hs_abs).1
      have hne1 : s ≠ -1 := fun h1 ↦ by subst h1; norm_num at hpos
      have hsq_pos : 0 < (1 + s) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hne1 (by linarith))
      have h12s : 0 < 1 - 2 * s := by nlinarith
      exact ⟨lt_of_le_of_ne hs_ge (Ne.symm hne1), by linarith⟩
    · rintro ⟨hs_gt, hs_lt⟩
      exact mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
  exact ⟨hdet, hiff⟩

end QutritDeterminant

/-! ### Equal and Signed Real Inner-Product Qutrit States -/

section QutritEqualAndSigned

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Candidate maximal qutrit vector `psi3Plus s` for equal real overlaps `s ∈ (-1/2, 0]`:
`(1 / √(3 * (1 + 2 * s))) • (1, 1, 1)`. -/
noncomputable def psi3Plus (s : ℝ) : Fin 3 → ℂ :=
  psiPlusD 3 s

theorem psi3Plus_def (s : ℝ) :
    psi3Plus s = psiPlusD 3 s := rfl

@[simp, grind =] theorem psi3Plus_apply (s : ℝ) (i : Fin 3) :
    psi3Plus s i = ((Real.sqrt (1 / (3 * (1 + 2 * s))) : ℝ) : ℂ) := by
  rw [psi3Plus_def, psiPlusD_apply]
  norm_num

/-- Dirac-ket expansion `ketVec c (psi3Plus s) = (1 / √(3 * (1 + 2 * s))) • (c 0 + c 1 + c 2)`. -/
theorem ketVec_psi3Plus (c : Fin 3 → H) (s : ℝ) :
    ketVec c (psi3Plus s) =
      ((Real.sqrt (1 / (3 * (1 + 2 * s))) : ℝ) : ℂ) • (c 0 + c 1 + c 2) := by
  rw [psi3Plus_def, ketVec_psiPlusD, Fin.sum_univ_three]
  norm_num [add_assoc]

/-- Candidate maximal qutrit vector `psi3Minus s` for signed real overlaps
`⟪c 0, c 1⟫ = -s`, `⟪c 0, c 2⟫ = ⟪c 1, c 2⟫ = s` with `s ∈ [0, 1/2)`:
`(1 / √(3 * (1 - 2 * s))) • (1, 1, -1)`. -/
noncomputable def psi3Minus (s : ℝ) : Fin 3 → ℂ :=
  equiangularPhaseMaximalVec 3 ![1, 1, -1] (-s)

theorem psi3Minus_def (s : ℝ) :
    psi3Minus s = equiangularPhaseMaximalVec 3 ![1, 1, -1] (-s) := rfl

@[simp, grind =] theorem psi3Minus_zero (s : ℝ) :
    psi3Minus s 0 = ((Real.sqrt (1 / (3 * (1 - 2 * s))) : ℝ) : ℂ) := by
  simp only [psi3Minus, equiangularPhaseMaximalVec_apply, Matrix.cons_val_zero, mul_one]
  norm_num [sub_eq_add_neg]

@[simp, grind =] theorem psi3Minus_one (s : ℝ) :
    psi3Minus s 1 = ((Real.sqrt (1 / (3 * (1 - 2 * s))) : ℝ) : ℂ) := by
  simp only [psi3Minus, equiangularPhaseMaximalVec_apply, Matrix.cons_val_one]
  norm_num [sub_eq_add_neg]

@[simp, grind =] theorem psi3Minus_two (s : ℝ) :
    psi3Minus s 2 = -((Real.sqrt (1 / (3 * (1 - 2 * s))) : ℝ) : ℂ) := by
  simp only [psi3Minus, equiangularPhaseMaximalVec_apply, Matrix.cons_val_two, Fin.isValue,
    mul_neg]
  norm_num [sub_eq_add_neg]

/-- Dirac-ket expansion `ketVec c (psi3Minus s) = (1 / √(3 * (1 - 2 * s))) • (c 0 + c 1 - c 2)`.
-/
theorem ketVec_psi3Minus (c : Fin 3 → H) (s : ℝ) :
    ketVec c (psi3Minus s) =
      ((Real.sqrt (1 / (3 * (1 - 2 * s))) : ℝ) : ℂ) • (c 0 + c 1 - c 2) := by
  rw [ketVec_def, Fin.sum_univ_three, psi3Minus_zero, psi3Minus_one, psi3Minus_two]
  module

private lemma minEigenvalue_of_quad_ge_and_rayleigh {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) {lam : ℝ}
    (hquad : ∀ v : Fin 3 → ℂ, lam * (∑ i : Fin 3, ‖v i‖ ^ 2) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v)))
    {x : Fin 3 → ℂ} (hx : x ≠ 0) (hx_eig : A *ᵥ x = (lam : ℂ) • x) :
    hA.minEigenvalue = lam := by
  have hle : hA.minEigenvalue ≤ lam := by
    have hray := minEigenvalue_le_rayleighQuotient hA hx
    rw [rayleighQuotient_def, hx_eig, dotProduct_smul, smul_eq_mul] at hray
    have hdot : star x ⬝ᵥ x = ((∑ i : Fin 3, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_sum]
    have hx_pos : 0 < ∑ i : Fin 3, ‖x i‖ ^ 2 := by
      by_contra hle0
      push Not at hle0
      exact hx (funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
          (le_antisymm hle0 (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i))))
    rw [hdot, ← Complex.ofReal_mul] at hray
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hray
    rwa [mul_div_cancel_right₀ _ hx_pos.ne'] at hray
  have hge : lam ≤ hA.minEigenvalue := by
    obtain ⟨k, hk⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    let v : Fin 3 → ℂ := hA.eigenvectorBasis k
    have hv_norm : ∑ i : Fin 3, ‖v i‖ ^ 2 = 1 := by
      have h1 : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h1
    have hv_eig : A *ᵥ v = (hA.minEigenvalue : ℂ) • v := by
      dsimp [v]; rw [← hk]; exact hA.mulVec_eigenvectorBasis k
    have hq := hquad v
    rw [hv_eig, dotProduct_smul, smul_eq_mul] at hq
    have hdot : star v ⬝ᵥ v = 1 := by
      simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum,
        hv_norm, Complex.ofReal_one]
    rw [hdot, mul_one, hv_norm, mul_one] at hq
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hq
  exact le_antisymm hle hge

private lemma star_dotProduct_equiangular_fin_three {u : Fin 3 → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    (r : ℝ) (v : Fin 3 → ℂ) :
    star v ⬝ᵥ (equiangularPhaseGram u r *ᵥ v) =
      ((1 - r : ℝ) : ℂ) * ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 : ℝ) : ℂ) +
        (r : ℂ) * ((‖star (v 0) * u 0 + star (v 1) * u 1 + star (v 2) * u 2‖ ^ 2 : ℝ) : ℂ) := by
  have hs : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = star z * z := fun z ↦ by
    rw [← Complex.ofReal_pow, star_mul_self_eq_ofReal_norm_sq]
  have hu_sq : ∀ i : Fin 3, u i * star (u i) = 1 := fun i ↦ by
    rw [mul_comm, star_mul_self_eq_ofReal_norm_sq, hu i, one_pow, Complex.ofReal_one]
  have h0 := hu_sq 0
  have h1 := hu_sq 1
  have h2 := hu_sq 2
  push_cast
  rw [hs (v 0), hs (v 1), hs (v 2), hs (star (v 0) * u 0 + star (v 1) * u 1 + star (v 2) * u 2)]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, equiangularPhaseGram_apply,
    Pi.star_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, star_add, star_mul, star_star]
  linear_combination
    (-(r : ℂ) * star (v 0) * v 0) * h0 + (-(r : ℂ) * star (v 1) * v 1) * h1 +
      (-(r : ℂ) * star (v 2) * v 2) * h2

/-- Complete Gram eigensystem (`1 - s` on `![1, 0, -1]` and `![1, -1, 0]`, `1 + 2 * s` on
`![1, 1, 1]`, and minimum eigenvalue across `(-1/2, 0]` and `[0, 1)`) for equal real qutrit inner
products `⟪c i, c j⟫ = s`. -/
theorem qutrit_equal_inner_eigensystem (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1) {s : ℝ}
    (hs_inner : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ)) :
    let G := superpositionGramMatrix c
    G *ᵥ ![1, 0, -1] = ((1 - s : ℝ) : ℂ) • ![1, 0, -1] ∧
      G *ᵥ ![1, -1, 0] = ((1 - s : ℝ) : ℂ) • ![1, -1, 0] ∧
      G *ᵥ ![1, 1, 1] = ((1 + 2 * s : ℝ) : ℂ) • ![1, 1, 1] ∧
      ((-1 / 2 < s ∧ s ≤ 0) → (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + 2 * s) ∧
      ((0 ≤ s ∧ s < 1) → (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - s) := by
  dsimp only
  set G := superpositionGramMatrix c
  have hgram : G = equiangularPhaseGram (fun _ ↦ 1) s := by
    ext i j
    change superpositionGramMatrix c i j = equiangularPhaseGram (fun _ ↦ 1) s i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    split_ifs with hij
    · subst hij; simp [inner_self_eq_norm_sq_to_K, hc]
    · simp [hs_inner i j hij]
  have he1 : G *ᵥ ![1, 0, -1] = ((1 - s : ℝ) : ℂ) • ![1, 0, -1] := by
    ext i
    fin_cases i <;>
      simp [G, hgram, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have he2 : G *ᵥ ![1, -1, 0] = ((1 - s : ℝ) : ℂ) • ![1, -1, 0] := by
    ext i
    fin_cases i <;>
      simp [G, hgram, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have he3 : G *ᵥ ![1, 1, 1] = ((1 + 2 * s : ℝ) : ℂ) • ![1, 1, 1] := by
    ext i
    fin_cases i <;>
      simp [G, hgram, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  refine ⟨he1, he2, he3, fun ⟨_, hs_le⟩ ↦ ?_, fun ⟨hs_ge, _⟩ ↦ ?_⟩
  · rw [(isHermitian_superpositionGramMatrix c).minEigenvalue_congr hgram
      (equiangularPhaseGram_isHermitian _ s),
      equiangularPhaseGram_minEigenvalue (fun _ ↦ norm_one) hs_le]
    ring
  · refine minEigenvalue_of_quad_ge_and_rayleigh (isHermitian_superpositionGramMatrix c)
      (fun v ↦ ?_) (fun h0 ↦ by simpa using congrFun h0 0) he1
    have hmat := star_dotProduct_equiangular_fin_three (u := fun _ ↦ (1 : ℂ))
      (fun _ ↦ norm_one) s v
    rw [← hgram] at hmat
    have hsum_norm : ‖star (v 0) * 1 + star (v 1) * 1 + star (v 2) * 1‖ = ‖v 0 + v 1 + v 2‖ := by
      simp only [mul_one, ← star_add, norm_star]
    rw [hsum_norm, ← Fin.sum_univ_three (fun i ↦ ‖v i‖ ^ 2), ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add] at hmat
    rw [hmat]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    nlinarith [sq_nonneg ‖v 0 + v 1 + v 2‖]

/-- Maximality of `psi3Plus s` for equal real qutrit inner products `s ∈ (-1/2, 0]`. -/
theorem qutrit_equal_inner_maximal [FiniteDimensional ℂ H] (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_gt : -1 / 2 < s) (hs_le : s ≤ 0)
    (hs_inner : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + 2 * s ∧
      superpositionGramMatrix c *ᵥ psi3Plus s =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • psi3Plus s ∧
      (∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) (psi3Plus s) i = 1 / 3) ∧
      IsUniformProtocolMaximal c (psi3Plus s) ∧
      IsMaximalSuperpositionState c (psi3Plus s) ∧
      IsMixedMaximalSuperpositionState c (psi3Plus s) := by
  have hr_gt : 1 / (1 - ((3 : ℕ) : ℝ)) < s := by linarith
  obtain ⟨hmin, heig, hmaj, humax, hpmax, hmmax⟩ :=
    proposition3_d_dim_maximal_state (by norm_num : 2 ≤ 3) c hc hc_span hr_gt hs_le hs_inner
  refine ⟨by norm_num at hmin; exact hmin, heig, fun i ↦ by
    simpa only [psi3Plus_def, Nat.cast_ofNat] using hmaj i, humax, hpmax, hmmax⟩

/-- Complete Gram eigensystem (with linearly independent `1 + s` eigenvectors `![1, 0, 1]` and
`![1, -1, 0]`, `1 - 2 * s` eigenvector `![1, 1, -1]`, and minimum eigenvalue across `[0, 1/2)`
and `(-1, 0]`) for the signed qutrit inner-product setting `⟪c 0, c 1⟫ = -s`,
`⟪c 0, c 2⟫ = ⟪c 1, c 2⟫ = s`. -/
theorem qutrit_signed_inner_eigensystem (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1) {s : ℝ}
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) :
    let G := superpositionGramMatrix c
    G *ᵥ ![1, 0, 1] = ((1 + s : ℝ) : ℂ) • ![1, 0, 1] ∧
      G *ᵥ ![1, -1, 0] = ((1 + s : ℝ) : ℂ) • ![1, -1, 0] ∧
      G *ᵥ ![1, 1, -1] = ((1 - 2 * s : ℝ) : ℂ) • ![1, 1, -1] ∧
      ((0 ≤ s ∧ s < 1 / 2) → (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - 2 * s) ∧
      ((-1 < s ∧ s ≤ 0) → (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + s) := by
  dsimp only
  set G := superpositionGramMatrix c
  let u : Fin 3 → ℂ := ![1, 1, -1]
  have hu : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ by fin_cases i <;> simp [u]
  have h10 : ⟪c 1, c 0⟫_ℂ = -(s : ℂ) := by rw [← inner_conj_symm, h01]; simp
  have h20 : ⟪c 2, c 0⟫_ℂ = (s : ℂ) := by rw [← inner_conj_symm, h02]; simp
  have h21 : ⟪c 2, c 1⟫_ℂ = (s : ℂ) := by rw [← inner_conj_symm, h12]; simp
  have hgram : G = equiangularPhaseGram u (-s) := by
    ext i j
    change superpositionGramMatrix c i j = equiangularPhaseGram u (-s) i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    fin_cases i <;> fin_cases j <;>
      simp [u, inner_self_eq_norm_sq_to_K, hc, h01, h02, h12, h10, h20, h21]
  have he1 : G *ᵥ ![1, 0, 1] = ((1 + s : ℝ) : ℂ) • ![1, 0, 1] := by
    ext i
    fin_cases i <;>
      simp [G, hgram, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have he2 : G *ᵥ ![1, -1, 0] = ((1 + s : ℝ) : ℂ) • ![1, -1, 0] := by
    ext i
    fin_cases i <;>
      simp [G, hgram, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have he3 : G *ᵥ ![1, 1, -1] = ((1 - 2 * s : ℝ) : ℂ) • ![1, 1, -1] := by
    ext i
    fin_cases i <;>
      simp [G, hgram, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  refine ⟨he1, he2, he3, fun ⟨hs_ge, _⟩ ↦ ?_, fun ⟨_, hs_le⟩ ↦ ?_⟩
  · rw [(isHermitian_superpositionGramMatrix c).minEigenvalue_congr hgram
      (equiangularPhaseGram_isHermitian u (-s)),
      equiangularPhaseGram_minEigenvalue hu (neg_nonpos.mpr hs_ge)]
    ring
  · refine minEigenvalue_of_quad_ge_and_rayleigh (isHermitian_superpositionGramMatrix c)
      (fun v ↦ ?_) (fun h0 ↦ by simpa using congrFun h0 0) he1
    have hmat := star_dotProduct_equiangular_fin_three hu (-s) v
    rw [← hgram] at hmat
    have hu0 : u 0 = 1 := rfl
    have hu1 : u 1 = 1 := rfl
    have hu2 : u 2 = -1 := rfl
    have hsum_norm : ‖star (v 0) * u 0 + star (v 1) * u 1 + star (v 2) * u 2‖ =
        ‖v 0 + v 1 - v 2‖ := by
      rw [hu0, hu1, hu2, mul_one, mul_one, mul_neg_one, ← sub_eq_add_neg, ← star_add, ← star_sub,
        norm_star]
    rw [hsum_norm, ← Fin.sum_univ_three (fun i ↦ ‖v i‖ ^ 2), sub_neg_eq_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add] at hmat
    rw [hmat]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    nlinarith [sq_nonneg ‖v 0 + v 1 - v 2‖]

/-- Maximality of `psi3Minus s` for signed real qutrit overlaps `⟪c 0, c 1⟫ = -s`,
`⟪c 0, c 2⟫ = ⟪c 1, c 2⟫ = s` with `s ∈ [0, 1/2)`. -/
theorem qutrit_signed_inner_maximal [FiniteDimensional ℂ H] (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - 2 * s ∧
      superpositionGramMatrix c *ᵥ psi3Minus s =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • psi3Minus s ∧
      (∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) (psi3Minus s) i = 1 / 3) ∧
      IsUniformProtocolMaximal c (psi3Minus s) ∧
      IsMaximalSuperpositionState c (psi3Minus s) ∧
      IsMixedMaximalSuperpositionState c (psi3Minus s) := by
  let u : Fin 3 → ℂ := ![1, 1, -1]
  have hu : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ by fin_cases i <;> simp [u]
  have h10 : ⟪c 1, c 0⟫_ℂ = -(s : ℂ) := by rw [← inner_conj_symm, h01]; simp
  have h20 : ⟪c 2, c 0⟫_ℂ = (s : ℂ) := by rw [← inner_conj_symm, h02]; simp
  have h21 : ⟪c 2, c 1⟫_ℂ = (s : ℂ) := by rw [← inner_conj_symm, h12]; simp
  have hgram : superpositionGramMatrix c = equiangularPhaseGram u (-s) := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    fin_cases i <;> fin_cases j <;>
      simp [u, inner_self_eq_norm_sq_to_K, hc, h01, h02, h12, h10, h20, h21]
  have hr_gt : 1 / (1 - (3 : ℝ)) < -s := by linarith
  have hr_le : -s ≤ 0 := neg_nonpos.mpr hs_ge
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - 2 * s :=
    (qutrit_signed_inner_eigensystem c hc h01 h02 h12).2.2.2.1 ⟨hs_ge, hs_lt⟩
  obtain ⟨heig, hmaj, humax, hpmax, hmmax⟩ :=
    equiangular_phase_maximal_state (by norm_num : 2 ≤ 3) c hc hc_span hu hr_gt hr_le hgram
  refine ⟨hmin, heig, fun i ↦ ?_, humax, hpmax, hmmax⟩
  change majorizationVec (superpositionGramMatrix c) (equiangularPhaseMaximalVec 3 u (-s)) i = 1 / 3
  simpa only [Nat.cast_ofNat] using hmaj i

end QutritEqualAndSigned

/-! ### Qutrit $l_1$-Norm Optimality and $s = 0$ Orthonormal Limit -/

section QutritFigure3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Exact $l_1$-norm `2 / (1 + 2 * s)` of `psi3Plus s` for equal real overlaps `s ∈ (-1/2, 0]`. -/
theorem l1Superposition_psi3Plus (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : -1 / 2 < s) (hs_le : s ≤ 0)
    (hs_inner : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ)) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psi3Plus s)) (ketVec c (psi3Plus s)) :
          H →ₗ[ℂ] H) =
      2 / (1 + 2 * s) := by
  obtain ⟨hmin, heig, hmaj, _⟩ :=
    qutrit_equal_inner_maximal c hc hc_span hs_gt hs_le hs_inner
  rw [l1Superposition_rankOne_eq_of_prop1 c hc_li hc_span heig (fun i ↦ by simpa using hmaj i),
    hmin]
  norm_num

/-- Exact $l_1$-norm `2 / (1 - 2 * s)` of `psi3Minus s` for signed real overlaps `s ∈ [0, 1/2)`. -/
theorem l1Superposition_psi3Minus (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psi3Minus s)) (ketVec c (psi3Minus s)) :
          H →ₗ[ℂ] H) =
      2 / (1 - 2 * s) := by
  obtain ⟨hmin, heig, hmaj, _⟩ :=
    qutrit_signed_inner_maximal c hc hc_span hs_ge hs_lt h01 h02 h12
  rw [l1Superposition_rankOne_eq_of_prop1 c hc_li hc_span heig (fun i ↦ by simpa using hmaj i),
    hmin]
  norm_num

private lemma three_mul_sum_norm_sq_sub_norm_sum_sq (a b c : ℂ) :
    3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) - ‖a + b + c‖ ^ 2 =
      ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 := by
  have hs : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = star z * z := fun z ↦ by
    rw [← Complex.ofReal_pow, star_mul_self_eq_ofReal_norm_sq]
  apply Complex.ofReal_injective
  push_cast
  rw [hs a, hs b, hs c, hs (a + b + c), hs (a - b), hs (a - c), hs (b - c)]
  simp only [star_add, star_sub]
  ring

private lemma three_mul_sum_sq_sub_sum_sq (a b c : ℝ) :
    3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 =
      (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 := by ring

private lemma equiangular_fin_three_l1_eq_cases {r : ℝ} (hr_gt : -1 / 2 < r) (hr_le : r ≤ 0)
    (x y z : ℂ)
    (hquad : (1 - r) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) + r * ‖x + y + z‖ ^ 2 = 1)
    (hl1 : (‖x‖ + ‖y‖ + ‖z‖) ^ 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) = 2 / (1 + 2 * r)) :
    (‖x‖ = ‖y‖ ∧ ‖x‖ = ‖z‖) ∧ (r < 0 → x = y ∧ x = z) := by
  have h12r_pos : 0 < 1 + 2 * r := by linarith only [hr_gt]
  have hdiff_c := three_mul_sum_norm_sq_sub_norm_sum_sq x y z
  have hsum_rel : (1 + 2 * r) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) -
      r * (‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) = 1 := by
    calc
      (1 + 2 * r) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) -
          r * (‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) =
        (1 - r) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) + r * ‖x + y + z‖ ^ 2 := by
          rw [← hdiff_c]; ring
      _ = 1 := hquad
  have hneg_term : 0 ≤ -r * (‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) :=
    mul_nonneg (neg_nonneg.mpr hr_le) (by positivity)
  have hle1 : (1 + 2 * r) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ 1 := by
    linarith only [hsum_rel, hneg_term]
  have hsum_le : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ 1 / (1 + 2 * r) :=
    (le_div_iff₀' h12r_pos).mpr hle1
  have hcs_diff : (‖x‖ - ‖y‖) ^ 2 + (‖x‖ - ‖z‖) ^ 2 + (‖y‖ - ‖z‖) ^ 2 =
      3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) - (‖x‖ + ‖y‖ + ‖z‖) ^ 2 :=
    (three_mul_sum_sq_sub_sum_sq _ _ _).symm
  have h2_div : 2 / (1 + 2 * r) = 2 * (1 / (1 + 2 * r)) := by ring
  have hcs_nonneg : 0 ≤ (‖x‖ - ‖y‖) ^ 2 + (‖x‖ - ‖z‖) ^ 2 + (‖y‖ - ‖z‖) ^ 2 := by positivity
  have hsum_eq : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 = 1 / (1 + 2 * r) := by
    linarith only [hl1, h2_div, hsum_le, hcs_diff, hcs_nonneg]
  have hcs_zero : (‖x‖ - ‖y‖) ^ 2 + (‖x‖ - ‖z‖) ^ 2 + (‖y‖ - ‖z‖) ^ 2 = 0 := by
    linarith only [hl1, h2_div, hsum_eq, hcs_diff]
  have hxy_n : ‖x‖ = ‖y‖ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith only [hcs_zero, sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]) (sq_nonneg _)))
  have hxz_n : ‖x‖ = ‖z‖ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith only [hcs_zero, sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖)]) (sq_nonneg _)))
  refine ⟨⟨hxy_n, hxz_n⟩, fun hr_neg ↦ ?_⟩
  have h12r_mul : (1 + 2 * r) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) = 1 := by
    rw [hsum_eq]; field_simp
  have hmul_zero : (-r) * (‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) = 0 := by
    linarith only [hsum_rel, h12r_mul]
  have hsum_sq0 : ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hmul_zero).resolve_left (by linarith only [hr_neg])
  have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith only [hsum_sq0, sq_nonneg (‖x - z‖), sq_nonneg (‖y - z‖)]) (sq_nonneg _))))
  have hxz : x = z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith only [hsum_sq0, sq_nonneg (‖x - y‖), sq_nonneg (‖y - z‖)]) (sq_nonneg _))))
  exact ⟨hxy, hxz⟩

/-- Qutrit $l_1$-norm optimality for `s ∈ (-1/2, 0]`: every normalized qutrit state `ketVec c φ`
satisfies `l1Superposition |φ⟩⟨φ| ≤ l1Superposition |Ψ₃⁺⟩⟨Ψ₃⁺| = 2 / (1 + 2 * s)`, with strict
inequality whenever `s < 0` and `φ` is not a global phase multiple of `psi3Plus s` (or when
coordinate moduli are not all equal). -/
theorem l1Superposition_psi3Plus_le (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : -1 / 2 < s) (hs_le : s ≤ 0)
    (hs_inner : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ))
    {φ : Fin 3 → ℂ} (hφ : ‖ketVec c φ‖ = 1) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤
      l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psi3Plus s)) (ketVec c (psi3Plus s)) :
          H →ₗ[ℂ] H) ∧
      ((s < 0 ∧ ¬ ∃ α : ℂ, φ = α • psi3Plus s) ∨ (∃ i j : Fin 3, ‖φ i‖ ≠ ‖φ j‖) →
        l1Superposition c hc_li hc_span
            (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) <
          l1Superposition c hc_li hc_span
            (InnerProductSpace.rankOne ℂ (ketVec c (psi3Plus s)) (ketVec c (psi3Plus s)) :
              H →ₗ[ℂ] H)) := by
  have hval := l1Superposition_psi3Plus c hc hc_li hc_span hs_gt hs_le hs_inner
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + 2 * s :=
    (qutrit_equal_inner_eigensystem c hc hs_inner).2.2.2.1 ⟨hs_gt, hs_le⟩
  have hle : l1Superposition c hc_li hc_span
      (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤ 2 / (1 + 2 * s) := by
    have hb := l1Superposition_rankOne_le c hc_li hc_span hφ
    rw [hmin] at hb
    norm_num at hb
    exact hb
  refine ⟨hval ▸ hle, fun hcond ↦ ?_⟩
  rw [hval]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [l1Superposition_rankOne_eq_sq_sub, Fin.sum_univ_three, Fin.sum_univ_three] at heq
  have hgram : superpositionGramMatrix c = equiangularPhaseGram (fun _ ↦ 1) s := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    split_ifs with hij
    · subst hij; simp [inner_self_eq_norm_sq_to_K, hc]
    · simp [hs_inner i j hij]
  have hquad_re : (1 - s) * (‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 + ‖φ 2‖ ^ 2) +
      s * ‖φ 0 + φ 1 + φ 2‖ ^ 2 = 1 := by
    have hmat := star_dotProduct_equiangular_fin_three (u := fun _ ↦ (1 : ℂ))
      (fun _ ↦ norm_one) s φ
    rw [← hgram, (norm_ketVec_eq_one_iff c φ).mp hφ] at hmat
    have hsum_norm : ‖star (φ 0) * 1 + star (φ 1) * 1 + star (φ 2) * 1‖ = ‖φ 0 + φ 1 + φ 2‖ := by
      simp only [mul_one, ← star_add, norm_star]
    rw [hsum_norm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add] at hmat
    exact Complex.ofReal_injective hmat.symm
  obtain ⟨⟨h01_n, h02_n⟩, hstrict⟩ :=
    equiangular_fin_three_l1_eq_cases hs_gt hs_le (φ 0) (φ 1) (φ 2) hquad_re heq
  rcases hcond with ⟨hs_neg, hnot_smul⟩ | ⟨i, j, hij⟩
  · obtain ⟨hφ01, hφ02⟩ := hstrict hs_neg
    have h12s_pos : 0 < 1 + 2 * s := by linarith only [hs_gt]
    set c₀ : ℝ := Real.sqrt (1 / (3 * (1 + 2 * s)))
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos (by norm_num) h12s_pos))
    refine hnot_smul ⟨φ 0 / (c₀ : ℂ), ?_⟩
    ext k
    fin_cases k
    · change φ 0 = (φ 0 / (c₀ : ℂ)) * psi3Plus s 0
      rw [psi3Plus_apply, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne')]
    · change φ 1 = (φ 0 / (c₀ : ℂ)) * psi3Plus s 1
      rw [psi3Plus_apply, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne'), hφ01]
    · change φ 2 = (φ 0 / (c₀ : ℂ)) * psi3Plus s 2
      rw [psi3Plus_apply, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne'), hφ02]
  · have h_all : ∀ k : Fin 3, ‖φ k‖ = ‖φ 0‖ := fun k ↦ by
      fin_cases k
      · rfl
      · exact h01_n.symm
      · exact h02_n.symm
    exact hij (by rw [h_all i, h_all j])

/-- Qutrit $l_1$-norm optimality for `s ∈ [0, 1/2)`: every normalized qutrit state `ketVec c φ`
satisfies `l1Superposition |φ⟩⟨φ| ≤ l1Superposition |Ψ₃⁻⟩⟨Ψ₃⁻| = 2 / (1 - 2 * s)`, with strict
inequality whenever `0 < s` and `φ` is not a global phase multiple of `psi3Minus s` (or when
coordinate moduli are not all equal). -/
theorem l1Superposition_psi3Minus_le (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) {φ : Fin 3 → ℂ} (hφ : ‖ketVec c φ‖ = 1) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤
      l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psi3Minus s)) (ketVec c (psi3Minus s)) :
          H →ₗ[ℂ] H) ∧
      ((0 < s ∧ ¬ ∃ α : ℂ, φ = α • psi3Minus s) ∨ (∃ i j : Fin 3, ‖φ i‖ ≠ ‖φ j‖) →
        l1Superposition c hc_li hc_span
            (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) <
          l1Superposition c hc_li hc_span
            (InnerProductSpace.rankOne ℂ (ketVec c (psi3Minus s)) (ketVec c (psi3Minus s)) :
              H →ₗ[ℂ] H)) := by
  have hval := l1Superposition_psi3Minus c hc hc_li hc_span hs_ge hs_lt h01 h02 h12
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - 2 * s :=
    (qutrit_signed_inner_eigensystem c hc h01 h02 h12).2.2.2.1 ⟨hs_ge, hs_lt⟩
  have hle : l1Superposition c hc_li hc_span
      (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤ 2 / (1 - 2 * s) := by
    have hb := l1Superposition_rankOne_le c hc_li hc_span hφ
    rw [hmin] at hb
    norm_num at hb
    exact hb
  refine ⟨hval ▸ hle, fun hcond ↦ ?_⟩
  rw [hval]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [l1Superposition_rankOne_eq_sq_sub, Fin.sum_univ_three, Fin.sum_univ_three] at heq
  have h10 : ⟪c 1, c 0⟫_ℂ = -(s : ℂ) := by rw [← inner_conj_symm, h01]; simp
  have h20 : ⟪c 2, c 0⟫_ℂ = (s : ℂ) := by rw [← inner_conj_symm, h02]; simp
  have h21 : ⟪c 2, c 1⟫_ℂ = (s : ℂ) := by rw [← inner_conj_symm, h12]; simp
  let u : Fin 3 → ℂ := ![1, 1, -1]
  have hu : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ by fin_cases i <;> simp [u]
  have hgram : superpositionGramMatrix c = equiangularPhaseGram u (-s) := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    fin_cases i <;> fin_cases j <;>
      simp [u, inner_self_eq_norm_sq_to_K, hc, h01, h02, h12, h10, h20, h21]
  have hquad_re : (1 - (-s)) * (‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 + ‖-φ 2‖ ^ 2) +
      (-s) * ‖φ 0 + φ 1 + (-φ 2)‖ ^ 2 = 1 := by
    have hmat := star_dotProduct_equiangular_fin_three hu (-s) φ
    rw [← hgram, (norm_ketVec_eq_one_iff c φ).mp hφ] at hmat
    have hu0 : u 0 = 1 := rfl
    have hu1 : u 1 = 1 := rfl
    have hu2 : u 2 = -1 := rfl
    have hsum_norm : ‖star (φ 0) * u 0 + star (φ 1) * u 1 + star (φ 2) * u 2‖ =
        ‖φ 0 + φ 1 + (-φ 2)‖ := by
      rw [hu0, hu1, hu2, mul_one, mul_one, mul_neg_one, ← star_neg, ← star_add, ← star_add,
        norm_star]
    rw [hsum_norm, ← norm_neg (φ 2), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add] at hmat
    exact Complex.ofReal_injective hmat.symm
  have hl1 : (‖φ 0‖ + ‖φ 1‖ + ‖-φ 2‖) ^ 2 - (‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 + ‖-φ 2‖ ^ 2) =
      2 / (1 + 2 * (-s)) := by
    rw [norm_neg]; convert heq using 2; ring
  obtain ⟨⟨h01_n, h02_n⟩, hstrict⟩ :=
    equiangular_fin_three_l1_eq_cases (by linarith) (neg_nonpos.mpr hs_ge) (φ 0) (φ 1) (-φ 2)
      hquad_re hl1
  rcases hcond with ⟨hs_pos, hnot_smul⟩ | ⟨i, j, hij⟩
  · obtain ⟨hφ01, hφ02⟩ := hstrict (neg_lt_zero.mpr hs_pos)
    have h12s_pos : 0 < 1 - 2 * s := by linarith only [hs_lt]
    set c₀ : ℝ := Real.sqrt (1 / (3 * (1 - 2 * s)))
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos (by norm_num) h12s_pos))
    refine hnot_smul ⟨φ 0 / (c₀ : ℂ), ?_⟩
    ext k
    fin_cases k
    · change φ 0 = (φ 0 / (c₀ : ℂ)) * psi3Minus s 0
      rw [psi3Minus_zero, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne')]
    · change φ 1 = (φ 0 / (c₀ : ℂ)) * psi3Minus s 1
      rw [psi3Minus_one, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne'), hφ01]
    · change φ 2 = (φ 0 / (c₀ : ℂ)) * psi3Minus s 2
      rw [psi3Minus_two, mul_neg, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne'),
        hφ02, neg_neg]
  · have h_all : ∀ k : Fin 3, ‖φ k‖ = ‖φ 0‖ := fun k ↦ by
      fin_cases k
      · rfl
      · exact h01_n.symm
      · change ‖φ 2‖ = ‖φ 0‖
        rw [← norm_neg (φ 2)]
        exact h02_n.symm
    exact hij (by rw [h_all i, h_all j])

/-- Orthonormal limit unitary equivalence (`s = 0`): for an orthonormal qutrit basis
`c : Fin 3 → H`, the incoherent diagonal phase-flip unitary `Z = |c₀⟩⟨c₀| + |c₁⟩⟨c₁| - |c₂⟩⟨c₂|`
maps `ketVec c (psi3Plus 0)` and `ketVec c (psi3Minus 0)` to one another. -/
theorem psi3Plus_zero_unitary_equiv_psi3Minus_zero (c : Fin 3 → H) (hc_ortho : Orthonormal ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) :
    ∃ Z : H →ₗ[ℂ] H,
      LinearMap.adjoint Z * Z = 1 ∧
      Z * LinearMap.adjoint Z = 1 ∧
      IsSuperpositionFreeKrausOp c Z ∧
      Z (ketVec c (psi3Plus 0)) = ketVec c (psi3Minus 0) ∧
      Z (ketVec c (psi3Minus 0)) = ketVec c (psi3Plus 0) := by
  let Z : H →ₗ[ℂ] H :=
    (InnerProductSpace.rankOne ℂ (c 0) (c 0) : H →ₗ[ℂ] H) +
      (InnerProductSpace.rankOne ℂ (c 1) (c 1) : H →ₗ[ℂ] H) -
      (InnerProductSpace.rankOne ℂ (c 2) (c 2) : H →ₗ[ℂ] H)
  have h01 : ⟪c 0, c 1⟫_ℂ = 0 := hc_ortho.2 (by decide : (0 : Fin 3) ≠ 1)
  have h02 : ⟪c 0, c 2⟫_ℂ = 0 := hc_ortho.2 (by decide : (0 : Fin 3) ≠ 2)
  have h10 : ⟪c 1, c 0⟫_ℂ = 0 := hc_ortho.2 (by decide : (1 : Fin 3) ≠ 0)
  have h12 : ⟪c 1, c 2⟫_ℂ = 0 := hc_ortho.2 (by decide : (1 : Fin 3) ≠ 2)
  have h20 : ⟪c 2, c 0⟫_ℂ = 0 := hc_ortho.2 (by decide : (2 : Fin 3) ≠ 0)
  have h21 : ⟪c 2, c 1⟫_ℂ = 0 := hc_ortho.2 (by decide : (2 : Fin 3) ≠ 1)
  have hZc0 : Z (c 0) = c 0 := by simp [Z, hc_ortho.1, h10, h20]
  have hZc1 : Z (c 1) = c 1 := by simp [Z, hc_ortho.1, h01, h21]
  have hZc2 : Z (c 2) = -(c 2) := by simp [Z, hc_ortho.1, h02, h12]
  have hZadj : LinearMap.adjoint Z = Z := by
    have hadj_r : ∀ x : H, LinearMap.adjoint (InnerProductSpace.rankOne ℂ x x : H →ₗ[ℂ] H) =
        (InnerProductSpace.rankOne ℂ x x : H →ₗ[ℂ] H) := fun x ↦ by
      symm
      refine (LinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_
      simp [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
    dsimp [Z]
    rw [map_sub, map_add, hadj_r, hadj_r, hadj_r]
  have hZZ : Z * Z = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    induction (hc_span ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range c))
      using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        fin_cases i
        · simp [hZc0]
        · simp [hZc1]
        · simp [hZc2]
    | zero => simp
    | add u v _ _ hu hv => simp [map_add, hu, hv]
    | smul a u _ hu => simp [map_smul, hu]
  have hfree : IsSuperpositionFreeKrausOp c Z := by
    refine ⟨id, ![1, 1, -1], fun j ↦ ?_⟩
    fin_cases j
    · simp [hZc0]
    · simp [hZc1]
    · simp [hZc2]
  refine ⟨Z, ?_, ?_, hfree, ?_, ?_⟩
  · rwa [hZadj]
  · rwa [hZadj]
  · rw [ketVec_psi3Plus, ketVec_psi3Minus, map_smul, map_add, map_add, hZc0, hZc1, hZc2,
      ← sub_eq_add_neg]
    norm_num
  · rw [ketVec_psi3Minus, ketVec_psi3Plus, map_smul, map_sub, map_add, hZc0, hZc1, hZc2,
      sub_neg_eq_add]
    norm_num

end QutritFigure3

/-! ### Nine-Family Qutrit Golden Units and Complex Conjugate Setting -/

section QutritTable1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma qutrit_table1_gram {c : Fin 3 → H} (hc : ∀ i, ‖c i‖ = 1)
    {u : Fin 3 → ℂ} {r : ℝ}
    (h01 : ⟪c 0, c 1⟫_ℂ = (r : ℂ) * u 0 * star (u 1))
    (h02 : ⟪c 0, c 2⟫_ℂ = (r : ℂ) * u 0 * star (u 2))
    (h12 : ⟪c 1, c 2⟫_ℂ = (r : ℂ) * u 1 * star (u 2)) :
    superpositionGramMatrix c = equiangularPhaseGram u r := by
  have h10 : ⟪c 1, c 0⟫_ℂ = (r : ℂ) * u 1 * star (u 0) := by
    rw [← inner_conj_symm, h01, map_mul, map_mul, Complex.conj_ofReal]
    change (r : ℂ) * star (u 0) * star (star (u 1)) = _
    rw [star_star]
    ring
  have h20 : ⟪c 2, c 0⟫_ℂ = (r : ℂ) * u 2 * star (u 0) := by
    rw [← inner_conj_symm, h02, map_mul, map_mul, Complex.conj_ofReal]
    change (r : ℂ) * star (u 0) * star (star (u 2)) = _
    rw [star_star]
    ring
  have h21 : ⟪c 2, c 1⟫_ℂ = (r : ℂ) * u 2 * star (u 1) := by
    rw [← inner_conj_symm, h12, map_mul, map_mul, Complex.conj_ofReal]
    change (r : ℂ) * star (u 1) * star (star (u 2)) = _
    rw [star_star]
    ring
  ext i j
  rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
  fin_cases i <;> fin_cases j <;>
    simp [inner_self_eq_norm_sq_to_K, hc, h01, h02, h12, h10, h20, h21]

variable [FiniteDimensional ℂ H]

/-- Joint maximality characterization for a qutrit candidate `ψ` with minimum Gram eigenvalue
`lam`: `λ_min(G) = lam`, `G *ᵥ ψ = λ_min(G) • ψ`, uniform majorization vector `1 / 3`,
uniform-protocol maximality, pure-state maximality, and mixed-state maximality. -/
def IsQutritGoldenUnit (c : Fin 3 → H) (ψ : Fin 3 → ℂ) (lam : ℝ) : Prop :=
  (isHermitian_superpositionGramMatrix c).minEigenvalue = lam ∧
    superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ ∧
    (∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) ψ i = 1 / 3) ∧
    IsUniformProtocolMaximal c ψ ∧
    IsMaximalSuperpositionState c ψ ∧
    IsMixedMaximalSuperpositionState c ψ

@[simp, grind =] lemma isQutritGoldenUnit_iff (c : Fin 3 → H) (ψ : Fin 3 → ℂ) (lam : ℝ) :
    IsQutritGoldenUnit c ψ lam ↔
      (isHermitian_superpositionGramMatrix c).minEigenvalue = lam ∧
        superpositionGramMatrix c *ᵥ ψ =
          ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ ∧
        (∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) ψ i = 1 / 3) ∧
        IsUniformProtocolMaximal c ψ ∧
        IsMaximalSuperpositionState c ψ ∧
        IsMixedMaximalSuperpositionState c ψ := Iff.rfl

private lemma qutrit_table1_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {u : Fin 3 → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    {r : ℝ} (hr_gt : -1 / 2 < r) (hr_le : r ≤ 0)
    (h01 : ⟪c 0, c 1⟫_ℂ = (r : ℂ) * u 0 * star (u 1))
    (h02 : ⟪c 0, c 2⟫_ℂ = (r : ℂ) * u 0 * star (u 2))
    (h12 : ⟪c 1, c 2⟫_ℂ = (r : ℂ) * u 1 * star (u 2)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 u r) (1 + 2 * r) := by
  have hgram := qutrit_table1_gram hc h01 h02 h12
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + 2 * r := by
    rw [(isHermitian_superpositionGramMatrix c).minEigenvalue_congr hgram
      (equiangularPhaseGram_isHermitian u r), equiangularPhaseGram_minEigenvalue hu hr_le]
    ring
  have hr_gt' : 1 / (1 - (3 : ℝ)) < r := by linarith
  obtain ⟨heig, hmaj, humax, hpmax, hmmax⟩ :=
    equiangular_phase_maximal_state (by norm_num : 2 ≤ 3) c hc hc_span hu hr_gt' hr_le hgram
  exact ⟨hmin, heig, fun i ↦ by simpa using hmaj i, humax, hpmax, hmmax⟩

/-- Qutrit golden unit for overlaps `{s, s, s}` with `λ_min = 1 + 2 * s`, phase vector
`(1, 1, 1)`, and `s ∈ (-1/2, 0]`. -/
theorem table1_row1_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_gt : -1 / 2 < s) (hs_le : s ≤ 0)
    (h01 : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![1, 1, 1] s) (1 + 2 * s) :=
  qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp) hs_gt hs_le
    (by simpa using h01) (by simpa using h02) (by simpa using h12)

/-- Qutrit golden unit for overlaps `{-s, s, s}` with `λ_min = 1 - 2 * s`, phase vector
`(1, 1, -1)`, and `s ∈ [0, 1/2)`. -/
theorem table1_row2_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![1, 1, -1] (-s)) (1 - 2 * s) := by
  rw [show 1 - 2 * s = 1 + 2 * (-s) by ring]
  exact qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp)
    (by linarith) (neg_nonpos.mpr hs_ge)
    (by simpa using h01) (by simpa using h02) (by simpa using h12)

/-- Qutrit golden unit for overlaps `{s, -s, s}` with `λ_min = 1 - 2 * s`, phase vector
`(1, -1, 1)`, and `s ∈ [0, 1/2)`. -/
theorem table1_row3_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = -(s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![1, -1, 1] (-s)) (1 - 2 * s) := by
  rw [show 1 - 2 * s = 1 + 2 * (-s) by ring]
  exact qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp)
    (by linarith) (neg_nonpos.mpr hs_ge)
    (by simpa using h01) (by simpa using h02) (by simpa using h12)

/-- Qutrit golden unit for overlaps `{s, s, -s}` with `λ_min = 1 - 2 * s`, phase vector
`(-1, 1, 1)`, and `s ∈ [0, 1/2)`. -/
theorem table1_row4_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = -(s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![-1, 1, 1] (-s)) (1 - 2 * s) := by
  rw [show 1 - 2 * s = 1 + 2 * (-s) by ring]
  exact qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp)
    (by linarith) (neg_nonpos.mpr hs_ge)
    (by simpa using h01) (by simpa using h02) (by simpa using h12)

/-- Qutrit golden unit for overlaps `{s, -s, -s}` with `λ_min = 1 + 2 * s`, phase vector
`(1, 1, -1)`, and `s ∈ (-1/2, 0]`. -/
theorem table1_row5_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_gt : -1 / 2 < s) (hs_le : s ≤ 0)
    (h01 : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = -(s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = -(s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![1, 1, -1] s) (1 + 2 * s) :=
  qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp) hs_gt hs_le
    (by simpa using h01) (by simpa using h02) (by simpa using h12)

/-- Qutrit golden unit for overlaps `{-s, s, -s}` with `λ_min = 1 + 2 * s`, phase vector
`(1, -1, 1)`, and `s ∈ (-1/2, 0]`. -/
theorem table1_row6_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_gt : -1 / 2 < s) (hs_le : s ≤ 0)
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = -(s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![1, -1, 1] s) (1 + 2 * s) :=
  qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp) hs_gt hs_le
    (by simpa using h01) (by simpa using h02) (by simpa using h12)

/-- Qutrit golden unit for overlaps `{-s, -s, s}` with `λ_min = 1 + 2 * s`, phase vector
`(-1, 1, 1)`, and `s ∈ (-1/2, 0]`. -/
theorem table1_row7_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_gt : -1 / 2 < s) (hs_le : s ≤ 0)
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = -(s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = (s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![-1, 1, 1] s) (1 + 2 * s) :=
  qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp) hs_gt hs_le
    (by simpa using h01) (by simpa using h02) (by simpa using h12)

/-- Qutrit golden unit for overlaps `{-s, -s, -s}` with `λ_min = 1 - 2 * s`, phase vector
`(1, 1, 1)`, and `s ∈ [0, 1/2)`. -/
theorem table1_row8_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = -(s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = -(s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = -(s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![1, 1, 1] (-s)) (1 - 2 * s) := by
  rw [show 1 - 2 * s = 1 + 2 * (-s) by ring]
  exact qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp)
    (by linarith) (neg_nonpos.mpr hs_ge)
    (by simpa using h01) (by simpa using h02) (by simpa using h12)

/-- Qutrit golden unit for complex overlaps `{s, i * s, -i * s}` with `λ_min = 1 - 2 * s`,
phase vector `(-i, i, 1)`, and `s ∈ [0, 1/2)`. -/
theorem table1_row9_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = Complex.I * (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = -Complex.I * (s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![-Complex.I, Complex.I, 1] (-s))
      (1 - 2 * s) := by
  rw [show 1 - 2 * s = 1 + 2 * (-s) by ring]
  exact qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp)
    (by linarith) (neg_nonpos.mpr hs_ge)
    (by rw [h01]; simp [mul_assoc, Complex.I_mul_I])
    (by rw [h02]; simp [mul_comm])
    (by rw [h12]; simp [mul_comm])

/-- Qutrit golden unit for conjugate complex overlaps `{s, -i * s, i * s}` with `λ_min = 1 - 2 * s`,
phase vector `(i, -i, 1)`, and `s ∈ [0, 1/2)`. -/
theorem table1_row9_conj_maximal (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1 / 2)
    (h01 : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) (h02 : ⟪c 0, c 2⟫_ℂ = -Complex.I * (s : ℂ))
    (h12 : ⟪c 1, c 2⟫_ℂ = Complex.I * (s : ℂ)) :
    IsQutritGoldenUnit c (equiangularPhaseMaximalVec 3 ![Complex.I, -Complex.I, 1] (-s))
      (1 - 2 * s) := by
  rw [show 1 - 2 * s = 1 + 2 * (-s) by ring]
  exact qutrit_table1_maximal c hc hc_span (fun i ↦ by fin_cases i <;> simp)
    (by linarith) (neg_nonpos.mpr hs_ge)
    (by rw [h01]; simp [mul_assoc, Complex.I_mul_I])
    (by rw [h02]; simp [mul_comm])
    (by rw [h12]; simp [mul_comm])

end QutritTable1

/-- Non-vacuity realization for every three-dimensional equiangular phase family: for every
unit-modulus phase vector `u : Fin 3 → ℂ` and `r ∈ (-1/2, 0]`, there exists a normalized linearly
independent spanning basis `c : Fin 3 → EuclideanSpace ℂ (Fin 3)` realizing
`superpositionGramMatrix c = equiangularPhaseGram u r`. -/
theorem exists_table1_basis {u : Fin 3 → ℂ} (hu : ∀ i, ‖u i‖ = 1) {r : ℝ}
    (hr_gt : -1 / 2 < r) (hr_le : r ≤ 0) :
    ∃ c : Fin 3 → EuclideanSpace ℂ (Fin 3),
      (∀ i, ‖c i‖ = 1) ∧ LinearIndependent ℂ c ∧
        Submodule.span ℂ (Set.range c) = ⊤ ∧
        superpositionGramMatrix c = equiangularPhaseGram u r := by
  have hpd := equiangularPhaseGram_posDef (by norm_num : 2 ≤ 3) hu (by linarith) hr_le
  exact exists_basis_of_posDef_diag_eq_one hpd (fun i ↦ by simp)

end Papers.arxiv_2111_05690
