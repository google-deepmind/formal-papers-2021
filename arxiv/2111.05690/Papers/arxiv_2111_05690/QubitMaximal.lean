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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Maximal Superposition States for Two-Level (Qubit) Systems

Formalizes maximal superposition states, $l_1$-norm optimality, constant-trace overlaps, and
unitary Bloch-sphere orientation invariance for two-dimensional systems:

## Main declarations

- Qubit Gram eigensystem and Proposition 2: `superpositionGramMatrix_fin_two_trace`,
  `superpositionGramMatrix_fin_two_det`, `superpositionGramMatrix_fin_two_minEigenvalue`,
  `superpositionGramMatrix_fin_two_maxEigenvalue`, `norm_inner_lt_one_of_linearIndependent`,
  `proposition2_qubit_maximal_of_majorization`, `proposition2_qubit_maximal`,
  `not_isMaximalSuperpositionState_orthonormal_basis_vec`,
  `proposition2_orthonormal_counterexample`.
- Real inner-product qubit states: `psi2Minus`, `ketVec_psi2Minus`, `psi2Plus`, `ketVec_psi2Plus`,
  `qubit_real_maximal_neg`, `qubit_real_maximal_pos`, `l1Superposition_psi2Minus`,
  `l1Superposition_psi2Plus`, `l1Superposition_psi2Minus_le`, `l1Superposition_psi2Plus_le`,
  `constant_trace_psi2Minus`, `constant_trace_psi2Plus`,
  `psi2Minus_zero_unitary_equiv_psi2Plus_zero`.
- General complex inner-product qubit states and Bloch-sphere freedom: `phi2Minus`, `phi2Plus`,
  `qubit_complex_inner_maximal_minus`, `qubit_complex_inner_maximal_plus`,
  `exists_qubit_maximal_state`, `exists_qubit_complex_inner_basis`,
  `bloch_sphere_unitary_invariance`, `bloch_sphere_four_fifths_witness`.

## Source correspondence

Formalizes Section IV.A (``, ``,
``, ``,
``, ``, and lines 400–465) of `arXiv:2111.05690v2`.

## Formalization Notes

In Proposition 2 (``, lines 404–406), when $\langle c_1 | c_2 \rangle = 0$ the Gram
matrix $G = I_2$ has $\lambda_{\min} = 1$ with multiplicity $2$, so a free basis vector such as
$(1, 0)^\intercal$ is a normalized $\lambda_{\min}$-eigenvector that fails maximality
(`proposition2_orthonormal_counterexample`). `proposition2_qubit_maximal` adds nonorthogonality
`⟪c 0, c 1⟫_ℂ ≠ 0`, while `proposition2_qubit_maximal_of_majorization` retains the uniform
majorization condition `majorizationVec G ψ i = 1 / 2` across all bases including $s = 0$; see
`README.md#formalization-notes`.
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

private lemma exp_neg_mul_conj (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) * star (Complex.exp (-((θ : ℂ) * Complex.I))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-! ### Qubit Gram Eigensystem and Proposition 2 (`Prop:2`) -/

section QubitProposition2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Trace of the $2 \times 2$ Gram matrix of a normalized qubit basis equals `2`. -/
theorem superpositionGramMatrix_fin_two_trace (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1) :
    (superpositionGramMatrix c).trace = 2 := by
  rw [Matrix.trace_fin_two, superpositionGramMatrix_diag_eq_one c hc 0,
    superpositionGramMatrix_diag_eq_one c hc 1]
  norm_num

/-- Determinant of the $2 \times 2$ Gram matrix of a normalized qubit basis equals
`1 - ‖⟪c 0, c 1⟫_ℂ‖ ^ 2`. -/
theorem superpositionGramMatrix_fin_two_det (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1) :
    (superpositionGramMatrix c).det = 1 - ((‖⟪c 0, c 1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, superpositionGramMatrix_diag_eq_one c hc 0,
    superpositionGramMatrix_diag_eq_one c hc 1, superpositionGramMatrix_apply,
    superpositionGramMatrix_apply, ← inner_conj_symm (c 1) (c 0)]
  change 1 * 1 - ⟪c 0, c 1⟫_ℂ * star ⟪c 0, c 1⟫_ℂ = _
  rw [mul_one, mul_comm ⟪c 0, c 1⟫_ℂ, star_mul_self_eq_ofReal_norm_sq]

/-- Minimum eigenvalue `1 - ‖⟪c 0, c 1⟫_ℂ‖` of the $2 \times 2$ Gram matrix of a normalized qubit
basis. -/
theorem superpositionGramMatrix_fin_two_minEigenvalue (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - ‖⟪c 0, c 1⟫_ℂ‖ := by
  rw [(isHermitian_superpositionGramMatrix c).minEigenvalue_fin_two]
  have htr : RCLike.re (superpositionGramMatrix c).trace = 2 := by
    rw [superpositionGramMatrix_fin_two_trace c hc]
    exact Complex.re_ofNat 2
  have hdet : RCLike.re (superpositionGramMatrix c).det = 1 - ‖⟪c 0, c 1⟫_ℂ‖ ^ 2 := by
    rw [superpositionGramMatrix_fin_two_det c hc]
    change (1 - ((‖⟪c 0, c 1⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  rw [htr, hdet]
  have hsq : (2 : ℝ) ^ 2 - 4 * (1 - ‖⟪c 0, c 1⟫_ℂ‖ ^ 2) = (2 * ‖⟪c 0, c 1⟫_ℂ‖) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))]
  ring

/-- Maximum eigenvalue `1 + ‖⟪c 0, c 1⟫_ℂ‖` of the $2 \times 2$ Gram matrix of a normalized qubit
basis. -/
theorem superpositionGramMatrix_fin_two_maxEigenvalue (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1) :
    (isHermitian_superpositionGramMatrix c).maxEigenvalue = 1 + ‖⟪c 0, c 1⟫_ℂ‖ := by
  rw [(isHermitian_superpositionGramMatrix c).maxEigenvalue_fin_two]
  have htr : RCLike.re (superpositionGramMatrix c).trace = 2 := by
    rw [superpositionGramMatrix_fin_two_trace c hc]
    exact Complex.re_ofNat 2
  have hdet : RCLike.re (superpositionGramMatrix c).det = 1 - ‖⟪c 0, c 1⟫_ℂ‖ ^ 2 := by
    rw [superpositionGramMatrix_fin_two_det c hc]
    change (1 - ((‖⟪c 0, c 1⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  rw [htr, hdet]
  have hsq : (2 : ℝ) ^ 2 - 4 * (1 - ‖⟪c 0, c 1⟫_ℂ‖ ^ 2) = (2 * ‖⟪c 0, c 1⟫_ℂ‖) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))]
  ring

/-- For any linearly independent normalized pair `c : Fin 2 → H`, `‖⟪c 0, c 1⟫_ℂ‖ < 1`. -/
theorem norm_inner_lt_one_of_linearIndependent (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) : ‖⟪c 0, c 1⟫_ℂ‖ < 1 := by
  have hpos := (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
  rw [superpositionGramMatrix_fin_two_minEigenvalue c hc] at hpos
  linarith

variable [FiniteDimensional ℂ H]

/-- For any normalized linearly independent spanning qubit basis `c : Fin 2 → H` (including
orthonormal ones), any eigenvector `ψ` of `superpositionGramMatrix c` corresponding to `λ_min`
with uniform majorization vector `1 / 2` is a uniform-protocol, pure-state, and mixed-state
maximal superposition state. -/
theorem proposition2_qubit_maximal_of_majorization (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {ψ : Fin 2 → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin 2, majorizationVec (superpositionGramMatrix c) ψ i = 1 / 2) :
    IsUniformProtocolMaximal c ψ ∧
      IsMaximalSuperpositionState c ψ ∧
      IsMixedMaximalSuperpositionState c ψ := by
  set z : ℂ := ⟪c 0, c 1⟫_ℂ
  set r : ℝ := -‖z‖
  have hz_lt : ‖z‖ < 1 := norm_inner_lt_one_of_linearIndependent c hc hc_li
  have hr_gt : 1 / (1 - (2 : ℝ)) < r := by
    have h1 : (1 : ℝ) / (1 - 2) = -1 := by norm_num
    rw [h1]
    dsimp [r]
    linarith
  have hr_le : r ≤ 0 := neg_nonpos.mpr (norm_nonneg z)
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + ((2 : ℝ) - 1) * r := by
    rw [superpositionGramMatrix_fin_two_minEigenvalue c hc]
    dsimp [r, z]
    ring
  have hmin_pos : 0 < (isHermitian_superpositionGramMatrix c).minEigenvalue :=
    (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
  set α : ℝ := Real.sqrt (1 / ((2 : ℝ) * (1 + ((2 : ℝ) - 1) * r)))
  have hα_pos : 0 < α := by
    refine Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos (by norm_num) ?_))
    rw [← hmin]
    exact hmin_pos
  have hα_sq : α ^ 2 = 1 / ((2 : ℝ) * (isHermitian_superpositionGramMatrix c).minEigenvalue) := by
    dsimp [α]
    rw [← hmin, Real.sq_sqrt (one_div_nonneg.mpr (mul_nonneg (by norm_num) hmin_pos.le))]
  let u : Fin 2 → ℂ := fun j ↦ ψ j / (α : ℂ)
  have hu : ∀ j : Fin 2, ‖u j‖ = 1 := fun j ↦ by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    have hnorm_sq : ‖ψ j‖ ^ 2 = α ^ 2 := by
      rw [hα_sq]
      exact corollary1_norm_sq_eq hc_li heig hmaj j
    have hnorm : ‖ψ j‖ = α := by nlinarith [norm_nonneg (ψ j)]
    rw [hnorm, div_self hα_pos.ne']
  have hψ_eq : ψ = equiangularPhaseMaximalVec 2 u r := by
    ext j
    rw [equiangularPhaseMaximalVec_apply]
    change ψ j = (α : ℂ) * (ψ j / (α : ℂ))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα_pos.ne')]
  have h01 : z = (r : ℂ) * u 0 * star (u 1) := by
    have heig0 := congrFun heig 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, superpositionGramMatrix_diag_eq_one c hc 0,
      one_mul, superpositionGramMatrix_apply, Pi.smul_apply, smul_eq_mul,
      superpositionGramMatrix_fin_two_minEigenvalue c hc] at heig0
    change ψ 0 + z * ψ 1 = ((1 - ‖z‖ : ℝ) : ℂ) * ψ 0 at heig0
    have hzψ1 : z * ψ 1 = (r : ℂ) * ψ 0 := by
      dsimp [r]
      rw [Complex.ofReal_neg]
      rw [Complex.ofReal_sub, Complex.ofReal_one] at heig0
      linear_combination heig0
    have hψ0 : ψ 0 = (α : ℂ) * u 0 :=
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα_pos.ne')).symm
    have hψ1 : ψ 1 = (α : ℂ) * u 1 :=
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα_pos.ne')).symm
    have hu1_sq : u 1 * star (u 1) = 1 := by
      rw [mul_comm, star_mul_self_eq_ofReal_norm_sq, hu 1, one_pow, Complex.ofReal_one]
    have hmul : z * ((α : ℂ) * u 1) = ((r : ℂ) * u 0 * star (u 1)) * ((α : ℂ) * u 1) := by
      calc
        z * ((α : ℂ) * u 1) = z * ψ 1 := by rw [hψ1]
        _ = (r : ℂ) * ψ 0 := hzψ1
        _ = (r : ℂ) * ((α : ℂ) * u 0) * 1 := by rw [hψ0, mul_one]
        _ = (r : ℂ) * ((α : ℂ) * u 0) * (u 1 * star (u 1)) := by rw [hu1_sq]
        _ = ((r : ℂ) * u 0 * star (u 1)) * ((α : ℂ) * u 1) := by ring
    have hau1_ne : (α : ℂ) * u 1 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne')
      (norm_pos_iff.mp (by rw [hu 1]; exact zero_lt_one))
    exact mul_right_cancel₀ hau1_ne hmul
  have hgram : superpositionGramMatrix c = equiangularPhaseGram u r := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    fin_cases i <;> fin_cases j
    · simp [inner_self_eq_norm_sq_to_K, hc 0]
    · change ⟪c 0, c 1⟫_ℂ = if (0 : Fin 2) = 1 then 1 else (r : ℂ) * u 0 * star (u 1)
      simp only [Fin.reduceEq, ↓reduceIte]
      exact h01
    · change ⟪c 1, c 0⟫_ℂ = if (1 : Fin 2) = 0 then 1 else (r : ℂ) * u 1 * star (u 0)
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [← inner_conj_symm (c 1) (c 0)]
      change star z = _
      rw [h01, star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    · simp [inner_self_eq_norm_sq_to_K, hc 1]
  obtain ⟨_, _, humax, hpmax, hmmax⟩ :=
    equiangular_phase_maximal_state (by norm_num : 2 ≤ 2) c hc hc_span hu hr_gt hr_le hgram
  rw [← hψ_eq] at humax hpmax hmmax
  exact ⟨humax, hpmax, hmmax⟩

/-- For any linearly independent normalized qubit basis `c : Fin 2 → H` with nonorthogonal overlap
`⟪c 0, c 1⟫_ℂ ≠ 0`, any normalized eigenvector `ψ` of `superpositionGramMatrix c` corresponding to
its minimum eigenvalue `λ_min` is a maximal superposition state (for both pure and mixed target
states). -/
theorem proposition2_qubit_maximal (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (hne : ⟪c 0, c 1⟫_ℂ ≠ 0) {ψ : Fin 2 → ℂ} (hψ_norm : ‖ketVec c ψ‖ = 1)
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ) :
    IsUniformProtocolMaximal c ψ ∧
      IsMaximalSuperpositionState c ψ ∧
      IsMixedMaximalSuperpositionState c ψ := by
  have heig0 := congrFun heig 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, superpositionGramMatrix_diag_eq_one c hc 0,
    one_mul, superpositionGramMatrix_apply, Pi.smul_apply, smul_eq_mul,
    superpositionGramMatrix_fin_two_minEigenvalue c hc] at heig0
  have hrel : ⟪c 0, c 1⟫_ℂ * ψ 1 = -((‖⟪c 0, c 1⟫_ℂ‖ : ℝ) : ℂ) * ψ 0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one] at heig0
    linear_combination heig0
  have hnorm_mul : ‖⟪c 0, c 1⟫_ℂ‖ * ‖ψ 1‖ = ‖⟪c 0, c 1⟫_ℂ‖ * ‖ψ 0‖ := by
    have h1 := congrArg norm hrel
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, norm_norm] at h1
    exact h1
  have hnorm_eq : ‖ψ 0‖ = ‖ψ 1‖ :=
    (mul_left_cancel₀ (norm_ne_zero_iff.mpr hne) hnorm_mul).symm
  have hquad : star ψ ⬝ᵥ (superpositionGramMatrix c *ᵥ ψ) = 1 :=
    (norm_ketVec_eq_one_iff c ψ).mp hψ_norm
  rw [heig, dotProduct_smul, smul_eq_mul] at hquad
  have hdot : star ψ ⬝ᵥ ψ = ((‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq,
      Complex.ofReal_add]
  rw [hdot, ← Complex.ofReal_mul, superpositionGramMatrix_fin_two_minEigenvalue c hc] at hquad
  have hre : (1 - ‖⟪c 0, c 1⟫_ℂ‖) * (‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2) = 1 :=
    Complex.ofReal_injective hquad
  have hhalf : ∀ i : Fin 2, (1 - ‖⟪c 0, c 1⟫_ℂ‖) * ‖ψ i‖ ^ 2 = 1 / 2 := fun i ↦ by
    have hre0 : (1 - ‖⟪c 0, c 1⟫_ℂ‖) * (‖ψ 0‖ ^ 2 + ‖ψ 0‖ ^ 2) = 1 := by
      rw [← hnorm_eq] at hre; exact hre
    fin_cases i
    · change (1 - ‖⟪c 0, c 1⟫_ℂ‖) * ‖ψ 0‖ ^ 2 = 1 / 2
      linarith
    · change (1 - ‖⟪c 0, c 1⟫_ℂ‖) * ‖ψ 1‖ ^ 2 = 1 / 2
      rw [← hnorm_eq]; linarith
  have hmaj : ∀ i : Fin 2, majorizationVec (superpositionGramMatrix c) ψ i = 1 / 2 := fun i ↦ by
    rw [majorizationVec_apply, heig, Pi.smul_apply, smul_eq_mul,
      superpositionGramMatrix_fin_two_minEigenvalue c hc]
    have hcalc : star (ψ i) * (((1 - ‖⟪c 0, c 1⟫_ℂ‖ : ℝ) : ℂ) * ψ i) =
        (((1 - ‖⟪c 0, c 1⟫_ℂ‖) * ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← star_mul_self_eq_ofReal_norm_sq]; ring
    rw [hcalc, hhalf i]
    norm_num
  exact proposition2_qubit_maximal_of_majorization c hc hc_li hc_span heig hmaj

private lemma l1Superposition_eq_zero_of_isFree {d : ℕ} (c : Fin d → H)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {σ : H →ₗ[ℂ] H} (hσ : IsFreeSuperpositionState c σ) :
    l1Superposition c hc_li hc_span σ = 0 := by
  obtain ⟨p, _, _, rfl⟩ := (isFreeSuperpositionState_iff c σ).mp hσ
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · have hzero : ⟪dualBasis c hc_li hc_span i,
        (∑ k : Fin d, (p k : ℂ) • (InnerProductSpace.rankOne ℂ (c k) (c k) : H →ₗ[ℂ] H))
          (dualBasis c hc_li hc_span j)⟫_ℂ = 0 := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [inner_dualBasis_self, ← inner_conj_symm (c k) (dualBasis c hc_li hc_span j),
        inner_dualBasis_self]
      by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := Ne.symm hij
        simp [hjk]
      · simp [hik]
    rw [hzero, norm_zero]
  · rfl

/-- Boundary behavior in the orthonormal limit (`⟪c 0, c 1⟫_ℂ = 0`): the free basis state
`ψ = ![1, 0]` is a normalized `λ_min`-eigenvector of `superpositionGramMatrix c = 1`, yet it fails
both uniform-protocol maximality and general superposition maximality because `λ_min = 1` has
multiplicity `2` and `majorizationVec 1 ![1, 0] = ![1, 0] ≠ ![1/2, 1/2]`. -/
theorem not_isMaximalSuperpositionState_orthonormal_basis_vec (c : Fin 2 → H)
    (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (hortho : ⟪c 0, c 1⟫_ℂ = 0) :
    let ψ : Fin 2 → ℂ := ![1, 0]
    ‖ketVec c ψ‖ = 1 ∧
      superpositionGramMatrix c *ᵥ ψ =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ ∧
      ¬ IsUniformProtocolMaximal c ψ ∧
      ¬ IsMaximalSuperpositionState c ψ := by
  dsimp only
  set ψ : Fin 2 → ℂ := ![1, 0]
  have hketψ : ketVec c ψ = c 0 := by
    simp [ketVec_def, Fin.sum_univ_two, ψ]
  have hψ_norm : ‖ketVec c ψ‖ = 1 := by rw [hketψ, hc 0]
  have heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      superpositionGramMatrix_fin_two_minEigenvalue c hc, hortho, norm_zero, sub_zero,
      Complex.ofReal_one, one_smul]
    have h10 : ⟪c 1, c 0⟫_ℂ = 0 := by rw [← inner_conj_symm, hortho, map_zero]
    fin_cases i
    · change superpositionGramMatrix c 0 0 * ψ 0 + superpositionGramMatrix c 0 1 * ψ 1 = ψ 0
      rw [superpositionGramMatrix_diag_eq_one c hc 0]
      simp [ψ]
    · change superpositionGramMatrix c 1 0 * ψ 0 + superpositionGramMatrix c 1 1 * ψ 1 = ψ 1
      simp [ψ, h10]
  have hnot_umax : ¬ IsUniformProtocolMaximal c ψ := fun h ↦ by
    have h1 : ψ 1 = 0 := rfl
    exact (h.2.1 1) h1
  have hnot_max : ¬ IsMaximalSuperpositionState c ψ := fun hmax ↦ by
    let φ : Fin 2 → ℂ := ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
    have hφ_norm : ‖ketVec c φ‖ = 1 := by
      rw [norm_ketVec_eq_one_iff, dotProduct, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two,
        superpositionGramMatrix_diag_eq_one c hc 0, superpositionGramMatrix_diag_eq_one c hc 1]
      have h01 : superpositionGramMatrix c 0 1 = 0 := hortho
      have h10 : superpositionGramMatrix c 1 0 = 0 := by
        rw [superpositionGramMatrix_apply, ← inner_conj_symm, hortho, map_zero]
      rw [h01, h10]
      simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
        zero_add, Pi.star_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      rw [hsq]
      norm_num
    obtain ⟨m, K, hK_chan, hK_eq⟩ := hmax.2 φ hφ_norm
    rw [hketψ] at hK_eq
    have hfree_out : IsFreeSuperpositionState c
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) :=
      hK_eq ▸ hK_chan.maps_free_to_free hc (isFreeSuperpositionState_rankOne c 0)
    have hl1_zero := l1Superposition_eq_zero_of_isFree c hc_li hc_span hfree_out
    rw [l1Superposition_rankOne, Fin.sum_univ_two] at hl1_zero
    simp only [Fin.sum_univ_two, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, φ, Matrix.cons_val_zero, Matrix.cons_val_one, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), zero_add, add_zero] at hl1_zero
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ +
        (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ := by positivity
    linarith
  exact ⟨hψ_norm, heig, hnot_umax, hnot_max⟩

/-- Concrete counterexample in `EuclideanSpace ℂ (Fin 2)` showing that without nonorthogonality
`⟪c 0, c 1⟫_ℂ ≠ 0` or uniform majorization `majorizationVec G ψ i = 1 / 2`, a normalized
`λ_min`-eigenvector of a normalized linearly independent spanning qubit Gram matrix need not be a
maximal superposition state. -/
theorem proposition2_orthonormal_counterexample :
    ∃ (c : Fin 2 → EuclideanSpace ℂ (Fin 2)) (ψ : Fin 2 → ℂ),
      (∀ i, ‖c i‖ = 1) ∧ LinearIndependent ℂ c ∧
        Submodule.span ℂ (Set.range c) = ⊤ ∧
        ‖ketVec c ψ‖ = 1 ∧
        superpositionGramMatrix c *ᵥ ψ =
          ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ ∧
        ¬ IsUniformProtocolMaximal c ψ ∧
        ¬ IsMaximalSuperpositionState c ψ := by
  let c : Fin 2 → EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ
  have hortho : Orthonormal ℂ c := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have hc_span : Submodule.span ℂ (Set.range c) = ⊤ :=
    hortho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have h := not_isMaximalSuperpositionState_orthonormal_basis_vec c hortho.1
    hortho.linearIndependent hc_span (hortho.2 (by decide))
  exact ⟨c, ![1, 0], hortho.1, hortho.linearIndependent, hc_span, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end QubitProposition2

/-! ### Real Inner-Product Qubit States and $l_1$-Norm Optimality -/

section QubitRealAndFigure1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Candidate maximal qubit vector `psi2Minus s` for `⟪c 0, c 1⟫_ℂ = s ∈ [0, 1)`:
`(1 / √(2 * (1 - s))) • (1, -1)`. -/
noncomputable def psi2Minus (s : ℝ) : Fin 2 → ℂ :=
  equiangularPhaseMaximalVec 2 ![1, -1] (-s)

theorem psi2Minus_def (s : ℝ) :
    psi2Minus s = equiangularPhaseMaximalVec 2 ![1, -1] (-s) := rfl

@[simp, grind =] theorem psi2Minus_zero (s : ℝ) :
    psi2Minus s 0 = ((Real.sqrt (1 / (2 * (1 - s))) : ℝ) : ℂ) := by
  simp [psi2Minus, sub_eq_add_neg]; ring_nf

@[simp, grind =] theorem psi2Minus_one (s : ℝ) :
    psi2Minus s 1 = -((Real.sqrt (1 / (2 * (1 - s))) : ℝ) : ℂ) := by
  simp [psi2Minus, sub_eq_add_neg]; ring_nf

/-- Dirac-ket expansion `ketVec c (psi2Minus s) = (1 / √(2 * (1 - s))) • (c 0 - c 1)`. -/
theorem ketVec_psi2Minus (c : Fin 2 → H) (s : ℝ) :
    ketVec c (psi2Minus s) =
      ((Real.sqrt (1 / (2 * (1 - s))) : ℝ) : ℂ) • (c 0 - c 1) := by
  rw [ketVec_def, Fin.sum_univ_two, psi2Minus_zero, psi2Minus_one, neg_smul, ← sub_eq_add_neg,
    smul_sub]

/-- Candidate maximal qubit vector `psi2Plus s` for `⟪c 0, c 1⟫_ℂ = s ∈ (-1, 0]`:
`(1 / √(2 * (1 + s))) • (1, 1)`. -/
noncomputable def psi2Plus (s : ℝ) : Fin 2 → ℂ :=
  equiangularPhaseMaximalVec 2 ![1, 1] s

theorem psi2Plus_def (s : ℝ) :
    psi2Plus s = equiangularPhaseMaximalVec 2 ![1, 1] s := rfl

@[simp, grind =] theorem psi2Plus_zero (s : ℝ) :
    psi2Plus s 0 = ((Real.sqrt (1 / (2 * (1 + s))) : ℝ) : ℂ) := by
  simp only [psi2Plus, equiangularPhaseMaximalVec_apply, mul_one, Matrix.cons_val_zero]
  norm_num

@[simp, grind =] theorem psi2Plus_one (s : ℝ) :
    psi2Plus s 1 = ((Real.sqrt (1 / (2 * (1 + s))) : ℝ) : ℂ) := by
  simp only [psi2Plus, equiangularPhaseMaximalVec_apply, Matrix.cons_val_one]
  norm_num

/-- Dirac-ket expansion `ketVec c (psi2Plus s) = (1 / √(2 * (1 + s))) • (c 0 + c 1)`. -/
theorem ketVec_psi2Plus (c : Fin 2 → H) (s : ℝ) :
    ketVec c (psi2Plus s) =
      ((Real.sqrt (1 / (2 * (1 + s))) : ℝ) : ℂ) • (c 0 + c 1) := by
  rw [ketVec_def, Fin.sum_univ_two, psi2Plus_zero, psi2Plus_one, smul_add]

variable [FiniteDimensional ℂ H]

/-- Maximality of `psi2Minus s` when `⟪c 0, c 1⟫_ℂ = s ∈ [0, 1)`. -/
theorem qubit_real_maximal_neg (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1)
    (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - s ∧
      superpositionGramMatrix c *ᵥ psi2Minus s =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • psi2Minus s ∧
      (∀ i : Fin 2, majorizationVec (superpositionGramMatrix c) (psi2Minus s) i = 1 / 2) ∧
      IsUniformProtocolMaximal c (psi2Minus s) ∧
      IsMaximalSuperpositionState c (psi2Minus s) ∧
      IsMixedMaximalSuperpositionState c (psi2Minus s) := by
  have hu : ∀ i : Fin 2, ‖(![(1 : ℂ), -1] : Fin 2 → ℂ) i‖ = 1 := fun i ↦ by
    fin_cases i <;> simp
  have hr_gt : 1 / (1 - (2 : ℝ)) < -s := by linarith
  have hr_le : -s ≤ 0 := neg_nonpos.mpr hs_ge
  have h10 : ⟪c 1, c 0⟫_ℂ = (s : ℂ) := by rw [← inner_conj_symm, hs_inner]; simp
  have hgram : superpositionGramMatrix c = equiangularPhaseGram ![1, -1] (-s) := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    fin_cases i <;> fin_cases j <;>
      simp [inner_self_eq_norm_sq_to_K, hc, hs_inner, h10]
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - s := by
    rw [superpositionGramMatrix_fin_two_minEigenvalue c hc, hs_inner, Complex.norm_real,
      Real.norm_of_nonneg hs_ge]
  obtain ⟨heig, hmaj, humax, hpmax, hmmax⟩ :=
    equiangular_phase_maximal_state (by norm_num : 2 ≤ 2) c hc hc_span hu hr_gt hr_le hgram
  exact ⟨hmin, heig, hmaj, humax, hpmax, hmmax⟩

/-- Maximality of `psi2Plus s` when `⟪c 0, c 1⟫_ℂ = s ∈ (-1, 0]`. -/
theorem qubit_real_maximal_pos (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_gt : -1 < s) (hs_le : s ≤ 0)
    (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + s ∧
      superpositionGramMatrix c *ᵥ psi2Plus s =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • psi2Plus s ∧
      (∀ i : Fin 2, majorizationVec (superpositionGramMatrix c) (psi2Plus s) i = 1 / 2) ∧
      IsUniformProtocolMaximal c (psi2Plus s) ∧
      IsMaximalSuperpositionState c (psi2Plus s) ∧
      IsMixedMaximalSuperpositionState c (psi2Plus s) := by
  have hu : ∀ i : Fin 2, ‖(![(1 : ℂ), 1] : Fin 2 → ℂ) i‖ = 1 := fun i ↦ by
    fin_cases i <;> simp
  have hr_gt : 1 / (1 - (2 : ℝ)) < s := by linarith
  have h10 : ⟪c 1, c 0⟫_ℂ = (s : ℂ) := by rw [← inner_conj_symm, hs_inner]; simp
  have hgram : superpositionGramMatrix c = equiangularPhaseGram ![1, 1] s := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    fin_cases i <;> fin_cases j <;>
      simp [inner_self_eq_norm_sq_to_K, hc, hs_inner, h10]
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + s := by
    rw [superpositionGramMatrix_fin_two_minEigenvalue c hc, hs_inner, Complex.norm_real,
      Real.norm_of_nonpos hs_le]
    ring
  obtain ⟨heig, hmaj, humax, hpmax, hmmax⟩ :=
    equiangular_phase_maximal_state (by norm_num : 2 ≤ 2) c hc hc_span hu hr_gt hs_le hgram
  exact ⟨hmin, heig, hmaj, humax, hpmax, hmmax⟩

/-- Exact $l_1$-norm `1 / (1 - s)` of `psi2Minus s` for `s ∈ [0, 1)`. -/
theorem l1Superposition_psi2Minus (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1) (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psi2Minus s)) (ketVec c (psi2Minus s)) :
          H →ₗ[ℂ] H) =
      1 / (1 - s) := by
  obtain ⟨hmin, heig, hmaj, _⟩ := qubit_real_maximal_neg c hc hc_span hs_ge hs_lt hs_inner
  rw [l1Superposition_rankOne_eq_of_prop1 c hc_li hc_span heig hmaj, hmin]
  norm_num

/-- Exact $l_1$-norm `1 / (1 + s)` of `psi2Plus s` for `s ∈ (-1, 0]`. -/
theorem l1Superposition_psi2Plus (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : -1 < s) (hs_le : s ≤ 0) (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ)) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psi2Plus s)) (ketVec c (psi2Plus s)) :
          H →ₗ[ℂ] H) =
      1 / (1 + s) := by
  obtain ⟨hmin, heig, hmaj, _⟩ := qubit_real_maximal_pos c hc hc_span hs_gt hs_le hs_inner
  rw [l1Superposition_rankOne_eq_of_prop1 c hc_li hc_span heig hmaj, hmin]
  norm_num

/-- Qubit $l_1$-norm optimality for `s ∈ [0, 1)`: every normalized qubit state `ketVec c φ`
satisfies `l1Superposition |φ⟩⟨φ| ≤ l1Superposition |Ψ₂⁻⟩⟨Ψ₂⁻| = 1 / (1 - s)`, with strict
inequality whenever `s > 0` and `φ` is not a global phase multiple of `psi2Minus s` (or when
`‖φ 0‖ ≠ ‖φ 1‖`). -/
theorem l1Superposition_psi2Minus_le (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1) (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ))
    {φ : Fin 2 → ℂ} (hφ : ‖ketVec c φ‖ = 1) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤
      l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psi2Minus s)) (ketVec c (psi2Minus s)) :
          H →ₗ[ℂ] H) ∧
      ((0 < s ∧ ¬ ∃ α : ℂ, φ = α • psi2Minus s) ∨ ‖φ 0‖ ≠ ‖φ 1‖ →
        l1Superposition c hc_li hc_span
            (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) <
          l1Superposition c hc_li hc_span
            (InnerProductSpace.rankOne ℂ (ketVec c (psi2Minus s)) (ketVec c (psi2Minus s)) :
              H →ₗ[ℂ] H)) := by
  have hval := l1Superposition_psi2Minus c hc hc_li hc_span hs_ge hs_lt hs_inner
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - s := by
    rw [superpositionGramMatrix_fin_two_minEigenvalue c hc, hs_inner, Complex.norm_real,
      Real.norm_of_nonneg hs_ge]
  have hle : l1Superposition c hc_li hc_span
      (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤ 1 / (1 - s) := by
    have hb := l1Superposition_rankOne_le c hc_li hc_span hφ
    rw [hmin] at hb
    calc
      l1Superposition c hc_li hc_span
          (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤
        ((2 : ℕ) - 1 : ℝ) / (1 - s) := hb
      _ = 1 / (1 - s) := by norm_num
  refine ⟨hval ▸ hle, fun hcond ↦ ?_⟩
  rw [hval]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [l1Superposition_rankOne, Fin.sum_univ_two] at heq
  simp only [Fin.sum_univ_two, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, zero_add, add_zero] at heq
  have hquad : star φ ⬝ᵥ (superpositionGramMatrix c *ᵥ φ) = 1 :=
    (norm_ketVec_eq_one_iff c φ).mp hφ
  rw [dotProduct, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two, superpositionGramMatrix_diag_eq_one c hc 0,
    superpositionGramMatrix_diag_eq_one c hc 1, superpositionGramMatrix_apply,
    superpositionGramMatrix_apply, ← inner_conj_symm (c 1) (c 0), hs_inner] at hquad
  have hre : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 + 2 * s * (star (φ 0) * φ 1).re = 1 := by
    have h1 := congrArg Complex.re hquad
    have hn0 : (star (φ 0) * φ 0).re = ‖φ 0‖ ^ 2 := by
      rw [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]
    have hn1 : (star (φ 1) * φ 1).re = ‖φ 1‖ ^ 2 := by
      rw [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]
    have hconj_re : (star (φ 1) * ((s : ℂ) * φ 0)).re = s * (star (φ 0) * φ 1).re := by
      have hstar : star (φ 1) * φ 0 = star (star (φ 0) * φ 1) := by
        rw [star_mul, star_star, mul_comm]
      calc
        (star (φ 1) * ((s : ℂ) * φ 0)).re = ((s : ℂ) * (star (φ 1) * φ 0)).re := by ring_nf
        _ = s * (star (φ 1) * φ 0).re := by rw [Complex.re_ofReal_mul]
        _ = s * (star (star (φ 0) * φ 1)).re := by rw [hstar]
        _ = s * (star (φ 0) * φ 1).re := by simp
    have hterm01 : (star (φ 0) * ((s : ℂ) * φ 1)).re = s * (star (φ 0) * φ 1).re := by
      rw [← mul_assoc, mul_comm (star (φ 0)) (s : ℂ), mul_assoc, Complex.re_ofReal_mul]
    simp only [Pi.star_apply, one_mul, mul_add, Complex.add_re, Complex.one_re,
      Complex.conj_ofReal] at h1
    rw [hn0, hn1, hterm01, hconj_re] at h1
    linarith
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have hprod_eq : ‖φ 0‖ * ‖φ 1‖ = 1 / (2 * (1 - s)) := by
    rw [mul_comm ‖φ 1‖ ‖φ 0‖] at heq
    rw [show (1 : ℝ) / (2 * (1 - s)) = (1 / (1 - s)) / 2 by
      have : 1 - s ≠ 0 := h1s_pos.ne'
      field_simp]
    linarith
  have h2prod : 2 * (1 - s) * (‖φ 0‖ * ‖φ 1‖) = 1 := by rw [hprod_eq]; field_simp
  have hre_le_norm : (star (φ 0) * φ 1).re ≤ ‖φ 0‖ * ‖φ 1‖ := by
    calc
      (star (φ 0) * φ 1).re ≤ ‖star (φ 0) * φ 1‖ := Complex.re_le_norm _
      _ = ‖φ 0‖ * ‖φ 1‖ := by rw [norm_mul, norm_star]
  have hneg_re_le : -(‖φ 0‖ * ‖φ 1‖) ≤ (star (φ 0) * φ 1).re := by
    have h := Complex.re_le_norm (-(star (φ 0) * φ 1))
    rw [Complex.neg_re, norm_neg, norm_mul, norm_star] at h
    linarith
  have hnorms_eq : ‖φ 0‖ = ‖φ 1‖ := by
    have hsq_diff : (‖φ 0‖ - ‖φ 1‖) ^ 2 ≤ 0 := by
      have hmul_s : -(s * (‖φ 0‖ * ‖φ 1‖)) ≤ s * (star (φ 0) * φ 1).re := by
        nlinarith
      have hdiff_id : (‖φ 0‖ - ‖φ 1‖) ^ 2 =
          ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 - 2 * (‖φ 0‖ * ‖φ 1‖) := by ring
      linarith
    have hzero : ‖φ 0‖ - ‖φ 1‖ = 0 := by nlinarith [sq_nonneg (‖φ 0‖ - ‖φ 1‖)]
    exact sub_eq_zero.mp hzero
  rcases hcond with ⟨hs_pos, hnot_smul⟩ | hne_norm
  · have hre_eq : (star (φ 0) * φ 1).re = -(‖φ 0‖ * ‖φ 1‖) := by
      rw [← hnorms_eq] at hre h2prod ⊢
      have hmul_eq : s * (star (φ 0) * φ 1).re = s * -(‖φ 0‖ * ‖φ 0‖) := by linarith
      exact mul_left_cancel₀ hs_pos.ne' hmul_eq
    have him_zero : (star (φ 0) * φ 1).im = 0 := by
      have hnorm_sq : ‖star (φ 0) * φ 1‖ ^ 2 = (star (φ 0) * φ 1).re ^ 2 +
          (star (φ 0) * φ 1).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [norm_mul, norm_star, hre_eq] at hnorm_sq
      nlinarith [sq_nonneg (star (φ 0) * φ 1).im]
    have hstar_prod : star (φ 0) * φ 1 = -((‖φ 0‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hre_eq, hnorms_eq, Complex.neg_re, Complex.ofReal_re]; ring
      · rw [him_zero, Complex.neg_im, Complex.ofReal_im, neg_zero]
    have hnorm0_sq : ‖φ 0‖ ^ 2 = 1 / (2 * (1 - s)) := by
      rw [← hnorms_eq] at hprod_eq
      linarith
    set c₀ : ℝ := Real.sqrt (1 / (2 * (1 - s)))
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos (by norm_num) h1s_pos))
    have hnorm0 : ‖φ 0‖ = c₀ := by
      rw [← Real.sqrt_sq (norm_nonneg (φ 0)), hnorm0_sq]
    have hφ0_ne : φ 0 ≠ 0 := norm_ne_zero_iff.mp (hnorm0 ▸ hc₀_pos.ne')
    refine hnot_smul ⟨φ 0 / (c₀ : ℂ), ?_⟩
    ext i
    fin_cases i
    · change φ 0 = (φ 0 / (c₀ : ℂ)) * psi2Minus s 0
      rw [psi2Minus_zero, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne')]
    · change φ 1 = (φ 0 / (c₀ : ℂ)) * psi2Minus s 1
      rw [psi2Minus_one, mul_neg, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne')]
      have hstar0 : star (φ 0) * φ 0 = ((‖φ 0‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_ofReal_norm_sq _
      have hmul0 : star (φ 0) * φ 1 = star (φ 0) * (-φ 0) := by
        rw [mul_neg, hstar0, hstar_prod]
      exact mul_left_cancel₀ (star_ne_zero.mpr hφ0_ne) hmul0
  · exact hne_norm hnorms_eq

/-- Optimality of `psi2Plus s` for `s ∈ (-1, 0]`: every normalized qubit state `ketVec c φ`
satisfies `l1Superposition |φ⟩⟨φ| ≤ l1Superposition |Ψ₂⁺⟩⟨Ψ₂⁺| = 1 / (1 + s)`, with strict
inequality whenever `s < 0` and `φ` is not a global phase multiple of `psi2Plus s` (or when
`‖φ 0‖ ≠ ‖φ 1‖`). -/
theorem l1Superposition_psi2Plus_le (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : -1 < s) (hs_le : s ≤ 0) (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ))
    {φ : Fin 2 → ℂ} (hφ : ‖ketVec c φ‖ = 1) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤
      l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psi2Plus s)) (ketVec c (psi2Plus s)) :
          H →ₗ[ℂ] H) ∧
      ((s < 0 ∧ ¬ ∃ α : ℂ, φ = α • psi2Plus s) ∨ ‖φ 0‖ ≠ ‖φ 1‖ →
        l1Superposition c hc_li hc_span
            (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) <
          l1Superposition c hc_li hc_span
            (InnerProductSpace.rankOne ℂ (ketVec c (psi2Plus s)) (ketVec c (psi2Plus s)) :
              H →ₗ[ℂ] H)) := by
  have hval := l1Superposition_psi2Plus c hc hc_li hc_span hs_gt hs_le hs_inner
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + s := by
    rw [superpositionGramMatrix_fin_two_minEigenvalue c hc, hs_inner, Complex.norm_real,
      Real.norm_of_nonpos hs_le]
    ring
  have hle : l1Superposition c hc_li hc_span
      (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤ 1 / (1 + s) := by
    have hb := l1Superposition_rankOne_le c hc_li hc_span hφ
    rw [hmin] at hb
    calc
      l1Superposition c hc_li hc_span
          (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤
        ((2 : ℕ) - 1 : ℝ) / (1 + s) := hb
      _ = 1 / (1 + s) := by norm_num
  refine ⟨hval ▸ hle, fun hcond ↦ ?_⟩
  rw [hval]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [l1Superposition_rankOne, Fin.sum_univ_two] at heq
  simp only [Fin.sum_univ_two, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, zero_add, add_zero] at heq
  have hquad : star φ ⬝ᵥ (superpositionGramMatrix c *ᵥ φ) = 1 :=
    (norm_ketVec_eq_one_iff c φ).mp hφ
  rw [dotProduct, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two, superpositionGramMatrix_diag_eq_one c hc 0,
    superpositionGramMatrix_diag_eq_one c hc 1, superpositionGramMatrix_apply,
    superpositionGramMatrix_apply, ← inner_conj_symm (c 1) (c 0), hs_inner] at hquad
  have hre : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 + 2 * s * (star (φ 0) * φ 1).re = 1 := by
    have h1 := congrArg Complex.re hquad
    have hn0 : (star (φ 0) * φ 0).re = ‖φ 0‖ ^ 2 := by
      rw [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]
    have hn1 : (star (φ 1) * φ 1).re = ‖φ 1‖ ^ 2 := by
      rw [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]
    have hconj_re : (star (φ 1) * ((s : ℂ) * φ 0)).re = s * (star (φ 0) * φ 1).re := by
      have hstar : star (φ 1) * φ 0 = star (star (φ 0) * φ 1) := by
        rw [star_mul, star_star, mul_comm]
      calc
        (star (φ 1) * ((s : ℂ) * φ 0)).re = ((s : ℂ) * (star (φ 1) * φ 0)).re := by ring_nf
        _ = s * (star (φ 1) * φ 0).re := by rw [Complex.re_ofReal_mul]
        _ = s * (star (star (φ 0) * φ 1)).re := by rw [hstar]
        _ = s * (star (φ 0) * φ 1).re := by simp
    have hterm01 : (star (φ 0) * ((s : ℂ) * φ 1)).re = s * (star (φ 0) * φ 1).re := by
      rw [← mul_assoc, mul_comm (star (φ 0)) (s : ℂ), mul_assoc, Complex.re_ofReal_mul]
    simp only [Pi.star_apply, one_mul, mul_add, Complex.add_re, Complex.one_re,
      Complex.conj_ofReal] at h1
    rw [hn0, hn1, hterm01, hconj_re] at h1
    linarith
  have h1s_pos : 0 < 1 + s := by linarith
  have hprod_eq : ‖φ 0‖ * ‖φ 1‖ = 1 / (2 * (1 + s)) := by
    rw [mul_comm ‖φ 1‖ ‖φ 0‖] at heq
    rw [show (1 : ℝ) / (2 * (1 + s)) = (1 / (1 + s)) / 2 by
      have : 1 + s ≠ 0 := h1s_pos.ne'
      field_simp]
    linarith
  have h2prod : 2 * (1 + s) * (‖φ 0‖ * ‖φ 1‖) = 1 := by rw [hprod_eq]; field_simp
  have hre_le_norm : (star (φ 0) * φ 1).re ≤ ‖φ 0‖ * ‖φ 1‖ := by
    calc
      (star (φ 0) * φ 1).re ≤ ‖star (φ 0) * φ 1‖ := Complex.re_le_norm _
      _ = ‖φ 0‖ * ‖φ 1‖ := by rw [norm_mul, norm_star]
  have hnorms_eq : ‖φ 0‖ = ‖φ 1‖ := by
    have hsq_diff : (‖φ 0‖ - ‖φ 1‖) ^ 2 ≤ 0 := by
      have hmul_s : s * (‖φ 0‖ * ‖φ 1‖) ≤ s * (star (φ 0) * φ 1).re := by
        nlinarith
      have hdiff_id : (‖φ 0‖ - ‖φ 1‖) ^ 2 =
          ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 - 2 * (‖φ 0‖ * ‖φ 1‖) := by ring
      linarith
    have hzero : ‖φ 0‖ - ‖φ 1‖ = 0 := by nlinarith [sq_nonneg (‖φ 0‖ - ‖φ 1‖)]
    exact sub_eq_zero.mp hzero
  rcases hcond with ⟨hs_neg, hnot_smul⟩ | hne_norm
  · have hre_eq : (star (φ 0) * φ 1).re = ‖φ 0‖ * ‖φ 1‖ := by
      rw [← hnorms_eq] at hre h2prod ⊢
      have hmul_eq : s * (star (φ 0) * φ 1).re = s * (‖φ 0‖ * ‖φ 0‖) := by linarith
      exact mul_left_cancel₀ hs_neg.ne hmul_eq
    have him_zero : (star (φ 0) * φ 1).im = 0 := by
      have hnorm_sq : ‖star (φ 0) * φ 1‖ ^ 2 = (star (φ 0) * φ 1).re ^ 2 +
          (star (φ 0) * φ 1).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [norm_mul, norm_star, hre_eq] at hnorm_sq
      nlinarith [sq_nonneg (star (φ 0) * φ 1).im]
    have hstar_prod : star (φ 0) * φ 1 = ((‖φ 0‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hre_eq, hnorms_eq, Complex.ofReal_re]; ring
      · rw [him_zero, Complex.ofReal_im]
    have hnorm0_sq : ‖φ 0‖ ^ 2 = 1 / (2 * (1 + s)) := by
      rw [← hnorms_eq] at hprod_eq
      linarith
    set c₀ : ℝ := Real.sqrt (1 / (2 * (1 + s)))
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos (by norm_num) h1s_pos))
    have hnorm0 : ‖φ 0‖ = c₀ := by
      rw [← Real.sqrt_sq (norm_nonneg (φ 0)), hnorm0_sq]
    have hφ0_ne : φ 0 ≠ 0 := norm_ne_zero_iff.mp (hnorm0 ▸ hc₀_pos.ne')
    refine hnot_smul ⟨φ 0 / (c₀ : ℂ), ?_⟩
    ext i
    fin_cases i
    · change φ 0 = (φ 0 / (c₀ : ℂ)) * psi2Plus s 0
      rw [psi2Plus_zero, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne')]
    · change φ 1 = (φ 0 / (c₀ : ℂ)) * psi2Plus s 1
      rw [psi2Plus_one, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne')]
      have hstar0 : star (φ 0) * φ 0 = ((‖φ 0‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_ofReal_norm_sq _
      have hmul0 : star (φ 0) * φ 1 = star (φ 0) * φ 0 := hstar_prod.trans hstar0.symm
      exact mul_left_cancel₀ (star_ne_zero.mpr hφ0_ne) hmul0
  · exact hne_norm hnorms_eq

/-- Constant-trace overlap `Tr(|Ψ₂⁻⟩⟨Ψ₂⁻| |c_i⟩⟨c_i|) = (1 - s) / 2` for `s ∈ [0, 1)`. -/
theorem constant_trace_psi2Minus (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1) (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ))
    (i : Fin 2) :
    LinearMap.trace ℂ H
        ((InnerProductSpace.rankOne ℂ (ketVec c (psi2Minus s)) (ketVec c (psi2Minus s)) :
          H →ₗ[ℂ] H) * (InnerProductSpace.rankOne ℂ (c i) (c i) : H →ₗ[ℂ] H)) =
      (((1 - s) / 2 : ℝ) : ℂ) := by
  obtain ⟨hmin, heig, hmaj, _⟩ := qubit_real_maximal_neg c hc hc_span hs_ge hs_lt hs_inner
  rw [constant_trace_rankOne_of_prop1 hc_li heig hmaj i, hmin]
  norm_num

/-- Constant-trace overlap `Tr(|Ψ₂⁺⟩⟨Ψ₂⁺| |c_i⟩⟨c_i|) = (1 + s) / 2` for `s ∈ (-1, 0]`. -/
theorem constant_trace_psi2Plus (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : -1 < s) (hs_le : s ≤ 0) (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ))
    (i : Fin 2) :
    LinearMap.trace ℂ H
        ((InnerProductSpace.rankOne ℂ (ketVec c (psi2Plus s)) (ketVec c (psi2Plus s)) :
          H →ₗ[ℂ] H) * (InnerProductSpace.rankOne ℂ (c i) (c i) : H →ₗ[ℂ] H)) =
      (((1 + s) / 2 : ℝ) : ℂ) := by
  obtain ⟨hmin, heig, hmaj, _⟩ := qubit_real_maximal_pos c hc hc_span hs_gt hs_le hs_inner
  rw [constant_trace_rankOne_of_prop1 hc_li heig hmaj i, hmin]
  norm_num

/-- Orthonormal limit unitary equivalence (`s = 0`): when `c : Fin 2 → H` is an orthonormal basis,
the incoherent diagonal phase-flip unitary `Z = |c₀⟩⟨c₀| - |c₁⟩⟨c₁|` satisfies `Z (c 0) = c 0`,
`Z (c 1) = -c 1`, `Z† Z = 1`, and maps `ketVec c (psi2Minus 0)` and `ketVec c (psi2Plus 0)` to one
another. -/
theorem psi2Minus_zero_unitary_equiv_psi2Plus_zero (c : Fin 2 → H) (hc_ortho : Orthonormal ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) :
    ∃ Z : H →ₗ[ℂ] H,
      LinearMap.adjoint Z * Z = 1 ∧
      Z * LinearMap.adjoint Z = 1 ∧
      IsSuperpositionFreeKrausOp c Z ∧
      Z (ketVec c (psi2Minus 0)) = ketVec c (psi2Plus 0) ∧
      Z (ketVec c (psi2Plus 0)) = ketVec c (psi2Minus 0) := by
  let Z : H →ₗ[ℂ] H :=
    (InnerProductSpace.rankOne ℂ (c 0) (c 0) : H →ₗ[ℂ] H) -
      (InnerProductSpace.rankOne ℂ (c 1) (c 1) : H →ₗ[ℂ] H)
  have h00 : ⟪c 0, c 0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hc_ortho.1 0]; norm_num
  have h11 : ⟪c 1, c 1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hc_ortho.1 1]; norm_num
  have h01 : ⟪c 0, c 1⟫_ℂ = 0 := hc_ortho.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪c 1, c 0⟫_ℂ = 0 := hc_ortho.2 (by decide : (1 : Fin 2) ≠ 0)
  have hZc0 : Z (c 0) = c 0 := by simp [Z, hc_ortho.1, h10]
  have hZc1 : Z (c 1) = -(c 1) := by simp [Z, hc_ortho.1, h01]
  have hZadj : LinearMap.adjoint Z = Z := by
    have hadj_r : ∀ x : H, LinearMap.adjoint (InnerProductSpace.rankOne ℂ x x : H →ₗ[ℂ] H) =
        (InnerProductSpace.rankOne ℂ x x : H →ₗ[ℂ] H) := fun x ↦ by
      symm
      refine (LinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_
      simp [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
    dsimp [Z]
    rw [map_sub, hadj_r, hadj_r]
  have hZZ : Z * Z = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    induction (hc_span ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range c))
      using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        fin_cases i
        · simp [hZc0]
        · simp [hZc1]
    | zero => simp
    | add u v _ _ hu hv => simp [map_add, hu, hv]
    | smul a u _ hu => simp [map_smul, hu]
  have hfree : IsSuperpositionFreeKrausOp c Z := by
    refine ⟨id, ![1, -1], fun j ↦ ?_⟩
    fin_cases j
    · simp [hZc0]
    · simp [hZc1]
  refine ⟨Z, ?_, ?_, hfree, ?_, ?_⟩
  · rwa [hZadj]
  · rwa [hZadj]
  · rw [ketVec_psi2Minus, ketVec_psi2Plus, map_smul, map_sub, hZc0, hZc1, sub_neg_eq_add]
    norm_num
  · rw [ketVec_psi2Plus, ketVec_psi2Minus, map_smul, map_add, hZc0, hZc1, ← sub_eq_add_neg]
    norm_num

end QubitRealAndFigure1

/-! ### General Complex Inner-Product Qubit States and Bloch-Sphere Freedom -/

section QubitComplexAndBlochSphere

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Candidate maximal qubit vector `Φ₂⁻` for complex overlap `⟪c 0, c 1⟫_ℂ = s * e^{i θ}` with
`s ∈ [0, 1)`: `(1 / √(2 * (1 - s))) • (1, -e^{-i θ})`. -/
noncomputable def phi2Minus (s θ : ℝ) : Fin 2 → ℂ :=
  equiangularPhaseMaximalVec 2 ![1, -Complex.exp (-((θ : ℂ) * Complex.I))] (-s)

theorem phi2Minus_def (s θ : ℝ) :
    phi2Minus s θ =
      equiangularPhaseMaximalVec 2 ![1, -Complex.exp (-((θ : ℂ) * Complex.I))] (-s) := rfl

@[simp, grind =] theorem phi2Minus_zero (s θ : ℝ) :
    phi2Minus s θ 0 = ((Real.sqrt (1 / (2 * (1 - s))) : ℝ) : ℂ) := by
  simp [phi2Minus, sub_eq_add_neg]; ring_nf

@[simp, grind =] theorem phi2Minus_one (s θ : ℝ) :
    phi2Minus s θ 1 =
      -((Real.sqrt (1 / (2 * (1 - s))) : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
  simp [phi2Minus, sub_eq_add_neg]; ring_nf

/-- Candidate maximal qubit vector `Φ₂⁺` for complex overlap `⟪c 0, c 1⟫_ℂ = s * e^{i θ}` with
`s ∈ (-1, 0]`: `(1 / √(2 * (1 + s))) • (1, e^{-i θ})`. -/
noncomputable def phi2Plus (s θ : ℝ) : Fin 2 → ℂ :=
  equiangularPhaseMaximalVec 2 ![1, Complex.exp (-((θ : ℂ) * Complex.I))] s

theorem phi2Plus_def (s θ : ℝ) :
    phi2Plus s θ =
      equiangularPhaseMaximalVec 2 ![1, Complex.exp (-((θ : ℂ) * Complex.I))] s := rfl

@[simp, grind =] theorem phi2Plus_zero (s θ : ℝ) :
    phi2Plus s θ 0 = ((Real.sqrt (1 / (2 * (1 + s))) : ℝ) : ℂ) := by
  simp only [phi2Plus, equiangularPhaseMaximalVec_apply, Matrix.cons_val_zero, mul_one]
  norm_num

@[simp, grind =] theorem phi2Plus_one (s θ : ℝ) :
    phi2Plus s θ 1 =
      ((Real.sqrt (1 / (2 * (1 + s))) : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
  simp only [phi2Plus, equiangularPhaseMaximalVec_apply, Matrix.cons_val_one]
  norm_num

private lemma norm_exp_neg_mul_I (θ : ℝ) :
    ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
  have h : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma conjugate_rankOne_isometry (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    (U.toLinearEquiv : H →ₗ[ℂ] H) *
        (InnerProductSpace.rankOne ℂ x x : H →ₗ[ℂ] H) *
        (U.symm.toLinearEquiv : H →ₗ[ℂ] H) =
      (InnerProductSpace.rankOne ℂ (U x) (U x) : H →ₗ[ℂ] H) := by
  ext y
  change U (⟪x, U.symm y⟫_ℂ • x) = ⟪U x, y⟫_ℂ • U x
  rw [map_smul, ← U.inner_map_map x (U.symm y), LinearIsometryEquiv.apply_symm_apply]

variable [FiniteDimensional ℂ H]

/-- Maximality of `phi2Minus s θ` for general complex inner product
`⟪c 0, c 1⟫_ℂ = s * e^{i θ}` with `s ∈ [0, 1)`. -/
theorem qubit_complex_inner_maximal_minus (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_ge : 0 ≤ s) (hs_lt : s < 1)
    (θ : ℝ) (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - s ∧
      superpositionGramMatrix c *ᵥ phi2Minus s θ =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • phi2Minus s θ ∧
      (∀ i : Fin 2, majorizationVec (superpositionGramMatrix c) (phi2Minus s θ) i = 1 / 2) ∧
      IsUniformProtocolMaximal c (phi2Minus s θ) ∧
      IsMaximalSuperpositionState c (phi2Minus s θ) ∧
      IsMixedMaximalSuperpositionState c (phi2Minus s θ) := by
  let u : Fin 2 → ℂ := ![1, -Complex.exp (-((θ : ℂ) * Complex.I))]
  have hu : ∀ i : Fin 2, ‖u i‖ = 1 := fun i ↦ by
    fin_cases i
    · simp [u]
    · simp [u, norm_exp_neg_mul_I]
  have hr_gt : 1 / (1 - (2 : ℝ)) < -s := by linarith
  have hr_le : -s ≤ 0 := neg_nonpos.mpr hs_ge
  have hstar_exp : star (-Complex.exp (-((θ : ℂ) * Complex.I))) =
      -Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [star_neg, Complex.star_def, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  have hgram : superpositionGramMatrix c = equiangularPhaseGram u (-s) := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    fin_cases i <;> fin_cases j
    · simp [inner_self_eq_norm_sq_to_K, hc 0]
    · change ⟪c 0, c 1⟫_ℂ = if (0 : Fin 2) = 1 then 1 else ↑(-s) * u 0 * star (u 1)
      simp only [Fin.reduceEq, ↓reduceIte, u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs_inner, hstar_exp]
      push_cast
      ring
    · change ⟪c 1, c 0⟫_ℂ = if (1 : Fin 2) = 0 then 1 else ↑(-s) * u 1 * star (u 0)
      simp only [Fin.reduceEq, ↓reduceIte, u, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
        mul_one]
      rw [← inner_conj_symm (c 1) (c 0), hs_inner]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg]
      push_cast
      ring
    · simp [inner_self_eq_norm_sq_to_K, hc 1]
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 - s := by
    rw [superpositionGramMatrix_fin_two_minEigenvalue c hc, hs_inner, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hs_ge]
  obtain ⟨heig, hmaj, humax, hpmax, hmmax⟩ :=
    equiangular_phase_maximal_state (by norm_num : 2 ≤ 2) c hc hc_span hu hr_gt hr_le hgram
  exact ⟨hmin, heig, hmaj, humax, hpmax, hmmax⟩

/-- Maximality of `phi2Plus s θ` for general complex inner product
`⟪c 0, c 1⟫_ℂ = s * e^{i θ}` with `s ∈ (-1, 0]`. -/
theorem qubit_complex_inner_maximal_plus (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {s : ℝ} (hs_gt : -1 < s) (hs_le : s ≤ 0)
    (θ : ℝ) (hs_inner : ⟪c 0, c 1⟫_ℂ = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + s ∧
      superpositionGramMatrix c *ᵥ phi2Plus s θ =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • phi2Plus s θ ∧
      (∀ i : Fin 2, majorizationVec (superpositionGramMatrix c) (phi2Plus s θ) i = 1 / 2) ∧
      IsUniformProtocolMaximal c (phi2Plus s θ) ∧
      IsMaximalSuperpositionState c (phi2Plus s θ) ∧
      IsMixedMaximalSuperpositionState c (phi2Plus s θ) := by
  let u : Fin 2 → ℂ := ![1, Complex.exp (-((θ : ℂ) * Complex.I))]
  have hu : ∀ i : Fin 2, ‖u i‖ = 1 := fun i ↦ by
    fin_cases i
    · simp [u]
    · simp [u, norm_exp_neg_mul_I]
  have hr_gt : 1 / (1 - (2 : ℝ)) < s := by linarith
  have hstar_exp : star (Complex.exp (-((θ : ℂ) * Complex.I))) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  have hgram : superpositionGramMatrix c = equiangularPhaseGram u s := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    fin_cases i <;> fin_cases j
    · simp [inner_self_eq_norm_sq_to_K, hc 0]
    · change ⟪c 0, c 1⟫_ℂ = if (0 : Fin 2) = 1 then 1 else ↑s * u 0 * star (u 1)
      simp only [Fin.reduceEq, ↓reduceIte, u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs_inner, hstar_exp]
      ring
    · change ⟪c 1, c 0⟫_ℂ = if (1 : Fin 2) = 0 then 1 else ↑s * u 1 * star (u 0)
      simp only [Fin.reduceEq, ↓reduceIte, u, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
        mul_one]
      rw [← inner_conj_symm (c 1) (c 0), hs_inner]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg]
    · simp [inner_self_eq_norm_sq_to_K, hc 1]
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + s := by
    rw [superpositionGramMatrix_fin_two_minEigenvalue c hc, hs_inner, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonpos hs_le]
    ring
  obtain ⟨heig, hmaj, humax, hpmax, hmmax⟩ :=
    equiangular_phase_maximal_state (by norm_num : 2 ≤ 2) c hc hc_span hu hr_gt hs_le hgram
  exact ⟨hmin, heig, hmaj, humax, hpmax, hmmax⟩

/-- Universal qubit existence: for every linearly independent normalized qubit basis
`c : Fin 2 → H`, there exists a maximal superposition state (both uniform-protocol and mixed-state
maximal). -/
theorem exists_qubit_maximal_state (c : Fin 2 → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤) :
    ∃ ψ : Fin 2 → ℂ,
      IsUniformProtocolMaximal c ψ ∧
      IsMaximalSuperpositionState c ψ ∧
      IsMixedMaximalSuperpositionState c ψ := by
  set z : ℂ := ⟪c 0, c 1⟫_ℂ
  set s : ℝ := ‖z‖
  set θ : ℝ := z.arg
  have hs_ge : 0 ≤ s := norm_nonneg z
  have hs_lt : s < 1 := norm_inner_lt_one_of_linearIndependent c hc hc_li
  have hz_eq : z = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  obtain ⟨_, _, _, humax, hpmax, hmmax⟩ :=
    qubit_complex_inner_maximal_minus c hc hc_span hs_ge hs_lt θ hz_eq
  exact ⟨phi2Minus s θ, humax, hpmax, hmmax⟩

/-- Non-vacuity realization: for every `s ∈ (-1, 1)` and `θ : ℝ`, there exists a normalized basis
`c : Fin 2 → EuclideanSpace ℂ (Fin 2)` with `⟪c 0, c 1⟫_ℂ = s * e^{i θ}`. -/
theorem exists_qubit_complex_inner_basis {s : ℝ} (hs_gt : -1 < s) (hs_lt : s < 1) (θ : ℝ) :
    ∃ c : Fin 2 → EuclideanSpace ℂ (Fin 2),
      (∀ i, ‖c i‖ = 1) ∧ LinearIndependent ℂ c ∧
        Submodule.span ℂ (Set.range c) = ⊤ ∧
        ⟪c 0, c 1⟫_ℂ = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  let u : Fin 2 → ℂ := ![1, -Complex.exp (-((θ : ℂ) * Complex.I))]
  have hu : ∀ i : Fin 2, ‖u i‖ = 1 := fun i ↦ by
    fin_cases i
    · simp [u]
    · simp [u, norm_exp_neg_mul_I]
  have hr_gt : 1 / (1 - (2 : ℝ)) < -‖s‖ := by
    have habs : ‖s‖ < 1 := abs_lt.mpr ⟨hs_gt, hs_lt⟩
    linarith
  have hr_le : -‖s‖ ≤ 0 := neg_nonpos.mpr (norm_nonneg s)
  have hpd := equiangularPhaseGram_posDef (by norm_num : 2 ≤ 2) hu hr_gt hr_le
  have hdiag : ∀ i : Fin 2, equiangularPhaseGram u (-‖s‖) i i = 1 := fun i ↦ by simp
  obtain ⟨c, hc_norm, hc_li, hc_span, hgram⟩ := exists_basis_of_posDef_diag_eq_one hpd hdiag
  rcases le_total 0 s with hs_nn | hs_np
  · refine ⟨c, hc_norm, hc_li, hc_span, ?_⟩
    rw [← superpositionGramMatrix_apply, hgram, equiangularPhaseGram_apply]
    simp only [Fin.reduceEq, ↓reduceIte, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_of_nonneg hs_nn]
    rw [star_neg, Complex.star_def, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    push_cast
    ring
  · let u' : Fin 2 → ℂ := ![1, Complex.exp (-((θ : ℂ) * Complex.I))]
    have hu' : ∀ i : Fin 2, ‖u' i‖ = 1 := fun i ↦ by
      fin_cases i
      · simp [u']
      · simp [u', norm_exp_neg_mul_I]
    have hpd' := equiangularPhaseGram_posDef (by norm_num : 2 ≤ 2) hu' (by linarith) hs_np
    have hdiag' : ∀ i : Fin 2, equiangularPhaseGram u' s i i = 1 := fun i ↦ by simp
    obtain ⟨c', hc'_norm, hc'_li, hc'_span, hgram'⟩ :=
      exists_basis_of_posDef_diag_eq_one hpd' hdiag'
    refine ⟨c', hc'_norm, hc'_li, hc'_span, ?_⟩
    rw [← superpositionGramMatrix_apply, hgram', equiangularPhaseGram_apply]
    simp only [Fin.reduceEq, ↓reduceIte, u', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    ring

private lemma adjoint_mul_linearMap (A B : H →ₗ[ℂ] H) :
    LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A :=
  LinearMap.adjoint_comp A B

private lemma superpositionConvertible_map_of_isometry {d : ℕ} (c c' : Fin d → H)
    (U : H ≃ₗᵢ[ℂ] H) (hU : ∀ i : Fin d, c' i = U (c i)) {ρ σ : H →ₗ[ℂ] H}
    (hconv : SuperpositionConvertible c ρ σ) :
    SuperpositionConvertible c'
      ((U.toLinearEquiv : H →ₗ[ℂ] H) * ρ * (U.symm.toLinearEquiv : H →ₗ[ℂ] H))
      ((U.toLinearEquiv : H →ₗ[ℂ] H) * σ * (U.symm.toLinearEquiv : H →ₗ[ℂ] H)) := by
  obtain ⟨m, K, hK, rfl⟩ := hconv
  let uL : H →ₗ[ℂ] H := (U.toLinearEquiv : H →ₗ[ℂ] H)
  let uR : H →ₗ[ℂ] H := (U.symm.toLinearEquiv : H →ₗ[ℂ] H)
  have hadj_U : LinearMap.adjoint uL = uR := by
    symm
    refine (LinearMap.eq_adjoint_iff uR uL).mpr fun x y ↦ ?_
    change ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ
    rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]
  have hadj_symm : LinearMap.adjoint uR = uL := by
    symm
    refine (LinearMap.eq_adjoint_iff uL uR).mpr fun x y ↦ ?_
    change ⟪U x, y⟫_ℂ = ⟪x, U.symm y⟫_ℂ
    rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]
  have hUU : uL * uR = 1 := by ext x; simp [uL, uR]
  have hU'U : uR * uL = 1 := by ext x; simp [uL, uR]
  let K' : Fin m → (H →ₗ[ℂ] H) := fun i ↦ uL * K i * uR
  have htp' : QuantumInformation.IsTracePreservingKraus K' := by
    rw [QuantumInformation.isTracePreservingKraus_iff]
    have hterm : ∀ i : Fin m, LinearMap.adjoint (K' i) * K' i =
        uL * (LinearMap.adjoint (K i) * K i) * uR := fun i ↦ by
      dsimp [K']
      rw [adjoint_mul_linearMap, adjoint_mul_linearMap, hadj_symm, hadj_U]
      calc
        uL * LinearMap.adjoint (K i) * uR * (uL * K i * uR) =
          uL * LinearMap.adjoint (K i) * (uR * uL) * K i * uR := by simp only [mul_assoc]
        _ = uL * (LinearMap.adjoint (K i) * K i) * uR := by
          rw [hU'U, mul_one]; simp only [mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hK.1.sum_adjoint_mul_eq_one, mul_one, hUU]
  have hfree' : ∀ i : Fin m, IsSuperpositionFreeKrausOp c' (K' i) := fun i ↦ by
    obtain ⟨f, α, hKi⟩ := hK.2 i
    refine ⟨f, α, fun j ↦ ?_⟩
    change U (K i (U.symm (c' j))) = α j • c' (f j)
    rw [hU j, LinearIsometryEquiv.symm_apply_apply, hKi j, map_smul, hU (f j)]
  refine ⟨m, K', ⟨htp', hfree'⟩, ?_⟩
  rw [QuantumInformation.krausApply_def, QuantumInformation.krausApply_def, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [K']
  rw [adjoint_mul_linearMap, adjoint_mul_linearMap, hadj_symm, hadj_U]
  calc
    uL * K i * uR * (uL * ρ * uR) * (uL * LinearMap.adjoint (K i) * uR) =
      uL * K i * (uR * uL) * ρ * (uR * uL) * LinearMap.adjoint (K i) * uR := by
      simp only [mul_assoc]
    _ = uL * (K i * ρ * LinearMap.adjoint (K i)) * uR := by
      rw [hU'U, mul_one, mul_one]; simp only [mul_assoc]

private lemma isMaximal_of_isometry {d : ℕ} (c c' : Fin d → H) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ i : Fin d, c' i = U (c i)) {ψ : Fin d → ℂ}
    (hmax : IsMaximalSuperpositionState c ψ) :
    IsMaximalSuperpositionState c' ψ := by
  have hket : ∀ φ : Fin d → ℂ, ketVec c' φ = U (ketVec c φ) := fun φ ↦ by
    simp only [ketVec_def, hU, map_sum, map_smul]
  refine ⟨by rw [hket, U.norm_map, hmax.1], fun φ hφ ↦ ?_⟩
  have hconv := superpositionConvertible_map_of_isometry c c' U hU
    (hmax.2 φ (by rwa [← U.norm_map, ← hket]))
  rwa [conjugate_rankOne_isometry, conjugate_rankOne_isometry, ← hket ψ, ← hket φ] at hconv

private lemma isMixedMaximal_of_isometry {d : ℕ} (c c' : Fin d → H) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ i : Fin d, c' i = U (c i)) {ψ : Fin d → ℂ}
    (hmax : IsMixedMaximalSuperpositionState c ψ) :
    IsMixedMaximalSuperpositionState c' ψ := by
  have hket : ketVec c' ψ = U (ketVec c ψ) := by simp only [ketVec_def, hU, map_sum, map_smul]
  refine ⟨by rw [hket, U.norm_map, hmax.1], fun σ hσ ↦ ?_⟩
  let uL : H →ₗ[ℂ] H := (U.toLinearEquiv : H →ₗ[ℂ] H)
  let uR : H →ₗ[ℂ] H := (U.symm.toLinearEquiv : H →ₗ[ℂ] H)
  have hUU : uL * uR = 1 := by ext x; simp [uL, uR]
  have hadj_symm : LinearMap.adjoint uR = uL := by
    symm
    refine (LinearMap.eq_adjoint_iff uL uR).mpr fun x y ↦ ?_
    change ⟪U x, y⟫_ℂ = ⟪x, U.symm y⟫_ℂ
    rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]
  have htp_unitary : QuantumInformation.IsTracePreservingKraus (fun _ : Unit ↦ uR) := by
    rw [QuantumInformation.isTracePreservingKraus_iff, Fintype.sum_unique, hadj_symm, hUU]
  have hσ_conj : QuantumInformation.IsDensityOperator (uR * σ * uL) := by
    simpa [QuantumInformation.krausApply_def, hadj_symm] using
      htp_unitary.isDensityOperator_krausApply hσ
  have hconv := superpositionConvertible_map_of_isometry c c' U hU (hmax.2 (uR * σ * uL) hσ_conj)
  have hconj_σ : uL * (uR * σ * uL) * uR = σ := by
    calc
      uL * (uR * σ * uL) * uR = (uL * uR) * σ * (uL * uR) := by simp only [mul_assoc]
      _ = σ := by rw [hUU, one_mul, mul_one]
  rwa [conjugate_rankOne_isometry, ← hket, hconj_σ] at hconv

/-- Bloch-sphere unitary orientation invariance: if a unitary map `U : H ≃ₗᵢ[ℂ] H` relates two
bases by `c' i = U (c i)`, then `c'` and `c` have identical Gram matrices and identical maximal
superposition coordinate vectors. -/
theorem bloch_sphere_unitary_invariance {d : ℕ} (c c' : Fin d → H) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ i : Fin d, c' i = U (c i)) :
    superpositionGramMatrix c' = superpositionGramMatrix c ∧
      ∀ ψ : Fin d → ℂ,
        (IsUniformProtocolMaximal c' ψ ↔ IsUniformProtocolMaximal c ψ) ∧
        (IsMaximalSuperpositionState c' ψ ↔ IsMaximalSuperpositionState c ψ) ∧
        (IsMixedMaximalSuperpositionState c' ψ ↔ IsMixedMaximalSuperpositionState c ψ) := by
  have hgram : superpositionGramMatrix c' = superpositionGramMatrix c := by
    ext i j
    rw [superpositionGramMatrix_apply, superpositionGramMatrix_apply, hU i, hU j, U.inner_map_map]
  have hU_symm : ∀ i : Fin d, c i = U.symm (c' i) := fun i ↦ by
    rw [hU i, LinearIsometryEquiv.symm_apply_apply]
  have hnorm_ket : ∀ φ : Fin d → ℂ, ‖ketVec c' φ‖ = ‖ketVec c φ‖ := fun φ ↦ by
    have hket : ketVec c' φ = U (ketVec c φ) := by simp only [ketVec_def, hU, map_sum, map_smul]
    rw [hket, U.norm_map]
  refine ⟨hgram, fun ψ ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [isUniformProtocolMaximal_iff, isUniformProtocolConvertible_iff, hnorm_ket, hgram]
  · exact ⟨isMaximal_of_isometry c' c U.symm hU_symm, isMaximal_of_isometry c c' U hU⟩
  · exact ⟨isMixedMaximal_of_isometry c' c U.symm hU_symm, isMixedMaximal_of_isometry c c' U hU⟩

/-- Concrete `-4 / 5` Bloch-sphere orientation witness: in `ℂ²` with computational basis `e₀, e₁`,
the aligned basis `c = (e₀, -4/5 e₀ + 3/5 e₁)` and the rotated basis
`c' = (2/√5 e₀ - 1/√5 e₁, -1/√5 e₀ + 2/√5 e₁)` satisfy `⟪c 0, c 1⟫ = ⟪c' 0, c' 1⟫ = -4/5`,
share the same Gram matrix, are related by a unitary `U` (`c' i = U (c i)`), and for `c'` the
maximal superposition state `ketVec c' (psi2Plus (-4/5)) = √(5/2) • (c' 0 + c' 1)` coincides
with the maximally coherent state `(1/√2) • (e₀ + e₁)`. -/
theorem bloch_sphere_four_fifths_witness :
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let c : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![e₀, ((-4 / 5 : ℝ) : ℂ) • e₀ + ((3 / 5 : ℝ) : ℂ) • e₁]
    let c' : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![((2 / Real.sqrt 5 : ℝ) : ℂ) • e₀ - ((1 / Real.sqrt 5 : ℝ) : ℂ) • e₁,
        ((-(1 / Real.sqrt 5) : ℝ) : ℂ) • e₀ + ((2 / Real.sqrt 5 : ℝ) : ℂ) • e₁]
    (∀ i, ‖c i‖ = 1) ∧ (∀ i, ‖c' i‖ = 1) ∧
      LinearIndependent ℂ c ∧ Submodule.span ℂ (Set.range c) = ⊤ ∧
      LinearIndependent ℂ c' ∧ Submodule.span ℂ (Set.range c') = ⊤ ∧
      ⟪c 0, c 1⟫_ℂ = ((-4 / 5 : ℝ) : ℂ) ∧ ⟪c' 0, c' 1⟫_ℂ = ((-4 / 5 : ℝ) : ℂ) ∧
      superpositionGramMatrix c' = superpositionGramMatrix c ∧
      (∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ i, c' i = U (c i)) ∧
      ketVec c' (psi2Plus (-4 / 5)) = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • (e₀ + e₁) ∧
      IsMaximalSuperpositionState c (psi2Plus (-4 / 5)) ∧
      IsMaximalSuperpositionState c' (psi2Plus (-4 / 5)) ∧
      IsMixedMaximalSuperpositionState c (psi2Plus (-4 / 5)) ∧
      IsMixedMaximalSuperpositionState c' (psi2Plus (-4 / 5)) := by
  dsimp only
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let c : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![e₀, ((-4 / 5 : ℝ) : ℂ) • e₀ + ((3 / 5 : ℝ) : ℂ) • e₁]
  let c' : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![((2 / Real.sqrt 5 : ℝ) : ℂ) • e₀ - ((1 / Real.sqrt 5 : ℝ) : ℂ) • e₁,
      ((-(1 / Real.sqrt 5) : ℝ) : ℂ) • e₀ + ((2 / Real.sqrt 5 : ℝ) : ℂ) • e₁]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_ne : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  have hc_norm : ∀ i, ‖c i‖ = 1 := fun i ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [c, e₀, e₁]; norm_num
  have hc'_norm : ∀ i, ‖c' i‖ = 1 := fun i ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [c', e₀, e₁, div_pow, hs5] <;> norm_num
  have hc01 : ⟪c 0, c 1⟫_ℂ = ((-4 / 5 : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [c, e₀, e₁]
  have hc'01 : ⟪c' 0, c' 1⟫_ℂ = ((-4 / 5 : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [c', e₀, e₁]
    have hs5c : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by norm_cast
    have hs5c_ne : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs5_ne
    field_simp
    rw [hs5c]
    ring
  have hgram : superpositionGramMatrix c' = superpositionGramMatrix c := by
    ext i j
    rw [superpositionGramMatrix_apply, superpositionGramMatrix_apply]
    fin_cases i <;> fin_cases j
    · simp [inner_self_eq_norm_sq_to_K, hc_norm 0, hc'_norm 0]
    · exact hc'01.trans hc01.symm
    · change ⟪c' 1, c' 0⟫_ℂ = ⟪c 1, c 0⟫_ℂ
      rw [← inner_conj_symm (c' 1) (c' 0), ← inner_conj_symm (c 1) (c 0), hc'01, hc01]
    · simp [inner_self_eq_norm_sq_to_K, hc_norm 1, hc'_norm 1]
  let a : ℂ := ((2 / Real.sqrt 5 : ℝ) : ℂ)
  let b : ℂ := ((1 / Real.sqrt 5 : ℝ) : ℂ)
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, b], ![-b, a]]
  have ha_star : starRingEnd ℂ a = a := Complex.conj_ofReal _
  have hb_star : starRingEnd ℂ b = b := Complex.conj_ofReal _
  have ha2b2 : a * a + b * b = 1 := by
    dsimp [a, b]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hr : (2 / Real.sqrt 5) * (2 / Real.sqrt 5) + (1 / Real.sqrt 5) * (1 / Real.sqrt 5) =
        5 / Real.sqrt 5 ^ 2 := by ring
    rw [hr, hs5, div_self (by norm_num)]
    exact Complex.ofReal_one
  have hMHM : Mᴴ * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha_star,
        hb_star] using ha2b2
    · simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha_star,
        hb_star] using add_neg_eq_zero.mpr (mul_comm a b)
    · simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha_star,
        hb_star] using add_neg_eq_zero.mpr (mul_comm b a)
    · simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha_star,
        hb_star] using (add_comm (b * b) (a * a)).trans ha2b2
  have hMMH : M * Mᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha_star,
        hb_star] using ha2b2
    · simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha_star,
        hb_star] using neg_add_eq_zero.mpr (mul_comm a b)
    · simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha_star,
        hb_star] using neg_add_eq_zero.mpr (mul_comm b a)
    · simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha_star,
        hb_star] using (add_comm (b * b) (a * a)).trans ha2b2
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
      invFun := fun y ↦ WithLp.toLp 2 (Mᴴ *ᵥ y.ofLp)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_smul]
      left_inv := fun x ↦ by
        apply WithLp.ofLp_injective 2
        change Mᴴ *ᵥ (M *ᵥ x.ofLp) = x.ofLp
        rw [Matrix.mulVec_mulVec, hMHM, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        apply WithLp.ofLp_injective 2
        change M *ᵥ (Mᴴ *ᵥ y.ofLp) = y.ofLp
        rw [Matrix.mulVec_mulVec, hMMH, Matrix.one_mulVec]
      norm_map' := fun x ↦ by
        have hsq : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
          have h1 : ((‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 : ℝ) : ℂ) =
              star (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
            rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
            simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq]
          have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = star x.ofLp ⬝ᵥ x.ofLp := by
            rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
            simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq]
          have h3 : star (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hMHM,
              Matrix.one_mulVec]
          exact Complex.ofReal_injective (h1.trans (h3.trans h2.symm))
        change ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ = ‖x‖
        nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ x.ofLp)), norm_nonneg x] }
  have hUc : ∀ i : Fin 2, c' i = U (c i) := fun i ↦ by
    apply WithLp.ofLp_injective 2
    fin_cases i
    · ext j; fin_cases j <;> simp [c, c', e₀, e₁, U, M, a, b, dotProduct]
    · ext j; fin_cases j <;>
        simp [c, c', e₀, e₁, U, M, a, b, dotProduct, Fin.sum_univ_two] <;> ring
  have hc_li : LinearIndependent ℂ c := by
    rw [← Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℂ) (v := c), ← superpositionGramMatrix_def]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_superpositionGramMatrix c)
      fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ (superpositionGramMatrix c *ᵥ v) =
        ((‖v 0 - (4 / 5 : ℂ) * v 1‖ ^ 2 + (9 / 25 : ℝ) * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      have h01 : superpositionGramMatrix c 0 1 = (-4 / 5 : ℂ) := by
        rw [superpositionGramMatrix_apply, hc01]; push_cast; ring
      have h10 : superpositionGramMatrix c 1 0 = (-4 / 5 : ℂ) := by
        rw [superpositionGramMatrix_apply, ← inner_conj_symm, hc01, Complex.conj_ofReal]
        push_cast; ring
      rw [dotProduct, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two, superpositionGramMatrix_diag_eq_one c hc_norm 0,
        superpositionGramMatrix_diag_eq_one c hc_norm 1, h01, h10]
      have hsq1 : ((‖v 0 - (4 / 5 : ℂ) * v 1‖ ^ 2 : ℝ) : ℂ) =
          star (v 0 - (4 / 5 : ℂ) * v 1) * (v 0 - (4 / 5 : ℂ) * v 1) :=
        (star_mul_self_eq_ofReal_norm_sq _).symm
      have hsq2 : ((‖v 1‖ ^ 2 : ℝ) : ℂ) = star (v 1) * v 1 :=
        (star_mul_self_eq_ofReal_norm_sq _).symm
      rw [Complex.ofReal_add, Complex.ofReal_mul, hsq1, hsq2]
      push_cast
      simp only [Pi.star_apply, star_sub, star_mul,
        show star (4 / 5 : ℂ) = (4 / 5 : ℂ) by norm_num]
      ring
    rw [hquad]
    have hpos : 0 < ‖v 0 - (4 / 5 : ℂ) * v 1‖ ^ 2 + (9 / 25 : ℝ) * ‖v 1‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h1_nn : 0 ≤ ‖v 0 - (4 / 5 : ℂ) * v 1‖ ^ 2 := by positivity
      have h2_nn : 0 ≤ (9 / 25 : ℝ) * ‖v 1‖ ^ 2 := by positivity
      have h1 : ‖v 0 - (4 / 5 : ℂ) * v 1‖ ^ 2 = 0 := by linarith
      have h2 : (9 / 25 : ℝ) * ‖v 1‖ ^ 2 = 0 := by linarith
      have hv1 : v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have hv0 : v 0 = 0 := by
        have hsub0 : v 0 - (4 / 5 : ℂ) * v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
        rwa [hv1, mul_zero, sub_zero] at hsub0
      exact hv (funext fun i ↦ by fin_cases i <;> [exact hv0; exact hv1])
    exact Complex.pos_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact hpos, by rw [Complex.ofReal_im]⟩
  have hc_span : Submodule.span ℂ (Set.range c) = ⊤ :=
    hc_li.span_eq_top_of_card_eq_finrank (by simp)
  have hc'_li : LinearIndependent ℂ c' := by
    rw [← Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℂ) (v := c'),
      ← superpositionGramMatrix_def, hgram, superpositionGramMatrix_def,
      Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℂ) (v := c)]
    exact hc_li
  have hc'_span : Submodule.span ℂ (Set.range c') = ⊤ :=
    hc'_li.span_eq_top_of_card_eq_finrank (by simp)
  have hket_coh : ketVec c' (psi2Plus (-4 / 5)) =
      ((Real.sqrt (1 / 2) : ℝ) : ℂ) • (e₀ + e₁) := by
    rw [ketVec_psi2Plus]
    have hc'sum : c' 0 + c' 1 = ((1 / Real.sqrt 5 : ℝ) : ℂ) • (e₀ + e₁) := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [c', e₀, e₁] <;> ring
    rw [hc'sum, smul_smul, ← Complex.ofReal_mul]
    have hsqrt_eq : Real.sqrt (1 / (2 * (1 + (-4 / 5)))) * (1 / Real.sqrt 5) =
        Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity)), mul_pow,
        Real.sq_sqrt (by norm_num), div_pow, one_pow, hs5]
      norm_num
    rw [hsqrt_eq]
  obtain ⟨_, _, _, _, hmax_p, hmax_m⟩ :=
    qubit_real_maximal_pos c hc_norm hc_span (by norm_num) (by norm_num) hc01
  obtain ⟨_, _, _, _, hmax'_p, hmax'_m⟩ :=
    qubit_real_maximal_pos c' hc'_norm hc'_span (by norm_num) (by norm_num) hc'01
  exact ⟨hc_norm, hc'_norm, hc_li, hc_span, hc'_li, hc'_span, hc01, hc'01, hgram,
    ⟨U, hUc⟩, hket_coh, hmax_p, hmax'_p, hmax_m, hmax'_m⟩

end QubitComplexAndBlochSphere

end Papers.arxiv_2111_05690
