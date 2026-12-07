module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Andrzej Jarosz, "Cleaning
   large-dimensional covariance matrices for correlated samples", arXiv:2107.01352,
   https://arxiv.org/abs/2107.01352, DOI: https://doi.org/10.1103/PhysRevE.105.034136. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01352.GeneralizedMP
public import Papers.arxiv_2107_01352.KernelCrossVal
public import Papers.arxiv_2107_01352.KmsTransform

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Shrinkage for Correlated Samples, Ledoit--Peche Specialization, and Bimodal Witness

Formalization of Sections IV.A--IV.B, the end-to-end Epanechnikov kernel RIE of Section IV.D, the
Frobenius-ratio oracle bounds of Section VI, and the joint bimodal-population / KMS-autocorrelation
witness of Z. Burda and A. Jarosz, *"Cleaning large-dimensional covariance matrices for correlated
samples"* (`arXiv:2107.01352`, DOI `10.1103/PhysRevE.105.034136`), under standard Lean axioms.

## Main declarations

* Nonlinear shrinkage (Eq. (47)--Eq. (52), line 396): `asymptoticOverlap`,
  `integral_asymptoticOverlap`, `integral_mul_asymptoticOverlap`, `shrinkageAlpha`, `shrinkageBeta`,
  `shrinkageU`, `shrinkageFactor`, `shrunkEigenvalue`, `nonlinearShrinkage_eq_oracle_integral`,
  `nonlinearShrinkage_densityHilbert_eq_oracle_integral`, `tendsto_shrunkEigenvalue_classical`.
* Ledoit--Peche, kernel RIE & Frobenius (Eq. (53), Eq. (63)): `identityChi`,
  `ledoitPecheFactor`, `shrunkEigenvalue_identityChi_marchenkoPastur_bulk`,
  `kernelShrunkEigenvalues`, `kernelNonlinearRIE`, `posDef_kernelNonlinearRIE_identityChi`,
  `frobeniusRatio_oracleRIE_bounds`, `frobeniusRatio_oracleRIE_lt_one_iff`.
* Non-degenerate intended-domain witness: `bimodalPopMeasure`,
  `exists_nonlinearShrinkage_bimodal_expDecay_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.01352`), Sections IV.A--IV.B
(lines 324–407), Section IV.D (lines 466–467), and Section VI (Eq. (63), lines
504–508, 627–639).

## Formalization Notes

* In `nonlinearShrinkage_eq_oracle_integral` and
  `nonlinearShrinkage_densityHilbert_eq_oracle_integral`, the limiting generalized Marchenko--Pastur
  subordination relation `scalarMTransform ρ_C Z = m` is taken as an explicit hypothesis matching
  the paper's use of `[V, BJW, BBP, JNPWZ]` for general correlated samples $A$; see
  `GeneralizedMP.lean` (`scalarMTransform_generalizedMarchenkoPasturMeasure_subord`,
  `sandwichData_one_tendsto_ae_generalizedMarchenkoPastur`) for the finite-$N$ derivation in the
  uncorrelated case $A = \mathbb{I}_T$, and `exists_nonlinearShrinkage_bimodal_expDecay_witness` for
  a joint non-degenerate bimodal/KMS witness.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Real Topology

namespace Papers.arxiv_2107_01352

/-! ### 1. Asymptotic Eigenvector Overlaps and Main Nonlinear Shrinkage Formula -/

private lemma re_ofReal_add_I_mul (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    add_zero]

private lemma im_ofReal_add_I_mul (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by
  simp only [add_im, ofReal_im, zero_add, mul_im, I_re, I_im, ofReal_re, one_mul, mul_zero]

/-- Asymptotic eigenvector overlap kernel (Eq. (47))
$(\pi \rho_{\mathrm{val}})^{-1}\,\mathrm{Im}\!\left(\frac{Z}{\lambda (Z - c)}\right)$. -/
def asymptoticOverlap (ρ_val lam : ℝ) (Z : ℂ) (c : ℝ) : ℝ :=
  (Real.pi * ρ_val)⁻¹ * ((Z / (lam : ℂ)) * (Z - (c : ℂ))⁻¹).im
theorem asymptoticOverlap_def (ρ_val lam : ℝ) (Z : ℂ) (c : ℝ) : asymptoticOverlap ρ_val lam Z c =
    (Real.pi * ρ_val)⁻¹ * ((Z / (lam : ℂ)) * (Z - (c : ℂ))⁻¹).im := by rw [asymptoticOverlap]
@[simp, grind =] theorem asymptoticOverlap_apply (ρ_val lam : ℝ) (Z : ℂ) (c : ℝ) :
    asymptoticOverlap ρ_val lam Z c = (Real.pi * ρ_val)⁻¹ *
      ((Z / (lam : ℂ)) * (Z - (c : ℂ))⁻¹).im := by rw [asymptoticOverlap_def]

private lemma integrable_sub_ofReal_inv {ρ : Measure ℝ} [IsFiniteMeasure ρ] {Z : ℂ}
    (hZ : Z.im ≠ 0) : Integrable (fun c : ℝ ↦ (Z - (c : ℂ))⁻¹) ρ :=
  (integrable_resolvent_of_im_ne_zero (μ := ρ) hZ).neg.congr (ae_of_all _ fun c ↦ by
    simp only [Pi.neg_apply, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg,
      neg_sub])

private lemma integrable_ofReal_div_sub {ρ : Measure ℝ} [IsFiniteMeasure ρ] {Z : ℂ}
    (hZ : Z.im ≠ 0) : Integrable (fun c : ℝ ↦ (c : ℂ) / (Z - (c : ℂ))) ρ := by
  refine (((integrable_sub_ofReal_inv (ρ := ρ) hZ).const_mul Z).sub (integrable_const 1)).congr ?_
  filter_upwards with c
  have hZc : Z - (c : ℂ) ≠ 0 := fun h ↦ hZ (by simpa using congrArg Complex.im h)
  dsimp only [Pi.sub_apply]; field_simp [hZc]; ring

/-- Integral of `asymptoticOverlap` against `ρ_C` recovers the normalized imaginary part of
$(Z / \lambda) g_{\rho_C}(Z)$ when $\mathrm{Im}\,Z \neq 0$. -/
theorem integral_asymptoticOverlap (ρ_C : Measure ℝ) [IsProbabilityMeasure ρ_C] {ρ_val lam : ℝ}
    {Z : ℂ} (hZ : Z.im ≠ 0) : ∫ c : ℝ, asymptoticOverlap ρ_val lam Z c ∂ρ_C =
      (Real.pi * ρ_val)⁻¹ * ((Z / (lam : ℂ)) * stieltjesTransform ρ_C Z).im := by
  have him : (∫ c : ℝ, ((Z / (lam : ℂ)) * (Z - (c : ℂ))⁻¹).im ∂ρ_C) =
      (∫ c : ℝ, (Z / (lam : ℂ)) * (Z - (c : ℂ))⁻¹ ∂ρ_C).im :=
    Complex.imCLM.integral_comp_comm ((integrable_sub_ofReal_inv hZ).const_mul _)
  simp_rw [asymptoticOverlap_apply, integral_const_mul, him, integral_const_mul,
    ← stieltjesTransform_eq_integral ρ_C Z]

/-- Integral of $c \cdot \mathrm{asymptoticOverlap}$ against `ρ_C` recovers the normalized
imaginary part of $(Z / \lambda) m_{\rho_C}(Z)$ when $\mathrm{Im}\,Z \neq 0$ (Eq. (48)).
-/
theorem integral_mul_asymptoticOverlap (ρ_C : Measure ℝ) [IsProbabilityMeasure ρ_C]
    {ρ_val lam : ℝ} {Z : ℂ} (hZ : Z.im ≠ 0) :
    ∫ c : ℝ, c * asymptoticOverlap ρ_val lam Z c ∂ρ_C =
      (Real.pi * ρ_val)⁻¹ * ((Z / (lam : ℂ)) * scalarMTransform ρ_C Z).im := by
  have him : (∫ c : ℝ, ((Z / (lam : ℂ)) * ((c : ℂ) / (Z - (c : ℂ)))).im ∂ρ_C) =
      (∫ c : ℝ, (Z / (lam : ℂ)) * ((c : ℂ) / (Z - (c : ℂ))) ∂ρ_C).im :=
    Complex.imCLM.integral_comp_comm ((integrable_ofReal_div_sub hZ).const_mul _)
  have hpt (c : ℝ) : c * asymptoticOverlap ρ_val lam Z c =
      (Real.pi * ρ_val)⁻¹ * ((Z / (lam : ℂ)) * ((c : ℂ) / (Z - (c : ℂ)))).im := by
    rw [asymptoticOverlap_apply, mul_left_comm, ← Complex.im_ofReal_mul]; congr 2; ring
  simp_rw [hpt, integral_const_mul, him, integral_const_mul, ← scalarMTransform_eq_integral ρ_C hZ]

/-- Real part $\alpha = q (\pi \lambda h - 1)$ of $u = q m$ (Eq. (51)). -/
def shrinkageAlpha (q lam h_val : ℝ) : ℝ := q * (Real.pi * lam * h_val - 1)
theorem shrinkageAlpha_def (q lam h_val : ℝ) :
    shrinkageAlpha q lam h_val = q * (Real.pi * lam * h_val - 1) := by rw [shrinkageAlpha]
@[simp, grind =] theorem shrinkageAlpha_apply (q lam h_val : ℝ) :
    shrinkageAlpha q lam h_val = q * (Real.pi * lam * h_val - 1) := by rw [shrinkageAlpha_def]

/-- Imaginary part $\beta = q \pi \lambda \rho$ of $u = q m$ (Eq. (51)). -/
def shrinkageBeta (q lam ρ_val : ℝ) : ℝ := q * Real.pi * lam * ρ_val
theorem shrinkageBeta_def (q lam ρ_val : ℝ) :
    shrinkageBeta q lam ρ_val = q * Real.pi * lam * ρ_val := by rw [shrinkageBeta]
@[simp, grind =] theorem shrinkageBeta_apply (q lam ρ_val : ℝ) :
    shrinkageBeta q lam ρ_val = q * Real.pi * lam * ρ_val := by rw [shrinkageBeta_def]

/-- Observable complex auxiliary parameter $u = \alpha + i \beta = q m_E(\lambda - i 0^+)$
(Eq. (50)). -/
def shrinkageU (q lam h_val ρ_val : ℝ) : ℂ :=
  (shrinkageAlpha q lam h_val : ℂ) + Complex.I * (shrinkageBeta q lam ρ_val : ℂ)
theorem shrinkageU_def (q lam h_val ρ_val : ℝ) : shrinkageU q lam h_val ρ_val =
    (shrinkageAlpha q lam h_val : ℂ) + Complex.I * (shrinkageBeta q lam ρ_val : ℂ) := by
  rw [shrinkageU]
@[simp, grind =] theorem shrinkageU_apply (q lam h_val ρ_val : ℝ) : shrinkageU q lam h_val ρ_val =
    (shrinkageAlpha q lam h_val : ℂ) + Complex.I * (shrinkageBeta q lam ρ_val : ℂ) := by
  rw [shrinkageU_def]
theorem shrinkageU_eq_mul (q lam h_val ρ_val : ℝ) : shrinkageU q lam h_val ρ_val =
    (q : ℂ) * ((Real.pi * lam * h_val - 1 : ℂ) + Complex.I * (Real.pi * lam * ρ_val : ℂ)) := by
  rw [shrinkageU_def, shrinkageAlpha_def, shrinkageBeta_def]; push_cast; ring
theorem re_shrinkageU (q lam h_val ρ_val : ℝ) :
    (shrinkageU q lam h_val ρ_val).re = shrinkageAlpha q lam h_val := by
  rw [shrinkageU_def, re_ofReal_add_I_mul]
theorem im_shrinkageU (q lam h_val ρ_val : ℝ) :
    (shrinkageU q lam h_val ρ_val).im = shrinkageBeta q lam ρ_val := by
  rw [shrinkageU_def, im_ofReal_add_I_mul]

/-- Nonlinear shrinkage factor $\mathrm{Im}\,\chi_A(u) / \mathrm{Im}\,u$ (Eq. (52)). -/
def shrinkageFactor (χ_A : ℂ → ℂ) (u : ℂ) : ℝ := (χ_A u).im / u.im
theorem shrinkageFactor_def (χ_A : ℂ → ℂ) (u : ℂ) :
    shrinkageFactor χ_A u = (χ_A u).im / u.im := by rw [shrinkageFactor]
@[simp, grind =] theorem shrinkageFactor_apply (χ_A : ℂ → ℂ) (u : ℂ) :
    shrinkageFactor χ_A u = (χ_A u).im / u.im := by rw [shrinkageFactor_def]

/-- Nonlinearly shrunk eigenvalue $\xi = \lambda\,\mathrm{shrinkageFactor}\,\chi_A\,u$. -/
def shrunkEigenvalue (χ_A : ℂ → ℂ) (q lam h_val ρ_val : ℝ) : ℝ :=
  lam * shrinkageFactor χ_A (shrinkageU q lam h_val ρ_val)
theorem shrunkEigenvalue_def (χ_A : ℂ → ℂ) (q lam h_val ρ_val : ℝ) :
    shrunkEigenvalue χ_A q lam h_val ρ_val =
      lam * shrinkageFactor χ_A (shrinkageU q lam h_val ρ_val) := by rw [shrunkEigenvalue]
@[simp, grind =] theorem shrunkEigenvalue_apply (χ_A : ℂ → ℂ) (q lam h_val ρ_val : ℝ) :
    shrunkEigenvalue χ_A q lam h_val ρ_val =
      lam * shrinkageFactor χ_A (shrinkageU q lam h_val ρ_val) := by rw [shrunkEigenvalue_def]

/-- $S$-transform expression for `shrinkageFactor` when $u \neq -1$. -/
theorem shrinkageFactor_chiTransform_eq_sTransform (ρ_A : Measure ℝ) {u : ℂ} (hu1 : u ≠ -1) :
    shrinkageFactor (chiTransform ρ_A) u = ((u * sTransform ρ_A u) / (1 + u)).im / u.im := by
  rw [shrinkageFactor_def, chiTransform_eq_mul_sTransform ρ_A hu1, div_mul_eq_mul_div]

/-- $S$-transform expression for `shrunkEigenvalue` when $u \neq -1$. -/
theorem shrunkEigenvalue_chiTransform_eq_sTransform (ρ_A : Measure ℝ) (q lam h_val ρ_val : ℝ)
    (hu1 : shrinkageU q lam h_val ρ_val ≠ -1) :
    shrunkEigenvalue (chiTransform ρ_A) q lam h_val ρ_val =
      lam * (((shrinkageU q lam h_val ρ_val * sTransform ρ_A (shrinkageU q lam h_val ρ_val)) /
        (1 + shrinkageU q lam h_val ρ_val)).im / (shrinkageU q lam h_val ρ_val).im) := by
  rw [shrunkEigenvalue_def, shrinkageFactor_chiTransform_eq_sTransform ρ_A hu1]

/-- **Main Nonlinear Shrinkage Theorem**: under $m_{\rho_C}(Z) = m$ at
$Z = \mathrm{mpSubordZ}\,\chi_A\,q\,\lambda\,m$ ($\mathrm{Im}\,Z \neq 0$), the asymptotic overlap
integrates to $1$, $\int c\,\mathcal{O}(\lambda, c)\,d\rho_C(c) = \mathrm{shrunkEigenvalue}$,
and $\xi / \lambda = \mathrm{Im}\,\chi_A(u) / \mathrm{Im}\,u$. -/
theorem nonlinearShrinkage_eq_oracle_integral (ρ_C : Measure ℝ) [IsProbabilityMeasure ρ_C]
    (χ_A : ℂ → ℂ) {q lam ρ_val : ℝ} (hq : 0 < q) (hlam : 0 < lam) (hρ : 0 < ρ_val)
    (h_val : ℝ) :
    let m : ℂ := (Real.pi * lam * h_val - 1 : ℂ) + Complex.I * (Real.pi * lam * ρ_val : ℂ)
    let Z : ℂ := mpSubordZ χ_A q (lam : ℂ) m
    Z.im ≠ 0 → scalarMTransform ρ_C Z = m →
      (∫ c : ℝ, asymptoticOverlap ρ_val lam Z c ∂ρ_C = 1) ∧
      (∫ c : ℝ, c * asymptoticOverlap ρ_val lam Z c ∂ρ_C =
        shrunkEigenvalue χ_A q lam h_val ρ_val) ∧
      (shrunkEigenvalue χ_A q lam h_val ρ_val / lam =
        (χ_A (shrinkageU q lam h_val ρ_val)).im / (shrinkageU q lam h_val ρ_val).im) := by
  intro m Z hZ_im hm_eq; have hpi := Real.pi_pos
  have hqm_eq : (q : ℂ) * m = shrinkageU q lam h_val ρ_val :=
    (shrinkageU_eq_mul q lam h_val ρ_val).symm
  have hqm_ne : (q : ℂ) * m ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    rw [zero_im, hqm_eq, im_shrinkageU, shrinkageBeta_def] at him
    exact (mul_pos (mul_pos (mul_pos hq hpi) hlam) hρ).ne' him
  have hm1_st : (Z / (lam : ℂ)) * stieltjesTransform ρ_C Z = (m + 1) / (lam : ℂ) := by
    have hZst : Z * stieltjesTransform ρ_C Z = m + 1 := by rw [← hm_eq, scalarMTransform_def]; ring
    rw [div_mul_eq_mul_div, hZst]
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_asymptoticOverlap ρ_C hZ_im, hm1_st, Complex.div_ofReal_im, add_im, one_im,
      add_zero, show m.im = Real.pi * lam * ρ_val by dsimp only [m]; simp]
    field_simp [hpi.ne', hρ.ne', hlam.ne']
  · have hZm : (Z / (lam : ℂ)) * m = χ_A (shrinkageU q lam h_val ρ_val) / (q : ℂ) := by
      have hm0 : m ≠ 0 := fun h ↦ hqm_ne (by simp [h])
      dsimp only [Z]; rw [mpSubordZ_apply, hqm_eq]
      field_simp [Complex.ofReal_ne_zero.mpr hlam.ne', hm0, Complex.ofReal_ne_zero.mpr hq.ne']
      rw [← hqm_eq]; field_simp [hm0, Complex.ofReal_ne_zero.mpr hq.ne']
    rw [integral_mul_asymptoticOverlap ρ_C hZ_im, hm_eq, hZm, Complex.div_ofReal_im,
      shrunkEigenvalue_def, shrinkageFactor_def, im_shrinkageU, shrinkageBeta_def]
    field_simp [hq.ne', hpi.ne', hρ.ne', hlam.ne']
  · rw [shrunkEigenvalue_def, shrinkageFactor_def]; field_simp [hlam.ne']

/-- Specialization of `nonlinearShrinkage_eq_oracle_integral` to a sample spectral density `ρ_E`
and its Cauchy principal-value Hilbert transform `densityHilbert ρ_E lam`
(Eq. (50)--Eq. (52)). -/
theorem nonlinearShrinkage_densityHilbert_eq_oracle_integral (ρ_C : Measure ℝ)
    [IsProbabilityMeasure ρ_C] (χ_A : ℂ → ℂ) (ρ_E : ℝ → ℝ) {q lam : ℝ} (hq : 0 < q)
    (hlam : 0 < lam) (hρ : 0 < ρ_E lam) :
    let m : ℂ := (Real.pi * lam * densityHilbert ρ_E lam - 1 : ℂ) +
      Complex.I * (Real.pi * lam * ρ_E lam : ℂ)
    let Z : ℂ := mpSubordZ χ_A q (lam : ℂ) m
    Z.im ≠ 0 → scalarMTransform ρ_C Z = m →
      (∫ c : ℝ, asymptoticOverlap (ρ_E lam) lam Z c ∂ρ_C = 1) ∧
      (∫ c : ℝ, c * asymptoticOverlap (ρ_E lam) lam Z c ∂ρ_C =
        shrunkEigenvalue χ_A q lam (densityHilbert ρ_E lam) (ρ_E lam)) ∧
      (shrunkEigenvalue χ_A q lam (densityHilbert ρ_E lam) (ρ_E lam) / lam =
        (χ_A (shrinkageU q lam (densityHilbert ρ_E lam) (ρ_E lam))).im /
          (shrinkageU q lam (densityHilbert ρ_E lam) (ρ_E lam)).im) :=
  nonlinearShrinkage_eq_oracle_integral ρ_C χ_A hq hlam hρ (densityHilbert ρ_E lam)

/-- Classical limit $q \to 0^+$ of $S_{\rho_A}(u) \to 1$ under unit normalization $m_1 = 1$. -/
theorem tendsto_sTransform_shrinkageU_zero {ρ_A : Measure ℝ} (hρ_A : HasCompactNonzeroMean ρ_A)
    (hm1 : measureMoment ρ_A 1 = 1) {lam ρ_val : ℝ} (h_val : ℝ) :
    Tendsto (fun q : ℝ ↦ sTransform ρ_A (shrinkageU q lam h_val ρ_val)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (sTransform ρ_A) 0 := continuousAt_sTransform_zero hρ_A
  rw [ContinuousAt, sTransform_zero hρ_A, hm1, Complex.ofReal_one, inv_one] at hcont
  have hu : Tendsto (fun q : ℝ ↦ shrinkageU q lam h_val ρ_val) (𝓝[>] 0) (𝓝 0) := by
    have hcont_u : Continuous (fun q : ℝ ↦ shrinkageU q lam h_val ρ_val) := by
      simp_rw [shrinkageU_eq_mul]; fun_prop
    exact (show shrinkageU 0 lam h_val ρ_val = 0 by rw [shrinkageU_eq_mul]; simp) ▸
      (hcont_u.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hcont.comp hu

/-- Classical limit $q \to 0^+$ of nonlinear shrinkage: $\xi(\lambda) \to \lambda$. -/
theorem tendsto_shrunkEigenvalue_classical {ρ_A : Measure ℝ} (hρ_A : HasCompactNonzeroMean ρ_A)
    (hm1 : measureMoment ρ_A 1 = 1) {lam ρ_val : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ_val)
    (h_val : ℝ) :
    Tendsto (fun q : ℝ ↦ shrunkEigenvalue (chiTransform ρ_A) q lam h_val ρ_val)
      (𝓝[>] 0) (𝓝 lam) := by
  have hchi := tendsto_im_chiTransform_div_im_zero hρ_A; rw [hm1, inv_one] at hchi
  have hu_within : Tendsto (fun q : ℝ ↦ shrinkageU q lam h_val ρ_val)
      (𝓝[>] 0) (𝓝[{w : ℂ | w.im ≠ 0}] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hcont_u : Continuous (fun q : ℝ ↦ shrinkageU q lam h_val ρ_val) := by
        simp_rw [shrinkageU_eq_mul]; fun_prop
      exact (show shrinkageU 0 lam h_val ρ_val = 0 by rw [shrinkageU_eq_mul]; simp) ▸
        (hcont_u.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      rw [im_shrinkageU, shrinkageBeta_def]
      exact (mul_pos (mul_pos (mul_pos hq Real.pi_pos) hlam) hρ).ne'
  have hcomp : Tendsto (fun q : ℝ ↦
      (chiTransform ρ_A (shrinkageU q lam h_val ρ_val)).im / (shrinkageU q lam h_val ρ_val).im)
      (𝓝[>] 0) (𝓝 1) := hchi.comp hu_within
  have hfac : Tendsto (fun q : ℝ ↦
      shrinkageFactor (chiTransform ρ_A) (shrinkageU q lam h_val ρ_val)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [shrinkageFactor_def] using hcomp
  simpa only [shrunkEigenvalue_def, mul_one] using hfac.const_mul lam

/-! ### 2. Ledoit--Peche Specialization, End-to-End Kernel RIE, and Oracle Optimality -/

/-- Exact $\chi$-transform $\chi_{\mathbb{I}}(z) = z / (1 + z)$ of $A = \mathbb{I}_T$. -/
def identityChi (z : ℂ) : ℂ := z / (1 + z)
theorem identityChi_def (z : ℂ) : identityChi z = z / (1 + z) := by rw [identityChi]
@[simp, grind =] theorem identityChi_apply (z : ℂ) : identityChi z = z / (1 + z) := by
  rw [identityChi_def]

/-- Ledoit--Peche shrinkage factor $\left|1 + u\right|^{-2} = (\|1 + u\|^2)^{-1}$
(Eq. (53)). -/
def ledoitPecheFactor (u : ℂ) : ℝ := (‖1 + u‖ ^ 2)⁻¹
theorem ledoitPecheFactor_def (u : ℂ) : ledoitPecheFactor u = (‖1 + u‖ ^ 2)⁻¹ := by
  rw [ledoitPecheFactor]
@[simp, grind =] theorem ledoitPecheFactor_apply (u : ℂ) :
    ledoitPecheFactor u = (‖1 + u‖ ^ 2)⁻¹ := by rw [ledoitPecheFactor_def]

/-- Near `0`, `chiTransform (Measure.dirac 1)` coincides with `identityChi`. -/
theorem eventually_chiTransform_dirac_one :
    ∀ᶠ w in 𝓝 (0 : ℂ), chiTransform (Measure.dirac 1) w = identityChi w := by
  filter_upwards [eventually_chiTransform_dirac one_ne_zero] with w hw
  simpa [identityChi_def] using hw

/-- For every `u : ℂ` with `u.im ≠ 0`, `shrinkageFactor identityChi u = ledoitPecheFactor u`. -/
theorem shrinkageFactor_identityChi {u : ℂ} (hu : u.im ≠ 0) :
    shrinkageFactor identityChi u = ledoitPecheFactor u := by
  have h1u : 1 + u ≠ 0 := fun h0 ↦ hu (by simpa using congrArg Complex.im h0)
  have hconj : conj (1 + u) ≠ 0 := fun h ↦ h1u (by simpa using congrArg conj h)
  rw [shrinkageFactor_def, identityChi_def, ledoitPecheFactor_def, ← Complex.normSq_eq_norm_sq]
  have hdiv : u / (1 + u) = (u * conj (1 + u)) / (Complex.normSq (1 + u) : ℂ) := by
    calc u / (1 + u) = (u * conj (1 + u)) / ((1 + u) * conj (1 + u)) :=
          (mul_div_mul_right u (1 + u) hconj).symm
      _ = (u * conj (1 + u)) / (Complex.normSq (1 + u) : ℂ) := by rw [Complex.mul_conj]
  have him : (u * conj (1 + u)).im = u.im := by
    rw [map_add, map_one, mul_add, mul_one, add_im, Complex.mul_conj, ofReal_im, add_zero]
  rw [hdiv, Complex.div_ofReal_im, him]; field_simp [hu, (Complex.normSq_pos.mpr h1u).ne']

/-- Real-coordinate formula `ledoitPecheFactor (α + i β) = ((α + 1)^2 + β^2)⁻¹`. -/
theorem ledoitPecheFactor_add_I_mul (α β : ℝ) :
    ledoitPecheFactor ((α : ℂ) + Complex.I * (β : ℂ)) = ((α + 1) ^ 2 + β ^ 2)⁻¹ := by
  rw [ledoitPecheFactor_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, one_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, add_zero, add_im, one_im, zero_add, mul_im, one_mul]; ring_nf

/-- Explicit Ledoit--Peche shrunk eigenvalue formula when $q, \lambda, \rho_{\mathrm{val}} > 0$. -/
theorem shrunkEigenvalue_identityChi {q lam h_val ρ_val : ℝ}
    (hq : 0 < q) (hlam : 0 < lam) (hρ : 0 < ρ_val) :
     shrunkEigenvalue identityChi q lam h_val ρ_val =
      lam / ((shrinkageAlpha q lam h_val + 1) ^ 2 + (shrinkageBeta q lam ρ_val) ^ 2) := by
  have hu_im : (shrinkageU q lam h_val ρ_val).im ≠ 0 := by
    rw [im_shrinkageU, shrinkageBeta_def]
    exact (mul_pos (mul_pos (mul_pos hq Real.pi_pos) hlam) hρ).ne'
  rw [shrunkEigenvalue_def, shrinkageFactor_identityChi hu_im, shrinkageU_def,
    ledoitPecheFactor_add_I_mul, div_eq_mul_inv]

/-- **Exact bulk eigenvalue cleaning on the Marchenko--Pastur law**: for every `0 < q` and
$\lambda \in (a_-(q), a_+(q))$, Ledoit--Peche shrinkage returns `1` identically. -/
theorem shrunkEigenvalue_identityChi_marchenkoPastur_bulk {q lam : ℝ} (hq : 0 < q)
    (hlam : lam ∈ Set.Ioo (ProbabilityTheory.marchenkoPasturLowerEdge q)
      (ProbabilityTheory.marchenkoPasturUpperEdge q)) :
    let h_val : ℝ := (Real.pi)⁻¹ * (((mpBoundaryM q lam + 1) / (lam : ℂ)).re)
    let ρ_val : ℝ := ProbabilityTheory.marchenkoPasturDensity q lam
    shrunkEigenvalue identityChi q lam h_val ρ_val = 1 := by
  intro h_val ρ_val
  have hlam_pos : 0 < lam := (ProbabilityTheory.marchenkoPasturLowerEdge_nonneg q).trans_lt hlam.1
  have hρ_pos : 0 < ρ_val := by
    dsimp only [ρ_val]; rw [ProbabilityTheory.marchenkoPasturDensity_of_mem_Ioo hq hlam]
    exact div_pos (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hlam.1) (sub_pos.mpr hlam.2)))
      (by positivity)
  set r : ℝ := (mpBoundaryM q lam).re + 1
  have hm_eq : mpBoundaryM q lam + 1 = (r : ℂ) + Complex.I * ((mpBoundaryM q lam).im : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (mpBoundaryM q lam)]
    dsimp only [r]; push_cast; ring
  have hm_re : h_val = r / (Real.pi * lam) := by
    dsimp only [h_val]; rw [hm_eq, Complex.div_ofReal_re, re_ofReal_add_I_mul]
    field_simp [Real.pi_ne_zero, hlam_pos.ne']
  have hα : shrinkageAlpha q lam h_val = -(1 + q - lam) / 2 := by
    rw [shrinkageAlpha_def, hm_re]; dsimp only [r]; rw [re_mpBoundaryM_eq]
    field_simp [Real.pi_ne_zero, hlam_pos.ne', hq.ne']; ring
  have hβ : shrinkageBeta q lam ρ_val =
      Real.sqrt ((ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
        (lam - ProbabilityTheory.marchenkoPasturLowerEdge q)) / 2 := by
    dsimp only [ρ_val]
    rw [shrinkageBeta_def, ← sokhotski_mpBoundaryM_eq_marchenkoPasturDensity hq hlam, hm_eq,
      Complex.div_ofReal_im, im_ofReal_add_I_mul, im_mpBoundaryM_eq]
    field_simp [Real.pi_ne_zero, hlam_pos.ne', hq.ne']
  have hprod_nn : 0 ≤ (ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
      (lam - ProbabilityTheory.marchenkoPasturLowerEdge q) :=
    mul_nonneg (sub_nonneg.mpr hlam.2.le) (sub_nonneg.mpr hlam.1.le)
  have hdisc := ProbabilityTheory.sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge
    hq.le lam
  rw [shrunkEigenvalue_identityChi hq hlam_pos hρ_pos, hα, hβ, div_pow, Real.sq_sqrt hprod_nn]
  have hden : (-(1 + q - lam) / 2 + 1) ^ 2 +
      (ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
        (lam - ProbabilityTheory.marchenkoPasturLowerEdge q) / 2 ^ 2 = lam := by linarith [hdisc]
  rw [hden, div_self hlam_pos.ne']

/-- End-to-end Epanechnikov kernel nonlinear shrinkage eigenvalues for sample matrix $E$. -/
def kernelShrunkEigenvalues {N : ℕ} (T : ℕ) (χ_A : ℂ → ℂ) {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) : Fin N → ℝ :=
  fun i ↦ shrunkEigenvalue χ_A ((N : ℝ) / (T : ℝ)) (hE.eigenvalues i)
    (kernelHilbertTransform epanechnikovHilbert (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
      (hE.eigenvalues i))
    (kernelSpectralDensity epanechnikovKernel (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
      (hE.eigenvalues i))
theorem kernelShrunkEigenvalues_def {N : ℕ} (T : ℕ) (χ_A : ℂ → ℂ) {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) : kernelShrunkEigenvalues T χ_A hE = fun i ↦
      shrunkEigenvalue χ_A ((N : ℝ) / (T : ℝ)) (hE.eigenvalues i)
        (kernelHilbertTransform epanechnikovHilbert (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
          (hE.eigenvalues i))
        (kernelSpectralDensity epanechnikovKernel (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
          (hE.eigenvalues i)) := by ext i; rw [kernelShrunkEigenvalues]
@[simp, grind =] theorem kernelShrunkEigenvalues_apply {N : ℕ} (T : ℕ) (χ_A : ℂ → ℂ)
    {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) (i : Fin N) :
    kernelShrunkEigenvalues T χ_A hE i =
      shrunkEigenvalue χ_A ((N : ℝ) / (T : ℝ)) (hE.eigenvalues i)
        (kernelHilbertTransform epanechnikovHilbert (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
          (hE.eigenvalues i))
        (kernelSpectralDensity epanechnikovKernel (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
          (hE.eigenvalues i)) := by rw [kernelShrunkEigenvalues_def]

/-- End-to-end Epanechnikov kernel nonlinear shrinkage rotationally-invariant estimator (RIE). -/
def kernelNonlinearRIE {N : ℕ} (T : ℕ) (χ_A : ℂ → ℂ) {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  rieEstimator hE (kernelShrunkEigenvalues T χ_A hE)
theorem kernelNonlinearRIE_def {N : ℕ} (T : ℕ) (χ_A : ℂ → ℂ) {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) :
    kernelNonlinearRIE T χ_A hE = rieEstimator hE (kernelShrunkEigenvalues T χ_A hE) := by
  rw [kernelNonlinearRIE]
@[simp, grind =] theorem kernelNonlinearRIE_apply {N : ℕ} (T : ℕ) (χ_A : ℂ → ℂ)
    {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) (k l : Fin N) :
    kernelNonlinearRIE T χ_A hE k l = rieEstimator hE (kernelShrunkEigenvalues T χ_A hE) k l := by
  rw [kernelNonlinearRIE_def]
theorem isSymm_kernelNonlinearRIE {N : ℕ} (T : ℕ) (χ_A : ℂ → ℂ) {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) : (kernelNonlinearRIE T χ_A hE).IsSymm := isSymm_rieEstimator hE _
theorem isHermitian_kernelNonlinearRIE {N : ℕ} (T : ℕ) (χ_A : ℂ → ℂ)
    {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) :
    (kernelNonlinearRIE T χ_A hE).IsHermitian := isHermitian_rieEstimator hE _

/-- Strict positivity of the Epanechnikov KDE at every sample eigenvalue $\lambda_i > 0$ (`1 ≤ T`).
-/
theorem kernelSpectralDensity_epanechnikov_pos {N T : ℕ} (hT : 1 ≤ T)
    {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) (hpos : ∀ j, 0 < hE.eigenvalues j)
    (i : Fin N) : 0 < kernelSpectralDensity epanechnikovKernel (fun _ ↦ ledoitWolfBandwidth T)
      hE.eigenvalues (hE.eigenvalues i) := by
  have hb_pos : 0 < ledoitWolfBandwidth T := ledoitWolfBandwidth_pos hT
  have hN_pos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i)
  rw [kernelSpectralDensity_apply]
  refine mul_pos (inv_pos.mpr hN_pos) (lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (mul_pos hb_pos (hpos j)).le)
      (epanechnikovKernel_nonneg _)) (Finset.mem_univ i)))
  rw [sub_self, zero_div, epanechnikovKernel_zero]
  exact mul_pos (inv_pos.mpr (mul_pos hb_pos (hpos i))) (by positivity)

private lemma posDef_rieEstimator_of_pos {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) {ξ : Fin N → ℝ} (hξ : ∀ i, 0 < ξ i) : (rieEstimator hE ξ).PosDef := by
  let U : Matrix (Fin N) (Fin N) ℝ := hE.eigenvectorUnitary
  have hU_unit : IsUnit U := ⟨⟨U, star U, Unitary.coe_mul_star_self hE.eigenvectorUnitary,
    Unitary.coe_star_mul_self hE.eigenvectorUnitary⟩, rfl⟩
  have hdecomp : rieEstimator hE ξ = U * Matrix.diagonal ξ * star U := by
    ext k l
    simp only [U, rieEstimator_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      hE.eigenvectorUnitary_apply, star_trivial, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdecomp, Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit, Matrix.posDef_diagonal_iff]
  exact hξ

/-- Positive definiteness of `kernelNonlinearRIE T identityChi hE` when `1 ≤ T` and `hE` has
strictly positive eigenvalues. -/
theorem posDef_kernelNonlinearRIE_identityChi {N T : ℕ} (hT : 1 ≤ T)
    {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) (hpos : ∀ i, 0 < hE.eigenvalues i) :
    (kernelNonlinearRIE T identityChi hE).PosDef := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨isHermitian_kernelNonlinearRIE T identityChi hE, fun x hx ↦
      False.elim (hx (by ext i; exact Fin.elim0 i))⟩
  · rw [kernelNonlinearRIE_def]; refine posDef_rieEstimator_of_pos hE fun i ↦ ?_
    rw [kernelShrunkEigenvalues_apply]
    have hρ_pos := kernelSpectralDensity_epanechnikov_pos hT hE hpos i
    have hq_pos : (0 : ℝ) < (N : ℝ) / (T : ℝ) := div_pos (by exact_mod_cast hN)
      (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
    rw [shrunkEigenvalue_identityChi hq_pos (hpos i) hρ_pos]
    have hβ_pos : 0 < shrinkageBeta ((N : ℝ) / (T : ℝ)) (hE.eigenvalues i)
        (kernelSpectralDensity epanechnikovKernel (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
          (hE.eigenvalues i)) := by
      rw [shrinkageBeta_def]; exact mul_pos (mul_pos (mul_pos hq_pos Real.pi_pos) (hpos i)) hρ_pos
    exact div_pos (hpos i) (by positivity)

/-- Classical limit $q \to 0^+$ of the full RIE matrix `rieEstimator hE (shrunkEigenvalue ...)`. -/
theorem tendsto_rieEstimator_shrunkEigenvalue_classical {N : ℕ} {ρ_A : Measure ℝ}
    (hρ_A : HasCompactNonzeroMean ρ_A) (hm1 : measureMoment ρ_A 1 = 1)
    {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) (hpos : ∀ i, 0 < hE.eigenvalues i)
    (h_val : Fin N → ℝ) {ρ_val : Fin N → ℝ} (hρ_pos : ∀ i, 0 < ρ_val i) :
    Tendsto (fun q : ℝ ↦ rieEstimator hE
      (fun i ↦ shrunkEigenvalue (chiTransform ρ_A) q (hE.eigenvalues i) (h_val i) (ρ_val i)))
      (𝓝[>] 0) (𝓝 E) := by
  have hcont : Continuous (fun ξ : Fin N → ℝ ↦ rieEstimator hE ξ) := by
    simp_rw [rieEstimator_def]; fun_prop
  have hξ : Tendsto (fun q : ℝ ↦ fun i : Fin N ↦
      shrunkEigenvalue (chiTransform ρ_A) q (hE.eigenvalues i) (h_val i) (ρ_val i))
      (𝓝[>] 0) (𝓝 hE.eigenvalues) := tendsto_pi_nhds.mpr fun i ↦
    tendsto_shrunkEigenvalue_classical hρ_A hm1 (hpos i) (hρ_pos i) (h_val i)
  simpa only [Function.comp_def, rieEstimator_eigenvalues hE] using
    (hcont.tendsto hE.eigenvalues).comp hξ

/-- Epanechnikov-kernel specialization of `tendsto_rieEstimator_shrunkEigenvalue_classical`. -/
theorem tendsto_rieEstimator_kernel_classical {N T : ℕ} (hT : 1 ≤ T) {ρ_A : Measure ℝ}
    (hρ_A : HasCompactNonzeroMean ρ_A) (hm1 : measureMoment ρ_A 1 = 1)
    {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) (hpos : ∀ i, 0 < hE.eigenvalues i) :
    Tendsto (fun q : ℝ ↦ rieEstimator hE (fun i ↦ shrunkEigenvalue (chiTransform ρ_A) q
      (hE.eigenvalues i)
      (kernelHilbertTransform epanechnikovHilbert (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
        (hE.eigenvalues i))
      (kernelSpectralDensity epanechnikovKernel (fun _ ↦ ledoitWolfBandwidth T) hE.eigenvalues
        (hE.eigenvalues i)))) (𝓝[>] 0) (𝓝 E) :=
  tendsto_rieEstimator_shrunkEigenvalue_classical hρ_A hm1 hE hpos _
    (kernelSpectralDensity_epanechnikov_pos hT hE hpos)

private lemma rieEstimator_injective {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) : Function.Injective (rieEstimator hE) := by
  intro ξ₁ ξ₂ h; ext i; let η : Fin N → ℝ := fun j ↦ if j = i then 1 else 0
  have htr := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ (M * rieEstimator hE η).trace) h
  rw [trace_rieEstimator_mul hE ξ₁ η, trace_rieEstimator_mul hE ξ₂ η] at htr
  simpa only [η, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using htr

/-- **Oracle RIE Frobenius ratio bounds**: for `E ≠ C`,
`frobeniusRatio (oracleRIE hE C) E C ∈ [0, 1]`. -/
theorem frobeniusRatio_oracleRIE_bounds {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) (hC : C.IsSymm) (hEC : E ≠ C) :
    0 ≤ frobeniusRatio (oracleRIE hE C) E C ∧ frobeniusRatio (oracleRIE hE C) E C ≤ 1 := by
  have hEsymm : E.IsSymm := Matrix.isHermitian_iff_isSymm.mp hE
  have hOsymm : (oracleRIE hE C).IsSymm := by rw [oracleRIE_def]; exact isSymm_rieEstimator hE _
  have hden_pos : 0 < ((E - C) ^ 2).trace := (trace_sub_sq_pos_iff_ne hEsymm hC).mpr hEC
  have hmin := (frobeniusSqError_rieEstimator_min_iff hE hC (oracleEigenvalues hE C)).mpr rfl
    hE.eigenvalues
  rw [rieEstimator_eigenvalues hE, ← oracleRIE_def,
    frobeniusSqError_eq_trace_sq hOsymm hC, frobeniusSqError_eq_trace_sq hEsymm hC] at hmin
  refine ⟨frobeniusRatio_nonneg hOsymm hEsymm hC, ?_⟩
  rw [frobeniusRatio_def]; exact (div_le_one hden_pos).mpr hmin

/-- **Strict oracle RIE Frobenius ratio improvement**: for real symmetric `E ≠ C`,
`frobeniusRatio (oracleRIE hE C) E C < 1` iff `hE.eigenvalues ≠ oracleEigenvalues hE C`. -/
theorem frobeniusRatio_oracleRIE_lt_one_iff {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) (hC : C.IsSymm) (hEC : E ≠ C) :
    frobeniusRatio (oracleRIE hE C) E C < 1 ↔ hE.eigenvalues ≠ oracleEigenvalues hE C := by
  have hEsymm : E.IsSymm := Matrix.isHermitian_iff_isSymm.mp hE
  have hOsymm : (oracleRIE hE C).IsSymm := by rw [oracleRIE_def]; exact isSymm_rieEstimator hE _
  have hden_ne := ((trace_sub_sq_pos_iff_ne hEsymm hC).mpr hEC).ne'
  rw [← frobeniusRatio_self_mid hden_ne, frobeniusRatio_lt_iff hEsymm hC hEC]
  have horth := trace_sq_rieEstimator_sub hE hC hE.eigenvalues
  rw [rieEstimator_eigenvalues hE] at horth
  rw [← frobeniusSqError_eq_trace_sq hOsymm hC, horth, lt_add_iff_pos_left, lt_iff_le_and_ne]
  simp only [frobeniusSqError_nonneg, true_and, ne_eq, eq_comm (a := (0 : ℝ)),
    frobeniusSqError_eq_zero_iff]
  constructor <;> intro h hbad
  · exact h (by rw [oracleRIE_def, ← hbad, rieEstimator_eigenvalues hE])
  · exact h (rieEstimator_injective hE (by
      rw [← oracleRIE_def, rieEstimator_eigenvalues hE]; exact hbad))

/-! ### 3. Non-Degenerate Intended-Domain Witness (Bimodal Population + KMS Autocorrelation) -/

/-- Anisotropic bimodal population eigenvalue measure $\rho_C = \frac{1}{2} \delta_1 + \frac{1}{2}
\delta_3$ with eigenvalues $1$ and $3$ in 50\% proportions (Section VI Examples 1--2). -/
def bimodalPopMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac 1 + (1 / 2 : ℝ≥0) • Measure.dirac 3
theorem bimodalPopMeasure_def :
  bimodalPopMeasure = (1 / 2 : ℝ≥0) • Measure.dirac 1 + (1 / 2 : ℝ≥0) • Measure.dirac 3 := by
  rw [bimodalPopMeasure]
theorem isProbabilityMeasure_bimodalPopMeasure : IsProbabilityMeasure bimodalPopMeasure := by
  refine ⟨?_⟩
  rw [bimodalPopMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp [ENNReal.inv_two_add_inv_two]

attribute [local instance] isProbabilityMeasure_bimodalPopMeasure

private lemma integral_bimodalPopMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ c : ℝ, f c ∂bimodalPopMeasure = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f 3 := by
  rw [bimodalPopMeasure_def]
  change ∫ c : ℝ, f c ∂(((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 3) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; norm_num

/-- Closed-form scalar $M$-transform of `bimodalPopMeasure` away from the real axis. -/
theorem scalarMTransform_bimodalPopMeasure {Z : ℂ} (hZ : Z.im ≠ 0) :
    scalarMTransform bimodalPopMeasure Z =
      (1 / 2 : ℂ) * ((1 : ℂ) / (Z - 1)) + (1 / 2 : ℂ) * ((3 : ℂ) / (Z - 3)) := by
  rw [scalarMTransform_eq_integral bimodalPopMeasure hZ, integral_bimodalPopMeasure]
  norm_num [Complex.real_smul]

private def witnessU (y : ℝ) : ℂ :=
  ((-3 / (2 * (4 + y ^ 2)) : ℝ) : ℂ) + Complex.I * (((1 + y ^ 2) / (y * (4 + y ^ 2)) : ℝ) : ℂ)
private def witnessW (y : ℝ) : ℂ := 1 + 8 * (witnessU y) ^ 2
private def witnessS (y : ℝ) : ℂ := (witnessW y) ^ (1 / 2 : ℂ)
private def witnessD (y : ℝ) : ℂ := 3 * witnessU y + witnessS y
private def witnessZD (y : ℝ) : ℂ := ((1 : ℂ) - Complex.I * (y : ℂ)) * witnessD y
private lemma witnessU_re (y : ℝ) : (witnessU y).re = -3 / (2 * (4 + y ^ 2)) := by
  rw [witnessU, re_ofReal_add_I_mul]
private lemma witnessU_im (y : ℝ) : (witnessU y).im = (1 + y ^ 2) / (y * (4 + y ^ 2)) := by
  rw [witnessU, im_ofReal_add_I_mul]

private lemma scalarMTransform_bimodal_one_sub_I_mul {y : ℝ} (hy : 0 < y) :
    scalarMTransform bimodalPopMeasure ((1 : ℂ) - Complex.I * (y : ℂ)) = 2 * witnessU y := by
  have hZ_im : ((1 : ℂ) - Complex.I * (y : ℂ)).im ≠ 0 := by simpa using neg_ne_zero.mpr hy.ne'
  rw [scalarMTransform_bimodalPopMeasure hZ_im]
  have hZ1 : ((1 : ℂ) - Complex.I * (y : ℂ)) - 1 ≠ 0 :=
    fun h ↦ hy.ne' (by simpa using congrArg Complex.im h)
  have hZ3 : ((1 : ℂ) - Complex.I * (y : ℂ)) - 3 ≠ 0 :=
    fun h ↦ hy.ne' (by simpa using congrArg Complex.im h)
  have h4y : (4 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, re_ofNat, sq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      zero_re] at hre
    nlinarith [sq_nonneg y]
  have hrhs : 2 * witnessU y = ((-3 : ℂ) * (y : ℂ) + 2 * Complex.I * (1 + (y : ℂ) ^ 2)) /
      ((y : ℂ) * (4 + (y : ℂ) ^ 2)) := by
    rw [witnessU]; push_cast; field_simp [h4y, Complex.ofReal_ne_zero.mpr hy.ne']
  have hprod : (((1 : ℂ) - Complex.I * (y : ℂ)) - 1) * (((1 : ℂ) - Complex.I * (y : ℂ)) - 3) =
      2 * Complex.I * (y : ℂ) - (y : ℂ) ^ 2 := by
    linear_combination (y : ℂ) ^ 2 * Complex.I_sq
  have hnum : (-3 * (y : ℂ) + 2 * Complex.I * (1 + (y : ℂ) ^ 2)) *
      (2 * Complex.I * (y : ℂ) - (y : ℂ) ^ 2) =
      (y : ℂ) * (4 + (y : ℂ) ^ 2) * (-1 - 2 * Complex.I * (y : ℂ)) := by
    linear_combination 4 * (y : ℂ) * (1 + (y : ℂ) ^ 2) * Complex.I_sq
  rw [hrhs]; field_simp [hZ1, hZ3, h4y, Complex.ofReal_ne_zero.mpr hy.ne']
  calc (y : ℂ) * ((1 - Complex.I * (y : ℂ) - 3) + (1 - Complex.I * (y : ℂ) - 1) * 3) *
        (4 + (y : ℂ) ^ 2)
      = 2 * ((y : ℂ) * (4 + (y : ℂ) ^ 2) * (-1 - 2 * Complex.I * (y : ℂ))) := by ring
    _ = 2 * ((-3 * (y : ℂ) + 2 * Complex.I * (1 + (y : ℂ) ^ 2)) *
          ((1 - Complex.I * (y : ℂ) - 1) * (1 - Complex.I * (y : ℂ) - 3))) := by
          rw [← hnum, ← hprod]
    _ = 2 * (1 - Complex.I * (y : ℂ) - 1) * (1 - Complex.I * (y : ℂ) - 3) *
          (-((y : ℂ) * 3) + 2 * Complex.I * (1 + (y : ℂ) ^ 2)) := by ring

private lemma witnessW_re (y : ℝ) :
    (witnessW y).re = 1 + 8 * ((witnessU y).re ^ 2 - (witnessU y).im ^ 2) := by
  simp only [witnessW, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, sq]
private lemma witnessW_im (y : ℝ) : (witnessW y).im = 16 * (witnessU y).re * (witnessU y).im := by
  simp only [witnessW, add_im, one_im, zero_add, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero,
    sq]; ring
private lemma witnessW_im_neg {y : ℝ} (hy : 0 < y) : (witnessW y).im < 0 := by
  rw [witnessW_im, witnessU_re, witnessU_im]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))) (by positivity)
private lemma witnessS_sq (y : ℝ) : (witnessS y) ^ 2 = witnessW y := by
  rw [witnessS, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow (witnessW y) two_ne_zero

private lemma witnessS_signs {y : ℝ} (hy : 0 < y) : 0 < (witnessS y).re ∧ (witnessS y).im < 0 := by
  have hw_im := witnessW_im_neg hy
  have hw0 : witnessW y ≠ 0 := fun h ↦ by rw [h, zero_im] at hw_im; exact lt_irrefl _ hw_im
  have harg_neg : Complex.arg (witnessW y) < 0 := Complex.arg_neg_iff.mpr hw_im
  have harg_gt : -Real.pi < Complex.arg (witnessW y) := Complex.neg_pi_lt_arg _
  set r : ℝ := Real.log ‖witnessW y‖ / 2; set θ : ℝ := Complex.arg (witnessW y) / 2
  have hθ_neg : θ < 0 := div_neg_of_neg_of_pos harg_neg two_pos
  have hθ_gt : -(Real.pi / 2) < θ := by dsimp only [θ]; linarith
  have hcp : witnessS y =
      ((Real.exp r * Real.cos θ : ℝ) : ℂ) + Complex.I * ((Real.exp r * Real.sin θ : ℝ) : ℂ) := by
    rw [witnessS, Complex.cpow_def_of_ne_zero hw0, Complex.log,
      show (((Real.log ‖witnessW y‖ : ℂ) + (Complex.arg (witnessW y) : ℂ) * Complex.I) *
        (1 / 2 : ℂ)) = (r : ℂ) + (θ : ℂ) * Complex.I by dsimp only [r, θ]; push_cast; ring,
      Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hcp, re_ofReal_add_I_mul, im_ofReal_add_I_mul]
  exact ⟨mul_pos (Real.exp_pos r) (Real.cos_pos_of_mem_Ioo ⟨hθ_gt, by linarith [Real.pi_pos]⟩),
    mul_neg_of_pos_of_neg (Real.exp_pos r) (Real.sin_neg_of_neg_of_neg_pi_lt hθ_neg
      (by linarith [Real.pi_pos]))⟩

private lemma witnessS_identities (y : ℝ) :
    (witnessS y).re ^ 2 + (witnessS y).im ^ 2 = ‖witnessW y‖ ∧
    (witnessS y).re ^ 2 - (witnessS y).im ^ 2 = (witnessW y).re ∧
    2 * (witnessS y).re * (witnessS y).im = (witnessW y).im := by
  have hnorm_sq : (witnessS y).re ^ 2 + (witnessS y).im ^ 2 = ‖witnessW y‖ := by
    have h1 : ‖witnessS y‖ ^ 2 = ‖witnessW y‖ := by rw [← norm_pow, witnessS_sq y]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
  have hre := congrArg Complex.re (witnessS_sq y); have him := congrArg Complex.im (witnessS_sq y)
  simp only [sq, mul_re, mul_im] at hre him; exact ⟨hnorm_sq, by linarith, by linarith⟩

private lemma witnessD_im_pos {y : ℝ} (hy : 0 < y) : 0 < (witnessD y).im := by
  set u := witnessU y; set w := witnessW y; set s := witnessS y
  have hu_im : 0 < u.im := by rw [show u = witnessU y from rfl, witnessU_im]; positivity
  obtain ⟨h1, h2, _⟩ := witnessS_identities y
  have hw_norm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hw_re_pos : 0 < w.re + 18 * u.im ^ 2 := by
    rw [witnessW_re]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have hsq_lt : ‖w‖ ^ 2 < (w.re + 18 * u.im ^ 2) ^ 2 := by
    rw [hw_norm_sq, witnessW_re, witnessW_im]
    linarith [show (0 : ℝ) < 4 * u.im ^ 2 * (9 + 8 * u.re ^ 2 + 9 * u.im ^ 2) by positivity]
  have hnorm_lt := lt_of_pow_lt_pow_left₀ 2 hw_re_pos.le hsq_lt
  have hneg_lt : -s.im < 3 * u.im :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [neg_sq]; linarith)
  rw [show (witnessD y).im = 3 * u.im + s.im by simp [witnessD, u, s]]; linarith

private lemma witnessZD_im_eq (y : ℝ) :
    (witnessZD y).im = (witnessD y).im - y * (witnessD y).re := by
  simp only [witnessZD, mul_im, sub_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_re,
    ofReal_im, mul_zero, sub_self, sub_zero, sub_im, one_im, one_mul, zero_sub]; ring
private lemma witnessZD_re_eq (y : ℝ) :
    (witnessZD y).re = (witnessD y).re + y * (witnessD y).im := by
  simp only [witnessZD, mul_re, sub_re, one_re, mul_im, I_re, zero_mul, I_im, ofReal_re,
    ofReal_im, mul_zero, sub_self, sub_zero, sub_im, one_im, one_mul, zero_sub]; ring
private lemma witnessZD_im_mul_add_sq (y k : ℝ) :
    (k * (witnessS y).re - (witnessS y).im) ^ 2 = ((k ^ 2 + 1) / 2) * ‖witnessW y‖ +
      ((k ^ 2 - 1) / 2) * (witnessW y).re + k * (-(witnessW y).im) := by
  obtain ⟨h1, h2, h3⟩ := witnessS_identities y
  linear_combination ((k ^ 2 + 1) / 2) * h1 + ((k ^ 2 - 1) / 2) * h2 - k * h3

private lemma witnessZD_im_left_pos : 0 < (witnessZD (27 / 20)).im := by
  have hu_re : (witnessU (27 / 20)).re = -600 / 2329 := by rw [witnessU_re]; norm_num
  have hu_im : (witnessU (27 / 20)).im = 22580 / 62883 := by rw [witnessU_im]; norm_num
  have hnorm_lt : ‖witnessW (27 / 20)‖ < 157 / 100 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, witnessW_re, witnessW_im, hu_re, hu_im]
    norm_num)
  have hbound : ((27 / 20 : ℝ) * (witnessS (27 / 20)).re - (witnessS (27 / 20)).im) ^ 2 <
      (3 * (witnessU (27 / 20)).im - 3 * (27 / 20) * (witnessU (27 / 20)).re) ^ 2 := by
    rw [witnessZD_im_mul_add_sq, witnessW_re, witnessW_im, hu_re, hu_im]
    have h1 := mul_lt_mul_of_pos_left hnorm_lt (by norm_num : (0 : ℝ) < ((27 / 20 : ℝ) ^ 2 + 1) / 2)
    linarith [show (((27 / 20 : ℝ) ^ 2 + 1) / 2) * (157 / 100) + (((27 / 20 : ℝ) ^ 2 - 1) / 2) *
      (1 + 8 * ((-600 / 2329 : ℝ) ^ 2 - (22580 / 62883 : ℝ) ^ 2)) +
      (27 / 20) * -(16 * (-600 / 2329) * (22580 / 62883)) <
      (3 * (22580 / 62883) - 3 * (27 / 20) * (-600 / 2329)) ^ 2 by norm_num]
  have hlin := lt_of_pow_lt_pow_left₀ 2 (by rw [hu_re, hu_im]; norm_num) hbound
  rw [witnessZD_im_eq]; simp only [witnessD, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
    add_im, mul_im, add_zero] at *; linarith

private lemma witnessZD_im_right_neg : (witnessZD (3 / 2)).im < 0 := by
  have hs := witnessS_signs (by norm_num : (0 : ℝ) < 3 / 2)
  have hu_re : (witnessU (3 / 2)).re = -6 / 25 := by rw [witnessU_re]; norm_num
  have hu_im : (witnessU (3 / 2)).im = 26 / 75 := by rw [witnessU_im]; norm_num
  have hnorm_gt : 142 / 100 < ‖witnessW (3 / 2)‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, witnessW_re, witnessW_im, hu_re, hu_im]
    norm_num)
  have hbound : (3 * (witnessU (3 / 2)).im - 3 * (3 / 2) * (witnessU (3 / 2)).re) ^ 2 <
      ((3 / 2 : ℝ) * (witnessS (3 / 2)).re - (witnessS (3 / 2)).im) ^ 2 := by
    rw [witnessZD_im_mul_add_sq, witnessW_re, witnessW_im, hu_re, hu_im]
    have h1 := mul_lt_mul_of_pos_left hnorm_gt (by norm_num : (0 : ℝ) < ((3 / 2 : ℝ) ^ 2 + 1) / 2)
    linarith [show (3 * (26 / 75 : ℝ) - 3 * (3 / 2) * (-6 / 25)) ^ 2 <
      (((3 / 2 : ℝ) ^ 2 + 1) / 2) * (142 / 100) + (((3 / 2 : ℝ) ^ 2 - 1) / 2) *
        (1 + 8 * ((-6 / 25 : ℝ) ^ 2 - (26 / 75 : ℝ) ^ 2)) +
        (3 / 2) * -(16 * (-6 / 25) * (26 / 75)) by norm_num]
  have hlin := lt_of_pow_lt_pow_left₀ 2 (by linarith [hs.1, hs.2]) hbound
  rw [witnessZD_im_eq]; simp only [witnessD, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
    add_im, mul_im, add_zero] at *; linarith

private lemma continuousOn_witnessZD :
    ContinuousOn (fun y : ℝ ↦ (witnessZD y).im) (Icc (27 / 20) (3 / 2)) := by
  have hcont_u : ContinuousOn witnessU (Icc (27 / 20) (3 / 2)) :=
    (Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.div (by fun_prop)
      fun y _ h ↦ by nlinarith [sq_nonneg y]) (mapsTo_univ _ _)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
        ((by fun_prop : ContinuousOn (fun y : ℝ ↦ 1 + y ^ 2) _).div (by fun_prop)
          fun y hy h ↦ mul_ne_zero (by linarith [hy.1]) (by positivity) h) (mapsTo_univ _ _)))
  have hcont_s : ContinuousOn witnessS (Icc (27 / 20) (3 / 2)) :=
    (continuousOn_const.add (continuousOn_const.mul (hcont_u.pow 2))).cpow_const
      fun y hy ↦ Or.inr (witnessW_im_neg (by linarith [hy.1])).ne
  exact Complex.continuous_im.continuousOn.comp
    ((continuousOn_const.sub (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)).mul
      ((continuousOn_const.mul hcont_u).add hcont_s)) (mapsTo_univ _ _)

/-- **Joint non-degenerate intended-domain witness**: for the bimodal population measure
`bimodalPopMeasure` and the canonical KMS $\chi$-transform `expDecayChi (2 / Real.log 2)` (with
autocorrelation time $\tau = 2 / \log 2 > 0$, $\gamma(\tau) = 3$) at aspect ratio $q = 1 / 2$,
there exist $\lambda > 0$, $\rho_{\mathrm{val}} > 0$, and $h_{\mathrm{val}} \in \mathbb{R}$ jointly
satisfying every hypothesis of `nonlinearShrinkage_eq_oracle_integral` with $1 < \xi < 3$ and
$\xi \neq \lambda$. -/
theorem exists_nonlinearShrinkage_bimodal_expDecay_witness :
    ∃ lam : ℝ, 0 < lam ∧ ∃ ρ_val : ℝ, 0 < ρ_val ∧ ∃ h_val : ℝ,
      let χ_A := expDecayChi (2 / Real.log 2)
      let m : ℂ := (Real.pi * lam * h_val - 1 : ℂ) + Complex.I * (Real.pi * lam * ρ_val : ℂ)
      let Z : ℂ := mpSubordZ χ_A (1 / 2) (lam : ℂ) m
      Z.im ≠ 0 ∧ scalarMTransform bimodalPopMeasure Z = m ∧
        1 < shrunkEigenvalue χ_A (1 / 2) lam h_val ρ_val ∧
        shrunkEigenvalue χ_A (1 / 2) lam h_val ρ_val < 3 ∧
        shrunkEigenvalue χ_A (1 / 2) lam h_val ρ_val ≠ lam := by
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (a := (27 / 20 : ℝ)) (b := 3 / 2) (by norm_num)
    continuousOn_witnessZD ⟨witnessZD_im_right_neg.le, witnessZD_im_left_pos.le⟩
  dsimp only at hy0; have hy_pos : 0 < y := by linarith [hy.1]
  have hd_im_pos : 0 < (witnessD y).im := witnessD_im_pos hy_pos
  have hd_re_pos : 0 < (witnessD y).re := by
    rw [witnessZD_im_eq] at hy0
    rw [show (witnessD y).re = (witnessD y).im / y from (eq_div_iff hy_pos.ne').mpr (by linarith)]
    exact div_pos hd_im_pos hy_pos
  let lam : ℝ := (witnessZD y).re
  have hlam_pos : 0 < lam := by dsimp only [lam]; rw [witnessZD_re_eq]; nlinarith
  have hlam_lt_one : lam < 1 := by
    have hur2 : (witnessU y).re ≤ -(6 / 25 : ℝ) := by
      rw [witnessU_re, div_le_iff₀ (by positivity)]; nlinarith [hy.1, hy.2]
    have hur1 : -(129 / 500 : ℝ) ≤ (witnessU y).re := by
      rw [witnessU_re, le_div_iff₀ (by positivity)]; nlinarith [hy.1, hy.2]
    have hui1 : (26 / 75 : ℝ) ≤ (witnessU y).im := by
      rw [witnessU_im, le_div_iff₀ (by positivity)]
      linarith [mul_nonneg (sub_nonneg.mpr hy.2) (by nlinarith : 0 ≤ 26 * y ^ 2 - 36 * y + 50)]
    have hui2 : (witnessU y).im ≤ 9 / 25 := by
      rw [witnessU_im, div_le_iff₀ (by positivity)]
      have hq : 671 / 36 ≤ 9 * y ^ 2 - 25 * y + 36 := by linarith [sq_nonneg (3 * y - 25 / 6)]
      nlinarith [hy.1]
    set u := witnessU y; set w := witnessW y; set s := witnessS y
    have hs := witnessS_signs hy_pos; obtain ⟨h1, h2, _⟩ := witnessS_identities y
    have hwre : 42 / 100 ≤ w.re ∧ w.re ≤ 58 / 100 := by
      rw [witnessW_re]; constructor <;> nlinarith
    have hwim : 133 / 100 ≤ -w.im ∧ -w.im ≤ 149 / 100 := by
      rw [witnessW_im]; constructor <;> nlinarith
    have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm_lt : ‖w‖ < 16 / 10 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hnorm_sq]; nlinarith)
    have hnorm_gt : 139 / 100 < ‖w‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w) (by rw [hnorm_sq]; nlinarith)
    have hs_re_lt : s.re < 1045 / 1000 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
    have hs_im_lt : s.im < -(635 / 1000) := by
      linarith [lt_of_pow_lt_pow_left₀ 2 (neg_pos.mpr hs.2).le (by rw [neg_sq]; linarith :
        (635 / 1000 : ℝ) ^ 2 < (-s.im) ^ 2)]
    have hd_re : (witnessD y).re < 325 / 1000 := by simp [witnessD]; linarith
    have hd_im : (witnessD y).im < 445 / 1000 := by simp [witnessD]; linarith
    dsimp only [lam]; rw [witnessZD_re_eq]; nlinarith [hy.2]
  let m : ℂ := 2 * witnessU y
  have hu_im_pos : 0 < (witnessU y).im := by rw [witnessU_im]; positivity
  have hm_im_pos : 0 < m.im := by dsimp only [m]; simpa using mul_pos two_pos hu_im_pos
  let ρ_val : ℝ := m.im / (Real.pi * lam); let h_val : ℝ := (m.re + 1) / (Real.pi * lam)
  have hρ_pos : 0 < ρ_val := div_pos hm_im_pos (mul_pos Real.pi_pos hlam_pos)
  have hm_eq : (Real.pi * lam * h_val - 1 : ℂ) + Complex.I * (Real.pi * lam * ρ_val : ℂ) = m := by
    rw [show (Real.pi * lam * h_val - 1 : ℂ) = (m.re : ℂ) by
          dsimp only [h_val]; push_cast; field_simp [Real.pi_ne_zero, hlam_pos.ne']; ring,
        show (Real.pi * lam * ρ_val : ℂ) = (m.im : ℂ) by
          dsimp only [ρ_val]; push_cast; field_simp [Real.pi_ne_zero, hlam_pos.ne'],
        mul_comm Complex.I, Complex.re_add_im]
  have hqm_eq : ((1 / 2 : ℝ) : ℂ) * m = witnessU y := by dsimp only [m]; push_cast; ring
  have hchi_eq : expDecayChi (2 / Real.log 2) (((1 / 2 : ℝ) : ℂ) * m) =
      witnessU y / witnessD y := by
    rw [hqm_eq, expDecayChi_def, kmsGamma_two_div_log_two]; congr 1
    dsimp only [witnessD, witnessS, witnessW]; push_cast; norm_num
  have hZD_eq : (lam : ℂ) = ((1 : ℂ) - Complex.I * (y : ℂ)) * witnessD y := by
    apply Complex.ext <;> [simp [lam, witnessZD]; simpa [lam, witnessZD] using hy0.symm]
  have hd_ne : witnessD y ≠ 0 :=
    fun h ↦ by rw [h, zero_im] at hd_im_pos; exact lt_irrefl _ hd_im_pos
  have hu_ne : witnessU y ≠ 0 :=
    fun h ↦ by rw [h, zero_im] at hu_im_pos; exact lt_irrefl _ hu_im_pos
  let Z0 : ℂ := (1 : ℂ) - Complex.I * (y : ℂ)
  have hZ_eq : mpSubordZ (expDecayChi (2 / Real.log 2)) (1 / 2) (lam : ℂ)
      ((Real.pi * lam * h_val - 1 : ℂ) + Complex.I * (Real.pi * lam * ρ_val : ℂ)) = Z0 := by
    rw [hm_eq, mpSubordZ_apply, hchi_eq, hqm_eq, hZD_eq]; field_simp [hd_ne, hu_ne]; rfl
  have hZ_im : Z0.im ≠ 0 := by simpa [Z0] using neg_ne_zero.mpr hy_pos.ne'
  have hm_sub := scalarMTransform_bimodal_one_sub_I_mul hy_pos
  rcases nonlinearShrinkage_eq_oracle_integral bimodalPopMeasure (expDecayChi (2 / Real.log 2))
    (q := 1 / 2) (by norm_num) hlam_pos hρ_pos h_val (hZ_eq ▸ hZ_im) (by rw [hZ_eq, hm_sub, hm_eq])
    with ⟨hint1, hintc, _⟩
  rw [hZ_eq] at hint1 hintc
  have hov_pos (c : ℝ) (hc : 0 < c) : 0 < asymptoticOverlap ρ_val lam Z0 c := by
    rw [asymptoticOverlap_def]
    have hZc : Z0 - (c : ℂ) ≠ 0 := fun h ↦ hZ_im (by simpa [Z0] using congrArg Complex.im h)
    have hconj : conj (Z0 - (c : ℂ)) ≠ 0 := fun h ↦ hZc (by simpa using congrArg conj h)
    have hdiv : (Z0 / (lam : ℂ)) * (Z0 - (c : ℂ))⁻¹ = (Z0 * conj (Z0 - (c : ℂ))) /
        ((lam * Complex.normSq (Z0 - (c : ℂ)) : ℝ) : ℂ) := by
      push_cast; rw [← Complex.mul_conj]; field_simp [hlam_pos.ne', hZc, hconj]
    have him_num : (Z0 * conj (Z0 - (c : ℂ))).im = c * y := by
      simp only [Z0, map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_im,
        sub_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_im, one_im,
        neg_re, neg_im]; ring
    rw [hdiv, Complex.div_ofReal_im, him_num]
    exact mul_pos (inv_pos.mpr (mul_pos Real.pi_pos hρ_pos))
      (div_pos (mul_pos hc hy_pos) (mul_pos hlam_pos (Complex.normSq_pos.mpr hZc)))
  rw [integral_bimodalPopMeasure] at hint1 hintc; simp only [smul_eq_mul] at hint1 hintc
  have hw1 := mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hov_pos 1 one_pos)
  have hw3 := mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hov_pos 3 (by norm_num))
  refine ⟨lam, hlam_pos, ρ_val, hρ_pos, h_val, ?_⟩
  dsimp only; rw [hZ_eq, hm_sub, hm_eq]
  exact ⟨hZ_im, rfl, by rw [← hintc]; nlinarith, by rw [← hintc]; nlinarith, fun h ↦ by linarith⟩

end Papers.arxiv_2107_01352
end
end
