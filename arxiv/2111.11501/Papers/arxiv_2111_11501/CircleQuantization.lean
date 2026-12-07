module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2111_11501.CircleMeasure
public import Papers.arxiv_2111_11501.IntegralQuantization
public import Papers.arxiv_2111_11501.QuantumAnglesDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Circle Quantization, `V₃` Commutation Relation, and Convex Superposition

This module formalizes circle integral quantization (Section 3.2) of Beneduci, Frion, and Gazeau,
*Quantum Description of Angles in the Plane* (`arXiv:2111.11501v2`), under standard Lean axioms.

## Main declarations

- `circleAvg`, `doubledCosCoeff`, `doubledSinCoeff`, `rotFun`, `circleQuant`, `circleQuant_one`,
  `circleQuant_eq_pauli`, `circleQuant_eq_matrix`, `circleQuant_covariance`: circle quantization
  `A_f = ∫₀^{2π} f(φ) ρ_{r, φ + φ₀} dφ/π`, resolution of the identity (`margomegamain`), Pauli
  formula (`qtfrhor`), and `SO(2)`-covariance.
- `circleQuantPOVM`, `circleQuantPOVM_isMatrixPOVM`: induced matrix-valued POVM on `ℝ`.
- `circleE0`, `circleE1`, `circleE2`, `basisE0`, `basisE1`, `basisE2`, `v3BasisVec`,
  `orthonormal_v3BasisVec`, `v3Submodule`, `circleQuant_circleE0`, `circleQuant_circleE1`,
  `circleQuant_circleE2`, `circleQuant_commutator_e1_e2`: orthonormal basis of `V₃` and
  non-commutation `[A_{e₁}, A_{e₂}] = -(r² / 2) τ₂`.
- `circleMixedWeight`, `mixedState_eq_circleQuant`, `circleMixedWeight_nonneg`,
  `integral_circleMixedWeight`, `isProbabilityMeasure_withDensity_circleMixedWeight`: continuous
  convex superposition identity (`frho3`).

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 3.2:
- Eqs. `\eqref{margomegamain}`, `\eqref{qtfrhor}`, `\eqref{CcCs}`: `circleQuant`,
  `circleQuant_one`, `circleQuant_eq_pauli`, `circleQuant_covariance`.
- `V₃` subspace and commutator: `v3BasisVec`, `orthonormal_v3BasisVec`, `circleQuant_circleE0`,
  `circleQuant_circleE1`, `circleQuant_circleE2`, `circleQuant_commutator_e1_e2`.
- Eq. `\eqref{frho3}`: `circleMixedWeight`, `mixedState_eq_circleQuant`,
  `isProbabilityMeasure_withDensity_circleMixedWeight`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_11501

section CircleQuantizationAndV3

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by omega
private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-- Average of `f` on the unit circle `⟨f⟩ = (1 / (2π)) ∫₀^{2π} f(φ) dφ`. -/
noncomputable def circleAvg (f : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ

/-- Doubled-angle cosine Fourier coefficient `C_c(f) = ∫₀^{2π} f(φ) cos(2φ) dφ/π` (Eq. `CcCs`). -/
noncomputable def doubledCosCoeff (f : ℝ → ℝ) : ℝ :=
  ∫ φ, f φ * Real.cos (2 * φ) ∂circleMeasure

/-- Doubled-angle sine Fourier coefficient `C_s(f) = ∫₀^{2π} f(φ) sin(2φ) dφ/π` (Eq. `CcCs`). -/
noncomputable def doubledSinCoeff (f : ℝ → ℝ) : ℝ :=
  ∫ φ, f φ * Real.sin (2 * φ) ∂circleMeasure

/-- Rotation shift `(R_{φ₀} f)(φ) = f(φ - φ₀)`. -/
def rotFun (φ₀ : ℝ) (f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  f (φ - φ₀)

/-- Integral quantization on the circle using real density matrices `ρ_{r, φ + φ₀}` (Eq. `qtfrhor`).
-/
noncomputable def circleQuant (r φ₀ : ℝ) (f : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  integralQuantMatrix (fun φ ↦ mixedState r (φ + φ₀)) circleMeasure f

theorem circleQuant_def (r φ₀ : ℝ) (f : ℝ → ℝ) :
    circleQuant r φ₀ f =
      integralQuantMatrix (fun φ ↦ mixedState r (φ + φ₀)) circleMeasure f := by rfl

lemma integrable_circleQuant_entries (r φ₀ : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) (i j : Fin 2) :
    Integrable (fun φ ↦ f φ * mixedState r (φ + φ₀) i j) circleMeasure := by
  have hint_vol : IntegrableOn f (Set.Ico 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mp hf
  have hbdd : ∀ φ : ℝ, ‖mixedState r (φ + φ₀) i j‖ ≤ 1 + |r| / 2 := by
    intro φ
    have hrc : |r / 2 * Real.cos (2 * (φ + φ₀))| ≤ |r| / 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg r) (by norm_num))
        (Real.abs_cos_le_one _)
    have hrs : |r / 2 * Real.sin (2 * (φ + φ₀))| ≤ |r| / 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg r) (by norm_num))
        (Real.abs_sin_le_one _)
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp only [mixedState_00, Real.norm_eq_abs]
      linarith [hhalf, abs_add_le (1 / 2) (r / 2 * Real.cos (2 * (φ + φ₀)))]
    · simp only [mixedState_01, Real.norm_eq_abs]; linarith [abs_nonneg r]
    · simp only [mixedState_10, Real.norm_eq_abs]; linarith [abs_nonneg r]
    · simp only [mixedState_11, Real.norm_eq_abs]
      have hsub := abs_add_le (1 / 2) (-(r / 2 * Real.cos (2 * (φ + φ₀))))
      rw [abs_neg, ← sub_eq_add_neg] at hsub
      linarith [hhalf, hsub]
  have hint_circ : Integrable f circleMeasure := by
    rw [circleMeasure_def, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr
      (inv_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top]
    exact hint_vol
  have hcont : Continuous fun φ : ℝ ↦ mixedState r (φ + φ₀) i j := by
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp only [mixedState_00]; fun_prop
    · simp only [mixedState_01]; fun_prop
    · simp only [mixedState_10]; fun_prop
    · simp only [mixedState_11]; fun_prop
  refine Integrable.mono' (hint_circ.norm.mul_const (1 + |r| / 2))
    (hint_circ.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun φ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbdd φ) (norm_nonneg _)

/-- Resolution of the identity on the circle (Eq. `margomegamain`):
`∫₀^{2π} ρ_{r, φ + φ₀} dφ / π = 1`. -/
theorem circleQuant_one (r φ₀ : ℝ) :
    circleQuant r φ₀ (fun _ ↦ 1) = 1 := by
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_one, one_mul,
      mixedState_00, mixedState_01, mixedState_10, mixedState_11, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  · rw [integral_add (integrable_circleMeasure_of_continuous continuous_const)
      (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const, circleMeasure_real_univ, smul_eq_mul, integral_const_mul]
    have hc := integral_circleMeasure_cos_nat_mul_add (n := 2) (by decide) (2 * φ₀)
    have hcos : (fun φ ↦ Real.cos (2 * (φ + φ₀))) = fun φ ↦ Real.cos ((2 : ℕ) * φ + 2 * φ₀) := by
      ext φ; push_cast; ring_nf
    rw [hcos, hc, mul_zero, add_zero]; norm_num
  · rw [integral_const_mul]
    have hs := integral_circleMeasure_sin_nat_mul_add (n := 2) (by decide) (2 * φ₀)
    have hsin : (fun φ ↦ Real.sin (2 * (φ + φ₀))) = fun φ ↦ Real.sin ((2 : ℕ) * φ + 2 * φ₀) := by
      ext φ; push_cast; ring_nf
    rw [hsin, hs, mul_zero]
  · rw [integral_const_mul]
    have hs := integral_circleMeasure_sin_nat_mul_add (n := 2) (by decide) (2 * φ₀)
    have hsin : (fun φ ↦ Real.sin (2 * (φ + φ₀))) = fun φ ↦ Real.sin ((2 : ℕ) * φ + 2 * φ₀) := by
      ext φ; push_cast; ring_nf
    rw [hsin, hs, mul_zero]
  · rw [integral_sub (integrable_circleMeasure_of_continuous continuous_const)
      (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const, circleMeasure_real_univ, smul_eq_mul, integral_const_mul]
    have hc := integral_circleMeasure_cos_nat_mul_add (n := 2) (by decide) (2 * φ₀)
    have hcos : (fun φ ↦ Real.cos (2 * (φ + φ₀))) = fun φ ↦ Real.cos ((2 : ℕ) * φ + 2 * φ₀) := by
      ext φ; push_cast; ring_nf
    rw [hcos, hc, mul_zero, sub_zero]; norm_num

/-- Explicit Pauli decomposition of circle quantization (Eq. `qtfrhor`):
for `2π`-periodic interval-integrable `f`,
`A_f = ⟨f⟩ 1 + (r / 2) (C_c(R_{φ₀} f) σ₃ + C_s(R_{φ₀} f) σ₁)`. -/
theorem circleQuant_eq_pauli (r φ₀ : ℝ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    circleQuant r φ₀ f =
      circleAvg f • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (r / 2) • (doubledCosCoeff (rotFun φ₀ f) • sigma3 +
          doubledSinCoeff (rotFun φ₀ f) • sigma1) := by
  have hf_circ : Integrable f circleMeasure := by
    rw [circleMeasure_def, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr
      (inv_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top]
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mp hf_int
  have hf_cos : Integrable (fun φ ↦ f φ * Real.cos (2 * (φ + φ₀))) circleMeasure := by
    refine Integrable.mono' (hf_circ.norm)
      (hf_circ.aestronglyMeasurable.mul (by fun_prop)) ?_
    refine Eventually.of_forall fun φ ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hf_sin : Integrable (fun φ ↦ f φ * Real.sin (2 * (φ + φ₀))) circleMeasure := by
    refine Integrable.mono' (hf_circ.norm)
      (hf_circ.aestronglyMeasurable.mul (by fun_prop)) ?_
    refine Eventually.of_forall fun φ ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have havg : ∫ φ, f φ * (1 / 2 : ℝ) ∂circleMeasure = circleAvg f := by
    rw [integral_mul_const, integral_circleMeasure_eq_intervalIntegral, smul_eq_mul, circleAvg]
    ring
  have hcc : ∫ φ, f φ * Real.cos (2 * (φ + φ₀)) ∂circleMeasure =
      doubledCosCoeff (rotFun φ₀ f) := by
    have hper : Function.Periodic (fun ψ ↦ rotFun φ₀ f ψ * Real.cos (2 * ψ)) (2 * Real.pi) := by
      intro ψ
      simp only [rotFun, show ψ + 2 * Real.pi - φ₀ = (ψ - φ₀) + 2 * Real.pi by ring,
        hf_per (ψ - φ₀)]
      have hc : Real.cos (2 * (ψ + 2 * Real.pi)) = Real.cos (2 * ψ) := by
        rw [show 2 * (ψ + 2 * Real.pi) = 2 * ψ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
            push_cast; ring,
          Real.cos_add_nat_mul_two_pi]
      rw [hc]
    have heq : (fun φ ↦ f φ * Real.cos (2 * (φ + φ₀))) =
        fun φ ↦ (fun ψ ↦ rotFun φ₀ f ψ * Real.cos (2 * ψ)) (φ + φ₀) := by
      ext φ; simp [rotFun]
    rw [heq, circleMeasure_shift_integral hper φ₀, doubledCosCoeff]
  have hcs : ∫ φ, f φ * Real.sin (2 * (φ + φ₀)) ∂circleMeasure =
      doubledSinCoeff (rotFun φ₀ f) := by
    have hper : Function.Periodic (fun ψ ↦ rotFun φ₀ f ψ * Real.sin (2 * ψ)) (2 * Real.pi) := by
      intro ψ
      simp only [rotFun, show ψ + 2 * Real.pi - φ₀ = (ψ - φ₀) + 2 * Real.pi by ring,
        hf_per (ψ - φ₀)]
      have hs : Real.sin (2 * (ψ + 2 * Real.pi)) = Real.sin (2 * ψ) := by
        rw [show 2 * (ψ + 2 * Real.pi) = 2 * ψ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
            push_cast; ring,
          Real.sin_add_nat_mul_two_pi]
      rw [hs]
    have heq : (fun φ ↦ f φ * Real.sin (2 * (φ + φ₀))) =
        fun φ ↦ (fun ψ ↦ rotFun φ₀ f ψ * Real.sin (2 * ψ)) (φ + φ₀) := by
      ext φ; simp [rotFun]
    rw [heq, circleMeasure_shift_integral hper φ₀, doubledSinCoeff]
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq,
      mixedState_00, mixedState_01, mixedState_10, mixedState_11, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sigma3_00, sigma3_01, sigma3_10,
      sigma3_11, sigma1_00, sigma1_01, sigma1_10, sigma1_11, smul_eq_mul]
  · have h1 : (fun φ ↦ f φ * (1 / 2 + r / 2 * Real.cos (2 * (φ + φ₀)))) =
        fun φ ↦ f φ * (1 / 2) + (r / 2) * (f φ * Real.cos (2 * (φ + φ₀))) := by
      ext φ; ring
    rw [h1, integral_add (hf_circ.mul_const _) (hf_cos.const_mul _),
      integral_const_mul, havg, hcc]
    ring
  · have h1 : (fun φ ↦ f φ * (r / 2 * Real.sin (2 * (φ + φ₀)))) =
        fun φ ↦ (r / 2) * (f φ * Real.sin (2 * (φ + φ₀))) := by ext φ; ring
    rw [h1, integral_const_mul, hcs]; ring
  · have h1 : (fun φ ↦ f φ * (r / 2 * Real.sin (2 * (φ + φ₀)))) =
        fun φ ↦ (r / 2) * (f φ * Real.sin (2 * (φ + φ₀))) := by ext φ; ring
    rw [h1, integral_const_mul, hcs]; ring
  · have h1 : (fun φ ↦ f φ * (1 / 2 - r / 2 * Real.cos (2 * (φ + φ₀)))) =
        fun φ ↦ f φ * (1 / 2) - (r / 2) * (f φ * Real.cos (2 * (φ + φ₀))) := by
      ext φ; ring
    rw [h1, integral_sub (hf_circ.mul_const _) (hf_cos.const_mul _),
      integral_const_mul, havg, hcc]
    ring

/-- Explicit `2 × 2` matrix entry form of `circleQuant` (Eq. `qtfrhor`). -/
theorem circleQuant_eq_matrix (r φ₀ : ℝ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    circleQuant r φ₀ f =
      !![circleAvg f + r / 2 * doubledCosCoeff (rotFun φ₀ f),
          r / 2 * doubledSinCoeff (rotFun φ₀ f);
        r / 2 * doubledSinCoeff (rotFun φ₀ f),
          circleAvg f - r / 2 * doubledCosCoeff (rotFun φ₀ f)] := by
  rw [circleQuant_eq_pauli r φ₀ hf_per hf_int]
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [sub_eq_add_neg]

/-- Rotational `SO(2)`-covariance of circle quantization:
`A_{R_θ f} = R(θ) A_f R(-θ)` for `2π`-periodic interval-integrable `f`. -/
theorem circleQuant_covariance (r φ₀ θ : ℝ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    circleQuant r φ₀ (rotFun θ f) = rot2D θ * circleQuant r φ₀ f * rot2D (-θ) := by
  ext i j
  have heq : (rot2D θ * circleQuant r φ₀ f * rot2D (-θ)) i j =
      ∑ a : Fin 2, ∑ b : Fin 2,
        rot2D θ i a * (circleQuant r φ₀ f a b * rot2D (-θ) b j) := by
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [heq]
  simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq]
  have hint_ab : ∀ a b : Fin 2,
      Integrable (fun φ ↦ rot2D θ i a * (f φ * mixedState r (φ + φ₀) a b) * rot2D (-θ) b j)
        circleMeasure := fun a b ↦
    ((integrable_circleQuant_entries r φ₀ hf_int a b).const_mul (rot2D θ i a)).mul_const
      (rot2D (-θ) b j)
  have hconst : ∀ a b : Fin 2,
      rot2D θ i a * ((∫ φ, f φ * mixedState r (φ + φ₀) a b ∂circleMeasure) * rot2D (-θ) b j) =
      ∫ φ, rot2D θ i a * (f φ * mixedState r (φ + φ₀) a b) * rot2D (-θ) b j
        ∂circleMeasure := by
    intro a b
    rw [← integral_mul_const, ← integral_const_mul]
    congr 1; ext φ; ring
  simp_rw [hconst]
  have hinner : ∀ a : Fin 2,
      (∑ b : Fin 2,
        ∫ φ, rot2D θ i a * (f φ * mixedState r (φ + φ₀) a b) * rot2D (-θ) b j ∂circleMeasure) =
      ∫ φ, ∑ b : Fin 2,
        rot2D θ i a * (f φ * mixedState r (φ + φ₀) a b) * rot2D (-θ) b j ∂circleMeasure :=
    fun a ↦ (integral_finsetSum _ fun b _ ↦ hint_ab a b).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
  have hsum_eq : (fun φ ↦ ∑ a : Fin 2, ∑ b : Fin 2,
      rot2D θ i a * (f φ * mixedState r (φ + φ₀) a b) * rot2D (-θ) b j) =
      fun φ ↦ f φ * mixedState r ((φ + θ) + φ₀) i j := by
    ext φ
    have hconj := congrFun (congrFun (mixedState_conj_rot2D r θ (φ + φ₀)) i) j
    rw [show φ + φ₀ + θ = (φ + θ) + φ₀ by ring] at hconj
    rw [← hconj]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum_eq]
  have hper_integrand : Function.Periodic
      (fun ψ ↦ f (ψ - θ) * mixedState r (ψ + φ₀) i j) (2 * Real.pi) := by
    intro ψ
    have hf' : f (ψ + 2 * Real.pi - θ) = f (ψ - θ) := by
      rw [show ψ + 2 * Real.pi - θ = (ψ - θ) + 2 * Real.pi by ring]
      exact hf_per (ψ - θ)
    have hm' : mixedState r (ψ + 2 * Real.pi + φ₀) i j = mixedState r (ψ + φ₀) i j := by
      have h1 := mixedState_add_pi r (ψ + φ₀)
      have h2 := mixedState_add_pi r (ψ + Real.pi + φ₀)
      have h3 : ψ + 2 * Real.pi + φ₀ = (ψ + Real.pi + φ₀) + Real.pi := by ring
      have h4 : ψ + Real.pi + φ₀ = (ψ + φ₀) + Real.pi := by ring
      rw [h3, h2, h4, h1]
    dsimp only
    rw [hf', hm']
  have hshift := circleMeasure_shift_integral hper_integrand θ
  simpa [rotFun, add_sub_cancel_right] using hshift.symm

/-- Matrix POVM on `ℝ` induced by `φ ↦ ρ_{r, φ + φ₀}` with respect to `circleMeasure`. -/
noncomputable def circleQuantPOVM (r φ₀ : ℝ) : Set ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  integralQuantMatrixPOVM (fun φ ↦ mixedState r (φ + φ₀)) circleMeasure

theorem circleQuantPOVM_def (r φ₀ : ℝ) :
    circleQuantPOVM r φ₀ =
      integralQuantMatrixPOVM (fun φ ↦ mixedState r (φ + φ₀)) circleMeasure := by rfl

@[simp]
theorem circleQuantPOVM_apply (r φ₀ : ℝ) (Δ : Set ℝ) :
    circleQuantPOVM r φ₀ Δ =
      integralQuantMatrixPOVM (fun φ ↦ mixedState r (φ + φ₀)) circleMeasure Δ := by rfl

theorem circleQuantPOVM_isMatrixPOVM {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (φ₀ : ℝ) :
    IsMatrixPOVM (circleQuantPOVM r φ₀) := by
  refine integralQuantMatrixPOVM_isMatrixPOVM ?_ (fun φ ↦ mixedState_posSemidef hr0 hr1 _)
    (circleQuant_one r φ₀)
  intro i j
  simpa using integrable_circleQuant_entries r φ₀ (intervalIntegrable_const (c := (1 : ℝ))) i j

/-- Zeroth basis function `e₀(φ) = 1 / √2` of `V₃ ⊂ L²(S¹, dφ/π)` (Section 3.2). -/
noncomputable def circleE0 (_ : ℝ) : ℝ := 1 / Real.sqrt 2

/-- First basis function `e₁(φ) = cos(2φ)` of `V₃ ⊂ L²(S¹, dφ/π)` (Section 3.2). -/
noncomputable def circleE1 (φ : ℝ) : ℝ := Real.cos (2 * φ)

/-- Second basis function `e₂(φ) = sin(2φ)` of `V₃ ⊂ L²(S¹, dφ/π)` (Section 3.2). -/
noncomputable def circleE2 (φ : ℝ) : ℝ := Real.sin (2 * φ)

theorem circleE0_def : circleE0 = fun (_ : ℝ) ↦ 1 / Real.sqrt 2 := by rfl
theorem circleE1_def : circleE1 = fun φ : ℝ ↦ Real.cos (2 * φ) := by rfl
theorem circleE2_def : circleE2 = fun φ : ℝ ↦ Real.sin (2 * φ) := by rfl

theorem circleE0_apply (φ : ℝ) : circleE0 φ = 1 / Real.sqrt 2 := by rfl
theorem circleE1_apply (φ : ℝ) : circleE1 φ = Real.cos (2 * φ) := by rfl
theorem circleE2_apply (φ : ℝ) : circleE2 φ = Real.sin (2 * φ) := by rfl

lemma continuous_circleE0 : Continuous circleE0 := by unfold circleE0; fun_prop
lemma continuous_circleE1 : Continuous circleE1 := by unfold circleE1; fun_prop
lemma continuous_circleE2 : Continuous circleE2 := by unfold circleE2; fun_prop

/-- `L²(circleMeasure)` embedding of `circleE0` (`e₀(φ) = 1 / √2`). -/
noncomputable def basisE0 : Lp ℝ 2 circleMeasure := circleL2 continuous_circleE0

/-- `L²(circleMeasure)` embedding of `circleE1` (`e₁(φ) = cos(2φ)`). -/
noncomputable def basisE1 : Lp ℝ 2 circleMeasure := circleL2 continuous_circleE1

/-- `L²(circleMeasure)` embedding of `circleE2` (`e₂(φ) = sin(2φ)`). -/
noncomputable def basisE2 : Lp ℝ 2 circleMeasure := circleL2 continuous_circleE2

/-- Three-element family `(basisE0, basisE1, basisE2)` spanning `V₃ ⊂ L²(circleMeasure)`. -/
noncomputable def v3BasisVec : Fin 3 → Lp ℝ 2 circleMeasure
  | 0 => basisE0
  | 1 => basisE1
  | 2 => basisE2

/-- The basis `{e₀, e₁, e₂}` of `V₃` is orthonormal in `L²(S¹, dφ/π)`. -/
theorem orthonormal_v3BasisVec : Orthonormal ℝ v3BasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp only [v3BasisVec, ↓reduceIte, Fin.reduceEq, basisE0, basisE1, basisE2,
      inner_circleL2_eq]
  · simp only [circleE0, one_div, integral_const, circleMeasure_real_univ, smul_eq_mul,
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · simp only [circleE0, circleE1, integral_const_mul]
    have hc : (fun φ ↦ Real.cos (2 * φ)) = fun φ ↦ Real.cos ((2 : ℕ) * φ + 0) := by
      ext φ; simp
    rw [hc, integral_circleMeasure_cos_nat_mul_add (n := 2) (by decide) 0, mul_zero]
  · simp only [circleE0, circleE2, integral_const_mul]
    have hs : (fun φ ↦ Real.sin (2 * φ)) = fun φ ↦ Real.sin ((2 : ℕ) * φ + 0) := by
      ext φ; simp
    rw [hs, integral_circleMeasure_sin_nat_mul_add (n := 2) (by decide) 0, mul_zero]
  · simp only [circleE0, circleE1, integral_mul_const]
    have hc : (fun φ ↦ Real.cos (2 * φ)) = fun φ ↦ Real.cos ((2 : ℕ) * φ + 0) := by
      ext φ; simp
    rw [hc, integral_circleMeasure_cos_nat_mul_add (n := 2) (by decide) 0, zero_mul]
  · have hc := integral_circleMeasure_cos_mul_cos (a := 2) (b := 2) (by decide) (by decide) 0 0
    simpa [circleE1] using hc
  · have hcs := integral_circleMeasure_cos_mul_sin (a := 2) (b := 2) (by decide) (by decide) 0 0
    simpa [circleE1, circleE2] using hcs
  · simp only [circleE0, circleE2, integral_mul_const]
    have hs : (fun φ ↦ Real.sin (2 * φ)) = fun φ ↦ Real.sin ((2 : ℕ) * φ + 0) := by
      ext φ; simp
    rw [hs, integral_circleMeasure_sin_nat_mul_add (n := 2) (by decide) 0, zero_mul]
  · have hcs := integral_circleMeasure_cos_mul_sin (a := 2) (b := 2) (by decide) (by decide) 0 0
    have hcomm : (fun φ ↦ circleE2 φ * circleE1 φ) = fun φ ↦ circleE1 φ * circleE2 φ := by
      ext φ; ring
    rw [hcomm]; simpa [circleE1, circleE2] using hcs
  · have hs := integral_circleMeasure_sin_mul_sin (a := 2) (b := 2) (by decide) (by decide) 0 0
    simpa [circleE2] using hs

/-- Subspace `V₃ = Span{e₀, e₁, e₂} ⊂ L²(circleMeasure)`. -/
noncomputable def v3Submodule : Submodule ℝ (Lp ℝ 2 circleMeasure) :=
  Submodule.span ℝ (Set.range v3BasisVec)

theorem circleQuant_circleE0 (r φ₀ : ℝ) :
    circleQuant r φ₀ circleE0 = (1 / Real.sqrt 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have heq : circleE0 = (1 / Real.sqrt 2 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    ext φ; simp [circleE0]
  rw [circleQuant_def, heq, integralQuantMatrix_smul, ← circleQuant_def, circleQuant_one]

theorem circleQuant_circleE1 (r φ₀ : ℝ) :
    circleQuant r φ₀ circleE1 = (r / 2) • sigmaAngle (2 * φ₀) := by
  have hper : Function.Periodic circleE1 (2 * Real.pi) := by
    intro φ
    simp only [circleE1]
    rw [show 2 * (φ + 2 * Real.pi) = 2 * φ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  have hint : IntervalIntegrable circleE1 volume 0 (2 * Real.pi) :=
    continuous_circleE1.intervalIntegrable _ _
  rw [circleQuant_eq_pauli r φ₀ hper hint]
  have havg0 : circleAvg circleE1 = 0 := by
    rw [circleAvg]
    have h1 : (fun φ ↦ circleE1 φ) = fun φ ↦ Real.cos ((2 : ℕ) * φ + 0) := by
      ext φ; simp [circleE1]
    rw [h1, intervalIntegral_cos_nat_mul_add (n := 2) (by decide) 0, mul_zero]
  have hcc : doubledCosCoeff (rotFun φ₀ circleE1) = Real.cos (2 * φ₀) := by
    rw [doubledCosCoeff]
    have h1 : (fun φ ↦ rotFun φ₀ circleE1 φ * Real.cos (2 * φ)) =
        fun φ ↦ Real.cos ((2 : ℕ) * φ + (-(2 * φ₀))) * Real.cos ((2 : ℕ) * φ + 0) := by
      ext φ; simp only [rotFun, circleE1]; push_cast
      rw [show 2 * (φ - φ₀) = 2 * φ + -(2 * φ₀) by ring, add_zero]
    rw [h1, integral_circleMeasure_cos_mul_cos (a := 2) (b := 2) (by decide) (by decide)]
    simp [Real.cos_neg]
  have hcs : doubledSinCoeff (rotFun φ₀ circleE1) = Real.sin (2 * φ₀) := by
    rw [doubledSinCoeff]
    have h1 : (fun φ ↦ rotFun φ₀ circleE1 φ * Real.sin (2 * φ)) =
        fun φ ↦ Real.cos ((2 : ℕ) * φ + (-(2 * φ₀))) * Real.sin ((2 : ℕ) * φ + 0) := by
      ext φ; simp only [rotFun, circleE1]; push_cast
      rw [show 2 * (φ - φ₀) = 2 * φ + -(2 * φ₀) by ring, add_zero]
    rw [h1, integral_circleMeasure_cos_mul_sin (a := 2) (b := 2) (by decide) (by decide)]
    simp [Real.sin_neg]
  rw [havg0, hcc, hcs, zero_smul, zero_add, sigmaAngle_def]

theorem circleQuant_circleE2 (r φ₀ : ℝ) :
    circleQuant r φ₀ circleE2 = (r / 2) • sigmaAngle (2 * φ₀ + Real.pi / 2) := by
  have hper : Function.Periodic circleE2 (2 * Real.pi) := by
    intro φ
    simp only [circleE2]
    rw [show 2 * (φ + 2 * Real.pi) = 2 * φ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  have hint : IntervalIntegrable circleE2 volume 0 (2 * Real.pi) :=
    continuous_circleE2.intervalIntegrable _ _
  rw [circleQuant_eq_pauli r φ₀ hper hint]
  have havg0 : circleAvg circleE2 = 0 := by
    rw [circleAvg]
    have h1 : (fun φ ↦ circleE2 φ) = fun φ ↦ Real.sin ((2 : ℕ) * φ + 0) := by
      ext φ; simp [circleE2]
    rw [h1, intervalIntegral_sin_nat_mul_add (n := 2) (by decide) 0, mul_zero]
  have hcc : doubledCosCoeff (rotFun φ₀ circleE2) = -Real.sin (2 * φ₀) := by
    rw [doubledCosCoeff]
    have h1 : (fun φ ↦ rotFun φ₀ circleE2 φ * Real.cos (2 * φ)) =
        fun φ ↦ Real.cos ((2 : ℕ) * φ + 0) * Real.sin ((2 : ℕ) * φ + (-(2 * φ₀))) := by
      ext φ; simp only [rotFun, circleE2]; push_cast
      rw [show 2 * (φ - φ₀) = 2 * φ + -(2 * φ₀) by ring, add_zero, mul_comm]
    rw [h1, integral_circleMeasure_cos_mul_sin (a := 2) (b := 2) (by decide) (by decide)]
    simp
  have hcs : doubledSinCoeff (rotFun φ₀ circleE2) = Real.cos (2 * φ₀) := by
    rw [doubledSinCoeff]
    have h1 : (fun φ ↦ rotFun φ₀ circleE2 φ * Real.sin (2 * φ)) =
        fun φ ↦ Real.sin ((2 : ℕ) * φ + (-(2 * φ₀))) * Real.sin ((2 : ℕ) * φ + 0) := by
      ext φ; simp only [rotFun, circleE2]; push_cast
      rw [show 2 * (φ - φ₀) = 2 * φ + -(2 * φ₀) by ring, add_zero]
    rw [h1, integral_circleMeasure_sin_mul_sin (a := 2) (b := 2) (by decide) (by decide)]
    simp [Real.cos_neg]
  rw [havg0, hcc, hcs, zero_smul, zero_add, sigmaAngle_def,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Non-commutative `ℝ³` commutation relation (Section 3.2):
`[A_{e₁}, A_{e₂}] = -(r² / 2) τ₂`. -/
theorem circleQuant_commutator_e1_e2 (r φ₀ : ℝ) :
    circleQuant r φ₀ circleE1 * circleQuant r φ₀ circleE2 -
      circleQuant r φ₀ circleE2 * circleQuant r φ₀ circleE1 =
      -(r ^ 2 / 2) • tau2 := by
  rw [circleQuant_circleE1, circleQuant_circleE2, sigmaAngle_def, sigmaAngle_def,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (r ^ 2 / 2) * Real.cos_sq_add_sin_sq (2 * φ₀)
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -(r ^ 2 / 2) * Real.cos_sq_add_sin_sq (2 * φ₀)
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Weight function `1 / 2 + (s / r) cos(2φ)` representing `ρ_{s, θ}` as a continuous superposition
of `ρ_{r, φ + θ}` (Eq. `frho3`). -/
noncomputable def circleMixedWeight (s r : ℝ) (φ : ℝ) : ℝ :=
  1 / 2 + (s / r) * Real.cos (2 * φ)

/-- Continuous convex-superposition identity (Eq. `frho3`):
`∫₀^{2π} (1/2 + (s/r) cos(2φ)) ρ_{r, φ + θ} dφ/π = ρ_{s, θ}` for `r ≠ 0`. -/
theorem mixedState_eq_circleQuant {r : ℝ} (hr : r ≠ 0) (s θ : ℝ) :
    circleQuant r θ (circleMixedWeight s r) = mixedState s θ := by
  have heq : circleMixedWeight s r =
      (1 / 2 : ℝ) • (fun _ ↦ (1 : ℝ)) + (s / r) • circleE1 := by
    ext φ; simp [circleMixedWeight, circleE1]
  rw [circleQuant_def, heq, integralQuantMatrix_add
    (fun i j ↦ by
      simpa using integrable_circleQuant_entries r θ
        ((intervalIntegrable_const (c := (1 : ℝ))).const_mul (1 / 2)) i j)
    (fun i j ↦ by
      simpa using integrable_circleQuant_entries r θ
        ((continuous_circleE1.intervalIntegrable _ _).const_mul (s / r)) i j),
    integralQuantMatrix_smul, integralQuantMatrix_smul, ← circleQuant_def, ← circleQuant_def,
    circleQuant_one, circleQuant_circleE1, smul_smul, mixedState_eq_half_add_sigmaAngle, smul_add,
    smul_smul]
  field_simp [hr]

theorem circleMixedWeight_nonneg {s r : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsr : 2 * s ≤ r)
    (φ : ℝ) : 0 ≤ circleMixedWeight s r φ := by
  have hle : s / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  have h1 : -(s / r) ≤ (s / r) * Real.cos (2 * φ) := by
    nlinarith [Real.neg_one_le_cos (2 * φ), div_nonneg hs hr.le]
  dsimp only [circleMixedWeight]
  linarith

theorem integral_circleMixedWeight (s r : ℝ) :
    ∫ φ, circleMixedWeight s r φ ∂circleMeasure = 1 := by
  have heq : circleMixedWeight s r = fun φ ↦ (1 / 2 : ℝ) + (s / r) * Real.cos (2 * φ) := rfl
  rw [heq, integral_add (integrable_circleMeasure_of_continuous continuous_const)
    (integrable_circleMeasure_of_continuous (by fun_prop)),
    integral_const, circleMeasure_real_univ, smul_eq_mul, integral_const_mul]
  have hc : (fun φ ↦ Real.cos (2 * φ)) = fun φ ↦ Real.cos ((2 : ℕ) * φ + 0) := by ext φ; simp
  rw [hc, integral_circleMeasure_cos_nat_mul_add (n := 2) (by decide) 0, mul_zero, add_zero]
  norm_num

/-- Whenever `0 < r`, `0 ≤ s`, and `2 * s ≤ r`, the weight `1 / 2 + (s / r) cos(2φ)` defines a
probability measure on `[0, 2π)` whose barycenter over `φ ↦ ρ_{r, φ + θ}` is `ρ_{s, θ}`. -/
theorem isProbabilityMeasure_withDensity_circleMixedWeight {s r : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hsr : 2 * s ≤ r) :
    IsProbabilityMeasure
      (circleMeasure.withDensity fun φ ↦ ENNReal.ofReal (circleMixedWeight s r φ)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_circleMeasure_of_continuous (by unfold circleMixedWeight; fun_prop))
      (Eventually.of_forall (circleMixedWeight_nonneg hr hs hsr)),
    integral_circleMixedWeight, ENNReal.ofReal_one]

end CircleQuantizationAndV3

end Papers.arxiv_2111_11501
