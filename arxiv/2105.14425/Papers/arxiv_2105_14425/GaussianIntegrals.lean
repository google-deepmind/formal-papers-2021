module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Multivariate Complex Gaussian Integrals

One-dimensional complex Gaussian Fourier integral and `n × D`-dimensional Gaussian integration
against a real positive-definite quadratic form, used to integrate out internal and shifted vertex
momenta in the non-compact sector of compactified Feynman amplitudes (`arXiv:2105.14425v2`).

## Main declarations

* `Papers.arxiv_2105_14425.integral_cexp_neg_mul_sq_add_I_mul`: 1D complex Gaussian Fourier
  integral.
* `Papers.arxiv_2105_14425.integral_cexp_neg_half_quadraticForm`: multivariate complex Gaussian
  integral over `Fin n → EuclideanSpace ℝ (Fin D)` for a real positive-definite matrix `A`.

## Source correspondence

* `CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
  - Section 2 (``), Eqs. (127)–(133) and (233)–(238):
    `integral_cexp_neg_mul_sq_add_I_mul`, `integral_cexp_neg_half_quadraticForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2105_14425

/-- One-dimensional complex Gaussian Fourier integral
`∫ k, exp (-a * k^2 + I * ξ * k) = (π / a)^(1/2) * exp (-ξ^2 / (4 * a))` for `0 < a`. -/
theorem integral_cexp_neg_mul_sq_add_I_mul {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ∫ k : ℝ, Complex.exp (-a * k ^ 2 + Complex.I * ξ * k) =
      ((Real.pi / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-ξ ^ 2 / (4 * a)) := by
  have hb : (-a : ℂ).re < 0 := by simpa using ha
  have h := integral_cexp_quadratic hb (Complex.I * ξ) 0
  have hint : (fun k : ℝ ↦ Complex.exp (-a * k ^ 2 + Complex.I * ξ * k)) =
      fun k : ℝ ↦ Complex.exp ((-a : ℂ) * (k : ℂ) ^ 2 + (Complex.I * ξ) * k + 0) := by
    ext k
    ring_nf
  rw [hint, h]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    rw [mul_pow, Complex.I_sq]
    ring

private def piCommMeasurableEquiv (ι₁ ι₂ : Type*) :
    (ι₁ → ι₂ → ℝ) ≃ᵐ (ι₂ → ι₁ → ℝ) where
  toFun z j i := z i j
  invFun z i j := z j i
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply i).comp (measurable_pi_apply j)

private lemma volume_preserving_piComm (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    MeasurePreserving (piCommMeasurableEquiv ι₁ ι₂) volume volume := by
  refine ⟨(piCommMeasurableEquiv ι₁ ι₂).measurable, ?_⟩
  let C : ι₂ → Set (Set (ι₁ → ℝ)) := fun _ ↦
    {B | ∃ t : ι₁ → Set ℝ, (∀ i, MeasurableSet (t i)) ∧ B = Set.pi Set.univ t}
  refine (Measure.pi_eq_generateFrom (C := C) (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    (fun B hB ↦ ?_)).symm
  · refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, ht, rfl⟩
      exact MeasurableSet.univ_pi ht
    · refine iSup_le fun i s ⟨t, ht, hst⟩ ↦ ?_
      subst hst
      classical
      refine MeasurableSpace.GenerateMeasurable.basic _
        ⟨Function.update (fun _ ↦ Set.univ) i t, fun k ↦ ?_, ?_⟩
      · obtain rfl | hki := eq_or_ne k i
        · simpa using ht
        · simp [hki]
      · ext x
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro hx k
          obtain rfl | hki := eq_or_ne k i
          · simpa using hx
          · simp [hki]
        · intro hx
          simpa using hx i
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _
    exact ⟨fun i ↦ t₁ i ∩ t₂ i, fun i ↦ (ht₁ i).inter (ht₂ i), by ext x; simp [forall_and]⟩
  · refine ⟨fun k : ℕ ↦ Set.pi Set.univ fun _ ↦ Metric.ball (0 : ℝ) k,
      fun k ↦ ⟨_, fun _ ↦ measurableSet_ball, rfl⟩,
      fun k ↦ by
        simp_rw [volume_pi, Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ measure_ball_lt_top, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Metric.mem_ball, dist_zero_right,
      forall_true_left, iff_true]
    rcases isEmpty_or_nonempty ι₁ with h_empty | h_nonempty
    · exact ⟨0, fun i ↦ (h_empty.false i).elim⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖x i‖)
      refine ⟨N, fun i ↦ lt_of_le_of_lt ?_ hN⟩
      exact Finset.le_sup' (fun i ↦ ‖x i‖) (Finset.mem_univ i)
  · choose t ht hB_eq using hB
    have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦ hB_eq j ▸ MeasurableSet.univ_pi (ht j)
    have hpre : (piCommMeasurableEquiv ι₁ ι₂) ⁻¹' (Set.pi Set.univ B) =
        Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ t j i := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      simp_rw [hB_eq, Set.mem_pi, Set.mem_univ, forall_const]
      exact forall_comm
    rw [Measure.map_apply (piCommMeasurableEquiv ι₁ ι₂).measurable (MeasurableSet.univ_pi hB_meas),
      hpre]
    simp_rw [hB_eq]
    simp_rw [volume_pi, Measure.pi_pi]
    exact Finset.prod_comm

private lemma posDef_eigenvectorUnitary_mul_transpose {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma posDef_eigenvectorUnitary_transpose_mul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma posDef_spectral_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hA.isHermitian.eigenvalues *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h := hA.isHermitian.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h

private lemma posDef_inv_spectral_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A⁻¹ = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun k ↦ (hA.isHermitian.eigenvalues k)⁻¹) *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hUU : U * Uᵀ = 1 := posDef_eigenvectorUnitary_mul_transpose hA
  have hUU' : Uᵀ * U = 1 := posDef_eigenvectorUnitary_transpose_mul hA
  refine Matrix.inv_eq_right_inv ?_
  calc
    A * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ)
        = (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ) := by
          rw [posDef_spectral_eq hA]
    _ = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun k ↦ (d k)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹)) * Uᵀ := by
          rw [hUU', Matrix.mul_one]
    _ = U * 1 * Uᵀ := by
          congr 2
          ext i j
          obtain rfl | hij := eq_or_ne i j
          · simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            exact mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
          · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hUU]

private lemma integral_cexp_neg_half_quadraticForm_pi {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (q : Fin n → ℝ) :
    ∫ x : Fin n → ℝ,
      Complex.exp (-Complex.I * ∑ v : Fin n, x v * q v -
        (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n, (A v₁ v₂ : ℂ) * x v₁ * x v₂) =
      (((4 * Real.pi) ^ n / A.det : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-∑ v₁ : Fin n, ∑ v₂ : Fin n, (A⁻¹ v₁ v₂ : ℂ) * q v₁ * q v₂) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hUU : U * Uᵀ = 1 := posDef_eigenvectorUnitary_mul_transpose hA
  have hUU' : Uᵀ * U = 1 := posDef_eigenvectorUnitary_transpose_mul hA
  have hdet_sq : U.det ^ 2 = 1 := by
    have h1 : (Uᵀ * U).det = (1 : Matrix (Fin n) (Fin n) ℝ).det := congrArg Matrix.det hUU'
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    linarith [sq U.det]
  have hdet_abs : |U.det| = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  have hdet_ne : U.det ≠ 0 := fun h ↦ by simp [h] at hdet_abs
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' U
  have hL_det : LinearMap.det L ≠ 0 := by
    simpa [L, LinearMap.det_toMatrix'] using hdet_ne
  have hL_map : Measure.map L volume = volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hL_det]
    simp [L, hdet_abs]
  have h_aesm : AEStronglyMeasurable (fun x : Fin n → ℝ ↦
      Complex.exp (-Complex.I * ∑ v : Fin n, x v * q v -
        (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n, (A v₁ v₂ : ℂ) * x v₁ * x v₂))
      (Measure.map L volume) := by
    rw [hL_map]
    fun_prop
  conv_lhs => rw [← hL_map]
  rw [integral_map L.continuous_on_pi.measurable.aemeasurable h_aesm]
  have h_quad (w : Fin n → ℝ) :
      (∑ v₁ : Fin n, ∑ v₂ : Fin n, (A v₁ v₂ : ℂ) * (L w v₁ : ℂ) * (L w v₂ : ℂ)) =
        ∑ k : Fin n, (d k : ℂ) * (w k : ℂ) ^ 2 := by
    have hR : (∑ v₁ : Fin n, ∑ v₂ : Fin n, A v₁ v₂ * L w v₁ * L w v₂) =
        ∑ k : Fin n, d k * w k ^ 2 := by
      have h1 : (∑ v₁ : Fin n, ∑ v₂ : Fin n, A v₁ v₂ * (U *ᵥ w) v₁ * (U *ᵥ w) v₂) =
          dotProduct (U *ᵥ w) (A *ᵥ (U *ᵥ w)) := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
        change (∑ v₂ : Fin n, A v₁ v₂ * (U *ᵥ w) v₁ * (U *ᵥ w) v₂) =
          (U *ᵥ w) v₁ * ∑ v₂ : Fin n, A v₁ v₂ * (U *ᵥ w) v₂
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₂ _ ↦ by ring
      have h2 : dotProduct (U *ᵥ w) (A *ᵥ (U *ᵥ w)) =
          dotProduct w (Matrix.diagonal d *ᵥ w) := by
        rw [posDef_spectral_eq hA]
        simp only [← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUU',
          Matrix.one_mulVec]
      have h3 : dotProduct w (Matrix.diagonal d *ᵥ w) = ∑ k : Fin n, d k * w k ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simpa [L, Matrix.toLin'_apply] using (h1.trans h2).trans h3
    exact_mod_cast hR
  have h_lin (w : Fin n → ℝ) :
      (∑ v : Fin n, (L w v : ℂ) * (q v : ℂ)) =
        ∑ k : Fin n, ((Uᵀ *ᵥ q) k : ℂ) * (w k : ℂ) := by
    have hR : (∑ v : Fin n, L w v * q v) = ∑ k : Fin n, (Uᵀ *ᵥ q) k * w k := by
      have h1 : (∑ v : Fin n, (U *ᵥ w) v * q v) = dotProduct q (U *ᵥ w) := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      have h2 : dotProduct q (U *ᵥ w) = dotProduct (Uᵀ *ᵥ q) w := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simpa [L, Matrix.toLin'_apply, dotProduct] using h1.trans h2
    exact_mod_cast hR
  have hint : (fun w : Fin n → ℝ ↦
      Complex.exp (-Complex.I * ∑ v : Fin n, L w v * q v -
        (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n, (A v₁ v₂ : ℂ) * L w v₁ * L w v₂)) =
      fun w : Fin n → ℝ ↦
        ∏ k : Fin n, Complex.exp ((-(d k / 4 : ℝ) : ℂ) * (w k : ℂ) ^ 2 +
          (-Complex.I * ((Uᵀ *ᵥ q) k : ℂ)) * (w k : ℂ) + 0) := by
    ext w
    push_cast
    rw [h_lin w, h_quad w, ← Complex.exp_sum]
    congr 1
    simp only [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hint, integral_fintype_prod_volume_eq_prod
    (f := fun k (x : ℝ) ↦ Complex.exp ((-(d k / 4 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
      (-Complex.I * ((Uᵀ *ᵥ q) k : ℂ)) * (x : ℂ) + 0))]
  have h_each (k : Fin n) :
      (∫ x : ℝ, Complex.exp ((-(d k / 4 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        (-Complex.I * ((Uᵀ *ᵥ q) k : ℂ)) * (x : ℂ) + 0)) =
      ((Real.pi : ℂ) / -(-(d k / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (0 - (-Complex.I * ((Uᵀ *ᵥ q) k : ℂ)) ^ 2 / (4 * (-(d k / 4 : ℝ) : ℂ))) :=
    integral_cexp_quadratic
      (by simpa using neg_neg_of_pos (div_pos (hA.eigenvalues_pos k) (by norm_num : (0 : ℝ) < 4)))
      (-Complex.I * ((Uᵀ *ᵥ q) k : ℂ)) 0
  simp_rw [h_each, neg_neg, zero_sub]
  rw [Finset.prod_mul_distrib]
  congr 1
  · have h_prod_real : (∏ k : Fin n, (4 * Real.pi / d k)) = (4 * Real.pi) ^ n / A.det := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hdet := hA.isHermitian.det_eq_prod_eigenvalues
      simpa [d] using hdet.symm
    have h_nonneg : ∀ k : Fin n, 0 ≤ 4 * Real.pi / d k := fun k ↦
      div_nonneg (by positivity) (hA.eigenvalues_pos k).le
    have h_cpow : (∏ k : Fin n, ((Real.pi : ℂ) / ((d k / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) =
        ∏ k : Fin n, (((4 * Real.pi / d k : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h_eq_R : (Real.pi : ℂ) / ((d k / 4 : ℝ) : ℂ) = ((4 * Real.pi / d k : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h_eq_R, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (h_nonneg k)]
    have h_prod_rpow : (∏ k : Fin n, (4 * Real.pi / d k) ^ (1 / 2 : ℝ)) =
        (∏ k : Fin n, (4 * Real.pi / d k)) ^ (1 / 2 : ℝ) := by
      have h_ind : ∀ s : Finset (Fin n),
          (∏ k ∈ s, (4 * Real.pi / d k) ^ (1 / 2 : ℝ)) =
            (∏ k ∈ s, (4 * Real.pi / d k)) ^ (1 / 2 : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            ← Real.mul_rpow (h_nonneg a) (Finset.prod_nonneg fun k _ ↦ h_nonneg k)]
      exact h_ind Finset.univ
    rw [h_cpow, ← Complex.ofReal_prod, h_prod_rpow, h_prod_real,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_nonneg (by positivity) hA.det_pos.le)]
  · rw [← Complex.exp_sum]
    congr 1
    have h_inv_R : (∑ v₁ : Fin n, ∑ v₂ : Fin n, A⁻¹ v₁ v₂ * q v₁ * q v₂) =
        ∑ k : Fin n, (Uᵀ *ᵥ q) k ^ 2 / d k := by
      have h1 : (∑ v₁ : Fin n, ∑ v₂ : Fin n, A⁻¹ v₁ v₂ * q v₁ * q v₂) =
          dotProduct q (A⁻¹ *ᵥ q) := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
        change (∑ v₂ : Fin n, A⁻¹ v₁ v₂ * q v₁ * q v₂) =
          q v₁ * ∑ v₂ : Fin n, A⁻¹ v₁ v₂ * q v₂
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₂ _ ↦ by ring
      have h2 : dotProduct q (A⁻¹ *ᵥ q) =
          dotProduct (Uᵀ *ᵥ q) (Matrix.diagonal (fun k ↦ (d k)⁻¹) *ᵥ (Uᵀ *ᵥ q)) := by
        rw [posDef_inv_spectral_eq hA]
        simp only [← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h3 : dotProduct (Uᵀ *ᵥ q) (Matrix.diagonal (fun k ↦ (d k)⁻¹) *ᵥ (Uᵀ *ᵥ q)) =
          ∑ k : Fin n, (Uᵀ *ᵥ q) k ^ 2 / d k := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      exact (h1.trans h2).trans h3
    have h_inv_C : (∑ v₁ : Fin n, ∑ v₂ : Fin n, (A⁻¹ v₁ v₂ : ℂ) * (q v₁ : ℂ) * (q v₂ : ℂ)) =
        ∑ k : Fin n, ((Uᵀ *ᵥ q) k ^ 2 / d k : ℝ) := by
      exact_mod_cast h_inv_R
    rw [h_inv_C, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdk : ((d k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hA.eigenvalues_pos k).ne'
    rw [mul_pow, neg_sq, Complex.I_sq]
    push_cast
    field_simp [hdk]

/-- Multivariate complex Gaussian integral over `Fin n → EuclideanSpace ℝ (Fin D)` for a real
positive-definite matrix `A`:
`∫ y, exp (-I * ∑ v, inner ℝ (y v) (p v) - (1/4) * ∑ v₁ v₂, A v₁ v₂ * inner ℝ (y v₁) (y v₂))`
`= ((4π)^(D*n) / det A)^(1/2) * exp (-∑ v₁ v₂, A⁻¹ v₁ v₂ * inner ℝ (p v₁) (p v₂))`. -/
theorem integral_cexp_neg_half_quadraticForm {n D : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (p : Fin n → EuclideanSpace ℝ (Fin D)) :
    ∫ y : Fin n → EuclideanSpace ℝ (Fin D),
      Complex.exp (-Complex.I * ∑ v : Fin n, inner ℝ (y v) (p v) -
        (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n, (A v₁ v₂ : ℂ) * inner ℝ (y v₁) (y v₂)) =
      (((4 * Real.pi) ^ (D * n : ℝ) / A.det ^ (D : ℝ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-∑ v₁ : Fin n, ∑ v₂ : Fin n, (A⁻¹ v₁ v₂ : ℂ) * inner ℝ (p v₁) (p v₂)) := by
  let e₁ : (Fin D → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin D) := MeasurableEquiv.toLp 2 (Fin D → ℝ)
  have he₁ : MeasurePreserving e₁ volume volume := PiLp.volume_preserving_toLp (Fin D)
  let e₂ : (Fin n → Fin D → ℝ) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin D)) :=
    MeasurableEquiv.piCongrRight fun _ ↦ e₁
  have he₂ : MeasurePreserving e₂ volume volume := volume_preserving_pi (fun _ ↦ he₁)
  let e₃ : (Fin D → Fin n → ℝ) ≃ᵐ (Fin n → Fin D → ℝ) := piCommMeasurableEquiv (Fin D) (Fin n)
  have he₃ : MeasurePreserving e₃ volume volume := volume_preserving_piComm (Fin D) (Fin n)
  rw [← he₂.integral_comp', ← he₃.integral_comp']
  have h_inner_p (z : Fin D → Fin n → ℝ) :
      (∑ v : Fin n, inner ℝ (e₁ (fun i ↦ z i v)) (p v)) =
        ∑ i : Fin D, ∑ v : Fin n, z i v * (p v).ofLp i := by
    simp only [e₁, MeasurableEquiv.toLp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  have h_inner_y (z : Fin D → Fin n → ℝ) (v₁ v₂ : Fin n) :
      inner ℝ (e₁ (fun i ↦ z i v₁)) (e₁ (fun i ↦ z i v₂)) =
        ∑ i : Fin D, z i v₁ * z i v₂ := by
    simp only [e₁, MeasurableEquiv.toLp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hint : (fun z : Fin D → Fin n → ℝ ↦
      Complex.exp (-Complex.I * ∑ v : Fin n, inner ℝ (e₂ (e₃ z) v) (p v) -
        (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n,
          (A v₁ v₂ : ℂ) * inner ℝ (e₂ (e₃ z) v₁) (e₂ (e₃ z) v₂))) =
      fun z : Fin D → Fin n → ℝ ↦
        ∏ i : Fin D, Complex.exp (-Complex.I * ∑ v : Fin n, z i v * (p v).ofLp i -
          (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n, (A v₁ v₂ : ℂ) * z i v₁ * z i v₂) := by
    ext z
    rw [← Complex.exp_sum]
    congr 1
    have hp_C : ((∑ v : Fin n, inner ℝ (e₂ (e₃ z) v) (p v) : ℝ) : ℂ) =
        ∑ i : Fin D, ∑ v : Fin n, (z i v : ℂ) * ((p v).ofLp i : ℂ) := by
      exact_mod_cast h_inner_p z
    have hy_C (v₁ v₂ : Fin n) :
        ((inner ℝ (e₂ (e₃ z) v₁) (e₂ (e₃ z) v₂) : ℝ) : ℂ) =
          ∑ i : Fin D, (z i v₁ : ℂ) * (z i v₂ : ℂ) := by
      exact_mod_cast h_inner_y z v₁ v₂
    have hy_sum :
        (∑ v₁ : Fin n, ∑ v₂ : Fin n,
            (A v₁ v₂ : ℂ) * ((inner ℝ (e₂ (e₃ z) v₁) (e₂ (e₃ z) v₂) : ℝ) : ℂ)) =
          ∑ i : Fin D, ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            (A v₁ v₂ : ℂ) * (z i v₁ : ℂ) * (z i v₂ : ℂ) := by
      have h1 :
          (∑ v₁ : Fin n, ∑ v₂ : Fin n,
              (A v₁ v₂ : ℂ) * ((inner ℝ (e₂ (e₃ z) v₁) (e₂ (e₃ z) v₂) : ℝ) : ℂ)) =
            ∑ v₁ : Fin n, ∑ v₂ : Fin n, ∑ i : Fin D,
              (A v₁ v₂ : ℂ) * (z i v₁ : ℂ) * (z i v₂ : ℂ) := by
        refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
        rw [hy_C v₁ v₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 :
          (∑ v₁ : Fin n, ∑ v₂ : Fin n, ∑ i : Fin D,
              (A v₁ v₂ : ℂ) * (z i v₁ : ℂ) * (z i v₂ : ℂ)) =
            ∑ v₁ : Fin n, ∑ i : Fin D, ∑ v₂ : Fin n,
              (A v₁ v₂ : ℂ) * (z i v₁ : ℂ) * (z i v₂ : ℂ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, h2, Finset.sum_comm]
    have h_term1 : -Complex.I * ∑ i : Fin D, ∑ v : Fin n, (z i v : ℂ) * ((p v).ofLp i : ℂ) =
        ∑ i : Fin D, -Complex.I * ((∑ v : Fin n, z i v * (p v).ofLp i : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      rfl
    have h_term2 : (1 / 4 : ℂ) * ∑ i : Fin D, ∑ v₁ : Fin n, ∑ v₂ : Fin n,
          (A v₁ v₂ : ℂ) * (z i v₁ : ℂ) * (z i v₂ : ℂ) =
        ∑ i : Fin D, (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n,
          (A v₁ v₂ : ℂ) * (z i v₁ : ℂ) * (z i v₂ : ℂ) :=
      Finset.mul_sum _ _ _
    rw [hp_C, hy_sum, h_term1, h_term2, ← Finset.sum_sub_distrib]
  have h_prod_eval :
      (∏ i : Fin D, ∫ x : Fin n → ℝ,
        Complex.exp (-Complex.I * ∑ v : Fin n, x v * (p v).ofLp i -
          (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n, (A v₁ v₂ : ℂ) * x v₁ * x v₂)) =
      ∏ i : Fin D, (((4 * Real.pi) ^ n / A.det : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-∑ v₁ : Fin n, ∑ v₂ : Fin n,
          (A⁻¹ v₁ v₂ : ℂ) * ((p v₁).ofLp i : ℂ) * ((p v₂).ofLp i : ℂ)) :=
    Finset.prod_congr rfl fun i _ ↦
      integral_cexp_neg_half_quadraticForm_pi hA (fun v ↦ (p v).ofLp i)
  rw [hint, integral_fintype_prod_volume_eq_prod
    (f := fun i (x : Fin n → ℝ) ↦ Complex.exp (-Complex.I * ∑ v : Fin n, x v * (p v).ofLp i -
      (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n, (A v₁ v₂ : ℂ) * x v₁ * x v₂)),
    h_prod_eval, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_nonneg : 0 ≤ (4 * Real.pi) ^ n / A.det :=
      div_nonneg (by positivity) hA.det_pos.le
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h_nonneg, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul h_nonneg, mul_comm (1 / 2 : ℝ) (D : ℝ), Real.rpow_mul h_nonneg,
      Real.rpow_natCast]
    have h_pow_eq : ((4 * Real.pi) ^ n / A.det) ^ D =
        (4 * Real.pi) ^ (D * n : ℝ) / A.det ^ (D : ℝ) := by
      rw [div_pow, ← pow_mul, mul_comm n D]
      norm_cast
    rw [h_pow_eq, ← Complex.ofReal_cpow (div_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hA.det_pos.le _))]
  · rw [← Complex.exp_sum]
    congr 1
    have hp_inner (v₁ v₂ : Fin n) : (inner ℝ (p v₁) (p v₂) : ℂ) =
        ∑ i : Fin D, ((p v₁).ofLp i : ℂ) * ((p v₂).ofLp i : ℂ) := by
      have hR : inner ℝ (p v₁) (p v₂) = ∑ i : Fin D, (p v₁).ofLp i * (p v₂).ofLp i := by
        simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      exact_mod_cast hR
    have h_rew :
        (∑ v₁ : Fin n, ∑ v₂ : Fin n, (A⁻¹ v₁ v₂ : ℂ) * inner ℝ (p v₁) (p v₂)) =
          ∑ i : Fin D, ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            (A⁻¹ v₁ v₂ : ℂ) * ((p v₁).ofLp i : ℂ) * ((p v₂).ofLp i : ℂ) := by
      have h1 :
          (∑ v₁ : Fin n, ∑ v₂ : Fin n, (A⁻¹ v₁ v₂ : ℂ) * inner ℝ (p v₁) (p v₂)) =
            ∑ v₁ : Fin n, ∑ v₂ : Fin n, ∑ i : Fin D,
              (A⁻¹ v₁ v₂ : ℂ) * ((p v₁).ofLp i : ℂ) * ((p v₂).ofLp i : ℂ) := by
        refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
        rw [hp_inner v₁ v₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 :
          (∑ v₁ : Fin n, ∑ v₂ : Fin n, ∑ i : Fin D,
              (A⁻¹ v₁ v₂ : ℂ) * ((p v₁).ofLp i : ℂ) * ((p v₂).ofLp i : ℂ)) =
            ∑ v₁ : Fin n, ∑ i : Fin D, ∑ v₂ : Fin n,
              (A⁻¹ v₁ v₂ : ℂ) * ((p v₁).ofLp i : ℂ) * ((p v₂).ofLp i : ℂ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, h2, Finset.sum_comm]
    rw [h_rew, Finset.sum_neg_distrib]

end Papers.arxiv_2105_14425

end
