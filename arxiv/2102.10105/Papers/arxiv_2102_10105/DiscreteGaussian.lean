module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import Papers.arxiv_2102_10105.DiscreteFractionalCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Continuous and Discrete-in-Time Gaussian Kernels

This module formalizes Sections 2.1 and 2.2 (Proposition 2.1, Eq. (2.3), Proposition 2.2,
Eq. (2.4)) of Abadias, Alvarez, and Díaz
(`arXiv:2102.10105v2`, `main.tex`) on a finite-dimensional real inner
product space `E`, proved under standard Lean axioms: `pdeFourier`/`pdeFourierInv`,
and `discreteGaussian` (positivity, smoothness, and backward-Euler Laplacian identity).
-/

public section

namespace Papers.arxiv_2102_10105
open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real Topology
open scoped RealInnerProductSpace FourierTransform ContDiff ENNReal NNReal

/-- Continuous linear trace functional mapping a bilinear form on `E` to its Laplacian trace. -/
noncomputable def laplacianTraceCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
    ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
/-- Expresses the Laplacian `Δ f x` as `laplacianTraceCLM E (iteratedFDeriv ℝ 2 f x)`. -/
theorem laplacian_eq_laplacianTraceCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) (x : E) :
    Δ f x = laplacianTraceCLM E (iteratedFDeriv ℝ 2 f x) :=
  TauCeti.laplacian_eq_traceL_iteratedFDeriv f x

/-! ### Non-Unitary PDE Fourier Transform and Continuous Gaussian Kernel -/
section ContinuousGaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Positivity of the continuous Gaussian heat kernel for `t > 0`. -/
theorem heatKernel_pos' {t : ℝ} (ht : 0 < t) (x : E) : 0 < TauCeti.heatKernel t x := by
  exact TauCeti.heatKernel_pos ht x

section Measure
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Non-unitary PDE Fourier transform `(ℱ u)(ξ) = ∫_E e^{-i ⟪x, ξ⟫} u(x) dx`. -/
noncomputable def pdeFourier (u : E → ℂ) (ξ : E) : ℂ :=
  ∫ x : E, Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * u x
/-- Unapplied definitional equality for `pdeFourier`. -/
theorem pdeFourier_def (u : E → ℂ) : pdeFourier u =
    fun ξ => ∫ x : E, Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * u x := by rfl
/-- Evaluation formula for `pdeFourier`. -/
@[simp] theorem pdeFourier_apply (u : E → ℂ) (ξ : E) :
    pdeFourier u ξ = ∫ x : E, Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * u x := by rfl

/-- Non-unitary inverse Fourier transform `(ℱ⁻¹ u)(ξ) = (ℱ u)(-ξ)`. -/
noncomputable def pdeFourierInv (u : E → ℂ) (ξ : E) : ℂ := pdeFourier u (-ξ)
/-- Unapplied definitional equality for `pdeFourierInv`. -/
theorem pdeFourierInv_def (u : E → ℂ) : pdeFourierInv u = fun ξ => pdeFourier u (-ξ) := by rfl
/-- Evaluation formula for `pdeFourierInv`. -/
@[simp] theorem pdeFourierInv_apply (u : E → ℂ) (ξ : E) :
    pdeFourierInv u ξ = pdeFourier u (-ξ) := by rfl

/-- Relation between `pdeFourier` and Mathlib's `(2π)`-normalized Fourier integral `𝓕`. -/
theorem pdeFourier_eq_fourierIntegral (u : E → ℂ) (ξ : E) :
    pdeFourier u ξ = 𝓕 u ((2 * Real.pi)⁻¹ • ξ) := by
  rw [pdeFourier_apply, Real.fourier_eq]
  congr 1; ext x; rw [inner_smul_right, Circle.smul_def, Real.fourierChar_apply]; congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  push_cast; field_simp

/-- Unit total mass of the continuous Gaussian heat kernel for `t > 0`. -/
theorem integral_heatKernel_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ x : E, TauCeti.heatKernel t x = 1 := by exact TauCeti.integral_heatKernel ht

/-- Non-unitary PDE Fourier transform `ℱ(G_t)(ξ) = e^{-t ‖ξ‖²}` for `t > 0`. -/
theorem pdeFourier_heatKernel {t : ℝ} (ht : 0 < t) (ξ : E) :
    pdeFourier (fun x : E => (TauCeti.heatKernel t x : ℂ)) ξ =
      Complex.exp (-(t : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  rw [pdeFourier_eq_fourierIntegral, TauCeti.fourier_heatKernel ht]
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le), mul_pow],
    show -(4 * Real.pi ^ 2 * t * ((2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2)) = -(t * ‖ξ‖ ^ 2) by
      field_simp; ring]
  push_cast; ring_nf

/-- Second moment `∫_E ‖x‖² G_t(x) dx = 2 N t` of the continuous Gaussian kernel for `t > 0`. -/
theorem integral_norm_sq_mul_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : E, ‖x‖ ^ 2 * TauCeti.heatKernel t x = 2 * (Module.finrank ℝ E : ℝ) * t := by
  have hzero : ∫ x : E, Δ (TauCeti.heatKernel t : E → ℝ) x = 0 := by
    rw [funext (laplacian_eq_laplacianTraceCLM (TauCeti.heatKernel t)),
      (laplacianTraceCLM E).integral_comp_comm (TauCeti.integrable_iteratedFDeriv_heatKernel ht 2),
      TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero ht (by decide), map_zero]
  have hint_sq : Integrable (fun x : E => ‖x‖ ^ 2 * TauCeti.heatKernel t x) volume := by
    simpa [Real.rpow_two] using TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) ht zero_le_two
  rw [show (fun x : E => Δ (TauCeti.heatKernel t : E → ℝ) x) =
      fun x : E => (4 * t ^ 2)⁻¹ * (‖x‖ ^ 2 * TauCeti.heatKernel t x) -
        ((Module.finrank ℝ E : ℝ) / (2 * t)) * TauCeti.heatKernel t x by
        ext x; rw [TauCeti.laplacian_heatKernel]; ring,
    integral_sub (hint_sq.const_mul _) ((TauCeti.integrable_heatKernel ht).const_mul _),
    integral_const_mul, integral_const_mul, TauCeti.integral_heatKernel ht, mul_one,
    sub_eq_zero] at hzero
  have ht0 : t ≠ 0 := ht.ne'
  calc ∫ x : E, ‖x‖ ^ 2 * TauCeti.heatKernel t x
      = 4 * t ^ 2 * ((4 * t ^ 2)⁻¹ * ∫ x : E, ‖x‖ ^ 2 * TauCeti.heatKernel t x) := by field_simp
    _ = 4 * t ^ 2 * ((Module.finrank ℝ E : ℝ) / (2 * t)) := by rw [hzero]
    _ = 2 * (Module.finrank ℝ E : ℝ) * t := by field_simp; ring

/-- Exact `L^p` norm of the continuous Gaussian heat kernel for `1 ≤ p < ∞`. -/
theorem eLpNorm_heatKernel_eq {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (TauCeti.heatKernel t : E → ℝ) p volume =
      ENNReal.ofReal (p.toReal ^ (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal)) *
        (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans_le (by exact_mod_cast ENNReal.toReal_mono hpt hp)
  set N : ℝ := (Module.finrank ℝ E : ℝ); have htp : 0 < t / p.toReal := div_pos ht hpr_pos
  have hpw : ∀ x : E, (TauCeti.heatKernel t x) ^ p.toReal =
      (p.toReal ^ (-N / 2) * (4 * Real.pi * t) ^ (-N / 2 * (p.toReal - 1))) *
        TauCeti.heatKernel (t / p.toReal) x := fun x => by
    rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul (by positivity),
      ← Real.exp_mul, show -‖x‖ ^ 2 / (4 * t) * p.toReal = -‖x‖ ^ 2 / (4 * (t / p.toReal)) by
        field_simp, show 4 * Real.pi * (t / p.toReal) = (4 * Real.pi * t) * p.toReal⁻¹ by ring,
      Real.mul_rpow (x := 4 * Real.pi * t) (y := p.toReal⁻¹) (by positivity) (by positivity),
      Real.inv_rpow hpr_pos.le, ← Real.rpow_neg hpr_pos.le,
      show -(-(Module.finrank ℝ E : ℝ) / 2) = N / 2 by simp [N]; ring]
    have hcomb : (4 * Real.pi * t) ^ (-N / 2 * (p.toReal - 1)) * (4 * Real.pi * t) ^ (-N / 2) =
        (4 * Real.pi * t) ^ (-N / 2 * p.toReal) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc (4 * Real.pi * t) ^ (-N / 2 * p.toReal) * Real.exp (-‖x‖ ^ 2 / (4 * (t / p.toReal)))
        = (4 * Real.pi * t) ^ (-N / 2 * (p.toReal - 1)) * (4 * Real.pi * t) ^ (-N / 2) *
            (p.toReal ^ (-N / 2) * p.toReal ^ (N / 2)) *
            Real.exp (-‖x‖ ^ 2 / (4 * (t / p.toReal))) := by
          rw [hcomb, ← Real.rpow_add hpr_pos, show -N / 2 + N / 2 = 0 by ring, Real.rpow_zero,
            mul_one]
      _ = (p.toReal ^ (-N / 2) * (4 * Real.pi * t) ^ (-N / 2 * (p.toReal - 1))) *
            ((4 * Real.pi * t) ^ (-N / 2) * p.toReal ^ (N / 2) *
              Real.exp (-‖x‖ ^ 2 / (4 * (t / p.toReal)))) := by ring
  have hlint : ∫⁻ x : E, ‖TauCeti.heatKernel t x‖ₑ ^ p.toReal =
      ENNReal.ofReal (p.toReal ^ (-N / 2) * (4 * Real.pi * t) ^ (-N / 2 * (p.toReal - 1))) := by
    rw [show (fun x : E => ‖TauCeti.heatKernel t x‖ₑ ^ p.toReal) = fun x : E =>
        ENNReal.ofReal (p.toReal ^ (-N / 2) * (4 * Real.pi * t) ^ (-N / 2 * (p.toReal - 1))) *
          ENNReal.ofReal (TauCeti.heatKernel (t / p.toReal) x) by
        ext x; rw [Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos ht x).le,
          ENNReal.ofReal_rpow_of_pos (TauCeti.heatKernel_pos ht x), hpw x,
          ENNReal.ofReal_mul (by positivity)],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel htp)
        (Filter.Eventually.of_forall fun x => (TauCeti.heatKernel_pos htp x).le),
      TauCeti.integral_heatKernel htp, ENNReal.ofReal_one, mul_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (TauCeti.contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable, hlint,
    ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hpr_pos.le, ← Real.rpow_mul (by positivity)]
  congr 2 <;> (congr 1; field_simp)

/-- Scaling bound on the `L^p` norm of `fderiv ℝ (heatKernel t)` for `1 ≤ p ≤ ∞`. -/
theorem exists_eLpNorm_fderiv_heatKernel_le {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      eLpNorm (fun x : E => fderiv ℝ (TauCeti.heatKernel t : E → ℝ) x) p volume ≤
        ENNReal.ofReal (C * t ^ (-(Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) - 1 / 2)) := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) 1
  set α : ℝ := -(Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal)
  refine ⟨C₀ * (8 * Real.pi) ^ α, by positivity, fun {t} ht => ?_⟩
  have h2t : 0 < 2 * t := mul_pos two_pos ht
  have hpt : ∀ x : E, ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) x‖ₑ ≤
      ENNReal.ofReal (C₀ * t ^ (-(1 : ℝ) / 2)) * ‖TauCeti.heatKernel (2 * t) x‖ₑ := fun x => by
    rw [Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos h2t x).le,
      ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact ENNReal.ofReal_le_ofReal (by simpa using hbound t ht x)
  calc eLpNorm (fun x : E => fderiv ℝ (TauCeti.heatKernel t : E → ℝ) x) p volume
      ≤ ENNReal.ofReal (C₀ * t ^ (-(1 : ℝ) / 2)) *
          eLpNorm (TauCeti.heatKernel (2 * t) : E → ℝ) p volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
          ((TauCeti.contDiff_heatKernel (k := (1 : ℕ)) t).continuous_fderiv
            one_ne_zero).aestronglyMeasurable (Filter.Eventually.of_forall hpt)
    _ ≤ ENNReal.ofReal (C₀ * t ^ (-(1 : ℝ) / 2)) *
          ENNReal.ofReal ((4 * Real.pi * (2 * t)) ^ α) := by
        gcongr; exact TauCeti.eLpNorm_heatKernel_le h2t hp
    _ = ENNReal.ofReal (C₀ * (8 * Real.pi) ^ α * t ^ (α - 1 / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show 4 * Real.pi * (2 * t) = (8 * Real.pi) * t by ring,
          Real.mul_rpow (by positivity) ht.le,
          show C₀ * t ^ (-(1 : ℝ) / 2) * ((8 * Real.pi) ^ α * t ^ α) =
            C₀ * (8 * Real.pi) ^ α * (t ^ α * t ^ (-(1 : ℝ) / 2)) by ring, ← Real.rpow_add ht]
        congr 2; ring

/-- Counterexample: `(4πt)^{-1/2}` integrates to `2 √π ≠ 1` at `t = 1` on `ℝ²`. -/
theorem erratum_gauss_unnormalized_prefactor :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      (4 * Real.pi * 1) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4)) =
        2 * Real.sqrt Real.pi ∧ (2 * Real.sqrt Real.pi : ℝ) ≠ 1 := by
  have hrew : (fun x : EuclideanSpace ℝ (Fin 2) =>
      (4 * Real.pi * 1) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4)) =
      fun x => (2 * Real.sqrt Real.pi) * TauCeti.heatKernel 1 x := by
    ext x; rw [TauCeti.heatKernel_apply]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, mul_one]
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show -(2 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one,
      show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
    field_simp; rw [Real.sq_sqrt Real.pi_pos.le]
  refine ⟨by rw [hrew, integral_const_mul, TauCeti.integral_heatKernel zero_lt_one, mul_one], ?_⟩
  linarith [(Real.lt_sqrt zero_le_one).mpr (by linarith [Real.two_le_pi] : (1 : ℝ) ^ 2 < Real.pi)]

/-- Counterexample: `(2π)^{-N/2}` Fourier prefactor gives `(2π)^{-1/2} ≠ e^0` at `ξ = 0` on `ℝ¹`. -/
theorem erratum_fourier_prefactor_at_zero :
    (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
      (∫ x : EuclideanSpace ℝ (Fin 1), TauCeti.heatKernel 1 x) =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) ∧ (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≠ Real.exp 0 := by
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one,
    TauCeti.integral_heatKernel zero_lt_one, mul_one, Real.exp_zero]
  exact ⟨trivial, (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Real.two_le_pi])
    (by norm_num)).ne⟩

end Measure
end ContinuousGaussian

/-! ### Discrete-in-Time Gaussian Kernel -/

section DiscreteGaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Discrete-in-time Gaussian `(h^n Γ(n))⁻¹ ∫_0^∞ e^{-t/h} t^{n-1} G_t(x) dt`. -/
noncomputable def discreteGaussian (n : ℕ) (h : ℝ) (x : E) : ℝ :=
  (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x
/-- Unapplied definitional equality for `discreteGaussian`. -/
theorem discreteGaussian_def (n : ℕ) (h : ℝ) :
    (discreteGaussian n h : E → ℝ) = fun x => (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x := by rfl
/-- Pointwise evaluation formula for `discreteGaussian`. -/
theorem discreteGaussian_apply (n : ℕ) (h : ℝ) (x : E) :
    discreteGaussian n h x = (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x := by rfl
/-- At `n = 0`, `discreteGaussian 0 h x = 0` because `Γ(0) = 0`. -/
@[simp] theorem discreteGaussian_zero_left (h : ℝ) (x : E) : discreteGaussian 0 h x = 0 := by
  simp [discreteGaussian]
/-- Spatial evenness `𝒢_{n,h}(-x) = 𝒢_{n,h}(x)` of the discrete Gaussian kernel. -/
@[simp] theorem discreteGaussian_neg (n : ℕ) (h : ℝ) (x : E) :
    discreteGaussian n h (-x) = discreteGaussian n h x := by
  simp_rw [discreteGaussian_apply, TauCeti.heatKernel_neg]
/-- Nonnegativity of the discrete Gaussian kernel for `0 ≤ h`. -/
theorem discreteGaussian_nonneg (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (x : E) :
    0 ≤ discreteGaussian n h x := by
  cases n with
  | zero => simp
  | succ m =>
    rw [discreteGaussian_apply]
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg hh _)
      (Real.Gamma_pos_of_pos (by positivity)).le)) (setIntegral_nonneg measurableSet_Ioi
      fun t ht => mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.out.le _))
        (TauCeti.heatKernel_pos ht x).le)

private lemma gammaWeight_nat_inv {n : ℕ} (hn : 1 ≤ n) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    h⁻¹ ^ (n : ℝ) / Real.Gamma (n : ℝ) * t ^ ((n : ℝ) - 1) * Real.exp (-(h⁻¹ * t)) =
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ * (Real.exp (-t / h) * t ^ (n - 1)) := by
  rw [Real.rpow_natCast, inv_pow, show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hn, Nat.cast_one], Real.rpow_natCast]
  have hG := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).ne'
  have hpow : h ^ n ≠ 0 := pow_ne_zero n hh.ne'; field_simp
private lemma aestronglyMeasurable_gammaMeasure_of_continuousOn {F : Type*}
    [NormedAddCommGroup F] {a r : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Set.Ioi 0)) :
    AEStronglyMeasurable f (gammaMeasure a r) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]
  exact (hf.aestronglyMeasurable measurableSet_Ioi).mono_ac (withDensity_absolutelyContinuous _ _)
/-- Rewrites integration against `gammaMeasure n h⁻¹` as an explicit `(0, ∞)` Gamma integral. -/
theorem integral_gammaMeasure_nat_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) (f : ℝ → F) :
    ∫ t, f t ∂gammaMeasure (n : ℝ) h⁻¹ = (h ^ n * Real.Gamma (n : ℝ))⁻¹ •
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t / h) * t ^ (n - 1)) • f t := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi
    (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) (inv_pos.mpr hh) f, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
    rw [gammaWeight_nat_inv hn hh ht, mul_smul]
/-- Characterizes `gammaMeasure n h⁻¹` integrability via weighted integrability on `(0, ∞)`. -/
theorem integrable_gammaMeasure_nat_inv_iff {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    (f : ℝ → ℝ) : Integrable f (gammaMeasure (n : ℝ) h⁻¹) ↔
      IntegrableOn (fun t => Real.exp (-t / h) * t ^ (n - 1) * f t) (Set.Ioi (0 : ℝ)) volume := by
  have ha : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  set c : ℝ := (h ^ n * Real.Gamma (n : ℝ))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero n hh.ne') (Real.Gamma_pos_of_pos ha).ne')
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha (inv_pos.mpr hh) f,
    integrableOn_congr_fun (g := fun t => c * (Real.exp (-t / h) * t ^ (n - 1) * f t))
      (fun t ht => by simp only [smul_eq_mul, gammaWeight_nat_inv hn hh ht, c, mul_assoc])
      measurableSet_Ioi]
  exact ⟨fun hint => IntegrableOn.congr_fun (hint.const_mul c⁻¹)
    (fun _ _ => by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]) measurableSet_Ioi,
    fun hint => hint.const_mul c⟩
/-- Expresses `discreteGaussian n h x` as the `gammaMeasure` integral of `heatKernel · x`. -/
theorem discreteGaussian_eq_integral_gammaMeasure {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    (x : E) : discreteGaussian n h x = ∫ t, TauCeti.heatKernel t x ∂gammaMeasure (n : ℝ) h⁻¹ := by
  rw [integral_gammaMeasure_nat_inv hn hh, discreteGaussian_apply, smul_eq_mul]; rfl

/-- Time-uniform spatial bound `G_t(x) ≤ (2π)^{-N/2} √(N!) / ‖x‖^N` for `t > 0` and `x ≠ 0`. -/
theorem heatKernel_le_const_div_norm_pow {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    TauCeti.heatKernel t x ≤ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E := by
  set N : ℕ := Module.finrank ℝ E; set v : ℝ := ‖x‖ ^ 2 / (2 * t)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv_pos : 0 < v := div_pos (pow_pos hx_pos 2) (mul_pos two_pos ht)
  have hfac_le : v ^ N * Real.exp (-v) ≤ (N.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
      (Real.pow_div_factorial_le_exp v hv_pos.le N)) (Real.exp_pos _).le).trans_eq
      (by rw [show (Real.exp v * (N.factorial : ℝ)) * Real.exp (-v) =
            (N.factorial : ℝ) * (Real.exp v * Real.exp (-v)) by ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have hsqrt := Real.sqrt_le_sqrt hfac_le
  have hv_pow : v ^ N = ((‖x‖ / Real.sqrt (2 * t)) ^ N) ^ 2 := by
    simp only [v]; conv_lhs => rw [(Real.sq_sqrt (by positivity : 0 ≤ 2 * t)).symm]
    rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2 N]
  rw [hv_pow, show Real.exp (-v) = (Real.exp (-‖x‖ ^ 2 / (4 * t))) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; simp only [v]; ring, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (pow_nonneg (by positivity) N) (Real.exp_pos _).le)] at hsqrt
  have hs : (2 * t) ^ (-(N : ℝ) / 2) = ((Real.sqrt (2 * t)) ^ N)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg (by positivity)]; congr 1; ring
  rw [TauCeti.heatKernel_apply, show 4 * Real.pi * t = (2 * Real.pi) * (2 * t) by ring,
    Real.mul_rpow (by positivity) (by positivity), hs, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hx_pos N), show (2 * Real.pi) ^ (-(N : ℝ) / 2) / (Real.sqrt (2 * t)) ^ N *
      Real.exp (-‖x‖ ^ 2 / (4 * t)) * ‖x‖ ^ N = (2 * Real.pi) ^ (-(N : ℝ) / 2) *
        ((‖x‖ / Real.sqrt (2 * t)) ^ N * Real.exp (-‖x‖ ^ 2 / (4 * t))) by rw [div_pow]; ring]
  exact mul_le_mul_of_nonneg_left hsqrt (by positivity)

private lemma aestronglyMeasurable_heatKernel_gammaMeasure {a r : ℝ} (x : E) :
    AEStronglyMeasurable (fun t : ℝ => TauCeti.heatKernel t x) (gammaMeasure a r) :=
  aestronglyMeasurable_gammaMeasure_of_continuousOn fun t ht => by
    have ht0 : 0 < t := ht.out; simp only [TauCeti.heatKernel_apply]
    exact ((ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by positivity))).mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (by fun_prop) (by positivity)))).continuousWithinAt

/-- Integrability of the `discreteGaussian` time integrand on `(0, ∞)` away from the origin. -/
theorem integrableOn_discreteGaussian_integrand {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x)
      (Set.Ioi (0 : ℝ)) volume := by
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) (inv_pos.mpr hh)
  rw [← integrable_gammaMeasure_nat_inv_iff hn hh]
  refine Integrable.of_bound (aestronglyMeasurable_heatKernel_gammaMeasure x)
    (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E) ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
  rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht x).le]
  exact heatKernel_le_const_div_norm_pow ht hx

/-- Integrability of the `discreteGaussian` time integrand everywhere when `finrank ℝ E < 2 n`. -/
theorem integrableOn_discreteGaussian_integrand_of_finrank_lt {n : ℕ} (hn : 1 ≤ n) {h : ℝ}
    (hh : 0 < h) (hdim : (Module.finrank ℝ E : ℝ) < 2 * (n : ℝ)) (x : E) :
    IntegrableOn (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x)
      (Set.Ioi (0 : ℝ)) volume := by
  rw [← integrable_gammaMeasure_nat_inv_iff hn hh]
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  refine (((TauCeti.Probability.integrable_rpow_gammaMeasure_iff
    (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) (inv_pos.mpr hh) (-N / 2)).mpr
      (by linarith)).const_mul ((4 * Real.pi) ^ (-N / 2))).mono'
    (aestronglyMeasurable_heatKernel_gammaMeasure x) ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
  rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht x).le]
  exact (TauCeti.heatKernel_le ht x).trans_eq
    (by rw [show 4 * Real.pi * t = (4 * Real.pi) * t by ring, Real.mul_rpow (by positivity) ht.le])

/-- Integrability of the `discreteGaussian` time integrand everywhere when `finrank ℝ E ≤ 1`. -/
theorem integrableOn_discreteGaussian_integrand_of_finrank_le_one {n : ℕ} (hn : 1 ≤ n) {h : ℝ}
    (hh : 0 < h) (hdim : Module.finrank ℝ E ≤ 1) (x : E) :
    IntegrableOn (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x)
      (Set.Ioi (0 : ℝ)) volume := by
  refine integrableOn_discreteGaussian_integrand_of_finrank_lt hn hh ?_ x
  have h1 : (Module.finrank ℝ E : ℝ) ≤ 1 := by exact_mod_cast hdim
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Uniform-in-`(n, h)` bound `𝒢_{n,h}(x) ≤ (2π)^{-N/2} √(N!) / ‖x‖^N` for `x ≠ 0`. -/
theorem discreteGaussian_le_const_div_norm_pow {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {x : E} (hx : x ≠ 0) :
    discreteGaussian n h x ≤ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E := by
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) (inv_pos.mpr hh)
  set M := ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E
  rw [discreteGaussian_eq_integral_gammaMeasure hn hh]
  refine (integral_mono_ae ((integrable_gammaMeasure_nat_inv_iff hn hh _).mpr
    (integrableOn_discreteGaussian_integrand hn hh hx)) (integrable_const M) ?_).trans_eq (by simp)
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
  exact heatKernel_le_const_div_norm_pow ht hx

private lemma discreteGaussian_pos_of_integrableOn {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {x : E} (hint : IntegrableOn
      (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x)
      (Set.Ioi (0 : ℝ)) volume) : 0 < discreteGaussian n h x := by
  rw [discreteGaussian_apply]
  refine mul_pos (inv_pos.mpr (mul_pos (pow_pos hh n)
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))))) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · rw [show Function.support
        (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x) ∩
          Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) by
      ext t; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
      exact fun ht => (mul_pos (mul_pos (Real.exp_pos _) (pow_pos ht _))
        (TauCeti.heatKernel_pos ht x)).ne', Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.out.le _))
      (TauCeti.heatKernel_pos ht x).le

/-- Strict positivity `0 < 𝒢_{n,h}(x)` for `1 ≤ n`, `0 < h`, and `x ≠ 0`. -/
theorem discreteGaussian_pos {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) {x : E} (hx : x ≠ 0) :
    0 < discreteGaussian n h x :=
  discreteGaussian_pos_of_integrableOn hn hh (integrableOn_discreteGaussian_integrand hn hh hx)

/-- Strict positivity `0 < 𝒢_{n,h}(x)` everywhere when `finrank ℝ E ≤ 1`, `1 ≤ n`, and `0 < h`. -/
theorem discreteGaussian_pos_of_finrank_le_one {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    (hdim : Module.finrank ℝ E ≤ 1) (x : E) : 0 < discreteGaussian n h x := by
  exact discreteGaussian_pos_of_integrableOn hn hh
    (integrableOn_discreteGaussian_integrand_of_finrank_le_one hn hh hdim x)

section LaplacianProps
variable [FiniteDimensional ℝ E]

private lemma contDiffOn_and_laplacian_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {U : Set E} (hU : IsOpen U) {M : ℕ∞}
    (hb : ∀ k : ℕ, (k : ℕ∞) ≤ M → ∃ B : ℝ → ℝ, Integrable B (gammaMeasure (n : ℝ) h⁻¹) ∧
      ∀ᵐ t ∂gammaMeasure (n : ℝ) h⁻¹, ∀ z ∈ U,
        ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t : E → ℝ) z‖ ≤ B t) :
    ContDiffOn ℝ M (discreteGaussian n h : E → ℝ) U ∧
      ((2 : ℕ∞) ≤ M → ∀ x ∈ U, Δ (discreteGaussian n h : E → ℝ) x =
        (h ^ n * Real.Gamma (n : ℝ))⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t / h) * t ^ (n - 1) * Δ (TauCeti.heatKernel t : E → ℝ) x) := by
  classical
  let bound : ℕ → ℝ → ℝ := fun k => if hk : (k : ℕ∞) ≤ M then (hb k hk).choose else 0
  let p : E → ℝ → FormalMultilinearSeries ℝ E ℝ :=
    fun x t k => iteratedFDeriv ℝ k (TauCeti.heatKernel t : E → ℝ) x
  have hmeas_t : ∀ x : E, ∀ k : ℕ,
      AEStronglyMeasurable (fun t : ℝ => iteratedFDeriv ℝ k (TauCeti.heatKernel t : E → ℝ) x)
        (gammaMeasure (n : ℝ) h⁻¹) := fun x k =>
    aestronglyMeasurable_gammaMeasure_of_continuousOn fun t ht =>
      (TauCeti.differentiableAt_iteratedFDeriv_heatKernel ht k x).continuousAt.continuousWithinAt
  have h_bound : ∀ᵐ t ∂gammaMeasure (n : ℝ) h⁻¹, ∀ x ∈ U, ∀ k : ℕ,
      (k : WithTop ℕ∞) ≤ (M : WithTop ℕ∞) → ‖p x t k‖ ≤ bound k t := by
    have hall : ∀ᵐ t ∂gammaMeasure (n : ℝ) h⁻¹, ∀ k : ℕ, (k : ℕ∞) ≤ M →
        ∀ x ∈ U, ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t : E → ℝ) x‖ ≤ bound k t := by
      rw [ae_all_iff]; intro k
      by_cases hk : (k : ℕ∞) ≤ M
      · filter_upwards [(hb k hk).choose_spec.2] with t ht _ x hx; simpa [bound, hk] using ht x hx
      · exact Filter.Eventually.of_forall fun _ hle => (hk hle).elim
    filter_upwards [hall] with t ht x hx k hk; exact ht k (WithTop.coe_le_coe.mp hk) x hx
  have h_int : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ (M : WithTop ℕ∞) →
      Integrable (bound k) (gammaMeasure (n : ℝ) h⁻¹) := fun k hk => by
    have hk' : (k : ℕ∞) ≤ M := WithTop.coe_le_coe.mp hk
    simpa [bound, hk'] using (hb k hk').choose_spec.1
  have hseries := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := (M : WithTop ℕ∞)) hU
    (fun x _ k _ => hmeas_t x k) h_bound h_int
    (by filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t _
        exact ((TauCeti.contDiff_heatKernel (k := (M : WithTop ℕ∞)) t).ftaylorSeries
          ).hasFTaylorSeriesUpToOn U)
  rw [show (fun x : E => ∫ t, TauCeti.heatKernel t x ∂gammaMeasure (n : ℝ) h⁻¹) =
    discreteGaussian n h from funext fun x => (discreteGaussian_eq_integral_gammaMeasure hn hh x
      ).symm] at hseries
  refine ⟨hseries.contDiffOn, fun h2M x hx => ?_⟩
  have h2M' : ((2 : ℕ) : WithTop ℕ∞) ≤ (M : WithTop ℕ∞) := WithTop.coe_le_coe.mpr h2M
  have hiter := hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn h2M' hU.uniqueDiffOn hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    (((hseries.contDiffOn x hx).contDiffAt (hU.mem_nhds hx)).of_le h2M') hx] at hiter
  have hint2 : Integrable (fun t : ℝ => iteratedFDeriv ℝ 2 (TauCeti.heatKernel t : E → ℝ) x)
      (gammaMeasure (n : ℝ) h⁻¹) := (h_int 2 h2M').mono' (hmeas_t x 2)
    (by filter_upwards [h_bound] with t ht; exact ht x hx 2 h2M')
  rw [laplacian_eq_laplacianTraceCLM, ← hiter, ← (laplacianTraceCLM E).integral_comp_comm hint2,
    show (fun t : ℝ => laplacianTraceCLM E (p x t 2)) =
      fun t => Δ (TauCeti.heatKernel t : E → ℝ) x from
      funext fun t => (laplacian_eq_laplacianTraceCLM (TauCeti.heatKernel t) x).symm,
    integral_gammaMeasure_nat_inv hn hh]
  simp [smul_eq_mul, mul_assoc]

omit [FiniteDimensional ℝ E] in
private lemma exists_bound_away_zero {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {x₀ : E} (hx₀ : x₀ ≠ 0) (k : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B (gammaMeasure (n : ℝ) h⁻¹) ∧
      ∀ᵐ t ∂gammaMeasure (n : ℝ) h⁻¹, ∀ z ∈ Metric.ball x₀ (‖x₀‖ / 2),
        ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t : E → ℝ) z‖ ≤ B t := by
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) (inv_pos.mpr hh)
  set N : ℕ := Module.finrank ℝ E; set r := ‖x₀‖ / 2
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) k
    (α := (N + k : ℝ)) (by positivity)
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hx₀)
  refine ⟨fun _ => C * (16 * Real.pi) ^ (-(N : ℝ) / 2) / r ^ (N + k), integrable_const _, ?_⟩
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht z hz
  have hz_ge : r ≤ ‖z‖ := by
    have hdist : ‖z - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri := norm_sub_norm_le x₀ z; rw [norm_sub_rev] at htri; dsimp only [r] at hdist ⊢
    linarith
  have h1 := hC t ht z
  rw [show ((N + k : ℝ) - k) / 2 = (N : ℝ) / 2 by ring,
    show (N + k : ℝ) = ((N + k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at h1
  have h2 : t ^ ((N : ℝ) / 2) * TauCeti.heatKernel (4 * t) z ≤ (16 * Real.pi) ^ (-(N : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (by positivity) z) (by positivity)).trans_eq
      (by rw [show 4 * Real.pi * (4 * t) = (16 * Real.pi) * t by ring,
            Real.mul_rpow (by positivity) ht.le,
            show t ^ ((N : ℝ) / 2) * ((16 * Real.pi) ^ (-(N : ℝ) / 2) * t ^ (-(N : ℝ) / 2)) =
              (16 * Real.pi) ^ (-(N : ℝ) / 2) * (t ^ ((N : ℝ) / 2) * t ^ (-(N : ℝ) / 2)) by ring,
            ← Real.rpow_add ht, show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring, Real.rpow_zero,
            mul_one])
  rw [le_div_iff₀ (pow_pos hr_pos (N + k))]
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hz_ge _) (norm_nonneg _)).trans
    (by linarith)).trans (mul_le_mul_of_nonneg_left h2 hC_pos.le)

/-- Smoothness (`C^∞`) of `discreteGaussian n h` away from `0` for `1 ≤ n` and `0 < h`. -/
theorem contDiffAt_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) {x : E}
    (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (discreteGaussian n h : E → ℝ) x := by
  have hr : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx)
  exact ((contDiffOn_and_laplacian_discreteGaussian hn hh Metric.isOpen_ball (M := (⊤ : ℕ∞))
    fun k _ => exists_bound_away_zero hn hh hx k).1 x (Metric.mem_ball_self hr)).contDiffAt
    (Metric.ball_mem_nhds x hr)

private lemma integrableOn_laplacian_of_bound {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) (x : E)
    {B : ℝ → ℝ} (hB_int : Integrable B (gammaMeasure (n : ℝ) h⁻¹))
    (hB : ∀ᵐ t ∂gammaMeasure (n : ℝ) h⁻¹,
      ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel t : E → ℝ) x‖ ≤ B t) :
    IntegrableOn (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * Δ (TauCeti.heatKernel t : E → ℝ) x)
      (Set.Ioi (0 : ℝ)) volume := by
  rw [← integrable_gammaMeasure_nat_inv_iff hn hh]
  have heq : (fun t : ℝ => Δ (TauCeti.heatKernel t : E → ℝ) x) =
      fun t => laplacianTraceCLM E (iteratedFDeriv ℝ 2 (TauCeti.heatKernel t : E → ℝ) x) :=
    funext fun t => laplacian_eq_laplacianTraceCLM (TauCeti.heatKernel t) x
  refine (hB_int.const_mul ‖laplacianTraceCLM E‖).mono' (by
    rw [heq]; exact aestronglyMeasurable_gammaMeasure_of_continuousOn fun t ht =>
      ((laplacianTraceCLM E).continuous.continuousAt.comp
        (TauCeti.differentiableAt_iteratedFDeriv_heatKernel ht 2 x
          ).continuousAt).continuousWithinAt) ?_
  filter_upwards [hB] with t ht; rw [congrFun heq t]
  exact ((laplacianTraceCLM E).le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma ibp_exp_Ioi {h w₀ : ℝ} {W W' : ℝ → ℝ} (hdW : ∀ t > 0, HasDerivAt W (W' t) t)
    (hint_W : IntegrableOn (fun t => Real.exp (-t / h) * W t) (Set.Ioi 0) volume)
    (hint_W' : IntegrableOn (fun t => Real.exp (-t / h) * W' t) (Set.Ioi 0) volume)
    (ht0 : Tendsto (fun t => Real.exp (-t / h) * W t) (𝓝[>] 0) (𝓝 w₀))
    (httop : Tendsto (fun t => Real.exp (-t / h) * W t) atTop (𝓝 0)) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * W' t =
      h⁻¹ * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * W t) - w₀ := by
  let Φ : ℝ → ℝ := fun t => if 0 < t then Real.exp (-t / h) * W t else w₀
  let g₁ : ℝ → ℝ := fun t => -h⁻¹ * (Real.exp (-t / h) * W t)
  let g₂ : ℝ → ℝ := fun t => Real.exp (-t / h) * W' t
  have hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    simpa [Φ] using ht0.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; simp [ht.out])
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (g₁ t + g₂ t) t := fun t ht => by
    have hd1 : HasDerivAt (fun s : ℝ => Real.exp (-s / h)) (-h⁻¹ * Real.exp (-t / h)) t := by
      simpa [neg_div, div_eq_inv_mul, mul_comm] using ((hasDerivAt_id t).neg.div_const h).exp
    exact ((hd1.mul (hdW t ht.out)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht.out] with s hs; simp [Φ, hs.out])).congr_deriv
      (by simp only [g₁, g₂]; ring)
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hd
    ((hint_W.const_mul (-h⁻¹)).add hint_W')
    (httop.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [Φ, ht]))
  simp only [Φ, lt_irrefl, ↓reduceIte, zero_sub] at hibp
  rw [integral_add (hint_W.const_mul (-h⁻¹)) hint_W'] at hibp
  simp only [integral_const_mul] at hibp; linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integration-by-parts recurrence on `(0, ∞)` for the `n = 1` exponential Gamma weight. -/
theorem ibp_gamma_one {h : ℝ} (hh : 0 < h) {U V : ℝ → ℝ} {u₀ : ℝ}
    (hderiv : ∀ t > 0, HasDerivAt U (V t) t)
    (hint_U : IntegrableOn (fun t => Real.exp (-t / h) * U t) (Set.Ioi 0) volume)
    (hint_V : IntegrableOn (fun t => Real.exp (-t / h) * V t) (Set.Ioi 0) volume)
    (htend0 : Tendsto U (𝓝[>] 0) (𝓝 u₀))
    (htend_top : Tendsto (fun t => Real.exp (-t / h) * U t) atTop (𝓝 0)) :
    ((h⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * U t) - u₀) / h =
      h⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * V t := by
  have he : ContinuousWithinAt (fun t : ℝ => Real.exp (-t / h)) (Set.Ioi 0) 0 :=
    (by fun_prop : Continuous _).continuousAt.continuousWithinAt
  have hh0 : h ≠ 0 := hh.ne'
  rw [ibp_exp_Ioi hderiv hint_U hint_V (by simpa using he.tendsto.mul htend0) htend_top]; field_simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integration-by-parts recurrence on `(0, ∞)` for the `n ≥ 2` Gamma weights. -/
theorem ibp_gamma_ge_two {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) {U V : ℝ → ℝ}
    (hderiv : ∀ t > 0, HasDerivAt U (V t) t)
    (hint_n : IntegrableOn (fun t => Real.exp (-t / h) * t ^ (n - 1) * U t) (Set.Ioi 0) volume)
    (hint_nm1 : IntegrableOn (fun t => Real.exp (-t / h) * t ^ (n - 2) * U t) (Set.Ioi 0) volume)
    (hint_V : IntegrableOn (fun t => Real.exp (-t / h) * t ^ (n - 1) * V t) (Set.Ioi 0) volume)
    (htend0 : Tendsto (fun t => Real.exp (-t / h) * t ^ (n - 1) * U t) (𝓝[>] 0) (𝓝 0))
    (htend_top : Tendsto (fun t => Real.exp (-t / h) * t ^ (n - 1) * U t) atTop (𝓝 0)) :
    (((h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (n - 1) * U t) -
      ((h ^ (n - 1) * Real.Gamma ((n - 1 : ℕ) : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (n - 2) * U t)) / h =
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (n - 1) * V t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k - 1 = k + 1 by omega] at hint_n hint_V htend0 htend_top ⊢
  rw [show 2 + k - 2 = k by omega] at hint_nm1 ⊢
  let W : ℝ → ℝ := fun t => t ^ (k + 1) * U t
  let W' : ℝ → ℝ := fun t => ((k + 1 : ℕ) : ℝ) * t ^ k * U t + t ^ (k + 1) * V t
  have hdW : ∀ t > 0, HasDerivAt W (W' t) t := fun t ht => by
    have hdp : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    exact hdp.mul (hderiv t ht)
  have hg2 : IntegrableOn (fun t => ((k + 1 : ℕ) : ℝ) * (Real.exp (-t / h) * t ^ k * U t))
      (Set.Ioi 0) volume := hint_nm1.const_mul ((k + 1 : ℕ) : ℝ)
  have heqW' : ∀ t : ℝ, Real.exp (-t / h) * W' t =
      ((k + 1 : ℕ) : ℝ) * (Real.exp (-t / h) * t ^ k * U t) +
        Real.exp (-t / h) * t ^ (k + 1) * V t := fun t => by dsimp only [W']; ring
  have hibp := ibp_exp_Ioi hdW (by simpa only [W, mul_assoc] using hint_n)
    ((hg2.add hint_V).congr_fun (fun t _ => (heqW' t).symm) measurableSet_Ioi)
    (by simpa only [W, mul_assoc] using htend0) (by simpa only [W, mul_assoc] using htend_top)
  simp_rw [heqW', sub_zero] at hibp
  rw [integral_add hg2 hint_V, integral_const_mul] at hibp
  simp_rw [W, ← mul_assoc] at hibp
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hGk : Real.Gamma ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk1_pos).ne'
  have hh0 : h ≠ 0 := hh.ne'; have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
  rw [show Real.Gamma ((2 + k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.Gamma ((k + 1 : ℕ) : ℝ) by
      rw [show ((2 + k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_add_one hk1_ne], pow_add h 2 k,
    show (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (k + 1) * V t) =
      h⁻¹ * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (k + 1) * U t) -
        ((k + 1 : ℕ) : ℝ) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ k * U t by linarith]
  field_simp; ring

private lemma ibp_discreteGaussian_laplacian {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) {x : E}
    (hint_n : IntegrableOn
      (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x) (Set.Ioi 0) volume)
    (hint_nm1 : IntegrableOn
      (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 2) * TauCeti.heatKernel t x) (Set.Ioi 0) volume)
    (hint_lap : IntegrableOn
      (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * Δ (TauCeti.heatKernel t : E → ℝ) x)
      (Set.Ioi (0 : ℝ)) volume)
    (htend0 : Tendsto (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    backwardDiff h (fun k => discreteGaussian k h x) n = (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t / h) * t ^ (n - 1) * Δ (TauCeti.heatKernel t : E → ℝ) x := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have htend_top : Tendsto
      (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x) atTop (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ =>
        (4 * Real.pi) ^ (-N / 2) * (t ^ (((n - 1 : ℕ) : ℝ) - N / 2) * Real.exp (-(h⁻¹ * t))))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (((n - 1 : ℕ) : ℝ) - N / 2) h⁻¹ (inv_pos.mpr hh)).const_mul ((4 * Real.pi) ^ (-N / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _))
        (TauCeti.heatKernel_pos ht x).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      refine (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le ht x) (by positivity)).trans_eq ?_
      rw [show 4 * Real.pi * t = (4 * Real.pi) * t by ring, Real.mul_rpow (by positivity) ht.le,
        show ((n - 1 : ℕ) : ℝ) - N / 2 = ((n - 1 : ℕ) : ℝ) + (-N / 2) by ring,
        Real.rpow_add ht, Real.rpow_natCast, show -(h⁻¹ * t) = -t / h by ring]; ring
  rw [backwardDiff_def, discreteGaussian_apply, discreteGaussian_apply,
    show n - 1 - 1 = n - 2 by omega, smul_eq_mul, inv_mul_eq_div]
  exact ibp_gamma_ge_two hn hh (fun t ht => TauCeti.hasDerivAt_heatKernel ht x)
    hint_n hint_nm1 hint_lap htend0 htend_top

/-- Backward-Euler discrete diffusion equation away from `0` for `2 ≤ n` and `0 < h`. -/
theorem backwardDiff_discreteGaussian_eq_laplacian {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h)
    {x : E} (hx : x ≠ 0) :
    backwardDiff h (fun k => discreteGaussian k h x) n = Δ (discreteGaussian n h : E → ℝ) x := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hr : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx)
  rw [(contDiffOn_and_laplacian_discreteGaussian hn1 hh Metric.isOpen_ball (M := (⊤ : ℕ∞))
    fun k _ => exists_bound_away_zero hn1 hh hx k).2 le_top x (Metric.mem_ball_self hr)]
  obtain ⟨B, hB_int, hB⟩ := exists_bound_away_zero hn1 hh hx 2
  have htend0 : Tendsto (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    set C := ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E
    have hdom : Tendsto (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * C) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * C)
          (Set.Ioi 0) 0 := (by fun_prop : Continuous _).continuousAt.continuousWithinAt
      simpa [zero_pow (by omega : n - 1 ≠ 0)] using hc.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.out.le _))
        (TauCeti.heatKernel_pos ht.out x).le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_le_mul_of_nonneg_left (heatKernel_le_const_div_norm_pow ht.out hx)
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.out.le _))
  exact ibp_discreteGaussian_laplacian hn hh (integrableOn_discreteGaussian_integrand hn1 hh hx)
    (by simpa [show n - 1 - 1 = n - 2 by omega] using
      integrableOn_discreteGaussian_integrand hnm1 hh hx)
    (integrableOn_laplacian_of_bound hn1 hh x hB_int
      (hB.mono fun t ht => ht x (Metric.mem_ball_self hr))) htend0

/-- Global `C^2` regularity and everywhere discrete diffusion equation when `finrank ℝ E ≤ 1`. -/
theorem backwardDiff_discreteGaussian_eq_laplacian_of_finrank_le_one {n : ℕ} (hn : 2 ≤ n)
    {h : ℝ} (hh : 0 < h) (hdim : Module.finrank ℝ E ≤ 1) (x : E) :
    ContDiff ℝ 2 (discreteGaussian n h : E → ℝ) ∧
      backwardDiff h (fun k => discreteGaussian k h x) n = Δ (discreteGaussian n h : E → ℝ) x := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hb : ∀ k : ℕ, (k : ℕ∞) ≤ 2 → ∃ B : ℝ → ℝ, Integrable B (gammaMeasure (n : ℝ) h⁻¹) ∧
      ∀ᵐ t ∂gammaMeasure (n : ℝ) h⁻¹, ∀ z ∈ (Set.univ : Set E),
        ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t : E → ℝ) z‖ ≤ B t := fun k hk => by
    have hk2 : k ≤ 2 := by exact_mod_cast hk
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := E) k
    set q : ℝ := -(Module.finrank ℝ E + k : ℝ) / 2
    have hq : -(n : ℝ) < q := by
      have hd : (Module.finrank ℝ E : ℝ) ≤ 1 := by exact_mod_cast hdim
      have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [q]; linarith
    refine ⟨fun t => |C| * t ^ q, ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff
      (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)) (inv_pos.mpr hh) q).mpr hq).const_mul |C|, ?_⟩
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht z _
    refine (hC t ht z).trans ((mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity)) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (by positivity))) (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _))
  have hcd_lap := contDiffOn_and_laplacian_discreteGaussian hn1 hh isOpen_univ (M := 2) hb
  refine ⟨contDiffOn_univ.mp hcd_lap.1, ?_⟩
  rw [hcd_lap.2 le_rfl x (Set.mem_univ x)]; obtain ⟨B, hB_int, hB⟩ := hb 2 le_rfl
  have htend0 : Tendsto (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1) * TauCeti.heatKernel t x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    set N : ℝ := (Module.finrank ℝ E : ℝ); set p : ℝ := ((n - 1 : ℕ) : ℝ) - N / 2
    have hp : 0 < p := by
      have hd : (Module.finrank ℝ E : ℝ) ≤ 1 := by exact_mod_cast hdim
      have hn1r : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast hnm1
      simp only [p, N]; linarith
    have hdom : Tendsto (fun t : ℝ => (4 * Real.pi) ^ (-N / 2) * Real.exp (-t / h) * t ^ p)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousWithinAt
          (fun t : ℝ => (4 * Real.pi) ^ (-N / 2) * Real.exp (-t / h)) (Set.Ioi 0) 0 :=
        (by fun_prop : Continuous _).continuousAt.continuousWithinAt
      simpa [mul_zero, Real.zero_rpow hp.ne'] using hc.tendsto.mul
        ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt.tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.out.le _))
        (TauCeti.heatKernel_pos ht.out x).le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht.out
      refine (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le ht0 x) (by positivity)).trans_eq ?_
      rw [show 4 * Real.pi * t = (4 * Real.pi) * t by ring, Real.mul_rpow (by positivity) ht0.le,
        show p = ((n - 1 : ℕ) : ℝ) + (-N / 2) by simp [p]; ring,
        Real.rpow_add ht0, Real.rpow_natCast]; ring
  exact ibp_discreteGaussian_laplacian hn hh
    (integrableOn_discreteGaussian_integrand_of_finrank_le_one hn1 hh hdim x)
    (by simpa [show n - 1 - 1 = n - 2 by omega] using
      integrableOn_discreteGaussian_integrand_of_finrank_le_one hnm1 hh hdim x)
    (integrableOn_laplacian_of_bound hn1 hh x hB_int
      (hB.mono fun t ht => ht x (Set.mem_univ x))) htend0

end LaplacianProps
end DiscreteGaussian
end Papers.arxiv_2102_10105
