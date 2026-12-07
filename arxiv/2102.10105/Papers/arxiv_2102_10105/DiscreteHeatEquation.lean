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

public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2102_10105.DiscreteGaussian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Discrete-in-Time Diffusion Kernel Integrals and Cauchy Problem

This module continues Section 2.2 (Proposition 2.2, Eq. (2.4)) of
Abadias, Alvarez, and Díaz (`arXiv:2102.10105`, `main.tex`) on a
finite-dimensional real inner product space `E`, establishing total mass, PDE Fourier transform,
moments, and convolution semigroup identities for `discreteGaussian` alongside classical and
distributional `L^p(E)` existence and uniqueness for `discreteHeatSol` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10105
open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real Topology
open scoped RealInnerProductSpace Convolution FourierTransform ContDiff ENNReal NNReal

section DiscreteGaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def heatKernelPos : ℝ × E → ℝ :=
  fun p => if 0 < p.1 then TauCeti.heatKernel p.1 p.2 else 0
private lemma discreteGaussian_eq_integral_heatKernelPos {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    (x : E) : discreteGaussian n h x = ∫ t, heatKernelPos (t, x) ∂gammaMeasure (n : ℝ) h⁻¹ := by
  rw [discreteGaussian_eq_integral_gammaMeasure hn hh]; refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
  simp [heatKernelPos, ht]
private lemma heatKernelPos_nonneg (p : ℝ × E) : 0 ≤ heatKernelPos p := by
  by_cases hp : 0 < p.1 <;> simp [heatKernelPos, hp, fun h => (TauCeti.heatKernel_pos h p.2).le]
private lemma measurable_heatKernelPos [MeasurableSpace E] [BorelSpace E] :
    Measurable (heatKernelPos : ℝ × E → ℝ) := by
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
  simp_rw [TauCeti.heatKernel_apply]
  exact ((measurable_const.mul measurable_fst).pow_const _).mul (Real.measurable_exp.comp
    (((measurable_snd.norm.pow_const 2).neg).div (measurable_const.mul measurable_fst)))

section MeasureProps
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_heatKernelPos_prod {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    Integrable (heatKernelPos : ℝ × E → ℝ) ((gammaMeasure (n : ℝ) h⁻¹).prod volume) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) (inv_pos.mpr hh)
  rw [integrable_prod_iff measurable_heatKernelPos.aestronglyMeasurable]
  refine ⟨?_, Integrable.congr (integrable_const (1 : ℝ)) ?_⟩
  · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
    simpa [heatKernelPos, ht] using TauCeti.integrable_heatKernel (E := E) ht
  · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
    simp [heatKernelPos, ht, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le,
      TauCeti.integral_heatKernel ht]

/-- Global `L^1(E)` integrability of the discrete Gaussian kernel for `1 ≤ n` and `0 < h`. -/
theorem integrable_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    Integrable (discreteGaussian n h : E → ℝ) volume := by
  rw [funext (discreteGaussian_eq_integral_heatKernelPos hn hh)]
  exact (integrable_heatKernelPos_prod hn hh).integral_prod_right

/-- Unit total mass `∫_E 𝒢_{n,h}(x) dx = 1` of the discrete Gaussian kernel. -/
theorem integral_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    ∫ x : E, discreteGaussian n h x = 1 := by
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) (inv_pos.mpr hh)
  simp_rw [discreteGaussian_eq_integral_heatKernelPos hn hh]
  rw [← integral_integral_swap (f := fun t x => heatKernelPos (t, x))
    (integrable_heatKernelPos_prod hn hh), integral_congr_ae (g := fun _ => (1 : ℝ))
    (by filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure _ _] with t ht;
        simp [heatKernelPos, ht, TauCeti.integral_heatKernel ht])]; simp

/-- Non-unitary PDE Fourier transform `ℱ(𝒢_{n,h})(ξ) = ((1 + h ‖ξ‖²)^n)⁻¹`. -/
theorem pdeFourier_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) (ξ : E) :
    pdeFourier (fun x : E => (discreteGaussian n h x : ℂ)) ξ =
      ((1 + (h : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ n)⁻¹ := by
  have ha : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hr : 0 < h⁻¹ := inv_pos.mpr hh; set μ := gammaMeasure (n : ℝ) h⁻¹
  let Φ : ℝ × E → ℂ := fun p =>
    Complex.exp (-Complex.I * ((⟪p.2, ξ⟫_ℝ : ℝ) : ℂ)) * (heatKernelPos p : ℂ)
  have hΦ_meas : AEStronglyMeasurable Φ (μ.prod volume) :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))).measurable.mul
      (Complex.continuous_ofReal.measurable.comp measurable_heatKernelPos)).aestronglyMeasurable
  have hΦ_int : Integrable Φ (μ.prod volume) :=
    (integrable_heatKernelPos_prod hn hh).mono' hΦ_meas (Filter.Eventually.of_forall fun p => by
      rw [norm_mul, show -Complex.I * ((⟪p.2, ξ⟫_ℝ : ℝ) : ℂ) = ((-⟪p.2, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (heatKernelPos_nonneg p)])
  rw [pdeFourier_apply]
  have hswap : (∫ x : E, Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
      (discreteGaussian n h x : ℂ)) = ∫ x : E, ∫ t, Φ (t, x) ∂μ := by
    congr 1; ext x
    have hofReal : ((∫ t, heatKernelPos (t, x) ∂μ : ℝ) : ℂ) = ∫ t, (heatKernelPos (t, x) : ℂ) ∂μ :=
      by simpa using (Complex.ofRealLI.integral_comp_comm (μ := μ)
        (fun t => heatKernelPos (t, x))).symm
    rw [discreteGaussian_eq_integral_heatKernelPos hn hh x, hofReal, ← integral_const_mul]
  rw [hswap, ← integral_integral_swap (f := fun t x => Φ (t, x)) hΦ_int]
  have hinner : (fun t : ℝ => ∫ x : E, Φ (t, x)) =ᵐ[μ]
      fun t : ℝ => (Real.exp (-‖ξ‖ ^ 2 * t) : ℂ) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
    rw [show (∫ x : E, Φ (t, x)) = pdeFourier (fun x : E => (TauCeti.heatKernel t x : ℂ)) ξ by
      simp [Φ, heatKernelPos, ht, pdeFourier_apply], pdeFourier_heatKernel ht ξ, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hofReal2 : (∫ t : ℝ, (Real.exp (-‖ξ‖ ^ 2 * t) : ℂ) ∂μ) =
      ((∫ t : ℝ, Real.exp (-‖ξ‖ ^ 2 * t) ∂μ : ℝ) : ℂ) :=
    Complex.ofRealLI.integral_comp_comm (μ := μ) (fun t : ℝ => Real.exp (-‖ξ‖ ^ 2 * t))
  rw [integral_congr_ae hinner, hofReal2]
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hr
    (by linarith [sq_nonneg ‖ξ‖] : -‖ξ‖ ^ 2 < h⁻¹)
  simp only [ProbabilityTheory.mgf, id_eq] at hmgf; have hh0 : h ≠ 0 := hh.ne'
  rw [hmgf, show 1 - -‖ξ‖ ^ 2 / h⁻¹ = 1 + h * ‖ξ‖ ^ 2 by field_simp; ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast]; push_cast; rfl

/-- Second moment `∫_E ‖x‖² 𝒢_{n,h}(x) dx = 2 N n h` of the discrete Gaussian kernel. -/
theorem integral_norm_sq_mul_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    Integrable (fun x : E => ‖x‖ ^ 2 * discreteGaussian n h x) volume ∧
      ∫ x : E, ‖x‖ ^ 2 * discreteGaussian n h x =
        2 * (Module.finrank ℝ E : ℝ) * (n : ℝ) * h := by
  have ha : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hr : 0 < h⁻¹ := inv_pos.mpr hh; set μ := gammaMeasure (n : ℝ) h⁻¹
  let Ψ : ℝ × E → ℝ := fun p => ‖p.2‖ ^ 2 * heatKernelPos p
  have hΨ_meas : Measurable Ψ := (measurable_snd.norm.pow_const 2).mul measurable_heatKernelPos
  have hΨ_int : Integrable Ψ (μ.prod volume) := by
    rw [integrable_prod_iff hΨ_meas.aestronglyMeasurable]
    refine ⟨?_, ((TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1).const_mul
      (2 * (Module.finrank ℝ E : ℝ))).congr ?_⟩
    · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
      simpa [Ψ, heatKernelPos, ht, Real.rpow_two] using
        TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) ht zero_le_two
    · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) h⁻¹] with t ht
      have hnn : ∀ x : E, 0 ≤ ‖x‖ ^ 2 * TauCeti.heatKernel t x := fun x =>
        mul_nonneg (sq_nonneg _) (TauCeti.heatKernel_pos ht x).le
      simp only [Ψ, heatKernelPos, ht, ↓reduceIte, pow_one, Real.norm_of_nonneg (hnn _),
        integral_norm_sq_mul_heatKernel ht]
  have heq : (fun x : E => ‖x‖ ^ 2 * discreteGaussian n h x) = fun x : E => ∫ t, Ψ (t, x) ∂μ :=
    funext fun x => by rw [discreteGaussian_eq_integral_heatKernelPos hn hh x, ← integral_const_mul]
  refine ⟨heq ▸ hΨ_int.integral_prod_right, ?_⟩
  rw [heq, ← integral_integral_swap hΨ_int,
    integral_congr_ae (g := fun t : ℝ => 2 * (Module.finrank ℝ E : ℝ) * t)
      (by filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure _ _] with t ht;
          simp [Ψ, heatKernelPos, ht, integral_norm_sq_mul_heatKernel ht]),
    integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure ha hr, div_inv_eq_mul]; ring

/-- Integrability and vanishing first moment `∫_E 𝒢_{n,h}(x) • x dx = 0`. -/
theorem integral_smul_id_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    Integrable (fun x : E => discreteGaussian n h x • x) volume ∧
      ∫ x : E, discreteGaussian n h x • x = 0 := by
  have hint : Integrable (fun x : E => discreteGaussian n h x • x) volume := by
    refine ((integrable_discreteGaussian hn hh).add
      (integral_norm_sq_mul_discreteGaussian hn hh).1).mono'
      ((integrable_discreteGaussian hn hh).aestronglyMeasurable.smul
        measurable_id.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (discreteGaussian_nonneg n hh.le x)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x‖ - 1)] : ‖x‖ ≤ 1 + ‖x‖ ^ 2)
      (discreteGaussian_nonneg n hh.le x)).trans_eq (by dsimp only [Pi.add_apply]; ring)
  refine ⟨hint, ?_⟩
  have hodd := integral_neg_eq_self (fun x : E => discreteGaussian n h x • x) volume
  simp only [discreteGaussian_neg, smul_neg, integral_neg] at hodd
  have htwo : (2 : ℝ) • ∫ x : E, discreteGaussian n h x • x = 0 := by
    rw [two_smul]; conv_lhs => arg 1; rw [← hodd]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma discreteGaussian_convolution_eq_of_integrableOn {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {h : ℝ} (hh : 0 < h) {x : E} (hint : IntegrableOn
      (fun u : ℝ => Real.exp (-u / h) * u ^ (m + n - 1) * TauCeti.heatKernel u x)
      (Set.Ioi (0 : ℝ)) volume) :
    (discreteGaussian m h ⋆ discreteGaussian n h) x = discreteGaussian (m + n) h x := by
  have ha : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hb : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hr : 0 < h⁻¹ := inv_pos.mpr hh
  set μ₁ := gammaMeasure (m : ℝ) h⁻¹; set μ₂ := gammaMeasure (n : ℝ) h⁻¹
  have hconv : μ₁ ∗ μ₂ = gammaMeasure ((m + n : ℕ) : ℝ) h⁻¹ := by
    rw [Nat.cast_add]; exact TauCeti.Probability.gammaMeasure_conv_gammaMeasure ha hb hr
  have hint_sum : Integrable (fun u : ℝ => heatKernelPos (u, x)) (μ₁ ∗ μ₂) := by
    rw [hconv]
    refine ((integrable_gammaMeasure_nat_inv_iff (by omega : 1 ≤ m + n) hh _).mpr hint).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ((m + n : ℕ) : ℝ) h⁻¹] with u hu
    simp [heatKernelPos, hu]
  have hmap : discreteGaussian (m + n) h x =
      ∫ p : ℝ × ℝ, heatKernelPos (p.1 + p.2, x) ∂(μ₁.prod μ₂) := by
    rw [discreteGaussian_eq_integral_heatKernelPos (by omega) hh x, ← hconv, Measure.conv]
    exact integral_map_of_stronglyMeasurable (measurable_fst.add measurable_snd)
      (measurable_heatKernelPos.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  let Φ : (ℝ × ℝ) × E → ℝ := fun q => heatKernelPos (q.1.1, q.2) * heatKernelPos (q.1.2, x - q.2)
  have hΦ_meas : Measurable Φ :=
    (measurable_heatKernelPos.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (measurable_heatKernelPos.comp
        (measurable_fst.snd.prodMk (measurable_const.sub measurable_snd)))
  have hinner : (fun p : ℝ × ℝ => ∫ y : E, Φ (p, y)) =ᵐ[μ₁.prod μ₂]
      fun p : ℝ × ℝ => heatKernelPos (p.1 + p.2, x) := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with p ⟨hp1, hp2⟩
    have hp1' : 0 < p.1 := hp1; have hp2' : 0 < p.2 := hp2
    have hsemi := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := E) hp1' hp2') x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hsemi
    rw [show (fun y : E => Φ (p, y)) =
      fun y : E => TauCeti.heatKernel p.1 y * TauCeti.heatKernel p.2 (x - y) by
      ext y; dsimp only [Φ, heatKernelPos]; simp only [hp1', hp2', ↓reduceIte], hsemi]
    dsimp only [heatKernelPos]; simp only [add_pos hp1' hp2', ↓reduceIte]
  have hΦ_int : Integrable Φ ((μ₁.prod μ₂).prod volume) := by
    let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
    let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb hr
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]; refine ⟨?_, ?_⟩
    · filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with p ⟨hp1, hp2⟩
      have hp1' : 0 < p.1 := hp1; have hp2' : 0 < p.2 := hp2
      rw [show (fun y : E => Φ (p, y)) =
        fun y : E => TauCeti.heatKernel p.2 (x - y) * TauCeti.heatKernel p.1 y by
        ext y; dsimp only [Φ, heatKernelPos]; simp only [hp1', hp2', ↓reduceIte, mul_comm]]
      exact (TauCeti.integrable_heatKernel hp1').bdd_mul
        (((TauCeti.contDiff_heatKernel (k := ⊤) p.2).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hp2' _).le]
          exact TauCeti.heatKernel_le hp2' _)
    · rw [Measure.conv] at hint_sum
      refine ((integrable_map_measure
        (measurable_heatKernelPos.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (measurable_fst.add measurable_snd).aemeasurable).mp hint_sum).congr ?_
      filter_upwards [hinner] with p hp
      dsimp only [Function.comp_def, Pi.add_apply, id_eq]; rw [← hp]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
        (Real.norm_of_nonneg (mul_nonneg (heatKernelPos_nonneg _) (heatKernelPos_nonneg _))).symm)
  rw [hmap, ← integral_congr_ae hinner, integral_integral_swap hΦ_int]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; congr 1; ext y
  simpa [Φ, discreteGaussian_eq_integral_heatKernelPos hm hh y,
    discreteGaussian_eq_integral_heatKernelPos hn hh (x - y)] using
    (integral_prod_mul (μ := μ₁) (ν := μ₂)
      (fun s : ℝ => heatKernelPos (s, y)) (fun t : ℝ => heatKernelPos (t, x - y))).symm

/-- Pointwise convolution semigroup `(𝒢_{m,h} ⋆ 𝒢_{n,h})(x) = 𝒢_{m+n,h}(x)` away from `0`. -/
theorem discreteGaussian_convolution_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {h : ℝ}
    (hh : 0 < h) {x : E} (hx : x ≠ 0) :
    (discreteGaussian m h ⋆ discreteGaussian n h) x = discreteGaussian (m + n) h x := by
  exact discreteGaussian_convolution_eq_of_integrableOn hm hn hh
    (integrableOn_discreteGaussian_integrand (by omega) hh hx)

/-- Almost-everywhere convolution semigroup `(𝒢_{m,h} ⋆ 𝒢_{n,h}) =ᵐ[volume] 𝒢_{m+n,h}` on `E`. -/
theorem discreteGaussian_convolution_ae_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {h : ℝ}
    (hh : 0 < h) :
    (discreteGaussian m h ⋆ discreteGaussian n h : E → ℝ) =ᵐ[volume]
      discreteGaussian (m + n) h := by
  by_cases hN : Module.finrank ℝ E = 0
  · exact Filter.Eventually.of_forall fun x => discreteGaussian_convolution_eq_of_integrableOn hm
      hn hh (integrableOn_discreteGaussian_integrand_of_finrank_le_one (by omega) hh (by omega) x)
  · have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hN)
    filter_upwards [show ({(0 : E)}ᶜ : Set E) ∈ ae (volume : Measure E) by
      rw [compl_mem_ae_iff, measure_singleton]] with x hx
    exact discreteGaussian_convolution_eq hm hn hh hx

end MeasureProps
end DiscreteGaussian

/-! ### Discrete-in-Time Diffusion Equation -/

section DiscreteHeatEquation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Solution operator `w(nh, x)` of the backward-Euler discrete diffusion Cauchy problem. -/
noncomputable def discreteHeatSol (h : ℝ) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | n + 1 => discreteGaussian (n + 1) h ⋆ f
/-- Unapplied definitional formula for `discreteHeatSol`. -/
theorem discreteHeatSol_def (h : ℝ) (f : E → ℝ) : discreteHeatSol h f = fun n => match n with
    | 0 => f | m + 1 => discreteGaussian (m + 1) h ⋆ f := by ext (_ | m) x <;> rfl
/-- Initial condition `w(0, ·) = f` for `discreteHeatSol`. -/
@[simp] theorem discreteHeatSol_zero (h : ℝ) (f : E → ℝ) : discreteHeatSol h f 0 = f := by rfl
/-- Positive-step convolution formula `w((n + 1)h, ·) = 𝒢_{n+1,h} ⋆ f`. -/
@[simp] theorem discreteHeatSol_succ (h : ℝ) (f : E → ℝ) (n : ℕ) :
    discreteHeatSol h f (n + 1) = discreteGaussian (n + 1) h ⋆ f := by rfl
/-- Convolution formula `w(nh, ·) = 𝒢_{n,h} ⋆ f` for `1 ≤ n`. -/
theorem discreteHeatSol_of_one_le (h : ℝ) (f : E → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    discreteHeatSol h f n = discreteGaussian n h ⋆ f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm 1 m]; rfl

/-- Distributional solution predicate for the backward-Euler discrete diffusion problem. -/
def IsDistributionalDiscreteHeatSol (h : ℝ) (f : E → ℝ) (w : ℕ → E → ℝ) : Prop :=
  (w 0 =ᵐ[volume] f) ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∫ x : E, backwardDiff h w n x * φ x = ∫ x : E, w n x * Δ φ x
/-- Unapplied definitional equality for `IsDistributionalDiscreteHeatSol`. -/
theorem isDistributionalDiscreteHeatSol_def (h : ℝ) (f : E → ℝ) :
    IsDistributionalDiscreteHeatSol h f = fun (w : ℕ → E → ℝ) => (w 0 =ᵐ[volume] f) ∧
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ x : E, backwardDiff h w n x * φ x = ∫ x : E, w n x * Δ φ x := by rfl
/-- Pointwise characterization of `IsDistributionalDiscreteHeatSol`. -/
@[simp] theorem isDistributionalDiscreteHeatSol_iff (h : ℝ) (f : E → ℝ) (w : ℕ → E → ℝ) :
    IsDistributionalDiscreteHeatSol h f w ↔ (w 0 =ᵐ[volume] f) ∧
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ x : E, backwardDiff h w n x * φ x = ∫ x : E, w n x * Δ φ x := by rfl

omit [FiniteDimensional ℝ E] in
/-- Borel measurability of `discreteGaussian n h` on `E` for `1 ≤ n` and `0 < h`. -/
theorem measurable_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    Measurable (discreteGaussian n h : E → ℝ) := by
  rw [funext (discreteGaussian_eq_integral_heatKernelPos hn hh)]
  exact measurable_heatKernelPos.stronglyMeasurable.integral_prod_left'.measurable
/-- Unit `L^1(E)` norm `‖𝒢_{n,h}‖_{L^1} = 1` of the discrete Gaussian kernel. -/
theorem eLpNorm_one_discreteGaussian {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    eLpNorm (discreteGaussian n h : E → ℝ) 1 volume = 1 := by
  have hint := integrable_discreteGaussian (E := E) hn hh
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      Real.norm_of_nonneg (discreteGaussian_nonneg n hh.le x)),
    integral_discreteGaussian hn hh, ENNReal.ofReal_one]

/-- `L^p(E)` contraction `‖w(nh, ·)‖_{L^p} ≤ ‖f‖_{L^p}` for `1 ≤ p ≤ ∞` and `0 < h`. -/
theorem eLpNorm_discreteHeatSol_le {h : ℝ} (hh : 0 < h) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ} (hf : MemLp f p volume) (n : ℕ) :
    eLpNorm (discreteHeatSol h f n) p volume ≤ eLpNorm f p volume := by
  cases n with
  | zero => simp
  | succ m =>
    rw [discreteHeatSol_succ]
    have hK := integrable_discreteGaussian (E := E) (Nat.succ_le_succ (Nat.zero_le m)) hh
    have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
      rw [← ENNReal.ofReal_one, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
    exact (MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hK.aestronglyMeasurable hf.aestronglyMeasurable hp).trans
      ((by gcongr; exact (eLpNorm_one_discreteGaussian (Nat.succ_le_succ (Nat.zero_le m)) hh).le :
        _ ≤ 1 * 1 * eLpNorm f p volume).trans_eq (by simp))

/-- Preservation of `MemLp f p volume` (`1 ≤ p ≤ ∞`) under `discreteHeatSol`. -/
theorem memLp_discreteHeatSol {h : ℝ} (hh : 0 < h) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ} (hf : MemLp f p volume) (n : ℕ) : MemLp (discreteHeatSol h f n) p volume := by
  exact memLp_iff.mpr ((eLpNorm_discreteHeatSol_le hh hp hf n).trans_lt hf.eLpNorm_lt_top)

private lemma contDiff_two_and_laplacian_convolution_of_bounded {K g : E → ℝ}
    (hK : Integrable K volume) (hg : ContDiff ℝ 2 g)
    (hb : ∀ k ≤ 2, ∃ M, ∀ x : E, ‖iteratedFDeriv ℝ k g x‖ ≤ M) :
    ContDiff ℝ 2 (K ⋆ g) ∧ ∀ x : E, Δ (K ⋆ g) x = (K ⋆ Δ g) x := by
  classical
  let M : ℕ → ℝ := fun k => if hk : k ≤ 2 then max (hb k hk).choose 0 else 0
  let p : E → E → FormalMultilinearSeries ℝ E ℝ :=
    fun x y => ftaylorSeries ℝ (fun z : E => K y * g (z - y)) x
  have hp_eq : ∀ {k : ℕ}, k ≤ 2 → ∀ x y : E,
      p x y k = K y • iteratedFDeriv ℝ k g (x - y) := fun {k} hk x y =>
    (iteratedFDeriv_const_smul_apply' (a := K y)
      (((hg.comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (by exact_mod_cast hk))).trans
      (congrArg (K y • ·) (iteratedFDeriv_comp_sub k y x))
  have hF_meas : ∀ x ∈ (Set.univ : Set E), ∀ k : ℕ, (k : WithTop ℕ∞) ≤ 2 →
      AEStronglyMeasurable (fun y : E => p x y k) volume := fun x _ k hk => by
    have hk2 : k ≤ 2 := by exact_mod_cast hk
    simp_rw [hp_eq hk2 x]
    exact hK.aestronglyMeasurable.smul (((hg.continuous_iteratedFDeriv
      (by exact_mod_cast hk2)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have h_bound : ∀ y : E, ∀ x ∈ (Set.univ : Set E), ∀ k : ℕ, (k : WithTop ℕ∞) ≤ 2 →
      ‖p x y k‖ ≤ ‖K y‖ * M k := fun y x _ k hk => by
    have hk2 : k ≤ 2 := by exact_mod_cast hk
    rw [hp_eq hk2 x, norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    dsimp only [M]; split_ifs; exact ((hb k hk2).choose_spec (x - y)).trans (le_max_left _ _)
  have h_int : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ 2 →
      Integrable (fun y : E => ‖K y‖ * M k) volume := fun k _ => hK.norm.mul_const (M k)
  have h_diff : ∀ y : E,
      HasFTaylorSeriesUpToOn (2 : WithTop ℕ∞) (fun z : E => K y * g (z - y)) (p · y) Set.univ :=
    fun y => ((contDiff_const.mul (hg.comp (contDiff_id.sub contDiff_const))).ftaylorSeries
      ).hasFTaylorSeriesUpToOn Set.univ
  have hseries := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := (2 : WithTop ℕ∞)) isOpen_univ
    hF_meas (Filter.Eventually.of_forall h_bound) h_int (Filter.Eventually.of_forall h_diff)
  rw [show (fun x : E => ∫ y : E, K y * g (x - y)) = K ⋆ g by ext x; simp [convolution_def]]
    at hseries
  have hcd : ContDiff ℝ 2 (K ⋆ g) := contDiffOn_univ.mp hseries.contDiffOn
  refine ⟨hcd, fun x => ?_⟩
  have hiter := hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 2) le_rfl
    uniqueDiffOn_univ (Set.mem_univ x)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ hcd.contDiffAt
    (Set.mem_univ x)] at hiter
  have hint2 : Integrable (fun y : E => p x y 2) volume :=
    (h_int 2 le_rfl).mono' (hF_meas x trivial 2 le_rfl)
      (Filter.Eventually.of_forall fun y => h_bound y x trivial 2 le_rfl)
  rw [laplacian_eq_laplacianTraceCLM, ← hiter, ← (laplacianTraceCLM E).integral_comp_comm hint2]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; congr 1; ext y
  rw [hp_eq le_rfl x y, (laplacianTraceCLM E).map_smul, smul_eq_mul,
    ← laplacian_eq_laplacianTraceCLM]

private lemma discreteGaussian_convolution_eq_integral_of_bounded {n : ℕ} (hn : 1 ≤ n)
    {h : ℝ} (hh : 0 < h) {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y : E, ‖g y‖ ≤ M)
    (x : E) : (discreteGaussian n h ⋆ g) x = (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (n - 1) * (TauCeti.heatKernel t ⋆ g) x := by
  set μ := gammaMeasure (n : ℝ) h⁻¹; let Φ : ℝ × E → ℝ := fun p => heatKernelPos p * g (x - p.2)
  have hΦ_int : Integrable Φ (μ.prod volume) :=
    ((integrable_heatKernelPos_prod hn hh).mul_const (max M 0)).mono'
      (measurable_heatKernelPos.mul
        (hg.measurable.comp (measurable_const.sub measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, Real.norm_of_nonneg (heatKernelPos_nonneg p)]
        exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (heatKernelPos_nonneg p))
  have hswap : (discreteGaussian n h ⋆ g) x = ∫ y : E, ∫ t, Φ (t, y) ∂μ := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    congr 1; ext y; rw [discreteGaussian_eq_integral_heatKernelPos hn hh y, ← integral_mul_const]
  rw [hswap, ← integral_integral_swap (f := fun t y => Φ (t, y)) hΦ_int,
    integral_congr_ae (g := fun t : ℝ => (TauCeti.heatKernel t ⋆ g) x)
      (by filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure _ _] with t ht;
          simp [Φ, heatKernelPos, ht, convolution_def]),
    integral_gammaMeasure_nat_inv hn hh]; simp [smul_eq_mul, mul_assoc]

private lemma discreteGaussian_convolution_sub_laplacian_of_bounded {h : ℝ} (hh : 0 < h)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hb : ∀ k ≤ 2, ∃ M, ∀ x : E, ‖iteratedFDeriv ℝ k g x‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) (x : E) :
    backwardDiff h (discreteHeatSol h g) n x = (discreteGaussian n h ⋆ Δ g) x := by
  obtain ⟨M₀', hM₀'⟩ := hb 0 (by omega); set M₀ := max M₀' 0
  have hM₀ : ∀ y : E, ‖g y‖ ≤ M₀ := fun y => by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact (hM₀' y).trans (le_max_left _ _)
  obtain ⟨M₂', hM₂'⟩ := hb 2 le_rfl; set M₁ := ‖laplacianTraceCLM E‖ * max M₂' 0
  have hM₁ : ∀ y : E, ‖Δ g y‖ ≤ M₁ := fun y => by
    rw [laplacian_eq_laplacianTraceCLM]; exact ((laplacianTraceCLM E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hM₂' y).trans (le_max_left _ _)) (norm_nonneg _))
  let U : ℝ → ℝ := fun t => (TauCeti.heatKernel t ⋆ g) x
  let V : ℝ → ℝ := fun t => (TauCeti.heatKernel t ⋆ Δ g) x
  have hUm : StronglyMeasurable U :=
    (TauCeti.stronglyMeasurable_heatKernel_convolution hg.continuous).comp_measurable
      (measurable_id.prodMk measurable_const)
  have hVm : StronglyMeasurable V :=
    (TauCeti.stronglyMeasurable_heatKernel_convolution hg.continuous_laplacian).comp_measurable
      (measurable_id.prodMk measurable_const)
  have hUb : ∀ t > 0, ‖U t‖ ≤ M₀ := fun t ht =>
    TauCeti.norm_heatKernel_convolution_le ht (Filter.Eventually.of_forall hM₀) x
  have hVb : ∀ t > 0, ‖V t‖ ≤ M₁ := fun t ht =>
    TauCeti.norm_heatKernel_convolution_le ht (Filter.Eventually.of_forall hM₁) x
  have hInt : ∀ {W : ℝ → ℝ} {MW : ℝ}, StronglyMeasurable W → (∀ t > 0, ‖W t‖ ≤ MW) →
      ∀ {m : ℕ}, 1 ≤ m →
        IntegrableOn (fun t => Real.exp (-t / h) * t ^ (m - 1) * W t) (Set.Ioi 0) volume := by
    intro W MW hWm hWb m hm
    let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
      (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)) (inv_pos.mpr hh)
    exact (integrable_gammaMeasure_nat_inv_iff hm hh W).mp
      (Integrable.of_bound hWm.aestronglyMeasurable MW
        (by filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure _ _] with t ht; exact hWb t ht))
  have hderiv : ∀ t > 0, HasDerivAt U (V t) t := fun t ht =>
    (TauCeti.hasDerivAt_heatKernel_convolution ht
      (Filter.Eventually.of_forall hM₀) x).congr_deriv
      ((contDiff_two_and_laplacian_convolution_of_bounded
        (TauCeti.integrable_heatKernel ht) hg hb).2 x)
  have htendU0 : Tendsto U (𝓝[>] 0) (𝓝 (g x)) :=
    (TauCeti.tendsto_heatKernel_convolution hg.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hM₀) hg.continuous.continuousAt).comp
      (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  have htend_top : ∀ k : ℕ,
      Tendsto (fun t => Real.exp (-t / h) * t ^ k * U t) atTop (𝓝 0) := fun k => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun t : ℝ => M₀ * (t ^ (k : ℝ) * Real.exp (-(h⁻¹ * t)))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) h⁻¹ (inv_pos.mpr hh)).const_mul M₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (pow_nonneg ht.le k), ← Real.rpow_natCast,
      show -t / h = -(h⁻¹ * t) by ring]
    exact (mul_le_mul_of_nonneg_left (hUb t ht) (by positivity)).trans_eq (by ring)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hibp := ibp_gamma_one hh hderiv (by simpa using hInt hUm hUb le_rfl)
      (by simpa using hInt hVm hVb le_rfl) htendU0 (by simpa using htend_top 0)
    have hU_eq := discreteGaussian_convolution_eq_integral_of_bounded le_rfl hh hg.continuous hM₀ x
    have hV_eq := discreteGaussian_convolution_eq_integral_of_bounded le_rfl hh
      hg.continuous_laplacian hM₁ x
    simp only [Nat.cast_one, Real.Gamma_one, mul_one, pow_one, Nat.sub_self, pow_zero]
      at hU_eq hV_eq
    rw [backwardDiff_def, Pi.smul_apply, Pi.sub_apply, discreteHeatSol_succ, discreteHeatSol_zero,
      smul_eq_mul, inv_mul_eq_div, hU_eq, hV_eq]; exact hibp
  · have hnm1 : 1 ≤ n - 1 := by omega
    have htend0_n : Tendsto (fun t => Real.exp (-t / h) * t ^ (n - 1) * U t) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => Real.exp (-t / h) * t ^ (n - 1)) 0 :=
        (by fun_prop : Continuous _).continuousAt
      simpa [zero_mul, zero_pow (by omega : n - 1 ≠ 0)] using
        hc.continuousWithinAt.tendsto.mul htendU0
    have hibp := ibp_gamma_ge_two hn2 hh hderiv (hInt hUm hUb hn)
      (by simpa [show n - 1 - 1 = n - 2 by omega] using hInt hUm hUb hnm1)
      (hInt hVm hVb hn) htend0_n (htend_top (n - 1))
    rw [backwardDiff_def, Pi.smul_apply, Pi.sub_apply, discreteHeatSol_of_one_le h g hn,
      discreteHeatSol_of_one_le h g hnm1, smul_eq_mul, inv_mul_eq_div,
      discreteGaussian_convolution_eq_integral_of_bounded hn hh hg.continuous hM₀ x,
      discreteGaussian_convolution_eq_integral_of_bounded hnm1 hh hg.continuous hM₀ x,
      discreteGaussian_convolution_eq_integral_of_bounded hn hh hg.continuous_laplacian hM₁ x]
    simpa [show n - 1 - 1 = n - 2 by omega] using hibp

/-- Global `C^2` spatial regularity of `discreteHeatSol h g n` for `g ∈ C_b^2(E)` and `0 < h`. -/
theorem contDiff_discreteHeatSol {h : ℝ} (hh : 0 < h) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hb : ∀ k ≤ 2, ∃ M, ∀ x : E, ‖iteratedFDeriv ℝ k g x‖ ≤ M) (n : ℕ) :
    ContDiff ℝ 2 (discreteHeatSol h g n) := by
  cases n with
  | zero => simpa using hg
  | succ m => exact (contDiff_two_and_laplacian_convolution_of_bounded
      (integrable_discreteGaussian (Nat.succ_le_succ (Nat.zero_le m)) hh) hg hb).1

/-- Classical pointwise backward-Euler diffusion equation everywhere on `E` for `g ∈ C_b^2(E)`. -/
theorem backwardDiff_discreteHeatSol_eq_laplacian {h : ℝ} (hh : 0 < h) {g : E → ℝ}
    (hg : ContDiff ℝ 2 g) (hb : ∀ k ≤ 2, ∃ M, ∀ x : E, ‖iteratedFDeriv ℝ k g x‖ ≤ M)
    {n : ℕ} (hn : 1 ≤ n) (x : E) :
    backwardDiff h (discreteHeatSol h g) n x = Δ (discreteHeatSol h g n) x := by
  rw [discreteGaussian_convolution_sub_laplacian_of_bounded hh hg hb hn x,
    discreteHeatSol_of_one_le h g hn, (contDiff_two_and_laplacian_convolution_of_bounded
      (integrable_discreteGaussian hn hh) hg hb).2 x]

private lemma holderConjugate_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.HolderConjugate p ((1 - p⁻¹)⁻¹) :=
  ENNReal.holderConjugate_iff.mpr
    (by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp)])
private lemma integrable_mul_of_memLp_hasCompactSupport {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f ψ : E → ℝ} (hf : MemLp f p volume) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x : E => f x * ψ x) volume := by
  let _ := holderConjugate_of_one_le hp
  exact memLp_one_iff_integrable.mp (hf.mul (q := (1 - p⁻¹)⁻¹) (hψ.memLp_of_hasCompactSupport hψc))
private lemma integral_backwardDiff_mul {h : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → E → ℝ}
    {n : ℕ} (hun : MemLp (u n) p volume) (hun1 : MemLp (u (n - 1)) p volume)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x : E => backwardDiff h u n x * φ x) volume ∧
      ∫ x : E, backwardDiff h u n x * φ x =
        h⁻¹ * ((∫ x : E, u n x * φ x) - ∫ x : E, u (n - 1) x * φ x) := by
  have hn0 := integrable_mul_of_memLp_hasCompactSupport hp hun hφ hφc
  have hn1 := integrable_mul_of_memLp_hasCompactSupport hp hun1 hφ hφc
  have heq : (fun x : E => backwardDiff h u n x * φ x) =
      fun x : E => h⁻¹ * (u n x * φ x - u (n - 1) x * φ x) := by
    ext x; rw [backwardDiff_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  exact ⟨heq ▸ (hn0.sub hn1).const_mul h⁻¹, by rw [heq, integral_const_mul, integral_sub hn0 hn1]⟩

private lemma integral_convolution_mul_eq_of_even {K f ψ : E → ℝ}
    (hKm : Measurable K) (hK : Integrable K volume) (heven : ∀ z : E, K (-z) = K z)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun y : E => f y * (K ⋆ ψ) y) volume ∧
      ∫ x : E, (K ⋆ f) x * ψ x = ∫ y : E, f y * (K ⋆ ψ) y := by
  set q := (1 - p⁻¹)⁻¹; let _ : ENNReal.HolderConjugate p q := holderConjugate_of_one_le hp
  have hq : 1 ≤ q := (holderConjugate_of_one_le hp).symm.one_le
  let Φ : E × E → ℝ := fun z => K (z.1 - z.2) * f z.2 * ψ z.1
  have hΦm : AEStronglyMeasurable Φ (volume.prod volume) :=
    (((hKm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_snd).mul
      (hψ.measurable.comp measurable_fst).aestronglyMeasurable
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    rw [integrable_prod_iff' hΦm]
    have hψq : MemLp (fun x : E => ‖ψ x‖) q volume := hψ.norm.memLp_of_hasCompactSupport hψc.norm
    have hconv_q : MemLp ((fun z : E => ‖K z‖) ⋆ fun z : E => ‖ψ z‖) q volume :=
      memLp_iff.mpr ((MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hK.norm.aestronglyMeasurable hψq.aestronglyMeasurable hq).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
          (memLp_one_iff_integrable.mpr hK.norm).eLpNorm_lt_top) hψq.eLpNorm_lt_top))
    refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · rw [show (fun x : E => Φ (x, y)) = fun x : E => f y * (K (y - x) * ψ x) by
        ext x; dsimp only [Φ]; rw [← neg_sub y x, heven]; ring]
      exact (integrable_mul_of_memLp_hasCompactSupport le_rfl
        (memLp_one_iff_integrable.mpr (hK.comp_sub_left y)) hψ hψc).const_mul (f y)
    · rw [show (fun y : E => ∫ x : E, ‖Φ (x, y)‖) =
          fun y : E => ‖f y‖ * ((fun z : E => ‖K z‖) ⋆ fun z : E => ‖ψ z‖) y by
        ext y; rw [show (fun x : E => ‖Φ (x, y)‖) = fun x : E => ‖f y‖ * (‖K (y - x)‖ * ‖ψ x‖) by
          ext x; dsimp only [Φ]; rw [norm_mul, norm_mul, ← neg_sub y x, heven]; ring,
          integral_const_mul]
        congr 1; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_sub_left_eq_self (fun t => ‖K t‖ * ‖ψ (y - t)‖) volume y]; simp]
      exact memLp_one_iff_integrable.mp (hf.norm.mul (q := q) hconv_q)
  have hL : (∫ x : E, (K ⋆ f) x * ψ x) = ∫ x : E, ∫ y : E, Φ (x, y) := by
    congr 1; ext x; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_mul_const, ← integral_sub_left_eq_self (fun a => K a * f (x - a) * ψ x) volume x]
    simp only [Φ, sub_sub_cancel]
  have hR_fn : (fun y : E => f y * (K ⋆ ψ) y) = fun y : E => ∫ x : E, Φ (x, y) := by
    ext y; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_const_mul]; simp only [Φ]
    rw [← integral_sub_left_eq_self (fun x => f y * (K x * ψ (y - x))) volume y]
    congr 1; ext x; rw [← neg_sub y x, heven, sub_sub_cancel]; ring
  exact ⟨hR_fn ▸ hΦ_int.integral_prod_right,
    by rw [hL, hR_fn, integral_integral_swap (f := fun x y => Φ (x, y)) hΦ_int]⟩

/-- Distributional backward-Euler diffusion identity for `discreteHeatSol h f` with `f ∈ L^p(E)`. -/
theorem integral_backwardDiff_discreteHeatSol_mul_eq {h : ℝ} (hh : 0 < h)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} (hf : MemLp f p volume) {n : ℕ} (hn : 1 ≤ n)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x : E, backwardDiff h (discreteHeatSol h f) n x * φ x =
      ∫ x : E, discreteHeatSol h f n x * Δ φ x := by
  obtain ⟨Cφ, _, hCφ⟩ := hφc.exists_bound_iteratedFDeriv_of_contDiff hφ
  rw [(integral_backwardDiff_mul hp (memLp_discreteHeatSol hh hp hf n)
    (memLp_discreteHeatSol hh hp hf (n - 1)) hφ.continuous hφc).2]
  have hadj_Δ := integral_convolution_mul_eq_of_even (measurable_discreteGaussian hn hh)
    (integrable_discreteGaussian hn hh) (discreteGaussian_neg n h) hp hf
    hφ.continuous_laplacian hφc.laplacian
  have hadj_n := integral_convolution_mul_eq_of_even (measurable_discreteGaussian hn hh)
    (integrable_discreteGaussian hn hh) (discreteGaussian_neg n h) hp hf hφ.continuous hφc
  rw [discreteHeatSol_of_one_le h f hn, hadj_Δ.2, hadj_n.2]
  have h_prev : Integrable (fun y : E => f y * discreteHeatSol h φ (n - 1) y) volume ∧
      ∫ x : E, discreteHeatSol h f (n - 1) x * φ x =
        ∫ y : E, f y * discreteHeatSol h φ (n - 1) y := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨by simpa using integrable_mul_of_memLp_hasCompactSupport hp hf hφ.continuous hφc,
        by simp⟩
    · have hnm1 : 1 ≤ n - 1 := by omega
      rw [discreteHeatSol_of_one_le h f hnm1, discreteHeatSol_of_one_le h φ hnm1]
      exact integral_convolution_mul_eq_of_even (measurable_discreteGaussian hnm1 hh)
        (integrable_discreteGaussian hnm1 hh) (discreteGaussian_neg (n - 1) h)
        hp hf hφ.continuous hφc
  have hint_φn : Integrable (fun y : E => f y * discreteHeatSol h φ n y) volume := by
    rw [discreteHeatSol_of_one_le h φ hn]; exact hadj_n.1
  rw [h_prev.2, ← discreteHeatSol_of_one_le h φ hn, ← integral_sub hint_φn h_prev.1,
    ← integral_const_mul]; congr 1; ext y
  rw [← discreteGaussian_convolution_sub_laplacian_of_bounded hh hφ (fun k hk => ⟨Cφ, hCφ k hk⟩)
    hn y, backwardDiff_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- For `f ∈ L^p(E)` (`1 ≤ p ≤ ∞`) and `0 < h`, `discreteHeatSol h f` solves the weak PDE. -/
theorem isDistributionalDiscreteHeatSol_discreteHeatSol {h : ℝ} (hh : 0 < h)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} (hf : MemLp f p volume) :
    IsDistributionalDiscreteHeatSol h f (discreteHeatSol h f) :=
  ⟨Filter.EventuallyEq.rfl, fun _ hn _ hφ hφc =>
    integral_backwardDiff_discreteHeatSol_mul_eq hh hp hf hn hφ hφc⟩

/-- Elliptic resolvent uniqueness in `L^p(E)` (`1 ≤ p ≤ ∞`) for `(I - h Δ) u = 0` (`h > 0`). -/
theorem ae_eq_zero_of_integral_sub_laplacian_eq_zero {h : ℝ} (hh : 0 < h)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ} (hu : MemLp u p volume)
    (heq : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ y : E, u y * (φ y - h * Δ φ y) = 0) : u =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.locallyIntegrable hp) fun g hg hgc => ?_
  let ψ : E → ℝ := g ∘ Neg.neg; have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hg.comp contDiff_neg
  have hψc : HasCompactSupport ψ := hgc.comp_homeomorph (Homeomorph.neg E)
  let ũ : E → ℝ := u ⋆ ψ
  rw [show (∫ y : E, g y • u y) = ũ 0 by simp [ũ, ψ, convolution_def, mul_comm]]
  have hũ_cd : ContDiff ℝ (⊤ : ℕ∞) ũ :=
    hψc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (hu.locallyIntegrable hp) hψ
  set q := (1 - p⁻¹)⁻¹; let _ : ENNReal.HolderConjugate p q := holderConjugate_of_one_le hp
  have hq : 1 ≤ q := (holderConjugate_of_one_le hp).symm.one_le
  have hpqr : p⁻¹ + q⁻¹ = 1 + (⊤ : ℝ≥0∞)⁻¹ := by
    rw [(holderConjugate_of_one_le hp).inv_add_inv_eq_one]; simp
  have hb_ũ : ∀ k ≤ 2, ∃ M, ∀ x : E, ‖iteratedFDeriv ℝ k ũ x‖ ≤ M := fun k _ => by
    have hk_top : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hψk_cs : HasCompactSupport (iteratedFDeriv ℝ k ψ) :=
      HasCompactSupport.of_support_subset_isCompact hψc.isCompact fun z hz => by
        by_contra hnot
        have h0 := ((notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedFDeriv ℝ k).eq_of_nhds
        rw [show iteratedFDeriv ℝ k (0 : E → ℝ) z = 0 by
          cases k with | zero => ext; rfl | succ _ => simp] at h0; exact hz h0
    have hψk_q : MemLp (iteratedFDeriv ℝ k ψ) q volume :=
      (hψ.continuous_iteratedFDeriv hk_top).memLp_of_hasCompactSupport hψk_cs
    have htop_lt : eLpNorm (iteratedFDeriv ℝ k ũ) ⊤ volume < ⊤ := by
      rw [hψc.iteratedFDeriv_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (hu.locallyIntegrable hp) hψ (le_top : (k : ℕ∞) ≤ ⊤)]
      exact (MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq _ hp hq hpqr
        hu.aestronglyMeasurable hψk_q.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hu.eLpNorm_lt_top)
          hψk_q.eLpNorm_lt_top)
    set Mk := (eLpNorm (iteratedFDeriv ℝ k ũ) ⊤ volume).toReal; refine ⟨Mk, fun x => ?_⟩
    by_contra hx; push Not at hx
    have hpos : 0 < volume {z : E | Mk < ‖iteratedFDeriv ℝ k ũ z‖} :=
      (isOpen_lt continuous_const (hũ_cd.continuous_iteratedFDeriv hk_top).norm).measure_pos
        volume ⟨x, hx⟩
    have hae : ∀ᵐ z : E ∂volume, ‖iteratedFDeriv ℝ k ũ z‖ ≤ Mk := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup (iteratedFDeriv ℝ k ũ) volume] with z hz
      rw [← eLpNorm_exponent_top
        (hũ_cd.continuous_iteratedFDeriv hk_top).aestronglyMeasurable] at hz
      exact ENNReal.toReal_mono htop_lt.ne (by simpa using hz)
    exact hpos.ne' (measure_mono_null (fun z hz => not_le_of_gt hz) (ae_iff.mp hae))
  have hũ_pde : ∀ x : E, h * Δ ũ x = ũ x := fun x => by
    have hlap_ũ : Δ ũ x = (u ⋆ Δ ψ) x :=
      congrFun (hψc.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (hu.locallyIntegrable hp) (hψ.of_le (by decide))) x
    let φ : E → ℝ := ψ ∘ ((Homeomorph.neg E).trans (Homeomorph.addLeft x))
    have hφ_eq : ∀ y : E, φ y = ψ (x - y) := fun y => by simp [φ, sub_eq_add_neg]
    have hφ : ContDiff ℝ 2 φ := by
      rw [funext hφ_eq]; exact (hψ.of_le (by decide)).comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport φ :=
      hψc.comp_homeomorph ((Homeomorph.neg E).trans (Homeomorph.addLeft x))
    have hΔφ : ∀ y : E, Δ φ y = Δ ψ (x - y) := fun y => by
      rw [show φ = fun z : E => (fun w : E => ψ (w + x)) ((-1 : ℝ) • z) by
          ext z; simp [hφ_eq, sub_eq_add_neg, add_comm],
        congrFun (TauCeti.laplacian_comp_smul_right (-1 : ℝ) (fun w : E => ψ (w + x))) y,
        congrFun (TauCeti.laplacian_comp_add_right ψ x) ((-1 : ℝ) • y)]
      simp [sub_eq_add_neg, add_comm]
    have hzero := heq φ hφ hφc
    rw [show (fun y : E => u y * (φ y - h * Δ φ y)) =
        fun y : E => u y * φ y - h * (u y * Δ φ y) by ext y; ring,
      integral_sub (integrable_mul_of_memLp_hasCompactSupport hp hu hφ.continuous hφc)
        ((integrable_mul_of_memLp_hasCompactSupport hp hu hφ.continuous_laplacian
          hφc.laplacian).const_mul h), integral_const_mul,
      show (∫ y : E, u y * φ y) = ũ x by simp_rw [hφ_eq]; simp [ũ, convolution_def],
      show (∫ y : E, u y * Δ φ y) = Δ ũ x by
        simp_rw [hΔφ]; rw [hlap_ũ]; simp [convolution_def]] at hzero
    linarith
  have hres := discreteGaussian_convolution_sub_laplacian_of_bounded hh
    (hũ_cd.of_le (by decide)) hb_ũ (n := 1) le_rfl 0
  rw [backwardDiff_def, Pi.smul_apply, Pi.sub_apply, Nat.sub_self, discreteHeatSol_zero,
    show (1 : ℕ) = 0 + 1 from rfl, discreteHeatSol_succ, smul_eq_mul] at hres
  have hh0 : h ≠ 0 := hh.ne'
  have hmul : (discreteGaussian 1 h ⋆ ũ) 0 - ũ 0 = h * (discreteGaussian 1 h ⋆ Δ ũ) 0 :=
    (by field_simp : (discreteGaussian 1 h ⋆ ũ) 0 - ũ 0 =
      h * (h⁻¹ * ((discreteGaussian 1 h ⋆ ũ) 0 - ũ 0))).trans (congrArg (h * ·) hres)
  have hsame : h * (discreteGaussian 1 h ⋆ Δ ũ) 0 = (discreteGaussian 1 h ⋆ ũ) 0 := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; ext y; rw [← mul_left_comm, hũ_pde]
  linarith

/-- Homogeneous uniqueness: a distributional `L^p` solution with `v 0 =ᵐ 0` vanishes a.e. -/
theorem ae_eq_zero_of_distributional_discrete_heat {h : ℝ} (hh : 0 < h) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v : ℕ → E → ℝ} (hsol : IsDistributionalDiscreteHeatSol h 0 v)
    (hv : ∀ n : ℕ, MemLp (v n) p volume) : ∀ n : ℕ, v n =ᵐ[volume] 0 := by
  intro n; induction n with
  | zero => exact hsol.1
  | succ m ih =>
    refine ae_eq_zero_of_integral_sub_laplacian_eq_zero hh hp (hv (m + 1)) fun φ hφ hφc => ?_
    have hpde := hsol.2 (Nat.succ_le_succ (Nat.zero_le m)) φ hφ hφc
    have hvm0 : ∫ x : E, v m x * φ x = 0 := by
      rw [integral_congr_ae (g := fun _ : E => (0 : ℝ))
        (by filter_upwards [ih] with x hx; rw [hx, Pi.zero_apply, zero_mul]), integral_zero]
    rw [(integral_backwardDiff_mul hp (hv (m + 1)) (hv m) hφ.continuous hφc).2,
      Nat.add_sub_cancel, hvm0, sub_zero] at hpde
    have hh0 : h ≠ 0 := hh.ne'
    have hmul : ∫ x : E, v (m + 1) x * φ x = h * ∫ x : E, v (m + 1) x * Δ φ x :=
      (by field_simp : ∫ x : E, v (m + 1) x * φ x =
        h * (h⁻¹ * ∫ x : E, v (m + 1) x * φ x)).trans (congrArg (h * ·) hpde)
    rw [show (fun y : E => v (m + 1) y * (φ y - h * Δ φ y)) =
        fun y : E => v (m + 1) y * φ y - (v (m + 1) y * Δ φ y) * h by ext y; ring,
      integral_sub (integrable_mul_of_memLp_hasCompactSupport hp (hv (m + 1)) hφ.continuous hφc)
        ((integrable_mul_of_memLp_hasCompactSupport hp (hv (m + 1)) hφ.continuous_laplacian
          hφc.laplacian).mul_const h), integral_mul_const, hmul]; ring

/-- Uniqueness in `L^p(E)` (`1 ≤ p ≤ ∞`) for the backward-Euler discrete diffusion problem. -/
theorem discreteHeatSol_unique_ae {h : ℝ} (hh : 0 < h) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ} (hf : MemLp f p volume) {w : ℕ → E → ℝ}
    (hw_lp : ∀ n : ℕ, MemLp (w n) p volume)
    (hw_sol : IsDistributionalDiscreteHeatSol h f w) (n : ℕ) :
    w n =ᵐ[volume] discreteHeatSol h f n := by
  let v : ℕ → E → ℝ := fun k => w k - discreteHeatSol h f k
  have hv_lp : ∀ k : ℕ, MemLp (v k) p volume := fun k =>
    (hw_lp k).sub (memLp_discreteHeatSol hh hp hf k)
  have hw0 := isDistributionalDiscreteHeatSol_discreteHeatSol hh hp hf
  have hv_sol : IsDistributionalDiscreteHeatSol h 0 v := by
    refine ⟨?_, fun k hk φ hφ hφc => ?_⟩
    · filter_upwards [hw_sol.1, hw0.1] with x hx1 hx2; simp [v, hx1, hx2]
    · rw [show (fun x : E => backwardDiff h v k x * φ x) =
          fun x : E => backwardDiff h w k x * φ x -
            backwardDiff h (discreteHeatSol h f) k x * φ x by
          ext x; simp only [v, backwardDiff_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring,
        integral_sub (integral_backwardDiff_mul hp (hw_lp k) (hw_lp (k - 1)) hφ.continuous hφc).1
          (integral_backwardDiff_mul hp (memLp_discreteHeatSol hh hp hf k)
            (memLp_discreteHeatSol hh hp hf (k - 1)) hφ.continuous hφc).1,
        hw_sol.2 hk φ hφ hφc, hw0.2 hk φ hφ hφc,
        show (fun x : E => v k x * Δ φ x) =
          fun x : E => w k x * Δ φ x - discreteHeatSol h f k x * Δ φ x by ext x; simp [v, sub_mul],
        integral_sub (integrable_mul_of_memLp_hasCompactSupport hp (hw_lp k)
          hφ.continuous_laplacian hφc.laplacian) (integrable_mul_of_memLp_hasCompactSupport hp
            (memLp_discreteHeatSol hh hp hf k) hφ.continuous_laplacian hφc.laplacian)]
  filter_upwards [ae_eq_zero_of_distributional_discrete_heat hh hp hv_sol hv_lp n] with x hx
  simpa [v, sub_eq_zero] using hx

end DiscreteHeatEquation
end Papers.arxiv_2102_10105
