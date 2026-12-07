module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.BrownianIntegrals
public import PaperLib.Probability.BrownianMotion.Bridge

import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian `L_p` Norms, Brownian Bridges, and Shifted Bridge Integrals

Formalizes Definition `def_bridges`, Theorem `thm:bm_scaling`, and Theorem `thm:bm_integrals`
from Appendix A of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* Piecewise Brownian bridge `brownianBridgePiecewise` (`B_t`) and shifted Brownian bridge
  `shiftedBrownianBridge` (`\widetilde{B}_t`) on `[s, t]`.
* Exact `L_p` norms (`lpNorm_stdGaussian_euc`, `lpNorm_multivariateGaussian_scale`) for standard
  `d`-dimensional Gaussian vectors with `p ∈ {2, 4, 8}`, matching `C(p) √d`.
* Scaling bounds (`thm:bm_scaling`) for `B_{t_n, t}`, `\widetilde{B}_{t_n, t}`, and
  `H_n + 6 K_n` (`constCB`, `constCK`), plus exact Gaussian law of `H_n + 6 K_n`.
* Iterated integral identity (`thm:bm_integrals`):
  `1/2 h_n^2 (H_n + 6 K_n) = ∫ t in t_n..t_{n+1}, ∫ s in t_n..t, \widetilde{B}_{t_n, s} ds dt`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped InnerProductSpace ENNReal NNReal Real Topology MatrixOrder

namespace Papers.arxiv_2101_03446

section PiecewiseBridgeDefs

/-- Piecewise Brownian bridge (`def_bridges`, `eq:bridge_def`) on `[s, t]`:
`B_r = W_r - (W_s + ((r - s) / (t - s)) • (W_t - W_s))`. -/
noncomputable def brownianBridgePiecewise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) : E :=
  W r - (W s + ((r - s) / (t - s)) • (W t - W s))

/-- Shifted Brownian bridge (`def_bridges`) on `[s, t]`:
`\widetilde{B}_r = B_r + 12 ((r - s) / (t - s)) • K_{s,t}`. -/
noncomputable def shiftedBrownianBridge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) : E :=
  brownianBridgePiecewise W s t r + ((12 : ℝ) * ((r - s) / (t - s))) • brownianK W s t

lemma brownianBridgePiecewise_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) :
    brownianBridgePiecewise W s t r = W r - (W s + ((r - s) / (t - s)) • (W t - W s)) :=
  rfl

lemma shiftedBrownianBridge_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) :
    shiftedBrownianBridge W s t r =
      brownianBridgePiecewise W s t r + ((12 : ℝ) * ((r - s) / (t - s))) • brownianK W s t :=
  rfl

@[simp]
lemma brownianBridgePiecewise_self_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) : brownianBridgePiecewise W s t s = 0 := by
  simp [brownianBridgePiecewise]

@[simp]
lemma brownianBridgePiecewise_self_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) {s t : ℝ} (hst : s ≠ t) : brownianBridgePiecewise W s t t = 0 := by
  have hts : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  simp [brownianBridgePiecewise, div_self hts]

@[simp]
lemma shiftedBrownianBridge_self_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t : ℝ) : shiftedBrownianBridge W s t s = 0 := by
  simp [shiftedBrownianBridge]

lemma brownianBridgePiecewise_sub_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) :
    brownianBridgePiecewise W s t r - brownianBridgePiecewise W s t s =
      brownianBridgePiecewise W s t r := by
  simp

lemma shiftedBrownianBridge_sub_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (s t r : ℝ) :
    shiftedBrownianBridge W s t r - shiftedBrownianBridge W s t s =
      shiftedBrownianBridge W s t r := by
  simp

lemma continuousOn_brownianBridgePiecewise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ → E} {s t : ℝ} (hW : ContinuousOn W (Icc s t)) :
    ContinuousOn (brownianBridgePiecewise W s t) (Icc s t) := by
  refine hW.sub (continuousOn_const.add ?_)
  exact ((continuousOn_id.sub continuousOn_const).div_const _).smul continuousOn_const

lemma continuousOn_shiftedBrownianBridge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ → E} {s t : ℝ} (hW : ContinuousOn W (Icc s t)) :
    ContinuousOn (shiftedBrownianBridge W s t) (Icc s t) :=
  (continuousOn_brownianBridgePiecewise hW).add
    ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div_const _)).smul
      continuousOn_const)

end PiecewiseBridgeDefs

section GaussianNorms

/-- Shared helper: construct multivariate Gaussian law `N(0, v I_d)` from mutually independent
`N(0, v)` coordinates. -/
lemma hasLaw_multivariateGaussian_of_coord_iIndep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Euc d} {v : ℝ≥0}
    (hZ_meas : ∀ i : Fin d, Measurable (fun ω ↦ Z ω i))
    (hZ_indep : iIndepFun (fun (i : Fin d) ω ↦ Z ω i) P)
    (hZ_law : ∀ i : Fin d, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 v) P) :
    HasLaw Z (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hP : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  have hcomp : Z = (WithLp.toLp 2) ∘ (fun ω (i : Fin d) ↦ Z ω i) := by ext; rfl
  have hZm : Measurable Z := by
    rw [hcomp]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (.of_eval hZ_meas)
  refine ⟨hZm.aemeasurable, ?_⟩
  have hpi : P.map (fun ω (i : Fin d) ↦ Z ω i) = Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) := by
    rw [hZ_indep.map_fun_eq_pi_map fun i ↦ (hZ_meas i).aemeasurable]
    congr 1; funext i; exact (hZ_law i).map_eq
  have hscale : Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) =
      (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map
        fun (x : Fin d → ℝ) i ↦ √(v : ℝ) * x i := by
    symm
    rw [Measure.pi_map_pi fun _ : Fin d ↦ (measurable_const_mul √(v : ℝ)).aemeasurable]
    congr 1; funext i
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt v.coe_nonneg]
  have hsqrt : CFC.sqrt ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      √(v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine CFC.sqrt_unique (a := (v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b := √(v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, Real.mul_self_sqrt v.coe_nonneg]
    · exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
  have hmg : multivariateGaussian (0 : Euc d) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (Euc d)).map (fun x : Euc d ↦ √(v : ℝ) • x) := by
    rw [multivariateGaussian, hsqrt]
    congr 1; ext x i; simp
  rw [hmg, hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
    (.of_eval hZ_meas), hpi, hscale, Measure.map_map (by fun_prop) (by fun_prop),
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Adding two independent centered isotropic Gaussians yields a centered isotropic Gaussian
with summed variance. -/
lemma hasLaw_add_smul_multivariateGaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → Euc d} {v₁ v₂ : ℝ≥0} {c : ℝ}
    (hX : HasLaw X (multivariateGaussian 0 ((v₁ : ℝ) • 1)) P)
    (hY : HasLaw Y (multivariateGaussian 0 ((v₂ : ℝ) • 1)) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + c • Y ω)
      (multivariateGaussian 0 (((v₁ : ℝ) + c ^ 2 * (v₂ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      P := by
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [← Set.preimage_univ (f := X),
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
      hX.map_eq, measure_univ]⟩
  let v₃ : ℝ := (v₁ : ℝ) + c ^ 2 * (v₂ : ℝ)
  have hmXY : AEMeasurable (fun ω ↦ X ω + c • Y ω) P :=
    hX.aemeasurable.add (hY.aemeasurable.const_smul c)
  refine ⟨hmXY, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_apply, integral_map hmXY (by fun_prop)]
  have hid : (fun ω ↦ Complex.exp (⟪X ω + c • Y ω, t⟫_ℝ * Complex.I)) =
      fun ω ↦ Complex.exp (⟪X ω, t⟫_ℝ * Complex.I) *
        Complex.exp (⟪Y ω, c • t⟫_ℝ * Complex.I) := by
    ext ω
    rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right]
    push_cast
    rw [← Complex.exp_add]
    ring_nf
  have hiX : Integrable (fun x : Euc d ↦ Complex.exp (⟪x, t⟫_ℝ * Complex.I)) (P.map X) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hiY : Integrable (fun y : Euc d ↦ Complex.exp (⟪y, c • t⟫_ℝ * Complex.I)) (P.map Y) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  rw [hid, hXY.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable hiX.1 hiY.1]
  have hcfX : ∫ ω, Complex.exp (⟪X ω, t⟫_ℝ * Complex.I) ∂P =
      charFun (multivariateGaussian 0 ((v₁ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) t := by
    rw [← hX.map_eq, charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  have hcfY : ∫ ω, Complex.exp (⟪Y ω, c • t⟫_ℝ * Complex.I) ∂P =
      charFun (multivariateGaussian 0 ((v₂ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) (c • t) := by
    rw [← hY.map_eq, charFun_apply, integral_map hY.aemeasurable (by fun_prop)]
  have hS1 : ((v₁ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul v₁.coe_nonneg
  have hS2 : ((v₂ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul v₂.coe_nonneg
  have hS3 : (v₃ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by dsimp [v₃]; positivity)
  rw [hcfX, hcfY, charFun_multivariateGaussian hS1 t, charFun_multivariateGaussian hS2 (c • t),
    charFun_multivariateGaussian hS3 t, ← Complex.exp_add]
  have hdot : ∀ w : Euc d,
      dotProduct w.ofLp (Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ) w.ofLp) = ‖w‖ ^ 2 :=
    fun w ↦ by
      rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [dotProduct, pow_two]
  have hdot1 : dotProduct t.ofLp
      (Matrix.mulVec ((v₁ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) t.ofLp) =
      (v₁ : ℝ) * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot t]
  have hdot2 : dotProduct (c • t).ofLp
      (Matrix.mulVec ((v₂ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) (c • t).ofLp) =
      c ^ 2 * (v₂ : ℝ) * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot (c • t),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hdot3 : dotProduct t.ofLp (Matrix.mulVec (v₃ • (1 : Matrix (Fin d) (Fin d) ℝ)) t.ofLp) =
      v₃ * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot t]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [hdot1, hdot2, hdot3]
  congr 1
  dsimp [v₃]
  push_cast
  ring

private lemma gaussianReal_std_even_moments :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1) ∧
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3) ∧
    (∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1 = 15) ∧
    (∫ x : ℝ, x ^ 8 ∂gaussianReal 0 1 = 105) := by
  have h1 := integral_sub_pow_two_mul_gaussianReal 0 1 1
  have h2 := integral_sub_pow_two_mul_gaussianReal 0 1 2
  have h3 := integral_sub_pow_two_mul_gaussianReal 0 1 3
  have h4 := integral_sub_pow_two_mul_gaussianReal 0 1 4
  norm_num [Nat.doubleFactorial] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private lemma pi_stdGaussian_sum_moments {d : ℕ} (s : Finset (Fin d)) :
    let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
    let S : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i ∈ s, (x i) ^ 2
    (MemLp S 4 μ) ∧
    (∫ x, S x ∂μ = (s.card : ℝ)) ∧
    (∫ x, S x ^ 2 ∂μ = (s.card : ℝ) ^ 2 + 2 * (s.card : ℝ)) ∧
    (∫ x, S x ^ 3 ∂μ = (s.card : ℝ) ^ 3 + 6 * (s.card : ℝ) ^ 2 + 8 * (s.card : ℝ)) ∧
    (∫ x, S x ^ 4 ∂μ = (s.card : ℝ) ^ 4 + 12 * (s.card : ℝ) ^ 3 +
      44 * (s.card : ℝ) ^ 2 + 48 * (s.card : ℝ)) := by
  classical
  let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  have : IsProbabilityMeasure μ := inferInstance
  have hind : iIndepFun (fun i (x : Fin d → ℝ) ↦ x i) μ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcoord_memLp : ∀ (i : Fin d) (p : ℝ≥0∞), p ≠ ∞ → MemLp (fun x : Fin d → ℝ ↦ x i) p μ :=
    fun i p hp ↦ by
      have hlaw : HasLaw (fun x : Fin d → ℝ ↦ x i) (gaussianReal 0 1) μ :=
        ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin d ↦
          gaussianReal 0 1) i).map_eq⟩
      exact hlaw.hasGaussianLaw.memLp hp
  have hsq_memLp : ∀ (i : Fin d) (k : ℕ), MemLp (fun x : Fin d → ℝ ↦ (x i) ^ 2) k μ :=
    fun i k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Nat.cast_zero]
        exact memLp_zero_iff_aestronglyMeasurable.mpr
          (((measurable_pi_apply i : Measurable fun x : Fin d → ℝ ↦ x i).pow_const
            2).aestronglyMeasurable)
      · have hm := hcoord_memLp i ((2 * k : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)
        have hht : ENNReal.HolderTriple ((2 * k : ℕ) : ℝ≥0∞) ((2 * k : ℕ) : ℝ≥0∞) (k : ℝ≥0∞) :=
          ⟨by
            rw [Nat.cast_mul, Nat.cast_ofNat,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
        simpa [pow_two] using hm.fun_mul hm
  have hpow_int : ∀ (i : Fin d) (m : ℕ), Integrable (fun x : Fin d → ℝ ↦ ((x i) ^ 2) ^ m) μ :=
    fun i m ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm : MemLp (fun x : Fin d → ℝ ↦ x i) ((2 * m : ℕ) : ℝ≥0∞) μ :=
          hcoord_memLp i ((2 * m : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)
        have h_eq : (fun x : Fin d → ℝ ↦ ((x i) ^ 2) ^ m) =
            fun x ↦ ‖x i‖ ^ (2 * m) := by
          ext x
          rw [Real.norm_eq_abs, pow_mul, sq_abs]
        rw [h_eq]
        exact hm.integrable_norm_pow'
  have hcoord_moments : ∀ i : Fin d,
      (∫ x, (x i) ^ 2 ∂μ = 1) ∧
      (∫ x, ((x i) ^ 2) ^ 2 ∂μ = 3) ∧
      (∫ x, ((x i) ^ 2) ^ 3 ∂μ = 15) ∧
      (∫ x, ((x i) ^ 2) ^ 4 ∂μ = 105) := fun i ↦ by
    have hmap : μ.map (Function.eval i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq
    have hev : ∀ k : ℕ, ∫ x : Fin d → ℝ, (x i) ^ k ∂μ = ∫ y : ℝ, y ^ k ∂gaussianReal 0 1 :=
      fun k ↦ by
        have h' : ∫ x : Fin d → ℝ, (x i) ^ k ∂μ = ∫ y : ℝ, y ^ k ∂(μ.map (Function.eval i)) := by
          rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
        rw [h', hmap]
    obtain ⟨m2, m4, m6, m8⟩ := gaussianReal_std_even_moments
    refine ⟨hev 2 ▸ m2, ?_, ?_, ?_⟩
    · have : (fun x : Fin d → ℝ ↦ ((x i) ^ 2) ^ 2) = fun x ↦ (x i) ^ 4 := by ext; ring
      rw [this, hev 4]; exact m4
    · have : (fun x : Fin d → ℝ ↦ ((x i) ^ 2) ^ 3) = fun x ↦ (x i) ^ 6 := by ext; ring
      rw [this, hev 6]; exact m6
    · have : (fun x : Fin d → ℝ ↦ ((x i) ^ 2) ^ 4) = fun x ↦ (x i) ^ 8 := by ext; ring
      rw [this, hev 8]; exact m8
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, integral_zero]
    exact ⟨memLp_const 0, trivial, trivial, trivial, trivial⟩
  | @insert a s ha ih =>
    obtain ⟨ih_mem, ih1, ih2, ih3, ih4⟩ := ih
    let S : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i ∈ s, (x i) ^ 2
    let X : (Fin d → ℝ) → ℝ := fun x ↦ (x a) ^ 2
    have hX_mem : MemLp X 4 μ := hsq_memLp a 4
    have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, (x i) ^ 2) = fun x ↦ X x + S x := by
      ext x; rw [Finset.sum_insert ha]
    have hmem_ins : MemLp (fun x ↦ ∑ i ∈ insert a s, (x i) ^ 2) 4 μ := by
      rw [hsum_eq]; exact hX_mem.add ih_mem
    have hind_XS : IndepFun X S μ := by
      have hdisj : Disjoint ({a} : Finset (Fin d)) s := Finset.disjoint_singleton_left.mpr ha
      have hfin := hind.indepFun_finset {a} s hdisj (fun i ↦ measurable_pi_apply i)
      let f1 : (({a} : Finset (Fin d)) → ℝ) → ℝ := fun g ↦ (g ⟨a, Finset.mem_singleton_self a⟩) ^ 2
      let f2 : (s → ℝ) → ℝ := fun g ↦ ∑ i : s, (g i) ^ 2
      have hf1 : Measurable f1 := (measurable_pi_apply _).pow_const 2
      have hf2 : Measurable f2 :=
        Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
      have hc := hfin.comp hf1 hf2
      refine hc.congr (ae_of_all μ fun _ ↦ rfl) (ae_of_all μ fun x ↦ ?_)
      dsimp only [Function.comp_apply, f2, S]
      exact Finset.sum_coe_sort s fun i ↦ x i ^ 2
    have hX_pow_int : ∀ m : ℕ, Integrable (fun x ↦ X x ^ m) μ := hpow_int a
    have hS_pow_int : ∀ m : ℕ, m ≤ 4 → Integrable (fun x ↦ S x ^ m) μ := fun m hm ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hle : (m : ℝ≥0∞) ≤ 4 := by exact_mod_cast hm
        have hmem_m : MemLp S m μ := ih_mem.mono_exponent hle
        have heq : (fun x ↦ S x ^ m) = fun x ↦ ‖S x‖ ^ m := funext fun x ↦ by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        rw [heq]
        exact hmem_m.integrable_norm_pow'
    have hprod_int : ∀ m n : ℕ, m ≤ 4 → n ≤ 4 →
        Integrable (fun x ↦ X x ^ m * S x ^ n) μ := fun m n hm hn ↦
      (hind_XS.comp (measurable_id.pow_const m) (measurable_id.pow_const n)).integrable_mul
        (hX_pow_int m) (hS_pow_int n hn)
    have hprod_eq : ∀ m n : ℕ, m ≤ 4 → n ≤ 4 →
        ∫ x, X x ^ m * S x ^ n ∂μ = (∫ x, X x ^ m ∂μ) * (∫ x, S x ^ n ∂μ) := fun m n hm hn ↦
      (hind_XS.comp (measurable_id.pow_const m)
        (measurable_id.pow_const n)).integral_mul_eq_mul_integral
        (hX_pow_int m).aestronglyMeasurable (hS_pow_int n hn).aestronglyMeasurable
    have h_int_add : ∀ {f g : (Fin d → ℝ) → ℝ},
        Integrable f μ → Integrable g μ → Integrable (fun x ↦ f x + g x) μ :=
      fun hf hg ↦ hf.add hg
    have h_lin : ∀ {f g : (Fin d → ℝ) → ℝ},
        Integrable f μ → Integrable g μ →
        ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) :=
      fun hf hg ↦ integral_add hf hg
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hcoord_moments a
    have h1 : ∫ x, (X x + S x) ∂μ = ((insert a s).card : ℝ) := by
      rw [h_lin (by simpa only [pow_one] using hX_pow_int 1)
        (by simpa only [pow_one] using hS_pow_int 1 (by omega)),
        hx1, ih1, Finset.card_insert_of_notMem ha]; push_cast; ring
    have h2 : ∫ x, (X x + S x) ^ 2 ∂μ =
        ((insert a s).card : ℝ) ^ 2 + 2 * ((insert a s).card : ℝ) := by
      have hexp : (fun x ↦ (X x + S x) ^ 2) =
          fun x ↦ X x ^ 2 + (2 * (X x ^ 1 * S x ^ 1) + S x ^ 2) := by ext x; ring
      have h12 : Integrable (fun x ↦ 2 * (X x ^ 1 * S x ^ 1)) μ :=
        (hprod_int 1 1 (by omega) (by omega)).const_mul 2
      rw [hexp, h_lin (hX_pow_int 2) (h_int_add h12 (hS_pow_int 2 (by omega))),
        h_lin h12 (hS_pow_int 2 (by omega)), integral_const_mul,
        hprod_eq 1 1 (by omega) (by omega)]
      simp only [pow_one] at hx1 ⊢
      change ∫ x, X x ^ 2 ∂μ + (2 * ((∫ x, X x ∂μ) * (∫ x, S x ∂μ)) + ∫ x, S x ^ 2 ∂μ) = _
      rw [hx2, hx1, ih1, ih2, Finset.card_insert_of_notMem ha]; push_cast; ring
    have h3 : ∫ x, (X x + S x) ^ 3 ∂μ = ((insert a s).card : ℝ) ^ 3 +
        6 * ((insert a s).card : ℝ) ^ 2 + 8 * ((insert a s).card : ℝ) := by
      have hexp : (fun x ↦ (X x + S x) ^ 3) =
          fun x ↦ X x ^ 3 + (3 * (X x ^ 2 * S x ^ 1) +
            (3 * (X x ^ 1 * S x ^ 2) + S x ^ 3)) := by ext x; ring
      have h21 : Integrable (fun x ↦ 3 * (X x ^ 2 * S x ^ 1)) μ :=
        (hprod_int 2 1 (by omega) (by omega)).const_mul 3
      have h12 : Integrable (fun x ↦ 3 * (X x ^ 1 * S x ^ 2)) μ :=
        (hprod_int 1 2 (by omega) (by omega)).const_mul 3
      rw [hexp,
        h_lin (hX_pow_int 3) (h_int_add h21 (h_int_add h12 (hS_pow_int 3 (by omega)))),
        h_lin h21 (h_int_add h12 (hS_pow_int 3 (by omega))),
        h_lin h12 (hS_pow_int 3 (by omega)),
        integral_const_mul, integral_const_mul,
        hprod_eq 2 1 (by omega) (by omega), hprod_eq 1 2 (by omega) (by omega)]
      simp only [pow_one] at hx1 ⊢
      change ∫ x, X x ^ 3 ∂μ + (3 * ((∫ x, X x ^ 2 ∂μ) * (∫ x, S x ∂μ)) +
        (3 * ((∫ x, X x ∂μ) * (∫ x, S x ^ 2 ∂μ)) + ∫ x, S x ^ 3 ∂μ)) = _
      rw [hx3, hx2, hx1, ih1, ih2, ih3, Finset.card_insert_of_notMem ha]; push_cast; ring
    have h4 : ∫ x, (X x + S x) ^ 4 ∂μ = ((insert a s).card : ℝ) ^ 4 +
        12 * ((insert a s).card : ℝ) ^ 3 + 44 * ((insert a s).card : ℝ) ^ 2 +
        48 * ((insert a s).card : ℝ) := by
      have hexp : (fun x ↦ (X x + S x) ^ 4) =
          fun x ↦ X x ^ 4 + (4 * (X x ^ 3 * S x ^ 1) + (6 * (X x ^ 2 * S x ^ 2) +
            (4 * (X x ^ 1 * S x ^ 3) + S x ^ 4))) := by ext x; ring
      have h31 : Integrable (fun x ↦ 4 * (X x ^ 3 * S x ^ 1)) μ :=
        (hprod_int 3 1 (by omega) (by omega)).const_mul 4
      have h22 : Integrable (fun x ↦ 6 * (X x ^ 2 * S x ^ 2)) μ :=
        (hprod_int 2 2 (by omega) (by omega)).const_mul 6
      have h13 : Integrable (fun x ↦ 4 * (X x ^ 1 * S x ^ 3)) μ :=
        (hprod_int 1 3 (by omega) (by omega)).const_mul 4
      rw [hexp,
        h_lin (hX_pow_int 4) (h_int_add h31 (h_int_add h22 (h_int_add h13
          (hS_pow_int 4 (by omega))))),
        h_lin h31 (h_int_add h22 (h_int_add h13 (hS_pow_int 4 (by omega)))),
        h_lin h22 (h_int_add h13 (hS_pow_int 4 (by omega))),
        h_lin h13 (hS_pow_int 4 (by omega)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hprod_eq 3 1 (by omega) (by omega), hprod_eq 2 2 (by omega) (by omega),
        hprod_eq 1 3 (by omega) (by omega)]
      simp only [pow_one] at hx1 ⊢
      change ∫ x, X x ^ 4 ∂μ + (4 * ((∫ x, X x ^ 3 ∂μ) * (∫ x, S x ∂μ)) +
        (6 * ((∫ x, X x ^ 2 ∂μ) * (∫ x, S x ^ 2 ∂μ)) +
          (4 * ((∫ x, X x ∂μ) * (∫ x, S x ^ 3 ∂μ)) + ∫ x, S x ^ 4 ∂μ))) = _
      rw [hx4, hx3, hx2, hx1, ih1, ih2, ih3, ih4, Finset.card_insert_of_notMem ha]
      push_cast; ring
    refine ⟨hmem_ins, ?_, ?_, ?_, ?_⟩
    · change ∫ x, ((fun x ↦ ∑ i ∈ insert a s, x i ^ 2) x) ∂μ = _; rw [hsum_eq]; exact h1
    · change ∫ x, ((fun x ↦ ∑ i ∈ insert a s, x i ^ 2) x) ^ 2 ∂μ = _; rw [hsum_eq]; exact h2
    · change ∫ x, ((fun x ↦ ∑ i ∈ insert a s, x i ^ 2) x) ^ 3 ∂μ = _; rw [hsum_eq]; exact h3
    · change ∫ x, ((fun x ↦ ∑ i ∈ insert a s, x i ^ 2) x) ^ 4 ∂μ = _; rw [hsum_eq]; exact h4

/-- Exact `L_p` norm of a standard `d`-dimensional Gaussian vector `Z ~ stdGaussian (Euc d)` for
`p ∈ {2, 4, 8}` (`thm:bm_scaling` remark): `‖Z‖_{L_p} = C(p) * √d`. -/
theorem lpNorm_stdGaussian_euc {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Euc d} (hZ : HasLaw Z (stdGaussian (Euc d)) P) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    lpNorm P p Z = constC d p * √(d : ℝ) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  have heq : ∫ ω, ‖Z ω‖ ^ (p : ℝ) ∂P =
      ∫ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ^ ((p : ℝ) / 2) ∂μ := by
    rw [show (fun ω ↦ ‖Z ω‖ ^ (p : ℝ)) = (fun z : Euc d ↦ ‖z‖ ^ (p : ℝ)) ∘ Z from rfl,
      hZ.integral_comp
        (by fun_prop : Continuous fun z : Euc d ↦ ‖z‖ ^ (p : ℝ)).aestronglyMeasurable,
      ← map_pi_eq_stdGaussian, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
        (by fun_prop)]
    congr 1; ext x
    have hnorm : ‖WithLp.toLp 2 x‖ ^ (2 : ℝ) = ∑ i : Fin d, (x i) ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ) (WithLp.toLp 2 x)
    have hrw : ‖WithLp.toLp 2 x‖ ^ (p : ℝ) = (‖WithLp.toLp 2 x‖ ^ (2 : ℝ)) ^ ((p : ℝ) / 2) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ two_ne_zero]
    rw [hrw, hnorm]
  obtain ⟨_, hm1, hm2, _, hm4⟩ := pi_stdGaussian_sum_moments (Finset.univ : Finset (Fin d))
  simp only [Finset.card_univ, Fintype.card_fin] at hm1 hm2 hm4
  rcases eq_or_ne d 0 with rfl | hd0
  · have hzero : ∀ x : Fin 0 → ℝ, ∑ i : Fin 0, (x i) ^ 2 = 0 := fun _ ↦ by simp
    have hpos : (0 : ℝ) < p := by rcases hp with rfl | rfl | rfl <;> norm_num
    simp only [lpNorm_def, heq, hzero, Real.zero_rpow (div_ne_zero hpos.ne' two_ne_zero),
      integral_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact Real.zero_rpow (div_ne_zero one_ne_zero hpos.ne')
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    rcases hp with rfl | rfl | rfl
    · rw [lpNorm_def, heq]
      have hp1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
      simp only [hp1, Real.rpow_one]
      change (∫ x, ∑ i : Fin d, x i ^ 2 ∂μ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = _
      rw [hm1, constC_two, one_mul, Nat.cast_ofNat, Real.sqrt_eq_rpow]
    · rw [lpNorm_def, constC_four, heq]
      have hp2 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
      simp only [hp2, Real.rpow_two]
      change (∫ x, (∑ i : Fin d, x i ^ 2) ^ 2 ∂μ) ^ ((1 : ℝ) / ((4 : ℕ) : ℝ)) = _
      rw [hm2]
      have hfac : (d : ℝ) ^ 2 + 2 * (d : ℝ) = (1 + 2 * (d : ℝ)⁻¹) * (d : ℝ) ^ 2 := by
        field_simp [hd_ne]
      rw [hfac, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity), one_div,
        ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le,
        show ((2 : ℕ) : ℝ) * (4 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    · rw [lpNorm_def, constC_eight, heq]
      have hp4 : ((8 : ℕ) : ℝ) / 2 = 4 := by norm_num
      simp only [hp4]
      change (∫ x, (∑ i : Fin d, x i ^ 2) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / ((8 : ℕ) : ℝ)) = _
      simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
      rw [hm4]
      have hfac : (d : ℝ) ^ 4 + 12 * (d : ℝ) ^ 3 + 44 * (d : ℝ) ^ 2 + 48 * (d : ℝ) =
          (1 + 12 * (d : ℝ)⁻¹ + 44 * (d : ℝ)⁻¹ ^ 2 + 48 * (d : ℝ)⁻¹ ^ 3) * (d : ℝ) ^ 4 := by
        field_simp [hd_ne]
      rw [hfac, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity), one_div,
        ← Real.rpow_natCast (d : ℝ) 4, ← Real.rpow_mul hd_pos.le,
        show ((4 : ℕ) : ℝ) * (8 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

/-- Exact `L_p` norm of any centered isotropic Gaussian `X ~ N(0, v I_d)` (`0 ≤ v`) for
`p ∈ {2, 4, 8}`: `‖X‖_{L_p} = √v * C(p) * √d`. -/
theorem lpNorm_multivariateGaussian_scale {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Euc d} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    lpNorm P p X = √v * constC d p * √(d : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hsqrt : CFC.sqrt (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      √v • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine CFC.sqrt_unique (a := v • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b := √v • (1 : Matrix (Fin d) (Fin d) ℝ)) ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, Real.mul_self_sqrt hv]
    · exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
  have hmg : multivariateGaussian (0 : Euc d) (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (Euc d)).map (fun z : Euc d ↦ √v • z) := by
    rw [multivariateGaussian, hsqrt]
    congr 1; ext z i; simp
  have hstd : HasLaw (fun z : Euc d ↦ z) (stdGaussian (Euc d)) (stdGaussian (Euc d)) :=
    ⟨aemeasurable_id, by simp⟩
  have hnorm_id := lpNorm_stdGaussian_euc hstd hp
  have hscale : lpNorm (stdGaussian (Euc d)) p (fun z : Euc d ↦ √v • z) =
      |√v| * lpNorm (stdGaussian (Euc d)) p (fun z ↦ z) :=
    lpNorm_smul (stdGaussian (Euc d)) hp_pos √v (fun z ↦ z)
  rw [abs_of_nonneg (Real.sqrt_nonneg v), hnorm_id] at hscale
  have hlaw_int : ∫ ω, ‖X ω‖ ^ (p : ℝ) ∂P =
      ∫ z : Euc d, ‖√v • z‖ ^ (p : ℝ) ∂(stdGaussian (Euc d)) := by
    rw [show (fun ω ↦ ‖X ω‖ ^ (p : ℝ)) = (fun z : Euc d ↦ ‖z‖ ^ (p : ℝ)) ∘ X from rfl,
      hX.integral_comp
        (by fun_prop : Continuous fun z : Euc d ↦ ‖z‖ ^ (p : ℝ)).aestronglyMeasurable,
      hmg, integral_map (by fun_prop) (by fun_prop)]
  have hL : lpNorm P p X = lpNorm (stdGaussian (Euc d)) p (fun z : Euc d ↦ √v • z) := by
    rw [lpNorm_def, lpNorm_def, hlaw_int]
  rw [hL, hscale, mul_assoc]

end GaussianNorms

section BrownianScalingAndIntegrals

/-- **Brownian-bridge and `H + 6 K` Gaussian scaling (`thm:bm_scaling`)**: for a standard
`d`-dimensional Brownian motion `W`, `0 ≤ s < t` with `h = t - s`, `r ∈ [s, t]`, and
`p ∈ {2, 4, 8}`:
* `‖B_{s, r}‖_{L_p} ≤ C(p) √d √(r - s)`,
* `‖\widetilde{B}_{s, r}‖_{L_p} ≤ C_B(p) √d √(r - s)`,
* `‖H_{s,t} + 6 K_{s,t}‖_{L_p} = C_K(p) √d √h`, together with exact law `N(0, (2/15) h I_d)`. -/
theorem hasLaw_H_add_six_K {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    HasLaw (fun ω ↦ brownianH (fun r ↦ W r ω) s t + (6 : ℝ) • brownianK (fun r ↦ W r ω) s t)
      (multivariateGaussian 0
        (((2 / 15 : ℝ) * (t - s)) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  obtain ⟨_, hH, hK, hind⟩ := hk_st_laws_and_indep hW hs hst.le
  have hh : 0 ≤ t - s := sub_nonneg.mpr hst.le
  let vH : ℝ≥0 := ⟨(t - s) / 12, by positivity⟩
  let vK : ℝ≥0 := ⟨(t - s) / 720, by positivity⟩
  have hHK : IndepFun (fun ω ↦ brownianH (fun r ↦ W r ω) s t)
      (fun ω ↦ brownianK (fun r ↦ W r ω) s t) P := hind.indepFun (i := 1) (j := 2) (by decide)
  have hsum := hasLaw_add_smul_multivariateGaussian (v₁ := vH) (v₂ := vK) (c := 6) hH hK hHK
  have hv : (vH : ℝ) + (6 : ℝ) ^ 2 * (vK : ℝ) = (2 / 15 : ℝ) * (t - s) := by
    change (t - s) / 12 + 6 ^ 2 * ((t - s) / 720) = 2 / 15 * (t - s)
    ring
  rwa [hv] at hsum

/-- Norm of `H_{s,t} + 6 K_{s,t}` in `L_p` (`thm:bm_scaling`) for `p ∈ {2, 4, 8}`. -/
theorem lpNorm_H_add_six_K {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    lpNorm P p (fun ω ↦ brownianH (fun r ↦ W r ω) s t + (6 : ℝ) • brownianK (fun r ↦ W r ω) s t) =
      constCK d p * √(d : ℝ) * √(t - s) := by
  have hh : 0 ≤ t - s := sub_nonneg.mpr hst.le
  have h := lpNorm_multivariateGaussian_scale (by positivity) (hasLaw_H_add_six_K hW hs hst) hp
  have hsq : √((2 / 15 : ℝ) * (t - s)) = (√30 / 15) * √(t - s) := by
    rw [Real.sqrt_mul (by norm_num)]
    congr 1
    rw [show (2 / 15 : ℝ) = 30 / 15 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h, hsq, constCK_def]
  ring

/-- `HasLaw` of the Brownian bridge `B_r` on `[s, t]` (`0 ≤ s < t`, `r ∈ [s, t]`). -/
theorem hasLaw_brownianBridgePiecewise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P) {s t r : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (hrs : s ≤ r) (hrt : r ≤ t) :
    HasLaw (fun ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) s t r)
      (multivariateGaussian 0
        ((((r - s) * (1 - (r - s) / (t - s))) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hP := hW.isProbabilityMeasure
  let s' : ℝ≥0 := ⟨s, hs⟩
  let h' : ℝ≥0 := ⟨t - s, sub_nonneg.mpr hst.le⟩
  let u' : ℝ≥0 := ⟨r - s, sub_nonneg.mpr hrs⟩
  have hh' : 0 < h' := NNReal.coe_pos.mp (sub_pos.mpr hst)
  have hu' : u' ≤ h' := NNReal.coe_le_coe.mp (sub_le_sub_right hrt s)
  let vB : ℝ≥0 := ⟨(r - s) * (1 - (r - s) / (t - s)),
    mul_nonneg (sub_nonneg.mpr hrs)
      (sub_nonneg.mpr (div_le_one_of_le₀ (sub_le_sub_right hrt s) h'.coe_nonneg))⟩
  have hvB : (vB : ℝ) = (r - s) * (1 - (r - s) / (t - s)) := rfl
  let B : Fin d → ℝ≥0 → Ω → ℝ := fun i u ω ↦ W (s + (u : ℝ)) ω i - W s ω i
  have hB : ∀ i : Fin d, IsPreBrownianReal (B i) P := fun i ↦ (hW.coord_preBrownian i).shift s'
  have hcoord_eq : ∀ (i : Fin d) (ω : Ω),
      brownianBridgePiecewise (fun τ ↦ W τ ω) s t r i =
        brownianBridge h' (B i) u' ω := by
    intro i ω
    have hsu : s + (u' : ℝ) = r := by change s + (r - s) = r; ring
    have hsh : s + (h' : ℝ) = t := by change s + (t - s) = t; ring
    rw [brownianBridge_of_le hh' hu' (B i) ω]
    simp only [brownianBridgePiecewise, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, B, hsu, hsh]
    change W r ω i - (W s ω i + (r - s) / (t - s) * (W t ω i - W s ω i)) =
      W r ω i - W s ω i - (u' : ℝ) / (h' : ℝ) * (W t ω i - W s ω i)
    have hh_coe : (h' : ℝ) = t - s := rfl
    have hu_coe : (u' : ℝ) = r - s := rfl
    rw [hh_coe, hu_coe]
    ring
  have hcoord_meas : ∀ i : Fin d,
      Measurable (fun ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) s t r i) := fun i ↦ by
    have hm := fun τ ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (hW.measurable_eval τ)
    exact (hm r).sub ((hm s).add (measurable_const.mul ((hm t).sub (hm s))))
  have hcoord_ind : iIndepFun
      (fun (i : Fin d) ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) s t r i) P := by
    have hB_ind : iIndepFun (fun (i : Fin d) ω (u : ℝ≥0) ↦ B i u ω) P := by
      have heq : (fun (i : Fin d) ω (u : ℝ≥0) ↦ B i u ω) =
          fun i ω u ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i := by
        ext i ω u; rfl
      rw [heq]
      refine hW.coord_indep.comp (fun _ f u ↦ f (s' + u) - f s') fun _ ↦ ?_
      exact Measurable.of_eval fun u ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hmap : ∀ _ : Fin d, Measurable (fun g : ℝ≥0 → ℝ ↦
        g u' - ((u' : ℝ) / (h' : ℝ)) * g h') := fun _ ↦
      (measurable_pi_apply u').sub (measurable_const.mul (measurable_pi_apply h'))
    have h1 := hB_ind.comp _ hmap
    refine h1.congr fun i ↦ ae_of_all P fun ω ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← brownianBridge_of_le hh' hu' (B i) ω, hcoord_eq i ω]
  have hcoord_law : ∀ i : Fin d,
      HasLaw (fun ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) s t r i)
        (gaussianReal 0 vB) P := fun i ↦ by
    convert (hasLaw_brownianBridge_of_le (hB i) hh' hu').congr
      (ae_of_all P fun ω ↦ hcoord_eq i ω) using 1
    congr 1
  rw [← hvB]
  exact hasLaw_multivariateGaussian_of_coord_iIndep hcoord_meas hcoord_ind hcoord_law

/-- **Brownian bridge `L_p` scaling bound (`thm:bm_scaling`)**: `L_p` bound on `B_{s, r}` for
`p ∈ {2, 4, 8}`. -/
theorem lpNorm_brownianBridge_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P) {s t r : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (hrs : s ≤ r) (hrt : r ≤ t) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    lpNorm P p (fun ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) s t r -
        brownianBridgePiecewise (fun τ ↦ W τ ω) s t s) ≤
      constC d p * √(d : ℝ) * √(r - s) := by
  simp_rw [brownianBridgePiecewise_sub_left]
  have hvar_nn : 0 ≤ (r - s) * (1 - (r - s) / (t - s)) :=
    mul_nonneg (sub_nonneg.mpr hrs)
      (sub_nonneg.mpr (div_le_one_of_le₀ (sub_le_sub_right hrt s) (sub_pos.mpr hst).le))
  have h := lpNorm_multivariateGaussian_scale hvar_nn
    (hasLaw_brownianBridgePiecewise hW hs hst hrs hrt) hp
  rw [h]
  have hle : (r - s) * (1 - (r - s) / (t - s)) ≤ r - s := by
    have h1 : 1 - (r - s) / (t - s) ≤ 1 := by
      have : 0 ≤ (r - s) / (t - s) := div_nonneg (sub_nonneg.mpr hrs) (sub_pos.mpr hst).le
      linarith
    calc (r - s) * (1 - (r - s) / (t - s))
        ≤ (r - s) * 1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hrs)
      _ = r - s := mul_one _
  have hsq : √((r - s) * (1 - (r - s) / (t - s))) ≤ √(r - s) := Real.sqrt_le_sqrt hle
  have hnonneg : 0 ≤ constC d p * √(d : ℝ) := mul_nonneg (constC_nonneg d p) (Real.sqrt_nonneg _)
  calc √((r - s) * (1 - (r - s) / (t - s))) * constC d p * √(d : ℝ)
      = (constC d p * √(d : ℝ)) * √((r - s) * (1 - (r - s) / (t - s))) := by ring
    _ ≤ (constC d p * √(d : ℝ)) * √(r - s) := mul_le_mul_of_nonneg_left hsq hnonneg
    _ = constC d p * √(d : ℝ) * √(r - s) := by ring

/-- **Shifted Brownian bridge `L_p` scaling bound (`thm:bm_scaling`)**: `L_p` bound on
`\widetilde{B}_{s, r}` for `p ∈ {2, 4, 8}`. -/
theorem lpNorm_shiftedBrownianBridge_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc d} (hW : IsStandardBrownianVec W P) {s t r : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (hrs : s ≤ r) (hrt : r ≤ t) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    lpNorm P p (fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) s t r -
        shiftedBrownianBridge (fun τ ↦ W τ ω) s t s) ≤
      constCB d p * √(d : ℝ) * √(r - s) := by
  have hP := hW.isProbabilityMeasure
  simp_rw [shiftedBrownianBridge_sub_left, shiftedBrownianBridge_def]
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_pos : (0 : ℝ) < p := by linarith
  have hB_law := hasLaw_brownianBridgePiecewise hW hs hst hrs hrt
  have hB_mem : MemLp (fun ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) s t r)
      (ENNReal.ofReal p) P :=
    hB_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  obtain ⟨_, _, hK_law, _⟩ := hk_st_laws_and_indep hW hs hst.le
  have hK_mem : MemLp (fun ω ↦ ((12 : ℝ) * ((r - s) / (t - s))) •
      brownianK (fun τ ↦ W τ ω) s t) (ENNReal.ofReal p) P :=
    (hK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)).const_smul
      ((12 : ℝ) * ((r - s) / (t - s)))
  have htri := lpNorm_add_le hp_ge hB_mem hK_mem
  have hB_le := lpNorm_brownianBridge_le hW hs hst hrs hrt hp
  simp_rw [brownianBridgePiecewise_sub_left] at hB_le
  have hK_norm : lpNorm P p (fun ω ↦ ((12 : ℝ) * ((r - s) / (t - s))) •
      brownianK (fun τ ↦ W τ ω) s t) ≤ (√5 / 5) * constC d p * √(d : ℝ) * √(r - s) := by
    rw [lpNorm_smul P hp_pos,
      lpNorm_multivariateGaussian_scale (by positivity) hK_law hp]
    have hrs0 : 0 ≤ r - s := sub_nonneg.mpr hrs
    have hts0 : 0 < t - s := sub_pos.mpr hst
    have habs : |(12 : ℝ) * ((r - s) / (t - s))| = 12 * ((r - s) / (t - s)) :=
      abs_of_nonneg (by positivity)
    have hsq720 : √((t - s) / 720) = (1 / (12 * √5)) * √(t - s) := by
      rw [Real.sqrt_div hts0.le 720]
      have h720 : √(720 : ℝ) = 12 * √5 := by
        rw [show (720 : ℝ) = 12 ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      rw [h720]; ring
    have hdiv_le : ((r - s) / (t - s)) * √(t - s) ≤ √(r - s) := by
      have hle1 : (r - s) / (t - s) ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hrt s) hts0.le
      have hsq_le : √((r - s) / (t - s)) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hle1
      have hratio : (r - s) / (t - s) * √(t - s) = √((r - s) / (t - s)) * √(r - s) := by
        rw [Real.sqrt_div hrs0]
        field_simp [Real.sqrt_ne_zero'.mpr hts0]
        rw [Real.sq_sqrt hrs0, Real.sq_sqrt hts0.le]
        ring
      rw [hratio]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hsq_le
    rw [habs, hsq720]
    have hfac : 12 * ((r - s) / (t - s)) * (1 / (12 * √5) * √(t - s) * constC d p * √(d : ℝ)) =
        (1 / √5) * (((r - s) / (t - s)) * √(t - s)) * (constC d p * √(d : ℝ)) := by
      field_simp
    rw [hfac]
    have h15 : (1 : ℝ) / √5 = √5 / 5 := by
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    rw [h15]
    calc (√5 / 5) * (((r - s) / (t - s)) * √(t - s)) * (constC d p * √(d : ℝ))
        ≤ (√5 / 5) * √(r - s) * (constC d p * √(d : ℝ)) := by
          gcongr
          exact mul_nonneg (constC_nonneg d p) (Real.sqrt_nonneg _)
      _ = (√5 / 5) * constC d p * √(d : ℝ) * √(r - s) := by ring
  calc lpNorm P p (fun ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) s t r +
          ((12 : ℝ) * ((r - s) / (t - s))) • brownianK (fun τ ↦ W τ ω) s t)
      ≤ lpNorm P p (fun ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) s t r) +
          lpNorm P p (fun ω ↦ ((12 : ℝ) * ((r - s) / (t - s))) •
            brownianK (fun τ ↦ W τ ω) s t) := htri
    _ ≤ constC d p * √(d : ℝ) * √(r - s) +
          (√5 / 5) * constC d p * √(d : ℝ) * √(r - s) := add_le_add hB_le hK_norm
    _ = constCB d p * √(d : ℝ) * √(r - s) := by rw [constCB_def]; ring

private lemma hasDerivAt_sub_pow' (s : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ (x - s) ^ n) ((n : ℝ) * (r - s) ^ (n - 1)) r := by
  simpa using HasDerivAt.fun_pow (HasDerivAt.sub_const s (hasDerivAt_id r)) n

/-- **Iterated integral of the shifted Brownian bridge (`thm:bm_integrals`)**: For a continuous
path `W` on `[s, t]` (`s ≤ t`), `(1 / 2) * (t - s) ^ 2 • (H_{s,t} + 6 K_{s,t})` equals
`∫ r₁ in s..t, ∫ r₂ in s..r₁, \widetilde{B}_{s, r₂}`. -/
theorem iteratedIntegral_shiftedBrownianBridge_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {W : ℝ → E} {s t : ℝ} (hst : s ≤ t)
    (hW : ContinuousOn W (Icc s t)) :
    ((1 / 2 : ℝ) * (t - s) ^ 2) • (brownianH W s t + (6 : ℝ) • brownianK W s t) =
      ∫ r₁ in s..t, ∫ r₂ in s..r₁,
        (shiftedBrownianBridge W s t r₂ - shiftedBrownianBridge W s t s) := by
  simp_rw [shiftedBrownianBridge_sub_left]
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hsub_cont : ContinuousOn (fun r ↦ W r - W s) (Icc s t) := hW.fun_sub continuousOn_const
  have hlin_int : ∀ r₁ ∈ uIcc s t,
      ∫ r₂ in s..r₁, (((r₂ - s) / (t - s)) • (W t - W s)) =
        ((r₁ - s) ^ 2 / (2 * (t - s))) • (W t - W s) := fun r₁ _ ↦ by
    rw [intervalIntegral.integral_smul_const]
    have hd : ∀ r₂ ∈ uIcc s r₁,
        HasDerivAt (fun x ↦ (x - s) ^ 2 / (2 * (t - s))) ((r₂ - s) / (t - s)) r₂ :=
      fun r₂ _ ↦ by
        convert HasDerivAt.const_mul (1 / (2 * (t - s))) (hasDerivAt_sub_pow' s 2 r₂) using 1
        · field_simp [hne]
        · field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) s r₁)]
    simp only [sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
  have hK_int : ∀ r₁ ∈ uIcc s t,
      ∫ r₂ in s..r₁, (((12 : ℝ) * ((r₂ - s) / (t - s))) • brownianK W s t) =
        ((6 : ℝ) * ((r₁ - s) ^ 2 / (t - s))) • brownianK W s t := fun r₁ _ ↦ by
    rw [intervalIntegral.integral_smul_const]
    have hd : ∀ r₂ ∈ uIcc s r₁,
        HasDerivAt (fun x ↦ 6 * ((x - s) ^ 2 / (t - s))) (12 * ((r₂ - s) / (t - s))) r₂ :=
      fun r₂ _ ↦ by
        convert HasDerivAt.const_mul (6 / (t - s)) (hasDerivAt_sub_pow' s 2 r₂) using 1
        · field_simp [hne]
        · field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) s r₁)]
    simp only [sub_self, zero_pow two_ne_zero, zero_div, mul_zero, sub_zero]
  have hinner : ∀ r₁ ∈ uIcc s t,
      ∫ r₂ in s..r₁, shiftedBrownianBridge W s t r₂ =
        (∫ r₂ in s..r₁, (W r₂ - W s)) -
          ((r₁ - s) ^ 2 / (2 * (t - s))) • (W t - W s) +
          ((6 : ℝ) * ((r₁ - s) ^ 2 / (t - s))) • brownianK W s t := by
    intro r₁ hr₁
    rw [uIcc_of_le hlt.le] at hr₁
    have hW_int : IntervalIntegrable (fun r₂ ↦ W r₂ - W s) volume s r₁ :=
      (hsub_cont.mono (Icc_subset_Icc_right hr₁.2)).intervalIntegrable_of_Icc hr₁.1
    have hL_int : IntervalIntegrable (fun r₂ ↦ ((r₂ - s) / (t - s)) • (W t - W s)) volume s r₁ :=
      (Continuous.intervalIntegrable (by fun_prop) s r₁)
    have hK_int' : IntervalIntegrable
        (fun r₂ ↦ ((12 : ℝ) * ((r₂ - s) / (t - s))) • brownianK W s t) volume s r₁ :=
      (Continuous.intervalIntegrable (by fun_prop) s r₁)
    have hpt : shiftedBrownianBridge W s t = fun r₂ ↦
        ((W r₂ - W s) - ((r₂ - s) / (t - s)) • (W t - W s)) +
          ((12 : ℝ) * ((r₂ - s) / (t - s))) • brownianK W s t := by
      ext r₂; simp [shiftedBrownianBridge, brownianBridgePiecewise]; abel
    rw [hpt, intervalIntegral.integral_add (hW_int.sub hL_int) hK_int',
      intervalIntegral.integral_sub hW_int hL_int,
      hlin_int r₁ ((uIcc_of_le hlt.le).symm ▸ hr₁),
      hK_int r₁ ((uIcc_of_le hlt.le).symm ▸ hr₁)]
  rw [intervalIntegral.integral_congr hinner]
  have hW_outer : IntervalIntegrable (fun r₁ ↦ ∫ r₂ in s..r₁, (W r₂ - W s)) volume s t := by
    have hcont : ContinuousOn (fun r₁ ↦ ∫ r₂ in s..r₁, (W r₂ - W s)) (Icc s t) := by
      let G : ℝ → E := fun r₁ ↦ ∫ r₂ in s..r₁, (W (projIcc s t hlt.le r₂) - W s)
      have hcG : Continuous G := by
        have hg : Continuous (fun r ↦ W (projIcc s t hlt.le r) - W s) :=
          (hsub_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
            fun r ↦ (projIcc s t hlt.le r).2)
        exact continuous_iff_continuousAt.mpr fun r₁ ↦
          (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
            (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).continuousAt
      refine hcG.continuousOn.congr fun r₁ hr₁ ↦ intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      simp [projIcc_of_mem hlt.le ⟨hr₂.1, hr₂.2.trans hr₁.2⟩]
    exact hcont.intervalIntegrable_of_Icc hlt.le
  have hL_outer : IntervalIntegrable
      (fun r₁ ↦ ((r₁ - s) ^ 2 / (2 * (t - s))) • (W t - W s)) volume s t :=
    Continuous.intervalIntegrable (by fun_prop) s t
  have hK_outer : IntervalIntegrable
      (fun r₁ ↦ ((6 : ℝ) * ((r₁ - s) ^ 2 / (t - s))) • brownianK W s t) volume s t :=
    Continuous.intervalIntegrable (by fun_prop) s t
  rw [intervalIntegral.integral_add (hW_outer.sub hL_outer) hK_outer,
    intervalIntegral.integral_sub hW_outer hL_outer,
    iteratedIntegral_brownian_eq hlt.le hW,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  have h1 : ∫ r₁ in s..t, (r₁ - s) ^ 2 / (2 * (t - s)) = (1 / 6 : ℝ) * (t - s) ^ 2 := by
    have hd : ∀ r₁ ∈ uIcc s t,
        HasDerivAt (fun x ↦ (x - s) ^ 3 / (6 * (t - s))) ((r₁ - s) ^ 2 / (2 * (t - s))) r₁ :=
      fun r₁ _ ↦ by
        convert HasDerivAt.const_mul (1 / (6 * (t - s))) (hasDerivAt_sub_pow' s 3 r₁) using 1
        · field_simp [hne]
        · field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) s t)]
    field_simp [hne]; ring
  have h2 : ∫ r₁ in s..t, (6 : ℝ) * ((r₁ - s) ^ 2 / (t - s)) = (2 : ℝ) * (t - s) ^ 2 := by
    have hd : ∀ r₁ ∈ uIcc s t,
        HasDerivAt (fun x ↦ 2 * ((x - s) ^ 3 / (t - s))) (6 * ((r₁ - s) ^ 2 / (t - s))) r₁ :=
      fun r₁ _ ↦ by
        convert HasDerivAt.const_mul (2 / (t - s)) (hasDerivAt_sub_pow' s 3 r₁) using 1
        · field_simp [hne]
        · field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) s t)]
    field_simp [hne]; ring
  rw [h1, h2]
  module

end BrownianScalingAndIntegrals

end Papers.arxiv_2101_03446
