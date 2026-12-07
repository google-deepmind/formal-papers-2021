module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447v1, https://arxiv.org/abs/2111.09447. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2111_09447.Basic
public import Papers.arxiv_2111_09447.Smoothness
public import Papers.arxiv_2111_09447.SURE
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2111_09447.GaussianApprox
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Independence.CondExp

/-!
# Noiseless Limit of Infinite-Bootstrap Coupled Bootstrap and Breiman–Ye Estimators

Infinite-bootstrap coupled bootstrap (`cbInfEstimator`) and Breiman–Ye (`byInfEstimator`) risk
estimators, conditional-expectation bridges from finite-`B` estimators, Gaussian-convolution
representation of `cbSteinTerm`, almost-sure convergence as $\alpha \to 0^+$ to `sureEstimator`,
and nonsmooth convergence of `cbTrainTerm` under `MemLp g 2`, formalized under standard Lean
axioms.

## Main declarations

- `cbSteinTerm`, `cbTrainTerm`, `cbInfEstimator`, `byInfEstimator`
- `cbInfEstimator_eq_expanded`, `condExpGiven_cbEstimator_ae_eq`, `condExpGiven_byEstimator_ae_eq`,
  `cbSteinTerm_eq_two_mul_sq_sum_conv`, `ae_tendsto_cbTrainTerm_of_memLp_two`
- `ae_tendsto_cbInfEstimator_sureEstimator`, `ae_tendsto_cbInfEstimator_sureEstimator_comp`,
  `ae_tendsto_cbInfEstimator_sureEstimator_trace`, `integral_sureEstimator_eq_risk_of_elevated`,
  `ae_tendsto_byInfEstimator_sureEstimator`, `ae_tendsto_byInfEstimator_sureEstimator_trace`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Section 3 &
  Appendix C.1 (`\label{sec:noiseless_limit}`, `\eqref{eq:cb_risk_inf}`,
  `\eqref{eq:cb_risk_inf_expanded}`, `\eqref{eq:cb_noiseless}`,
  `\eqref{eq:by_risk_inf_expanded}`).

## Formalization Notes

- In `arXiv:2111.09447v3` Section 3 (`\eqref{eq:cb_noiseless}`, line 774), the middle expression
  `\|Y - g(Y)\|_2^2 + 2\sigma^2 (\nabla \cdot g)(Y)` omits the additive term `- n\sigma^2`
  present in both `\lim_{\alpha \to 0^+} \mathrm{CB}_\alpha^\infty(g)`
  (`\eqref{eq:cb_risk_inf}`) and `\mathrm{SURE}(g)` (`\eqref{eq:sure}`); see
  `sureEstimator_ne_without_const` in `SURE.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set TopologicalSpace WithLp Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Distributions

namespace Papers.arxiv_2111_09447

/-! ### 4. Infinite-bootstrap estimators, conditional-expectation bridges, and noiseless limits -/

section NoiselessLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n B : ℕ}

/-- Stein divergence-approximation term
$\frac{2}{\sqrt{\alpha}} \mathbb{E}_\omega \langle \omega, g(y + \sqrt{\alpha}\omega) \rangle$
appearing in the expanded infinite-bootstrap CB and BY estimators. -/
def cbSteinTerm (σ α : ℝ) (g : Euc n → Euc n) (y : Euc n) : ℝ :=
  (2 / Real.sqrt α) * ∫ z, ⟪z, g (y + Real.sqrt α • z)⟫ ∂normalMeansLaw 0 σ
theorem cbSteinTerm_def (σ α : ℝ) (g : Euc n → Euc n) : cbSteinTerm σ α g =
    fun y ↦ (2 / Real.sqrt α) * ∫ z, ⟪z, g (y + Real.sqrt α • z)⟫ ∂normalMeansLaw 0 σ := by rfl
@[simp, grind =] theorem cbSteinTerm_apply (σ α : ℝ) (g : Euc n → Euc n) (y : Euc n) :
    cbSteinTerm σ α g y =
      (2 / Real.sqrt α) * ∫ z, ⟪z, g (y + Real.sqrt α • z)⟫ ∂normalMeansLaw 0 σ := by rfl

/-- Bootstrap training-error term
$\mathbb{E}_\omega \|y - g(y + \sqrt{\alpha}\omega)\|_2^2$ in `cbInfEstimator`. -/
def cbTrainTerm (σ α : ℝ) (g : Euc n → Euc n) (y : Euc n) : ℝ :=
  ∫ z, ‖y - g (y + Real.sqrt α • z)‖ ^ 2 ∂normalMeansLaw 0 σ
theorem cbTrainTerm_def (σ α : ℝ) (g : Euc n → Euc n) : cbTrainTerm σ α g =
    fun y ↦ ∫ z, ‖y - g (y + Real.sqrt α • z)‖ ^ 2 ∂normalMeansLaw 0 σ := by rfl
@[simp, grind =] theorem cbTrainTerm_apply (σ α : ℝ) (g : Euc n → Euc n) (y : Euc n) :
    cbTrainTerm σ α g y = ∫ z, ‖y - g (y + Real.sqrt α • z)‖ ^ 2 ∂normalMeansLaw 0 σ := by rfl

/-- Infinite-bootstrap coupled bootstrap estimator $\mathrm{CB}_\alpha^\infty(g)(y) =
\mathbb{E}_\omega[\|y - \omega/\sqrt{\alpha} - g(y + \sqrt{\alpha}\omega)\|_2^2 -
\|\omega\|_2^2/\alpha] - n\sigma^2$. -/
def cbInfEstimator (σ α : ℝ) (g : Euc n → Euc n) (y : Euc n) : ℝ :=
  (∫ z, (‖y - (Real.sqrt α)⁻¹ • z - g (y + Real.sqrt α • z)‖ ^ 2 - ‖z‖ ^ 2 / α)
    ∂normalMeansLaw 0 σ) - (n : ℝ) * σ ^ 2
theorem cbInfEstimator_def (σ α : ℝ) (g : Euc n → Euc n) : cbInfEstimator σ α g =
    fun y ↦ (∫ z, (‖y - (Real.sqrt α)⁻¹ • z - g (y + Real.sqrt α • z)‖ ^ 2 - ‖z‖ ^ 2 / α)
      ∂normalMeansLaw 0 σ) - (n : ℝ) * σ ^ 2 := by rfl
@[simp, grind =] theorem cbInfEstimator_apply (σ α : ℝ) (g : Euc n → Euc n) (y : Euc n) :
    cbInfEstimator σ α g y =
      (∫ z, (‖y - (Real.sqrt α)⁻¹ • z - g (y + Real.sqrt α • z)‖ ^ 2 - ‖z‖ ^ 2 / α)
        ∂normalMeansLaw 0 σ) - (n : ℝ) * σ ^ 2 := by rfl

/-- Infinite-bootstrap Breiman–Ye estimator
$\mathrm{BY}_\alpha^\infty(g)(y) = \|y - g(y)\|_2^2 + \mathrm{cbSteinTerm}\,\sigma\,\alpha\,g\,y -
n\sigma^2$. -/
def byInfEstimator (σ α : ℝ) (g : Euc n → Euc n) (y : Euc n) : ℝ :=
  ‖y - g y‖ ^ 2 + cbSteinTerm σ α g y - (n : ℝ) * σ ^ 2
theorem byInfEstimator_def (σ α : ℝ) (g : Euc n → Euc n) : byInfEstimator σ α g =
    fun y ↦ ‖y - g y‖ ^ 2 + cbSteinTerm σ α g y - (n : ℝ) * σ ^ 2 := by rfl
@[simp, grind =] theorem byInfEstimator_apply (σ α : ℝ) (g : Euc n → Euc n) (y : Euc n) :
    byInfEstimator σ α g y = ‖y - g y‖ ^ 2 + cbSteinTerm σ α g y - (n : ℝ) * σ ^ 2 := by rfl

private lemma memLp_coord {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {f : Ω' → Euc n} (hf : MemLp f 2 μ) (i : Fin n) : MemLp (fun u ↦ f u i) 2 μ := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf

private lemma memLp_elevated_to_normalMeans (θ y : Euc n) (σ : ℝ) {α β : ℝ}
    (hβ : -1 < β) (hα : 0 < α) (hlt : (Real.sqrt α * |σ|) ^ 2 < (1 + β) * σ ^ 2)
    {g : Euc n → Euc n} (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ β)) :
    MemLp g 2 (normalMeansLaw y (Real.sqrt α * |σ|)) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp only [abs_zero, mul_zero, normalMeansLaw_eq_dirac_zero]; exact memLp_dirac eNorm_lt_top
  have ht_pos : 0 < Real.sqrt α * |σ| := mul_pos (Real.sqrt_pos.mpr hα) (abs_pos.mpr hσ)
  exact (memLp_two_iff_integrable_sq_norm (hg_meas.aestronglyMeasurable.mono_ac
    (normalMeansLaw_eq_volume_withDensity y ht_pos.ne' ▸
      withDensity_absolutelyContinuous _ _))).mpr
    (integrable_normalMeansLaw_of_var_lt θ y hβ hlt hg.norm.integrable_sq)

private lemma memLp_shift_of_elevated (θ y : Euc n) (σ : ℝ) {α β : ℝ} (hβ : -1 < β)
    (hα : 0 < α) (hlt : (Real.sqrt α * |σ|) ^ 2 < (1 + β) * σ ^ 2) {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ β)) :
    MemLp (fun z : Euc n ↦ g (y + Real.sqrt α • z)) 2 (normalMeansLaw 0 σ) :=
  (hasLaw_add_sqrt_smul_normalMeans y σ hα).memLp_fun_comp
    (memLp_elevated_to_normalMeans θ y σ hβ hα hlt hg_meas hg)

private lemma var_lt_of_le {σ α β : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (hαβ : α ≤ β) :
    (Real.sqrt α * |σ|) ^ 2 < (1 + β) * σ ^ 2 := by
  rw [mul_pow, Real.sq_sqrt hα.le, sq_abs]
  nlinarith [sq_pos_of_ne_zero hσ, show α < 1 + β by linarith]

/-- Expanded representation of `cbInfEstimator` (`\eqref{eq:cb_risk_inf_expanded}`): for `0 < α`,
measurable `g`, and `z ↦ g (y + √α • z)` in `L²(normalMeansLaw 0 σ)`,
`cbInfEstimator σ α g y = cbTrainTerm σ α g y + cbSteinTerm σ α g y - n * σ ^ 2`. -/
theorem cbInfEstimator_eq_expanded (σ : ℝ) {α : ℝ} (hα : 0 < α) {g : Euc n → Euc n} {y : Euc n}
    (hg_meas : Measurable g)
    (hg_y : MemLp (fun z : Euc n ↦ g (y + Real.sqrt α • z)) 2 (normalMeansLaw 0 σ)) :
    cbInfEstimator σ α g y = cbTrainTerm σ α g y + cbSteinTerm σ α g y - (n : ℝ) * σ ^ 2 := by
  let gz : Euc n → Euc n := fun z ↦ g (y + Real.sqrt α • z)
  have hsq_α : (Real.sqrt α)⁻¹ ^ 2 = α⁻¹ := by rw [inv_pow, Real.sq_sqrt hα.le]
  have hz_L2 : MemLp (fun z : Euc n ↦ z) 2 (normalMeansLaw 0 σ) := IsGaussian.memLp_two_id
  have h1_L2 : MemLp (fun z : Euc n ↦ y - gz z) 2 (normalMeansLaw 0 σ) := (memLp_const y).sub hg_y
  have hz_sc_L2 : MemLp (fun z : Euc n ↦ (Real.sqrt α)⁻¹ • z) 2 (normalMeansLaw 0 σ) :=
    hz_L2.const_smul (Real.sqrt α)⁻¹
  have hy_in : Integrable (fun z : Euc n ↦ ⟪(Real.sqrt α)⁻¹ • z, y⟫) (normalMeansLaw 0 σ) :=
    ((innerSL ℝ y).integrable_comp (hz_sc_L2.integrable one_le_two)).congr
      (.of_forall fun z ↦ (innerSL_apply_apply (𝕜 := ℝ) y _).trans (real_inner_comm _ y))
  have hy_in0 : ∫ z : Euc n, ⟪(Real.sqrt α)⁻¹ • z, y⟫ ∂normalMeansLaw 0 σ = 0 := by
    rw [show (fun z : Euc n ↦ ⟪(Real.sqrt α)⁻¹ • z, y⟫) =
        fun z ↦ innerSL ℝ y ((Real.sqrt α)⁻¹ • z) from funext fun z ↦
      (real_inner_comm y _).trans (innerSL_apply_apply (𝕜 := ℝ) y _).symm,
      (innerSL ℝ y).integral_comp_comm (hz_sc_L2.integrable one_le_two), integral_smul,
      normalMeansLaw_def, integral_id_multivariateGaussian, smul_zero, map_zero]
  have hgz_in : Integrable (fun z : Euc n ↦ ⟪z, gz z⟫) (normalMeansLaw 0 σ) :=
    (hz_L2.norm.integrable_mul hg_y.norm).mono' (hz_L2.aestronglyMeasurable.inner
      (hg_meas.comp (measurable_const.add (measurable_const_smul _))).aestronglyMeasurable)
      (.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm z (gz z)))
  have hgz_sc : Integrable (fun z : Euc n ↦ ⟪(Real.sqrt α)⁻¹ • z, gz z⟫) (normalMeansLaw 0 σ) :=
    (hgz_in.const_mul (Real.sqrt α)⁻¹).congr
      (.of_forall fun _ ↦ by simp only [inner_smul_left, starRingEnd_apply, star_trivial])
  have h_in2 : Integrable (fun z : Euc n ↦ 2 * ⟪(Real.sqrt α)⁻¹ • z, y - gz z⟫)
      (normalMeansLaw 0 σ) :=
    ((hy_in.sub hgz_sc).const_mul 2).congr (.of_forall fun _ ↦ by simp [inner_sub_right])
  have hpt (z : Euc n) : ‖y - (Real.sqrt α)⁻¹ • z - gz z‖ ^ 2 - ‖z‖ ^ 2 / α =
      ‖y - gz z‖ ^ 2 - 2 * ⟪(Real.sqrt α)⁻¹ • z, y - gz z⟫ := by
    rw [sub_right_comm, norm_sub_sq_real, real_inner_comm (y - gz z), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg α)), mul_pow, hsq_α, inv_mul_eq_div]; ring
  have hint_in2 : ∫ z : Euc n, 2 * ⟪(Real.sqrt α)⁻¹ • z, y - gz z⟫ ∂normalMeansLaw 0 σ =
      -cbSteinTerm σ α g y := by
    have hy_mul : Integrable (fun z : Euc n ↦ (Real.sqrt α)⁻¹ * ⟪z, y⟫) (normalMeansLaw 0 σ) :=
      hy_in.congr
        (.of_forall fun _ ↦ by simp only [inner_smul_left, starRingEnd_apply, star_trivial])
    have hgz_mul :
        Integrable (fun z : Euc n ↦ (Real.sqrt α)⁻¹ * ⟪z, gz z⟫) (normalMeansLaw 0 σ) :=
      hgz_sc.congr
        (.of_forall fun _ ↦ by simp only [inner_smul_left, starRingEnd_apply, star_trivial])
    simp_rw [inner_sub_right, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [integral_const_mul, integral_sub hy_mul hgz_mul,
      show ∫ z, (Real.sqrt α)⁻¹ * ⟪z, y⟫ ∂normalMeansLaw 0 σ = 0 by
        simpa [inner_smul_left] using hy_in0,
      zero_sub, integral_const_mul, cbSteinTerm_apply]; ring
  rw [cbInfEstimator_apply, cbTrainTerm_apply, integral_congr_ae (.of_forall hpt),
    integral_sub h1_L2.norm.integrable_sq h_in2, hint_in2]; ring

private lemma condExp_finsetSum_ae_nl {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    {m : MeasurableSpace Ω} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun x ↦ ∑ i ∈ s, f i x | m] =ᵐ[P] fun x ↦ ∑ i ∈ s, P[f i | m] x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact EventuallyEq.of_eq condExp_zero
  | @insert a t hat ih =>
    have ht : ∀ i ∈ t, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x by
      ext x; simp [Finset.sum_insert hat]]
    filter_upwards [MeasureTheory.condExp_add (hf a (Finset.mem_insert_self a t))
      (integrable_finsetSum t ht) m, ih ht] with x h1 h2
    simp only [Pi.add_apply] at h1; simp [Finset.sum_insert hat, h1, h2]

private lemma ae_all_finset_nl {ι : Type*} (s : Finset ι) {p : ι → Ω → Prop}
    (hp : ∀ i ∈ s, ∀ᵐ x ∂P, p i x) : ∀ᵐ x ∂P, ∀ i ∈ s, p i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | @insert a t _ ih =>
    filter_upwards [hp a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with x ha ht i hi
    rcases Finset.mem_insert.mp hi with rfl | hm; exacts [ha, ht i hm]

/-- Conditional expectation bridge for the coupled bootstrap estimator:
`E[cbEstimator σ α Y ω g | Y] =ᵐ[P] cbInfEstimator σ α g ∘ Y`. -/
theorem condExpGiven_cbEstimator_ae_eq [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hB : 0 < B) (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ProbabilityTheory.condExpGiven Y (cbEstimator σ α Y ω g) P =ᵐ[P]
      fun x ↦ cbInfEstimator σ α g (Y x) := by
  let f : Fin B → Euc n × (Fin B → Euc n) → ℝ := fun b p ↦
    ‖p.1 - (Real.sqrt α)⁻¹ • p.2 b - g (p.1 + Real.sqrt α • p.2 b)‖ ^ 2 - ‖p.2 b‖ ^ 2 / α
  have hYω_b (b : Fin B) := hYω.comp measurable_id (measurable_pi_apply b)
  have hf_meas (b : Fin B) : Measurable (f b) := by
    have hpb : Measurable fun p : Euc n × (Fin B → Euc n) ↦ p.2 b :=
      (measurable_pi_apply b).comp measurable_snd
    exact (((measurable_fst.sub (hpb.const_smul (Real.sqrt α)⁻¹)).sub
      (hg_meas.comp (measurable_fst.add (hpb.const_smul (Real.sqrt α))))).norm.pow_const 2).sub
      ((hpb.norm.pow_const 2).div_const α)
  have hf_int (b : Fin B) : Integrable (fun x ↦ f b (Y x, fun c ↦ ω c x)) P :=
    (((integrable_cbEstimator_single_iff hα b hY (hω b) (hYω_b b) hg_meas).mpr hg).add
      (integrable_const ((n : ℝ) * σ ^ 2))).congr (.of_forall fun x ↦ by
        simp only [f, Pi.add_apply, coupledDraw_apply, bootstrapDraw_apply]; ring)
  have hW_map : P.map (fun x b ↦ ω b x) = Measure.pi fun _ : Fin B ↦ normalMeansLaw 0 σ := by
    rw [hω_indep.map_fun_eq_pi_map fun b ↦ (hω b).aemeasurable]
    congr 1; ext b : 1; exact (hω b).map_eq
  have hce (b : Fin B) :
      P[fun x ↦ f b (Y x, fun c ↦ ω c x) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun x ↦ ∫ z : Euc n, (‖Y x - (Real.sqrt α)⁻¹ • z - g (Y x + Real.sqrt α • z)‖ ^ 2 -
          ‖z‖ ^ 2 / α) ∂normalMeansLaw 0 σ := by
    have h1 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (m := MeasurableSpace.comap Y inferInstance) hY_meas.comap_le (comap_measurable Y)
      (Measurable.of_eval hω_meas) hYω.symm (hf_meas b).stronglyMeasurable (hf_int b)
    rw [hW_map] at h1; refine h1.trans (.of_forall fun x ↦ ?_)
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin B ↦ normalMeansLaw (n := n) 0 σ)
      b).hasLaw.integral_comp
      ((((measurable_const.sub (measurable_const_smul _)).sub (hg_meas.comp (measurable_const.add
        (measurable_const_smul _)))).norm.pow_const 2).sub
        ((continuous_norm.pow 2).measurable.div_const α)).aestronglyMeasurable
  have hcb_eq : cbEstimator σ α Y ω g =
      ((B : ℝ)⁻¹ • fun x ↦ ∑ b : Fin B, f b (Y x, fun c ↦ ω c x)) -
        fun _ ↦ (n : ℝ) * σ ^ 2 := by ext x; simp [f, cbEstimator_apply]
  rw [ProbabilityTheory.condExpGiven_def, hcb_eq]
  filter_upwards [MeasureTheory.condExp_sub
      ((integrable_finsetSum Finset.univ fun b _ ↦ hf_int b).smul (B : ℝ)⁻¹)
      (integrable_const ((n : ℝ) * σ ^ 2)) (MeasurableSpace.comap Y inferInstance),
    MeasureTheory.condExp_smul (B : ℝ)⁻¹ (fun x ↦ ∑ b : Fin B, f b (Y x, fun c ↦ ω c x))
      (MeasurableSpace.comap Y inferInstance),
    condExp_finsetSum_ae_nl (m := MeasurableSpace.comap Y inferInstance) Finset.univ
      fun b _ ↦ hf_int b,
    ae_all_finset_nl Finset.univ fun b _ ↦ hce b] with x hsub hsmul hsum hb
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul hsum ⊢
  rw [hsub, hsmul, MeasureTheory.condExp_const hY_meas.comap_le _, hsum,
    Finset.sum_congr rfl fun b hbm ↦ hb b hbm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    cbInfEstimator_apply, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hB.ne'), one_mul]

/-- Conditional expectation bridge for the Breiman–Ye estimator: for `2 ≤ B` and `0 < α`,
`E[byEstimator σ α Y ω g | Y] =ᵐ[P] byInfEstimator σ α g ∘ Y`. -/
theorem condExpGiven_byEstimator_ae_eq [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hB : 2 ≤ B) (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg_elev : MemLp g 2 (elevatedNormalLaw θ σ α))
    (hg_norm : MemLp g 2 (normalMeansLaw θ σ)) :
    ProbabilityTheory.condExpGiven Y (byEstimator σ α Y ω g) P =ᵐ[P]
      fun x ↦ byInfEstimator σ α g (Y x) := by
  have hYb (b : Fin B) :=
    hasLaw_bootstrapDraw hα.le b hY (hω b) (hYω.comp measurable_id (measurable_pi_apply b))
  have hcov_int (i : Fin n) : Integrable (bootstrapSampleCov α Y ω g i) P := by
    have hu (b : Fin B) := memLp_coord ((hYb b).memLp IsGaussian.memLp_two_id) i
    have hm := (memLp_finsetSum Finset.univ fun c _ ↦ hu c).const_mul (B : ℝ)⁻¹
    exact (integrable_finsetSum Finset.univ fun b _ ↦
      ((hu b).sub hm).integrable_mul (memLp_coord ((hYb b).memLp_fun_comp hg_elev) i)).const_mul _
  have htrain_int : Integrable (fun x ↦ ‖Y x - g (Y x)‖ ^ 2) P :=
    ((hY.memLp IsGaussian.memLp_two_id).sub (hY.memLp_fun_comp hg_norm)).norm.integrable_sq
  have htrain_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (fun x ↦ ‖Y x - g (Y x)‖ ^ 2) :=
    (((continuous_norm.pow 2).measurable.comp (measurable_id.sub hg_meas)).comp
      (comap_measurable Y)).stronglyMeasurable
  have hcov_id (y : Euc n) (i : Fin n)
      (hgi : Integrable (fun z ↦ g (y + Real.sqrt α • z) i ^ 2) (normalMeansLaw 0 σ)) :
      cov[fun z : Euc n ↦ y i + Real.sqrt α * z i,
          fun z ↦ g (y + Real.sqrt α • z) i; normalMeansLaw 0 σ] =
        Real.sqrt α * ∫ z : Euc n, z i * g (y + Real.sqrt α • z) i ∂normalMeansLaw 0 σ := by
    have hz_L2 : MemLp (fun z : Euc n ↦ z i) 2 (normalMeansLaw 0 σ) :=
      memLp_coord IsGaussian.memLp_two_id i
    have hgi_L2 : MemLp (fun z : Euc n ↦ g (y + Real.sqrt α • z) i) 2 (normalMeansLaw 0 σ) :=
      (memLp_two_iff_integrable_sq ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (hg_meas.comp (measurable_const.add (measurable_const_smul _)))).aestronglyMeasurable).mpr
        hgi
    have hz_mean : ∫ z : Euc n, Real.sqrt α * z i ∂normalMeansLaw 0 σ = 0 := by
      rw [integral_const_mul, normalMeansLaw_def,
        TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply, mul_zero]
    rw [covariance_const_add_left ((hz_L2.const_mul _).integrable one_le_two) (y i),
      covariance_eq_sub (hz_L2.const_mul _) hgi_L2, hz_mean, zero_mul, sub_zero,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_assoc _ _ _)
  have hby_eq : byEstimator σ α Y ω g = (fun x ↦ ‖Y x - g (Y x)‖ ^ 2) + ((2 / α) • fun x ↦
      ∑ i : Fin n, bootstrapSampleCov α Y ω g i x) - fun _ ↦ (n : ℝ) * σ ^ 2 := by
    ext x; simp [byEstimator_apply]
  have hpt_y (y : Euc n) : (2 / α) * (∑ i : Fin n, cov[fun z : Euc n ↦ y i + Real.sqrt α * z i,
      fun z ↦ g (y + Real.sqrt α • z) i; normalMeansLaw 0 σ]) = cbSteinTerm σ α g y := by
    have hy : MemLp (fun z : Euc n ↦ g (y + Real.sqrt α • z)) 2 (normalMeansLaw 0 σ) := by
      rcases eq_or_ne σ 0 with rfl | hσ
      · rw [normalMeansLaw_eq_dirac_zero]; exact memLp_dirac eNorm_lt_top
      · exact memLp_shift_of_elevated θ y σ (by linarith) hα (var_lt_of_le hσ hα le_rfl)
          hg_meas hg_elev
    have hint_i (i : Fin n) :
        Integrable (fun z : Euc n ↦ z i * g (y + Real.sqrt α • z) i) (normalMeansLaw 0 σ) :=
      (memLp_coord (n := n) IsGaussian.memLp_two_id (μ := normalMeansLaw 0 σ) i).integrable_mul
        (memLp_coord hy i)
    rw [Finset.sum_congr rfl fun i _ ↦ hcov_id y i (memLp_coord hy i).integrable_sq,
      ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hint_i i,
      cbSteinTerm_apply, show ∫ z : Euc n, ∑ i : Fin n, z i * g (y + Real.sqrt α • z) i
        ∂normalMeansLaw 0 σ = ∫ z : Euc n, ⟪z, g (y + Real.sqrt α • z)⟫ ∂normalMeansLaw 0 σ from
        integral_congr_ae (.of_forall fun z ↦ by
          simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _),
      ← mul_assoc, show (2 / α) * Real.sqrt α = 2 / Real.sqrt α by
        field_simp [(Real.sqrt_ne_zero'.mpr hα)]; rw [Real.sq_sqrt hα.le]]
  rw [ProbabilityTheory.condExpGiven_def, hby_eq]
  filter_upwards [MeasureTheory.condExp_sub
      (htrain_int.add ((integrable_finsetSum Finset.univ fun i _ ↦ hcov_int i).smul (2 / α)))
      (integrable_const ((n : ℝ) * σ ^ 2)) (MeasurableSpace.comap Y inferInstance),
    MeasureTheory.condExp_add htrain_int
      ((integrable_finsetSum Finset.univ fun i _ ↦ hcov_int i).smul (2 / α))
      (MeasurableSpace.comap Y inferInstance),
    MeasureTheory.condExp_smul (2 / α) (fun x ↦ ∑ i : Fin n, bootstrapSampleCov α Y ω g i x)
      (MeasurableSpace.comap Y inferInstance),
    condExp_finsetSum_ae_nl (m := MeasurableSpace.comap Y inferInstance) Finset.univ
      fun i _ ↦ hcov_int i,
    ae_all_finset_nl Finset.univ fun i _ ↦
      condExp_bootstrapSampleCov_ae_eq hB hα.le hY_meas hω_meas hY hω hYω hω_indep
        hg_meas hg_elev i] with x hsub hadd hsmul hsum hcov
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsub hadd hsmul hsum ⊢
  rw [hsub, hadd, MeasureTheory.condExp_of_stronglyMeasurable hY_meas.comap_le htrain_sm htrain_int,
    MeasureTheory.condExp_const hY_meas.comap_le _, hsmul, hsum,
    Finset.sum_congr rfl fun i hi ↦ hcov i hi, hpt_y (Y x), byInfEstimator_apply]

/-- Gaussian-convolution representation of `cbSteinTerm` (Appendix C.1): under diagonal weak
differentiability `HasDiagWeakPartials g dgDiag`, `0 < α ≤ β`, and elevated moments at level `β`,
`cbSteinTerm σ α g y = 2 * σ ^ 2 * ∑ i, ∫ z, dgDiag i (y + √α • z) ∂normalMeansLaw 0 σ`
for all `y : Euc n` (hence a.e. under `volume` and `normalMeansLaw θ σ`). -/
theorem cbSteinTerm_eq_two_mul_sq_sum_conv {n : ℕ} (θ : Euc n) (σ : ℝ) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ}
    (hg_weak : HasDiagWeakPartials g dgDiag) (hg : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hdg : ∀ i, Integrable (dgDiag i) (elevatedNormalLaw θ σ β)) (y : Euc n) :
    cbSteinTerm σ α g y =
      2 * σ ^ 2 * ∑ i : Fin n, ∫ z, dgDiag i (y + Real.sqrt α • z) ∂normalMeansLaw 0 σ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [cbSteinTerm_apply, normalMeansLaw_eq_dirac_zero]
  have hlt := var_lt_of_le hσ hα hαβ; have hβ : 0 < β := hα.trans_le hαβ
  have ht_pos : 0 < Real.sqrt α * |σ| := mul_pos (Real.sqrt_pos.mpr hα) (abs_pos.mpr hσ)
  have hg_y_L2 : MemLp g 2 (normalMeansLaw y (Real.sqrt α * |σ|)) :=
    (memLp_two_iff_integrable_sq_norm ((hg.aestronglyMeasurable.mono_ac
      (volume_absolutelyContinuous_elevatedNormalLaw θ hσ (by linarith))).mono_ac
      (normalMeansLaw_eq_volume_withDensity y ht_pos.ne' ▸
        withDensity_absolutelyContinuous _ _))).mpr
      (integrable_normalMeansLaw_of_var_lt θ y (by linarith) hlt hg.norm.integrable_sq)
  have hlaw := hasLaw_add_sqrt_smul_normalMeans y σ hα
  have hcoord_L2 (i : Fin n) := memLp_coord hg_y_L2 i
  have hdg_y (i : Fin n) := integrable_normalMeansLaw_of_var_lt θ y (by linarith) hlt (hdg i)
  have hsub_y_int (i : Fin n) : Integrable (fun u : Euc n ↦ (u i - y i) * g u i)
      (normalMeansLaw y (Real.sqrt α * |σ|)) :=
    ((memLp_coord IsGaussian.memLp_two_id i).sub (memLp_const (y i))).integrable_mul (hcoord_L2 i)
  have hcoord_z_int (i : Fin n) :
      Integrable (fun z : Euc n ↦ z i * g (y + Real.sqrt α • z) i) (normalMeansLaw 0 σ) :=
    (memLp_coord (n := n) IsGaussian.memLp_two_id (μ := normalMeansLaw 0 σ) i).integrable_mul
      (hlaw.memLp_fun_comp (hcoord_L2 i))
  have hsqrt_ne : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  have hcoord_eq (i : Fin n) : ∫ z : Euc n, z i * g (y + Real.sqrt α • z) i ∂normalMeansLaw 0 σ =
      Real.sqrt α * σ ^ 2 * ∫ z : Euc n, dgDiag i (y + Real.sqrt α • z) ∂normalMeansLaw 0 σ := by
    have h1 : ∫ z : Euc n, z i * g (y + Real.sqrt α • z) i ∂normalMeansLaw 0 σ =
        (Real.sqrt α)⁻¹ * ∫ u : Euc n, (u i - y i) * g u i
          ∂normalMeansLaw y (Real.sqrt α * |σ|) := by
      rw [show (fun z : Euc n ↦ z i * g (y + Real.sqrt α • z) i) =
          fun z ↦ (Real.sqrt α)⁻¹ * ((fun u ↦ (u i - y i) * g u i) (y + Real.sqrt α • z)) by
        ext z; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hsqrt_ne]; ring,
        integral_const_mul, ← hlaw.integral_comp (hsub_y_int i).aestronglyMeasurable]; rfl
    have h2 : ∫ u : Euc n, (u i - y i) * g u i ∂normalMeansLaw y (Real.sqrt α * |σ|) =
        (Real.sqrt α * |σ|) ^ 2 *
          ∫ u : Euc n, dgDiag i u ∂normalMeansLaw y (Real.sqrt α * |σ|) := by
      have hy_L2 : MemLp (fun u : Euc n ↦ u i) 2 (normalMeansLaw y (Real.sqrt α * |σ|)) := by
        simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
          (IsGaussian.memLp_two_id (μ := normalMeansLaw y (Real.sqrt α * |σ|)))
      have hy_sub : MemLp (fun u : Euc n ↦ u i - y i) 2 (normalMeansLaw y (Real.sqrt α * |σ|)) :=
        hy_L2.sub (memLp_const _)
      have hmean : ∫ u : Euc n, (u i - y i) ∂normalMeansLaw y (Real.sqrt α * |σ|) = 0 := by
        rw [integral_sub (hy_L2.integrable one_le_two) (integrable_const _),
          normalMeansLaw_def, TauCeti.Probability.integral_eval_multivariateGaussian,
          integral_const, probReal_univ, one_smul, sub_self]
      have hcov_eq := stein_formula_coord y (Real.sqrt α * |σ|) hg_weak hg_y_L2 (hdg_y i)
      rw [← covariance_add_const_left (hy_L2.integrable one_le_two) (-y i)] at hcov_eq
      change cov[fun u : Euc n ↦ u i - y i, fun u ↦ g u i;
        normalMeansLaw y (Real.sqrt α * |σ|)] = _ at hcov_eq
      rw [covariance_eq_sub hy_sub (hcoord_L2 i), hmean, zero_mul, sub_zero] at hcov_eq
      exact hcov_eq
    have h3 : ∫ u : Euc n, dgDiag i u ∂normalMeansLaw y (Real.sqrt α * |σ|) =
        ∫ z : Euc n, dgDiag i (y + Real.sqrt α • z) ∂normalMeansLaw 0 σ :=
      (hlaw.integral_comp (hdg_y i).aestronglyMeasurable).symm
    rw [h1, h2, h3, mul_pow, Real.sq_sqrt hα.le, sq_abs]
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt hα.le]
  rw [cbSteinTerm_apply]
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [show (∫ z : Euc n, ∑ i : Fin n, g (y + Real.sqrt α • z) i * z i ∂normalMeansLaw 0 σ) =
      ∑ i : Fin n, ∫ z : Euc n, z i * g (y + Real.sqrt α • z) i ∂normalMeansLaw 0 σ by
    rw [← integral_finsetSum _ fun i _ ↦ hcoord_z_int i]
    exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)]
  simp_rw [hcoord_eq, ← Finset.mul_sum]
  rw [← mul_assoc, show 2 / Real.sqrt α * (Real.sqrt α * σ ^ 2) = 2 * σ ^ 2 by
    field_simp [hsqrt_ne]]

private lemma integrable_shift_of_var_lt (θ y : Euc n) (σ : ℝ) {α β : ℝ} (hβ : -1 < β)
    (hα : 0 < α) (hlt : (Real.sqrt α * |σ|) ^ 2 < (1 + β) * σ ^ 2) {F : Euc n → ℝ}
    (hF : Integrable F (elevatedNormalLaw θ σ β)) :
    Integrable (fun z : Euc n ↦ F (y + Real.sqrt α • z)) (normalMeansLaw 0 σ) :=
  (hasLaw_add_sqrt_smul_normalMeans y σ hα).integrable_fun_comp
    (integrable_normalMeansLaw_of_var_lt θ y hβ hlt hF)

private lemma ae_tendsto_cbTrainTerm_of_elevated (θ : Euc n) (σ : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {g : Euc n → Euc n} (hg : MemLp g 2 (elevatedNormalLaw θ σ β)) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbTrainTerm σ α g y) (𝓝[>] 0) (𝓝 (‖y - g y‖ ^ 2)) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · refine .of_forall fun y ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α _
    simp [cbTrainTerm_apply, normalMeansLaw_eq_dirac_zero]
  have hnorm_sq := hg.norm.integrable_sq
  have hcoord (i : Fin n) := (memLp_coord hg i).integrable one_le_two
  filter_upwards [ae_tendsto_integral_add_sqrt_smul θ σ (by linarith) hnorm_sq,
    ae_all_finset_nl Finset.univ fun i _ ↦
      ae_tendsto_integral_add_sqrt_smul θ σ (by linarith) (hcoord i)] with y hnorm_lim hcoord_lim
  have hinner_lim :
      Tendsto (fun α : ℝ ↦ ∫ z : Euc n, ⟪y, g (y + Real.sqrt α • z)⟫ ∂normalMeansLaw 0 σ)
        (𝓝[>] 0) (𝓝 ⟪y, g y⟫) := by
    have hsum_lim :
        Tendsto (fun α : ℝ ↦ ∑ i : Fin n, y i * ∫ z : Euc n, g (y + Real.sqrt α • z) i
          ∂normalMeansLaw 0 σ) (𝓝[>] 0) (𝓝 (∑ i : Fin n, y i * g y i)) :=
      tendsto_finsetSum Finset.univ fun i hi ↦ tendsto_const_nhds.mul (hcoord_lim i hi)
    rw [show (∑ i : Fin n, y i * g y i) = ⟪y, g y⟫ by
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _] at hsum_lim
    refine hsum_lim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT (half_pos zero_lt_one)] with α hα_I
    have hlt : (Real.sqrt α * |σ|) ^ 2 < (1 + β) * σ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα_I.1.le, sq_abs]; nlinarith [sq_pos_of_ne_zero hσ, hα_I.2]
    have hcoord_z (i : Fin n) :=
      (integrable_shift_of_var_lt θ y σ (by linarith) hα_I.1 hlt (hcoord i)).const_mul (y i)
    simp_rw [← integral_const_mul, ← integral_finsetSum _ fun i _ ↦ hcoord_z i,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have hlim := ((tendsto_const_nhds (x := ‖y‖ ^ 2)).sub (hinner_lim.const_mul 2)).add hnorm_lim
  rw [show ‖y‖ ^ 2 - 2 * ⟪y, g y⟫ + ‖g y‖ ^ 2 = ‖y - g y‖ ^ 2 by rw [norm_sub_sq_real]] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT (half_pos zero_lt_one)] with α hα_I
  have hlt : (Real.sqrt α * |σ|) ^ 2 < (1 + β) * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα_I.1.le, sq_abs]; nlinarith [sq_pos_of_ne_zero hσ, hα_I.2]
  have hnorm_z := integrable_shift_of_var_lt θ y σ (by linarith) hα_I.1 hlt hnorm_sq
  have hinner_z :
      Integrable (fun z : Euc n ↦ 2 * ⟪y, g (y + Real.sqrt α • z)⟫) (normalMeansLaw 0 σ) := by
    refine ((integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦
      (integrable_shift_of_var_lt θ y σ (by linarith) hα_I.1 hlt (hcoord i)).const_mul (y i))
      |>.const_mul 2).congr (.of_forall fun z ↦ ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  rw [cbTrainTerm_apply, show (fun z : Euc n ↦ ‖y - g (y + Real.sqrt α • z)‖ ^ 2) =
      fun z ↦ (‖y‖ ^ 2 - 2 * ⟪y, g (y + Real.sqrt α • z)⟫) + ‖g (y + Real.sqrt α • z)‖ ^ 2 from
      funext fun z ↦ norm_sub_sq_real y _,
    integral_add (f := fun z ↦ ‖y‖ ^ 2 - 2 * ⟪y, g (y + Real.sqrt α • z)⟫)
      ((integrable_const (‖y‖ ^ 2)).sub hinner_z) hnorm_z,
    integral_sub (integrable_const (‖y‖ ^ 2)) hinner_z, integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-- Nonsmooth convergence of the CB training-error term (Remark 4): for any `g` with
`MemLp g 2 (normalMeansLaw θ σ)`, `cbTrainTerm σ α g y → ‖y - g y‖ ^ 2` as `α → 0⁺` for
`(normalMeansLaw θ σ)`-a.e. `y`, with no smoothness or weak differentiability assumptions on `g`. -/
theorem ae_tendsto_cbTrainTerm_of_memLp_two {n : ℕ} (θ : Euc n) (σ : ℝ) {g : Euc n → Euc n}
    (hg : MemLp g 2 (normalMeansLaw θ σ)) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbTrainTerm σ α g y) (𝓝[>] 0) (𝓝 (‖y - g y‖ ^ 2)) :=
  ae_tendsto_cbTrainTerm_of_elevated θ σ le_rfl (elevatedNormalLaw_zero θ σ ▸ hg)

private lemma ae_tendsto_cbSteinTerm_of_weak (θ : Euc n) (σ : ℝ) {β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ} (hg_weak : HasDiagWeakPartials g dgDiag)
    (hg : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hdg : ∀ i, Integrable (dgDiag i) (elevatedNormalLaw θ σ β)) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, Tendsto (fun α : ℝ ↦ cbSteinTerm σ α g y) (𝓝[>] 0)
        (𝓝 (2 * σ ^ 2 * ∑ i : Fin n, dgDiag i y)) := by
  filter_upwards [ae_all_finset_nl Finset.univ fun i _ ↦
      ae_tendsto_integral_add_sqrt_smul θ σ (by linarith) (hdg i)] with y hy_lim
  refine ((tendsto_finsetSum Finset.univ fun i hi ↦ hy_lim i hi).const_mul (2 * σ ^ 2)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
  exact (cbSteinTerm_eq_two_mul_sq_sum_conv θ σ hα.1 hα.2 hg_weak hg hdg y).symm

/-- Theorem 2 (`\label{thm:cb_noiseless}`, `\eqref{eq:cb_noiseless}`): for `0 < β`, measurable
`g` with diagonal weak partials `dgDiag`, `g ∈ L²(elevatedNormalLaw θ σ β)`, and
`dgDiag i ∈ L¹(elevatedNormalLaw θ σ β)`, `cbInfEstimator σ α g y` converges almost surely as
`α → 0⁺` to `sureEstimator σ g (fun u ↦ ∑ i, dgDiag i u) y`. -/
theorem ae_tendsto_cbInfEstimator_sureEstimator {n : ℕ} (θ : Euc n) (σ : ℝ) {β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ} (hg_meas : Measurable g)
    (hg_weak : HasDiagWeakPartials g dgDiag) (hg : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hdg : ∀ i, Integrable (dgDiag i) (elevatedNormalLaw θ σ β)) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, Tendsto (fun α : ℝ ↦ cbInfEstimator σ α g y) (𝓝[>] 0)
        (𝓝 (sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u) y)) := by
  filter_upwards [ae_tendsto_cbTrainTerm_of_elevated θ σ hβ.le hg,
    ae_tendsto_cbSteinTerm_of_weak θ σ hβ hg_weak hg hdg] with y htrain hstein
  have hlim := (htrain.add hstein).sub_const ((n : ℝ) * σ ^ 2)
  rw [← sureEstimator_apply σ g (fun u ↦ ∑ i : Fin n, dgDiag i u) y] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
  refine (cbInfEstimator_eq_expanded σ hα.1 hg_meas ?_).symm
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [normalMeansLaw_eq_dirac_zero]; exact memLp_dirac eNorm_lt_top
  · exact memLp_shift_of_elevated θ y σ (by linarith) hα.1 (var_lt_of_le hσ hα.1 hα.2) hg_meas hg

/-- Random-variable formulation of Theorem 2: for any
`Y ~ normalMeansLaw θ σ` on `(Ω, P)`, `cbInfEstimator σ α g (Y ω)` converges `P`-a.s. to
`sureEstimator σ g (fun u ↦ ∑ i, dgDiag i u) (Y ω)` as `α → 0⁺`. -/
theorem ae_tendsto_cbInfEstimator_sureEstimator_comp {θ : Euc n} {σ β : ℝ} (hβ : 0 < β)
    {Y : Ω → Euc n} {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hg_meas : Measurable g)
    (hg_weak : HasDiagWeakPartials g dgDiag) (hg : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hdg : ∀ i, Integrable (dgDiag i) (elevatedNormalLaw θ σ β)) :
    ∀ᵐ ω ∂P, Tendsto (fun α : ℝ ↦ cbInfEstimator σ α g (Y ω)) (𝓝[>] 0)
      (𝓝 (sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u) (Y ω))) :=
  ae_of_ae_map hY.aemeasurable
    (hY.map_eq.symm ▸ ae_tendsto_cbInfEstimator_sureEstimator θ σ hβ hg_meas hg_weak hg hdg)

/-- Full weak-Fréchet-derivative specialization of Theorem 2 using trace divergence
`y ↦ LinearMap.trace ℝ (Euc n) (Dg y).toLinearMap`. -/
theorem ae_tendsto_cbInfEstimator_sureEstimator_trace {n : ℕ} (θ : Euc n) (σ : ℝ) {β : ℝ}
    (hβ : 0 < β) {g : Euc n → Euc n} {Dg : Euc n → Euc n →L[ℝ] Euc n} (hg_meas : Measurable g)
    (hg_weak : TauCeti.HasWeakFDerivOn (volume : Measure (Euc n)) ⊤ g Dg)
    (hg : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hDg : ∀ i : Fin n, Integrable (fun y ↦ Dg y (EuclideanSpace.single i 1) i)
      (elevatedNormalLaw θ σ β)) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, Tendsto (fun α : ℝ ↦ cbInfEstimator σ α g y) (𝓝[>] 0)
        (𝓝 (sureEstimator σ g (fun u ↦ LinearMap.trace ℝ (Euc n) (Dg u).toLinearMap) y)) := by
  rw [show (fun u ↦ LinearMap.trace ℝ (Euc n) (Dg u).toLinearMap) =
    fun u ↦ ∑ i : Fin n, Dg u (EuclideanSpace.single i 1) i from
      funext fun u ↦ (sum_apply_single_eq_trace (Dg u)).symm]
  exact ae_tendsto_cbInfEstimator_sureEstimator θ σ hβ hg_meas
    (HasWeakFDerivOn.hasDiagWeakPartials hg_weak) hg hDg

/-- Unbiasedness of the noiseless limit in Theorem 2: elevated
moment conditions at `β > 0` transfer down to `normalMeansLaw θ σ` (`β = 0`), yielding
`∫ y, sureEstimator σ g (fun u ↦ ∑ i, dgDiag i u) y ∂normalMeansLaw θ σ = risk θ σ g`. -/
theorem integral_sureEstimator_eq_risk_of_elevated {n : ℕ} (θ : Euc n) (σ : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ}
    (hg_weak : HasDiagWeakPartials g dgDiag) (hg : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hdg : ∀ i, Integrable (dgDiag i) (elevatedNormalLaw θ σ β)) :
    ∫ y, sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u) y ∂normalMeansLaw θ σ =
      risk θ σ g := by
  have hg0 : MemLp g 2 (normalMeansLaw θ σ) := by
    rcases eq_or_ne σ 0 with rfl | hσ
    · rw [normalMeansLaw_eq_dirac_zero]; exact memLp_dirac eNorm_lt_top
    · exact (memLp_two_iff_integrable_sq_norm (hg.aestronglyMeasurable.mono_ac
        ((normalMeansLaw_eq_volume_withDensity θ hσ ▸ withDensity_absolutelyContinuous _ _).trans
          (volume_absolutelyContinuous_elevatedNormalLaw θ hσ (by linarith))))).mpr
        (elevatedNormalLaw_zero θ σ ▸
          integrable_elevatedNormalLaw_of_le (by norm_num) hβ hg.norm.integrable_sq)
  exact integral_sureEstimator_eq_risk θ σ hg_weak hg0 fun i ↦
    elevatedNormalLaw_zero θ σ ▸ integrable_elevatedNormalLaw_of_le (by norm_num) hβ (hdg i)

/-- Remark 4 (`\eqref{eq:by_risk_inf_expanded}`): almost-sure noiseless limit of the
infinite-bootstrap Breiman–Ye estimator `byInfEstimator σ α g y` to
`sureEstimator σ g (fun u ↦ ∑ i, dgDiag i u) y` as `α → 0⁺`. -/
theorem ae_tendsto_byInfEstimator_sureEstimator {n : ℕ} (θ : Euc n) (σ : ℝ) {β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ}
    (hg_weak : HasDiagWeakPartials g dgDiag) (hg : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hdg : ∀ i, Integrable (dgDiag i) (elevatedNormalLaw θ σ β)) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, Tendsto (fun α : ℝ ↦ byInfEstimator σ α g y) (𝓝[>] 0)
        (𝓝 (sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u) y)) := by
  filter_upwards [ae_tendsto_cbSteinTerm_of_weak θ σ hβ hg_weak hg hdg] with y hstein
  simpa only [byInfEstimator_apply, sureEstimator_apply] using
    ((tendsto_const_nhds (x := ‖y - g y‖ ^ 2)).add hstein).sub_const ((n : ℝ) * σ ^ 2)

/-- Full weak-Fréchet-derivative specialization of `ae_tendsto_byInfEstimator_sureEstimator`
using trace divergence `y ↦ LinearMap.trace ℝ (Euc n) (Dg y).toLinearMap`. -/
theorem ae_tendsto_byInfEstimator_sureEstimator_trace {n : ℕ} (θ : Euc n) (σ : ℝ) {β : ℝ}
    (hβ : 0 < β) {g : Euc n → Euc n} {Dg : Euc n → Euc n →L[ℝ] Euc n}
    (hg_weak : TauCeti.HasWeakFDerivOn (volume : Measure (Euc n)) ⊤ g Dg)
    (hg : MemLp g 2 (elevatedNormalLaw θ σ β))
    (hDg : ∀ i : Fin n, Integrable (fun y ↦ Dg y (EuclideanSpace.single i 1) i)
      (elevatedNormalLaw θ σ β)) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, Tendsto (fun α : ℝ ↦ byInfEstimator σ α g y) (𝓝[>] 0)
        (𝓝 (sureEstimator σ g (fun u ↦ LinearMap.trace ℝ (Euc n) (Dg u).toLinearMap) y)) := by
  rw [show (fun u ↦ LinearMap.trace ℝ (Euc n) (Dg u).toLinearMap) =
    fun u ↦ ∑ i : Fin n, Dg u (EuclideanSpace.single i 1) i from
      funext fun u ↦ (sum_apply_single_eq_trace (Dg u)).symm]
  exact ae_tendsto_byInfEstimator_sureEstimator θ σ hβ
    (HasWeakFDerivOn.hasDiagWeakPartials hg_weak) hg hDg

end NoiselessLimits

end Papers.arxiv_2111_09447
