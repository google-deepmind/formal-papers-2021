module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii Novitskii, Alexander Gasnikov,
   "Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous
   Bandit", arXiv:2101.03821v2, https://arxiv.org/abs/2101.03821. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03821.GradientEstimator

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Independence.Basic

/-!
# Probabilistic Bias and Second-Moment Bounds (`arXiv:2101.03821v2`)

Lifts the deterministic spherical and kernel bounds of
`Papers.arxiv_2101_03821.GradientEstimator` to expectations over the joint algorithmic
randomness `(r_k, e_k, x_{k-1}, ξ_k, ξ'_k)` under `AdversarialNoiseAssumptions`:
- Bounded-iterate integrability helpers on compact domains `Q`;
- `expected_bias_inner_bound`: `|𝔼[⟪∇ f(x_{k-1}) - g̃_k, x_{k-1} - x^*⟫]| ≤
  κ_β * L * √n * τ_k^(β - 1) * 𝔼[‖x_{k-1} - x^*‖]` (eqs. (13)–(21));
- `expected_gradientEstimator_norm_sq_le`: `𝔼[‖g̃_k‖^2] ≤
  c^* * κ * n * G^2 + (3 / 2) * κ * n^2 * σ^2 / τ_k^2` (eqs. (23)–(31)).
-/

open scoped ENNReal InnerProductSpace NNReal Pointwise
open MeasureTheory Metric Set Module TauCeti.Probability

namespace Papers.arxiv_2101_03821

public section

section ProbabilisticBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Any continuous function on a compact set `Q` composed with a measurable `Q`-valued random
variable is Bochner integrable under a finite measure `P`. -/
theorem integrable_sub_of_mem_compact {P : Measure Ω} [IsFiniteMeasure P] {Q : Set E}
    (hQ_compact : IsCompact Q) {f : E → ℝ} (hf_cont : ContinuousOn f Q)
    {z : Ω → E} (hz_meas : Measurable z) (hz_mem : ∀ ω, z ω ∈ Q) (xStar : E) :
    Integrable (fun ω ↦ f (z ω) - f xStar) P := by
  let zQ : Ω → Q := fun ω ↦ ⟨z ω, hz_mem ω⟩
  have hzQ_meas : Measurable zQ := hz_meas.subtype_mk
  have hf_meas : AEStronglyMeasurable (fun ω ↦ f (z ω) - f xStar) P :=
    (((hf_cont.domRestrict.measurable).comp hzQ_meas).sub measurable_const).aestronglyMeasurable
  obtain ⟨M, hM⟩ := hQ_compact.exists_bound_of_continuousOn hf_cont
  refine Integrable.of_bound hf_meas (max M 0 + |f xStar|) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hfz : |f (z ω)| ≤ max M 0 := by
    simpa [Real.norm_eq_abs] using (hM (z ω) (hz_mem ω)).trans (le_max_left M 0)
  have htri : |f (z ω) - f xStar| ≤ |f (z ω)| + |f xStar| := abs_sub _ _
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The squared distance `‖z ω - xStar‖ ^ 2` of a measurable `Q`-valued random variable on a
compact set `Q` is Bochner integrable under a finite measure `P`. -/
theorem integrable_norm_sub_sq_of_mem_compact {P : Measure Ω} [IsFiniteMeasure P] {Q : Set E}
    (hQ_compact : IsCompact Q) {z : Ω → E} (hz_meas : Measurable z)
    (hz_mem : ∀ ω, z ω ∈ Q) (xStar : E) :
    Integrable (fun ω ↦ ‖z ω - xStar‖ ^ 2) P := by
  have hcont : ContinuousOn (fun y : E ↦ ‖y - xStar‖ ^ 2) Q :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖z ω - xStar‖ ^ 2) P :=
    (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable.comp
      hz_meas).aestronglyMeasurable
  obtain ⟨M, hM⟩ := hQ_compact.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound hmeas (max M 0) (ae_of_all P fun ω ↦ ?_)
  have hb := (hM (z ω) (hz_mem ω)).trans (le_max_left M 0)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hb ⊢
  exact hb

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The distance `‖z ω - xStar‖` of a measurable `Q`-valued random variable on a compact set `Q`
is Bochner integrable under a finite measure `P`. -/
theorem integrable_norm_sub_of_mem_compact {P : Measure Ω} [IsFiniteMeasure P] {Q : Set E}
    (hQ_compact : IsCompact Q) {z : Ω → E} (hz_meas : Measurable z)
    (hz_mem : ∀ ω, z ω ∈ Q) (xStar : E) :
    Integrable (fun ω ↦ ‖z ω - xStar‖) P := by
  have hcont : ContinuousOn (fun y : E ↦ ‖y - xStar‖) Q :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖z ω - xStar‖) P :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.comp
      hz_meas).aestronglyMeasurable
  obtain ⟨M, hM⟩ := hQ_compact.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound hmeas (max M 0) (ae_of_all P fun ω ↦ ?_)
  have hb := (hM (z ω) (hz_mem ω)).trans (le_max_left M 0)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb ⊢
  exact hb

private lemma joint_pushforward_law {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → Ω → E} {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {σ : ℝ}
    (hnoise : AdversarialNoiseAssumptions P x r ξ ξ' e σ) {k : ℕ} (hk : 1 ≤ k) :
    P.map (fun ω ↦ ((r k ω, e k ω), (x (k - 1) ω, ξ k ω, ξ' k ω))) =
      ((uniformMeasure (-1) 1).prod (uniformSphereMeasure E)).prod
        (P.map (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω))) := by
  have hmeas_r : AEMeasurable (r k) P := (hnoise.hasLaw_r k hk).aemeasurable
  have hmeas_e : AEMeasurable (e k) P := (hnoise.hasLaw_e k hk).aemeasurable
  have hmeas_re : AEMeasurable (fun ω ↦ (r k ω, e k ω)) P := hmeas_r.prodMk hmeas_e
  have hmeas_hist : AEMeasurable (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω)) P :=
    (hnoise.measurable_x (k - 1)).aemeasurable.prodMk
      (((hnoise.memLp_xi k hk).aemeasurable).prodMk ((hnoise.memLp_xi' k hk).aemeasurable))
  have h1 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hmeas_re hmeas_hist).mp
    (hnoise.indep_re_hist k hk)
  have h2 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hmeas_r hmeas_e).mp
    (hnoise.indep_r_e k hk)
  rw [h1, h2, (hnoise.hasLaw_r k hk).map_eq, (hnoise.hasLaw_e k hk).map_eq]

private lemma ae_mem_prod_pushforward {P : Measure Ω} {Q : Set E}
    (hQ_closed : IsClosed Q) {x : ℕ → Ω → E} {r ξ ξ' : ℕ → Ω → ℝ}
    {e : ℕ → Ω → sphere (0 : E) 1} {σ : ℝ}
    (hnoise : AdversarialNoiseAssumptions P x r ξ ξ' e σ)
    {k : ℕ} (hk : 1 ≤ k) (hx_prev : ∀ ω, x (k - 1) ω ∈ Q) :
    ∀ᵐ q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ)
      ∂(((uniformMeasure (-1) 1).prod (uniformSphereMeasure E)).prod
        (P.map (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω)))),
      q.1.1 ∈ Ioc (-1 : ℝ) 1 ∧ q.2.1 ∈ Q := by
  set μr := uniformMeasure (-1) 1
  set μS := uniformSphereMeasure E
  set νh := P.map (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω))
  have hae_r : ∀ᵐ q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ∂((μr.prod μS).prod νh),
      q.1.1 ∈ Ioc (-1 : ℝ) 1 := by
    have h1 : ∀ᵐ p : ℝ × sphere (0 : E) 1 ∂(μr.prod μS), p.1 ∈ Ioc (-1 : ℝ) 1 :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        ae_mem_Ioc_uniformMeasure
    exact MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
  have hae_Q : ∀ᵐ q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ∂((μr.prod μS).prod νh),
      q.2.1 ∈ Q := by
    have hmeas_hist : AEMeasurable (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω)) P :=
      (hnoise.measurable_x (k - 1)).aemeasurable.prodMk
        (((hnoise.memLp_xi k hk).aemeasurable).prodMk ((hnoise.memLp_xi' k hk).aemeasurable))
    have h1 : ∀ᵐ h : E × ℝ × ℝ ∂νh, h.1 ∈ Q := by
      rw [ae_map_iff hmeas_hist (hQ_closed.preimage continuous_fst).measurableSet]
      exact ae_of_all P fun ω ↦ hx_prev ω
    exact MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1
  exact hae_r.and hae_Q

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shift_mem_cthickening {Q : Set E} {τk τmax : ℝ} (hτk : 0 < τk)
    (hτ_le : τk ≤ τmax) {z : E} (hz : z ∈ Q) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1)
    (e : sphere (0 : E) 1) :
    z + (τk * r) • e.1 ∈ Metric.cthickening τmax Q ∧
      z - (τk * r) • e.1 ∈ Metric.cthickening τmax Q := by
  have hr_abs : |r| ≤ 1 := abs_le.mpr hr
  have hnorm : ‖(τk * r) • e.1‖ ≤ τk := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hτk,
      mem_sphere_zero_iff_norm.mp e.2, mul_one]
    nlinarith
  refine ⟨Metric.mem_cthickening_of_dist_le _ z τmax Q hz ?_,
    Metric.mem_cthickening_of_dist_le _ z τmax Q hz ?_⟩
  · rw [dist_self_add_left]
    exact hnorm.trans hτ_le
  · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hnorm.trans hτ_le

/-- Expected bias inner-product bound (`eqs. (11)–(21)`):
under `AdversarialNoiseAssumptions` on a compact set `Q`, at step `k ≥ 1` with `0 < τ k ≤ τmax`,
`|𝔼[⟪∇ f(x_{k-1}) - g̃_k, x_{k-1} - x^*⟫]| ≤ κ_β * L * √n * (τ k)^(β - 1) * 𝔼[‖x_{k-1} - x^*‖]`. -/
theorem expected_bias_inner_bound {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 1 ≤ finrank ℝ E) {Q : Set E} (hQ_compact : IsCompact Q) {β L : ℝ}
    (hβ : 2 < β) (hL : 0 ≤ L) {τmax : ℝ}
    {f : E → ℝ} (hf : IsHigherOrderHolderSmoothOn (Metric.cthickening τmax Q) β L f)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K)
    {x : ℕ → Ω → E} {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {σ : ℝ}
    (hnoise : AdversarialNoiseAssumptions P x r ξ ξ' e σ)
    {τ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hτk : 0 < τ k) (hτk_le : τ k ≤ τmax)
    (hx_prev : ∀ ω, x (k - 1) ω ∈ Q) (xStar : E) :
    ‖∫ ω, ⟪gradient f (x (k - 1) ω) -
        gradientEstimator (finrank ℝ E) K (τ k) (r k ω) (e k ω)
          (f (x (k - 1) ω + (τ k * r k ω) • (e k ω).1) + ξ k ω)
          (f (x (k - 1) ω - (τ k * r k ω) • (e k ω).1) + ξ' k ω),
        x (k - 1) ω - xStar⟫_ℝ ∂P‖ ≤
      Polynomial.polyakTsybakovKappaBeta β K * L * Real.sqrt (finrank ℝ E : ℝ) *
        (τ k) ^ (β - 1) * (∫ ω, ‖x (k - 1) ω - xStar‖ ∂P) := by
  set n := finrank ℝ E
  set gk : Ω → E := fun ω ↦
    gradientEstimator n K (τ k) (r k ω) (e k ω)
      (f (x (k - 1) ω + (τ k * r k ω) • (e k ω).1) + ξ k ω)
      (f (x (k - 1) ω - (τ k * r k ω) • (e k ω).1) + ξ' k ω)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set μr := uniformMeasure (-1) 1
  set μS := uniformSphereMeasure E
  set νh := P.map (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω))
  let φ : Ω → (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) := fun ω ↦
    ((r k ω, e k ω), (x (k - 1) ω, ξ k ω, ξ' k ω))
  have hmeas_hist : AEMeasurable (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω)) P :=
    (hnoise.measurable_x (k - 1)).aemeasurable.prodMk
      (((hnoise.memLp_xi k hk).aemeasurable).prodMk ((hnoise.memLp_xi' k hk).aemeasurable))
  have hmeas_φ : AEMeasurable φ P :=
    ((hnoise.hasLaw_r k hk).aemeasurable.prodMk (hnoise.hasLaw_e k hk).aemeasurable).prodMk
      hmeas_hist
  have hpush := joint_pushforward_law hnoise hk
  -- Compactness bounds on `Q` and `Metric.cthickening τmax Q`
  have hU_comp : IsCompact (Metric.cthickening τmax Q) := hQ_compact.cthickening
  obtain ⟨Mf0, hMf0⟩ := hU_comp.exists_bound_of_continuousOn hf.1.continuousOn
  set Mf : ℝ := max Mf0 0
  have hMf_bound : ∀ y ∈ Metric.cthickening τmax Q, |f y| ≤ Mf := fun y hy ↦
    (hMf0 y hy).trans (le_max_left Mf0 0)
  have hgrad_cont : ContinuousOn (gradient f) Q := by
    intro z hz
    have hnhds : Metric.cthickening τmax Q ∈ nhds z :=
      mem_nhds_iff.mpr ⟨ball z (τ k),
        fun w hw ↦ Metric.mem_cthickening_of_dist_le w z τmax Q hz
          ((Metric.mem_closedBall.mp (ball_subset_closedBall hw)).trans hτk_le),
        isOpen_ball, mem_ball_self hτk⟩
    have hl_ge : 1 ≤ ⌈β⌉₊ - 1 := by
      have hlt : 2 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ)
      omega
    have hcd : ContDiffAt ℝ 1 f z := (hf.1.contDiffAt hnhds).of_le (by exact_mod_cast hl_ge)
    have hfderiv_cont : ContinuousAt (fderiv ℝ f) z := hcd.continuousAt_fderiv one_ne_zero
    have heq_grad : gradient f = fun w ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f w) := rfl
    rw [heq_grad]
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      hfderiv_cont).continuousWithinAt
  obtain ⟨Mg0, hMg0⟩ := hQ_compact.exists_bound_of_continuousOn hgrad_cont
  set Mg : ℝ := max Mg0 0
  have hMg_bound : ∀ z ∈ Q, ‖gradient f z‖ ≤ Mg := fun z hz ↦
    (hMg0 z hz).trans (le_max_left Mg0 0)
  obtain ⟨Mx0, hMx0⟩ := hQ_compact.exists_bound_of_continuousOn
    (continuous_norm.comp (continuous_id.sub (continuous_const (y := xStar)))).continuousOn
  set Mx : ℝ := max Mx0 0
  have hMx_bound : ∀ z ∈ Q, ‖z - xStar‖ ≤ Mx := fun z hz ↦ by
    have h := (hMx0 z hz).trans (le_max_left Mx0 0)
    dsimp only [Function.comp_apply, Pi.sub_apply, id_eq] at h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
  -- Define deterministic and noise parts on the product space
  let gdet : E → ℝ → sphere (0 : E) 1 → E := fun z r₀ e₀ ↦
    gradientEstimator n K (τ k) r₀ e₀ (f (z + (τ k * r₀) • e₀.1)) (f (z - (τ k * r₀) • e₀.1))
  let Fdet : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) → ℝ := fun q ↦
    ⟪gradient f q.2.1 - gdet q.2.1 q.1.1 q.1.2, q.2.1 - xStar⟫_ℝ
  let Fnoise : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) → ℝ := fun q ↦
    ((n : ℝ) / (2 * τ k)) * (K q.1.1 * ((q.2.2.1 - q.2.2.2) * ⟪q.1.2.1, q.2.1 - xStar⟫_ℝ))
  have hae_valid := ae_mem_prod_pushforward hQ_compact.isClosed hnoise hk hx_prev
  -- Integrability of `Fdet` on `(μr.prod μS).prod νh`
  have hFdet_int : Integrable Fdet ((μr.prod μS).prod νh) := by
    let S_valid : Set ((ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ)) :=
      (Icc (-1 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : E) 1))) ×ˢ (Q ×ˢ (univ : Set (ℝ × ℝ)))
    have hS_closed : IsClosed S_valid :=
      (isClosed_Icc.prod isClosed_univ).prod (hQ_compact.isClosed.prod isClosed_univ)
    have hK_meas : AEStronglyMeasurable
        (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦ K q.1.1) ((μr.prod μS).prod νh) :=
      hK.integrable.aestronglyMeasurable.comp_fst.comp_fst
    have hFdet_meas : AEStronglyMeasurable Fdet ((μr.prod μS).prod νh) := by
      have hae_S : ∀ᵐ q ∂((μr.prod μS).prod νh), q ∈ S_valid := by
        filter_upwards [hae_valid] with q hq
        exact ⟨⟨Ioc_subset_Icc_self hq.1, mem_univ _⟩, ⟨hq.2, mem_univ _⟩⟩
      rw [← Measure.restrict_eq_self_of_ae_mem hae_S]
      have h1 : AEStronglyMeasurable
          (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦ ⟪gradient f q.2.1, q.2.1 - xStar⟫_ℝ)
          (((μr.prod μS).prod νh).restrict S_valid) :=
        ((hgrad_cont.comp (continuous_fst.comp continuous_snd).continuousOn
            fun q hq ↦ (Set.mem_prod.mp (Set.mem_prod.mp hq).2).1).inner
          ((continuous_fst.comp continuous_snd).sub
            continuous_const).continuousOn).aestronglyMeasurable
          hS_closed.measurableSet
      have h2_c : ContinuousOn
          (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
            ((n : ℝ) / (2 * τ k)) *
              (f (q.2.1 + (τ k * q.1.1) • q.1.2.1) - f (q.2.1 - (τ k * q.1.1) • q.1.2.1)) *
              ⟪q.1.2.1, q.2.1 - xStar⟫_ℝ) S_valid := by
        have hf1 : ContinuousOn (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
            f (q.2.1 + (τ k * q.1.1) • q.1.2.1)) S_valid :=
          hf.1.continuousOn.comp
            ((continuous_fst.comp continuous_snd).add
              ((continuous_const.mul (continuous_fst.comp continuous_fst)).smul
                (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).continuousOn
            fun q hq ↦ (shift_mem_cthickening hτk hτk_le hq.2.1 hq.1.1 q.1.2).1
        have hf2 : ContinuousOn (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
            f (q.2.1 - (τ k * q.1.1) • q.1.2.1)) S_valid :=
          hf.1.continuousOn.comp
            ((continuous_fst.comp continuous_snd).sub
              ((continuous_const.mul (continuous_fst.comp continuous_fst)).smul
                (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).continuousOn
            fun q hq ↦ (shift_mem_cthickening hτk hτk_le hq.2.1 hq.1.1 q.1.2).2
        have hinner_e : ContinuousOn (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
            ⟪q.1.2.1, q.2.1 - xStar⟫_ℝ) S_valid :=
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inner
            ((continuous_fst.comp continuous_snd).sub continuous_const)).continuousOn
        exact (continuousOn_const.mul (hf1.sub hf2)).mul hinner_e
      have h2 := h2_c.aestronglyMeasurable (μ := (μr.prod μS).prod νh)
        hS_closed.measurableSet
      have hK_meas_res : AEStronglyMeasurable
          (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦ K q.1.1)
          (((μr.prod μS).prod νh).restrict S_valid) := hK_meas.restrict
      have hsub_meas := h1.sub (AEStronglyMeasurable.mul h2 hK_meas_res)
      refine hsub_meas.congr (ae_of_all _ fun q ↦ ?_)
      simp only [Pi.sub_apply, Pi.mul_apply]
      dsimp only [Fdet, gdet]
      rw [inner_sub_left, gradientEstimator_def, inner_smul_left, RCLike.conj_to_real]
      ring
    -- Dominating integrable function `Mx * Mg + (Mx * ((n : ℝ) / τ k) * Mf) * ‖K q.1.1‖`
    have hK_prod_int : Integrable
        (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦ ‖K q.1.1‖) ((μr.prod μS).prod νh) := by
      have : IsFiniteMeasure νh :=
        Measure.isFiniteMeasure_map P (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω))
      have h1 : Integrable (fun p : ℝ × sphere (0 : E) 1 ↦ ‖K p.1‖) (μr.prod μS) := by
        simpa [mul_one] using hK.integrable.norm.mul_prod (integrable_const (1 : ℝ))
      simpa [mul_one] using h1.mul_prod (integrable_const (1 : ℝ))
    have hdom_int : Integrable
        (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
          Mx * Mg + (Mx * ((n : ℝ) / τ k) * Mf) * ‖K q.1.1‖) ((μr.prod μS).prod νh) := by
      have : IsFiniteMeasure νh :=
        Measure.isFiniteMeasure_map P (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω))
      exact (integrable_const _).add (hK_prod_int.const_mul _)
    refine hdom_int.mono' hFdet_meas ?_
    filter_upwards [hae_valid] with q hq
    have hr_icc : q.1.1 ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hq.1
    have hsh := shift_mem_cthickening hτk hτk_le hq.2 hr_icc q.1.2
    have hgdet_norm : ‖gdet q.2.1 q.1.1 q.1.2‖ ≤ ((n : ℝ) / τ k) * Mf * |K q.1.1| := by
      dsimp only [gdet]
      rw [gradientEstimator_def, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp q.1.2.2, mul_one, abs_mul, abs_mul,
        abs_of_pos (div_pos hn_pos (by positivity))]
      have hdiff_le : |f (q.2.1 + (τ k * q.1.1) • q.1.2.1) -
          f (q.2.1 - (τ k * q.1.1) • q.1.2.1)| ≤ 2 * Mf := by
        calc |f (q.2.1 + (τ k * q.1.1) • q.1.2.1) - f (q.2.1 - (τ k * q.1.1) • q.1.2.1)|
            ≤ |f (q.2.1 + (τ k * q.1.1) • q.1.2.1)| +
                |f (q.2.1 - (τ k * q.1.1) • q.1.2.1)| := abs_sub _ _
          _ ≤ Mf + Mf := add_le_add (hMf_bound _ hsh.1) (hMf_bound _ hsh.2)
          _ = 2 * Mf := by ring
      calc ((n : ℝ) / (2 * τ k)) *
              |f (q.2.1 + (τ k * q.1.1) • q.1.2.1) - f (q.2.1 - (τ k * q.1.1) • q.1.2.1)| *
              |K q.1.1|
          ≤ ((n : ℝ) / (2 * τ k)) * (2 * Mf) * |K q.1.1| := by gcongr
        _ = ((n : ℝ) / τ k) * Mf * |K q.1.1| := by field_simp [hτk.ne']
    rw [Real.norm_eq_abs]
    calc |⟪gradient f q.2.1 - gdet q.2.1 q.1.1 q.1.2, q.2.1 - xStar⟫_ℝ|
        ≤ ‖gradient f q.2.1 - gdet q.2.1 q.1.1 q.1.2‖ * ‖q.2.1 - xStar‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖gradient f q.2.1‖ + ‖gdet q.2.1 q.1.1 q.1.2‖) * ‖q.2.1 - xStar‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (Mg + ((n : ℝ) / τ k) * Mf * |K q.1.1|) * Mx :=
          mul_le_mul (add_le_add (hMg_bound q.2.1 hq.2) hgdet_norm)
            (hMx_bound q.2.1 hq.2) (norm_nonneg _) (by positivity)
      _ = Mx * Mg + (Mx * ((n : ℝ) / τ k) * Mf) * ‖K q.1.1‖ := by
          rw [Real.norm_eq_abs]; ring
  -- Integrability and zero expectation of `Fnoise` on `(μr.prod μS).prod νh`
  have hFnoise_int : Integrable Fnoise ((μr.prod μS).prod νh) := by
    have hK_prod : Integrable (fun p : ℝ × sphere (0 : E) 1 ↦ K p.1) (μr.prod μS) := by
      simpa [mul_one] using hK.integrable.mul_prod (integrable_const (1 : ℝ))
    have hξ_diff_P : Integrable (fun ω ↦ ξ k ω - ξ' k ω) P :=
      ((hnoise.memLp_xi k hk).integrable one_le_two).sub
        ((hnoise.memLp_xi' k hk).integrable one_le_two)
    have hξ_diff_ν_aesm : AEStronglyMeasurable (fun h : E × ℝ × ℝ ↦ h.2.1 - h.2.2) νh :=
      ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)).aestronglyMeasurable
    have hξ_diff_ν : Integrable (fun h : E × ℝ × ℝ ↦ h.2.1 - h.2.2) νh :=
      (integrable_map_measure hξ_diff_ν_aesm hmeas_hist).mpr hξ_diff_P
    have hprod_Kξ : Integrable
        (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦ K q.1.1 * (q.2.2.1 - q.2.2.2))
        ((μr.prod μS).prod νh) :=
      hK_prod.mul_prod hξ_diff_ν
    have hinner_meas : AEStronglyMeasurable
        (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦ ⟪q.1.2.1, q.2.1 - xStar⟫_ℝ)
        ((μr.prod μS).prod νh) :=
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inner
        ((continuous_fst.comp continuous_snd).sub continuous_const)).aestronglyMeasurable
    have hbdd : Integrable
        (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
          ⟪q.1.2.1, q.2.1 - xStar⟫_ℝ * (K q.1.1 * (q.2.2.1 - q.2.2.2)))
        ((μr.prod μS).prod νh) := by
      refine hprod_Kξ.bdd_mul (c := Mx) hinner_meas ?_
      filter_upwards [hae_valid] with q hq
      rw [Real.norm_eq_abs]
      calc |⟪q.1.2.1, q.2.1 - xStar⟫_ℝ| ≤ ‖q.1.2.1‖ * ‖q.2.1 - xStar‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖q.2.1 - xStar‖ := by rw [mem_sphere_zero_iff_norm.mp q.1.2.2, one_mul]
        _ ≤ Mx := hMx_bound q.2.1 hq.2
    have hrew : Fnoise = fun q ↦
        ((n : ℝ) / (2 * τ k)) * (⟪q.1.2.1, q.2.1 - xStar⟫_ℝ * (K q.1.1 * (q.2.2.1 - q.2.2.2))) := by
      ext q; dsimp only [Fnoise]; ring
    rw [hrew]
    exact hbdd.const_mul _
  have hFnoise_zero : ∫ q, Fnoise q ∂((μr.prod μS).prod νh) = 0 := by
    have : IsFiniteMeasure νh :=
      Measure.isFiniteMeasure_map P (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω))
    have hrew : Fnoise = fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
        K q.1.1 * (((n : ℝ) / (2 * τ k)) * (q.2.2.1 - q.2.2.2) * ⟪q.1.2.1, q.2.1 - xStar⟫_ℝ) := by
      ext q; dsimp only [Fnoise]; ring
    rw [hrew, integral_prod _ (by rwa [← hrew])]
    have hinner_r : ∀ p : ℝ × sphere (0 : E) 1,
        (∫ h : E × ℝ × ℝ,
          K p.1 * (((n : ℝ) / (2 * τ k)) * (h.2.1 - h.2.2) * ⟪p.2.1, h.1 - xStar⟫_ℝ) ∂νh) =
        K p.1 * ∫ h : E × ℝ × ℝ,
          ((n : ℝ) / (2 * τ k)) * (h.2.1 - h.2.2) * ⟪p.2.1, h.1 - xStar⟫_ℝ ∂νh := fun p ↦
      integral_const_mul _ _
    simp_rw [hinner_r]
    rw [integral_prod_mul (fun r₀ : ℝ ↦ K r₀)
      (fun e₀ : sphere (0 : E) 1 ↦
        ∫ h : E × ℝ × ℝ, ((n : ℝ) / (2 * τ k)) * (h.2.1 - h.2.2) * ⟪e₀.1, h.1 - xStar⟫_ℝ ∂νh)
      (μ := μr) (ν := μS), hK.integral_eq_zero, zero_mul]
  -- Pull back to `P` and apply `deterministic_bias_inner_bound` fiberwise
  have hsplit_P : (fun ω ↦ ⟪gradient f (x (k - 1) ω) - gk ω, x (k - 1) ω - xStar⟫_ℝ) =
      fun ω ↦ Fdet (φ ω) - Fnoise (φ ω) := by
    ext ω
    dsimp only [Fdet, Fnoise, gdet, gk, φ]
    rw [inner_sub_left, inner_sub_left, gradientEstimator_def, gradientEstimator_def,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    ring
  have hFdet_meas_map : AEStronglyMeasurable Fdet (P.map φ) := by
    rw [hpush]
    exact hFdet_int.aestronglyMeasurable
  have hFnoise_meas_map : AEStronglyMeasurable Fnoise (P.map φ) := by
    rw [hpush]
    exact hFnoise_int.aestronglyMeasurable
  have hFdet_P : Integrable (fun ω ↦ Fdet (φ ω)) P := by
    refine (integrable_map_measure hFdet_meas_map hmeas_φ).mp ?_
    rwa [hpush]
  have hFnoise_P : Integrable (fun ω ↦ Fnoise (φ ω)) P := by
    refine (integrable_map_measure hFnoise_meas_map hmeas_φ).mp ?_
    rwa [hpush]
  rw [Real.norm_eq_abs, hsplit_P, integral_sub hFdet_P hFnoise_P,
    ← integral_map hmeas_φ hFdet_meas_map,
    ← integral_map hmeas_φ hFnoise_meas_map,
    hpush, hFnoise_zero, sub_zero, integral_prod_symm _ hFdet_int]
  set C_bias : ℝ :=
    Polynomial.polyakTsybakovKappaBeta β K * L * Real.sqrt (finrank ℝ E : ℝ) * (τ k) ^ (β - 1)
  have hC_nonneg : 0 ≤ C_bias := by
    have := Polynomial.polyakTsybakovKappaBeta_nonneg β K
    positivity
  have h_ae_h : ∀ᵐ h : E × ℝ × ℝ ∂νh, h.1 ∈ Q := by
    rw [ae_map_iff hmeas_hist (hQ_compact.isClosed.preimage continuous_fst).measurableSet]
    exact ae_of_all P fun ω ↦ hx_prev ω
  have h_norm_int_ν : Integrable (fun h : E × ℝ × ℝ ↦ ‖h.1 - xStar‖) νh := by
    have hP_norm := integrable_norm_sub_of_mem_compact (P := P) hQ_compact
      (hnoise.measurable_x (k - 1)) hx_prev xStar
    have h_norm_ν_aesm : AEStronglyMeasurable (fun h : E × ℝ × ℝ ↦ ‖h.1 - xStar‖) νh :=
      (continuous_norm.comp (continuous_fst.sub continuous_const)).aestronglyMeasurable
    exact (integrable_map_measure h_norm_ν_aesm hmeas_hist).mpr hP_norm
  calc |∫ h : E × ℝ × ℝ, ∫ p : ℝ × sphere (0 : E) 1, Fdet (p, h) ∂(μr.prod μS) ∂νh|
      ≤ ∫ h : E × ℝ × ℝ, |∫ p : ℝ × sphere (0 : E) 1, Fdet (p, h) ∂(μr.prod μS)| ∂νh := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun h : E × ℝ × ℝ ↦ ∫ p : ℝ × sphere (0 : E) 1, Fdet (p, h) ∂(μr.prod μS))
    _ ≤ ∫ h : E × ℝ × ℝ, C_bias * ‖h.1 - xStar‖ ∂νh := by
          refine integral_mono_ae
            (hFdet_int.integral_prod_right.norm) (h_norm_int_ν.const_mul C_bias) ?_
          filter_upwards [h_ae_h] with h hh
          dsimp only [Fdet, gdet, n, μr, μS, C_bias]
          exact deterministic_bias_inner_bound hn hβ hL hf hK hτk
            (fun y hy ↦ Metric.mem_cthickening_of_dist_le y h.1 τmax Q hh
              ((Metric.mem_closedBall.mp hy).trans hτk_le)) xStar
    _ = C_bias * ∫ h : E × ℝ × ℝ, ‖h.1 - xStar‖ ∂νh := integral_const_mul _ _
    _ = C_bias * ∫ ω, ‖x (k - 1) ω - xStar‖ ∂P := by
          congr 1
          exact integral_map hmeas_hist
            ((continuous_norm.comp (continuous_fst.sub continuous_const)).aestronglyMeasurable)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma aestronglyMeasurable_comp_continuousOn_closed {P : Measure Ω} {s : Set E}
    (hs : IsClosed s) {f : E → ℝ} (hf : ContinuousOn f s) {z : Ω → E}
    (hz_meas : AEMeasurable z P) (hz_mem : ∀ᵐ ω ∂P, z ω ∈ s) :
    AEStronglyMeasurable (fun ω ↦ f (z ω)) P := by
  have hf_meas : Measurable (s.indicator f) := by
    intro u hu
    rw [Set.indicator_preimage]
    have h1 : MeasurableSet (s ∩ f ⁻¹' u) := by
      have heq : s ∩ f ⁻¹' u = Subtype.val '' ((s.domRestrict f) ⁻¹' u) := by
        ext x; simp [Set.domRestrict, and_comm]
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe hs.measurableSet).measurableSet_image.mpr
        (hf.domRestrict.measurable hu)
    rw [Set.inter_comm] at h1
    exact h1.union ((measurable_const (a := (0 : ℝ)) hu).diff hs.measurableSet)
  refine (hf_meas.comp_aemeasurable hz_meas).aestronglyMeasurable.congr ?_
  filter_upwards [hz_mem] with ω hω
  exact Set.indicator_of_mem hω f

private lemma aestronglyMeasurable_gradientEstimator_norm_sq {P : Measure Ω}
    {Q : Set E} (hQ_compact : IsCompact Q) {β : ℝ} {τmax : ℝ} {f : E → ℝ}
    (hf_cont : ContinuousOn f (Metric.cthickening τmax Q))
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K)
    {x : ℕ → Ω → E} {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {σ : ℝ}
    (hnoise : AdversarialNoiseAssumptions P x r ξ ξ' e σ)
    {τ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hτk : 0 < τ k) (hτk_le : τ k ≤ τmax)
    (hx_prev : ∀ ω, x (k - 1) ω ∈ Q) :
    AEStronglyMeasurable
      (fun ω ↦ ‖gradientEstimator (finrank ℝ E) K (τ k) (r k ω) (e k ω)
        (f (x (k - 1) ω + (τ k * r k ω) • (e k ω).1) + ξ k ω)
        (f (x (k - 1) ω - (τ k * r k ω) • (e k ω).1) + ξ' k ω)‖ ^ 2) P := by
  have hU_closed : IsClosed (Metric.cthickening τmax Q) :=
    hQ_compact.cthickening.isClosed
  have hae_r : ∀ᵐ ω ∂P, r k ω ∈ Icc (-1 : ℝ) 1 := by
    have h1 : ∀ᵐ t : ℝ ∂(uniformMeasure (-1) 1), t ∈ Icc (-1 : ℝ) 1 := by
      filter_upwards [ae_mem_Ioc_uniformMeasure] with t ht
      exact Ioc_subset_Icc_self ht
    rw [← (hnoise.hasLaw_r k hk).map_eq] at h1
    exact ae_of_ae_map (hnoise.hasLaw_r k hk).aemeasurable h1
  have hae_plus : ∀ᵐ ω ∂P,
      x (k - 1) ω + (τ k * r k ω) • (e k ω).1 ∈ Metric.cthickening τmax Q := by
    filter_upwards [hae_r] with ω hr
    exact (shift_mem_cthickening hτk hτk_le (hx_prev ω) hr (e k ω)).1
  have hae_minus : ∀ᵐ ω ∂P,
      x (k - 1) ω - (τ k * r k ω) • (e k ω).1 ∈ Metric.cthickening τmax Q := by
    filter_upwards [hae_r] with ω hr
    exact (shift_mem_cthickening hτk hτk_le (hx_prev ω) hr (e k ω)).2
  have he_aem : AEMeasurable (fun ω ↦ ((e k ω).1 : E)) P :=
    measurable_subtype_coe.comp_aemeasurable (hnoise.hasLaw_e k hk).aemeasurable
  have h1 : AEStronglyMeasurable
      (fun ω ↦ f (x (k - 1) ω + (τ k * r k ω) • (e k ω).1) + ξ k ω) P := by
    have hc := aestronglyMeasurable_comp_continuousOn_closed hU_closed hf_cont
      ((hnoise.measurable_x (k - 1)).aemeasurable.add
        ((aemeasurable_const.mul (hnoise.hasLaw_r k hk).aemeasurable).smul he_aem))
      hae_plus
    exact hc.add (hnoise.memLp_xi k hk).aestronglyMeasurable
  have h2 : AEStronglyMeasurable
      (fun ω ↦ f (x (k - 1) ω - (τ k * r k ω) • (e k ω).1) + ξ' k ω) P := by
    have hc := aestronglyMeasurable_comp_continuousOn_closed hU_closed hf_cont
      ((hnoise.measurable_x (k - 1)).aemeasurable.sub
        ((aemeasurable_const.mul (hnoise.hasLaw_r k hk).aemeasurable).smul he_aem))
      hae_minus
    exact hc.add (hnoise.memLp_xi' k hk).aestronglyMeasurable
  have hK_meas : AEStronglyMeasurable (fun ω ↦ K (r k ω)) P := by
    have hKm : AEStronglyMeasurable K (Measure.map (r k) P) := by
      rw [(hnoise.hasLaw_r k hk).map_eq]
      exact hK.integrable.aestronglyMeasurable
    exact hKm.comp_aemeasurable (hnoise.hasLaw_r k hk).aemeasurable
  have he_meas : AEStronglyMeasurable (fun ω ↦ ((e k ω).1 : E)) P := he_aem.aestronglyMeasurable
  have hvec : AEStronglyMeasurable
      (fun ω ↦ gradientEstimator (finrank ℝ E) K (τ k) (r k ω) (e k ω)
        (f (x (k - 1) ω + (τ k * r k ω) • (e k ω).1) + ξ k ω)
        (f (x (k - 1) ω - (τ k * r k ω) • (e k ω).1) + ξ' k ω)) P := by
    have heq : (fun ω ↦ gradientEstimator (finrank ℝ E) K (τ k) (r k ω) (e k ω)
          (f (x (k - 1) ω + (τ k * r k ω) • (e k ω).1) + ξ k ω)
          (f (x (k - 1) ω - (τ k * r k ω) • (e k ω).1) + ξ' k ω)) =
        fun ω ↦
          (((finrank ℝ E : ℝ) / (2 * τ k)) *
            ((f (x (k - 1) ω + (τ k * r k ω) • (e k ω).1) + ξ k ω) -
              (f (x (k - 1) ω - (τ k * r k ω) • (e k ω).1) + ξ' k ω)) * K (r k ω)) •
            (e k ω).1 := by
      ext ω; exact gradientEstimator_def _ _ _ _ _ _ _
    rw [heq]
    exact ((aestronglyMeasurable_const.mul (h1.sub h2)).mul hK_meas).smul he_meas
  exact hvec.norm.pow 2

/-- Expected squared norm bound for the gradient estimator (`eqs. (22)–(31)`):
under `AdversarialNoiseAssumptions` on a compact set `Q`, if `f` is `G`-Lipschitz on
`Metric.cthickening τmax Q` (`0 ≤ G`) and `0 < τ k ≤ τmax` (`1 ≤ k`), then
`𝔼[‖g̃_k‖^2] ≤ c^* * κ * n * G^2 + (3 / 2) * κ * n^2 * σ^2 / (τ k)^2`. -/
theorem expected_gradientEstimator_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 1 ≤ finrank ℝ E) {Q : Set E} (hQ_compact : IsCompact Q) {β : ℝ}
    {τmax : ℝ} {f : E → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hf_lip : ∀ y ∈ Metric.cthickening τmax Q, ∀ w ∈ Metric.cthickening τmax Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K)
    {x : ℕ → Ω → E} {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {σ : ℝ}
    (hnoise : AdversarialNoiseAssumptions P x r ξ ξ' e σ)
    {τ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hτk : 0 < τ k) (hτk_le : τ k ≤ τmax)
    (hx_prev : ∀ ω, x (k - 1) ω ∈ Q) :
    let n := finrank ℝ E
    let gk : Ω → E := fun ω ↦
      gradientEstimator n K (τ k) (r k ω) (e k ω)
        (f (x (k - 1) ω + (τ k * r k ω) • (e k ω).1) + ξ k ω)
        (f (x (k - 1) ω - (τ k * r k ω) • (e k ω).1) + ξ' k ω)
    ∫ ω, ‖gk ω‖ ^ 2 ∂P ≤
      shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
        (finrank ℝ E : ℝ) * G ^ 2 +
      (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (finrank ℝ E : ℝ) ^ 2 * σ ^ 2 /
        (τ k) ^ 2 := by
  intro n gk
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set μr := uniformMeasure (-1) 1
  set μS := uniformSphereMeasure E
  set νh := P.map (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω))
  let φ : Ω → (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) := fun ω ↦
    ((r k ω, e k ω), (x (k - 1) ω, ξ k ω, ξ' k ω))
  have hmeas_hist : AEMeasurable (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω)) P :=
    (hnoise.measurable_x (k - 1)).aemeasurable.prodMk
      (((hnoise.memLp_xi k hk).aemeasurable).prodMk ((hnoise.memLp_xi' k hk).aemeasurable))
  have hmeas_φ : AEMeasurable φ P :=
    ((hnoise.hasLaw_r k hk).aemeasurable.prodMk (hnoise.hasLaw_e k hk).aemeasurable).prodMk
      hmeas_hist
  have hpush := joint_pushforward_law hnoise hk
  have hae_valid := ae_mem_prod_pushforward hQ_compact.isClosed hnoise hk hx_prev
  -- Continuity and compactness bound on `f` on `Metric.cthickening τmax Q`
  have hf_cont : ContinuousOn f (Metric.cthickening τmax Q) := by
    rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
    intro y ε hε
    rcases eq_or_ne G 0 with rfl | hGne
    · refine ⟨1, zero_lt_one, fun w _ ↦ ?_⟩
      simpa [Real.dist_eq] using (hf_lip w.1 w.2 y.1 y.2).trans_lt (by simpa using hε)
    · have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hGne)
      refine ⟨ε / G, div_pos hε hGpos, fun w hw ↦ ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm] at hw
      rw [Real.dist_eq]
      calc |f w.1 - f y.1| ≤ G * ‖w.1 - y.1‖ := hf_lip w.1 w.2 y.1 y.2
        _ < G * (ε / G) := mul_lt_mul_of_pos_left hw hGpos
        _ = ε := mul_div_cancel₀ ε hGpos.ne'
  have hU_comp : IsCompact (Metric.cthickening τmax Q) :=
    hQ_compact.cthickening
  obtain ⟨Mf0, hMf0⟩ := hU_comp.exists_bound_of_continuousOn hf_cont
  set Mf : ℝ := max Mf0 0
  have hMf_bound : ∀ y ∈ Metric.cthickening τmax Q, |f y| ≤ Mf := fun y hy ↦
    (hMf0 y hy).trans (le_max_left Mf0 0)
  -- Split `gk ω = gdet(x_{k-1}, r_k, e_k) + gnoise(r_k, e_k, ξ_k, ξ'_k)`
  let gdet : E → ℝ → sphere (0 : E) 1 → E := fun z r₀ e₀ ↦
    gradientEstimator n K (τ k) r₀ e₀ (f (z + (τ k * r₀) • e₀.1)) (f (z - (τ k * r₀) • e₀.1))
  let Fdet2 : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) → ℝ := fun q ↦
    ‖gdet q.2.1 q.1.1 q.1.2‖ ^ 2
  let Fnoise2 : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) → ℝ := fun q ↦
    ((n : ℝ) ^ 2 / (4 * (τ k) ^ 2)) * (K q.1.1 ^ 2 * (q.2.2.1 - q.2.2.2) ^ 2)
  have hpointwise_sq : ∀ ω, ‖gk ω‖ ^ 2 ≤ (3 / 2 : ℝ) * Fdet2 (φ ω) + 3 * Fnoise2 (φ ω) := by
    intro ω
    have hsplit : gk ω = gdet (x (k - 1) ω) (r k ω) (e k ω) +
        (((n : ℝ) / (2 * τ k)) * (ξ k ω - ξ' k ω) * K (r k ω)) • (e k ω).1 := by
      dsimp only [gk, gdet]
      rw [gradientEstimator_def, gradientEstimator_def, ← add_smul]
      congr 1
      ring
    have hnoise_norm_sq :
        ‖(((n : ℝ) / (2 * τ k)) * (ξ k ω - ξ' k ω) * K (r k ω)) • (e k ω).1‖ ^ 2 =
          Fnoise2 (φ ω) := by
      dsimp only [Fnoise2, φ]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        mem_sphere_zero_iff_norm.mp (e k ω).2, one_pow, mul_one]
      ring
    rw [hsplit]
    calc ‖gdet (x (k - 1) ω) (r k ω) (e k ω) +
            (((n : ℝ) / (2 * τ k)) * (ξ k ω - ξ' k ω) * K (r k ω)) • (e k ω).1‖ ^ 2
        ≤ (‖gdet (x (k - 1) ω) (r k ω) (e k ω)‖ +
            ‖(((n : ℝ) / (2 * τ k)) * (ξ k ω - ξ' k ω) * K (r k ω)) • (e k ω).1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ (3 / 2 : ℝ) * ‖gdet (x (k - 1) ω) (r k ω) (e k ω)‖ ^ 2 +
            3 * ‖(((n : ℝ) / (2 * τ k)) * (ξ k ω - ξ' k ω) * K (r k ω)) • (e k ω).1‖ ^ 2 := by
          nlinarith [sq_nonneg (‖gdet (x (k - 1) ω) (r k ω) (e k ω)‖ -
            2 * ‖(((n : ℝ) / (2 * τ k)) * (ξ k ω - ξ' k ω) * K (r k ω)) • (e k ω).1‖)]
      _ = (3 / 2 : ℝ) * Fdet2 (φ ω) + 3 * Fnoise2 (φ ω) := by
          rw [hnoise_norm_sq]
  -- Integrability of `Fdet2` on `(μr.prod μS).prod νh`
  have hFdet2_int : Integrable Fdet2 ((μr.prod μS).prod νh) := by
    let S_valid : Set ((ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ)) :=
      (Icc (-1 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : E) 1))) ×ˢ (Q ×ˢ (univ : Set (ℝ × ℝ)))
    have hS_closed : IsClosed S_valid :=
      (isClosed_Icc.prod isClosed_univ).prod (hQ_compact.isClosed.prod isClosed_univ)
    have hae_S : ∀ᵐ q ∂((μr.prod μS).prod νh), q ∈ S_valid := by
      filter_upwards [hae_valid] with q hq
      exact ⟨⟨Ioc_subset_Icc_self hq.1, mem_univ _⟩, ⟨hq.2, mem_univ _⟩⟩
    have hFdet2_meas : AEStronglyMeasurable Fdet2 ((μr.prod μS).prod νh) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae_S]
      have hf1 : ContinuousOn (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
          f (q.2.1 + (τ k * q.1.1) • q.1.2.1)) S_valid :=
        hf_cont.comp
          ((continuous_fst.comp continuous_snd).add
            ((continuous_const.mul (continuous_fst.comp continuous_fst)).smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).continuousOn
          fun q hq ↦ (shift_mem_cthickening hτk hτk_le hq.2.1 hq.1.1 q.1.2).1
      have hf2 : ContinuousOn (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
          f (q.2.1 - (τ k * q.1.1) • q.1.2.1)) S_valid :=
        hf_cont.comp
          ((continuous_fst.comp continuous_snd).sub
            ((continuous_const.mul (continuous_fst.comp continuous_fst)).smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).continuousOn
          fun q hq ↦ (shift_mem_cthickening hτk hτk_le hq.2.1 hq.1.1 q.1.2).2
      have hΔ_meas : AEStronglyMeasurable
          (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦
            ((n : ℝ) / (2 * τ k)) ^ 2 *
              (f (q.2.1 + (τ k * q.1.1) • q.1.2.1) - f (q.2.1 - (τ k * q.1.1) • q.1.2.1)) ^ 2)
          (((μr.prod μS).prod νh).restrict S_valid) :=
        ((continuousOn_const.mul ((hf1.sub hf2).pow 2)).aestronglyMeasurable
          hS_closed.measurableSet)
      have hK2_meas : AEStronglyMeasurable
          (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦ K q.1.1 ^ 2)
          (((μr.prod μS).prod νh).restrict S_valid) :=
        hK.integrable_sq.aestronglyMeasurable.comp_fst.comp_fst.restrict
      refine (hΔ_meas.mul hK2_meas).congr (ae_of_all _ fun q ↦ ?_)
      simp only [Pi.mul_apply]
      dsimp only [Fdet2, gdet]
      rw [gradientEstimator_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        mem_sphere_zero_iff_norm.mp q.1.2.2, one_pow, mul_one]
      ring
    have hK2_prod_int : Integrable
        (fun q : (ℝ × sphere (0 : E) 1) × (E × ℝ × ℝ) ↦ ‖K q.1.1 ^ 2‖) ((μr.prod μS).prod νh) := by
      have : IsFiniteMeasure νh :=
        Measure.isFiniteMeasure_map P (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω))
      have h1 : Integrable (fun p : ℝ × sphere (0 : E) 1 ↦ ‖K p.1 ^ 2‖) (μr.prod μS) := by
        simpa [mul_one] using hK.integrable_sq.norm.mul_prod (integrable_const (1 : ℝ))
      simpa [mul_one] using h1.mul_prod (integrable_const (1 : ℝ))
    refine (hK2_prod_int.const_mul (((n : ℝ) / τ k * Mf) ^ 2)).mono' hFdet2_meas ?_
    filter_upwards [hae_valid] with q hq
    have hr_icc : q.1.1 ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hq.1
    have hsh := shift_mem_cthickening hτk hτk_le hq.2 hr_icc q.1.2
    have hdiff_le : |f (q.2.1 + (τ k * q.1.1) • q.1.2.1) -
        f (q.2.1 - (τ k * q.1.1) • q.1.2.1)| ≤ 2 * Mf := by
      calc |f (q.2.1 + (τ k * q.1.1) • q.1.2.1) - f (q.2.1 - (τ k * q.1.1) • q.1.2.1)|
          ≤ |f (q.2.1 + (τ k * q.1.1) • q.1.2.1)| +
              |f (q.2.1 - (τ k * q.1.1) • q.1.2.1)| := abs_sub _ _
        _ ≤ Mf + Mf := add_le_add (hMf_bound _ hsh.1) (hMf_bound _ hsh.2)
        _ = 2 * Mf := by ring
    dsimp only [Fdet2, gdet]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), gradientEstimator_def, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, mem_sphere_zero_iff_norm.mp q.1.2.2, one_pow, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq_diff : (f (q.2.1 + (τ k * q.1.1) • q.1.2.1) -
        f (q.2.1 - (τ k * q.1.1) • q.1.2.1)) ^ 2 ≤ (2 * Mf) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    calc (((n : ℝ) / (2 * τ k)) *
            (f (q.2.1 + (τ k * q.1.1) • q.1.2.1) - f (q.2.1 - (τ k * q.1.1) • q.1.2.1)) *
            K q.1.1) ^ 2
        = ((n : ℝ) / (2 * τ k)) ^ 2 *
            (f (q.2.1 + (τ k * q.1.1) • q.1.2.1) - f (q.2.1 - (τ k * q.1.1) • q.1.2.1)) ^ 2 *
            K q.1.1 ^ 2 := by ring
      _ ≤ ((n : ℝ) / (2 * τ k)) ^ 2 * (2 * Mf) ^ 2 * K q.1.1 ^ 2 := by gcongr
      _ = ((n : ℝ) / τ k * Mf) ^ 2 * K q.1.1 ^ 2 := by field_simp [hτk.ne']
  -- Integrability and bound on `Fnoise2` on `(μr.prod μS).prod νh`
  have hξ_diff_sq_P : Integrable (fun ω ↦ (ξ k ω - ξ' k ω) ^ 2) P := by
    have h1 : Integrable (fun ω ↦ (ξ k ω) ^ 2) P := (hnoise.memLp_xi k hk).integrable_sq
    have h2 : Integrable (fun ω ↦ (ξ' k ω) ^ 2) P := (hnoise.memLp_xi' k hk).integrable_sq
    have hmeas : AEStronglyMeasurable (fun ω ↦ (ξ k ω - ξ' k ω) ^ 2) P :=
      ((hnoise.memLp_xi k hk).aestronglyMeasurable.sub
        (hnoise.memLp_xi' k hk).aestronglyMeasurable).pow 2
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hmeas (ae_of_all P fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ξ k ω - ξ' k ω))]
    nlinarith [sq_nonneg (ξ k ω + ξ' k ω)]
  have hξ_diff_sq_ν_aesm : AEStronglyMeasurable (fun h : E × ℝ × ℝ ↦ (h.2.1 - h.2.2) ^ 2) νh :=
    (((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd)).pow 2).aestronglyMeasurable
  have hξ_diff_sq_ν : Integrable (fun h : E × ℝ × ℝ ↦ (h.2.1 - h.2.2) ^ 2) νh :=
    (integrable_map_measure hξ_diff_sq_ν_aesm hmeas_hist).mpr hξ_diff_sq_P
  have hK2_prod_μ : Integrable (fun p : ℝ × sphere (0 : E) 1 ↦ K p.1 ^ 2) (μr.prod μS) := by
    simpa [mul_one] using hK.integrable_sq.mul_prod (integrable_const (1 : ℝ))
  have hFnoise2_int : Integrable Fnoise2 ((μr.prod μS).prod νh) :=
    (hK2_prod_μ.mul_prod hξ_diff_sq_ν).const_mul ((n : ℝ) ^ 2 / (4 * (τ k) ^ 2))
  have hFnoise2_le : ∫ q, Fnoise2 q ∂((μr.prod μS).prod νh) ≤
      (1 / 2 : ℝ) * (Polynomial.polyakTsybakovKappaSq K * (finrank ℝ E : ℝ) ^ 2 * σ ^ 2 /
        (τ k) ^ 2) := by
    have hmul1 : (fun p : ℝ × sphere (0 : E) 1 ↦ K p.1 ^ 2) =
        fun p ↦ K p.1 ^ 2 * (1 : ℝ) := by ext p; ring
    dsimp only [Fnoise2, νh]
    rw [integral_const_mul,
      integral_prod_mul (fun p : ℝ × sphere (0 : E) 1 ↦ K p.1 ^ 2)
        (fun h : E × ℝ × ℝ ↦ (h.2.1 - h.2.2) ^ 2) (μ := μr.prod μS),
      hmul1,
      integral_prod_mul (fun r₀ : ℝ ↦ K r₀ ^ 2) (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ))
        (μ := μr) (ν := μS),
      integral_const, probReal_univ, one_smul, mul_one,
      Polynomial.integral_sq_eq_polyakTsybakovKappaSq_div_two K,
      integral_map hmeas_hist
        (by fun_prop : AEStronglyMeasurable (fun h : E × ℝ × ℝ ↦ (h.2.1 - h.2.2) ^ 2) _)]
    have hξ_sum_le : ∫ ω, (ξ k ω - ξ' k ω) ^ 2 ∂P ≤ 4 * σ ^ 2 := by
      have h1 : Integrable (fun ω ↦ (ξ k ω) ^ 2) P := (hnoise.memLp_xi k hk).integrable_sq
      have h2 : Integrable (fun ω ↦ (ξ' k ω) ^ 2) P := (hnoise.memLp_xi' k hk).integrable_sq
      calc ∫ ω, (ξ k ω - ξ' k ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (ξ k ω) ^ 2 + 2 * (ξ' k ω) ^ 2) ∂P := by
              refine integral_mono hξ_diff_sq_P ((h1.const_mul 2).add (h2.const_mul 2)) fun ω ↦ ?_
              nlinarith [sq_nonneg (ξ k ω + ξ' k ω)]
        _ = 2 * ∫ ω, (ξ k ω) ^ 2 ∂P + 2 * ∫ ω, (ξ' k ω) ^ 2 ∂P := by
              rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
                integral_const_mul]
        _ ≤ 2 * σ ^ 2 + 2 * σ ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hnoise.integral_xi_sq_le k hk) (by norm_num))
                (mul_le_mul_of_nonneg_left (hnoise.integral_xi'_sq_le k hk) (by norm_num))
        _ = 4 * σ ^ 2 := by ring
    have hκ_nonneg : 0 ≤ Polynomial.polyakTsybakovKappaSq K :=
      Polynomial.polyakTsybakovKappaSq_nonneg K
    calc ((n : ℝ) ^ 2 / (4 * (τ k) ^ 2)) *
          ((Polynomial.polyakTsybakovKappaSq K / 2) * ∫ ω, (ξ k ω - ξ' k ω) ^ 2 ∂P)
        ≤ ((n : ℝ) ^ 2 / (4 * (τ k) ^ 2)) *
            ((Polynomial.polyakTsybakovKappaSq K / 2) * (4 * σ ^ 2)) := by
          gcongr
      _ = (1 / 2 : ℝ) * (Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2 / (τ k) ^ 2) := by
          field_simp [hτk.ne']
  -- Bound on `Fdet2` via `deterministic_second_moment_bound`
  have hFdet2_le : ∫ q, Fdet2 q ∂((μr.prod μS).prod νh) ≤
      (2 / 3 : ℝ) * shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
        (finrank ℝ E : ℝ) * G ^ 2 := by
    have : IsProbabilityMeasure νh :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hmeas_hist MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have h_ae_h : ∀ᵐ h : E × ℝ × ℝ ∂νh, h.1 ∈ Q := by
      rw [ae_map_iff hmeas_hist (hQ_compact.isClosed.preimage continuous_fst).measurableSet]
      exact ae_of_all P fun ω ↦ hx_prev ω
    set C_det2 : ℝ :=
      (2 / 3 : ℝ) * shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
        (finrank ℝ E : ℝ) * G ^ 2
    rw [integral_prod_symm _ hFdet2_int]
    refine (integral_mono_ae hFdet2_int.integral_prod_right
      (integrable_const C_det2) ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    filter_upwards [h_ae_h] with h hh
    have hsub_ball : closedBall h.1 (τ k) ⊆ Metric.cthickening τmax Q := fun y hy ↦
      Metric.mem_cthickening_of_dist_le y h.1 τmax Q hh
        ((Metric.mem_closedBall.mp hy).trans hτk_le)
    dsimp only [Fdet2, gdet, n, μr, μS, C_det2]
    exact deterministic_second_moment_bound hn hK hτk hG
      (fun y hy w hw ↦ hf_lip y (hsub_ball hy) w (hsub_ball hw))
  -- Combine `(3 / 2) * Fdet2` and `3 * Fnoise2` on `P`
  have hFdet2_meas_map : AEStronglyMeasurable Fdet2 (P.map φ) := by
    rw [hpush]
    exact hFdet2_int.aestronglyMeasurable
  have hFnoise2_meas_map : AEStronglyMeasurable Fnoise2 (P.map φ) := by
    rw [hpush]
    exact hFnoise2_int.aestronglyMeasurable
  have hFdet2_P : Integrable (fun ω ↦ Fdet2 (φ ω)) P := by
    refine (integrable_map_measure hFdet2_meas_map hmeas_φ).mp ?_
    rwa [hpush]
  have hFnoise2_P : Integrable (fun ω ↦ Fnoise2 (φ ω)) P := by
    refine (integrable_map_measure hFnoise2_meas_map hmeas_φ).mp ?_
    rwa [hpush]
  have hgk_meas : AEStronglyMeasurable (fun ω ↦ ‖gk ω‖ ^ 2) P :=
    aestronglyMeasurable_gradientEstimator_norm_sq hQ_compact hf_cont hK hnoise hk
      hτk hτk_le hx_prev
  have hgk_int : Integrable (fun ω ↦ ‖gk ω‖ ^ 2) P := by
    refine ((hFdet2_P.const_mul (3 / 2 : ℝ)).add (hFnoise2_P.const_mul 3)).mono' hgk_meas
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpointwise_sq ω
  calc ∫ ω, ‖gk ω‖ ^ 2 ∂P
      ≤ ∫ ω, ((3 / 2 : ℝ) * Fdet2 (φ ω) + 3 * Fnoise2 (φ ω)) ∂P :=
          integral_mono hgk_int ((hFdet2_P.const_mul (3 / 2 : ℝ)).add (hFnoise2_P.const_mul 3))
            hpointwise_sq
    _ = (3 / 2 : ℝ) * ∫ ω, Fdet2 (φ ω) ∂P + 3 * ∫ ω, Fnoise2 (φ ω) ∂P := by
          rw [integral_add (hFdet2_P.const_mul (3 / 2 : ℝ)) (hFnoise2_P.const_mul 3),
            integral_const_mul, integral_const_mul]
    _ = (3 / 2 : ℝ) * ∫ q, Fdet2 q ∂((μr.prod μS).prod νh) +
          3 * ∫ q, Fnoise2 q ∂((μr.prod μS).prod νh) := by
          rw [← integral_map hmeas_φ hFdet2_meas_map,
            ← integral_map hmeas_φ hFnoise2_meas_map, hpush]
    _ ≤ (3 / 2 : ℝ) * ((2 / 3 : ℝ) * shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
          (finrank ℝ E : ℝ) * G ^ 2) +
        3 * ((1 / 2 : ℝ) * (Polynomial.polyakTsybakovKappaSq K * (finrank ℝ E : ℝ) ^ 2 * σ ^ 2 /
          (τ k) ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hFdet2_le (by norm_num))
            (mul_le_mul_of_nonneg_left hFnoise2_le (by norm_num))
    _ = shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
          (finrank ℝ E : ℝ) * G ^ 2 +
        (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (finrank ℝ E : ℝ) ^ 2 * σ ^ 2 /
          (τ k) ^ 2 := by
          ring

end ProbabilisticBounds

end

end Papers.arxiv_2101_03821
