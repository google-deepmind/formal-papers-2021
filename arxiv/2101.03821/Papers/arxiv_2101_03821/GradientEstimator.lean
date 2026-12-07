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

public import PaperLib.Probability.Concentration.SphericalFourthMoment
public import Papers.arxiv_2101_03821.Definitions

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Descent Inequality, Bias Bound, and Second-Moment Bound (`arXiv:2101.03821v2`)

Formalizes the deterministic foundations for Steps 1–3 of the proof of Theorem 1 in Vasilii
Novitskii and Alexander Gasnikov, *Improved Exploiting Higher Order Smoothness in Derivative-free
Optimization and Continuous Bandit* (`arXiv:2101.03821v2`, 2021) (lifted to expectations under
`AdversarialNoiseAssumptions` in `Papers.arxiv_2101_03821.ProbabilisticBounds`):

1. **One-step projected strong-convex descent and Jensen averaging**:
   `Papers.arxiv_2101_03821.strongConvexOn_sub_le_inner_gradient`,
   `Papers.arxiv_2101_03821.one_step_projected_strongConvex_bound`, and
   `Papers.arxiv_2101_03821.convexOn_averagedIterate_sub_le`.
2. **Deterministic spherical and kernel expectations**:
   `Papers.arxiv_2101_03821.integral_inner_smul_uniformSphereMeasure`,
   `Papers.arxiv_2101_03821.abs_integral_inner_uniformSphereMeasure_le`,
   `Papers.arxiv_2101_03821.deterministic_bias_inner_bound`,
   `Papers.arxiv_2101_03821.shamirConstantStar`, and
   `Papers.arxiv_2101_03821.deterministic_second_moment_bound`.

## Source correspondence

* `main.tex` (`arXiv:2101.03821v2`):
  - Section 2.2 (lines 312–315) and Theorem 1 Step 1 (eqs. (8)–(11), lines 425–452):
    `strongConvexOn_sub_le_inner_gradient`, `one_step_projected_strongConvex_bound`,
    `convexOn_averagedIterate_sub_le`.
  - Theorem 1 Step 2 (eqs. (13)–(21), lines 454–497):
    `integral_inner_smul_uniformSphereMeasure`, `abs_integral_inner_uniformSphereMeasure_le`,
    `deterministic_bias_inner_bound` (lifted in `ProbabilisticBounds.expected_bias_inner_bound`).
  - Theorem 1 Step 3 (eqs. (23)–(31), lines 499–540):
    `shamirConstantStar`, `deterministic_second_moment_bound`
    (lifted in `ProbabilisticBounds.expected_gradientEstimator_norm_sq_le`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2101_03821

/-! ### 1. One-Step Projected Strong-Convex Descent and Jensen Averaging -/

section DeterministicDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient inequality for a `γ`-strongly convex function `f` on a convex set `Q`:
`f(x) - f(y) ≤ ⟪∇ f(x), x - y⟫ - (γ / 2) * ‖x - y‖ ^ 2` for all `x, y ∈ Q`. -/
theorem strongConvexOn_sub_le_inner_gradient {Q : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Q γ f) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hdiff : DifferentiableAt ℝ f x) :
    f x - f y ≤ ⟪gradient f x, x - y⟫_ℝ - (γ / 2) * ‖x - y‖ ^ 2 := by
  have hslope : Tendsto (fun t : ℝ ↦ (f (x + t • (y - x)) - f x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (⟪gradient f x, y - x⟫_ℝ)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (⟪gradient f x, y - x⟫_ℝ) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      have hdiff0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
        simpa using hdiff.hasFDerivAt
      have hcomp := hdiff0.comp_hasDerivAt (0 : ℝ) hline
      change HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (fderiv ℝ f x (y - x)) 0 at hcomp
      have hgrad : fderiv ℝ f (x + (0 : ℝ) • (y - x)) (y - x) = ⟪gradient f x, y - x⟫_ℝ := by
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      simpa [hgrad] using hcomp
    have hslope_ne := hd.tendsto_slope_zero
    simp only [zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] at hslope_ne
    have hslope_gt := hslope_ne.mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    simpa using hslope_gt
  have hlim_rhs : Tendsto (fun t : ℝ ↦ f y - f x - (1 - t) * (γ / 2) * ‖x - y‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (f y - f x - (γ / 2) * ‖x - y‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ f y - f x - (1 - t) * (γ / 2) * ‖x - y‖ ^ 2) := by
      fun_prop
    have hlim := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using hlim
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (f (x + t • (y - x)) - f x) / t ≤ f y - f x - (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rcases ht with ⟨ht0, ht1⟩
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hsc := hf.2 hx hy (by linarith : 0 ≤ 1 - t) ht0.le (by ring : (1 - t) + t = 1)
    rw [hcomb] at hsc
    simp only [smul_eq_mul] at hsc
    rw [div_le_iff₀ ht0]
    nlinarith
  have hle := le_of_tendsto_of_tendsto hslope hlim_rhs hev
  have hneg : ⟪gradient f x, y - x⟫_ℝ = -⟪gradient f x, x - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- One-step deterministic bound for projected strong-convex descent (`eq. (10)`):
for `x_k, x ∈ Q`, `0 < α_k`, and
`x_{k+1} = GameTheory.hilbertProjection Q ... (x_k - α_k • g̃_k)`,
`f(x_k) - f(x) ≤ ⟪∇ f(x_k) - g̃_k, x_k - x⟫ + (‖x_k - x‖^2 - ‖x_{k+1} - x‖^2)/(2 α_k)
  + (α_k / 2) ‖g̃_k‖^2 - (γ / 2) ‖x_k - x‖^2`. -/
theorem one_step_projected_strongConvex_bound {Q : Set E} (hQ_ne : Q.Nonempty)
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) {γ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Q γ f) {xk x : E} (hxk : xk ∈ Q) (hx : x ∈ Q)
    (hdiff : DifferentiableAt ℝ f xk) (gk : E) {αk : ℝ} (hαk : 0 < αk) :
    let xnext := GameTheory.hilbertProjection Q hQ_ne hQ_closed.isComplete hQ_conv (xk - αk • gk)
    f xk - f x ≤
      ⟪gradient f xk - gk, xk - x⟫_ℝ +
        (‖xk - x‖ ^ 2 - ‖xnext - x‖ ^ 2) / (2 * αk) +
        (αk / 2) * ‖gk‖ ^ 2 -
        (γ / 2) * ‖xk - x‖ ^ 2 := by
  intro xnext
  have hproj : ‖xnext - x‖ ^ 2 ≤ ‖(xk - αk • gk) - x‖ ^ 2 := by
    have hdist : dist xnext x ≤ dist (xk - αk • gk) x := by
      have hlip :=
        (GameTheory.lipschitzWith_one_hilbertProjection
          Q hQ_ne hQ_closed.isComplete hQ_conv).dist_le_mul (xk - αk • gk) x
      rwa [NNReal.coe_one, one_mul,
        GameTheory.hilbertProjection_eq_self hQ_ne hQ_closed.isComplete hQ_conv hx] at hlip
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hrew : (xk - αk • gk) - x = (xk - x) - αk • gk := by abel
  have hexp : ‖(xk - αk • gk) - x‖ ^ 2 =
      ‖xk - x‖ ^ 2 - 2 * αk * ⟪gk, xk - x⟫_ℝ + αk ^ 2 * ‖gk‖ ^ 2 := by
    rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm]
    ring
  have h2α : 0 < 2 * αk := by positivity
  have hstep1 : ⟪gk, xk - x⟫_ℝ ≤
      (‖xk - x‖ ^ 2 - ‖xnext - x‖ ^ 2) / (2 * αk) + (αk / 2) * ‖gk‖ ^ 2 := by
    have hmul : 2 * αk *
        ((‖xk - x‖ ^ 2 - ‖xnext - x‖ ^ 2) / (2 * αk) + (αk / 2) * ‖gk‖ ^ 2) =
        (‖xk - x‖ ^ 2 - ‖xnext - x‖ ^ 2) + αk ^ 2 * ‖gk‖ ^ 2 := by
      rw [mul_add, mul_div_cancel₀ _ h2α.ne']
      ring
    nlinarith
  have hsc := strongConvexOn_sub_le_inner_gradient hf hxk hx hdiff
  have hinner_split : ⟪gradient f xk, xk - x⟫_ℝ =
      ⟪gradient f xk - gk, xk - x⟫_ℝ + ⟪gk, xk - x⟫_ℝ := by
    rw [inner_sub_left]
    ring
  linarith

omit [CompleteSpace E] in
/-- Jensen's inequality for the averaged estimator `averagedIterate x N ω` (Section 2.2):
if `f` is convex on `Q` and `x k ω ∈ Q` for all `k < N` (`1 ≤ N`), then
`f (averagedIterate x N ω) - f xStar ≤ (1 / N) * ∑ k ∈ Finset.range N, (f (x k ω) - f xStar)`. -/
theorem convexOn_averagedIterate_sub_le {Ω : Type*} {Q : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ Q f) {x : ℕ → Ω → E} {N : ℕ} (hN : 1 ≤ N) {ω : Ω}
    (hx : ∀ k ∈ Finset.range N, x k ω ∈ Q) (xStar : E) :
    f (averagedIterate x N ω) - f xStar ≤
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, (f (x k ω) - f xStar) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ k ∈ Finset.range N, (1 / (N : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hN_pos.ne']
  have hjensen := hf.map_sum_le (fun _ _ ↦ by positivity) hsum_w hx
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  rw [averagedIterate_def, Finset.smul_sum]
  have hsub : ∑ k ∈ Finset.range N, (f (x k ω) - f xStar) =
      (∑ k ∈ Finset.range N, f (x k ω)) - (N : ℝ) * f xStar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsub]
  have hmul : (1 / (N : ℝ)) * ((∑ k ∈ Finset.range N, f (x k ω)) - (N : ℝ) * f xStar) =
      (1 / (N : ℝ)) * (∑ k ∈ Finset.range N, f (x k ω)) - f xStar := by
    field_simp [hN_pos.ne']
  linarith

end DeterministicDescent

/-! ### 2. Deterministic Spherical and Kernel Expectations -/

section DeterministicKernelExpectations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Shamir's composite constant `c^* = 3 * shamirSphereConst < 9` appearing in Theorem 1. -/
@[expose] noncomputable def shamirConstantStar : ℝ :=
  3 * shamirSphereConst

/-- Definitional formula for `shamirConstantStar`. -/
theorem shamirConstantStar_def : shamirConstantStar = 3 * shamirSphereConst := rfl

/-- `shamirConstantStar` is strictly positive. -/
@[simp]
theorem shamirConstantStar_pos : 0 < shamirConstantStar := by
  rw [shamirConstantStar_def]
  exact mul_pos (by norm_num) shamirSphereConst_pos

/-- `shamirConstantStar` is strictly less than `9` (`shamirSphereConst < 3`). -/
theorem shamirConstantStar_lt_nine : shamirConstantStar < 9 := by
  rw [shamirConstantStar_def]
  linarith [shamirSphereConst_lt_three]

/-- Vector spherical second-moment identity:
`∫ e, ⟪v, e.1⟫ • e.1 ∂uniformSphereMeasure E = (1 / n) • v`. -/
theorem integral_inner_smul_uniformSphereMeasure (v : E) :
    ∫ e : sphere (0 : E) 1, ⟪v, e.1⟫_ℝ • e.1 ∂uniformSphereMeasure E =
      (1 / (finrank ℝ E : ℝ)) • v := by
  refine ext_inner_left ℝ fun u ↦ ?_
  have hint_fn : Integrable (fun e : sphere (0 : E) 1 ↦ ⟪v, e.1⟫_ℝ • e.1)
      (uniformSphereMeasure E) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact (continuous_const.inner continuous_subtype_val).smul continuous_subtype_val
  change (innerSL ℝ u) (∫ e : sphere (0 : E) 1, ⟪v, e.1⟫_ℝ • e.1 ∂uniformSphereMeasure E) =
    (innerSL ℝ u) ((1 / (finrank ℝ E : ℝ)) • v)
  rw [← (innerSL ℝ u).integral_comp_comm hint_fn]
  have hpt : (fun e : sphere (0 : E) 1 ↦ (innerSL ℝ u) (⟪v, e.1⟫_ℝ • e.1)) =
      fun e ↦ ⟪u, e.1⟫_ℝ * ⟪v, e.1⟫_ℝ := by
    ext e
    simp [innerSL_apply_apply, mul_comm]
  rw [hpt, integral_inner_mul_inner_uniformSphereMeasure u v, innerSL_apply_apply,
    inner_smul_right]
  ring

/-- Spherical linear expectation bound:
`|∫ e, ⟪e.1, s⟫ ∂uniformSphereMeasure E| ≤ ‖s‖ / √n` for `1 ≤ Module.finrank ℝ E`. -/
theorem abs_integral_inner_uniformSphereMeasure_le (hn : 1 ≤ finrank ℝ E) (s : E) :
    |∫ e : sphere (0 : E) 1, ⟪e.1, s⟫_ℝ ∂uniformSphereMeasure E| ≤
      ‖s‖ / Real.sqrt (finrank ℝ E : ℝ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set μS := uniformSphereMeasure E
  have hsymm : (fun e : sphere (0 : E) 1 ↦ ⟪e.1, s⟫_ℝ) =
      fun e ↦ ⟪s, e.1⟫_ℝ := funext fun e ↦ (real_inner_comm e.1 s).symm
  rw [hsymm]
  have hcont : Continuous (fun e : sphere (0 : E) 1 ↦ ⟪s, e.1⟫_ℝ) :=
    continuous_const.inner continuous_subtype_val
  have hint1 : Integrable (fun e : sphere (0 : E) 1 ↦ ⟪s, e.1⟫_ℝ) μS :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun e : sphere (0 : E) 1 ↦ ⟪s, e.1⟫_ℝ ^ 2) μS :=
    (hcont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  set m : ℝ := ∫ e : sphere (0 : E) 1, ⟪s, e.1⟫_ℝ ∂μS
  have hvar_nonneg : 0 ≤ ∫ e : sphere (0 : E) 1, (⟪s, e.1⟫_ℝ - m) ^ 2 ∂μS :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsub12 : Integrable (fun e : sphere (0 : E) 1 ↦ ⟪s, e.1⟫_ℝ ^ 2 - 2 * m * ⟪s, e.1⟫_ℝ) μS :=
    hint2.sub (hint1.const_mul (2 * m))
  have hexp : (fun e : sphere (0 : E) 1 ↦ (⟪s, e.1⟫_ℝ - m) ^ 2) =
      fun e ↦ (⟪s, e.1⟫_ℝ ^ 2 - 2 * m * ⟪s, e.1⟫_ℝ) + m ^ 2 := by
    ext e; ring
  rw [hexp, integral_add hsub12 (integrable_const (m ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar_nonneg
  have hm_sq : m ^ 2 ≤ ∫ e : sphere (0 : E) 1, ⟪s, e.1⟫_ℝ ^ 2 ∂μS := by
    change 0 ≤ (∫ e : sphere (0 : E) 1, ⟪s, e.1⟫_ℝ ^ 2 ∂μS) - 2 * m * m + m ^ 2 at hvar_nonneg
    nlinarith
  have hsecond : ∫ e : sphere (0 : E) 1, ⟪s, e.1⟫_ℝ ^ 2 ∂μS = ‖s‖ ^ 2 / (finrank ℝ E : ℝ) := by
    have hsq_fn : (fun e : sphere (0 : E) 1 ↦ ⟪s, e.1⟫_ℝ ^ 2) =
        fun e ↦ ⟪s, e.1⟫_ℝ * ⟪s, e.1⟫_ℝ := funext fun e ↦ sq _
    rw [hsq_fn, integral_inner_mul_inner_uniformSphereMeasure s s, real_inner_self_eq_norm_sq]
  rw [hsecond] at hm_sq
  have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr (by omega)
  have hsqrt := Real.sqrt_le_sqrt hm_sq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (sq_nonneg ‖s‖), Real.sqrt_sq (norm_nonneg s)] at hsqrt
  exact hsqrt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shift_mem_closedBall_of_mem_Icc {z : E} {τ r : ℝ} (hτ : 0 < τ)
    (hr : r ∈ Icc (-1 : ℝ) 1) (e : sphere (0 : E) 1) :
    z + (τ * r) • e.1 ∈ closedBall z τ ∧ z - (τ * r) • e.1 ∈ closedBall z τ := by
  have hr_abs : |r| ≤ 1 := abs_le.mpr hr
  have hnorm : ‖(τ * r) • e.1‖ ≤ τ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hτ,
      mem_sphere_zero_iff_norm.mp e.2, mul_one]
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_self_add_left]
    exact hnorm
  · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hnorm

private lemma integrable_prod_mul_of_continuousOn_Icc {g : ℝ → ℝ}
    (hg : Integrable g (uniformMeasure (-1) 1)) {φ : ℝ × sphere (0 : E) 1 → ℝ}
    (hφ : ContinuousOn φ (Icc (-1 : ℝ) 1 ×ˢ univ))
    (hφ_meas : AEStronglyMeasurable φ ((uniformMeasure (-1) 1).prod (uniformSphereMeasure E))) :
    Integrable (fun p : ℝ × sphere (0 : E) 1 ↦ g p.1 * φ p)
      ((uniformMeasure (-1) 1).prod (uniformSphereMeasure E)) := by
  set μr := uniformMeasure (-1) 1
  set μS := uniformSphereMeasure E
  have hcomp : IsCompact (Icc (-1 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : E) 1))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hφ
  set M₀ : ℝ := max M 0
  have hdom_int : Integrable (fun p : ℝ × sphere (0 : E) 1 ↦ M₀ * ‖g p.1‖) (μr.prod μS) := by
    have h1 : Integrable (fun r : ℝ ↦ M₀ * ‖g r‖) μr := hg.norm.const_mul M₀
    have h2 : Integrable (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) μS := integrable_const 1
    simpa [mul_one] using h1.mul_prod h2
  refine hdom_int.mono' ((hg.aestronglyMeasurable.comp_fst).mul hφ_meas) ?_
  have hae_r : ∀ᵐ p : ℝ × sphere (0 : E) 1 ∂(μr.prod μS), p.1 ∈ Ioc (-1 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      ae_mem_Ioc_uniformMeasure
  filter_upwards [hae_r] with p hp
  have hp_mem : p ∈ Icc (-1 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : E) 1)) :=
    ⟨Ioc_subset_Icc_self hp, mem_univ _⟩
  have hφ_le : ‖φ p‖ ≤ M₀ := (hM p hp_mem).trans (le_max_left M 0)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
  calc ‖g p.1‖ * ‖φ p‖ ≤ ‖g p.1‖ * M₀ := mul_le_mul_of_nonneg_left hφ_le (norm_nonneg _)
    _ = M₀ * ‖g p.1‖ := by ring

/-- Deterministic bias inner-product bound (`eqs. (13)–(21)`):
under `(uniformMeasure (-1) 1).prod (uniformSphereMeasure E)` at a fixed point `z ∈ Q`,
`|𝔼_{r,e}[⟪∇ f(z) - g̃_det(z, r, e), z - xStar⟫]| ≤ κ_β * L * √n * τ^(β - 1) * ‖z - xStar‖`. -/
theorem deterministic_bias_inner_bound (hn : 1 ≤ finrank ℝ E) {U : Set E} {β L : ℝ}
    (hβ : 2 < β) (hL : 0 ≤ L) {f : E → ℝ} (hf : IsHigherOrderHolderSmoothOn U β L f)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K) {τ : ℝ} (hτ : 0 < τ)
    {z : E} (hz_ball : closedBall z τ ⊆ U) (xStar : E) :
    |∫ p : ℝ × sphere (0 : E) 1,
        ⟪gradient f z -
            gradientEstimator (finrank ℝ E) K τ p.1 p.2
              (f (z + (τ * p.1) • p.2.1)) (f (z - (τ * p.1) • p.2.1)),
          z - xStar⟫_ℝ
        ∂((uniformMeasure (-1) 1).prod (uniformSphereMeasure E))| ≤
      Polynomial.polyakTsybakovKappaBeta β K * L * Real.sqrt (finrank ℝ E : ℝ) *
        τ ^ (β - 1) * ‖z - xStar‖ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set n : ℕ := finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set l : ℕ := ⌈β⌉₊ - 1
  have hl2 : 2 ≤ l := by
    have hlt : 2 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ)
    omega
  set μr := uniformMeasure (-1) 1
  set μS := uniformSphereMeasure E
  let gdet : ℝ → sphere (0 : E) 1 → E := fun r e ↦
    gradientEstimator n K τ r e (f (z + (τ * r) • e.1)) (f (z - (τ * r) • e.1))
  let D : ℕ → sphere (0 : E) 1 → ℝ := fun j e ↦
    iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ e.1)
  let Rrem : ℝ → sphere (0 : E) 1 → ℝ := fun r e ↦
    (1 / 2 : ℝ) * (taylorRemainderAt f l z ((τ * r) • e.1) -
      taylorRemainderAt f l z ((-(τ * r)) • e.1))
  have hpointwise : ∀ r : ℝ, ∀ e : sphere (0 : E) 1,
      ⟪gdet r e, z - xStar⟫_ℝ =
        (n : ℝ) * (r * K r) * (⟪gradient f z, e.1⟫_ℝ * ⟪e.1, z - xStar⟫_ℝ) +
        (∑ j ∈ Finset.Icc 2 l,
          ((n : ℝ) / (2 * τ)) * (1 - (-1 : ℝ) ^ j) * (τ ^ j / (j.factorial : ℝ)) *
            (r ^ j * K r) * (D j e * ⟪e.1, z - xStar⟫_ℝ)) +
        ((n : ℝ) / τ) * (Rrem r e * K r * ⟪e.1, z - xStar⟫_ℝ) := by
    intro r e
    have ht1 := apply_add_smul_eq_taylor (f := f) (by omega : 1 ≤ l) z e.1 (τ * r)
    have ht2 : f (z - (τ * r) • e.1) =
        f z + (-(τ * r)) * ⟪gradient f z, e.1⟫_ℝ +
          (∑ j ∈ Finset.Icc 2 l,
            ((-(τ * r)) ^ j / (j.factorial : ℝ)) * D j e) +
          taylorRemainderAt f l z ((-(τ * r)) • e.1) := by
      have hneg_smul : z - (τ * r) • e.1 = z + (-(τ * r)) • e.1 := by rw [neg_smul, sub_eq_add_neg]
      rw [hneg_smul]
      exact apply_add_smul_eq_taylor (f := f) (by omega : 1 ≤ l) z e.1 (-(τ * r))
    have hdiff_f : f (z + (τ * r) • e.1) - f (z - (τ * r) • e.1) =
        2 * τ * r * ⟪gradient f z, e.1⟫_ℝ +
          (∑ j ∈ Finset.Icc 2 l,
            (1 - (-1 : ℝ) ^ j) * (τ ^ j * r ^ j / (j.factorial : ℝ)) * D j e) +
          2 * Rrem r e := by
      rw [ht1, ht2]
      have hsum_sub :
          (∑ j ∈ Finset.Icc 2 l, ((τ * r) ^ j / (j.factorial : ℝ)) * D j e) -
          (∑ j ∈ Finset.Icc 2 l, ((-(τ * r)) ^ j / (j.factorial : ℝ)) * D j e) =
          ∑ j ∈ Finset.Icc 2 l,
            (1 - (-1 : ℝ) ^ j) * (τ ^ j * r ^ j / (j.factorial : ℝ)) * D j e := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hneg_pow : (-(τ * r)) ^ j = (-1 : ℝ) ^ j * (τ ^ j * r ^ j) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
        rw [mul_pow, hneg_pow]
        ring
      dsimp only [Rrem]
      linarith
    have hlin : ∀ a b c : ℝ,
        ((n : ℝ) / (2 * τ)) * (a + b + c) * K r * ⟪e.1, z - xStar⟫_ℝ =
          ((n : ℝ) / (2 * τ)) * a * K r * ⟪e.1, z - xStar⟫_ℝ +
          ((n : ℝ) / (2 * τ)) * b * K r * ⟪e.1, z - xStar⟫_ℝ +
          ((n : ℝ) / (2 * τ)) * c * K r * ⟪e.1, z - xStar⟫_ℝ := fun _ _ _ ↦ by ring
    rw [show ⟪gdet r e, z - xStar⟫_ℝ =
        ((n : ℝ) / (2 * τ)) * (f (z + (τ * r) • e.1) - f (z - (τ * r) • e.1)) * K r *
          ⟪e.1, z - xStar⟫_ℝ by
        simp only [gdet, gradientEstimator_def, inner_smul_left, RCLike.conj_to_real]]
    rw [hdiff_f, hlin, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1
      · field_simp [hτ.ne']
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hτ.ne']
    · field_simp [hτ.ne']
  have hD_cont : ∀ j : ℕ, Continuous (D j) := fun j ↦
    (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ ↦ continuous_subtype_val)
  have hinner_e_cont : Continuous (fun e : sphere (0 : E) 1 ↦ ⟪e.1, z - xStar⟫_ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hinner_grad_cont : Continuous (fun e : sphere (0 : E) 1 ↦ ⟪gradient f z, e.1⟫_ℝ) :=
    continuous_const.inner continuous_subtype_val
  -- Term 1: first-order gradient term integrates to `⟪gradient f z, z - xStar⟫`
  have hint1 : Integrable
      (fun p : ℝ × sphere (0 : E) 1 ↦
        (n : ℝ) * (p.1 * K p.1) * (⟪gradient f z, p.2.1⟫_ℝ * ⟪p.2.1, z - xStar⟫_ℝ))
      (μr.prod μS) := by
    have hr : Integrable (fun r : ℝ ↦ (n : ℝ) * (r * K r)) μr :=
      (hK.integrable.bdd_mul measurable_id.aestronglyMeasurable
        (ae_mem_Ioc_uniformMeasure.mono fun r hr ↦ by
          simp only [id_eq, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hr.1], hr.2⟩)).const_mul _
    have he : Integrable (fun e : sphere (0 : E) 1 ↦ ⟪gradient f z, e.1⟫_ℝ * ⟪e.1, z - xStar⟫_ℝ)
        μS :=
      (hinner_grad_cont.mul hinner_e_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa [mul_assoc] using hr.mul_prod he
  have hval1 : ∫ p : ℝ × sphere (0 : E) 1,
      (n : ℝ) * (p.1 * K p.1) * (⟪gradient f z, p.2.1⟫_ℝ * ⟪p.2.1, z - xStar⟫_ℝ) ∂(μr.prod μS) =
      ⟪gradient f z, z - xStar⟫_ℝ := by
    have hprod := integral_prod_mul
      (fun r : ℝ ↦ (n : ℝ) * (r * K r))
      (fun e : sphere (0 : E) 1 ↦ ⟪gradient f z, e.1⟫_ℝ * ⟪e.1, z - xStar⟫_ℝ)
      (μ := μr) (ν := μS)
    have hsymm_e : (fun e : sphere (0 : E) 1 ↦ ⟪gradient f z, e.1⟫_ℝ * ⟪e.1, z - xStar⟫_ℝ) =
        fun e ↦ ⟪gradient f z, e.1⟫_ℝ * ⟪z - xStar, e.1⟫_ℝ :=
      funext fun e ↦ by rw [real_inner_comm e.1 (z - xStar)]
    rw [hprod, integral_const_mul, hK.integral_mul_eq_one, mul_one, hsymm_e,
      integral_inner_mul_inner_uniformSphereMeasure]
    change (n : ℝ) * (⟪gradient f z, z - xStar⟫_ℝ / (n : ℝ)) = ⟪gradient f z, z - xStar⟫_ℝ
    exact mul_div_cancel₀ _ hn_pos.ne'
  -- Term 2: intermediate polynomial terms `2 ≤ j ≤ l` integrate to `0`
  have hint2_j : ∀ j ∈ Finset.Icc 2 l, Integrable
      (fun p : ℝ × sphere (0 : E) 1 ↦
        ((n : ℝ) / (2 * τ)) * (1 - (-1 : ℝ) ^ j) * (τ ^ j / (j.factorial : ℝ)) *
          (p.1 ^ j * K p.1) * (D j p.2 * ⟪p.2.1, z - xStar⟫_ℝ))
      (μr.prod μS) := by
    intro j _
    have hr_pow : Integrable (fun r : ℝ ↦ r ^ j * K r) μr :=
      hK.integrable.bdd_mul (measurable_id.pow_const j).aestronglyMeasurable
        (ae_mem_Ioc_uniformMeasure.mono fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          have habs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
          exact pow_le_one₀ (abs_nonneg r) habs)
    have hr := hr_pow.const_mul
      (((n : ℝ) / (2 * τ)) * (1 - (-1 : ℝ) ^ j) * (τ ^ j / (j.factorial : ℝ)))
    have he : Integrable (fun e : sphere (0 : E) 1 ↦ D j e * ⟪e.1, z - xStar⟫_ℝ) μS :=
      ((hD_cont j).mul hinner_e_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa [mul_assoc] using hr.mul_prod he
  have hval2 : ∫ p : ℝ × sphere (0 : E) 1,
      (∑ j ∈ Finset.Icc 2 l,
        ((n : ℝ) / (2 * τ)) * (1 - (-1 : ℝ) ^ j) * (τ ^ j / (j.factorial : ℝ)) *
          (p.1 ^ j * K p.1) * (D j p.2 * ⟪p.2.1, z - xStar⟫_ℝ)) ∂(μr.prod μS) = 0 := by
    rw [integral_finsetSum _ hint2_j]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjl⟩
    have hjβ : (j : ℝ) < β :=
      (Nat.cast_le.mpr hjl).trans_lt (Polynomial.cast_nat_ceil_sub_one_lt (by linarith))
    have hprod := integral_prod_mul
      (fun r : ℝ ↦ ((n : ℝ) / (2 * τ)) * (1 - (-1 : ℝ) ^ j) * (τ ^ j / (j.factorial : ℝ)) *
        (r ^ j * K r))
      (fun e : sphere (0 : E) 1 ↦ D j e * ⟪e.1, z - xStar⟫_ℝ)
      (μ := μr) (ν := μS)
    rw [hprod, integral_const_mul, hK.integral_pow_mul_eq_zero j hj2 hjβ, mul_zero, zero_mul]
  -- Term 3: Taylor remainder term
  have hint3 : Integrable
      (fun p : ℝ × sphere (0 : E) 1 ↦
        ((n : ℝ) / τ) * (Rrem p.1 p.2 * K p.1 * ⟪p.2.1, z - xStar⟫_ℝ))
      (μr.prod μS) := by
    have hf_cont : ContinuousOn f (closedBall z τ) := hf.1.continuousOn.mono hz_ball
    have hR_cont : ContinuousOn (fun p : ℝ × sphere (0 : E) 1 ↦ Rrem p.1 p.2)
        (Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (sphere (0 : E) 1))) := by
      have h1 : ContinuousOn (fun p : ℝ × sphere (0 : E) 1 ↦ f (z + (τ * p.1) • p.2.1))
          (Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (sphere (0 : E) 1))) :=
        hf_cont.comp (continuous_const.add
          ((continuous_const.mul continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))).continuousOn
          fun p hp ↦ (shift_mem_closedBall_of_mem_Icc hτ hp.1 p.2).1
      have h2 : ContinuousOn (fun p : ℝ × sphere (0 : E) 1 ↦ f (z - (τ * p.1) • p.2.1))
          (Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (sphere (0 : E) 1))) :=
        hf_cont.comp (continuous_const.sub
          ((continuous_const.mul continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))).continuousOn
          fun p hp ↦ (shift_mem_closedBall_of_mem_Icc hτ hp.1 p.2).2
      have hpoly : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦
          ∑ j ∈ Finset.range (l + 1),
            (1 / (j.factorial : ℝ)) *
              iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ (τ * p.1) • p.2.1)) := by
        fun_prop
      have hpoly_neg : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦
          ∑ j ∈ Finset.range (l + 1),
            (1 / (j.factorial : ℝ)) *
              iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ (-(τ * p.1)) • p.2.1)) := by
        fun_prop
      have heq : (fun p : ℝ × sphere (0 : E) 1 ↦ Rrem p.1 p.2) =
          fun p ↦ (1 / 2 : ℝ) *
            ((f (z + (τ * p.1) • p.2.1) -
              ∑ j ∈ Finset.range (l + 1),
                (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ (τ * p.1) • p.2.1)) -
            (f (z - (τ * p.1) • p.2.1) -
              ∑ j ∈ Finset.range (l + 1),
                (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ (-(τ * p.1)) • p.2.1))) := by
        ext p; simp [Rrem, taylorRemainderAt_def, neg_smul, ← sub_eq_add_neg]
      rw [heq]
      exact continuousOn_const.mul ((h1.sub hpoly.continuousOn).sub (h2.sub hpoly_neg.continuousOn))
    have hR_meas : AEStronglyMeasurable (fun p : ℝ × sphere (0 : E) 1 ↦ Rrem p.1 p.2)
        (μr.prod μS) := by
      have hae : ∀ᵐ p : ℝ × sphere (0 : E) 1 ∂(μr.prod μS),
          p ∈ Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (sphere (0 : E) 1)) := by
        filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          ae_mem_Ioc_uniformMeasure] with p hp
        exact ⟨Ioc_subset_Icc_self hp, mem_univ _⟩
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact hR_cont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    have hrew3 : (fun p : ℝ × sphere (0 : E) 1 ↦
        ((n : ℝ) / τ) * (Rrem p.1 p.2 * K p.1 * ⟪p.2.1, z - xStar⟫_ℝ)) =
        fun p ↦ K p.1 * (((n : ℝ) / τ) * Rrem p.1 p.2 * ⟪p.2.1, z - xStar⟫_ℝ) := by
      ext p; ring
    rw [hrew3]
    exact integrable_prod_mul_of_continuousOn_Icc hK.integrable
      ((continuousOn_const.mul hR_cont).mul (hinner_e_cont.comp continuous_snd).continuousOn)
      ((aestronglyMeasurable_const.mul hR_meas).mul
        (hinner_e_cont.comp continuous_snd).aestronglyMeasurable)
  -- Combine all three terms
  let f1 : ℝ × sphere (0 : E) 1 → ℝ := fun p ↦
    (n : ℝ) * (p.1 * K p.1) * (⟪gradient f z, p.2.1⟫_ℝ * ⟪p.2.1, z - xStar⟫_ℝ)
  let f2 : ℝ × sphere (0 : E) 1 → ℝ := fun p ↦
    ∑ j ∈ Finset.Icc 2 l,
      ((n : ℝ) / (2 * τ)) * (1 - (-1 : ℝ) ^ j) * (τ ^ j / (j.factorial : ℝ)) *
        (p.1 ^ j * K p.1) * (D j p.2 * ⟪p.2.1, z - xStar⟫_ℝ)
  let f3 : ℝ × sphere (0 : E) 1 → ℝ := fun p ↦
    ((n : ℝ) / τ) * (Rrem p.1 p.2 * K p.1 * ⟪p.2.1, z - xStar⟫_ℝ)
  have hfun_eq : (fun p : ℝ × sphere (0 : E) 1 ↦ ⟪gradient f z - gdet p.1 p.2, z - xStar⟫_ℝ) =
      fun p ↦ ⟪gradient f z, z - xStar⟫_ℝ - (f1 p + f2 p + f3 p) := by
    ext p
    rw [inner_sub_left, hpointwise]
  have hint_gdet : Integrable (fun p ↦ f1 p + f2 p + f3 p) (μr.prod μS) :=
    (hint1.add (integrable_finsetSum _ hint2_j)).add hint3
  have hz_mem : z ∈ U := hz_ball (mem_closedBall_self hτ.le)
  have hrem_bound : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ e : sphere (0 : E) 1,
      |Rrem r e| ≤ L * (τ * |r|) ^ β := by
    intro r hr e
    have hr_icc : r ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hr
    have hballs := shift_mem_closedBall_of_mem_Icc (z := z) hτ hr_icc e
    have hb1 := abs_taylorRemainderAt_le hf hz_mem (hz_ball hballs.1)
    have hneg_eq : z + (-(τ * r)) • e.1 = z - (τ * r) • e.1 := by rw [neg_smul, sub_eq_add_neg]
    have hb2 := abs_taylorRemainderAt_le hf hz_mem (hz_ball (hneg_eq ▸ hballs.2))
    have hnorm1 : ‖(τ * r) • e.1‖ = τ * |r| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hτ,
        mem_sphere_zero_iff_norm.mp e.2, mul_one]
    have hnorm2 : ‖(-(τ * r)) • e.1‖ = τ * |r| := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hτ,
        mem_sphere_zero_iff_norm.mp e.2, mul_one]
    rw [hnorm1] at hb1
    rw [hnorm2] at hb2
    dsimp only [Rrem]
    calc |(1 / 2 : ℝ) * (taylorRemainderAt f l z ((τ * r) • e.1) -
            taylorRemainderAt f l z ((-(τ * r)) • e.1))|
        = (1 / 2 : ℝ) * |taylorRemainderAt f l z ((τ * r) • e.1) -
            taylorRemainderAt f l z ((-(τ * r)) • e.1)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (|taylorRemainderAt f l z ((τ * r) • e.1)| +
            |taylorRemainderAt f l z ((-(τ * r)) • e.1)|) := by
          gcongr; exact abs_sub _ _
      _ ≤ (1 / 2 : ℝ) * (L * (τ * |r|) ^ β + L * (τ * |r|) ^ β) := by linarith
      _ = L * (τ * |r|) ^ β := by ring
  have hint3_unscaled : Integrable
      (fun p : ℝ × sphere (0 : E) 1 ↦ Rrem p.1 p.2 * K p.1 * ⟪p.2.1, z - xStar⟫_ℝ)
      (μr.prod μS) := by
    have hmul := hint3.const_mul (τ / (n : ℝ))
    have hfun : (fun p : ℝ × sphere (0 : E) 1 ↦
        (τ / (n : ℝ)) * (((n : ℝ) / τ) * (Rrem p.1 p.2 * K p.1 * ⟪p.2.1, z - xStar⟫_ℝ))) =
        fun p ↦ Rrem p.1 p.2 * K p.1 * ⟪p.2.1, z - xStar⟫_ℝ := by
      ext p; field_simp [hτ.ne', hn_pos.ne']
    rwa [hfun] at hmul
  -- Integrate Term 3 via Fubini over `r` then `e`
  have hterm3_eq : ∫ p : ℝ × sphere (0 : E) 1, f3 p ∂(μr.prod μS) =
      ((n : ℝ) / τ) * ∫ r : ℝ, K r *
        (∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS) ∂μr := by
    dsimp only [f3]
    rw [integral_const_mul, integral_prod _ hint3_unscaled]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only
    have hrew_e : (fun e : sphere (0 : E) 1 ↦ Rrem r e * K r * ⟪e.1, z - xStar⟫_ℝ) =
        fun e ↦ K r * (Rrem r e * ⟪e.1, z - xStar⟫_ℝ) := by ext e; ring
    rw [hrew_e, integral_const_mul]
  -- Bound the integral over `r` and `e`
  have hinner_int_bound : ∀ r ∈ Ioc (-1 : ℝ) 1,
      |K r * ∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS| ≤
        (L * τ ^ β * (‖z - xStar‖ / Real.sqrt (n : ℝ))) * (|r| ^ β * |K r|) := by
    intro r hr
    have hR_cont_e : Continuous (fun e : sphere (0 : E) 1 ↦ Rrem r e) := by
      have hf_cont : ContinuousOn f (closedBall z τ) := hf.1.continuousOn.mono hz_ball
      have hr_icc : r ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hr
      have h1 : Continuous (fun e : sphere (0 : E) 1 ↦ f (z + (τ * r) • e.1)) :=
        hf_cont.comp_continuous
          (continuous_const.add (continuous_const.smul continuous_subtype_val))
          fun e ↦ (shift_mem_closedBall_of_mem_Icc (z := z) hτ hr_icc e).1
      have h2 : Continuous (fun e : sphere (0 : E) 1 ↦ f (z - (τ * r) • e.1)) :=
        hf_cont.comp_continuous
          (continuous_const.sub (continuous_const.smul continuous_subtype_val))
          fun e ↦ (shift_mem_closedBall_of_mem_Icc (z := z) hτ hr_icc e).2
      have hpoly1 : Continuous (fun e : sphere (0 : E) 1 ↦
          ∑ j ∈ Finset.range (l + 1),
            (1 / (j.factorial : ℝ)) *
              iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ (τ * r) • e.1)) := by
        fun_prop
      have hpoly2 : Continuous (fun e : sphere (0 : E) 1 ↦
          ∑ j ∈ Finset.range (l + 1),
            (1 / (j.factorial : ℝ)) *
              iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ (-(τ * r)) • e.1)) := by
        fun_prop
      have heq : (fun e : sphere (0 : E) 1 ↦ Rrem r e) =
          fun e ↦ (1 / 2 : ℝ) *
            ((f (z + (τ * r) • e.1) -
              ∑ j ∈ Finset.range (l + 1),
                (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ (τ * r) • e.1)) -
            (f (z - (τ * r) • e.1) -
              ∑ j ∈ Finset.range (l + 1),
                (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j f z (fun _ : Fin j ↦ (-(τ * r)) • e.1))) := by
        ext e; simp [Rrem, taylorRemainderAt_def, neg_smul, ← sub_eq_add_neg]
      rw [heq]
      exact continuous_const.mul ((h1.sub hpoly1).sub (h2.sub hpoly2))
    have he_int : Integrable (fun e : sphere (0 : E) 1 ↦ Rrem r e * ⟪e.1, z - xStar⟫_ℝ) μS :=
      (hR_cont_e.mul hinner_e_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcs_e : |∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS| ≤
        L * (τ * |r|) ^ β * (‖z - xStar‖ / Real.sqrt (n : ℝ)) := by
      have hsq1 : Integrable (fun e : sphere (0 : E) 1 ↦ (Rrem r e) ^ 2) μS :=
        (hR_cont_e.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hsq2 : Integrable (fun e : sphere (0 : E) 1 ↦ ⟪e.1, z - xStar⟫_ℝ ^ 2) μS :=
        (hinner_e_cont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      -- Cauchy-Schwarz `(∫ f g)^2 ≤ (∫ f^2) * (∫ g^2)`
      have hcs_sq : (∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS) ^ 2 ≤
          (∫ e : sphere (0 : E) 1, (Rrem r e) ^ 2 ∂μS) *
          (∫ e : sphere (0 : E) 1, ⟪e.1, z - xStar⟫_ℝ ^ 2 ∂μS) := by
        set A := ∫ e : sphere (0 : E) 1, (Rrem r e) ^ 2 ∂μS
        set B := ∫ e : sphere (0 : E) 1, ⟪e.1, z - xStar⟫_ℝ ^ 2 ∂μS
        set C := ∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS
        have hnonneg : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := fun t ↦ by
          have h0 : 0 ≤ ∫ e : sphere (0 : E) 1, (Rrem r e * t - ⟪e.1, z - xStar⟫_ℝ) ^ 2 ∂μS :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hsub12 : Integrable
              (fun e : sphere (0 : E) 1 ↦
                t ^ 2 * (Rrem r e) ^ 2 - 2 * t * (Rrem r e * ⟪e.1, z - xStar⟫_ℝ)) μS :=
            (hsq1.const_mul (t ^ 2)).sub (he_int.const_mul (2 * t))
          have hexp : (fun e : sphere (0 : E) 1 ↦ (Rrem r e * t - ⟪e.1, z - xStar⟫_ℝ) ^ 2) =
              fun e ↦ (t ^ 2 * (Rrem r e) ^ 2 -
                2 * t * (Rrem r e * ⟪e.1, z - xStar⟫_ℝ)) + ⟪e.1, z - xStar⟫_ℝ ^ 2 := by
            ext e; ring
          rw [hexp, integral_add hsub12 hsq2,
            integral_sub (hsq1.const_mul (t ^ 2)) (he_int.const_mul (2 * t)),
            integral_const_mul, integral_const_mul] at h0
          change 0 ≤ t ^ 2 * A - 2 * t * C + B at h0
          linarith
        rcases eq_or_ne A 0 with hA0 | hAne
        · have hC0 : C = 0 := by
            by_contra hCne
            have hneg := hnonneg ((B + 1) / (2 * C))
            rw [hA0, zero_mul, zero_sub] at hneg
            have h2C : 2 * C ≠ 0 := by positivity
            have hsimp : 2 * C * ((B + 1) / (2 * C)) = B + 1 := mul_div_cancel₀ _ h2C
            linarith
          rw [hC0, hA0]; norm_num
        · have hApos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hAne)
          have hmin := hnonneg (C / A)
          have hmulA := mul_nonneg hApos.le hmin
          have hsimp : A * (A * (C / A) ^ 2 - 2 * C * (C / A) + B) = A * B - C ^ 2 := by
            field_simp [hApos.ne']; ring
          linarith
      have hA_le : ∫ e : sphere (0 : E) 1, (Rrem r e) ^ 2 ∂μS ≤ (L * (τ * |r|) ^ β) ^ 2 := by
        refine (integral_mono hsq1 (integrable_const _) fun e ↦ ?_).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
        calc (Rrem r e) ^ 2 = |Rrem r e| ^ 2 := (sq_abs _).symm
          _ ≤ (L * (τ * |r|) ^ β) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hrem_bound r hr e) 2
      have hB_eq : ∫ e : sphere (0 : E) 1, ⟪e.1, z - xStar⟫_ℝ ^ 2 ∂μS =
          ‖z - xStar‖ ^ 2 / (n : ℝ) := by
        have hsq_fn : (fun e : sphere (0 : E) 1 ↦ ⟪e.1, z - xStar⟫_ℝ ^ 2) =
            fun e ↦ ⟪z - xStar, e.1⟫_ℝ * ⟪z - xStar, e.1⟫_ℝ := funext fun e ↦ by
          rw [real_inner_comm e.1 (z - xStar), sq]
        rw [hsq_fn, integral_inner_mul_inner_uniformSphereMeasure, real_inner_self_eq_norm_sq]
      rw [hB_eq] at hcs_sq
      have hprod_le : (∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS) ^ 2 ≤
          (L * (τ * |r|) ^ β * (‖z - xStar‖ / Real.sqrt (n : ℝ))) ^ 2 := by
        calc (∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS) ^ 2
            ≤ (L * (τ * |r|) ^ β) ^ 2 * (‖z - xStar‖ ^ 2 / (n : ℝ)) :=
              hcs_sq.trans (mul_le_mul_of_nonneg_right hA_le (by positivity))
          _ = (L * (τ * |r|) ^ β * (‖z - xStar‖ / Real.sqrt (n : ℝ))) ^ 2 := by
              rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
      have hsqrt := Real.sqrt_le_sqrt hprod_le
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hsqrt
    rw [abs_mul]
    rw [Real.mul_rpow hτ.le (abs_nonneg r)] at hcs_e
    calc |K r| * |∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS|
        ≤ |K r| * (L * (τ ^ β * |r| ^ β) * (‖z - xStar‖ / Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hcs_e (abs_nonneg _)
      _ = (L * τ ^ β * (‖z - xStar‖ / Real.sqrt (n : ℝ))) * (|r| ^ β * |K r|) := by ring
  -- Integrate over `r` against `μr`
  have hr_outer_int : Integrable
      (fun r : ℝ ↦ K r * ∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS) μr := by
    have h1 := hint3_unscaled.integral_prod_left
    have heq : (fun r : ℝ ↦ ∫ e : sphere (0 : E) 1, Rrem r e * K r * ⟪e.1, z - xStar⟫_ℝ ∂μS) =
        fun r ↦ K r * ∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS := by
      ext r
      have hrew : (fun e : sphere (0 : E) 1 ↦ Rrem r e * K r * ⟪e.1, z - xStar⟫_ℝ) =
          fun e ↦ K r * (Rrem r e * ⟪e.1, z - xStar⟫_ℝ) := by ext e; ring
      rw [hrew, integral_const_mul]
    rwa [heq] at h1
  have houter_le : |∫ r : ℝ, K r * ∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS ∂μr| ≤
      (L * τ ^ β * (‖z - xStar‖ / Real.sqrt (n : ℝ))) *
        (Polynomial.polyakTsybakovKappaBeta β K / 2) := by
    rw [← Polynomial.integral_abs_rpow_mul_abs_eq_polyakTsybakovKappaBeta_div_two β K,
      ← integral_const_mul, ← Real.norm_eq_abs]
    calc ‖∫ r : ℝ, K r * ∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS ∂μr‖
        ≤ ∫ r : ℝ, ‖K r * ∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS‖ ∂μr :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r : ℝ, (L * τ ^ β * (‖z - xStar‖ / Real.sqrt (n : ℝ))) * (|r| ^ β * |K r|) ∂μr := by
          refine integral_mono_ae hr_outer_int.norm
            (hK.integrable_abs_rpow_mul_abs.const_mul _) ?_
          filter_upwards [ae_mem_Ioc_uniformMeasure] with r hr
          simpa [Real.norm_eq_abs] using hinner_int_bound r hr
  -- Put everything together
  have : IsProbabilityMeasure μr := isProbabilityMeasure_uniformMeasure (by norm_num)
  have hadd12 : Integrable (fun p ↦ f1 p + f2 p) (μr.prod μS) :=
    hint1.add (integrable_finsetSum _ hint2_j)
  have hint_gdet_val : ∫ p : ℝ × sphere (0 : E) 1, (f1 p + f2 p + f3 p) ∂(μr.prod μS) =
      ⟪gradient f z, z - xStar⟫_ℝ + ∫ p : ℝ × sphere (0 : E) 1, f3 p ∂(μr.prod μS) := by
    rw [integral_add hadd12 hint3, integral_add hint1 (integrable_finsetSum _ hint2_j),
      hval1, hval2, add_zero]
  rw [hfun_eq, integral_sub (integrable_const _) hint_gdet, integral_const, probReal_univ, one_smul,
    hint_gdet_val]
  have hcancel : ⟪gradient f z, z - xStar⟫_ℝ -
      (⟪gradient f z, z - xStar⟫_ℝ + ∫ p : ℝ × sphere (0 : E) 1, f3 p ∂(μr.prod μS)) =
      -((n : ℝ) / τ) * ∫ r : ℝ, K r *
        (∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS) ∂μr := by
    rw [hterm3_eq]; ring
  rw [hcancel, abs_mul, abs_neg, abs_of_pos (div_pos hn_pos hτ)]
  have hτ_pow : τ ^ β / τ = τ ^ (β - 1) := by
    rw [Real.rpow_sub hτ, Real.rpow_one]
  have hn_sqrt : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
    Real.div_sqrt
  calc ((n : ℝ) / τ) *
        |∫ r : ℝ, K r * ∫ e : sphere (0 : E) 1, Rrem r e * ⟪e.1, z - xStar⟫_ℝ ∂μS ∂μr|
      ≤ ((n : ℝ) / τ) * ((L * τ ^ β * (‖z - xStar‖ / Real.sqrt (n : ℝ))) *
          (Polynomial.polyakTsybakovKappaBeta β K / 2)) :=
        mul_le_mul_of_nonneg_left houter_le (by positivity)
    _ = (1 / 2 : ℝ) * (Polynomial.polyakTsybakovKappaBeta β K * L *
          ((n : ℝ) / Real.sqrt (n : ℝ)) * (τ ^ β / τ) * ‖z - xStar‖) := by ring
    _ = (1 / 2 : ℝ) * (Polynomial.polyakTsybakovKappaBeta β K * L *
          Real.sqrt (n : ℝ) * τ ^ (β - 1) * ‖z - xStar‖) := by rw [hn_sqrt, hτ_pow]
    _ ≤ Polynomial.polyakTsybakovKappaBeta β K * L * Real.sqrt (n : ℝ) *
          τ ^ (β - 1) * ‖z - xStar‖ := by
        have hnonneg : 0 ≤ Polynomial.polyakTsybakovKappaBeta β K * L *
            Real.sqrt (n : ℝ) * τ ^ (β - 1) * ‖z - xStar‖ := by
          have := Polynomial.polyakTsybakovKappaBeta_nonneg β K
          positivity
        linarith

/-- Deterministic second-moment bound (`eqs. (24)–(31)`):
under `(uniformMeasure (-1) 1).prod (uniformSphereMeasure E)` at a fixed point `z ∈ Q`,
`𝔼_{r,e}[‖g̃_det(z, r, e)‖^2] ≤ (2 / 3) * c^* * κ * n * G^2`. -/
theorem deterministic_second_moment_bound (hn : 1 ≤ finrank ℝ E) {β : ℝ} {K : ℝ → ℝ}
    (hK : IsPolyakTsybakovKernel β K) {τ : ℝ} (hτ : 0 < τ) {z : E} {G : ℝ} (hG : 0 ≤ G)
    {f : E → ℝ}
    (hf_lip : ∀ y ∈ closedBall z τ, ∀ w ∈ closedBall z τ, |f y - f w| ≤ G * ‖y - w‖) :
    ∫ p : ℝ × sphere (0 : E) 1,
        ‖gradientEstimator (finrank ℝ E) K τ p.1 p.2
            (f (z + (τ * p.1) • p.2.1)) (f (z - (τ * p.1) • p.2.1))‖ ^ 2
        ∂((uniformMeasure (-1) 1).prod (uniformSphereMeasure E)) ≤
      (2 / 3 : ℝ) * shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
        (finrank ℝ E : ℝ) * G ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set n : ℕ := finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set μr := uniformMeasure (-1) 1
  set μS := uniformSphereMeasure E
  let Δf : ℝ → sphere (0 : E) 1 → ℝ := fun r e ↦
    f (z + (τ * r) • e.1) - f (z - (τ * r) • e.1)
  have hnorm_sq : ∀ r : ℝ, ∀ e : sphere (0 : E) 1,
      ‖gradientEstimator n K τ r e (f (z + (τ * r) • e.1)) (f (z - (τ * r) • e.1))‖ ^ 2 =
        ((n : ℝ) ^ 2 / (4 * τ ^ 2)) * (K r ^ 2 * (Δf r e) ^ 2) := by
    intro r e
    rw [gradientEstimator_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mem_sphere_zero_iff_norm.mp e.2, one_pow, mul_one]
    dsimp only [Δf]
    ring
  have hf_cont : ContinuousOn f (closedBall z τ) := by
    rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
    intro x ε hε
    rcases eq_or_ne G 0 with rfl | hGne
    · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
      simpa [Real.dist_eq] using (hf_lip y.1 y.2 x.1 x.2).trans_lt (by simpa using hε)
    · have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hGne)
      refine ⟨ε / G, div_pos hε hGpos, fun y hy ↦ ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm] at hy
      rw [Real.dist_eq]
      calc |f y.1 - f x.1| ≤ G * ‖y.1 - x.1‖ := hf_lip y.1 y.2 x.1 x.2
        _ < G * (ε / G) := mul_lt_mul_of_pos_left hy hGpos
        _ = ε := mul_div_cancel₀ ε hGpos.ne'
  have hΔ_cont : ContinuousOn (fun p : ℝ × sphere (0 : E) 1 ↦ (Δf p.1 p.2) ^ 2)
      (Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (sphere (0 : E) 1))) := by
    have h1 : ContinuousOn (fun p : ℝ × sphere (0 : E) 1 ↦ f (z + (τ * p.1) • p.2.1))
        (Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (sphere (0 : E) 1))) :=
      hf_cont.comp (continuous_const.add
        ((continuous_const.mul continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))).continuousOn
        fun p hp ↦ (shift_mem_closedBall_of_mem_Icc hτ hp.1 p.2).1
    have h2 : ContinuousOn (fun p : ℝ × sphere (0 : E) 1 ↦ f (z - (τ * p.1) • p.2.1))
        (Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (sphere (0 : E) 1))) :=
      hf_cont.comp (continuous_const.sub
        ((continuous_const.mul continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))).continuousOn
        fun p hp ↦ (shift_mem_closedBall_of_mem_Icc hτ hp.1 p.2).2
    exact (h1.sub h2).pow 2
  have hΔ_meas : AEStronglyMeasurable (fun p : ℝ × sphere (0 : E) 1 ↦ (Δf p.1 p.2) ^ 2)
      (μr.prod μS) := by
    have hae : ∀ᵐ p : ℝ × sphere (0 : E) 1 ∂(μr.prod μS),
        p ∈ Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (sphere (0 : E) 1)) := by
      filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        ae_mem_Ioc_uniformMeasure] with p hp
      exact ⟨Ioc_subset_Icc_self hp, mem_univ _⟩
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hΔ_cont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hint_prod : Integrable (fun p : ℝ × sphere (0 : E) 1 ↦ K p.1 ^ 2 * (Δf p.1 p.2) ^ 2)
      (μr.prod μS) :=
    integrable_prod_mul_of_continuousOn_Icc hK.integrable_sq hΔ_cont hΔ_meas
  have hinner_le : ∀ r ∈ Ioc (-1 : ℝ) 1,
      K r ^ 2 * ∫ e : sphere (0 : E) 1, (Δf r e) ^ 2 ∂μS ≤
        (4 * shamirSphereConst * τ ^ 2 * G ^ 2 / (n : ℝ)) * K r ^ 2 := by
    intro r hr
    have hr_icc : r ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hr
    have hr_abs : |r| ≤ 1 := abs_le.mpr hr_icc
    have hball_sub : closedBall z |τ * r| ⊆ closedBall z τ := by
      refine closedBall_subset_closedBall ?_
      rw [abs_mul, abs_of_pos hτ]
      nlinarith
    have hshamir := integral_shift_sub_sq_uniformSphereMeasure_le (E := E) hn z (τ * r) hG
      fun y hy w hw ↦ hf_lip y (hball_sub hy) w (hball_sub hw)
    have hr_sq_le : (τ * r) ^ 2 ≤ τ ^ 2 := by
      calc (τ * r) ^ 2 = τ ^ 2 * |r| ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ τ ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hr_abs 2)
              (sq_nonneg τ)
        _ = τ ^ 2 := by ring
    have he_le : ∫ e : sphere (0 : E) 1, (Δf r e) ^ 2 ∂μS ≤
        4 * shamirSphereConst * τ ^ 2 * G ^ 2 / (n : ℝ) := by
      refine hshamir.trans ?_
      have h4c : 0 < shamirSphereConst := shamirSphereConst_pos
      gcongr
    calc K r ^ 2 * ∫ e : sphere (0 : E) 1, (Δf r e) ^ 2 ∂μS
        ≤ K r ^ 2 * (4 * shamirSphereConst * τ ^ 2 * G ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left he_le (sq_nonneg _)
      _ = (4 * shamirSphereConst * τ ^ 2 * G ^ 2 / (n : ℝ)) * K r ^ 2 := by ring
  have hr_outer_int : Integrable
      (fun r : ℝ ↦ K r ^ 2 * ∫ e : sphere (0 : E) 1, (Δf r e) ^ 2 ∂μS) μr := by
    have h1 := hint_prod.integral_prod_left
    have heq : (fun r : ℝ ↦ ∫ e : sphere (0 : E) 1, K r ^ 2 * (Δf r e) ^ 2 ∂μS) =
        fun r ↦ K r ^ 2 * ∫ e : sphere (0 : E) 1, (Δf r e) ^ 2 ∂μS :=
      funext fun r ↦ integral_const_mul _ _
    rwa [heq] at h1
  simp_rw [hnorm_sq]
  rw [integral_const_mul, integral_prod _ hint_prod]
  have houter_le : ∫ r : ℝ, (∫ e : sphere (0 : E) 1, K r ^ 2 * (Δf r e) ^ 2 ∂μS) ∂μr ≤
      (4 * shamirSphereConst * τ ^ 2 * G ^ 2 / (n : ℝ)) *
        (Polynomial.polyakTsybakovKappaSq K / 2) := by
    have hrew_r : (fun r : ℝ ↦ ∫ e : sphere (0 : E) 1, K r ^ 2 * (Δf r e) ^ 2 ∂μS) =
        fun r ↦ K r ^ 2 * ∫ e : sphere (0 : E) 1, (Δf r e) ^ 2 ∂μS :=
      funext fun r ↦ integral_const_mul _ _
    rw [hrew_r, ← Polynomial.integral_sq_eq_polyakTsybakovKappaSq_div_two K, ← integral_const_mul]
    refine integral_mono_ae hr_outer_int (hK.integrable_sq.const_mul _) ?_
    filter_upwards [ae_mem_Ioc_uniformMeasure] with r hr
    exact hinner_le r hr
  calc ((n : ℝ) ^ 2 / (4 * τ ^ 2)) *
        ∫ r : ℝ, (∫ e : sphere (0 : E) 1, K r ^ 2 * (Δf r e) ^ 2 ∂μS) ∂μr
      ≤ ((n : ℝ) ^ 2 / (4 * τ ^ 2)) *
          ((4 * shamirSphereConst * τ ^ 2 * G ^ 2 / (n : ℝ)) *
            (Polynomial.polyakTsybakovKappaSq K / 2)) :=
        mul_le_mul_of_nonneg_left houter_le (by positivity)
    _ = (1 / 6 : ℝ) * shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
          (n : ℝ) * G ^ 2 := by
        rw [shamirConstantStar_def]
        field_simp [hτ.ne', hn_pos.ne']
        ring
    _ ≤ (2 / 3 : ℝ) * shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
          (n : ℝ) * G ^ 2 := by
        have hnonneg : 0 ≤ shamirConstantStar * Polynomial.polyakTsybakovKappaSq K *
            (n : ℝ) * G ^ 2 := by
          have hcs : 0 < shamirConstantStar := shamirConstantStar_pos
          have hκ := Polynomial.polyakTsybakovKappaSq_nonneg K
          positivity
        linarith

end DeterministicKernelExpectations

end Papers.arxiv_2101_03821

