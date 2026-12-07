module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Lattimore, Botao Hao, "Bandit Phase
   Retrieval", arXiv:2106.01660 (v2), https://arxiv.org/abs/2106.01660. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2106_01660.Defs
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.Gaussian.Support
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Bandit Phase Retrieval: Spherical Moments, Information Gain, Anti-Concentration, and Cap Bounds

This module formalizes the rotational invariance, exact second and fourth spherical moments,
information-gain and unknown-radius variance identities, subspace sphere anti-concentration, and
spherical cap concentration bounds for *Bandit Phase Retrieval* (`arXiv:2106.01660v2`).

## Main declarations

- `Papers.arxiv_2106_01660.stdGaussianVecMeasure_eq_stdGaussian`,
  `Papers.arxiv_2106_01660.map_linearIsometryEquiv_stdGaussianVecMeasure`,
  `Papers.arxiv_2106_01660.map_linearIsometryEquiv_uniformSphereMeasure`,
  `Papers.arxiv_2106_01660.exists_linearIsometryEquiv_apply_eq_norm_smul_stdBasisVec`,
  `Papers.arxiv_2106_01660.map_inner_uniformSphereMeasure_eq_map_norm_mul_coord`,
  `Papers.arxiv_2106_01660.map_inner_uniformSphereMeasure_eq_map_inner_norm_smul_stdBasisVec`:
  orthogonal invariance of `stdGaussianVecMeasure` and `uniformSphereMeasure` and reduction of
  linear projections $\langle a, \theta \rangle$ to single-coordinate projections $\|a\| \theta_k$.
- `Papers.arxiv_2106_01660.integral_inner_sq_uniformSphereMeasure`,
  `Papers.arxiv_2106_01660.integral_inner_sq_uniformSphereMeasure_le`,
  `Papers.arxiv_2106_01660.integral_inner_pow_four_uniformSphereMeasure`,
  `Papers.arxiv_2106_01660.integral_inner_pow_four_uniformSphereMeasure_le`:
  exact second moment $\mathbb{E}[\langle a, \theta \rangle^2] = \|a\|^2 r^2 / d$ and fourth moment
  $\mathbb{E}[\langle a, \theta \rangle^4] = 3 \|a\|^4 r^4 / (d^2 + 2d)$ under
  $\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)$.
- `Papers.arxiv_2106_01660.eqn_information_gain`,
  `Papers.arxiv_2106_01660.eqn_information_gain_le`,
  `Papers.arxiv_2106_01660.bayesian_initial_action_regret`,
  `Papers.arxiv_2106_01660.bayesian_initial_action_regret_ge`,
  `Papers.arxiv_2106_01660.unknown_radius_reward_mean`,
  `Papers.arxiv_2106_01660.unknown_radius_reward_variance`,
  `Papers.arxiv_2106_01660.unknown_radius_reward_variance_of_norm_eq_one`:
  information-gain Taylor approximation identity, initial Bayesian action regret, and mean and
  variance of single-round observations under uniform spherical exploration.
- `Papers.arxiv_2106_01660.sphereAntiConcConst`,
  `Papers.arxiv_2106_01660.sphereAntiConcConst_pos`,
  `Papers.arxiv_2106_01660.lem_sphere`,
  `Papers.arxiv_2106_01660.lem_sphere_three_mul`,
  `Papers.arxiv_2106_01660.lem_sphere_subspace_proj`:
  subspace unit-sphere anti-concentration (``) and its $3\tau^2 / 2$ projection
  corollary under standard Lean axioms.
- `Papers.arxiv_2106_01660.stdGaussianSeqMeasure_first_sq_ge_three_quarters_le`,
  `Papers.arxiv_2106_01660.uniformSphereMeasure_inner_sq_ge_three_quarters_le`,
  `Papers.arxiv_2106_01660.uniformSphereMeasure_inner_sq_gt_three_quarters_le`:
  exponential cap concentration $\mathbb{P}(\langle a, \theta \rangle^2 \ge \frac{3}{4} r^2) \le
  \exp(-3d / 16)$ for $d \ge 8$ and $a \in \mathbb{B}^d_1$.

## Source correspondence

Corresponds to `rank-1.tex` and
`lower_bound.tex`:
- Section 3 (``, ``, lines 320–355):
  `eqn_information_gain`, `eqn_information_gain_le`, `bayesian_initial_action_regret`,
  `bayesian_initial_action_regret_ge`.
- Section 5 (``, Step 5, lines 581–605): `lem_sphere_subspace_proj`.
- Section 7 (`lower_bound.tex`, lines 23–25) and Appendix C (``, lines 865–915):
  `integral_inner_sq_uniformSphereMeasure`, `integral_inner_pow_four_uniformSphereMeasure`,
  `stdGaussianSeqMeasure_first_sq_ge_three_quarters_le`,
  `uniformSphereMeasure_inner_sq_ge_three_quarters_le`.
- Section 8 (``, lines 648–654): `unknown_radius_reward_mean`,
  `unknown_radius_reward_variance`, `unknown_radius_reward_variance_of_norm_eq_one`.
- Appendix A (``, lines 760–776): `sphereAntiConcConst`,
  `sphereAntiConcConst_pos`, `lem_sphere`.

## Formalization Notes

- In Appendix C (`rank-1.tex`, line 912, `arXiv:2106.01660v2`), the displayed second-moment
  formula writes
  $\int_{\mathbb{S}^{d-1}_r} \langle A_t, \theta \rangle^2 \, \mathrm{d}\sigma(\theta) = 1 / d^2$
  and the first equation writes $= 3 r^4 / (d^2 + 2d)$ for arbitrary $A_t \in \mathbb{B}^d_1$. For
  $d = 8$, $r = 1$, and $A_t = e_0 \in \mathbb{B}^8_1$, the second moment equals
  $1 / 8 \ne 1 / 64$ (`appendix_c_second_moment_typo_counterexample`), and for $A_t = 0 \in
  \mathbb{B}^8_1$ the fourth moment equals $0 \ne 3 / 80$
  (`appendix_c_fourth_moment_equality_counterexample`). The exact identities for general
  $A_t \in \mathbb{R}^d$ and sharp upper bounds on $\mathbb{B}^d_1$ are
  $\|A_t\|^2 r^2 / d \le r^2 / d$ (`integral_inner_sq_uniformSphereMeasure`,
  `integral_inner_sq_uniformSphereMeasure_le`) and
  $3 \|A_t\|^4 r^4 / (d^2 + 2d) \le 3 r^4 / (d^2 + 2d)$
  (`integral_inner_pow_four_uniformSphereMeasure`,
  `integral_inner_pow_four_uniformSphereMeasure_le`), matching Section 3 (lines 327, 343) and
  Section 8 (line 651).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Rotational Invariance and Symmetry of Gaussian and Uniform Spherical Measures -/

@[fun_prop]
private lemma measurable_coord_euclideanSpace {d : ℕ} (k : Fin d) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ k) :=
  (EuclideanSpace.proj k).continuous.measurable

/-- `stdGaussianVecMeasure d` coincides with Mathlib's canonical `stdGaussian` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem stdGaussianVecMeasure_eq_stdGaussian (d : ℕ) :
    stdGaussianVecMeasure d = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  simpa [stdGaussianVecMeasure_def, stdGaussianSeqMeasure_def] using
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d))

/-- `stdGaussianVecMeasure d` is a Gaussian measure. -/
instance instIsGaussianStdGaussianVecMeasure (d : ℕ) :
    IsGaussian (stdGaussianVecMeasure d) := by
  rw [stdGaussianVecMeasure_eq_stdGaussian]; infer_instance

/-- In positive dimension $d > 0$, `stdGaussianVecMeasure d` assigns measure zero to singletons. -/
instance instNullSingletonClassStdGaussianVecMeasure {d : ℕ} [NeZero d] :
    NullSingletonClass (stdGaussianVecMeasure d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨stdBasisVec d ⟨0, NeZero.pos d⟩, 0, by
      intro h
      have := congrArg (‖·‖) h
      simp at this⟩⟩
  rw [stdGaussianVecMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_eq_withDensity]
  infer_instance

/-- In positive dimension $d > 0$, a standard Gaussian vector in $\mathbb{R}^d$ is almost surely
non-zero. -/
lemma ae_ne_zero_stdGaussianVecMeasure {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x ∂(stdGaussianVecMeasure d), x ≠ 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  exact (stdGaussianVecMeasure d).ae_ne 0

/-- Orthogonal invariance of `stdGaussianVecMeasure d` under any linear isometric equivalence
$U : \mathbb{R}^d \simeq_{\mathrm{li}} \mathbb{R}^d$. -/
theorem map_linearIsometryEquiv_stdGaussianVecMeasure {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measure.map U (stdGaussianVecMeasure d) = stdGaussianVecMeasure d := by
  rw [stdGaussianVecMeasure_eq_stdGaussian, stdGaussian_map U]

/-- Radial projection `sphereProj d r` commutes with every linear isometric equivalence. -/
lemma linearIsometryEquiv_sphereProj {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    U (sphereProj d r x) = sphereProj d r (U x) := by
  simp [sphereProj_def, map_smul, U.norm_map]

/-- Orthogonal invariance of `uniformSphereMeasure d r` under any linear isometric equivalence
$U : \mathbb{R}^d \simeq_{\mathrm{li}} \mathbb{R}^d$. -/
theorem map_linearIsometryEquiv_uniformSphereMeasure {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Measure.map U (uniformSphereMeasure d r) = uniformSphereMeasure d r := by
  rw [uniformSphereMeasure_def, Measure.map_map U.continuous.measurable (measurable_sphereProj d r)]
  have hcomp : (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∘ sphereProj d r =
      sphereProj d r ∘ U := funext (linearIsometryEquiv_sphereProj U r)
  rw [hcomp, ← Measure.map_map (measurable_sphereProj d r) U.continuous.measurable,
    map_linearIsometryEquiv_stdGaussianVecMeasure U]

/-- For any vector $a \in \mathbb{R}^d$ and any coordinate index $k \in \mathrm{Fin}\, d$, there
exists a Householder reflection linear isometry equivalence
$U : \mathbb{R}^d \simeq_{\mathrm{li}} \mathbb{R}^d$ exchanging $a$ and $\|a\| e_k$, so that
$\langle a, U x \rangle = \|a\| x_k$ for all $x \in \mathbb{R}^d$. -/
theorem exists_linearIsometryEquiv_apply_eq_norm_smul_stdBasisVec {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U a = ‖a‖ • stdBasisVec d k ∧
      U (‖a‖ • stdBasisVec d k) = a ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ⟪a, U x⟫_ℝ = ‖a‖ * x k := by
  let w : EuclideanSpace ℝ (Fin d) := ‖a‖ • stdBasisVec d k
  have hnorm : ‖a‖ = ‖w‖ := by
    simp [w, norm_smul]
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Submodule.reflection (ℝ ∙ (a - w))ᗮ
  have hUa : U a = w := Submodule.reflection_sub hnorm
  have hUw : U w = a := by
    rw [← hUa]
    exact Submodule.reflection_reflection (ℝ ∙ (a - w))ᗮ a
  refine ⟨U, hUa, hUw, fun x ↦ ?_⟩
  calc ⟪a, U x⟫_ℝ
    _ = ⟪U a, U (U x)⟫_ℝ := (U.inner_map_map a (U x)).symm
    _ = ⟪w, x⟫_ℝ := by
      rw [hUa, Submodule.reflection_reflection]
    _ = ‖a‖ * x k := by
      simp [w, real_inner_smul_left]

/-- Under $\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)$, the inner product $\langle a, \theta
\rangle$ has the same distribution as $\|a\| \theta_k$ for every coordinate $k \in \mathrm{Fin}\,
d$. -/
theorem map_inner_uniformSphereMeasure_eq_map_norm_mul_coord {d : ℕ} (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ) (uniformSphereMeasure d r) =
      Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖a‖ * θ k) (uniformSphereMeasure d r) := by
  obtain ⟨U, _, _, hU⟩ := exists_linearIsometryEquiv_apply_eq_norm_smul_stdBasisVec a k
  calc Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ) (uniformSphereMeasure d r)
    _ = Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ)
          (Measure.map U (uniformSphereMeasure d r)) := by
      rw [map_linearIsometryEquiv_uniformSphereMeasure U r]
    _ = Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, U θ⟫_ℝ)
          (uniformSphereMeasure d r) := by
      rw [Measure.map_map (by fun_prop) U.continuous.measurable]; rfl
    _ = Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖a‖ * θ k)
          (uniformSphereMeasure d r) := by
      simp_rw [hU]

/-- Under $\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)$, the inner product $\langle a, \theta
\rangle$ has the same distribution as $\langle \|a\| e_k, \theta \rangle$. -/
theorem map_inner_uniformSphereMeasure_eq_map_inner_norm_smul_stdBasisVec {d : ℕ} (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ) (uniformSphereMeasure d r) =
      Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪‖a‖ • stdBasisVec d k, θ⟫_ℝ)
        (uniformSphereMeasure d r) := by
  simp_rw [real_inner_smul_left, inner_stdBasisVec_left]
  exact map_inner_uniformSphereMeasure_eq_map_norm_mul_coord r a k

/-! ### 2. Exact Second and Fourth Spherical Moments -/

/-- Radial projection onto $\mathbb{S}^{d-1}_r$ factors through unit radial projection followed by
scaling by $r$: `sphereProj d r x = r • sphereProj d 1 x`. -/
lemma sphereProj_eq_smul_sphereProj_one (d : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphereProj d r x = r • sphereProj d 1 x := by
  rw [sphereProj_def, sphereProj_def, smul_smul, div_eq_mul_one_div]

/-- The uniform measure on $\mathbb{S}^{d-1}_r$ is the pushforward of `uniformSphereMeasure d 1`
under scalar multiplication by $r$. -/
theorem uniformSphereMeasure_eq_map_smul (d : ℕ) (r : ℝ) :
    uniformSphereMeasure d r =
      Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ r • θ) (uniformSphereMeasure d 1) := by
  rw [uniformSphereMeasure_def, uniformSphereMeasure_def,
    Measure.map_map (by fun_prop) (measurable_sphereProj d 1)]
  congr 1
  funext x
  exact sphereProj_eq_smul_sphereProj_one d r x

/-- Every point in the range of `sphereProj d r` has norm at most $|r|$. -/
lemma norm_sphereProj_le_abs (d : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖sphereProj d r x‖ ≤ |r| := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [sphereProj_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnorm,
      div_mul_cancel₀ _ hnorm.ne']

/-- Under `uniformSphereMeasure d r`, $\|\theta\| \le |r|$ holds almost everywhere. -/
lemma ae_norm_le_abs_uniformSphereMeasure (d : ℕ) (r : ℝ) :
    ∀ᵐ θ ∂(uniformSphereMeasure d r), ‖θ‖ ≤ |r| := by
  rw [uniformSphereMeasure_def]
  exact ae_map_iff (measurable_sphereProj d r).aemeasurable
    (measurableSet_le continuous_norm.measurable measurable_const) |>.mpr
    (ae_of_all _ (norm_sphereProj_le_abs d r))

/-- Any power $\langle a, \theta \rangle^k$ (or $\langle \theta, a \rangle^k$) belongs to $L^p$
under `uniformSphereMeasure d r` for every $p \in [0, \infty]$. -/
lemma memLp_inner_pow_uniformSphereMeasure {d : ℕ} (r : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (p : ℝ≥0∞) :
    MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ ^ k) p (uniformSphereMeasure d r) := by
  refine MemLp.of_bound (by fun_prop) ((‖a‖ * |r|) ^ k) ?_
  filter_upwards [ae_norm_le_abs_uniformSphereMeasure d r] with θ hθ
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  calc |⟪a, θ⟫_ℝ|
    _ ≤ ‖a‖ * ‖θ‖ := abs_real_inner_le_norm a θ
    _ ≤ ‖a‖ * |r| := mul_le_mul_of_nonneg_left hθ (norm_nonneg a)

/-- Integrability of $\langle a, \theta \rangle^k$ under `uniformSphereMeasure d r`. -/
lemma integrable_inner_pow_uniformSphereMeasure {d : ℕ} (r : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ ^ k) (uniformSphereMeasure d r) :=
  memLp_one_iff_integrable.mp (memLp_inner_pow_uniformSphereMeasure r a k 1)

/-- In positive dimension $d > 0$, `uniformSphereMeasure d 1` is the pushforward of
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))` under the subtype inclusion
$\mathbb{S}^{d-1}_1 \hookrightarrow \mathbb{R}^d$. -/
theorem uniformSphereMeasure_one_eq_map_coe_tauCeti {d : ℕ} (hd : 0 < d) :
    uniformSphereMeasure d 1 =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨stdBasisVec d ⟨0, hd⟩, by simp⟩
  rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e,
    Measure.map_map measurable_subtype_coe (TauCeti.measurable_sphereDirection e),
    ← stdGaussianVecMeasure_eq_stdGaussian, uniformSphereMeasure_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_ne_zero_stdGaussianVecMeasure hd] with x hx
  simp only [Function.comp_apply, TauCeti.coe_sphereDirection_of_ne_zero e hx,
    NormedSpace.normalize, sphereProj_def, one_div]

/-- In positive dimension $d > 0$, `uniformSphereMeasure d r` is the pushforward of
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))` under $u \mapsto r \cdot u$.
-/
theorem uniformSphereMeasure_eq_map_smul_coe_tauCeti {d : ℕ} (hd : 0 < d) (r : ℝ) :
    uniformSphereMeasure d r =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          r • (u : EuclideanSpace ℝ (Fin d))) := by
  rw [uniformSphereMeasure_eq_map_smul, uniformSphereMeasure_one_eq_map_coe_tauCeti hd,
    Measure.map_map (by fun_prop) measurable_subtype_coe]
  rfl

/-- Exact second spherical moment: for $d > 0$, $r \in \mathbb{R}$, and $a \in \mathbb{R}^d$,
$$\int_{\mathbb{S}^{d-1}_r} \langle a, \theta \rangle^2 \, \mathrm{d}\sigma(\theta) =
\frac{\|a\|^2 r^2}{d}.$$ -/
theorem integral_inner_sq_uniformSphereMeasure {d : ℕ} (hd : 0 < d) (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, ⟪a, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure d r) = ‖a‖ ^ 2 * r ^ 2 / (d : ℝ) := by
  rw [uniformSphereMeasure_eq_map_smul_coe_tauCeti hd r,
    integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪a, r • (u : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        r ^ 2 * (⟪a, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪a, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) := by
    funext u
    rw [real_inner_smul_right]
    ring
  rw [hrew, integral_const_mul, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin]
  ring

/-- Second spherical moment upper bound on the unit ball: for $d > 0$, $r \in \mathbb{R}$, and
$a \in \mathbb{B}^d_1$,
$$\int_{\mathbb{S}^{d-1}_r} \langle a, \theta \rangle^2 \, \mathrm{d}\sigma(\theta) \le
\frac{r^2}{d}.$$ -/
theorem integral_inner_sq_uniformSphereMeasure_le {d : ℕ} (hd : 0 < d) (r : ℝ)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ euclideanBall d 1) :
    ∫ θ, ⟪a, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure d r) ≤ r ^ 2 / (d : ℝ) := by
  rw [integral_inner_sq_uniformSphereMeasure hd r a]
  have ha1 : ‖a‖ ^ 2 ≤ 1 := by
    have h := mem_euclideanBall_iff.mp ha
    nlinarith [norm_nonneg a]
  have hmul : ‖a‖ ^ 2 * r ^ 2 ≤ r ^ 2 := by
    nlinarith [sq_nonneg r]
  exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg d)

/-- Fourth moment of a single coordinate on the unit sphere in $\mathbb{R}^d$ ($d > 0$):
$\mathbb{E}[u_k^4] = 3 / (d^2 + 2d)$. -/
private lemma integral_coord_pow_four_tauCeti_uniformSphereMeasure {d : ℕ} (hd : 0 < d)
    (k : Fin d) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((u : EuclideanSpace ℝ (Fin d)) k) ^ 4
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      3 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
  have : Nonempty (Fin d) := ⟨k⟩
  have ha : ∀ _ : Fin d, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hdir := TauCeti.Probability.integral_mul_eval_dirichletMeasure
    (a := fun _ : Fin d ↦ (1 / 2 : ℝ)) ha k k
  rw [covariance_self (TauCeti.Probability.memLp_eval_dirichletMeasure k 2).aemeasurable,
    TauCeti.Probability.variance_eval_dirichletMeasure ha k] at hdir
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdir
  have hmap := TauCeti.Probability.map_sq_uniformSphereMeasure (ι := Fin d)
  have hint : ∫ x : EuclideanSpace ℝ (Fin d), x k * x k
      ∂(TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 / 2 : ℝ))) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((u : EuclideanSpace ℝ (Fin d)) k) ^ 4
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    change ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 * ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 = _
    ring
  rw [← hint, hdir]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd2_sq_ne : ((d : ℝ) * (1 / 2)) ^ 2 * ((d : ℝ) * (1 / 2) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact fourth spherical moment: for $d > 0$, $r \in \mathbb{R}$, and $a \in \mathbb{R}^d$,
$$\int_{\mathbb{S}^{d-1}_r} \langle a, \theta \rangle^4 \, \mathrm{d}\sigma(\theta) =
\frac{3 \|a\|^4 r^4}{d^2 + 2d}.$$ -/
theorem integral_inner_pow_four_uniformSphereMeasure {d : ℕ} (hd : 0 < d) (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, ⟪a, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure d r) =
      3 * ‖a‖ ^ 4 * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
  let k : Fin d := ⟨0, hd⟩
  have hrot := map_inner_uniformSphereMeasure_eq_map_norm_mul_coord r a k
  have hrot_int : ∫ θ : EuclideanSpace ℝ (Fin d), ⟪a, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure d r) =
      ∫ θ : EuclideanSpace ℝ (Fin d), (‖a‖ * θ k) ^ 4 ∂(uniformSphereMeasure d r) := by
    calc ∫ θ : EuclideanSpace ℝ (Fin d), ⟪a, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure d r)
      _ = ∫ y : ℝ, y ^ 4 ∂(Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ)
            (uniformSphereMeasure d r)) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ y : ℝ, y ^ 4 ∂(Measure.map (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖a‖ * θ k)
            (uniformSphereMeasure d r)) := by
        rw [hrot]
      _ = ∫ θ : EuclideanSpace ℝ (Fin d), (‖a‖ * θ k) ^ 4 ∂(uniformSphereMeasure d r) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hrot_int, uniformSphereMeasure_eq_map_smul_coe_tauCeti hd r,
    integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (‖a‖ * (r • (u : EuclideanSpace ℝ (Fin d))) k) ^ 4) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (‖a‖ ^ 4 * r ^ 4) * ((u : EuclideanSpace ℝ (Fin d)) k) ^ 4 := by
    funext u
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hrew, integral_const_mul, integral_coord_pow_four_tauCeti_uniformSphereMeasure hd k]
  ring

/-- Fourth spherical moment upper bound on the unit ball: for $d > 0$, $r \in \mathbb{R}$, and
$a \in \mathbb{B}^d_1$,
$$\int_{\mathbb{S}^{d-1}_r} \langle a, \theta \rangle^4 \, \mathrm{d}\sigma(\theta) \le
\frac{3 r^4}{d^2 + 2d}.$$ -/
theorem integral_inner_pow_four_uniformSphereMeasure_le {d : ℕ} (hd : 0 < d) (r : ℝ)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ euclideanBall d 1) :
    ∫ θ, ⟪a, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure d r) ≤
      3 * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
  rw [integral_inner_pow_four_uniformSphereMeasure hd r a]
  have ha1 : ‖a‖ ^ 4 ≤ 1 := by
    have h := mem_euclideanBall_iff.mp ha
    have h1 : ‖a‖ ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg a) h 4
    simpa using h1
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hmul : 3 * ‖a‖ ^ 4 * r ^ 4 ≤ 3 * r ^ 4 := by nlinarith
  exact div_le_div_of_nonneg_right hmul (by positivity)

/-- Counterexample to the literal display
$\int_{\mathbb{S}^{d-1}_r} \langle A_t, \theta \rangle^2 \, \mathrm{d}\sigma(\theta) = 1 / d^2$:
for $d = 8$, $r = 1$, and $A_t = e_0 \in \mathbb{B}^8_1$, the integral is
$1 / 8 \ne 1 / 8^2$. -/
theorem appendix_c_second_moment_typo_counterexample :
    let a : EuclideanSpace ℝ (Fin 8) := stdBasisVec 8 0
    a ∈ euclideanBall 8 1 ∧
      ∫ θ, ⟪a, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure 8 1) = 1 / 8 ∧
      ∫ θ, ⟪a, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure 8 1) ≠ 1 / (8 : ℝ) ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_euclideanBall_iff, norm_stdBasisVec]
  · rw [integral_inner_sq_uniformSphereMeasure (by decide) 1 (stdBasisVec 8 0), norm_stdBasisVec]
    norm_num
  · rw [integral_inner_sq_uniformSphereMeasure (by decide) 1 (stdBasisVec 8 0), norm_stdBasisVec]
    norm_num

/-- Counterexample to equality in
$\int_{\mathbb{S}^{d-1}_r} \langle A_t, \theta \rangle^4 \, \mathrm{d}\sigma(\theta) =
3 r^4 / (d^2 + 2d)$ for general $A_t \in \mathbb{B}^d_1$: for $d = 8$, $r = 1$, and
$A_t = 0 \in \mathbb{B}^8_1$, the integral is $0 \ne 3 / 80$. -/
theorem appendix_c_fourth_moment_equality_counterexample :
    let a : EuclideanSpace ℝ (Fin 8) := 0
    a ∈ euclideanBall 8 1 ∧
      ∫ θ, ⟪a, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure 8 1) = 0 ∧
      ∫ θ, ⟪a, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure 8 1) ≠
        3 * (1 : ℝ) ^ 4 / ((8 : ℝ) ^ 2 + 2 * (8 : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_euclideanBall_iff, norm_zero]
    norm_num
  · rw [integral_inner_pow_four_uniformSphereMeasure (by decide) 1 0, norm_zero]
    norm_num
  · rw [integral_inner_pow_four_uniformSphereMeasure (by decide) 1 0, norm_zero]
    norm_num

/-! ### 3. Information Gain and Unknown-Radius Identities -/

/-- Exact variance of $\langle a, \theta \rangle^2$ under $\theta \sim
\mathrm{Unif}(\mathbb{S}^{d-1}_r)$ for $d > 0$:
$$\mathrm{Var}(\langle a, \theta \rangle^2) =
\|a\|^4 r^4 \left(\frac{3}{d^2 + 2d} - \frac{1}{d^2}\right).$$ -/
theorem variance_inner_sq_uniformSphereMeasure {d : ℕ} (hd : 0 < d) (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.variance (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ ^ 2)
        (uniformSphereMeasure d r) =
      ‖a‖ ^ 4 * r ^ 4 * (3 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) - 1 / (d : ℝ) ^ 2) := by
  rw [variance_eq_sub (memLp_inner_pow_uniformSphereMeasure r a 2 2)]
  change (∫ θ, (⟪a, θ⟫_ℝ ^ 2) ^ 2 ∂(uniformSphereMeasure d r)) -
      (∫ θ, ⟪a, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure d r)) ^ 2 = _
  have hpow : (fun θ : EuclideanSpace ℝ (Fin d) ↦ (⟪a, θ⟫_ℝ ^ 2) ^ 2) =
      fun θ ↦ ⟪a, θ⟫_ℝ ^ 4 := by
    ext θ; ring
  rw [hpow, integral_inner_pow_four_uniformSphereMeasure hd r a,
    integral_inner_sq_uniformSphereMeasure hd r a]
  ring

/-- Integral form of the centered second moment of $\langle a, \theta \rangle^2$ under
$\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)$. -/
theorem integral_sq_inner_sq_sub_mean_uniformSphereMeasure {d : ℕ} (hd : 0 < d) (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, (⟪a, θ⟫_ℝ ^ 2 - ∫ θ', ⟪a, θ'⟫_ℝ ^ 2 ∂(uniformSphereMeasure d r)) ^ 2
        ∂(uniformSphereMeasure d r) =
      ‖a‖ ^ 4 * r ^ 4 * (3 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) - 1 / (d : ℝ) ^ 2) := by
  rw [← variance_eq_integral (by fun_prop)]
  exact variance_inner_sq_uniformSphereMeasure hd r a

/-- Information-gain second-order approximation identity: for any unit action
$A \in \mathbb{S}^{d-1}_1$ and $d > 0$,
$$\frac{1}{2} \mathbb{E}_{\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)}
\left[\left(\langle A, \theta \rangle^2 - \mathbb{E}[\langle A, \theta \rangle^2]\right)^2\right]
= \frac{r^4}{2} \left(\frac{3}{d^2 + 2d} - \frac{1}{d^2}\right).$$ -/
theorem eqn_information_gain {d : ℕ} (hd : 0 < d) (r : ℝ) {A : EuclideanSpace ℝ (Fin d)}
    (hA : A ∈ euclideanSphere d 1) :
    (1 / 2 : ℝ) * ∫ θ, (⟪A, θ⟫_ℝ ^ 2 - ∫ θ', ⟪A, θ'⟫_ℝ ^ 2 ∂(uniformSphereMeasure d r)) ^ 2
        ∂(uniformSphereMeasure d r) =
      (r ^ 4 / 2) * (3 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) - 1 / (d : ℝ) ^ 2) := by
  rw [integral_sq_inner_sq_sub_mean_uniformSphereMeasure hd r A,
    mem_euclideanSphere_iff.mp hA]
  ring

/-- Information-gain second-order upper bound: for any unit action
$A \in \mathbb{S}^{d-1}_1$ and $d > 0$,
$$\frac{1}{2} \mathbb{E}_{\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)}
\left[\left(\langle A, \theta \rangle^2 - \mathbb{E}[\langle A, \theta \rangle^2]\right)^2\right]
\le \frac{r^4}{d^2}.$$ -/
theorem eqn_information_gain_le {d : ℕ} (hd : 0 < d) (r : ℝ) {A : EuclideanSpace ℝ (Fin d)}
    (hA : A ∈ euclideanSphere d 1) :
    (1 / 2 : ℝ) * ∫ θ, (⟪A, θ⟫_ℝ ^ 2 - ∫ θ', ⟪A, θ'⟫_ℝ ^ 2 ∂(uniformSphereMeasure d r)) ^ 2
        ∂(uniformSphereMeasure d r) ≤
      r ^ 4 / (d : ℝ) ^ 2 := by
  rw [eqn_information_gain hd r hA]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hfrac : 3 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) ≤ 3 / (d : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hd_pos) ?_
    linarith
  have halg : (1 / 2 : ℝ) * (3 / (d : ℝ) ^ 2 - 1 / (d : ℝ) ^ 2) = 1 / (d : ℝ) ^ 2 := by ring
  have hdiff : (1 / 2 : ℝ) * (3 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) - 1 / (d : ℝ) ^ 2) ≤
      1 / (d : ℝ) ^ 2 := by
    linarith
  have hr4 : 0 ≤ r ^ 4 := by positivity
  calc (r ^ 4 / 2) * (3 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) - 1 / (d : ℝ) ^ 2)
    _ = r ^ 4 * ((1 / 2 : ℝ) * (3 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) - 1 / (d : ℝ) ^ 2)) := by ring
    _ ≤ r ^ 4 * (1 / (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hdiff hr4
    _ = r ^ 4 / (d : ℝ) ^ 2 := by ring

/-- Initial Bayesian expected single-round regret under a uniform prior on
$\mathbb{S}^{d-1}_r$: for any action $a \in \mathbb{R}^d$ and $d > 0$,
$$\Delta(a) = r^2 - \mathbb{E}_{\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)}[\langle a, \theta
\rangle^2] = r^2 \left(1 - \frac{\|a\|^2}{d}\right).$$ -/
theorem bayesian_initial_action_regret {d : ℕ} (hd : 0 < d) (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d)) :
    r ^ 2 - ∫ θ, ⟪a, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure d r) =
      r ^ 2 * (1 - ‖a‖ ^ 2 / (d : ℝ)) := by
  rw [integral_inner_sq_uniformSphereMeasure hd r a]
  ring

/-- Initial Bayesian expected single-round regret lower bound for any action
$a \in \mathbb{B}^d_1$:
$$r^2 \left(1 - \frac{1}{d}\right) \le r^2 -
\mathbb{E}_{\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)}[\langle a, \theta \rangle^2].$$ -/
theorem bayesian_initial_action_regret_ge {d : ℕ} (hd : 0 < d) (r : ℝ)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ euclideanBall d 1) :
    r ^ 2 * (1 - 1 / (d : ℝ)) ≤ r ^ 2 - ∫ θ, ⟪a, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure d r) := by
  have hle := integral_inner_sq_uniformSphereMeasure_le hd r ha
  have hrew : r ^ 2 * (1 - 1 / (d : ℝ)) = r ^ 2 - r ^ 2 / (d : ℝ) := by ring
  linarith

/-- Unknown-radius observation mean: when $A \sim \mathrm{Unif}(\mathbb{S}^{d-1}_1)$ and
$\eta \sim \mathcal{N}(0, 1)$ are independent and $X = \langle A, \theta_\star \rangle^2 + \eta$,
$$\mathbb{E}[X] = \frac{1}{d} \|\theta_\star\|^2.$$ -/
theorem unknown_radius_reward_mean {d : ℕ} (hd : 0 < d) (θ_star : EuclideanSpace ℝ (Fin d)) :
    ∫ p, (⟪p.1, θ_star⟫_ℝ ^ 2 + p.2) ∂((uniformSphereMeasure d 1).prod (gaussianReal 0 1)) =
      (1 / (d : ℝ)) * ‖θ_star‖ ^ 2 := by
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, θ_star⟫_ℝ ^ 2)
      ((uniformSphereMeasure d 1).prod (gaussianReal 0 1)) := by
    have hsymm : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, θ_star⟫_ℝ ^ 2) =
        (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪θ_star, θ⟫_ℝ ^ 2) ∘ Prod.fst := by
      ext p; simp [real_inner_comm]
    rw [hsymm]
    exact (integrable_inner_pow_uniformSphereMeasure 1 θ_star 2).comp_fst (gaussianReal 0 1)
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2)
      ((uniformSphereMeasure d 1).prod (gaussianReal 0 1)) :=
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).comp_snd (uniformSphereMeasure d 1)
  rw [integral_add h1 h2]
  have hint1 : (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ⟪p.1, θ_star⟫_ℝ ^ 2
      ∂((uniformSphereMeasure d 1).prod (gaussianReal 0 1))) =
      ∫ θ : EuclideanSpace ℝ (Fin d), ⟪θ_star, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure d 1) := by
    have hfst : Measure.map Prod.fst ((uniformSphereMeasure d 1).prod (gaussianReal 0 1)) =
        uniformSphereMeasure d 1 := by
      simp [Measure.map_fst_prod]
    calc (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ⟪p.1, θ_star⟫_ℝ ^ 2
          ∂((uniformSphereMeasure d 1).prod (gaussianReal 0 1)))
      _ = ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ⟪θ_star, p.1⟫_ℝ ^ 2
            ∂((uniformSphereMeasure d 1).prod (gaussianReal 0 1)) := by
        simp_rw [real_inner_comm]
      _ = ∫ θ : EuclideanSpace ℝ (Fin d), ⟪θ_star, θ⟫_ℝ ^ 2
            ∂(Measure.map Prod.fst ((uniformSphereMeasure d 1).prod (gaussianReal 0 1))) := by
        rw [integral_map measurable_fst.aemeasurable (by fun_prop)]
      _ = ∫ θ : EuclideanSpace ℝ (Fin d), ⟪θ_star, θ⟫_ℝ ^ 2 ∂(uniformSphereMeasure d 1) := by
        rw [hfst]
  have hint2 : (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2
      ∂((uniformSphereMeasure d 1).prod (gaussianReal 0 1))) =
      ∫ y : ℝ, y ∂(gaussianReal 0 1) := by
    have hsnd : Measure.map Prod.snd ((uniformSphereMeasure d 1).prod (gaussianReal 0 1)) =
        gaussianReal 0 1 := by
      simp [Measure.map_snd_prod]
    calc (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2
          ∂((uniformSphereMeasure d 1).prod (gaussianReal 0 1)))
      _ = ∫ y : ℝ, y
            ∂(Measure.map Prod.snd ((uniformSphereMeasure d 1).prod (gaussianReal 0 1))) := by
        rw [integral_map measurable_snd.aemeasurable (by fun_prop)]
      _ = ∫ y : ℝ, y ∂(gaussianReal 0 1) := by
        rw [hsnd]
  rw [hint1, hint2, integral_inner_sq_uniformSphereMeasure hd 1 θ_star,
    integral_id_gaussianReal]
  ring

/-- Unknown-radius observation variance: when $A \sim \mathrm{Unif}(\mathbb{S}^{d-1}_1)$
and $\eta \sim \mathcal{N}(0, 1)$ are independent and $X = \langle A, \theta_\star \rangle^2 +
\eta$,
$$\mathrm{Var}[X] = 1 + \frac{2(d - 1)}{d^3 + 2d^2} \|\theta_\star\|^4.$$ -/
theorem unknown_radius_reward_variance {d : ℕ} (hd : 0 < d) (θ_star : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.variance
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, θ_star⟫_ℝ ^ 2 + p.2)
        ((uniformSphereMeasure d 1).prod (gaussianReal 0 1)) =
      1 + (2 * ((d : ℝ) - 1) / ((d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2)) * ‖θ_star‖ ^ 4 := by
  have hsymm : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, θ_star⟫_ℝ ^ 2 + p.2) =
      fun p ↦ (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪θ_star, θ⟫_ℝ ^ 2) p.1 + id p.2 := by
    ext p; simp [real_inner_comm]
  rw [hsymm, variance_add_prod (memLp_inner_pow_uniformSphereMeasure 1 θ_star 2 2)
    (memLp_id_gaussianReal 2), variance_inner_sq_uniformSphereMeasure hd 1 θ_star,
    variance_id_gaussianReal]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd2_ne : (d : ℝ) ^ 2 + 2 * (d : ℝ) ≠ 0 := by positivity
  have hd3_ne : (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [NNReal.coe_one, one_pow]
  field_simp
  ring

/-- Unknown-radius observation variance when $\|\theta_\star\| = 1$:
$$\mathrm{Var}[X] = 1 + \frac{2(d - 1)}{d^3 + 2d^2}.$$ -/
theorem unknown_radius_reward_variance_of_norm_eq_one {d : ℕ} (hd : 0 < d)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ_star‖ = 1) :
    ProbabilityTheory.variance
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, θ_star⟫_ℝ ^ 2 + p.2)
        ((uniformSphereMeasure d 1).prod (gaussianReal 0 1)) =
      1 + 2 * ((d : ℝ) - 1) / ((d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2) := by
  rw [unknown_radius_reward_variance hd θ_star, hθ, one_pow, mul_one]

/-! ### 4. Subspace Sphere Anti-Concentration -/

/-- Universal positive lower-bound constant for subspace spherical anti-concentration:
$$c_{\mathrm{sphere}} = \frac{1}{2} \mathbb{P}_{Z \sim \mathcal{N}(0, 1)}(Z^2 \ge 18) > 0.$$ -/
noncomputable def sphereAntiConcConst : ℝ :=
  (1 / 2 : ℝ) * (gaussianReal 0 1).real {z : ℝ | 18 ≤ z ^ 2}

/-- Definitional equality for `sphereAntiConcConst`. -/
lemma sphereAntiConcConst_def :
    sphereAntiConcConst = (1 / 2 : ℝ) * (gaussianReal 0 1).real {z : ℝ | 18 ≤ z ^ 2} := rfl

/-- The universal spherical anti-concentration constant `sphereAntiConcConst` is strictly
positive. -/
theorem sphereAntiConcConst_pos : 0 < sphereAntiConcConst := by
  rw [sphereAntiConcConst_def]
  refine mul_pos (by norm_num) ?_
  have hsub : Set.Ioc (5 : ℝ) 6 ⊆ {z : ℝ | 18 ≤ z ^ 2} := fun z hz ↦ by
    have hz5 : (5 : ℝ) < z := hz.1
    change 18 ≤ z ^ 2
    nlinarith [sq_nonneg (z - 5)]
  have hIoc_pos : 0 < (gaussianReal 0 1).real (Set.Ioc 5 6) := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub _ (by norm_num)]
    exact sub_pos.mpr
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num))
  exact hIoc_pos.trans_le (measureReal_mono hsub (measure_ne_top _ _))

/-- The constant `sphereAntiConcConst` is at most $1 / 2$ (and in particular at most $1$). -/
theorem sphereAntiConcConst_le_half : sphereAntiConcConst ≤ 1 / 2 := by
  rw [sphereAntiConcConst_def]
  nlinarith [measureReal_le_one (μ := gaussianReal 0 1) (s := {z : ℝ | 18 ≤ z ^ 2})]

/-- The constant `sphereAntiConcConst` is at most $1$. -/
theorem sphereAntiConcConst_le_one : sphereAntiConcConst ≤ 1 :=
  sphereAntiConcConst_le_half.trans (by norm_num)

/-- Under `stdGaussianSeqMeasure m` ($m > 0$), the sum of squares of the $m - 1$ coordinates
$i \ne 0$ is at most $2(m - 1)$ with probability at least $1 / 2$. -/
private lemma stdGaussianSeqMeasure_sum_erase_sq_le_two_mul_sub_one {m : ℕ} (hm : 0 < m) :
    (1 / 2 : ℝ) ≤
      (stdGaussianSeqMeasure m).real
        {z : Fin m → ℝ |
          ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), z i ^ 2 ≤ 2 * ((m : ℝ) - 1)} := by
  let i₀ : Fin m := ⟨0, hm⟩
  let s : Finset (Fin m) := Finset.univ.erase i₀
  by_cases hm1 : m = 1
  · subst hm1
    have hs : s = ∅ := by
      ext i
      simp [s, i₀]
    have huniv : {z : Fin 1 → ℝ | ∑ i ∈ s, z i ^ 2 ≤ 2 * (((1 : ℕ) : ℝ) - 1)} = Set.univ := by
      ext z; simp [hs]
    rw [huniv, probReal_univ]
    norm_num
  have hm2 : 2 ≤ m := by omega
  have hm_sub_pos : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm2
    linarith
  let S : (Fin m → ℝ) → ℝ := fun z ↦ ∑ i ∈ s, z i ^ 2
  have hS_meas : MeasurableSet {z : Fin m → ℝ | S z ≤ 2 * ((m : ℝ) - 1)} :=
    measurableSet_le (Finset.measurable_sum s fun i _ ↦ (measurable_pi_apply i).pow_const 2)
      measurable_const
  have hcoord_int : ∀ i : Fin m,
      Integrable (fun z : Fin m → ℝ ↦ z i ^ 2) (stdGaussianSeqMeasure m) := fun i ↦ by
    rw [stdGaussianSeqMeasure_def]
    exact integrable_comp_eval (X := fun _ : Fin m ↦ ℝ)
      (μ := fun _ : Fin m ↦ gaussianReal 0 1) (f := fun x : ℝ ↦ x ^ 2)
      (memLp_id_gaussianReal 2).integrable_sq
  have hS_int : Integrable S (stdGaussianSeqMeasure m) :=
    integrable_finsetSum s fun i _ ↦ hcoord_int i
  have hS_mean : ∫ z, S z ∂(stdGaussianSeqMeasure m) = (m : ℝ) - 1 := by
    rw [integral_finsetSum s fun i _ ↦ hcoord_int i]
    have hcoord : ∀ i ∈ s,
        (∫ z : Fin m → ℝ, z i ^ 2 ∂(stdGaussianSeqMeasure m)) = 1 := fun i _ ↦ by
      rw [stdGaussianSeqMeasure_def,
        integral_comp_eval (X := fun _ : Fin m ↦ ℝ)
          (μ := fun _ : Fin m ↦ gaussianReal 0 1) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
        TauCeti.Probability.integral_sq_gaussianReal 0 1]
      simp
    rw [Finset.sum_congr rfl hcoord, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : s.card = m - 1 := by
      simp [s]
    rw [hcard, Nat.cast_sub hm, Nat.cast_one]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussianSeqMeasure m) (f := S)
    (ae_of_all _ fun z ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i)) hS_int
    (2 * ((m : ℝ) - 1))
  rw [hS_mean] at hmarkov
  have hge_le : (stdGaussianSeqMeasure m).real {z : Fin m → ℝ | 2 * ((m : ℝ) - 1) ≤ S z} ≤
      1 / 2 := by
    nlinarith
  have hcompl_sub : {z : Fin m → ℝ | S z ≤ 2 * ((m : ℝ) - 1)}ᶜ ⊆
      {z : Fin m → ℝ | 2 * ((m : ℝ) - 1) ≤ S z} := fun z hz ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
    exact hz.le
  have hcompl_le : (stdGaussianSeqMeasure m).real {z : Fin m → ℝ | S z ≤ 2 * ((m : ℝ) - 1)}ᶜ ≤
      1 / 2 :=
    (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans hge_le
  rw [measureReal_compl hS_meas, probReal_univ] at hcompl_le
  change (1 / 2 : ℝ) ≤ (stdGaussianSeqMeasure m).real {z : Fin m → ℝ | S z ≤ 2 * ((m : ℝ) - 1)}
  linarith

/-- Joint Gaussian anti-concentration event for coordinate $0$ vs. the remaining $m - 1$
coordinates under `stdGaussianSeqMeasure m` ($m > 0$). -/
private lemma stdGaussianSeqMeasure_joint_antiConc {m : ℕ} (hm : 0 < m) :
    sphereAntiConcConst ≤
      (stdGaussianSeqMeasure m).real
        ({z : Fin m → ℝ |
            ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), z i ^ 2 ≤ 2 * ((m : ℝ) - 1)} ∩
          {z : Fin m → ℝ | 18 ≤ z ⟨0, hm⟩ ^ 2}) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let s : Finset (Fin m) := Finset.univ.erase i₀
  let f : Fin m → (Fin m → ℝ) → ℝ := fun i z ↦ z i ^ 2
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦ (measurable_pi_apply i).pow_const 2
  have hf_indep : iIndepFun f (stdGaussianSeqMeasure m) :=
    (iIndepFun_coords_stdGaussianSeqMeasure m).comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hindep : IndepFun (∑ i ∈ s, f i) (f i₀) (stdGaussianSeqMeasure m) :=
    hf_indep.indepFun_finsetSum_of_notMem hf_meas (Finset.notMem_erase i₀ Finset.univ)
  have hsum_eq : (∑ i ∈ s, f i) = fun z : Fin m → ℝ ↦ ∑ i ∈ s, z i ^ 2 := by
    ext z; simp [f]
  rw [hsum_eq] at hindep
  have hmul : (stdGaussianSeqMeasure m).real
      ({z : Fin m → ℝ | ∑ i ∈ s, z i ^ 2 ≤ 2 * ((m : ℝ) - 1)} ∩
        {z : Fin m → ℝ | 18 ≤ z i₀ ^ 2}) =
      (stdGaussianSeqMeasure m).real {z : Fin m → ℝ | ∑ i ∈ s, z i ^ 2 ≤ 2 * ((m : ℝ) - 1)} *
        (stdGaussianSeqMeasure m).real {z : Fin m → ℝ | 18 ≤ z i₀ ^ 2} := by
    change (stdGaussianSeqMeasure m).real
        (((fun z : Fin m → ℝ ↦ ∑ i ∈ s, z i ^ 2) ⁻¹' Set.Iic (2 * ((m : ℝ) - 1))) ∩
          (f i₀ ⁻¹' Set.Ici (18 : ℝ))) =
      (stdGaussianSeqMeasure m).real
        ((fun z : Fin m → ℝ ↦ ∑ i ∈ s, z i ^ 2) ⁻¹' Set.Iic (2 * ((m : ℝ) - 1))) *
        (stdGaussianSeqMeasure m).real (f i₀ ⁻¹' Set.Ici (18 : ℝ))
    rw [Measure.real, Measure.real, Measure.real,
      hindep.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Ici,
      ENNReal.toReal_mul]
  have hcoord0 : (stdGaussianSeqMeasure m).real {z : Fin m → ℝ | 18 ≤ z i₀ ^ 2} =
      (gaussianReal 0 1).real {x : ℝ | 18 ≤ x ^ 2} := by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i₀
    have hmap := map_measureReal_apply (μ := stdGaussianSeqMeasure m) (f := Function.eval i₀)
      (measurable_pi_apply i₀)
      (s := {x : ℝ | 18 ≤ x ^ 2}) (measurableSet_le measurable_const (measurable_id.pow_const 2))
    rw [stdGaussianSeqMeasure_def, hmp.map_eq] at hmap
    exact hmap.symm
  rw [hmul, hcoord0, sphereAntiConcConst_def]
  exact mul_le_mul_of_nonneg_right (stdGaussianSeqMeasure_sum_erase_sq_le_two_mul_sub_one hm)
    measureReal_nonneg

/-- For $m > 0$, under $Z \sim \mathcal{N}(0, I_m)$,
$\mathbb{P}(Z_0^2 / \sum_{i=1}^m Z_i^2 \ge 1 / m) \ge c_{\mathrm{sphere}}$. -/
private lemma stdGaussianSeqMeasure_ratio_ge_inv {m : ℕ} (hm : 0 < m) :
    sphereAntiConcConst ≤
      (stdGaussianSeqMeasure m).real
        {z : Fin m → ℝ | 1 / (m : ℝ) ≤ z ⟨0, hm⟩ ^ 2 / ∑ i : Fin m, z i ^ 2} := by
  let i₀ : Fin m := ⟨0, hm⟩
  let s : Finset (Fin m) := Finset.univ.erase i₀
  refine (stdGaussianSeqMeasure_joint_antiConc hm).trans
    (measureReal_mono (fun z ⟨hS, hz0⟩ ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hS hz0 ⊢
  have hdecomp : (∑ i : Fin m, z i ^ 2) = z i₀ ^ 2 + ∑ i ∈ s, z i ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ z i ^ 2) (Finset.mem_univ i₀)).symm
  have hS_nonneg : 0 ≤ ∑ i ∈ s, z i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i)
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hsum_pos : 0 < ∑ i : Fin m, z i ^ 2 := by
    rw [hdecomp]; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_le_div_iff₀ hm_pos hsum_pos, one_mul, hdecomp]
  have hle : ∑ i ∈ s, z i ^ 2 ≤ ((m : ℝ) - 1) * z i₀ ^ 2 := by
    calc ∑ i ∈ s, z i ^ 2
      _ ≤ 2 * ((m : ℝ) - 1) := hS
      _ ≤ z i₀ ^ 2 * ((m : ℝ) - 1) := by nlinarith
      _ = ((m : ℝ) - 1) * z i₀ ^ 2 := mul_comm _ _
  linarith

/-- For $m \ge 4$, under $Z \sim \mathcal{N}(0, I_m)$,
$\mathbb{P}(Z_0^2 / \sum_{i=1}^m Z_i^2 \ge 3 / m) \ge c_{\mathrm{sphere}}$. -/
private lemma stdGaussianSeqMeasure_ratio_ge_three_div {m : ℕ} (hm : 4 ≤ m) :
    sphereAntiConcConst ≤
      (stdGaussianSeqMeasure m).real
        {z : Fin m → ℝ | 3 / (m : ℝ) ≤ z ⟨0, by omega⟩ ^ 2 / ∑ i : Fin m, z i ^ 2} := by
  have hm0 : 0 < m := by omega
  let i₀ : Fin m := ⟨0, hm0⟩
  let s : Finset (Fin m) := Finset.univ.erase i₀
  refine (stdGaussianSeqMeasure_joint_antiConc hm0).trans
    (measureReal_mono (fun z ⟨hS, hz0⟩ ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hS hz0 ⊢
  have hdecomp : (∑ i : Fin m, z i ^ 2) = z i₀ ^ 2 + ∑ i ∈ s, z i ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ z i ^ 2) (Finset.mem_univ i₀)).symm
  have hS_nonneg : 0 ≤ ∑ i ∈ s, z i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i)
  have hm4 : (4 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hsum_pos : 0 < ∑ i : Fin m, z i ^ 2 := by
    rw [hdecomp]; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  rw [div_le_div_iff₀ hm_pos hsum_pos, hdecomp]
  have h3S : 3 * ∑ i ∈ s, z i ^ 2 ≤ ((m : ℝ) - 3) * z i₀ ^ 2 := by
    calc 3 * ∑ i ∈ s, z i ^ 2
      _ ≤ 6 * ((m : ℝ) - 1) := by linarith
      _ ≤ 18 * ((m : ℝ) - 3) := by linarith
      _ ≤ z i₀ ^ 2 * ((m : ℝ) - 3) := by nlinarith
      _ = ((m : ℝ) - 3) * z i₀ ^ 2 := mul_comm _ _
  linarith

/-- Exact distributional representation of $\langle X, \varphi \rangle^2$ for
$X \sim \mathrm{Unif}(\mathbb{S}^{d-1}_1 \cap V)$ and $\varphi \in V$ when
$m = \dim(V) > 0$: its law is the pushforward of `stdGaussianSeqMeasure m` under
$z \mapsto \|\varphi\|^2 z_0^2 / \sum_{i=1}^m z_i^2$. -/
theorem map_inner_sq_uniformSubspaceSphereMeasure {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hm : 0 < Module.finrank ℝ V)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : φ ∈ V) :
    Measure.map (fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, φ⟫_ℝ ^ 2)
        (uniformSubspaceSphereMeasure d V) =
      Measure.map
        (fun z : Fin (Module.finrank ℝ V) → ℝ ↦
          ‖φ‖ ^ 2 * (z ⟨0, hm⟩ ^ 2 / ∑ i : Fin (Module.finrank ℝ V), z i ^ 2))
        (stdGaussianSeqMeasure (Module.finrank ℝ V)) := by
  let m := Module.finrank ℝ V
  let i₀ : Fin m := ⟨0, hm⟩
  let φV : V := ⟨φ, hφ⟩
  obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval φV i₀
  have hproj : (stdGaussianVecMeasure d).map V.orthogonalProjectionOnto = stdGaussian V := by
    rw [stdGaussianVecMeasure_eq_stdGaussian, V.map_orthogonalProjectionOnto_stdGaussian]
  have hf_map : (stdGaussian V).map f = stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    stdGaussian_map f
  have hpi_map : (stdGaussian (EuclideanSpace ℝ (Fin m))).map (WithLp.ofLp) =
      stdGaussianSeqMeasure m := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin m),
      Measure.map_map (by fun_prop) (by fun_prop)]
    change Measure.map id (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) = stdGaussianSeqMeasure m
    rw [Measure.map_id, stdGaussianSeqMeasure_def]
  have htotal0 : ((stdGaussianVecMeasure d).map V.orthogonalProjectionOnto).map
      (WithLp.ofLp ∘ f) = stdGaussianSeqMeasure m := by
    rw [hproj, ← Measure.map_map (by fun_prop) f.continuous.measurable, hf_map, hpi_map]
  have htotal : (stdGaussianVecMeasure d).map
      ((WithLp.ofLp ∘ f) ∘ V.orthogonalProjectionOnto) = stdGaussianSeqMeasure m := by
    rw [← Measure.map_map (by fun_prop) V.orthogonalProjectionOnto.continuous.measurable, htotal0]
  have hmeas_sub : Measurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ sphereProj d 1 (V.starProjection x)) :=
    (measurable_sphereProj d 1).comp V.starProjection.continuous.measurable
  rw [uniformSubspaceSphereMeasure_def,
    Measure.map_map (by fun_prop) hmeas_sub,
    ← htotal, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, sphereProj_def]
  have hinner : ⟪V.starProjection x, φ⟫_ℝ = ‖φ‖ * (f (V.orthogonalProjectionOnto x)).ofLp i₀ := by
    calc ⟪V.starProjection x, φ⟫_ℝ
      _ = ⟪φ, (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
        real_inner_comm _ _
      _ = ⟪φV, V.orthogonalProjectionOnto x⟫_ℝ := rfl
      _ = ‖φV‖ * f (V.orthogonalProjectionOnto x) i₀ := hf (V.orthogonalProjectionOnto x)
      _ = ‖φ‖ * (f (V.orthogonalProjectionOnto x)).ofLp i₀ := rfl
  have hnorm_sq : ‖V.starProjection x‖ ^ 2 =
      ∑ i : Fin m, ((f (V.orthogonalProjectionOnto x)).ofLp i) ^ 2 := by
    calc ‖V.starProjection x‖ ^ 2
      _ = ‖V.orthogonalProjectionOnto x‖ ^ 2 := rfl
      _ = ‖f (V.orthogonalProjectionOnto x)‖ ^ 2 := by rw [f.norm_map]
      _ = ∑ i : Fin m, ((f (V.orthogonalProjectionOnto x)).ofLp i) ^ 2 :=
        EuclideanSpace.real_norm_sq_eq (f (V.orthogonalProjectionOnto x))
  rw [real_inner_smul_left, hinner, mul_pow, div_pow, one_pow, ← hnorm_sq]
  ring

/-- Subspace spherical anti-concentration: for any linear subspace $V \subseteq \mathbb{R}^d$
of dimension $m = \dim(V)$ and any vector $\varphi \in V$, if
$X \sim \mathrm{Unif}(\mathbb{S}^{d-1}_1 \cap V)$, then
$$\mathbb{P}\left(\langle X, \varphi \rangle^2 \ge \frac{\|\varphi\|^2}{m}\right) \ge
c_{\mathrm{sphere}} > 0.$$ -/
theorem lem_sphere {d : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : φ ∈ V) :
    sphereAntiConcConst ≤
      (uniformSubspaceSphereMeasure d V).real
        {X : EuclideanSpace ℝ (Fin d) | ‖φ‖ ^ 2 / (Module.finrank ℝ V : ℝ) ≤ ⟪X, φ⟫_ℝ ^ 2} := by
  by_cases hm : Module.finrank ℝ V = 0
  · have huniv : {X : EuclideanSpace ℝ (Fin d) |
        ‖φ‖ ^ 2 / (Module.finrank ℝ V : ℝ) ≤ ⟪X, φ⟫_ℝ ^ 2} = Set.univ := by
      ext X
      simp [hm, sq_nonneg]
    rw [huniv, probReal_univ]
    exact sphereAntiConcConst_le_one
  have hm_pos : 0 < Module.finrank ℝ V := Nat.pos_of_ne_zero hm
  let m := Module.finrank ℝ V
  have hmeas : MeasurableSet (Set.Ici (‖φ‖ ^ 2 / (m : ℝ))) := measurableSet_Ici
  have hmap := map_inner_sq_uniformSubspaceSphereMeasure V hm_pos hφ
  have hprob : (uniformSubspaceSphereMeasure d V).real
      {X : EuclideanSpace ℝ (Fin d) | ‖φ‖ ^ 2 / (m : ℝ) ≤ ⟪X, φ⟫_ℝ ^ 2} =
      (stdGaussianSeqMeasure m).real
        {z : Fin m → ℝ |
          ‖φ‖ ^ 2 / (m : ℝ) ≤ ‖φ‖ ^ 2 * (z ⟨0, hm_pos⟩ ^ 2 / ∑ i : Fin m, z i ^ 2)} := by
    change (uniformSubspaceSphereMeasure d V).real
        ((fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, φ⟫_ℝ ^ 2) ⁻¹' Set.Ici (‖φ‖ ^ 2 / (m : ℝ))) = _
    rw [← map_measureReal_apply (by fun_prop) hmeas, hmap,
      map_measureReal_apply (by fun_prop) hmeas]
    rfl
  rw [hprob]
  refine (stdGaussianSeqMeasure_ratio_ge_inv hm_pos).trans
    (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hz ⊢
  calc ‖φ‖ ^ 2 / (m : ℝ)
    _ = ‖φ‖ ^ 2 * (1 / (m : ℝ)) := by ring
    _ ≤ ‖φ‖ ^ 2 * (z ⟨0, hm_pos⟩ ^ 2 / ∑ i : Fin m, z i ^ 2) :=
      mul_le_mul_of_nonneg_left hz (sq_nonneg ‖φ‖)

/-- Subspace spherical anti-concentration with threshold $3 \|\varphi\|^2 / m$ when
$m = \dim(V) \ge 4$: for any $\varphi \in V$ and $X \sim \mathrm{Unif}(\mathbb{S}^{d-1}_1 \cap V)$,
$$\mathbb{P}\left(\langle X, \varphi \rangle^2 \ge \frac{3 \|\varphi\|^2}{m}\right) \ge
c_{\mathrm{sphere}} > 0.$$ -/
theorem lem_sphere_three_mul {d : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : 4 ≤ Module.finrank ℝ V) {φ : EuclideanSpace ℝ (Fin d)} (hφ : φ ∈ V) :
    sphereAntiConcConst ≤
      (uniformSubspaceSphereMeasure d V).real
        {X : EuclideanSpace ℝ (Fin d) |
          3 * ‖φ‖ ^ 2 / (Module.finrank ℝ V : ℝ) ≤ ⟪X, φ⟫_ℝ ^ 2} := by
  have hm_pos : 0 < Module.finrank ℝ V := by omega
  let m := Module.finrank ℝ V
  have hmeas : MeasurableSet (Set.Ici (3 * ‖φ‖ ^ 2 / (m : ℝ))) := measurableSet_Ici
  have hmap := map_inner_sq_uniformSubspaceSphereMeasure V hm_pos hφ
  have hprob : (uniformSubspaceSphereMeasure d V).real
      {X : EuclideanSpace ℝ (Fin d) | 3 * ‖φ‖ ^ 2 / (m : ℝ) ≤ ⟪X, φ⟫_ℝ ^ 2} =
      (stdGaussianSeqMeasure m).real
        {z : Fin m → ℝ |
          3 * ‖φ‖ ^ 2 / (m : ℝ) ≤ ‖φ‖ ^ 2 * (z ⟨0, hm_pos⟩ ^ 2 / ∑ i : Fin m, z i ^ 2)} := by
    change (uniformSubspaceSphereMeasure d V).real
        ((fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, φ⟫_ℝ ^ 2) ⁻¹'
          Set.Ici (3 * ‖φ‖ ^ 2 / (m : ℝ))) = _
    rw [← map_measureReal_apply (by fun_prop) hmeas, hmap,
      map_measureReal_apply (by fun_prop) hmeas]
    rfl
  rw [hprob]
  refine (stdGaussianSeqMeasure_ratio_ge_three_div hV).trans
    (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hz ⊢
  calc 3 * ‖φ‖ ^ 2 / (m : ℝ)
    _ = ‖φ‖ ^ 2 * (3 / (m : ℝ)) := by ring
    _ ≤ ‖φ‖ ^ 2 * (z ⟨0, hm_pos⟩ ^ 2 / ∑ i : Fin m, z i ^ 2) :=
      mul_le_mul_of_nonneg_left hz (sq_nonneg ‖φ‖)

/-- Subspace spherical projection anti-concentration: if $V \subseteq \mathbb{R}^d$
is a linear subspace of dimension $\dim(V) \ge 4$ and the orthogonal projection of $\theta_\star$
onto $V$ satisfies $\|P_V \theta_\star\|^2 \ge r^2 / 2$, then for
$X \sim \mathrm{Unif}(\mathbb{S}^{d-1}_1 \cap V)$,
$$\mathbb{P}\left(\langle X, \theta_\star \rangle^2 \ge \frac{3 r^2}{2 d}\right) \ge
c_{\mathrm{sphere}} > 0.$$ -/
theorem lem_sphere_subspace_proj {d : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : 4 ≤ Module.finrank ℝ V) (r : ℝ) (θ_star : EuclideanSpace ℝ (Fin d))
    (hproj : r ^ 2 / 2 ≤ ‖V.starProjection θ_star‖ ^ 2) :
    sphereAntiConcConst ≤
      (uniformSubspaceSphereMeasure d V).real
        {X : EuclideanSpace ℝ (Fin d) | 3 * r ^ 2 / (2 * (d : ℝ)) ≤ ⟪X, θ_star⟫_ℝ ^ 2} := by
  let φ : EuclideanSpace ℝ (Fin d) := V.starProjection θ_star
  have hφ : φ ∈ V := (V.orthogonalProjectionOnto θ_star).2
  have hm_le_d : Module.finrank ℝ V ≤ d := by
    calc Module.finrank ℝ V
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le V
      _ = d := finrank_euclideanSpace_fin
  have hm_pos : (0 : ℝ) < Module.finrank ℝ V := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hthresh : 3 * r ^ 2 / (2 * (d : ℝ)) ≤ 3 * ‖φ‖ ^ 2 / (Module.finrank ℝ V : ℝ) := by
    calc 3 * r ^ 2 / (2 * (d : ℝ))
      _ = 3 * (r ^ 2 / 2) / (d : ℝ) := by ring
      _ ≤ 3 * ‖φ‖ ^ 2 / (d : ℝ) := by
        refine div_le_div_of_nonneg_right (by linarith) hd_pos.le
      _ ≤ 3 * ‖φ‖ ^ 2 / (Module.finrank ℝ V : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm_pos (Nat.cast_le.mpr hm_le_d)
  have hmeas_sub : Measurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ sphereProj d 1 (V.starProjection x)) :=
    (measurable_sphereProj d 1).comp V.starProjection.continuous.measurable
  have hmap_eq :
      Measure.map (fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, θ_star⟫_ℝ ^ 2)
        (uniformSubspaceSphereMeasure d V) =
      Measure.map (fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, φ⟫_ℝ ^ 2)
        (uniformSubspaceSphereMeasure d V) := by
    rw [uniformSubspaceSphereMeasure_def,
      Measure.map_map (by fun_prop) hmeas_sub,
      Measure.map_map (by fun_prop) hmeas_sub]
    congr 1
    funext x
    simp only [Function.comp_apply]
    have hxV : sphereProj d 1 (V.starProjection x) ∈ V :=
      V.smul_mem _ (V.orthogonalProjectionOnto x).2
    rw [← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hxV]
  have hmeas : MeasurableSet (Set.Ici (3 * r ^ 2 / (2 * (d : ℝ)))) := measurableSet_Ici
  have hprob : (uniformSubspaceSphereMeasure d V).real
      {X : EuclideanSpace ℝ (Fin d) | 3 * r ^ 2 / (2 * (d : ℝ)) ≤ ⟪X, θ_star⟫_ℝ ^ 2} =
      (uniformSubspaceSphereMeasure d V).real
        {X : EuclideanSpace ℝ (Fin d) | 3 * r ^ 2 / (2 * (d : ℝ)) ≤ ⟪X, φ⟫_ℝ ^ 2} := by
    change (uniformSubspaceSphereMeasure d V).real
        ((fun X : EuclideanSpace ℝ (Fin d) ↦ ⟪X, θ_star⟫_ℝ ^ 2) ⁻¹'
          Set.Ici (3 * r ^ 2 / (2 * (d : ℝ)))) = _
    rw [← map_measureReal_apply (by fun_prop) hmeas, hmap_eq,
      map_measureReal_apply (by fun_prop) hmeas]
    rfl
  rw [hprob]
  refine (lem_sphere_three_mul V hV hφ).trans
    (measureReal_mono (fun X hX ↦ hthresh.trans hX) (measure_ne_top _ _))

/-! ### 5. Spherical Cap Concentration -/

/-- Gaussian quadratic-form exponential tail bound for $Z \sim \mathcal{N}(0, I_d)$ when $d \ge 8$:
$$\mathbb{P}\left(Z_0^2 \ge \frac{3}{4} \sum_{i=1}^d Z_i^2\right) \le
\exp\left(-\frac{3d}{16}\right).$$ -/
theorem stdGaussianSeqMeasure_first_sq_ge_three_quarters_le {d : ℕ} (hd : 8 ≤ d) :
    (stdGaussianSeqMeasure d).real
      {z : Fin d → ℝ | (3 / 4 : ℝ) * (∑ i : Fin d, z i ^ 2) ≤ z ⟨0, by omega⟩ ^ 2} ≤
      Real.exp (-3 * (d : ℝ) / 16) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let w : Fin d → ℝ := fun j ↦ if j = i₀ then (1 / 3 : ℝ) else (-1 : ℝ)
  let Q : (Fin d → ℝ) → ℝ := fun z ↦ ∑ j : Fin d, w j * z j ^ 2
  have hQ_eq : ∀ z : Fin d → ℝ,
      Q z = (4 / 3 : ℝ) * (z i₀ ^ 2 - (3 / 4 : ℝ) * ∑ i : Fin d, z i ^ 2) := fun z ↦ by
    have h1 := (Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ w j * z j ^ 2)
      (Finset.mem_univ i₀)).symm
    have h2 := (Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ z j ^ 2)
      (Finset.mem_univ i₀)).symm
    have h1' : (∑ j ∈ Finset.univ.erase i₀, w j * z j ^ 2) =
        -(∑ j ∈ Finset.univ.erase i₀, z j ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ i₀ := Finset.ne_of_mem_erase hj
      simp [w, hj0]
    have hw0 : w i₀ = 1 / 3 := by simp [w]
    dsimp only [Q]
    rw [h1, hw0, h1', h2]
    ring
  have hset : {z : Fin d → ℝ | (3 / 4 : ℝ) * (∑ i : Fin d, z i ^ 2) ≤ z i₀ ^ 2} =
      {z : Fin d → ℝ | 0 ≤ Q z} := by
    ext z
    simp only [Set.mem_ofPred_eq, hQ_eq z]
    constructor <;> intro h <;> linarith
  have hw_lt : ∀ j : Fin d, 2 * (1 : ℝ) * w j < 1 := fun j ↦ by
    dsimp only [w]
    split_ifs <;> norm_num
  have hint : (1 : ℝ) ∈ integrableExpSet Q (stdGaussianSeqMeasure d) := by
    rw [stdGaussianSeqMeasure_def]
    exact (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w 1).mpr hw_lt
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := stdGaussianSeqMeasure d)
    (X := Q) (t := 1) 0 zero_le_one hint
  simp only [mul_zero, Real.exp_zero, one_mul] at hchernoff
  have hmgf : mgf Q (stdGaussianSeqMeasure d) 1 = (3 : ℝ) ^ (-((d : ℝ) - 2) / 2) := by
    rw [stdGaussianSeqMeasure_def,
      TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (w := w) (t := 1) hw_lt,
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ (1 - 2 * 1 * w j) ^ (-1 / 2 : ℝ))
        (Finset.mem_univ i₀)]
    have h0 : (1 - 2 * 1 * w i₀) ^ (-1 / 2 : ℝ) = (3 : ℝ) ^ (1 / 2 : ℝ) := by
      simp only [w, ↓reduceIte]
      rw [show (1 - 2 * 1 * (1 / 3 : ℝ)) = (3 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      norm_num
    have herase : (∏ j ∈ Finset.univ.erase i₀, (1 - 2 * 1 * w j) ^ (-1 / 2 : ℝ)) =
        ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ (d - 1) := by
      have hcongr : ∀ j ∈ Finset.univ.erase i₀,
          (1 - 2 * 1 * w j) ^ (-1 / 2 : ℝ) = (3 : ℝ) ^ (-1 / 2 : ℝ) := fun j hj ↦ by
        have hj0 : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp only [w, hj0, ↓reduceIte]
        norm_num
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [h0, herase, ← Real.rpow_natCast ((3 : ℝ) ^ (-1 / 2 : ℝ)) (d - 1),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hset]
  refine hchernoff.trans ?_
  rw [hmgf, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine Real.exp_le_exp.mpr ?_
  have hexp_neg_half := Real.add_one_le_exp (-1 / 2 : ℝ)
  have hexp_prod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_half_le : Real.exp (1 / 2) ≤ 3 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hlog3 : 1 / 2 ≤ Real.log 3 := by
    calc (1 / 2 : ℝ)
      _ = Real.log (Real.exp (1 / 2)) := (Real.log_exp (1 / 2)).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos _) hexp_half_le
  have hd8 : (8 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  nlinarith

/-- Spherical cap concentration (weak inequality for non-zero radius $r \ne 0$): for $d \ge 8$,
$r \ne 0$, and $a \in \mathbb{B}^d_1$,
$$\mathbb{P}_{\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)}
\left(\langle a, \theta \rangle^2 \ge \frac{3}{4} r^2\right) \le
\exp\left(-\frac{3d}{16}\right).$$ -/
theorem uniformSphereMeasure_inner_sq_ge_three_quarters_le {d : ℕ} (hd : 8 ≤ d) {r : ℝ}
    (hr : r ≠ 0) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ euclideanBall d 1) :
    (uniformSphereMeasure d r).real
      {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪a, θ⟫_ℝ ^ 2} ≤
      Real.exp (-3 * (d : ℝ) / 16) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hrot := map_inner_uniformSphereMeasure_eq_map_norm_mul_coord r a i₀
  have hmeas : MeasurableSet {y : ℝ | (3 / 4 : ℝ) * r ^ 2 ≤ y ^ 2} :=
    measurableSet_le measurable_const (measurable_id.pow_const 2)
  have hprob : (uniformSphereMeasure d r).real
      {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪a, θ⟫_ℝ ^ 2} =
      (uniformSphereMeasure d r).real
        {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ (‖a‖ * θ i₀) ^ 2} := by
    change (uniformSphereMeasure d r).real
        ((fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪a, θ⟫_ℝ) ⁻¹'
          {y : ℝ | (3 / 4 : ℝ) * r ^ 2 ≤ y ^ 2}) = _
    rw [← map_measureReal_apply (by fun_prop) hmeas, hrot,
      map_measureReal_apply (by fun_prop) hmeas]
    rfl
  rw [hprob]
  have ha1 : ‖a‖ ^ 2 ≤ 1 := by
    have h := mem_euclideanBall_iff.mp ha
    nlinarith [norm_nonneg a]
  have hsub1 : {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ (‖a‖ * θ i₀) ^ 2} ⊆
      {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ (θ i₀) ^ 2} := fun θ hθ ↦ by
    simp only [Set.mem_ofPred_eq] at hθ ⊢
    calc (3 / 4 : ℝ) * r ^ 2
      _ ≤ (‖a‖ * θ i₀) ^ 2 := hθ
      _ = ‖a‖ ^ 2 * (θ i₀) ^ 2 := mul_pow _ _ 2
      _ ≤ 1 * (θ i₀) ^ 2 := mul_le_mul_of_nonneg_right ha1 (sq_nonneg _)
      _ = (θ i₀) ^ 2 := one_mul _
  refine (measureReal_mono hsub1 (measure_ne_top _ _)).trans ?_
  have hmeas2 : MeasurableSet
      {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ (θ i₀) ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hmeas_symm : Measurable (WithLp.equiv 2 (Fin d → ℝ)).symm :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  rw [uniformSphereMeasure_def, stdGaussianVecMeasure_def,
    map_measureReal_apply (measurable_sphereProj d r) hmeas2,
    map_measureReal_apply hmeas_symm (hmeas2.preimage (measurable_sphereProj d r))]
  have hsub2 : ((WithLp.equiv 2 (Fin d → ℝ)).symm ⁻¹' (sphereProj d r ⁻¹'
      {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ (θ i₀) ^ 2})) ⊆
      {z : Fin d → ℝ | (3 / 4 : ℝ) * (∑ i : Fin d, z i ^ 2) ≤ z i₀ ^ 2} := fun z hz ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sphereProj_def, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply] at hz ⊢
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hnorm_sq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
        ∑ i : Fin d, z i ^ 2 :=
      EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z)
    have hrew : (r / ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ * z i₀) ^ 2 =
        r ^ 2 * z i₀ ^ 2 / ∑ i : Fin d, z i ^ 2 := by
      rw [mul_pow, div_pow, hnorm_sq]; ring
    rw [hrew] at hz
    have hsum_pos : 0 < ∑ i : Fin d, z i ^ 2 := by
      by_contra hnot
      push Not at hnot
      have hsum_zero : (∑ i : Fin d, z i ^ 2) = 0 :=
        le_antisymm hnot (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))
      rw [hsum_zero, div_zero] at hz
      linarith
    rw [le_div_iff₀ hsum_pos] at hz
    nlinarith
  exact (measureReal_mono hsub2 (measure_ne_top _ _)).trans
    (stdGaussianSeqMeasure_first_sq_ge_three_quarters_le hd)

/-- Spherical cap concentration for positive radius $r > 0$. -/
theorem uniformSphereMeasure_inner_sq_ge_three_quarters_le_of_pos {d : ℕ} (hd : 8 ≤ d) {r : ℝ}
    (hr : 0 < r) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ euclideanBall d 1) :
    (uniformSphereMeasure d r).real
      {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪a, θ⟫_ℝ ^ 2} ≤
      Real.exp (-3 * (d : ℝ) / 16) :=
  uniformSphereMeasure_inner_sq_ge_three_quarters_le hd hr.ne' ha

/-- Spherical cap concentration (strict inequality inside event, valid for all
$r \in \mathbb{R}$ including $r = 0$): for $d \ge 8$, $r \in \mathbb{R}$, and $a \in
\mathbb{B}^d_1$,
$$\mathbb{P}_{\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)}
\left(\langle a, \theta \rangle^2 > \frac{3}{4} r^2\right) \le
\exp\left(-\frac{3d}{16}\right).$$ -/
theorem uniformSphereMeasure_inner_sq_gt_three_quarters_le {d : ℕ} (hd : 8 ≤ d) (r : ℝ)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ euclideanBall d 1) :
    (uniformSphereMeasure d r).real
      {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 < ⟪a, θ⟫_ℝ ^ 2} ≤
      Real.exp (-3 * (d : ℝ) / 16) := by
  by_cases hr : r = 0
  · subst hr
    have hpre : sphereProj d 0 ⁻¹'
        {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * (0 : ℝ) ^ 2 < ⟪a, θ⟫_ℝ ^ 2} = ∅ := by
      ext x
      simp [sphereProj_def]
    rw [uniformSphereMeasure_def,
      map_measureReal_apply (measurable_sphereProj d 0)
        (measurableSet_lt measurable_const (by fun_prop)),
      hpre, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hsub : {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 < ⟪a, θ⟫_ℝ ^ 2} ⊆
        {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪a, θ⟫_ℝ ^ 2} :=
      fun _ (hθ : (3 / 4 : ℝ) * r ^ 2 < _) ↦ le_of_lt hθ
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (uniformSphereMeasure_inner_sq_ge_three_quarters_le hd hr ha)

end Papers.arxiv_2106_01660
