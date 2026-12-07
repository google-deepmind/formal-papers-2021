module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Gopalan, Venkatesh Saligrama,
   Braghadeesh Lakshminarayanan, "Bandit Quickest Changepoint Detection", arXiv:2107.10492 (v3),
   https://arxiv.org/abs/2107.10492. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2107_10492.FalseAlarm
public import Papers.arxiv_2107_10492.ExploreDrift

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Bandit Quickest Changepoint Detection: Linear Gaussian Sensing and Exploration Support

Instantiates the parametric bandit quickest changepoint detection model of Gopalan, Saligrama,
and Lakshminarayanan, *Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`), on
`EuclideanSpace ℝ (Fin d)` with additive Gaussian observation noise.

## Main declarations

- `gaussianLinearObs`, `unitGaussianLinearObs`, `gaussianActionObs`, `kieferWolfowitzOp`:
  linear Gaussian observation laws, marginal KL formulas, and Kiefer–Wolfowitz design operator.
- `isSeparableChangeSet_gaussianActionObs`, `hasBoundedMarginalKL_gaussianActionObs`,
  `hasSubgaussianLLR_gaussianActionObs`, `gaussianActionObs_assumptions`: standing assumptions.
- `subsetProbeVec`, `anomalyVec`, `unitGaussianLinearObs_subsetProbeVec_anomalyVec`: spatial
  location-subset probing with unit-norm SNR normalization.
- `sparseParam`, `sparseChangeSet`, `sparseGaussianObs`, `nonAdaptiveUniformObs`,
  `paramGap_sparseGaussianObs`, `adaptive_vs_nonAdaptive_sparseGaussianObs`: sparse coordinate
  sensing model, parameter gap $\delta^2 / (4 d)$, and factor-$d$ adaptivity gain.
- `incompleteSupportDetector`, `epsGreedy_incompleteSupport_counterexample`: 2D linear Gaussian
  counterexample under incomplete exploration support.

## Source correspondence

- `bqcd_arxiv.tex:190-196` and Figure 1: location-subset probing model.
- `bqcd_arxiv.tex:592-593`, `687-700` (`695`): linear Gaussian sensing and Kiefer–Wolfowitz $H$.
- `bqcd_arxiv.tex:648`: sparse coordinate change, $\Delta_\theta = \delta^2 / (4 d)$, and factor-$d$
  adaptivity gain.

## Formalization notes

See `Papers/arxiv_2107_10492/README.md#formalization-notes` Item 2 (`bqcd_arxiv.tex:628`, `1107`):
`π (a*(θ*)) > 0` alone does not ensure $\Delta_\theta > 0$ or $O(\log \beta)$ detection delay
(`epsGreedy_incompleteSupport_counterexample`).
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### Canonical linear Gaussian sensing model and Kiefer–Wolfowitz exploration form -/
section LinearGaussianModel

/-- Linear Gaussian observation law $\mathcal{N}(\langle a, \theta\rangle, v)$ on `ℝ`. -/
noncomputable def gaussianLinearObs {d : ℕ} (v : ℝ≥0) (θ a : EuclideanSpace ℝ (Fin d)) :
    Measure ℝ := gaussianReal (inner ℝ a θ) v

theorem gaussianLinearObs_def {d : ℕ} (v : ℝ≥0) (θ a : EuclideanSpace ℝ (Fin d)) :
    gaussianLinearObs v θ a = gaussianReal (inner ℝ a θ) v := by rw [gaussianLinearObs]
/-- Every `gaussianLinearObs v θ a` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGaussianLinearObs {d : ℕ} (v : ℝ≥0)
    (θ a : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (gaussianLinearObs v θ a) := by
  rw [gaussianLinearObs_def]; infer_instance
/-- Unit-variance specialization $\mathcal{N}(\langle a, \theta\rangle, 1)$. -/
noncomputable def unitGaussianLinearObs {d : ℕ} (θ a : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  gaussianLinearObs 1 θ a
theorem unitGaussianLinearObs_def {d : ℕ} (θ a : EuclideanSpace ℝ (Fin d)) :
    unitGaussianLinearObs θ a = gaussianLinearObs 1 θ a := by rw [unitGaussianLinearObs]
/-- Every `unitGaussianLinearObs θ a` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitGaussianLinearObs {d : ℕ}
    (θ a : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (unitGaussianLinearObs θ a) := by
  rw [unitGaussianLinearObs_def]; infer_instance
/-- Action-indexed linear Gaussian observation model induced by `actVec` and variance `v`. -/
noncomputable def gaussianActionObs {A : Type*} {d : ℕ} (v : ℝ≥0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (a : A) :
    Measure ℝ := gaussianLinearObs v θ (actVec a)
theorem gaussianActionObs_def {A : Type*} {d : ℕ} (v : ℝ≥0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (a : A) :
    gaussianActionObs v actVec θ a = gaussianLinearObs v θ (actVec a) := by rw [gaussianActionObs]
/-- Every `gaussianActionObs v actVec θ a` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGaussianActionObs {A : Type*} {d : ℕ} (v : ℝ≥0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (a : A) :
    IsProbabilityMeasure (gaussianActionObs v actVec θ a) := by
  rw [gaussianActionObs_def]; infer_instance
/-- Mutual absolute continuity of `gaussianLinearObs v` for nonzero variance `v ≠ 0`. -/
theorem gaussianLinearObs_absolutelyContinuous {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (θ₁ θ₂ a : EuclideanSpace ℝ (Fin d)) :
    gaussianLinearObs v θ₁ a ≪ gaussianLinearObs v θ₂ a := by
  rw [gaussianLinearObs_def, gaussianLinearObs_def]
  exact gaussianReal_absolutelyContinuous_gaussianReal _ _ hv hv
/-- Mutual absolute continuity of `gaussianActionObs v actVec` for nonzero variance `v ≠ 0`. -/
theorem gaussianActionObs_absolutelyContinuous {A : Type*} {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (a : A) :
    gaussianActionObs v actVec θ₁ a ≪ gaussianActionObs v actVec θ₂ a :=
  gaussianLinearObs_absolutelyContinuous hv θ₁ θ₂ (actVec a)
/-- Exact extended-nonnegative marginal KL divergence of `gaussianLinearObs v` (`v ≠ 0`). -/
theorem marginalKL_gaussianLinearObs {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (θ₁ θ₂ a : EuclideanSpace ℝ (Fin d)) : marginalKL (gaussianLinearObs v) θ₁ θ₂ a =
      ENNReal.ofReal ((inner ℝ a (θ₁ - θ₂)) ^ 2 / (2 * (v : ℝ))) := by
  rw [marginalKL_def, gaussianLinearObs_def, gaussianLinearObs_def,
    klDiv_gaussianReal_same_var _ _ hv, inner_sub_right]
/-- Exact real-valued marginal KL divergence of `gaussianLinearObs v` (`v ≠ 0`). -/
theorem marginalKLReal_gaussianLinearObs {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (θ₁ θ₂ a : EuclideanSpace ℝ (Fin d)) : marginalKLReal (gaussianLinearObs v) θ₁ θ₂ a =
      (inner ℝ a (θ₁ - θ₂)) ^ 2 / (2 * (v : ℝ)) := by
  rw [marginalKLReal_def, gaussianLinearObs_def, gaussianLinearObs_def,
    toReal_klDiv_gaussianReal_same_var _ _ hv, inner_sub_right]
/-- Unit-variance specialization of `marginalKL_gaussianLinearObs`. -/
theorem marginalKL_unitGaussianLinearObs {d : ℕ} (θ₁ θ₂ a : EuclideanSpace ℝ (Fin d)) :
    marginalKL unitGaussianLinearObs θ₁ θ₂ a = ENNReal.ofReal ((inner ℝ a (θ₁ - θ₂)) ^ 2 / 2) := by
  rw [marginalKL_def, unitGaussianLinearObs_def, unitGaussianLinearObs_def, ← marginalKL_def,
    marginalKL_gaussianLinearObs one_ne_zero]; simp
/-- Unit-variance specialization of `marginalKLReal_gaussianLinearObs`. -/
theorem marginalKLReal_unitGaussianLinearObs {d : ℕ} (θ₁ θ₂ a : EuclideanSpace ℝ (Fin d)) :
    marginalKLReal unitGaussianLinearObs θ₁ θ₂ a = (inner ℝ a (θ₁ - θ₂)) ^ 2 / 2 := by
  rw [marginalKLReal_def, unitGaussianLinearObs_def, unitGaussianLinearObs_def,
    ← marginalKLReal_def, marginalKLReal_gaussianLinearObs one_ne_zero]; simp
/-- Exact extended-nonnegative marginal KL formula for `gaussianActionObs v actVec` (`v ≠ 0`). -/
theorem marginalKL_gaussianActionObs {A : Type*} {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (a : A) :
    marginalKL (gaussianActionObs v actVec) θ₁ θ₂ a =
      ENNReal.ofReal ((inner ℝ (actVec a) (θ₁ - θ₂)) ^ 2 / (2 * (v : ℝ))) := by
  rw [marginalKL_def, gaussianActionObs_def, gaussianActionObs_def, ← marginalKL_def,
    marginalKL_gaussianLinearObs hv]
/-- Exact real-valued marginal KL formula for `gaussianActionObs v actVec` (`v ≠ 0`). -/
theorem marginalKLReal_gaussianActionObs {A : Type*} {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (a : A) :
    marginalKLReal (gaussianActionObs v actVec) θ₁ θ₂ a =
      (inner ℝ (actVec a) (θ₁ - θ₂)) ^ 2 / (2 * (v : ℝ)) := by
  rw [marginalKLReal_def, gaussianActionObs_def, gaussianActionObs_def, ← marginalKLReal_def,
    marginalKLReal_gaussianLinearObs hv]
/-- Kiefer–Wolfowitz exploration design operator $H = \sum_a \pi(a) a a^\top$. -/
noncomputable def kieferWolfowitzOp {A : Type*} [Fintype A] {d : ℕ}
    (actVec : A → EuclideanSpace ℝ (Fin d)) (π : PMF A) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ a : A, (π a).toReal • ContinuousLinearMap.smulRight (innerSL ℝ (actVec a)) (actVec a)
theorem kieferWolfowitzOp_def {A : Type*} [Fintype A] {d : ℕ}
    (actVec : A → EuclideanSpace ℝ (Fin d)) (π : PMF A) : kieferWolfowitzOp actVec π =
      ∑ a : A, (π a).toReal • ContinuousLinearMap.smulRight (innerSL ℝ (actVec a)) (actVec a) := by
  rw [kieferWolfowitzOp]
/-- Quadratic form $\langle u, H u\rangle = \sum_a \pi(a) \langle a, u\rangle^2$ for `H`. -/
theorem inner_kieferWolfowitzOp {A : Type*} [Fintype A] {d : ℕ}
    (actVec : A → EuclideanSpace ℝ (Fin d)) (π : PMF A) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (kieferWolfowitzOp actVec π u) =
      ∑ a : A, (π a).toReal * (inner ℝ (actVec a) u) ^ 2 := by
  rw [kieferWolfowitzOp_def, sum_apply, inner_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_right, real_inner_comm u (actVec a)]; ring
/-- Average exploration KL divergence under `gaussianActionObs v actVec` (`v ≠ 0`). -/
theorem avgExploreKL_gaussianActionObs {A : Type} [Fintype A] {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (π : PMF A) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    avgExploreKL (gaussianActionObs v actVec) π θ₁ θ₂ =
      (1 / (2 * (v : ℝ))) * ∑ a : A, (π a).toReal * (inner ℝ (actVec a) (θ₁ - θ₂)) ^ 2 := by
  rw [avgExploreKL_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [marginalKLReal_gaussianActionObs hv]; ring
/-- Kiefer–Wolfowitz quadratic form for `avgExploreKL` at unit variance (`v = 1`). -/
theorem avgExploreKL_unitGaussianActionObs {A : Type} [Fintype A] {d : ℕ}
    (actVec : A → EuclideanSpace ℝ (Fin d)) (π : PMF A) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    avgExploreKL (gaussianActionObs 1 actVec) π θ₁ θ₂ =
      (1 / 2 : ℝ) * ∑ a : A, (π a).toReal * (inner ℝ (actVec a) (θ₁ - θ₂)) ^ 2 := by
  simpa using avgExploreKL_gaussianActionObs (v := 1) one_ne_zero actVec π θ₁ θ₂
/-- Operator quadratic form $\bar{D}_{\theta_1, \theta_2} =
\frac{1}{2}\langle \theta_1 - \theta_2, H(\theta_1 - \theta_2)\rangle$. -/
theorem avgExploreKL_unitGaussianActionObs_eq_inner {A : Type} [Fintype A] {d : ℕ}
    (actVec : A → EuclideanSpace ℝ (Fin d)) (π : PMF A) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    avgExploreKL (gaussianActionObs 1 actVec) π θ₁ θ₂ =
      (1 / 2 : ℝ) * inner ℝ (θ₁ - θ₂) (kieferWolfowitzOp actVec π (θ₁ - θ₂)) := by
  rw [avgExploreKL_unitGaussianActionObs, inner_kieferWolfowitzOp]
private lemma llr_gaussianReal_same_var_ae (m m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    llr (gaussianReal m₁ v) (gaussianReal m₂ v) =ᵐ[gaussianReal m v]
      fun x ↦ ((m₁ - m₂) / (v : ℝ)) * x + (m₂ ^ 2 - m₁ ^ 2) / (2 * (v : ℝ)) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  filter_upwards [(gaussianReal_absolutelyContinuous m hv).ae_le
    (llr_gaussianReal_ae_volume m₁ m₂ hv hv)] with x hx
  rw [hx, div_self hv', Real.log_one, mul_zero, zero_sub]; field_simp [hv']; ring
private lemma hasSubgaussianMGF_mul_sub_gaussianReal (c m : ℝ) (v : ℝ≥0) {r : ℝ}
    (hr0 : 0 ≤ r) (hcr : c ^ 2 * (v : ℝ) ≤ r) :
    HasSubgaussianMGF (fun x ↦ c * (x - m)) (Real.toNNReal r) (gaussianReal m v) := by
  have heq : ∀ t x : ℝ, Real.exp (t * (c * (x - m))) =
      Real.exp (-(t * c * m)) * Real.exp ((t * c) * x) :=
    fun t x ↦ by rw [← Real.exp_add]; congr 1; ring
  refine ⟨fun t ↦ by simp_rw [heq t]; exact (integrable_exp_mul_gaussianReal _).const_mul _,
    fun t ↦ ?_⟩
  have hmgf : ∫ x, Real.exp ((t * c) * x) ∂gaussianReal m v =
      Real.exp (m * (t * c) + (v : ℝ) * (t * c) ^ 2 / 2) :=
    congrFun (mgf_id_gaussianReal (μ := m) (v := v)) (t * c)
  rw [mgf]; simp_rw [heq t]; rw [integral_const_mul, hmgf, ← Real.exp_add, Real.coe_toNNReal r hr0]
  refine Real.exp_le_exp.mpr ?_
  rw [show -(t * c * m) + (m * (t * c) + (v : ℝ) * (t * c) ^ 2 / 2) =
    (c ^ 2 * (v : ℝ)) * t ^ 2 / 2 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcr (sq_nonneg t)) (by norm_num)
/-- Sufficient condition for `IsSeparableChangeSet` on `gaussianActionObs v actVec` (`v ≠ 0`). -/
theorem isSeparableChangeSet_gaussianActionObs {A : Type} {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (Θ₁ : Finset (EuclideanSpace ℝ (Fin d)))
    (hdet : ∀ θ ∈ Θ₁, ∃ a : A, inner ℝ (actVec a) θ ≠ inner ℝ (actVec a) θ₀)
    (hsep : ∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, θ ≠ θ' →
      ∃ a : A, inner ℝ (actVec a) θ ≠ inner ℝ (actVec a) θ') :
    IsSeparableChangeSet (gaussianActionObs v actVec) θ₀ Θ₁ := by
  have hv_pos : (0 : ℝ) < 2 * (v : ℝ) := by
    have : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv); linarith
  have hpos : ∀ {θ θ' : EuclideanSpace ℝ (Fin d)} {a : A},
      inner ℝ (actVec a) θ ≠ inner ℝ (actVec a) θ' →
      0 < marginalKL (gaussianActionObs v actVec) θ θ' a := fun {θ θ' a} ha ↦ by
    rw [marginalKL_gaussianActionObs hv, ENNReal.ofReal_pos, inner_sub_right]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha)) hv_pos
  rw [isSeparableChangeSet_iff]
  exact ⟨fun θ hθ ↦ let ⟨a, ha⟩ := hdet θ hθ; ⟨a, hpos ha⟩,
    fun θ hθ θ' hθ' hne ↦ let ⟨a, ha⟩ := hsep θ hθ θ' hθ' hne; ⟨a, hpos ha⟩⟩
/-- Sufficient condition for `HasBoundedMarginalKL` on `gaussianActionObs v actVec` (`v ≠ 0`). -/
theorem hasBoundedMarginalKL_gaussianActionObs {A : Type} {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (Θ₁ : Finset (EuclideanSpace ℝ (Fin d))) {Dmax : ℝ} (hD0 : 0 ≤ Dmax)
    (hbound : ∀ θ₁ ∈ insert θ₀ (Θ₁ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ θ₂ ∈ insert θ₀ (Θ₁ : Set (EuclideanSpace ℝ (Fin d))), ∀ a : A,
        (inner ℝ (actVec a) (θ₁ - θ₂)) ^ 2 / (2 * (v : ℝ)) ≤ Dmax) :
    HasBoundedMarginalKL (gaussianActionObs v actVec) θ₀ Θ₁ Dmax := by
  rw [hasBoundedMarginalKL_iff]; exact ⟨hD0, fun θ₁ h₁ θ₂ h₂ a ↦ by
    rw [marginalKL_gaussianActionObs hv]; exact ENNReal.ofReal_le_ofReal (hbound θ₁ h₁ θ₂ h₂ a)⟩
/-- Verification of `HasSubgaussianLLR` for `gaussianActionObs v actVec` (`v ≠ 0`). -/
theorem hasSubgaussianLLR_gaussianActionObs {A : Type} {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (Θ₁ : Finset (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r)
    (hbound : ∀ θ' ∈ insert θ₀ (Θ₁ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ θ'' ∈ insert θ₀ (Θ₁ : Set (EuclideanSpace ℝ (Fin d))), ∀ a : A,
        (inner ℝ (actVec a) (θ' - θ'')) ^ 2 / (v : ℝ) ≤ r) :
    HasSubgaussianLLR (gaussianActionObs v actVec) θ₀ Θ₁ r := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [hasSubgaussianLLR_iff]
  refine ⟨hr, fun θ' _ θ'' _ a ↦ gaussianActionObs_absolutelyContinuous hv actVec θ' θ'' a,
    fun θ _ θ' hθ' θ'' hθ'' a ↦ ?_⟩
  simp only [gaussianActionObs_def, gaussianLinearObs_def]
  let m := inner ℝ (actVec a) θ; let m₁ := inner ℝ (actVec a) θ'; let m₂ := inner ℝ (actVec a) θ''
  have hae := llr_gaussianReal_same_var_ae m m₁ m₂ hv
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have hmean : ∫ y, llr (gaussianReal m₁ v) (gaussianReal m₂ v) y ∂gaussianReal m v =
      ((m₁ - m₂) / (v : ℝ)) * m + (m₂ ^ 2 - m₁ ^ 2) / (2 * (v : ℝ)) := by
    rw [integral_congr_ae hae, integral_add (hint_id.const_mul _) (integrable_const _),
      integral_const_mul, integral_id_gaussianReal, integral_const, probReal_univ, one_smul]
  have hcr : ((m₁ - m₂) / (v : ℝ)) ^ 2 * (v : ℝ) ≤ r := by
    rw [show ((m₁ - m₂) / (v : ℝ)) ^ 2 * (v : ℝ) = (inner ℝ (actVec a) (θ' - θ'')) ^ 2 / (v : ℝ)
      by dsimp only [m₁, m₂]; rw [← inner_sub_right]; field_simp [hv_pos.ne']]
    exact hbound θ' hθ' θ'' hθ'' a
  exact (hasSubgaussianMGF_mul_sub_gaussianReal ((m₁ - m₂) / (v : ℝ)) m v hr.le hcr).congr (by
    filter_upwards [hae] with x hx; rw [hx, hmean]; ring)
/-- Joint satisfaction of `IsSeparableChangeSet`, `HasBoundedMarginalKL`, and `HasSubgaussianLLR`
for `gaussianActionObs v actVec` (`v ≠ 0`). -/
theorem gaussianActionObs_assumptions {A : Type} {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (actVec : A → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (Θ₁ : Finset (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r)
    (hdet : ∀ θ ∈ Θ₁, ∃ a : A, inner ℝ (actVec a) θ ≠ inner ℝ (actVec a) θ₀)
    (hsep : ∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, θ ≠ θ' →
      ∃ a : A, inner ℝ (actVec a) θ ≠ inner ℝ (actVec a) θ')
    (hbound : ∀ θ₁ ∈ insert θ₀ (Θ₁ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ θ₂ ∈ insert θ₀ (Θ₁ : Set (EuclideanSpace ℝ (Fin d))), ∀ a : A,
        (inner ℝ (actVec a) (θ₁ - θ₂)) ^ 2 / (v : ℝ) ≤ r) :
    IsSeparableChangeSet (gaussianActionObs v actVec) θ₀ Θ₁ ∧
      HasBoundedMarginalKL (gaussianActionObs v actVec) θ₀ Θ₁ (r / 2) ∧
      HasSubgaussianLLR (gaussianActionObs v actVec) θ₀ Θ₁ r :=
  ⟨isSeparableChangeSet_gaussianActionObs hv actVec θ₀ Θ₁ hdet hsep,
    hasBoundedMarginalKL_gaussianActionObs hv actVec θ₀ Θ₁ (by linarith) fun θ₁ h₁ θ₂ h₂ a ↦ by
      have hb := hbound θ₁ h₁ θ₂ h₂ a
      rw [show (inner ℝ (actVec a) (θ₁ - θ₂)) ^ 2 / (2 * (v : ℝ)) =
        ((inner ℝ (actVec a) (θ₁ - θ₂)) ^ 2 / (v : ℝ)) / 2 by ring]; linarith,
    hasSubgaussianLLR_gaussianActionObs hv actVec θ₀ Θ₁ hr hbound⟩
end LinearGaussianModel
/-! ### Spatial location-subset probing model (`bqcd_arxiv.tex:190-196` and Figure 1) -/
section SubsetProbingModel
/-- Constant-SNR normalized indicator probe vector on `A : Finset (Fin N)`. -/
noncomputable def subsetProbeVec {N : ℕ} (A : Finset (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦ if j ∈ A then (Real.sqrt (A.card : ℝ))⁻¹ else 0
@[simp] theorem subsetProbeVec_ofLp {N : ℕ} (A : Finset (Fin N)) (j : Fin N) :
    (subsetProbeVec A).ofLp j = if j ∈ A then (Real.sqrt (A.card : ℝ))⁻¹ else 0 := by
  rw [subsetProbeVec]
/-- Spatial anomaly parameter vector supported on `S : Finset (Fin N)` with amplitude `θ`. -/
noncomputable def anomalyVec {N : ℕ} (θ : ℝ) (S : Finset (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦ if j ∈ S then θ else 0
@[simp] theorem anomalyVec_ofLp {N : ℕ} (θ : ℝ) (S : Finset (Fin N)) (j : Fin N) :
    (anomalyVec θ S).ofLp j = if j ∈ S then θ else 0 := by rw [anomalyVec]
@[simp] theorem anomalyVec_zero {N : ℕ} (S : Finset (Fin N)) : anomalyVec 0 S = 0 := by ext j; simp
/-- Unit Euclidean norm `‖subsetProbeVec A‖ = 1` for every nonempty subset `A`. -/
theorem norm_subsetProbeVec {N : ℕ} {A : Finset (Fin N)} (hA : A.Nonempty) :
    ‖subsetProbeVec A‖ = 1 := by
  have hc : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos; rw [EuclideanSpace.norm_eq]
  simp_rw [show ∀ j : Fin N, ‖(subsetProbeVec A).ofLp j‖ ^ 2 =
      if j ∈ A then ((A.card : ℝ))⁻¹ else 0 from fun j ↦ by
    simp only [subsetProbeVec_ofLp]; split_ifs
    · rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hc.le]
    · simp]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc.ne', Real.sqrt_one]
/-- Inner product between `subsetProbeVec A` and `anomalyVec θ S` equals `θ * |A ∩ S| / √|A|`. -/
theorem inner_subsetProbeVec_anomalyVec {N : ℕ} (A : Finset (Fin N)) (θ : ℝ) (S : Finset (Fin N)) :
    inner ℝ (subsetProbeVec A) (anomalyVec θ S) =
      θ * ((A ∩ S).card : ℝ) / Real.sqrt (A.card : ℝ) := by
  rw [PiLp.inner_apply]
  simp_rw [show ∀ j : Fin N, inner ℝ ((subsetProbeVec A).ofLp j) ((anomalyVec θ S).ofLp j) =
      if j ∈ A ∩ S then θ * (Real.sqrt (A.card : ℝ))⁻¹ else 0 from fun j ↦ by
    simp only [subsetProbeVec_ofLp, anomalyVec_ofLp, Finset.mem_inter]
    by_cases hjA : j ∈ A <;> by_cases hjS : j ∈ S <;> simp [hjA, hjS]]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
/-- Unit-norm and scalar Gaussian law $\mathcal{N}(\theta |A \cap S| / \sqrt{|A|}, 1)$ for spatial
subset probing. -/
theorem unitGaussianLinearObs_subsetProbeVec_anomalyVec {N : ℕ} {A : Finset (Fin N)}
    (hA : A.Nonempty) (θ : ℝ) (S : Finset (Fin N)) :
    ‖subsetProbeVec A‖ = 1 ∧ unitGaussianLinearObs (anomalyVec θ S) (subsetProbeVec A) =
      gaussianReal (θ * ((A ∩ S).card : ℝ) / Real.sqrt (A.card : ℝ)) 1 :=
  ⟨norm_subsetProbeVec hA, by
    rw [unitGaussianLinearObs_def, gaussianLinearObs_def, inner_subsetProbeVec_anomalyVec]⟩
/-- Marginal KL divergence $\theta^2 |A \cap S|^2 / (2 |A|)$ for spatial subset probing. -/
theorem marginalKLReal_subsetProbeVec_anomalyVec {N : ℕ} {A : Finset (Fin N)}
    (hA : A.Nonempty) (θ : ℝ) (S : Finset (Fin N)) :
    marginalKLReal unitGaussianLinearObs (anomalyVec θ S) 0 (subsetProbeVec A) =
      θ ^ 2 * ((A ∩ S).card : ℝ) ^ 2 / (2 * (A.card : ℝ)) := by
  have hc : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hs : Real.sqrt (A.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  rw [marginalKLReal_unitGaussianLinearObs, sub_zero, inner_subsetProbeVec_anomalyVec,
    div_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hs]
end SubsetProbingModel
/-! ### Sparse coordinate change and adaptive vs. non-adaptive sensing (`bqcd_arxiv.tex:648`) -/
section SparseCoordinateModel
/-- Canonical `i`-th coordinate basis probe vector $e_i \in \mathbb{R}^d$. -/
noncomputable def coordActVec {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)
@[simp] theorem inner_coordActVec {d : ℕ} (i : Fin d) (θ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (coordActVec i) θ = θ.ofLp i := by
  rw [coordActVec, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
/-- Sparse single-coordinate shift parameter $\delta e_i \in \mathbb{R}^d$. -/
noncomputable def sparseParam (d : ℕ) (δ : ℝ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i δ
@[simp] theorem sparseParam_ofLp (d : ℕ) (δ : ℝ) (i a : Fin d) :
    (sparseParam d δ i).ofLp a = if a = i then δ else 0 := by
  rw [sparseParam, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
/-- Singleton probe `subsetProbeVec {i}` coincides with the coordinate basis vector
`coordActVec i`. -/
@[simp] theorem subsetProbeVec_singleton {d : ℕ} (i : Fin d) :
    subsetProbeVec ({i} : Finset (Fin d)) = coordActVec i := by
  ext j
  simp only [subsetProbeVec_ofLp, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one,
    Real.sqrt_one, inv_one, coordActVec, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
/-- Singleton anomaly `anomalyVec δ {i}` coincides with `sparseParam d δ i`. -/
@[simp] theorem anomalyVec_singleton (d : ℕ) (δ : ℝ) (i : Fin d) :
    anomalyVec δ ({i} : Finset (Fin d)) = sparseParam d δ i := by
  ext j; simp only [anomalyVec_ofLp, Finset.mem_singleton, sparseParam_ofLp]
/-- Injectivity of `sparseParam d δ` for nonzero change magnitude `δ ≠ 0`. -/
theorem sparseParam_injective {d : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (sparseParam d δ) := fun i j hij ↦ by
  have h := congrArg (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp i) hij
  simp only [sparseParam_ofLp, ↓reduceIte] at h; by_contra hne; simp [hne, hδ] at h
/-- Finite set $\{\delta e_i : i \in \mathrm{Fin}\, d\}$ of single-coordinate shift parameters. -/
noncomputable def sparseChangeSet (d : ℕ) (δ : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (sparseParam d δ)
@[simp] theorem mem_sparseChangeSet_iff {d : ℕ} {δ : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ sparseChangeSet d δ ↔ ∃ i : Fin d, sparseParam d δ i = θ := by
  rw [sparseChangeSet, Finset.mem_image]; simp
/-- Cardinality of `sparseChangeSet d δ` equals `d` for `δ ≠ 0`. -/
theorem card_sparseChangeSet {d : ℕ} {δ : ℝ} (hδ : δ ≠ 0) : (sparseChangeSet d δ).card = d := by
  rw [sparseChangeSet, Finset.card_image_of_injective _ (sparseParam_injective hδ),
    Finset.card_univ, Fintype.card_fin]
/-- Nonemptiness of `sparseChangeSet d δ` whenever `d ≠ 0`. -/
theorem sparseChangeSet_nonempty {d : ℕ} [NeZero d] (δ : ℝ) : (sparseChangeSet d δ).Nonempty :=
  Finset.univ_nonempty.image _
/-- Unit-variance coordinate-probing Gaussian observation model. -/
noncomputable def sparseGaussianObs (d : ℕ) : EuclideanSpace ℝ (Fin d) → Fin d → Measure ℝ :=
  gaussianActionObs 1 coordActVec
theorem sparseGaussianObs_def (d : ℕ) :
    sparseGaussianObs d = gaussianActionObs 1 coordActVec := by rw [sparseGaussianObs]
/-- Every `sparseGaussianObs d θ i` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSparseGaussianObs (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    IsProbabilityMeasure (sparseGaussianObs d θ i) := by rw [sparseGaussianObs_def]; infer_instance
/-- Uniform exploration probability mass function over `Fin d` (`d ≠ 0`). -/
noncomputable def uniformExplorePMF (d : ℕ) [NeZero d] : PMF (Fin d) :=
  PMF.ofFintype (fun _ : Fin d ↦ (d : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne d)) (ENNReal.natCast_ne_top d))
@[simp] theorem uniformExplorePMF_apply (d : ℕ) [NeZero d] (i : Fin d) :
    uniformExplorePMF d i = (d : ℝ≥0∞)⁻¹ := PMF.ofFintype_apply _ i
theorem toReal_uniformExplorePMF_apply (d : ℕ) [NeZero d] (i : Fin d) :
    (uniformExplorePMF d i).toReal = (d : ℝ)⁻¹ := by
  rw [uniformExplorePMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
private lemma inner_coordActVec_mem_insert_sparseChangeSet {d : ℕ} {δ : ℝ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ insert (0 : EuclideanSpace ℝ (Fin d)) (sparseChangeSet d δ : Set _)) (a : Fin d) :
    inner ℝ (coordActVec a) θ = 0 ∨ inner ℝ (coordActVec a) θ = δ := by
  rcases Set.mem_insert_iff.mp hθ with rfl | hmem
  · exact Or.inl (by simp)
  · obtain ⟨i, rfl⟩ := mem_sparseChangeSet_iff.mp hmem
    rw [inner_coordActVec, sparseParam_ofLp]; by_cases ha : a = i <;> simp [ha]
/-- Standing identifiability, bounded KL (`δ ^ 2 / 2`), and sub-Gaussian LLR (`δ ^ 2`) assumptions
for `sparseGaussianObs d` (`δ ≠ 0`). -/
theorem sparseGaussianObs_assumptions {d : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    IsSeparableChangeSet (sparseGaussianObs d) 0 (sparseChangeSet d δ) ∧
      HasBoundedMarginalKL (sparseGaussianObs d) 0 (sparseChangeSet d δ) (δ ^ 2 / 2) ∧
      HasSubgaussianLLR (sparseGaussianObs d) 0 (sparseChangeSet d δ) (δ ^ 2) := by
  rw [sparseGaussianObs_def]
  refine gaussianActionObs_assumptions (v := 1) one_ne_zero coordActVec 0
    (sparseChangeSet d δ) (sq_pos_of_ne_zero hδ) ?_ ?_ ?_
  · intro θ hθ; obtain ⟨i, rfl⟩ := mem_sparseChangeSet_iff.mp hθ; exact ⟨i, by simp [hδ]⟩
  · intro θ hθ θ' hθ' hne
    obtain ⟨i, rfl⟩ := mem_sparseChangeSet_iff.mp hθ
    obtain ⟨j, rfl⟩ := mem_sparseChangeSet_iff.mp hθ'
    exact ⟨i, by simp [show i ≠ j from fun h ↦ hne (h ▸ rfl), hδ]⟩
  · intro θ₁ h₁ θ₂ h₂ a
    rcases inner_coordActVec_mem_insert_sparseChangeSet h₁ a with ha₁ | ha₁ <;>
      rcases inner_coordActVec_mem_insert_sparseChangeSet h₂ a with ha₂ | ha₂ <;>
      rw [inner_sub_right, ha₁, ha₂] <;> simp [sq_nonneg δ]
/-- Marginal KL of `sparseParam d δ iStar` against `0` at action `a`. -/
theorem marginalKLReal_sparseGaussianObs_zero (d : ℕ) (δ : ℝ) (iStar a : Fin d) :
    marginalKLReal (sparseGaussianObs d) (sparseParam d δ iStar) 0 a =
      if a = iStar then δ ^ 2 / 2 else 0 := by
  rw [marginalKLReal_def, sparseGaussianObs_def, ← marginalKLReal_def,
    marginalKLReal_gaussianActionObs one_ne_zero, sub_zero, inner_coordActVec, sparseParam_ofLp]
  split_ifs <;> simp
/-- Marginal KL between distinct sparse parameters `sparseParam d δ i` and `sparseParam d δ j`. -/
theorem marginalKLReal_sparseGaussianObs_pair (d : ℕ) (δ : ℝ) {i j : Fin d} (hij : i ≠ j)
    (a : Fin d) : marginalKLReal (sparseGaussianObs d) (sparseParam d δ i) (sparseParam d δ j) a =
      if a = i ∨ a = j then δ ^ 2 / 2 else 0 := by
  rw [marginalKLReal_def, sparseGaussianObs_def, ← marginalKLReal_def,
    marginalKLReal_gaussianActionObs one_ne_zero, inner_sub_right, inner_coordActVec,
    inner_coordActVec, sparseParam_ofLp, sparseParam_ofLp]
  by_cases hai : a = i; · subst hai; simp [hij]
  · by_cases haj : a = j <;> simp [hai, haj, hij.symm]
/-- Extended-nonnegative marginal KL of `sparseParam d δ iStar` against `0` at action `a`. -/
theorem marginalKL_sparseGaussianObs_zero (d : ℕ) (δ : ℝ) (iStar a : Fin d) :
    marginalKL (sparseGaussianObs d) (sparseParam d δ iStar) 0 a =
      if a = iStar then ENNReal.ofReal (δ ^ 2 / 2) else 0 := by
  rw [marginalKL_def, sparseGaussianObs_def, ← marginalKL_def,
    marginalKL_gaussianActionObs one_ne_zero, sub_zero, inner_coordActVec, sparseParam_ofLp]
  split_ifs <;> simp
/-- For `δ ≠ 0`, `iStar` is the unique most informative action for `sparseParam d δ iStar`. -/
theorem isMostInformativeAction_sparseGaussianObs_iff {d : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (iStar a : Fin d) :
    IsMostInformativeAction (sparseGaussianObs d) 0 (sparseParam d δ iStar) a ↔ a = iStar := by
  rw [isMostInformativeAction_iff]; refine ⟨fun h ↦ ?_, fun h b ↦ ?_⟩
  · by_contra hne; have hle := h iStar
    simp only [marginalKL_sparseGaussianObs_zero, ↓reduceIte, hne] at hle
    exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr (half_pos (sq_pos_of_ne_zero hδ)))
  · subst h; by_cases hba : b = a <;> simp [marginalKL_sparseGaussianObs_zero, hba]
/-- Oracle maximum marginal KL `maxMarginalKLReal` for `sparseParam d δ iStar` equals
`δ ^ 2 / 2`. -/
theorem maxMarginalKLReal_sparseGaussianObs {d : ℕ} [NeZero d] (δ : ℝ) (iStar : Fin d) :
    maxMarginalKLReal (sparseGaussianObs d) (sparseParam d δ iStar) 0 = δ ^ 2 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxMarginalKLReal_le_iff]; intro a; rw [marginalKLReal_sparseGaussianObs_zero]
    split_ifs <;> [exact le_rfl; positivity]
  · simpa [marginalKLReal_sparseGaussianObs_zero] using
      le_maxMarginalKLReal (sparseGaussianObs d) (sparseParam d δ iStar) 0 iStar
/-- Average exploration KL of `sparseParam d δ iStar` against `0` under `uniformExplorePMF d`. -/
theorem avgExploreKL_sparseGaussianObs_zero {d : ℕ} [NeZero d] (δ : ℝ) (iStar : Fin d) :
    avgExploreKL (sparseGaussianObs d) (uniformExplorePMF d) (sparseParam d δ iStar) 0 =
      δ ^ 2 / (2 * (d : ℝ)) := by
  rw [avgExploreKL_def]
  simp_rw [toReal_uniformExplorePMF_apply, marginalKLReal_sparseGaussianObs_zero, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
/-- Average exploration KL between distinct sparse parameters `iStar` and `j` (`j ≠ iStar`). -/
theorem avgExploreKL_sparseGaussianObs_ne {d : ℕ} [NeZero d] (δ : ℝ) {iStar j : Fin d}
    (hne : j ≠ iStar) : avgExploreKL (sparseGaussianObs d) (uniformExplorePMF d)
      (sparseParam d δ iStar) (sparseParam d δ j) = δ ^ 2 / (d : ℝ) := by
  rw [avgExploreKL_def]
  simp_rw [toReal_uniformExplorePMF_apply, marginalKLReal_sparseGaussianObs_pair d δ hne.symm,
    mul_ite, mul_zero]
  have hf : (Finset.univ.filter fun a : Fin d ↦ a = iStar ∨ a = j) = {iStar, j} := by ext a; simp
  rw [← Finset.sum_filter, hf, Finset.sum_pair hne.symm]; ring
/-- Exact parameter elimination gap `paramGap = δ ^ 2 / (4 * d)` in the sparse coordinate model. -/
theorem paramGap_sparseGaussianObs {d : ℕ} [NeZero d] (δ : ℝ) {iStar j : Fin d} (hne : j ≠ iStar) :
    paramGap (sparseGaussianObs d) (uniformExplorePMF d) 0
        (sparseParam d δ iStar) (sparseParam d δ j) = δ ^ 2 / (4 * (d : ℝ)) := by
  have hle : δ ^ 2 / (2 * (d : ℝ)) ≤ δ ^ 2 / (d : ℝ) := by
    have : 0 ≤ δ ^ 2 / (d : ℝ) := by positivity
    linarith [show δ ^ 2 / (2 * (d : ℝ)) = (δ ^ 2 / (d : ℝ)) / 2 by ring]
  rw [paramGap_eq_half_min, avgExploreKL_sparseGaussianObs_zero,
    avgExploreKL_sparseGaussianObs_ne δ hne, min_eq_left hle]; ring
/-- Single-action non-adaptive uniform coordinate sensing model on `Fin d × ℝ`. -/
noncomputable def nonAdaptiveUniformObs (d : ℕ) [NeZero d]
    (θ : EuclideanSpace ℝ (Fin d)) (_ : Unit) : Measure (Fin d × ℝ) :=
  (uniformExplorePMF d).toMeasure.bind fun i ↦ (sparseGaussianObs d θ i).map fun x ↦ (i, x)
private noncomputable def sparseObsKernel (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    Kernel (Fin d) ℝ := Kernel.mk (fun i ↦ sparseGaussianObs d θ i) Measurable.of_discrete
private lemma isMarkovKernel_sparseObsKernel (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (sparseObsKernel d θ) :=
  IsMarkovKernel.mk fun i ↦ (inferInstance : IsProbabilityMeasure (sparseGaussianObs d θ i))
private lemma nonAdaptiveUniformObs_eq_compProd (d : ℕ) [NeZero d]
    (θ : EuclideanSpace ℝ (Fin d)) (u : Unit) : nonAdaptiveUniformObs d θ u =
      (uniformExplorePMF d).toMeasure.compProd (sparseObsKernel d θ) := by
  have _ := isMarkovKernel_sparseObsKernel d θ; refine Measure.ext fun s hs ↦ ?_
  rw [nonAdaptiveUniformObs, Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
    Measure.compProd_apply hs]
  exact lintegral_congr fun i ↦ by
    rw [show (fun x : ℝ ↦ (i, x)) = Prod.mk i from rfl,
      Measure.map_apply measurable_prodMk_left hs]; rfl
/-- Every `nonAdaptiveUniformObs d θ u` is a probability measure on `Fin d × ℝ`. -/
instance instIsProbabilityMeasureNonAdaptiveUniformObs (d : ℕ) [NeZero d]
    (θ : EuclideanSpace ℝ (Fin d)) (u : Unit) :
    IsProbabilityMeasure (nonAdaptiveUniformObs d θ u) := by
  have _ := isMarkovKernel_sparseObsKernel d θ
  rw [nonAdaptiveUniformObs_eq_compProd]; infer_instance
/-- Extended-nonnegative KL divergence of `nonAdaptiveUniformObs d` equals
`ENNReal.ofReal (δ ^ 2 / (2 * d))`. -/
theorem marginalKL_nonAdaptiveUniformObs {d : ℕ} [NeZero d] (δ : ℝ) (iStar : Fin d) :
    marginalKL (nonAdaptiveUniformObs d) (sparseParam d δ iStar) 0 () =
      ENNReal.ofReal (δ ^ 2 / (2 * (d : ℝ))) := by
  have _ := isMarkovKernel_sparseObsKernel d (sparseParam d δ iStar)
  have _ := isMarkovKernel_sparseObsKernel d 0
  rw [marginalKL_def, nonAdaptiveUniformObs_eq_compProd, nonAdaptiveUniformObs_eq_compProd,
    TauCeti.klDiv_compProd_right, lintegral_fintype]
  have hterm : ∀ i : Fin d,
      klDiv (sparseObsKernel d (sparseParam d δ iStar) i) (sparseObsKernel d 0 i) *
        (uniformExplorePMF d).toMeasure {i} =
      if i = iStar then ENNReal.ofReal (δ ^ 2 / 2) * (d : ℝ≥0∞)⁻¹ else 0 := fun i ↦ by
    rw [show klDiv (sparseObsKernel d (sparseParam d δ iStar) i) (sparseObsKernel d 0 i) =
        marginalKL (sparseGaussianObs d) (sparseParam d δ iStar) 0 i by rw [marginalKL_def]; rfl,
      marginalKL_sparseGaussianObs_zero,
      PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), uniformExplorePMF_apply]
    split_ifs <;> simp
  simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show δ ^ 2 / (2 * (d : ℝ)) = (δ ^ 2 / 2) * (d : ℝ)⁻¹ by ring,
    ENNReal.ofReal_mul (div_nonneg (sq_nonneg δ) (by norm_num)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))),
    ENNReal.ofReal_natCast]
/-- Real-valued KL divergence of non-adaptive uniform coordinate sensing equals
`δ ^ 2 / (2 * d)`. -/
theorem marginalKLReal_nonAdaptiveUniformObs {d : ℕ} [NeZero d] (δ : ℝ) (iStar : Fin d) :
    marginalKLReal (nonAdaptiveUniformObs d) (sparseParam d δ iStar) 0 () =
      δ ^ 2 / (2 * (d : ℝ)) := by
  rw [marginalKLReal_def, ← marginalKL_def, marginalKL_nonAdaptiveUniformObs,
    ENNReal.toReal_ofReal (by positivity)]
/-- Oracle maximum marginal KL of `nonAdaptiveUniformObs d` equals `δ ^ 2 / (2 * d)`. -/
theorem maxMarginalKLReal_nonAdaptiveUniformObs {d : ℕ} [NeZero d] (δ : ℝ) (iStar : Fin d) :
    maxMarginalKLReal (nonAdaptiveUniformObs d) (sparseParam d δ iStar) 0 =
      δ ^ 2 / (2 * (d : ℝ)) := by
  have h := IsMostInformativeAction.marginalKLReal_eq_maxMarginalKLReal
    (Pobs := nonAdaptiveUniformObs d) (θ₀ := 0) (θ := sparseParam d δ iStar) (a := ())
    (isMostInformativeAction_iff.mpr fun b ↦ by cases b; exact le_rfl) (by
      obtain ⟨b, hb⟩ := exists_eq_maxMarginalKL (nonAdaptiveUniformObs d) (sparseParam d δ iStar) 0
      cases b; rw [← hb, marginalKL_nonAdaptiveUniformObs]; exact ENNReal.ofReal_ne_top)
  rw [← h, marginalKLReal_nonAdaptiveUniformObs]
/-- Factor-`d` information gain of adaptive coordinate sensing over non-adaptive uniform sensing
for `2 ≤ d` and `δ ≠ 0`. -/
theorem adaptive_vs_nonAdaptive_sparseGaussianObs {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {δ : ℝ} (hδ : δ ≠ 0) (iStar : Fin d) :
    maxMarginalKLReal (sparseGaussianObs d) (sparseParam d δ iStar) 0 =
        (d : ℝ) * maxMarginalKLReal (nonAdaptiveUniformObs d) (sparseParam d δ iStar) 0 ∧
      maxMarginalKLReal (nonAdaptiveUniformObs d) (sparseParam d δ iStar) 0 <
        maxMarginalKLReal (sparseGaussianObs d) (sparseParam d δ iStar) 0 := by
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  rw [maxMarginalKLReal_sparseGaussianObs, maxMarginalKLReal_nonAdaptiveUniformObs]
  refine ⟨by field_simp [hd_ne], ?_⟩
  have hmul := mul_lt_mul_of_pos_right hd_gt
    (by have : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ; positivity : 0 < δ ^ 2 / (2 * (d : ℝ)))
  have hrhs : (d : ℝ) * (δ ^ 2 / (2 * (d : ℝ))) = δ ^ 2 / 2 := by field_simp [hd_ne]
  linarith
end SparseCoordinateModel
/-! ### Incomplete exploration support counterexample (`bqcd_arxiv.tex:628`, `1107`) -/
section IncompleteSupportCounterexample
/-- Ground-truth post-change parameter $\theta^* = (2, 0) \in \mathbb{R}^2$ in the incomplete
exploration support counterexample. -/
noncomputable def incompleteSupportStar : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (2 : ℝ)
/-- Competing parameter `(2, 3)` matching `incompleteSupportStar` on coordinate `0` with larger
signal on coordinate `1`. -/
noncomputable def incompleteSupportComp : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (2 : ℝ) + EuclideanSpace.single 1 (3 : ℝ)
private lemma incompleteSupport_ofLp :
    incompleteSupportStar.ofLp 0 = 2 ∧ incompleteSupportStar.ofLp 1 = 0 ∧
      incompleteSupportComp.ofLp 0 = 2 ∧ incompleteSupportComp.ofLp 1 = 3 := by
  simp [incompleteSupportStar, incompleteSupportComp, EuclideanSpace.single]
/-- Distinctness of `incompleteSupportComp` and `incompleteSupportStar`. -/
theorem incompleteSupportComp_ne_star : incompleteSupportComp ≠ incompleteSupportStar := by
  intro h; have h1 := congrArg (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ.ofLp 1) h
  rw [incompleteSupport_ofLp.2.2.2, incompleteSupport_ofLp.2.1] at h1; norm_num at h1
/-- Two-element candidate post-change parameter set `{θ*, θ_comp}` in `ℝ²`. -/
noncomputable def incompleteSupportChangeSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {incompleteSupportStar, incompleteSupportComp}
/-- Cardinality of `incompleteSupportChangeSet` equals `2`. -/
theorem card_incompleteSupportChangeSet : incompleteSupportChangeSet.card = 2 := by
  classical
  rw [incompleteSupportChangeSet, Finset.card_pair incompleteSupportComp_ne_star.symm]
/-- Nonemptiness of `incompleteSupportChangeSet`. -/
theorem incompleteSupportChangeSet_nonempty : incompleteSupportChangeSet.Nonempty :=
  ⟨incompleteSupportStar, Finset.mem_insert_self _ _⟩
/-- Degenerate exploration distribution `PMF.pure 0` supported solely on action `0`. -/
noncomputable def incompleteSupportPMF : PMF (Fin 2) := PMF.pure 0
@[simp] theorem incompleteSupportPMF_zero : incompleteSupportPMF 0 = 1 := by
  simp [incompleteSupportPMF]
@[simp] theorem incompleteSupportPMF_one : incompleteSupportPMF 1 = 0 := by
  simp [incompleteSupportPMF]
private lemma sparseGaussianObs_comp_zero_eq_star_zero :
    sparseGaussianObs 2 incompleteSupportComp 0 = sparseGaussianObs 2 incompleteSupportStar 0 := by
  rw [sparseGaussianObs_def, gaussianActionObs_def, gaussianActionObs_def,
    gaussianLinearObs_def, gaussianLinearObs_def, inner_coordActVec, inner_coordActVec,
    incompleteSupport_ofLp.2.2.1, incompleteSupport_ofLp.1]
private lemma sparseGaussianObs_star_one_eq_zero_one :
    sparseGaussianObs 2 incompleteSupportStar 1 = sparseGaussianObs 2 0 1 := by
  rw [sparseGaussianObs_def, gaussianActionObs_def, gaussianActionObs_def,
    gaussianLinearObs_def, gaussianLinearObs_def, inner_coordActVec, inner_coordActVec,
    incompleteSupport_ofLp.2.1]; simp
/-- Standing identifiability, bounded KL (`9 / 2`), and sub-Gaussian LLR (`9`) hypotheses for the
two-dimensional incomplete-support instance. -/
theorem incompleteSupport_assumptions :
    IsSeparableChangeSet (sparseGaussianObs 2) 0 incompleteSupportChangeSet ∧
      HasBoundedMarginalKL (sparseGaussianObs 2) 0 incompleteSupportChangeSet (9 / 2) ∧
      HasSubgaussianLLR (sparseGaussianObs 2) 0 incompleteSupportChangeSet 9 := by
  rw [sparseGaussianObs_def]
  refine gaussianActionObs_assumptions (v := 1) one_ne_zero coordActVec 0
    incompleteSupportChangeSet (by norm_num) ?_ ?_ fun θ₁ h₁ θ₂ h₂ a ↦ ?_
  · intro θ hθ; rw [incompleteSupportChangeSet] at hθ
    rcases Finset.mem_insert.mp hθ with rfl | hc
    · exact ⟨0, by simp [incompleteSupport_ofLp.1]⟩
    · rw [Finset.mem_singleton.mp hc]; exact ⟨1, by simp [incompleteSupport_ofLp.2.2.2]⟩
  · intro θ hθ θ' hθ' hne; rw [incompleteSupportChangeSet] at hθ hθ'; refine ⟨1, ?_⟩
    rcases Finset.mem_insert.mp hθ with rfl | hc <;> rcases Finset.mem_insert.mp hθ' with rfl | hc'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hc']
      simp [incompleteSupport_ofLp.2.1, incompleteSupport_ofLp.2.2.2]
    · rw [Finset.mem_singleton.mp hc]
      simp [incompleteSupport_ofLp.2.1, incompleteSupport_ofLp.2.2.2]
    · exact absurd ((Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hc').symm) hne
  · rw [incompleteSupportChangeSet] at h₁ h₂
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h₁ h₂
    rw [NNReal.coe_one, div_one, inner_sub_right, inner_coordActVec, inner_coordActVec]
    fin_cases a <;> rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      simp [incompleteSupport_ofLp.1, incompleteSupport_ofLp.2.1, incompleteSupport_ofLp.2.2.1,
        incompleteSupport_ofLp.2.2.2] <;> norm_num
/-- Action `0` is the unique most informative action for `incompleteSupportStar`. -/
theorem isMostInformativeAction_incompleteSupportStar_iff (a : Fin 2) :
    IsMostInformativeAction (sparseGaussianObs 2) 0 incompleteSupportStar a ↔ a = 0 := by
  rw [show incompleteSupportStar = sparseParam 2 2 0 by rw [incompleteSupportStar, sparseParam]]
  exact isMostInformativeAction_sparseGaussianObs_iff (by norm_num) 0 a
/-- Action `1` is the unique most informative action for `incompleteSupportComp`. -/
theorem isMostInformativeAction_incompleteSupportComp_iff (a : Fin 2) :
    IsMostInformativeAction (sparseGaussianObs 2) 0 incompleteSupportComp a ↔ a = 1 := by
  rw [isMostInformativeAction_iff]
  have hkl : ∀ b : Fin 2, marginalKL (sparseGaussianObs 2) incompleteSupportComp 0 b =
      if b = 0 then ENNReal.ofReal 2 else ENNReal.ofReal (9 / 2 : ℝ) := fun b ↦ by
    rw [marginalKL_def, sparseGaussianObs_def, ← marginalKL_def,
      marginalKL_gaussianActionObs one_ne_zero, sub_zero, inner_coordActVec]
    fin_cases b <;> simp [incompleteSupport_ofLp.2.2.1, incompleteSupport_ofLp.2.2.2] <;> norm_num
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, iff_false, not_forall]
    refine ⟨1, fun hle ↦ ?_⟩; rw [hkl 0, hkl 1] at hle; simp only [↓reduceIte, one_ne_zero] at hle
    exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  · simp only [Fin.mk_one, Fin.isValue, iff_true]; intro b; rw [hkl 1, hkl b]
    fin_cases b <;> [exact ENNReal.ofReal_le_ofReal (by norm_num); exact le_rfl]
/-- Vanishing `paramGap = 0` under `incompleteSupportPMF` despite `incompleteSupportPMF 0 = 1`. -/
theorem paramGap_incompleteSupport_eq_zero :
    paramGap (sparseGaussianObs 2) incompleteSupportPMF 0
      incompleteSupportStar incompleteSupportComp = 0 := by
  have havg0 : avgExploreKL (sparseGaussianObs 2) incompleteSupportPMF
      incompleteSupportStar incompleteSupportComp = 0 := by
    rw [avgExploreKL_def, Fin.sum_univ_two, incompleteSupportPMF_zero, incompleteSupportPMF_one,
      ENNReal.toReal_one, ENNReal.toReal_zero, zero_mul, add_zero, one_mul,
      marginalKLReal_def, sparseGaussianObs_comp_zero_eq_star_zero, klDiv_self, ENNReal.toReal_zero]
  rw [paramGap_eq_half_min, havg0, min_eq_right (avgExploreKL_nonneg _ _ _ _), zero_div]
/-- Log-likelihood-ratio `EpsGreedyDetector` with list order `[θ_comp, θ*]`. -/
noncomputable def incompleteSupportDetector (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (β : ℝ) (hβ : 1 ≤ β) : EpsGreedyDetector (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ where
  ε := ε; hε0 := hε0; hε1 := hε1; θ₀ := 0; Θ₁ := incompleteSupportChangeSet
  hΘ₁ := incompleteSupportChangeSet_nonempty
  order := [incompleteSupportComp, incompleteSupportStar]
  order_ne_nil := List.cons_ne_nil _ _
  mem_order_iff θ := by rw [incompleteSupportChangeSet]; simp [or_comm]
  β := β; hβ := hβ; π := incompleteSupportPMF
  optAction θ := by
    classical
    exact if θ = incompleteSupportStar then 0 else 1
  obsFun θ x a := llr (sparseGaussianObs 2 θ a) (sparseGaussianObs 2 0 a) x
  measurable_obsFun θ _ a := measurable_llr _ _
/-- Every candidate parameter in `incompleteSupportChangeSet` uses its unique optimal action. -/
theorem incompleteSupportDetector_isMostInformativeAction (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (β : ℝ) (hβ : 1 ≤ β) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ incompleteSupportChangeSet) :
    IsMostInformativeAction (sparseGaussianObs 2) 0 θ
      ((incompleteSupportDetector ε hε0 hε1 β hβ).optAction θ) := by
  classical
  rw [incompleteSupportChangeSet] at hθ; rcases Finset.mem_insert.mp hθ with rfl | hc
  · simp only [incompleteSupportDetector, ↓reduceIte]
    exact (isMostInformativeAction_incompleteSupportStar_iff 0).mpr rfl
  · rw [Finset.mem_singleton.mp hc]
    simp only [incompleteSupportDetector, incompleteSupportComp_ne_star, ↓reduceIte]
    exact (isMostInformativeAction_incompleteSupportComp_iff 1).mpr rfl
private def shiftArmZeroVec (y : Fin 2 → ℝ) : Fin 2 → ℝ := fun a ↦ if a = 0 then y a + 2 else y a
private lemma measurable_shiftArmZeroVec : Measurable shiftArmZeroVec :=
  measurable_pi_iff.mpr fun a ↦ by
    dsimp [shiftArmZeroVec]
    split_ifs <;> [exact (measurable_pi_apply a).add_const 2; exact measurable_pi_apply a]
private def shiftArmZeroCoord :
    (p : ℕ ⊕ ℕ) → TrajCoord (Bool × Fin 2) (Fin 2) ℝ p → TrajCoord (Bool × Fin 2) (Fin 2) ℝ p
  | Sum.inl _, v => v | Sum.inr _, y => shiftArmZeroVec y
private def shiftArmZeroTraj (ω : TrajSpace (Bool × Fin 2) (Fin 2) ℝ) :
    TrajSpace (Bool × Fin 2) (Fin 2) ℝ := fun p ↦ shiftArmZeroCoord p (ω p)
private lemma measurable_shiftArmZeroCoord : ∀ p : ℕ ⊕ ℕ, Measurable (shiftArmZeroCoord p)
  | Sum.inl _ => measurable_id | Sum.inr _ => measurable_shiftArmZeroVec
private lemma measurable_shiftArmZeroTraj : Measurable shiftArmZeroTraj :=
  measurable_pi_iff.mpr fun p ↦ (measurable_shiftArmZeroCoord p).comp (measurable_pi_apply p)
private lemma map_shiftArmZeroTraj_noChangeMeasure_eq_changeMeasure
    (D : BanditChangeDetector (Bool × Fin 2) (Fin 2) ℝ) :
    (noChangeMeasure (sparseGaussianObs 2) 0 D).map shiftArmZeroTraj =
      changeMeasure (sparseGaussianObs 2) 0 D 1 incompleteSupportStar := by
  have cinl : ∀ (θs : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ),
      coordMeasureFamily (sparseGaussianObs 2) D θs (Sum.inl k) = D.randLaw := fun θs k ↦ by
    rw [← Measure.infinitePi_map_eval (coordMeasureFamily (sparseGaussianObs 2) D θs) (Sum.inl k),
      ← funext (randAt_def k)]; exact map_randAt_infinitePi (sparseGaussianObs 2) D θs k
  have cinr : ∀ (θs : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ),
      coordMeasureFamily (sparseGaussianObs 2) D θs (Sum.inr k) =
        Measure.pi fun a : Fin 2 ↦ sparseGaussianObs 2 (θs k) a := fun θs k ↦ by
    rw [← Measure.infinitePi_map_eval (coordMeasureFamily (sparseGaussianObs 2) D θs) (Sum.inr k),
      ← funext (armObsAt_def k)]; exact map_armObsAt_infinitePi (sparseGaussianObs 2) D θs k
  have hvec : (Measure.pi fun a : Fin 2 ↦ sparseGaussianObs 2 0 a).map shiftArmZeroVec =
      Measure.pi fun a : Fin 2 ↦ sparseGaussianObs 2 incompleteSupportStar a := by
    symm; refine Measure.pi_eq fun u hu ↦ ?_
    rw [Measure.map_apply measurable_shiftArmZeroVec (MeasurableSet.univ_pi hu),
      show shiftArmZeroVec ⁻¹' Set.pi Set.univ u =
        Set.pi Set.univ (fun a : Fin 2 ↦ (fun x : ℝ ↦ if a = 0 then x + 2 else x) ⁻¹' u a) by
        ext y; simp [shiftArmZeroVec], Measure.pi_pi]
    refine Finset.prod_congr rfl fun a _ ↦ ?_; fin_cases a
    · have hg : (sparseGaussianObs 2 0 0).map (fun x : ℝ ↦ x + 2) =
          sparseGaussianObs 2 incompleteSupportStar 0 := by
        rw [sparseGaussianObs_def, gaussianActionObs_def, gaussianActionObs_def,
          gaussianLinearObs_def, gaussianLinearObs_def, inner_coordActVec, inner_coordActVec,
          incompleteSupport_ofLp.1]
        simpa using gaussianReal_map_add_const (μ := 0) (v := 1) 2
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      rw [← hg, Measure.map_apply (by fun_prop : Measurable (fun x : ℝ ↦ x + 2)) (hu 0)]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Set.preimage_id',
        sparseGaussianObs_star_one_eq_zero_one]
  rw [noChangeMeasure_def, changeMeasure_def]
  refine Measure.eq_infinitePi
    (μ := coordMeasureFamily (sparseGaussianObs 2) D (changeParam 0 1 incompleteSupportStar))
    fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_shiftArmZeroTraj
    (MeasurableSet.pi s.countable_toSet fun p _ ↦ ht p),
    show shiftArmZeroTraj ⁻¹' Set.pi s t =
      Set.pi s (fun p ↦ shiftArmZeroCoord p ⁻¹' t p) by ext ω; simp [shiftArmZeroTraj],
    Measure.infinitePi_pi _ fun p _ ↦ (measurable_shiftArmZeroCoord p) (ht p)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_; rcases p with n | n
  · change (coordMeasureFamily (sparseGaussianObs 2) D (fun _ ↦ 0) (Sum.inl n)) (t (Sum.inl n)) = _
    rw [cinl, cinl]
  · rw [cinr, cinr, changeParam_one]
    change (Measure.pi fun a : Fin 2 ↦ sparseGaussianObs 2 0 a)
      (shiftArmZeroVec ⁻¹' t (Sum.inr n)) = _
    rw [← Measure.map_apply measurable_shiftArmZeroVec (ht (Sum.inr n)), hvec]; rfl
private lemma exploreQueue_comp_eq_star_of_exploreAction_zero
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β)
    {ω : TrajSpace (Bool × Fin 2) (Fin 2) ℝ} (hexp : ∀ k : ℕ, exploreAction k ω = 0) (n : ℕ) :
    exploreQueue (incompleteSupportDetector ε hε0 hε1 β hβ) incompleteSupportComp n ω =
      exploreQueue (incompleteSupportDetector ε hε0 hε1 β hβ) incompleteSupportStar n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [exploreQueue_succ, exploreQueue_succ, ih, exploreIncrement_def, exploreIncrement_def,
        hexp n]; congr 2; split_ifs
      · simp [incompleteSupportDetector, sparseGaussianObs_comp_zero_eq_star_zero]
      · rfl
private lemma ae_exploreAction_eq_zero_noChangeMeasure
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) :
    let G := incompleteSupportDetector ε hε0 hε1 β hβ
    ∀ᵐ ω ∂(noChangeMeasure (sparseGaussianObs 2) 0 G.toDetector),
      ∀ k : ℕ, exploreAction k ω = 0 := by
  let G := incompleteSupportDetector ε hε0 hε1 β hβ; rw [ae_all_iff]; intro k
  have hcomp : exploreAction (A := Fin 2) (X := ℝ) k = Prod.snd ∘ randAt k :=
    funext fun ω ↦ exploreAction_def k ω
  have hmap : (noChangeMeasure (sparseGaussianObs 2) 0 G.toDetector).map (exploreAction k) =
      Measure.dirac (0 : Fin 2) := by
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_randAt k), noChangeMeasure_def,
      map_randAt_infinitePi, EpsGreedyDetector.toDetector_randLaw]
    exact (measurePreserving_snd.map_eq).trans (by
      simp [G, incompleteSupportDetector, incompleteSupportPMF, PMF.toMeasure_pure])
  rw [ae_iff, show {ω : TrajSpace (Bool × Fin 2) (Fin 2) ℝ | exploreAction k ω ≠ 0} =
      exploreAction k ⁻¹' ({(0 : Fin 2)}ᶜ) from rfl,
    ← Measure.map_apply (by rw [hcomp]; exact measurable_snd.comp (measurable_randAt k))
      (measurableSet_singleton (0 : Fin 2)).compl, hmap]; simp
private lemma actionAt_eq_one_of_exploreAction_zero
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β)
    {ω : TrajSpace (Bool × Fin 2) (Fin 2) ℝ} (hexp : ∀ k : ℕ, exploreAction k ω = 0)
    (n : ℕ) (hcoin : exploreCoin n ω = false) :
    actionAt (incompleteSupportDetector ε hε0 hε1 β hβ).toDetector n ω = 1 := by
  let G := incompleteSupportDetector ε hε0 hε1 β hβ
  rw [actionAt_epsGreedy, hcoin]; simp only [Bool.false_eq_true, ↓reduceIte]
  have harg : argmaxList G.order G.order_ne_nil (fun θ ↦ exploreQueue G θ n ω) =
      incompleteSupportComp := by
    simpa only [show G.order = [incompleteSupportComp, incompleteSupportStar] from rfl] using
      argmaxList_pair_of_le incompleteSupportComp incompleteSupportStar
        (hne := List.cons_ne_nil _ _) _
        (exploreQueue_comp_eq_star_of_exploreAction_zero ε hε0 hε1 β hβ hexp n).ge
  rw [harg]; simp [incompleteSupportDetector, incompleteSupportComp_ne_star]
private lemma exploitQueue_shiftArmZeroTraj_eq_of_exploreAction_zero
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β)
    {ω : TrajSpace (Bool × Fin 2) (Fin 2) ℝ} (hexp : ∀ k : ℕ, exploreAction k ω = 0)
    (θ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    exploitQueue (incompleteSupportDetector ε hε0 hε1 β hβ) θ n (shiftArmZeroTraj ω) =
      exploitQueue (incompleteSupportDetector ε hε0 hε1 β hβ) θ n ω := by
  have hexp_s : ∀ k : ℕ, exploreAction k (shiftArmZeroTraj ω) = 0 := fun k ↦ by
    rw [exploreAction_def, randAt_def]; change (ω (Sum.inl k)).2 = 0
    rw [← randAt_def k ω, ← exploreAction_def k ω]; exact hexp k
  induction n with
  | zero => simp
  | succ n ih =>
      have hcoin : exploreCoin n (shiftArmZeroTraj ω) = exploreCoin n ω := by
        rw [exploreCoin_def, exploreCoin_def, randAt_def, randAt_def]; rfl
      rw [exploitQueue_succ, exploitQueue_succ, ih, exploitIncrement_def, exploitIncrement_def,
        hcoin]
      cases hc : exploreCoin n ω with
      | true => simp
      | false =>
          have ha1 := actionAt_eq_one_of_exploreAction_zero ε hε0 hε1 β hβ hexp n hc
          have ha2 := actionAt_eq_one_of_exploreAction_zero ε hε0 hε1 β hβ hexp_s n (hcoin.trans hc)
          have hobs1 : armObsAt n (shiftArmZeroTraj ω) 1 = armObsAt n ω 1 := by
            rw [armObsAt_def, armObsAt_def]
            change shiftArmZeroVec (ω (Sum.inr n)) 1 = ω (Sum.inr n) 1; simp [shiftArmZeroVec]
          simp only [Bool.false_eq_true, ↓reduceIte, obsAt_def, ha1, ha2, hobs1]
private lemma stoppingTime_shiftArmZeroTraj_eq_of_exploreAction_zero
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β)
    {ω : TrajSpace (Bool × Fin 2) (Fin 2) ℝ} (hexp : ∀ k : ℕ, exploreAction k ω = 0) :
    stoppingTime (incompleteSupportDetector ε hε0 hε1 β hβ).toDetector (shiftArmZeroTraj ω) =
      stoppingTime (incompleteSupportDetector ε hε0 hε1 β hβ).toDetector ω := by
  let D := (incompleteSupportDetector ε hε0 hε1 β hβ).toDetector
  have hdec : ∀ k : ℕ, stopDecision D k (shiftArmZeroTraj ω) = stopDecision D k ω := fun k ↦ by
    refine Bool.eq_iff_iff.mpr ?_; rw [stopDecision_epsGreedy_iff, stopDecision_epsGreedy_iff]
    simp_rw [exploitQueue_shiftArmZeroTraj_eq_of_exploreAction_zero ε hε0 hε1 β hβ hexp]
  dsimp only [D] at hdec; simp only [stoppingTime_def, stoppedSteps_def]; simp_rw [hdec]
/-- False-alarm upper bound under both `noChangeMeasure` and `changeMeasure ... 1 θStar` for the
two-dimensional incomplete-support counterexample. -/
theorem incompleteSupport_changeMeasure_stoppingTime_lt_le
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (m : ℕ) :
    let G := incompleteSupportDetector ε hε0 hε1 β hβ
    (noChangeMeasure (sparseGaussianObs 2) 0 G.toDetector).real
        {ω | stoppingTime G.toDetector ω < (m : WithTop ℕ)} ≤ 2 * (m : ℝ) / β ∧
      (changeMeasure (sparseGaussianObs 2) 0 G.toDetector 1 incompleteSupportStar).real
        {ω | stoppingTime G.toDetector ω < (m : WithTop ℕ)} ≤ 2 * (m : ℝ) / β := by
  let G := incompleteSupportDetector ε hε0 hε1 β hβ
  have hno : (noChangeMeasure (sparseGaussianObs 2) 0 G.toDetector).real
      {ω | stoppingTime G.toDetector ω < (m : WithTop ℕ)} ≤ 2 * (m : ℝ) / β := by
    have hfa := G.noChangeMeasure_stoppingTime_lt_le incompleteSupport_assumptions.2.2
      (fun _ _ _ _ ↦ by dsimp [G, incompleteSupportDetector]) m
    have hcard : (G.Θ₁.card : ℝ) = 2 := by
      change (incompleteSupportChangeSet.card : ℝ) = 2
      rw [card_incompleteSupportChangeSet]; norm_num
    rw [hcard] at hfa; exact hfa.trans_eq (by change (m : ℝ) * 2 / β = 2 * (m : ℝ) / β; ring)
  refine ⟨hno, ?_⟩
  let S : Set (TrajSpace (Bool × Fin 2) (Fin 2) ℝ) :=
    {ω | stoppingTime G.toDetector ω < (m : WithTop ℕ)}
  have hmeq : changeMeasure (sparseGaussianObs 2) 0 G.toDetector 1 incompleteSupportStar S =
      noChangeMeasure (sparseGaussianObs 2) 0 G.toDetector S := by
    rw [← map_shiftArmZeroTraj_noChangeMeasure_eq_changeMeasure,
      Measure.map_apply measurable_shiftArmZeroTraj (measurableSet_stoppingTime_lt G.toDetector m)]
    refine measure_congr ?_
    filter_upwards [ae_exploreAction_eq_zero_noChangeMeasure ε hε0 hε1 β hβ] with ω hexp
    have hst := stoppingTime_shiftArmZeroTraj_eq_of_exploreAction_zero ε hε0 hε1 β hβ hexp
    change (stoppingTime G.toDetector (shiftArmZeroTraj ω) < (m : WithTop ℕ)) ↔
      (stoppingTime G.toDetector ω < (m : WithTop ℕ)); rw [hst]
  rwa [measureReal_def, hmeq, ← measureReal_def]
/-- Expected excess detection delay at `ν = 1` under `incompleteSupportDetector` is at least
`β / 8 - 1` for every `β ≥ 8` (in `ℝ≥0∞`). -/
theorem ofReal_linear_le_lintegral_excessDelay_incompleteSupport
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {β : ℝ} (hβ8 : 8 ≤ β) :
    let G := incompleteSupportDetector ε hε0 hε1 β (by linarith)
    ENNReal.ofReal (β / 8 - 1) ≤
      ∫⁻ ω, WithTop.recTopCoe ⊤ (fun n : ℕ ↦ (n : ℝ≥0∞)) (excessDelay G.toDetector 1 ω)
        ∂changeMeasure (sparseGaussianObs 2) 0 G.toDetector 1 incompleteSupportStar := by
  let D := (incompleteSupportDetector ε hε0 hε1 β (by linarith)).toDetector
  let μ₁ := changeMeasure (sparseGaussianObs 2) 0 D 1 incompleteSupportStar
  let m : ℕ := ⌊β / 4⌋₊; have hm_ge2 : 2 ≤ m := Nat.le_floor (by linarith)
  have hm_gt : β / 4 - 1 < (m : ℝ) := Nat.sub_one_lt_floor (β / 4)
  let F : Set (TrajSpace (Bool × Fin 2) (Fin 2) ℝ) := {ω | stoppingTime D ω < (m : WithTop ℕ)}
  have hFc_meas : MeasurableSet Fᶜ := (measurableSet_stoppingTime_lt D m).compl
  have hF_le : μ₁.real F ≤ 1 / 2 :=
    (incompleteSupport_changeMeasure_stoppingTime_lt_le ε hε0 hε1 β (by linarith) m).2.trans
      (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith [Nat.floor_le (by linarith : 0 ≤ β / 4)])
  have hFc_ge : 1 / 2 ≤ μ₁.real Fᶜ := by
    have := measureReal_union disjoint_compl_right hFc_meas (μ := μ₁)
    rw [Set.union_compl_self, probReal_univ] at this; linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  calc ENNReal.ofReal (β / 8 - 1)
      ≤ ENNReal.ofReal (((m - 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ((m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ((m - 1 : ℕ) : ℝ≥0∞) * μ₁ Fᶜ := mul_le_mul_of_nonneg_left
        ((ENNReal.ofReal_le_ofReal hFc_ge).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _)))
        bot_le
    _ = ∫⁻ _ in Fᶜ, ((m - 1 : ℕ) : ℝ≥0∞) ∂μ₁ := (setLIntegral_const Fᶜ _).symm
    _ ≤ ∫⁻ ω in Fᶜ, WithTop.recTopCoe ⊤ (fun n : ℕ ↦ (n : ℝ≥0∞)) (excessDelay D 1 ω) ∂μ₁ := by
        refine setLIntegral_mono' hFc_meas fun ω hω ↦ ?_
        simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
        rw [excessDelay_one]; rw [stoppingTime_def] at hω
        rcases eq_or_ne (stoppedSteps D ω) ⊤ with hs | hne
        · simp [hs]
        · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne; rw [← hs] at hω ⊢
          rw [← WithTop.coe_one, ← WithTop.coe_add, Nat.cast_withTop, WithTop.coe_le_coe] at hω
          change ((m - 1 : ℕ) : ℝ≥0∞) ≤ (s : ℝ≥0∞); exact Nat.cast_le.mpr (by omega)
    _ ≤ ∫⁻ ω, WithTop.recTopCoe ⊤ (fun n : ℕ ↦ (n : ℝ≥0∞)) (excessDelay D 1 ω) ∂μ₁ :=
        setLIntegral_le_lintegral _ _
/-- Under a.s. finiteness and integrability of `excessDelay`, the real expected excess delay at
`ν = 1` under `incompleteSupportDetector` is at least `β / 8 - 1` for all `β ≥ 8`. -/
theorem linear_le_integral_excessDelay_incompleteSupport
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {β : ℝ} (hβ8 : 8 ≤ β)
    (hfin : let D := (incompleteSupportDetector ε hε0 hε1 β (by linarith)).toDetector
      changeMeasure (sparseGaussianObs 2) 0 D 1 incompleteSupportStar
        {ω | stoppingTime D ω = ⊤} = 0)
    (hint : let D := (incompleteSupportDetector ε hε0 hε1 β (by linarith)).toDetector
      Integrable (fun ω ↦ ((excessDelay D 1 ω).untopA : ℝ))
        (changeMeasure (sparseGaussianObs 2) 0 D 1 incompleteSupportStar)) :
    let D := (incompleteSupportDetector ε hε0 hε1 β (by linarith)).toDetector
    β / 8 - 1 ≤ ∫ ω, ((excessDelay D 1 ω).untopA : ℝ)
      ∂changeMeasure (sparseGaussianObs 2) 0 D 1 incompleteSupportStar := by
  let D := (incompleteSupportDetector ε hε0 hε1 β (by linarith)).toDetector
  let μ₁ := changeMeasure (sparseGaussianObs 2) 0 D 1 incompleteSupportStar
  have hlint := ofReal_linear_le_lintegral_excessDelay_incompleteSupport ε hε0 hε1 hβ8
  have hae_eq : (fun ω ↦ WithTop.recTopCoe ⊤ (fun n : ℕ ↦ (n : ℝ≥0∞)) (excessDelay D 1 ω)) =ᵐ[μ₁]
      fun ω ↦ ENNReal.ofReal (((excessDelay D 1 ω).untopA : ℝ)) := by
    filter_upwards [show ∀ᵐ ω ∂μ₁, stoppingTime D ω ≠ ⊤ by rw [ae_iff]; simpa using hfin] with
      ω hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (stoppingTime_eq_top_iff.not.mp hω)
    rw [excessDelay_one, ← hs, ENNReal.ofReal_natCast]; rfl
  have hrhs : ∫⁻ ω, WithTop.recTopCoe ⊤ (fun n : ℕ ↦ (n : ℝ≥0∞)) (excessDelay D 1 ω) ∂μ₁ =
      ENNReal.ofReal (∫ ω, ((excessDelay D 1 ω).untopA : ℝ) ∂μ₁) := by
    rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  change ENNReal.ofReal (β / 8 - 1) ≤
    ∫⁻ ω, WithTop.recTopCoe ⊤ (fun n : ℕ ↦ (n : ℝ≥0∞)) (excessDelay D 1 ω) ∂μ₁ at hlint
  rw [hrhs] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)).mp hlint
private lemma exists_beta_gt_log_bound (C₁ C₂ : ℝ) :
    ∃ β : ℝ, 16 ≤ β ∧ C₁ * Real.log β + C₂ < β / 8 - 1 := by
  let M : ℝ := 16 * max C₁ 0 + 8 * max C₂ 0 + 16
  have hM_ge : 16 ≤ M := by dsimp [M]; linarith [le_max_right C₁ 0, le_max_right C₂ 0]
  refine ⟨M ^ 2, by nlinarith, ?_⟩
  have hlogM : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog_sq : Real.log (M ^ 2) = 2 * Real.log M := by rw [Real.log_pow]; norm_num
  have hC₁ : C₁ * Real.log (M ^ 2) ≤ max C₁ 0 * (2 * M) :=
    (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Real.log_nonneg (by nlinarith))).trans
      (mul_le_mul_of_nonneg_left (by linarith) (le_max_right C₁ 0))
  have hC₂ : C₂ ≤ M * max C₂ 0 := (le_max_left C₂ 0).trans
    (by simpa using mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ M) (le_max_right C₂ 0))
  have : M ^ 2 / 8 - 1 = 2 * M * max C₁ 0 + M * max C₂ 0 + 2 * M - 1 := by
    have : M ^ 2 = M * (16 * max C₁ 0 + 8 * max C₂ 0 + 16) := by dsimp [M]; ring
    linarith
  linarith
/-- Genuine 2D linear Gaussian sensing counterexample under incomplete exploration support
(`π = PMF.pure 0`): all explicit hypotheses hold simultaneously while `paramGap = 0` and the
expected excess detection delay at `ν = 1` grows at least linearly in `β`, refuting any
`C₁ * Real.log β + C₂` bound as `β → ∞`. -/
theorem epsGreedy_incompleteSupport_counterexample (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    incompleteSupportChangeSet.Nonempty ∧
    IsSeparableChangeSet (sparseGaussianObs 2) 0 incompleteSupportChangeSet ∧
    HasBoundedMarginalKL (sparseGaussianObs 2) 0 incompleteSupportChangeSet (9 / 2) ∧
    HasSubgaussianLLR (sparseGaussianObs 2) 0 incompleteSupportChangeSet 9 ∧
    (∀ a : Fin 2, IsMostInformativeAction (sparseGaussianObs 2) 0 incompleteSupportStar a ↔
      a = 0) ∧
    (∀ a : Fin 2, IsMostInformativeAction (sparseGaussianObs 2) 0 incompleteSupportComp a ↔
      a = 1) ∧
    incompleteSupportPMF 0 = 1 ∧
    paramGap (sparseGaussianObs 2) incompleteSupportPMF 0
      incompleteSupportStar incompleteSupportComp = 0 ∧
    (∀ (β : ℝ) (hβ : 8 ≤ β),
      let G := incompleteSupportDetector ε hε0 hε1 β (by linarith)
      ENNReal.ofReal (β / 8 - 1) ≤
        ∫⁻ ω, WithTop.recTopCoe ⊤ (fun n : ℕ ↦ (n : ℝ≥0∞)) (excessDelay G.toDetector 1 ω)
          ∂changeMeasure (sparseGaussianObs 2) 0 G.toDetector 1 incompleteSupportStar) ∧
    (¬ ∃ C₁ C₂ : ℝ, ∀ (β : ℝ) (hβ : 1 ≤ β),
      let G := incompleteSupportDetector ε hε0 hε1 β hβ
      ENNReal.ofReal (C₁ * Real.log β + C₂) ≥
        ∫⁻ ω, WithTop.recTopCoe ⊤ (fun n : ℕ ↦ (n : ℝ≥0∞)) (excessDelay G.toDetector 1 ω)
          ∂changeMeasure (sparseGaussianObs 2) 0 G.toDetector 1 incompleteSupportStar) ∧
    (¬ ∃ C₁ C₂ : ℝ, ∀ (β : ℝ) (hβ : 1 ≤ β),
      let G := incompleteSupportDetector ε hε0 hε1 β hβ
      changeMeasure (sparseGaussianObs 2) 0 G.toDetector 1 incompleteSupportStar
        {ω | stoppingTime G.toDetector ω = ⊤} = 0 ∧
      Integrable (fun ω ↦ ((excessDelay G.toDetector 1 ω).untopA : ℝ))
        (changeMeasure (sparseGaussianObs 2) 0 G.toDetector 1 incompleteSupportStar) ∧
      ∫ ω, ((excessDelay G.toDetector 1 ω).untopA : ℝ)
        ∂changeMeasure (sparseGaussianObs 2) 0 G.toDetector 1 incompleteSupportStar ≤
          C₁ * Real.log β + C₂) := by
  obtain ⟨hSep, hKL, hLLR⟩ := incompleteSupport_assumptions
  refine ⟨incompleteSupportChangeSet_nonempty, hSep, hKL, hLLR,
    isMostInformativeAction_incompleteSupportStar_iff,
    isMostInformativeAction_incompleteSupportComp_iff,
    incompleteSupportPMF_zero, paramGap_incompleteSupport_eq_zero,
    fun β hβ8 ↦ ofReal_linear_le_lintegral_excessDelay_incompleteSupport ε hε0 hε1 hβ8, ?_, ?_⟩
  · rintro ⟨C₁, C₂, hbound⟩
    obtain ⟨β, hβ16, hlt⟩ := exists_beta_gt_log_bound C₁ C₂
    have hlow := ofReal_linear_le_lintegral_excessDelay_incompleteSupport ε hε0 hε1 (β := β)
      (by linarith)
    exact not_lt_of_ge (hlow.trans (hbound β (by linarith)))
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt)
  · rintro ⟨C₁, C₂, hbound⟩
    obtain ⟨β, hβ16, hlt⟩ := exists_beta_gt_log_bound C₁ C₂
    obtain ⟨hfin, hint, _⟩ := hbound β (by linarith)
    have hlow := linear_le_integral_excessDelay_incompleteSupport ε hε0 hε1 (β := β) (by linarith)
      hfin hint
    linarith
end IncompleteSupportCounterexample
end
end Papers.arxiv_2107_10492
