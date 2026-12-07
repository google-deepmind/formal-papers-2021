module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Papers.arxiv_2105_05373.MultidimConstraint

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Linear and Smooth Nonlinear Constraint Tangent Equality and Regularity Analysis

This module strengthens Appendix A.3 (lines 1397–1411 of `main.tex`) from finite-space linear
expectation constraints to general smooth nonlinear expectation constraints, general smooth
finite-space constraints, the nonlinear pairwise-independence constraint $\Phi_{III}$, and a
singular-constraint counterexample demonstrating why regularity is essential:

- Canonical gradient `isCanonicalGradientAt_linearConstraintVec` of `linearConstraintVec f` on
  `probMeasureModel 𝒳`, constructed coordinatewise from `isCanonicalGradientAt_meanFunctional1`.
- Converse tangent inclusion `mem_tangentSet_linearConstraintVec_of_bound` and finite-space linear
  tangent equality `semiparametricTangentSpace_linearConstraintVec_eq`.
- Concrete `ObservedHistory 3` witness `exists_multidimConstraint_witness_three` with
  positive-definite covariance `(l2CovMatrix P D).PosDef`, strict tangent inclusion, and nontrivial
  constrained canonical gradient projection.
- General smooth nonlinear expectation constraints $\Phi(Q) = F(\int \eta\,\mathrm{d}Q)$ on any
  measurable space (`expectationVec`, `smoothExpectationGrad`,
  `isCanonicalGradientAt_smoothExpectation`, `semiparametricTangentSpace_smoothExpectation_eq`,
  `canonicalGradient_smoothExpectation_eq`) and general smooth finite-space constraints
  (`semiparametricTangentSpace_smoothFinite_eq`).
- Nonlinear pairwise-independence constraint $\Phi_{III}(Q)$ on `CaptureHistory K`
  (`PairIdx`, `phiIII`, `phiIIIGrad`, `isCanonicalGradientAt_phiIII`,
  `semiparametricTangentSpace_phiIII_eq`) and a $K = 3$ witness `exists_phiIII_witness_three`.
- Counterexample `exists_singular_constraint_strict_tangent_gap` showing that when $D^*_\Phi(P) = 0$
  at a singular constraint $\Phi(Q) = (\int f\,\mathrm{d}Q)^2$, $T(P)$ is strictly smaller than
  $\{S \in T_1(P) : S \perp D^*_\Phi(P)\}$.

## Main declarations

- `Papers.arxiv_2105_05373.linearConstraintVec`,
  `Papers.arxiv_2105_05373.isCanonicalGradientAt_linearConstraintVec`,
  `Papers.arxiv_2105_05373.semiparametricTangentSpace_linearConstraintVec_eq`,
  `Papers.arxiv_2105_05373.exists_multidimConstraint_witness_three`:
  linear expectation constraints and `ObservedHistory 3` witness.
- `Papers.arxiv_2105_05373.expectationVec`, `Papers.arxiv_2105_05373.smoothExpectationGrad`,
  `Papers.arxiv_2105_05373.isCanonicalGradientAt_smoothExpectation`,
  `Papers.arxiv_2105_05373.semiparametricTangentSpace_smoothExpectation_eq`,
  `Papers.arxiv_2105_05373.canonicalGradient_smoothExpectation_eq`,
  `Papers.arxiv_2105_05373.semiparametricTangentSpace_smoothFinite_eq`:
  exact tangent-space equality and canonical gradient projection for regular smooth nonlinear
  expectation constraints and smooth finite-space constraints.
- `Papers.arxiv_2105_05373.phiIII`, `Papers.arxiv_2105_05373.isCanonicalGradientAt_phiIII`,
  `Papers.arxiv_2105_05373.semiparametricTangentSpace_phiIII_eq`,
  `Papers.arxiv_2105_05373.exists_phiIII_witness_three`:
  nonlinear pairwise-independence constraint $\Phi_{III}$ and its $K = 3$ exact tangent witness.
- `Papers.arxiv_2105_05373.exists_singular_constraint_strict_tangent_gap`:
  singular constraint counterexample showing regularity is necessary for Appendix A.3 Lemma 3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 2.2–2.3 (lines 142–148, 265–269) & Appendix A.3 (lines 1397–1411, Lemma 3):
  `linearConstraintVec`, `semiparametricTangentSpace_linearConstraintVec_eq`,
  `semiparametricTangentSpace_smoothExpectation_eq`, `semiparametricTangentSpace_smoothFinite_eq`,
  `semiparametricTangentSpace_phiIII_eq`, `exists_phiIII_witness_three`,
  `exists_singular_constraint_strict_tangent_gap`.

## Formalization Notes

See `MultidimConstraint.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators ENNReal InnerProductSpace Topology
open Filter Finset MeasureTheory

section LinearConstraintEquality

variable {𝒳 ι : Type*} [MeasurableSpace 𝒳]

/-- Vector-valued linear expectation constraint $\Phi(Q)_j = \int f_j\,\mathrm{d}Q$. -/
noncomputable def linearConstraintVec (f : ι → 𝒳 → ℝ) (Q : Measure 𝒳) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun j ↦ ∫ x, f j x ∂Q

/-- Definitional unfolding of `linearConstraintVec`. -/
lemma linearConstraintVec_def (f : ι → 𝒳 → ℝ) (Q : Measure 𝒳) :
    linearConstraintVec f Q = (EuclideanSpace.equiv ι ℝ).symm fun j ↦ ∫ x, f j x ∂Q := by rfl

/-- Coordinate evaluation of `linearConstraintVec`. -/
@[simp, grind =]
theorem linearConstraintVec_apply (f : ι → 𝒳 → ℝ) (Q : Measure 𝒳) (j : ι) :
    (linearConstraintVec f Q).ofLp j = ∫ x, f j x ∂Q := by rfl

/-- For any finite tuple of bounded measurable functions $f : \iota \to \mathcal{X} \to \mathbb{R}$,
`linearConstraintVec f` is pathwise differentiable at $P$ relative to `probMeasureModel 𝒳` with
canonical gradient $D_j = \Pi_{L^2_0(P)}(f_j)$. -/
theorem isCanonicalGradientAt_linearConstraintVec [Fintype ι]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {f : ι → 𝒳 → ℝ}
    (hf_meas : ∀ j, Measurable (f j)) (hf_bdd : ∀ j, ∃ C : ℝ, ∀ x, |f j x| ≤ C)
    (hf_memLp : ∀ j, MemLp (f j) 2 P := fun j ↦
      let ⟨C, hC⟩ := hf_bdd j
      MemLp.of_bound (hf_meas j).aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)) :
    IsCanonicalGradientAt (probMeasureModel 𝒳) (linearConstraintVec f) P
      (fun j ↦ (zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j))) := by
  refine ⟨fun j ↦ ?_, fun P_path g hg ↦ ?_⟩
  · rw [semiparametricTangentSpace_probMeasureModel]
    exact Submodule.starProjection_apply_mem (zeroMeanL2 P) _
  · have hcoord : ∀ j : ι,
        Tendsto (fun t : ℝ ↦ t⁻¹ * ((∫ x, f j x ∂(P_path t)) - ∫ x, f j x ∂P)) (𝓝[≠] 0)
          (𝓝 ⟪(zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j)), g⟫_ℝ) := by
      intro j
      have hcan := (isCanonicalGradientAt_meanFunctional1 (hf_meas j) (hf_bdd j)
        (hf_memLp j)).2 P_path g hg
      have hp := ((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto _).comp hcan
      simpa [Function.comp_def, meanFunctional1_apply, gradientOperator_apply_apply,
        smul_eq_mul] using hp
    have hvec : Tendsto
        (fun t : ℝ ↦ (EuclideanSpace.equiv ι ℝ).symm fun j ↦
          t⁻¹ * ((∫ x, f j x ∂(P_path t)) - ∫ x, f j x ∂P)) (𝓝[≠] 0)
        (𝓝 ((EuclideanSpace.equiv ι ℝ).symm fun j ↦
          ⟪(zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j)), g⟫_ℝ)) :=
      ((EuclideanSpace.equiv ι ℝ).symm.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr hcoord)
    exact hvec.congr fun t ↦ by ext j; simp [linearConstraintVec_apply, smul_eq_mul]

private lemma linear_tilt_sqrt_bound {u : ℝ} (hu : 0 ≤ 1 + u) :
    √(1 + u) - 1 - u / 2 = -u ^ 2 / (2 * (√(1 + u) + 1) ^ 2) := by
  have hs : √(1 + u) ^ 2 = 1 + u := Real.sq_sqrt hu
  have hden : 2 * (√(1 + u) + 1) ^ 2 ≠ 0 := by positivity [Real.sqrt_nonneg (1 + u)]
  field_simp [hden]
  nlinarith [hs]

/-- Every a.e.-bounded element $g$ of `constrainedTangentSpace (zeroMeanL2 P) D` is realized as
the DQM score of the linear-tilting path $P_t = (1 + t g) P$ inside the linearly constrained
model $\{Q \in \mathrm{probMeasureModel}\,\mathcal{X} \mid \mathrm{linearConstraintVec}\,f\,Q =
0\}$. -/
theorem mem_tangentSet_linearConstraintVec_of_bound
    {P : Measure 𝒳} [IsProbabilityMeasure P] {f : ι → 𝒳 → ℝ}
    (hf_meas : ∀ j, Measurable (f j)) (hf_bdd : ∀ j, ∃ C : ℝ, ∀ x, |f j x| ≤ C)
    (hf_memLp : ∀ j, MemLp (f j) 2 P := fun j ↦
      let ⟨C, hC⟩ := hf_bdd j
      MemLp.of_bound (hf_meas j).aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x))
    (hP : linearConstraintVec f P = 0) {g : Lp ℝ 2 P}
    (hg : g ∈ constrainedTangentSpace (zeroMeanL2 P)
      (fun j ↦ (zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j))))
    (hg_bdd : ∃ B : ℝ, ∀ᵐ x ∂P, |g x| ≤ B) :
    g ∈ tangentSet {Q ∈ probMeasureModel 𝒳 | linearConstraintVec f Q = 0} P := by
  obtain ⟨hg_zm, hg_orth⟩ := mem_constrainedTangentSpace_iff.mp hg
  obtain ⟨B, hB⟩ := hg_bdd
  let B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hB_ae : ∀ᵐ x ∂P, |g x| ≤ B₀ := hB.mono fun x hx ↦ hx.trans (le_max_left B 0)
  let g₀ : 𝒳 → ℝ := fun x ↦ max (-B₀) (min B₀ (g x))
  have hg₀_meas : Measurable g₀ :=
    measurable_const.max (measurable_const.min g.1.measurable)
  have hg₀_bdd : ∀ x : 𝒳, |g₀ x| ≤ B₀ := fun x ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg₀_ae : g₀ =ᵐ[P] g := by
    filter_upwards [hB_ae] with x hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    simp only [g₀, min_eq_right hhi, max_eq_right hlo]
  have hg₀_int : Integrable g₀ P :=
    (integrable_const B₀).mono' hg₀_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg₀_bdd x)
  have hg₀_mean : ∫ x, g₀ x ∂P = 0 := by
    rw [integral_congr_ae hg₀_ae]
    exact mem_zeroMeanL2_iff.mp hg_zm
  have hg₀_orth : ∀ j : ι, ∫ x, f j x * g₀ x ∂P = 0 := by
    intro j
    have hfg_ae : (fun x ↦ f j x * g₀ x) =ᵐ[P] fun x ↦ f j x * g x :=
      hg₀_ae.mono fun x hx ↦ congrArg (f j x * ·) hx
    have h_zero : ⟪(hf_memLp j).toLp (f j) -
        (zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j)), g⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hg_zm (Submodule.sub_starProjection_mem_orthogonal _)
    have h_inner : ⟪(hf_memLp j).toLp (f j), g⟫_ℝ = 0 := by
      have h1 := sub_eq_zero.mp (by rwa [inner_sub_left] at h_zero)
      rw [h1, real_inner_comm]
      exact hg_orth j
    rw [L2.inner_def] at h_inner
    rw [integral_congr_ae hfg_ae, ← h_inner]
    refine integral_congr_ae ?_
    filter_upwards [(hf_memLp j).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  let r : ℝ := (2 * (B₀ + 1))⁻¹
  have hr_pos : 0 < r := by positivity
  let P_path : ℝ → Measure 𝒳 := fun t ↦ P.withDensity fun x ↦ ENNReal.ofReal (1 + t * g₀ x)
  have ht_pos_val :
      ∀ {t : ℝ}, |t| < r → ∀ x : 𝒳, 1 / 2 ≤ 1 + t * g₀ x ∧ 1 + t * g₀ x ≤ 3 / 2 := by
    intro t ht x
    have hmul : |t * g₀ x| < 1 / 2 := by
      rw [abs_mul]
      calc |t| * |g₀ x| ≤ |t| * B₀ := mul_le_mul_of_nonneg_left (hg₀_bdd x) (abs_nonneg t)
        _ ≤ |t| * (B₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        _ < r * (B₀ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
        _ = 1 / 2 := by simp only [r]; field_simp [(by positivity : B₀ + 1 ≠ 0)]
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hmul
    exact ⟨by linarith, by linarith⟩
  have hpath_prob : ∀ {t : ℝ}, |t| < r → IsProbabilityMeasure (P_path t) := fun {t} ht ↦ by
    refine ⟨?_⟩
    have hρ_int : Integrable (fun x ↦ 1 + t * g₀ x) P :=
      (integrable_const 1).add (hg₀_int.const_mul t)
    have hρ_nn : ∀ x, 0 ≤ 1 + t * g₀ x := fun x ↦ by linarith [(ht_pos_val ht x).1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn),
      integral_add (integrable_const 1) (hg₀_int.const_mul t), integral_const_mul, hg₀_mean,
      mul_zero, add_zero, integral_const, probReal_univ, one_smul, ENNReal.ofReal_one]
  have hpath_mem : ∀ᶠ t in 𝓝 (0 : ℝ),
      P_path t ∈ {Q ∈ probMeasureModel 𝒳 | linearConstraintVec f Q = 0} := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    have htr : |t| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have hprob := hpath_prob htr
    refine ⟨hprob, ?_⟩
    ext j
    rw [linearConstraintVec_apply, PiLp.zero_apply]
    have hf_meas' : Measurable fun x ↦ ENNReal.ofReal (1 + t * g₀ x) :=
      (measurable_const.add (measurable_const.mul hg₀_meas)).ennreal_ofReal
    have hlt_top : ∀ᵐ x ∂P, ENNReal.ofReal (1 + t * g₀ x) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas' hlt_top]
    have hrew : (fun x ↦ (ENNReal.ofReal (1 + t * g₀ x)).toReal • f j x) =
        fun x ↦ f j x + t * (f j x * g₀ x) := by
      ext x
      have hnn : 0 ≤ 1 + t * g₀ x := by linarith [(ht_pos_val htr x).1]
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
      ring
    obtain ⟨C, hC⟩ := hf_bdd j
    have hf_int : Integrable (f j) P :=
      (integrable_const C).mono' (hf_meas j).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
    have hfg_int : Integrable (fun x ↦ f j x * g₀ x) P :=
      (integrable_const (C * B₀)).mono' ((hf_meas j).mul hg₀_meas).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hC x) (hg₀_bdd x) (abs_nonneg _)
            ((abs_nonneg (f j x)).trans (hC x)))
    have hPj : ∫ x, f j x ∂P = 0 := by
      simpa [linearConstraintVec_apply] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) hP
    rw [hrew, integral_add hf_int (hfg_int.const_mul t), integral_const_mul, hPj, hg₀_orth j,
      mul_zero, add_zero]
  have hpath0 : P_path 0 = P := by
    have h1 : (fun x ↦ ENNReal.ofReal (1 + (0 : ℝ) * g₀ x)) = 1 := by ext x; simp
    dsimp only [P_path]
    rw [h1, withDensity_one]
  have hprob_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (P_path t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    exact hpath_prob (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht)
  refine ⟨P_path, hpath_mem, hpath0, hprob_ev, ?_⟩
  refine squeeze_zero' (g := fun t : ℝ ↦ t ^ 2 * (B₀ ^ 4 / 4))
    (Eventually.of_forall fun t ↦
      mul_nonneg (sq_nonneg _) (dqmRemainderSq_nonneg P (P_path t) t g)) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_pos),
      self_mem_nhdsWithin] with t ht ht_ne
    have htr : |t| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have : IsProbabilityMeasure (P_path t) := hpath_prob htr
    have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (1 + t * g₀ x)) :=
      (measurable_const.add (measurable_const.mul hg₀_meas)).ennreal_ofReal
    rw [dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (withDensity_absolutelyContinuous _ _) t g, ← integral_const_mul]
    have h_ae_eq :
        (fun x ↦ t⁻¹ ^ 2 * (√(((P_path t).rnDeriv P x).toReal) - √((P.rnDeriv P x).toReal) -
          (t / 2) * g x * √((P.rnDeriv P x).toReal)) ^ 2) =ᵐ[P]
        fun x ↦ (t⁻¹ * (√(1 + t * g₀ x) - 1 - (t / 2) * g₀ x)) ^ 2 := by
      filter_upwards [Measure.rnDeriv_self P, Measure.rnDeriv_withDensity P hρ_meas,
        hg₀_ae] with x hxP hxQ hxg
      change P.rnDeriv P x = 1 at hxP
      have hnn : 0 ≤ 1 + t * g₀ x := by linarith [(ht_pos_val htr x).1]
      rw [hxP, hxQ, ENNReal.toReal_one, Real.sqrt_one, mul_one, ENNReal.toReal_ofReal hnn, ← hxg]
      ring
    rw [integral_congr_ae h_ae_eq]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_const (t ^ 2 * (B₀ ^ 4 / 4)))
      (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp [probReal_univ])
    have hnn : 0 ≤ 1 + t * g₀ x := by linarith [(ht_pos_val htr x).1]
    have hsq := linear_tilt_sqrt_bound hnn
    have hden_ge : (1 : ℝ) ≤ √(1 + t * g₀ x) + 1 := by linarith [Real.sqrt_nonneg (1 + t * g₀ x)]
    have hden_pos : 0 < 2 * (√(1 + t * g₀ x) + 1) ^ 2 := by positivity
    have hpt : |t⁻¹ * (√(1 + t * g₀ x) - 1 - (t / 2) * g₀ x)| ≤ |t| * B₀ ^ 2 / 2 := by
      rw [div_mul_eq_mul_div, hsq]
      have hid : t⁻¹ * (-(t * g₀ x) ^ 2 / (2 * (√(1 + t * g₀ x) + 1) ^ 2)) =
          -(t * g₀ x ^ 2) / (2 * (√(1 + t * g₀ x) + 1) ^ 2) := by
        have ht0 : t ≠ 0 := ht_ne
        field_simp [ht0]
      rw [hid, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (g₀ x)), abs_of_pos hden_pos]
      have hnum : |t| * g₀ x ^ 2 ≤ |t| * B₀ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg₀_bdd x) 2
      have hden2 : 2 ≤ 2 * (√(1 + t * g₀ x) + 1) ^ 2 := by nlinarith [hden_ge]
      calc |t| * g₀ x ^ 2 / (2 * (√(1 + t * g₀ x) + 1) ^ 2)
          ≤ |t| * B₀ ^ 2 / (2 * (√(1 + t * g₀ x) + 1) ^ 2) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ ≤ |t| * B₀ ^ 2 / 2 :=
            div_le_div_of_nonneg_left (by positivity) two_pos hden2
    rw [← sq_abs (t⁻¹ * _)]
    calc |t⁻¹ * (√(1 + t * g₀ x) - 1 - (t / 2) * g₀ x)| ^ 2
        ≤ (|t| * B₀ ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpt 2
      _ = t ^ 2 * (B₀ ^ 4 / 4) := by rw [mul_div_assoc, mul_pow, sq_abs]; ring
  · have ht0 : Tendsto (fun t : ℝ ↦ t ^ 2 * (B₀ ^ 4 / 4)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_pow 2).tendsto (0 : ℝ))).mul_const (B₀ ^ 4 / 4)
    exact ht0

omit [MeasurableSpace 𝒳] in
private lemma exists_bound_finite [Finite 𝒳] (u : 𝒳 → ℝ) : ∃ C : ℝ, ∀ x, |u x| ≤ C := by
  classical
  cases nonempty_fintype 𝒳
  rcases (Finset.univ : Finset 𝒳).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, fun x ↦ absurd (Finset.mem_univ x) (by rw [hemp]; simp)⟩
  · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x ↦ |u x|) hne
    exact ⟨|u x₀|, fun x ↦ hx₀ x (Finset.mem_univ x)⟩

/-- Every real-valued function on a finite measurable singleton space lies in $L^2(P)$. -/
theorem memLp_two_of_finite [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Measure 𝒳) [IsFiniteMeasure P] (u : 𝒳 → ℝ) : MemLp u 2 P :=
  let ⟨C, hC⟩ := exists_bound_finite u
  MemLp.of_bound (measurable_of_finite u).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

/-- **Exact tangent-space equality for linear expectation constraints on finite spaces**
(Appendix A.3): when $\mathcal{X}$ is finite with measurable singletons and $P$ satisfies
$\mathrm{linearConstraintVec}\,f\,P = 0$, the semiparametric tangent space of the linearly
constrained model $\{Q \in \mathrm{probMeasureModel}\,\mathcal{X} \mid \Phi(Q) = 0\}$ equals
`constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P) D` identically. -/
theorem semiparametricTangentSpace_linearConstraintVec_eq [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    [Finite ι] {P : Measure 𝒳} [IsProbabilityMeasure P] {f : ι → 𝒳 → ℝ}
    (hP : linearConstraintVec f P = 0) :
    semiparametricTangentSpace {Q ∈ probMeasureModel 𝒳 | linearConstraintVec f Q = 0} P =
      constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P)
        (fun j ↦ (zeroMeanL2 P).starProjection
          ((memLp_two_of_finite P (f j)).toLp (f j))) := by
  classical
  cases nonempty_fintype ι
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ measurable_of_finite (f j)
  have hf_bdd : ∀ j, ∃ C : ℝ, ∀ x, |f j x| ≤ C := fun j ↦ exists_bound_finite (f j)
  have hf_memLp : ∀ j, MemLp (f j) 2 P := fun j ↦ memLp_two_of_finite P (f j)
  have hcan := isCanonicalGradientAt_linearConstraintVec hf_meas hf_bdd hf_memLp
  refine le_antisymm (semiparametricTangentSpace_constrained_le hP hcan) ?_
  rw [semiparametricTangentSpace_probMeasureModel]
  intro g hg
  obtain ⟨B, hB⟩ := exists_bound_finite (g : 𝒳 → ℝ)
  exact mem_semiparametricTangentSpace_of_mem_tangentSet
    (mem_tangentSet_linearConstraintVec_of_bound hf_meas hf_bdd hf_memLp hP hg
      ⟨B, ae_of_all _ hB⟩)

end LinearConstraintEquality

section MultidimWitness

private lemma sum_observedHistory_three (u : ObservedHistory 3 → ℝ) :
    ∑ b : ObservedHistory 3, u b =
      u ⟨![false, false, true], fun h ↦ absurd (congrFun h 2) (by decide)⟩ +
      u ⟨![false, true, false], fun h ↦ absurd (congrFun h 1) (by decide)⟩ +
      u ⟨![false, true, true], fun h ↦ absurd (congrFun h 1) (by decide)⟩ +
      u ⟨![true, false, false], fun h ↦ absurd (congrFun h 0) (by decide)⟩ +
      u ⟨![true, false, true], fun h ↦ absurd (congrFun h 0) (by decide)⟩ +
      u ⟨![true, true, false], fun h ↦ absurd (congrFun h 0) (by decide)⟩ +
      u ⟨![true, true, true], fun h ↦ absurd (congrFun h 0) (by decide)⟩ := by
  let g : CaptureHistory 3 → ℝ := fun b ↦ if h : b = zeroHistory 3 then 0 else u ⟨b, h⟩
  have h1 := sum_captureHistory_eq_zero_add_observed g
  have h0 : g (zeroHistory 3) = 0 := by simp [g]
  have hobs : ∑ b : ObservedHistory 3, g b.1 = ∑ b : ObservedHistory 3, u b :=
    Finset.sum_congr rfl fun b _ ↦ by simp [g, b.2]
  rw [h0, zero_add, hobs, sum_captureHistory_three] at h1
  have hz : g ![false, false, false] = 0 := by
    have heq : (![false, false, false] : CaptureHistory 3) = zeroHistory 3 := by
      ext i; fin_cases i <;> rfl
    rw [heq, h0]
  rw [hz, zero_add] at h1
  rw [← h1]
  have hval : ∀ {b : CaptureHistory 3} (hb : b ≠ zeroHistory 3), g b = u ⟨b, hb⟩ :=
    fun hb ↦ by simp [g, hb]
  rw [hval (fun h ↦ absurd (congrFun h 2) (by decide)),
      hval (fun h ↦ absurd (congrFun h 1) (by decide)),
      hval (fun h ↦ absurd (congrFun h 1) (by decide)),
      hval (fun h ↦ absurd (congrFun h 0) (by decide)),
      hval (fun h ↦ absurd (congrFun h 0) (by decide)),
      hval (fun h ↦ absurd (congrFun h 0) (by decide)),
      hval (fun h ↦ absurd (congrFun h 0) (by decide))]

/-- Concrete non-degenerate `ObservedHistory 3` witness for the Appendix A.3 multidimensional
linear-constraint framework under the uniform probability measure $P(b) = 1/7$:
1. Two constraints $f_0(b) = 3 \mathbf{1}_{b_0 = 1} - 4 \mathbf{1}_{b_0 = 0}$ and
   $f_1(b) = 3 \mathbf{1}_{b_1 = 1} - 4 \mathbf{1}_{b_1 = 0}$ satisfy $\Phi(P) = 0$ and have
   canonical gradient $D$ on `probMeasureModel (ObservedHistory 3)` with strictly positive-definite
   covariance matrix `(l2CovMatrix P D).PosDef`.
2. The constrained model attains the exact equality
   `semiparametricTangentSpace {Q ∈ probMeasureModel _ | linearConstraintVec f Q = 0} P =
   constrainedTangentSpace (zeroMeanL2 P) D`, which is a nontrivial proper subspace
   (`⊥ < T < zeroMeanL2 P`).
3. For $\psi(Q) = \int g_3\,\mathrm{d}Q$ with $g_3(b) = 3 \mathbf{1}_{b_2 = 1} -
   4 \mathbf{1}_{b_2 = 0}$, `canonicalGradient_constrained_eq` gives the constrained EIF
   $D^*_{\mathcal{M}}(P) = D^*_{\mathcal{M}_1}(P) - \Pi_D(D^*_{\mathcal{M}_1}(P))$ with
   nontrivial projection `spanProjection P D (canonicalGradient (probMeasureModel _) ψ P 0) ≠ 0`. -/
theorem exists_multidimConstraint_witness_three :
    let P₀ : ObservedHistory 3 → ℝ := fun _ ↦ 1 / 7
    ∃ (hP₀ : IsObservedDist P₀),
      let P : Measure (ObservedHistory 3) := hP₀.toPMF.toMeasure
      let f : Fin 2 → ObservedHistory 3 → ℝ := fun j b ↦
        if b.1 (Fin.castLT j (by omega)) = true then 3 else -4
      let g₃ : ObservedHistory 3 → ℝ := fun b ↦ if b.1 2 = true then 3 else -4
      let D : Fin 2 → Lp ℝ 2 P := fun j ↦
        (zeroMeanL2 P).starProjection
          ((MemLp.of_bound (measurable_of_finite (f j)).aestronglyMeasurable 4
            (Eventually.of_forall fun b ↦ by
              dsimp [f]; split_ifs <;> norm_num)).toLp (f j))
      linearConstraintVec f P = 0 ∧
      IsCanonicalGradientAt (probMeasureModel (ObservedHistory 3)) (linearConstraintVec f) P D ∧
      (l2CovMatrix P D).PosDef ∧
      semiparametricTangentSpace
          {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0} P =
        constrainedTangentSpace (zeroMeanL2 P) D ∧
      (⊥ < constrainedTangentSpace (zeroMeanL2 P) D ∧
        constrainedTangentSpace (zeroMeanL2 P) D < zeroMeanL2 P) ∧
      (canonicalGradient {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0}
          (meanFunctional1 g₃) P 0 =
        canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0 -
          spanProjection P D
            (canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0) ∧
        spanProjection P D
          (canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0) ≠
            0) := by
  intro P₀
  have hP₀ : IsObservedDist P₀ := by
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    rw [sum_observedHistory_three]
    simp [P₀]
    norm_num
  refine ⟨hP₀, ?_⟩
  let P : Measure (ObservedHistory 3) := hP₀.toPMF.toMeasure
  let f : Fin 2 → ObservedHistory 3 → ℝ := fun j b ↦
    if b.1 (Fin.castLT j (by omega)) = true then 3 else -4
  let g₃ : ObservedHistory 3 → ℝ := fun b ↦ if b.1 2 = true then 3 else -4
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ measurable_of_finite (f j)
  have hg₃_meas : Measurable g₃ := measurable_of_finite g₃
  have hf_bdd : ∀ j, ∃ C : ℝ, ∀ b, |f j b| ≤ C := fun j ↦
    ⟨4, fun b ↦ by dsimp [f]; split_ifs <;> norm_num⟩
  have hg₃_bdd : ∃ C : ℝ, ∀ b, |g₃ b| ≤ C :=
    ⟨4, fun b ↦ by dsimp [g₃]; split_ifs <;> norm_num⟩
  let hf_memLp : ∀ j, MemLp (f j) 2 P := fun j ↦
    MemLp.of_bound (hf_meas j).aestronglyMeasurable 4
      (Eventually.of_forall fun b ↦ by dsimp [f]; split_ifs <;> norm_num)
  let hg₃_memLp : MemLp g₃ 2 P :=
    MemLp.of_bound hg₃_meas.aestronglyMeasurable 4
      (Eventually.of_forall fun b ↦ by dsimp [g₃]; split_ifs <;> norm_num)
  let D : Fin 2 → Lp ℝ 2 P := fun j ↦ (zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j))
  have h_int_formula : ∀ u : ObservedHistory 3 → ℝ,
      ∫ b, u b ∂P = ∑ b : ObservedHistory 3, (1 / 7 : ℝ) * u b := fun u ↦ by
    rw [PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hP₀.toReal_toPMF_apply b, smul_eq_mul]
  have h_inner_toLp : ∀ {u v : ObservedHistory 3 → ℝ}
      (hu : MemLp u 2 P) (hv : MemLp v 2 P),
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ b, u b * v b ∂P := by
    intro u v hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    rw [hux, hvx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hf0_int : ∫ b, f 0 b ∂P = 0 := by
    rw [h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero]
    norm_num
  have hf1_int : ∫ b, f 1 b ∂P = 0 := by
    rw [h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hg₃_int : ∫ b, g₃ b ∂P = 0 := by
    rw [h_int_formula, sum_observedHistory_three]
    simp [g₃, Matrix.cons_val]
    norm_num
  have hP_zero : linearConstraintVec f P = 0 := by
    ext j
    rw [linearConstraintVec_apply, PiLp.zero_apply]
    fin_cases j <;> simp [hf0_int, hf1_int]
  have hcan := isCanonicalGradientAt_linearConstraintVec hf_meas hf_bdd hf_memLp
  have hD_eq : ∀ j : Fin 2, D j = (hf_memLp j).toLp (f j) := fun j ↦ by
    dsimp [D]
    rw [Submodule.starProjection_eq_self_iff, mem_zeroMeanL2_iff,
      integral_congr_ae (hf_memLp j).coeFn_toLp]
    fin_cases j <;> simp [hf0_int, hf1_int]
  have hcov_eq : ∀ i j : Fin 2, l2CovMatrix P D i j = ∫ b, f i b * f j b ∂P := fun i j ↦ by
    rw [l2CovMatrix_apply, hD_eq i, hD_eq j, h_inner_toLp]
  have hcov00 : l2CovMatrix P D 0 0 = 12 := by
    rw [hcov_eq 0 0, h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero]
    norm_num
  have hcov11 : l2CovMatrix P D 1 1 = 12 := by
    rw [hcov_eq 1 1, h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hcov01 : l2CovMatrix P D 0 1 = -2 := by
    rw [hcov_eq 0 1, h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcov10 : l2CovMatrix P D 1 0 = -2 := by
    rw [hcov_eq 1 0, h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpos : (l2CovMatrix P D).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_l2CovMatrix P D) fun x hx ↦ ?_
    have hdot : star x ⬝ᵥ (l2CovMatrix P D).mulVec x =
        10 * x 0 ^ 2 + 10 * x 1 ^ 2 + 2 * (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        hcov00, hcov01, hcov10, hcov11]
      ring
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hsq_pos : 0 < 10 * x 0 ^ 2 + 10 * x 1 ^ 2 := by
      rcases hx01 with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
    rw [hdot]
    linarith [sq_nonneg (x 0 - x 1)]
  have htan :
      semiparametricTangentSpace
          {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0} P =
        constrainedTangentSpace (zeroMeanL2 P) D := by
    rw [← semiparametricTangentSpace_probMeasureModel P]
    exact semiparametricTangentSpace_linearConstraintVec_eq hP_zero
  let w : ObservedHistory 3 → ℝ := fun b ↦
    match b.1 0, b.1 1, b.1 2 with
    | false, false, true => 0
    | false, true, false => 1
    | false, true, true => -1
    | true, false, false => 1
    | true, false, true => -1
    | true, true, false => 1
    | true, true, true => -1
    | false, false, false => 0
  have hw_meas : Measurable w := measurable_of_finite w
  have hw_memLp : MemLp w 2 P :=
    MemLp.of_bound hw_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ by
        dsimp [w]
        cases b.1 0 <;> cases b.1 1 <;> cases b.1 2 <;> norm_num)
  let wLp : Lp ℝ 2 P := hw_memLp.toLp w
  have hw_zm : wLp ∈ zeroMeanL2 P := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae hw_memLp.coeFn_toLp, h_int_formula,
      sum_observedHistory_three]
    simp [w]
  have hw_orth : ∀ j : Fin 2, ⟪wLp, D j⟫_ℝ = 0 := fun j ↦ by
    rw [hD_eq j, h_inner_toLp, h_int_formula, sum_observedHistory_three]
    fin_cases j
    · simp [w, f, Matrix.cons_val_zero]
    · simp [w, f, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hw_mem : wLp ∈ constrainedTangentSpace (zeroMeanL2 P) D :=
    mem_constrainedTangentSpace_iff.mpr ⟨hw_zm, hw_orth⟩
  have hw_norm : ⟪wLp, wLp⟫_ℝ = 6 / 7 := by
    rw [h_inner_toLp, h_int_formula, sum_observedHistory_three]
    simp [w]
    norm_num
  have hw_ne : wLp ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hw_norm
    norm_num at hw_norm
  have hbot_lt : ⊥ < constrainedTangentSpace (zeroMeanL2 P) D := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    exact hw_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ hw_mem))
  have hD0_zm : D 0 ∈ zeroMeanL2 P := by
    rw [hD_eq 0, mem_zeroMeanL2_iff, integral_congr_ae (hf_memLp 0).coeFn_toLp]
    exact hf0_int
  have hlt_zm : constrainedTangentSpace (zeroMeanL2 P) D < zeroMeanL2 P := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have horth := (mem_constrainedTangentSpace_iff.mp (heq ▸ hD0_zm)).2 0
    rw [← l2CovMatrix_apply, hcov00] at horth
    norm_num at horth
  have hψ_can :
      canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0 =
        hg₃_memLp.toLp g₃ := by
    rw [canonicalGradient_meanFunctional1_probMeasureModel hg₃_meas hg₃_bdd hg₃_memLp,
      Submodule.starProjection_eq_self_iff, mem_zeroMeanL2_iff,
      integral_congr_ae hg₃_memLp.coeFn_toLp]
    exact hg₃_int
  have hdiff_g₃ :
      IsPathwiseDifferentiableAt (probMeasureModel (ObservedHistory 3))
        (meanFunctional1 g₃) P :=
    (isCanonicalGradientAt_meanFunctional1 hg₃_meas hg₃_bdd
      hg₃_memLp).2.isPathwiseDifferentiableAt
  have hψ_proj :
      canonicalGradient {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0}
          (meanFunctional1 g₃) P 0 =
        canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0 -
          spanProjection P D (canonicalGradient
            (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0) := by
    have htan' :
        semiparametricTangentSpace
            {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0} P =
          constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel _) P) D := by
      rw [semiparametricTangentSpace_probMeasureModel]
      exact htan
    exact canonicalGradient_constrained_eq hcan hpos htan' hdiff_g₃ 0
  have hspan_ne :
      spanProjection P D (canonicalGradient
        (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0) ≠ 0 := by
    intro h0
    have heq := hψ_proj
    rw [h0, sub_zero, hψ_can] at heq
    have hdiff : IsPathwiseDifferentiableAt
        {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0}
        (meanFunctional1 g₃) P :=
      hdiff_g₃.mono fun _ h ↦ h.1
    have hmem_can :
        canonicalGradient {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0}
          (meanFunctional1 g₃) P 0 ∈
          constrainedTangentSpace (zeroMeanL2 P) D := by
      rw [← htan]
      exact hdiff.isCanonicalGradientAt_canonicalGradient.1 0
    rw [heq] at hmem_can
    have horth := (mem_constrainedTangentSpace_iff.mp hmem_can).2 0
    rw [hD_eq 0, h_inner_toLp, h_int_formula, sum_observedHistory_three] at horth
    simp [g₃, f, Matrix.cons_val, Matrix.cons_val_zero] at horth
    norm_num at horth
  exact ⟨hP_zero, hcan, hpos, htan, ⟨hbot_lt, hlt_zm⟩, hψ_proj, hspan_ne⟩

end MultidimWitness

section SmoothExpectationConstraints

/-- Vector of expectations $\mathrm{expectationVec}\,\eta\,Q =
(\int \eta_r\,\mathrm{d}Q)_{r \in \kappa} \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\kappa$. -/
noncomputable def expectationVec {𝒳 κ : Type*} [MeasurableSpace 𝒳]
    (η : κ → 𝒳 → ℝ) (Q : Measure 𝒳) : EuclideanSpace ℝ κ :=
  (EuclideanSpace.equiv κ ℝ).symm fun r ↦ ∫ x, η r x ∂Q

/-- Definitional unfolding of `expectationVec`. -/
lemma expectationVec_def {𝒳 κ : Type*} [MeasurableSpace 𝒳]
    (η : κ → 𝒳 → ℝ) (Q : Measure 𝒳) :
    expectationVec η Q = (EuclideanSpace.equiv κ ℝ).symm fun r ↦ ∫ x, η r x ∂Q := by rfl

/-- Coordinate evaluation of `expectationVec`. -/
@[simp, grind =]
theorem expectationVec_apply {𝒳 κ : Type*} [MeasurableSpace 𝒳]
    (η : κ → 𝒳 → ℝ) (Q : Measure 𝒳) (r : κ) :
    (expectationVec η Q).ofLp r = ∫ x, η r x ∂Q := by rfl

/-- Canonical gradient coordinates for a smooth nonlinear expectation constraint
$\Phi(Q) = F((\int \eta_r\,\mathrm{d}Q)_{r \in \kappa})$ on `probMeasureModel 𝒳`:
$D_j = \sum_{r \in \kappa} (F'(e_r))_j \, \Pi_{L^2_0(P)}(\eta_r)$. -/
noncomputable def smoothExpectationGrad {𝒳 κ ι : Type*} [MeasurableSpace 𝒳] [Fintype κ]
    [DecidableEq κ] (P : Measure 𝒳) [IsProbabilityMeasure P] (η : κ → 𝒳 → ℝ)
    (hη_memLp : ∀ r, MemLp (η r) 2 P)
    (F' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) : ι → Lp ℝ 2 P :=
  fun j ↦ ∑ r : κ, (F' (EuclideanSpace.single r (1 : ℝ))).ofLp j •
    (zeroMeanL2 P).starProjection ((hη_memLp r).toLp (η r))

/-- Definitional unfolding of `smoothExpectationGrad`. -/
lemma smoothExpectationGrad_def {𝒳 κ ι : Type*} [MeasurableSpace 𝒳] [Fintype κ]
    [DecidableEq κ] (P : Measure 𝒳) [IsProbabilityMeasure P] (η : κ → 𝒳 → ℝ)
    (hη_memLp : ∀ r, MemLp (η r) 2 P)
    (F' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :
    smoothExpectationGrad P η hη_memLp F' =
      fun j ↦ ∑ r : κ, (F' (EuclideanSpace.single r (1 : ℝ))).ofLp j •
        (zeroMeanL2 P).starProjection ((hη_memLp r).toLp (η r)) := by rfl

/-- Coordinate evaluation of `smoothExpectationGrad`. -/
@[simp, grind =]
theorem smoothExpectationGrad_apply {𝒳 κ ι : Type*} [MeasurableSpace 𝒳] [Fintype κ]
    [DecidableEq κ] (P : Measure 𝒳) [IsProbabilityMeasure P] (η : κ → 𝒳 → ℝ)
    (hη_memLp : ∀ r, MemLp (η r) 2 P)
    (F' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) (j : ι) :
    smoothExpectationGrad P η hη_memLp F' j =
      ∑ r : κ, (F' (EuclideanSpace.single r (1 : ℝ))).ofLp j •
        (zeroMeanL2 P).starProjection ((hη_memLp r).toLp (η r)) := by rfl

/-- Canonical gradient of any Fréchet-differentiable composite functional
$\Phi(Q) = F((\int \eta_r\,\mathrm{d}Q)_{r \in \kappa})$ on `probMeasureModel 𝒳`. -/
theorem isCanonicalGradientAt_smoothExpectation {𝒳 κ ι : Type*} [MeasurableSpace 𝒳]
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {η : κ → 𝒳 → ℝ}
    (hη_meas : ∀ r, Measurable (η r)) (hη_bdd : ∀ r, ∃ C : ℝ, ∀ x, |η r x| ≤ C)
    (hη_memLp : ∀ r, MemLp (η r) 2 P := fun r ↦
      let ⟨C, hC⟩ := hη_bdd r
      MemLp.of_bound (hη_meas r).aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x))
    {F : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {F' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hF : HasFDerivAt F F' (expectationVec η P)) :
    IsCanonicalGradientAt (probMeasureModel 𝒳) (fun Q ↦ F (expectationVec η Q)) P
      (smoothExpectationGrad P η hη_memLp F') := by
  classical
  let D := smoothExpectationGrad P η hη_memLp F'
  let Dη : κ → Lp ℝ 2 P := fun r ↦ (zeroMeanL2 P).starProjection ((hη_memLp r).toLp (η r))
  refine ⟨fun j ↦ ?_, fun P_path g hg ↦ ?_⟩
  · rw [semiparametricTangentSpace_probMeasureModel]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem (zeroMeanL2 P) _)
  · have hg_tan : g ∈ semiparametricTangentSpace (probMeasureModel 𝒳) P :=
      mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet
    let v : EuclideanSpace ℝ κ :=
      gradientOperator P (semiparametricTangentSpace (probMeasureModel 𝒳) P) Dη ⟨g, hg_tan⟩
    have hv_lim : Tendsto (fun t : ℝ ↦ t⁻¹ • (expectationVec η (P_path t) - expectationVec η P))
        (𝓝[≠] 0) (𝓝 v) :=
      (isCanonicalGradientAt_linearConstraintVec hη_meas hη_bdd hη_memLp).2 P_path g hg
    have hFv_eq :
        F' v = gradientOperator P (semiparametricTangentSpace (probMeasureModel 𝒳) P) D
          ⟨g, hg_tan⟩ := by
      ext j
      have hv_exp : v = ∑ r : κ, v.ofLp r • EuclideanSpace.single r (1 : ℝ) := by
        ext k; simp [EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
      rw [gradientOperator_apply_apply]
      dsimp [D, smoothExpectationGrad]
      rw [sum_inner]
      conv_lhs => rw [hv_exp]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hvr : v.ofLp r = ⟪Dη r, g⟫_ℝ := gradientOperator_apply_apply P _ Dη ⟨g, hg_tan⟩ r
      rw [hvr, mul_comm]
    rw [← hFv_eq]
    let x₀ : EuclideanSpace ℝ κ := expectationVec η P
    let Δ : ℝ → EuclideanSpace ℝ κ := fun t ↦ expectationVec η (P_path t) - x₀
    let q : ℝ → EuclideanSpace ℝ κ := fun t ↦ t⁻¹ • Δ t
    have hq_norm : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖q t‖ ≤ ‖v‖ + 1 := by
      filter_upwards [(hv_lim.norm).eventually (gt_mem_nhds (by linarith : ‖v‖ < ‖v‖ + 1))]
        with t ht
      exact ht.le
    have hΔ_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖Δ t‖ ≤ |t| * (‖v‖ + 1) := by
      filter_upwards [hq_norm, self_mem_nhdsWithin] with t ht ht_ne
      have ht0 : t ≠ 0 := ht_ne
      have hdt : Δ t = t • q t := by dsimp [q]; rw [smul_inv_smul₀ ht0]
      rw [hdt, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg t)
    have hΔ_lim : Tendsto Δ (𝓝[≠] 0) (𝓝 0) := by
      have hm : Tendsto (fun t : ℝ ↦ t • q t) (𝓝[≠] 0) (𝓝 ((0 : ℝ) • v)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul hv_lim
      rw [zero_smul] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht_ne
      have ht0 : t ≠ 0 := ht_ne
      dsimp [q]; rw [smul_inv_smul₀ ht0]
    have hF'q_lim : Tendsto (fun t : ℝ ↦ F' (q t)) (𝓝[≠] 0) (𝓝 (F' v)) :=
      (F'.continuous.tendsto v).comp hv_lim
    let R : ℝ → EuclideanSpace ℝ ι := fun t ↦ t⁻¹ • (F (x₀ + Δ t) - F x₀ - F' (Δ t))
    have hR_lim : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := (ε / 2) / (‖v‖ + 1)
      have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
      have hlo := hF.isLittleO.bound hδ
      have hxt : Tendsto (fun t : ℝ ↦ x₀ + Δ t) (𝓝[≠] 0) (𝓝 x₀) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := x₀)).add hΔ_lim
      filter_upwards [hxt.eventually hlo, hΔ_bound, self_mem_nhdsWithin]
        with t hFt hΔt ht_ne
      rw [dist_zero_right]
      have ht0 : t ≠ 0 := ht_ne
      have htab : |t| ≠ 0 := abs_ne_zero.mpr ht0
      have hsub : x₀ + Δ t - x₀ = Δ t := add_sub_cancel_left x₀ (Δ t)
      rw [hsub] at hFt
      calc ‖R t‖ = |t|⁻¹ * ‖F (x₀ + Δ t) - F x₀ - F' (Δ t)‖ := by
            dsimp [R]; rw [norm_smul, Real.norm_eq_abs, abs_inv]
        _ ≤ |t|⁻¹ * (δ * ‖Δ t‖) :=
            mul_le_mul_of_nonneg_left hFt (inv_nonneg.mpr (abs_nonneg t))
        _ ≤ |t|⁻¹ * (δ * (|t| * (‖v‖ + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔt hδ.le)
              (inv_nonneg.mpr (abs_nonneg t))
        _ = ε / 2 := by
            have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
            dsimp [δ]; field_simp [htab, hv1]
        _ < ε := half_lt_self hε
    have hsum_lim : Tendsto (fun t : ℝ ↦ F' (q t) + R t) (𝓝[≠] 0) (𝓝 (F' v + 0)) :=
      hF'q_lim.add hR_lim
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    dsimp [R, q, Δ, x₀]
    rw [map_smul, add_sub_cancel, ← smul_add]
    congr 1
    abel

/-- **Exact tangent-space equality for regular smooth nonlinear expectation constraints**
(Appendix A.3): on any measurable space $\mathcal{X}$, if $\Phi(Q) = F(\int \eta\,\mathrm{d}Q)$
with $F$ strictly Fréchet differentiable at $\int \eta\,\mathrm{d}P$, $\Phi(P) = 0$, and
positive-definite canonical-gradient covariance matrix `l2CovMatrix P D`, then
`semiparametricTangentSpace {Q ∈ probMeasureModel 𝒳 | F (expectationVec η Q) = 0} P =
constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P) D`. -/
theorem semiparametricTangentSpace_smoothExpectation_eq {𝒳 κ ι : Type*} [MeasurableSpace 𝒳]
    [Fintype κ] [DecidableEq κ] [Finite ι]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {η : κ → 𝒳 → ℝ}
    (hη_meas : ∀ r, Measurable (η r)) (hη_bdd : ∀ r, ∃ C : ℝ, ∀ x, |η r x| ≤ C)
    (hη_memLp : ∀ r, MemLp (η r) 2 P := fun r ↦
      let ⟨C, hC⟩ := hη_bdd r
      MemLp.of_bound (hη_meas r).aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x))
    {F : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {F' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hP : F (expectationVec η P) = 0)
    (hF : HasStrictFDerivAt F F' (expectationVec η P))
    (hpos : (l2CovMatrix P (smoothExpectationGrad P η hη_memLp F')).PosDef) :
    semiparametricTangentSpace {Q ∈ probMeasureModel 𝒳 | F (expectationVec η Q) = 0} P =
      constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P)
        (smoothExpectationGrad P η hη_memLp F') := by
  classical
  cases nonempty_fintype ι
  let D := smoothExpectationGrad P η hη_memLp F'
  have hcan := isCanonicalGradientAt_smoothExpectation hη_meas hη_bdd hη_memLp hF.hasFDerivAt
  refine semiparametricTangentSpace_constrained_probMeasureModel_eq hP hcan hpos ?_
  intro g _
  choose Lr hLr using fun r : κ ↦
    hasStrictFDerivAt_tiltedMeasure_integral (P := P) g D (hη_meas r) (hη_bdd r)
  let Lcoord : ℝ × EuclideanSpace ℝ ι →L[ℝ] κ → ℝ := ContinuousLinearMap.pi Lr
  have hLcoord : HasStrictFDerivAt (fun p : ℝ × EuclideanSpace ℝ ι ↦ fun r : κ ↦
      ∫ x, η r x ∂(tiltedMeasure P g D p.1 p.2)) Lcoord (0, 0) :=
    hasStrictFDerivAt_pi.mpr hLr
  have hLexp : HasStrictFDerivAt (fun p : ℝ × EuclideanSpace ℝ ι ↦
      expectationVec η (tiltedMeasure P g D p.1 p.2))
      (((EuclideanSpace.equiv κ ℝ).symm :
        (κ → ℝ) →L[ℝ] EuclideanSpace ℝ κ).comp Lcoord) (0, 0) :=
    ((EuclideanSpace.equiv κ ℝ).symm).hasStrictFDerivAt.comp (0, 0) hLcoord
  have hF0 : HasStrictFDerivAt F F' (expectationVec η (tiltedMeasure P g D 0 0)) := by
    simpa only [tiltedMeasure_zero_zero] using hF
  exact ⟨_, hF0.comp (0, 0) hLexp⟩

/-- **Unconditional constrained canonical gradient formula for regular smooth nonlinear
expectation constraints** (Appendix A.3). -/
theorem canonicalGradient_smoothExpectation_eq {𝒳 κ ι : Type*} [MeasurableSpace 𝒳]
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {η : κ → 𝒳 → ℝ}
    (hη_meas : ∀ r, Measurable (η r)) (hη_bdd : ∀ r, ∃ C : ℝ, ∀ x, |η r x| ≤ C)
    (hη_memLp : ∀ r, MemLp (η r) 2 P := fun r ↦
      let ⟨C, hC⟩ := hη_bdd r
      MemLp.of_bound (hη_meas r).aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x))
    {F : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {F' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hP : F (expectationVec η P) = 0)
    (hF : HasStrictFDerivAt F F' (expectationVec η P))
    (hpos : (l2CovMatrix P (smoothExpectationGrad P η hη_memLp F')).PosDef)
    {ι' : Type*} [Fintype ι'] {ψ : Measure 𝒳 → EuclideanSpace ℝ ι'}
    (hψ : IsPathwiseDifferentiableAt (probMeasureModel 𝒳) ψ P) (i : ι') :
    let DΦ := smoothExpectationGrad P η hη_memLp F'
    canonicalGradient {Q ∈ probMeasureModel 𝒳 | F (expectationVec η Q) = 0} ψ P i =
      canonicalGradient (probMeasureModel 𝒳) ψ P i -
        spanProjection P DΦ (canonicalGradient (probMeasureModel 𝒳) ψ P i) := by
  have hcan := isCanonicalGradientAt_smoothExpectation hη_meas hη_bdd hη_memLp hF.hasFDerivAt
  have htan := semiparametricTangentSpace_smoothExpectation_eq
    hη_meas hη_bdd hη_memLp hP hF hpos
  exact canonicalGradient_constrained_eq hcan hpos htan hψ i

/-- **Exact tangent-space equality for arbitrary regular smooth nonlinear constraints on a finite
space** (Appendix A.3): any strictly differentiable function $\Phi$ of the cell probabilities
$(Q(\{x\}))_{x \in \mathcal{X}}$ with vanishing value at $P$ and positive-definite gradient
covariance attains exact tangent equality. -/
theorem semiparametricTangentSpace_smoothFinite_eq {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSingletonClass 𝒳] [Finite ι]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {Φ : (𝒳 → ℝ) → EuclideanSpace ℝ ι} {Φ' : (𝒳 → ℝ) →L[ℝ] EuclideanSpace ℝ ι}
    (hP : Φ (fun x ↦ P.real {x}) = 0)
    (hΦ : HasStrictFDerivAt Φ Φ' (fun x ↦ P.real {x}))
    (hpos : (l2CovMatrix P
      (smoothExpectationGrad P (fun x y ↦ if y = x then 1 else 0)
        (fun x ↦ memLp_two_of_finite P (fun y ↦ if y = x then 1 else 0))
        (Φ'.comp (EuclideanSpace.equiv 𝒳 ℝ : EuclideanSpace ℝ 𝒳 →L[ℝ] (𝒳 → ℝ))))).PosDef) :
    semiparametricTangentSpace
        {Q ∈ probMeasureModel 𝒳 | Φ (fun x ↦ Q.real {x}) = 0} P =
      constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P)
        (smoothExpectationGrad P (fun x y ↦ if y = x then 1 else 0)
          (fun x ↦ memLp_two_of_finite P (fun y ↦ if y = x then 1 else 0))
          (Φ'.comp (EuclideanSpace.equiv 𝒳 ℝ : EuclideanSpace ℝ 𝒳 →L[ℝ] (𝒳 → ℝ)))) := by
  classical
  cases nonempty_fintype ι
  let η : 𝒳 → 𝒳 → ℝ := fun x y ↦ if y = x then 1 else 0
  have hη_meas : ∀ x, Measurable (η x) := fun x ↦ measurable_of_finite (η x)
  have hη_bdd : ∀ x, ∃ C : ℝ, ∀ y, |η x y| ≤ C := fun x ↦
    ⟨1, fun y ↦ by dsimp [η]; split_ifs <;> norm_num⟩
  have hη_memLp : ∀ x, MemLp (η x) 2 P := fun x ↦ memLp_two_of_finite P (η x)
  have h_real : ∀ (Q : Measure 𝒳) (x : 𝒳), ∫ y, η x y ∂Q = Q.real {x} := fun Q x ↦ by
    have hind : η x = ({x} : Set 𝒳).indicator 1 := by
      ext y; simp [η, Set.indicator, eq_comm]
    rw [hind, integral_indicator_one (MeasurableSet.singleton x)]
  let F : EuclideanSpace ℝ 𝒳 → EuclideanSpace ℝ ι := fun v ↦ Φ v.ofLp
  let F' : EuclideanSpace ℝ 𝒳 →L[ℝ] EuclideanSpace ℝ ι :=
    Φ'.comp (EuclideanSpace.equiv 𝒳 ℝ : EuclideanSpace ℝ 𝒳 →L[ℝ] (𝒳 → ℝ))
  have hF_eq : ∀ Q : Measure 𝒳, F (expectationVec η Q) = Φ (fun x ↦ Q.real {x}) := fun Q ↦ by
    dsimp [F]; congr 1; ext x; exact h_real Q x
  have hP' : F (expectationVec η P) = 0 := by rwa [hF_eq]
  have hΦ0 : HasStrictFDerivAt Φ Φ' (expectationVec η P).ofLp := by
    have heq : (expectationVec η P).ofLp = fun x ↦ P.real {x} := funext (h_real P)
    rwa [heq]
  have hF : HasStrictFDerivAt F F' (expectationVec η P) :=
    hΦ0.comp (expectationVec η P) (EuclideanSpace.equiv 𝒳 ℝ).hasStrictFDerivAt
  have hmodel :
      {Q ∈ probMeasureModel 𝒳 | Φ (fun x ↦ Q.real {x}) = 0} =
        {Q ∈ probMeasureModel 𝒳 | F (expectationVec η Q) = 0} := by
    ext Q; simp [hF_eq]
  rw [hmodel]
  exact semiparametricTangentSpace_smoothExpectation_eq hη_meas hη_bdd hη_memLp hP' hF hpos

end SmoothExpectationConstraints

section NonlinearPhiIII

/-- Index type of unordered distinct pairs $(j_1, j_2)$ with $j_1 < j_2$ in `Fin K`. -/
abbrev PairIdx (K : ℕ) := {p : Fin K × Fin K // p.1 < p.2}

/-- Observable indicators for $\Phi_{III}$: single-sample zero indicators `b k = false` indexed by
`Fin K`, followed by pairwise zero indicators `b j₁ = false ∧ b j₂ = false` indexed by
`PairIdx K`. -/
def phiIIIη (K : ℕ) : Fin K ⊕ PairIdx K → CaptureHistory K → ℝ
  | Sum.inl k, b => if b k = false then 1 else 0
  | Sum.inr p, b => if b p.1.1 = false ∧ b p.1.2 = false then 1 else 0

/-- Nonlinear quadratic polynomial map $F_{III}$ mapping expectations of `phiIIIη K` to the
pairwise independence constraints $Q(B^*(j_1) = 0, B^*(j_2) = 0) - Q(B^*(j_1) = 0) Q(B^*(j_2) = 0)$.
-/
noncomputable def phiIIIF (K : ℕ) (v : EuclideanSpace ℝ (Fin K ⊕ PairIdx K)) :
    EuclideanSpace ℝ (PairIdx K) :=
  (EuclideanSpace.equiv (PairIdx K) ℝ).symm fun p ↦
    v.ofLp (Sum.inr p) - v.ofLp (Sum.inl p.1.1) * v.ofLp (Sum.inl p.1.2)

/-- The multidimensional nonlinear pairwise-independence constraint
$\Phi_{III}(Q)_{(j_1, j_2)} = Q(B^*(j_1) = 0, B^*(j_2) = 0) - Q(B^*(j_1) = 0) Q(B^*(j_2) = 0)$
from Section 2.3 (lines 265–269 of `main.tex`). -/
noncomputable def phiIII (K : ℕ) (Q : Measure (CaptureHistory K)) :
    EuclideanSpace ℝ (PairIdx K) :=
  phiIIIF K (expectationVec (phiIIIη K) Q)

/-- Coordinate evaluation of `phiIII`. -/
@[simp, grind =]
theorem phiIII_apply (K : ℕ) (Q : Measure (CaptureHistory K)) (p : PairIdx K) :
    (phiIII K Q).ofLp p =
      (∫ b, (if b p.1.1 = false ∧ b p.1.2 = false then (1 : ℝ) else 0) ∂Q) -
        (∫ b, (if b p.1.1 = false then (1 : ℝ) else 0) ∂Q) *
          (∫ b, (if b p.1.2 = false then (1 : ℝ) else 0) ∂Q) := by rfl

/-- Fréchet derivative of `phiIIIF K` at `v₀`. -/
noncomputable def phiIIIFDeriv (K : ℕ) (v₀ : EuclideanSpace ℝ (Fin K ⊕ PairIdx K)) :
    EuclideanSpace ℝ (Fin K ⊕ PairIdx K) →L[ℝ] EuclideanSpace ℝ (PairIdx K) :=
  ((EuclideanSpace.equiv (PairIdx K) ℝ).symm :
      (PairIdx K → ℝ) →L[ℝ] EuclideanSpace ℝ (PairIdx K)).comp
    (ContinuousLinearMap.pi fun p : PairIdx K ↦
      EuclideanSpace.proj (Sum.inr p) -
        v₀.ofLp (Sum.inl p.1.2) • EuclideanSpace.proj (Sum.inl p.1.1) -
        v₀.ofLp (Sum.inl p.1.1) • EuclideanSpace.proj (Sum.inl p.1.2))

private lemma hasStrictFDerivAt_phiIIIF (K : ℕ)
    (v₀ : EuclideanSpace ℝ (Fin K ⊕ PairIdx K)) :
    HasStrictFDerivAt (phiIIIF K) (phiIIIFDeriv K v₀) v₀ := by
  refine ((EuclideanSpace.equiv (PairIdx K) ℝ).symm).hasStrictFDerivAt.comp v₀
    (hasStrictFDerivAt_pi.mpr fun p ↦ ?_)
  let E := EuclideanSpace ℝ (Fin K ⊕ PairIdx K)
  have hr := (EuclideanSpace.proj (Sum.inr p) : E →L[ℝ] ℝ).hasStrictFDerivAt (x := v₀)
  have h1 := (EuclideanSpace.proj (Sum.inl p.1.1) : E →L[ℝ] ℝ).hasStrictFDerivAt (x := v₀)
  have h2 := (EuclideanSpace.proj (Sum.inl p.1.2) : E →L[ℝ] ℝ).hasStrictFDerivAt (x := v₀)
  have hprod := h1.fun_mul h2
  have heq : (EuclideanSpace.proj (Sum.inr p) : E →L[ℝ] ℝ) -
      (v₀.ofLp (Sum.inl p.1.1) • (EuclideanSpace.proj (Sum.inl p.1.2) : E →L[ℝ] ℝ) +
        v₀.ofLp (Sum.inl p.1.2) • (EuclideanSpace.proj (Sum.inl p.1.1) : E →L[ℝ] ℝ)) =
      EuclideanSpace.proj (Sum.inr p) -
        v₀.ofLp (Sum.inl p.1.2) • EuclideanSpace.proj (Sum.inl p.1.1) -
        v₀.ofLp (Sum.inl p.1.1) • EuclideanSpace.proj (Sum.inl p.1.2) := by
    ext h; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  rw [← heq]
  exact hr.sub hprod

/-- Canonical gradient of `phiIII K` at a probability measure $P$ on `CaptureHistory K`. -/
noncomputable def phiIIIGrad {K : ℕ} (P : Measure (CaptureHistory K)) [IsProbabilityMeasure P] :
    PairIdx K → Lp ℝ 2 P :=
  smoothExpectationGrad P (phiIIIη K) (fun r ↦ memLp_two_of_finite P (phiIIIη K r))
    (phiIIIFDeriv K (expectationVec (phiIIIη K) P))

/-- `phiIII K` is pathwise differentiable at every probability measure $P$ on `CaptureHistory K`
relative to `probMeasureModel (CaptureHistory K)` with canonical gradient `phiIIIGrad P`. -/
theorem isCanonicalGradientAt_phiIII {K : ℕ} (P : Measure (CaptureHistory K))
    [IsProbabilityMeasure P] :
    IsCanonicalGradientAt (probMeasureModel (CaptureHistory K)) (phiIII K) P (phiIIIGrad P) :=
  isCanonicalGradientAt_smoothExpectation
    (fun r ↦ measurable_of_finite (phiIIIη K r))
    (fun r ↦ ⟨1, fun b ↦ by cases r <;> dsimp [phiIIIη] <;> split_ifs <;> norm_num⟩)
    (fun r ↦ memLp_two_of_finite P (phiIIIη K r))
    (hasStrictFDerivAt_phiIIIF K (expectationVec (phiIIIη K) P)).hasFDerivAt

/-- **Exact tangent-space equality for the nonlinear constraint $\Phi_{III}$** (Appendix A.3):
whenever $\Phi_{III}(P) = 0$ and `l2CovMatrix P (phiIIIGrad P)` is positive definite,
`semiparametricTangentSpace {Q ∈ probMeasureModel (CaptureHistory K) | phiIII K Q = 0} P =
constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel (CaptureHistory K)) P)
  (phiIIIGrad P)`. -/
theorem semiparametricTangentSpace_phiIII_eq {K : ℕ} {P : Measure (CaptureHistory K)}
    [IsProbabilityMeasure P] (hP : phiIII K P = 0)
    (hpos : (l2CovMatrix P (phiIIIGrad P)).PosDef) :
    semiparametricTangentSpace
        {Q ∈ probMeasureModel (CaptureHistory K) | phiIII K Q = 0} P =
      constrainedTangentSpace
        (semiparametricTangentSpace (probMeasureModel (CaptureHistory K)) P) (phiIIIGrad P) :=
  semiparametricTangentSpace_smoothExpectation_eq
    (fun r ↦ measurable_of_finite (phiIIIη K r))
    (fun r ↦ ⟨1, fun b ↦ by cases r <;> dsimp [phiIIIη] <;> split_ifs <;> norm_num⟩)
    (fun r ↦ memLp_two_of_finite P (phiIIIη K r))
    hP (hasStrictFDerivAt_phiIIIF K (expectationVec (phiIIIη K) P)) hpos

private lemma starProjection_zeroMeanL2_sub_const {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {u : 𝒳 → ℝ} (hu : MemLp u 2 P)
    {c : ℝ} (hc : ∫ x, u x ∂P = c) :
    (zeroMeanL2 P).starProjection (hu.toLp u) =
      (hu.sub (memLp_const c)).toLp (fun x ↦ u x - c) := by
  have hu_sub : MemLp (fun x ↦ u x - c) 2 P := hu.sub (memLp_const c)
  have hmem : hu_sub.toLp (fun x ↦ u x - c) ∈ zeroMeanL2 P := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae hu_sub.coeFn_toLp,
      integral_sub (hu.integrable one_le_two) (integrable_const c), hc, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hdiff_orth : hu.toLp u - hu_sub.toLp (fun x ↦ u x - c) ∈ (zeroMeanL2 P)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have h_ae : (fun x ↦ (hu.toLp u - hu_sub.toLp (fun y ↦ u y - c)) x) =ᵐ[P] fun _ ↦ c := by
      filter_upwards [Lp.coeFn_sub (hu.toLp u) (hu_sub.toLp (fun y ↦ u y - c)),
        hu.coeFn_toLp, hu_sub.coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
      ring
    rw [real_inner_comm, L2.inner_def]
    calc ∫ x, (v x) * ((hu.toLp u - hu_sub.toLp (fun y ↦ u y - c)) x) ∂P
        = ∫ x, v x * c ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [h_ae] with x hx
          rw [hx]
      _ = ∫ x, c * v x ∂P := integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
      _ = c * ∫ x, v x ∂P := integral_const_mul _ _
      _ = 0 := by rw [mem_zeroMeanL2_iff.mp hv, mul_zero]
  have hproj : (zeroMeanL2 P).starProjection (hu.toLp u) =
      (zeroMeanL2 P).starProjection (hu_sub.toLp (fun x ↦ u x - c)) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.starProjection_apply_eq_zero_iff (K := zeroMeanL2 P)).mpr hdiff_orth
  rw [hproj, Submodule.starProjection_eq_self_iff.mpr hmem]

private lemma lp_coeFn_sum {𝒳 α : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    (s : Finset α) (f : α → Lp ℝ 2 P) :
    ((∑ a ∈ s, f a : Lp ℝ 2 P) : 𝒳 → ℝ) =ᵐ[P] fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 P).trans (ae_of_all _ fun _ ↦ rfl)
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), ih] with x hadd hih
      rw [hadd, Pi.add_apply, hih]

private lemma pairIdx_three_cases (p : PairIdx 3) :
    p = ⟨(0, 1), by decide⟩ ∨ p = ⟨(0, 2), by decide⟩ ∨ p = ⟨(1, 2), by decide⟩ := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; rfl)

/-- Concrete non-degenerate $K = 3$ witness for the nonlinear constraint $\Phi_{III}$ on
`CaptureHistory 3` under the uniform probability measure $P(b) = 1/8$:
1. $P$ is a valid `IsFullDist` with $\Phi_{III}(P) = 0$, canonical gradient `phiIIIGrad P`, and
   strictly positive-definite covariance `l2CovMatrix P (phiIIIGrad P) = (1 / 16) • 1`.
2. Exact nonlinear tangent equality holds:
   `semiparametricTangentSpace {Q ∈ probMeasureModel (CaptureHistory 3) | phiIII 3 Q = 0} P =
   constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P)`, which is a nontrivial proper subspace.
3. For the target indicator functional $\psi(Q) = \int \mathbf{1}_{b \neq 0}\,\mathrm{d}Q$, the
   constrained canonical gradient is $D^*_{\mathcal{M}_1} - \Pi_D(D^*_{\mathcal{M}_1})$ with
   strictly nonzero constraint projection $\Pi_D(D^*_{\mathcal{M}_1}) \neq 0$. -/
theorem exists_phiIII_witness_three :
    let P₀ : CaptureHistory 3 → ℝ := fun _ ↦ 1 / 8
    ∃ (hP₀ : IsFullDist P₀),
      let P : Measure (CaptureHistory 3) := hP₀.1.toPMF.toMeasure
      let g₀ : CaptureHistory 3 → ℝ := fun b ↦ if b = zeroHistory 3 then 0 else 1
      phiIII 3 P = 0 ∧
      IsCanonicalGradientAt (probMeasureModel (CaptureHistory 3)) (phiIII 3) P (phiIIIGrad P) ∧
      (l2CovMatrix P (phiIIIGrad P)).PosDef ∧
      semiparametricTangentSpace
          {Q ∈ probMeasureModel (CaptureHistory 3) | phiIII 3 Q = 0} P =
        constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P) ∧
      (⊥ < constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P) ∧
        constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P) < zeroMeanL2 P) ∧
      (canonicalGradient {Q ∈ probMeasureModel (CaptureHistory 3) | phiIII 3 Q = 0}
          (meanFunctional1 g₀) P 0 =
        canonicalGradient (probMeasureModel (CaptureHistory 3)) (meanFunctional1 g₀) P 0 -
          spanProjection P (phiIIIGrad P)
            (canonicalGradient (probMeasureModel (CaptureHistory 3)) (meanFunctional1 g₀) P 0) ∧
        spanProjection P (phiIIIGrad P)
          (canonicalGradient (probMeasureModel (CaptureHistory 3)) (meanFunctional1 g₀) P 0) ≠
            0) := by
  intro P₀
  have hP₀ : IsFullDist P₀ := by
    refine ⟨⟨fun _ ↦ by norm_num, ?_⟩, by norm_num, by norm_num⟩
    rw [sum_captureHistory_three]
    simp [P₀]
    norm_num
  refine ⟨hP₀, ?_⟩
  let P : Measure (CaptureHistory 3) := hP₀.1.toPMF.toMeasure
  let g₀ : CaptureHistory 3 → ℝ := fun b ↦ if b = zeroHistory 3 then 0 else 1
  have h_int_formula : ∀ u : CaptureHistory 3 → ℝ,
      ∫ b, u b ∂P = ∑ b : CaptureHistory 3, (1 / 8 : ℝ) * u b := fun u ↦ by
    rw [PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hP₀.1.toReal_toPMF_apply b, smul_eq_mul]
  have h_inner_toLp : ∀ {u v : CaptureHistory 3 → ℝ}
      (hu : MemLp u 2 P) (hv : MemLp v 2 P),
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ b, u b * v b ∂P := fun {u v} hu hv ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    rw [hux, hvx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have h_marg : ∀ k : Fin 3,
      ∫ b, (if b k = false then (1 : ℝ) else 0) ∂P = 1 / 2 := fun k ↦ by
    rw [h_int_formula, sum_captureHistory_three]
    fin_cases k <;> norm_num
  have h_pair : ∀ p : PairIdx 3,
      ∫ b, (if b p.1.1 = false ∧ b p.1.2 = false then (1 : ℝ) else 0) ∂P = 1 / 4 := fun p ↦ by
    rw [h_int_formula, sum_captureHistory_three]
    rcases pairIdx_three_cases p with rfl | rfl | rfl <;> norm_num
  have hP_zero : phiIII 3 P = 0 := by
    ext p
    rw [phiIII_apply, PiLp.zero_apply, h_pair p, h_marg p.1.1, h_marg p.1.2]
    norm_num
  have hcan := isCanonicalGradientAt_phiIII P
  let Dval : PairIdx 3 → CaptureHistory 3 → ℝ := fun p b ↦
    ((if b p.1.1 = false then (1 : ℝ) else 0) - 1 / 2) *
      ((if b p.1.2 = false then (1 : ℝ) else 0) - 1 / 2)
  have hDval_memLp : ∀ p : PairIdx 3, MemLp (Dval p) 2 P :=
    fun p ↦ memLp_two_of_finite P (Dval p)
  have hD_eq : ∀ p : PairIdx 3, phiIIIGrad P p = (hDval_memLp p).toLp (Dval p) := by
    intro p
    dsimp [phiIIIGrad, smoothExpectationGrad]
    have hcoeff : ∀ r : Fin 3 ⊕ PairIdx 3,
        (phiIIIFDeriv 3 (expectationVec (phiIIIη 3) P)
          (EuclideanSpace.single r (1 : ℝ))).ofLp p =
          if r = Sum.inr p then 1
          else if r = Sum.inl p.1.1 ∨ r = Sum.inl p.1.2 then -(1 / 2 : ℝ)
          else 0 := fun r ↦ by
      have hp_ne : p.1.1 ≠ p.1.2 := p.2.ne
      have h1 : (expectationVec (phiIIIη 3) P).ofLp (Sum.inl p.1.2) = 1 / 2 := h_marg p.1.2
      have h2 : (expectationVec (phiIIIη 3) P).ofLp (Sum.inl p.1.1) = 1 / 2 := h_marg p.1.1
      change ((EuclideanSpace.proj (Sum.inr p) :
            EuclideanSpace ℝ (Fin 3 ⊕ PairIdx 3) →L[ℝ] ℝ) -
          (expectationVec (phiIIIη 3) P).ofLp (Sum.inl p.1.2) •
            (EuclideanSpace.proj (Sum.inl p.1.1) :
              EuclideanSpace ℝ (Fin 3 ⊕ PairIdx 3) →L[ℝ] ℝ) -
          (expectationVec (phiIIIη 3) P).ofLp (Sum.inl p.1.1) •
            (EuclideanSpace.proj (Sum.inl p.1.2) :
              EuclideanSpace ℝ (Fin 3 ⊕ PairIdx 3) →L[ℝ] ℝ))
          (EuclideanSpace.single r (1 : ℝ)) = _
      rw [h1, h2]
      simp only [sub_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
      cases r with
      | inl k =>
          by_cases hk1 : k = p.1.1 <;> by_cases hk2 : k = p.1.2
          · exact absurd (hk1.symm.trans hk2) hp_ne
          · simp [hk1, Ne.symm hp_ne]
          · simp [hk2, hp_ne]
          · simp [hk1, hk2, Ne.symm hk1, Ne.symm hk2]
      | inr q =>
          by_cases hq : q = p <;> simp [hq, eq_comm]
    let c₀ : Fin 3 ⊕ PairIdx 3 → ℝ := fun r ↦ ∫ b, phiIIIη 3 r b ∂P
    have hproj_r : ∀ r, (zeroMeanL2 P).starProjection
        ((memLp_two_of_finite P (phiIIIη 3 r)).toLp (phiIIIη 3 r)) =
        ((memLp_two_of_finite P (phiIIIη 3 r)).sub (memLp_const (c₀ r))).toLp
          (fun b ↦ phiIIIη 3 r b - c₀ r) := fun r ↦
      starProjection_zeroMeanL2_sub_const (memLp_two_of_finite P (phiIIIη 3 r)) rfl
    have h_ae : (∑ r : Fin 3 ⊕ PairIdx 3, (phiIIIFDeriv 3 (expectationVec (phiIIIη 3) P)
        (EuclideanSpace.single r (1 : ℝ))).ofLp p •
          (zeroMeanL2 P).starProjection
            ((memLp_two_of_finite P (phiIIIη 3 r)).toLp (phiIIIη 3 r)) : Lp ℝ 2 P) =ᵐ[P]
        ((hDval_memLp p).toLp (Dval p) : Lp ℝ 2 P) := by
      have h_ae_sum := lp_coeFn_sum Finset.univ fun r : Fin 3 ⊕ PairIdx 3 ↦
        (phiIIIFDeriv 3 (expectationVec (phiIIIη 3) P)
          (EuclideanSpace.single r (1 : ℝ))).ofLp p •
          (zeroMeanL2 P).starProjection
            ((memLp_two_of_finite P (phiIIIη 3 r)).toLp (phiIIIη 3 r))
      have h_ae_term : ∀ r : Fin 3 ⊕ PairIdx 3,
          (fun b ↦ ((phiIIIFDeriv 3 (expectationVec (phiIIIη 3) P)
            (EuclideanSpace.single r (1 : ℝ))).ofLp p •
              (zeroMeanL2 P).starProjection
                ((memLp_two_of_finite P (phiIIIη 3 r)).toLp (phiIIIη 3 r))) b) =ᵐ[P]
          fun b ↦ (if r = Sum.inr p then 1
            else if r = Sum.inl p.1.1 ∨ r = Sum.inl p.1.2 then -(1 / 2 : ℝ) else 0) *
              (phiIIIη 3 r b - c₀ r) := fun r ↦ by
        rw [hproj_r r, hcoeff r]
        let a : ℝ := if r = Sum.inr p then 1
          else if r = Sum.inl p.1.1 ∨ r = Sum.inl p.1.2 then -(1 / 2 : ℝ) else 0
        let hu := (memLp_two_of_finite P (phiIIIη 3 r)).sub (memLp_const (c₀ r))
        filter_upwards [Lp.coeFn_smul a (hu.toLp fun b ↦ phiIIIη 3 r b - c₀ r), hu.coeFn_toLp]
          with b hb1 hb2
        change _ = phiIIIη 3 r b - c₀ r at hb2
        rw [hb1, Pi.smul_apply, smul_eq_mul]
        exact congrArg (a * ·) hb2
      have h_all : ∀ᵐ b ∂P, ∀ r : Fin 3 ⊕ PairIdx 3,
          ((phiIIIFDeriv 3 (expectationVec (phiIIIη 3) P)
            (EuclideanSpace.single r (1 : ℝ))).ofLp p •
              (zeroMeanL2 P).starProjection
                ((memLp_two_of_finite P (phiIIIη 3 r)).toLp (phiIIIη 3 r))) b =
          (if r = Sum.inr p then 1
            else if r = Sum.inl p.1.1 ∨ r = Sum.inl p.1.2 then -(1 / 2 : ℝ) else 0) *
              (phiIIIη 3 r b - c₀ r) :=
        eventually_all.mpr h_ae_term
      filter_upwards [h_ae_sum, h_all, (hDval_memLp p).coeFn_toLp] with b hsum hterm hD
      rw [hsum, hD]
      simp_rw [hterm]
      have hp_ne : p.1.1 ≠ p.1.2 := p.2.ne
      rw [Fintype.sum_sum_type]
      have hsum1 : ∑ k : Fin 3,
          (if (Sum.inl k : Fin 3 ⊕ PairIdx 3) = Sum.inr p then (1 : ℝ)
            else if (Sum.inl k : Fin 3 ⊕ PairIdx 3) = Sum.inl p.1.1 ∨
              (Sum.inl k : Fin 3 ⊕ PairIdx 3) = Sum.inl p.1.2 then -(1 / 2) else 0) *
            (phiIIIη 3 (Sum.inl k) b - c₀ (Sum.inl k)) =
          -(1 / 2) * (phiIIIη 3 (Sum.inl p.1.1) b - 1 / 2) -
            1 / 2 * (phiIIIη 3 (Sum.inl p.1.2) b - 1 / 2) := by
        have htr : ∀ k : Fin 3,
            (if (Sum.inl k : Fin 3 ⊕ PairIdx 3) = Sum.inr p then (1 : ℝ)
              else if (Sum.inl k : Fin 3 ⊕ PairIdx 3) = Sum.inl p.1.1 ∨
                (Sum.inl k : Fin 3 ⊕ PairIdx 3) = Sum.inl p.1.2 then -(1 / 2) else 0) *
              (phiIIIη 3 (Sum.inl k) b - c₀ (Sum.inl k)) =
            (if k = p.1.1 then -(1 / 2) * (phiIIIη 3 (Sum.inl k) b - 1 / 2) else 0) +
              (if k = p.1.2 then -(1 / 2) * (phiIIIη 3 (Sum.inl k) b - 1 / 2) else 0) :=
          fun k ↦ by
            have hk : c₀ (Sum.inl k) = 1 / 2 := h_marg k
            rw [hk]
            by_cases h1 : k = p.1.1 <;> by_cases h2 : k = p.1.2
            · exact absurd (h1.symm.trans h2) hp_ne
            · simp [h1, hp_ne]
            · simp [h2, hp_ne.symm]
            · simp [h1, h2]
        simp_rw [htr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hsum2 : ∑ q : PairIdx 3,
          (if (Sum.inr q : Fin 3 ⊕ PairIdx 3) = Sum.inr p then (1 : ℝ)
            else if Sum.inr q = Sum.inl p.1.1 ∨ Sum.inr q = Sum.inl p.1.2 then -(1 / 2) else 0) *
            (phiIIIη 3 (Sum.inr q) b - c₀ (Sum.inr q)) =
          phiIIIη 3 (Sum.inr p) b - 1 / 4 := by
        have htr : ∀ q : PairIdx 3,
            (if (Sum.inr q : Fin 3 ⊕ PairIdx 3) = Sum.inr p then (1 : ℝ)
              else if Sum.inr q = Sum.inl p.1.1 ∨ Sum.inr q = Sum.inl p.1.2 then -(1 / 2) else 0) *
              (phiIIIη 3 (Sum.inr q) b - c₀ (Sum.inr q)) =
            if q = p then phiIIIη 3 (Sum.inr q) b - 1 / 4 else 0 := fun q ↦ by
          have hq : c₀ (Sum.inr q) = 1 / 4 := h_pair q
          rw [hq]
          by_cases h : q = p <;> simp [h]
        simp_rw [htr, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum1, hsum2]
      dsimp [Dval, phiIIIη]
      cases h1 : b p.1.1 <;> cases h2 : b p.1.2 <;> norm_num
    exact Lp.ext h_ae
  have hcov_eq : ∀ p q : PairIdx 3,
      l2CovMatrix P (phiIIIGrad P) p q = if p = q then 1 / 16 else 0 := fun p q ↦ by
    rw [l2CovMatrix_apply, hD_eq p, hD_eq q, h_inner_toLp, h_int_formula, sum_captureHistory_three]
    rcases pairIdx_three_cases p with rfl | rfl | rfl <;>
      rcases pairIdx_three_cases q with rfl | rfl | rfl <;>
      simp [Dval] <;> norm_num
  have hpos : (l2CovMatrix P (phiIIIGrad P)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_l2CovMatrix P _) fun x hx ↦ ?_
    have hmul : ∀ p : PairIdx 3, (l2CovMatrix P (phiIIIGrad P)).mulVec x p = (1 / 16 : ℝ) * x p :=
      fun p ↦ by
        simp only [Matrix.mulVec, dotProduct, hcov_eq, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
    have hdot : star x ⬝ᵥ (l2CovMatrix P (phiIIIGrad P)).mulVec x =
        ∑ p : PairIdx 3, (1 / 16 : ℝ) * x p ^ 2 := by
      simp only [dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hmul p]; ring
    rw [hdot]
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : PairIdx 3, x p₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    refine Finset.sum_pos' (fun p _ ↦ by positivity) ⟨p₀, Finset.mem_univ p₀, by positivity⟩
  have htan :
      semiparametricTangentSpace
          {Q ∈ probMeasureModel (CaptureHistory 3) | phiIII 3 Q = 0} P =
        constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P) := by
    rw [← semiparametricTangentSpace_probMeasureModel P]
    exact semiparametricTangentSpace_phiIII_eq hP_zero hpos
  let w : CaptureHistory 3 → ℝ := fun b ↦ if (b 0 ^^ b 1 ^^ b 2) then 1 else -1
  have hw_memLp : MemLp w 2 P := memLp_two_of_finite P w
  let wLp : Lp ℝ 2 P := hw_memLp.toLp w
  have hw_zm : wLp ∈ zeroMeanL2 P := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae hw_memLp.coeFn_toLp, h_int_formula,
      sum_captureHistory_three]
    simp [w]
  have hw_orth : ∀ p : PairIdx 3, ⟪wLp, phiIIIGrad P p⟫_ℝ = 0 := fun p ↦ by
    rw [hD_eq p, h_inner_toLp, h_int_formula, sum_captureHistory_three]
    rcases pairIdx_three_cases p with rfl | rfl | rfl
    · simp [w, Dval]
    · simp [w, Dval]
    · simp [w, Dval]; norm_num
  have hw_mem : wLp ∈ constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P) :=
    mem_constrainedTangentSpace_iff.mpr ⟨hw_zm, hw_orth⟩
  have hw_norm : ⟪wLp, wLp⟫_ℝ = 1 := by
    rw [h_inner_toLp, h_int_formula, sum_captureHistory_three]; simp [w]; norm_num
  have hw_ne : wLp ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hw_norm; norm_num at hw_norm
  have hbot_lt : ⊥ < constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P) := by
    rw [bot_lt_iff_ne_bot]
    exact fun hbot ↦ hw_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ hw_mem))
  have hlt_zm : constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P) < zeroMeanL2 P := by
    let p₀ : PairIdx 3 := ⟨(0, 1), by decide⟩
    have hp₀_zm : phiIIIGrad P p₀ ∈ zeroMeanL2 P := by
      have := hcan.1 p₀; rwa [semiparametricTangentSpace_probMeasureModel] at this
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have horth := (mem_constrainedTangentSpace_iff.mp (heq ▸ hp₀_zm)).2 p₀
    rw [← l2CovMatrix_apply, hcov_eq p₀ p₀] at horth; simp at horth
  have hg₀_meas : Measurable g₀ := measurable_of_finite g₀
  have hg₀_bdd : ∃ C : ℝ, ∀ b, |g₀ b| ≤ C := ⟨1, fun b ↦ by dsimp [g₀]; split_ifs <;> norm_num⟩
  have hg₀_memLp : MemLp g₀ 2 P := memLp_two_of_finite P g₀
  have hdiff_g₀ :
      IsPathwiseDifferentiableAt (probMeasureModel (CaptureHistory 3)) (meanFunctional1 g₀) P :=
    (isCanonicalGradientAt_meanFunctional1 hg₀_meas hg₀_bdd hg₀_memLp).2.isPathwiseDifferentiableAt
  have hψ_proj :
      canonicalGradient {Q ∈ probMeasureModel (CaptureHistory 3) | phiIII 3 Q = 0}
          (meanFunctional1 g₀) P 0 =
        canonicalGradient (probMeasureModel (CaptureHistory 3)) (meanFunctional1 g₀) P 0 -
          spanProjection P (phiIIIGrad P)
            (canonicalGradient (probMeasureModel (CaptureHistory 3)) (meanFunctional1 g₀) P 0) := by
    have htan' :
        semiparametricTangentSpace
            {Q ∈ probMeasureModel (CaptureHistory 3) | phiIII 3 Q = 0} P =
          constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel _) P)
            (phiIIIGrad P) := by
      rw [semiparametricTangentSpace_probMeasureModel]
      exact htan
    exact canonicalGradient_constrained_eq hcan hpos htan' hdiff_g₀ 0
  have hspan_ne :
      spanProjection P (phiIIIGrad P)
        (canonicalGradient (probMeasureModel (CaptureHistory 3)) (meanFunctional1 g₀) P 0) ≠ 0 := by
    intro h0
    have heq := hψ_proj
    rw [h0, sub_zero,
      canonicalGradient_meanFunctional1_probMeasureModel hg₀_meas hg₀_bdd hg₀_memLp] at heq
    have hg₀_int : ∫ b, g₀ b ∂P = 7 / 8 := by
      rw [h_int_formula, sum_captureHistory_three]
      have hz : zeroHistory 3 = ![false, false, false] := by ext i; fin_cases i <;> rfl
      simp [g₀, hz]; norm_num
    have hcan_eq : (zeroMeanL2 P).starProjection (hg₀_memLp.toLp g₀) =
        (hg₀_memLp.sub (memLp_const (7 / 8 : ℝ))).toLp (fun b ↦ g₀ b - 7 / 8) :=
      starProjection_zeroMeanL2_sub_const hg₀_memLp hg₀_int
    have hdiff : IsPathwiseDifferentiableAt
        {Q ∈ probMeasureModel (CaptureHistory 3) | phiIII 3 Q = 0} (meanFunctional1 g₀) P :=
      hdiff_g₀.mono fun _ h ↦ h.1
    have hmem_can :
        canonicalGradient {Q ∈ probMeasureModel (CaptureHistory 3) | phiIII 3 Q = 0}
          (meanFunctional1 g₀) P 0 ∈ constrainedTangentSpace (zeroMeanL2 P) (phiIIIGrad P) := by
      rw [← htan]; exact hdiff.isCanonicalGradientAt_canonicalGradient.1 0
    rw [heq, hcan_eq] at hmem_can
    let p₀ : PairIdx 3 := ⟨(0, 1), by decide⟩
    have horth := (mem_constrainedTangentSpace_iff.mp hmem_can).2 p₀
    rw [hD_eq p₀, h_inner_toLp, h_int_formula, sum_captureHistory_three] at horth
    have hz : zeroHistory 3 = ![false, false, false] := by ext i; fin_cases i <;> rfl
    simp [g₀, Dval, p₀, hz] at horth; norm_num at horth
  exact ⟨hP_zero, hcan, hpos, htan, ⟨hbot_lt, hlt_zm⟩, hψ_proj, hspan_ne⟩

end NonlinearPhiIII

section SingularConstraintCounterexample

/-- Counterexample showing that a non-degeneracy/regularity condition is necessary for Appendix
A.3 Lemma 3: on `ObservedHistory 3` with the uniform distribution $P(b) = 1/7$ and quadratic
constraint $\Phi(Q)_0 = (\int f\,\mathrm{d}Q)^2$ where $f$ has mean zero under $P$,
$\Phi(P) = 0$ and the canonical gradient at $P$ is identically $D = 0$, so
$\{S \in T_1(P) : S \perp D\} = L^2_0(P)$, whereas the constrained model
$\{Q \in \mathrm{probMeasureModel}\,(\mathrm{ObservedHistory}\,3) : \Phi(Q) = 0\}$ equals the
linearly constrained model $\{\int f\,\mathrm{d}Q = 0\}$ whose tangent space is strictly smaller
than $L^2_0(P)$. -/
theorem exists_singular_constraint_strict_tangent_gap :
    let P₀ : ObservedHistory 3 → ℝ := fun _ ↦ 1 / 7
    ∃ (hP₀ : IsObservedDist P₀),
      let P : Measure (ObservedHistory 3) := hP₀.toPMF.toMeasure
      let f : ObservedHistory 3 → ℝ := fun b ↦ if b.1 0 = true then 3 else -4
      let Φ : Measure (ObservedHistory 3) → EuclideanSpace ℝ (Fin 1) :=
        fun Q ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (∫ b, f b ∂Q) ^ 2
      Φ P = 0 ∧
      IsCanonicalGradientAt (probMeasureModel (ObservedHistory 3)) Φ P 0 ∧
      semiparametricTangentSpace
          {Q ∈ probMeasureModel (ObservedHistory 3) | Φ Q = 0} P <
        constrainedTangentSpace
          (semiparametricTangentSpace (probMeasureModel (ObservedHistory 3)) P)
          (0 : Fin 1 → Lp ℝ 2 P) := by
  intro P₀
  have hP₀ : IsObservedDist P₀ := by
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    rw [sum_observedHistory_three]; simp [P₀]; norm_num
  refine ⟨hP₀, ?_⟩
  let P : Measure (ObservedHistory 3) := hP₀.toPMF.toMeasure
  let f : ObservedHistory 3 → ℝ := fun b ↦ if b.1 0 = true then 3 else -4
  let Φ : Measure (ObservedHistory 3) → EuclideanSpace ℝ (Fin 1) :=
    fun Q ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (∫ b, f b ∂Q) ^ 2
  have hf_meas : Measurable f := measurable_of_finite f
  have hf_bdd : ∃ C : ℝ, ∀ b, |f b| ≤ C := ⟨4, fun b ↦ by dsimp [f]; split_ifs <;> norm_num⟩
  have hf_memLp : MemLp f 2 P := memLp_two_of_finite P f
  have hf_int : ∫ b, f b ∂P = 0 := by
    rw [PMF.integral_eq_sum]
    have hsum : ∀ b : ObservedHistory 3,
        ((hP₀.toPMF b).toReal • f b) = (1 / 7 : ℝ) * f b := fun b ↦ by
      rw [hP₀.toReal_toPMF_apply b, smul_eq_mul]
    simp_rw [hsum]; rw [← Finset.mul_sum, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero]; norm_num
  have hP_zero : Φ P = 0 := by
    ext i; change (∫ b, f b ∂P) ^ 2 = 0; rw [hf_int]; norm_num
  have hF : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
      (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (v.ofLp 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (expectationVec (fun _ : Fin 1 ↦ f) P) := by
    have h_zero : expectationVec (fun _ : Fin 1 ↦ f) P = 0 := by
      ext i; simp [expectationVec_apply, hf_int]
    rw [h_zero]
    have hF_strict : HasStrictFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
        (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (v.ofLp 0) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
      rw [show (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm :
            (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp (ContinuousLinearMap.pi fun _ ↦ 0)
          from by ext; simp]
      refine ((EuclideanSpace.equiv (Fin 1) ℝ).symm).hasStrictFDerivAt.comp 0
        (hasStrictFDerivAt_pi.mpr fun _ ↦ ?_)
      have hp := (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasStrictFDerivAt (x := 0)
      simpa [sq] using hp.fun_mul hp
    exact hF_strict.hasFDerivAt
  have hcan : IsCanonicalGradientAt (probMeasureModel (ObservedHistory 3)) Φ P 0 := by
    have hsmooth := isCanonicalGradientAt_smoothExpectation
      (fun _ : Fin 1 ↦ hf_meas) (fun _ ↦ hf_bdd) (fun _ ↦ hf_memLp) hF
    have hgrad0 :
        smoothExpectationGrad (ι := Fin 1) P (fun _ : Fin 1 ↦ f) (fun _ ↦ hf_memLp) 0 = 0 := by
      ext i; simp [smoothExpectationGrad]
    rwa [hgrad0] at hsmooth
  have hmodel_eq :
      {Q ∈ probMeasureModel (ObservedHistory 3) | Φ Q = 0} =
        {Q ∈ probMeasureModel (ObservedHistory 3) |
          linearConstraintVec (fun _ : Fin 1 ↦ f) Q = 0} := by
    ext Q
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i
      have h0 : (Φ Q).ofLp 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
      change (∫ b, f b ∂Q) ^ 2 = 0 at h0
      simp [linearConstraintVec_apply, sq_eq_zero_iff.mp h0]
    · ext i
      have h0 : (linearConstraintVec (fun _ : Fin 1 ↦ f) Q).ofLp 0 = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
      change ∫ b, f b ∂Q = 0 at h0; change (∫ b, f b ∂Q) ^ 2 = 0; rw [h0]; norm_num
  have hP_lin : linearConstraintVec (fun _ : Fin 1 ↦ f) P = 0 := by
    ext i; simp [linearConstraintVec_apply, hf_int]
  have htan_lin :
      semiparametricTangentSpace {Q ∈ probMeasureModel (ObservedHistory 3) | Φ Q = 0} P =
        constrainedTangentSpace (zeroMeanL2 P)
          (fun _ : Fin 1 ↦ (zeroMeanL2 P).starProjection (hf_memLp.toLp f)) := by
    rw [hmodel_eq, semiparametricTangentSpace_linearConstraintVec_eq hP_lin,
      semiparametricTangentSpace_probMeasureModel]
  have hcon_zero :
      constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel (ObservedHistory 3)) P)
          (0 : Fin 1 → Lp ℝ 2 P) =
        zeroMeanL2 P := by
    rw [semiparametricTangentSpace_probMeasureModel]; ext g; simp [mem_constrainedTangentSpace_iff]
  have hf_zm : hf_memLp.toLp f ∈ zeroMeanL2 P := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae hf_memLp.coeFn_toLp]; exact hf_int
  have hproj_self : (zeroMeanL2 P).starProjection (hf_memLp.toLp f) = hf_memLp.toLp f :=
    Submodule.starProjection_eq_self_iff.mpr hf_zm
  refine ⟨hP_zero, hcan, ?_⟩
  rw [htan_lin, hcon_zero]
  refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
  have horth := (mem_constrainedTangentSpace_iff.mp (heq ▸ hf_zm)).2 0
  rw [hproj_self, L2.inner_def] at horth
  have h_ae : (fun b ↦ (hf_memLp.toLp f) b * (hf_memLp.toLp f) b) =ᵐ[P] fun b ↦ f b * f b := by
    filter_upwards [hf_memLp.coeFn_toLp] with b hb; rw [hb]
  have h12 : ∫ b, (hf_memLp.toLp f) b * (hf_memLp.toLp f) b ∂P = 12 := by
    rw [integral_congr_ae h_ae, PMF.integral_eq_sum]
    have hsum : ∀ b : ObservedHistory 3,
        ((hP₀.toPMF b).toReal • (f b * f b)) = (1 / 7 : ℝ) * (f b * f b) := fun b ↦ by
      rw [hP₀.toReal_toPMF_apply b, smul_eq_mul]
    simp_rw [hsum]; rw [← Finset.mul_sum, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero]; norm_num
  simp only [RCLike.inner_apply, RCLike.conj_to_real] at horth
  rw [h12] at horth; norm_num at horth

end SingularConstraintCounterexample

end Papers.arxiv_2105_05373
