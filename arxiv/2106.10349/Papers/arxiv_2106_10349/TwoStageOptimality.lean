module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Cameron, Jason Hartford, Taylor
   Lundy, Kevin Leyton-Brown, "The Perils of Learning Before Optimizing", arXiv:2106.10349 (v2),
   https://arxiv.org/abs/2106.10349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.HubFlowCorrelation
public import PaperLib.Optimization.StochasticProgramming.PriceOfCorrelation
public import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Papers.arxiv_2106_10349.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Stage Optimality, Facility Location Models, and Source Discrepancy Witnesses

Sufficient conditions for exactness of two-stage predict-then-optimize, demand-weighted facility
location and Gaussian latent-factor covariance models, and genuine-carrier counterexamples for
compiled-source discrepancies under standard Lean axioms, formalizing Cameron, Hartford, Lundy,
and Leyton-Brown (*The Perils of Learning Before Optimizing*, `arXiv:2106.10349v2`).

## Main declarations

- `thm_linear_cond1`, `thm_linear_cond1_pmf`, `thm_linear_cond2_coord`, `thm_linear_cond2`,
  `thm_linear_cond2_pmf`, `thm_linear_general_affine`: two-stage exactness under affine $\gamma$,
  multiplicative independent targets, and continuous-affine Banach-space targets (`E →ᴬ[ℝ] ℝ`).
- `facilityLocationObj`, `IsFacilityLocationFeasible`, `exists_facilityLocationFeasible`,
  `quadraticallySmoothedLP`, `quadraticallySmoothedLP_unique_min`: demand-weighted facility
  location integer program, feasibility witness, and smoothed quadratic-program uniqueness.
- `latentFactorCovariance_signed`, `gaussianLatentFactor_covariance_signed`: signed latent-factor
  covariance $\mathrm{Cov}(D_i, T_{i,j}) = \rho \, \mathbb{E}[l_i^2]$ and product-Gaussian law.
- `erratum_cor_iii_sign_counterexample`, `erratum_lemma_linear_e2e_discontinuous_counterexample`,
  `erratum_latent_factor_abs_gaussian_counterexample`: formal counterexamples for the three
  compiled-source mathematical discrepancies in `arXiv:2106.10349v2`.

## Source correspondence

Corresponds to `main.tex` (`\ref{thm:linear}` at lines 261–266 and
`\ref{sec:experiments}` at lines 277–324) and `appendix.tex`
(proofs of `\ref{thm:linear}` and target-affine generalization at lines 224–280 in
`arXiv:2106.10349v2`).

## Formalization Notes

1. `main.tex:219`: $\Omega(e / (1 - e))$ has negative constant ($e / (1 - e) < 0$), refuted by
   `erratum_cor_iii_sign_counterexample` and repaired by $e / (e - 1) > 1$.
2. `main.tex:243-245` (`\ref{thm:linear-e2e}`): omits continuity/convex-range conditions on
   $\gamma$, refuted for discontinuous $\gamma$ by
   `erratum_lemma_linear_e2e_discontinuous_counterexample`.
3. `main.tex:305` vs. `main.tex:322`: $|l_i|$ with $l_i \sim \mathcal{N}(0, \rho^2 \sigma_{li}^2)$
   forces $\mathrm{Cov}(D_i, T_{i,j}) = 0$ (`erratum_latent_factor_abs_gaussian_counterexample`),
   repaired by `latentFactorCovariance_signed` and `gaussianLatentFactor_covariance_signed`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2106_10349

/-! ### 1. Exactness of Two-Stage Optimization (`thm:linear` & Target-Affine Generalization) -/

section TwoStageExactness

private lemma exists_affine_coords_of_isAffineMap {γ : ℝ × ℝ → ℝ}
    (hγ : Convexity.IsAffineMap ℝ γ) :
    ∃ a b c : ℝ, ∀ u : ℝ × ℝ, γ u = a * u.1 + b * u.2 + c := by
  let φ : ℝ × ℝ → ℝ := fun u ↦ γ u - γ 0
  have hConv : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : ℝ × ℝ,
      φ (a • u + b • v) = a * φ u + b * φ v := fun {a b} ha hb hab u v ↦ by
    have h := hγ.map_smul_add_smul ha hb hab u v
    simp only [smul_eq_mul] at h; dsimp only [φ]
    calc γ (a • u + b • v) - γ 0 = (a * γ u + b * γ v) - (a + b) * γ 0 := by rw [h, hab, one_mul]
      _ = a * (γ u - γ 0) + b * (γ v - γ 0) := by ring
  have hUnit : ∀ (u : ℝ × ℝ) {t : ℝ}, 0 ≤ t → t ≤ 1 → φ (t • u) = t * φ u :=
    fun u {t} ht0 ht1 ↦ by simpa [φ] using hConv ht0 (sub_nonneg.mpr ht1) (by ring) u 0
  have hAdd : ∀ u v : ℝ × ℝ, φ (u + v) = φ u + φ v := fun u v ↦ by
    have h1 := hUnit (u + v) (t := 1 / 2) (by norm_num) (by norm_num)
    have h2 := hConv (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) u v
    rw [smul_add] at h1; linarith
  have hNeg : ∀ u : ℝ × ℝ, φ (-u) = -φ u := fun u ↦ by
    have h := hAdd u (-u); simp only [add_neg_cancel, φ, sub_self] at h; linarith
  have hNonneg : ∀ (u : ℝ × ℝ) {r : ℝ}, 0 ≤ r → φ (r • u) = r * φ u := fun u {r} hr ↦ by
    rcases le_or_gt r 1 with hr1 | hr1
    · exact hUnit u hr hr1
    · have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1.le
      have h := hUnit (r • u) (t := 1 / r) (by positivity) ((div_le_one hr0).2 hr1.le)
      rw [smul_smul, one_div_mul_cancel hr0.ne', one_smul] at h
      have h' : r * ((1 / r) * φ (r • u)) = r * φ u := congrArg (r * ·) h.symm
      rwa [← mul_assoc, mul_one_div_cancel hr0.ne', one_mul] at h'
  have hSmul : ∀ (r : ℝ) (u : ℝ × ℝ), φ (r • u) = r * φ u := fun r u ↦ by
    rcases le_or_gt 0 r with hr | hr
    · exact hNonneg u hr
    · rw [show r • u = -((-r) • u) by rw [neg_smul, neg_neg], hNeg,
        hNonneg u (by linarith : 0 ≤ -r)]; ring
  refine ⟨φ (1, 0), φ (0, 1), γ 0, fun u ↦ ?_⟩
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hDecomp : φ u = u.1 * φ (1, 0) + u.2 * φ (0, 1) := by
    conv_lhs => rw [hu]
    rw [hAdd, hSmul, hSmul]
  dsimp only [φ] at hDecomp; linarith

private lemma integral_coord {d : ℕ} {μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))}
    (π : ((Fin d → ℝ) × (Fin d → ℝ)) → (Fin d → ℝ)) (hInt : Integrable π μ) (i : Fin d) :
    Integrable (fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ π y i) μ ∧
      ∫ y : (Fin d → ℝ) × (Fin d → ℝ), π y i ∂μ = (∫ y, π y ∂μ) i :=
  let proj : (Fin d → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i
  ⟨proj.integrable_comp hInt, proj.integral_comp_comm hInt⟩

private lemma measure_exactness_of_eqOn {Y Z : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {f : Y → Z → ℝ} {yMean : Y} {G : Set Z}
    (hEqOn : ∀ z ∈ G, measureTaskLoss μ f z = twoStageProxyLoss f yMean z) :
    (∀ z ∈ G, IsTwoStageOptimal f yMean G z ↔ IsMeasureStochasticOptimal μ f G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G, IsMeasureStochasticOptimal μ f G zStar →
        IsTwoStageOptimal f yMean G zTwoStage →
        measureTaskLoss μ f zStar = measureTaskLoss μ f zTwoStage := by
  have hIff : ∀ z ∈ G, IsTwoStageOptimal f yMean G z ↔ IsMeasureStochasticOptimal μ f G z :=
    fun _ _ ↦ isTwoStageOptimal_iff_isMeasureStochasticOptimal_of_eqOn fun w hw ↦ by
      rw [hEqOn w hw, twoStageProxyLoss_apply]
  refine ⟨hIff, fun zStar hzStarG zTwoStage hzTwoG hStar hTwo ↦
    le_antisymm ((isMeasureStochasticOptimal_iff.1 hStar).2 zTwoStage hzTwoG)
      ((isMeasureStochasticOptimal_iff.1 ((hIff zTwoStage hzTwoG).1 hTwo)).2 zStar hzStarG)⟩

private lemma pmf_exactness_of_measure {d : ℕ} {Z : Type*}
    {μ : PMF ((Fin d → ℝ) × (Fin d → ℝ))} (hμ : μ.support.Finite)
    (f : (Fin d → ℝ) × (Fin d → ℝ) → Z → ℝ) (G : Set Z)
    (hMeas : ∀ z, measureTaskLoss μ.toMeasure f z =
      twoStageProxyLoss f (∫ y, y.1 ∂μ.toMeasure, ∫ y, y.2 ∂μ.toMeasure) z) :
    let yMean := (Optimization.pmfVecExpect μ Prod.fst, Optimization.pmfVecExpect μ Prod.snd)
    (∀ z, taskLoss μ f z = twoStageProxyLoss f yMean z) ∧
      (∀ z ∈ G, IsTwoStageOptimal f yMean G z ↔ IsStochasticOptimal μ f G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G, IsStochasticOptimal μ f G zStar →
        IsTwoStageOptimal f yMean G zTwoStage → taskLoss μ f zStar = taskLoss μ f zTwoStage := by
  intro yMean
  have hEq : ∀ z, taskLoss μ f z = twoStageProxyLoss f yMean z := fun z ↦ by
    rw [← measureTaskLoss_toMeasure μ f z
      (Optimization.integrable_toMeasure_of_finite_support hμ _), hMeas z,
      twoStageProxyLoss_apply, twoStageProxyLoss_apply,
      Optimization.integral_toMeasure_eq_pmfVecExpect hμ Prod.fst,
      Optimization.integral_toMeasure_eq_pmfVecExpect hμ Prod.snd]
  have hIff : ∀ z ∈ G, IsTwoStageOptimal f yMean G z ↔ IsStochasticOptimal μ f G z :=
    fun _ _ ↦ isTwoStageOptimal_iff_isStochasticOptimal_of_eqOn fun w _ ↦ by
      rw [hEq w, twoStageProxyLoss_apply]
  refine ⟨hEq, hIff, fun zStar hzStarG zTwoStage hzTwoG hStar hTwo ↦
    le_antisymm ((isStochasticOptimal_iff.1 hStar).2 zTwoStage hzTwoG)
      ((isStochasticOptimal_iff.1 ((hIff zTwoStage hzTwoG).1 hTwo)).2 zStar hzStarG)⟩

private lemma elementwise_measure_exactness_aux {d : ℕ} {Z : Type*}
    (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ] (γ : ℝ × ℝ → ℝ)
    (hTermInt : ∀ i : Fin d, Integrable (fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ γ (y.1 i, y.2 i)) μ)
    (hTermEq : ∀ i : Fin d, ∫ y : (Fin d → ℝ) × (Fin d → ℝ), γ (y.1 i, y.2 i) ∂μ =
      γ ((∫ y, y.1 ∂μ) i, (∫ y, y.2 ∂μ) i)) (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z) :
    (∀ z, measureTaskLoss μ (elementwiseObjective γ g C) z =
        twoStageProxyLoss (elementwiseObjective γ g C) (∫ y, y.1 ∂μ, ∫ y, y.2 ∂μ) z) ∧
      (∀ z ∈ G, IsTwoStageOptimal (elementwiseObjective γ g C) (∫ y, y.1 ∂μ, ∫ y, y.2 ∂μ) G z ↔
        IsMeasureStochasticOptimal μ (elementwiseObjective γ g C) G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G,
        IsMeasureStochasticOptimal μ (elementwiseObjective γ g C) G zStar →
        IsTwoStageOptimal (elementwiseObjective γ g C) (∫ y, y.1 ∂μ, ∫ y, y.2 ∂μ) G zTwoStage →
        measureTaskLoss μ (elementwiseObjective γ g C) zStar =
          measureTaskLoss μ (elementwiseObjective γ g C) zTwoStage := by
  have hLoss : ∀ z, measureTaskLoss μ (elementwiseObjective γ g C) z =
      twoStageProxyLoss (elementwiseObjective γ g C) (∫ y, y.1 ∂μ, ∫ y, y.2 ∂μ) z := fun z ↦ by
    have hSumInt : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ γ (y.1 i, y.2 i) * g i z) μ :=
      fun i _ ↦ (hTermInt i).mul_const (g i z)
    rw [measureTaskLoss_apply, twoStageProxyLoss_apply, elementwiseObjective_apply,
      show (fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ elementwiseObjective γ g C y z) =
        fun y ↦ (∑ i : Fin d, γ (y.1 i, y.2 i) * g i z) + C from
        funext fun y ↦ elementwiseObjective_apply γ g C y z,
      integral_add (integrable_finsetSum Finset.univ hSumInt) (integrable_const C),
      integral_finsetSum Finset.univ hSumInt, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, hTermEq i]
  have hEx := measure_exactness_of_eqOn (G := G) fun z _ ↦ hLoss z
  exact ⟨hLoss, hEx.1, hEx.2⟩

/-- When $\gamma : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is affine, `measureTaskLoss` of
`elementwiseObjective γ g C` agrees with `twoStageProxyLoss` at the target expectation, so
two-stage and stochastic minimizers on $G$ coincide and achieve equal task loss. -/
theorem thm_linear_cond1 {d : ℕ} {Z : Type*}
    (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ]
    (hInt₁ : Integrable Prod.fst μ) (hInt₂ : Integrable Prod.snd μ)
    (γ : ℝ × ℝ → ℝ) (hγ : Convexity.IsAffineMap ℝ γ) (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z) :
    let obj := elementwiseObjective γ g C; let yMean := (∫ y, y.1 ∂μ, ∫ y, y.2 ∂μ)
    (∀ z, measureTaskLoss μ obj z = twoStageProxyLoss obj yMean z) ∧
      (∀ z ∈ G, IsTwoStageOptimal obj yMean G z ↔ IsMeasureStochasticOptimal μ obj G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G, IsMeasureStochasticOptimal μ obj G zStar →
        IsTwoStageOptimal obj yMean G zTwoStage →
        measureTaskLoss μ obj zStar = measureTaskLoss μ obj zTwoStage := by
  obtain ⟨a, b, c, hMul⟩ := exists_affine_coords_of_isAffineMap hγ
  have hEq : ∀ i : Fin d, (fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ γ (y.1 i, y.2 i)) =
      fun y ↦ (a * y.1 i + b * y.2 i) + c := fun i ↦ funext fun y ↦ hMul (y.1 i, y.2 i)
  refine elementwise_measure_exactness_aux μ γ (fun i ↦ ?_) (fun i ↦ ?_) g C G
  · rw [hEq i]; exact (((integral_coord Prod.fst hInt₁ i).1.const_mul a).add
      ((integral_coord Prod.snd hInt₂ i).1.const_mul b)).add (integrable_const c)
  · obtain ⟨h1I, h1M⟩ := integral_coord Prod.fst hInt₁ i
    obtain ⟨h2I, h2M⟩ := integral_coord Prod.snd hInt₂ i
    have h12 : Integrable (fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ a * y.1 i + b * y.2 i) μ :=
      (h1I.const_mul a).add (h2I.const_mul b)
    rw [hEq i, integral_add h12 (integrable_const c),
      integral_add (h1I.const_mul a) (h2I.const_mul b), integral_const_mul, integral_const_mul,
      integral_const]; simp [h1M, h2M, hMul]

/-- Discrete finitely supported `PMF` specialization of two-stage exactness for elementwise
objectives with an affine bivariate map $\gamma$. -/
theorem thm_linear_cond1_pmf {d : ℕ} {Z : Type*}
    {μ : PMF ((Fin d → ℝ) × (Fin d → ℝ))} (hμ : μ.support.Finite)
    (γ : ℝ × ℝ → ℝ) (hγ : Convexity.IsAffineMap ℝ γ) (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z) :
    let obj := elementwiseObjective γ g C
    let yMean := (Optimization.pmfVecExpect μ Prod.fst, Optimization.pmfVecExpect μ Prod.snd)
    (∀ z, taskLoss μ obj z = twoStageProxyLoss obj yMean z) ∧
      (∀ z ∈ G, IsTwoStageOptimal obj yMean G z ↔ IsStochasticOptimal μ obj G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G, IsStochasticOptimal μ obj G zStar →
        IsTwoStageOptimal obj yMean G zTwoStage →
        taskLoss μ obj zStar = taskLoss μ obj zTwoStage :=
  pmf_exactness_of_measure hμ (elementwiseObjective γ g C) G
    (thm_linear_cond1 μ.toMeasure
      (Optimization.integrable_toMeasure_of_finite_support hμ Prod.fst)
      (Optimization.integrable_toMeasure_of_finite_support hμ Prod.snd) γ hγ g C G).1

/-- When $\gamma(u_1, u_2) = u_1 u_2$ and each coordinate pair $(Y_{1,i}, Y_{2,i})$ is independent
under $\mu$, two-stage optimization at the coordinate expectations is exact on $G$. -/
theorem thm_linear_cond2_coord {d : ℕ} {Z : Type*}
    (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ]
    (hInt₁ : Integrable Prod.fst μ) (hInt₂ : Integrable Prod.snd μ)
    (hIndep : ∀ i : Fin d, IndepFun (fun y ↦ y.1 i) (fun y ↦ y.2 i) μ)
    (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z) :
    let obj := elementwiseObjective (fun u ↦ u.1 * u.2) g C
    let yMean := (∫ y, y.1 ∂μ, ∫ y, y.2 ∂μ)
    (∀ z, measureTaskLoss μ obj z = twoStageProxyLoss obj yMean z) ∧
      (∀ z ∈ G, IsTwoStageOptimal obj yMean G z ↔ IsMeasureStochasticOptimal μ obj G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G, IsMeasureStochasticOptimal μ obj G zStar →
        IsTwoStageOptimal obj yMean G zTwoStage →
        measureTaskLoss μ obj zStar = measureTaskLoss μ obj zTwoStage :=
  elementwise_measure_exactness_aux μ (fun u : ℝ × ℝ ↦ u.1 * u.2)
    (fun i ↦ (hIndep i).integrable_mul
      (integral_coord Prod.fst hInt₁ i).1 (integral_coord Prod.snd hInt₂ i).1)
    (fun i ↦ by
      obtain ⟨h1I, h1M⟩ := integral_coord Prod.fst hInt₁ i
      obtain ⟨h2I, h2M⟩ := integral_coord Prod.snd hInt₂ i
      rw [(hIndep i).integral_fun_mul_eq_mul_integral
        h1I.aestronglyMeasurable h2I.aestronglyMeasurable, h1M, h2M]) g C G

/-- When $\gamma(u_1, u_2) = u_1 u_2$ and $Y_1$ is independent of $Y_2$ under $\mu$, two-stage
optimization at the expected target pair is exact on $G$ and achieves optimal task loss. -/
theorem thm_linear_cond2 {d : ℕ} {Z : Type*}
    (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ]
    (hInt₁ : Integrable Prod.fst μ) (hInt₂ : Integrable Prod.snd μ)
    (hIndep : IndepFun Prod.fst Prod.snd μ) (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z) :
    let obj := elementwiseObjective (fun u ↦ u.1 * u.2) g C
    let yMean := (∫ y, y.1 ∂μ, ∫ y, y.2 ∂μ)
    (∀ z, measureTaskLoss μ obj z = twoStageProxyLoss obj yMean z) ∧
      (∀ z ∈ G, IsTwoStageOptimal obj yMean G z ↔ IsMeasureStochasticOptimal μ obj G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G, IsMeasureStochasticOptimal μ obj G zStar →
        IsTwoStageOptimal obj yMean G zTwoStage →
        measureTaskLoss μ obj zStar = measureTaskLoss μ obj zTwoStage :=
  thm_linear_cond2_coord μ hInt₁ hInt₂
    (fun i ↦ hIndep.comp (measurable_pi_apply i) (measurable_pi_apply i)) g C G

/-- Discrete finitely supported `PMF` specialization of multiplicative two-stage exactness under
target independence `IndepFun Prod.fst Prod.snd μ.toMeasure`. -/
theorem thm_linear_cond2_pmf {d : ℕ} {Z : Type*}
    {μ : PMF ((Fin d → ℝ) × (Fin d → ℝ))} (hμ : μ.support.Finite)
    (hIndep : IndepFun Prod.fst Prod.snd μ.toMeasure) (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z) :
    let obj := elementwiseObjective (fun u ↦ u.1 * u.2) g C
    let yMean := (Optimization.pmfVecExpect μ Prod.fst, Optimization.pmfVecExpect μ Prod.snd)
    (∀ z, taskLoss μ obj z = twoStageProxyLoss obj yMean z) ∧
      (∀ z ∈ G, IsTwoStageOptimal obj yMean G z ↔ IsStochasticOptimal μ obj G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G, IsStochasticOptimal μ obj G zStar →
        IsTwoStageOptimal obj yMean G zTwoStage →
        taskLoss μ obj zStar = taskLoss μ obj zTwoStage :=
  pmf_exactness_of_measure hμ (elementwiseObjective (fun u ↦ u.1 * u.2) g C) G
    (thm_linear_cond2 μ.toMeasure
      (Optimization.integrable_toMeasure_of_finite_support hμ Prod.fst)
      (Optimization.integrable_toMeasure_of_finite_support hμ Prod.snd) hIndep g C G).1

/-- For any real Banach space $E$ and integrable probability measure $\mu$ on $E$, if $y \mapsto
f(y, z)$ is represented by a continuous affine map `A : E →ᴬ[ℝ] ℝ` for each $z \in G$, then
two-stage optimization at the Bochner expectation `∫ y, y ∂μ` is exact on $G$. -/
theorem thm_linear_general_affine {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hInt : Integrable id μ)
    (f : E → Z → ℝ) (G : Set Z) (hAff : ∀ z ∈ G, ∃ A : E →ᴬ[ℝ] ℝ, ∀ y, f y z = A y) :
    (∀ z ∈ G, measureTaskLoss μ f z = twoStageProxyLoss f (∫ y, y ∂μ) z) ∧
      (∀ z ∈ G, IsTwoStageOptimal f (∫ y, y ∂μ) G z ↔ IsMeasureStochasticOptimal μ f G z) ∧
      ∀ zStar ∈ G, ∀ zTwoStage ∈ G, IsMeasureStochasticOptimal μ f G zStar →
        IsTwoStageOptimal f (∫ y, y ∂μ) G zTwoStage →
        measureTaskLoss μ f zStar = measureTaskLoss μ f zTwoStage := by
  have hEqOn : ∀ z ∈ G, measureTaskLoss μ f z = twoStageProxyLoss f (∫ y, y ∂μ) z := fun z hz ↦ by
    obtain ⟨A, hAz⟩ := hAff z hz
    have hDecomp : ∀ y : E, A y = A.contLinear y + A 0 := fun y ↦ by
      have h := A.contLinear_apply_vsub y 0; simp only [vsub_eq_sub, sub_zero] at h; linarith
    have hInt' : Integrable (fun y : E ↦ y) μ := hInt
    have hFun : (fun y ↦ f y z) = fun y ↦ A.contLinear y + A 0 :=
      funext fun y ↦ (hAz y).trans (hDecomp y)
    rw [measureTaskLoss_apply, twoStageProxyLoss_apply, hAz (∫ y, y ∂μ), hDecomp (∫ y, y ∂μ),
      hFun, integral_add (A.contLinear.integrable_comp hInt') (integrable_const (A 0)),
      A.contLinear.integral_comp_comm hInt', integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hEx := measure_exactness_of_eqOn hEqOn
  exact ⟨hEqOn, hEx.1, hEx.2⟩

end TwoStageExactness

/-! ### 2. Demand-Weighted Facility Location, Smoothed QP, and Gaussian Latent Factors -/

section FacilityLocationAndLatentFactors

/-- Demand-weighted facility location objective $\sum_{i=1}^n \sum_{j=1}^m (T_{i,j} d_j) z_{i,j}$
for travel times $y_1$ and customer demands $y_2$. -/
def facilityLocationObj {n m : ℕ} (y : ((Fin n × Fin m) → ℝ) × (Fin m → ℝ))
    (z : (Fin n × Fin m) → ℝ) : ℝ := ∑ i : Fin n, ∑ j : Fin m, (y.1 (i, j) * y.2 j) * z (i, j)
theorem facilityLocationObj_def {n m : ℕ} : facilityLocationObj (n := n) (m := m) =
    fun y z ↦ ∑ i : Fin n, ∑ j : Fin m, (y.1 (i, j) * y.2 j) * z (i, j) := by rfl
@[simp, grind =] theorem facilityLocationObj_apply {n m : ℕ}
    (y : ((Fin n × Fin m) → ℝ) × (Fin m → ℝ)) (z : (Fin n × Fin m) → ℝ) :
    facilityLocationObj y z = ∑ i : Fin n, ∑ j : Fin m, (y.1 (i, j) * y.2 j) * z (i, j) := by rfl

/-- Integer-programming feasibility predicate for demand-weighted facility location with capacity
multiplier $M$ and facility budget $k$. -/
def IsFacilityLocationFeasible {n m : ℕ} (M : ℝ) (k : ℕ)
    (z : (Fin n × Fin m) → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ j : Fin m, (∑ i : Fin n, z (i, j)) = 1) ∧ (∀ i : Fin n, (∑ j : Fin m, z (i, j)) ≤ M * x i) ∧
    (∑ i : Fin n, x i) ≤ (k : ℝ) ∧ (∀ i j, z (i, j) = 0 ∨ z (i, j) = 1) ∧ ∀ i, x i = 0 ∨ x i = 1
theorem isFacilityLocationFeasible_def {n m : ℕ} (M : ℝ) (k : ℕ)
    (z : (Fin n × Fin m) → ℝ) (x : Fin n → ℝ) : IsFacilityLocationFeasible M k z x =
      ((∀ j : Fin m, (∑ i : Fin n, z (i, j)) = 1) ∧
        (∀ i : Fin n, (∑ j : Fin m, z (i, j)) ≤ M * x i) ∧ (∑ i : Fin n, x i) ≤ (k : ℝ) ∧
        (∀ i j, z (i, j) = 0 ∨ z (i, j) = 1) ∧ ∀ i, x i = 0 ∨ x i = 1) := by rfl
@[simp, grind =] theorem isFacilityLocationFeasible_iff {n m : ℕ} {M : ℝ} {k : ℕ}
    {z : (Fin n × Fin m) → ℝ} {x : Fin n → ℝ} : IsFacilityLocationFeasible M k z x ↔
      (∀ j : Fin m, (∑ i : Fin n, z (i, j)) = 1) ∧
        (∀ i : Fin n, (∑ j : Fin m, z (i, j)) ≤ M * x i) ∧ (∑ i : Fin n, x i) ≤ (k : ℝ) ∧
        (∀ i j, z (i, j) = 0 ∨ z (i, j) = 1) ∧ ∀ i, x i = 0 ∨ x i = 1 := by rfl

/-- Feasibility witness for `IsFacilityLocationFeasible`: whenever $1 \le k \le n$, $1 \le m$, and
$m \le M$, opening facility $0$ and assigning all $m$ customers to it is feasible. -/
theorem exists_facilityLocationFeasible {n m k : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m) (hM : (m : ℝ) ≤ M) :
    ∃ (z : (Fin n × Fin m) → ℝ) (x : Fin n → ℝ),
      IsFacilityLocationFeasible M k z x ∧ z (⟨0, lt_of_lt_of_le hk hkn⟩, ⟨0, hm⟩) = 1 := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le hk hkn⟩
  let z : (Fin n × Fin m) → ℝ := fun p ↦ if p.1 = i₀ then 1 else 0
  let x : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 0
  refine ⟨z, x, isFacilityLocationFeasible_iff.2 ⟨fun _ ↦ by simp [z], fun i ↦ ?_,
    by simpa [x] using (show (1 : ℝ) ≤ k by exact_mod_cast hk),
    fun i _ ↦ by by_cases hi : i = i₀ <;> simp [z, hi],
    fun i ↦ by by_cases hi : i = i₀ <;> simp [x, hi]⟩, by simp [z, i₀]⟩
  by_cases hi : i = i₀
  · subst hi; simp [z, x, hM]
  · simp [z, x, hi]

/-- Quadratically smoothed linear-programming relaxation objective
$\sum_{i=1}^n \sum_{j=1}^m c_{i,j} z_{i,j} + \zeta \sum_{i=1}^n \sum_{j=1}^m z_{i,j}^2$. -/
def quadraticallySmoothedLP {n m : ℕ} (c : (Fin n × Fin m) → ℝ) (ζ : ℝ)
    (z : (Fin n × Fin m) → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin m, c (i, j) * z (i, j)) + ζ * ∑ i : Fin n, ∑ j : Fin m, (z (i, j)) ^ 2
theorem quadraticallySmoothedLP_def {n m : ℕ} (c : (Fin n × Fin m) → ℝ) (ζ : ℝ) :
    quadraticallySmoothedLP c ζ = fun z ↦ (∑ i : Fin n, ∑ j : Fin m, c (i, j) * z (i, j)) +
      ζ * ∑ i : Fin n, ∑ j : Fin m, (z (i, j)) ^ 2 := by rfl
@[simp, grind =] theorem quadraticallySmoothedLP_apply {n m : ℕ}
    (c : (Fin n × Fin m) → ℝ) (ζ : ℝ) (z : (Fin n × Fin m) → ℝ) :
    quadraticallySmoothedLP c ζ z = (∑ i : Fin n, ∑ j : Fin m, c (i, j) * z (i, j)) +
      ζ * ∑ i : Fin n, ∑ j : Fin m, (z (i, j)) ^ 2 := by rfl

/-- For $\zeta > 0$ and any convex feasible region $G$, `quadraticallySmoothedLP c ζ` admits at
most one minimizer on $G$. -/
theorem quadraticallySmoothedLP_unique_min {n m : ℕ} (c : (Fin n × Fin m) → ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) {G : Set ((Fin n × Fin m) → ℝ)} (hG : Convex ℝ G)
    {z₁ z₂ : (Fin n × Fin m) → ℝ} (hz₁ : z₁ ∈ G) (hz₂ : z₂ ∈ G)
    (hmin₁ : ∀ z ∈ G, quadraticallySmoothedLP c ζ z₁ ≤ quadraticallySmoothedLP c ζ z)
    (hmin₂ : ∀ z ∈ G, quadraticallySmoothedLP c ζ z₂ ≤ quadraticallySmoothedLP c ζ z) :
    z₁ = z₂ := by
  by_contra hne
  have hmid_mem : ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) ∈ G :=
    hG hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
  have hdiff_pos : 0 < ∑ i : Fin n, ∑ j : Fin m, (z₁ (i, j) - z₂ (i, j)) ^ 2 := by
    obtain ⟨p, hp⟩ : ∃ p : Fin n × Fin m, z₁ p ≠ z₂ p := by
      by_contra! hall; exact hne (funext hall)
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      ⟨p.1, Finset.mem_univ p.1, Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
        ⟨p.2, Finset.mem_univ p.2, sq_pos_of_ne_zero (sub_ne_zero.mpr hp)⟩⟩
  have hid : quadraticallySmoothedLP c ζ ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) =
      (quadraticallySmoothedLP c ζ z₁ + quadraticallySmoothedLP c ζ z₂) / 2 -
        (ζ / 4) * ∑ i : Fin n, ∑ j : Fin m, (z₁ (i, j) - z₂ (i, j)) ^ 2 := by
    have hQuad : ∀ z : (Fin n × Fin m) → ℝ, quadraticallySmoothedLP c ζ z =
        ∑ i : Fin n, ∑ j : Fin m, (c (i, j) * z (i, j) + ζ * (z (i, j)) ^ 2) := fun z ↦ by
      rw [quadraticallySmoothedLP_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hQuad, hQuad, hQuad, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  linarith [hid, hmin₁ _ hmid_mem, hmin₂ _ hmid_mem,
    mul_pos (div_pos hζ (by norm_num : (0 : ℝ) < 4)) hdiff_pos]

/-- Under the signed latent-factor coupling $D_i = l_i + \mu_i + \eta_i$ and
$T_{i,j} = \mu_{i,j} + \rho l_i + \varepsilon_{i,j}$ with zero-mean pairwise independent $L^2$
factors $(l_i, \eta_i, \varepsilon_{i,j})$, the covariance equals $\rho \, \mathbb{E}[l_i^2]$. -/
theorem latentFactorCovariance_signed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l η ε : Ω → ℝ}
    (hl : MemLp l 2 P) (hη : MemLp η 2 P) (hε : MemLp ε 2 P)
    (hl_mean : (∫ ω, l ω ∂P) = 0) (hη_mean : (∫ ω, η ω ∂P) = 0) (hε_mean : (∫ ω, ε ω ∂P) = 0)
    (hlη : IndepFun l η P) (hlε : IndepFun l ε P) (hηε : IndepFun η ε P) (ρ μ_i μ_ij : ℝ) :
    let D : Ω → ℝ := fun ω ↦ l ω + μ_i + η ω; let T : Ω → ℝ := fun ω ↦ μ_ij + ρ * l ω + ε ω
    (∫ ω, D ω ∂P) = μ_i ∧ (∫ ω, T ω ∂P) = μ_ij ∧
      covariance D T P = (∫ ω, D ω * T ω ∂P) - μ_i * μ_ij ∧
      covariance D T P = ρ * ∫ ω, l ω ^ 2 ∂P := by
  intro D T
  have hl_int : Integrable l P := hl.integrable one_le_two
  have hη_int : Integrable η P := hη.integrable one_le_two
  have hε_int : Integrable ε P := hε.integrable one_le_two
  have hD_mean : (∫ ω, D ω ∂P) = μ_i := by
    rw [show D = fun ω ↦ (l ω + μ_i) + η ω from rfl,
      integral_add (f := fun ω ↦ l ω + μ_i) (g := η) (hl_int.add (integrable_const _)) hη_int,
      integral_add (f := l) (g := fun _ ↦ μ_i) hl_int (integrable_const _),
      integral_const, hl_mean, hη_mean]; simp
  have hT_mean : (∫ ω, T ω ∂P) = μ_ij := by
    rw [show T = fun ω ↦ (μ_ij + ρ * l ω) + ε ω from rfl,
      integral_add (f := fun ω ↦ μ_ij + ρ * l ω) (g := ε)
        ((integrable_const _).add (hl_int.const_mul _)) hε_int,
      integral_add (f := fun _ ↦ μ_ij) (g := fun ω ↦ ρ * l ω)
        (integrable_const _) (hl_int.const_mul _),
      integral_const_mul, integral_const, hl_mean, hε_mean]; simp
  have hD_lp : MemLp D 2 P := (hl.add (memLp_const μ_i)).add hη
  have hT_lp : MemLp T 2 P := ((memLp_const μ_ij).add (hl.const_mul ρ)).add hε
  have hCovSub : covariance D T P = (∫ ω, D ω * T ω ∂P) - μ_i * μ_ij := by
    rw [covariance_eq_sub hD_lp hT_lp, ← hD_mean, ← hT_mean]; rfl
  have hCovVal : covariance D T P = ρ * ∫ ω, l ω ^ 2 ∂P := by
    have hD_eq : D = fun ω ↦ μ_i + (l + η) ω := funext fun ω ↦ by dsimp [D]; ring
    have hT_eq : T = fun ω ↦ μ_ij + (ρ • l + ε) ω := funext fun ω ↦ by dsimp [T]; ring
    rw [hD_eq, hT_eq, covariance_const_add_left (hl_int.add hη_int),
      covariance_const_add_right (((hl.const_smul ρ).integrable one_le_two).add hε_int),
      covariance_add_left hl hη ((hl.const_smul ρ).add hε),
      covariance_add_right hl (hl.const_smul ρ) hε, covariance_add_right hη (hl.const_smul ρ) hε,
      covariance_smul_right, covariance_smul_right, hlε.covariance_eq_zero hl hε,
      hlη.symm.covariance_eq_zero hη hl, hηε.covariance_eq_zero hη hε]
    have hll : covariance l l P = ∫ ω, l ω ^ 2 ∂P := by
      rw [covariance_eq_sub hl hl, hl_mean, mul_zero, sub_zero]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [sq])
    rw [hll]; ring
  exact ⟨hD_mean, hT_mean, hCovSub, hCovVal⟩

private lemma map_prod3_coords {μ₁ μ₂ μ₃ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    (μ₁.prod (μ₂.prod μ₃)).map Prod.fst = μ₁ ∧
      (μ₁.prod (μ₂.prod μ₃)).map Prod.snd = μ₂.prod μ₃ ∧
      (μ₁.prod (μ₂.prod μ₃)).map (fun ω ↦ ω.2.1) = μ₂ ∧
      (μ₁.prod (μ₂.prod μ₃)).map (fun ω ↦ ω.2.2) = μ₃ := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [show (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd]; simp
  · rw [show (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd]; simp

private lemma indepFun_snd_fst_snd_snd {μ₁ μ₂ μ₃ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    IndepFun (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.1) (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.2)
      (μ₁.prod (μ₂.prod μ₃)) := by
  obtain ⟨_, hSnd, h1, h2⟩ := map_prod3_coords (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃)
  refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).2 ?_
  rw [h1, h2]; exact hSnd

private lemma memLp_prod3_gaussian (v_l v_d v_t : ℝ≥0) :
    let P := (gaussianReal 0 v_l).prod ((gaussianReal 0 v_d).prod (gaussianReal 0 v_t))
    MemLp (fun ω : ℝ × (ℝ × ℝ) ↦ ω.1) 2 P ∧ MemLp (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.1) 2 P ∧
      MemLp (fun ω : ℝ × (ℝ × ℝ) ↦ ω.2.2) 2 P :=
  ⟨(memLp_id_gaussianReal' 2 (by simp)).comp_fst _,
    ((memLp_id_gaussianReal' 2 (by simp)).comp_fst _).comp_snd _,
    ((memLp_id_gaussianReal' 2 (by simp)).comp_snd _).comp_snd _⟩

/-- Realization of the signed latent-factor model on the three-factor product Gaussian measure
`P := (gaussianReal 0 v_l).prod ((gaussianReal 0 v_d).prod (gaussianReal 0 v_t))`, proving
`covariance D T P = ρ * (v_l : ℝ)`. -/
theorem gaussianLatentFactor_covariance_signed (v_l v_d v_t : ℝ≥0) (ρ μ_i μ_ij : ℝ) :
    let P : Measure (ℝ × (ℝ × ℝ)) :=
      (gaussianReal 0 v_l).prod ((gaussianReal 0 v_d).prod (gaussianReal 0 v_t))
    let D : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.1 + μ_i + ω.2.1
    let T : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ μ_ij + ρ * ω.1 + ω.2.2
    (∫ ω, D ω ∂P) = μ_i ∧ (∫ ω, T ω ∂P) = μ_ij ∧ covariance D T P = ρ * (v_l : ℝ) := by
  intro P D T
  obtain ⟨hFst, _, hMap₂, hMap₃⟩ := map_prod3_coords (μ₁ := gaussianReal 0 v_l)
    (μ₂ := gaussianReal 0 v_d) (μ₃ := gaussianReal 0 v_t)
  obtain ⟨hl, hη, hε⟩ := memLp_prod3_gaussian v_l v_d v_t
  have hZero {v : ℝ≥0} {π : ℝ × (ℝ × ℝ) → ℝ} (hπ : AEMeasurable π P)
      (hM : P.map π = gaussianReal 0 v) : (∫ ω, π ω ∂P) = 0 := by
    rw [← integral_map hπ measurable_id'.aestronglyMeasurable, hM, integral_id_gaussianReal]
  have hl2 : (∫ ω, ω.1 ^ 2 ∂P) = (v_l : ℝ) := by
    have hVar := variance_fun_id_gaussianReal (μ := 0) (v := v_l)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hVar
    rw [← integral_map measurable_fst.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable, hFst]
    simpa using hVar
  obtain ⟨hDm, hTm, _, hCov⟩ := latentFactorCovariance_signed hl hη hε
    (hZero measurable_fst.aemeasurable hFst) (hZero (by fun_prop) hMap₂)
    (hZero (by fun_prop) hMap₃) (indepFun_prod measurable_id measurable_fst)
    (indepFun_prod measurable_id measurable_snd) indepFun_snd_fst_snd_snd ρ μ_i μ_ij
  exact ⟨hDm, hTm, by rw [hCov, hl2]⟩

end FacilityLocationAndLatentFactors

/-! ### 3. Genuine-Carrier Counterexamples for Compiled-Source Discrepancies -/

section SourceErrataCounterexamples

/-- Sign discrepancy counterexample for monotone submodular stochastic minimization: $e / (1 - e)
< 0 < 1 < e / (e - 1)$, and for every $d \ge 2$ the realized two-stage-to-optimum task-loss ratio
on `Optimization.twoStageSubmodularMinLoss` strictly exceeds $e / (1 - e)$. -/
theorem erratum_cor_iii_sign_counterexample :
    Real.exp 1 / (1 - Real.exp 1) < 0 ∧ 1 < Real.exp 1 / (Real.exp 1 - 1) ∧
      ∀ d : ℕ, 2 ≤ d →
        let c : Finset (Fin d) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
        let C : ℝ := 1 - (1 - 1 / (d : ℝ)) ^ d + (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ d
        ∃ μ : PMF (Fin d → Bool),
          IsStochasticOptimal μ (Optimization.twoStageSubmodularMinLoss c C) Set.univ false ∧
            IsStochasticOptimal (Optimization.prodMarginalPMF μ)
              (Optimization.twoStageSubmodularMinLoss c C) Set.univ true ∧
            Real.exp 1 / (1 - Real.exp 1) <
              taskLoss μ (Optimization.twoStageSubmodularMinLoss c C) true /
                taskLoss μ (Optimization.twoStageSubmodularMinLoss c C) false := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hneg : Real.exp 1 / (1 - Real.exp 1) < 0 :=
    div_neg_of_pos_of_neg (Real.exp_pos 1) (by linarith)
  refine ⟨hneg, (one_lt_div (by linarith)).mpr (by linarith), fun d hd ↦ ?_⟩; intro c C
  obtain ⟨_, _, ⟨μ, _, hlt, hfalse, hsurr, htrue, _⟩, _⟩ :=
    Optimization.exists_submodularMin_gap d hd
  refine ⟨μ, ?_, ?_, ?_⟩
  · rw [isStochasticOptimal_iff]; refine ⟨Set.mem_univ _, fun w _ ↦ ?_⟩; cases w
    · exact le_rfl
    · rw [taskLoss_apply, taskLoss_apply]; exact hlt.le
  · rw [isStochasticOptimal_iff]; refine ⟨Set.mem_univ _, fun w _ ↦ ?_⟩; cases w
    · rw [taskLoss_apply, taskLoss_apply]; exact hsurr.le
    · exact le_rfl
  · rw [taskLoss_apply, taskLoss_apply, htrue, hfalse]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1d_pos : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
    have h1d : 1 / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hd_ge2
    have hr_pos : 0 < (1 - 1 / (d : ℝ)) ^ d := pow_pos (by linarith) d
    have h1 : 0 < 1 - (1 - 1 / (d : ℝ)) ^ d :=
      sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith) (by omega))
    have hC_pos : 0 < C := by dsimp only [C]; linarith [mul_pos h1d_pos hr_pos]
    linarith [one_div_pos.mpr hC_pos]

/-- Discontinuous-kernel counterexample for elementwise bivariate end-to-end optimality: for
$\gamma(u) = 1$ if $u = (0, 0)$ else $4$ in dimension $d = 2$, decision $0$ achieves optimal
stochastic loss $10$, is not end-to-end optimal, and every deterministic prediction `yHat` elicits
a proxy minimizer $z'$ with strictly larger task loss $41 / 4 > 10$. -/
theorem erratum_lemma_linear_e2e_discontinuous_counterexample :
    let γ : ℝ × ℝ → ℝ := fun u ↦ if u = (0, 0) then 1 else 4
    let g : Fin 2 → Fin 3 → ℝ := fun i z ↦ match i, z with
      | 0, 0 => 5 | 1, 0 => 2 | 0, 1 => 9 | 1, 1 => 1 / 2 | 0, 2 => 2 | 1, 2 => 33 / 10
    let obj := elementwiseObjective γ g 0
    let yA : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 0, fun _ ↦ 0)
    let yB : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
      (fun i ↦ if i = 0 then 0 else 1, fun i ↦ if i = 0 then 0 else 1)
    let μ : PMF ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      (Optimization.bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map
        (fun b : Bool ↦ if b then yA else yB)
    taskLoss μ obj 0 = 10 ∧ IsStochasticOptimal μ obj Set.univ 0 ∧
      IsEndToEndOptimal μ obj Set.univ 1 ∧ ¬ IsEndToEndOptimal μ obj Set.univ 0 ∧
      ∀ (yHat : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (z' : Fin 3), IsTwoStageOptimal obj yHat Set.univ z' →
        taskLoss μ obj z' = 41 / 4 ∧ taskLoss μ obj 0 < taskLoss μ obj z' := by
  intro γ g obj yA yB μ
  have hLoss : ∀ z : Fin 3, taskLoss μ obj z = if z = 0 then 10 else 41 / 4 := fun z ↦ by
    rw [taskLoss_apply, Optimization.stochasticLoss_apply,
      Optimization.pmfExpect_map_of_finite_support (Set.toFinite _),
      Optimization.pmfExpect_eq_sum, Fintype.sum_bool,
      Optimization.bernoulliPMF_apply, Optimization.bernoulliPMF_apply]
    fin_cases z <;> norm_num [obj, elementwiseObjective_apply, Fin.sum_univ_two, γ, g, yA, yB]
  have hNotZero : ∀ yHat : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      ¬ IsTwoStageOptimal obj yHat Set.univ 0 := fun yHat h0 ↦ by
    have h01 := (isTwoStageOptimal_iff.1 h0).2 1 (Set.mem_univ 1)
    have h02 := (isTwoStageOptimal_iff.1 h0).2 2 (Set.mem_univ 2)
    simp only [obj, elementwiseObjective_apply, Fin.sum_univ_two, γ, g] at h01 h02
    by_cases hc0 : (yHat.1 0, yHat.2 0) = (0, 0) <;>
      by_cases hc1 : (yHat.1 1, yHat.2 1) = (0, 0) <;>
      simp only [hc0, hc1, ↓reduceIte] at h01 h02 <;> linarith
  have hProxyLoss : ∀ (yHat : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (z' : Fin 3),
      IsTwoStageOptimal obj yHat Set.univ z' →
      taskLoss μ obj z' = 41 / 4 ∧ taskLoss μ obj 0 < taskLoss μ obj z' := fun yHat z' hz' ↦ by
    have hne0 : z' ≠ 0 := fun hEq ↦ hNotZero yHat (hEq ▸ hz')
    rw [hLoss z', hLoss 0]; simp only [hne0, ↓reduceIte]; norm_num
  have hProxy1 : IsTwoStageOptimal obj yB Set.univ 1 := by
    rw [isTwoStageOptimal_iff]; refine ⟨Set.mem_univ _, fun w _ ↦ ?_⟩
    fin_cases w <;> norm_num [obj, elementwiseObjective_apply, Fin.sum_univ_two, γ, g, yB]
  refine ⟨by rw [hLoss 0]; simp, ?_, ?_, ?_, hProxyLoss⟩
  · rw [isStochasticOptimal_iff]; refine ⟨Set.mem_univ _, fun w _ ↦ ?_⟩; rw [hLoss 0, hLoss w]
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]; norm_num
  · rw [isEndToEndOptimal_iff]; refine ⟨Set.mem_univ 1, ⟨yB, hProxy1⟩, fun y' z' _ hz' ↦ ?_⟩
    rw [hLoss 1, (hProxyLoss y' z' hz').1]; norm_num
  · intro hE2E; obtain ⟨_, ⟨yHat, hyHat⟩, _⟩ := isEndToEndOptimal_iff.1 hE2E
    exact hNotZero yHat hyHat

/-- Gaussian latent-factor absolute-value discrepancy counterexample: on the product Gaussian
probability space `P := (gaussianReal 0 ⟨(ρ * σ_li) ^ 2, _⟩).prod ((gaussianReal 0 v_d).prod
(gaussianReal 0 v_t))`, $T_{\mathrm{abs}}(\omega) = \mu_{i,j} + |\omega_1| + \omega_{2,2}$ yields
$\mathrm{Cov}(D, T_{\mathrm{abs}}) = 0$ for every $\rho$, whereas $T_{\mathrm{signed}}(\omega) =
\mu_{i,j} + \omega_1 + \omega_{2,2}$ yields $\mathrm{Cov}(D, T_{\mathrm{signed}}) = (\rho
\sigma_{li})^2$. -/
theorem erratum_latent_factor_abs_gaussian_counterexample
    (ρ σ_li μ_i μ_ij : ℝ) (v_d v_t : ℝ≥0) :
    let v_l : ℝ≥0 := ⟨(ρ * σ_li) ^ 2, sq_nonneg _⟩
    let P : Measure (ℝ × (ℝ × ℝ)) :=
      (gaussianReal 0 v_l).prod ((gaussianReal 0 v_d).prod (gaussianReal 0 v_t))
    let D : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.1 + μ_i + ω.2.1
    let T_abs : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ μ_ij + |ω.1| + ω.2.2
    let T_signed : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ μ_ij + ω.1 + ω.2.2
    covariance D T_abs P = 0 ∧ covariance D T_signed P = (ρ * σ_li) ^ 2 := by
  intro v_l P D T_abs T_signed
  let μ₁ := gaussianReal 0 v_l; let μ₂ := gaussianReal 0 v_d; let μ₃ := gaussianReal 0 v_t
  obtain ⟨hl, hη, hε⟩ := memLp_prod3_gaussian v_l v_d v_t
  have hl_abs : MemLp (fun ω : ℝ × (ℝ × ℝ) ↦ |ω.1|) 2 P := by
    simpa only [Real.norm_eq_abs] using hl.norm
  refine ⟨?_, ?_⟩
  · have hD_eq : D = fun ω ↦ μ_i + ((fun q : ℝ × (ℝ × ℝ) ↦ q.1) +
        (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1)) ω := funext fun ω ↦ by dsimp [D]; ring
    have hT_eq : T_abs = fun ω ↦ μ_ij + ((fun q : ℝ × (ℝ × ℝ) ↦ |q.1|) +
        (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2)) ω := funext fun ω ↦ by dsimp [T_abs]; ring
    have hc1 : covariance (fun q : ℝ × (ℝ × ℝ) ↦ q.1) (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) P = 0 :=
      (indepFun_prod (μ := μ₁) (ν := μ₂.prod μ₃) measurable_id
        measurable_snd).covariance_eq_zero hl hε
    have hc2 : covariance (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) (fun q : ℝ × (ℝ × ℝ) ↦ |q.1|) P = 0 :=
      (indepFun_prod (μ := μ₁) (ν := μ₂.prod μ₃) continuous_abs.measurable
        measurable_fst).symm.covariance_eq_zero hη hl_abs
    have hc3 : covariance (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) P = 0 :=
      indepFun_snd_fst_snd_snd.covariance_eq_zero hη hε
    rw [hD_eq, hT_eq,
      covariance_const_add_left ((hl.integrable one_le_two).add (hη.integrable one_le_two)),
      covariance_const_add_right ((hl_abs.integrable one_le_two).add (hε.integrable one_le_two)),
      covariance_add_left hl hη (hl_abs.add hε), covariance_add_right hl hl_abs hε,
      covariance_add_right hη hl_abs hε, hc1, hc2, hc3]
    have hFst : P.map Prod.fst = μ₁ := (map_prod3_coords (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃)).1
    have hMapCov : covariance (fun q : ℝ × (ℝ × ℝ) ↦ q.1) (fun q : ℝ × (ℝ × ℝ) ↦ |q.1|) P =
        covariance (fun x : ℝ ↦ x) (fun x : ℝ ↦ |x|) μ₁ := by
      have h := covariance_map_fun (μ := P) (Z := Prod.fst) (X := fun x : ℝ ↦ x)
        (Y := fun x : ℝ ↦ |x|) (by rw [hFst]; exact measurable_id'.aestronglyMeasurable)
        (by rw [hFst]; exact continuous_abs.measurable.aestronglyMeasurable)
        measurable_fst.aemeasurable
      rw [hFst] at h; exact h.symm
    have hIdLp : MemLp (fun x : ℝ ↦ x) 2 μ₁ := memLp_id_gaussianReal' 2 (by simp)
    have hAbsLp : MemLp (fun x : ℝ ↦ |x|) 2 μ₁ := by
      simpa only [Real.norm_eq_abs] using hIdLp.norm
    have hOddZero : (∫ x : ℝ, x * |x| ∂μ₁) = 0 := by
      have hNegMap : μ₁.map (fun x : ℝ ↦ -x) = μ₁ := by
        simpa [μ₁] using gaussianReal_map_neg (μ := 0) (v := v_l)
      have hEq : (∫ x : ℝ, x * |x| ∂μ₁) = -(∫ x : ℝ, x * |x| ∂μ₁) := by
        calc (∫ x : ℝ, x * |x| ∂μ₁)
          _ = ∫ x : ℝ, x * |x| ∂(μ₁.map (fun y ↦ -y)) := by rw [hNegMap]
          _ = ∫ y : ℝ, (-y) * |-y| ∂μ₁ := by
            rw [integral_map (f := fun x : ℝ ↦ x * |x|) continuous_neg.measurable.aemeasurable
              (continuous_id.mul continuous_abs).aestronglyMeasurable]
          _ = ∫ y : ℝ, -(y * |y|) ∂μ₁ := by simp only [abs_neg, neg_mul]
          _ = -(∫ y : ℝ, y * |y| ∂μ₁) := integral_neg _
      linarith
    rw [hMapCov, covariance_eq_sub hIdLp hAbsLp]
    have hMeanZero := integral_id_gaussianReal (μ := 0) (v := v_l)
    change (∫ x : ℝ, x * |x| ∂μ₁) - (∫ x : ℝ, x ∂μ₁) * (∫ x : ℝ, |x| ∂μ₁) + 0 + (0 + 0) = 0
    rw [hOddZero, hMeanZero]; ring
  · have hSigned := (gaussianLatentFactor_covariance_signed v_l v_d v_t 1 μ_i μ_ij).2.2
    have hT_one : (fun ω : ℝ × (ℝ × ℝ) ↦ μ_ij + 1 * ω.1 + ω.2.2) = T_signed :=
      funext fun ω ↦ by dsimp [T_signed]; ring
    rw [hT_one, one_mul] at hSigned; exact hSigned

end SourceErrataCounterexamples

end Papers.arxiv_2106_10349
