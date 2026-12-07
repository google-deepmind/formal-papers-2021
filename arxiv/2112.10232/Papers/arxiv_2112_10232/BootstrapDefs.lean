module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Direct and
   approximately valid probabilistic inference on a class of statistical functionals",
   arXiv:2112.10232 (v2), https://arxiv.org/abs/2112.10232, DOI:
   https://doi.org/10.1016/j.ijar.2022.09.011. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Multinomial.Basic
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Resampling.Bootstrap
public import Papers.arxiv_2112_10232.Defs

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Multinomial and Monte Carlo Bootstrap Generalized IM: Definitions and Resampling Equivalence

This module formalizes the multinomial and Monte Carlo bootstrap generalized inferential model (IM)
operators of Sections 3.3 and 3.4 of `arXiv:2112.10232v2` under standard Lean axioms, together with
the exact equivalence between Kosorok's multinomial weight formulation and Efron's uniform
resampling with replacement, finite-sum and tail-probability representations of the bootstrap
contour and CDF, measurability lemmas, marginal bootstrap IM operators, and Kolmogorov consistency:

1. **Multinomial bootstrap law and weighted criteria**: `multinomialBootLaw`, `bootRisk`,
   `bootPsi`, `bootOuterCov`, `bootMDiscrepancy`, and `bootZDiscrepancy`, plus exact pushforward
   and sample-average identities connecting `ProbabilityTheory.resampleCount` under
   `uniformOn Set.univ` on `Fin n → Fin n` to `multinomialBootLaw n`.
2. **Bootstrap possibility contour, measurability, and capacities**: `bootPivotLaw`,
   `bootPivotCdf`, `bootContour`, `bootContour_eq_measureReal_gt`, finite-index-resampling
   sum representations, sample measurability `measurable_bootContour` and
   `measurable_bootPivotCdf_apply`, `bootUpperProb`, `bootLowerProb`, and extension-principle
   marginals (`marginalBootContour`, `marginalBootUpperProb`, `marginalBootLowerProb`).
3. **Monte Carlo contour, grid approximation, and Kolmogorov consistency**: `mcBootContour`,
   `marginalMcBootContour`, `gridMaxContour`, `gridMaxContour_le_possibilityMeasure`,
   `gridMaxContour_eq_of_subset`, and `IsBootstrapConsistent`.

## Main declarations

- `Papers.arxiv_2112_10232.multinomialBootLaw`,
  `Papers.arxiv_2112_10232.map_resampleCount_uniformOn_eq_multinomialBootLaw`
- `Papers.arxiv_2112_10232.bootRisk`, `Papers.arxiv_2112_10232.bootPsi`,
  `Papers.arxiv_2112_10232.bootOuterCov`, `Papers.arxiv_2112_10232.bootMDiscrepancy`,
  `Papers.arxiv_2112_10232.bootZDiscrepancy`
- `Papers.arxiv_2112_10232.bootPivotLaw`, `Papers.arxiv_2112_10232.bootPivotCdf`,
  `Papers.arxiv_2112_10232.bootContour`,
  `Papers.arxiv_2112_10232.bootContour_eq_measureReal_gt`,
  `Papers.arxiv_2112_10232.measurable_bootContour`,
  `Papers.arxiv_2112_10232.bootUpperProb`, `Papers.arxiv_2112_10232.bootLowerProb`
- `Papers.arxiv_2112_10232.mcBootContour`, `Papers.arxiv_2112_10232.gridMaxContour`,
  `Papers.arxiv_2112_10232.IsBootstrapConsistent`

## Source correspondence

- `Revision1.tex` `\label{SS:gim.real}`, `\label{eq:T.rule}`, `\label{eq:plausboot}`,
  `\label{eq:gim.out}`, `\label{eq:MCplaus}`, `\label{algo:conformal}` (L355–431) —
  `multinomialBootLaw`, `map_resampleCount_uniformOn_eq_multinomialBootLaw`, `bootRisk`,
  `bootRisk_resampleCount`, `bootPsi`, `bootPsi_resampleCount`, `bootOuterCov`,
  `bootOuterCov_resampleCount`, `bootMDiscrepancy`, `bootZDiscrepancy`, `bootPivotLaw`,
  `bootPivotCdf`, `bootContour`, `bootContour_eq_measureReal_gt`, `bootUpperProb`,
  `bootLowerProb`, `marginalBootContour`, `marginalBootUpperProb`, `marginalBootLowerProb`,
  `mcBootContour`, `marginalMcBootContour`, `gridMaxContour`,
  `gridMaxContour_le_possibilityMeasure`, `gridMaxContour_eq_of_subset`
- `Revision1.tex` `\label{SS:asymptotic}`, `\label{eq:boot.consistent}` (L444–449) —
  `IsBootstrapConsistent`
-/

public section

namespace Papers.arxiv_2112_10232

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

/-- Multinomial bootstrap weight distribution $P_{\mathrm{boot}} = \mathsf{Mult}_n(n^{-1} 1_n)$ on
count vectors $\xi : \mathrm{Fin}\, n \to \mathbb{N}$ for $n \ge 1$. -/
noncomputable def multinomialBootLaw (n : ℕ) [NeZero n] : Measure (Fin n → ℕ) :=
  TauCeti.Probability.multinomialMeasure n (ProbabilityTheory.uniformStdSimplex (Fin n))

lemma multinomialBootLaw_def (n : ℕ) [NeZero n] :
    multinomialBootLaw n =
      TauCeti.Probability.multinomialMeasure n
        (ProbabilityTheory.uniformStdSimplex (Fin n)) := by rfl

/-- `multinomialBootLaw n` is unconditionally a probability measure on `Fin n → ℕ`. -/
instance instIsProbabilityMeasureMultinomialBootLaw (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (multinomialBootLaw n) := by
  rw [multinomialBootLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n
    (ProbabilityTheory.uniformStdSimplex (Fin n))

/-- Pushing forward uniform index resampling with replacement `uniformOn Set.univ` on
`Fin n → Fin n` along `ProbabilityTheory.resampleCount` yields `multinomialBootLaw n`. -/
theorem map_resampleCount_uniformOn_eq_multinomialBootLaw (n : ℕ) [NeZero n] :
    (uniformOn (Set.univ : Set (Fin n → Fin n))).map resampleCount = multinomialBootLaw n := by
  rw [multinomialBootLaw_def]
  simpa [Fintype.card_fin] using
    (ProbabilityTheory.map_resampleCount_uniformOn (ι := Fin n) (κ := Fin n))

/-- Multinomial-weighted bootstrap empirical risk $R_{z^n}^\xi(\vartheta) = \frac{1}{n} \sum_{i=1}^n
\xi_i \ell_\vartheta(z_i)$. -/
noncomputable def bootRisk {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (z : Fin n → Z) (ξ : Fin n → ℕ) (ϑ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (ξ i : ℝ) * ℓ ϑ (z i)

lemma bootRisk_def {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (z : Fin n → Z) (ξ : Fin n → ℕ) :
    bootRisk ℓ z ξ = fun ϑ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (ξ i : ℝ) * ℓ ϑ (z i) := by rfl

@[simp, grind =] lemma bootRisk_apply {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (z : Fin n → Z) (ξ : Fin n → ℕ) (ϑ : Θ) :
    bootRisk ℓ z ξ ϑ = (n : ℝ)⁻¹ * ∑ i : Fin n, (ξ i : ℝ) * ℓ ϑ (z i) := by rfl

/-- Evaluating `bootRisk` on `resampleCount k` recovers the empirical risk of the resampled dataset
`z ∘ k`. -/
theorem bootRisk_resampleCount {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (z : Fin n → Z) (k : Fin n → Fin n) (ϑ : Θ) :
    bootRisk ℓ z (resampleCount k) ϑ = empiricalRisk ℓ (z ∘ k) ϑ := by
  have h := ProbabilityTheory.inv_card_smul_sum_comp_eq_sum_bootstrapWeight_smul k
    (fun j : Fin n ↦ ℓ ϑ (z j))
  simp only [Fintype.card_fin, smul_eq_mul, ProbabilityTheory.bootstrapWeight_def] at h
  rw [bootRisk_apply, empiricalRisk_apply]
  simp only [Function.comp_apply]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Multinomial-weighted bootstrap estimating map $\Psi_{z^n}^\xi(\vartheta) = \frac{1}{n}
\sum_{i=1}^n \xi_i \psi_\vartheta(z_i)$. -/
noncomputable def bootPsi {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) (ξ : Fin n → ℕ) (ϑ : Θ) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (ξ i : ℝ) • ψ ϑ (z i)

lemma bootPsi_def {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) (ξ : Fin n → ℕ) :
    bootPsi ψ z ξ = fun ϑ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (ξ i : ℝ) • ψ ϑ (z i) := by rfl

@[simp, grind =] lemma bootPsi_apply {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) (ξ : Fin n → ℕ) (ϑ : Θ) :
    bootPsi ψ z ξ ϑ = (n : ℝ)⁻¹ • ∑ i : Fin n, (ξ i : ℝ) • ψ ϑ (z i) := by rfl

/-- Evaluating `bootPsi` on `resampleCount k` recovers the empirical estimating map of the resampled
dataset `z ∘ k`. -/
theorem bootPsi_resampleCount {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) (k : Fin n → Fin n) (ϑ : Θ) :
    bootPsi ψ z (resampleCount k) ϑ = empiricalPsi ψ (z ∘ k) ϑ := by
  have h := ProbabilityTheory.inv_card_smul_sum_comp_eq_sum_bootstrapWeight_smul k
    (fun j : Fin n ↦ ψ ϑ (z j))
  simp only [Fintype.card_fin, ProbabilityTheory.bootstrapWeight_def] at h
  rw [bootPsi_apply, empiricalPsi_apply]
  simp only [Function.comp_apply]
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul]

/-- Multinomial-weighted bootstrap outer-product covariance matrix $S_{z^n}^\xi(\vartheta) =
\frac{1}{n} \sum_{i=1}^n \xi_i \psi_\vartheta(z_i) \psi_\vartheta(z_i)^\top$. -/
noncomputable def bootOuterCov {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) (ξ : Fin n → ℕ) (ϑ : Θ) :
    Matrix (Fin q) (Fin q) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (ξ i : ℝ) • Matrix.vecMulVec (ψ ϑ (z i)) (ψ ϑ (z i))

lemma bootOuterCov_def {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) (ξ : Fin n → ℕ) :
    bootOuterCov ψ z ξ = fun ϑ ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, (ξ i : ℝ) • Matrix.vecMulVec (ψ ϑ (z i)) (ψ ϑ (z i)) := by rfl

@[simp, grind =] lemma bootOuterCov_apply {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) (ξ : Fin n → ℕ) (ϑ : Θ) :
    bootOuterCov ψ z ξ ϑ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (ξ i : ℝ) • Matrix.vecMulVec (ψ ϑ (z i)) (ψ ϑ (z i)) := by rfl

/-- Evaluating `bootOuterCov` on `resampleCount k` recovers the empirical outer-product covariance
matrix of the resampled dataset `z ∘ k`. -/
theorem bootOuterCov_resampleCount {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) (k : Fin n → Fin n) (ϑ : Θ) :
    bootOuterCov ψ z (resampleCount k) ϑ = empiricalOuterCov ψ (z ∘ k) ϑ := by
  have h := ProbabilityTheory.inv_card_smul_sum_comp_eq_sum_bootstrapWeight_smul k
    (fun j : Fin n ↦ Matrix.vecMulVec (ψ ϑ (z j)) (ψ ϑ (z j)))
  simp only [Fintype.card_fin, ProbabilityTheory.bootstrapWeight_def] at h
  rw [bootOuterCov_apply, empiricalOuterCov_apply]
  simp only [Function.comp_apply]
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul]

/-- Bootstrap M-estimation discrepancy $T_{z^n}^\xi(\hat\theta_{z^n}) =
R_{z^n}^\xi(\hat\theta_{z^n}) - R_{z^n}^\xi(\hat\theta_{z^n}^\xi)$. -/
noncomputable def bootMDiscrepancy {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (θ_hat : (Fin n → Z) → Θ) (θ_hat_boot : (Fin n → Z) → (Fin n → ℕ) → Θ)
    (z : Fin n → Z) (ξ : Fin n → ℕ) : ℝ :=
  bootRisk ℓ z ξ (θ_hat z) - bootRisk ℓ z ξ (θ_hat_boot z ξ)

lemma bootMDiscrepancy_def {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (θ_hat : (Fin n → Z) → Θ) (θ_hat_boot : (Fin n → Z) → (Fin n → ℕ) → Θ) :
    bootMDiscrepancy ℓ θ_hat θ_hat_boot =
      fun z ξ ↦ bootRisk ℓ z ξ (θ_hat z) - bootRisk ℓ z ξ (θ_hat_boot z ξ) := by rfl

@[simp, grind =] lemma bootMDiscrepancy_apply {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (θ_hat : (Fin n → Z) → Θ) (θ_hat_boot : (Fin n → Z) → (Fin n → ℕ) → Θ)
    (z : Fin n → Z) (ξ : Fin n → ℕ) :
    bootMDiscrepancy ℓ θ_hat θ_hat_boot z ξ =
      bootRisk ℓ z ξ (θ_hat z) - bootRisk ℓ z ξ (θ_hat_boot z ξ) := by rfl

/-- Bootstrap Z-estimation quadratic discrepancy $T_{z^n}^\xi(\hat\theta_{z^n}) =
n\, \Psi_{z^n}^\xi(\hat\theta_{z^n})^\top S_{z^n}^\xi(\hat\theta_{z^n})^{-1}
\Psi_{z^n}^\xi(\hat\theta_{z^n})$. -/
noncomputable def bootZDiscrepancy {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (θ_hat : (Fin n → Z) → Θ) (z : Fin n → Z) (ξ : Fin n → ℕ) : ℝ :=
  (n : ℝ) * dotProduct (bootPsi ψ z ξ (θ_hat z))
    ((bootOuterCov ψ z ξ (θ_hat z))⁻¹ *ᵥ bootPsi ψ z ξ (θ_hat z))

lemma bootZDiscrepancy_def {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (θ_hat : (Fin n → Z) → Θ) :
    bootZDiscrepancy ψ θ_hat = fun z ξ ↦
      (n : ℝ) * dotProduct (bootPsi ψ z ξ (θ_hat z))
        ((bootOuterCov ψ z ξ (θ_hat z))⁻¹ *ᵥ bootPsi ψ z ξ (θ_hat z)) := by rfl

@[simp, grind =] lemma bootZDiscrepancy_apply {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (θ_hat : (Fin n → Z) → Θ) (z : Fin n → Z) (ξ : Fin n → ℕ) :
    bootZDiscrepancy ψ θ_hat z ξ =
      (n : ℝ) * dotProduct (bootPsi ψ z ξ (θ_hat z))
        ((bootOuterCov ψ z ξ (θ_hat z))⁻¹ *ᵥ bootPsi ψ z ξ (θ_hat z)) := by rfl

/-- Bootstrap discrepancy law $(P_{\mathrm{boot}}).\mathrm{map}(\xi \mapsto
T_{z^n}^\xi(\hat\theta_{z^n}))$ for fixed data $z : \mathrm{Fin}\, n \to Z$. -/
noncomputable def bootPivotLaw {Z : Type*} {n : ℕ} [NeZero n]
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) : Measure ℝ :=
  (multinomialBootLaw n).map (T_boot z)

lemma bootPivotLaw_def {Z : Type*} {n : ℕ} [NeZero n]
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) :
    bootPivotLaw T_boot z = (multinomialBootLaw n).map (T_boot z) := by rfl

/-- Because `Fin n → ℕ` is countable with singleton-measurable discrete $\sigma$-algebra,
`bootPivotLaw T_boot z` is unconditionally a probability measure for every sample $z$. -/
instance instIsProbabilityMeasureBootPivotLaw {Z : Type*} {n : ℕ} [NeZero n]
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) :
    IsProbabilityMeasure (bootPivotLaw T_boot z) := by
  rw [bootPivotLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable (T_boot z)).aemeasurable).mpr inferInstance

/-- Bootstrap cumulative distribution function $G_{\mathrm{boot}}(t) =
P_{\mathrm{boot}}\{T_{z^n}^\xi(\hat\theta_{z^n}) \le t\}$ for fixed data $z$. -/
noncomputable def bootPivotCdf {Z : Type*} {n : ℕ} [NeZero n]
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) : StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (bootPivotLaw T_boot z)

lemma bootPivotCdf_def {Z : Type*} {n : ℕ} [NeZero n]
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) :
    bootPivotCdf T_boot z = ProbabilityTheory.cdf (bootPivotLaw T_boot z) := by rfl

/-- Finite resampling-index sum representation of `bootPivotCdf`: since `multinomialBootLaw n` is
the pushforward of `uniformOn Set.univ` on `Fin n → Fin n` along `resampleCount`, `bootPivotCdf`
equals the average over all $n^n$ index resamples $k : \mathrm{Fin}\, n \to \mathrm{Fin}\, n$. -/
theorem bootPivotCdf_eq_uniformOn_measureReal {Z : Type*} {n : ℕ} [NeZero n]
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) (t : ℝ) :
    bootPivotCdf T_boot z t =
      (uniformOn (Set.univ : Set (Fin n → Fin n))).real
        {k : Fin n → Fin n | T_boot z (resampleCount k) ≤ t} := by
  rw [bootPivotCdf_def, cdf_eq_real, bootPivotLaw_def,
    ← map_resampleCount_uniformOn_eq_multinomialBootLaw n,
    Measure.map_map (measurable_of_countable (T_boot z)) (measurable_of_countable resampleCount),
    map_measureReal_apply (measurable_of_countable _) measurableSet_Iic]
  rfl

/-- Exact finite-sum formula for `bootPivotCdf T_boot z t` over `Fin n → Fin n`. -/
theorem bootPivotCdf_eq_sum {Z : Type*} {n : ℕ} [NeZero n]
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) (t : ℝ) :
    bootPivotCdf T_boot z t =
      ((Fintype.card (Fin n → Fin n) : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin n → Fin n, if T_boot z (resampleCount k) ≤ t then (1 : ℝ) else 0 := by
  classical
  rw [bootPivotCdf_eq_uniformOn_measureReal]
  let S : Finset (Fin n → Fin n) := Finset.univ.filter fun k ↦ T_boot z (resampleCount k) ≤ t
  have hset : {k : Fin n → Fin n | T_boot z (resampleCount k) ≤ t} = (S : Set (Fin n → Fin n)) := by
    ext k; simp [S]
  rw [hset, Finset.uniformOn_univ_real_finset, div_eq_inv_mul, Finset.sum_boole]

/-- If $z \mapsto T_{\mathrm{boot}}(z, \xi)$ is measurable for every count vector $\xi$, then
$z \mapsto G_{\mathrm{boot}}(t)$ is measurable for every threshold $t \in \mathbb{R}$. -/
theorem measurable_bootPivotCdf_apply {Z : Type*} [MeasurableSpace Z] {n : ℕ} [NeZero n]
    {T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ}
    (hT_boot : ∀ ξ : Fin n → ℕ, Measurable fun z ↦ T_boot z ξ) (t : ℝ) :
    Measurable fun z : Fin n → Z ↦ bootPivotCdf T_boot z t := by
  have heq : (fun z : Fin n → Z ↦ bootPivotCdf T_boot z t) =
      fun z ↦ ((Fintype.card (Fin n → Fin n) : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin n → Fin n, if T_boot z (resampleCount k) ≤ t then (1 : ℝ) else 0 :=
    funext fun z ↦ bootPivotCdf_eq_sum T_boot z t
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  exact Measurable.ite (measurableSet_le (hT_boot (resampleCount k)) measurable_const)
    measurable_const measurable_const

/-- Bootstrap generalized IM contour $\pi^{\mathrm{boot}}_{z^n}(\vartheta) = 1 -
G_{\mathrm{boot}}(T_{z^n}(\vartheta))$. -/
noncomputable def bootContour {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ϑ : Θ) : ℝ :=
  1 - bootPivotCdf T_boot z (T z ϑ)

lemma bootContour_def {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) :
    bootContour T T_boot = fun z ϑ ↦ 1 - bootPivotCdf T_boot z (T z ϑ) := by rfl

@[simp, grind =] lemma bootContour_apply {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ϑ : Θ) :
    bootContour T T_boot z ϑ = 1 - bootPivotCdf T_boot z (T z ϑ) := by rfl

/-- Tail-probability representation $\pi^{\mathrm{boot}}_{z^n}(\vartheta) =
P_{\mathrm{boot}}\{T_{z^n}^\xi(\hat\theta_{z^n}) > T_{z^n}(\vartheta)\}$ of the bootstrap
contour. -/
theorem bootContour_eq_measureReal_gt {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ϑ : Θ) :
    bootContour T T_boot z ϑ =
      (multinomialBootLaw n).real {ξ : Fin n → ℕ | T z ϑ < T_boot z ξ} := by
  have hm : Measurable (T_boot z) := measurable_of_countable (T_boot z)
  have hcompl : (Set.Iic (T z ϑ))ᶜ = Set.Ioi (T z ϑ) := compl_Iic
  rw [bootContour_apply, bootPivotCdf_def,
    cdf_eq_real (bootPivotLaw T_boot z) (T z ϑ),
    ← probReal_compl_eq_one_sub measurableSet_Iic, hcompl, bootPivotLaw_def,
    map_measureReal_apply hm measurableSet_Ioi]
  rfl

/-- If $z \mapsto T_z(\vartheta)$ and each $z \mapsto T_{\mathrm{boot}}(z, \xi)$ are measurable,
then $z \mapsto \pi^{\mathrm{boot}}_z(\vartheta)$ is measurable on `Fin n → Z`. -/
theorem measurable_bootContour {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ} [NeZero n]
    {T : (Fin n → Z) → Θ → ℝ} {T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ} {ϑ : Θ}
    (hT : Measurable fun z ↦ T z ϑ)
    (hT_boot : ∀ ξ : Fin n → ℕ, Measurable fun z ↦ T_boot z ξ) :
    Measurable fun z : Fin n → Z ↦ bootContour T T_boot z ϑ := by
  have heq : (fun z : Fin n → Z ↦ bootContour T T_boot z ϑ) =
      fun z ↦ 1 - ((Fintype.card (Fin n → Fin n) : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin n → Fin n, if T_boot z (resampleCount k) ≤ T z ϑ then (1 : ℝ) else 0 :=
    funext fun z ↦ by rw [bootContour_apply, bootPivotCdf_eq_sum]
  rw [heq]
  refine measurable_const.sub
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_))
  exact Measurable.ite (measurableSet_le (hT_boot (resampleCount k)) hT)
    measurable_const measurable_const

/-- Every value of `bootContour` lies in $[0, 1]$. -/
theorem bootContour_mem_Icc {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ϑ : Θ) :
    bootContour T T_boot z ϑ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bootContour_apply, bootPivotCdf_def]
  exact ⟨sub_nonneg.mpr (cdf_le_one (bootPivotLaw T_boot z) (T z ϑ)),
    sub_le_self 1 (cdf_nonneg (bootPivotLaw T_boot z) (T z ϑ))⟩

theorem bootContour_nonneg {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ϑ : Θ) :
    0 ≤ bootContour T T_boot z ϑ :=
  (bootContour_mem_Icc T T_boot z ϑ).1

theorem bootContour_le_one {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ϑ : Θ) :
    bootContour T T_boot z ϑ ≤ 1 :=
  (bootContour_mem_Icc T T_boot z ϑ).2

theorem bddAbove_range_bootContour {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) :
    BddAbove (Set.range (bootContour T T_boot z)) :=
  ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact bootContour_le_one T T_boot z ϑ⟩

/-- Bootstrap generalized IM upper probability (possibility measure)
$\overline{\Pi}^{\mathrm{boot}}_{z^n}(A) = \sup_{\vartheta \in A}
\pi^{\mathrm{boot}}_{z^n}(\vartheta)$. -/
noncomputable def bootUpperProb {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (A : Set Θ) : ℝ :=
  possibilityMeasure (bootContour T T_boot z) A

lemma bootUpperProb_def {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) :
    bootUpperProb T T_boot z = possibilityMeasure (bootContour T T_boot z) := by rfl

@[simp, grind =] lemma bootUpperProb_apply {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (A : Set Θ) :
    bootUpperProb T T_boot z A = possibilityMeasure (bootContour T T_boot z) A := by rfl

/-- Bootstrap generalized IM lower probability (conjugate necessity capacity)
$\underline{\Pi}^{\mathrm{boot}}_{z^n}(A) = 1 - \overline{\Pi}^{\mathrm{boot}}_{z^n}(A^c)$. -/
noncomputable def bootLowerProb {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (A : Set Θ) : ℝ :=
  conjugateCapacity (possibilityMeasure (bootContour T T_boot z)) A

lemma bootLowerProb_def {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) :
    bootLowerProb T T_boot z =
      conjugateCapacity (possibilityMeasure (bootContour T T_boot z)) := by rfl

@[simp, grind =] lemma bootLowerProb_apply {Z Θ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (A : Set Θ) :
    bootLowerProb T T_boot z A =
      conjugateCapacity (possibilityMeasure (bootContour T T_boot z)) A := by rfl

/-- Extension-principle marginal bootstrap contour $\pi^{\mathrm{boot},\phi}_{z^n}(\varphi)$ along a
feature map $\phi : \Theta \to \Phi$. -/
noncomputable def marginalBootContour {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (ψ : Φ) : ℝ :=
  marginalContour (bootContour T T_boot z) φ ψ

lemma marginalBootContour_def {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) :
    marginalBootContour T T_boot φ z = marginalContour (bootContour T T_boot z) φ := by rfl

@[simp, grind =] lemma marginalBootContour_apply {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (ψ : Φ) :
    marginalBootContour T T_boot φ z ψ = marginalContour (bootContour T T_boot z) φ ψ := by rfl

/-- Marginal bootstrap upper probability $\overline{\Pi}^{\mathrm{boot},\phi}_{z^n}(C)$ for
assertions $C \subseteq \Phi$. -/
noncomputable def marginalBootUpperProb {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (C : Set Φ) : ℝ :=
  possibilityMeasure (marginalBootContour T T_boot φ z) C

lemma marginalBootUpperProb_def {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) :
    marginalBootUpperProb T T_boot φ z =
      possibilityMeasure (marginalBootContour T T_boot φ z) := by rfl

@[simp, grind =] lemma marginalBootUpperProb_apply {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (C : Set Φ) :
    marginalBootUpperProb T T_boot φ z C =
      possibilityMeasure (marginalBootContour T T_boot φ z) C := by rfl

/-- Marginal bootstrap lower probability $\underline{\Pi}^{\mathrm{boot},\phi}_{z^n}(C)$ for
assertions $C \subseteq \Phi$. -/
noncomputable def marginalBootLowerProb {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (C : Set Φ) : ℝ :=
  conjugateCapacity (possibilityMeasure (marginalBootContour T T_boot φ z)) C

lemma marginalBootLowerProb_def {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) :
    marginalBootLowerProb T T_boot φ z =
      conjugateCapacity (possibilityMeasure (marginalBootContour T T_boot φ z)) := by rfl

@[simp, grind =] lemma marginalBootLowerProb_apply {Z Θ Φ : Type*} {n : ℕ} [NeZero n]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (C : Set Φ) :
    marginalBootLowerProb T T_boot φ z C =
      conjugateCapacity (possibilityMeasure (marginalBootContour T T_boot φ z)) C := by rfl

/-- Monte Carlo bootstrap plausibility contour $\hat\pi^{\mathrm{boot}}_{z^n}(\vartheta) =
\frac{1}{B} \sum_{b=1}^B \mathbf{1}\{T_{z^n}^{\xi_b}(\hat\theta_{z^n}) > T_{z^n}(\vartheta)\}$ from
$B$ multinomial replicates $\xi : \mathrm{Fin}\, B \to \mathrm{Fin}\, n \to \mathbb{N}$. -/
noncomputable def mcBootContour {Z Θ : Type*} {n B : ℕ}
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ξ : Fin B → Fin n → ℕ) (ϑ : Θ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, if T z ϑ < T_boot z (ξ b) then (1 : ℝ) else 0

lemma mcBootContour_def {Z Θ : Type*} {n B : ℕ}
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ξ : Fin B → Fin n → ℕ) :
    mcBootContour T T_boot z ξ =
      fun ϑ ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, if T z ϑ < T_boot z (ξ b) then (1 : ℝ) else 0 := by rfl

@[simp, grind =] lemma mcBootContour_apply {Z Θ : Type*} {n B : ℕ}
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (z : Fin n → Z) (ξ : Fin B → Fin n → ℕ) (ϑ : Θ) :
    mcBootContour T T_boot z ξ ϑ =
      (B : ℝ)⁻¹ * ∑ b : Fin B, if T z ϑ < T_boot z (ξ b) then (1 : ℝ) else 0 := by rfl

/-- Extension-principle marginal Monte Carlo bootstrap contour along $\phi : \Theta \to \Phi$. -/
noncomputable def marginalMcBootContour {Z Θ Φ : Type*} {n B : ℕ}
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (ξ : Fin B → Fin n → ℕ) (ψ : Φ) : ℝ :=
  marginalContour (mcBootContour T T_boot z ξ) φ ψ

lemma marginalMcBootContour_def {Z Θ Φ : Type*} {n B : ℕ}
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (ξ : Fin B → Fin n → ℕ) :
    marginalMcBootContour T T_boot φ z ξ = marginalContour (mcBootContour T T_boot z ξ) φ := by rfl

@[simp, grind =] lemma marginalMcBootContour_apply {Z Θ Φ : Type*} {n B : ℕ}
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (φ : Θ → Φ) (z : Fin n → Z) (ξ : Fin B → Fin n → ℕ) (ψ : Φ) :
    marginalMcBootContour T T_boot φ z ξ ψ =
      marginalContour (mcBootContour T T_boot z ξ) φ ψ := by rfl

/-- Grid-restricted finite possibility evaluation
$\max_{\vartheta \in A \cap \mathrm{grid}} \pi(\vartheta)$ (anchored at $0$ when
$A \cap \mathrm{grid} = \emptyset$) returned by the direct model-free generalized IM algorithm. -/
noncomputable def gridMaxContour {Θ : Type*} (π : Θ → ℝ) (grid : Finset Θ) (A : Set Θ) : ℝ :=
  possibilityMeasure π (A ∩ (grid : Set Θ))

lemma gridMaxContour_def {Θ : Type*} (π : Θ → ℝ) (grid : Finset Θ) :
    gridMaxContour π grid = fun A ↦ possibilityMeasure π (A ∩ (grid : Set Θ)) := by rfl

@[simp, grind =] lemma gridMaxContour_apply {Θ : Type*} (π : Θ → ℝ) (grid : Finset Θ) (A : Set Θ) :
    gridMaxContour π grid A = possibilityMeasure π (A ∩ (grid : Set Θ)) := by rfl

/-- Evaluating a nonnegative bounded-above contour over a finite grid never exceeds the full
possibility measure $\Pi_\pi(A)$. -/
theorem gridMaxContour_le_possibilityMeasure {Θ : Type*} {π : Θ → ℝ}
    (h0 : ∀ ϑ, 0 ≤ π ϑ) (hbdd : BddAbove (Set.range π)) (grid : Finset Θ) (A : Set Θ) :
    gridMaxContour π grid A ≤ possibilityMeasure π A := by
  rw [gridMaxContour_apply]
  exact possibilityMeasure_mono h0 inter_subset_left (bddAbove_image_of_bddAbove_range hbdd A)

/-- When $A$ is supported inside the evaluation grid, `gridMaxContour` equals the exact possibility
measure $\Pi_\pi(A)$. -/
theorem gridMaxContour_eq_of_subset {Θ : Type*} (π : Θ → ℝ) {grid : Finset Θ} {A : Set Θ}
    (hsub : A ⊆ (grid : Set Θ)) :
    gridMaxContour π grid A = possibilityMeasure π A := by
  rw [gridMaxContour_apply, inter_eq_left.mpr hsub]

/-- Uniform Kolmogorov consistency
$\sup_{t \in \mathbb{R}} |G^{(n)}(t) - G_{\mathrm{boot}}^{(n)}(t)| \to 0$ in $P^n$-probability as
$n \to \infty$ (indexed over positive sample sizes $m + 1$ so `multinomialBootLaw (m + 1)` is
defined at every stage). -/
def IsBootstrapConsistent {Z Θ : Type*} [MeasurableSpace Z]
    (P : Measure Z) (T : (m : ℕ) → (Fin (m + 1) → Z) → Θ → ℝ)
    (T_boot : (m : ℕ) → (Fin (m + 1) → Z) → (Fin (m + 1) → ℕ) → ℝ) (θ : Θ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun m : ℕ ↦
      (sampleLaw P (m + 1)).real
        {z : Fin (m + 1) → Z |
          ε ≤ kolmogorovCdfDist (pivotCdf P (T m) θ) (bootPivotCdf (T_boot m) z)})
      atTop (𝓝 0)

lemma isBootstrapConsistent_def {Z Θ : Type*} [MeasurableSpace Z]
    (P : Measure Z) (T : (m : ℕ) → (Fin (m + 1) → Z) → Θ → ℝ)
    (T_boot : (m : ℕ) → (Fin (m + 1) → Z) → (Fin (m + 1) → ℕ) → ℝ) (θ : Θ) :
    IsBootstrapConsistent P T T_boot θ =
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m : ℕ ↦
          (sampleLaw P (m + 1)).real
            {z : Fin (m + 1) → Z |
              ε ≤ kolmogorovCdfDist (pivotCdf P (T m) θ) (bootPivotCdf (T_boot m) z)})
          atTop (𝓝 0)) := by rfl

@[simp, grind =] lemma isBootstrapConsistent_iff {Z Θ : Type*} [MeasurableSpace Z]
    {P : Measure Z} {T : (m : ℕ) → (Fin (m + 1) → Z) → Θ → ℝ}
    {T_boot : (m : ℕ) → (Fin (m + 1) → Z) → (Fin (m + 1) → ℕ) → ℝ} {θ : Θ} :
    IsBootstrapConsistent P T T_boot θ ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun m : ℕ ↦
          (sampleLaw P (m + 1)).real
            {z : Fin (m + 1) → Z |
              ε ≤ kolmogorovCdfDist (pivotCdf P (T m) θ) (bootPivotCdf (T_boot m) z)})
          atTop (𝓝 0) := by rfl

end Papers.arxiv_2112_10232
