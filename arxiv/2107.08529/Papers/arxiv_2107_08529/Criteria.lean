module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Tsao, "Regression model selection via log-likelihood ratio and constrained minimum criterion",
arXiv:2107.08529 (v2), https://arxiv.org/abs/2107.08529. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Statistics.Asymptotic.SalicruTest

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regression Model Selection Criteria and Constrained Minimum Criterion

Formalization of the regression model selection framework, classical information criteria (AIC and
BIC), log-likelihood ratio confidence regions, the Constrained Minimum Criterion (CMC), and finite-
sample selection accuracy metrics from Min Tsao, *Regression model selection via log-likelihood
ratio and constrained minimum criterion* (`arXiv:2107.08529v2`).

## Main declarations

* **Active/inactive predictors and submodel parameter embeddings**:
  * `Papers.arxiv_2107_08529.isActiveVar`, `Papers.arxiv_2107_08529.isInactiveVar`,
    `Papers.arxiv_2107_08529.trueModel`: active ($\beta_i \neq 0$) and inactive ($\beta_i = 0$)
    predictor predicates and the true active subset $M^t \subseteq \{0, \dots, p - 1\}$.
  * `Papers.arxiv_2107_08529.SubmodelIndex`, `Papers.arxiv_2107_08529.card_submodelIndex`:
    submodel parameter index subtype of cardinality $d_M + 1$.
  * `Papers.arxiv_2107_08529.augmentSubmodelVec`,
    `Papers.arxiv_2107_08529.restrictSubmodelVec`, `Papers.arxiv_2107_08529.paramL0Norm`:
    zero-padded submodel embedding, coordinate restriction, and parameter $L_0$ norm
    $\|\beta\|_0$.
* **Information criteria, log-likelihood ratio, and CMC selection**:
  * `Papers.arxiv_2107_08529.regAIC`, `Papers.arxiv_2107_08529.regBIC`,
    `Papers.arxiv_2107_08529.regLogLikelihoodRatio`: AIC, BIC, and log-likelihood ratio
    $\lambda(\beta)$ together with exact pairwise difference identities (`regAIC_sub_regAIC_eq`,
    `regBIC_sub_regBIC_eq`).
  * `Papers.arxiv_2107_08529.cmcConfidenceRegion`, `Papers.arxiv_2107_08529.plausibleModels`:
    level-$\alpha$ chi-squared confidence region $\mathcal{C}_\alpha$ and plausible submodel
    collection, with monotonicity in $\alpha$ (`cmcConfidenceRegion_antitone_alpha`,
    `plausibleModels_antitone_alpha`).
  * `Papers.arxiv_2107_08529.cmcSelectByL0`, `Papers.arxiv_2107_08529.cmcSolutionByL0`,
    `Papers.arxiv_2107_08529.cmcSelectBySize`, `Papers.arxiv_2107_08529.cmcSolutionBySize`:
    constrained minimum selections and solution vectors minimizing $\|\hat{\beta}_M\|_0$ or $|M|$
    subject to $M \in \mathcal{C}_\alpha$ (breaking ties by highest log-likelihood and canonical
    binary encoding), together with full optimality APIs and equivalence
    `Papers.arxiv_2107_08529.cmcSelectByL0_eq_cmcSelectBySize` when unconstrained submodel MLEs
    have nonzero entries.
* **Selection accuracy metrics and non-vacuity benchmark**:
  * `Papers.arxiv_2107_08529.falseActiveRate`, `Papers.arxiv_2107_08529.falseInactiveRate`,
    `Papers.arxiv_2107_08529.overallErrorRate`: false active rate (FAR), false inactive rate
    (FIR), and overall error rate $\mathrm{FIR} + \mathrm{FAR}$, with $[0, 1]$ bounds, zero
    characterizations, and subset monotonicity.
  * `Papers.arxiv_2107_08529.card_cmcSelectBySize_mono_alpha` and
    `Papers.arxiv_2107_08529.criteria_benchmark_three_predictors`.

## Source correspondence

From `main.tex` (`arXiv:2107.08529v2`, Sections 1–3):

* Section 1:
  `isActiveVar`, `isInactiveVar`, `trueModel`, `regAIC`, `regBIC`, `regLogLikelihoodRatio`.
* Section 2:
  `SubmodelIndex`, `augmentSubmodelVec`, `restrictSubmodelVec`, `paramL0Norm`,
  `cmcConfidenceRegion`, `plausibleModels`, `cmcSelectByL0`, `cmcSolutionByL0`,
  `cmcSelectBySize`, `cmcSolutionBySize`, `cmcSelectByL0_eq_cmcSelectBySize`.
* Section 3 (FAR, FIR, overall error rate, and $\alpha$-monotonicity):
  `falseActiveRate`, `falseInactiveRate`, `overallErrorRate`, `card_cmcSelectBySize_mono_alpha`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2107_08529

/-! ### Active/Inactive Predictors, Submodel Embeddings, and Parameter $L_0$ Norm -/

section SubmodelParam

/-- Predictor `i : Fin p` is active in full parameter vector `β : Fin (p + 1) → ℝ` when its
coefficient `β i.succ` is nonzero. -/
@[expose] def isActiveVar {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) : Prop := β i.succ ≠ 0

lemma isActiveVar_def {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) :
    isActiveVar β i = (β i.succ ≠ 0) := rfl

@[simp, grind =] lemma isActiveVar_iff {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) :
    isActiveVar β i ↔ β i.succ ≠ 0 := Iff.rfl

/-- Predictor `i : Fin p` is inactive in full parameter vector `β : Fin (p + 1) → ℝ` when its
coefficient `β i.succ` vanishes. -/
@[expose] def isInactiveVar {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) : Prop := β i.succ = 0

lemma isInactiveVar_def {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) :
    isInactiveVar β i = (β i.succ = 0) := rfl

@[simp, grind =] lemma isInactiveVar_iff {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) :
    isInactiveVar β i ↔ β i.succ = 0 := Iff.rfl

lemma not_isActiveVar_iff_isInactiveVar {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) :
    ¬ isActiveVar β i ↔ isInactiveVar β i := by simp

/-- The true active predictor subset of a parameter vector `β : Fin (p + 1) → ℝ`, collecting
all predictor indices `i : Fin p` with `β i.succ ≠ 0`. -/
@[expose] noncomputable def trueModel {p : ℕ} (β : Fin (p + 1) → ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ β i.succ ≠ 0

lemma trueModel_def {p : ℕ} (β : Fin (p + 1) → ℝ) :
    trueModel β = Finset.univ.filter fun i ↦ β i.succ ≠ 0 := rfl

@[simp, grind =] lemma mem_trueModel {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) :
    i ∈ trueModel β ↔ β i.succ ≠ 0 := by simp [trueModel_def]

lemma notMem_trueModel_iff {p : ℕ} (β : Fin (p + 1) → ℝ) (i : Fin p) :
    i ∉ trueModel β ↔ β i.succ = 0 := by simp

/-- Parameter index subtype for a submodel `M : Finset (Fin p)`, comprising the intercept `0`
and the shifted predictor indices `i.succ` for `i ∈ M`. -/
abbrev SubmodelIndex {p : ℕ} (M : Finset (Fin p)) : Type :=
  {k : Fin (p + 1) // k = 0 ∨ ∃ i ∈ M, k = i.succ}

private def submodelIndexEquiv {p : ℕ} (M : Finset (Fin p)) : SubmodelIndex M ≃ Option M where
  toFun k := Fin.cases (fun _ ↦ none) (fun i hi ↦ some ⟨i, by
    rcases hi with h0 | ⟨j, hj, hij⟩
    · exact absurd h0 (Fin.succ_ne_zero i)
    · exact (Fin.succ_inj.mp hij) ▸ hj⟩) k.1 k.2
  invFun
    | none => ⟨0, Or.inl rfl⟩
    | some ⟨i, hi⟩ => ⟨i.succ, Or.inr ⟨i, hi, rfl⟩⟩
  left_inv k := by rcases k with ⟨k, hk⟩; exact Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) k hk
  right_inv
    | none => rfl
    | some ⟨_, _⟩ => rfl

/-- A submodel `M : Finset (Fin p)` has `M.card + 1` parameters (intercept plus `M.card`
predictors). -/
lemma card_submodelIndex {p : ℕ} (M : Finset (Fin p)) :
    Fintype.card (SubmodelIndex M) = M.card + 1 := by
  rw [Fintype.card_congr (submodelIndexEquiv M), Fintype.card_option, Fintype.card_coe]

/-- Embeds a submodel parameter vector `γ : SubmodelIndex M → ℝ` into `Fin (p + 1) → ℝ`,
preserving the intercept `0`, mapping `i.succ` for `i ∈ M` to `γ ⟨i.succ, ...⟩`, and padding
inactive coordinates `i ∉ M` with `0`. -/
@[expose] def augmentSubmodelVec {p : ℕ} (M : Finset (Fin p)) (γ : SubmodelIndex M → ℝ) :
    Fin (p + 1) → ℝ :=
  Fin.cases (γ ⟨0, Or.inl rfl⟩) fun i ↦
    if hi : i ∈ M then γ ⟨i.succ, Or.inr ⟨i, hi, rfl⟩⟩ else 0

lemma augmentSubmodelVec_def {p : ℕ} (M : Finset (Fin p)) (γ : SubmodelIndex M → ℝ) :
    augmentSubmodelVec M γ =
      Fin.cases (γ ⟨0, Or.inl rfl⟩) fun i ↦
        if hi : i ∈ M then γ ⟨i.succ, Or.inr ⟨i, hi, rfl⟩⟩ else 0 := rfl

@[simp] lemma augmentSubmodelVec_zero {p : ℕ} (M : Finset (Fin p)) (γ : SubmodelIndex M → ℝ) :
    augmentSubmodelVec M γ 0 = γ ⟨0, Or.inl rfl⟩ := rfl

@[simp] lemma augmentSubmodelVec_succ_of_mem {p : ℕ} {M : Finset (Fin p)}
    (γ : SubmodelIndex M → ℝ) {i : Fin p} (hi : i ∈ M) :
    augmentSubmodelVec M γ i.succ = γ ⟨i.succ, Or.inr ⟨i, hi, rfl⟩⟩ := by
  simp [augmentSubmodelVec_def, hi]

@[simp] lemma augmentSubmodelVec_succ_of_notMem {p : ℕ} {M : Finset (Fin p)}
    (γ : SubmodelIndex M → ℝ) {i : Fin p} (hi : i ∉ M) :
    augmentSubmodelVec M γ i.succ = 0 := by simp [augmentSubmodelVec_def, hi]

lemma augmentSubmodelVec_succ {p : ℕ} (M : Finset (Fin p)) (γ : SubmodelIndex M → ℝ) (i : Fin p) :
    augmentSubmodelVec M γ i.succ =
      if hi : i ∈ M then γ ⟨i.succ, Or.inr ⟨i, hi, rfl⟩⟩ else 0 := rfl

@[simp] lemma augmentSubmodelVec_coe {p : ℕ} (M : Finset (Fin p))
    (γ : SubmodelIndex M → ℝ) (k : SubmodelIndex M) : augmentSubmodelVec M γ k.1 = γ k := by
  rcases k with ⟨k, hk⟩
  refine Fin.cases (fun _ ↦ rfl) (fun i hi ↦ ?_) k hk
  have him : i ∈ M := by
    rcases hi with h0 | ⟨j, hj, hij⟩
    · exact absurd h0 (Fin.succ_ne_zero i)
    · exact (Fin.succ_inj.mp hij) ▸ hj
  simp [him]

/-- Restricts a full parameter vector `β : Fin (p + 1) → ℝ` to the submodel index subtype
`SubmodelIndex M`. -/
@[expose] def restrictSubmodelVec {p : ℕ} (M : Finset (Fin p)) (β : Fin (p + 1) → ℝ) :
    SubmodelIndex M → ℝ := fun k ↦ β k.1

lemma restrictSubmodelVec_def {p : ℕ} (M : Finset (Fin p)) (β : Fin (p + 1) → ℝ) :
    restrictSubmodelVec M β = fun k ↦ β k.1 := rfl

@[simp] lemma restrictSubmodelVec_apply {p : ℕ} (M : Finset (Fin p)) (β : Fin (p + 1) → ℝ)
    (k : SubmodelIndex M) : restrictSubmodelVec M β k = β k.1 := rfl

@[simp] lemma restrictSubmodelVec_augmentSubmodelVec {p : ℕ} (M : Finset (Fin p))
    (γ : SubmodelIndex M → ℝ) : restrictSubmodelVec M (augmentSubmodelVec M γ) = γ := by
  ext k; simp

lemma augmentSubmodelVec_injective {p : ℕ} (M : Finset (Fin p)) :
    Function.Injective (augmentSubmodelVec M) :=
  Function.LeftInverse.injective (restrictSubmodelVec_augmentSubmodelVec M)

lemma augmentSubmodelVec_restrictSubmodelVec_of_trueModel_subset {p : ℕ}
    {M : Finset (Fin p)} {β : Fin (p + 1) → ℝ} (hM : trueModel β ⊆ M) :
    augmentSubmodelVec M (restrictSubmodelVec M β) = β := by
  ext k
  refine Fin.cases (by simp) (fun i ↦ ?_) k
  by_cases hi : i ∈ M
  · simp [hi]
  · have hi' : β i.succ = 0 := (notMem_trueModel_iff β i).mp fun h ↦ hi (hM h)
    simp [hi, hi']

@[simp] lemma augmentSubmodelVec_restrictSubmodelVec_trueModel {p : ℕ} (β : Fin (p + 1) → ℝ) :
    augmentSubmodelVec (trueModel β) (restrictSubmodelVec (trueModel β) β) = β :=
  augmentSubmodelVec_restrictSubmodelVec_of_trueModel_subset Subset.rfl

lemma trueModel_augmentSubmodelVec_subset {p : ℕ} (M : Finset (Fin p))
    (γ : SubmodelIndex M → ℝ) : trueModel (augmentSubmodelVec M γ) ⊆ M := by
  intro i hi; rw [mem_trueModel] at hi
  by_contra hiM; exact hi (augmentSubmodelVec_succ_of_notMem γ hiM)

/-- The $L_0$ parameter count $\|\beta\|_0$ of a full parameter vector `β : Fin (p + 1) → ℝ`,
counting the number of nonzero entries among the intercept and `p` predictor coefficients. -/
@[expose] noncomputable def paramL0Norm {p : ℕ} (β : Fin (p + 1) → ℝ) : ℕ :=
  (Finset.univ.filter fun k ↦ β k ≠ 0).card

lemma paramL0Norm_def {p : ℕ} (β : Fin (p + 1) → ℝ) :
    paramL0Norm β = (Finset.univ.filter fun k ↦ β k ≠ 0).card := rfl

@[simp] lemma paramL0Norm_zero {p : ℕ} : paramL0Norm (0 : Fin (p + 1) → ℝ) = 0 := by
  simp [paramL0Norm_def]

private lemma paramL0Norm_augmentSubmodelVec_eq {p : ℕ} (M : Finset (Fin p))
    (γ : SubmodelIndex M → ℝ) :
    paramL0Norm (augmentSubmodelVec M γ) =
      (Finset.univ.filter fun k : SubmodelIndex M ↦ γ k ≠ 0).card := by
  rw [paramL0Norm_def]
  have himg :
      (Finset.univ.filter fun k : SubmodelIndex M ↦ γ k ≠ 0).image Subtype.val =
        Finset.univ.filter fun k : Fin (p + 1) ↦ augmentSubmodelVec M γ k ≠ 0 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hx ↦ Fin.cases (fun h0 ↦ ⟨⟨0, Or.inl rfl⟩, by simpa using h0, rfl⟩)
      (fun i hi ↦ ?_) x hx⟩
    · rintro ⟨k, hk, rfl⟩; simpa using hk
    · by_cases him : i ∈ M
      · exact ⟨⟨i.succ, Or.inr ⟨i, him, rfl⟩⟩, by simpa [him] using hi, rfl⟩
      · exact absurd (augmentSubmodelVec_succ_of_notMem γ him) hi
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

lemma paramL0Norm_augmentSubmodelVec_le {p : ℕ} (M : Finset (Fin p)) (γ : SubmodelIndex M → ℝ) :
    paramL0Norm (augmentSubmodelVec M γ) ≤ M.card + 1 := by
  rw [paramL0Norm_augmentSubmodelVec_eq, ← card_submodelIndex M]; exact Finset.card_filter_le _ _

lemma paramL0Norm_augmentSubmodelVec_eq_iff {p : ℕ} (M : Finset (Fin p))
    (γ : SubmodelIndex M → ℝ) :
    paramL0Norm (augmentSubmodelVec M γ) = M.card + 1 ↔ ∀ k : SubmodelIndex M, γ k ≠ 0 := by
  rw [paramL0Norm_augmentSubmodelVec_eq, ← card_submodelIndex M]
  change (Finset.univ.filter fun k : SubmodelIndex M ↦ γ k ≠ 0).card =
    (Finset.univ : Finset (SubmodelIndex M)).card ↔ _
  rw [Finset.card_filter_eq_iff]; simp

lemma card_add_one_le_paramL0Norm_of_subset {p : ℕ} {M : Finset (Fin p)} {β : Fin (p + 1) → ℝ}
    (h0 : β 0 ≠ 0) (hM : M ⊆ trueModel β) : M.card + 1 ≤ paramL0Norm β := by
  rw [paramL0Norm_def, ← card_submodelIndex M]
  change (Finset.univ : Finset (SubmodelIndex M)).card ≤ _
  have himg : (Finset.univ : Finset (SubmodelIndex M)).image Subtype.val ⊆
      Finset.univ.filter fun k : Fin (p + 1) ↦ β k ≠ 0 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases k.2 with hk0 | ⟨i, hi, hki⟩
    · simpa [hk0] using h0
    · rw [hki]; exact (mem_trueModel β i).mp (hM hi)
  calc
    (Finset.univ : Finset (SubmodelIndex M)).card =
        ((Finset.univ : Finset (SubmodelIndex M)).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Finset.univ.filter fun k : Fin (p + 1) ↦ β k ≠ 0).card := Finset.card_le_card himg

end SubmodelParam

/-! ### AIC, BIC, Log-Likelihood Ratio, and Constrained Minimum Criterion -/

section CriteriaAndCMC

/-- Akaike Information Criterion $\mathrm{AIC}(M) = -2 l(\hat{\beta}_M) + 2 d$ for maximum
log-likelihood `maxLogLik` and `d` active predictor variables. -/
@[expose] def regAIC (maxLogLik : ℝ) (d : ℕ) : ℝ := -2 * maxLogLik + 2 * (d : ℝ)

lemma regAIC_def (maxLogLik : ℝ) (d : ℕ) : regAIC maxLogLik d = -2 * maxLogLik + 2 * (d : ℝ) := rfl

/-- Bayesian Information Criterion $\mathrm{BIC}(M) = -2 l(\hat{\beta}_M) + d \log n$ for
maximum log-likelihood `maxLogLik`, `d` active predictor variables, and sample size `n`. -/
@[expose] noncomputable def regBIC (maxLogLik : ℝ) (d n : ℕ) : ℝ :=
  -2 * maxLogLik + (d : ℝ) * Real.log (n : ℝ)

lemma regBIC_def (maxLogLik : ℝ) (d n : ℕ) :
    regBIC maxLogLik d n = -2 * maxLogLik + (d : ℝ) * Real.log (n : ℝ) := rfl

/-- Maximum log-likelihood ratio statistic
$\lambda(\beta) = -2 \{l(\beta) - l(\hat{\beta})\}$ relative to the full-model maximum
likelihood estimate `fullMLE`. -/
@[expose] def regLogLikelihoodRatio {p : ℕ} (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE β : Fin (p + 1) → ℝ) : ℝ := -2 * (logLik β - logLik fullMLE)

lemma regLogLikelihoodRatio_def {p : ℕ} (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE β : Fin (p + 1) → ℝ) :
    regLogLikelihoodRatio logLik fullMLE β = -2 * (logLik β - logLik fullMLE) := rfl

@[simp] lemma regLogLikelihoodRatio_self {p : ℕ} (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) : regLogLikelihoodRatio logLik fullMLE fullMLE = 0 := by
  simp [regLogLikelihoodRatio_def]

lemma regLogLikelihoodRatio_nonneg {p : ℕ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE β : Fin (p + 1) → ℝ} (h : logLik β ≤ logLik fullMLE) :
    0 ≤ regLogLikelihoodRatio logLik fullMLE β := by rw [regLogLikelihoodRatio_def]; linarith

lemma regLogLikelihoodRatio_antitone {p : ℕ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE β₁ β₂ : Fin (p + 1) → ℝ} (h : logLik β₁ ≤ logLik β₂) :
    regLogLikelihoodRatio logLik fullMLE β₂ ≤ regLogLikelihoodRatio logLik fullMLE β₁ := by
  rw [regLogLikelihoodRatio_def, regLogLikelihoodRatio_def]; linarith

lemma regAIC_sub_regAIC_eq {p : ℕ} (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE β₁ β₂ : Fin (p + 1) → ℝ) (d₁ d₂ : ℕ) :
    regAIC (logLik β₁) d₁ - regAIC (logLik β₂) d₂ =
      regLogLikelihoodRatio logLik fullMLE β₁ - regLogLikelihoodRatio logLik fullMLE β₂ +
        2 * ((d₁ : ℝ) - (d₂ : ℝ)) := by simp only [regAIC_def, regLogLikelihoodRatio_def]; ring

lemma regBIC_sub_regBIC_eq {p : ℕ} (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE β₁ β₂ : Fin (p + 1) → ℝ) (d₁ d₂ n : ℕ) :
    regBIC (logLik β₁) d₁ n - regBIC (logLik β₂) d₂ n =
      regLogLikelihoodRatio logLik fullMLE β₁ - regLogLikelihoodRatio logLik fullMLE β₂ +
        ((d₁ : ℝ) - (d₂ : ℝ)) * Real.log (n : ℝ) := by
  simp only [regBIC_def, regLogLikelihoodRatio_def]; ring

/-- The level-`α` asymptotic confidence region
$\mathcal{C}_\alpha = \{\beta \in \mathbb{R}^{p+1} : \lambda(\beta) \le \chi^2_{1-\alpha, p+1}\}$
induced by the log-likelihood ratio test. -/
@[expose] noncomputable def cmcConfidenceRegion (p : ℕ) (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) : Set (Fin (p + 1) → ℝ) :=
  {β | regLogLikelihoodRatio logLik fullMLE β ≤
    (chiSquaredMeasure (p + 1 : ℕ)).quantile (1 - α)}

lemma cmcConfidenceRegion_def (p : ℕ) (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) :
    cmcConfidenceRegion p α logLik fullMLE =
      {β | regLogLikelihoodRatio logLik fullMLE β ≤
        (chiSquaredMeasure (p + 1 : ℕ)).quantile (1 - α)} := rfl

@[simp, grind =] lemma mem_cmcConfidenceRegion_iff (p : ℕ) (α : ℝ)
    (logLik : (Fin (p + 1) → ℝ) → ℝ) (fullMLE β : Fin (p + 1) → ℝ) :
    β ∈ cmcConfidenceRegion p α logLik fullMLE ↔
      regLogLikelihoodRatio logLik fullMLE β ≤
        (chiSquaredMeasure (p + 1 : ℕ)).quantile (1 - α) := Iff.rfl

lemma cmcConfidenceRegion_eq_chiSquaredAcceptSet (p : ℕ) (α : ℝ)
    (logLik : (Fin (p + 1) → ℝ) → ℝ) (fullMLE : Fin (p + 1) → ℝ) :
    cmcConfidenceRegion p α logLik fullMLE =
      chiSquaredAcceptSet (p + 1 : ℕ) α (regLogLikelihoodRatio logLik fullMLE) := rfl

lemma fullMLE_mem_cmcConfidenceRegion (p : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (logLik : (Fin (p + 1) → ℝ) → ℝ) (fullMLE : Fin (p + 1) → ℝ) :
    fullMLE ∈ cmcConfidenceRegion p α logLik fullMLE := by
  rw [mem_cmcConfidenceRegion_iff, regLogLikelihoodRatio_self]
  exact (chiSquaredMeasure_quantile_pos (Nat.cast_pos.mpr (Nat.succ_pos p))
    (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)).le

lemma mem_cmcConfidenceRegion_of_logLik_le {p : ℕ} {α : ℝ}
    {logLik : (Fin (p + 1) → ℝ) → ℝ} {fullMLE β₁ β₂ : Fin (p + 1) → ℝ}
    (hβ₁ : β₁ ∈ cmcConfidenceRegion p α logLik fullMLE) (hlog : logLik β₁ ≤ logLik β₂) :
    β₂ ∈ cmcConfidenceRegion p α logLik fullMLE := by
  rw [mem_cmcConfidenceRegion_iff] at hβ₁ ⊢
  exact (regLogLikelihoodRatio_antitone hlog).trans hβ₁

lemma cmcConfidenceRegion_antitone_alpha (p : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1)
    (logLik : (Fin (p + 1) → ℝ) → ℝ) (fullMLE : Fin (p + 1) → ℝ) :
    cmcConfidenceRegion p α₂ logLik fullMLE ⊆ cmcConfidenceRegion p α₁ logLik fullMLE := by
  intro β hβ
  rw [mem_cmcConfidenceRegion_iff] at hβ ⊢
  exact hβ.trans ((chiSquaredMeasure (p + 1 : ℕ)).monotoneOn_quantile
    ⟨sub_pos.mpr hα₂, sub_lt_self 1 (hα₁.trans_le hα₁₂)⟩
    ⟨sub_pos.mpr (hα₁₂.trans_lt hα₂), sub_lt_self 1 hα₁⟩ (sub_le_sub_left hα₁₂ 1))

/-- The finite collection of candidate submodels `M : Finset (Fin p)` whose zero-padded MLE
`augmentSubmodelVec M (subMLE M)` falls inside the level-`α` confidence region
`cmcConfidenceRegion p α logLik fullMLE`. -/
@[expose] noncomputable def plausibleModels {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) : Finset (Finset (Fin p)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun M ↦
    augmentSubmodelVec M (subMLE M) ∈ cmcConfidenceRegion p α logLik fullMLE

lemma plausibleModels_def {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) :
    plausibleModels α logLik fullMLE subMLE =
      let _ := Classical.propDecidable
      Finset.univ.filter fun M ↦
        augmentSubmodelVec M (subMLE M) ∈ cmcConfidenceRegion p α logLik fullMLE := rfl

@[simp] lemma mem_plausibleModels_iff {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) (M : Finset (Fin p)) :
    M ∈ plausibleModels α logLik fullMLE subMLE ↔
      augmentSubmodelVec M (subMLE M) ∈ cmcConfidenceRegion p α logLik fullMLE := by
  simp [plausibleModels_def]

lemma univ_mem_plausibleModels {p : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (logLik : (Fin (p + 1) → ℝ) → ℝ) (fullMLE : Fin (p + 1) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ)
    (hfull : logLik fullMLE ≤ logLik (augmentSubmodelVec Finset.univ (subMLE Finset.univ))) :
    Finset.univ ∈ plausibleModels α logLik fullMLE subMLE := by
  rw [mem_plausibleModels_iff]
  exact mem_cmcConfidenceRegion_of_logLik_le
    (fullMLE_mem_cmcConfidenceRegion p hα₀ hα₁ logLik fullMLE) hfull

lemma plausibleModels_antitone_alpha {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1)
    (logLik : (Fin (p + 1) → ℝ) → ℝ) (fullMLE : Fin (p + 1) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) :
    plausibleModels α₂ logLik fullMLE subMLE ⊆ plausibleModels α₁ logLik fullMLE subMLE := by
  intro M hM; rw [mem_plausibleModels_iff] at hM ⊢
  exact cmcConfidenceRegion_antitone_alpha p hα₁ hα₁₂ hα₂ logLik fullMLE hM

private def finsetCode {p : ℕ} (M : Finset (Fin p)) : ℕ := ∑ i ∈ M, 2 ^ (i : ℕ)

private lemma sum_range_two_pow_lt (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma finsetCode_ne_of_max_mem {p : ℕ} {M₁ M₂ : Finset (Fin p)} {m : Fin p}
    (hm1 : m ∈ M₁) (hm2 : m ∉ M₂) (hmax : ∀ i ∈ (M₁ \ M₂) ∪ (M₂ \ M₁), i ≤ m) :
    finsetCode M₁ ≠ finsetCode M₂ := by
  have hd1 : Disjoint (M₁ ∩ M₂) (M₁ \ M₂) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint (M₁ ∩ M₂) (M₂ \ M₁) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hu1 : (M₁ ∩ M₂) ∪ (M₁ \ M₂) = M₁ := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hu2 : (M₁ ∩ M₂) ∪ (M₂ \ M₁) = M₂ := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hc1 : finsetCode M₁ = finsetCode (M₁ ∩ M₂) + finsetCode (M₁ \ M₂) := by
    simp only [finsetCode]; rw [← Finset.sum_union hd1, hu1]
  have hc2 : finsetCode M₂ = finsetCode (M₁ ∩ M₂) + finsetCode (M₂ \ M₁) := by
    simp only [finsetCode]; rw [← Finset.sum_union hd2, hu2]
  have hle1 : 2 ^ (m : ℕ) ≤ finsetCode (M₁ \ M₂) := by
    simp only [finsetCode]; exact Finset.single_le_sum (f := fun i : Fin p ↦ 2 ^ (i : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hm1, hm2⟩)
  have hsub : (M₂ \ M₁).image Fin.val ⊆ Finset.range (m : ℕ) := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩; rw [Finset.mem_range]
    exact lt_of_le_of_ne (hmax i (Finset.mem_union_right _ hi))
      (Fin.val_injective.ne fun heq ↦ hm2 (heq ▸ (Finset.mem_sdiff.mp hi).1))
  have hlt2 : finsetCode (M₂ \ M₁) < 2 ^ (m : ℕ) := by
    calc finsetCode (M₂ \ M₁) = ∑ k ∈ (M₂ \ M₁).image Fin.val, 2 ^ k := by
          simp only [finsetCode]; exact (Finset.sum_image fun _ _ _ _ h ↦ Fin.val_injective h).symm
      _ ≤ ∑ k ∈ Finset.range (m : ℕ), 2 ^ k := Finset.sum_le_sum_of_subset hsub
      _ < 2 ^ (m : ℕ) := sum_range_two_pow_lt (m : ℕ)
  omega

private lemma finsetCode_injective {p : ℕ} : Function.Injective (finsetCode (p := p)) := by
  intro M₁ M₂ hcode; by_contra hne
  have hD : ((M₁ \ M₂) ∪ (M₂ \ M₁)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
      Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hne (Finset.Subset.antisymm hempty.1 hempty.2)
  set m := ((M₁ \ M₂) ∪ (M₂ \ M₁)).max' hD
  rcases Finset.mem_union.mp (Finset.max'_mem _ hD) with hm12 | hm21
  · rcases Finset.mem_sdiff.mp hm12 with ⟨hm1, hm2⟩
    exact finsetCode_ne_of_max_mem hm1 hm2 (fun i hi ↦ Finset.le_max' _ i hi) hcode
  · rcases Finset.mem_sdiff.mp hm21 with ⟨hm2, hm1⟩
    exact finsetCode_ne_of_max_mem hm2 hm1
      (fun i hi ↦ Finset.le_max' _ i (Finset.union_comm (M₁ \ M₂) (M₂ \ M₁) ▸ hi)) hcode.symm

private def selectKey {p : ℕ} (score : Finset (Fin p) → ℕ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) (M : Finset (Fin p)) :
    Lex (ℕ × Lex (ℝᵒᵈ × ℕ)) :=
  toLex (score M, toLex (OrderDual.toDual (logLik (augmentSubmodelVec M (subMLE M))),
    finsetCode M))

private lemma selectKey_injective {p : ℕ} (score : Finset (Fin p) → ℕ)
    (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) :
    Function.Injective (selectKey score logLik subMLE) := fun _ _ h ↦
  finsetCode_injective (Prod.ext_iff.mp (ofLex.injective (Prod.ext_iff.mp (ofLex.injective h)).2)).2

private lemma selectKey_le_iff {p : ℕ} (score : Finset (Fin p) → ℕ)
    (logLik : (Fin (p + 1) → ℝ) → ℝ) (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ)
    (M₁ M₂ : Finset (Fin p)) :
    selectKey score logLik subMLE M₁ ≤ selectKey score logLik subMLE M₂ ↔
      score M₁ < score M₂ ∨ (score M₁ = score M₂ ∧
        (logLik (augmentSubmodelVec M₂ (subMLE M₂)) < logLik (augmentSubmodelVec M₁ (subMLE M₁)) ∨
          (logLik (augmentSubmodelVec M₂ (subMLE M₂)) =
            logLik (augmentSubmodelVec M₁ (subMLE M₁)) ∧ finsetCode M₁ ≤ finsetCode M₂))) := by
  simp only [selectKey, Prod.Lex.le_iff]; tauto

private noncomputable def selectMinBy {p : ℕ} (S : Finset (Finset (Fin p)))
    (score : Finset (Fin p) → ℕ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) : Finset (Fin p) :=
  if hS : S.Nonempty then
    Classical.choose (Finset.exists_min_image S (selectKey score logLik subMLE) hS)
  else Finset.univ

private lemma selectMinBy_mem {p : ℕ} {S : Finset (Finset (Fin p))}
    {score : Finset (Fin p) → ℕ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ} (hS : S.Nonempty) :
    selectMinBy S score logLik subMLE ∈ S := by
  rw [selectMinBy, dite_eq_left hS]
  exact (Classical.choose_spec (Finset.exists_min_image S (selectKey score logLik subMLE) hS)).1

private lemma selectMinBy_eq_univ_of_empty {p : ℕ} {S : Finset (Finset (Fin p))}
    {score : Finset (Fin p) → ℕ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ} (hS : S = ∅) :
    selectMinBy S score logLik subMLE = Finset.univ := by simp [selectMinBy, hS]

private lemma selectKey_selectMinBy_le {p : ℕ} {S : Finset (Finset (Fin p))}
    {score : Finset (Fin p) → ℕ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ} {M : Finset (Fin p)} (hM : M ∈ S) :
    selectKey score logLik subMLE (selectMinBy S score logLik subMLE) ≤
      selectKey score logLik subMLE M := by
  have hS : S.Nonempty := ⟨M, hM⟩
  rw [selectMinBy, dite_eq_left hS]
  exact (Classical.choose_spec
    (Finset.exists_min_image S (selectKey score logLik subMLE) hS)).2 M hM

private lemma score_selectMinBy_le {p : ℕ} {S : Finset (Finset (Fin p))}
    (score : Finset (Fin p) → ℕ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) {M : Finset (Fin p)} (hM : M ∈ S) :
    score (selectMinBy S score logLik subMLE) ≤ score M := by
  rcases (selectKey_le_iff score logLik subMLE _ _).mp (selectKey_selectMinBy_le hM) with
    hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private lemma logLik_le_selectMinBy_of_score_eq {p : ℕ} {S : Finset (Finset (Fin p))}
    (score : Finset (Fin p) → ℕ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) {M : Finset (Fin p)} (hM : M ∈ S)
    (heq : score M = score (selectMinBy S score logLik subMLE)) :
    logLik (augmentSubmodelVec M (subMLE M)) ≤
      logLik (augmentSubmodelVec (selectMinBy S score logLik subMLE)
        (subMLE (selectMinBy S score logLik subMLE))) := by
  rcases (selectKey_le_iff score logLik subMLE _ _).mp (selectKey_selectMinBy_le hM) with
    hlt | ⟨_, hlt | ⟨heq', _⟩⟩
  · omega
  · exact hlt.le
  · exact heq'.le

private lemma selectMinBy_eq_of_strictMin {p : ℕ} {S : Finset (Finset (Fin p))}
    (score : Finset (Fin p) → ℕ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) {M : Finset (Fin p)} (hM : M ∈ S)
    (hmin : ∀ M' ∈ S, M' ≠ M → score M < score M') :
    selectMinBy S score logLik subMLE = M := by
  by_contra hne
  exact absurd (score_selectMinBy_le score logLik subMLE hM)
    (not_le.mpr (hmin _ (selectMinBy_mem ⟨M, hM⟩) hne))

private lemma selectMinBy_congr_order {p : ℕ} (S : Finset (Finset (Fin p)))
    (score₁ score₂ : Finset (Fin p) → ℕ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ)
    (hiff : ∀ M₁ ∈ S, ∀ M₂ ∈ S,
      selectKey score₁ logLik subMLE M₁ ≤ selectKey score₁ logLik subMLE M₂ ↔
        selectKey score₂ logLik subMLE M₁ ≤ selectKey score₂ logLik subMLE M₂) :
    selectMinBy S score₁ logLik subMLE = selectMinBy S score₂ logLik subMLE := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [selectMinBy_eq_univ_of_empty]
  · have hM₁ := selectMinBy_mem (score := score₁) (logLik := logLik) (subMLE := subMLE) hS
    have hM₂ := selectMinBy_mem (score := score₂) (logLik := logLik) (subMLE := subMLE) hS
    exact selectKey_injective score₂ logLik subMLE (le_antisymm
      ((hiff _ hM₁ _ hM₂).mp (selectKey_selectMinBy_le hM₂)) (selectKey_selectMinBy_le hM₁))

/-- The CMC model selection minimizing parameter $L_0$ norm $\|\hat{\beta}_M\|_0$ over
`plausibleModels`, breaking ties by highest log-likelihood
`logLik (augmentSubmodelVec M (subMLE M))` and then by canonical binary `Finset` encoding
(defaulting to `Finset.univ` when `plausibleModels` is empty). -/
@[expose] noncomputable def cmcSelectByL0 {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) : Finset (Fin p) :=
  let code : Finset (Fin p) → ℕ := fun M ↦ ∑ i ∈ M, 2 ^ (i : ℕ)
  let key : Finset (Fin p) → Lex (ℕ × Lex (ℝᵒᵈ × ℕ)) := fun M ↦
    toLex (paramL0Norm (augmentSubmodelVec M (subMLE M)),
      toLex (OrderDual.toDual (logLik (augmentSubmodelVec M (subMLE M))), code M))
  if hS : (plausibleModels α logLik fullMLE subMLE).Nonempty then
    Classical.choose (Finset.exists_min_image (plausibleModels α logLik fullMLE subMLE) key hS)
  else Finset.univ

/-- The CMC solution vector in $\mathbb{R}^{p+1}$ corresponding to `cmcSelectByL0`. -/
@[expose] noncomputable def cmcSolutionByL0 {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) : Fin (p + 1) → ℝ :=
  augmentSubmodelVec (cmcSelectByL0 α logLik fullMLE subMLE)
    (subMLE (cmcSelectByL0 α logLik fullMLE subMLE))

lemma cmcSolutionByL0_def {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) :
    cmcSolutionByL0 α logLik fullMLE subMLE =
      augmentSubmodelVec (cmcSelectByL0 α logLik fullMLE subMLE)
        (subMLE (cmcSelectByL0 α logLik fullMLE subMLE)) := rfl

lemma cmcSelectByL0_mem_plausibleModels {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    (hne : (plausibleModels α logLik fullMLE subMLE).Nonempty) :
    cmcSelectByL0 α logLik fullMLE subMLE ∈ plausibleModels α logLik fullMLE subMLE :=
  selectMinBy_mem hne

lemma cmcSolutionByL0_mem_cmcConfidenceRegion {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    (hne : (plausibleModels α logLik fullMLE subMLE).Nonempty) :
    cmcSolutionByL0 α logLik fullMLE subMLE ∈ cmcConfidenceRegion p α logLik fullMLE := by
  rw [cmcSolutionByL0_def, ← mem_plausibleModels_iff]; exact cmcSelectByL0_mem_plausibleModels hne

lemma paramL0Norm_cmcSolutionByL0_le {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {M : Finset (Fin p)} (hM : M ∈ plausibleModels α logLik fullMLE subMLE) :
    paramL0Norm (cmcSolutionByL0 α logLik fullMLE subMLE) ≤
      paramL0Norm (augmentSubmodelVec M (subMLE M)) :=
  score_selectMinBy_le (fun M ↦ paramL0Norm (augmentSubmodelVec M (subMLE M))) logLik subMLE hM

lemma logLik_le_cmcSolutionByL0_of_paramL0Norm_eq {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {M : Finset (Fin p)} (hM : M ∈ plausibleModels α logLik fullMLE subMLE)
    (heq : paramL0Norm (augmentSubmodelVec M (subMLE M)) =
      paramL0Norm (cmcSolutionByL0 α logLik fullMLE subMLE)) :
    logLik (augmentSubmodelVec M (subMLE M)) ≤ logLik (cmcSolutionByL0 α logLik fullMLE subMLE) :=
  logLik_le_selectMinBy_of_score_eq
    (fun M ↦ paramL0Norm (augmentSubmodelVec M (subMLE M))) logLik subMLE hM heq

lemma cmcSelectByL0_eq_of_strictMin {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {M : Finset (Fin p)} (hM : M ∈ plausibleModels α logLik fullMLE subMLE)
    (hmin : ∀ M' ∈ plausibleModels α logLik fullMLE subMLE, M' ≠ M →
      paramL0Norm (augmentSubmodelVec M (subMLE M)) <
        paramL0Norm (augmentSubmodelVec M' (subMLE M'))) :
    cmcSelectByL0 α logLik fullMLE subMLE = M :=
  selectMinBy_eq_of_strictMin
    (fun M ↦ paramL0Norm (augmentSubmodelVec M (subMLE M))) logLik subMLE hM hmin

/-- The CMC model selection minimizing predictor count `M.card` over `plausibleModels`,
breaking ties by highest log-likelihood `logLik (augmentSubmodelVec M (subMLE M))` and then by
canonical binary `Finset` encoding (defaulting to `Finset.univ` when `plausibleModels` is empty). -/
@[expose] noncomputable def cmcSelectBySize {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) : Finset (Fin p) :=
  let code : Finset (Fin p) → ℕ := fun M ↦ ∑ i ∈ M, 2 ^ (i : ℕ)
  let key : Finset (Fin p) → Lex (ℕ × Lex (ℝᵒᵈ × ℕ)) := fun M ↦
    toLex (M.card, toLex (OrderDual.toDual (logLik (augmentSubmodelVec M (subMLE M))), code M))
  if hS : (plausibleModels α logLik fullMLE subMLE).Nonempty then
    Classical.choose (Finset.exists_min_image (plausibleModels α logLik fullMLE subMLE) key hS)
  else Finset.univ

/-- The CMC solution vector in $\mathbb{R}^{p+1}$ corresponding to `cmcSelectBySize`. -/
@[expose] noncomputable def cmcSolutionBySize {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ)
    (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) : Fin (p + 1) → ℝ :=
  augmentSubmodelVec (cmcSelectBySize α logLik fullMLE subMLE)
    (subMLE (cmcSelectBySize α logLik fullMLE subMLE))

lemma cmcSolutionBySize_def {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) :
    cmcSolutionBySize α logLik fullMLE subMLE =
      augmentSubmodelVec (cmcSelectBySize α logLik fullMLE subMLE)
        (subMLE (cmcSelectBySize α logLik fullMLE subMLE)) := rfl

lemma cmcSelectBySize_mem_plausibleModels {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    (hne : (plausibleModels α logLik fullMLE subMLE).Nonempty) :
    cmcSelectBySize α logLik fullMLE subMLE ∈ plausibleModels α logLik fullMLE subMLE :=
  selectMinBy_mem hne

lemma cmcSolutionBySize_mem_cmcConfidenceRegion {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    (hne : (plausibleModels α logLik fullMLE subMLE).Nonempty) :
    cmcSolutionBySize α logLik fullMLE subMLE ∈ cmcConfidenceRegion p α logLik fullMLE := by
  rw [cmcSolutionBySize_def, ← mem_plausibleModels_iff]
  exact cmcSelectBySize_mem_plausibleModels hne

lemma card_cmcSelectBySize_le {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {M : Finset (Fin p)} (hM : M ∈ plausibleModels α logLik fullMLE subMLE) :
    (cmcSelectBySize α logLik fullMLE subMLE).card ≤ M.card :=
  score_selectMinBy_le Finset.card logLik subMLE hM

lemma logLik_le_cmcSolutionBySize_of_card_eq {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {M : Finset (Fin p)} (hM : M ∈ plausibleModels α logLik fullMLE subMLE)
    (heq : M.card = (cmcSelectBySize α logLik fullMLE subMLE).card) :
    logLik (augmentSubmodelVec M (subMLE M)) ≤ logLik (cmcSolutionBySize α logLik fullMLE subMLE) :=
  logLik_le_selectMinBy_of_score_eq Finset.card logLik subMLE hM heq

lemma cmcSelectBySize_eq_of_strictMin {p : ℕ} {α : ℝ} {logLik : (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : Fin (p + 1) → ℝ} {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {M : Finset (Fin p)} (hM : M ∈ plausibleModels α logLik fullMLE subMLE)
    (hmin : ∀ M' ∈ plausibleModels α logLik fullMLE subMLE, M' ≠ M → M.card < M'.card) :
    cmcSelectBySize α logLik fullMLE subMLE = M :=
  selectMinBy_eq_of_strictMin Finset.card logLik subMLE hM hmin

/-- Whenever every plausible submodel `M ∈ plausibleModels` has nonzero unconstrained MLE
coordinates `subMLE M k ≠ 0`, minimizing $\|\hat{\beta}_M\|_0$ and minimizing model size `M.card`
produce the exact same CMC model selection. -/
theorem cmcSelectByL0_eq_cmcSelectBySize {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ)
    (hnz : ∀ M ∈ plausibleModels α logLik fullMLE subMLE,
      ∀ k : SubmodelIndex M, subMLE M k ≠ 0) :
    cmcSelectByL0 α logLik fullMLE subMLE = cmcSelectBySize α logLik fullMLE subMLE := by
  refine selectMinBy_congr_order (plausibleModels α logLik fullMLE subMLE)
    (fun M ↦ paramL0Norm (augmentSubmodelVec M (subMLE M))) Finset.card logLik subMLE
    fun M₁ hM₁ M₂ hM₂ ↦ ?_
  have hs1 : paramL0Norm (augmentSubmodelVec M₁ (subMLE M₁)) = M₁.card + 1 :=
    (paramL0Norm_augmentSubmodelVec_eq_iff M₁ (subMLE M₁)).mpr (hnz M₁ hM₁)
  have hs2 : paramL0Norm (augmentSubmodelVec M₂ (subMLE M₂)) = M₂.card + 1 :=
    (paramL0Norm_augmentSubmodelVec_eq_iff M₂ (subMLE M₂)).mpr (hnz M₂ hM₂)
  simp only [selectKey_le_iff, hs1, hs2, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- Whenever every plausible submodel `M ∈ plausibleModels` has nonzero unconstrained MLE
coordinates, the $L_0$-minimizing and size-minimizing CMC solution vectors coincide. -/
theorem cmcSolutionByL0_eq_cmcSolutionBySize {p : ℕ} (α : ℝ) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ)
    (hnz : ∀ M ∈ plausibleModels α logLik fullMLE subMLE,
      ∀ k : SubmodelIndex M, subMLE M k ≠ 0) :
    cmcSolutionByL0 α logLik fullMLE subMLE = cmcSolutionBySize α logLik fullMLE subMLE := by
  rw [cmcSolutionByL0_def, cmcSolutionBySize_def,
    cmcSelectByL0_eq_cmcSelectBySize α logLik fullMLE subMLE hnz]

/-- Increasing the significance level `α` shrinks the plausible model set and therefore
never decreases the size of the CMC selected model. -/
theorem card_cmcSelectBySize_mono_alpha {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1) (logLik : (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : Fin (p + 1) → ℝ) (subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ) :
    (cmcSelectBySize α₁ logLik fullMLE subMLE).card ≤
      (cmcSelectBySize α₂ logLik fullMLE subMLE).card := by
  rcases (plausibleModels α₂ logLik fullMLE subMLE).eq_empty_or_nonempty with hempty | hne
  · have huniv : cmcSelectBySize α₂ logLik fullMLE subMLE = Finset.univ :=
      selectMinBy_eq_univ_of_empty hempty
    rw [huniv]; exact Finset.card_le_univ _
  · exact card_cmcSelectBySize_le (plausibleModels_antitone_alpha hα₁ hα₁₂ hα₂ logLik fullMLE
      subMLE (cmcSelectBySize_mem_plausibleModels hne))

end CriteriaAndCMC

/-! ### Selection Accuracy Metrics (FAR, FIR, Overall Error) and Benchmark Witness -/

section AccuracyMetrics

/-- False active rate (FAR): the proportion of inactive predictors in the full model (`Finset.univ \
MTrue`) erroneously included in the selected model `MHat` (totalized to `0` when all predictors are
active). -/
@[expose] noncomputable def falseActiveRate (p : ℕ) (MTrue MHat : Finset (Fin p)) : ℝ :=
  ((MHat \ MTrue).card : ℝ) / ((Finset.univ \ MTrue).card : ℝ)

lemma falseActiveRate_def (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    falseActiveRate p MTrue MHat = ((MHat \ MTrue).card : ℝ) / ((Finset.univ \ MTrue).card : ℝ) :=
  rfl

/-- False inactive rate (FIR): the proportion of true active predictors (`MTrue`) omitted from the
selected model `MHat` (totalized to `0` when `MTrue = ∅`). -/
@[expose] noncomputable def falseInactiveRate (p : ℕ) (MTrue MHat : Finset (Fin p)) : ℝ :=
  ((MTrue \ MHat).card : ℝ) / (MTrue.card : ℝ)

lemma falseInactiveRate_def (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    falseInactiveRate p MTrue MHat = ((MTrue \ MHat).card : ℝ) / (MTrue.card : ℝ) := rfl

/-- Overall model selection error rate $\mathrm{FIR} + \mathrm{FAR}$. -/
@[expose] noncomputable def overallErrorRate (p : ℕ) (MTrue MHat : Finset (Fin p)) : ℝ :=
  falseInactiveRate p MTrue MHat + falseActiveRate p MTrue MHat

lemma overallErrorRate_def (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    overallErrorRate p MTrue MHat = falseInactiveRate p MTrue MHat + falseActiveRate p MTrue MHat :=
  rfl

lemma falseActiveRate_nonneg (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    0 ≤ falseActiveRate p MTrue MHat := by rw [falseActiveRate_def]; positivity

lemma falseActiveRate_le_one (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    falseActiveRate p MTrue MHat ≤ 1 := by
  rw [falseActiveRate_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.sdiff_subset_sdiff (Finset.subset_univ MHat) Subset.rfl))) (Nat.cast_nonneg _)

lemma falseInactiveRate_nonneg (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    0 ≤ falseInactiveRate p MTrue MHat := by rw [falseInactiveRate_def]; positivity

lemma falseInactiveRate_le_one (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    falseInactiveRate p MTrue MHat ≤ 1 := by
  rw [falseInactiveRate_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
    (Nat.cast_nonneg _)

lemma overallErrorRate_nonneg (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    0 ≤ overallErrorRate p MTrue MHat := by
  rw [overallErrorRate_def]
  exact add_nonneg (falseInactiveRate_nonneg p MTrue MHat) (falseActiveRate_nonneg p MTrue MHat)

lemma overallErrorRate_le_two (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    overallErrorRate p MTrue MHat ≤ 2 := by
  rw [overallErrorRate_def]
  linarith [falseInactiveRate_le_one p MTrue MHat, falseActiveRate_le_one p MTrue MHat]

@[simp] lemma falseActiveRate_self (p : ℕ) (M : Finset (Fin p)) :
    falseActiveRate p M M = 0 := by simp [falseActiveRate_def]

@[simp] lemma falseInactiveRate_self (p : ℕ) (M : Finset (Fin p)) :
    falseInactiveRate p M M = 0 := by simp [falseInactiveRate_def]

@[simp] lemma overallErrorRate_self (p : ℕ) (M : Finset (Fin p)) :
    overallErrorRate p M M = 0 := by simp [overallErrorRate_def]

lemma falseActiveRate_eq_zero_iff (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    falseActiveRate p MTrue MHat = 0 ↔ MHat ⊆ MTrue := by
  rw [falseActiveRate_def, div_eq_zero_iff]
  simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ h.elim id fun huniv ↦ (Finset.subset_univ MHat).trans huniv, Or.inl⟩

lemma falseInactiveRate_eq_zero_iff (p : ℕ) (MTrue MHat : Finset (Fin p)) :
    falseInactiveRate p MTrue MHat = 0 ↔ MTrue ⊆ MHat := by
  rw [falseInactiveRate_def, div_eq_zero_iff]
  simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ h.elim id fun hempty ↦ hempty ▸ Finset.empty_subset MHat, Or.inl⟩

lemma eq_trueModel_iff_falseInactiveRate_eq_zero_and_falseActiveRate_eq_zero {p : ℕ}
    (β : Fin (p + 1) → ℝ) (MHat : Finset (Fin p)) :
    MHat = trueModel β ↔
      falseInactiveRate p (trueModel β) MHat = 0 ∧
        falseActiveRate p (trueModel β) MHat = 0 := by
  rw [falseInactiveRate_eq_zero_iff, falseActiveRate_eq_zero_iff]
  exact ⟨fun h ↦ h ▸ ⟨Subset.rfl, Subset.rfl⟩, fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h2 h1⟩

lemma falseActiveRate_mono (p : ℕ) (MTrue : Finset (Fin p)) {MHat₁ MHat₂ : Finset (Fin p)}
    (h : MHat₁ ⊆ MHat₂) : falseActiveRate p MTrue MHat₁ ≤ falseActiveRate p MTrue MHat₂ := by
  rw [falseActiveRate_def, falseActiveRate_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.sdiff_subset_sdiff h Subset.rfl))) (Nat.cast_nonneg _)

lemma falseInactiveRate_antitone (p : ℕ) (MTrue : Finset (Fin p)) {MHat₁ MHat₂ : Finset (Fin p)}
    (h : MHat₁ ⊆ MHat₂) : falseInactiveRate p MTrue MHat₂ ≤ falseInactiveRate p MTrue MHat₁ := by
  rw [falseInactiveRate_def, falseInactiveRate_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.sdiff_subset_sdiff Subset.rfl h))) (Nat.cast_nonneg _)

private lemma cdf_chiSquaredMeasure_four {x : ℝ} (hx : 0 ≤ x) :
    cdf (chiSquaredMeasure 4) x = 1 - Real.exp (-(x / 2)) * (1 + x / 2) := by
  rw [cdf_chiSquaredMeasure_eq (by norm_num), show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num,
    TauCeti.regularizedGamma_natCast (by decide) (by linarith),
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

private lemma two_lt_chiSquaredMeasure_four_quantile_half :
    (2 : ℝ) < (chiSquaredMeasure (3 + 1 : ℕ)).quantile (1 - 1 / 2) := by
  rw [show ((3 + 1 : ℕ) : ℝ) = 4 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    Measure.lt_quantile_iff _ (by norm_num) (by norm_num), cdf_chiSquaredMeasure_four (by norm_num)]
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hinv : (1 / 2 : ℝ) < 2 * (Real.exp 1)⁻¹ := by rw [lt_mul_inv_iff₀ (Real.exp_pos 1)]; linarith
  have heq : (1 : ℝ) - Real.exp (-(2 / 2 : ℝ)) * (1 + 2 / 2) = 1 - 2 * (Real.exp 1)⁻¹ := by
    rw [show -(2 / 2 : ℝ) = -1 by norm_num, Real.exp_neg]; ring
  linarith

private lemma chiSquaredMeasure_four_quantile_half_le_four :
    (chiSquaredMeasure (3 + 1 : ℕ)).quantile (1 - 1 / 2) ≤ 4 := by
  rw [show ((3 + 1 : ℕ) : ℝ) = 4 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_chiSquaredMeasure_four (by norm_num)]
  have hexp : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_sq : (25 / 4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have hinv : 3 * ((Real.exp 1) ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ (sq_pos_of_pos (Real.exp_pos 1))]; linarith
  have heq :
      (1 : ℝ) - Real.exp (-(4 / 2 : ℝ)) * (1 + 4 / 2) = 1 - 3 * ((Real.exp 1) ^ 2)⁻¹ := by
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by simp [← Real.exp_nat_mul]
    rw [show -(4 / 2 : ℝ) = -2 by norm_num, Real.exp_neg, hexp2]; ring
  linarith

/-- Non-degenerate three-predictor (`p = 3`) benchmark with true active set `MTrue = {0, 1}` at
significance level `α = 1 / 2`: both `cmcSelectByL0` and `cmcSelectBySize` recover `MTrue` with
zero FAR, zero FIR, and zero overall error, whereas the overfitted full model incurs strictly
positive FAR and the underfitted single-predictor model `{0}` incurs strictly positive FIR. -/
theorem criteria_benchmark_three_predictors :
    Nontrivial ℝ ∧
      ∃ (α : ℝ) (logLik : (Fin 4 → ℝ) → ℝ) (βTrue fullMLE : Fin 4 → ℝ)
        (subMLE : (M : Finset (Fin 3)) → SubmodelIndex M → ℝ),
        0 < α ∧ α < 1 ∧ trueModel βTrue = ({0, 1} : Finset (Fin 3)) ∧
        (∀ β, logLik β ≤ logLik fullMLE) ∧
        (∀ M (γ : SubmodelIndex M → ℝ),
          logLik (augmentSubmodelVec M γ) ≤ logLik (augmentSubmodelVec M (subMLE M))) ∧
        cmcSelectByL0 α logLik fullMLE subMLE = ({0, 1} : Finset (Fin 3)) ∧
        cmcSelectBySize α logLik fullMLE subMLE = ({0, 1} : Finset (Fin 3)) ∧
        cmcSolutionByL0 α logLik fullMLE subMLE = cmcSolutionBySize α logLik fullMLE subMLE ∧
        falseActiveRate 3 ({0, 1} : Finset (Fin 3))
          (cmcSelectBySize α logLik fullMLE subMLE) = 0 ∧
        falseInactiveRate 3 ({0, 1} : Finset (Fin 3))
          (cmcSelectBySize α logLik fullMLE subMLE) = 0 ∧
        overallErrorRate 3 ({0, 1} : Finset (Fin 3))
          (cmcSelectBySize α logLik fullMLE subMLE) = 0 ∧
        0 < falseActiveRate 3 ({0, 1} : Finset (Fin 3)) Finset.univ ∧
        0 < falseInactiveRate 3 ({0, 1} : Finset (Fin 3)) ({0} : Finset (Fin 3)) := by
  refine ⟨inferInstance, 1 / 2, fun β ↦ -(∑ k : Fin 4, (β k - ![1, 2, 3 / 2, 1 / 2] k) ^ 2),
    ![1, 2, 3 / 2, 0], ![1, 2, 3 / 2, 1 / 2],
    fun M ↦ restrictSubmodelVec M ![1, 2, 3 / 2, 1 / 2], ?_⟩
  set βTrue : Fin 4 → ℝ := ![1, 2, 3 / 2, 0]
  set fullMLE : Fin 4 → ℝ := ![1, 2, 3 / 2, 1 / 2]
  set logLik : (Fin 4 → ℝ) → ℝ := fun β ↦ -(∑ k : Fin 4, (β k - fullMLE k) ^ 2)
  set subMLE : (M : Finset (Fin 3)) → SubmodelIndex M → ℝ := fun M ↦ restrictSubmodelVec M fullMLE
  have hlog_full : logLik fullMLE = 0 := by simp [logLik]
  have hlog_sub (M : Finset (Fin 3)) (γ : SubmodelIndex M → ℝ) :
      logLik (augmentSubmodelVec M γ) ≤ logLik (augmentSubmodelVec M (subMLE M)) := by
    simp only [logLik, neg_le_neg_iff]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k = 0 ∨ ∃ i ∈ M, k = i.succ
    · have hzero : augmentSubmodelVec M (subMLE M) k = fullMLE k := by
        simpa [subMLE] using augmentSubmodelVec_coe M (subMLE M) ⟨k, hk⟩
      rw [hzero, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · push Not at hk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · exact absurd rfl hk.1
      · have him : i ∉ M := fun h ↦ hk.2 i h rfl
        rw [augmentSubmodelVec_succ_of_notMem _ him, augmentSubmodelVec_succ_of_notMem _ him]
  have hllr_sub (M : Finset (Fin 3)) :
      regLogLikelihoodRatio logLik fullMLE (augmentSubmodelVec M (subMLE M)) =
        2 * ((if (0 : Fin 3) ∈ M then (0 : ℝ) else 4) +
          (if (1 : Fin 3) ∈ M then (0 : ℝ) else 9 / 4) +
          (if (2 : Fin 3) ∈ M then (0 : ℝ) else 1 / 4)) := by
    rw [regLogLikelihoodRatio_def, hlog_full, sub_zero]
    simp only [logLik, Fin.sum_univ_four]
    have hc (i : Fin 3) :
        augmentSubmodelVec M (subMLE M) i.succ = if i ∈ M then fullMLE i.succ else 0 := by
      by_cases hm : i ∈ M
      · rw [augmentSubmodelVec_succ_of_mem _ hm, ite_eq_left hm]; rfl
      · rw [augmentSubmodelVec_succ_of_notMem _ hm, ite_eq_right hm]
    rw [show augmentSubmodelVec M (subMLE M) 0 = fullMLE 0 by rw [augmentSubmodelVec_zero]; rfl,
      show (1 : Fin 4) = Fin.succ 0 from rfl, hc 0,
      show (2 : Fin 4) = Fin.succ 1 from rfl, hc 1,
      show (3 : Fin 4) = Fin.succ 2 from rfl, hc 2,
      show fullMLE 0 = 1 from rfl, show fullMLE (Fin.succ 0) = 2 from rfl,
      show fullMLE (Fin.succ 1) = 3 / 2 from rfl, show fullMLE (Fin.succ 2) = 1 / 2 from rfl]
    by_cases hm0 : (0 : Fin 3) ∈ M <;> by_cases hm1 : (1 : Fin 3) ∈ M <;>
      by_cases hm2 : (2 : Fin 3) ∈ M <;>
      simp only [hm0, hm1, hm2, ↓reduceIte] <;> norm_num
  have hq_lo := two_lt_chiSquaredMeasure_four_quantile_half
  have hq_hi := chiSquaredMeasure_four_quantile_half_le_four
  have hmem01 : ({0, 1} : Finset (Fin 3)) ∈ plausibleModels (1 / 2) logLik fullMLE subMLE := by
    rw [mem_plausibleModels_iff, mem_cmcConfidenceRegion_iff, hllr_sub]
    have hval : 2 * ((if (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then (0 : ℝ) else 4) +
        (if (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then (0 : ℝ) else 9 / 4) +
        (if (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then (0 : ℝ) else 1 / 4)) = 1 / 2 := by
      norm_num
    linarith
  have hsub01 : ∀ M ∈ plausibleModels (1 / 2) logLik fullMLE subMLE,
      ({0, 1} : Finset (Fin 3)) ⊆ M := by
    intro M hM
    rw [mem_plausibleModels_iff, mem_cmcConfidenceRegion_iff, hllr_sub] at hM
    have hm0 : (0 : Fin 3) ∈ M := by
      by_contra h0
      have hge : (8 : ℝ) ≤ 2 * ((if (0 : Fin 3) ∈ M then (0 : ℝ) else 4) +
          (if (1 : Fin 3) ∈ M then (0 : ℝ) else 9 / 4) +
          (if (2 : Fin 3) ∈ M then (0 : ℝ) else 1 / 4)) := by
        simp only [h0, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    have hm1 : (1 : Fin 3) ∈ M := by
      by_contra h1
      have hge : (9 / 2 : ℝ) ≤ 2 * ((if (0 : Fin 3) ∈ M then (0 : ℝ) else 4) +
          (if (1 : Fin 3) ∈ M then (0 : ℝ) else 9 / 4) +
          (if (2 : Fin 3) ∈ M then (0 : ℝ) else 1 / 4)) := by
        simp only [hm0, h1, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hm0
    · exact (Finset.mem_singleton.mp hi') ▸ hm1
  have hselSize : cmcSelectBySize (1 / 2) logLik fullMLE subMLE = ({0, 1} : Finset (Fin 3)) :=
    cmcSelectBySize_eq_of_strictMin hmem01 fun M' hM' hne ↦
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub01 M' hM', hne.symm⟩)
  have hnz : ∀ M ∈ plausibleModels (1 / 2) logLik fullMLE subMLE,
      ∀ k : SubmodelIndex M, subMLE M k ≠ 0 := by
    intro M _ k; rcases k with ⟨k, _⟩
    simp only [subMLE, restrictSubmodelVec_apply]; fin_cases k <;> norm_num [fullMLE]
  have hselL0 : cmcSelectByL0 (1 / 2) logLik fullMLE subMLE = ({0, 1} : Finset (Fin 3)) := by
    rw [cmcSelectByL0_eq_cmcSelectBySize _ _ _ _ hnz, hselSize]
  have htrue : trueModel βTrue = ({0, 1} : Finset (Fin 3)) := by
    ext i; rw [mem_trueModel]; fin_cases i <;> simp [βTrue]
  refine ⟨by norm_num, by norm_num, htrue, fun β ↦ ?_, hlog_sub, hselL0, hselSize, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hlog_full]; exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [cmcSolutionByL0_def, cmcSolutionBySize_def, hselL0, hselSize]
  · rw [hselSize]; exact falseActiveRate_self 3 ({0, 1} : Finset (Fin 3))
  · rw [hselSize]; exact falseInactiveRate_self 3 ({0, 1} : Finset (Fin 3))
  · rw [hselSize]; exact overallErrorRate_self 3 ({0, 1} : Finset (Fin 3))
  · rw [falseActiveRate_def, show (Finset.univ \ ({0, 1} : Finset (Fin 3))).card = 1 by decide]
    norm_num
  · rw [falseInactiveRate_def,
      show (({0, 1} : Finset (Fin 3)) \ ({0} : Finset (Fin 3))).card = 1 by decide,
      show ({0, 1} : Finset (Fin 3)).card = 2 by decide]
    norm_num

end AccuracyMetrics

end Papers.arxiv_2107_08529
