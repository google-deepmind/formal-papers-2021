module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yudi Pawitan, "A nonBayesian view of
   Hempel's paradox of the ravens", arXiv:2107.02522 (v3), https://arxiv.org/abs/2107.02522.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Binomial

/-!
# Core Definitions for a Non-Bayesian Likelihood Analysis of Hempel's Paradox

Defines the $2 \times 2$ contingency-table carriers, logical equivalence statements ($R_1 \iff R_2$
and $S_1 \iff S_2$), parametric hypotheses for universal confirmation, likelihood functions built
on canonical hypergeometric, Poisson, multinomial, and binomial probability measures, conditional
sampling-plan probabilities, and constrained maximum-likelihood predicates.

## Main declarations

- `Papers.arxiv_2107_02522.cellVec`: constructor for $2 \times 2$ contingency-table cell vectors
  indexed by `Fin 4` (`0` = Old & Vax, `1` = Young & Vax, `2` = Old & NoVax, `3` = Young & NoVax).
- `Papers.arxiv_2107_02522.unvaxYoungSample`: sample count vector $(0, 0, 0, n)$ representing
  $n$ observations of unvaccinated young individuals.
- `Papers.arxiv_2107_02522.contraposition_equiv`: equivalence between
  $(\forall x, P\, x \to Q\, x)$ and $(\forall x, \neg Q\, x \to \neg P\, x)$, capturing
  $R_1 \iff R_2$ and $S_1 \iff S_2$.
- `Papers.arxiv_2107_02522.HasAllOldVaxCounts`,
  `Papers.arxiv_2107_02522.HasAllOldVaxRates`,
  `Papers.arxiv_2107_02522.HasAllOldVaxProb`: parametric formulations of $S_1$ across the
  hypergeometric, Poisson, and multinomial models.
- `Papers.arxiv_2107_02522.hypergeomLikelihood`,
  `Papers.arxiv_2107_02522.poissonLikelihood`,
  `Papers.arxiv_2107_02522.multinomLikelihood`: likelihood functions defined via
  `TauCeti.Probability.multivariateHypergeometricMeasure`, `ProbabilityTheory.poissonMeasure`, and
  `TauCeti.Probability.multinomialMeasure`.
- `Papers.arxiv_2107_02522.planBProb`, `Papers.arxiv_2107_02522.planCProb`,
  `Papers.arxiv_2107_02522.planBLikelihood`, `Papers.arxiv_2107_02522.planCLikelihood`:
  conditional Bernoulli parameters and binomial likelihoods under sampling plans B and C.
- `Papers.arxiv_2107_02522.IsMLEOn`, `Papers.arxiv_2107_02522.IsUniqueMLEOn`: maximum
  likelihood estimator predicates on a constrained parameter set.

## Source correspondence

- `main.tex` Section 1 (`R1`, `R2`, `S1`, `S2`) and Section 2
  (Tables `tab:basic`, `tab:models`, `tab:prop`, `tab:prop2`, Equation `eq:N4`, Hypergeometric,
  Poisson, and Multinomial sampling plans A, B, and C).

## Formalization Notes

- Two prose statements in `main.tex` (`arXiv:2107.02522v3`) regarding
  uniqueness/vanishing of the hypergeometric likelihood away from $(0,0,0,1)$ and invariance of
  sampling plan B under known margins are documented with counterexamples and sharp repairs in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_02522

open Convexity
open scoped NNReal ENNReal unitInterval

section TableVectors

/-- Construct a $2 \times 2$ contingency-table cell vector indexed by `Fin 4`:
`0` is Old & Vax, `1` is Young & Vax, `2` is Old & NoVax, and `3` is Young & NoVax. -/
def cellVec {α : Type*} (x₁ x₂ x₃ x₄ : α) : Fin 4 → α
  | 0 => x₁
  | 1 => x₂
  | 2 => x₃
  | 3 => x₄

@[simp]
lemma cellVec_zero {α : Type*} (x₁ x₂ x₃ x₄ : α) : cellVec x₁ x₂ x₃ x₄ 0 = x₁ := by
  unfold cellVec; rfl

@[simp]
lemma cellVec_one {α : Type*} (x₁ x₂ x₃ x₄ : α) : cellVec x₁ x₂ x₃ x₄ 1 = x₂ := by
  unfold cellVec; rfl

@[simp]
lemma cellVec_two {α : Type*} (x₁ x₂ x₃ x₄ : α) : cellVec x₁ x₂ x₃ x₄ 2 = x₃ := by
  unfold cellVec; rfl

@[simp]
lemma cellVec_three {α : Type*} (x₁ x₂ x₃ x₄ : α) : cellVec x₁ x₂ x₃ x₄ 3 = x₄ := by
  unfold cellVec; rfl

/-- The observed sample vector $(0, 0, 0, n)$ corresponding to $n$ unvaccinated young subjects. -/
def unvaxYoungSample (n : ℕ) : Fin 4 → ℕ :=
  cellVec 0 0 0 n

lemma unvaxYoungSample_def (n : ℕ) :
    unvaxYoungSample n = cellVec 0 0 0 n := by
  unfold unvaxYoungSample; rfl

@[simp]
lemma unvaxYoungSample_zero (n : ℕ) : unvaxYoungSample n 0 = 0 := by
  simp [unvaxYoungSample_def]

@[simp]
lemma unvaxYoungSample_one (n : ℕ) : unvaxYoungSample n 1 = 0 := by
  simp [unvaxYoungSample_def]

@[simp]
lemma unvaxYoungSample_two (n : ℕ) : unvaxYoungSample n 2 = 0 := by
  simp [unvaxYoungSample_def]

@[simp]
lemma unvaxYoungSample_three (n : ℕ) : unvaxYoungSample n 3 = n := by
  simp [unvaxYoungSample_def]

@[simp]
lemma sum_unvaxYoungSample (n : ℕ) : ∑ i : Fin 4, unvaxYoungSample n i = n := by
  simp [Fin.sum_univ_four]

end TableVectors

section LogicalEquivalence

/-- Contraposition equivalence
$(\forall x, P\, x \to Q\, x) \iff (\forall x, \neg Q\, x \to \neg P\, x)$,
capturing both $R_1 \iff R_2$ ("all ravens are black" iff "all non-black things are non-ravens")
and $S_1 \iff S_2$ ("all old people are vaccinated" iff "all unvaccinated people are young"). -/
theorem contraposition_equiv {α : Type*} (P Q : α → Prop) :
    (∀ x, P x → Q x) ↔ (∀ x, ¬ Q x → ¬ P x) :=
  ⟨fun h x hnq hp ↦ hnq (h x hp), fun h x hp ↦ Classical.byContradiction fun hnq ↦ h x hnq hp⟩

/-- Hypothesis $S_1$ in population count parameters $(N_1, N_2, N_3, N_4)$: all old people are
vaccinated ($N_3 = 0$) and old people exist ($N_1 + N_3 > 0$, equivalently $N_1 > 0$). -/
def HasAllOldVaxCounts (N : Fin 4 → ℕ) : Prop :=
  N 2 = 0 ∧ 0 < N 0

lemma hasAllOldVaxCounts_def (N : Fin 4 → ℕ) :
    HasAllOldVaxCounts N = (N 2 = 0 ∧ 0 < N 0) := by
  unfold HasAllOldVaxCounts; rfl

@[simp]
lemma hasAllOldVaxCounts_iff (N : Fin 4 → ℕ) :
    HasAllOldVaxCounts N ↔ N 2 = 0 ∧ 0 < N 0 := by
  rw [hasAllOldVaxCounts_def]

/-- Hypothesis $S_2$ in population count parameters: all unvaccinated people are young ($N_3 = 0$)
and unvaccinated people exist ($N_4 > 0$). -/
def HasAllUnvaxYoungCounts (N : Fin 4 → ℕ) : Prop :=
  N 2 = 0 ∧ 0 < N 3

lemma hasAllUnvaxYoungCounts_def (N : Fin 4 → ℕ) :
    HasAllUnvaxYoungCounts N = (N 2 = 0 ∧ 0 < N 3) := by
  unfold HasAllUnvaxYoungCounts; rfl

@[simp]
lemma hasAllUnvaxYoungCounts_iff (N : Fin 4 → ℕ) :
    HasAllUnvaxYoungCounts N ↔ N 2 = 0 ∧ 0 < N 3 := by
  rw [hasAllUnvaxYoungCounts_def]

/-- Hypothesis $S_1$ in Poisson intensity parameters $(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$:
$\lambda_1 > \lambda_3 = 0$. -/
def HasAllOldVaxRates (lam : Fin 4 → ℝ≥0) : Prop :=
  lam 2 = 0 ∧ 0 < lam 0

lemma hasAllOldVaxRates_def (lam : Fin 4 → ℝ≥0) :
    HasAllOldVaxRates lam = (lam 2 = 0 ∧ 0 < lam 0) := by
  unfold HasAllOldVaxRates; rfl

@[simp]
lemma hasAllOldVaxRates_iff (lam : Fin 4 → ℝ≥0) :
    HasAllOldVaxRates lam ↔ lam 2 = 0 ∧ 0 < lam 0 := by
  rw [hasAllOldVaxRates_def]

/-- Hypothesis $S_2$ in Poisson intensity parameters: $\lambda_4 > \lambda_3 = 0$. -/
def HasAllUnvaxYoungRates (lam : Fin 4 → ℝ≥0) : Prop :=
  lam 2 = 0 ∧ 0 < lam 3

lemma hasAllUnvaxYoungRates_def (lam : Fin 4 → ℝ≥0) :
    HasAllUnvaxYoungRates lam = (lam 2 = 0 ∧ 0 < lam 3) := by
  unfold HasAllUnvaxYoungRates; rfl

@[simp]
lemma hasAllUnvaxYoungRates_iff (lam : Fin 4 → ℝ≥0) :
    HasAllUnvaxYoungRates lam ↔ lam 2 = 0 ∧ 0 < lam 3 := by
  rw [hasAllUnvaxYoungRates_def]

/-- Hypothesis $S_1$ in multinomial probability parameters
$(\theta_1, \theta_2, \theta_3, \theta_4)$: $\theta_1 > \theta_3 = 0$. -/
def HasAllOldVaxProb (θ : StdSimplex ℝ≥0 (Fin 4)) : Prop :=
  θ.weights 2 = 0 ∧ 0 < θ.weights 0

lemma hasAllOldVaxProb_def (θ : StdSimplex ℝ≥0 (Fin 4)) :
    HasAllOldVaxProb θ = (θ.weights 2 = 0 ∧ 0 < θ.weights 0) := by
  unfold HasAllOldVaxProb; rfl

@[simp]
lemma hasAllOldVaxProb_iff (θ : StdSimplex ℝ≥0 (Fin 4)) :
    HasAllOldVaxProb θ ↔ θ.weights 2 = 0 ∧ 0 < θ.weights 0 := by
  rw [hasAllOldVaxProb_def]

/-- Hypothesis $S_2$ in multinomial probability parameters: $\theta_4 > \theta_3 = 0$. -/
def HasAllUnvaxYoungProb (θ : StdSimplex ℝ≥0 (Fin 4)) : Prop :=
  θ.weights 2 = 0 ∧ 0 < θ.weights 3

lemma hasAllUnvaxYoungProb_def (θ : StdSimplex ℝ≥0 (Fin 4)) :
    HasAllUnvaxYoungProb θ = (θ.weights 2 = 0 ∧ 0 < θ.weights 3) := by
  unfold HasAllUnvaxYoungProb; rfl

@[simp]
lemma hasAllUnvaxYoungProb_iff (θ : StdSimplex ℝ≥0 (Fin 4)) :
    HasAllUnvaxYoungProb θ ↔ θ.weights 2 = 0 ∧ 0 < θ.weights 3 := by
  rw [hasAllUnvaxYoungProb_def]

end LogicalEquivalence

section Likelihoods

/-- Hypergeometric likelihood
$L(N_1,\ldots,N_4) = \binom{N_1}{n_1}\cdots\binom{N_4}{n_4} / \binom{N}{n}$, defined as the
singleton probability of `k` under `TauCeti.Probability.multivariateHypergeometricMeasure`. -/
noncomputable def hypergeomLikelihood (N k : Fin 4 → ℕ) : ℝ :=
  (TauCeti.Probability.multivariateHypergeometricMeasure N (∑ i, k i)).real {k}

lemma hypergeomLikelihood_def (N k : Fin 4 → ℕ) :
    hypergeomLikelihood N k =
      (TauCeti.Probability.multivariateHypergeometricMeasure N (∑ i, k i)).real {k} := by
  unfold hypergeomLikelihood; rfl

@[simp]
lemma hypergeomLikelihood_apply (N k : Fin 4 → ℕ) :
    hypergeomLikelihood N k =
      (∏ i : Fin 4, ((N i).choose (k i) : ℝ)) /
        ((∑ i : Fin 4, N i).choose (∑ i : Fin 4, k i) : ℝ) := by
  simp [hypergeomLikelihood_def,
    TauCeti.Probability.multivariateHypergeometricMeasure_real_singleton]

/-- Independent Poisson likelihood $L(\lambda_1,\ldots,\lambda_4) = \prod_{i=1}^4 P(Y_i = n_i)$
where $Y_i \sim \mathrm{Poisson}(c \lambda_i)$, defined via `ProbabilityTheory.poissonMeasure`. -/
noncomputable def poissonLikelihood (c : ℝ≥0) (lam : Fin 4 → ℝ≥0) (k : Fin 4 → ℕ) : ℝ :=
  ∏ i : Fin 4, (ProbabilityTheory.poissonMeasure (c * lam i)).real {k i}

lemma poissonLikelihood_def (c : ℝ≥0) (lam : Fin 4 → ℝ≥0) (k : Fin 4 → ℕ) :
    poissonLikelihood c lam k =
      ∏ i : Fin 4, (ProbabilityTheory.poissonMeasure (c * lam i)).real {k i} := by
  unfold poissonLikelihood; rfl

@[simp]
lemma poissonLikelihood_apply (c : ℝ≥0) (lam : Fin 4 → ℝ≥0) (k : Fin 4 → ℕ) :
    poissonLikelihood c lam k =
      ∏ i : Fin 4,
        (Real.exp (-((c : ℝ) * (lam i : ℝ))) *
          ((c : ℝ) * (lam i : ℝ)) ^ k i / (k i).factorial) := by
  simp [poissonLikelihood_def, ProbabilityTheory.poissonMeasure_real_singleton]

/-- Multinomial likelihood $L(\theta_1,\ldots,\theta_4)$ under sampling plan A, defined as the
singleton probability of `k` under `TauCeti.Probability.multinomialMeasure`. -/
noncomputable def multinomLikelihood (θ : StdSimplex ℝ≥0 (Fin 4)) (k : Fin 4 → ℕ) : ℝ :=
  (TauCeti.Probability.multinomialMeasure (∑ i, k i) θ).real {k}

lemma multinomLikelihood_def (θ : StdSimplex ℝ≥0 (Fin 4)) (k : Fin 4 → ℕ) :
    multinomLikelihood θ k =
      (TauCeti.Probability.multinomialMeasure (∑ i, k i) θ).real {k} := by
  unfold multinomLikelihood; rfl

@[simp]
lemma multinomLikelihood_apply (θ : StdSimplex ℝ≥0 (Fin 4)) (k : Fin 4 → ℕ) :
    multinomLikelihood θ k =
      (((∑ i : Fin 4, k i).factorial : ℝ) / (∏ i : Fin 4, ((k i).factorial : ℝ))) *
        (∏ i : Fin 4, (θ.weights i : ℝ) ^ k i) := by
  simp [multinomLikelihood_def, TauCeti.Probability.multinomialMeasure_real_singleton]

/-- Conditional probability $p_B = \theta_4 / (\theta_2 + \theta_4)$ of being unvaccinated among
young individuals under sampling plan B (totalized to $0$ when $\theta_2 + \theta_4 = 0$). -/
noncomputable def planBProb (θ : StdSimplex ℝ≥0 (Fin 4)) : ℝ :=
  (θ.weights 3 : ℝ) / ((θ.weights 1 : ℝ) + (θ.weights 3 : ℝ))

lemma planBProb_def (θ : StdSimplex ℝ≥0 (Fin 4)) :
    planBProb θ = (θ.weights 3 : ℝ) / ((θ.weights 1 : ℝ) + (θ.weights 3 : ℝ)) := by
  unfold planBProb; rfl

lemma planBProb_nonneg (θ : StdSimplex ℝ≥0 (Fin 4)) : 0 ≤ planBProb θ := by
  rw [planBProb_def]
  positivity

lemma planBProb_le_one (θ : StdSimplex ℝ≥0 (Fin 4)) : planBProb θ ≤ 1 := by
  rw [planBProb_def]
  have h1 : (0 : ℝ) ≤ θ.weights 1 := (θ.weights 1).coe_nonneg
  have h3 : (0 : ℝ) ≤ θ.weights 3 := (θ.weights 3).coe_nonneg
  by_cases hsum : (θ.weights 1 : ℝ) + (θ.weights 3 : ℝ) = 0
  · simp [hsum]
  · rw [div_le_one (lt_of_le_of_ne (add_nonneg h1 h3) (Ne.symm hsum))]
    linarith

/-- Conditional probability $p_B$ packaged in `unitInterval` (`I`). -/
noncomputable def planBUnit (θ : StdSimplex ℝ≥0 (Fin 4)) : I :=
  ⟨planBProb θ, planBProb_nonneg θ, planBProb_le_one θ⟩

@[simp]
lemma coe_planBUnit (θ : StdSimplex ℝ≥0 (Fin 4)) : (planBUnit θ : ℝ) = planBProb θ := by
  unfold planBUnit; rfl

/-- Binomial likelihood $L_B(\theta; m, n)$ of observing $m$ unvaccinated individuals among $n$
randomly sampled young individuals under sampling plan B, via `ProbabilityTheory.binomial`. -/
noncomputable def planBLikelihood (θ : StdSimplex ℝ≥0 (Fin 4)) (n m : ℕ) : ℝ :=
  (ProbabilityTheory.binomial n (planBUnit θ)).real {m}

lemma planBLikelihood_def (θ : StdSimplex ℝ≥0 (Fin 4)) (n m : ℕ) :
    planBLikelihood θ n m = (ProbabilityTheory.binomial n (planBUnit θ)).real {m} := by
  unfold planBLikelihood; rfl

@[simp]
lemma planBLikelihood_self (θ : StdSimplex ℝ≥0 (Fin 4)) (n : ℕ) :
    planBLikelihood θ n n = (planBProb θ) ^ n := by
  simp [planBLikelihood_def, ProbabilityTheory.binomial_real_self]

/-- Conditional probability $p_C = \theta_4 / (\theta_3 + \theta_4)$ of being young among
unvaccinated individuals under sampling plan C (totalized to $0$ when $\theta_3 + \theta_4 = 0$). -/
noncomputable def planCProb (θ : StdSimplex ℝ≥0 (Fin 4)) : ℝ :=
  (θ.weights 3 : ℝ) / ((θ.weights 2 : ℝ) + (θ.weights 3 : ℝ))

lemma planCProb_def (θ : StdSimplex ℝ≥0 (Fin 4)) :
    planCProb θ = (θ.weights 3 : ℝ) / ((θ.weights 2 : ℝ) + (θ.weights 3 : ℝ)) := by
  unfold planCProb; rfl

lemma planCProb_nonneg (θ : StdSimplex ℝ≥0 (Fin 4)) : 0 ≤ planCProb θ := by
  rw [planCProb_def]
  positivity

lemma planCProb_le_one (θ : StdSimplex ℝ≥0 (Fin 4)) : planCProb θ ≤ 1 := by
  rw [planCProb_def]
  have h2 : (0 : ℝ) ≤ θ.weights 2 := (θ.weights 2).coe_nonneg
  have h3 : (0 : ℝ) ≤ θ.weights 3 := (θ.weights 3).coe_nonneg
  by_cases hsum : (θ.weights 2 : ℝ) + (θ.weights 3 : ℝ) = 0
  · simp [hsum]
  · rw [div_le_one (lt_of_le_of_ne (add_nonneg h2 h3) (Ne.symm hsum))]
    linarith

/-- Conditional probability $p_C$ packaged in `unitInterval` (`I`). -/
noncomputable def planCUnit (θ : StdSimplex ℝ≥0 (Fin 4)) : I :=
  ⟨planCProb θ, planCProb_nonneg θ, planCProb_le_one θ⟩

@[simp]
lemma coe_planCUnit (θ : StdSimplex ℝ≥0 (Fin 4)) : (planCUnit θ : ℝ) = planCProb θ := by
  unfold planCUnit; rfl

/-- Binomial likelihood $L_C(\theta; m, n)$ of observing $m$ young individuals among $n$ randomly
sampled unvaccinated individuals under sampling plan C, via `ProbabilityTheory.binomial`. -/
noncomputable def planCLikelihood (θ : StdSimplex ℝ≥0 (Fin 4)) (n m : ℕ) : ℝ :=
  (ProbabilityTheory.binomial n (planCUnit θ)).real {m}

lemma planCLikelihood_def (θ : StdSimplex ℝ≥0 (Fin 4)) (n m : ℕ) :
    planCLikelihood θ n m = (ProbabilityTheory.binomial n (planCUnit θ)).real {m} := by
  unfold planCLikelihood; rfl

@[simp]
lemma planCLikelihood_self (θ : StdSimplex ℝ≥0 (Fin 4)) (n : ℕ) :
    planCLikelihood θ n n = (planCProb θ) ^ n := by
  simp [planCLikelihood_def, ProbabilityTheory.binomial_real_self]

end Likelihoods

section MaximumLikelihood

/-- `θhat` is a maximum likelihood estimator (maximizer of `L`) over the constrained parameter
set `S`. -/
def IsMLEOn {α : Type*} (S : Set α) (L : α → ℝ) (θhat : α) : Prop :=
  θhat ∈ S ∧ ∀ θ ∈ S, L θ ≤ L θhat

lemma isMLEOn_def {α : Type*} (S : Set α) (L : α → ℝ) (θhat : α) :
    IsMLEOn S L θhat = (θhat ∈ S ∧ ∀ θ ∈ S, L θ ≤ L θhat) := by
  unfold IsMLEOn; rfl

@[simp]
lemma isMLEOn_iff {α : Type*} (S : Set α) (L : α → ℝ) (θhat : α) :
    IsMLEOn S L θhat ↔ θhat ∈ S ∧ ∀ θ ∈ S, L θ ≤ L θhat := by
  rw [isMLEOn_def]

/-- `θhat` is the unique maximum likelihood estimator of `L` over `S`. -/
def IsUniqueMLEOn {α : Type*} (S : Set α) (L : α → ℝ) (θhat : α) : Prop :=
  θhat ∈ S ∧ ∀ θ ∈ S, θ ≠ θhat → L θ < L θhat

lemma isUniqueMLEOn_def {α : Type*} (S : Set α) (L : α → ℝ) (θhat : α) :
    IsUniqueMLEOn S L θhat = (θhat ∈ S ∧ ∀ θ ∈ S, θ ≠ θhat → L θ < L θhat) := by
  unfold IsUniqueMLEOn; rfl

@[simp]
lemma isUniqueMLEOn_iff {α : Type*} (S : Set α) (L : α → ℝ) (θhat : α) :
    IsUniqueMLEOn S L θhat ↔ θhat ∈ S ∧ ∀ θ ∈ S, θ ≠ θhat → L θ < L θhat := by
  rw [isUniqueMLEOn_def]

/-- Any unique MLE on `S` is in particular an MLE on `S`. -/
lemma IsUniqueMLEOn.isMLEOn {α : Type*} {S : Set α} {L : α → ℝ} {θhat : α}
    (h : IsUniqueMLEOn S L θhat) : IsMLEOn S L θhat :=
  ⟨h.1, fun θ hθ ↦ by
    by_cases heq : θ = θhat
    · subst heq; exact le_rfl
    · exact le_of_lt (h.2 θ hθ heq)⟩

end MaximumLikelihood

end Papers.arxiv_2107_02522
