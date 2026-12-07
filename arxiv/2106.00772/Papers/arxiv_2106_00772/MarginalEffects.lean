module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajad Khodadadian, Mohamed Nafea, AmirEmad
   Ghassami, Negar Kiyavash, "Information Theoretic Measures for Fairness-aware Feature
   Selection", arXiv:2106.00772 (v2), https://arxiv.org/abs/2106.00772. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00772.AccuracyDiscrimination
public import Papers.arxiv_2106_00772.ShapleyValue

/-!
# Marginal Accuracy and Discrimination Coefficients, Fairness-Utility Score, and Corollaries 1–3

This module formalizes Section 3 (`\label{sec:agg}`, Definition 5, Lemma 3 instantiations,
Corollaries 1–3 `\label{cor:1}`, and the fairness-utility
score $\mathcal{F}_i(\alpha)$) and Appendices E–G of Khodadadian, Nafea, Ghassami, and Kiyavash,
*Information Theoretic Measures for Fairness-aware Feature Selection* (`arXiv:2106.00772v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_00772.marginalAccCoeff`, `Papers.arxiv_2106_00772.marginalDiscrimCoeff`,
  `Papers.arxiv_2106_00772.fairnessUtilityScore`: marginal accuracy coefficient
  $\phi_i^{\mathrm{Acc}} = \phi_i(v^{\mathrm{Acc}})$, marginal discrimination coefficient
  $\phi_i^D = \phi_i(v^D)$, and fairness-utility score
  $\mathcal{F}_i(\alpha) = \phi_i^{\mathrm{Acc}} - \alpha \phi_i^D$, with efficiency identities
  (`sum_marginalAccCoeff_eq_accCoeff_univ`, `sum_marginalDiscrimCoeff_eq_discrimCoeff_univ`,
  `sum_fairnessUtilityScore_eq`) and Corollary 1 non-negativity theorems
  `marginalAccCoeff_nonneg` and `marginalDiscrimCoeff_nonneg`.
- `Papers.arxiv_2106_00772.cumMutualInfoGame`,
  `Papers.arxiv_2106_00772.marginalAccCoeff_eq_shapleyValue_cumMutualInfoGame`,
  `Papers.arxiv_2106_00772.marginalAccCoeff_eq_sum_mutualInfo_diff`,
  `Papers.arxiv_2106_00772.IsSingleParentOfLabel`,
  `Papers.arxiv_2106_00772.IsSingleParentOfLabel.marginalAccCoeff_le`,
  `Papers.arxiv_2106_00772.isSingleParentOfLabel_causal_of_uniqueParent`,
  `Papers.arxiv_2106_00772.corollary2_marginalAccCoeff_le_of_uniqueParent`: cumulative
  mutual-information game $u(S) = I_P(Y; A, X_S)$, change-of-variables identity, and probabilistic
  and causal-graph Corollary 2 single-parent marginal accuracy domination
  $\phi_j^{\mathrm{Acc}} \le \phi_a^{\mathrm{Acc}}$.
- `Papers.arxiv_2106_00772.IsSingleChildOfProt`,
  `Papers.arxiv_2106_00772.IsSingleChildOfProt.discrimCoeff_eq_of_mem`,
  `Papers.arxiv_2106_00772.IsSingleChildOfProt.marginalDiscrimCoeff_le`,
  `Papers.arxiv_2106_00772.isSingleChildOfProt_causal_of_dSeparated`,
  `Papers.arxiv_2106_00772.isSingleChildOfProt_causal_of_uniqueChild`,
  `Papers.arxiv_2106_00772.corollary3_marginalDiscrimCoeff_le_of_uniqueChild`: single-child
  blocking condition and probabilistic and causal-graph Corollary 3 single-child marginal
  discrimination domination $\phi_j^D \le \phi_d^D$.

## Source correspondence

In `main.tex`:
- Section 3, Definition 5, Lemma 3, and fairness-utility
  score $\mathcal{F}_i(\alpha)$: `marginalAccCoeff`, `marginalDiscrimCoeff`,
  `fairnessUtilityScore`, `fairnessUtilityScore_eq_shapleyValue`,
  `sum_marginalAccCoeff_eq_accCoeff_univ`, `sum_marginalAccCoeff_eq_condMutualInfoRVReal`,
  `sum_marginalDiscrimCoeff_eq_discrimCoeff_univ`, `sum_fairnessUtilityScore_eq`.
- Section 3 Corollary 1 and Appendix E:
  `marginalAccCoeff_nonneg`, `marginalDiscrimCoeff_nonneg`,
  `marginalAccCoeff_and_marginalDiscrimCoeff_nonneg`, `fairnessUtilityScore_anti`,
  `fairnessUtilityScore_le_marginalAccCoeff`.
- Section 3 Corollary 2 and Appendix F:
  `cumMutualInfoGame`, `marginalAccCoeff_eq_shapleyValue_cumMutualInfoGame`,
  `marginalAccCoeff_eq_sum_mutualInfo_diff`, `IsSingleParentOfLabel`,
  `IsSingleParentOfLabel.marginalAccCoeff_le`, `isSingleParentOfLabel_causal_of_uniqueParent`,
  `corollary2_marginalAccCoeff_le_of_uniqueParent`.
- Section 3 Corollary 3 and Appendix G:
  `IsSingleChildOfProt`, `IsSingleChildOfProt.discrimCoeff_eq_of_mem`,
  `IsSingleChildOfProt.marginalDiscrimCoeff_le`, `isSingleChildOfProt_causal_of_dSeparated`,
  `isSingleChildOfProt_causal_of_uniqueChild`, `corollary3_marginalDiscrimCoeff_le_of_uniqueChild`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set
namespace Papers.arxiv_2106_00772

/-! ### Singleton Feature Projection Equivalence Helpers -/

section SingletonHelpers

variable {Ω ι : Type*} {χ : ι → Type*} [∀ i, MeasurableSpace (χ i)]

/-- Measurable equivalence between a singleton feature projection $\prod_{i \in \{a\}} \chi_i$ and
the single coordinate space $\chi_a$. -/
def featureSingletonEquiv (a : ι) : (∀ i : ({a} : Finset ι), χ i.1) ≃ᵐ χ a where
  toFun x := x ⟨a, Finset.mem_singleton_self a⟩
  invFun v i := (Finset.mem_singleton.1 i.2).symm ▸ v
  left_inv x := by ext ⟨i, hi⟩; cases Finset.mem_singleton.1 hi; rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ι))
  measurable_invFun := by
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_; cases Finset.mem_singleton.1 hi; exact measurable_id

/-- Composing `featureSubset X {a}` with `featureSingletonEquiv a` recovers $X_a$. -/
@[simp] theorem featureSingletonEquiv_comp_featureSubset (X : ∀ i : ι, Ω → χ i) (a : ι) :
    featureSingletonEquiv a ∘ featureSubset X {a} = X a := by
  ext ω
  simp [featureSingletonEquiv]

/-- Composing `X a` with `(featureSingletonEquiv a).symm` recovers `featureSubset X {a}`. -/
@[simp] theorem featureSingletonEquiv_symm_comp_single (X : ∀ i : ι, Ω → χ i) (a : ι) :
    (featureSingletonEquiv (χ := χ) a).symm ∘ X a = featureSubset X {a} := by
  ext ω ⟨i, hi⟩
  cases Finset.mem_singleton.1 hi
  simp [featureSingletonEquiv]

/-- Mutual information with `featureSubset X {a}` on the right equals that with `X a`. -/
theorem mutualInfoRVReal_featureSubset_singleton_right {α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {Y : Ω → α} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hX : ∀ i, AEMeasurable (X i) P) (a : ι) :
    mutualInfoRVReal Y (featureSubset X {a}) P = mutualInfoRVReal Y (X a) P := by
  rw [← featureSingletonEquiv_comp_featureSubset X a]
  exact (mutualInfoRVReal_comp_equiv_right (featureSingletonEquiv a) hY
    (aemeasurable_featureSubset {a} hX)).symm

/-- Mutual information with `featureSubset X {a}` on the left equals that with `X a`. -/
theorem mutualInfoRVReal_featureSubset_singleton_left {α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : ∀ i : ι, Ω → χ i} {A : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hA : AEMeasurable A P) (a : ι) :
    mutualInfoRVReal (featureSubset X {a}) A P = mutualInfoRVReal (X a) A P := by
  rw [← featureSingletonEquiv_comp_featureSubset X a]
  exact (mutualInfoRVReal_comp_equiv_left (featureSingletonEquiv a)
    (aemeasurable_featureSubset {a} hX) hA).symm

/-- Conditional mutual information with `featureSubset X {a}` on the left equals that with `X a`. -/
theorem condMutualInfoRVReal_featureSubset_singleton_left {α β : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    [∀ i, Fintype (χ i)] [∀ i, MeasurableSingletonClass (χ i)]
    {X : ∀ i : ι, Ω → χ i} {A : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hA : AEMeasurable A P) (hY : AEMeasurable Y P) (a : ι) :
    condMutualInfoRVReal (featureSubset X {a}) A Y P = condMutualInfoRVReal (X a) A Y P := by
  rw [← featureSingletonEquiv_comp_featureSubset X a]
  exact (condMutualInfoRVReal_comp_equiv_left (featureSingletonEquiv a)
    (aemeasurable_featureSubset {a} hX) hA hY).symm

/-- Conditional mutual information conditioned on `featureSubset X {a}` equals that conditioned on
`X a`. -/
theorem condMutualInfoRVReal_featureSubset_singleton_right {α β : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    [∀ i, Fintype (χ i)] [∀ i, MeasurableSingletonClass (χ i)]
    {U : Ω → α} {V : Ω → β} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hX : ∀ i, AEMeasurable (X i) P) (a : ι) :
    condMutualInfoRVReal U V (featureSubset X {a}) P = condMutualInfoRVReal U V (X a) P := by
  rw [← featureSingletonEquiv_comp_featureSubset X a]
  exact (condMutualInfoRVReal_comp_equiv_right (featureSingletonEquiv a) hU hV
    (aemeasurable_featureSubset {a} hX)).symm

end SingletonHelpers

/-! ### Section 3: Marginal Accuracy and Discrimination Coefficients and Fairness-Utility Score -/

section MarginalCoefficients

variable {Ω αY αA ι : Type*} [MeasurableSpace Ω]
  [MeasurableSpace αY] [Fintype αY] [MeasurableSpace αA] [Fintype αA]
  [DecidableEq ι] [Fintype ι] {χ : ι → Type*} [∀ i, Fintype (χ i)] [∀ i, MeasurableSpace (χ i)]

/-- **Marginal accuracy coefficient** $\phi_i^{\mathrm{Acc}} = \phi_i(v^{\mathrm{Acc}})$ of feature
$i \in \iota$, defined as the Shapley value of `accCoeff Y A X P`. -/
def marginalAccCoeff (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (i : ι) : ℝ := shapleyValue (accCoeff Y A X P) i

/-- Definitional unfolding of `marginalAccCoeff`. -/
lemma marginalAccCoeff_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (i : ι) : marginalAccCoeff Y A X P i = shapleyValue (accCoeff Y A X P) i := by
  rw [marginalAccCoeff]

/-- Explicit Shapley sum expansion of `marginalAccCoeff`. -/
@[simp, grind =]
theorem marginalAccCoeff_apply (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (i : ι) : marginalAccCoeff Y A X P i =
      ∑ T ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card ι) T.card *
          (accCoeff Y A X P (insert i T) - accCoeff Y A X P T) :=
  CooperativeGame.shapleyValue_def (accCoeff Y A X P) i

/-- **Marginal discrimination coefficient** $\phi_i^D = \phi_i(v^D)$ of feature $i \in \iota$,
defined as the Shapley value of `discrimCoeff Y A X P`. -/
def marginalDiscrimCoeff (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (i : ι) : ℝ := shapleyValue (discrimCoeff Y A X P) i

/-- Definitional unfolding of `marginalDiscrimCoeff`. -/
lemma marginalDiscrimCoeff_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (i : ι) : marginalDiscrimCoeff Y A X P i = shapleyValue (discrimCoeff Y A X P) i := by
  rw [marginalDiscrimCoeff]

/-- Explicit Shapley sum expansion of `marginalDiscrimCoeff`. -/
@[simp, grind =]
theorem marginalDiscrimCoeff_apply (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (i : ι) : marginalDiscrimCoeff Y A X P i =
      ∑ T ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card ι) T.card *
          (discrimCoeff Y A X P (insert i T) - discrimCoeff Y A X P T) :=
  CooperativeGame.shapleyValue_def (discrimCoeff Y A X P) i

/-- **Fairness-utility score** $\mathcal{F}_i(\alpha) = \phi_i^{\mathrm{Acc}} - \alpha \phi_i^D$ of
feature $i \in \iota$ with tradeoff hyperparameter $\alpha \in \mathbb{R}$. -/
def fairnessUtilityScore (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (α : ℝ) (i : ι) : ℝ := marginalAccCoeff Y A X P i - α * marginalDiscrimCoeff Y A X P i

/-- Definitional unfolding of `fairnessUtilityScore`. -/
lemma fairnessUtilityScore_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (α : ℝ) (i : ι) : fairnessUtilityScore Y A X P α i =
      marginalAccCoeff Y A X P i - α * marginalDiscrimCoeff Y A X P i := by
  rw [fairnessUtilityScore]

/-- At tradeoff parameter $\alpha = 0$, $\mathcal{F}_i(0) = \phi_i^{\mathrm{Acc}}$. -/
@[simp, grind =]
theorem fairnessUtilityScore_zero (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (i : ι) : fairnessUtilityScore Y A X P 0 i = marginalAccCoeff Y A X P i := by
  simp [fairnessUtilityScore_def]

/-- By linearity of the Shapley value, $\mathcal{F}_i(\alpha)$ is the Shapley value of the combined
characteristic game $S \mapsto v^{\mathrm{Acc}}(X_S) - \alpha v^D(X_S)$. -/
theorem fairnessUtilityScore_eq_shapleyValue (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i)
    (P : Measure Ω) (α : ℝ) (i : ι) : fairnessUtilityScore Y A X P α i =
      shapleyValue (fun S ↦ accCoeff Y A X P S - α * discrimCoeff Y A X P S) i := by
  rw [shapleyValue_sub_apply, shapleyValue_mul_const, ← marginalAccCoeff_def,
    ← marginalDiscrimCoeff_def, ← fairnessUtilityScore_def]

/-- When $\phi_i^D \ge 0$, the fairness-utility score $\mathcal{F}_i(\alpha)$ is antitone in
$\alpha$. -/
theorem fairnessUtilityScore_anti_of_nonneg {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} {i : ι} (hD : 0 ≤ marginalDiscrimCoeff Y A X P i) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    fairnessUtilityScore Y A X P α₂ i ≤ fairnessUtilityScore Y A X P α₁ i := by
  rw [fairnessUtilityScore_def, fairnessUtilityScore_def]
  linarith [mul_le_mul_of_nonneg_right hα hD]

/-- Symmetry of the marginal accuracy coefficient across interchangeable features $i, j$. -/
theorem marginalAccCoeff_eq_of_symmetric {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} {i j : ι}
    (h : ∀ T : Finset ι, i ∉ T → j ∉ T →
      accCoeff Y A X P (insert i T) = accCoeff Y A X P (insert j T)) :
    marginalAccCoeff Y A X P i = marginalAccCoeff Y A X P j :=
  CooperativeGame.shapleyValue_eq_of_symmetric h

/-- Symmetry of the marginal discrimination coefficient across interchangeable features $i, j$. -/
theorem marginalDiscrimCoeff_eq_of_symmetric {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} {i j : ι}
    (h : ∀ T : Finset ι, i ∉ T → j ∉ T →
      discrimCoeff Y A X P (insert i T) = discrimCoeff Y A X P (insert j T)) :
    marginalDiscrimCoeff Y A X P i = marginalDiscrimCoeff Y A X P j :=
  CooperativeGame.shapleyValue_eq_of_symmetric h

variable [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
  [∀ i, MeasurableSingletonClass (χ i)]

/-- **Total-aggregation efficiency for the marginal accuracy coefficient**:
$\sum_{i \in \iota} \phi_i^{\mathrm{Acc}} = v^{\mathrm{Acc}}(X^n)$. -/
theorem sum_marginalAccCoeff_eq_accCoeff_univ {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    ∑ i : ι, marginalAccCoeff Y A X P i = accCoeff Y A X P Finset.univ := by
  simp only [marginalAccCoeff_def, CooperativeGame.sum_shapleyValue_eq,
    accCoeff_empty hY hA hX, sub_zero]

/-- The sum of the marginal accuracy coefficients equals $I_P(Y; X^n \mid A)$. -/
theorem sum_marginalAccCoeff_eq_condMutualInfoRVReal {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    ∑ i : ι, marginalAccCoeff Y A X P i = condMutualInfoRVReal Y (featureAll X) A P := by
  rw [sum_marginalAccCoeff_eq_accCoeff_univ hY hA hX, accCoeff_univ hY hA hX]

omit [MeasurableSingletonClass αY] in
/-- **Total-aggregation efficiency for the marginal discrimination coefficient**:
$\sum_{i \in \iota} \phi_i^D = v^D(X^n)$. -/
theorem sum_marginalDiscrimCoeff_eq_discrimCoeff_univ {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    ∑ i : ι, marginalDiscrimCoeff Y A X P i = discrimCoeff Y A X P Finset.univ := by
  simp only [marginalDiscrimCoeff_def, CooperativeGame.sum_shapleyValue_eq,
    discrimCoeff_empty hA hX, sub_zero]

/-- **Total-aggregation efficiency for the fairness-utility score**:
$\sum_{i \in \iota} \mathcal{F}_i(\alpha) = v^{\mathrm{Acc}}(X^n) - \alpha v^D(X^n)$. -/
theorem sum_fairnessUtilityScore_eq {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) (α : ℝ) :
    ∑ i : ι, fairnessUtilityScore Y A X P α i =
      accCoeff Y A X P Finset.univ - α * discrimCoeff Y A X P Finset.univ := by
  simp only [fairnessUtilityScore_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_marginalAccCoeff_eq_accCoeff_univ hY hA hX,
    sum_marginalDiscrimCoeff_eq_discrimCoeff_univ hA hX]

/-! ### Section 3 Corollary 1 and Appendix E: Non-Negativity of Marginal Coefficients -/

/-- **Non-negativity of the marginal accuracy coefficient**: $0 \le \phi_i^{\mathrm{Acc}}$. -/
theorem marginalAccCoeff_nonneg {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    0 ≤ marginalAccCoeff Y A X P i :=
  shapleyValue_nonneg_of_monotone (monotone_accCoeff hY hA hX) i

/-- **Non-negativity of the marginal discrimination coefficient**: $0 \le \phi_i^D$. -/
theorem marginalDiscrimCoeff_nonneg {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    0 ≤ marginalDiscrimCoeff Y A X P i :=
  shapleyValue_nonneg_of_monotone (monotone_discrimCoeff hY hA hX) i

/-- **Combined non-negativity of the marginal accuracy and discrimination coefficients**:
$0 \le \phi_i^{\mathrm{Acc}}$ and $0 \le \phi_i^D$ for all $i \in \iota$. -/
theorem marginalAccCoeff_and_marginalDiscrimCoeff_nonneg {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    0 ≤ marginalAccCoeff Y A X P i ∧ 0 ≤ marginalDiscrimCoeff Y A X P i :=
  ⟨marginalAccCoeff_nonneg hY hA hX i, marginalDiscrimCoeff_nonneg hY hA hX i⟩

/-- Antitonicity of the fairness-utility score $\mathcal{F}_i(\alpha)$ in $\alpha$. -/
theorem fairnessUtilityScore_anti {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (i : ι) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    fairnessUtilityScore Y A X P α₂ i ≤ fairnessUtilityScore Y A X P α₁ i :=
  fairnessUtilityScore_anti_of_nonneg (marginalDiscrimCoeff_nonneg hY hA hX i) hα

/-- For $\alpha \ge 0$, $\mathcal{F}_i(\alpha) \le \phi_i^{\mathrm{Acc}}$. -/
theorem fairnessUtilityScore_le_marginalAccCoeff {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {α : ℝ} (hα : 0 ≤ α) (i : ι) :
    fairnessUtilityScore Y A X P α i ≤ marginalAccCoeff Y A X P i := by
  simpa [fairnessUtilityScore_zero] using fairnessUtilityScore_anti hY hA hX i hα

end MarginalCoefficients

/-! ### Section 3 Corollary 2 and Appendix F: Cumulative Mutual Information and Single Parent -/

section SingleParentAccuracy

variable {Ω αY αA ι : Type*} [MeasurableSpace Ω]
  [MeasurableSpace αY] [MeasurableSpace αA] {χ : ι → Type*} [∀ i, MeasurableSpace (χ i)]

/-- **Cumulative mutual-information game** $u(S) = I_P(Y; A, X_S)$ for $S \subseteq \iota$. -/
def cumMutualInfoGame (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) : ℝ := mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X S ω)) P

/-- Definitional unfolding of `cumMutualInfoGame`. -/
lemma cumMutualInfoGame_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) : cumMutualInfoGame Y A X P S =
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X S ω)) P := by
  rw [cumMutualInfoGame]

/-- Evaluation of `cumMutualInfoGame` at a feature subset $S$. -/
@[simp, grind =]
theorem cumMutualInfoGame_apply (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) : cumMutualInfoGame Y A X P S =
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X S ω)) P := by
  rw [cumMutualInfoGame]

/-- The cumulative mutual-information game is always non-negative. -/
theorem cumMutualInfoGame_nonneg (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) : 0 ≤ cumMutualInfoGame Y A X P S := mutualInfoRVReal_nonneg _ _ _

/-- On the full feature set $\mathrm{univ}$, `cumMutualInfoGame` evaluates to $I_P(Y; A, X^n)$. -/
theorem cumMutualInfoGame_univ [Fintype ι] {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    cumMutualInfoGame Y A X P Finset.univ =
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P := by
  let e := (MeasurableEquiv.refl αA).prodCongr (featureUnivEquiv (χ := χ))
  rw [cumMutualInfoGame_def, ← mutualInfoRVReal_comp_equiv_right e hY
    (hA.prodMk (aemeasurable_featureSubset Finset.univ hX))]
  congr 1
  refine funext fun ω ↦ Prod.ext rfl ?_
  exact congrFun (featureUnivEquiv_comp_featureSubset_univ X) ω

/-- Monotonicity of `cumMutualInfoGame`: for $S_1 \subseteq S_2$,
$I_P(Y; A, X_{S_1}) \le I_P(Y; A, X_{S_2})$. -/
theorem cumMutualInfoGame_mono [Finite αY] [Finite αA] [∀ i, Finite (χ i)]
    [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
    [∀ i, MeasurableSingletonClass (χ i)]
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    cumMutualInfoGame Y A X P S₁ ≤ cumMutualInfoGame Y A X P S₂ := by
  rw [cumMutualInfoGame_def, cumMutualInfoGame_def,
    show (fun ω ↦ (A ω, featureSubset X S₁ ω)) =
        Prod.map id (featureRestrict hS) ∘ (fun ω ↦ (A ω, featureSubset X S₂ ω)) by
      refine funext fun ω ↦ Prod.ext rfl ?_
      exact (congrFun (featureRestrict_comp_featureSubset X hS) ω).symm]
  exact mutualInfoRVReal_comp_right_le hY
    (hA.prodMk (aemeasurable_featureSubset S₂ hX))
    (measurable_id.prodMap (measurable_featureRestrict hS))

/-- `cumMutualInfoGame Y A X P` is a monotone set function on `Finset ι`. -/
theorem monotone_cumMutualInfoGame [Finite αY] [Finite αA] [∀ i, Finite (χ i)]
    [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
    [∀ i, MeasurableSingletonClass (χ i)]
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    Monotone (cumMutualInfoGame Y A X P) :=
  fun _ _ hS ↦ cumMutualInfoGame_mono hY hA hX hS

variable [Fintype αY] [Fintype αA] [DecidableEq ι] [Fintype ι] [∀ i, Fintype (χ i)]

/-- **Single-parent sufficiency condition for the true label $Y$**: feature $X_a$ is the single
parent of $Y$ if $I_P(Y; A, X_{\{a\}^c} \mid X_{\{a\}}) = 0$. -/
def IsSingleParentOfLabel (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (a : ι) : Prop :=
  condMutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X ({a}ᶜ : Finset ι) ω))
    (featureSubset X ({a} : Finset ι)) P = 0

/-- Definitional unfolding of `IsSingleParentOfLabel`. -/
lemma isSingleParentOfLabel_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (a : ι) : IsSingleParentOfLabel Y A X P a ↔
      condMutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X ({a}ᶜ : Finset ι) ω))
        (featureSubset X ({a} : Finset ι)) P = 0 := Iff.rfl

variable [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
  [∀ i, MeasurableSingletonClass (χ i)]

/-- **Complement-game representation of the accuracy coefficient**:
$v^{\mathrm{Acc}}(X_S) = u(\iota) - u(S^c)$ where $u(T) = I_P(Y; A, X_T)$. -/
theorem accCoeff_eq_cumMutualInfoGame_compl_sub {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) : accCoeff Y A X P S =
      cumMutualInfoGame Y A X P Finset.univ - cumMutualInfoGame Y A X P Sᶜ :=
  accCoeff_eq_mutualInfo_subset_sub hY hA hX S

/-- **Change-of-variables identity for the marginal accuracy coefficient**:
$\phi_i^{\mathrm{Acc}} = \phi_i(u)$ where $u(S) = I_P(Y; A, X_S)$. -/
theorem marginalAccCoeff_eq_shapleyValue_cumMutualInfoGame {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    marginalAccCoeff Y A X P i = shapleyValue (cumMutualInfoGame Y A X P) i := by
  rw [marginalAccCoeff_def,
    show accCoeff Y A X P = fun S ↦
        cumMutualInfoGame Y A X P Finset.univ - cumMutualInfoGame Y A X P Sᶜ by
      ext S; exact accCoeff_eq_cumMutualInfoGame_compl_sub hY hA hX S]
  exact shapleyValue_compl_sub (cumMutualInfoGame Y A X P) i

/-- **Explicit mutual-information difference expansion of the marginal accuracy coefficient**:
$\phi_i^{\mathrm{Acc}} = \sum_{S \subseteq \iota \setminus \{i\}} w(S) [I_P(Y; A, X_{S \cup \{i\}})
- I_P(Y; A, X_S)]$. -/
theorem marginalAccCoeff_eq_sum_mutualInfo_diff {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    marginalAccCoeff Y A X P i =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card ι) S.card *
          (mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X (insert i S) ω)) P -
            mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X S ω)) P) := by
  rw [marginalAccCoeff_eq_shapleyValue_cumMutualInfoGame hY hA hX i]
  simp only [CooperativeGame.shapleyValue_def, cumMutualInfoGame_apply]

/-- Characterization of `IsSingleParentOfLabel` conditioning directly on $X_a$. -/
theorem isSingleParentOfLabel_iff_condMutualInfoRVReal_single {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) (a : ι) :
    IsSingleParentOfLabel Y A X P a ↔
      condMutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X ({a}ᶜ : Finset ι) ω)) (X a) P = 0 := by
  rw [isSingleParentOfLabel_def, condMutualInfoRVReal_featureSubset_singleton_right hY
    (hA.prodMk (aemeasurable_featureSubset {a}ᶜ hX)) hX a]

/-- If $X_a$ is the single parent of $Y$ and $a \in S$, then
$I_P(Y; A, X_S) = I_P(Y; A, X_{\mathrm{univ}})$. -/
theorem IsSingleParentOfLabel.cumMutualInfoGame_eq_of_mem {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {a : ι} (ha : IsSingleParentOfLabel Y A X P a) {S : Finset ι} (haS : a ∈ S) :
    cumMutualInfoGame Y A X P S = cumMutualInfoGame Y A X P Finset.univ := by
  have h1 := (mutualInfoRVReal_featureSubset_eq_of_condMutualInfoRVReal_eq_zero hY hA hX ha
    (Finset.singleton_subset_iff.2 haS)).2
  rw [cumMutualInfoGame_def, h1, cumMutualInfoGame_univ hY hA hX]

/-- If $X_a$ is the single parent of $Y$ and $a \in S$, then $I_P(Y; A, X_S) = I_P(Y; X_a)$. -/
theorem IsSingleParentOfLabel.cumMutualInfoGame_eq_mutualInfoRVReal_single {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {a : ι} (ha : IsSingleParentOfLabel Y A X P a) {S : Finset ι} (haS : a ∈ S) :
    cumMutualInfoGame Y A X P S = mutualInfoRVReal Y (X a) P := by
  have hS := (mutualInfoRVReal_featureSubset_eq_of_condMutualInfoRVReal_eq_zero hY hA hX ha
    (Finset.singleton_subset_iff.2 haS)).2
  have ha1 := (mutualInfoRVReal_featureSubset_eq_of_condMutualInfoRVReal_eq_zero hY hA hX ha
    Finset.Subset.rfl).1
  rw [cumMutualInfoGame_def, hS, ← ha1, mutualInfoRVReal_featureSubset_singleton_right hY hX a]

/-- If $X_a$ is the single parent of $Y$ and $a \in S$, then
$I_P(Y; A, X_{S \cup \{j\}}) = I_P(Y; A, X_S)$ for every $j \in \iota$. -/
theorem IsSingleParentOfLabel.cumMutualInfoGame_insert_eq_of_mem {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {a : ι} (ha : IsSingleParentOfLabel Y A X P a) {S : Finset ι} (haS : a ∈ S) (j : ι) :
    cumMutualInfoGame Y A X P (insert j S) = cumMutualInfoGame Y A X P S := by
  rw [ha.cumMutualInfoGame_eq_of_mem hY hA hX (Finset.mem_insert_of_mem haS),
    ha.cumMutualInfoGame_eq_of_mem hY hA hX haS]

/-- If $X_a$ is the single parent of $Y$, then
$I_P(Y; A, X_{S \cup \{j\}}) \le I_P(Y; A, X_{S \cup \{a\}})$ for all $S$ and $j$. -/
theorem IsSingleParentOfLabel.cumMutualInfoGame_le_insert {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {a : ι} (ha : IsSingleParentOfLabel Y A X P a) (S : Finset ι) (j : ι) :
    cumMutualInfoGame Y A X P (insert j S) ≤ cumMutualInfoGame Y A X P (insert a S) := by
  rw [ha.cumMutualInfoGame_eq_of_mem hY hA hX (Finset.mem_insert_self a S)]
  exact cumMutualInfoGame_mono hY hA hX (Finset.subset_univ (insert j S))

/-- **Single-parent marginal accuracy domination**: if $X_a$ is the single parent of $Y$, then
$\phi_j^{\mathrm{Acc}} \le \phi_a^{\mathrm{Acc}}$ for all $j \in \iota$. -/
theorem IsSingleParentOfLabel.marginalAccCoeff_le {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {a : ι} (ha : IsSingleParentOfLabel Y A X P a) (j : ι) :
    marginalAccCoeff Y A X P j ≤ marginalAccCoeff Y A X P a := by
  rw [marginalAccCoeff_eq_shapleyValue_cumMutualInfoGame hY hA hX j,
    marginalAccCoeff_eq_shapleyValue_cumMutualInfoGame hY hA hX a]
  exact shapleyValue_le_of_dominant_player (monotone_cumMutualInfoGame hY hA hX)
    (fun _ _ haT ↦ ha.cumMutualInfoGame_insert_eq_of_mem hY hA hX haT j)
    (fun T _ ↦ ha.cumMutualInfoGame_le_insert hY hA hX T j)

end SingleParentAccuracy

/-! ### Causal-Graph Corollary 2 -/

private lemma disjoint_label_prot_compl_featureNodeSet {ι : Type*} [DecidableEq ι] [Fintype ι]
    (S : Finset ι) :
    Disjoint ({CausalNode.label} : Set (CausalNode ι)) ({.prot} ∪ featureNodeSet Sᶜ) :=
  Set.disjoint_union_right.mpr ⟨by simp, disjoint_label_featureNodeSet Sᶜ⟩

private lemma disjoint_prot_compl_featureNodeSet_featureNodeSet {ι : Type*} [DecidableEq ι]
    [Fintype ι] (S : Finset ι) :
    Disjoint ({CausalNode.prot} ∪ featureNodeSet Sᶜ) (featureNodeSet S) :=
  Set.disjoint_union_left.mpr
    ⟨disjoint_prot_featureNodeSet S, (featureNodeSet_compl_disjoint S).symm⟩

private lemma featureSubset_causalFeature_eq {ι : Type*} {α : CausalNode ι → Type*}
    (S : Finset ι) :
    featureSubset (causalFeature (α := α)) S = causalFeatureSubset S := by
  ext x i
  rw [featureSubset_apply, causalFeature_apply, causalFeatureSubset_apply]

section CausalSingleParentCorollary2

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {α : CausalNode ι → Type*}
  [∀ u, Fintype (α u)] [∀ u, MeasurableSpace (α u)] [∀ u, MeasurableSingletonClass (α u)]
  {D : Digraph (CausalNode ι)} {p : (∀ u : CausalNode ι, α u) → ℝ}

/-- Under the directed global Markov property on a fairness causal DAG $D$, if `.feature a` is
the unique parent of `.label`, then $X_a$ satisfies `IsSingleParentOfLabel`. -/
theorem isSingleParentOfLabel_causal_of_uniqueParent
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {a : ι} (huniq : ∀ i, D.Adj (.feature i) .label → i = a) :
    IsSingleParentOfLabel causalLabel causalProt causalFeature hp.toPMF.toMeasure a := by
  rw [isSingleParentOfLabel_def, featureSubset_causalFeature_eq, featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalLabel_prot_compl_featureSubset_eq_zero_iff hp {a}]
  exact hM (disjoint_label_prot_compl_featureNodeSet {a})
    (disjoint_label_featureNodeSet {a})
    (disjoint_prot_compl_featureNodeSet_featureNodeSet {a})
    (hG.dSeparated_label_singleParent huniq)

/-- **Causal-graph Corollary 2**: under the directed global Markov property on
a fairness causal DAG $D$, if `.feature a` is the unique parent of `.label`, then
$\phi_j^{\mathrm{Acc}} \le \phi_a^{\mathrm{Acc}}$ for every feature $j \in \iota$. -/
theorem corollary2_marginalAccCoeff_le_of_uniqueParent
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {a : ι} (huniq : ∀ i, D.Adj (.feature i) .label → i = a) (j : ι) :
    marginalAccCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure j ≤
      marginalAccCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure a := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  exact (isSingleParentOfLabel_causal_of_uniqueParent hG hM huniq).marginalAccCoeff_le
    (measurable_causalLabel (α := α)).aemeasurable
    (measurable_causalProt (α := α)).aemeasurable
    (fun i ↦ (measurable_causalFeature (α := α) i).aemeasurable) j

end CausalSingleParentCorollary2

/-! ### Section 3 Corollary 3 and Appendix G: Single Child of the Protected Attribute -/

section SingleChildDiscrimination

variable {Ω αY αA ι : Type*} [MeasurableSpace Ω]
  [MeasurableSpace αY] [Fintype αY] [MeasurableSpace αA] [Fintype αA]
  [DecidableEq ι] [Fintype ι] {χ : ι → Type*} [∀ i, Fintype (χ i)] [∀ i, MeasurableSpace (χ i)]

/-- **Single-child condition for the protected attribute $A$**: feature $X_d$ is the single child of
$A$ if $I_P(A; Y, X_{\{d\}^c} \mid X_{\{d\}}) = 0$. -/
def IsSingleChildOfProt (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (d : ι) : Prop := IsDirectlyConnectedPathDiscriminatory Y A X P {d}

/-- Definitional unfolding of `IsSingleChildOfProt`. -/
lemma isSingleChildOfProt_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (d : ι) : IsSingleChildOfProt Y A X P d ↔
      condMutualInfoRVReal A (fun ω ↦ (Y ω, featureSubset X ({d}ᶜ : Finset ι) ω))
        (featureSubset X ({d} : Finset ι)) P = 0 :=
  isDirectlyConnectedPathDiscriminatory_def Y A X P {d}

variable [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
  [∀ i, MeasurableSingletonClass (χ i)]

/-- Characterization of `IsSingleChildOfProt` conditioning directly on $X_d$. -/
theorem isSingleChildOfProt_iff_condMutualInfoRVReal_single {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) (d : ι) :
    IsSingleChildOfProt Y A X P d ↔
      condMutualInfoRVReal A (fun ω ↦ (Y ω, featureSubset X ({d}ᶜ : Finset ι) ω)) (X d) P = 0 := by
  rw [isSingleChildOfProt_def, condMutualInfoRVReal_featureSubset_singleton_right hA
    (hY.prodMk (aemeasurable_featureSubset {d}ᶜ hX)) hX d]

/-- If $X_d$ is the single child of $A$, then conditioning on $X_d$ renders $Y$ and $A$
conditionally independent: $I_P(Y; A \mid X_d) = 0$. -/
theorem IsSingleChildOfProt.condMutualInfoRVReal_label_prot_eq_zero {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {d : ι} (hd : IsSingleChildOfProt Y A X P d) : condMutualInfoRVReal Y A (X d) P = 0 := by
  rw [← condMutualInfoRVReal_featureSubset_singleton_right hY hA hX d]
  exact (isPathDiscriminatory_def Y A X P {d}).1 (hd.isPathDiscriminatory hY hA hX)

/-- If $X_d$ is the single child of $A$, then $v^D(X_S) \le v^D(X_{\{d\}})$ for every $S$. -/
theorem IsSingleChildOfProt.discrimCoeff_le {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {d : ι} (hd : IsSingleChildOfProt Y A X P d) (S : Finset ι) :
    discrimCoeff Y A X P S ≤ discrimCoeff Y A X P {d} :=
  IsDirectlyConnectedPathDiscriminatory.discrimCoeff_le hY hA hX hd S

/-- If $X_d$ is the single child of $A$ and $d \in S$, then $v^D(X_S) = v^D(X_{\{d\}})$. -/
theorem IsSingleChildOfProt.discrimCoeff_eq_of_mem {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {d : ι} (hd : IsSingleChildOfProt Y A X P d) {S : Finset ι} (hdS : d ∈ S) :
    discrimCoeff Y A X P S = discrimCoeff Y A X P {d} :=
  IsDirectlyConnectedPathDiscriminatory.discrimCoeff_eq_of_subset hY hA hX hd
    (Finset.singleton_subset_iff.2 hdS)

/-- If $X_d$ is the single child of $A$ and $d \in S$, then
$v^D(X_S) = I_P(Y; A) \cdot I_P(X_d; A) \cdot I_P(X_d; A \mid Y)$. -/
theorem IsSingleChildOfProt.discrimCoeff_eq_single_of_mem {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {d : ι} (hd : IsSingleChildOfProt Y A X P d) {S : Finset ι} (hdS : d ∈ S) :
    discrimCoeff Y A X P S =
      mutualInfoRVReal Y A P * mutualInfoRVReal (X d) A P * condMutualInfoRVReal (X d) A Y P := by
  rw [hd.discrimCoeff_eq_of_mem hY hA hX hdS,
    (hd.isPathDiscriminatory hY hA hX).discrimCoeff_eq hY hA hX,
    mutualInfoRVReal_featureSubset_singleton_left hX hA d,
    condMutualInfoRVReal_featureSubset_singleton_left hX hA hY d]

/-- If $X_d$ is the single child of $A$ and $d \in S$, then
$v^D(X_{S \cup \{j\}}) = v^D(X_S)$ for every $j \in \iota$. -/
theorem IsSingleChildOfProt.discrimCoeff_insert_eq_of_mem {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {d : ι} (hd : IsSingleChildOfProt Y A X P d) {S : Finset ι} (hdS : d ∈ S) (j : ι) :
    discrimCoeff Y A X P (insert j S) = discrimCoeff Y A X P S := by
  rw [hd.discrimCoeff_eq_of_mem hY hA hX (Finset.mem_insert_of_mem hdS),
    hd.discrimCoeff_eq_of_mem hY hA hX hdS]

/-- If $X_d$ is the single child of $A$, then
$v^D(X_{S \cup \{j\}}) \le v^D(X_{S \cup \{d\}})$ for all $S$ and $j$. -/
theorem IsSingleChildOfProt.discrimCoeff_le_insert {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {d : ι} (hd : IsSingleChildOfProt Y A X P d) (S : Finset ι) (j : ι) :
    discrimCoeff Y A X P (insert j S) ≤ discrimCoeff Y A X P (insert d S) := by
  rw [hd.discrimCoeff_eq_of_mem hY hA hX (Finset.mem_insert_self d S)]
  exact hd.discrimCoeff_le hY hA hX (insert j S)

/-- **Single-child marginal discrimination domination**: if $X_d$ is the single child of $A$, then
$\phi_j^D \le \phi_d^D$ for all $j \in \iota$. -/
theorem IsSingleChildOfProt.marginalDiscrimCoeff_le {Y : Ω → αY} {A : Ω → αA}
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {d : ι} (hd : IsSingleChildOfProt Y A X P d) (j : ι) :
    marginalDiscrimCoeff Y A X P j ≤ marginalDiscrimCoeff Y A X P d :=
  shapleyValue_le_of_dominant_player (monotone_discrimCoeff hY hA hX)
    (fun _ _ hdT ↦ hd.discrimCoeff_insert_eq_of_mem hY hA hX hdT j)
    (fun T _ ↦ hd.discrimCoeff_le_insert hY hA hX T j)

end SingleChildDiscrimination

/-! ### Causal-Graph Corollary 3 -/

section CausalSingleChildCorollary3

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {α : CausalNode ι → Type*}
  [∀ u, Fintype (α u)] [∀ u, MeasurableSpace (α u)] [∀ u, MeasurableSingletonClass (α u)]
  {D : Digraph (CausalNode ι)} {p : (∀ u : CausalNode ι, α u) → ℝ}

/-- Under the directed global Markov property on a digraph $D$, if `featureNodeSet {d}`
d-separates `.prot` from `{.label} ∪ featureNodeSet {d}ᶜ`, then $X_d$ satisfies
`IsSingleChildOfProt`. -/
theorem isSingleChildOfProt_causal_of_dSeparated
    {hp : IsProbDist p} (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {d : ι}
    (hsep : D.DSeparated {.prot} ({.label} ∪ featureNodeSet ({d}ᶜ : Finset ι))
      (featureNodeSet {d})) :
    IsSingleChildOfProt causalLabel causalProt causalFeature hp.toPMF.toMeasure d :=
  isDirectlyConnectedPathDiscriminatory_causal_of_dSeparated hM hsep

/-- Under the directed global Markov property on a fairness causal DAG $D$, if `.feature d` is
the unique child of `.prot` and has no other feature parents, then $X_d$ satisfies
`IsSingleChildOfProt`. -/
theorem isSingleChildOfProt_causal_of_uniqueChild
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {d : ι} (huniq : ∀ i, D.Adj .prot (.feature i) → i = d)
    (hnospouse : ∀ j, ¬ D.Adj (.feature j) (.feature d)) :
    IsSingleChildOfProt causalLabel causalProt causalFeature hp.toPMF.toMeasure d :=
  isSingleChildOfProt_causal_of_dSeparated hM (hG.dSeparated_prot_singleChild huniq hnospouse)

/-- **Causal-graph Corollary 3**: under the directed global Markov property
on a fairness causal DAG $D$, if `.feature d` is the unique child of `.prot` and has no other
feature parents, then $\phi_j^D \le \phi_d^D$ for every feature $j \in \iota$. -/
theorem corollary3_marginalDiscrimCoeff_le_of_uniqueChild
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {d : ι} (huniq : ∀ i, D.Adj .prot (.feature i) → i = d)
    (hnospouse : ∀ j, ¬ D.Adj (.feature j) (.feature d)) (j : ι) :
    marginalDiscrimCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure j ≤
      marginalDiscrimCoeff causalLabel causalProt causalFeature
        hp.toPMF.toMeasure d := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  exact (isSingleChildOfProt_causal_of_uniqueChild hG hM huniq hnospouse).marginalDiscrimCoeff_le
    (measurable_causalLabel (α := α)).aemeasurable
    (measurable_causalProt (α := α)).aemeasurable
    (fun i ↦ (measurable_causalFeature (α := α) i).aemeasurable) j

end CausalSingleChildCorollary3

end Papers.arxiv_2106_00772
