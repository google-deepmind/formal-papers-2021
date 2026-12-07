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

public import Papers.arxiv_2106_00772.CausalGraph
public import Papers.arxiv_2106_00772.InformationDecomposition

/-!
# Information-Theoretic Accuracy and Discrimination Measures for Feature Subsets

This module formalizes Sections 2.2, 2.3, and 2.4, together with the corresponding proofs in
Appendices A–D, under standard Lean axioms, for Khodadadian, Nafea, Ghassami, and
Kiyavash, *Information Theoretic Measures for Fairness-aware Feature Selection*
(`arXiv:2106.00772v2`).

## Main declarations

- `Papers.arxiv_2106_00772.featureAll`, `Papers.arxiv_2106_00772.featureSubset`,
  `Papers.arxiv_2106_00772.featureRestrict`, `Papers.arxiv_2106_00772.featureUnivRestrict`:
  full feature profile $X^n = (X_i)_{i \in \iota}$, subset feature projection
  $X_S = (X_i)_{i \in S}$, and coordinate restriction maps $X_{S_2} \to X_{S_1}$ for $S_1 \subseteq
  S_2$.
- `Papers.arxiv_2106_00772.featureUnivEquiv`, `Papers.arxiv_2106_00772.featureSplitEquiv`,
  `Papers.arxiv_2106_00772.featureSubsetSplitEquiv`,
  `Papers.arxiv_2106_00772.featureUnionDisjointEquiv`: measurable equivalences splitting feature
  tuples across complementary and disjoint index subsets.
- `Papers.arxiv_2106_00772.accCoeff`: the accuracy coefficient
  $v^{\mathrm{Acc}}(X_S) = I(Y; X_S \mid A, X_{S^c})$ (Definition 1, Equation (2.5)), with bivariate
  decomposition `accCoeff_eq_uniqueInfo_add_synergisticInfo`, mutual-information difference identity
  `accCoeff_eq_mutualInfo_sub`, non-negativity `accCoeff_nonneg`, monotonicity `accCoeff_mono`, and
  exact subset-increment identity `accCoeff_sub_accCoeff_of_subset`.
- `Papers.arxiv_2106_00772.accCoeff_causal_eq_zero_of_no_parent`,
  `Papers.arxiv_2106_00772.accCoeffWithoutProt_causal_eq_zero_of_no_parent`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_causalLabel_prot_featureAll_eq_zero`,
  `Papers.arxiv_2106_00772.accCoeff_causal_eq_zero_iff_no_parent`,
  `Papers.arxiv_2106_00772.accCoeff_causal_eq_zero_iff_accCoeffWithoutProt_eq_zero`,
  `Papers.arxiv_2106_00772.theorem1_accCoeff_eq_zero_iff`: causal-graph characterization of
  zero accuracy coefficient via absence of parents of $Y$ in $S$ (Theorem 1 and Appendix A).
- `Papers.arxiv_2106_00772.accCoeffWithoutProt`: the unconditioned variant
  $I(Y; X_S \mid X_{S^c})$ when $A$ is absorbed into $X_{S^c}$ (Remark 1).
- `Papers.arxiv_2106_00772.discrimCoeff`: the discrimination coefficient
  $v^D(X_S) = SI(Y; X_S, A) \cdot I(X_S; A) \cdot I(X_S; A \mid Y)$ (Definition 2, Equation (2.6)),
  with non-negativity `discrimCoeff_nonneg`, monotonicity `discrimCoeff_mono` (Proposition 1 and
  Appendix B), and vanishing under $Y$-, $A$-, or $AY$-independence (Proposition 2 and Appendix C).
- `Papers.arxiv_2106_00772.classifierRestrict`, `Papers.arxiv_2106_00772.classifierAccScore`,
  `Papers.arxiv_2106_00772.SatisfiesDemographicParity`,
  `Papers.arxiv_2106_00772.SatisfiesEqualizedOdds`,
  `Papers.arxiv_2106_00772.classifierDiscrimScore`: baseline-imputed classifier restriction,
  classifier accuracy score, group-fairness predicates (Definition 3), and classifier
  discrimination score.
- `Papers.arxiv_2106_00772.IsPathDiscriminatory`,
  `Papers.arxiv_2106_00772.IsDirectlyConnectedPathDiscriminatory`,
  `Papers.arxiv_2106_00772.isPathDiscriminatory_causal_of_dSeparated`,
  `Papers.arxiv_2106_00772.isPathDiscriminatory_causal_iff_dSeparated`,
  `Papers.arxiv_2106_00772.discrimCoeff_causal_eq_of_dSeparated`,
  `Papers.arxiv_2106_00772.isDirectlyConnectedPathDiscriminatory_causal_of_dSeparated`,
  `Papers.arxiv_2106_00772.isDirectlyConnectedPathDiscriminatory_causal_of_children_spouses`,
  `Papers.arxiv_2106_00772.isDirectlyConnectedPathDiscriminatory_causal_iff_children_spouses`,
  `Papers.arxiv_2106_00772.discrimCoeff_causal_le_of_children_spouses`: path-discriminatory and
  directly connected path-discriminatory feature subsets (Definition 4) and their d-separation and
  Markov-blanket characterizations (Theorem 2 and Appendix D).

## Source correspondence

In `main.tex`:
- Section 2.2 (Problem formulation, Equation (2.4) `\label{eq:GM}`):
  `featureAll`, `featureSubset`, `featureRestrict`, `featureUnivRestrict`, `featureUnivEquiv`,
  `featureSplitEquiv`, `featureSubsetSplitEquiv`, `featureUnionDisjointEquiv`.
- Section 2.3, Definition 1,
  Theorem 1, Remark 1, and Appendix A:
  `accCoeff`, `accCoeff_eq_uniqueInfo_add_synergisticInfo`, `accCoeff_eq_mutualInfo_sub`,
  `accCoeff_empty`, `accCoeff_univ`, `accCoeff_nonneg`, `accCoeff_sub_accCoeff_of_subset`,
  `accCoeff_mono`, `condMutualInfoRVReal_compl_eq_add_accCoeff`,
  `accCoeff_causal_eq_zero_of_no_parent`, `accCoeffWithoutProt_causal_eq_zero_of_no_parent`,
  `condMutualInfoRVReal_causalLabel_prot_featureAll_eq_zero`,
  `accCoeff_causal_eq_zero_iff_no_parent`,
  `accCoeff_causal_eq_zero_iff_accCoeffWithoutProt_eq_zero`,
  `theorem1_accCoeff_eq_zero_iff`, `accCoeffWithoutProt`.
- Section 2.4, Definition 2, Propositions 1–2, Definitions 3–4, Theorem 2, and Appendices B–D:
  `discrimCoeff`, `discrimCoeff_nonneg`, `discrimCoeff_mono`,
  `discrimCoeff_eq_zero_of_indepFun_label`, `discrimCoeff_eq_zero_of_indepFun_prot`,
  `discrimCoeff_eq_zero_of_condMutualInfoRVReal_eq_zero`, `classifierRestrict`,
  `classifierAccScore`, `SatisfiesDemographicParity`, `SatisfiesEqualizedOdds`,
  `classifierDiscrimScore`, `IsPathDiscriminatory`, `IsDirectlyConnectedPathDiscriminatory`,
  `IsPathDiscriminatory.discrimCoeff_eq`, `IsDirectlyConnectedPathDiscriminatory.discrimCoeff_le`,
  `IsDirectlyConnectedPathDiscriminatory.discrimCoeff_eq_of_subset`,
  `isPathDiscriminatory_causal_of_dSeparated`, `isPathDiscriminatory_causal_iff_dSeparated`,
  `discrimCoeff_causal_eq_of_dSeparated`,
  `isDirectlyConnectedPathDiscriminatory_causal_of_dSeparated`,
  `isDirectlyConnectedPathDiscriminatory_causal_of_children_spouses`,
  `isDirectlyConnectedPathDiscriminatory_causal_iff_children_spouses`,
  `discrimCoeff_causal_le_of_children_spouses`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set
namespace Papers.arxiv_2106_00772

/-! ### Section 2.2: Feature Profiles, Subset Projections, and Coordinate Splittings -/

section FeatureProjections

variable {Ω ι : Type*} {χ : ι → Type*}

/-- Full feature profile $X^n : \Omega \to \prod_{i \in \iota} \chi_i$ bundling an indexed family of
feature random variables $X_i : \Omega \to \chi_i$. -/
def featureAll (X : ∀ i : ι, Ω → χ i) (ω : Ω) (i : ι) : χ i := X i ω
/-- Definitional unfolding of `featureAll`. -/
lemma featureAll_def (X : ∀ i : ι, Ω → χ i) : featureAll X = fun ω i ↦ X i ω := by rfl
/-- Evaluation of `featureAll` at a sample point $\omega$ and feature index $i$. -/
@[simp, grind =]
theorem featureAll_apply (X : ∀ i : ι, Ω → χ i) (ω : Ω) (i : ι) : featureAll X ω i = X i ω := by rfl
/-- Subset feature profile $X_S : \Omega \to \prod_{i \in S} \chi_i$ projecting the feature family
$X$ onto a finite subset of indices $S \subseteq \iota$. -/
def featureSubset (X : ∀ i : ι, Ω → χ i) (S : Finset ι) (ω : Ω) (i : S) : χ i.1 := X i.1 ω
/-- Definitional unfolding of `featureSubset`. -/
lemma featureSubset_def (X : ∀ i : ι, Ω → χ i) (S : Finset ι) :
    featureSubset X S = fun ω (i : S) ↦ X i.1 ω := by rfl
/-- Evaluation of `featureSubset` at a sample point $\omega$ and subset index $i \in S$. -/
@[simp, grind =]
theorem featureSubset_apply (X : ∀ i : ι, Ω → χ i) (S : Finset ι) (ω : Ω) (i : S) :
    featureSubset X S ω i = X i.1 ω := by rfl
/-- Coordinate restriction map $\prod_{i \in S_2} \chi_i \to \prod_{i \in S_1} \chi_i$ induced by an
inclusion of feature subsets $S_1 \subseteq S_2$. -/
def featureRestrict {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (x : ∀ i : S₂, χ i.1) (i : S₁) : χ i.1 :=
  x ⟨i.1, hS i.2⟩
/-- Definitional unfolding of `featureRestrict`. -/
lemma featureRestrict_def {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    featureRestrict (χ := χ) hS = fun x (i : S₁) ↦ x ⟨i.1, hS i.2⟩ := by rfl
/-- Evaluation of `featureRestrict` at a coordinate $i \in S_1$. -/
@[simp, grind =]
theorem featureRestrict_apply {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (x : ∀ i : S₂, χ i.1) (i : S₁) :
    featureRestrict hS x i = x ⟨i.1, hS i.2⟩ := by rfl
/-- Composing `featureSubset X S₂` with `featureRestrict hS` recovers `featureSubset X S₁`. -/
@[simp]
theorem featureRestrict_comp_featureSubset (X : ∀ i : ι, Ω → χ i)
    {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    featureRestrict hS ∘ featureSubset X S₂ = featureSubset X S₁ := by rfl
/-- Coordinate restriction map $\prod_{i \in \iota} \chi_i \to \prod_{i \in S} \chi_i$ from the full
feature space to a subset $S$. -/
def featureUnivRestrict (S : Finset ι) (x : ∀ i : ι, χ i) (i : S) : χ i.1 := x i.1
/-- Definitional unfolding of `featureUnivRestrict`. -/
lemma featureUnivRestrict_def (S : Finset ι) :
    featureUnivRestrict (χ := χ) S = fun x (i : S) ↦ x i.1 := by rfl
/-- Evaluation of `featureUnivRestrict` at a coordinate $i \in S$. -/
@[simp, grind =]
theorem featureUnivRestrict_apply (S : Finset ι) (x : ∀ i : ι, χ i) (i : S) :
    featureUnivRestrict S x i = x i.1 := by rfl
/-- Composing `featureAll X` with `featureUnivRestrict S` yields `featureSubset X S`. -/
@[simp]
theorem featureUnivRestrict_comp_featureAll (X : ∀ i : ι, Ω → χ i) (S : Finset ι) :
    featureUnivRestrict S ∘ featureAll X = featureSubset X S := by rfl
/-- Restriction of a full-feature classifier $f : \prod_{i \in \iota} \chi_i \to \alpha_Y$ to a
feature subset $S \subseteq \iota$ by fixing outside coordinates to a baseline profile $x_0$. -/
def classifierRestrict {αY : Type*} [DecidableEq ι] (f : (∀ i : ι, χ i) → αY)
    (x₀ : ∀ i : ι, χ i) (S : Finset ι) (X : ∀ i : ι, Ω → χ i) (ω : Ω) : αY :=
  f fun i ↦ if i ∈ S then X i ω else x₀ i
/-- Definitional unfolding of `classifierRestrict`. -/
lemma classifierRestrict_def {αY : Type*} [DecidableEq ι] (f : (∀ i : ι, χ i) → αY)
    (x₀ : ∀ i : ι, χ i) (S : Finset ι) (X : ∀ i : ι, Ω → χ i) :
    classifierRestrict f x₀ S X = fun ω ↦ f fun i ↦ if i ∈ S then X i ω else x₀ i := by rfl
/-- Evaluation of `classifierRestrict` at a sample point $\omega$. -/
@[simp, grind =]
theorem classifierRestrict_apply {αY : Type*} [DecidableEq ι] (f : (∀ i : ι, χ i) → αY)
    (x₀ : ∀ i : ι, χ i) (S : Finset ι) (X : ∀ i : ι, Ω → χ i) (ω : Ω) :
    classifierRestrict f x₀ S X ω = f fun i ↦ if i ∈ S then X i ω else x₀ i := by rfl

variable [∀ i, MeasurableSpace (χ i)]

/-- The coordinate restriction map `featureRestrict hS` is measurable. -/
theorem measurable_featureRestrict {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    Measurable (featureRestrict (χ := χ) hS) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, hS i.2⟩ : S₂)
/-- The full-to-subset restriction map `featureUnivRestrict S` is measurable. -/
theorem measurable_featureUnivRestrict (S : Finset ι) :
    Measurable (featureUnivRestrict (χ := χ) S) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1
/-- If each feature $X_i$ is almost-everywhere measurable, then the full profile `featureAll X` is
almost-everywhere measurable. -/
theorem aemeasurable_featureAll [MeasurableSpace Ω] [Countable ι]
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (featureAll X) P :=
  AEMeasurable.of_eval hX
/-- If each feature $X_i$ is almost-everywhere measurable, then any subset profile
`featureSubset X S` is almost-everywhere measurable. -/
theorem aemeasurable_featureSubset [MeasurableSpace Ω]
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} (S : Finset ι) (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (featureSubset X S) P :=
  AEMeasurable.of_eval fun i : S ↦ hX i.1
/-- If $f$ is measurable and each feature $X_i$ is almost-everywhere measurable, then the
restricted classifier `classifierRestrict f x₀ S X` is almost-everywhere measurable. -/
theorem aemeasurable_classifierRestrict {αY : Type*} [MeasurableSpace Ω] [MeasurableSpace αY]
    [DecidableEq ι] [Countable ι]
    {f : (∀ i : ι, χ i) → αY} (hf : Measurable f) (x₀ : ∀ i : ι, χ i) (S : Finset ι)
    {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (classifierRestrict f x₀ S X) P := by
  refine hf.comp_aemeasurable (AEMeasurable.of_eval fun i ↦ ?_)
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    exact hX i
  · simp only [hi, ↓reduceIte]
    exact aemeasurable_const
/-- Measurable equivalence between the universal subset profile $\prod_{i \in \mathrm{univ}} \chi_i$
and the full feature profile $\prod_{i \in \iota} \chi_i$. -/
def featureUnivEquiv [Fintype ι] :
    (∀ i : (Finset.univ : Finset ι), χ i.1) ≃ᵐ (∀ i : ι, χ i) where
  toFun x i := x ⟨i, Finset.mem_univ i⟩
  invFun x i := x i.1
  left_inv x := by ext ⟨i, _⟩; rfl
  right_inv x := by ext i; rfl
  measurable_toFun :=
    Measurable.of_eval fun i ↦
      measurable_pi_apply (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset ι))
  measurable_invFun := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
/-- Composing `featureSubset X Finset.univ` with `featureUnivEquiv` yields `featureAll X`. -/
@[simp]
theorem featureUnivEquiv_comp_featureSubset_univ [Fintype ι] (X : ∀ i : ι, Ω → χ i) :
    featureUnivEquiv ∘ featureSubset X Finset.univ = featureAll X := by rfl
/-- Composing `featureAll X` with `featureUnivEquiv.symm` yields `featureSubset X Finset.univ`. -/
@[simp]
theorem featureUnivEquiv_symm_comp_featureAll [Fintype ι] (X : ∀ i : ι, Ω → χ i) :
    featureUnivEquiv.symm ∘ featureAll X = featureSubset X Finset.univ := by rfl
/-- Measurable equivalence splitting the full feature space $\prod_{i \in \iota} \chi_i$ into a
subset component $\prod_{i \in S} \chi_i$ and its complement $\prod_{i \in S^c} \chi_i$. -/
def featureSplitEquiv [DecidableEq ι] [Fintype ι] (S : Finset ι) :
    (∀ i : ι, χ i) ≃ᵐ (∀ i : S, χ i.1) × (∀ i : (Sᶜ : Finset ι), χ i.1) where
  toFun x := (fun i ↦ x i.1, fun i ↦ x i.1)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.2 h⟩
  left_inv x := by ext i; dsimp; split_ifs <;> rfl
  right_inv := fun ⟨x₁, x₂⟩ ↦ by
    ext1 <;> ext ⟨i, hi⟩
    · dsimp; split_ifs; rfl
    · dsimp; have hi' : i ∉ S := Finset.mem_compl.1 hi; split_ifs; rfl
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  measurable_invFun := by
    refine Measurable.of_eval fun i ↦ ?_; dsimp only [Equiv.coe_fn_symm_mk]
    by_cases h : i ∈ S <;> simp only [h, ↓reduceDIte]
    · exact (measurable_pi_apply (⟨i, h⟩ : S)).comp measurable_fst
    · exact (measurable_pi_apply (⟨i, Finset.mem_compl.2 h⟩ : (Sᶜ : Finset ι))).comp measurable_snd
/-- Composing `featureAll X` with `featureSplitEquiv S` produces the pair
`(featureSubset X S, featureSubset X Sᶜ)`. -/
@[simp]
theorem featureSplitEquiv_comp_featureAll [DecidableEq ι] [Fintype ι]
    (X : ∀ i : ι, Ω → χ i) (S : Finset ι) :
    featureSplitEquiv S ∘ featureAll X =
      fun ω ↦ (featureSubset X S ω, featureSubset X Sᶜ ω) := by rfl
/-- Measurable equivalence splitting $\prod_{i \in S_2} \chi_i$ along an inclusion $S_1 \subseteq
S_2$ into $\prod_{i \in S_1} \chi_i \times \prod_{i \in S_2 \setminus S_1} \chi_i$. -/
def featureSubsetSplitEquiv [DecidableEq ι] {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    (∀ i : S₂, χ i.1) ≃ᵐ (∀ i : S₁, χ i.1) × (∀ i : (S₂ \ S₁ : Finset ι), χ i.1) where
  toFun x := (fun i ↦ x ⟨i.1, hS i.2⟩, fun i ↦ x ⟨i.1, (Finset.mem_sdiff.1 i.2).1⟩)
  invFun p i := if h : i.1 ∈ S₁ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, h⟩⟩
  left_inv x := by ext ⟨i, hi⟩; dsimp; split_ifs <;> rfl
  right_inv := fun ⟨x₁, x₂⟩ ↦ by
    ext1 <;> ext ⟨i, hi⟩
    · dsimp; split_ifs; rfl
    · dsimp; have hi' : i ∉ S₁ := (Finset.mem_sdiff.1 hi).2; split_ifs; rfl
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, hS i.2⟩ : S₂)).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, (Finset.mem_sdiff.1 i.2).1⟩ : S₂))
  measurable_invFun := by
    refine Measurable.of_eval fun ⟨j, hj⟩ ↦ ?_; dsimp only [Equiv.coe_fn_symm_mk]
    by_cases h : j ∈ S₁ <;> simp only [h, ↓reduceDIte]
    · exact (measurable_pi_apply (⟨j, h⟩ : S₁)).comp measurable_fst
    · exact (measurable_pi_apply (⟨j, Finset.mem_sdiff.2 ⟨hj, h⟩⟩ : (S₂ \ S₁ : Finset ι))).comp
        measurable_snd
/-- Composing `featureSubset X S₂` with `featureSubsetSplitEquiv hS` yields the pair
`(featureSubset X S₁, featureSubset X (S₂ \ S₁))`. -/
@[simp]
theorem featureSubsetSplitEquiv_comp_featureSubset [DecidableEq ι]
    (X : ∀ i : ι, Ω → χ i) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    featureSubsetSplitEquiv hS ∘ featureSubset X S₂ =
      fun ω ↦ (featureSubset X S₁ ω, featureSubset X (S₂ \ S₁) ω) := by rfl
/-- Measurable equivalence splitting $\prod_{i \in S_1 \cup S_2} \chi_i$ across two disjoint index
sets $S_1, S_2$ into $\prod_{i \in S_1} \chi_i \times \prod_{i \in S_2} \chi_i$. -/
def featureUnionDisjointEquiv [DecidableEq ι] {S₁ S₂ : Finset ι} (hd : Disjoint S₁ S₂) :
    (∀ i : (S₁ ∪ S₂ : Finset ι), χ i.1) ≃ᵐ (∀ i : S₁, χ i.1) × (∀ i : S₂, χ i.1) where
  toFun x :=
    (fun i ↦ x ⟨i.1, Finset.mem_union_left _ i.2⟩, fun i ↦ x ⟨i.1, Finset.mem_union_right _ i.2⟩)
  invFun p i :=
    if h : i.1 ∈ S₁ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, (Finset.mem_union.1 i.2).resolve_left h⟩
  left_inv x := by ext ⟨i, hi⟩; dsimp; split_ifs <;> rfl
  right_inv := fun ⟨x₁, x₂⟩ ↦ by
    ext1 <;> ext ⟨i, hi⟩
    · dsimp; split_ifs; rfl
    · dsimp; have hi' : i ∉ S₁ := Finset.disjoint_right.1 hd hi; split_ifs; rfl
  measurable_toFun :=
    (Measurable.of_eval fun i ↦
      measurable_pi_apply (⟨i.1, Finset.mem_union_left _ i.2⟩ : (S₁ ∪ S₂ : Finset ι))).prodMk
      (Measurable.of_eval fun i ↦
        measurable_pi_apply (⟨i.1, Finset.mem_union_right _ i.2⟩ : (S₁ ∪ S₂ : Finset ι)))
  measurable_invFun := by
    refine Measurable.of_eval fun ⟨j, hj⟩ ↦ ?_; dsimp only [Equiv.coe_fn_symm_mk]
    by_cases h : j ∈ S₁ <;> simp only [h, ↓reduceDIte]
    · exact (measurable_pi_apply (⟨j, h⟩ : S₁)).comp measurable_fst
    · exact (measurable_pi_apply (⟨j, (Finset.mem_union.1 hj).resolve_left h⟩ : S₂)).comp
        measurable_snd
/-- Composing `featureSubset X (S₁ ∪ S₂)` with `featureUnionDisjointEquiv hd` yields
`(featureSubset X S₁, featureSubset X S₂)`. -/
@[simp]
theorem featureUnionDisjointEquiv_comp_featureSubset [DecidableEq ι]
    (X : ∀ i : ι, Ω → χ i) {S₁ S₂ : Finset ι} (hd : Disjoint S₁ S₂) :
    featureUnionDisjointEquiv hd ∘ featureSubset X (S₁ ∪ S₂) =
      fun ω ↦ (featureSubset X S₁ ω, featureSubset X S₂ ω) := by rfl

end FeatureProjections

/-! ### Private Product Rearrangement Equivalences -/

section ProductEquivHelpers

private def prodSwapLeftEquiv (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] : α × (β × γ) ≃ᵐ β × (α × γ) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
  measurable_toFun :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
private def prodAssocSwapEquiv (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] : α × (β × γ) ≃ᵐ (α × γ) × β where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, (p.2, p.1.2))
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  measurable_toFun :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  measurable_invFun :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
private def prodEmptyRightEquiv {ι : Type*} {χ : ι → Type*} [∀ i, MeasurableSpace (χ i)]
    (α : Type*) [MeasurableSpace α] (S : Finset ι) (hS : S = ∅) :
    α × (∀ i : S, χ i.1) ≃ᵐ α where
  toFun p := p.1
  invFun a := (a, fun i ↦ (Finset.notMem_empty i.1 (hS ▸ i.2)).elim)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext1; · rfl
    · ext i; exact (Finset.notMem_empty i.1 (hS ▸ i.2)).elim
  right_inv _ := rfl
  measurable_toFun := measurable_fst
  measurable_invFun :=
    measurable_id.prodMk (Measurable.of_eval fun i : S ↦ (Finset.notMem_empty i.1 (hS ▸ i.2)).elim)
private def featureComplSplitEquiv {ι : Type*} [DecidableEq ι] [Fintype ι] {χ : ι → Type*}
    [∀ i, MeasurableSpace (χ i)] {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    (∀ i : (S₁ᶜ : Finset ι), χ i.1) ≃ᵐ
      (∀ i : (S₂ \ S₁ : Finset ι), χ i.1) × (∀ i : (S₂ᶜ : Finset ι), χ i.1) where
  toFun x :=
    (fun i ↦ x ⟨i.1, Finset.mem_compl.2 (Finset.mem_sdiff.1 i.2).2⟩,
     fun i ↦ x ⟨i.1, Finset.compl_subset_compl.2 hS i.2⟩)
  invFun p i :=
    if h : i.1 ∈ S₂ then p.1 ⟨i.1, Finset.mem_sdiff.2 ⟨h, Finset.mem_compl.1 i.2⟩⟩
    else p.2 ⟨i.1, Finset.mem_compl.2 h⟩
  left_inv x := by ext ⟨i, hi⟩; dsimp; split_ifs <;> rfl
  right_inv := fun ⟨x₁, x₂⟩ ↦ by
    ext1 <;> ext ⟨i, hi⟩
    · dsimp; have hi₂ : i ∈ S₂ := (Finset.mem_sdiff.1 hi).1; split_ifs; rfl
    · dsimp; have hi₂ : i ∉ S₂ := Finset.mem_compl.1 hi; split_ifs; rfl
  measurable_toFun :=
    (Measurable.of_eval fun i ↦
      measurable_pi_apply
        (⟨i.1, Finset.mem_compl.2 (Finset.mem_sdiff.1 i.2).2⟩ : (S₁ᶜ : Finset ι))).prodMk
      (Measurable.of_eval fun i ↦
        measurable_pi_apply (⟨i.1, Finset.compl_subset_compl.2 hS i.2⟩ : (S₁ᶜ : Finset ι)))
  measurable_invFun := by
    refine Measurable.of_eval fun ⟨j, hj⟩ ↦ ?_; dsimp only [Equiv.coe_fn_symm_mk]
    by_cases h : j ∈ S₂ <;> simp only [h, ↓reduceDIte]
    · exact (measurable_pi_apply
        (⟨j, Finset.mem_sdiff.2 ⟨h, Finset.mem_compl.1 hj⟩⟩ : (S₂ \ S₁ : Finset ι))).comp
        measurable_fst
    · exact (measurable_pi_apply (⟨j, Finset.mem_compl.2 h⟩ : (S₂ᶜ : Finset ι))).comp measurable_snd

end ProductEquivHelpers

/-! ### Section 2.3: Accuracy Coefficient, Properties, Theorem 1 (Appendix A), and Remark 1 -/

section AccuracyCoefficient

variable {Ω αY αA ι : Type*} [MeasurableSpace Ω]
  [MeasurableSpace αY] [Fintype αY] [MeasurableSpace αA] [Fintype αA]
  [DecidableEq ι] [Fintype ι] {χ : ι → Type*} [∀ i, Fintype (χ i)] [∀ i, MeasurableSpace (χ i)]

/-- **Accuracy coefficient** $v^{\mathrm{Acc}}(X_S) = I_P(Y; X_S \mid A, X_{S^c})$ of a subset of
features $S \subseteq \iota$. -/
def accCoeff (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω) (S : Finset ι) : ℝ :=
  condMutualInfoRVReal Y (featureSubset X S) (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P
/-- Definitional unfolding of `accCoeff`. -/
lemma accCoeff_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) :
    accCoeff Y A X P S =
      condMutualInfoRVReal Y (featureSubset X S) (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P := by rfl
/-- **Bivariate decomposition form of the accuracy coefficient**:
$v^{\mathrm{Acc}}(X_S) = UI(Y; X_S \setminus \{A, X_{S^c}\}) + CI(Y; X_S, \{A, X_{S^c}\})$. -/
theorem accCoeff_eq_uniqueInfo_add_synergisticInfo (Y : Ω → αY) (A : Ω → αA)
    (X : ∀ i : ι, Ω → χ i) (P : Measure Ω) (S : Finset ι) :
    accCoeff Y A X P S =
      uniqueInfoRV Y (featureSubset X S) (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P +
        synergisticInfoRV Y (featureSubset X S) (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P :=
  condMutualInfoRVReal_eq_uniqueInfoRV_add_synergisticInfoRV Y (featureSubset X S)
    (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P
/-- Definitional blocking characterization $v^{\mathrm{Acc}}(X_S) = 0 \iff
I_P(Y; X_S \mid A, X_{S^c}) = 0$. -/
theorem accCoeff_eq_zero_iff (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) :
    accCoeff Y A X P S = 0 ↔
      condMutualInfoRVReal Y (featureSubset X S) (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P = 0 := by
  exact Iff.rfl
omit [Fintype αA] in
/-- Accuracy coefficient variant $I_P(Y; X_S \mid X_{S^c})$ without separate conditioning on $A$
when $A$ is already part of the remaining features $X_{S^c}$. -/
def accCoeffWithoutProt (Y : Ω → αY) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω) (S : Finset ι) : ℝ :=
  condMutualInfoRVReal Y (featureSubset X S) (featureSubset X Sᶜ) P
omit [Fintype αA] in
/-- Definitional unfolding of `accCoeffWithoutProt`. -/
lemma accCoeffWithoutProt_def (Y : Ω → αY) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω) (S : Finset ι) :
    accCoeffWithoutProt Y X P S =
      condMutualInfoRVReal Y (featureSubset X S) (featureSubset X Sᶜ) P := by rfl

variable [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
  [∀ i, MeasurableSingletonClass (χ i)]

/-- **Mutual-information difference identity for the accuracy coefficient**:
$v^{\mathrm{Acc}}(X_S) = I_P(Y; A, X^n) - I_P(Y; A, X_{S^c})$. -/
theorem accCoeff_eq_mutualInfo_sub {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) :
    accCoeff Y A X P S =
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P -
        mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P := by
  let e := ((MeasurableEquiv.refl αA).prodCongr (featureSplitEquiv (χ := χ) S)).trans
    (prodSwapLeftEquiv αA (∀ i : S, χ i.1) (∀ i : (Sᶜ : Finset ι), χ i.1))
  have he : mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P =
      mutualInfoRVReal Y (fun ω ↦ (featureSubset X S ω, (A ω, featureSubset X Sᶜ ω))) P := by
    rw [← mutualInfoRVReal_comp_equiv_right e hY (hA.prodMk (aemeasurable_featureAll hX))]
    congr 1
  rw [he, mutualInfoRVReal_prod_right hY (aemeasurable_featureSubset S hX)
    (hA.prodMk (aemeasurable_featureSubset Sᶜ hX)), accCoeff_def]; ring
/-- Universal-subset form of the mutual-information difference identity:
$v^{\mathrm{Acc}}(X_S) = I_P(Y; A, X_{\mathrm{univ}}) - I_P(Y; A, X_{S^c})$. -/
theorem accCoeff_eq_mutualInfo_subset_sub {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) :
    accCoeff Y A X P S =
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Finset.univ ω)) P -
        mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P := by
  let e := (MeasurableEquiv.refl αA).prodCongr (featureUnivEquiv (χ := χ))
  have he : mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Finset.univ ω)) P =
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P := by
    rw [← mutualInfoRVReal_comp_equiv_right e hY
      (hA.prodMk (aemeasurable_featureSubset Finset.univ hX))]; congr 1
  rw [he, accCoeff_eq_mutualInfo_sub hY hA hX S]
/-- The accuracy coefficient of the empty feature subset vanishes:
$v^{\mathrm{Acc}}(\emptyset) = 0$. -/
@[simp]
theorem accCoeff_empty {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    accCoeff Y A X P ∅ = 0 := by
  rw [accCoeff_eq_mutualInfo_subset_sub hY hA hX ∅, Finset.compl_empty, sub_self]
/-- On the full feature set $\mathrm{univ}$, the accuracy coefficient evaluates to
$v^{\mathrm{Acc}}(X^n) = I_P(Y; X^n \mid A)$. -/
theorem accCoeff_univ {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    accCoeff Y A X P Finset.univ = condMutualInfoRVReal Y (featureAll X) A P := by
  rw [accCoeff_eq_mutualInfo_sub hY hA hX Finset.univ,
    mutualInfoRVReal_prod_left hY hA (aemeasurable_featureAll hX)]
  let e := prodEmptyRightEquiv (χ := χ) αA (Finset.univᶜ : Finset ι) Finset.compl_univ
  have he : mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Finset.univᶜ ω)) P =
      mutualInfoRVReal Y A P := by
    rw [← mutualInfoRVReal_comp_equiv_right e hY
      (hA.prodMk (aemeasurable_featureSubset Finset.univᶜ hX))]; congr 1
  rw [he]; ring
/-- **Non-negativity of the accuracy coefficient**: $0 \le v^{\mathrm{Acc}}(X_S)$. -/
theorem accCoeff_nonneg {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) : 0 ≤ accCoeff Y A X P S :=
  condMutualInfoRVReal_nonneg hY (aemeasurable_featureSubset S hX)
    (hA.prodMk (aemeasurable_featureSubset Sᶜ hX))
/-- **Exact subset-increment identity for the accuracy coefficient**: for $S_1 \subseteq S_2$,
$v^{\mathrm{Acc}}(X_{S_2}) - v^{\mathrm{Acc}}(X_{S_1}) =
I_P(Y; X_{S_2 \setminus S_1} \mid A, X_{S_2^c})$. -/
theorem accCoeff_sub_accCoeff_of_subset {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    accCoeff Y A X P S₂ - accCoeff Y A X P S₁ =
      condMutualInfoRVReal Y (featureSubset X (S₂ \ S₁))
        (fun ω ↦ (A ω, featureSubset X S₂ᶜ ω)) P := by
  let e := ((MeasurableEquiv.refl αA).prodCongr (featureComplSplitEquiv (χ := χ) hS)).trans
    (prodSwapLeftEquiv αA (∀ i : (S₂ \ S₁ : Finset ι), χ i.1) (∀ i : (S₂ᶜ : Finset ι), χ i.1))
  have he : mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X S₁ᶜ ω)) P =
      mutualInfoRVReal Y
        (fun ω ↦ (featureSubset X (S₂ \ S₁) ω, (A ω, featureSubset X S₂ᶜ ω))) P := by
    rw [← mutualInfoRVReal_comp_equiv_right e hY
      (hA.prodMk (aemeasurable_featureSubset S₁ᶜ hX))]; congr 1
  rw [accCoeff_eq_mutualInfo_sub hY hA hX S₂, accCoeff_eq_mutualInfo_sub hY hA hX S₁, he,
    mutualInfoRVReal_prod_right hY (aemeasurable_featureSubset (S₂ \ S₁) hX)
      (hA.prodMk (aemeasurable_featureSubset S₂ᶜ hX))]; ring
/-- Single-feature insertion difference identity for `accCoeff`:
$v^{\mathrm{Acc}}(X_{S \cup \{i\}}) - v^{\mathrm{Acc}}(X_S) =
I_P(Y; A, X_{S^c}) - I_P(Y; A, X_{(S \cup \{i\})^c})$. -/
theorem accCoeff_insert_sub {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) (i : ι) :
    accCoeff Y A X P (insert i S) - accCoeff Y A X P S =
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P -
        mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X (insert i S)ᶜ ω)) P := by
  rw [accCoeff_eq_mutualInfo_sub hY hA hX (insert i S), accCoeff_eq_mutualInfo_sub hY hA hX S]; ring
/-- **Monotonicity of the accuracy coefficient**: if $S_1 \subseteq S_2$, then
$v^{\mathrm{Acc}}(X_{S_1}) \le v^{\mathrm{Acc}}(X_{S_2})$. -/
theorem accCoeff_mono {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    accCoeff Y A X P S₁ ≤ accCoeff Y A X P S₂ := by
  linarith [accCoeff_sub_accCoeff_of_subset hY hA hX hS,
    condMutualInfoRVReal_nonneg hY (aemeasurable_featureSubset (S₂ \ S₁) hX)
      (hA.prodMk (aemeasurable_featureSubset S₂ᶜ hX))]
/-- `accCoeff Y A X P` is a monotone set function on `Finset ι`. -/
theorem monotone_accCoeff {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    Monotone (accCoeff Y A X P) :=
  fun _ _ hS ↦ accCoeff_mono hY hA hX hS
/-- Event-probability characterization of the blocking property $v^{\mathrm{Acc}}(X_S) = 0 \iff
Y \perp_P X_S \mid (A, X_{S^c})$. -/
theorem accCoeff_eq_zero_iff_measureReal {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) :
    accCoeff Y A X P S = 0 ↔
      ∀ (y : αY) (xS : ∀ i : S, χ i.1) (axSc : αA × (∀ i : (Sᶜ : Finset ι), χ i.1)),
        P.real (Y ⁻¹' {y} ∩ (featureSubset X S ⁻¹' {xS} ∩
          (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) ⁻¹' {axSc})) *
          P.real ((fun ω ↦ (A ω, featureSubset X Sᶜ ω)) ⁻¹' {axSc}) =
        P.real (Y ⁻¹' {y} ∩ (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) ⁻¹' {axSc}) *
          P.real (featureSubset X S ⁻¹' {xS} ∩
            (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) ⁻¹' {axSc}) :=
  condMutualInfoRVReal_eq_zero_iff hY (aemeasurable_featureSubset S hX)
    (hA.prodMk (aemeasurable_featureSubset Sᶜ hX))

/-! #### Theorem 1, Appendix A, and Remark 1 -/

/-- General chain-rule balance relating $I_P(Y; X_S \mid X_{S^c})$ and $v^{\mathrm{Acc}}(X_S)$:
$I_P(Y; X_S \mid X_{S^c}) + I_P(Y; A \mid X^n) = I_P(Y; A \mid X_{S^c}) + v^{\mathrm{Acc}}(X_S)$. -/
theorem condMutualInfoRVReal_compl_add_prot_featureAll_eq
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) :
    condMutualInfoRVReal Y (featureSubset X S) (featureSubset X Sᶜ) P +
        condMutualInfoRVReal Y A (featureAll X) P =
      condMutualInfoRVReal Y A (featureSubset X Sᶜ) P + accCoeff Y A X P S := by
  have hXS := aemeasurable_featureSubset S hX
  have hXSc := aemeasurable_featureSubset Sᶜ hX
  have h1 := condMutualInfoRVReal_prod_left hY hA hXS hXSc
  have h2 := condMutualInfoRVReal_prod_right hY hA hXS hXSc
  have h3 : condMutualInfoRVReal Y A (fun ω ↦ (featureSubset X S ω, featureSubset X Sᶜ ω)) P =
      condMutualInfoRVReal Y A (featureAll X) P := by
    rw [← featureSplitEquiv_comp_featureAll X S]
    exact condMutualInfoRVReal_comp_equiv_right (featureSplitEquiv S) hY hA
      (aemeasurable_featureAll hX)
  rw [accCoeff_def]; linarith
/-- Under the graphical-model conditional independence $I_P(Y; A \mid X^n) = 0$,
$I_P(Y; X_S \mid X_{S^c}) = I_P(Y; A \mid X_{S^c}) + v^{\mathrm{Acc}}(X_S)$. -/
theorem condMutualInfoRVReal_compl_eq_add_accCoeff
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (hGM : condMutualInfoRVReal Y A (featureAll X) P = 0) (S : Finset ι) :
    condMutualInfoRVReal Y (featureSubset X S) (featureSubset X Sᶜ) P =
      condMutualInfoRVReal Y A (featureSubset X Sᶜ) P + accCoeff Y A X P S := by
  linarith [condMutualInfoRVReal_compl_add_prot_featureAll_eq hY hA hX S]
/-- Under $I_P(Y; A \mid X^n) = 0$, if $I_P(Y; X_S \mid X_{S^c}) = 0$, then
$v^{\mathrm{Acc}}(X_S) = 0$. -/
theorem accCoeff_eq_zero_of_condMutualInfoRVReal_compl_eq_zero
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (hGM : condMutualInfoRVReal Y A (featureAll X) P = 0) {S : Finset ι}
    (h0 : condMutualInfoRVReal Y (featureSubset X S) (featureSubset X Sᶜ) P = 0) :
    accCoeff Y A X P S = 0 := by
  linarith [condMutualInfoRVReal_compl_eq_add_accCoeff hY hA hX hGM S,
    condMutualInfoRVReal_nonneg hY hA (aemeasurable_featureSubset Sᶜ hX),
    accCoeff_nonneg hY hA hX S]
/-- Under $I_P(Y; A \mid X^n) = 0$, $I_P(Y; X_S \mid X_{S^c}) = 0$ holds if and only if both
$v^{\mathrm{Acc}}(X_S) = 0$ and $I_P(Y; A \mid X_{S^c}) = 0$. -/
theorem condMutualInfoRVReal_compl_eq_zero_iff_accCoeff_eq_zero
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (hGM : condMutualInfoRVReal Y A (featureAll X) P = 0) (S : Finset ι) :
    condMutualInfoRVReal Y (featureSubset X S) (featureSubset X Sᶜ) P = 0 ↔
      accCoeff Y A X P S = 0 ∧ condMutualInfoRVReal Y A (featureSubset X Sᶜ) P = 0 := by
  have hadd := condMutualInfoRVReal_compl_eq_add_accCoeff hY hA hX hGM S
  have h1 := condMutualInfoRVReal_nonneg hY hA (aemeasurable_featureSubset Sᶜ hX)
  have h2 := accCoeff_nonneg hY hA hX S
  exact ⟨fun h0 ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hc⟩ ↦ by linarith⟩
/-- If $X_{\mathrm{Pa}}$ blocks $(A, X_{\mathrm{Pa}^c})$ from $Y$ (i.e.
$I_P(Y; A, X_{\mathrm{Pa}^c} \mid X_{\mathrm{Pa}}) = 0$), then for every superset
$\mathrm{Pa} \subseteq T$, $I_P(Y; X_T) = I_P(Y; A, X^n)$ and
$I_P(Y; A, X_T) = I_P(Y; A, X^n)$. -/
theorem mutualInfoRVReal_featureSubset_eq_of_condMutualInfoRVReal_eq_zero
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {Pa T : Finset ι}
    (hPa :
      condMutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Paᶜ ω)) (featureSubset X Pa) P = 0)
    (hPaT : Pa ⊆ T) :
    mutualInfoRVReal Y (featureSubset X T) P =
        mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P ∧
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X T ω)) P =
        mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P := by
  let e := ((MeasurableEquiv.refl αA).prodCongr (featureSplitEquiv (χ := χ) Pa)).trans
    (prodAssocSwapEquiv αA (∀ i : Pa, χ i.1) (∀ i : (Paᶜ : Finset ι), χ i.1))
  have he : mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P =
      mutualInfoRVReal Y (fun ω ↦ ((A ω, featureSubset X Paᶜ ω), featureSubset X Pa ω)) P := by
    rw [← mutualInfoRVReal_comp_equiv_right e hY (hA.prodMk (aemeasurable_featureAll hX))]
    congr 1
  have hPa_eq : mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P =
      mutualInfoRVReal Y (featureSubset X Pa) P := by
    rw [he, mutualInfoRVReal_prod_right hY (hA.prodMk (aemeasurable_featureSubset Paᶜ hX))
      (aemeasurable_featureSubset Pa hX), hPa, add_zero]
  have hle1 : mutualInfoRVReal Y (featureSubset X Pa) P ≤
      mutualInfoRVReal Y (featureSubset X T) P := by
    rw [← featureRestrict_comp_featureSubset X hPaT]
    exact mutualInfoRVReal_comp_right_le hY (aemeasurable_featureSubset T hX)
      (measurable_featureRestrict hPaT)
  have hle2 : mutualInfoRVReal Y (featureSubset X T) P ≤
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X T ω)) P :=
    mutualInfoRVReal_comp_right_le (g := Prod.snd) hY
      (hA.prodMk (aemeasurable_featureSubset T hX)) measurable_snd
  have hle3 : mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X T ω)) P ≤
      mutualInfoRVReal Y (fun ω ↦ (A ω, featureAll X ω)) P :=
    mutualInfoRVReal_comp_right_le (g := Prod.map id (featureUnivRestrict T)) hY
      (hA.prodMk (aemeasurable_featureAll hX))
      (measurable_id.prodMap (measurable_featureUnivRestrict T))
  exact ⟨by linarith, by linarith⟩
private lemma disjoint_label_prot_compl_featureNodeSet (S : Finset ι) :
    Disjoint ({CausalNode.label} : Set (CausalNode ι)) ({.prot} ∪ featureNodeSet Sᶜ) :=
  Set.disjoint_union_right.mpr ⟨by simp, disjoint_label_featureNodeSet Sᶜ⟩

private lemma disjoint_featureNodeSet_prot_compl_featureNodeSet (S : Finset ι) :
    Disjoint (featureNodeSet S) ({.prot} ∪ featureNodeSet Sᶜ) :=
  Set.disjoint_union_right.mpr
    ⟨(disjoint_prot_featureNodeSet S).symm, featureNodeSet_compl_disjoint S⟩

omit [DecidableEq ι] [Fintype ι] in
private lemma featureSubset_causalFeature_eq {α : CausalNode ι → Type*} (S : Finset ι) :
    featureSubset (causalFeature (α := α)) S = causalFeatureSubset S := by
  ext x i
  rw [featureSubset_apply, causalFeature_apply, causalFeatureSubset_apply]

section CausalAccuracyTheorem1

variable {α : CausalNode ι → Type*} [∀ u, Fintype (α u)]
  [∀ u, MeasurableSpace (α u)] [∀ u, MeasurableSingletonClass (α u)]
  {D : Digraph (CausalNode ι)} {p : (∀ u : CausalNode ι, α u) → ℝ}

/-- Under the directed global Markov property on a fairness causal DAG $D$, if no feature in
$S$ is a parent of `.label`, then the accuracy coefficient $v^{\mathrm{Acc}}(X_S)$ vanishes. -/
theorem accCoeff_causal_eq_zero_of_no_parent
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {S : Finset ι} (hno : ∀ i ∈ S, ¬ D.Adj (.feature i) .label) :
    accCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure S = 0 := by
  rw [accCoeff_def, featureSubset_causalFeature_eq, featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalLabel_featureSubset_prot_compl_eq_zero_iff hp S]
  exact hM (disjoint_label_featureNodeSet S)
    (disjoint_label_prot_compl_featureNodeSet S)
    (disjoint_featureNodeSet_prot_compl_featureNodeSet S)
    ((hG.dSeparated_label_featureNodeSet_prot_compl_iff S).mpr hno)

/-- Under the directed global Markov property on a fairness causal DAG $D$, if no feature in
$S$ is a parent of `.label`, then $I_P(Y; X_S \mid X_{S^c}) = 0$. -/
theorem accCoeffWithoutProt_causal_eq_zero_of_no_parent
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {S : Finset ι} (hno : ∀ i ∈ S, ¬ D.Adj (.feature i) .label) :
    accCoeffWithoutProt causalLabel causalFeature hp.toPMF.toMeasure S = 0 := by
  rw [accCoeffWithoutProt_def, featureSubset_causalFeature_eq, featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalLabel_featureSubset_compl_eq_zero_iff hp S]
  exact hM (disjoint_label_featureNodeSet S) (disjoint_label_featureNodeSet Sᶜ)
    (featureNodeSet_compl_disjoint S)
    ((hG.dSeparated_label_featureNodeSet_compl_iff S).mpr hno)

/-- Under the directed global Markov property on a fairness causal DAG $D$, conditioning on the
full feature profile $X^n$ blocks `.label` from `.prot`, so $I_P(Y; A \mid X^n) = 0$. -/
theorem condMutualInfoRVReal_causalLabel_prot_featureAll_eq_zero
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp)) :
    condMutualInfoRVReal causalLabel causalProt
      (featureAll (causalFeature (α := α))) hp.toPMF.toMeasure = 0 := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have huniv : featureAll (causalFeature (α := α)) =
      featureUnivEquiv ∘ causalFeatureSubset Finset.univ := by
    ext x i
    rfl
  rw [huniv,
    condMutualInfoRVReal_comp_equiv_right
      (featureUnivEquiv (χ := fun i : ι ↦ α (.feature i)))
      (measurable_causalLabel (α := α)).aemeasurable
      (measurable_causalProt (α := α)).aemeasurable
      (measurable_causalFeatureSubset (α := α) Finset.univ).aemeasurable,
    condMutualInfoRVReal_causalLabel_prot_featureSubset_eq_zero_iff hp Finset.univ]
  exact hM (by simp) (disjoint_label_featureNodeSet Finset.univ)
    (disjoint_prot_featureNodeSet Finset.univ) hG.dSeparated_label_prot_given_all

/-- Under faithfulness on a fairness causal DAG $D$, the accuracy coefficient
$v^{\mathrm{Acc}}(X_S)$ vanishes if and only if $S$ contains no causal parent of `.label`. -/
theorem accCoeff_causal_eq_zero_iff_no_parent
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hf : IsFaithfulBayesianNetwork D p hp) (S : Finset ι) :
    accCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure S = 0 ↔
      ∀ i ∈ S, ¬ D.Adj (.feature i) .label := by
  rw [accCoeff_def, featureSubset_causalFeature_eq, featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalLabel_featureSubset_prot_compl_eq_zero_iff hp S,
    isFaithfulBayesianNetwork_iff.mp hf (disjoint_label_featureNodeSet S)
      (disjoint_label_prot_compl_featureNodeSet S)
      (disjoint_featureNodeSet_prot_compl_featureNodeSet S),
    hG.dSeparated_label_featureNodeSet_prot_compl_iff S]

/-- Under faithfulness on a fairness causal DAG $D$, $v^{\mathrm{Acc}}(X_S) = 0$ holds if and
only if $I_P(Y; X_S \mid X_{S^c}) = 0$. -/
theorem accCoeff_causal_eq_zero_iff_accCoeffWithoutProt_eq_zero
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hf : IsFaithfulBayesianNetwork D p hp) (S : Finset ι) :
    accCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure S = 0 ↔
      accCoeffWithoutProt causalLabel causalFeature hp.toPMF.toMeasure S = 0 := by
  rw [accCoeff_causal_eq_zero_iff_no_parent hG hf S,
    accCoeffWithoutProt_def, featureSubset_causalFeature_eq, featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalLabel_featureSubset_compl_eq_zero_iff hp S,
    isFaithfulBayesianNetwork_iff.mp hf (disjoint_label_featureNodeSet S)
      (disjoint_label_featureNodeSet Sᶜ) (featureNodeSet_compl_disjoint S),
    hG.dSeparated_label_featureNodeSet_compl_iff S]

/-- Under faithfulness on a fairness causal DAG $D$, $v^{\mathrm{Acc}}(X_S) = 0$ holds if and
only if $S$ contains no causal parent of `.label` and $X_S \perp_P Y \mid X_{S^c}$. -/
theorem theorem1_accCoeff_eq_zero_iff
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hf : IsFaithfulBayesianNetwork D p hp) (S : Finset ι) :
    accCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure S = 0 ↔
      (∀ i ∈ S, ¬ D.Adj (.feature i) .label) ∧
        condMutualInfoRVReal causalLabel (causalFeatureSubset S)
          (causalFeatureSubset Sᶜ) hp.toPMF.toMeasure = 0 := by
  have h1 := accCoeff_causal_eq_zero_iff_no_parent hG hf S
  have h2 := accCoeff_causal_eq_zero_iff_accCoeffWithoutProt_eq_zero hG hf S
  exact ⟨fun h ↦ ⟨h1.mp h, h2.mp h⟩, fun ⟨hn, _⟩ ↦ h1.mpr hn⟩

end CausalAccuracyTheorem1


private lemma condEntropyRVReal_comp_prod_self {β γ : Type*} [Fintype β] [Fintype γ]
    [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {U : Ω → β} {V : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {g : γ → αA} (hg : Measurable g) :
    condEntropyRVReal U (fun ω ↦ (g (V ω), V ω)) P = condEntropyRVReal U V P :=
  le_antisymm
    (condEntropyRVReal_le_comp_right (h := Prod.snd) hU ((hg.comp_aemeasurable hV).prodMk hV)
      measurable_snd)
    (condEntropyRVReal_le_comp_right (h := fun x ↦ (g x, x)) hU hV (hg.prodMk measurable_id))

/-- If the protected attribute $A = g \circ X_{S^c}$ is a deterministic measurable function of the
complementary features $X_{S^c}$ (for example when $A$ is a subset of $X_{S^c}$), then
$v^{\mathrm{Acc}}(X_S) = I_P(Y; X_S \mid X_{S^c})$. -/
theorem accCoeff_eq_accCoeffWithoutProt_of_comp
    {Y : Ω → αY} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hX : ∀ i, AEMeasurable (X i) P) (S : Finset ι)
    {g : (∀ i : (Sᶜ : Finset ι), χ i.1) → αA} (hg : Measurable g) :
    accCoeff Y (g ∘ featureSubset X Sᶜ) X P S = accCoeffWithoutProt Y X P S := by
  have hXS := aemeasurable_featureSubset S hX
  have hXSc := aemeasurable_featureSubset Sᶜ hX
  rw [accCoeff_def, accCoeffWithoutProt_def, condMutualInfoRVReal_def, condMutualInfoRVReal_def]
  change condEntropyRVReal Y (fun ω ↦ (g (featureSubset X Sᶜ ω), featureSubset X Sᶜ ω)) P +
      condEntropyRVReal (featureSubset X S)
        (fun ω ↦ (g (featureSubset X Sᶜ ω), featureSubset X Sᶜ ω)) P -
      condEntropyRVReal (fun ω ↦ (Y ω, featureSubset X S ω))
        (fun ω ↦ (g (featureSubset X Sᶜ ω), featureSubset X Sᶜ ω)) P = _
  rw [condEntropyRVReal_comp_prod_self hY hXSc hg, condEntropyRVReal_comp_prod_self hXS hXSc hg,
    condEntropyRVReal_comp_prod_self (hY.prodMk hXS) hXSc hg]

end AccuracyCoefficient

/-! ### Section 2.4: Discrimination Coefficient, Propositions 1–2, Fairness, and Theorem 2 -/

section DiscriminationCoefficient

variable {Ω αY αA ι : Type*} [MeasurableSpace Ω]
  [MeasurableSpace αY] [MeasurableSpace αA]
  {χ : ι → Type*} [∀ i, MeasurableSpace (χ i)]

/-- **Demographic parity**: a predicted outcome $\hat{Y} : \Omega \to \alpha_Y$ satisfies
demographic parity with respect to $A$ under $P$ if $\hat{Y} \perp_P A$. -/
def SatisfiesDemographicParity (YHat : Ω → αY) (A : Ω → αA) (P : Measure Ω) : Prop :=
  YHat ⟂ᵢ[P] A
/-- Definitional unfolding of `SatisfiesDemographicParity`. -/
lemma satisfiesDemographicParity_def (YHat : Ω → αY) (A : Ω → αA) (P : Measure Ω) :
    SatisfiesDemographicParity YHat A P ↔ YHat ⟂ᵢ[P] A := by exact Iff.rfl
/-- On finite measurable singleton alphabets, $\hat{Y}$ satisfies demographic parity if and only if
$I_P(\hat{Y}; A) = 0$. -/
theorem satisfiesDemographicParity_iff_mutualInfoRVReal_eq_zero
    [Finite αY] [Finite αA] [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
    {YHat : Ω → αY} {A : Ω → αA} {P : Measure Ω} [IsProbabilityMeasure P]
    (hYHat : AEMeasurable YHat P) (hA : AEMeasurable A P) :
    SatisfiesDemographicParity YHat A P ↔ mutualInfoRVReal YHat A P = 0 :=
  (mutualInfoRVReal_eq_zero_iff_indepFun hYHat hA).symm

variable [Fintype αY] [Fintype αA]

/-- **Equalized odds**: a predicted outcome $\hat{Y} : \Omega \to \alpha_Y$ satisfies equalized odds
with respect to $A$ and the true label $Y$ under $P$ if $\hat{Y} \perp_P A \mid Y$, expressed by
$I_P(\hat{Y}; A \mid Y) = 0$. -/
def SatisfiesEqualizedOdds (YHat : Ω → αY) (A : Ω → αA) (Y : Ω → αY) (P : Measure Ω) : Prop :=
  condMutualInfoRVReal YHat A Y P = 0
/-- Definitional unfolding of `SatisfiesEqualizedOdds`. -/
lemma satisfiesEqualizedOdds_def (YHat : Ω → αY) (A : Ω → αA) (Y : Ω → αY) (P : Measure Ω) :
    SatisfiesEqualizedOdds YHat A Y P ↔ condMutualInfoRVReal YHat A Y P = 0 := by exact Iff.rfl
/-- Specialization of the discrimination measure to a classifier output $\hat{Y}$:
$v^D(\hat{Y}) = SI(Y; \hat{Y}, A) \cdot I_P(\hat{Y}; A) \cdot I_P(\hat{Y}; A \mid Y)$. -/
def classifierDiscrimScore (Y : Ω → αY) (A : Ω → αA) (YHat : Ω → αY) (P : Measure Ω) : ℝ :=
  sharedInfoRV Y YHat A P * mutualInfoRVReal YHat A P * condMutualInfoRVReal YHat A Y P
/-- Definitional unfolding of `classifierDiscrimScore`. -/
lemma classifierDiscrimScore_def (Y : Ω → αY) (A : Ω → αA) (YHat : Ω → αY) (P : Measure Ω) :
    classifierDiscrimScore Y A YHat P =
      sharedInfoRV Y YHat A P * mutualInfoRVReal YHat A P * condMutualInfoRVReal YHat A Y P := by
        rfl
/-- If $\hat{Y}$ satisfies equalized odds, then $v^D(\hat{Y}) = 0$. -/
theorem classifierDiscrimScore_eq_zero_of_equalizedOdds
    {Y : Ω → αY} {A : Ω → αA} {YHat : Ω → αY} {P : Measure Ω}
    (hEO : SatisfiesEqualizedOdds YHat A Y P) :
    classifierDiscrimScore Y A YHat P = 0 := by
  rw [classifierDiscrimScore_def, (satisfiesEqualizedOdds_def YHat A Y P).1 hEO, mul_zero]
/-- The classifier discrimination score $v^D(\hat{Y})$ is non-negative. -/
theorem classifierDiscrimScore_nonneg [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
    {Y : Ω → αY} {A : Ω → αA} {YHat : Ω → αY} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hYHat : AEMeasurable YHat P) :
    0 ≤ classifierDiscrimScore Y A YHat P :=
  mul_nonneg (mul_nonneg (sharedInfoRV_nonneg hY hYHat hA) (mutualInfoRVReal_nonneg YHat A P))
    (condMutualInfoRVReal_nonneg hYHat hA hY)
/-- If $\hat{Y}$ satisfies demographic parity, then $v^D(\hat{Y}) = 0$. -/
theorem classifierDiscrimScore_eq_zero_of_demographicParity
    [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
    {Y : Ω → αY} {A : Ω → αA} {YHat : Ω → αY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hYHat : AEMeasurable YHat P) (hA : AEMeasurable A P)
    (hDP : SatisfiesDemographicParity YHat A P) :
    classifierDiscrimScore Y A YHat P = 0 := by
  rw [classifierDiscrimScore_def,
    (satisfiesDemographicParity_iff_mutualInfoRVReal_eq_zero hYHat hA).1 hDP, mul_zero, zero_mul]
/-- If a restricted classifier `classifierRestrict f x₀ S X` satisfies demographic parity, then its
classifier discrimination score vanishes. -/
theorem classifierDiscrimScore_restrict_eq_zero_of_demographicParity
    [MeasurableSingletonClass αY] [MeasurableSingletonClass αA] [DecidableEq ι] [Countable ι]
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : (∀ i : ι, χ i) → αY} (hf : Measurable f) (x₀ : ∀ i : ι, χ i) (S : Finset ι)
    (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    (hDP : SatisfiesDemographicParity (classifierRestrict f x₀ S X) A P) :
    classifierDiscrimScore Y A (classifierRestrict f x₀ S X) P = 0 :=
  classifierDiscrimScore_eq_zero_of_demographicParity
    (aemeasurable_classifierRestrict hf x₀ S hX) hA hDP
omit [∀ i, MeasurableSpace (χ i)] in
/-- If a restricted classifier `classifierRestrict f x₀ S X` satisfies equalized odds, then its
classifier discrimination score vanishes. -/
theorem classifierDiscrimScore_restrict_eq_zero_of_equalizedOdds
    [DecidableEq ι]
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    (f : (∀ i : ι, χ i) → αY) (x₀ : ∀ i : ι, χ i) (S : Finset ι)
    (hEO : SatisfiesEqualizedOdds (classifierRestrict f x₀ S X) A Y P) :
    classifierDiscrimScore Y A (classifierRestrict f x₀ S X) P = 0 :=
  classifierDiscrimScore_eq_zero_of_equalizedOdds hEO

variable [DecidableEq ι] [∀ i, Fintype (χ i)]

/-- **Classifier accuracy score** $v^{\mathrm{Acc}}(\hat{Y}) = I_P(Y; \hat{Y} \mid A, X_{S^c})$
evaluating a classifier prediction $\hat{Y}$ with respect to true label $Y$, protected attribute
$A$, and held-out features $X_{S^c}$. -/
def classifierAccScore [Fintype ι] (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i)
    (YHat : Ω → αY) (P : Measure Ω) (S : Finset ι) : ℝ :=
  condMutualInfoRVReal Y YHat (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P
/-- Definitional unfolding of `classifierAccScore`. -/
lemma classifierAccScore_def [Fintype ι] (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i)
    (YHat : Ω → αY) (P : Measure Ω) (S : Finset ι) :
    classifierAccScore Y A X YHat P S =
      condMutualInfoRVReal Y YHat (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P := by
  rw [classifierAccScore]
/-- Non-negativity of the classifier accuracy score: $0 \le v^{\mathrm{Acc}}(\hat{Y})$. -/
theorem classifierAccScore_nonneg [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
    [∀ i, MeasurableSingletonClass (χ i)] [Fintype ι]
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {YHat : Ω → αY} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hX : ∀ i, AEMeasurable (X i) P) (hYHat : AEMeasurable YHat P) (S : Finset ι) :
    0 ≤ classifierAccScore Y A X YHat P S :=
  condMutualInfoRVReal_nonneg hY hYHat (hA.prodMk (aemeasurable_featureSubset Sᶜ hX))
/-- Bivariate decomposition of the classifier accuracy score into unique and synergistic
information: $v^{\mathrm{Acc}}(\hat{Y}) =
UI(Y; \hat{Y} \setminus \{A, X_{S^c}\}) + CI(Y; \hat{Y}, \{A, X_{S^c}\})$. -/
theorem classifierAccScore_eq_uniqueInfo_add_synergisticInfo [Fintype ι]
    (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (YHat : Ω → αY) (P : Measure Ω)
    (S : Finset ι) :
    classifierAccScore Y A X YHat P S =
      uniqueInfoRV Y YHat (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P +
        synergisticInfoRV Y YHat (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P :=
  condMutualInfoRVReal_eq_uniqueInfoRV_add_synergisticInfoRV Y YHat
    (fun ω ↦ (A ω, featureSubset X Sᶜ ω)) P

/-- **Discrimination coefficient**
$v^D(X_S) = SI(Y; X_S, A) \cdot I_P(X_S; A) \cdot I_P(X_S; A \mid Y)$ of a subset of features
$S \subseteq \iota$. -/
def discrimCoeff (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) : ℝ :=
  sharedInfoRV Y (featureSubset X S) A P *
    mutualInfoRVReal (featureSubset X S) A P *
    condMutualInfoRVReal (featureSubset X S) A Y P
/-- Definitional unfolding of `discrimCoeff`. -/
lemma discrimCoeff_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) :
    discrimCoeff Y A X P S =
      sharedInfoRV Y (featureSubset X S) A P *
        mutualInfoRVReal (featureSubset X S) A P *
        condMutualInfoRVReal (featureSubset X S) A Y P := by rfl
/-- **$AY$-independence for the discrimination coefficient**: if $I_P(X_S; A \mid Y) = 0$ (i.e.
$X_S \perp_P A \mid Y$), then $v^D(X_S) = 0$. -/
theorem discrimCoeff_eq_zero_of_condMutualInfoRVReal_eq_zero
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    {S : Finset ι} (h0 : condMutualInfoRVReal (featureSubset X S) A Y P = 0) :
    discrimCoeff Y A X P S = 0 := by
  rw [discrimCoeff_def, h0, mul_zero]
/-- **Path-discriminatory feature subset**: a subset of features $S \subseteq \iota$ is
path-discriminatory if it blocks all directed paths from the protected attribute $A$ to the true
label $Y$, i.e. $I_P(Y; A \mid X_S) = 0$. -/
def IsPathDiscriminatory (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) : Prop :=
  condMutualInfoRVReal Y A (featureSubset X S) P = 0
/-- Definitional unfolding of `IsPathDiscriminatory`. -/
lemma isPathDiscriminatory_def (Y : Ω → αY) (A : Ω → αA) (X : ∀ i : ι, Ω → χ i) (P : Measure Ω)
    (S : Finset ι) :
    IsPathDiscriminatory Y A X P S ↔
      condMutualInfoRVReal Y A (featureSubset X S) P = 0 := by exact Iff.rfl
/-- **Directly connected path-discriminatory subset**: a subset $K \subseteq \iota$ that blocks $A$
from both $Y$ and all remaining features $X_{K^c}$, i.e.,
$I_P(A; Y, X_{K^c} \mid X_K) = 0$. -/
def IsDirectlyConnectedPathDiscriminatory [Fintype ι] (Y : Ω → αY) (A : Ω → αA)
    (X : ∀ i : ι, Ω → χ i) (P : Measure Ω) (K : Finset ι) : Prop :=
  condMutualInfoRVReal A (fun ω ↦ (Y ω, featureSubset X Kᶜ ω)) (featureSubset X K) P = 0
/-- Definitional unfolding of `IsDirectlyConnectedPathDiscriminatory`. -/
lemma isDirectlyConnectedPathDiscriminatory_def [Fintype ι] (Y : Ω → αY) (A : Ω → αA)
    (X : ∀ i : ι, Ω → χ i) (P : Measure Ω) (K : Finset ι) :
    IsDirectlyConnectedPathDiscriminatory Y A X P K ↔
      condMutualInfoRVReal A (fun ω ↦ (Y ω, featureSubset X Kᶜ ω)) (featureSubset X K) P = 0 := by
  exact Iff.rfl

variable [MeasurableSingletonClass αY] [MeasurableSingletonClass αA]
  [∀ i, MeasurableSingletonClass (χ i)]

omit [MeasurableSingletonClass αY] in
/-- The discrimination coefficient of the empty feature subset vanishes: $v^D(\emptyset) = 0$. -/
@[simp]
theorem discrimCoeff_empty {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P) :
    discrimCoeff Y A X P ∅ = 0 := by
  have hconst : featureSubset X ∅ =
      fun _ : Ω ↦ (fun i : (∅ : Finset ι) ↦ (Finset.notMem_empty i.1 i.2).elim) := by
    ext ω i; exact (Finset.notMem_empty i.1 i.2).elim
  have hMI : mutualInfoRVReal (featureSubset X ∅) A P = 0 := by
    rw [mutualInfoRVReal_eq_sub_condEntropyRVReal (aemeasurable_featureSubset ∅ hX) hA, hconst,
      shannonEntropyRVReal_const, condEntropyRVReal_const_left _ hA, sub_self]
  rw [discrimCoeff_def, hMI, mul_zero, zero_mul]
/-- **Non-negativity of the discrimination coefficient**: $0 \le v^D(X_S)$ for every feature subset
$S \subseteq \iota$. -/
theorem discrimCoeff_nonneg {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hX : ∀ i, AEMeasurable (X i) P) (S : Finset ι) :
    0 ≤ discrimCoeff Y A X P S := by
  have hXS := aemeasurable_featureSubset S hX
  exact mul_nonneg
    (mul_nonneg (sharedInfoRV_nonneg hY hXS hA) (mutualInfoRVReal_nonneg (featureSubset X S) A P))
    (condMutualInfoRVReal_nonneg hXS hA hY)
/-- **Monotonicity of the discrimination coefficient**: for any $S_1 \subseteq S_2$,
$v^D(X_{S_1}) \le v^D(X_{S_2})$. -/
theorem discrimCoeff_mono {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hX : ∀ i, AEMeasurable (X i) P) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    discrimCoeff Y A X P S₁ ≤ discrimCoeff Y A X P S₂ := by
  have hXS₁ := aemeasurable_featureSubset S₁ hX
  have hXS₂ := aemeasurable_featureSubset S₂ hX
  have hSI : sharedInfoRV Y (featureSubset X S₁) A P ≤
      sharedInfoRV Y (featureSubset X S₂) A P := by
    rw [← featureRestrict_comp_featureSubset X hS]
    exact sharedInfoRV_comp_left_le hY hXS₂ hA (measurable_featureRestrict hS)
  have hMI : mutualInfoRVReal (featureSubset X S₁) A P ≤
      mutualInfoRVReal (featureSubset X S₂) A P := by
    rw [← featureRestrict_comp_featureSubset X hS]
    exact mutualInfoRVReal_comp_left_le hXS₂ hA (measurable_featureRestrict hS)
  have hCMI : condMutualInfoRVReal (featureSubset X S₁) A Y P ≤
      condMutualInfoRVReal (featureSubset X S₂) A Y P := by
    rw [← featureRestrict_comp_featureSubset X hS]
    exact condMutualInfoRVReal_comp_left_le hXS₂ hA hY (measurable_featureRestrict hS)
  rw [discrimCoeff_def, discrimCoeff_def]
  exact mul_le_mul
    (mul_le_mul hSI hMI (mutualInfoRVReal_nonneg _ _ _) (sharedInfoRV_nonneg hY hXS₂ hA))
    hCMI (condMutualInfoRVReal_nonneg hXS₁ hA hY)
    (mul_nonneg (sharedInfoRV_nonneg hY hXS₂ hA) (mutualInfoRVReal_nonneg _ _ _))
/-- `discrimCoeff Y A X P` is a monotone set function on `Finset ι`. -/
theorem monotone_discrimCoeff {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hX : ∀ i, AEMeasurable (X i) P) :
    Monotone (discrimCoeff Y A X P) :=
  fun _ _ hS ↦ discrimCoeff_mono hY hA hX hS
/-- **$Y$-independence for the discrimination coefficient**: if $X_S \perp_P Y$, then
$v^D(X_S) = 0$. -/
theorem discrimCoeff_eq_zero_of_indepFun_label
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {S : Finset ι} (hind : featureSubset X S ⟂ᵢ[P] Y) :
    discrimCoeff Y A X P S = 0 := by
  rw [discrimCoeff_def,
    sharedInfoRV_eq_zero_of_indepFun_left hY (aemeasurable_featureSubset S hX) hA hind.symm,
    zero_mul, zero_mul]
omit [MeasurableSingletonClass αY] in
/-- **$A$-independence for the discrimination coefficient**: if $X_S \perp_P A$, then
$v^D(X_S) = 0$. -/
theorem discrimCoeff_eq_zero_of_indepFun_prot
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {S : Finset ι} (hind : featureSubset X S ⟂ᵢ[P] A) :
    discrimCoeff Y A X P S = 0 := by
  rw [discrimCoeff_def,
    (mutualInfoRVReal_eq_zero_iff_indepFun (aemeasurable_featureSubset S hX) hA).2 hind,
    mul_zero, zero_mul]
/-- If $X_S \perp_P Y$, $X_S \perp_P A$, or $I_P(X_S; A \mid Y) = 0$, then $v^D(X_S) = 0$. -/
theorem discrimCoeff_eq_zero_of_indep_or_condIndep
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {S : Finset ι}
    (h : featureSubset X S ⟂ᵢ[P] Y ∨ featureSubset X S ⟂ᵢ[P] A ∨
      condMutualInfoRVReal (featureSubset X S) A Y P = 0) :
    discrimCoeff Y A X P S = 0 := by
  rcases h with h1 | h2 | h3
  · exact discrimCoeff_eq_zero_of_indepFun_label hY hA hX h1
  · exact discrimCoeff_eq_zero_of_indepFun_prot hA hX h2
  · exact discrimCoeff_eq_zero_of_condMutualInfoRVReal_eq_zero h3
/-- For every path-discriminatory subset of features $S \subseteq \iota$, the shared information
$SI(Y; X_S, A)$ equals $I_P(Y; A)$, and therefore
$v^D(X_S) = I_P(Y; A) \cdot I_P(X_S; A) \cdot I_P(X_S; A \mid Y)$. -/
theorem IsPathDiscriminatory.discrimCoeff_eq
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {S : Finset ι} (hS : IsPathDiscriminatory Y A X P S) :
    discrimCoeff Y A X P S =
      mutualInfoRVReal Y A P *
        mutualInfoRVReal (featureSubset X S) A P *
        condMutualInfoRVReal (featureSubset X S) A Y P := by
  rw [discrimCoeff_def,
    sharedInfoRV_eq_mutualInfoRVReal_right_of_condMutualInfoRVReal_eq_zero
      hY (aemeasurable_featureSubset S hX) hA ((isPathDiscriminatory_def Y A X P S).1 hS)]

variable [Fintype ι]

/-- If $K$ is a directly connected path-discriminatory subset ($I_P(A; Y, X_{K^c} \mid X_K) = 0$),
then $I_P(A; Y, X^n) = I_P(A; X_K)$. -/
theorem IsDirectlyConnectedPathDiscriminatory.mutualInfoRVReal_prot_label_featureAll_eq
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {K : Finset ι} (hK : IsDirectlyConnectedPathDiscriminatory Y A X P K) :
    mutualInfoRVReal A (fun ω ↦ (Y ω, featureAll X ω)) P =
      mutualInfoRVReal A (featureSubset X K) P := by
  let e := ((MeasurableEquiv.refl αY).prodCongr (featureSplitEquiv (χ := χ) K)).trans
    (prodAssocSwapEquiv αY (∀ i : K, χ i.1) (∀ i : (Kᶜ : Finset ι), χ i.1))
  have he : mutualInfoRVReal A (fun ω ↦ (Y ω, featureAll X ω)) P =
      mutualInfoRVReal A (fun ω ↦ ((Y ω, featureSubset X Kᶜ ω), featureSubset X K ω)) P := by
    rw [← mutualInfoRVReal_comp_equiv_right e hA (hY.prodMk (aemeasurable_featureAll hX))]
    congr 1
  rw [he, mutualInfoRVReal_prod_right hA (hY.prodMk (aemeasurable_featureSubset Kᶜ hX))
    (aemeasurable_featureSubset K hX),
    (isDirectlyConnectedPathDiscriminatory_def Y A X P K).1 hK, add_zero]
/-- Every directly connected path-discriminatory subset $K$ is path-discriminatory, and any superset
$S \supseteq K$ is also path-discriminatory. -/
theorem IsPathDiscriminatory.mono
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {K S : Finset ι} (hKS : K ⊆ S) (hK : IsDirectlyConnectedPathDiscriminatory Y A X P K) :
    IsPathDiscriminatory Y A X P S := by
  have hXS := aemeasurable_featureSubset S hX
  have hK_eq := hK.mutualInfoRVReal_prot_label_featureAll_eq hY hA hX
  have hle1 : mutualInfoRVReal A (featureSubset X K) P ≤
      mutualInfoRVReal A (featureSubset X S) P := by
    rw [← featureRestrict_comp_featureSubset X hKS]
    exact mutualInfoRVReal_comp_right_le hA hXS (measurable_featureRestrict hKS)
  have hle2 : mutualInfoRVReal A (fun ω ↦ (Y ω, featureSubset X S ω)) P ≤
      mutualInfoRVReal A (fun ω ↦ (Y ω, featureAll X ω)) P :=
    mutualInfoRVReal_comp_right_le (g := Prod.map id (featureUnivRestrict S)) hA
      (hY.prodMk (aemeasurable_featureAll hX))
      (measurable_id.prodMap (measurable_featureUnivRestrict S))
  have hchain := mutualInfoRVReal_prod_right hA hY hXS
  have hnn := condMutualInfoRVReal_nonneg hA hY hXS
  have hAY : condMutualInfoRVReal A Y (featureSubset X S) P = 0 := by linarith
  rw [isPathDiscriminatory_def, condMutualInfoRVReal_comm hY hA hXS, hAY]
/-- Any directly connected path-discriminatory subset $K$ is path-discriminatory. -/
theorem IsDirectlyConnectedPathDiscriminatory.isPathDiscriminatory
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {K : Finset ι} (hK : IsDirectlyConnectedPathDiscriminatory Y A X P K) :
    IsPathDiscriminatory Y A X P K :=
  IsPathDiscriminatory.mono hY hA hX Finset.Subset.rfl hK
/-- If $K$ is a directly connected path-discriminatory subset, then $I_P(X_S; A) \le I_P(X_K; A)$
for every subset $S \subseteq \iota$. -/
theorem IsDirectlyConnectedPathDiscriminatory.mutualInfoRVReal_le
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {K : Finset ι} (hK : IsDirectlyConnectedPathDiscriminatory Y A X P K) (S : Finset ι) :
    mutualInfoRVReal (featureSubset X S) A P ≤ mutualInfoRVReal (featureSubset X K) A P := by
  have hXS := aemeasurable_featureSubset S hX
  have hXK := aemeasurable_featureSubset K hX
  rw [mutualInfoRVReal_comm hXS hA, mutualInfoRVReal_comm hXK hA,
    ← hK.mutualInfoRVReal_prot_label_featureAll_eq hY hA hX]
  exact mutualInfoRVReal_comp_right_le (g := featureUnivRestrict S ∘ Prod.snd) hA
    (hY.prodMk (aemeasurable_featureAll hX))
    ((measurable_featureUnivRestrict S).comp measurable_snd)
/-- If $K$ is a directly connected path-discriminatory subset, then
$I_P(X_S; A \mid Y) \le I_P(X_K; A \mid Y)$ for every subset $S \subseteq \iota$. -/
theorem IsDirectlyConnectedPathDiscriminatory.condMutualInfoRVReal_le
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {K : Finset ι} (hK : IsDirectlyConnectedPathDiscriminatory Y A X P K) (S : Finset ι) :
    condMutualInfoRVReal (featureSubset X S) A Y P ≤
      condMutualInfoRVReal (featureSubset X K) A Y P := by
  have hXS := aemeasurable_featureSubset S hX
  have hXK := aemeasurable_featureSubset K hX
  have hXAll := aemeasurable_featureAll hX
  rw [condMutualInfoRVReal_comm hXS hA hY, condMutualInfoRVReal_comm hXK hA hY]
  have hS_le_all : condMutualInfoRVReal A (featureSubset X S) Y P ≤
      condMutualInfoRVReal A (featureAll X) Y P := by
    rw [← featureUnivRestrict_comp_featureAll X S]
    exact condMutualInfoRVReal_comp_right_le hA hXAll hY (measurable_featureUnivRestrict S)
  have hK_eq := hK.mutualInfoRVReal_prot_label_featureAll_eq hY hA hX
  have hchain_all := mutualInfoRVReal_prod_left hA hY hXAll
  have hchain_K1 := mutualInfoRVReal_prod_left hA hY hXK
  have hchain_K2 := mutualInfoRVReal_prod_right hA hY hXK
  have hnn := condMutualInfoRVReal_nonneg hA hY hXK
  linarith
/-- If $K \subseteq \iota$ is a path-discriminatory subset directly connected to the protected
attribute $A$ ($I_P(A; Y, X_{K^c} \mid X_K) = 0$), then $v^D(X_S) \le v^D(X_K)$ for every subset of
features $S \subseteq \iota$. -/
theorem IsDirectlyConnectedPathDiscriminatory.discrimCoeff_le
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {K : Finset ι} (hK : IsDirectlyConnectedPathDiscriminatory Y A X P K) (S : Finset ι) :
    discrimCoeff Y A X P S ≤ discrimCoeff Y A X P K := by
  have hXS := aemeasurable_featureSubset S hX
  have hXK := aemeasurable_featureSubset K hX
  have hSI : sharedInfoRV Y (featureSubset X S) A P ≤
      sharedInfoRV Y (featureSubset X K) A P := by
    rw [sharedInfoRV_eq_mutualInfoRVReal_right_of_condMutualInfoRVReal_eq_zero
      hY hXK hA ((isPathDiscriminatory_def Y A X P K).1 (hK.isPathDiscriminatory hY hA hX))]
    exact sharedInfoRV_le_mutualInfoRVReal_right hY hXS hA
  have hMI := hK.mutualInfoRVReal_le hY hA hX S
  have hCMI := hK.condMutualInfoRVReal_le hY hA hX S
  rw [discrimCoeff_def, discrimCoeff_def]
  exact mul_le_mul
    (mul_le_mul hSI hMI (mutualInfoRVReal_nonneg _ _ _) (sharedInfoRV_nonneg hY hXK hA))
    hCMI (condMutualInfoRVReal_nonneg hXS hA hY)
    (mul_nonneg (sharedInfoRV_nonneg hY hXK hA) (mutualInfoRVReal_nonneg _ _ _))
/-- If $K$ is a directly connected path-discriminatory subset and $K \subseteq S$, then
$v^D(X_S) = v^D(X_K)$. -/
theorem IsDirectlyConnectedPathDiscriminatory.discrimCoeff_eq_of_subset
    {Y : Ω → αY} {A : Ω → αA} {X : ∀ i : ι, Ω → χ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hX : ∀ i, AEMeasurable (X i) P)
    {K S : Finset ι} (hK : IsDirectlyConnectedPathDiscriminatory Y A X P K) (hKS : K ⊆ S) :
    discrimCoeff Y A X P S = discrimCoeff Y A X P K :=
  le_antisymm (hK.discrimCoeff_le hY hA hX S) (discrimCoeff_mono hY hA hX hKS)

private lemma disjoint_prot_label_compl_featureNodeSet (K : Finset ι) :
    Disjoint ({CausalNode.prot} : Set (CausalNode ι)) ({.label} ∪ featureNodeSet Kᶜ) :=
  Set.disjoint_union_right.mpr ⟨by simp, disjoint_prot_featureNodeSet Kᶜ⟩

private lemma disjoint_label_compl_featureNodeSet_featureNodeSet (K : Finset ι) :
    Disjoint ({CausalNode.label} ∪ featureNodeSet Kᶜ) (featureNodeSet K) :=
  Set.disjoint_union_left.mpr
    ⟨disjoint_label_featureNodeSet K, (featureNodeSet_compl_disjoint K).symm⟩

section CausalDiscriminationTheorem2

variable {α : CausalNode ι → Type*} [∀ u, Fintype (α u)]
  [∀ u, MeasurableSpace (α u)] [∀ u, MeasurableSingletonClass (α u)]
  {D : Digraph (CausalNode ι)} {p : (∀ u : CausalNode ι, α u) → ℝ}

/-- Under the directed global Markov property on a digraph $D$, if `featureNodeSet S` d-separates
`.label` from `.prot`, then $S$ is path-discriminatory. -/
theorem isPathDiscriminatory_causal_of_dSeparated
    {hp : IsProbDist p} (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {S : Finset ι} (hsep : D.DSeparated {.label} {.prot} (featureNodeSet S)) :
    IsPathDiscriminatory causalLabel causalProt causalFeature hp.toPMF.toMeasure S := by
  rw [isPathDiscriminatory_def, featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalLabel_prot_featureSubset_eq_zero_iff hp S]
  exact hM (by simp) (disjoint_label_featureNodeSet S) (disjoint_prot_featureNodeSet S) hsep

/-- Under faithfulness on a digraph $D$, a feature subset $S$ is path-discriminatory if and only
if `featureNodeSet S` d-separates `.label` from `.prot`. -/
theorem isPathDiscriminatory_causal_iff_dSeparated
    {hp : IsProbDist p} (hf : IsFaithfulBayesianNetwork D p hp) (S : Finset ι) :
    IsPathDiscriminatory causalLabel causalProt causalFeature hp.toPMF.toMeasure S ↔
      D.DSeparated {.label} {.prot} (featureNodeSet S) := by
  rw [isPathDiscriminatory_def, featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalLabel_prot_featureSubset_eq_zero_iff hp S]
  exact isFaithfulBayesianNetwork_iff.mp hf (by simp)
    (disjoint_label_featureNodeSet S) (disjoint_prot_featureNodeSet S)

/-- Under the directed global Markov property on a digraph $D$, if `featureNodeSet S` d-separates
`.label` from `.prot`, then the discrimination coefficient factorizes as
$v^D(X_S) = I(Y; A) \cdot I(X_S; A) \cdot I(X_S; A \mid Y)$. -/
theorem discrimCoeff_causal_eq_of_dSeparated
    {hp : IsProbDist p} (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {S : Finset ι} (hsep : D.DSeparated {.label} {.prot} (featureNodeSet S)) :
    discrimCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure S =
      mutualInfoRVReal causalLabel causalProt hp.toPMF.toMeasure *
        mutualInfoRVReal (causalFeatureSubset S) causalProt hp.toPMF.toMeasure *
        condMutualInfoRVReal (causalFeatureSubset S) causalProt causalLabel hp.toPMF.toMeasure := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  exact (isPathDiscriminatory_causal_of_dSeparated hM hsep).discrimCoeff_eq
    (measurable_causalLabel (α := α)).aemeasurable
    (measurable_causalProt (α := α)).aemeasurable
    fun i ↦ (measurable_causalFeature (α := α) i).aemeasurable

/-- Under the directed global Markov property on a digraph $D$, if `featureNodeSet K` d-separates
`.prot` from `{.label} ∪ featureNodeSet Kᶜ`, then $K$ is directly connected
path-discriminatory. -/
theorem isDirectlyConnectedPathDiscriminatory_causal_of_dSeparated
    {hp : IsProbDist p} (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {K : Finset ι}
    (hsep : D.DSeparated {.prot} ({.label} ∪ featureNodeSet Kᶜ) (featureNodeSet K)) :
    IsDirectlyConnectedPathDiscriminatory causalLabel causalProt causalFeature
      hp.toPMF.toMeasure K := by
  rw [isDirectlyConnectedPathDiscriminatory_def, featureSubset_causalFeature_eq,
    featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalProt_label_compl_featureSubset_eq_zero_iff hp K]
  exact hM (disjoint_prot_label_compl_featureNodeSet K) (disjoint_prot_featureNodeSet K)
    (disjoint_label_compl_featureNodeSet_featureNodeSet K) hsep

/-- Under the directed global Markov property on a fairness causal DAG $D$, if $K$ contains every
child of `.prot` and every co-parent (spouse) of a child of `.prot`, then $K$ is directly
connected path-discriminatory. -/
theorem isDirectlyConnectedPathDiscriminatory_causal_of_children_spouses
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {K : Finset ι}
    (hchild : ∀ i, D.Adj .prot (.feature i) → i ∈ K)
    (hspouse : ∀ i, D.Adj .prot (.feature i) → ∀ j, D.Adj (.feature j) (.feature i) → j ∈ K) :
    IsDirectlyConnectedPathDiscriminatory causalLabel causalProt causalFeature
      hp.toPMF.toMeasure K :=
  isDirectlyConnectedPathDiscriminatory_causal_of_dSeparated hM
    ((hG.dSeparated_prot_compl_iff K).mpr ⟨hchild, hspouse⟩)

/-- Under faithfulness on a fairness causal DAG $D$, a feature subset $K$ is directly connected
path-discriminatory if and only if $K$ contains every child of `.prot` and every co-parent
(spouse) of a child of `.prot`. -/
theorem isDirectlyConnectedPathDiscriminatory_causal_iff_children_spouses
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hf : IsFaithfulBayesianNetwork D p hp) (K : Finset ι) :
    IsDirectlyConnectedPathDiscriminatory causalLabel causalProt causalFeature
      hp.toPMF.toMeasure K ↔
      (∀ i, D.Adj .prot (.feature i) → i ∈ K) ∧
      (∀ i, D.Adj .prot (.feature i) → ∀ j, D.Adj (.feature j) (.feature i) → j ∈ K) := by
  rw [isDirectlyConnectedPathDiscriminatory_def, featureSubset_causalFeature_eq,
    featureSubset_causalFeature_eq,
    condMutualInfoRVReal_causalProt_label_compl_featureSubset_eq_zero_iff hp K,
    isFaithfulBayesianNetwork_iff.mp hf (disjoint_prot_label_compl_featureNodeSet K)
      (disjoint_prot_featureNodeSet K) (disjoint_label_compl_featureNodeSet_featureNodeSet K),
    hG.dSeparated_prot_compl_iff K]

/-- Under the directed global Markov property on a fairness causal DAG $D$, if $K$ contains every
child of `.prot` and every co-parent (spouse) of a child of `.prot`, then $K$ globally maximizes
the discrimination coefficient: $v^D(X_S) \le v^D(X_K)$ for every $S \subseteq \iota$. -/
theorem discrimCoeff_causal_le_of_children_spouses
    (hG : IsFairnessCausalGraph D) {hp : IsProbDist p}
    (hM : IsDirectedGlobalMarkov D (configCondIndep hp))
    {K : Finset ι}
    (hchild : ∀ i, D.Adj .prot (.feature i) → i ∈ K)
    (hspouse : ∀ i, D.Adj .prot (.feature i) → ∀ j, D.Adj (.feature j) (.feature i) → j ∈ K)
    (S : Finset ι) :
    discrimCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure S ≤
      discrimCoeff causalLabel causalProt causalFeature hp.toPMF.toMeasure K := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  exact (isDirectlyConnectedPathDiscriminatory_causal_of_children_spouses
    hG hM hchild hspouse).discrimCoeff_le
    (measurable_causalLabel (α := α)).aemeasurable
    (measurable_causalProt (α := α)).aemeasurable
    (fun i ↦ (measurable_causalFeature (α := α) i).aemeasurable) S

end CausalDiscriminationTheorem2

end DiscriminationCoefficient

end Papers.arxiv_2106_00772
