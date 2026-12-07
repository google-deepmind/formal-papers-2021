module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification and testing in a stochastic block model with two unequal communities",
   arXiv:2105.08478 (v2), https://arxiv.org/abs/2105.08478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2105_08478.AffinityBounds
public import Papers.arxiv_2105_08478.GraphLaw
public import Papers.arxiv_2105_08478.ParamSpace

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Disagreement Binomial Laws, Likelihood Ratio, and Pairwise Testing Power

Formalizes the disagreement edge-count statistics $(S_n, T_n)$ on $D_1(\theta, \eta)$ and
$D_2(\theta, \eta)$, their independent joint `ProbabilityTheory.binomial` laws under $P_\theta$
and $P_\eta$, the closed-form planted bi-section likelihood ratio $p_\eta(G) / p_\theta(G)$, the
exact graph Hellinger affinity identity bridging `InformationTheory.hellingerAffinity` on
`graphMeasure` to `bernoulliHellingerAffinity`, and the pairwise likelihood-ratio test power bound
for `arXiv:2105.08478v2`, proved under standard Lean axioms.

## Main declarations

- **Disagreement edge counts and joint Binomial laws**: `agreeDisagreeEdgeCount`,
  `disagreeAgreeEdgeCount`, `map_agreeDisagree_disagreeAgree_eq_binomial_prod`, and
  `map_agreeDisagree_disagreeAgree_alt_eq_binomial_prod`.
- **Exact planted bi-section likelihood ratio**: `graphLikelihood_div_eq`.
- **Graph Hellinger affinity and canonical `InformationTheory.hellingerAffinity` bridge**:
  `sum_sqrt_graphLikelihood_mul`, `sum_sqrt_graphLikelihood_mul_hamming`,
  `hellingerAffinity_graphMeasure`, and `hellingerAffinity_graphMeasure_hamming`.
- **Likelihood-ratio test and pairwise testing power**: `likelihoodRatioTest`,
  `likelihoodRatioTest_pointwise_eq_min`, `likelihoodRatioTest_testing_power`,
  `testing_power_pair`, and `testing_power_pair_hamming`.

## Source correspondence

- Disagreement edge counts, joint Binomial laws, likelihood ratio, and pairwise testing power
  (Appendix B, `withmorepriors.tex:1501-1570`, and Lemma B.1, `withmorepriors.tex:1561-1569`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2105_08478

private lemma sqrt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma edgeProb_eq_iff_not_disagree {n : ℕ} {p q : ℝ}
    (θ η : Fin n → Bool) {e : Fin n × Fin n} (he : e ∈ upperPairs n)
    (h1 : e ∉ agreeDisagreePairs θ η) (h2 : e ∉ disagreeAgreePairs θ η) :
    edgeProb p q η e.1 e.2 = edgeProb p q θ e.1 e.2 := by
  rw [mem_upperPairs] at he; rw [mem_agreeDisagreePairs] at h1; rw [mem_disagreeAgreePairs] at h2
  rw [edgeProb_def, edgeProb_def]
  by_cases hθ : θ e.1 = θ e.2 <;> by_cases hη : η e.1 = η e.2
  · simp [hθ, hη]
  · exact absurd ⟨he, hθ, hη⟩ h1
  · exact absurd ⟨he, hθ, hη⟩ h2
  · simp [hθ, hη]

/-! ### Disagreement Edge Counts and Joint Binomial Laws -/

/-- Number of edges in `G` whose endpoints belong to `agreeDisagreePairs θ η`. -/
noncomputable def agreeDisagreeEdgeCount {n : ℕ} (θ η : Fin n → Bool)
    (G : SimpleGraph (Fin n)) : ℕ :=
  (@Finset.filter _ (fun e ↦ G.Adj e.1 e.2) (fun _ ↦ Classical.propDecidable _)
    (agreeDisagreePairs θ η)).card

/-- Definitional expansion of `agreeDisagreeEdgeCount` as a filtered cardinality. -/
theorem agreeDisagreeEdgeCount_def {n : ℕ} (θ η : Fin n → Bool)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    agreeDisagreeEdgeCount θ η G =
      ((agreeDisagreePairs θ η).filter (fun e ↦ G.Adj e.1 e.2)).card := by
  dsimp only [agreeDisagreeEdgeCount]; congr 1; ext e; simp

/-- Number of edges in `G` whose endpoints belong to `disagreeAgreePairs θ η`. -/
noncomputable def disagreeAgreeEdgeCount {n : ℕ} (θ η : Fin n → Bool)
    (G : SimpleGraph (Fin n)) : ℕ :=
  (@Finset.filter _ (fun e ↦ G.Adj e.1 e.2) (fun _ ↦ Classical.propDecidable _)
    (disagreeAgreePairs θ η)).card

/-- Definitional expansion of `disagreeAgreeEdgeCount` as a filtered cardinality. -/
theorem disagreeAgreeEdgeCount_def {n : ℕ} (θ η : Fin n → Bool)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    disagreeAgreeEdgeCount θ η G =
      ((disagreeAgreePairs θ η).filter (fun e ↦ G.Adj e.1 e.2)).card := by
  dsimp only [disagreeAgreeEdgeCount]; congr 1; ext e; simp

/-- The count `agreeDisagreeEdgeCount θ η G` is at most `(agreeDisagreePairs θ η).card`. -/
theorem agreeDisagreeEdgeCount_le {n : ℕ} (θ η : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    agreeDisagreeEdgeCount θ η G ≤ (agreeDisagreePairs θ η).card := by
  classical rw [agreeDisagreeEdgeCount_def]; exact Finset.card_filter_le _ _

/-- The count `disagreeAgreeEdgeCount θ η G` is at most `(disagreeAgreePairs θ η).card`. -/
theorem disagreeAgreeEdgeCount_le {n : ℕ} (θ η : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    disagreeAgreeEdgeCount θ η G ≤ (disagreeAgreePairs θ η).card := by
  classical rw [disagreeAgreeEdgeCount_def]; exact Finset.card_filter_le _ _

/-- Swapping `θ` and `η` exchanges `agreeDisagreeEdgeCount` with `disagreeAgreeEdgeCount`. -/
theorem agreeDisagreeEdgeCount_swap {n : ℕ} (θ η : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    agreeDisagreeEdgeCount θ η G = disagreeAgreeEdgeCount η θ G := by
  classical rw [agreeDisagreeEdgeCount_def, disagreeAgreeEdgeCount_def, agreeDisagreePairs_swap]

/-- On identical parameters, `agreeDisagreeEdgeCount θ θ G` vanishes. -/
@[simp]
theorem agreeDisagreeEdgeCount_self {n : ℕ} (θ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    agreeDisagreeEdgeCount θ θ G = 0 := by classical simp [agreeDisagreeEdgeCount_def]

/-- On identical parameters, `disagreeAgreeEdgeCount θ θ G` vanishes. -/
@[simp]
theorem disagreeAgreeEdgeCount_self {n : ℕ} (θ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    disagreeAgreeEdgeCount θ θ G = 0 := by classical simp [disagreeAgreeEdgeCount_def]

private lemma sum_pi_bool_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (w : ι → Bool → ℝ)
    (g₁ : ({i : ι // P i} → Bool) → ℝ) (g₂ : ({i : ι // ¬ P i} → Bool) → ℝ) :
    (∑ x : ι → Bool, g₁ (fun i ↦ x i.1) * g₂ (fun i ↦ x i.1) * ∏ i : ι, w i (x i)) =
      (∑ x₁ : {i : ι // P i} → Bool, g₁ x₁ * ∏ i, w i.1 (x₁ i)) *
        (∑ x₂ : {i : ι // ¬ P i} → Bool, g₂ x₂ * ∏ i, w i.1 (x₂ i)) := by
  let e : (({i : ι // P i} → Bool) × ({i : ι // ¬ P i} → Bool)) ≃ (ι → Bool) :=
    { toFun := fun p i ↦ if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      invFun := fun x ↦ (fun i ↦ x i.1, fun i ↦ x i.1)
      left_inv := fun ⟨p₁, p₂⟩ ↦
        Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun i ↦ by simp [i.2])
      right_inv := fun x ↦ funext fun i ↦ by by_cases h : P i <;> simp [h] }
  rw [← Equiv.sum_comp e]
  have hterm : ∀ p : ({i : ι // P i} → Bool) × ({i : ι // ¬ P i} → Bool),
      g₁ (fun i ↦ e p i.1) * g₂ (fun i ↦ e p i.1) * (∏ i : ι, w i (e p i)) =
        (g₁ p.1 * ∏ i : {i : ι // P i}, w i.1 (p.1 i)) *
          (g₂ p.2 * ∏ i : {i : ι // ¬ P i}, w i.1 (p.2 i)) := by
    intro ⟨x₁, x₂⟩
    have h1 : (fun i : {i : ι // P i} ↦ e (x₁, x₂) i.1) = x₁ := funext fun i ↦ by simp [e, i.2]
    have h2 : (fun i : {i : ι // ¬ P i} ↦ e (x₁, x₂) i.1) = x₂ := funext fun i ↦ by simp [e, i.2]
    have hprod : (∏ i : ι, w i (e (x₁, x₂) i)) =
        (∏ i : {i : ι // P i}, w i.1 (x₁ i)) * (∏ i : {i : ι // ¬ P i}, w i.1 (x₂ i)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i ↦ w i (e (x₁, x₂) i))]
      congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ by simp [e, i.2]
    rw [h1, h2, hprod]; ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

private lemma sum_bool_prod_eq_choose_mul_pow {β : Type*} [Fintype β] [DecidableEq β]
    (r : ℝ) (k : ℕ) :
    (∑ x : β → Bool,
      (if (Finset.univ.filter (fun b : β ↦ x b = true)).card = k then (1 : ℝ) else 0) *
        ∏ b : β, (if x b then r else 1 - r)) =
      ((Fintype.card β).choose k : ℝ) * r ^ k * (1 - r) ^ (Fintype.card β - k) := by
  have hterm : ∀ x : β → Bool,
      (if (Finset.univ.filter (fun b : β ↦ x b = true)).card = k then (1 : ℝ) else 0) *
          (∏ b : β, if x b then r else 1 - r) =
        if (Finset.univ.filter (fun b : β ↦ x b = true)).card = k
        then r ^ k * (1 - r) ^ (Fintype.card β - k) else 0 := by
    intro x
    split_ifs with hk
    · rw [one_mul, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun b : β ↦ x b = true)
        (fun b ↦ if x b then r else 1 - r)]
      have hp1 : (∏ b ∈ Finset.univ.filter (fun b : β ↦ x b = true),
          if x b then r else 1 - r) = r ^ k := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ r) fun b hb ↦
          by simp [(Finset.mem_filter.mp hb).2], Finset.prod_const, hk]
      have hcard_not : (Finset.univ.filter (fun b : β ↦ ¬ x b = true)).card =
          Fintype.card β - k := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset β)) (p := fun b : β ↦ x b = true)
        rw [hk, Finset.card_univ] at hsum; omega
      have hp2 : (∏ b ∈ Finset.univ.filter (fun b : β ↦ ¬ x b = true),
          if x b then r else 1 - r) = (1 - r) ^ (Fintype.card β - k) := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ 1 - r) fun b hb ↦
          by simp [(Finset.mem_filter.mp hb).2], Finset.prod_const, hcard_not]
      rw [hp1, hp2]
    · simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : β → Bool ↦
      (Finset.univ.filter (fun b : β ↦ x b = true)).card = k)).card =
      (Fintype.card β).choose k := by
    rw [show (Fintype.card β).choose k = ((Finset.univ : Finset β).powersetCard k).card by
      rw [Finset.card_powersetCard, Finset.card_univ]]
    refine Finset.card_bij (fun x _ ↦ Finset.univ.filter (fun b : β ↦ x b = true)) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ h
      ext b; have hb := Finset.ext_iff.mp h b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      cases hx₁ : x₁ b <;> cases hx₂ : x₂ b <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun b ↦ decide (b ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by ext b; simp⟩
      rw [show Finset.univ.filter (fun b : β ↦ decide (b ∈ S) = true) = S by ext b; simp, hS.2]
  rw [hcard]; ring

/-- Under $P_\theta$, the disagreement edge-count pair `(S_n, T_n)` has the independent product
Binomial law `Bin(|D_1(θ, η)|, p) × Bin(|D_2(θ, η)|, q)`. -/
theorem map_agreeDisagree_disagreeAgree_eq_binomial_prod {n : ℕ} (p q : unitInterval)
    (θ η : Fin n → Bool) :
    (graphMeasure (p : ℝ) (q : ℝ) θ).map
        (fun G ↦ (agreeDisagreeEdgeCount θ η G, disagreeAgreeEdgeCount θ η G)) =
      (ProbabilityTheory.binomial (agreeDisagreePairs θ η).card p).prod
        (ProbabilityTheory.binomial (disagreeAgreePairs θ η).card q) := by
  classical
  have hp : (p : ℝ) ∈ Set.Icc 0 1 := ⟨p.2.1, p.2.2⟩
  have hq : (q : ℝ) ∈ Set.Icc 0 1 := ⟨q.2.1, q.2.2⟩
  have := isProbabilityMeasure_graphMeasure hp hq θ
  let f : SimpleGraph (Fin n) → ℕ × ℕ :=
    fun G ↦ (agreeDisagreeEdgeCount θ η G, disagreeAgreeEdgeCount θ η G)
  refine Measure.ext_of_singleton fun ⟨s, t⟩ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (s, t)),
    ← ENNReal.ofReal_toReal (measure_ne_top (graphMeasure (p : ℝ) (q : ℝ) θ) (f ⁻¹' {(s, t)})),
    ← ENNReal.ofReal_toReal (measure_ne_top
      ((ProbabilityTheory.binomial (agreeDisagreePairs θ η).card p).prod
        (ProbabilityTheory.binomial (disagreeAgreePairs θ η).card q)) {(s, t)})]
  congr 1
  change (graphMeasure (p : ℝ) (q : ℝ) θ).real (f ⁻¹' {(s, t)}) =
    ((ProbabilityTheory.binomial (agreeDisagreePairs θ η).card p).prod
      (ProbabilityTheory.binomial (disagreeAgreePairs θ η).card q)).real {(s, t)}
  rw [Set.singleton_prod_singleton.symm, measureReal_prod_prod,
    ProbabilityTheory.binomial_real_singleton, ProbabilityTheory.binomial_real_singleton,
    Set.singleton_prod_singleton, graphMeasure_real_apply_ite hp hq θ (f ⁻¹' {(s, t)}),
    ← Equiv.sum_comp (graphUpperPairsEquiv n).symm]
  let P₁ : upperPairs n → Prop := fun e ↦ e.1 ∈ agreeDisagreePairs θ η
  let ι' := {e : upperPairs n // ¬ P₁ e}
  let P₂ : ι' → Prop := fun u ↦ u.1.1 ∈ disagreeAgreePairs θ η
  let w : upperPairs n → Bool → ℝ := fun e b ↦
    if b then edgeProb (p : ℝ) (q : ℝ) θ e.1.1 e.1.2
    else 1 - edgeProb (p : ℝ) (q : ℝ) θ e.1.1 e.1.2
  have hS_eq : ∀ x : upperPairs n → Bool,
      agreeDisagreeEdgeCount θ η ((graphUpperPairsEquiv n).symm x) =
        (Finset.univ.filter (fun i : {e : upperPairs n // P₁ e} ↦ x i.1 = true)).card := by
    intro x; rw [agreeDisagreeEdgeCount_def]
    refine (Finset.card_bij (fun (i : {e : upperPairs n // P₁ e}) _ ↦ i.1.1) ?_ ?_ ?_).symm
    · intro i hi
      exact Finset.mem_filter.mpr ⟨i.2, (graphUpperPairsEquiv_symm_adj_of_lt x
        (mem_upperPairs.mp i.1.2)).mpr (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h; exact Subtype.ext (Subtype.ext h)
    · intro a ha; rw [Finset.mem_filter] at ha
      have hlt : a.1 < a.2 := (mem_agreeDisagreePairs.mp ha.1).1
      exact ⟨⟨⟨a, mem_upperPairs.mpr hlt⟩, ha.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (graphUpperPairsEquiv_symm_adj_of_lt x hlt).mp ha.2⟩, rfl⟩
  have hT_eq : ∀ x : upperPairs n → Bool,
      disagreeAgreeEdgeCount θ η ((graphUpperPairsEquiv n).symm x) =
        (Finset.univ.filter (fun u : {u : ι' // P₂ u} ↦ x u.1.1 = true)).card := by
    intro x; rw [disagreeAgreeEdgeCount_def]
    refine (Finset.card_bij (fun (u : {u : ι' // P₂ u}) _ ↦ u.1.1.1) ?_ ?_ ?_).symm
    · intro u hu
      exact Finset.mem_filter.mpr ⟨u.2, (graphUpperPairsEquiv_symm_adj_of_lt x
        (mem_upperPairs.mp u.1.1.2)).mpr (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext (Subtype.ext (Subtype.ext h))
    · intro a ha; rw [Finset.mem_filter] at ha
      have hlt : a.1 < a.2 := (mem_disagreeAgreePairs.mp ha.1).1
      exact ⟨⟨⟨⟨a, mem_upperPairs.mpr hlt⟩, Finset.disjoint_right.mp
        (disjoint_agreeDisagreePairs_disagreeAgreePairs θ η) ha.1⟩, ha.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (graphUpperPairsEquiv_symm_adj_of_lt x hlt).mp ha.2⟩, rfl⟩
  have hcard₁ : Fintype.card {e : upperPairs n // P₁ e} = (agreeDisagreePairs θ η).card := by
    rw [← Fintype.card_coe (agreeDisagreePairs θ η)]
    exact Fintype.card_congr
      { toFun := fun i ↦ ⟨i.1.1, i.2⟩
        invFun := fun a ↦ ⟨⟨a.1, mem_upperPairs.mpr (mem_agreeDisagreePairs.mp a.2).1⟩, a.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard₂ : Fintype.card {u : ι' // P₂ u} = (disagreeAgreePairs θ η).card := by
    rw [← Fintype.card_coe (disagreeAgreePairs θ η)]
    exact Fintype.card_congr
      { toFun := fun u ↦ ⟨u.1.1.1, u.2⟩
        invFun := fun a ↦ ⟨⟨⟨a.1, mem_upperPairs.mpr (mem_disagreeAgreePairs.mp a.2).1⟩,
          Finset.disjoint_right.mp (disjoint_agreeDisagreePairs_disagreeAgreePairs θ η) a.2⟩, a.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let g₁ : ({e : upperPairs n // P₁ e} → Bool) → ℝ := fun x₁ ↦
    if (Finset.univ.filter (fun i ↦ x₁ i = true)).card = s then 1 else 0
  let g₂ : (ι' → Bool) → ℝ := fun x₂ ↦
    if (Finset.univ.filter (fun u : {u : ι' // P₂ u} ↦ x₂ u.1 = true)).card = t then 1 else 0
  have hrewrite : ∀ x : upperPairs n → Bool,
      (if (graphUpperPairsEquiv n).symm x ∈ f ⁻¹' {(s, t)}
        then graphLikelihood (p : ℝ) (q : ℝ) θ ((graphUpperPairsEquiv n).symm x) else 0) =
        g₁ (fun i ↦ x i.1) * g₂ (fun u ↦ x u.1) * ∏ e : upperPairs n, w e (x e) := by
    intro x
    have hmem : (graphUpperPairsEquiv n).symm x ∈ f ⁻¹' {(s, t)} ↔
        (Finset.univ.filter (fun i : {e : upperPairs n // P₁ e} ↦ x i.1 = true)).card = s ∧
          (Finset.univ.filter (fun u : {u : ι' // P₂ u} ↦ x u.1.1 = true)).card = t := by
      simp [f, Prod.ext_iff, hS_eq x, hT_eq x]
    rw [graphLikelihood_eq_prod_equiv,
      show (∏ e : upperPairs n, if graphUpperPairsEquiv n ((graphUpperPairsEquiv n).symm x) e
        then edgeProb (p : ℝ) (q : ℝ) θ e.1.1 e.1.2
        else 1 - edgeProb (p : ℝ) (q : ℝ) θ e.1.1 e.1.2) = ∏ e : upperPairs n, w e (x e) from
        Finset.prod_congr rfl fun e _ ↦ by simp [w]]
    by_cases hA : (Finset.univ.filter (fun i : {e : upperPairs n // P₁ e} ↦
        x i.1 = true)).card = s <;>
      by_cases hB : (Finset.univ.filter (fun u : {u : ι' // P₂ u} ↦
        x u.1.1 = true)).card = t
    · simp [hmem.mpr ⟨hA, hB⟩, g₁, g₂, hA, hB]
    · simp [show (graphUpperPairsEquiv n).symm x ∉ f ⁻¹' {(s, t)} from fun h ↦ hB (hmem.mp h).2,
        g₁, g₂, hA, hB]
    · simp [show (graphUpperPairsEquiv n).symm x ∉ f ⁻¹' {(s, t)} from fun h ↦ hA (hmem.mp h).1,
        g₁, g₂, hA, hB]
    · simp [show (graphUpperPairsEquiv n).symm x ∉ f ⁻¹' {(s, t)} from fun h ↦ hA (hmem.mp h).1,
        g₁, g₂, hA, hB]
  simp_rw [hrewrite]
  rw [sum_pi_bool_split P₁ w g₁ g₂]
  have hfac₁ : (∑ x₁ : {e : upperPairs n // P₁ e} → Bool, g₁ x₁ * ∏ i, w i.1 (x₁ i)) =
      ((agreeDisagreePairs θ η).card.choose s : ℝ) * (p : ℝ) ^ s *
        (1 - (p : ℝ)) ^ ((agreeDisagreePairs θ η).card - s) := by
    have hw₁ : ∀ (i : {e : upperPairs n // P₁ e}) (b : Bool),
        w i.1 b = if b then (p : ℝ) else 1 - (p : ℝ) := fun i b ↦ by
      simp [w, edgeProb_def, (mem_agreeDisagreePairs.mp i.2).2.1]
    simp_rw [hw₁, g₁]; rw [sum_bool_prod_eq_choose_mul_pow, hcard₁]
  let h₁ : ({u : ι' // P₂ u} → Bool) → ℝ := fun y₁ ↦
    if (Finset.univ.filter (fun u ↦ y₁ u = true)).card = t then 1 else 0
  have hfac₂ : (∑ x₂ : ι' → Bool, g₂ x₂ * ∏ u, w u.1 (x₂ u)) =
      ((disagreeAgreePairs θ η).card.choose t : ℝ) * (q : ℝ) ^ t *
        (1 - (q : ℝ)) ^ ((disagreeAgreePairs θ η).card - t) := by
    have hg₂ : ∀ x₂ : ι' → Bool,
        g₂ x₂ * (∏ u : ι', w u.1 (x₂ u)) =
          h₁ (fun u ↦ x₂ u.1) * (fun _ : {u : ι' // ¬ P₂ u} → Bool ↦ (1 : ℝ)) (fun u ↦ x₂ u.1) *
            ∏ u : ι', w u.1 (x₂ u) := fun x₂ ↦ by simp [g₂, h₁]
    simp_rw [hg₂]
    rw [sum_pi_bool_split P₂ (fun u b ↦ w u.1 b) h₁ (fun _ ↦ 1)]
    have hw₂ : ∀ (u : {u : ι' // P₂ u}) (b : Bool),
        w u.1.1 b = if b then (q : ℝ) else 1 - (q : ℝ) := fun u b ↦ by
      simp [w, edgeProb_def, (mem_disagreeAgreePairs.mp u.2).2.1]
    have hrest : (∑ y₂ : {u : ι' // ¬ P₂ u} → Bool, (1 : ℝ) * ∏ v, w v.1.1 (y₂ v)) = 1 := by
      simp_rw [one_mul]
      rw [← Fintype.prod_sum (fun (v : {u : ι' // ¬ P₂ u}) (b : Bool) ↦ w v.1.1 b)]
      exact Finset.prod_eq_one fun v _ ↦ by simp [w]
    rw [hrest, mul_one]; simp_rw [hw₂, h₁]; rw [sum_bool_prod_eq_choose_mul_pow, hcard₂]
  rw [hfac₁, hfac₂]

/-- Under the alternative parameter $P_\eta$, the disagreement edge-count pair `(S_n, T_n)` has
the independent product Binomial law `Bin(|D_1(θ, η)|, q) × Bin(|D_2(θ, η)|, p)`. -/
theorem map_agreeDisagree_disagreeAgree_alt_eq_binomial_prod {n : ℕ} (p q : unitInterval)
    (θ η : Fin n → Bool) :
    (graphMeasure (p : ℝ) (q : ℝ) η).map
        (fun G ↦ (agreeDisagreeEdgeCount θ η G, disagreeAgreeEdgeCount θ η G)) =
      (ProbabilityTheory.binomial (agreeDisagreePairs θ η).card q).prod
        (ProbabilityTheory.binomial (disagreeAgreePairs θ η).card p) := by
  have hswap := congrArg (Measure.map Prod.swap)
    (map_agreeDisagree_disagreeAgree_eq_binomial_prod p q η θ)
  rw [Measure.map_map measurable_swap Measurable.of_discrete, Measure.prod_swap] at hswap
  have hfun : Prod.swap ∘ (fun G ↦ (agreeDisagreeEdgeCount η θ G, disagreeAgreeEdgeCount η θ G)) =
      fun G ↦ (agreeDisagreeEdgeCount θ η G, disagreeAgreeEdgeCount θ η G) := by
    ext G <;> simp [agreeDisagreeEdgeCount_swap]
  rwa [hfun, ← agreeDisagreePairs_swap θ η, agreeDisagreePairs_swap η θ] at hswap

/-! ### Exact Planted Bi-Section Likelihood Ratio -/

/-- Exact likelihood-ratio formula in terms of the disagreement edge counts `S_n` and `T_n` and
the disagreement set cardinalities `|D_1|` and `|D_2|`, valid for `p, q ∈ (0, 1)`. -/
theorem graphLikelihood_div_eq {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (θ η : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    graphLikelihood p q η G / graphLikelihood p q θ G =
      ((1 - p) / p * (q / (1 - q))) ^
          ((agreeDisagreeEdgeCount θ η G : ℤ) - disagreeAgreeEdgeCount θ η G) *
        ((1 - q) / (1 - p)) ^
          (((agreeDisagreePairs θ η).card : ℤ) - (disagreeAgreePairs θ η).card) := by
  classical
  have hp0 : p ≠ 0 := hp.1.ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  have hp1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  let r : Fin n × Fin n → ℝ := fun e ↦
    (if G.Adj e.1 e.2 then edgeProb p q η e.1 e.2 else 1 - edgeProb p q η e.1 e.2) /
      (if G.Adj e.1 e.2 then edgeProb p q θ e.1 e.2 else 1 - edgeProb p q θ e.1 e.2)
  have hdiv : graphLikelihood p q η G / graphLikelihood p q θ G = ∏ e ∈ upperPairs n, r e := by
    rw [graphLikelihood_def, graphLikelihood_def, ← Finset.prod_div_distrib]
  have hsub1 : agreeDisagreePairs θ η ⊆ upperPairs n := fun e he ↦
    mem_upperPairs.mpr (mem_agreeDisagreePairs.mp he).1
  have hsub2 : disagreeAgreePairs θ η ⊆ upperPairs n := fun e he ↦
    mem_upperPairs.mpr (mem_disagreeAgreePairs.mp he).1
  have hrest : ∀ e ∈ upperPairs n \ (agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η),
      r e = 1 := by
    intro e he
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at he
    have heq := edgeProb_eq_iff_not_disagree (p := p) (q := q) θ η he.1 he.2.1 he.2.2
    have hmem := edgeProb_mem_Ioo hp hq θ e.1 e.2
    have hden :
        (if G.Adj e.1 e.2 then edgeProb p q θ e.1 e.2 else 1 - edgeProb p q θ e.1 e.2) ≠ 0 := by
      split_ifs
      · exact hmem.1.ne'
      · exact (sub_pos.mpr hmem.2).ne'
    simp only [r, heq, div_self hden]
  have hprod_split : ∏ e ∈ upperPairs n, r e =
      (∏ e ∈ agreeDisagreePairs θ η, r e) * (∏ e ∈ disagreeAgreePairs θ η, r e) := by
    rw [← Finset.prod_sdiff (Finset.union_subset hsub1 hsub2), Finset.prod_eq_one hrest,
      one_mul, Finset.prod_union (disjoint_agreeDisagreePairs_disagreeAgreePairs θ η)]
  set A : ℝ := (1 - p) / p * (q / (1 - q))
  set B : ℝ := (1 - q) / (1 - p)
  have hA0 : A ≠ 0 := by positivity
  have hB0 : B ≠ 0 := by positivity
  have hprod1 : ∏ e ∈ agreeDisagreePairs θ η, r e =
      A ^ (agreeDisagreeEdgeCount θ η G : ℤ) * B ^ ((agreeDisagreePairs θ η).card : ℤ) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (agreeDisagreePairs θ η)
      (fun e ↦ G.Adj e.1 e.2) r
    have hadj : ∏ e ∈ (agreeDisagreePairs θ η).filter (fun e ↦ G.Adj e.1 e.2), r e =
        (q / p) ^ agreeDisagreeEdgeCount θ η G := by
      have hterm : ∀ e ∈ (agreeDisagreePairs θ η).filter (fun e ↦ G.Adj e.1 e.2),
          r e = q / p := by
        intro e he; rw [Finset.mem_filter, mem_agreeDisagreePairs] at he
        simp only [r, he.2, ↓reduceIte, edgeProb_def, he.1.2.1, he.1.2.2]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, agreeDisagreeEdgeCount_def]
    have hnadj : ∏ e ∈ (agreeDisagreePairs θ η).filter (fun e ↦ ¬ G.Adj e.1 e.2), r e =
        B ^ ((agreeDisagreePairs θ η).card - agreeDisagreeEdgeCount θ η G) := by
      have hterm : ∀ e ∈ (agreeDisagreePairs θ η).filter (fun e ↦ ¬ G.Adj e.1 e.2), r e = B := by
        intro e he; rw [Finset.mem_filter, mem_agreeDisagreePairs] at he
        simp only [r, he.2, ↓reduceIte, edgeProb_def, he.1.2.1, he.1.2.2, B]
      have hcard : ((agreeDisagreePairs θ η).filter (fun e ↦ ¬ G.Adj e.1 e.2)).card =
          (agreeDisagreePairs θ η).card - agreeDisagreeEdgeCount θ η G := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := agreeDisagreePairs θ η) (p := fun e ↦ G.Adj e.1 e.2)
        have heq := (agreeDisagreeEdgeCount_def θ η G).symm; omega
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
    have hqp : q / p = A * B := by simp only [A, B]; field_simp
    rw [← hsplit, hadj, hnadj, hqp, mul_pow, mul_assoc, ← pow_add,
      Nat.add_sub_of_le (agreeDisagreeEdgeCount_le θ η G), ← zpow_natCast, ← zpow_natCast]
  have hprod2 : ∏ e ∈ disagreeAgreePairs θ η, r e =
      A ^ (-(disagreeAgreeEdgeCount θ η G : ℤ)) *
        B ^ (-((disagreeAgreePairs θ η).card : ℤ)) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (disagreeAgreePairs θ η)
      (fun e ↦ G.Adj e.1 e.2) r
    have hadj : ∏ e ∈ (disagreeAgreePairs θ η).filter (fun e ↦ G.Adj e.1 e.2), r e =
        (p / q) ^ disagreeAgreeEdgeCount θ η G := by
      have hterm : ∀ e ∈ (disagreeAgreePairs θ η).filter (fun e ↦ G.Adj e.1 e.2),
          r e = p / q := by
        intro e he; rw [Finset.mem_filter, mem_disagreeAgreePairs] at he
        simp only [r, he.2, ↓reduceIte, edgeProb_def, he.1.2.1, he.1.2.2]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, disagreeAgreeEdgeCount_def]
    have hnadj : ∏ e ∈ (disagreeAgreePairs θ η).filter (fun e ↦ ¬ G.Adj e.1 e.2), r e =
        B⁻¹ ^ ((disagreeAgreePairs θ η).card - disagreeAgreeEdgeCount θ η G) := by
      have hterm : ∀ e ∈ (disagreeAgreePairs θ η).filter (fun e ↦ ¬ G.Adj e.1 e.2),
          r e = B⁻¹ := by
        intro e he; rw [Finset.mem_filter, mem_disagreeAgreePairs] at he
        simp only [r, he.2, ↓reduceIte, edgeProb_def, he.1.2.1, he.1.2.2, B, inv_div]
      have hcard : ((disagreeAgreePairs θ η).filter (fun e ↦ ¬ G.Adj e.1 e.2)).card =
          (disagreeAgreePairs θ η).card - disagreeAgreeEdgeCount θ η G := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := disagreeAgreePairs θ η) (p := fun e ↦ G.Adj e.1 e.2)
        have heq := (disagreeAgreeEdgeCount_def θ η G).symm; omega
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
    have hpq : p / q = A⁻¹ * B⁻¹ := by simp only [A, B]; field_simp
    rw [← hsplit, hadj, hnadj, hpq, mul_pow, mul_assoc, ← pow_add,
      Nat.add_sub_of_le (disagreeAgreeEdgeCount_le θ η G), inv_pow, inv_pow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg]
  rw [hdiv, hprod_split, hprod1, hprod2]
  calc
    (A ^ (agreeDisagreeEdgeCount θ η G : ℤ) * B ^ ((agreeDisagreePairs θ η).card : ℤ)) *
        (A ^ (-(disagreeAgreeEdgeCount θ η G : ℤ)) *
          B ^ (-((disagreeAgreePairs θ η).card : ℤ)))
        = (A ^ (agreeDisagreeEdgeCount θ η G : ℤ) * A ^ (-(disagreeAgreeEdgeCount θ η G : ℤ))) *
            (B ^ ((agreeDisagreePairs θ η).card : ℤ) *
              B ^ (-((disagreeAgreePairs θ η).card : ℤ))) := by ring
    _ = A ^ ((agreeDisagreeEdgeCount θ η G : ℤ) - disagreeAgreeEdgeCount θ η G) *
          B ^ (((agreeDisagreePairs θ η).card : ℤ) - (disagreeAgreePairs θ η).card) := by
        rw [← zpow_add₀ hA0, ← zpow_add₀ hB0, sub_eq_add_neg, sub_eq_add_neg]

/-! ### Graph Hellinger Affinity and Canonical `InformationTheory.hellingerAffinity` Bridge -/

/-- Exact Hellinger affinity sum over simple graphs between planted bi-section likelihoods
`p_θ` and `p_η`. -/
theorem sum_sqrt_graphLikelihood_mul {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (θ η : Fin n → Bool) :
    ∑ G : SimpleGraph (Fin n),
        Real.sqrt (graphLikelihood p q θ G * graphLikelihood p q η G) =
      bernoulliHellingerAffinity p q ^
        ((agreeDisagreePairs θ η).card + (disagreeAgreePairs θ η).card) := by
  rw [← Equiv.sum_comp (graphUpperPairsEquiv n).symm]
  have hterm : ∀ x : upperPairs n → Bool,
      Real.sqrt (graphLikelihood p q θ ((graphUpperPairsEquiv n).symm x) *
        graphLikelihood p q η ((graphUpperPairsEquiv n).symm x)) =
        ∏ e : upperPairs n, Real.sqrt (
          (if x e then edgeProb p q θ e.1.1 e.1.2 else 1 - edgeProb p q θ e.1.1 e.1.2) *
          (if x e then edgeProb p q η e.1.1 e.1.2 else 1 - edgeProb p q η e.1.1 e.1.2)) := by
    intro x
    rw [graphLikelihood_eq_prod_equiv, graphLikelihood_eq_prod_equiv]
    simp_rw [Equiv.apply_symm_apply]
    rw [← Finset.prod_mul_distrib]
    refine sqrt_finset_prod Finset.univ _ fun e _ ↦ ?_
    have hθ := edgeProb_mem_Icc hp hq θ e.1.1 e.1.2
    have hη := edgeProb_mem_Icc hp hq η e.1.1 e.1.2
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith [hθ.1, hθ.2, hη.1, hη.2]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (e : upperPairs n) (b : Bool) ↦ Real.sqrt (
    (if b then edgeProb p q θ e.1.1 e.1.2 else 1 - edgeProb p q θ e.1.1 e.1.2) *
    (if b then edgeProb p q η e.1.1 e.1.2 else 1 - edgeProb p q η e.1.1 e.1.2)))]
  have hfactor : ∀ e : upperPairs n,
      (∑ b : Bool, Real.sqrt (
        (if b then edgeProb p q θ e.1.1 e.1.2 else 1 - edgeProb p q θ e.1.1 e.1.2) *
        (if b then edgeProb p q η e.1.1 e.1.2 else 1 - edgeProb p q η e.1.1 e.1.2))) =
        if e.1 ∈ agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η
        then bernoulliHellingerAffinity p q else 1 := by
    intro e
    have hlt : e.1.1 < e.1.2 := mem_upperPairs.mp e.2
    rw [show (∑ b : Bool, Real.sqrt (
        (if b then edgeProb p q θ e.1.1 e.1.2 else 1 - edgeProb p q θ e.1.1 e.1.2) *
        (if b then edgeProb p q η e.1.1 e.1.2 else 1 - edgeProb p q η e.1.1 e.1.2))) =
        bernoulliHellingerAffinity (edgeProb p q θ e.1.1 e.1.2)
          (edgeProb p q η e.1.1 e.1.2) by simp [bernoulliHellingerAffinity_def]]
    by_cases hθ : θ e.1.1 = θ e.1.2 <;> by_cases hη : η e.1.1 = η e.1.2
    · simp [edgeProb_def, hθ, hη, bernoulliHellingerAffinity_self hp,
        show e.1 ∉ agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η by
          simp [Finset.mem_union, mem_agreeDisagreePairs, mem_disagreeAgreePairs, hθ, hη]]
    · simp [edgeProb_def, hθ, hη, show e.1 ∈ agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η by
        simp [Finset.mem_union, mem_agreeDisagreePairs, hlt, hθ, hη]]
    · simp [edgeProb_def, hθ, hη, bernoulliHellingerAffinity_symm,
        show e.1 ∈ agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η by
          simp [Finset.mem_union, mem_disagreeAgreePairs, hlt, hθ, hη]]
    · simp [edgeProb_def, hθ, hη, bernoulliHellingerAffinity_self hq,
        show e.1 ∉ agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η by
          simp [Finset.mem_union, mem_agreeDisagreePairs, mem_disagreeAgreePairs, hθ, hη]]
  simp_rw [hfactor]
  rw [Finset.prod_coe_sort (upperPairs n) (fun e ↦
    if e ∈ agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η
    then bernoulliHellingerAffinity p q else 1)]
  have hsub : agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η ⊆ upperPairs n := fun e he ↦ by
    rcases Finset.mem_union.mp he with h | h
    · exact mem_upperPairs.mpr (mem_agreeDisagreePairs.mp h).1
    · exact mem_upperPairs.mpr (mem_disagreeAgreePairs.mp h).1
  rw [← Finset.prod_sdiff hsub,
    Finset.prod_eq_one (s := upperPairs n \ (agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η))
      (fun e he ↦ by simp [(Finset.mem_sdiff.mp he).2]),
    one_mul,
    Finset.prod_congr rfl (g := fun _ ↦ bernoulliHellingerAffinity p q)
      (fun e he ↦ by simp [he]),
    Finset.prod_const,
    Finset.card_union_of_disjoint (disjoint_agreeDisagreePairs_disagreeAgreePairs θ η)]

/-- Hamming-distance form of `sum_sqrt_graphLikelihood_mul`. -/
theorem sum_sqrt_graphLikelihood_mul_hamming {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (θ η : Fin n → Bool) :
    ∑ G : SimpleGraph (Fin n),
        Real.sqrt (graphLikelihood p q θ G * graphLikelihood p q η G) =
      bernoulliHellingerAffinity p q ^ (hammingDist θ η * (n - hammingDist θ η)) := by
  rw [sum_sqrt_graphLikelihood_mul hp hq θ η, card_agreeDisagreePairs_add_disagreeAgreePairs θ η]

/-- Exact formula for the canonical `InformationTheory.hellingerAffinity` between two planted
bi-section graph laws `P_θ` and `P_η` in terms of `bernoulliHellingerAffinity`. -/
theorem hellingerAffinity_graphMeasure {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (θ η : Fin n → Bool) :
    InformationTheory.hellingerAffinity (graphMeasure p q θ) (graphMeasure p q η) =
      bernoulliHellingerAffinity p q ^
        ((agreeDisagreePairs θ η).card + (disagreeAgreePairs θ η).card) := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  have := isProbabilityMeasure_graphMeasure hp hq η
  rw [InformationTheory.hellingerAffinity_eq_sum_sqrt]
  simp_rw [graphMeasure_real_singleton hp hq]
  exact sum_sqrt_graphLikelihood_mul hp hq θ η

/-- Hamming-distance form of `hellingerAffinity_graphMeasure`. -/
theorem hellingerAffinity_graphMeasure_hamming {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (θ η : Fin n → Bool) :
    InformationTheory.hellingerAffinity (graphMeasure p q θ) (graphMeasure p q η) =
      bernoulliHellingerAffinity p q ^ (hammingDist θ η * (n - hammingDist θ η)) := by
  rw [hellingerAffinity_graphMeasure hp hq θ η,
    card_agreeDisagreePairs_add_disagreeAgreePairs θ η]

/-! ### Pairwise Likelihood-Ratio Test and Testing-Power Bound -/

/-- Explicit likelihood-ratio test comparing `π η * p_η(G)` against `π θ * p_θ(G)`. -/
noncomputable def likelihoodRatioTest {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (θ η : ParamSpace n) (G : SimpleGraph (Fin n)) : ℝ :=
  @ite _ (π η * graphLikelihood p q η.1 G ≤ π θ * graphLikelihood p q θ.1 G)
    (Classical.propDecidable _) 0 1

/-- Definitional expansion of `likelihoodRatioTest`. -/
theorem likelihoodRatioTest_def {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (θ η : ParamSpace n) (G : SimpleGraph (Fin n))
    [Decidable (π η * graphLikelihood p q η.1 G ≤ π θ * graphLikelihood p q θ.1 G)] :
    likelihoodRatioTest p q π θ η G =
      if π η * graphLikelihood p q η.1 G ≤ π θ * graphLikelihood p q θ.1 G then 0 else 1 := by
  dsimp only [likelihoodRatioTest]; split_ifs <;> rfl

/-- `likelihoodRatioTest` evaluates to `0` when `π η * p_η(G) ≤ π θ * p_θ(G)`. -/
theorem likelihoodRatioTest_eq_zero_of_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {θ η : ParamSpace n} {G : SimpleGraph (Fin n)}
    (h : π η * graphLikelihood p q η.1 G ≤ π θ * graphLikelihood p q θ.1 G) :
    likelihoodRatioTest p q π θ η G = 0 := by
  classical rw [likelihoodRatioTest_def]; split_ifs; rfl

/-- `likelihoodRatioTest` evaluates to `1` when `π θ * p_θ(G) < π η * p_η(G)`. -/
theorem likelihoodRatioTest_eq_one_of_lt {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {θ η : ParamSpace n} {G : SimpleGraph (Fin n)}
    (h : π θ * graphLikelihood p q θ.1 G < π η * graphLikelihood p q η.1 G) :
    likelihoodRatioTest p q π θ η G = 1 := by
  classical
  rw [likelihoodRatioTest_def]; split_ifs with hle
  · exact absurd h hle.not_gt
  · rfl

/-- `likelihoodRatioTest` takes values in `[0, 1]`. -/
theorem likelihoodRatioTest_bounds {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (θ η : ParamSpace n) (G : SimpleGraph (Fin n)) :
    0 ≤ likelihoodRatioTest p q π θ η G ∧ likelihoodRatioTest p q π θ η G ≤ 1 := by
  classical rw [likelihoodRatioTest_def]; split_ifs <;> constructor <;> norm_num

/-- Nonnegativity of `likelihoodRatioTest`. -/
theorem likelihoodRatioTest_nonneg {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (θ η : ParamSpace n) (G : SimpleGraph (Fin n)) :
    0 ≤ likelihoodRatioTest p q π θ η G := by
  exact (likelihoodRatioTest_bounds p q π θ η G).1

/-- Upper bound `≤ 1` for `likelihoodRatioTest`. -/
theorem likelihoodRatioTest_le_one {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (θ η : ParamSpace n) (G : SimpleGraph (Fin n)) :
    likelihoodRatioTest p q π θ η G ≤ 1 := by
  exact (likelihoodRatioTest_bounds p q π θ η G).2

/-- Pointwise Bayes risk identity for `likelihoodRatioTest`: the weighted error sum equals the
minimum of the two weighted likelihoods. -/
theorem likelihoodRatioTest_pointwise_eq_min {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (θ η : ParamSpace n) (G : SimpleGraph (Fin n)) :
    π θ * graphLikelihood p q θ.1 G * likelihoodRatioTest p q π θ η G +
        π η * graphLikelihood p q η.1 G * (1 - likelihoodRatioTest p q π θ η G) =
      min (π θ * graphLikelihood p q θ.1 G) (π η * graphLikelihood p q η.1 G) := by
  classical
  rw [likelihoodRatioTest_def]; split_ifs with h
  · simp [min_eq_right h]
  · simp [min_eq_left (le_of_not_ge h)]

private lemma min_le_sqrt_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt a * Real.sqrt b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    calc
      a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha).symm
      _ ≤ Real.sqrt a * Real.sqrt b :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a)
  · rw [min_eq_right hba]
    calc
      b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
      _ ≤ Real.sqrt a * Real.sqrt b :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b)

/-- Explicit weighted testing-power bound for `likelihoodRatioTest` on a pair `θ, η`. -/
theorem likelihoodRatioTest_testing_power {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ η : ParamSpace n) (hθ : 0 ≤ π θ) (hη : 0 ≤ π η) :
    π θ * (∫ G, likelihoodRatioTest p q π θ η G ∂(graphMeasure p q θ.1)) +
        π η * (∫ G, 1 - likelihoodRatioTest p q π θ η G ∂(graphMeasure p q η.1)) ≤
      Real.sqrt (π θ) * Real.sqrt (π η) *
        bernoulliHellingerAffinity p q ^
          ((agreeDisagreePairs θ.1 η.1).card + (disagreeAgreePairs θ.1 η.1).card) := by
  rw [integral_graphMeasure hp hq θ.1, integral_graphMeasure hp hq η.1,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hpw : ∀ G : SimpleGraph (Fin n),
      π θ * (graphLikelihood p q θ.1 G * likelihoodRatioTest p q π θ η G) +
          π η * (graphLikelihood p q η.1 G * (1 - likelihoodRatioTest p q π θ η G)) ≤
        Real.sqrt (π θ) * Real.sqrt (π η) *
          Real.sqrt (graphLikelihood p q θ.1 G * graphLikelihood p q η.1 G) := by
    intro G
    have hLθ : 0 ≤ graphLikelihood p q θ.1 G := graphLikelihood_nonneg hp hq θ.1 G
    have hLη : 0 ≤ graphLikelihood p q η.1 G := graphLikelihood_nonneg hp hq η.1 G
    have h1 : π θ * (graphLikelihood p q θ.1 G * likelihoodRatioTest p q π θ η G) +
          π η * (graphLikelihood p q η.1 G * (1 - likelihoodRatioTest p q π θ η G)) =
        min (π θ * graphLikelihood p q θ.1 G) (π η * graphLikelihood p q η.1 G) := by
      simpa [mul_assoc] using likelihoodRatioTest_pointwise_eq_min p q π θ η G
    have h2 := min_le_sqrt_mul_sqrt (mul_nonneg hθ hLθ) (mul_nonneg hη hLη)
    have h3 : Real.sqrt (π θ * graphLikelihood p q θ.1 G) *
          Real.sqrt (π η * graphLikelihood p q η.1 G) =
        Real.sqrt (π θ) * Real.sqrt (π η) *
          Real.sqrt (graphLikelihood p q θ.1 G * graphLikelihood p q η.1 G) := by
      rw [Real.sqrt_mul hθ, Real.sqrt_mul hη, Real.sqrt_mul hLθ]; ring
    linarith
  calc
    ∑ G : SimpleGraph (Fin n),
        (π θ * (graphLikelihood p q θ.1 G * likelihoodRatioTest p q π θ η G) +
          π η * (graphLikelihood p q η.1 G * (1 - likelihoodRatioTest p q π θ η G)))
        ≤ ∑ G : SimpleGraph (Fin n),
            Real.sqrt (π θ) * Real.sqrt (π η) *
              Real.sqrt (graphLikelihood p q θ.1 G * graphLikelihood p q η.1 G) :=
          Finset.sum_le_sum fun G _ ↦ hpw G
    _ = Real.sqrt (π θ) * Real.sqrt (π η) *
          ∑ G : SimpleGraph (Fin n),
            Real.sqrt (graphLikelihood p q θ.1 G * graphLikelihood p q η.1 G) := by
          rw [← Finset.mul_sum]
    _ = Real.sqrt (π θ) * Real.sqrt (π η) *
          bernoulliHellingerAffinity p q ^
            ((agreeDisagreePairs θ.1 η.1).card + (disagreeAgreePairs θ.1 η.1).card) := by
          rw [sum_sqrt_graphLikelihood_mul hp hq θ.1 η.1]

/-- Existence of a pairwise `[0, 1]`-valued test with Bayes testing error bounded by the
Hellinger affinity raised to `|D_1(θ, η)| + |D_2(θ, η)|`. -/
theorem testing_power_pair {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : ∀ ξ, 0 ≤ π ξ)
    (θ η : ParamSpace n) :
    ∃ φ : SimpleGraph (Fin n) → ℝ,
      (∀ G, 0 ≤ φ G ∧ φ G ≤ 1) ∧
      π θ * (∫ G, φ G ∂(graphMeasure p q θ.1)) +
          π η * (∫ G, 1 - φ G ∂(graphMeasure p q η.1)) ≤
        Real.sqrt (π θ) * Real.sqrt (π η) *
          bernoulliHellingerAffinity p q ^
            ((agreeDisagreePairs θ.1 η.1).card + (disagreeAgreePairs θ.1 η.1).card) := by
  exact ⟨likelihoodRatioTest p q π θ η, likelihoodRatioTest_bounds p q π θ η,
    likelihoodRatioTest_testing_power hp hq θ η (hπ θ) (hπ η)⟩

/-- Hamming-distance version of `testing_power_pair`. -/
theorem testing_power_pair_hamming {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : ∀ ξ, 0 ≤ π ξ)
    (θ η : ParamSpace n) :
    ∃ φ : SimpleGraph (Fin n) → ℝ,
      (∀ G, 0 ≤ φ G ∧ φ G ≤ 1) ∧
      π θ * (∫ G, φ G ∂(graphMeasure p q θ.1)) +
          π η * (∫ G, 1 - φ G ∂(graphMeasure p q η.1)) ≤
        Real.sqrt (π θ) * Real.sqrt (π η) *
          bernoulliHellingerAffinity p q ^ (hammingDist θ.1 η.1 * (n - hammingDist θ.1 η.1)) := by
  simpa [card_agreeDisagreePairs_add_disagreeAgreePairs] using testing_power_pair hp hq hπ θ η

end Papers.arxiv_2105_08478
