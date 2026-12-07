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

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2105_08478.ParamSpace
public import TauCeti.Combinatorics.SimpleGraph.Measurable

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Tactic.Linarith

/-!
# Planted Bi-Section Random Graph Law, Erdős–Rényi Bridges, and Markov Kernel

Formalizes the random graph space equivalence with upper-triangular edge indicators, within-class
and between-class edge probabilities $Q_{ij}(\theta)$, the planted bi-section likelihood
$p_\theta(G)$ and probability measure $P_\theta$ on `SimpleGraph (Fin n)`, canonical bridges to
`SimpleGraph.inhomogeneousRandomMeasure` and `SimpleGraph.binomialRandom`, and the Markov kernel
`graphKernel` under standard Lean axioms.

## Main declarations

- **Upper-pair equivalence and edge probabilities**: `graphUpperPairsEquiv`, `edgeProb`, and
  symmetry, label-flip invariance, and interval-membership lemmas.
- **Planted bi-section likelihood and probability measure**: `graphLikelihood` (including `n = 2`
  evaluations `graphLikelihood_two_eq` and `graphLikelihood_bot_two`) and `graphMeasure`
  (`isProbabilityMeasure_graphMeasure`, singleton/set/Finset evaluations, Bochner integration
  formulas, and single-edge marginal `graphMeasure_edge_prob`).
- **Canonical random-graph bridges**: `sym2EdgeProb`, `graphLikelihood_eq_inhomogeneousWeight`,
  `graphMeasure_eq_inhomogeneousRandomMeasure`, `graphMeasure_same_eq_binomialRandom`, and
  `graphMeasure_zeroParam_eq_binomialRandom`.
- **Markov kernel**: `graphKernel`, `graphKernel_def`, `graphKernel_apply`, and
  `isMarkovKernel_graphKernel`.

## Source correspondence

* `withmorepriors.tex`, Section 2 and Appendix A.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2105_08478

private lemma integrable_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) : Integrable f μ := by
  have h := IntegrableOn.of_finite (μ := μ) (f := f) (Set.finite_univ (α := α))
  rwa [IntegrableOn, Measure.restrict_univ] at h

/-! ### Graph Equivalence with Upper-Pair Edge Indicators and Edge Probabilities -/

/-- Equivalence between `SimpleGraph (Fin n)` and `Bool`-assignments on `upperPairs n`. -/
noncomputable def graphUpperPairsEquiv (n : ℕ) :
    SimpleGraph (Fin n) ≃ (upperPairs n → Bool) where
  toFun G e := by classical exact decide (G.Adj e.1.1 e.1.2)
  invFun x :=
    { Adj := fun i j ↦
        if h₁ : i < j then x ⟨(i, j), mem_upperPairs.mpr h₁⟩ = true
        else if h₂ : j < i then x ⟨(j, i), mem_upperPairs.mpr h₂⟩ = true
        else False
      symm := ⟨fun i j hij ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simpa [hlt, not_lt_of_gt hlt] using hij
        · simp at hij
        · simpa [hgt, not_lt_of_gt hgt] using hij⟩
      loopless := ⟨fun i hii ↦ by simp at hii⟩ }
  left_inv G := by
    classical ext i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt]
    · simp
    · simp [hgt, not_lt_of_gt hgt, G.adj_comm]
  right_inv x := by classical ext e; simp [mem_upperPairs.mp e.2]

@[simp] theorem graphUpperPairsEquiv_apply_eq_true {n : ℕ} (G : SimpleGraph (Fin n))
    (e : upperPairs n) : graphUpperPairsEquiv n G e = true ↔ G.Adj e.1.1 e.1.2 := by
  classical simp [graphUpperPairsEquiv]

@[simp] theorem graphUpperPairsEquiv_apply_eq_false {n : ℕ} (G : SimpleGraph (Fin n))
    (e : upperPairs n) : graphUpperPairsEquiv n G e = false ↔ ¬ G.Adj e.1.1 e.1.2 := by
  rw [Bool.eq_false_iff, ne_eq, graphUpperPairsEquiv_apply_eq_true]

@[simp] theorem graphUpperPairsEquiv_symm_adj_of_lt {n : ℕ} (x : upperPairs n → Bool)
    {i j : Fin n} (hij : i < j) :
    ((graphUpperPairsEquiv n).symm x).Adj i j ↔ x ⟨(i, j), mem_upperPairs.mpr hij⟩ = true := by
  simp [graphUpperPairsEquiv, hij]

/-- Adjacency characterization for `(graphUpperPairsEquiv n).symm x` on arbitrary vertex pairs. -/
theorem graphUpperPairsEquiv_symm_adj {n : ℕ} (x : upperPairs n → Bool) (i j : Fin n) :
    ((graphUpperPairsEquiv n).symm x).Adj i j ↔
      (∃ h : i < j, x ⟨(i, j), mem_upperPairs.mpr h⟩ = true) ∨
        (∃ h : j < i, x ⟨(j, i), mem_upperPairs.mpr h⟩ = true) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [graphUpperPairsEquiv, hlt, not_lt_of_gt hlt]
  · simp [graphUpperPairsEquiv]
  · simp [graphUpperPairsEquiv, hgt, not_lt_of_gt hgt]

/-- Edge probability $Q_{ij}(\theta)$: equals `p` if $\theta_i = \theta_j$ and `q` otherwise. -/
def edgeProb {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) (i j : Fin n) : ℝ :=
  if θ i = θ j then p else q

theorem edgeProb_def {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) (i j : Fin n) :
    edgeProb p q θ i j = if θ i = θ j then p else q := by rfl

@[simp] theorem edgeProb_self {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) (i : Fin n) :
    edgeProb p q θ i i = p := by simp [edgeProb_def]

theorem edgeProb_comm {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) (i j : Fin n) :
    edgeProb p q θ i j = edgeProb p q θ j i := by simp only [edgeProb_def, eq_comm]

@[simp] theorem edgeProb_flipLabel {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) (i j : Fin n) :
    edgeProb p q (flipLabel θ) i j = edgeProb p q θ i j := by
  have h : ((!θ i) = (!θ j)) = (θ i = θ j) := by cases θ i <;> cases θ j <;> decide
  simp only [edgeProb_def, flipLabel_apply, h]

theorem edgeProb_pos {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (θ : Fin n → Bool) (i j : Fin n) : 0 < edgeProb p q θ i j := by
  rw [edgeProb_def]; split_ifs <;> assumption

theorem edgeProb_nonneg {n : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (θ : Fin n → Bool) (i j : Fin n) : 0 ≤ edgeProb p q θ i j := by
  rw [edgeProb_def]; split_ifs <;> assumption

theorem edgeProb_le_one {n : ℕ} {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 1)
    (θ : Fin n → Bool) (i j : Fin n) : edgeProb p q θ i j ≤ 1 := by
  rw [edgeProb_def]; split_ifs <;> assumption

theorem edgeProb_mem_Ioo {n : ℕ} {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (θ : Fin n → Bool) (i j : Fin n) : edgeProb p q θ i j ∈ Set.Ioo 0 1 := by
  rw [edgeProb_def]; split_ifs <;> assumption

theorem edgeProb_mem_Icc {n : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (i j : Fin n) : edgeProb p q θ i j ∈ Set.Icc 0 1 := by
  rw [edgeProb_def]; split_ifs <;> assumption

/-! ### Planted Bi-Section Likelihood and Random Graph Law $P_\theta$ -/

/-- Planted bi-section likelihood $p_\theta(G) = \prod_{i < j} Q_{ij}(\theta)^{G_{ij}}
(1 - Q_{ij}(\theta))^{1 - G_{ij}}$. -/
noncomputable def graphLikelihood {n : ℕ} (p q : ℝ) (θ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∏ e ∈ upperPairs n,
    @ite _ (G.Adj e.1 e.2) (Classical.propDecidable _)
      (edgeProb p q θ e.1 e.2) (1 - edgeProb p q θ e.1 e.2)

theorem graphLikelihood_def {n : ℕ} (p q : ℝ) (θ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphLikelihood p q θ G =
      ∏ e ∈ upperPairs n,
        if G.Adj e.1 e.2 then edgeProb p q θ e.1 e.2 else 1 - edgeProb p q θ e.1 e.2 := by
  dsimp only [graphLikelihood]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases h : G.Adj e.1 e.2 <;> simp [h]

/-- Representation of `graphLikelihood` as a product over `upperPairs n` via
`graphUpperPairsEquiv`. -/
theorem graphLikelihood_eq_prod_equiv {n : ℕ} (p q : ℝ) (θ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) :
    graphLikelihood p q θ G =
      ∏ e : upperPairs n,
        if graphUpperPairsEquiv n G e then edgeProb p q θ e.1.1 e.1.2
        else 1 - edgeProb p q θ e.1.1 e.1.2 := by
  classical
  rw [graphLikelihood_def, ← Finset.prod_coe_sort (upperPairs n)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases h : G.Adj e.1.1 e.1.2 <;> simp [h]

theorem graphLikelihood_pos {n : ℕ} {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (θ : Fin n → Bool) (G : SimpleGraph (Fin n)) : 0 < graphLikelihood p q θ G := by
  classical rw [graphLikelihood_def]; refine Finset.prod_pos fun e _ ↦ ?_
  have hmem := edgeProb_mem_Ioo hp hq θ e.1 e.2; split_ifs <;> linarith [hmem.1, hmem.2]

theorem graphLikelihood_nonneg {n : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (G : SimpleGraph (Fin n)) : 0 ≤ graphLikelihood p q θ G := by
  classical rw [graphLikelihood_def]; refine Finset.prod_nonneg fun e _ ↦ ?_
  have hmem := edgeProb_mem_Icc hp hq θ e.1 e.2; split_ifs <;> linarith [hmem.1, hmem.2]

theorem graphLikelihood_le_one {n : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (G : SimpleGraph (Fin n)) : graphLikelihood p q θ G ≤ 1 := by
  classical rw [graphLikelihood_def]
  refine Finset.prod_le_one₀ (fun e _ ↦ ?_) (fun e _ ↦ ?_) <;>
    · have hmem := edgeProb_mem_Icc hp hq θ e.1 e.2; split_ifs <;> linarith [hmem.1, hmem.2]

/-- Total likelihood over all simple graphs on `Fin n` equals `1`. -/
theorem sum_graphLikelihood {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) :
    ∑ G : SimpleGraph (Fin n), graphLikelihood p q θ G = 1 := by
  rw [← Equiv.sum_comp (graphUpperPairsEquiv n).symm]
  simp_rw [graphLikelihood_eq_prod_equiv, Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun (e : upperPairs n) (b : Bool) ↦
    if b then edgeProb p q θ e.1.1 e.1.2 else 1 - edgeProb p q θ e.1.1 e.1.2)]
  exact Finset.prod_eq_one fun e _ ↦ by simp

@[simp] theorem graphLikelihood_flipLabel {n : ℕ} (p q : ℝ) (θ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) :
    graphLikelihood p q (flipLabel θ) G = graphLikelihood p q θ G := by
  classical simp only [graphLikelihood_def, edgeProb_flipLabel]

/-- Explicit evaluation of `graphLikelihood` on two-vertex graphs `SimpleGraph (Fin 2)`. -/
theorem graphLikelihood_two_eq (p q : ℝ) (θ : Fin 2 → Bool) (G : SimpleGraph (Fin 2))
    [Decidable (G.Adj 0 1)] :
    graphLikelihood p q θ G =
      if G.Adj 0 1 then edgeProb p q θ 0 1 else 1 - edgeProb p q θ 0 1 := by
  classical
  rw [graphLikelihood_def, upperPairs_two, Finset.prod_singleton]
  by_cases h01 : G.Adj 0 1 <;> simp [h01]

/-- Likelihood of the empty graph `⊥` on `Fin 2`. -/
theorem graphLikelihood_bot_two (p q : ℝ) (θ : Fin 2 → Bool) :
    graphLikelihood p q θ (⊥ : SimpleGraph (Fin 2)) = 1 - edgeProb p q θ 0 1 := by
  rw [graphLikelihood_two_eq]; simp

/-- Probability measure $P_\theta$ on `SimpleGraph (Fin n)` induced by `graphLikelihood`. -/
noncomputable def graphMeasure {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) :
    Measure (SimpleGraph (Fin n)) :=
  Measure.sum (fun G : SimpleGraph (Fin n) ↦
    ENNReal.ofReal (graphLikelihood p q θ G) • Measure.dirac G)

theorem graphMeasure_def {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) :
    graphMeasure p q θ =
      Measure.sum (fun G : SimpleGraph (Fin n) ↦
        ENNReal.ofReal (graphLikelihood p q θ G) • Measure.dirac G) := by rfl

/-- When `p, q ∈ [0, 1]`, `graphMeasure p q θ` is a probability measure on
`SimpleGraph (Fin n)`. -/
theorem isProbabilityMeasure_graphMeasure {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (θ : Fin n → Bool) :
    IsProbabilityMeasure (graphMeasure p q θ) := by
  rw [graphMeasure_def]
  refine HasSum.isProbabilityMeasure_sum_dirac (fun G ↦ graphLikelihood_nonneg hp hq θ G) ?_
  simpa [sum_graphLikelihood p q θ] using hasSum_fintype (fun G ↦ graphLikelihood p q θ G)

theorem graphMeasure_singleton {n : ℕ} (p q : ℝ) (θ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) :
    graphMeasure p q θ {G} = ENNReal.ofReal (graphLikelihood p q θ G) := by
  rw [graphMeasure_def, Measure.sum_smul_dirac_singleton]

theorem graphMeasure_real_singleton {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    (graphMeasure p q θ).real {G} = graphLikelihood p q θ G := by
  rw [Measure.real, graphMeasure_singleton,
    ENNReal.toReal_ofReal (graphLikelihood_nonneg hp hq θ G)]

/-- Discrete Bochner expectation formula under `graphMeasure p q θ`. -/
theorem integral_graphMeasure {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂(graphMeasure p q θ) =
      ∑ G : SimpleGraph (Fin n), graphLikelihood p q θ G * f G := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  rw [integral_fintype (integrable_of_finite (graphMeasure p q θ) f)]
  exact Finset.sum_congr rfl fun G _ ↦ by rw [smul_eq_mul, graphMeasure_real_singleton hp hq θ G]

theorem setIntegral_graphMeasure {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (A : Set (SimpleGraph (Fin n))) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G in A, f G ∂(graphMeasure p q θ) =
      ∑ G : SimpleGraph (Fin n), A.indicator (fun G ↦ graphLikelihood p q θ G * f G) G := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  rw [← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet A),
    integral_graphMeasure hp hq θ]
  exact Finset.sum_congr rfl fun G _ ↦ by by_cases hG : G ∈ A <;> simp [hG]

theorem graphMeasure_real_apply {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (A : Set (SimpleGraph (Fin n))) :
    (graphMeasure p q θ).real A =
      ∑ G : SimpleGraph (Fin n), A.indicator (graphLikelihood p q θ) G := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  simpa [measureReal_def] using setIntegral_graphMeasure hp hq θ A (fun _ ↦ 1)

theorem graphMeasure_real_apply_ite {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (A : Set (SimpleGraph (Fin n))) [DecidablePred (· ∈ A)] :
    (graphMeasure p q θ).real A =
      ∑ G : SimpleGraph (Fin n), if G ∈ A then graphLikelihood p q θ G else 0 := by
  rw [graphMeasure_real_apply hp hq θ A]
  exact Finset.sum_congr rfl fun G _ ↦ by by_cases hG : G ∈ A <;> simp [hG]

theorem graphMeasure_real_apply_finset {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) (S : Finset (SimpleGraph (Fin n))) :
    (graphMeasure p q θ).real (S : Set (SimpleGraph (Fin n))) =
      ∑ G ∈ S, graphLikelihood p q θ G := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  rw [← sum_measureReal_singleton S]
  exact Finset.sum_congr rfl fun G _ ↦ graphMeasure_real_singleton hp hq θ G

/-- Under $P_\theta$, the marginal probability of edge `(i, j)` (`i ≠ j`) is $Q_{ij}(\theta)$. -/
theorem graphMeasure_edge_prob {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (θ : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    (graphMeasure p q θ).real {G : SimpleGraph (Fin n) | G.Adj i j} = edgeProb p q θ i j := by
  classical
  rw [graphMeasure_real_apply_ite hp hq θ {G : SimpleGraph (Fin n) | G.Adj i j}]
  have hordered : ∀ {a b : Fin n} (hab : a < b),
      (∑ G : SimpleGraph (Fin n), if G.Adj a b then graphLikelihood p q θ G else 0) =
        edgeProb p q θ a b := by
    intro a b hab
    let e₀ : upperPairs n := ⟨(a, b), mem_upperPairs.mpr hab⟩
    rw [← Equiv.sum_comp (graphUpperPairsEquiv n).symm]
    have hterm : ∀ x : upperPairs n → Bool,
        (if ((graphUpperPairsEquiv n).symm x).Adj a b
          then graphLikelihood p q θ ((graphUpperPairsEquiv n).symm x) else 0) =
          ∏ e : upperPairs n,
            if e = e₀ then (if x e then edgeProb p q θ e.1.1 e.1.2 else 0)
            else (if x e then edgeProb p q θ e.1.1 e.1.2
              else 1 - edgeProb p q θ e.1.1 e.1.2) := by
      intro x
      rw [graphLikelihood_eq_prod_equiv]; simp_rw [Equiv.apply_symm_apply]
      have hadj : ((graphUpperPairsEquiv n).symm x).Adj a b ↔ x e₀ = true :=
        graphUpperPairsEquiv_symm_adj_of_lt x hab
      by_cases hx : x e₀ = true
      · simp only [hadj.mpr hx, ↓reduceIte]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        by_cases he : e = e₀
        · subst he; simp [hx]
        · simp [he]
      · simp only [show ¬ ((graphUpperPairsEquiv n).symm x).Adj a b from fun h ↦ hx (hadj.mp h),
          ↓reduceIte]
        symm; exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [hx])
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (e : upperPairs n) (b' : Bool) ↦
      if e = e₀ then (if b' then edgeProb p q θ e.1.1 e.1.2 else 0)
      else (if b' then edgeProb p q θ e.1.1 e.1.2 else 1 - edgeProb p q θ e.1.1 e.1.2)),
      Finset.prod_eq_single e₀ (fun e _ he ↦ by simp [he])
        (fun he₀ ↦ absurd (Finset.mem_univ e₀) he₀)]
    simp [e₀]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simpa [Set.mem_ofPred_eq] using hordered hlt
  · have hswap : (∑ G : SimpleGraph (Fin n),
        if G ∈ ({G : SimpleGraph (Fin n) | G.Adj i j} : Set (SimpleGraph (Fin n)))
        then graphLikelihood p q θ G else 0) =
        ∑ G : SimpleGraph (Fin n), if G.Adj j i then graphLikelihood p q θ G else 0 :=
      Finset.sum_congr rfl fun G _ ↦ by simp [Set.mem_ofPred_eq, G.adj_comm]
    rw [hswap, hordered hgt, edgeProb_comm]

@[simp] theorem graphMeasure_flipLabel {n : ℕ} (p q : ℝ) (θ : Fin n → Bool) :
    graphMeasure p q (flipLabel θ) = graphMeasure p q θ := by
  simp only [graphMeasure_def, graphLikelihood_flipLabel]

/-! ### Canonical Bridges to `inhomogeneousRandomMeasure` and Erdős–Rényi `binomialRandom` -/

/-- Symmetric unordered-pair edge-probability assignment on `Sym2 (Fin n)` valued in
`unitInterval`, matching `edgeProb` on vertex pairs. -/
def sym2EdgeProb {n : ℕ} (p q : unitInterval) (θ : Fin n → Bool) :
    Sym2 (Fin n) → unitInterval :=
  Sym2.lift ⟨fun i j ↦ if θ i = θ j then p else q, fun i j ↦ by simp only [eq_comm]⟩

theorem sym2EdgeProb_def {n : ℕ} (p q : unitInterval) (θ : Fin n → Bool) :
    sym2EdgeProb p q θ =
      Sym2.lift ⟨fun i j ↦ if θ i = θ j then p else q, fun i j ↦ by simp only [eq_comm]⟩ := by rfl

@[simp] theorem sym2EdgeProb_mk {n : ℕ} (p q : unitInterval) (θ : Fin n → Bool) (i j : Fin n) :
    sym2EdgeProb p q θ s(i, j) = if θ i = θ j then p else q := by
  rw [sym2EdgeProb_def, Sym2.lift_mk]

private lemma coe_sym2EdgeProb_mk {n : ℕ} (p q : unitInterval) (θ : Fin n → Bool) (i j : Fin n) :
    (sym2EdgeProb p q θ s(i, j) : ℝ) = edgeProb (p : ℝ) (q : ℝ) θ i j := by
  rw [sym2EdgeProb_mk, edgeProb_def]; split_ifs <;> rfl

/-- Bridge identifying `graphLikelihood` with `SimpleGraph.inhomogeneousWeight` for
`sym2EdgeProb p q θ`. -/
theorem graphLikelihood_eq_inhomogeneousWeight {n : ℕ} (p q : unitInterval)
    (θ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    graphLikelihood (p : ℝ) (q : ℝ) θ G =
      SimpleGraph.inhomogeneousWeight (sym2EdgeProb p q θ) G := by
  classical
  rw [graphLikelihood_def, SimpleGraph.inhomogeneousWeight_def]
  refine Finset.prod_bij (fun a _ ↦ s(a.1, a.2)) ?_ ?_ ?_ ?_
  · intro a ha; rw [mem_upperPairs] at ha
    rw [SimpleGraph.mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff]; exact ha.ne
  · intro a₁ ha₁ a₂ ha₂ h
    rw [mem_upperPairs] at ha₁ ha₂
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hlt1 : a₁.1.1 < a₁.2.1 := ha₁
      have hlt2 : a₂.1.1 < a₂.2.1 := ha₂
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      omega
  · intro e he
    induction e using Sym2.ind with | _ i j =>
    rw [SimpleGraph.mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff] at he
    rcases lt_or_gt_of_ne he with hlt | hgt
    · exact ⟨(i, j), mem_upperPairs.mpr hlt, rfl⟩
    · exact ⟨(j, i), mem_upperPairs.mpr hgt, Sym2.eq_swap⟩
  · intro a _
    rw [coe_sym2EdgeProb_mk]
    by_cases hadj : G.Adj a.1 a.2 <;> simp [SimpleGraph.mem_edgeSet, hadj]

/-- Bridge identifying `graphMeasure` with `SimpleGraph.inhomogeneousRandomMeasure` on `Fin n`. -/
theorem graphMeasure_eq_inhomogeneousRandomMeasure {n : ℕ} (p q : unitInterval)
    (θ : Fin n → Bool) :
    graphMeasure (p : ℝ) (q : ℝ) θ =
      SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sym2EdgeProb p q θ) := by
  rw [graphMeasure_def, Measure.sum_fintype, SimpleGraph.inhomogeneousRandomMeasure_def]
  exact Finset.sum_congr rfl fun G _ ↦ by rw [graphLikelihood_eq_inhomogeneousWeight]

/-- When within-class and between-class probabilities coincide (`p = q`), $P_\theta$ coincides
with the Erdős–Rényi random graph measure `SimpleGraph.binomialRandom (Fin n) p`. -/
theorem graphMeasure_same_eq_binomialRandom {n : ℕ} (p : unitInterval) (θ : Fin n → Bool) :
    graphMeasure (p : ℝ) (p : ℝ) θ = SimpleGraph.binomialRandom (Fin n) p := by
  have hconst : sym2EdgeProb p p θ = fun _ ↦ p := by
    ext e; induction e using Sym2.ind with | _ i j => simp
  rw [graphMeasure_eq_inhomogeneousRandomMeasure, hconst,
    SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- At the all-`false` parameter `zeroParam n` in $\Theta_{n, 0}$, $P_{\theta_0}$ coincides with
the Erdős–Rényi random graph measure `SimpleGraph.binomialRandom (Fin n) p`. -/
theorem graphMeasure_zeroParam_eq_binomialRandom {n : ℕ} (p q : unitInterval) :
    graphMeasure (p : ℝ) (q : ℝ) (zeroParam n).1 = SimpleGraph.binomialRandom (Fin n) p := by
  have hconst : sym2EdgeProb p q (zeroParam n).1 = fun _ ↦ p := by
    ext e; induction e using Sym2.ind with | _ i j => simp
  rw [graphMeasure_eq_inhomogeneousRandomMeasure, hconst,
    SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-! ### Planted Bi-Section Observation Markov Kernel -/

/-- Observation kernel $\theta \mapsto P_\theta$ from `ParamSpace n` to `SimpleGraph (Fin n)`. -/
noncomputable def graphKernel {n : ℕ} (p q : ℝ) :
    ProbabilityTheory.Kernel (ParamSpace n) (SimpleGraph (Fin n)) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun θ ↦ graphMeasure p q θ.1

theorem graphKernel_def {n : ℕ} (p q : ℝ) :
    graphKernel (n := n) p q =
      ProbabilityTheory.Kernel.ofFunOfCountable
        fun (θ : ParamSpace n) ↦ graphMeasure p q θ.1 := by rfl

@[simp] theorem graphKernel_apply {n : ℕ} (p q : ℝ) (θ : ParamSpace n) :
    graphKernel p q θ = graphMeasure p q θ.1 := by rfl

/-- When `p, q ∈ [0, 1]`, `graphKernel p q` is a Markov kernel. -/
theorem isMarkovKernel_graphKernel {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsMarkovKernel (graphKernel (n := n) p q) :=
  ⟨fun θ ↦ by rw [graphKernel_apply]; exact isProbabilityMeasure_graphMeasure hp hq θ.1⟩

end Papers.arxiv_2105_08478
end
