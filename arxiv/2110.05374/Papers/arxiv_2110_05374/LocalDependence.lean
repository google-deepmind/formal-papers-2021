module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2110_05374.BlockGrouping

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2110_05374.FringeSubtree
import Papers.arxiv_2110_05374.MartonCoupling

/-!
# Concentration Under Local `m`-Dependence and `k`-Block Factors

Formalizes Section 2.3 of *When Janson meets McDiarmid: Bounded difference inequalities under
graph-dependence* (`arXiv:2110.05374v2`, Rui-Ray Zhang), proved under standard Lean axioms.

## Main declarations

- `mDep_hasSubgaussianMGF`, `mDep_mgf_le`, `mDep_bounded_differences_inequality`,
  `mDep_two_sided_bounded_differences_inequality`, `mDep_bounded_differences_of_isMDependent`:
  Corollary `\label{m}` and its sub-Gaussian MGF, two-sided, and
  homogeneous `ProbabilityTheory.IsMDependent` forms.
- `numBlocks_sub_one_eq_div_of_not_dvd`, `mDepVarianceProxy_eq_of_not_dvd`: exact agreement of
  `mDepVarianceProxy n m c` with the literal `⌊n / m⌋` formula when `¬ m ∣ n`.
- `paulin_weakened_of_mDep`, `mDep_uniform_bounded_differences_of_dvd`,
  `mDep_uniform_bounded_differences`: Remark 2.10 comparisons against Paulin's bound and
  constant-weight uniform bounds `(2mc)^2 (n/m - 1) + m^2 c^2` and `exp (-t^2 / (2mnc^2))`.
- `blockFactor_hasSubgaussianMGF`, `blockFactor_bounded_differences_inequality`,
  `blockFactor_uniform_bounded_differences`: concentration for `k`-block factors of mutually
  independent random variables (`1 ≤ k`).
- `literalDivBlock`, `literalDivBlock_eq_empty_of_dvd`,
  `literalDiv_variance_discrepancy_four_two`: compiled divisibility discrepancy witness for
  `\label{B}` when `m ∣ n`.
- `movingSumBlockFactor_mDep_witness`: non-vacuous `2`-block factor / `1`-dependent moving-sum
  probability space on `Fin 3` applying `mDep_bounded_differences_inequality`.

## Source correspondence & errata

Corresponds to `main1.tex` (`arXiv:2110.05374v2`), Section 2.3:
Definition `\label{m-dependence result}` (lines 666--671), `k`-block factors (lines 673--680),
Corollary `\label{m}` (`\label{m-ie}`, lines 685--707), Remark 2.10 (lines 709--739),
and the path-grouping proof (lines 759--784).

Source discrepancies: In `\label{B}` (lines 698--705) and `\label{m-ie}` (lines 691--696), when
`m ∣ n`
we have `⌊n / m⌋ = ⌈n / m⌉ = n / m`, so the second clause
`B_{⌈n/m⌉} := [n] \ ⋃_{j ∈ [⌊n/m⌋]} B_j` yields `∅` (`literalDivBlock_eq_empty_of_dvd`) while
`∑_{i ∈ [⌊n/m⌋]}` exceeds the `⌈n / m⌉ - 1` edges of the path graph. The corrected index range
`⌈n / m⌉ - 1` (`mDepVarianceProxy n m c`) agrees verbatim when `¬ m ∣ n` and yields
`(2mc)^2 (n/m - 1) + m^2 c^2` when `m ∣ n` as in Remark 2.10 (line 732).
-/

public section

namespace Papers.arxiv_2110_05374

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Path/Tree Martingale Concentration Helper and Corollary `\label{m}` -/

section MDependentConcentration

private lemma tree_hasSubgaussianMGF_of_isStrongDependencyGraph {V Ω₀ : Type*}
    [MeasurableSpace Ω₀] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    [∀ v, StandardBorelSpace (α v)] {G : SimpleGraph V} [Finite V] [Fintype G.edgeSet]
    (hG : G.IsTree) {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) :
    HasSubgaussianMGF (fun ω ↦ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)
      ((sInf (Set.range c) ^ 2 +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by dsimp only; rw [add_comm]⟩ e).toNNReal
        / 4) μ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e := forestOrder G c
  let Y := forestReindexedVec G c X
  let f' := forestReindexedObs G c f
  have hf'_meas : Measurable f' := by
    dsimp only [f']
    rw [forestReindexedObs_def]
    exact hf_meas.comp (MeasurableEquiv.piCongrLeft α e).measurable
  have hf'_lip : IsHammingLipschitz f' (fun j ↦ c (e j)) := by
    dsimp only [f']
    rw [forestReindexedObs_def]
    exact hf_lip.comp_piCongrLeft e
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let B : ℝ := (∑ j, c (e j)) + |f' (vecY Y ω₀)|
  have hfB : ∀ y, |f' y| ≤ B := fun y ↦ hf'_lip.abs_le_sum_add_abs (vecY Y ω₀) y
  have hY : ∀ j, Measurable (Y j) := fun j ↦ by
    dsimp only [Y]; rw [forestReindexedVec_def]; exact hdep.measurable (e j)
  have hsg := mcdiarmid_martingale_hasSubgaussianMGF_of_ae (f := f') (Y := Y) (μ := μ)
    (d := stepCost G hG.isAcyclic c) hf'_meas hfB hY
    (stepCost_nonneg hG.isAcyclic hf_lip.nonneg)
    (condExpPrefix_sub_le_stepCost hG.isAcyclic hdep hf_meas hf_lip)
  have hrew : (fun ω ↦ f' (vecY Y ω) - ∫ ω', f' (vecY Y ω') ∂μ) =
      (fun ω ↦ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ) := by
    funext ω; simp only [f', Y, forestReindexedObs_vecY]
  rw [hrew] at hsg
  have hsum_step : (∑ i : Fin (Fintype.card V), stepCost G hG.isAcyclic c i ^ 2) =
      sInf (Set.range c) ^ 2 +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by dsimp only; rw [add_comm]⟩ e := by
    simp_rw [stepCost_def]
    rw [sum_step_variance_eq_compMin_add_edgeFinset hG.isAcyclic c,
      ← sum_root_sq_eq_sum_compMin_sq G c, sum_root_sq_eq_min_sq_of_isTree hG c]
  have hparam : (∑ i : Fin (Fintype.card V), (stepCost G hG.isAcyclic c i).toNNReal ^ 2 / 4) =
      (sInf (Set.range c) ^ 2 +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by dsimp only; rw [add_comm]⟩ e).toNNReal
      / 4 := by
    ext
    rw [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_ofNat]
    have hnonneg : ∀ i, 0 ≤ stepCost G hG.isAcyclic c i :=
      stepCost_nonneg hG.isAcyclic hf_lip.nonneg
    have hsum_nn : ∑ i, (((stepCost G hG.isAcyclic c i).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) =
        (∑ i, stepCost G hG.isAcyclic c i ^ 2) / 4 := by
      push_cast; simp_rw [Real.coe_toNNReal _ (hnonneg _)]; rw [← Finset.sum_div]
    rw [hsum_nn, hsum_step]
    have hvar_nn : 0 ≤ sInf (Set.range c) ^ 2 +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by dsimp only; rw [add_comm]⟩ e :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ ↦ by
        refine Sym2.ind (fun _ _ ↦ sq_nonneg _) e)
    rw [Real.coe_toNNReal _ hvar_nn]
  rwa [hparam] at hsg

/-- Sub-Gaussian MGF property for a measurable Hamming `c`-Lipschitz function of prefix-suffix
`m`-dependent random variables (`0 < n`, `0 < m`), with variance parameter
`mDepVarianceProxy n m c / 4`. -/
theorem mDep_hasSubgaussianMGF {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (hdep : IsPrefixSuffixMDependent m X μ)
    {f : (∀ i : Fin n, α i) → ℝ} (hf_meas : Measurable f) {c : Fin n → ℝ}
    (hf_lip : IsHammingLipschitz f c) :
    HasSubgaussianMGF (fun ω ↦ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ)
      ((mDepVarianceProxy n m c).toNNReal / 4) μ := by
  have htree := isTree_pathGraph_of_pos (numBlocks_pos hn hm)
  have hbdep := isStrongDependencyGraph_pathGraph_blockVec hm hdep.isStrongDependencyGraph
  have hbf_meas : Measurable (f ∘ blockEquiv n m hm) :=
    hf_meas.comp (measurable_blockEquiv hm)
  have hbf_lip := hf_lip.comp_blockEquiv hm
  have hsg := tree_hasSubgaussianMGF_of_isStrongDependencyGraph htree hbdep hbf_meas hbf_lip
  have hrew : (fun ω ↦ (f ∘ blockEquiv n m hm) (fun j ↦ blockVec n m X j ω) -
        ∫ ω', (f ∘ blockEquiv n m hm) (fun j ↦ blockVec n m X j ω') ∂μ) =
      (fun ω ↦ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ) := by
    funext ω; simp [blockEquiv_blockVec hm]
  rw [hrew, pathGraph_treeVarianceProxy_eq_mDepVarianceProxy hn hm hf_lip.nonneg] at hsg
  exact hsg

/-- Exponential moment-generating function bound under local `m`-dependence (`0 < n`, `0 < m`):
`∫ exp(s * (f(X) - E[f(X)])) dμ ≤ exp(s ^ 2 * mDepVarianceProxy n m c / 8)`. -/
theorem mDep_mgf_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsPrefixSuffixMDependent m X μ) {f : (∀ i : Fin n, α i) → ℝ}
    (hf_meas : Measurable f) {c : Fin n → ℝ} (hf_lip : IsHammingLipschitz f c) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 * mDepVarianceProxy n m c / 8) := by
  have hmgf := (mDep_hasSubgaussianMGF hn hm hdep hf_meas hf_lip).mgf_le s
  rw [mgf] at hmgf
  refine hmgf.trans_eq ?_
  have hnn : 0 ≤ mDepVarianceProxy n m c := by
    rw [← pathGraph_treeVarianceProxy_eq_mDepVarianceProxy hn hm hf_lip.nonneg]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ ↦ by
      refine Sym2.ind (fun _ _ ↦ sq_nonneg _) e)
  congr 1
  rw [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ hnn]
  ring

/-- **Corollary `\label{m}`**: Bounded differences upper-tail inequality under
local `m`-dependence (`0 < n`, `0 < m`):
`μ.real {ω | t ≤ f (X ω) - E[f(X)]} ≤ exp(-(2 * t ^ 2) / mDepVarianceProxy n m c)`. -/
theorem mDep_bounded_differences_inequality {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (hdep : IsPrefixSuffixMDependent m X μ)
    {f : (∀ i : Fin n, α i) → ℝ} (hf_meas : Measurable f) {c : Fin n → ℝ}
    (hf_lip : IsHammingLipschitz f c) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / mDepVarianceProxy n m c) := by
  have htail := (mDep_hasSubgaussianMGF hn hm hdep hf_meas hf_lip).measure_ge_le ht.le
  refine htail.trans_eq ?_
  have hnn : 0 ≤ mDepVarianceProxy n m c := by
    rw [← pathGraph_treeVarianceProxy_eq_mDepVarianceProxy hn hm hf_lip.nonneg]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ ↦ by
      refine Sym2.ind (fun _ _ ↦ sq_nonneg _) e)
  congr 1
  rw [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ hnn]
  ring

/-- Two-sided bounded differences tail inequality under local `m`-dependence (`0 < n`, `0 < m`). -/
theorem mDep_two_sided_bounded_differences_inequality {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (hdep : IsPrefixSuffixMDependent m X μ)
    {f : (∀ i : Fin n, α i) → ℝ} (hf_meas : Measurable f) {c : Fin n → ℝ}
    (hf_lip : IsHammingLipschitz f c) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} ≤
      2 * Real.exp (-(2 * t ^ 2) / mDepVarianceProxy n m c) := by
  have hpos := mDep_bounded_differences_inequality hn hm hdep hf_meas hf_lip ht
  have hneg := mDep_bounded_differences_inequality hn hm hdep hf_meas.neg hf_lip.neg ht
  have hneg_eq : {ω | t ≤ (-f) (fun i ↦ X i ω) - ∫ ω', (-f) (fun i ↦ X i ω') ∂μ} =
      {ω | t ≤ -(f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hneg_eq] at hneg
  have hsub : {ω | t ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} ⊆
      {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ∪
        {ω | t ≤ -(f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ)} := by
    intro ω hω; rw [Set.mem_ofPred_eq, le_abs] at hω; exact hω
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Homogeneous-codomain `ProbabilityTheory.IsMDependent` form of Corollary `\label{m}`. -/
theorem mDep_bounded_differences_of_isMDependent {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Ω₀ β : Type*} [MeasurableSpace Ω₀] [MeasurableSpace β] [StandardBorelSpace β]
    {X : Fin n → Ω₀ → β} (hX : ∀ i, Measurable (X i)) {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (hdep : IsMDependent μ m X) {f : (Fin n → β) → ℝ}
    (hf_meas : Measurable f) {c : Fin n → ℝ} (hf_lip : IsHammingLipschitz f c) {t : ℝ}
    (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / mDepVarianceProxy n m c) :=
  mDep_bounded_differences_inequality hn hm
    ((isPrefixSuffixMDependent_iff_isMDependent hX).mpr hdep) hf_meas hf_lip ht

end MDependentConcentration

/-! ### 2. Non-Divisible Exact Match, Remark 2.10, and `k`-Block Factors -/

section Remark210AndBlockFactors

/-- When `0 < m` and `¬ m ∣ n`, the path-edge count `numBlocks n m - 1` equals `⌊n / m⌋`. -/
theorem numBlocks_sub_one_eq_div_of_not_dvd {n m : ℕ} (hm : 0 < m) (hndvd : ¬ m ∣ n) :
    numBlocks n m - 1 = n / m := by
  rw [numBlocks_eq_div_add_one_of_not_dvd hm hndvd, Nat.add_sub_cancel]

/-- When `0 < n`, `0 < m`, and `¬ m ∣ n`, `mDepVarianceProxy n m c` expands directly as the
literal `⌊n / m⌋` sum of squared adjacent block weights plus the minimum block weight squared. -/
theorem mDepVarianceProxy_eq_of_not_dvd {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hndvd : ¬ m ∣ n)
    (c : Fin n → ℝ) :
    mDepVarianceProxy n m c =
      (∑ i : Fin (n / m),
        (∑ k ∈ mDepBlock n m ⟨i.1, by rw [numBlocks_eq_div_add_one_of_not_dvd hm hndvd]; omega⟩ ∪
          mDepBlock n m ⟨i.1 + 1, by rw [numBlocks_eq_div_add_one_of_not_dvd hm hndvd]; omega⟩,
          c k) ^ 2) +
      (Finset.univ : Finset (Fin (numBlocks n m))).inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, numBlocks_pos hn hm⟩⟩)
        (fun i ↦ (∑ k ∈ mDepBlock n m i, c k) ^ 2) := by
  rw [mDepVarianceProxy_eq_of_pos hn hm]
  congr 1
  let e : Fin (numBlocks n m - 1) ≃ Fin (n / m) :=
    finCongr (numBlocks_sub_one_eq_div_of_not_dvd hm hndvd)
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  have he : (e i).1 < n / m := (e i).2
  have hnum := numBlocks_eq_div_add_one_of_not_dvd hm hndvd
  have h1 : pathEdgeFst i = ⟨(e i).1, by omega⟩ := Fin.ext (by simp [e])
  have h2 : pathEdgeSnd i = ⟨(e i).1 + 1, by omega⟩ := Fin.ext (by simp [e])
  rw [h1, h2]

/-- Remark 2.10 (Paulin comparison): for all `0 ≤ c k` (including `c = 0`), the minimized
variance proxy `mDepVarianceProxy n m c` gives an exponential bound at least as tight as Paulin's
last-block bound `paulinVarianceProxy n m c`. -/
theorem paulin_weakened_of_mDep {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {c : Fin n → ℝ}
    (hc : ∀ k, 0 ≤ c k) {t : ℝ} :
    Real.exp (-(2 * t ^ 2) / mDepVarianceProxy n m c) ≤
      Real.exp (-(2 * t ^ 2) / paulinVarianceProxy n m c) := by
  refine Real.exp_le_exp.mpr ?_
  by_cases hzero : mDepVarianceProxy n m c = 0
  · have hc0 := (mDepVarianceProxy_eq_zero_iff hn hm hc).mp hzero
    have hp0 : paulinVarianceProxy n m c = 0 := by
      rw [paulinVarianceProxy_def]
      simp [hc0, numBlocks_pos hn hm]
    rw [hzero, hp0]
  · have hm_nonneg : 0 ≤ mDepVarianceProxy n m c := by
      rw [← pathGraph_treeVarianceProxy_eq_mDepVarianceProxy hn hm hc]
      exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ ↦ by
        refine Sym2.ind (fun _ _ ↦ sq_nonneg _) e)
    have hm_pos : 0 < mDepVarianceProxy n m c :=
      lt_of_le_of_ne hm_nonneg (Ne.symm hzero)
    have hle := mDepVarianceProxy_le_paulin n m c
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hm_pos hle

/-- Remark 2.10 (divisible uniform Lipschitz bound): when `m ∣ n` and `f` has constant Lipschitz
coefficient `c₀`, Corollary `\label{m}` specializes to the exact denominator
`(2 * m * c₀) ^ 2 * (n / m - 1) + (m * c₀) ^ 2` and hence
`exp (-(t ^ 2) / (2 * m * n * c₀ ^ 2))`. -/
theorem mDep_uniform_bounded_differences_of_dvd {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hdvd : m ∣ n) {Ω₀ : Type*} [MeasurableSpace Ω₀] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)] {X : ∀ i : Fin n, Ω₀ → α i}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsPrefixSuffixMDependent m X μ)
    {f : (∀ i : Fin n, α i) → ℝ} (hf_meas : Measurable f) {c₀ : ℝ}
    (hf_lip : IsHammingLipschitz f (fun _ ↦ c₀)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
        Real.exp (-(2 * t ^ 2) /
          ((2 * (m : ℝ) * c₀) ^ 2 * ((n / m - 1 : ℕ) : ℝ) + ((m : ℝ) * c₀) ^ 2)) ∧
      μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
        Real.exp (-(t ^ 2) / (2 * (m : ℝ) * (n : ℝ) * c₀ ^ 2)) := by
  have hbase := mDep_bounded_differences_inequality hn hm hdep hf_meas hf_lip ht
  rw [mDepVarianceProxy_uniform_of_dvd hn hm hdvd c₀] at hbase
  refine ⟨hbase, hbase.trans ?_⟩
  rcases eq_or_ne c₀ 0 with rfl | hc₀
  · simp
  · have hc₀_pos : 0 < c₀ := lt_of_le_of_ne (hf_lip.nonneg ⟨0, hn⟩) (Ne.symm hc₀)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1n : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd hn hdvd) hm
    have hmul : (m : ℝ) * ((n / m : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
    have hden_pos : 0 < (2 * (m : ℝ) * c₀) ^ 2 * ((n / m - 1 : ℕ) : ℝ) + ((m : ℝ) * c₀) ^ 2 := by
      positivity
    have hden_le : (2 * (m : ℝ) * c₀) ^ 2 * ((n / m - 1 : ℕ) : ℝ) + ((m : ℝ) * c₀) ^ 2 ≤
        4 * (m : ℝ) * (n : ℝ) * c₀ ^ 2 := by
      have hsub : ((n / m - 1 : ℕ) : ℝ) = ((n / m : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub h1n, Nat.cast_one]
      rw [hsub]
      nlinarith [show (0 : ℝ) < (m : ℝ) ^ 2 * c₀ ^ 2 by positivity]
    refine Real.exp_le_exp.mpr ?_
    rw [show -(t ^ 2) / (2 * (m : ℝ) * (n : ℝ) * c₀ ^ 2) =
        -(2 * t ^ 2) / (4 * (m : ℝ) * (n : ℝ) * c₀ ^ 2) by ring,
      neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- General uniform-weight `m`-dependent bounded differences inequality (`0 < n`, `0 < m`)
valid without assuming `m ∣ n`. -/
theorem mDep_uniform_bounded_differences {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (hdep : IsPrefixSuffixMDependent m X μ)
    {f : (∀ i : Fin n, α i) → ℝ} (hf_meas : Measurable f) {c₀ : ℝ}
    (hf_lip : IsHammingLipschitz f (fun _ ↦ c₀)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
      Real.exp (-(t ^ 2) / (2 * (m : ℝ) * (n : ℝ) * c₀ ^ 2)) := by
  have hbase := mDep_bounded_differences_inequality hn hm hdep hf_meas hf_lip ht
  refine hbase.trans ?_
  rcases eq_or_ne c₀ 0 with rfl | hc₀
  · have h0 : mDepVarianceProxy n m (fun _ ↦ (0 : ℝ)) = 0 :=
      (mDepVarianceProxy_eq_zero_iff hn hm fun _ ↦ le_rfl).mpr fun _ ↦ rfl
    simp [h0]
  · have hc₀_pos : 0 < c₀ := lt_of_le_of_ne (hf_lip.nonneg ⟨0, hn⟩) (Ne.symm hc₀)
    have hzero : mDepVarianceProxy n m (fun _ ↦ c₀) ≠ 0 := fun h0 ↦
      hc₀ ((mDepVarianceProxy_eq_zero_iff hn hm hf_lip.nonneg).mp h0 ⟨0, hn⟩)
    have hnn : 0 ≤ mDepVarianceProxy n m (fun _ ↦ c₀) := by
      rw [← pathGraph_treeVarianceProxy_eq_mDepVarianceProxy hn hm hf_lip.nonneg]
      exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ ↦ by
        refine Sym2.ind (fun _ _ ↦ sq_nonneg _) e)
    have hpos : 0 < mDepVarianceProxy n m (fun _ ↦ c₀) := lt_of_le_of_ne hnn (Ne.symm hzero)
    refine Real.exp_le_exp.mpr ?_
    rw [show -(t ^ 2) / (2 * (m : ℝ) * (n : ℝ) * c₀ ^ 2) =
        -(2 * t ^ 2) / (4 * (m : ℝ) * (n : ℝ) * c₀ ^ 2) by ring,
      neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hpos (mDepVarianceProxy_uniform_le n m c₀)

/-- Sub-Gaussian MGF bound for `k`-block factors of mutually independent variables (`2 ≤ k`). -/
theorem blockFactor_hasSubgaussianMGF {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {Ω₀ β : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace β] {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] {Y : ℤ → Ω₀ → β} {X : ∀ i : Fin n, Ω₀ → α i}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hY_meas : ∀ z, Measurable (Y z))
    (hY_indep : iIndepFun Y μ) (hbf : IsBlockFactor k Y X) {f : (∀ i : Fin n, α i) → ℝ}
    (hf_meas : Measurable f) {c : Fin n → ℝ} (hf_lip : IsHammingLipschitz f c) :
    HasSubgaussianMGF (fun ω ↦ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ)
      ((mDepVarianceProxy n (k - 1) c).toNNReal / 4) μ :=
  mDep_hasSubgaussianMGF hn (by omega)
    (isPrefixSuffixMDependent_of_isBlockFactor (by omega) hY_meas hY_indep hbf) hf_meas hf_lip

/-- Bounded differences inequality for `k`-block factors (`2 ≤ k`) of mutually independent
variables (`(k - 1)`-dependent via `isPrefixSuffixMDependent_of_isBlockFactor`). -/
theorem blockFactor_bounded_differences_inequality {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    {Ω₀ β : Type*} [MeasurableSpace Ω₀] [MeasurableSpace β] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)] {Y : ℤ → Ω₀ → β}
    {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hY_meas : ∀ z, Measurable (Y z)) (hY_indep : iIndepFun Y μ) (hbf : IsBlockFactor k Y X)
    {f : (∀ i : Fin n, α i) → ℝ} (hf_meas : Measurable f) {c : Fin n → ℝ}
    (hf_lip : IsHammingLipschitz f c) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / mDepVarianceProxy n (k - 1) c) :=
  mDep_bounded_differences_inequality hn (by omega)
    (isPrefixSuffixMDependent_of_isBlockFactor (by omega) hY_meas hY_indep hbf) hf_meas hf_lip ht

/-- Bounded differences inequality for `1`-block factors (`k = 1`, coordinatewise independent
case recovering McDiarmid's inequality with denominator `∑ i, c i ^ 2`). -/
theorem blockFactor_one_bounded_differences_inequality {n : ℕ} {Ω₀ β : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace β] {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    {Y : ℤ → Ω₀ → β} {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hY_meas : ∀ z, Measurable (Y z)) (hY_indep : iIndepFun Y μ) (hbf : IsBlockFactor 1 Y X)
    {f : (∀ i : Fin n, α i) → ℝ} (hf_meas : Measurable f) {c : Fin n → ℝ}
    (hf_lip : IsHammingLipschitz f c) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / ∑ i, c i ^ 2) := by
  have hdep := isStrongDependencyGraph_of_isBlockFactor le_rfl hY_meas hY_indep hbf
  have hbot : IsStrongDependencyGraph (⊥ : SimpleGraph (Fin n)) X μ := by
    refine hdep.mono fun u v huv ↦ ?_
    rw [mDepGraph_adj] at huv
    have : ((u : ℤ) - (v : ℤ)).natAbs = 0 := by omega
    exact False.elim (huv.1 (Fin.ext (by omega)))
  have ⟨hX_meas, hX_indep⟩ := isStrongDependencyGraph_bot_iff.mp hbot
  exact mcdiarmid_inequality hX_meas hX_indep hf_meas hf_lip ht

/-- Uniform-weight bounded differences inequality for `k`-block factors valid for all `1 ≤ k`:
`μ.real {ω | t ≤ f (X ω) - E[f(X)]} ≤ exp (-(t ^ 2) / (2 * max (k - 1) 1 * n * c₀ ^ 2))`. -/
theorem blockFactor_uniform_bounded_differences {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {Ω₀ β : Type*} [MeasurableSpace Ω₀] [MeasurableSpace β] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)] {Y : ℤ → Ω₀ → β}
    {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hY_meas : ∀ z, Measurable (Y z)) (hY_indep : iIndepFun Y μ) (hbf : IsBlockFactor k Y X)
    {f : (∀ i : Fin n, α i) → ℝ} (hf_meas : Measurable f) {c₀ : ℝ}
    (hf_lip : IsHammingLipschitz f (fun _ ↦ c₀)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
      Real.exp (-(t ^ 2) / (2 * ((max (k - 1) 1 : ℕ) : ℝ) * (n : ℝ) * c₀ ^ 2)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h1 := blockFactor_one_bounded_differences_inequality hY_meas hY_indep hbf hf_meas hf_lip ht
    refine h1.trans ?_
    rcases eq_or_ne c₀ 0 with rfl | hc₀
    · simp
    · have hc₀_pos : 0 < c₀ := lt_of_le_of_ne (hf_lip.nonneg ⟨0, hn⟩) (Ne.symm hc₀)
      have hsum : (∑ _i : Fin n, c₀ ^ 2) = (n : ℝ) * c₀ ^ 2 := by simp
      rw [hsum]
      simp only [Nat.sub_self, max_eq_right zero_le_one, Nat.cast_one]
      refine Real.exp_le_exp.mpr ?_
      rw [show -(t ^ 2) / (2 * (1 : ℝ) * (n : ℝ) * c₀ ^ 2) =
          -(2 * t ^ 2) / (4 * (n : ℝ) * c₀ ^ 2) by ring, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos hc₀_pos))
        (by nlinarith [show (0 : ℝ) < (n : ℝ) * c₀ ^ 2 by positivity])
  · have hmax : max (k - 1) 1 = k - 1 := Nat.max_eq_left (by omega)
    have hdep := isPrefixSuffixMDependent_of_isBlockFactor hk hY_meas hY_indep hbf
    have hgen := mDep_uniform_bounded_differences hn (by omega : 0 < k - 1) hdep hf_meas hf_lip ht
    simpa only [hmax] using hgen

end Remark210AndBlockFactors

/-! ### 3. Compiled-Source Divisibility Discrepancy and Non-Vacuity Witness -/

section DiscrepancyAndWitness

/-- Literal 1-based block `B_j := {k ∈ [1, n] | (j - 1) * m + 1 ≤ k ∧ k ≤ j * m}` from
Equation `\label{B}` of `main1.tex`. -/
def literalDivBlock (n m j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun k ↦ (j - 1) * m + 1 ≤ k ∧ k ≤ j * m

theorem literalDivBlock_def (n m j : ℕ) :
    literalDivBlock n m j = (Finset.Icc 1 n).filter fun k ↦ (j - 1) * m + 1 ≤ k ∧ k ≤ j * m := by
  rfl

@[simp, grind =] theorem mem_literalDivBlock {n m j k : ℕ} :
    k ∈ literalDivBlock n m j ↔ (1 ≤ k ∧ k ≤ n) ∧ (j - 1) * m + 1 ≤ k ∧ k ≤ j * m := by
  simp [literalDivBlock_def]

/-- **Source erratum witness**: when `0 < m` and `m ∣ n`, `⌊n / m⌋ = ⌈n / m⌉ = n / m`, so the
literal second clause `B_{⌈n/m⌉} := [n] \ ⋃_{j ∈ [⌊n/m⌋]} B_j` in `\label{B}` collapses to `∅`,
whereas the path-edge count `numBlocks n m - 1` strictly differs from `⌊n / m⌋`. -/
theorem literalDivBlock_eq_empty_of_dvd {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hdvd : m ∣ n) :
    Finset.Icc 1 n \ (Finset.Icc 1 (n / m)).biUnion (literalDivBlock n m) = ∅ ∧
      numBlocks n m - 1 ≠ n / m := by
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_biUnion] at hk
    rcases hk.1 with ⟨hk1, hkn⟩
    refine hk.2 ⟨(k - 1) / m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩, ?_⟩
    · have hdiv : (k - 1) / m < n / m := by
        have hmul_eq : m * (n / m) = n := Nat.mul_div_cancel' hdvd
        have hlt : k - 1 < m * (n / m) := by omega
        exact Nat.div_lt_of_lt_mul hlt
      omega
    · rw [literalDivBlock, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hk1, hkn⟩, ?_, ?_⟩
      · have := Nat.div_mul_le_self (k - 1) m
        rw [Nat.add_sub_cancel]
        omega
      · have hmod := Nat.mod_lt (k - 1) hm
        have hdiv := Nat.div_add_mod (k - 1) m
        have hmul : ((k - 1) / m + 1) * m = m * ((k - 1) / m) + m := by ring
        omega
  · rw [numBlocks_eq_div_of_dvd hdvd]
    have hpos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hdvd) hm
    omega

/-- Concrete `n = 4, m = 2` numerical discrepancy: the literal second clause gives a last-block
weight sum `(∑_{k ∈ B_{⌈4/2⌉}} 1)^2 = 0`, whereas `mDepVarianceProxy 4 2 (fun _ ↦ 1) = 20` and
Remark 2.10 gives `(2 * 2 * 1)^2 * (4 / 2 - 1) + (2 * 1)^2 = 20`. -/
theorem literalDiv_variance_discrepancy_four_two :
    (∑ _k ∈ Finset.Icc 1 4 \ (Finset.Icc 1 (4 / 2)).biUnion (literalDivBlock 4 2),
        (1 : ℝ)) ^ 2 = 0 ∧
      mDepVarianceProxy 4 2 (fun _ ↦ (1 : ℝ)) = 20 ∧
      (2 * (2 : ℝ) * 1) ^ 2 * ((4 / 2 - 1 : ℕ) : ℝ) + ((2 : ℝ) * 1) ^ 2 = 20 := by
  have hempty := (literalDivBlock_eq_empty_of_dvd (n := 4) (m := 2) (by decide) (by decide)
    (by decide)).1
  have hproxy := mDepVarianceProxy_uniform_of_dvd (n := 4) (m := 2) (by decide) (by decide)
    (by decide) (1 : ℝ)
  refine ⟨by rw [hempty]; simp, ?_, by norm_num⟩
  rw [hproxy]; norm_num

/-- **Non-vacuous intended-domain witness**: on the infinite fair Bernoulli product space
`ℤ → Bool`, the `2`-block factor moving sum `X_i(ω) = R(i) + R(i + 1)` (`R(z) = ±1`) on `Fin 3` is
genuinely `1`-dependent (`IsPrefixSuffixMDependent 1 X μ`), not `0`-dependent
(`¬ IsMDependent μ 0 X`), Lipschitz with constant weights `1` for
`f(x) = (x 0 + x 1 + x 2) / 2`, and satisfies both the exact `mDepVarianceProxy 3 1` bound and
`exp (-(t ^ 2) / 6)` for every `t > 0`. -/
theorem movingSumBlockFactor_mDep_witness :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (_ : Nontrivial Ω₀) (μ : Measure Ω₀)
      (_ : IsProbabilityMeasure μ) (Y : ℤ → Ω₀ → Bool) (X : Fin 3 → Ω₀ → ℝ)
      (f : (Fin 3 → ℝ) → ℝ),
      (∀ z, Measurable (Y z)) ∧ iIndepFun Y μ ∧ IsBlockFactor 2 Y X ∧
        IsPrefixSuffixMDependent 1 X μ ∧ ¬ IsMDependent μ 0 X ∧
        Measurable f ∧ IsHammingLipschitz f (fun _ ↦ 1) ∧
        ∀ {t : ℝ}, 0 < t →
          μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
            Real.exp (-(2 * t ^ 2) / mDepVarianceProxy 3 1 (fun _ ↦ 1)) ∧
          μ.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
            Real.exp (-(t ^ 2) / (2 * (1 : ℝ) * (3 : ℝ) * 1 ^ 2)) := by
  let ν : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  have hν : IsProbabilityMeasure ν := inferInstance
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ ν
  have hμ : IsProbabilityMeasure μ := inferInstance
  let Y : ℤ → (ℤ → Bool) → Bool := fun z ω ↦ ω z
  have hY_meas : ∀ z, Measurable (Y z) := fun z ↦ measurable_pi_apply z
  have hY_indep : iIndepFun Y μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ ν) (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hrad_meas : Measurable rad := measurable_of_countable rad
  let g : Fin 3 → (Fin 2 → Bool) → ℝ := fun _ v ↦ (rad (v 0) + rad (v 1)) / 2
  have hg_meas : ∀ i, Measurable (g i) := fun _ ↦
    ((hrad_meas.comp (measurable_pi_apply 0)).add
      (hrad_meas.comp (measurable_pi_apply 1))).div_const 2
  let X : Fin 3 → (ℤ → Bool) → ℝ :=
    fun i ω ↦ g i (fun r : Fin 2 ↦ Y ((i : ℤ) + (r : ℤ)) ω)
  have hbf : IsBlockFactor 2 Y X := isBlockFactor_iff.mpr ⟨g, hg_meas, fun _ _ ↦ rfl⟩
  have hdep := isPrefixSuffixMDependent_of_isBlockFactor (by decide : 1 ≤ 2) hY_meas hY_indep hbf
  have hnot0 : ¬ IsMDependent μ 0 X := fun h0 ↦ by
    have hind : IndepFun (X 0) (X 1) μ := by
      have hfin := (isMDependent_iff.mp h0) {0} {1} fun a ha b hb ↦ by
        rw [Finset.mem_singleton] at ha hb; subst ha hb; decide
      exact hfin.comp
        (measurable_pi_apply (⟨0, Finset.mem_singleton_self 0⟩ : ({0} : Finset (Fin 3))))
        (measurable_pi_apply (⟨1, Finset.mem_singleton_self 1⟩ : ({1} : Finset (Fin 3))))
    have hmul := hind.measure_inter_preimage_eq_mul ({1} : Set ℝ) ({1} : Set ℝ)
      (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hpre0 : X 0 ⁻¹' ({1} : Set ℝ) = (({0, 1} : Finset ℤ) : Set ℤ).pi fun _ ↦ {true} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_pi, Set.mem_insert_iff, X, g, Y, Fin.coe_ofNat_eq_mod, Nat.zero_mod]
      constructor
      · intro hω z hz
        have h01' : (rad (ω 0) + rad (ω 1)) / 2 = 1 := by simpa using hω
        have h01 : rad (ω 0) + rad (ω 1) = 2 := by linarith
        cases hb0 : ω 0 <;> cases hb1 : ω 1
        · norm_num [rad, hb0, hb1] at h01
        · norm_num [rad, hb0, hb1] at h01
        · norm_num [rad, hb0, hb1] at h01
        · rcases hz with rfl | rfl <;> assumption
      · intro hω
        have h0' : ω 0 = true := hω 0 (Or.inl rfl)
        have h1' : ω 1 = true := hω 1 (Or.inr rfl)
        norm_num [rad, h0', h1']
    have hpre1 : X 1 ⁻¹' ({1} : Set ℝ) = (({1, 2} : Finset ℤ) : Set ℤ).pi fun _ ↦ {true} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_pi, Set.mem_insert_iff, X, g, Y]
      constructor
      · intro hω z hz
        have h12' : (rad (ω 1) + rad (ω 2)) / 2 = 1 := by simpa using hω
        have h12 : rad (ω 1) + rad (ω 2) = 2 := by linarith
        cases hb1 : ω 1 <;> cases hb2 : ω 2
        · norm_num [rad, hb1, hb2] at h12
        · norm_num [rad, hb1, hb2] at h12
        · norm_num [rad, hb1, hb2] at h12
        · rcases hz with rfl | rfl
          · exact hb1
          · exact hb2
      · intro hω
        have h1' : ω 1 = true := hω 1 (Or.inl rfl)
        have h2' : ω 2 = true := hω 2 (Or.inr rfl)
        norm_num [rad, h1', h2']
    have hinter : X 0 ⁻¹' ({1} : Set ℝ) ∩ X 1 ⁻¹' ({1} : Set ℝ) =
        (({0, 1, 2} : Finset ℤ) : Set ℤ).pi fun _ ↦ {true} := by
      ext ω
      simp only [Set.mem_inter_iff, hpre0, hpre1, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_pi, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hA, hB⟩ z hz ↦ ?_, fun hC ↦ ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
      · rcases hz with rfl | rfl | rfl
        · exact hA 0 (Or.inl rfl)
        · exact hA 1 (Or.inr rfl)
        · exact hB 2 (Or.inr rfl)
      · rcases hz with rfl | rfl <;> exact hC _ (by simp)
      · rcases hz with rfl | rfl <;> exact hC _ (by simp)
    have hν_true : ν {true} = (1 / 2 : ℝ≥0∞) := by
      rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide)]
      have hcoe : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2 : ℝ≥0)⁻¹ := by
        ext; norm_num
      rw [hcoe, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, one_div]
    rw [hinter, hpre0, hpre1, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true,
      Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true,
      Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true, hν_true] at hmul
    have hreal := congrArg ENNReal.toReal hmul
    norm_num at hreal
  let f : (Fin 3 → ℝ) → ℝ := fun x ↦ (max (-1) (min 1 (x 0)) + max (-1) (min 1 (x 1)) +
    max (-1) (min 1 (x 2))) / 2
  have hf_meas : Measurable f :=
    (((measurable_const.max (measurable_const.min (measurable_pi_apply 0))).add
      (measurable_const.max (measurable_const.min (measurable_pi_apply 1)))).add
      (measurable_const.max (measurable_const.min (measurable_pi_apply 2)))).div_const 2
  have hclamp : ∀ a b : ℝ, |max (-1) (min 1 a) - max (-1) (min 1 b)| ≤ 2 := fun a b ↦ by
    have ha : max (-1) (min 1 a) ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hb : max (-1) (min 1 b) ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hf_lip : IsHammingLipschitz f (fun _ ↦ 1) := by
    refine isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr ⟨fun _ ↦ zero_le_one, ?_⟩
    refine hasBoundedDifferences_iff.mpr fun i x x' hxx' ↦ ?_
    fin_cases i
    · have h1 := hxx' 1 (by decide); have h2 := hxx' 2 (by decide)
      dsimp only [f]; rw [h1, h2]
      have hdiff : (max (-1) (min 1 (x 0)) + max (-1) (min 1 (x' 1)) +
            max (-1) (min 1 (x' 2))) / 2 -
          (max (-1) (min 1 (x' 0)) + max (-1) (min 1 (x' 1)) +
            max (-1) (min 1 (x' 2))) / 2 =
          (max (-1) (min 1 (x 0)) - max (-1) (min 1 (x' 0))) / 2 := by ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hclamp (x 0) (x' 0)]
    · have h0 := hxx' 0 (by decide); have h2 := hxx' 2 (by decide)
      dsimp only [f]; rw [h0, h2]
      have hdiff : (max (-1) (min 1 (x' 0)) + max (-1) (min 1 (x 1)) +
            max (-1) (min 1 (x' 2))) / 2 -
          (max (-1) (min 1 (x' 0)) + max (-1) (min 1 (x' 1)) +
            max (-1) (min 1 (x' 2))) / 2 =
          (max (-1) (min 1 (x 1)) - max (-1) (min 1 (x' 1))) / 2 := by ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hclamp (x 1) (x' 1)]
    · have h0 := hxx' 0 (by decide); have h1 := hxx' 1 (by decide)
      dsimp only [f]; rw [h0, h1]
      have hdiff : (max (-1) (min 1 (x' 0)) + max (-1) (min 1 (x' 1)) +
            max (-1) (min 1 (x 2))) / 2 -
          (max (-1) (min 1 (x' 0)) + max (-1) (min 1 (x' 1)) +
            max (-1) (min 1 (x' 2))) / 2 =
          (max (-1) (min 1 (x 2)) - max (-1) (min 1 (x' 2))) / 2 := by ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hclamp (x 2) (x' 2)]
  refine ⟨ℤ → Bool, inferInstance, inferInstance, μ, hμ, Y, X, f, hY_meas, hY_indep, hbf, hdep,
    hnot0, hf_meas, hf_lip, fun ht ↦ ?_⟩
  have h1 := mDep_bounded_differences_inequality (by decide) (by decide) hdep hf_meas hf_lip ht
  have h2 := mDep_uniform_bounded_differences (by decide) (by decide) hdep hf_meas hf_lip ht
  exact ⟨h1, by simpa using h2⟩

end DiscrepancyAndWitness

end Papers.arxiv_2110_05374
