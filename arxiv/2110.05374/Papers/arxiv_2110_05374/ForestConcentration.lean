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

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Probability.Independence.DependencyGraph
public import Papers.arxiv_2110_05374.MartonCoupling

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Concentration Inequalities under Forest and Tree Dependence

Formalizes the forest variance proxy, sub-Gaussian MGF bound, and upper-tail concentration
inequalities for Hamming `c`-Lipschitz observables of forest-dependent (`G.IsAcyclic`) and
tree-dependent (`G.IsTree`) random variables on Standard Borel spaces, along with Remark
  `\label{re}` (recovery of McDiarmid's inequality on `⊥` and comparison with Janson's
  inequality for uniform Lipschitz weights when `k ≥ 2n / 3`) and a concrete non-vacuity witness on
  `pathGraph 3`, proved under standard Lean axioms.

## Main declarations

- `forestVarianceProxy`, `forestVarianceProxy_def`,
  `forestVarianceProxy_eq_compMin_add_edgeFinset`, `forestVarianceProxy_nonneg`,
  `sum_stepCost_sq_eq_forestVarianceProxy`, `forestVarianceProxy_eq_tree`,
  `forestVarianceProxy_bot_eq_sum_sq`, `forestVarianceProxy_const_of_isAcyclic`.
- `hasSubgaussianMGF_of_isAcyclic`, `mgf_le_of_isAcyclic`,
  `forest_bounded_differences_inequality`, `forest_bounded_differences_inequality_proxy`,
  `forest_bounded_differences_inequality_lower`,
  `forest_bounded_differences_inequality_two_sided`,
  `forest_bounded_differences_inequality_of_polishSpace`.
- `hasSubgaussianMGF_of_isTree`, `mgf_le_of_isTree`, `tree_bounded_differences_inequality`.
- `mcdiarmid_of_forest_bot`, `forestVarianceProxy_const_le_two_mul_card_mul_sq`,
  `forestVarianceProxy_const_le_janson_of_ne_bot`, `forestVarianceProxy_const_of_isTree`,
  `janson_denom_le_forestVarianceProxy_const_of_isTree`.
- `path3CoupleRV`, `isStrongDependencyGraph_path3CoupleRV`,
  `path3CoupleObs_concentration_witness`.

## Source correspondence & errata

Corresponds to `main1.tex` (`arXiv:2110.05374v2`):
- Section 2.1, Theorem `\label{tree}` (lines 325--355) and proof (lines 1091--1100):
  `mgf_le_of_isTree`, `tree_bounded_differences_inequality`.
- Section 2.1, Theorem `\label{forest}` / Eq. `\label{forest-ie}` (lines 364--386) and proof
  (lines 1102--1109): `hasSubgaussianMGF_of_isAcyclic`, `mgf_le_of_isAcyclic`,
  `forest_bounded_differences_inequality`.
- Section 2.1, Remark `\label{re}` (lines 388--404): `forestVarianceProxy_bot_eq_sum_sq`,
  `mcdiarmid_of_forest_bot`, `forestVarianceProxy_const_of_isAcyclic`,
  `forestVarianceProxy_const_le_two_mul_card_mul_sq`,
  `forestVarianceProxy_const_le_janson_of_ne_bot`.
Errata: None.
-/

public section

namespace Papers.arxiv_2110_05374

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Forest Variance Proxy and Denominator Identities -/

section ForestVarianceProxy

variable {V : Type*}

/-- The forest variance proxy
`∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2 + ∑ e ∈ G.edgeFinset, (c u + c v) ^ 2`
appearing in the exponent denominator of Theorem `\label{forest}`. -/
noncomputable def forestVarianceProxy [Finite V] (G : SimpleGraph V) (c : V → ℝ) : ℝ :=
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite G.edgeSet
  (∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2) +
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e

theorem forestVarianceProxy_def [Finite V] (G : SimpleGraph V) (c : V → ℝ) :
    forestVarianceProxy G c =
      let _ := Fintype.ofFinite G.ConnectedComponent
      let _ := Fintype.ofFinite G.edgeSet
      (∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2) +
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e := by
  rfl

/-- Rewrites `forestVarianceProxy G c` using arbitrary `[Fintype G.edgeSet]` and
`[Fintype G.ConnectedComponent]` instances. -/
theorem forestVarianceProxy_eq_compMin_add_edgeFinset [Finite V] (G : SimpleGraph V) (c : V → ℝ)
    [instE : Fintype G.edgeSet] [instC : Fintype G.ConnectedComponent] :
    forestVarianceProxy G c =
      (∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2) +
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e := by
  rw [forestVarianceProxy_def]; dsimp only
  rw [Subsingleton.elim (Fintype.ofFinite G.ConnectedComponent) instC,
    Subsingleton.elim (Fintype.ofFinite G.edgeSet) instE]

private lemma sym2_add_sq_nonneg' (c : V → ℝ) (e : Sym2 V) :
    0 ≤ Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e := by
  induction e using Sym2.inductionOn with | _ u v => exact sq_nonneg _

/-- The forest variance proxy `forestVarianceProxy G c` is nonnegative for all `G` and `c`. -/
theorem forestVarianceProxy_nonneg [Finite V] (G : SimpleGraph V) (c : V → ℝ) :
    0 ≤ forestVarianceProxy G c := by
  rw [forestVarianceProxy_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun e _ ↦ sym2_add_sq_nonneg' c e)

/-- Sum of squared step costs `stepCost G hG c i` over all vertex indices equals
`forestVarianceProxy G c`. -/
theorem sum_stepCost_sq_eq_forestVarianceProxy [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (c : V → ℝ) :
    ∑ i : Fin (Fintype.card V), stepCost G hG c i ^ 2 = forestVarianceProxy G c := by
  have _ := Fintype.ofFinite G.edgeSet; have _ := Fintype.ofFinite G.ConnectedComponent
  rw [forestVarianceProxy_eq_compMin_add_edgeFinset G c,
    ← sum_step_variance_eq_compMin_add_edgeFinset hG c]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [stepCost_def]

/-- On a finite tree, `forestVarianceProxy G c` reduces to
`(sInf (Set.range c)) ^ 2 + ∑ e ∈ G.edgeFinset, (c u + c v) ^ 2`. -/
theorem forestVarianceProxy_eq_tree [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.IsTree) (c : V → ℝ) :
    forestVarianceProxy G c =
      (sInf (Set.range c)) ^ 2 +
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e := by
  have _ := Fintype.ofFinite V; have _ := Fintype.ofFinite G.ConnectedComponent
  rw [forestVarianceProxy_eq_compMin_add_edgeFinset G c,
    ← sum_root_sq_eq_sum_compMin_sq G c, sum_root_sq_eq_min_sq_of_isTree hG c]

/-- On the empty graph `(⊥ : SimpleGraph V)`, `forestVarianceProxy ⊥ c` equals
`∑ v : V, c v ^ 2`. -/
theorem forestVarianceProxy_bot_eq_sum_sq [Fintype V] (c : V → ℝ) :
    forestVarianceProxy (⊥ : SimpleGraph V) c = ∑ v : V, c v ^ 2 := by
  have _ := Fintype.ofFinite (⊥ : SimpleGraph V).edgeSet
  have _ := Fintype.ofFinite (⊥ : SimpleGraph V).ConnectedComponent
  rw [forestVarianceProxy_eq_compMin_add_edgeFinset, edgeFinset_eq_empty.mpr rfl,
    Finset.sum_empty, add_zero]
  have hbij : Function.Bijective (⊥ : SimpleGraph V).connectedComponentMk :=
    ⟨fun u v heq ↦ by
      obtain ⟨p⟩ := ConnectedComponent.exact heq
      cases p with | nil => rfl | cons hadj _ => exact False.elim hadj, Quot.mk_surjective⟩
  let e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent := Equiv.ofBijective _ hbij
  refine (Fintype.sum_equiv e (fun v ↦ c v ^ 2) _ fun v ↦ ?_).symm
  have hsupp : (e v).supp = {v} := by
    ext u; simp [e, ConnectedComponent.mem_supp_iff, hbij.1.eq_iff]
  rw [hsupp, Set.image_singleton, csInf_singleton]

/-- For a finite acyclic graph `G` with `k = Fintype.card G.ConnectedComponent` components and
uniform Lipschitz weight `c₀`,
`forestVarianceProxy G (fun _ ↦ c₀) = (4 * n - 3 * k) * c₀ ^ 2`. -/
theorem forestVarianceProxy_const_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) (c₀ : ℝ) :
    forestVarianceProxy G (fun _ ↦ c₀) =
      (4 * (Fintype.card V : ℝ) - 3 * (Fintype.card G.ConnectedComponent : ℝ)) * c₀ ^ 2 := by
  have _ := Fintype.ofFinite G.edgeSet
  rw [forestVarianceProxy_eq_compMin_add_edgeFinset G (fun _ ↦ c₀)]
  have hcomp : ∀ C : G.ConnectedComponent,
      (sInf ((fun _ : V ↦ c₀) '' C.supp)) ^ 2 = c₀ ^ 2 := fun C ↦ by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    have himg : ((fun _ : V ↦ c₀) '' C.supp) = {c₀} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨v, hv, hy.symm⟩⟩
    rw [himg, csInf_singleton]
  have hedge : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun (_ _ : V) ↦ (c₀ + c₀) ^ 2, fun _ _ ↦ by ring⟩ e = 4 * c₀ ^ 2 := fun e _ ↦ by
    induction e using Sym2.inductionOn with | _ u v => simp only [Sym2.lift_mk]; ring
  rw [Finset.sum_congr rfl (fun C _ ↦ hcomp C), Finset.sum_congr rfl hedge,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
  have hcard : (G.edgeFinset.card : ℝ) + (Fintype.card G.ConnectedComponent : ℝ) =
      (Fintype.card V : ℝ) := by
    exact_mod_cast card_edgeFinset_add_card_connectedComponent_of_isAcyclic hG
  have hE : (G.edgeFinset.card : ℝ) =
      (Fintype.card V : ℝ) - (Fintype.card G.ConnectedComponent : ℝ) := by linarith
  rw [hE]; ring

end ForestVarianceProxy

/-! ### 2. Forest and Tree Concentration Inequalities -/

section ForestAndTreeConcentration
variable {V Ω₀ : Type*} [MeasurableSpace Ω₀] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
omit [∀ v, MeasurableSpace (α v)] in
private lemma integrable_forestReindexedObs_of_isHammingLipschitz [Fintype V]
    (G : SimpleGraph V) (c : V → ℝ) {f : (∀ v, α v) → ℝ} (hf_lip : IsHammingLipschitz f c)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ] :
    ∃ B : ℝ, ∀ y : ∀ j : Fin (Fintype.card V), α (forestOrder G c j),
      |forestReindexedObs G c f y| ≤ B := by
  let _ : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let y₀ := vecY (forestReindexedVec G c X) ω₀
  refine ⟨(∑ j, c (forestOrder G c j)) + |forestReindexedObs G c f y₀|, fun y ↦ ?_⟩
  rw [forestReindexedObs_apply, forestReindexedObs_apply]
  exact (hf_lip.comp_piCongrLeft (forestOrder G c)).abs_le_sum_add_abs y₀ y
private lemma measurable_forestReindexedObs [Fintype V] (G : SimpleGraph V) (c : V → ℝ)
    {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f) : Measurable (forestReindexedObs G c f) := by
  rw [forestReindexedObs_def]
  exact hf_meas.comp (MeasurableEquiv.piCongrLeft α (forestOrder G c)).measurable
private lemma measurable_forestReindexedVec [Fintype V] (G : SimpleGraph V) (c : V → ℝ)
    {X : ∀ v, Ω₀ → α v} (hX : ∀ v, Measurable (X v)) (j : Fin (Fintype.card V)) :
    Measurable (forestReindexedVec G c X j) := by
  rw [show forestReindexedVec G c X j = X (forestOrder G c j) from funext fun ω ↦
    forestReindexedVec_apply G c X j ω]
  exact hX (forestOrder G c j)
section StandardBorelResults
variable [∀ v, StandardBorelSpace (α v)]
/-- Sub-Gaussian MGF bound for a measurable Hamming `c`-Lipschitz observable of `G`-dependent
random variables when `G` is a finite forest (`G.IsAcyclic`). -/
theorem hasSubgaussianMGF_of_isAcyclic [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) :
    HasSubgaussianMGF (fun ω ↦ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)
      (∑ i : Fin (Fintype.card V), (stepCost G hG c i).toNNReal ^ 2 / 4) μ := by
  let Y := forestReindexedVec G c X; let f' := forestReindexedObs G c f
  have hY_meas : ∀ j, Measurable (Y j) := measurable_forestReindexedVec G c hdep.measurable
  have hf'_meas : Measurable f' := measurable_forestReindexedObs G c hf_meas
  obtain ⟨B, hfB⟩ :=
    integrable_forestReindexedObs_of_isHammingLipschitz (X := X) (μ := μ) G c hf_lip
  have hsg := mcdiarmid_martingale_hasSubgaussianMGF_of_ae (Y := Y) (μ := μ) hf'_meas hfB hY_meas
    (fun i ↦ stepCost_nonneg hG hf_lip.nonneg i)
    (fun i ↦ condExpPrefix_sub_le_stepCost hG hdep hf_meas hf_lip i)
  simpa only [f', Y, forestReindexedObs_vecY] using hsg
private lemma coe_sum_stepCost_toNNReal_sq_div [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) :
    ((∑ i : Fin (Fintype.card V), (stepCost G hG c i).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) =
      forestVarianceProxy G c / 4 := by
  push_cast; simp_rw [Real.coe_toNNReal _ (stepCost_nonneg hG hc _)]
  rw [← Finset.sum_div, sum_stepCost_sq_eq_forestVarianceProxy hG c]
/-- Centered moment-generating function bound (`Eq. \label{mgf}`) for a measurable Hamming
`c`-Lipschitz observable of `G`-dependent random variables when `G` is a finite forest. -/
theorem mgf_le_of_isAcyclic [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * forestVarianceProxy G c) := by
  have _ := Fintype.ofFinite V
  have hmgf := (hasSubgaussianMGF_of_isAcyclic hG hdep hf_meas hf_lip).mgf_le s
  rw [mgf] at hmgf
  refine hmgf.trans_eq ?_
  congr 1; rw [coe_sum_stepCost_toNNReal_sq_div hG hf_lip.nonneg]; ring
/-- **Theorem `\label{forest}` (Eq. `\label{forest-ie}`)**: upper-tail bounded differences
inequality for a measurable Hamming `c`-Lipschitz function of forest-dependent (`G.IsAcyclic`)
random variables on Standard Borel spaces. -/
theorem forest_bounded_differences_inequality [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent] {X : ∀ v, Ω₀ → α v}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ)
    {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f) {c : V → ℝ} (hf_lip : IsHammingLipschitz f c)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) /
        ((∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2) +
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e)) := by
  have _ := Fintype.ofFinite V
  rw [← forestVarianceProxy_eq_compMin_add_edgeFinset G c]
  refine ((hasSubgaussianMGF_of_isAcyclic hG hdep hf_meas hf_lip).measure_ge_le ht.le).trans_eq ?_
  congr 1; rw [coe_sum_stepCost_toNNReal_sq_div hG hf_lip.nonneg]
  by_cases hv : forestVarianceProxy G c = 0 <;> [simp [hv]; (field_simp [hv]; ring)]
/-- Proxy form of Theorem `\label{forest}` without explicit `[Fintype G.edgeSet]` or
`[Fintype G.ConnectedComponent]` arguments, allowing `0 ≤ t`. -/
theorem forest_bounded_differences_inequality_proxy [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / forestVarianceProxy G c) := by
  have _ := Fintype.ofFinite V; have _ := Fintype.ofFinite G.edgeSet
  have _ := Fintype.ofFinite G.ConnectedComponent
  refine ((hasSubgaussianMGF_of_isAcyclic hG hdep hf_meas hf_lip).measure_ge_le ht).trans_eq ?_
  congr 1; rw [coe_sum_stepCost_toNNReal_sq_div hG hf_lip.nonneg]
  by_cases hv : forestVarianceProxy G c = 0 <;> [simp [hv]; (field_simp [hv]; ring)]
/-- Lower-tail counterpart of Theorem `\label{forest}` obtained by applying the upper-tail bound
to `-f`. -/
theorem forest_bounded_differences_inequality_lower [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) [Fintype G.edgeSet] [Fintype G.ConnectedComponent] {X : ∀ v, Ω₀ → α v}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ)
    {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f) {c : V → ℝ} (hf_lip : IsHammingLipschitz f c)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ ≤ -t} ≤
      Real.exp (-(2 * t ^ 2) /
        ((∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2) +
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e)) := by
  have hset : {ω | f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ ≤ -t} =
      {ω | t ≤ (-f (fun v ↦ X v ω)) - ∫ ω', -f (fun v ↦ X v ω') ∂μ} := by
    ext ω; simp only [Set.mem_ofPred_eq, integral_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]
  exact forest_bounded_differences_inequality hG hdep hf_meas.neg hf_lip.neg ht
/-- Two-sided concentration inequality for a measurable Hamming `c`-Lipschitz observable of
forest-dependent (`G.IsAcyclic`) random variables on Standard Borel spaces. -/
theorem forest_bounded_differences_inequality_two_sided [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) [Fintype G.edgeSet] [Fintype G.ConnectedComponent] {X : ∀ v, Ω₀ → α v}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ)
    {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f) {c : V → ℝ} (hf_lip : IsHammingLipschitz f c)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ|} ≤
      2 * Real.exp (-(2 * t ^ 2) /
        ((∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2) +
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e)) := by
  let g : Ω₀ → ℝ := fun ω ↦ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ
  have hsub : {ω | t ≤ |g ω|} ⊆ {ω | t ≤ g ω} ∪ {ω | g ω ≤ -t} := fun ω hω ↦ by
    change t ≤ |g ω| at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (show g ω ≤ -t by linarith)
  have hle : μ.real {ω | t ≤ |g ω|} ≤ μ.real ({ω | t ≤ g ω} ∪ {ω | g ω ≤ -t}) :=
    measureReal_mono hsub
  have hunion : μ.real ({ω | t ≤ g ω} ∪ {ω | g ω ≤ -t}) ≤
      μ.real {ω | t ≤ g ω} + μ.real {ω | g ω ≤ -t} := measureReal_union_le _ _
  have hup := forest_bounded_differences_inequality hG hdep hf_meas hf_lip ht
  have hlo := forest_bounded_differences_inequality_lower hG hdep hf_meas hf_lip ht
  change μ.real {ω | t ≤ |g ω|} ≤ _; linarith
/-- Sub-Gaussian MGF bound under tree dependence (`G.IsTree`), specializing
`hasSubgaussianMGF_of_isAcyclic`. -/
theorem hasSubgaussianMGF_of_isTree [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) :
    HasSubgaussianMGF (fun ω ↦ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)
      (∑ i : Fin (Fintype.card V), (stepCost G hG.isAcyclic c i).toNNReal ^ 2 / 4) μ :=
  hasSubgaussianMGF_of_isAcyclic hG.isAcyclic hdep hf_meas hf_lip
/-- Centered MGF bound under tree dependence (`G.IsTree`), expressed in terms of
`(sInf (Set.range c)) ^ 2 + ∑ e ∈ G.edgeFinset, (c u + c v) ^ 2`. -/
theorem mgf_le_of_isTree [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsTree)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * ((sInf (Set.range c)) ^ 2 +
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e)) := by
  rw [← forestVarianceProxy_eq_tree hG c]
  exact mgf_le_of_isAcyclic hG.isAcyclic hdep hf_meas hf_lip s
/-- **Theorem `\label{tree}`**: upper-tail bounded differences inequality for a measurable Hamming
`c`-Lipschitz function of tree-dependent (`G.IsTree`) random variables on Standard Borel
spaces. -/
theorem tree_bounded_differences_inequality [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.IsTree) {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / ((sInf (Set.range c)) ^ 2 +
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e)) := by
  have _ := Fintype.ofFinite G.ConnectedComponent
  rw [← forestVarianceProxy_eq_tree hG c]
  exact forest_bounded_differences_inequality_proxy hG.isAcyclic hdep hf_meas hf_lip ht.le
end StandardBorelResults
/-- Polish-space formulation of Theorem `\label{forest}` matching the paper's `Ω_i` Polish
assumption directly (`StandardBorelSpace` is inferred from `PolishSpace` and `BorelSpace`). -/
theorem forest_bounded_differences_inequality_of_polishSpace [Finite V]
    [∀ v, TopologicalSpace (α v)] [∀ v, PolishSpace (α v)] [∀ v, BorelSpace (α v)]
    {G : SimpleGraph V} (hG : G.IsAcyclic) [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    {c : V → ℝ} (hf_lip : IsHammingLipschitz f c) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) /
        ((∑ C : G.ConnectedComponent, (sInf (c '' C.supp)) ^ 2) +
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (c u + c v) ^ 2, fun u v ↦ by ring⟩ e)) :=
  forest_bounded_differences_inequality hG hdep hf_meas hf_lip ht
end ForestAndTreeConcentration

/-! ### 3. Remark `\label{re}`: McDiarmid Recovery and Comparison with Janson's Bound -/

section RemarkComparisons
/-- **Remark `\label{re}` (Part 1)**: Applying `forest_bounded_differences_inequality` to the
empty graph `(⊥ : SimpleGraph V)` via `ProbabilityTheory.isStrongDependencyGraph_bot_iff` recovers
McDiarmid's inequality. -/
theorem mcdiarmid_of_forest_bot {V Ω₀ : Type*} [Fintype V] [MeasurableSpace Ω₀]
    {α : V → Type*} [∀ v, MeasurableSpace (α v)] [∀ v, StandardBorelSpace (α v)]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ∀ v, Ω₀ → α v}
    (hX_meas : ∀ v, Measurable (X v)) (hX_indep : iIndepFun X μ)
    {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f) {c : V → ℝ} (hf_lip : IsHammingLipschitz f c)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / ∑ v : V, c v ^ 2) := by
  have hdep := isStrongDependencyGraph_bot_iff.mpr ⟨hX_meas, hX_indep⟩
  rw [← forestVarianceProxy_bot_eq_sum_sq c]
  exact forest_bounded_differences_inequality_proxy isAcyclic_bot hdep hf_meas hf_lip ht.le
/-- **Remark `\label{re}` (Part 2, general forest comparison)**: Under uniform Lipschitz constant
`c₀`, if a forest `G` on `n` vertices has `k` connected components satisfying `2 * n ≤ 3 * k`
(equivalently `k ≥ 2n / 3`), then the forest variance proxy `(4n - 3k) * c₀^2` is at most
`2 * n * c₀^2` (Janson's variance denominator `χ_f * ‖c‖_2^2` when `χ_f = 2`). -/
theorem forestVarianceProxy_const_le_two_mul_card_mul_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent] (hG : G.IsAcyclic)
    (hk : 2 * Fintype.card V ≤ 3 * Fintype.card G.ConnectedComponent) (c₀ : ℝ) :
    forestVarianceProxy G (fun _ ↦ c₀) ≤ 2 * (Fintype.card V : ℝ) * c₀ ^ 2 := by
  rw [forestVarianceProxy_const_of_isAcyclic hG c₀]
  have hk' : 2 * (Fintype.card V : ℝ) ≤ 3 * (Fintype.card G.ConnectedComponent : ℝ) := by
    exact_mod_cast hk
  nlinarith [sq_nonneg c₀]
/-- **Remark `\label{re}` (Part 2, Janson denominator comparison)**: For any finite forest `G`
having at least one edge (`G ≠ ⊥`, so `G.fractionalChromaticNumber = 2`), if `2 * |V| ≤ 3 * k`,
then `forestVarianceProxy G (fun _ ↦ c₀) ≤ G.fractionalChromaticNumber * ∑ _, c₀ ^ 2`. -/
theorem forestVarianceProxy_const_le_janson_of_ne_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) (hne : G ≠ ⊥)
    (hk : 2 * Fintype.card V ≤ 3 * Fintype.card G.ConnectedComponent) (c₀ : ℝ) :
    forestVarianceProxy G (fun _ ↦ c₀) ≤ G.fractionalChromaticNumber * ∑ _ : V, c₀ ^ 2 := by
  rw [fractionalChromaticNumber_eq_two_of_isAcyclic hG hne, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc]
  exact forestVarianceProxy_const_le_two_mul_card_mul_sq hG hk c₀
/-- On any finite tree on at least `2` vertices (`χ_f(G) = 2`), the uniform-weight forest variance
proxy equals `(4 * n - 3) * c₀ ^ 2`, which strictly exceeds Janson's denominator `2 * n * c₀ ^ 2`
when `n ≥ 2` and `c₀ ≠ 0`, and agrees with `2 * n * c₀ ^ 2` at `n = 1`. -/
theorem forestVarianceProxy_const_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (c₀ : ℝ) :
    forestVarianceProxy G (fun _ ↦ c₀) = (4 * (Fintype.card V : ℝ) - 3) * c₀ ^ 2 := by
  have _ := Fintype.ofFinite G.ConnectedComponent
  have _ : Inhabited G.ConnectedComponent := ⟨G.connectedComponentMk hG.connected.nonempty.some⟩
  have _ : Subsingleton G.ConnectedComponent :=
    subsingleton_connectedComponent_iff.mpr hG.connected.preconnected
  have _ : Unique G.ConnectedComponent := Unique.mk' G.ConnectedComponent
  rw [forestVarianceProxy_const_of_isAcyclic hG.isAcyclic c₀,
    @Fintype.card_unique G.ConnectedComponent _ _]; norm_num
/-- Comparison with Janson's fractional-chromatic denominator `χ_f(G) * ∑ _, c₀^2 = 2 * n * c₀^2`
on a tree with `n ≥ 2` vertices (`G.fractionalChromaticNumber = 2`). -/
theorem janson_denom_le_forestVarianceProxy_const_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (hV : 2 ≤ Fintype.card V) (c₀ : ℝ) :
    G.fractionalChromaticNumber * (∑ _ : V, c₀ ^ 2) ≤ forestVarianceProxy G (fun _ ↦ c₀) := by
  rw [fractionalChromaticNumber_eq_two_of_isTree hG hV, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, forestVarianceProxy_const_of_isTree hG c₀]
  have hV' : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  nlinarith [sq_nonneg c₀]
end RemarkComparisons

/-! ### 4. Intended-Domain Non-Vacuity Witness on `pathGraph 3` -/

section NonVacuityWitness
/-- Three-vertex tree dependency witness on `Fin 3` (`pathGraph 3`) constructed from two
independent symmetric Bernoulli (`Fin 2 → Bool`) coin flips `Y 0, Y 1`:
`path3CoupleRV 0 ω = ω 0`, `path3CoupleRV 1 ω = xor (ω 0) (ω 1)`, and
`path3CoupleRV 2 ω = ω 1`. -/
def path3CoupleRV (v : Fin 3) (ω : Fin 2 → Bool) : Bool :=
  match v with | ⟨0, _⟩ => ω 0 | ⟨1, _⟩ => xor (ω 0) (ω 1) | ⟨2, _⟩ => ω 1
theorem path3CoupleRV_def (v : Fin 3) (ω : Fin 2 → Bool) :
    path3CoupleRV v ω =
      match v with | ⟨0, _⟩ => ω 0 | ⟨1, _⟩ => xor (ω 0) (ω 1) | ⟨2, _⟩ => ω 1 := by rfl
@[simp] theorem path3CoupleRV_zero (ω : Fin 2 → Bool) : path3CoupleRV 0 ω = ω 0 := by
  rw [path3CoupleRV_def]
@[simp] theorem path3CoupleRV_one (ω : Fin 2 → Bool) :
    path3CoupleRV 1 ω = xor (ω 0) (ω 1) := by rw [path3CoupleRV_def]
@[simp] theorem path3CoupleRV_two (ω : Fin 2 → Bool) : path3CoupleRV 2 ω = ω 1 := by
  rw [path3CoupleRV_def]
/-- Observable `f(x) = 1_{x 0} + 2 * 1_{x 1} + 1_{x 2}` on `Fin 3 → Bool`, Hamming Lipschitz
with heterogeneous weights `![1, 2, 1]`. -/
def path3CoupleObs (x : Fin 3 → Bool) : ℝ :=
  (if x 0 then 1 else 0) + 2 * (if x 1 then 1 else 0) + (if x 2 then 1 else 0)
theorem path3CoupleObs_def (x : Fin 3 → Bool) :
    path3CoupleObs x =
      (if x 0 then 1 else 0) + 2 * (if x 1 then 1 else 0) + (if x 2 then 1 else 0) := by rfl
@[simp] theorem path3CoupleObs_apply (x : Fin 3 → Bool) :
    path3CoupleObs x =
      (if x 0 then 1 else 0) + 2 * (if x 1 then 1 else 0) + (if x 2 then 1 else 0) := by
  rw [path3CoupleObs_def]
/-- Symmetric Bernoulli product probability measure on `Fin 2 → Bool`. -/
noncomputable def fin2BoolUniformMeasure : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
instance isProbabilityMeasure_fin2BoolUniformMeasure :
    IsProbabilityMeasure fin2BoolUniformMeasure := by
  dsimp only [fin2BoolUniformMeasure]; infer_instance
/-- `path3CoupleRV` has strong dependency graph `pathGraph 3` (a nontrivial tree on 3 vertices)
under `fin2BoolUniformMeasure`. -/
theorem isStrongDependencyGraph_path3CoupleRV :
    IsStrongDependencyGraph (pathGraph 3) path3CoupleRV fin2BoolUniformMeasure := by
  let S : Fin 3 → Finset (Fin 2) := ![{0}, {0, 1}, {1}]
  let φ : ∀ v : Fin 3, (∀ i : S v, Bool) → Bool
    | ⟨0, _⟩, g => g ⟨0, by simp [S]⟩
    | ⟨1, _⟩, g => xor (g ⟨0, by simp [S]⟩) (g ⟨1, by simp [S]⟩)
    | ⟨2, _⟩, g => g ⟨1, by simp [S]⟩
  have hY_meas : ∀ i : Fin 2, Measurable (fun ω : Fin 2 → Bool ↦ ω i) := measurable_pi_apply
  have hY_indep :
      iIndepFun (fun i : Fin 2 ↦ fun ω : Fin 2 → Bool ↦ ω i) fin2BoolUniformMeasure :=
    iIndepFun_pi (X := fun (_ : Fin 2) (b : Bool) ↦ b)
      (μ := fun _ : Fin 2 ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      fun _ ↦ measurable_id.aemeasurable
  refine isStrongDependencyGraph_blockFactor hY_meas hY_indep S φ (fun _ ↦ measurable_of_finite _)
    (fun v ω ↦ by fin_cases v <;> rfl) (pathGraph 3) fun u v huv hnd ↦ ?_
  rw [pathGraph_adj]; fin_cases u <;> fin_cases v <;> simp_all [S]
/-- `path3CoupleObs` is measurable on `Fin 3 → Bool`. -/
theorem measurable_path3CoupleObs : Measurable path3CoupleObs :=
  measurable_of_finite path3CoupleObs
/-- `path3CoupleObs` is Hamming Lipschitz with heterogeneous weights `![1, 2, 1]`. -/
theorem isHammingLipschitz_path3CoupleObs :
    IsHammingLipschitz path3CoupleObs ![1, 2, 1] := by
  refine isHammingLipschitz_iff_nonneg_and_hasBoundedDifferences.mpr ⟨fun i ↦ by
    fin_cases i <;> norm_num, hasBoundedDifferences_iff.mpr fun i x x' hxx' ↦ ?_⟩
  fin_cases i
  · have h1 : x 1 = x' 1 := hxx' 1 (by decide); have h2 : x 2 = x' 2 := hxx' 2 (by decide)
    simp only [path3CoupleObs_apply, h1, h2]; cases x 0 <;> cases x' 0 <;> norm_num
  · have h0 : x 0 = x' 0 := hxx' 0 (by decide); have h2 : x 2 = x' 2 := hxx' 2 (by decide)
    simp only [path3CoupleObs_apply, h0, h2]; cases x 1 <;> cases x' 1 <;> norm_num
  · have h0 : x 0 = x' 0 := hxx' 0 (by decide); have h1 : x 1 = x' 1 := hxx' 1 (by decide)
    simp only [path3CoupleObs_apply, h0, h1]; cases x 2 <;> cases x' 2 <;> norm_num
/-- Exact forest variance proxy for `(pathGraph 3, ![1, 2, 1])`:
`min(1, 2, 1)^2 + (1 + 2)^2 + (2 + 1)^2 = 1 + 9 + 9 = 19`. -/
theorem forestVarianceProxy_path3_witness :
    forestVarianceProxy (pathGraph 3) ![1, 2, 1] = 19 := by
  classical
  have htree : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  rw [forestVarianceProxy_eq_tree htree ![1, 2, 1]]
  have hrange : Set.range (![1, 2, 1] : Fin 3 → ℝ) = {1, 2} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]; tauto
  have hmin : sInf (Set.range (![1, 2, 1] : Fin 3 → ℝ)) = 1 := by
    rw [hrange, csInf_pair]; norm_num
  have hedges : (pathGraph 3).edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
    ext e; induction e using Sym2.inductionOn with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]; fin_cases u <;> fin_cases v <;> simp
  rw [hmin, hedges, Finset.sum_pair (by decide)]; norm_num
/-- Non-vacuity theorem instantiating `tree_bounded_differences_inequality` on the nontrivial
tree-dependent model `(path3CoupleRV, path3CoupleObs)` over `pathGraph 3` with strictly positive
denominator `19`. -/
theorem path3CoupleObs_concentration_witness {t : ℝ} (ht : 0 < t) :
    fin2BoolUniformMeasure.real
        {ω | t ≤ path3CoupleObs (fun v ↦ path3CoupleRV v ω) -
          ∫ ω', path3CoupleObs (fun v ↦ path3CoupleRV v ω') ∂fin2BoolUniformMeasure} ≤
      Real.exp (-(2 * t ^ 2) / 19) := by
  classical
  have htree : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have _ := Fintype.ofFinite (pathGraph 3).ConnectedComponent
  have hbound := forest_bounded_differences_inequality_proxy htree.isAcyclic
    isStrongDependencyGraph_path3CoupleRV measurable_path3CoupleObs
    isHammingLipschitz_path3CoupleObs ht.le
  rwa [forestVarianceProxy_path3_witness] at hbound
end NonVacuityWitness
end Papers.arxiv_2110_05374
