module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, "Optimal Sampling
   Gaps for Adaptive Submodular Maximization", arXiv:2104.01750 (v5),
   https://arxiv.org/abs/2104.01750. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01750.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive Viral Marketing under the Independent Cascade Model (`pro:3`)

This module formalizes Section 5 (Application 3) and the Appendix proof of Proposition `pro:3` from
Tang and Yuan (`arXiv:2104.01750v5`):

1. **Independent Cascade model with full-adoption feedback**: `EdgeStatus`, `EdgeFeedback`,
   `LiveReachable`, `liveEdgePMF`, `icRealization`, `icPrior`, `reachedNodes`, and
   `viralMarketingUtility`, plus comparison lemmas against the literal display expression
   `viralMarketingLiteralEq11`.
2. **Policywise submodularity of adaptive viral marketing
   (`prop3_viralMarketing_isPolicywiseSubmodular`)**: under Independent Cascade edge activation and
   full-adoption feedback, `viralMarketingUtility` is policywise submodular with respect to
   `icPrior` and every hereditary independence family `(V, ℐ)`.

## Main declarations

* `Papers.arxiv_2104_01750.EdgeStatus`, `Papers.arxiv_2104_01750.EdgeFeedback`,
  `Papers.arxiv_2104_01750.LiveReachable`, `Papers.arxiv_2104_01750.liveEdgePMF`,
  `Papers.arxiv_2104_01750.icRealization`, `Papers.arxiv_2104_01750.icPrior`,
  `Papers.arxiv_2104_01750.reachedNodes`,
  `Papers.arxiv_2104_01750.viralMarketingUtility`
* `Papers.arxiv_2104_01750.viralMarketingLiteralEq11`,
  `Papers.arxiv_2104_01750.viralMarketingLiteralEq11_eq_of_disjoint`,
  `Papers.arxiv_2104_01750.viralMarketingLiteralEq11_ne_viralMarketingUtility_fin2`
* `Papers.arxiv_2104_01750.prop3_viralMarketing_isPolicywiseSubmodular`

## Source correspondence

* `online-nonmonotone.tex` (`arXiv:2104.01750v5`):
  * Section 5, Application 3:
    `EdgeStatus`, `EdgeFeedback`, `LiveReachable`, `liveEdgePMF`, `icRealization`, `icPrior`,
    `reachedNodes`, `viralMarketingUtility`, `viralMarketingLiteralEq11`,
    `prop3_viralMarketing_isPolicywiseSubmodular`.
  * Appendix, Proof of Proposition 3:
    `prop3_viralMarketing_isPolicywiseSubmodular`.

## Formalization Notes

* Display formula `\label{eq:11}` writes
  `|\{v \mid \exists u \in S, w \in V, \phi(u)((w, v)) = 1\}| + |S|`, omitting `v \notin S`; when
  a seed `v ∈ S` also has an incoming live edge from a node reachable from `S`, the display sum
  double-counts `v` (`viralMarketingLiteralEq11_ne_viralMarketingUtility_fin2`). The surrounding
  prose and all downstream computations use the reachability
  cardinality `viralMarketingUtility`.
-/

public section

namespace Papers.arxiv_2104_01750

open scoped BigOperators NNReal ENNReal
open AdaptiveSubmodular

/-! ### Independent Cascade model with full-adoption feedback -/

section IndependentCascadeModel

/-- Observed status of a directed edge under full-adoption feedback: blocked (`0`), live (`1`),
or unobserved (`?`). -/
inductive EdgeStatus : Type
  /-- The edge was observed to be blocked (`0`). -/
  | blocked : EdgeStatus
  /-- The edge was observed to be live (`1`). -/
  | live : EdgeStatus
  /-- The edge tail was not reached from the selected seed (`?`). -/
  | unknown : EdgeStatus
  deriving DecidableEq

/-- Finite type instance for `EdgeStatus`. -/
instance instFintypeEdgeStatus : Fintype EdgeStatus where
  elems := ⟨[EdgeStatus.blocked, EdgeStatus.live, EdgeStatus.unknown], by simp⟩
  complete x := by cases x <;> simp

/-- Observation alphabet `(V × V) → EdgeStatus` revealed when selecting a seed vertex. -/
abbrev EdgeFeedback (V : Type*) : Type _ := (V × V) → EdgeStatus

/-- Directed reachability from `u` to `v` via edges in `L : Finset (V × V)` (reflexive and
transitive, so every vertex reaches itself). -/
def LiveReachable {V : Type*} (L : Finset (V × V)) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y ↦ (x, y) ∈ L) u v

/-- Definitional formula for `LiveReachable`. -/
theorem liveReachable_def {V : Type*} (L : Finset (V × V)) (u v : V) :
    LiveReachable L u v = Relation.ReflTransGen (fun x y ↦ (x, y) ∈ L) u v := by
  unfold LiveReachable
  rfl

/-- Every vertex is live-reachable from itself. -/
@[simp]
theorem liveReachable_refl {V : Type*} (L : Finset (V × V)) (u : V) : LiveReachable L u u :=
  Relation.ReflTransGen.refl

/-- Extending a live-reachable path by one live edge `(w, v) ∈ L`. -/
theorem liveReachable_tail {V : Type*} {L : Finset (V × V)} {u w v : V}
    (huw : LiveReachable L u w) (hwv : (w, v) ∈ L) : LiveReachable L u v :=
  Relation.ReflTransGen.tail huw hwv

/-- Transitivity of live-edge reachability. -/
theorem liveReachable_trans {V : Type*} {L : Finset (V × V)} {u v w : V}
    (huv : LiveReachable L u v) (hvw : LiveReachable L v w) : LiveReachable L u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Monotonicity of `LiveReachable` with respect to live-edge inclusion `L₁ ⊆ L₂`. -/
theorem liveReachable_mono {V : Type*} {L₁ L₂ : Finset (V × V)} (hL : L₁ ⊆ L₂) {u v : V}
    (huv : LiveReachable L₁ u v) : LiveReachable L₂ u v := by
  rw [liveReachable_def] at huv
  induction huv with
  | refl => exact liveReachable_refl L₂ u
  | @tail _ _ _ hxy ih => exact liveReachable_tail ih (hL hxy)

private noncomputable def liveEdgeWeight {α : Type*} [DecidableEq α] (E : Finset α)
    (p : α → ℝ) (L : Finset α) : ℝ :=
  if L ⊆ E then (∏ e ∈ L, p e) * ∏ e ∈ E \ L, (1 - p e) else 0

private lemma liveEdgeWeight_nonneg {α : Type*} [DecidableEq α] {E : Finset α} {p : α → ℝ}
    (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1) (L : Finset α) :
    0 ≤ liveEdgeWeight E p L := by
  unfold liveEdgeWeight
  split_ifs with hL
  · exact mul_nonneg (Finset.prod_nonneg fun e he ↦ (hp e (hL he)).1)
      (Finset.prod_nonneg fun e he ↦ sub_nonneg.mpr (hp e (Finset.sdiff_subset he)).2)
  · exact le_rfl

private lemma sum_powerset_prod_mul_prod {α : Type*} [DecidableEq α] (E : Finset α)
    (f g : α → ℝ) :
    ∑ L ∈ E.powerset, (∏ e ∈ L, f e) * ∏ e ∈ E \ L, g e = ∏ e ∈ E, (f e + g e) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, ← Finset.sum_add_distrib, ← ih,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have haL : a ∉ L := fun h ↦ ha (Finset.mem_powerset.mp hL h)
    have haEL : a ∉ E \ L := fun h ↦ ha (Finset.mem_sdiff.mp h).1
    have hs1 : insert a E \ L = insert a (E \ L) := by
      ext x; by_cases hx : x = a <;> simp [hx, haL]
    have hs2 : insert a E \ insert a L = E \ L := by
      ext x; by_cases hx : x = a <;> simp [hx, ha]
    rw [hs1, hs2, Finset.prod_insert haEL, Finset.prod_insert haL]
    ring

private lemma sum_powerset_liveEdgeWeight_eq_one {α : Type*} [DecidableEq α] (E : Finset α)
    (p : α → ℝ) : ∑ L ∈ E.powerset, liveEdgeWeight E p L = 1 := by
  have hterm : ∀ L ∈ E.powerset,
      liveEdgeWeight E p L = (∏ e ∈ L, p e) * ∏ e ∈ E \ L, (1 - p e) := fun L hL ↦ by
    simp [liveEdgeWeight, Finset.mem_powerset.mp hL]
  rw [Finset.sum_congr rfl hterm, sum_powerset_prod_mul_prod]
  exact Finset.prod_eq_one fun e _ ↦ by ring

private lemma sum_liveEdgeWeight_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (p : α → ℝ) : ∑ L : Finset α, liveEdgeWeight E p L = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ E.powerset)]
  · exact sum_powerset_liveEdgeWeight_eq_one E p
  · intro L _ hL
    simp [liveEdgeWeight, show ¬ L ⊆ E from fun h ↦ hL (Finset.mem_powerset.mpr h)]

private lemma liveEdgeWeight_union_of_disjoint {α : Type*} [DecidableEq α] {E₁ E₂ : Finset α}
    (hdisj : Disjoint E₁ E₂) (p : α → ℝ) {L₁ L₂ : Finset α} (hL₁ : L₁ ⊆ E₁) (hL₂ : L₂ ⊆ E₂) :
    liveEdgeWeight (E₁ ∪ E₂) p (L₁ ∪ L₂) =
      liveEdgeWeight E₁ p L₁ * liveEdgeWeight E₂ p L₂ := by
  have hsub : L₁ ∪ L₂ ⊆ E₁ ∪ E₂ := Finset.union_subset_union hL₁ hL₂
  have hsdiff : (E₁ ∪ E₂) \ (L₁ ∪ L₂) = (E₁ \ L₁) ∪ (E₂ \ L₂) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1 | h2, hl⟩ <;> [exact Or.inl ⟨h1, fun h ↦ hl (Or.inl h)⟩;
        exact Or.inr ⟨h2, fun h ↦ hl (Or.inr h)⟩]
    · rintro (⟨h1, hl⟩ | ⟨h2, hl⟩)
      · exact ⟨Or.inl h1, fun h ↦ h.elim hl fun h' ↦ Finset.disjoint_left.mp hdisj h1 (hL₂ h')⟩
      · exact ⟨Or.inr h2, fun h ↦ h.elim (fun h' ↦ Finset.disjoint_right.mp hdisj h2 (hL₁ h')) hl⟩
  simp only [liveEdgeWeight, hsub, hL₁, hL₂, ↓reduceIte, hsdiff,
    Finset.prod_union (hdisj.mono hL₁ hL₂),
    Finset.prod_union (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset)]
  ring

private lemma sum_powerset_union_eq {α : Type*} [DecidableEq α] {E₁ E₂ : Finset α}
    (hdisj : Disjoint E₁ E₂) (F : Finset α → ℝ) :
    ∑ L ∈ (E₁ ∪ E₂).powerset, F L =
      ∑ L₁ ∈ E₁.powerset, ∑ L₂ ∈ E₂.powerset, F (L₁ ∪ L₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp hp1) (Finset.mem_powerset.mp hp2))
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h11, h12⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h21, h22⟩
    have h11' := Finset.mem_powerset.mp h11; have h12' := Finset.mem_powerset.mp h12
    have h21' := Finset.mem_powerset.mp h21; have h22' := Finset.mem_powerset.mp h22
    have heq1 : p₁.1 = p₂.1 := by
      have hd1 := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h12')
      have hd2 := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h22')
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h11',
        Finset.inter_eq_left.mpr h21', hd1, hd2] using congrArg (· ∩ E₁) heq
    have heq2 : p₁.2 = p₂.2 := by
      have hd1 := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h11')
      have hd2 := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h21')
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h12',
        Finset.inter_eq_left.mpr h22', hd1, hd2] using congrArg (· ∩ E₂) heq
    exact Prod.ext heq1 heq2
  · intro L hL
    refine ⟨(L ∩ E₁, L ∩ E₂), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
      Finset.inter_subset_right, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hL)]

private lemma sum_powerset_partition_filter {α : Type*} [DecidableEq α]
    {edges E_b E' E_a : Finset α} (hpart : E_b ∪ E' = edges) (hdisj : Disjoint E_b E')
    (hEa : E_a ⊆ E_b) (L₀ : Finset α) (p : α → ℝ) (F : Finset α → ℝ) :
    ∑ L ∈ edges.powerset,
        (if L ∩ E_a = L₀ ∩ E_a then liveEdgeWeight edges p L * F L else 0) =
      ∑ L_eb ∈ E_b.powerset,
        if L_eb ∩ E_a = L₀ ∩ E_a then
          liveEdgeWeight E_b p L_eb *
            ∑ L' ∈ E'.powerset, liveEdgeWeight E' p L' * F (L_eb ∪ L')
        else 0 := by
  rw [← hpart, sum_powerset_union_eq hdisj]
  refine Finset.sum_congr rfl fun L_eb hL_eb ↦ ?_
  have hL_eb_sub : L_eb ⊆ E_b := Finset.mem_powerset.mp hL_eb
  have hterm : ∀ L' ∈ E'.powerset,
      (if (L_eb ∪ L') ∩ E_a = L₀ ∩ E_a then
        liveEdgeWeight (E_b ∪ E') p (L_eb ∪ L') * F (L_eb ∪ L') else 0) =
      if L_eb ∩ E_a = L₀ ∩ E_a then
        liveEdgeWeight E_b p L_eb * (liveEdgeWeight E' p L' * F (L_eb ∪ L')) else 0 := by
    intro L' hL'
    have hL'_sub : L' ⊆ E' := Finset.mem_powerset.mp hL'
    have hd := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hL'_sub hEa)
    have hinter : (L_eb ∪ L') ∩ E_a = L_eb ∩ E_a := by
      rw [Finset.union_inter_distrib_right, hd, Finset.union_empty]
    rw [hinter, liveEdgeWeight_union_of_disjoint hdisj p hL_eb_sub hL'_sub]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases heq : L_eb ∩ E_a = L₀ ∩ E_a
  · simp [heq, ← Finset.mul_sum]
  · simp [heq]

private lemma sum_toReal_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (H : β → ℝ) :
    ∑ b : β, ((μ.map g) b).toReal * H b = ∑ a : α, (μ a).toReal * H (g a) := by
  classical
  have hmap : ∀ b : β, ((μ.map g) b).toReal = ∑ a : α, if b = g a then (μ a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
      by_cases h : b = g a <;> simp [h, μ.apply_ne_top a]]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> rfl
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ b : β, (if b = g a then (μ a).toReal else 0) * H b =
      if b = g a then (μ a).toReal * H b else 0 := fun b ↦ by split_ifs <;> ring
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Product Bernoulli distribution over live-edge subsets `L ⊆ edges`, where each directed edge
`e ∈ edges` is independently live with probability `edgeProb e ∈ [0, 1]`. -/
noncomputable def liveEdgePMF {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1) : PMF (Finset (V × V)) :=
  PMF.ofFintype (fun L ↦ ENNReal.ofReal (liveEdgeWeight edges edgeProb L)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun L _ ↦ liveEdgeWeight_nonneg hprob L),
      sum_liveEdgeWeight_eq_one, ENNReal.ofReal_one])

/-- Real probability mass assigned to a live-edge configuration `L` by `liveEdgePMF`. -/
@[simp]
theorem liveEdgePMF_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1) (L : Finset (V × V)) :
    (liveEdgePMF edges edgeProb hprob L).toReal =
      if L ⊆ edges then (∏ e ∈ L, edgeProb e) * ∏ e ∈ edges \ L, (1 - edgeProb e) else 0 := by
  unfold liveEdgePMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (liveEdgeWeight_nonneg hprob L)]
  rfl

private theorem liveEdgePMF_toReal_eq_weight {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1) (L : Finset (V × V)) :
    (liveEdgePMF edges edgeProb hprob L).toReal = liveEdgeWeight edges edgeProb L :=
  liveEdgePMF_toReal edges edgeProb hprob L

/-- Support characterization for `liveEdgePMF`: `L` has positive probability iff `L ⊆ edges`,
every edge in `L` has positive probability, and every edge in `edges \ L` has probability strictly
less than `1`. -/
theorem mem_support_liveEdgePMF_iff {V : Type*} [Fintype V] [DecidableEq V]
    {edges : Finset (V × V)} {edgeProb : V × V → ℝ}
    {hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1} {L : Finset (V × V)} :
    L ∈ (liveEdgePMF edges edgeProb hprob).support ↔
      L ⊆ edges ∧ (∀ e ∈ L, 0 < edgeProb e) ∧ (∀ e ∈ edges \ L, edgeProb e < 1) := by
  have hzero : L ∈ (liveEdgePMF edges edgeProb hprob).support ↔
      0 < (liveEdgePMF edges edgeProb hprob L).toReal := by
    rw [PMF.mem_support_iff, ENNReal.toReal_pos_iff]
    exact ⟨fun h ↦ ⟨pos_iff_ne_zero.mpr h,
      lt_top_iff_ne_top.mpr ((liveEdgePMF edges edgeProb hprob).apply_ne_top L)⟩,
      fun ⟨h, _⟩ ↦ ne_of_gt h⟩
  rw [hzero, liveEdgePMF_toReal]
  by_cases hL : L ⊆ edges
  · simp only [hL, ↓reduceIte, true_and]
    have hp1 : 0 ≤ ∏ e ∈ L, edgeProb e := Finset.prod_nonneg fun e he ↦ (hprob e (hL he)).1
    have hp2 : 0 ≤ ∏ e ∈ edges \ L, (1 - edgeProb e) :=
      Finset.prod_nonneg fun e he ↦ sub_nonneg.mpr (hprob e (Finset.sdiff_subset he)).2
    constructor
    · intro hpos
      have hpos1 : 0 < ∏ e ∈ L, edgeProb e := pos_of_mul_pos_left hpos hp2
      have hpos2 : 0 < ∏ e ∈ edges \ L, (1 - edgeProb e) := pos_of_mul_pos_right hpos hp1
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · refine lt_of_le_of_ne (hprob e (hL he)).1 fun h0 ↦ ?_
        rw [Finset.prod_eq_zero he h0.symm] at hpos1
        exact lt_irrefl 0 hpos1
      · refine lt_of_le_of_ne (hprob e (Finset.sdiff_subset he)).2 fun h1 ↦ ?_
        rw [Finset.prod_eq_zero he (by linarith)] at hpos2
        exact lt_irrefl 0 hpos2
    · rintro ⟨h1, h2⟩
      exact mul_pos (Finset.prod_pos h1) (Finset.prod_pos fun e he ↦ sub_pos.mpr (h2 e he))
  · simp [hL]

/-- Every live-edge configuration in the support of `liveEdgePMF` is a subset of `edges`. -/
theorem subset_of_mem_support_liveEdgePMF {V : Type*} [Fintype V] [DecidableEq V]
    {edges : Finset (V × V)} {edgeProb : V × V → ℝ}
    {hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1} {L : Finset (V × V)}
    (hL : L ∈ (liveEdgePMF edges edgeProb hprob).support) : L ⊆ edges :=
  (mem_support_liveEdgePMF_iff.mp hL).1

/-- Full-adoption feedback realization induced by a live-edge configuration `L` on edge set
`edges`: selecting seed `u` reveals `.live` for edges `(w, v) ∈ edges ∩ L` reachable from `u`
via `L`, `.blocked` for `(w, v) ∈ edges \ L` reachable from `u` via `L`, and `.unknown`
otherwise. -/
noncomputable def icRealization {V : Type*} [DecidableEq V] (edges : Finset (V × V))
    (L : Finset (V × V)) (u : V) : EdgeFeedback V := by
  classical
  exact fun e ↦
    if e ∈ edges ∧ LiveReachable L u e.1 then
      if e ∈ L then EdgeStatus.live else EdgeStatus.blocked
    else EdgeStatus.unknown

/-- Evaluation formula for `icRealization`. -/
theorem icRealization_apply {V : Type*} [DecidableEq V] (edges L : Finset (V × V)) (u : V)
    (e : V × V) :
    icRealization edges L u e =
      @ite _ (e ∈ edges ∧ LiveReachable L u e.1) (Classical.propDecidable _)
        (if e ∈ L then EdgeStatus.live else EdgeStatus.blocked) EdgeStatus.unknown := by
  unfold icRealization
  convert rfl

private lemma icRealization_apply_eq_live_iff {V : Type*} [DecidableEq V]
    (edges L : Finset (V × V)) (u : V) (e : V × V) :
    icRealization edges L u e = EdgeStatus.live ↔
      e ∈ edges ∧ LiveReachable L u e.1 ∧ e ∈ L := by
  classical
  rw [icRealization_apply]
  split_ifs <;> simp_all

/-- Prior distribution `p(φ)` over full-adoption Independent Cascade realizations induced by
pushing `liveEdgePMF` forward along `icRealization edges`. -/
noncomputable def icPrior {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1) : PMF (V → EdgeFeedback V) :=
  (liveEdgePMF edges edgeProb hprob).map (icRealization edges)

/-- Definitional formula for `icPrior`. -/
theorem icPrior_def {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1) :
    icPrior edges edgeProb hprob =
      (liveEdgePMF edges edgeProb hprob).map (icRealization edges) := by
  unfold icPrior
  rfl

/-- Support characterization for `icPrior`. -/
theorem mem_support_icPrior_iff {V : Type*} [Fintype V] [DecidableEq V]
    {edges : Finset (V × V)} {edgeProb : V × V → ℝ}
    {hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1} {φ : V → EdgeFeedback V} :
    φ ∈ (icPrior edges edgeProb hprob).support ↔
      ∃ L ∈ (liveEdgePMF edges edgeProb hprob).support, icRealization edges L = φ := by
  rw [icPrior_def, PMF.mem_support_map_iff]

/-- Set of individuals reached from at least one seed in `S` through live edges revealed in `φ`
(including `S` itself). -/
noncomputable def reachedNodes {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (φ : V → EdgeFeedback V) : Finset V := by
  classical
  exact S ∪ Finset.univ.filter (fun v ↦ ∃ u ∈ S, ∃ w : V, φ u (w, v) = EdgeStatus.live)

/-- Membership characterization for `reachedNodes`. -/
@[simp]
theorem mem_reachedNodes_iff {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {φ : V → EdgeFeedback V} {v : V} :
    v ∈ reachedNodes S φ ↔ v ∈ S ∨ ∃ u ∈ S, ∃ w : V, φ u (w, v) = EdgeStatus.live := by
  classical
  unfold reachedNodes
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

/-- No nodes are reached from the empty seed set `∅`. -/
@[simp]
theorem reachedNodes_empty {V : Type*} [Fintype V] [DecidableEq V] (φ : V → EdgeFeedback V) :
    reachedNodes (∅ : Finset V) φ = ∅ := by
  ext v
  simp

/-- Reachability distributes over unions of seed sets. -/
theorem reachedNodes_union {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V)
    (φ : V → EdgeFeedback V) :
    reachedNodes (A ∪ B) φ = reachedNodes A φ ∪ reachedNodes B φ := by
  ext v
  simp only [mem_reachedNodes_iff, Finset.mem_union]
  constructor
  · rintro ((hA | hB) | ⟨u, huA | huB, w, h⟩)
    · exact Or.inl (Or.inl hA)
    · exact Or.inr (Or.inl hB)
    · exact Or.inl (Or.inr ⟨u, huA, w, h⟩)
    · exact Or.inr (Or.inr ⟨u, huB, w, h⟩)
  · rintro ((hA | ⟨u, huA, w, h⟩) | (hB | ⟨u, huB, w, h⟩))
    · exact Or.inl (Or.inl hA)
    · exact Or.inr ⟨u, Or.inl huA, w, h⟩
    · exact Or.inl (Or.inr hB)
    · exact Or.inr ⟨u, Or.inr huB, w, h⟩

/-- For any live-edge subset `L ⊆ edges`, `reachedNodes S (icRealization edges L)` coincides with
the set of vertices reachable from `S` via `LiveReachable L`. -/
theorem mem_reachedNodes_icRealization_iff {V : Type*} [Fintype V] [DecidableEq V]
    {edges L : Finset (V × V)} (hL : L ⊆ edges) {S : Finset V} {v : V} :
    v ∈ reachedNodes S (icRealization edges L) ↔ ∃ u ∈ S, LiveReachable L u v := by
  rw [mem_reachedNodes_iff]
  constructor
  · rintro (hv | ⟨u, huS, w, hwv⟩)
    · exact ⟨v, hv, liveReachable_refl L v⟩
    · rw [icRealization_apply_eq_live_iff] at hwv
      exact ⟨u, huS, liveReachable_tail hwv.2.1 hwv.2.2⟩
  · rintro ⟨u, huS, huv⟩
    rw [liveReachable_def] at huv
    induction huv with
    | refl => exact Or.inl huS
    | @tail w y huw hwy _ =>
      exact Or.inr ⟨u, huS, w, (icRealization_apply_eq_live_iff edges L u (w, y)).mpr
        ⟨hL hwy, huw, hwy⟩⟩

/-- Adaptive viral marketing utility `f(S, φ)` (Section 6, Application 3): number of individuals
reached by at least one seed in `S` through live edges (including `S`). -/
noncomputable def viralMarketingUtility {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (φ : V → EdgeFeedback V) : ℝ :=
  ((reachedNodes S φ).card : ℝ)

/-- Definitional formula for `viralMarketingUtility`. -/
theorem viralMarketingUtility_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (φ : V → EdgeFeedback V) :
    viralMarketingUtility S φ = ((reachedNodes S φ).card : ℝ) := by
  unfold viralMarketingUtility
  rfl

/-- The viral marketing utility of the empty seed set is `0`. -/
@[simp]
theorem viralMarketingUtility_empty {V : Type*} [Fintype V] [DecidableEq V]
    (φ : V → EdgeFeedback V) : viralMarketingUtility (∅ : Finset V) φ = 0 := by
  simp [viralMarketingUtility_def]

/-- Viral marketing utility is nonnegative. -/
theorem viralMarketingUtility_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (φ : V → EdgeFeedback V) : 0 ≤ viralMarketingUtility S φ := by
  simp [viralMarketingUtility_def]

private lemma viralMarketingUtility_union_sub {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (φ : V → EdgeFeedback V) :
    viralMarketingUtility (A ∪ B) φ - viralMarketingUtility A φ =
      ((reachedNodes B φ \ reachedNodes A φ).card : ℝ) := by
  rw [viralMarketingUtility_def, viralMarketingUtility_def, reachedNodes_union]
  have huni : reachedNodes A φ ∪ reachedNodes B φ =
      (reachedNodes B φ \ reachedNodes A φ) ∪ reachedNodes A φ := by
    rw [Finset.union_comm, Finset.sdiff_union_self_eq_union]
  rw [huni, Finset.card_union_of_disjoint disjoint_sdiff_self_left, Nat.cast_add]
  ring

/-- Literal expression from display equation `\label{eq:11}` in the source paper, adding `|S|`
to the cardinality of vertices with an incoming live edge revealed from `S` without excluding `S`
from the first set. -/
noncomputable def viralMarketingLiteralEq11 {V : Type*} [Fintype V]
    (S : Finset V) (φ : V → EdgeFeedback V) : ℝ := by
  classical
  exact ((Finset.univ.filter
    (fun v ↦ ∃ u ∈ S, ∃ w : V, φ u (w, v) = EdgeStatus.live)).card : ℝ) + (S.card : ℝ)

/-- Whenever no seed `v ∈ S` has an incoming live edge revealed from `S`, the literal display
expression `viralMarketingLiteralEq11` equals `viralMarketingUtility`. -/
theorem viralMarketingLiteralEq11_eq_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {φ : V → EdgeFeedback V}
    (hdisj : ∀ v ∈ S, ¬ ∃ u ∈ S, ∃ w : V, φ u (w, v) = EdgeStatus.live) :
    viralMarketingLiteralEq11 S φ = viralMarketingUtility S φ := by
  classical
  unfold viralMarketingLiteralEq11
  rw [viralMarketingUtility_def]
  have hdisjF : Disjoint S (Finset.univ.filter
      (fun v ↦ ∃ u ∈ S, ∃ w : V, φ u (w, v) = EdgeStatus.live)) :=
    Finset.disjoint_left.mpr fun v hv hfv ↦ hdisj v hv (Finset.mem_filter.mp hfv).2
  have hcard : (reachedNodes S φ).card = S.card + (Finset.univ.filter
      (fun v ↦ ∃ u ∈ S, ∃ w : V, φ u (w, v) = EdgeStatus.live)).card := by
    unfold reachedNodes
    convert Finset.card_union_of_disjoint hdisjF
  rw [hcard, Nat.cast_add]
  ring

/-- On `Fin 2` with a deterministic live edge `(0, 1)` and seed set `{0, 1}`, the literal display
expression `viralMarketingLiteralEq11` double-counts vertex `1` (`3`), whereas the reachability
utility `viralMarketingUtility` returns `2`. -/
theorem viralMarketingLiteralEq11_ne_viralMarketingUtility_fin2 :
    let edges : Finset (Fin 2 × Fin 2) := {(0, 1)}
    let φ := icRealization edges edges
    viralMarketingLiteralEq11 ({0, 1} : Finset (Fin 2)) φ = 3 ∧
      viralMarketingUtility ({0, 1} : Finset (Fin 2)) φ = 2 := by
  classical
  intro edges φ
  have hreach : reachedNodes ({0, 1} : Finset (Fin 2)) φ = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    rw [mem_reachedNodes_icRealization_iff Finset.Subset.rfl]
    match v with
    | ⟨0, _⟩ => exact ⟨0, by simp, liveReachable_refl _ _⟩
    | ⟨1, _⟩ => exact ⟨1, by simp, liveReachable_refl _ _⟩
  have hin : Finset.univ.filter (fun v : Fin 2 ↦
      ∃ u ∈ ({0, 1} : Finset (Fin 2)), ∃ w : Fin 2, φ u (w, v) = EdgeStatus.live) = {1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, w, h⟩
      rw [icRealization_apply_eq_live_iff] at h
      have hm : (w, v) ∈ edges := h.1
      simp only [edges, Finset.mem_singleton, Prod.mk.injEq] at hm
      exact hm.2
    · rintro rfl
      refine ⟨0, by simp, 0, ?_⟩
      rw [icRealization_apply_eq_live_iff]
      exact ⟨Finset.mem_singleton_self _, liveReachable_refl _ _, Finset.mem_singleton_self _⟩
  have h11 : viralMarketingLiteralEq11 ({0, 1} : Finset (Fin 2)) φ = 3 := by
    unfold viralMarketingLiteralEq11
    have hcard : ({v : Fin 2 | ∃ u ∈ ({0, 1} : Finset (Fin 2)), ∃ w : Fin 2,
        φ u (w, v) = EdgeStatus.live} : Finset (Fin 2)).card = 1 := by
      have heq : ({v : Fin 2 | ∃ u ∈ ({0, 1} : Finset (Fin 2)), ∃ w : Fin 2,
          φ u (w, v) = EdgeStatus.live} : Finset (Fin 2)) = {1} := by convert hin
      rw [heq, Finset.card_singleton]
    have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    have hsum : (({v : Fin 2 | ∃ u ∈ ({0, 1} : Finset (Fin 2)), ∃ w : Fin 2,
        φ u (w, v) = EdgeStatus.live} : Finset (Fin 2)).card : ℝ) +
        (({0, 1} : Finset (Fin 2)).card : ℝ) = 3 := by
      rw [hcard, hcard01]; norm_num
    convert hsum
  have hut : viralMarketingUtility ({0, 1} : Finset (Fin 2)) φ = 2 := by
    rw [viralMarketingUtility_def, hreach, Finset.card_univ, Fintype.card_fin]
    norm_num
  exact ⟨h11, hut⟩

end IndependentCascadeModel

/-! ### Proposition `pro:3`: Policywise submodularity of adaptive viral marketing -/

section Proposition3

private lemma liveReachable_icRealization_eq {V : Type*} [DecidableEq V]
    {edges L₀ L : Finset (V × V)} (hL₀ : L₀ ⊆ edges)
    {u : V} (heq : icRealization edges L u = icRealization edges L₀ u) {w : V} :
    LiveReachable L₀ u w → LiveReachable L u w := by
  intro hreach
  rw [liveReachable_def] at hreach
  induction hreach with
  | refl => exact liveReachable_refl L u
  | @tail x y hux hxy ih =>
    have hlive : icRealization edges L u (x, y) = EdgeStatus.live :=
      heq ▸ (icRealization_apply_eq_live_iff edges L₀ u (x, y)).mpr ⟨hL₀ hxy, hux, hxy⟩
    rw [icRealization_apply_eq_live_iff] at hlive
    exact liveReachable_tail ih hlive.2.2

private lemma consistentWith_icRealization_iff {V : Type*} [Fintype V] [DecidableEq V]
    {edges L₀ : Finset (V × V)} (hL₀ : L₀ ⊆ edges)
    {ψ : PartialRealization V (EdgeFeedback V)}
    (hcons₀ : ψ.ConsistentWith (icRealization edges L₀))
    {L : Finset (V × V)} (hL : L ⊆ edges) :
    ψ.ConsistentWith (icRealization edges L) ↔
      L ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀)) =
        L₀ ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀)) := by
  let V₀ := reachedNodes ψ.dom (icRealization edges L₀)
  let E₀ := edges.filter (fun e ↦ e.1 ∈ V₀)
  constructor
  · intro hcons
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter]
    refine and_congr_left fun ⟨he_edges, he1_V₀⟩ ↦ ?_
    obtain ⟨u, hu_dom, hreach₀⟩ := (mem_reachedNodes_icRealization_iff hL₀).mp he1_V₀
    have heq : icRealization edges L u = icRealization edges L₀ u :=
      (hcons ⟨u, hu_dom⟩).symm.trans (hcons₀ ⟨u, hu_dom⟩)
    have hreach := liveReachable_icRealization_eq hL₀ heq hreach₀
    have hlive_iff : icRealization edges L u e = EdgeStatus.live ↔
        icRealization edges L₀ u e = EdgeStatus.live := by rw [heq]
    rw [icRealization_apply_eq_live_iff, icRealization_apply_eq_live_iff] at hlive_iff
    simpa [he_edges, hreach, hreach₀] using hlive_iff
  · intro hEq x
    have hreach_iff : ∀ u ∈ ψ.dom, ∀ w : V, LiveReachable L u w ↔ LiveReachable L₀ u w := by
      intro u hu w
      constructor
      · intro hreach
        rw [liveReachable_def] at hreach
        induction hreach with
        | refl => exact liveReachable_refl L₀ u
        | @tail a b _ hab ih =>
          have ha_V₀ : a ∈ V₀ := (mem_reachedNodes_icRealization_iff hL₀).mpr ⟨u, hu, ih⟩
          have hab_int : (a, b) ∈ L ∩ E₀ :=
            Finset.mem_inter.mpr ⟨hab, Finset.mem_filter.mpr ⟨hL hab, ha_V₀⟩⟩
          exact liveReachable_tail ih (Finset.mem_inter.mp (hEq ▸ hab_int)).1
      · intro hreach
        rw [liveReachable_def] at hreach
        induction hreach with
        | refl => exact liveReachable_refl L u
        | @tail a b hua hab ih =>
          have ha_V₀ : a ∈ V₀ := (mem_reachedNodes_icRealization_iff hL₀).mpr ⟨u, hu, hua⟩
          have hab_int : (a, b) ∈ L₀ ∩ E₀ :=
            Finset.mem_inter.mpr ⟨hab, Finset.mem_filter.mpr ⟨hL₀ hab, ha_V₀⟩⟩
          exact liveReachable_tail ih (Finset.mem_inter.mp (hEq.symm ▸ hab_int)).1
    rw [hcons₀ x]
    funext e
    classical
    rw [icRealization_apply, icRealization_apply]
    have hr := hreach_iff x.1 x.2 e.1
    by_cases he : e ∈ edges ∧ LiveReachable L₀ x.1 e.1
    · have heL : e ∈ edges ∧ LiveReachable L x.1 e.1 := ⟨he.1, hr.mpr he.2⟩
      have he_E₀ : e ∈ E₀ :=
        Finset.mem_filter.mpr ⟨he.1, (mem_reachedNodes_icRealization_iff hL₀).mpr ⟨x.1, x.2, he.2⟩⟩
      have he_iff : e ∈ L ↔ e ∈ L₀ :=
        ⟨fun hl ↦ (Finset.mem_inter.mp (hEq ▸ Finset.mem_inter.mpr ⟨hl, he_E₀⟩)).1,
         fun hl₀ ↦ (Finset.mem_inter.mp (hEq.symm ▸ Finset.mem_inter.mpr ⟨hl₀, he_E₀⟩)).1⟩
      simp [he, heL, he_iff]
    · simp [he, show ¬ (e ∈ edges ∧ LiveReachable L x.1 e.1) from fun h ↦ he ⟨h.1, hr.mp h.2⟩]

private lemma reachedNodes_dom_eq_of_consistentWith {V : Type*} [Fintype V] [DecidableEq V]
    {edges L₀ L : Finset (V × V)} {ψ : PartialRealization V (EdgeFeedback V)}
    (h0 : ψ.ConsistentWith (icRealization edges L₀))
    (hL : ψ.ConsistentWith (icRealization edges L)) :
    reachedNodes ψ.dom (icRealization edges L) = reachedNodes ψ.dom (icRealization edges L₀) := by
  ext v
  simp only [mem_reachedNodes_iff]
  refine or_congr_right (exists_congr fun u ↦ and_congr_right fun hu ↦ ?_)
  simp [(hL ⟨u, hu⟩).symm.trans (h0 ⟨u, hu⟩)]

private noncomputable def simOutcome {V : Type*} [DecidableEq V]
    (edges E_b L_in E' : Finset (V × V)) (u : V) (o : EdgeFeedback V) : EdgeFeedback V := by
  classical
  let L_obs : Finset (V × V) := L_in ∪ E'.filter (fun e ↦ o e = EdgeStatus.live)
  exact fun e ↦
    if e ∈ edges ∧ LiveReachable L_obs u e.1 then
      if e ∈ E_b then (if e ∈ L_in then EdgeStatus.live else EdgeStatus.blocked)
      else o e
    else EdgeStatus.unknown

private lemma simOutcome_icRealization {V : Type*} [DecidableEq V]
    {edges E_b L_in E' : Finset (V × V)} {V_b : Finset V}
    (hE' : E' = edges \ E_b)
    (hEb_eq : E_b = edges.filter (fun e ↦ e.1 ∈ V_b))
    (hLin_sub : L_in ⊆ E_b)
    (hclosed : ∀ x y : V, (x, y) ∈ L_in → y ∈ V_b)
    {L : Finset (V × V)} (hL : L ⊆ edges) (u : V) :
    simOutcome edges E_b L_in E' u (icRealization edges L u) =
      icRealization edges (L_in ∪ (L ∩ E')) u := by
  classical
  let o := icRealization edges L u
  let L_obs : Finset (V × V) := L_in ∪ E'.filter (fun e ↦ o e = EdgeStatus.live)
  let L' : Finset (V × V) := L ∩ E'
  have hObs_sub : L_obs ⊆ L_in ∪ L' := by
    intro e he
    rcases Finset.mem_union.mp he with h_in | h_f
    · exact Finset.mem_union_left _ h_in
    · rcases Finset.mem_filter.mp h_f with ⟨heE', hoe⟩
      exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨((icRealization_apply_eq_live_iff edges L u e).mp hoe).2.2, heE'⟩)
  have hReach : ∀ w : V, LiveReachable (L_in ∪ L') u w →
      LiveReachable L_obs u w ∧ (w ∉ V_b → LiveReachable L u w) := by
    intro w hreach
    rw [liveReachable_def] at hreach
    induction hreach with
    | refl => exact ⟨liveReachable_refl _ _, fun _ ↦ liveReachable_refl _ _⟩
    | @tail x y _ hxy ih =>
      rcases Finset.mem_union.mp hxy with h_in | h_L'
      · exact ⟨liveReachable_tail ih.1 (Finset.mem_union_left _ h_in),
          fun hy ↦ False.elim (hy (hclosed x y h_in))⟩
      · rcases Finset.mem_inter.mp h_L' with ⟨hxyL, hxyE'⟩
        have hxy_edges := hL hxyL
        have hxy_not_Eb := (Finset.mem_sdiff.mp (hE' ▸ hxyE')).2
        have hx_not_Vb : x ∉ V_b := fun hx ↦
          hxy_not_Eb (hEb_eq ▸ Finset.mem_filter.mpr ⟨hxy_edges, hx⟩)
        have hLux := ih.2 hx_not_Vb
        have ho : o (x, y) = EdgeStatus.live :=
          (icRealization_apply_eq_live_iff edges L u (x, y)).mpr ⟨hxy_edges, hLux, hxyL⟩
        exact ⟨liveReachable_tail ih.1 (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hxyE', ho⟩)), fun _ ↦ liveReachable_tail hLux hxyL⟩
  funext e
  change (if e ∈ edges ∧ LiveReachable L_obs u e.1 then
      if e ∈ E_b then (if e ∈ L_in then EdgeStatus.live else EdgeStatus.blocked)
      else o e
    else EdgeStatus.unknown) = icRealization edges (L_in ∪ L') u e
  rw [icRealization_apply]
  have hreach_iff : LiveReachable L_obs u e.1 ↔ LiveReachable (L_in ∪ L') u e.1 :=
    ⟨fun h ↦ liveReachable_mono hObs_sub h, fun h ↦ (hReach e.1 h).1⟩
  by_cases he : e ∈ edges ∧ LiveReachable (L_in ∪ L') u e.1
  · have he_obs : e ∈ edges ∧ LiveReachable L_obs u e.1 := ⟨he.1, hreach_iff.mpr he.2⟩
    simp only [he, he_obs]
    by_cases heEb : e ∈ E_b
    · have he_not_E' : e ∉ E' := fun h ↦ (Finset.mem_sdiff.mp (hE' ▸ h)).2 heEb
      simp [heEb, L', he_not_E']
    · have he1_not_Vb : e.1 ∉ V_b := fun hx ↦
        heEb (hEb_eq ▸ Finset.mem_filter.mpr ⟨he.1, hx⟩)
      have heE' : e ∈ E' := hE' ▸ Finset.mem_sdiff.mpr ⟨he.1, heEb⟩
      have he_not_Lin : e ∉ L_in := fun h ↦ heEb (hLin_sub h)
      have hLu := (hReach e.1 he.2).2 he1_not_Vb
      have ho_val : o e = if e ∈ L then EdgeStatus.live else EdgeStatus.blocked := by
        change icRealization edges L u e = _
        rw [icRealization_apply]
        simp [he.1, hLu]
      simp [heEb, ho_val, he_not_Lin, L', heE']
  · have hnot_obs : ¬ (e ∈ edges ∧ LiveReachable L_obs u e.1) := fun h ↦
      he ⟨h.1, hreach_iff.mp h.2⟩
    simp [he, hnot_obs]

private def translateTree {V O : Type*} (sim : V → O → O) : DetTree V O → DetTree V O
  | .done => .done
  | .pick u next => .pick u (fun o ↦ translateTree sim (next (sim u o)))

private lemma translateTree_isReduced_aux {V O : Type*} (sim : V → O → O) (t : DetTree V O) :
    ∀ ψ₁ ψ₂ : PartialRealization V O,
      ψ₁.dom = ψ₂.dom → t.IsReduced ψ₁ → (translateTree sim t).IsReduced ψ₂ := by
  induction t with
  | done => exact fun _ _ _ _ ↦ trivial
  | pick u next ih =>
    intro ψ₁ ψ₂ hdom hred
    rcases DetTree.isReduced_pick_iff.mp hred with ⟨hu, hnext⟩
    refine DetTree.isReduced_pick_iff.mpr ⟨hdom ▸ hu, fun o ↦ ?_⟩
    have hdom' : (ψ₁.extend u (sim u o)).dom = (ψ₂.extend u o).dom := by
      classical
      ext x
      simp only [PartialRealization.mem_dom_extend_iff, hdom]
    exact ih (sim u o) (ψ₁.extend u (sim u o)) (ψ₂.extend u o) hdom' (hnext (sim u o))

private lemma translateTree_isReduced {V O : Type*} (sim : V → O → O) {t : DetTree V O}
    (ht : t.IsReduced ⊥) : (translateTree sim t).IsReduced ⊥ :=
  translateTree_isReduced_aux sim t ⊥ ⊥ rfl ht

private lemma selectedSet_translateTree {V O : Type*} (sim : V → O → O) (t : DetTree V O)
    (φ : V → O) :
    (translateTree sim t).selectedSet φ = t.selectedSet (fun u ↦ sim u (φ u)) := by
  classical
  induction t with
  | done => rfl
  | pick u next ih =>
    simp only [translateTree, DetTree.selectedSet_pick]
    rw [ih]

private lemma liveReachable_subset_of_notMem_Vb {V : Type*} [DecidableEq V]
    {edges E_b L_in E' : Finset (V × V)} {V_b : Finset V}
    (hE' : E' = edges \ E_b)
    (hEb_eq : E_b = edges.filter (fun e ↦ e.1 ∈ V_b))
    (hclosed : ∀ x y : V, (x, y) ∈ L_in → y ∈ V_b)
    {L' : Finset (V × V)} (hL' : L' ⊆ E') {u v : V}
    (huv : LiveReachable (L_in ∪ L') u v) (hv : v ∉ V_b) :
    LiveReachable L' u v := by
  revert hv
  rw [liveReachable_def] at huv
  induction huv with
  | refl => exact fun _ ↦ liveReachable_refl _ _
  | @tail x y _ hxy ih =>
    intro hy
    rcases Finset.mem_union.mp hxy with h_in | h_L'
    · exact False.elim (hy (hclosed x y h_in))
    · rcases Finset.mem_sdiff.mp (hE' ▸ hL' h_L') with ⟨hxy_edges, hxy_not_Eb⟩
      have hx_not_Vb : x ∉ V_b := fun hx ↦
        hxy_not_Eb (hEb_eq ▸ Finset.mem_filter.mpr ⟨hxy_edges, hx⟩)
      exact liveReachable_tail (ih hx_not_Vb) h_L'

private lemma sum_icPrior_ite_mul {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1)
    {L₀ : Finset (V × V)} (hL₀ : L₀ ⊆ edges)
    {ψ : PartialRealization V (EdgeFeedback V)}
    (hcons₀ : ψ.ConsistentWith (icRealization edges L₀))
    (F : (V → EdgeFeedback V) → ℝ) :
    (∑ φ : V → EdgeFeedback V,
        if ψ.ConsistentWith φ then (icPrior edges edgeProb hprob φ).toReal * F φ else 0) =
      ∑ L ∈ edges.powerset,
        if L ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀)) =
            L₀ ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀))
        then liveEdgeWeight edges edgeProb L * F (icRealization edges L)
        else 0 := by
  classical
  have hind : (∑ φ : V → EdgeFeedback V,
      if ψ.ConsistentWith φ then (icPrior edges edgeProb hprob φ).toReal * F φ else 0) =
      ∑ φ : V → EdgeFeedback V, (icPrior edges edgeProb hprob φ).toReal *
        (if ψ.ConsistentWith φ then F φ else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hind, icPrior_def, sum_toReal_map_mul,
    ← Finset.sum_subset (Finset.subset_univ edges.powerset)]
  · refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hL_sub : L ⊆ edges := Finset.mem_powerset.mp hL
    rw [liveEdgePMF_toReal_eq_weight]
    have hiff := consistentWith_icRealization_iff hL₀ hcons₀ hL_sub
    by_cases h2 :
        L ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀)) =
          L₀ ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀))
    · simp only [h2, hiff.mpr h2, ↓reduceIte]
    · simp only [h2, mt hiff.mp h2, ↓reduceIte, mul_zero]
  · intro L _ hL
    have hnot : ¬ L ⊆ edges := fun h ↦ hL (Finset.mem_powerset.mpr h)
    rw [liveEdgePMF_toReal_eq_weight]
    simp [liveEdgeWeight, hnot]

private lemma probConsistent_icPrior_eq {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1)
    {L₀ : Finset (V × V)} (hL₀ : L₀ ⊆ edges)
    {ψ : PartialRealization V (EdgeFeedback V)}
    (hcons₀ : ψ.ConsistentWith (icRealization edges L₀)) :
    probConsistent (icPrior edges edgeProb hprob) ψ =
      ∑ L ∈ edges.powerset,
        if L ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀)) =
            L₀ ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀))
        then liveEdgeWeight edges edgeProb L else 0 := by
  rw [probConsistent_def]
  simpa only [mul_one] using sum_icPrior_ite_mul edges edgeProb hprob hL₀ hcons₀ (fun _ ↦ 1)

private lemma probConsistent_mul_condPolicyMarginal_icPrior_ofDet {V : Type*} [Fintype V]
    [DecidableEq V] (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1)
    {L₀ : Finset (V × V)} (hL₀ : L₀ ⊆ edges)
    {ψ : PartialRealization V (EdgeFeedback V)}
    (hcons₀ : ψ.ConsistentWith (icRealization edges L₀))
    (d : DetPolicy V (EdgeFeedback V)) :
    probConsistent (icPrior edges edgeProb hprob) ψ *
        condPolicyMarginal viralMarketingUtility (icPrior edges edgeProb hprob)
          (AdaptivePolicy.ofDet d) ψ =
      ∑ L ∈ edges.powerset,
        if L ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀)) =
            L₀ ∩ edges.filter (fun e ↦ e.1 ∈ reachedNodes ψ.dom (icRealization edges L₀))
        then liveEdgeWeight edges edgeProb L *
          ((reachedNodes (d.selectedSet (icRealization edges L)) (icRealization edges L) \
            reachedNodes ψ.dom (icRealization edges L₀)).card : ℝ)
        else 0 := by
  classical
  let p := icPrior edges edgeProb hprob
  let inner : DetPolicy V (EdgeFeedback V) → ℝ := fun d' ↦
    ∑ φ : V → EdgeFeedback V, if ψ.ConsistentWith φ then
      (p φ).toReal * (viralMarketingUtility (ψ.dom ∪ d'.selectedSet φ) φ -
        viralMarketingUtility ψ.dom φ) else 0
  rw [probConsistent_mul_condPolicyMarginal]
  have hlaw : (∑ d' : DetPolicy V (EdgeFeedback V),
      ((AdaptivePolicy.ofDet d).law d').toReal * inner d') = inner d := by
    have hterm : ∀ d' : DetPolicy V (EdgeFeedback V),
        ((AdaptivePolicy.ofDet d).law d').toReal * inner d' =
          if d' = d then inner d else 0 := by
      intro d'
      by_cases hd : d' = d
      · subst hd; simp
      · simp [AdaptivePolicy.law_ofDet, PMF.pure_apply, hd]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hlaw]
  dsimp only [inner, p]
  rw [sum_icPrior_ite_mul edges edgeProb hprob hL₀ hcons₀]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hiff := consistentWith_icRealization_iff hL₀ hcons₀ (Finset.mem_powerset.mp hL)
  split_ifs with heq
  · rw [viralMarketingUtility_union_sub,
      reachedNodes_dom_eq_of_consistentWith hcons₀ (hiff.mpr heq)]
  · rfl

/-- **Proposition `pro:3`**: Under Independent Cascade edge activation and full-adoption feedback,
the adaptive viral marketing utility `viralMarketingUtility` is policywise submodular with respect
to `icPrior edges edgeProb hprob` and every hereditary independence family `(V, ℐ)`. -/
theorem prop3_viralMarketing_isPolicywiseSubmodular {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (edgeProb : V × V → ℝ)
    (hprob : ∀ e ∈ edges, 0 ≤ edgeProb e ∧ edgeProb e ≤ 1)
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ) :
    IsPolicywiseSubmodular viralMarketingUtility (icPrior edges edgeProb hprob) ℐ := by
  intro ψa ψb hle hdom hψb R _hdisj
  let p := icPrior edges edgeProb hprob
  let f : Finset V → (V → EdgeFeedback V) → ℝ := viralMarketingUtility
  let ℱ' := restrictIndep ℐ R ψb.dom
  have hℱ' : ∅ ∈ ℱ' := (restrictIndep_isHereditaryFamily hℐ hdom).empty_mem
  obtain ⟨φ_b, hφb_supp, hcons_b⟩ := probConsistent_pos_iff.mp hψb
  obtain ⟨L_b, hLb_supp, rfl⟩ := mem_support_icPrior_iff.mp hφb_supp
  have hLb_sub : L_b ⊆ edges := subset_of_mem_support_liveEdgePMF hLb_supp
  have hcons_a : ψa.ConsistentWith (icRealization edges L_b) := hcons_b.of_le hle
  let V_b : Finset V := reachedNodes ψb.dom (icRealization edges L_b)
  let E_b : Finset (V × V) := edges.filter (fun e ↦ e.1 ∈ V_b)
  let E' : Finset (V × V) := edges \ E_b
  let L_in : Finset (V × V) := L_b ∩ E_b
  let V_a : Finset V := reachedNodes ψa.dom (icRealization edges L_b)
  let E_a : Finset (V × V) := edges.filter (fun e ↦ e.1 ∈ V_a)
  have hEb_sub : E_b ⊆ edges := Finset.filter_subset _ _
  have hpart : E_b ∪ E' = edges := Finset.union_sdiff_of_subset hEb_sub
  have hdisjE : Disjoint E_b E' := disjoint_sdiff_self_right
  have hLin_sub : L_in ⊆ E_b := Finset.inter_subset_right
  have hVa_sub_Vb : V_a ⊆ V_b := by
    intro v hv
    rw [mem_reachedNodes_icRealization_iff hLb_sub] at hv ⊢
    rcases hv with ⟨u, hu, hreach⟩
    exact ⟨u, PartialRealization.dom_mono hle hu, hreach⟩
  have hEa_sub_Eb : E_a ⊆ E_b := fun e he ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hVa_sub_Vb (Finset.mem_filter.mp he).2⟩
  have hclosed : ∀ x y : V, (x, y) ∈ L_in → y ∈ V_b := by
    intro x y hxy
    rcases Finset.mem_inter.mp hxy with ⟨hxy_Lb, hxy_Eb⟩
    obtain ⟨u, hu, hux⟩ := (mem_reachedNodes_icRealization_iff hLb_sub).mp
      (Finset.mem_filter.mp hxy_Eb).2
    exact (mem_reachedNodes_icRealization_iff hLb_sub).mpr ⟨u, hu, liveReachable_tail hux hxy_Lb⟩
  have hprob_sum_E' := sum_powerset_liveEdgeWeight_eq_one E' edgeProb
  have hprob_b_eq : probConsistent p ψb = liveEdgeWeight E_b edgeProb L_in := by
    rw [probConsistent_icPrior_eq edges edgeProb hprob hLb_sub hcons_b]
    have hsim := sum_powerset_partition_filter hpart hdisjE Finset.Subset.rfl L_b edgeProb
      (fun _ ↦ 1)
    simp only [mul_one, hprob_sum_E'] at hsim
    rw [hsim]
    have hterm : ∀ L_eb ∈ E_b.powerset,
        (if L_eb ∩ E_b = L_b ∩ E_b then liveEdgeWeight E_b edgeProb L_eb else 0) =
          if L_eb = L_in then liveEdgeWeight E_b edgeProb L_in else 0 := by
      intro L_eb hL_eb
      rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hL_eb)]
      split_ifs with heq <;> [rw [heq]; rfl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hLin_sub]
  have hLin_pos : 0 < liveEdgeWeight E_b edgeProb L_in := hprob_b_eq ▸ hψb
  let d_star : DetPolicy V (EdgeFeedback V) := optCondDetPolicy ℱ' f p ψb
  let sim := simOutcome edges E_b L_in E'
  let d_sim : DetPolicy V (EdgeFeedback V) :=
    ⟨translateTree sim d_star.tree, translateTree_isReduced sim d_star.reduced⟩
  have hd_star_feas : ∀ φ ∈ p.support, d_star.selectedSet φ ∈ ℱ' := fun φ hφ ↦
    optCondPolicy_isFeasible hℱ' f p ψb d_star
      (by rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure]; exact rfl) φ hφ
  have hd_sim_feas : (AdaptivePolicy.ofDet d_sim).IsFeasiblePolicy ℱ' p := by
    intro d' hd' φ hφ
    rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd'
    subst hd'
    obtain ⟨L, hL_supp, rfl⟩ := mem_support_icPrior_iff.mp hφ
    have hL_sub := subset_of_mem_support_liveEdgePMF hL_supp
    have hsim_eq : d_sim.selectedSet (icRealization edges L) =
        d_star.selectedSet (icRealization edges (L_in ∪ (L ∩ E'))) := by
      simp only [d_sim, DetPolicy.selectedSet_def, selectedSet_translateTree]
      congr 1; funext u
      exact simOutcome_icRealization rfl rfl hLin_sub hclosed hL_sub u
    rw [hsim_eq]
    have hmem_supp : L_in ∪ (L ∩ E') ∈ (liveEdgePMF edges edgeProb hprob).support := by
      rw [mem_support_liveEdgePMF_iff]
      have hLb_m := mem_support_liveEdgePMF_iff.mp hLb_supp
      have hL_m := mem_support_liveEdgePMF_iff.mp hL_supp
      refine ⟨Finset.union_subset (hLin_sub.trans hEb_sub)
        (Finset.inter_subset_left.trans hL_sub), ?_, ?_⟩
      · rintro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact hLb_m.2.1 e (Finset.mem_inter.mp h1).1
        · exact hL_m.2.1 e (Finset.mem_inter.mp h2).1
      · intro e he
        rcases Finset.mem_sdiff.mp he with ⟨he_edges, he_not⟩
        by_cases heEb : e ∈ E_b
        · exact hLb_m.2.2 e (Finset.mem_sdiff.mpr ⟨he_edges, fun h ↦
            he_not (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, heEb⟩))⟩)
        · exact hL_m.2.2 e (Finset.mem_sdiff.mpr ⟨he_edges, fun h ↦
            he_not (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨h, Finset.mem_sdiff.mpr ⟨he_edges, heEb⟩⟩))⟩)
    exact hd_star_feas _ (mem_support_icPrior_iff.mpr ⟨L_in ∪ (L ∩ E'), hmem_supp, rfl⟩)
  let gainB : Finset (V × V) → ℝ := fun L' ↦
    ((reachedNodes (d_star.selectedSet (icRealization edges (L_in ∪ L')))
      (icRealization edges (L_in ∪ L')) \ V_b).card : ℝ)
  have hmarg_b : condPolicyMarginal f p (optCondPolicy ℱ' f p ψb) ψb =
      ∑ L' ∈ E'.powerset, liveEdgeWeight E' edgeProb L' * gainB L' := by
    rw [optCondPolicy_def]
    change condPolicyMarginal f p (AdaptivePolicy.ofDet d_star) ψb = _
    have hmul := probConsistent_mul_condPolicyMarginal_icPrior_ofDet
      edges edgeProb hprob hLb_sub hcons_b d_star
    have hsim := sum_powerset_partition_filter hpart hdisjE Finset.Subset.rfl L_b edgeProb
      (fun L ↦ ((reachedNodes (d_star.selectedSet (icRealization edges L))
        (icRealization edges L) \ V_b).card : ℝ))
    have hsum_eq : probConsistent p ψb *
        condPolicyMarginal f p (AdaptivePolicy.ofDet d_star) ψb =
        liveEdgeWeight E_b edgeProb L_in *
          ∑ L' ∈ E'.powerset, liveEdgeWeight E' edgeProb L' * gainB L' := by
      rw [hmul, hsim]
      have hterm : ∀ L_eb ∈ E_b.powerset,
          (if L_eb ∩ E_b = L_b ∩ E_b then
            liveEdgeWeight E_b edgeProb L_eb * ∑ L' ∈ E'.powerset,
              liveEdgeWeight E' edgeProb L' *
                ((reachedNodes (d_star.selectedSet (icRealization edges (L_eb ∪ L')))
                  (icRealization edges (L_eb ∪ L')) \ V_b).card : ℝ)
          else 0) = if L_eb = L_in then liveEdgeWeight E_b edgeProb L_in *
              ∑ L' ∈ E'.powerset, liveEdgeWeight E' edgeProb L' * gainB L' else 0 := by
        intro L_eb hL_eb
        rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hL_eb)]
        split_ifs with heq <;> [subst heq; rfl]
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hLin_sub]
    rw [hprob_b_eq] at hsum_eq
    exact mul_left_cancel₀ hLin_pos.ne' hsum_eq
  have hprob_a_pos : 0 < probConsistent p ψa := lt_of_lt_of_le hψb (probConsistent_anti p hle)
  have hprob_a_eq : probConsistent p ψa =
      ∑ L_eb ∈ E_b.powerset,
        if L_eb ∩ E_a = L_b ∩ E_a then liveEdgeWeight E_b edgeProb L_eb else 0 := by
    rw [probConsistent_icPrior_eq edges edgeProb hprob hLb_sub hcons_a]
    simpa only [mul_one, hprob_sum_E'] using
      sum_powerset_partition_filter hpart hdisjE hEa_sub_Eb L_b edgeProb (fun _ ↦ 1)
  have hsim_prod_eq : probConsistent p ψa *
      condPolicyMarginal f p (AdaptivePolicy.ofDet d_sim) ψa =
      ∑ L_eb ∈ E_b.powerset,
        if L_eb ∩ E_a = L_b ∩ E_a then
          liveEdgeWeight E_b edgeProb L_eb *
            ∑ L' ∈ E'.powerset, liveEdgeWeight E' edgeProb L' *
              ((reachedNodes (d_star.selectedSet (icRealization edges (L_in ∪ L')))
                (icRealization edges (L_eb ∪ L')) \ V_a).card : ℝ)
        else 0 := by
    rw [probConsistent_mul_condPolicyMarginal_icPrior_ofDet edges edgeProb hprob hLb_sub hcons_a
        d_sim,
      sum_powerset_partition_filter hpart hdisjE hEa_sub_Eb L_b edgeProb
        (fun L ↦ ((reachedNodes (d_sim.selectedSet (icRealization edges L))
          (icRealization edges L) \ V_a).card : ℝ))]
    refine Finset.sum_congr rfl fun L_eb hL_eb ↦ ?_
    have hL_eb_sub := Finset.mem_powerset.mp hL_eb
    split_ifs with heq
    · congr 1
      refine Finset.sum_congr rfl fun L' hL' ↦ ?_
      have hL'_sub := Finset.mem_powerset.mp hL'
      have hd_eb := Finset.disjoint_iff_inter_eq_empty.mp (hdisjE.mono_left hL_eb_sub)
      have hinter_e' : (L_eb ∪ L') ∩ E' = L' := by
        rw [Finset.union_inter_distrib_right, hd_eb, Finset.empty_union,
          Finset.inter_eq_left.mpr hL'_sub]
      have hsub_union : L_eb ∪ L' ⊆ edges :=
        hpart ▸ Finset.union_subset_union hL_eb_sub hL'_sub
      have hsel_eq : d_sim.selectedSet (icRealization edges (L_eb ∪ L')) =
          d_star.selectedSet (icRealization edges (L_in ∪ L')) := by
        simp only [d_sim, DetPolicy.selectedSet_def, selectedSet_translateTree]
        congr 1; funext u
        have h0 := simOutcome_icRealization rfl rfl hLin_sub hclosed hsub_union u
        rwa [hinter_e'] at h0
      rw [hsel_eq]
    · rfl
  have hle_prod : probConsistent p ψa * condPolicyMarginal f p (optCondPolicy ℱ' f p ψb) ψb ≤
      probConsistent p ψa * condPolicyMarginal f p (AdaptivePolicy.ofDet d_sim) ψa := by
    rw [hsim_prod_eq, hmarg_b, hprob_a_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun L_eb hL_eb ↦ ?_
    have hL_eb_sub := Finset.mem_powerset.mp hL_eb
    by_cases heq : L_eb ∩ E_a = L_b ∩ E_a
    · simp only [heq, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L' hL' ↦ ?_)
        (liveEdgeWeight_nonneg (fun e he ↦ hprob e (hEb_sub he)) L_eb)
      have hL'_sub := Finset.mem_powerset.mp hL'
      refine mul_le_mul_of_nonneg_left ?_
        (liveEdgeWeight_nonneg (fun e he ↦ hprob e ((Finset.sdiff_subset : E' ⊆ edges) he)) L')
      have hsub1 : L_in ∪ L' ⊆ edges := hpart ▸ Finset.union_subset_union hLin_sub hL'_sub
      have hsub2 : L_eb ∪ L' ⊆ edges := hpart ▸ Finset.union_subset_union hL_eb_sub hL'_sub
      refine Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_)
      rcases Finset.mem_sdiff.mp hv with ⟨hv_reach, hv_not_Vb⟩
      obtain ⟨u, huS, huv⟩ := (mem_reachedNodes_icRealization_iff hsub1).mp hv_reach
      have huv_2 : LiveReachable (L_eb ∪ L') u v :=
        liveReachable_mono (Finset.subset_union_right (s₁ := L_eb))
          (liveReachable_subset_of_notMem_Vb rfl rfl hclosed hL'_sub huv hv_not_Vb)
      exact Finset.mem_sdiff.mpr
        ⟨(mem_reachedNodes_icRealization_iff hsub2).mpr ⟨u, huS, huv_2⟩,
          fun h ↦ hv_not_Vb (hVa_sub_Vb h)⟩
    · simp [heq]
  exact (le_of_mul_le_mul_left hle_prod hprob_a_pos).trans
    (condPolicyMarginal_le_optCondPolicy hℱ' f p ψa hd_sim_feas)

end Proposition3

end Papers.arxiv_2104_01750
