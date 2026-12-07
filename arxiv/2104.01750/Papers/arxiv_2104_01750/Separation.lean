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

public import Papers.arxiv_2104_01750.ViralMarketing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict Separation of Policy-Adaptive and Policywise Submodularity (`lem:7`)

This module formalizes Lemma `lem:7` and its Figure 1 counterexample (`Picture1.jpg`) from
Section 5 and the Appendix of Tang and Yuan (`arXiv:2104.01750v5`):

* **Figure 1 network and adaptive policy**: the 7-vertex Independent Cascade network
  (`Fig1Vertex`, `fig1Edges`, `fig1EdgeProb`, `fig1Prior`) with `p_{bc} = 0.1` and deterministic
  edges `(a, b), (d, e), (d, f), (d, g)` of probability `1`, together with the adaptive policy
  `fig1Policy` (`fig1Tree`, `fig1DetPolicy`) that selects `a` and then `d` iff `(a, b)` and
  `(b, c)` are both live.
* **Exact marginal utility evaluations**:
  `fig1_condPolicyMarginal_psiB` (`= 5`) and `fig1_condPolicyMarginal_bot` (`= 5 / 2`).
* **Strict separation (`lem:7`)**: `fig1_viralMarketing_not_isPolicyAdaptiveSubmodular` and
  `lem7_policyAdaptive_strictly_stronger_than_policywise`.

## Main declarations

* `Papers.arxiv_2104_01750.Fig1Vertex`, `Papers.arxiv_2104_01750.fig1Edges`,
  `Papers.arxiv_2104_01750.fig1EdgeProb`, `Papers.arxiv_2104_01750.fig1Prior`,
  `Papers.arxiv_2104_01750.fig1LiveBlocked`, `Papers.arxiv_2104_01750.fig1LiveAll`
* `Papers.arxiv_2104_01750.fig1Tree`, `Papers.arxiv_2104_01750.fig1DetPolicy`,
  `Papers.arxiv_2104_01750.fig1Policy`, `Papers.arxiv_2104_01750.fig1PsiB`
* `Papers.arxiv_2104_01750.fig1_condPolicyMarginal_psiB`,
  `Papers.arxiv_2104_01750.fig1_condPolicyMarginal_bot`,
  `Papers.arxiv_2104_01750.fig1_viralMarketing_not_isPolicyAdaptiveSubmodular`,
  `Papers.arxiv_2104_01750.lem7_policyAdaptive_strictly_stronger_than_policywise`

## Source correspondence

* `online-nonmonotone.tex` (`arXiv:2104.01750v5`) and
  `Picture1.jpg`:
  * Section 5 and Appendix (`\subsection{Proof of Lemma \ref{lem:7}}`): all declarations in this
    module.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_01750

open scoped BigOperators NNReal ENNReal
open AdaptiveSubmodular

section Lemma7

private lemma icRealization_live_iff {V : Type*} [DecidableEq V]
    (edges L : Finset (V × V)) (u : V) (e : V × V) :
    icRealization edges L u e = EdgeStatus.live ↔
      e ∈ edges ∧ LiveReachable L u e.1 ∧ e ∈ L := by
  classical
  rw [icRealization_apply]
  split_ifs <;> simp_all

private lemma sum_toReal_map_mul_local {α β : Type*} [Fintype α] [Fintype β]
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

/-- The seven individuals `{a, b, c, d, e, f, g}` in the social network of Figure 1. -/
inductive Fig1Vertex : Type
  /-- Source individual `a` at the root of the policy tree. -/
  | a : Fig1Vertex
  /-- Bridge individual `b` observed in `ψ^b`. -/
  | b : Fig1Vertex
  /-- Downstream neighbor `c` of `b` activated with probability `0.1`. -/
  | c : Fig1Vertex
  /-- Hub individual `d` selected on the positive branch of `π`. -/
  | d : Fig1Vertex
  /-- Leaf neighbor `e` deterministically activated by `d`. -/
  | e : Fig1Vertex
  /-- Leaf neighbor `f` deterministically activated by `d`. -/
  | f : Fig1Vertex
  /-- Leaf neighbor `g` deterministically activated by `d`. -/
  | g : Fig1Vertex
  deriving DecidableEq

/-- Finite type instance for `Fig1Vertex`. -/
instance instFintypeFig1Vertex : Fintype Fig1Vertex where
  elems := ⟨[Fig1Vertex.a, Fig1Vertex.b, Fig1Vertex.c, Fig1Vertex.d,
    Fig1Vertex.e, Fig1Vertex.f, Fig1Vertex.g], by simp⟩
  complete x := by cases x <;> simp

private lemma card_fig1Vertex : Fintype.card Fig1Vertex = 7 := by
  change ([Fig1Vertex.a, Fig1Vertex.b, Fig1Vertex.c, Fig1Vertex.d,
    Fig1Vertex.e, Fig1Vertex.f, Fig1Vertex.g] : List Fig1Vertex).length = 7
  rfl

/-- Directed edges of the Figure 1 social network: `(a, b)`, `(b, c)`, `(d, e)`, `(d, f)`,
and `(d, g)`. -/
@[expose] def fig1Edges : Finset (Fig1Vertex × Fig1Vertex) :=
  {(.a, .b), (.b, .c), (.d, .e), (.d, .f), (.d, .g)}

/-- Propagation probabilities of the Figure 1 social network: `(b, c)` has probability `1 / 10`
(`0.1`), and `(a, b)`, `(d, e)`, `(d, f)`, `(d, g)` have probability `1`. -/
noncomputable def fig1EdgeProb (e : Fig1Vertex × Fig1Vertex) : ℝ :=
  if e = (.b, .c) then 1 / 10 else if e ∈ fig1Edges then 1 else 0

/-- Every edge in `fig1Edges` has propagation probability in `[0, 1]`. -/
theorem fig1EdgeProb_mem_unit (e : Fig1Vertex × Fig1Vertex) (_he : e ∈ fig1Edges) :
    0 ≤ fig1EdgeProb e ∧ fig1EdgeProb e ≤ 1 := by
  unfold fig1EdgeProb; split_ifs <;> constructor <;> norm_num

/-- Independent Cascade full-adoption prior `p(φ)` on the Figure 1 social network. -/
noncomputable def fig1Prior : PMF (Fig1Vertex → EdgeFeedback Fig1Vertex) :=
  icPrior fig1Edges fig1EdgeProb fig1EdgeProb_mem_unit

/-- Live-edge configuration in Figure 1 where `(b, c)` is blocked and the remaining four edges
are live (occurring with probability `9 / 10`). -/
@[expose] def fig1LiveBlocked : Finset (Fig1Vertex × Fig1Vertex) :=
  {(.a, .b), (.d, .e), (.d, .f), (.d, .g)}

/-- Live-edge configuration in Figure 1 where all five edges including `(b, c)` are live
(occurring with probability `1 / 10`). -/
@[expose] def fig1LiveAll : Finset (Fig1Vertex × Fig1Vertex) := fig1Edges

private lemma fig1_pmf_blocked :
    (liveEdgePMF fig1Edges fig1EdgeProb fig1EdgeProb_mem_unit fig1LiveBlocked).toReal = 9 / 10 := by
  have hsub : fig1LiveBlocked ⊆ fig1Edges := by decide
  have hsdiff : fig1Edges \ fig1LiveBlocked = {(.b, .c)} := by decide
  rw [liveEdgePMF_toReal]
  simp only [hsub, hsdiff, ↓reduceIte, Finset.prod_singleton]
  have hprod : ∏ e ∈ fig1LiveBlocked, fig1EdgeProb e = 1 := by
    change ∏ e ∈ insert (.a, .b) (insert (.d, .e) (insert (.d, .f) {(.d, .g)})),
        fig1EdgeProb e = 1
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [fig1EdgeProb, fig1Edges]
  rw [hprod]; simp [fig1EdgeProb]; norm_num

private lemma fig1_pmf_all :
    (liveEdgePMF fig1Edges fig1EdgeProb fig1EdgeProb_mem_unit fig1LiveAll).toReal = 1 / 10 := by
  have hsub : fig1LiveAll ⊆ fig1Edges := by decide
  have hsdiff : fig1Edges \ fig1LiveAll = ∅ := by decide
  rw [liveEdgePMF_toReal]
  simp only [hsub, hsdiff, ↓reduceIte, Finset.prod_empty, mul_one]
  change ∏ e ∈ insert (.a, .b) (insert (.b, .c) (insert (.d, .e)
      (insert (.d, .f) {(.d, .g)}))), fig1EdgeProb e = 1 / 10
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp [fig1EdgeProb, fig1Edges]

private lemma fig1_pmf_zero {L : Finset (Fig1Vertex × Fig1Vertex)}
    (h1 : L ≠ fig1LiveBlocked) (h2 : L ≠ fig1LiveAll) :
    (liveEdgePMF fig1Edges fig1EdgeProb fig1EdgeProb_mem_unit L).toReal = 0 := by
  rw [liveEdgePMF_toReal]
  split_ifs with hsub
  · have hex : ∃ e ∈ fig1Edges \ L, e ≠ (.b, .c) := by
      by_contra! hall
      by_cases hbc : (.b, .c) ∈ L
      · apply h2
        refine Finset.Subset.antisymm hsub fun e he ↦ ?_
        by_contra heL
        exact heL (hall e (Finset.mem_sdiff.mpr ⟨he, heL⟩) ▸ hbc)
      · apply h1
        ext e; constructor
        · intro heL
          have heE := hsub heL
          have hne : e ≠ (.b, .c) := fun h ↦ hbc (h ▸ heL)
          simp only [fig1Edges, fig1LiveBlocked, Finset.mem_insert, Finset.mem_singleton] at heE ⊢
          tauto
        · intro heB
          have hsubE : e ∈ fig1Edges := (by decide : fig1LiveBlocked ⊆ fig1Edges) heB
          by_contra heL
          exact (by decide : (.b, .c) ∉ fig1LiveBlocked)
            ((hall e (Finset.mem_sdiff.mpr ⟨hsubE, heL⟩)) ▸ heB)
    rcases hex with ⟨e, he, hne⟩
    have hprob1 : fig1EdgeProb e = 1 := by simp [fig1EdgeProb, hne, Finset.sdiff_subset he]
    rw [Finset.prod_eq_zero he (by linarith), mul_zero]
  · rfl

private lemma sum_fig1Prior_mul (g : (Fig1Vertex → EdgeFeedback Fig1Vertex) → ℝ) :
    ∑ φ : Fig1Vertex → EdgeFeedback Fig1Vertex, (fig1Prior φ).toReal * g φ =
      (9 / 10 : ℝ) * g (icRealization fig1Edges fig1LiveBlocked) +
        (1 / 10 : ℝ) * g (icRealization fig1Edges fig1LiveAll) := by
  unfold fig1Prior
  rw [icPrior_def, sum_toReal_map_mul_local]
  let H : Finset (Fig1Vertex × Fig1Vertex) → ℝ := fun L ↦
    (liveEdgePMF fig1Edges fig1EdgeProb fig1EdgeProb_mem_unit L).toReal *
      g (icRealization fig1Edges L)
  change ∑ L : Finset (Fig1Vertex × Fig1Vertex), H L = _
  rw [← Finset.add_sum_erase Finset.univ H (Finset.mem_univ fig1LiveBlocked),
    ← Finset.add_sum_erase (Finset.univ.erase fig1LiveBlocked) H
      (Finset.mem_erase.mpr ⟨(by decide : fig1LiveAll ≠ fig1LiveBlocked), Finset.mem_univ _⟩)]
  have hrest : ∑ L ∈ (Finset.univ.erase fig1LiveBlocked).erase fig1LiveAll, H L = 0 := by
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    have h2 : L ≠ fig1LiveAll := (Finset.mem_erase.mp hL).1
    have h1 : L ≠ fig1LiveBlocked := (Finset.mem_erase.mp (Finset.mem_erase.mp hL).2).1
    simp only [H, fig1_pmf_zero h1 h2, zero_mul]
  rw [hrest, add_zero]
  simp only [H, fig1_pmf_blocked, fig1_pmf_all]

/-- Decision tree `π` from Figure 1(B): select `a`; if `φ(a)((a, b)) = 1` and `φ(a)((b, c)) = 1`,
select `d` and terminate; otherwise terminate immediately. -/
def fig1Tree : DetTree Fig1Vertex (EdgeFeedback Fig1Vertex) :=
  .pick .a fun o ↦
    if o (.a, .b) = EdgeStatus.live ∧ o (.b, .c) = EdgeStatus.live then
      .pick .d (fun _ ↦ .done)
    else .done

private theorem fig1Tree_isReduced : fig1Tree.IsReduced ⊥ := by
  refine DetTree.isReduced_pick_iff.mpr ⟨Finset.notMem_empty Fig1Vertex.a, fun o ↦ ?_⟩
  split_ifs
  · refine DetTree.isReduced_pick_iff.mpr ⟨?_, fun _ ↦ DetTree.isReduced_done _⟩
    rw [PartialRealization.mem_dom_extend_iff, PartialRealization.dom_bot]
    simp
  · exact DetTree.isReduced_done _

/-- Reduced deterministic adaptive policy corresponding to `fig1Tree`. -/
def fig1DetPolicy : DetPolicy Fig1Vertex (EdgeFeedback Fig1Vertex) :=
  ⟨fig1Tree, fig1Tree_isReduced⟩

/-- Randomized wrapper `AdaptivePolicy.ofDet fig1DetPolicy` representing policy `π` in
Figure 1(B). -/
noncomputable def fig1Policy : AdaptivePolicy Fig1Vertex (EdgeFeedback Fig1Vertex) :=
  AdaptivePolicy.ofDet fig1DetPolicy

/-- Partial realization `ψ^b` on `dom = {b}` observing `φ(b)` under `fig1LiveAll`, in which
`φ(b)((b, c)) = 1`. -/
noncomputable def fig1PsiB : PartialRealization Fig1Vertex (EdgeFeedback Fig1Vertex) :=
  PartialRealization.ofRestrict {.b} (icRealization fig1Edges fig1LiveAll)

private lemma fig1_ab_reach_blocked (v : Fig1Vertex) :
    LiveReachable fig1LiveBlocked .a v ↔ v = .a ∨ v = .b := by
  constructor
  · intro h
    have hstep : ∀ e ∈ fig1LiveBlocked,
        e.1 ∈ ({.a, .b} : Finset Fig1Vertex) → e.2 ∈ ({.a, .b} : Finset Fig1Vertex) := by
      intro e he
      simp only [fig1LiveBlocked, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl | rfl | rfl <;> simp
    have hmem : v ∈ ({.a, .b} : Finset Fig1Vertex) := by
      rw [liveReachable_def] at h
      induction h with
      | refl => simp
      | @tail _ _ _ hxy ih => exact hstep _ hxy ih
    simpa using hmem
  · rintro (rfl | rfl) <;>
      [exact liveReachable_refl _ _; exact liveReachable_tail (liveReachable_refl _ _) (by decide)]

private lemma fig1_a_reach_all :
    LiveReachable fig1LiveAll .a .a ∧ LiveReachable fig1LiveAll .a .b ∧
      LiveReachable fig1LiveAll .a .c :=
  let hab := liveReachable_tail (liveReachable_refl fig1LiveAll .a) (by decide)
  ⟨liveReachable_refl _ _, hab, liveReachable_tail hab (by decide)⟩

private lemma fig1_b_reach_all (v : Fig1Vertex) :
    LiveReachable fig1LiveAll .b v ↔ v = .b ∨ v = .c := by
  constructor
  · intro h
    have hstep : ∀ e ∈ fig1LiveAll,
        e.1 ∈ ({.b, .c} : Finset Fig1Vertex) → e.2 ∈ ({.b, .c} : Finset Fig1Vertex) := by
      intro e he
      simp only [fig1LiveAll, fig1Edges, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
    have hmem : v ∈ ({.b, .c} : Finset Fig1Vertex) := by
      rw [liveReachable_def] at h
      induction h with
      | refl => simp
      | @tail _ _ _ hxy ih => exact hstep _ hxy ih
    simpa using hmem
  · rintro (rfl | rfl) <;>
      [exact liveReachable_refl _ _; exact liveReachable_tail (liveReachable_refl _ _) (by decide)]

private lemma fig1_d_reach_all :
    LiveReachable fig1LiveAll .d .d ∧ LiveReachable fig1LiveAll .d .e ∧
      LiveReachable fig1LiveAll .d .f ∧ LiveReachable fig1LiveAll .d .g :=
  ⟨liveReachable_refl _ _, liveReachable_tail (liveReachable_refl _ _) (by decide),
   liveReachable_tail (liveReachable_refl _ _) (by decide),
   liveReachable_tail (liveReachable_refl _ _) (by decide)⟩

private lemma fig1_psiB_not_consistent_blocked :
    ¬ fig1PsiB.ConsistentWith (icRealization fig1Edges fig1LiveBlocked) := by
  intro hcons
  have hval := hcons ⟨.b, by simp [fig1PsiB]⟩
  simp only [fig1PsiB, PartialRealization.val_ofRestrict] at hval
  have hev := congrFun hval (.b, .c)
  have h1 : icRealization fig1Edges fig1LiveAll .b (.b, .c) = EdgeStatus.live :=
    (icRealization_live_iff fig1Edges fig1LiveAll .b (.b, .c)).mpr
      ⟨by decide, liveReachable_refl _ _, by decide⟩
  have h0 : icRealization fig1Edges fig1LiveBlocked .b (.b, .c) ≠ EdgeStatus.live := by
    intro h
    rw [icRealization_live_iff] at h
    exact (by decide : (.b, .c) ∉ fig1LiveBlocked) h.2.2
  exact h0 (hev.symm.trans h1)

private lemma fig1_psiB_consistent_all :
    fig1PsiB.ConsistentWith (icRealization fig1Edges fig1LiveAll) :=
  PartialRealization.ofRestrict_consistentWith_self _ _

private lemma fig1_probConsistent_psiB :
    probConsistent fig1Prior fig1PsiB = 1 / 10 := by
  rw [probConsistent_def]
  have hind : (∑ φ : Fig1Vertex → EdgeFeedback Fig1Vertex,
      if fig1PsiB.ConsistentWith φ then (fig1Prior φ).toReal else 0) =
      ∑ φ : Fig1Vertex → EdgeFeedback Fig1Vertex,
        (fig1Prior φ).toReal * (if fig1PsiB.ConsistentWith φ then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hind, sum_fig1Prior_mul]
  simp only [fig1_psiB_not_consistent_blocked, fig1_psiB_consistent_all, ↓reduceIte]
  norm_num

private lemma fig1_selected_blocked :
    fig1DetPolicy.selectedSet (icRealization fig1Edges fig1LiveBlocked) = {.a} := by
  change fig1Tree.selectedSet (icRealization fig1Edges fig1LiveBlocked) = {.a}
  have hnot : icRealization fig1Edges fig1LiveBlocked .a (.b, .c) ≠ EdgeStatus.live := by
    intro h
    rw [icRealization_live_iff] at h
    exact (by decide : (.b, .c) ∉ fig1LiveBlocked) h.2.2
  simp [fig1Tree, DetTree.selectedSet_pick, hnot]

private lemma fig1_selected_all :
    fig1DetPolicy.selectedSet (icRealization fig1Edges fig1LiveAll) = {.a, .d} := by
  change fig1Tree.selectedSet (icRealization fig1Edges fig1LiveAll) = {.a, .d}
  have hab : icRealization fig1Edges fig1LiveAll .a (.a, .b) = EdgeStatus.live :=
    (icRealization_live_iff fig1Edges fig1LiveAll .a (.a, .b)).mpr
      ⟨by decide, liveReachable_refl _ _, by decide⟩
  have hbc : icRealization fig1Edges fig1LiveAll .a (.b, .c) = EdgeStatus.live :=
    (icRealization_live_iff fig1Edges fig1LiveAll .a (.b, .c)).mpr
      ⟨by decide, fig1_a_reach_all.2.1, by decide⟩
  simp [fig1Tree, DetTree.selectedSet_pick, hab, hbc]

private lemma fig1_reached_a_blocked :
    reachedNodes {.a} (icRealization fig1Edges fig1LiveBlocked) = {.a, .b} := by
  ext v; rw [mem_reachedNodes_icRealization_iff (by decide : fig1LiveBlocked ⊆ fig1Edges)]
  simp [fig1_ab_reach_blocked]

private lemma fig1_reached_ad_all :
    reachedNodes {.a, .d} (icRealization fig1Edges fig1LiveAll) = Finset.univ := by
  ext v; simp only [Finset.mem_univ, iff_true]
  rw [mem_reachedNodes_icRealization_iff (by decide : fig1LiveAll ⊆ fig1Edges)]
  cases v <;> first
    | exact ⟨.a, by simp, fig1_a_reach_all.1⟩ | exact ⟨.a, by simp, fig1_a_reach_all.2.1⟩
    | exact ⟨.a, by simp, fig1_a_reach_all.2.2⟩ | exact ⟨.d, by simp, fig1_d_reach_all.1⟩
    | exact ⟨.d, by simp, fig1_d_reach_all.2.1⟩ | exact ⟨.d, by simp, fig1_d_reach_all.2.2.1⟩
    | exact ⟨.d, by simp, fig1_d_reach_all.2.2.2⟩

private lemma fig1_reached_b_all :
    reachedNodes {.b} (icRealization fig1Edges fig1LiveAll) = {.b, .c} := by
  ext v; rw [mem_reachedNodes_icRealization_iff (by decide : fig1LiveAll ⊆ fig1Edges)]
  simp [fig1_b_reach_all]

private lemma fig1_reached_bad_all :
    reachedNodes ({.b} ∪ {.a, .d}) (icRealization fig1Edges fig1LiveAll) = Finset.univ := by
  rw [reachedNodes_union, fig1_reached_b_all, fig1_reached_ad_all]; ext v; simp

/-- On Figure 1 with `ψ^b`, the conditional marginal utility of `fig1Policy` is
`7 - 2 = 5`. -/
theorem fig1_condPolicyMarginal_psiB :
    condPolicyMarginal viralMarketingUtility fig1Prior fig1Policy fig1PsiB = 5 := by
  rw [fig1Policy, condPolicyMarginal_ofDet, fig1_probConsistent_psiB]
  have hsum : (∑ φ : Fig1Vertex → EdgeFeedback Fig1Vertex,
      if fig1PsiB.ConsistentWith φ then (fig1Prior φ).toReal *
        (viralMarketingUtility (fig1PsiB.dom ∪ fig1DetPolicy.selectedSet φ) φ -
          viralMarketingUtility fig1PsiB.dom φ) else 0) =
      ∑ φ : Fig1Vertex → EdgeFeedback Fig1Vertex,
        (fig1Prior φ).toReal * (if fig1PsiB.ConsistentWith φ then
          viralMarketingUtility (fig1PsiB.dom ∪ fig1DetPolicy.selectedSet φ) φ -
            viralMarketingUtility fig1PsiB.dom φ else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hsum, sum_fig1Prior_mul]
  simp only [fig1_psiB_not_consistent_blocked, fig1_psiB_consistent_all, ↓reduceIte, mul_zero,
    zero_add]
  have hdom : fig1PsiB.dom = {.b} := rfl
  have hcard2 : ({.b, .c} : Finset Fig1Vertex).card = 2 := by decide
  rw [hdom, fig1_selected_all, viralMarketingUtility_def, viralMarketingUtility_def,
    fig1_reached_bad_all, fig1_reached_b_all, Finset.card_univ, card_fig1Vertex, hcard2]
  norm_num

/-- On Figure 1 at `⊥`, the conditional marginal utility of `fig1Policy` is
`(9 / 10) * 2 + (1 / 10) * 7 = 5 / 2`. -/
theorem fig1_condPolicyMarginal_bot :
    condPolicyMarginal viralMarketingUtility fig1Prior fig1Policy ⊥ = 5 / 2 := by
  rw [fig1Policy, condPolicyMarginal_ofDet, probConsistent_bot, div_one]
  have hsum : (∑ φ : Fig1Vertex → EdgeFeedback Fig1Vertex,
      if (⊥ : PartialRealization Fig1Vertex (EdgeFeedback Fig1Vertex)).ConsistentWith φ then
        (fig1Prior φ).toReal *
          (viralMarketingUtility ((⊥ : PartialRealization Fig1Vertex
            (EdgeFeedback Fig1Vertex)).dom ∪ fig1DetPolicy.selectedSet φ) φ -
            viralMarketingUtility (⊥ : PartialRealization Fig1Vertex
              (EdgeFeedback Fig1Vertex)).dom φ)
      else 0) =
      ∑ φ : Fig1Vertex → EdgeFeedback Fig1Vertex,
        (fig1Prior φ).toReal * (viralMarketingUtility (fig1DetPolicy.selectedSet φ) φ) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  have hcard2 : ({.a, .b} : Finset Fig1Vertex).card = 2 := by decide
  rw [hsum, sum_fig1Prior_mul, fig1_selected_blocked, fig1_selected_all,
    viralMarketingUtility_def, viralMarketingUtility_def,
    fig1_reached_a_blocked, fig1_reached_ad_all, Finset.card_univ, card_fig1Vertex, hcard2]
  norm_num

/-- **Refutation in Lemma `lem:7`**: the Figure 1 adaptive viral marketing instance is not
policy-adaptive submodular. -/
theorem fig1_viralMarketing_not_isPolicyAdaptiveSubmodular :
    ¬ IsPolicyAdaptiveSubmodular viralMarketingUtility fig1Prior := by
  intro hadapt
  have hpos : 0 < probConsistent fig1Prior fig1PsiB := by
    rw [fig1_probConsistent_psiB]; norm_num
  have hdisj : ∀ d ∈ fig1Policy.law.support, ∀ φ ∈ fig1Prior.support,
      Disjoint (d.selectedSet φ) fig1PsiB.dom := by
    intro d hd φ _
    rw [fig1Policy, AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    have hsub : fig1DetPolicy.selectedSet φ ⊆ {.a, .d} := by
      change fig1Tree.selectedSet φ ⊆ {.a, .d}
      simp only [fig1Tree, DetTree.selectedSet_pick]
      split_ifs <;> simp [DetTree.selectedSet_done]
    exact Finset.disjoint_of_subset_left hsub (by decide : Disjoint ({.a, .d} : Finset Fig1Vertex)
      ({.b} : Finset Fig1Vertex))
  have hle := hadapt (bot_le : ⊥ ≤ fig1PsiB) hpos hdisj
  rw [fig1_condPolicyMarginal_psiB, fig1_condPolicyMarginal_bot] at hle
  norm_num at hle

/-- **Lemma `lem:7`**: Policy-adaptive submodularity is strictly stronger than policywise
submodularity: every policy-adaptive submodular objective is policywise submodular over every
independence system, whereas the Figure 1 adaptive viral marketing instance is policywise
submodular over every independence system yet not policy-adaptive submodular. -/
theorem lem7_policyAdaptive_strictly_stronger_than_policywise :
    (∀ (V O : Type*) [Fintype V] [Fintype O] [DecidableEq V]
        (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (ℐ : Set (Finset V)),
      IsHereditaryFamily ℐ → IsPolicyAdaptiveSubmodular f p → IsPolicywiseSubmodular f p ℐ) ∧
    ∃ (f : Finset Fig1Vertex → (Fig1Vertex → EdgeFeedback Fig1Vertex) → ℝ)
      (p : PMF (Fig1Vertex → EdgeFeedback Fig1Vertex)),
      (∀ ℐ : Set (Finset Fig1Vertex),
        IsHereditaryFamily ℐ → IsPolicywiseSubmodular f p ℐ) ∧
      ¬ IsPolicyAdaptiveSubmodular f p := by
  refine ⟨?_, viralMarketingUtility, fig1Prior, ?_,
    fig1_viralMarketing_not_isPolicyAdaptiveSubmodular⟩
  · intro V O _ _ _ f p ℐ hℐ hadapt ψa ψb hle hdom hψb R hdisj
    let ℱ' := restrictIndep ℐ R ψb.dom
    have hℱ' : ∅ ∈ ℱ' := (restrictIndep_isHereditaryFamily hℐ hdom).empty_mem
    let πb := optCondPolicy ℱ' f p ψb
    have hdisj_πb : ∀ d ∈ πb.law.support, ∀ φ ∈ p.support,
        Disjoint (d.selectedSet φ) ψb.dom := by
      intro d hd φ hφ
      have hmem : d.selectedSet φ ∈ ℱ' := optCondPolicy_isFeasible hℱ' f p ψb d hd φ hφ
      exact Finset.disjoint_of_subset_left (mem_restrictIndep_iff.mp hmem).2 hdisj
    exact (hadapt hle hψb hdisj_πb).trans
      (condPolicyMarginal_le_optCondPolicy hℱ' f p ψa (optCondPolicy_isFeasible hℱ' f p ψb))
  · exact fun ℐ hℐ ↦
      prop3_viralMarketing_isPolicywiseSubmodular fig1Edges fig1EdgeProb fig1EdgeProb_mem_unit hℐ

end Lemma7

end Papers.arxiv_2104_01750
