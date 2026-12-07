module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13906.ArchTreeLayout

import Mathlib.Data.Fintype.Card

/-!
# Equivalence of Arch Diagrams and Edge-Labelled Trees

Proves the hook-contiguity property `ArchDiagram.hook_contiguous`, the two-sided inverse
identities `archOfTree_archToTree` and `archToTree_archOfTree`, the equivalence
`archToTreeEquiv n : ArchDiagram n ≃ EdgeLabelledTree n`, and the enumeration formula
`card_archDiagram`.

All results are proved under standard Lean axioms.

## Main declarations

* `ArchDiagram.hook_contiguous`: hooks in an arch diagram rooted at `0` form contiguous intervals.
* `archOfTree_archToTree`, `archToTree_archOfTree`, `archToTreeEquiv`, `card_archDiagram`:
  bijection `𝓐_n ≃ 𝓔_n` and cardinality `(n + 1) ^ (n - 1)`.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 2.1: bijection `\mathcal{A}_n \leftrightarrow
  \mathcal{E}_n`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

private lemma walk_exit_interval {V : Type*} [LinearOrder V] {G : SimpleGraph V} {l r : V}
    {s t : V} (w : G.Walk s t) (hs : l < s ∧ s < r) (ht : ¬ (l < t ∧ t < r))
    (hav : ∀ z ∈ w.support, z ≠ l ∧ z ≠ r) :
    ∃ x y, G.Adj x y ∧ x ∈ w.support ∧ y ∈ w.support ∧ l < x ∧ x < r ∧ (y < l ∨ r < y) := by
  induction w with
  | nil => exact absurd hs ht
  | @cons u v t huv rest ih =>
    by_cases hv : l < v ∧ v < r
    · obtain ⟨x, y, hxy, hx, hy, hxl, hxr, hy_out⟩ :=
        ih hv ht (fun z hz ↦ hav z (List.mem_cons_of_mem _ hz))
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxl, hxr, hy_out⟩
    · have hv_ne := hav v (List.mem_cons_of_mem _ rest.start_mem_support)
      have hv_out : v < l ∨ r < v := (lt_or_gt_of_ne hv_ne.1).imp_right fun h1 ↦
        lt_of_le_of_ne (not_lt.mp fun h2 ↦ hv ⟨h1, h2⟩) hv_ne.2.symm
      exact ⟨u, v, huv, List.mem_cons_self, List.mem_cons_of_mem _ rest.start_mem_support,
        hs.1, hs.2, hv_out⟩

private lemma ancestor_walk {V : Type*} {G : SimpleGraph V} {r : V}
    (hF : G.IsRootedForest {r}) : ∀ (k : ℕ) {u v : V}, hF.forestParent^[k] u = v →
    ∃ w : G.Walk u v, ∀ z ∈ w.support, hF.IsAncestor v z ∧ hF.IsAncestor z u
  | 0, u, v, h => by
    change u = v at h; subst h
    exact ⟨.nil, fun z hz ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
      exact ⟨hF.isAncestor_refl _, hF.isAncestor_refl _⟩⟩
  | k + 1, u, v, h => by
    rw [Function.iterate_succ_apply] at h
    by_cases hur : u = r
    · subst hur; rw [hF.forestParent_of_mem_roots (Set.mem_singleton _)] at h
      exact ancestor_walk hF k h
    · obtain ⟨w, hw⟩ := ancestor_walk hF k h
      refine ⟨.cons (hF.adj_forestParent_of_notMem_roots hur) w, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨(hF.isAncestor_iff _ _).mpr ⟨k + 1, by rw [Function.iterate_succ_apply]; exact h⟩,
          hF.isAncestor_refl _⟩
      · exact ⟨(hw z hz').1, (hw z hz').2.trans ((hF.isAncestor_iff _ _).mpr ⟨1, rfl⟩)⟩

private lemma ArchDiagram.not_adj_cross {n : ℕ} (A : ArchDiagram n)
    {x y p q : Fin (n + 1)} (hxy : A.graph.Adj x y) (hpq : A.graph.Adj p q)
    (hlt1 : x < y) (hp : x < p ∧ p < y) (hq : q < x ∨ y < q) : False := by
  obtain ⟨e₁, he₁⟩ := (A.graph_adj x y).mp hxy; obtain ⟨e₂, he₂⟩ := (A.graph_adj p q).mp hpq
  rcases he₁ with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · rcases hq with hqx | hyq <;> rcases he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (lt_trans hqx hp.1) (not_lt_of_gt (A.lt e₂))
    · exact A.noncrossing e₂ e₁ ⟨hqx, hp.1, hp.2⟩
    · exact A.noncrossing e₁ e₂ ⟨hp.1, hp.2, hyq⟩
    · exact absurd (lt_trans hp.2 hyq) (not_lt_of_gt (A.lt e₂))
  · exact absurd (h1 ▸ h2 ▸ hlt1) (not_lt_of_gt (A.lt e₁))

/-- In any arch diagram `A`, every hook `(A.isTree.isRootedForest_singleton 0).hook v` is a
contiguous interval in `Fin (n + 1)`. -/
theorem ArchDiagram.hook_contiguous {n : ℕ} (A : ArchDiagram n) (v : Fin (n + 1))
    {a b c : Fin (n + 1)}
    (ha : a ∈ (A.isTree_graph.isRootedForest_singleton 0).hook v)
    (hb : b ∈ (A.isTree_graph.isRootedForest_singleton 0).hook v)
    (hle₁ : a ≤ c) (hle₂ : c ≤ b) :
    c ∈ (A.isTree_graph.isRootedForest_singleton 0).hook v := by
  let hFA := A.isTree_graph.isRootedForest_singleton (0 : Fin (n + 1))
  by_contra hc_not
  have hv_ne : v ≠ 0 := by rintro rfl; exact hc_not ((hFA.mem_hook 0 c).mpr
    ((hFA.isAncestor_of_mem_roots_iff (Set.mem_singleton 0) c).mpr
      (Set.mem_singleton_iff.mp (hFA.rootOf_mem_roots c))))
  have hlt₁ : a < c := lt_of_le_of_ne hle₁ (fun h ↦ hc_not (h ▸ ha))
  have hlt₂ : c < b := lt_of_le_of_ne hle₂ (fun h ↦ hc_not (h ▸ hb))
  have hzero_lt : (0 : Fin (n + 1)) < a := by
    by_contra hle; push Not at hle
    exact hv_ne ((hFA.isAncestor_mem_roots_right_iff v (Set.mem_singleton 0)).mp
      ((hFA.mem_hook v 0).mp ((Fin.le_zero_iff.mp hle) ▸ ha)))
  obtain ⟨k0, hk0⟩ := (hFA.isAncestor_iff _ _).mp
    ((hFA.isAncestor_of_mem_roots_iff (Set.mem_singleton 0) c).mpr
      (Set.mem_singleton_iff.mp (hFA.rootOf_mem_roots c)))
  obtain ⟨p_c0, hp_c0⟩ := ancestor_walk hFA k0 hk0
  have hp_avoid : ∀ z ∈ p_c0.support, z ∉ hFA.hook v := fun z hz hz_hook ↦
    hc_not ((hFA.mem_hook v c).mpr (((hFA.mem_hook v z).mp hz_hook).trans (hp_c0 z hz).2))
  obtain ⟨x, y, hxy, hx_sup, hy_sup, hax, hxb, hy_out⟩ :=
    walk_exit_interval p_c0 ⟨hlt₁, hlt₂⟩ (fun ⟨h0, _⟩ ↦ lt_asymm h0 hzero_lt)
      fun z hz ↦ ⟨fun h ↦ hp_avoid z hz (h ▸ ha), fun h ↦ hp_avoid z hz (h ▸ hb)⟩
  obtain ⟨ka, hka⟩ := (hFA.isAncestor_iff _ _).mp ((hFA.mem_hook v a).mp ha)
  obtain ⟨kb, hkb⟩ := (hFA.isAncestor_iff _ _).mp ((hFA.mem_hook v b).mp hb)
  obtain ⟨w_av, hw_av⟩ := ancestor_walk hFA ka hka
  obtain ⟨w_bv, hw_bv⟩ := ancestor_walk hFA kb hkb
  let w_ab := w_av.append w_bv.reverse
  have hw_ab : ∀ z ∈ w_ab.support, z ∈ hFA.hook v := fun z hz ↦ by
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with hz | hz; · exact (hFA.mem_hook _ _).mpr (hw_av z hz).1
    rw [SimpleGraph.Walk.support_reverse] at hz
    exact (hFA.mem_hook _ _).mpr (hw_bv z (List.mem_reverse.mp (List.mem_of_mem_tail hz))).1
  have hno_xy : ∀ z ∈ w_ab.support, z ≠ x ∧ z ≠ y := fun z hz ↦
    ⟨fun h ↦ hp_avoid x hx_sup (h ▸ hw_ab z hz), fun h ↦ hp_avoid y hy_sup (h ▸ hw_ab z hz)⟩
  rcases hy_out with hya | hby
  · obtain ⟨p, q, hpq, _, _, hyp, hpx, hq_out⟩ := walk_exit_interval w_ab ⟨hya, hax⟩
      (fun ⟨_, hbx⟩ ↦ lt_asymm hxb hbx) (fun z hz ↦ (hno_xy z hz).symm)
    exact A.not_adj_cross hxy.symm hpq (lt_trans hya hax) ⟨hyp, hpx⟩ hq_out
  · have hw_ba : ∀ z ∈ w_ab.reverse.support, z ≠ x ∧ z ≠ y := fun z hz ↦
      hno_xy z (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz)
    obtain ⟨p, q, hpq, _, _, hxp, hpy, hq_out⟩ :=
      walk_exit_interval w_ab.reverse ⟨hxb, hby⟩ (fun ⟨hxa, _⟩ ↦ lt_asymm hax hxa) hw_ba
    exact A.not_adj_cross hxy hpq (lt_trans hxb hby) ⟨hxp, hpy⟩ hq_out

private lemma lt_of_disjoint_contiguous {n : ℕ} {I₁ I₂ : Finset (Fin (n + 1))}
    (hdisj : Disjoint I₁ I₂)
    (hc₁ : ∀ ⦃a b c : Fin (n + 1)⦄, a ∈ I₁ → b ∈ I₁ → a ≤ c → c ≤ b → c ∈ I₁)
    (hc₂ : ∀ ⦃a b c : Fin (n + 1)⦄, a ∈ I₂ → b ∈ I₂ → a ≤ c → c ≤ b → c ∈ I₂)
    {a₁ a₂ : Fin (n + 1)} (ha₁ : a₁ ∈ I₁) (ha₂ : a₂ ∈ I₂) (hlt : a₁ < a₂)
    {x₁ x₂ : Fin (n + 1)} (hx₁ : x₁ ∈ I₁) (hx₂ : x₂ ∈ I₂) : x₁ < x₂ := by
  by_contra hle; push Not at hle
  rcases le_or_gt x₂ a₁ with hxa | hax
  · exact Finset.disjoint_left.mp hdisj ha₁ (hc₂ hx₂ ha₂ hxa hlt.le)
  · exact Finset.disjoint_left.mp hdisj (hc₁ ha₁ hx₁ hax.le hle) hx₂

private lemma strictMono_eq_id_fin {m : ℕ} (f : Fin m → Fin m) (hf : StrictMono f) (k : Fin m) :
    f k = k := by
  cases m with | zero => exact k.elim0 | succ m =>
    have hle : ∀ i : Fin (m + 1), (i : ℕ) ≤ (f i).1 := fun i ↦ by
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hlt := Fin.lt_def.mp (hf (Fin.castSucc_lt_succ (i := i)))
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢; omega
    have hsum : ∑ i : Fin (m + 1), (f i).1 = ∑ i : Fin (m + 1), i.1 :=
      Fintype.sum_bijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf.injective, rfl⟩) _ _ (fun _ ↦ rfl)
    exact Fin.ext
      ((Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum.symm k (Finset.mem_univ k)).symm

/-- Left inverse: `archOfTree (archToTree A) = A`. -/
theorem archOfTree_archToTree {n : ℕ} (A : ArchDiagram n) : archOfTree (archToTree A) = A := by
  classical
  rw [archToTree_def]
  let T := ofConcreteRootedEdgeTree A.graph A.isTree_graph 0 A.edgeEquiv
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  let hFA := A.isTree_graph.isRootedForest_singleton (0 : Fin (n + 1))
  let eV := cayleyVertexEquiv A.graph A.isTree_graph 0 A.edgeEquiv
  let iso := ofConcreteRootedEdgeTreeIso A.graph A.isTree_graph 0 A.edgeEquiv
  let pos := dfsEquiv T
  have hiso_none : iso none = 0 := by simp [iso]
  have hpar_eV : ∀ x, hFA.forestParent (eV x) = eV (hFT.forestParent x) := fun x ↦ by
    have h := isTree_forestParent_iso (r₁ := none) (r₂ := 0) T.isTree A.isTree_graph iso
      hiso_none x
    dsimp only [iso] at h
    rwa [ofConcreteRootedEdgeTreeIso_apply, ofConcreteRootedEdgeTreeIso_apply] at h
  have hisChild_eV : ∀ x y, hFT.IsChild x y ↔ hFA.IsChild (eV x) (eV y) := fun x y ↦ by
    have h := (isTree_isChild_iso (r₁ := none) (r₂ := 0) T.isTree A.isTree_graph iso
      hiso_none x y).symm
    dsimp only [iso] at h
    rwa [ofConcreteRootedEdgeTreeIso_apply, ofConcreteRootedEdgeTreeIso_apply] at h
  have hhook_eV : ∀ x y, y ∈ hFT.hook x ↔ eV y ∈ hFA.hook (eV x) := fun x y ↦ by
    rw [SimpleGraph.IsRootedForest.mem_hook, SimpleGraph.IsRootedForest.mem_hook]
    have h := (isTree_isAncestor_iso (r₁ := none) (r₂ := 0) T.isTree A.isTree_graph iso
      hiso_none x y).symm
    dsimp only [iso] at h
    rwa [ofConcreteRootedEdgeTreeIso_apply, ofConcreteRootedEdgeTreeIso_apply] at h
  have hedge_e : ∀ e : Fin n,
      s(eV (some e), eV (hFT.forestParent (some e))) = (A.edgeEquiv e : Sym2 (Fin (n + 1))) := by
    intro e; rw [← hpar_eV (some e), cayleyVertexEquiv_some]
    exact (cayleyPush_forestParent_mem_edge A.graph A.isTree_graph 0 A.edgeEquiv e).symm
  have hother : ∀ {e : Fin n} {x y : Option (Fin n)},
      ((x = some e ∧ y = hFT.forestParent (some e)) ∨ (hFT.IsChild x (some e) ∧ y = some e)) →
      (eV x = A.leftEnd e ∨ eV x = A.rightEnd e) ∧ eV y = A.otherEnd e (eV x) :=
    fun {e x y} h ↦ by
      have hs : s(eV x, eV y) = s(A.leftEnd e, A.rightEnd e) := by
        rw [← A.edgeEquiv_apply_coe, ← hedge_e e]
        rcases h with ⟨rfl, rfl⟩ | ⟨hc, rfl⟩; · rfl
        rw [hc.forestParent_eq, Sym2.eq_swap]
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inl h1, by rw [h2, h1, A.otherEnd_leftEnd]⟩
      · exact ⟨Or.inr h1, by rw [h2, h1, A.otherEnd_rightEnd]⟩
  have hccw : ∀ {e₁ e₂ : Fin n} {x y₁ y₂ : Option (Fin n)}, e₁ < e₂ →
      ((x = some e₁ ∧ y₁ = hFT.forestParent (some e₁)) ∨ (hFT.IsChild x (some e₁) ∧ y₁ = some e₁)) →
      ((x = some e₂ ∧ y₂ = hFT.forestParent (some e₂)) ∨ (hFT.IsChild x (some e₂) ∧ y₂ = some e₂)) →
      ccwLt (eV x) (eV y₁) (eV y₂) := fun he h₁ h₂ ↦ by
    obtain ⟨hx₁, hy₁⟩ := hother h₁; obtain ⟨hx₂, hy₂⟩ := hother h₂
    rw [hy₁, hy₂]; exact A.ccwInc_otherEnd hx₁ hx₂ he
  have hpairwise : ∀ x : Option (Fin n), ((dfsSublist T x).map eV).Pairwise (· < ·) := by
    suffices ∀ k x, hFT.hookLength x = k → ((dfsSublist T x).map eV).Pairwise (· < ·) from
      fun x ↦ this _ x rfl
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro x hx
    have hdisj_sub : ∀ {j₁ j₂ : Fin n}, j₁ ≠ j₂ →
        hFT.IsChild x (some j₁) → hFT.IsChild x (some j₂) → eV (some j₁) < eV (some j₂) →
        ∀ z₁ ∈ dfsSublist T (some j₁), ∀ z₂ ∈ dfsSublist T (some j₂), eV z₁ < eV z₂ := by
      intro j₁ j₂ hne hc₁ hc₂ hlt z₁ hz₁ z₂ hz₂
      rw [mem_dfsSublist, ← hFT.mem_hook, hhook_eV] at hz₁ hz₂
      exact lt_of_disjoint_contiguous
        (hFA.disjoint_hook_of_mem_children ((hFA.mem_children _ _).mpr ((hisChild_eV _ _).mp hc₁))
          ((hFA.mem_children _ _).mpr ((hisChild_eV _ _).mp hc₂)) (eV.injective.ne (by simp [hne])))
        (fun a b c ha hb hac hcb ↦ A.hook_contiguous (eV (some j₁)) ha hb hac hcb)
        (fun a b c ha hb hac hcb ↦ A.hook_contiguous (eV (some j₂)) ha hb hac hcb)
        (hFA.self_mem_hook _) (hFA.self_mem_hook _) hlt hz₁ hz₂
    have hflat_of : ∀ (L : List (Fin n)), L.Pairwise (· < ·) → (∀ j ∈ L, hFT.IsChild x (some j)) →
        (∀ j₁ ∈ L, ∀ j₂ ∈ L, j₁ < j₂ → eV (some j₁) < eV (some j₂)) →
        (L.flatMap fun j ↦ (dfsSublist T (some j)).map eV).Pairwise (· < ·) :=
      fun L hpw hL hord ↦ List.pairwise_flatMap.mpr
        ⟨fun j hj ↦ ih _ (hx ▸ hookLength_lt_of_isChild hFT (hL j hj)) (some j) rfl,
          hpw.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hlt w₁ hw₁ w₂ hw₂ ↦ by
            rcases List.mem_map.mp hw₁ with ⟨z₁, hz₁, rfl⟩
            rcases List.mem_map.mp hw₂ with ⟨z₂, hz₂, rfl⟩
            exact hdisj_sub hlt.ne (hL j₁ hj₁) (hL j₂ hj₂) (hord j₁ hj₁ j₂ hj₂ hlt) z₁ hz₁ z₂ hz₂⟩
    rw [dfsSublist_eq, List.map_append, List.map_append, List.map_singleton,
      List.map_flatMap, List.map_flatMap, List.pairwise_append, List.pairwise_append]
    cases x with
    | none =>
      have hL_nil : dfsLeft T none = [] := dfsLeft_none T
      have hpw_R := hflat_of (dfsRight T none) (pairwise_lt_dfsRight T none)
        (fun _ ↦ isChild_of_mem_dfsRight) fun j₁ hj₁ j₂ hj₂ hlt ↦ by
          have h0 := hccw hlt (Or.inr ⟨isChild_of_mem_dfsRight hj₁, rfl⟩)
            (Or.inr ⟨isChild_of_mem_dfsRight hj₂, rfl⟩)
          have h00 : eV none = 0 := cayleyVertexEquiv_none _ _ _ _
          rwa [h00, ccwLt_zero] at h0
      refine ⟨⟨by simp [hL_nil], List.pairwise_singleton _ _, fun _ ha ↦ by simp [hL_nil] at ha⟩,
        hpw_R, fun a ha b hb ↦ ?_⟩
      simp only [hL_nil, List.flatMap_nil, List.nil_append, List.mem_singleton] at ha; subst ha
      rcases List.mem_flatMap.mp hb with ⟨j, hj, hb⟩
      rcases List.mem_map.mp hb with ⟨z, hz, rfl⟩; rw [mem_dfsSublist] at hz
      have hne : z ≠ none := fun h ↦ by
        cases (hFT.isAncestor_mem_roots_right_iff (some j) (Set.mem_singleton none)).mp (h ▸ hz)
      have h00 : eV none = 0 := cayleyVertexEquiv_none _ _ _ _
      rw [h00]; exact Fin.pos_of_ne_zero (fun h ↦ hne (eV.injective (h.trans h00.symm)))
    | some i =>
      let u := eV (some i); let p := eV (hFT.forestParent (some i))
      have hup : u ≠ p :=
        eV.injective.ne (hFT.adj_forestParent_of_notMem_roots (v := some i) (by simp)).ne
      have hp_not : p ∉ hFA.hook u := fun hm ↦ hup (((hFA.isAncestor_iff p u).mpr
        ⟨1, hpar_eV (some i)⟩).antisymm ((hFA.mem_hook u p).mp hm)).symm
      have hside : ∀ {j : Fin n}, hFT.IsChild (some i) (some j) →
          (i < j → eV (some j) < u) ∧ (j < i → u < eV (some j)) := fun {j} hc ↦ by
        have hne_ju := eV.injective.ne hc.ne.symm
        have hj_hook : eV (some j) ∈ hFA.hook (eV (some i)) :=
          (hhook_eV (some i) (some j)).mp ((hFT.mem_hook (some i) (some j)).mpr hc.isAncestor)
        refine ⟨fun hij ↦ ?_, fun hji ↦ ?_⟩
        · have hc := hccw hij (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨hc, rfl⟩)
          rw [ccwLt_iff_of_ne hup.symm hne_ju] at hc
          rcases hc with ⟨_, hju⟩ | ⟨hiff, hpj⟩; · exact hju
          rcases lt_or_gt_of_ne hup.symm with hpu | hup'
          · exact lt_of_le_of_ne (not_lt.mp fun h ↦ not_lt_of_gt hpu (hiff.mpr h)) hne_ju
          · exact absurd (A.hook_contiguous u (hFA.self_mem_hook u) hj_hook hup'.le hpj.le) hp_not
        · have hc := hccw hji (Or.inr ⟨hc, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
          rw [ccwLt_iff_of_ne hne_ju hup.symm] at hc
          rcases hc with ⟨huj, _⟩ | ⟨hiff, hjp⟩; · exact huj
          rcases lt_or_gt_of_ne hup.symm with hpu | hup'
          · exact absurd (A.hook_contiguous u hj_hook (hFA.self_mem_hook u) hjp.le hpu.le) hp_not
          · exact hiff.mpr hup'
      have hsub_side : ∀ {j : Fin n} (hc : hFT.IsChild (some i) (some j))
          {z : Option (Fin n)}, z ∈ dfsSublist T (some j) →
          (i < j → eV z < u) ∧ (j < i → u < eV z) := fun {j} hc z hz ↦ by
        rw [mem_dfsSublist, ← hFT.mem_hook, hhook_eV] at hz
        have hu_not : u ∉ hFA.hook (eV (some j)) := fun hm ↦
          hc.ne (hc.isAncestor.antisymm
            ((hFT.mem_hook (some j) (some i)).mp ((hhook_eV (some j) (some i)).mpr hm)))
        refine ⟨fun hij ↦ by_contra fun hle ↦ hu_not (A.hook_contiguous _
            (hFA.self_mem_hook _) hz ((hside hc).1 hij).le (not_lt.mp hle)),
          fun hji ↦ by_contra fun hle ↦ hu_not (A.hook_contiguous _
            hz (hFA.self_mem_hook _) (not_lt.mp hle) ((hside hc).2 hji).le)⟩
      have hpw_L := hflat_of (dfsLeft T (some i)) (pairwise_lt_dfsLeft T (some i))
        (fun _ ↦ isChild_of_mem_dfsLeft) fun j₁ hj₁ j₂ hj₂ hlt ↦ by
          have h1 := (mem_dfsLeft_some T i j₁).mp hj₁
          have h2 := (mem_dfsLeft_some T i j₂).mp hj₂
          have hc := hccw hlt (Or.inr ⟨h1.1, rfl⟩) (Or.inr ⟨h2.1, rfl⟩)
          rw [ccwLt_iff_of_ne (eV.injective.ne h1.1.ne.symm) (eV.injective.ne h2.1.ne.symm)] at hc
          exact hc.elim (fun hbad ↦ absurd hbad.1 (not_lt_of_gt ((hside h1.1).1 h1.2))) And.right
      have hpw_R := hflat_of (dfsRight T (some i)) (pairwise_lt_dfsRight T (some i))
        (fun _ ↦ isChild_of_mem_dfsRight) fun j₁ hj₁ j₂ hj₂ hlt ↦ by
          have h1 := (mem_dfsRight_some T i j₁).mp hj₁
          have h2 := (mem_dfsRight_some T i j₂).mp hj₂
          have hc := hccw hlt (Or.inr ⟨h1.1, rfl⟩) (Or.inr ⟨h2.1, rfl⟩)
          rw [ccwLt_iff_of_ne (eV.injective.ne h1.1.ne.symm) (eV.injective.ne h2.1.ne.symm)] at hc
          exact hc.elim (fun hbad ↦ absurd hbad.2 (not_lt_of_gt ((hside h2.1).2 h2.2))) And.right
      have hL_lt : ∀ w ∈ (dfsLeft T (some i)).flatMap (fun j ↦ (dfsSublist T (some j)).map eV),
          w < u := fun w hw ↦ by
        rcases List.mem_flatMap.mp hw with ⟨j, hj, hw⟩; rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
        have h1 := (mem_dfsLeft_some T i j).mp hj; exact (hsub_side h1.1 hz).1 h1.2
      have hR_gt : ∀ w ∈ (dfsRight T (some i)).flatMap (fun j ↦ (dfsSublist T (some j)).map eV),
          u < w := fun w hw ↦ by
        rcases List.mem_flatMap.mp hw with ⟨j, hj, hw⟩; rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
        have h1 := (mem_dfsRight_some T i j).mp hj; exact (hsub_side h1.1 hz).2 h1.2
      refine ⟨⟨hpw_L, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩, hpw_R, fun a ha b hb ↦ ?_⟩
      · rw [List.mem_singleton] at hb; subst hb; exact hL_lt a ha
      · rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl; exacts [lt_trans (hL_lt a ha) (hR_gt b hb), hR_gt b hb]
  have hpos_eq : ∀ x, pos x = eV x := by
    have hsm : StrictMono (fun k : Fin (n + 1) ↦ eV (pos.symm k)) := fun k₁ k₂ hk ↦ by
      have hp := List.pairwise_iff_getElem.mp (dfsList_def T ▸ hpairwise none)
      have hlen : (dfsList T).length = n + 1 := length_dfsList T
      have hget := hp k₁.1 k₂.1 (by rw [List.length_map, hlen]; exact k₁.2)
        (by rw [List.length_map, hlen]; exact k₂.2) hk
      rw [List.getElem_map, List.getElem_map, ← dfsEquiv_symm_apply T k₁,
        ← dfsEquiv_symm_apply T k₂] at hget
      exact hget
    intro x; simpa only [Equiv.symm_apply_apply] using (strictMono_eq_id_fin _ hsm (pos x)).symm
  refine ArchDiagram.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_) <;>
  · have hlt_ord : min (eV (some e)) (eV (hFT.forestParent (some e))) <
        max (eV (some e)) (eV (hFT.forestParent (some e))) := min_lt_max.mpr
      (eV.injective.ne (hFT.adj_forestParent_of_notMem_roots (v := some e) (by simp)).ne)
    have hlr := A.leftEnd_rightEnd_eq_of_edgeEquiv hlt_ord ((sym2_min_max _ _).trans (hedge_e e))
    first
    | exact (show (archOfTree T).leftEnd e = _ from by
        rw [archOfTree_leftEnd, dfsMin_def]; rw [hpos_eq, hpos_eq]).trans hlr.1.symm
    | exact (show (archOfTree T).rightEnd e = _ from by
        rw [archOfTree_rightEnd, dfsMax_def]; rw [hpos_eq, hpos_eq]).trans hlr.2.symm

/-- Right inverse: `archToTree (archOfTree T) = T`. -/
theorem archToTree_archOfTree {n : ℕ} (T : EdgeLabelledTree n) :
    archToTree (archOfTree T) = T := by
  rw [archToTree_def]
  let A := archOfTree T; let pos := dfsEquiv T
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  let hFA := A.isTree_graph.isRootedForest_singleton (0 : Fin (n + 1))
  have hed : ∀ e, s(A.leftEnd e, A.rightEnd e) =
      s(pos (some e), pos (hFT.forestParent (some e))) := fun e ↦ by
    dsimp only [A]
    rw [archOfTree_leftEnd, archOfTree_rightEnd, dfsMin_def, dfsMax_def]
    exact sym2_min_max _ _
  have hnone : archOfTreeIso T none = 0 := by
    rw [archOfTreeIso_apply, dfsEquiv_none_eq_zero]
  have hpar : ∀ x, hFA.forestParent (pos x) = pos (hFT.forestParent x) := fun x ↦ by
    have h := isTree_forestParent_iso (r₁ := none) (r₂ := 0)
      T.isTree A.isTree_graph (archOfTreeIso T) hnone x
    rw [archOfTreeIso_apply, archOfTreeIso_apply] at h
    exact h
  refine (eq_ofConcreteRootedEdgeTree_of_iso A.isTree_graph 0 A.edgeEquiv (archOfTreeIso T) hnone
    fun i ↦ ?_).symm
  rw [archOfTreeIso_apply]
  have hmem_e : (A.edgeEquiv i : Sym2 (Fin (n + 1))) =
      s(pos (some i), hFA.forestParent (pos (some i))) := by
    rw [hpar (some i), A.edgeEquiv_apply_coe, hed i]
  have hne : pos (some i) ≠ 0 := by
    rw [← hnone, archOfTreeIso_apply]; exact pos.injective.ne (Option.some_ne_none i)
  have hsub : (⟨pos (some i), by simp [hne]⟩ :
        {v : Fin (n + 1) // v ∉ ({0} : Set (Fin (n + 1)))}) =
      hFA.edgeEquivNonRoot (A.edgeEquiv i) := by
    apply hFA.edgeEquivNonRoot.symm.injective; apply Subtype.ext
    rw [Equiv.symm_apply_apply, hFA.edgeEquivNonRoot_symm_apply, ← hmem_e]
  rw [cayleyPush_def]
  exact congrArg Subtype.val hsub

/-- Canonical equivalence `ArchDiagram n ≃ EdgeLabelledTree n` (`𝓐_n ≃ 𝓔_n`). -/
noncomputable def archToTreeEquiv (n : ℕ) : ArchDiagram n ≃ EdgeLabelledTree n where
  toFun := archToTree
  invFun := archOfTree
  left_inv := archOfTree_archToTree
  right_inv := archToTree_archOfTree

/-- Application of `archToTreeEquiv n`. -/
@[simp, grind =] theorem archToTreeEquiv_apply {n : ℕ} (A : ArchDiagram n) :
    archToTreeEquiv n A = archToTree A := by rfl

/-- Inverse application of `archToTreeEquiv n`. -/
@[simp, grind =] theorem archToTreeEquiv_symm_apply {n : ℕ} (T : EdgeLabelledTree n) :
    (archToTreeEquiv n).symm T = archOfTree T := by rfl

/-- Enumeration of arch diagrams (`|𝓐_n| = (n + 1) ^ (n - 1)` for `1 ≤ n`). -/
theorem card_archDiagram (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (ArchDiagram n) = (n + 1) ^ (n - 1) := by
  rw [Fintype.card_congr (archToTreeEquiv n), card_edgeLabelledTree n hn]

/-- At `n = 0`, `ArchDiagram 0` has cardinality `1`. -/
theorem card_archDiagram_zero : Fintype.card (ArchDiagram 0) = 1 := by
  rw [Fintype.card_congr (archToTreeEquiv 0), card_edgeLabelledTree_zero]

end Papers.arxiv_2110_13906
