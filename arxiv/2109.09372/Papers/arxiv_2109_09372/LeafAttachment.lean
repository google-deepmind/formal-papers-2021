module

public import PaperLib.Combinatorics.SimpleGraph.DegreeTwoSmoothing
public import PaperLib.Combinatorics.SimpleGraph.KonigMatching
public import Papers.arxiv_2109_09372.Basic

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Geodesic Transversals and Leaf Attachment Operations

Formalization of Section 4 (*Geodesic transversal and leaf attachment operations*, lines 228–291 of
`geodesic_transversal_problem_on_networks.tex`) of:

* Paul Manuel, Boštjan Brešar, and Sandi Klavžar,
  *The geodesic transversal problem on some networks*,
  `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`),
  dedicated to the public domain under `CC0 1.0` (`CC0 1.0 Universal`,
  `https://creativecommons.org/publicdomain/zero/1.0/`).

Building on `PaperLib.Combinatorics.SimpleGraph.DegreeTwoSmoothing` and
`PaperLib.Combinatorics.SimpleGraph.KonigMatching`, this module constructs the
matching-controlled leaf-attachment graph `matchingLeafAttach G M` and proves all Section 4
results on `G.coronaK1` and `matchingLeafAttach G M`:

1. **Corona graphs (`G.coronaK1 = G ∘ K₁`, Proposition 4.1)**:
   for every finite simple graph `G` without isolated vertices, `G.coronaK1.geodesicPackingNum =
   G.maxMatchingSize` (`Papers.arxiv_2109_09372.prp_corona_gpack`) and
   `G.coronaK1.geodesicTransversalNum = G.vertexCoverNum.toNat`
   (`Papers.arxiv_2109_09372.prp_corona_gt`). Without `HasNoIsolatedVertices`, each isolated base
   vertex contributes one maximal geodesic of length `1` to its pendant leaf, giving the
   unconditional formulas `G.coronaK1.geodesicPackingNum = G.maxMatchingSize + G.isolatedCount` and
   `G.coronaK1.geodesicTransversalNum = G.vertexCoverNum.toNat + G.isolatedCount`
   (`Papers.arxiv_2109_09372.prp_corona_general`), witnessed both on `⊥ : SimpleGraph (Fin 1)`
   (`Papers.arxiv_2109_09372.prp_corona_isolated_sharpness`) and on the nontrivial graph
   $K_2 \sqcup K_1$ (`Papers.arxiv_2109_09372.prp_corona_nontrivial_isolated_sharpness`).
2. **Bipartite corona equality (Corollary 4.2)**:
   by the Kőnig–Egerváry theorem, every finite bipartite simple graph `G` (with or without isolated
   vertices) satisfies `G.coronaK1.geodesicPackingNum = G.coronaK1.geodesicTransversalNum`
   (`Papers.arxiv_2109_09372.c_konig`).
3. **Matching-controlled leaf attachment (`matchingLeafAttach G M`, Proposition 4.3, Claim 4.4)**:
   attaching one leaf to each vertex in `edgeMatchingVerts M` and two leaves to each vertex in
   `Finset.univ \ edgeMatchingVerts M` yields
   `(matchingLeafAttach G M).geodesicPackingNum = Fintype.card V - M.card` unconditionally
   (`Papers.arxiv_2109_09372.prp_gpackGM_gpack`). Whenever `M' ⊆ edgeMatchingVerts M` is an
   independent set in `G`, the complement `Finset.univ \ M'` (i.e., `N ∪ (V(M) \ M')`) embeds via
   `Sum.inl` as a geodesic transversal (`Papers.arxiv_2109_09372.cla_claim1`), and if `M'` meets
   every edge of `M` in a unique vertex then
   `(matchingLeafAttach G M).geodesicTransversalNum = Fintype.card V - M.card`
   (`Papers.arxiv_2109_09372.prp_gpackGM_gt`) and equals
   `(matchingLeafAttach G M).geodesicPackingNum`
   (`Papers.arxiv_2109_09372.prp_gpackGM_gt_eq_gpack`).
4. **Non-vacuity and sharpness witnesses**:
   `cycleGraph 4` for `coronaK1` (`Papers.arxiv_2109_09372.prp_corona_cycleGraph_four_witness`)
   and for `matchingLeafAttach` with `{s((0 : Fin 4), 1)}`
   (`Papers.arxiv_2109_09372.prp_gpackGM_cycleGraph_four_witness`),
   together with the strict non-bipartite gap on `⊤ : SimpleGraph (Fin 3)`
   (`Papers.arxiv_2109_09372.c_konig_top_fin_three_gap`).

## Main declarations

* `Papers.arxiv_2109_09372.prp_corona_general`,
  `Papers.arxiv_2109_09372.prp_corona_gpack`,
  `Papers.arxiv_2109_09372.prp_corona_gt`,
  `Papers.arxiv_2109_09372.prp_corona_isolated_sharpness`,
  `Papers.arxiv_2109_09372.prp_corona_nontrivial_isolated_sharpness`.
* `Papers.arxiv_2109_09372.c_konig`.
* `Papers.arxiv_2109_09372.matchingLeafCount`,
  `Papers.arxiv_2109_09372.matchingLeafAttach`,
  `Papers.arxiv_2109_09372.prp_gpackGM_gpack`,
  `Papers.arxiv_2109_09372.cla_claim1`,
  `Papers.arxiv_2109_09372.card_eq_of_forall_card_inter_eq_one`,
  `Papers.arxiv_2109_09372.prp_gpackGM_gt`,
  `Papers.arxiv_2109_09372.prp_gpackGM_gt_eq_gpack`.
* `Papers.arxiv_2109_09372.prp_corona_cycleGraph_four_witness`,
  `Papers.arxiv_2109_09372.c_konig_top_fin_three_gap`,
  `Papers.arxiv_2109_09372.prp_gpackGM_cycleGraph_four_witness`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Section 4, lines 228–291):

* Proposition 4.1 (lines 242–250):
  `Papers.arxiv_2109_09372.prp_corona_general`,
  `Papers.arxiv_2109_09372.prp_corona_gpack`, `Papers.arxiv_2109_09372.prp_corona_gt`,
  `Papers.arxiv_2109_09372.prp_corona_isolated_sharpness`,
  `Papers.arxiv_2109_09372.prp_corona_nontrivial_isolated_sharpness`.
* Corollary 4.2 (lines 254–258):
  `Papers.arxiv_2109_09372.c_konig`,
  `Papers.arxiv_2109_09372.prp_corona_cycleGraph_four_witness`,
  `Papers.arxiv_2109_09372.c_konig_top_fin_three_gap`.
* Proposition 4.3 (lines 262–291):
  `Papers.arxiv_2109_09372.matchingLeafCount`, `Papers.arxiv_2109_09372.matchingLeafAttach`,
  `Papers.arxiv_2109_09372.prp_gpackGM_gpack`, `Papers.arxiv_2109_09372.prp_gpackGM_gt`,
  `Papers.arxiv_2109_09372.prp_gpackGM_gt_eq_gpack`,
  `Papers.arxiv_2109_09372.prp_gpackGM_cycleGraph_four_witness`.
* Claim 4.4 (lines 283–287):
  `Papers.arxiv_2109_09372.cla_claim1`.

## Formalization notes

* Proposition 4.1 (Section 4, line 244 of `arXiv:2109.09372v2`): the identities
  $\mathrm{gpack}(\mathrm{cor}(G)) = \alpha'(G)$ and $\mathrm{gt}(\mathrm{cor}(G)) = \beta(G)$
  are stated for arbitrary graphs without excluding isolated vertices. On the nontrivial graph
  $K_2 \sqcup K_1$ (`edgePlusIsolatedFin3` on `Fin 3`), `maxMatchingSize = 1` and
  `vertexCoverNum.toNat = 1`, whereas `(K_2 ⊔ K_1) ∘ K_1` has `geodesicPackingNum = 2` and
  `geodesicTransversalNum = 2` (`prp_corona_nontrivial_isolated_sharpness`; similarly `1 ≠ 0` on
  `⊥ : SimpleGraph (Fin 1)` in `prp_corona_isolated_sharpness`). Accordingly, `prp_corona_gpack`
  and `prp_corona_gt` require `G.HasNoIsolatedVertices`, while `prp_corona_general` establishes the
  exact general formulas with `+ G.isolatedCount`.
-/

@[expose] public section

namespace Papers.arxiv_2109_09372

open SimpleGraph

/-! ### 1. Pendant-Packing Helpers, Corona Graphs `G ∘ K₁`, and Kőnig–Egerváry Equality -/

section Corona

private def attachPendantsProj {W : Type*} {count : W → ℕ} :
    (W ⊕ Σ w : W, Fin (count w)) → W :=
  Sum.elim id Sigma.fst

private lemma exists_isGeodesicPacking_card_add_of_proj_disjoint {W : Type*} {B : SimpleGraph W}
    {count : W → ℕ}
    {ℱ₁ ℱ₂ : Finset (Σ x y : W ⊕ Σ w : W, Fin (count w), (B.attachPendants count).Walk x y)}
    {A₁ A₂ : Finset W} (hdisjA : Disjoint A₁ A₂)
    (hℱ₁ : (B.attachPendants count).IsGeodesicPacking (ℱ₁ : Set _))
    (hℱ₂ : (B.attachPendants count).IsGeodesicPacking (ℱ₂ : Set _))
    (hproj₁ : ∀ p ∈ ℱ₁, ∀ z ∈ p.2.2.support, attachPendantsProj z ∈ A₁)
    (hproj₂ : ∀ p ∈ ℱ₂, ∀ z ∈ p.2.2.support, attachPendantsProj z ∈ A₂) :
    ∃ ℱ : Finset (Σ x y : W ⊕ Σ w : W, Fin (count w), (B.attachPendants count).Walk x y),
      ℱ.card = ℱ₁.card + ℱ₂.card ∧ (B.attachPendants count).IsGeodesicPacking (ℱ : Set _) := by
  classical
  have hdisj : Disjoint ℱ₁ ℱ₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    Finset.disjoint_left.mp hdisjA
      (hproj₁ p hp₁ p.1 p.2.2.start_mem_support) (hproj₂ p hp₂ p.1 p.2.2.start_mem_support)
  refine ⟨ℱ₁ ∪ ℱ₂, Finset.card_union_of_disjoint hdisj, ?_⟩
  rw [isGeodesicPacking_def]
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq z hzp hzq ↦ ?_⟩
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with h | h
    · exact hℱ₁.1 p h
    · exact hℱ₂.1 p h
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp' | hp' <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq' | hq'
    · exact hℱ₁.2 hp' hq' hpq z hzp hzq
    · exact Finset.disjoint_left.mp hdisjA (hproj₁ p hp' z hzp) (hproj₂ q hq' z hzq)
    · exact Finset.disjoint_left.mp hdisjA (hproj₁ q hq' z hzq) (hproj₂ p hp' z hzp)
    · exact hℱ₂.2 hp' hq' hpq z hzp hzq

private lemma exists_edgeWalk_packing {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    {count : W → ℕ} (hcount : ∀ w : W, 1 ≤ count w) {M : Finset (Sym2 W)}
    (hM : B.IsMatchingSet (M : Set (Sym2 W))) :
    ∃ ℱ : Finset (Σ x y : W ⊕ Σ w : W, Fin (count w), (B.attachPendants count).Walk x y),
      ℱ.card = M.card ∧
      (B.attachPendants count).IsGeodesicPacking (ℱ : Set _) ∧
      ∀ p ∈ ℱ, ∀ z ∈ p.2.2.support, attachPendantsProj z ∈ edgeMatchingVerts M := by
  have hM_end : ∀ e ∈ M, ∃ u v : W, B.Adj u v ∧ e = s(u, v) := fun e he ↦ by
    have heB := hM.1 he
    induction e using Sym2.ind with | _ u v => exact ⟨u, v, B.mem_edgeSet.mp heB, rfl⟩
  choose eu ev huv heq using hM_end
  let edgeWalk (e : {e // e ∈ M}) :
      Σ x y : W ⊕ Σ w : W, Fin (count w), (B.attachPendants count).Walk x y :=
    ⟨Sum.inr ⟨eu e.1 e.2, ⟨0, hcount _⟩⟩, Sum.inr ⟨ev e.1 e.2, ⟨0, hcount _⟩⟩,
      liftAttachPendantsWalk ⟨eu e.1 e.2, ⟨0, hcount _⟩⟩ ⟨ev e.1 e.2, ⟨0, hcount _⟩⟩
        (Walk.cons (huv e.1 e.2) .nil)⟩
  have hedge_proj : ∀ (e : {e // e ∈ M}) (z : W ⊕ Σ w : W, Fin (count w)),
      z ∈ (edgeWalk e).2.2.support → attachPendantsProj z ∈ e.1 := fun e z hz ↦ by
    dsimp only [edgeWalk] at hz
    rw [support_liftAttachPendantsWalk] at hz
    simp only [Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    have hmem : attachPendantsProj z ∈ s(eu e.1 e.2, ev e.1 e.2) := by
      rcases hz with rfl | rfl | rfl | rfl <;> simp [attachPendantsProj]
    exact (heq e.1 e.2).symm ▸ hmem
  have hedge_inj : Function.Injective edgeWalk := fun e₁ e₂ h ↦ by
    have hu : eu e₁.1 e₁.2 = eu e₂.1 e₂.2 := by
      simpa [edgeWalk] using congrArg Sigma.fst (Sum.inr.inj (congrArg Sigma.fst h))
    have h₁ : eu e₁.1 e₁.2 ∈ e₁.1 := by
      have h' := Sym2.mem_mk_left (eu e₁.1 e₁.2) (ev e₁.1 e₁.2); rwa [← heq e₁.1 e₁.2] at h'
    have h₂ : eu e₁.1 e₁.2 ∈ e₂.1 := by
      have h' := Sym2.mem_mk_left (eu e₂.1 e₂.2) (ev e₂.1 e₂.2)
      rw [← heq e₂.1 e₂.2] at h'; exact hu ▸ h'
    exact Subtype.ext (hM.eq_of_mem e₁.2 e₂.2 h₁ h₂)
  refine ⟨M.attach.map ⟨edgeWalk, hedge_inj⟩, by rw [Finset.card_map, Finset.card_attach], ?_, ?_⟩
  · rw [isGeodesicPacking_def]
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq z hzp hzq ↦ ?_⟩
    · obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
      have hpne : (⟨eu e.1 e.2, ⟨0, hcount _⟩⟩ : Σ w : W, Fin (count w)) ≠
          ⟨ev e.1 e.2, ⟨0, hcount _⟩⟩ := fun h ↦ (huv e.1 e.2).ne (congrArg Sigma.fst h)
      exact isMaximalGeodesic_liftAttachPendantsWalk hpne (Walk.isGeodesic_cons_nil (huv e.1 e.2))
    · obtain ⟨e₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
      obtain ⟨e₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq)
      exact Set.disjoint_left.mp (hM.2 e₁.2 e₂.2 fun h ↦ hpq (congrArg edgeWalk (Subtype.ext h)))
        (hedge_proj e₁ z hzp) (hedge_proj e₂ z hzq)
  · intro p hp z hz
    obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp hp
    exact mem_edgeMatchingVerts_iff.mpr ⟨e.1, e.2, hedge_proj e z hz⟩

private lemma attachPendants_one_mem_support_case {V : Type*} {G : SimpleGraph V}
    {x y : V ⊕ Σ _ : V, Fin 1} {q : (G.attachPendants (fun _ ↦ 1)).Walk x y}
    (hq : q.IsMaximalGeodesic) :
    (∃ u v : V, G.Adj u v ∧ Sum.inl u ∈ q.support ∧ Sum.inl v ∈ q.support) ∨
      (∃ w : V, (∀ u : V, ¬ G.Adj w u) ∧ Sum.inl w ∈ q.support) := by
  rcases exists_mem_support_of_isMaximalGeodesic_attachPendants
      (B := G) (count := fun _ ↦ 1) (fun _ ↦ le_rfl) hq with
    ⟨⟨u, i⟩, ⟨v, j⟩, hpne, -, -, hp_mem, -, hedge⟩ | ⟨w, -, hiso, -, hw_mem, -⟩
  · have hne : u ≠ v := fun heq ↦ by
      subst heq; exact hpne (Sigma.ext rfl (heq_of_eq (Subsingleton.elim i j)))
    obtain ⟨w, huw, hw_mem⟩ := hedge hne
    exact Or.inl ⟨u, w, huw, hp_mem, hw_mem⟩
  · exact Or.inr ⟨w, hiso, hw_mem⟩

private lemma geodesicPackingNum_coronaK1_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.coronaK1.geodesicPackingNum = G.maxMatchingSize + G.isolatedCount := by
  classical
  rw [← (attachPendantsOneIsoCoronaK1 G).geodesicPackingNum_eq]
  let H := G.attachPendants (fun _ ↦ 1)
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱcard, hℱ⟩ := H.exists_finset_card_eq_geodesicPackingNum
    rw [← hℱcard]
    let isoPred : (Σ x y : V ⊕ Σ _ : V, Fin 1, H.Walk x y) → Prop :=
      fun p ↦ ∃ w : V, (∀ u : V, ¬ G.Adj w u) ∧ Sum.inl w ∈ p.2.2.support
    let ℱ₁ := ℱ.filter isoPred
    let ℱ₂ := ℱ.filter fun p ↦ ¬ isoPred p
    have hcard_split : ℱ.card = ℱ₁.card + ℱ₂.card :=
      (Finset.card_filter_add_card_filter_not (s := ℱ) isoPred).symm
    have hℱ₁_le : ℱ₁.card ≤ G.isolatedCount := by
      rw [G.isolatedCount_def]
      choose f hf_iso hf_mem using fun p (hp : p ∈ ℱ₁) ↦ (Finset.mem_filter.mp hp).2
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if hp : p ∈ ℱ₁ then f p hp else attachPendantsProj p.1) ?_ ?_
      · intro p hp
        have hp' : p ∈ ℱ₁ := hp
        simp only [hp', ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hf_iso p hp'
      · intro p hp q hq heq
        have hp' : p ∈ ℱ₁ := hp; have hq' : q ∈ ℱ₁ := hq
        have hfeq : f p hp' = f q hq' := by simpa [hp', hq'] using heq
        by_contra hpq
        exact hℱ.2 (Finset.mem_filter.mp hp').1 (Finset.mem_filter.mp hq').1 hpq
          (Sum.inl (f p hp')) (hf_mem p hp') (hfeq ▸ hf_mem q hq')
    have hℱ₂_le : ℱ₂.card ≤ G.maxMatchingSize := by
      have hedge : ∀ p ∈ ℱ₂,
          ∃ e : Sym2 V, e ∈ G.edgeSet ∧ ∀ z ∈ e, Sum.inl z ∈ p.2.2.support := fun p hp ↦ by
        obtain ⟨hpℱ, hnotiso⟩ := Finset.mem_filter.mp hp
        rcases attachPendants_one_mem_support_case (hℱ.1 p hpℱ) with ⟨u, v, huv, hu, hv⟩ | hiso
        · exact ⟨s(u, v), huv, fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hu) (· ▸ hv)⟩
        · exact (hnotiso hiso).elim
      choose g hg_edge hg_mem using hedge
      let M : Finset (Sym2 V) := ℱ₂.attach.image fun p ↦ g p.1 p.2
      have hinj : Function.Injective (fun p : {x // x ∈ ℱ₂} ↦ g p.1 p.2) := fun p₁ p₂ heq ↦ by
        by_contra hpne
        obtain ⟨u, v, hg1eq⟩ : ∃ u v : V, g p₁.1 p₁.2 = s(u, v) := by
          generalize g p₁.1 p₁.2 = e; induction e using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
        have hu₁ : u ∈ g p₁.1 p₁.2 := hg1eq.symm ▸ Sym2.mem_mk_left u v
        have hu₂ : u ∈ g p₂.1 p₂.2 := by dsimp only at heq; exact heq ▸ hu₁
        exact hℱ.2 (Finset.mem_filter.mp p₁.2).1 (Finset.mem_filter.mp p₂.2).1
          (fun h ↦ hpne (Subtype.ext h)) (Sum.inl u)
          (hg_mem p₁.1 p₁.2 u hu₁) (hg_mem p₂.1 p₂.2 u hu₂)
      have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
        rw [isMatchingSet_iff]
        refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hene ↦ ?_⟩
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); exact hg_edge p.1 p.2
        · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
          obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
          refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
            hℱ.2 (Finset.mem_filter.mp p₁.2).1 (Finset.mem_filter.mp p₂.2).1
              (fun h ↦ hene (congrArg (fun p : {x // x ∈ ℱ₂} ↦ g p.1 p.2) (Subtype.ext h)))
              (Sum.inl z) (hg_mem p₁.1 p₁.2 z hz₁) (hg_mem p₂.1 p₂.2 z hz₂)
      rw [← Finset.card_attach (s := ℱ₂), ← Finset.card_image_of_injective _ hinj]
      exact hM.card_le_maxMatchingSize
    omega
  · obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨ℱ₁, hℱ₁card, hℱ₁, hproj₁⟩ := exists_edgeWalk_packing (count := fun _ ↦ 1)
      (fun _ ↦ le_rfl) hM
    let I : Finset V := Finset.univ.filter fun w : V ↦ ∀ u : V, ¬ G.Adj w u
    let isoWalk (w : V) : Σ x y : V ⊕ Σ _ : V, Fin 1, H.Walk x y :=
      ⟨Sum.inl w, Sum.inr ⟨w, 0⟩,
        Walk.cons ((attachPendants_adj_inl_inr G (fun _ ↦ 1) w ⟨w, 0⟩).mpr rfl) .nil⟩
    have hiso_proj : ∀ (w : V) (z : V ⊕ Σ _ : V, Fin 1),
        z ∈ (isoWalk w).2.2.support → attachPendantsProj z = w := fun w z hz ↦ by
      simp only [isoWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> rfl
    let ℱ₂ : Finset (Σ x y : V ⊕ Σ _ : V, Fin 1, H.Walk x y) :=
      I.map ⟨isoWalk, fun _ _ h ↦ Sum.inl.inj (congrArg Sigma.fst h)⟩
    have hℱ₂ : H.IsGeodesicPacking (ℱ₂ : Set _) := by
      rw [isGeodesicPacking_def]
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq z hzp hzq ↦ ?_⟩
      · obtain ⟨w, hwI, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
        exact isMaximalGeodesic_attachPendants_isolated (B := G) (count := fun _ ↦ 1) rfl
          (Finset.mem_filter.mp hwI).2
      · obtain ⟨w₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
        obtain ⟨w₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq)
        exact hpq (congrArg isoWalk ((hiso_proj w₁ z hzp).symm.trans (hiso_proj w₂ z hzq)))
    have hproj₂ : ∀ p ∈ ℱ₂, ∀ z ∈ p.2.2.support, attachPendantsProj z ∈ I := fun p hp z hz ↦ by
      obtain ⟨w, hwI, rfl⟩ := Finset.mem_map.mp hp; exact hiso_proj w z hz ▸ hwI
    have hdisj : Disjoint (edgeMatchingVerts M) I := Finset.disjoint_left.mpr fun w hwM hwI ↦ by
      obtain ⟨e, heM, hwe⟩ := mem_edgeMatchingVerts_iff.mp hwM
      have heG := hM.1 heM
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp heG
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact (Finset.mem_filter.mp hwI).2 b hab
      · exact (Finset.mem_filter.mp hwI).2 a hab.symm
    obtain ⟨ℱ, hℱcard, hℱ⟩ :=
      exists_isGeodesicPacking_card_add_of_proj_disjoint hdisj hℱ₁ hℱ₂ hproj₁ hproj₂
    have hcard_eq : ℱ.card = G.maxMatchingSize + G.isolatedCount := by
      rw [hℱcard, hℱ₁card, Finset.card_map, hMcard, G.isolatedCount_def]
    exact hcard_eq ▸ H.card_le_geodesicPackingNum hℱ

private lemma geodesicTransversalNum_coronaK1_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.coronaK1.geodesicTransversalNum = G.vertexCoverNum.toNat + G.isolatedCount := by
  classical
  rw [← (attachPendantsOneIsoCoronaK1 G).geodesicTransversalNum_eq]
  let H := G.attachPendants (fun _ ↦ 1)
  let I : Finset V := Finset.univ.filter fun w : V ↦ ∀ u : V, ¬ G.Adj w u
  have hIcard : I.card = G.isolatedCount := G.isolatedCount_def.symm
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hCcard⟩ := G.exists_finset_isVertexCover_card_eq_vertexCoverNum
    let S : Finset (V ⊕ Σ _ : V, Fin 1) := (C ∪ I).map ⟨Sum.inl, Sum.inl_injective⟩
    have hS : H.IsGeodesicTransversal (S : Set _) := by
      rw [isGeodesicTransversal_def]
      intro x y q hq
      rcases attachPendants_one_mem_support_case hq with ⟨u, v, huv, hu, hv⟩ | ⟨w, hiso, hw⟩
      · rcases hC huv with huC | hvC
        · exact ⟨Sum.inl u, hu, by simp [S, Finset.mem_coe.mp huC]⟩
        · exact ⟨Sum.inl v, hv, by simp [S, Finset.mem_coe.mp hvC]⟩
      · exact ⟨Sum.inl w, hw, by simp [S, I, hiso]⟩
    calc H.geodesicTransversalNum ≤ S.card := geodesicTransversalNum_le_of_isGeodesicTransversal hS
      _ = (C ∪ I).card := Finset.card_map _
      _ ≤ C.card + I.card := Finset.card_union_le C I
      _ = G.vertexCoverNum.toNat + G.isolatedCount := by rw [hCcard, hIcard]
  · obtain ⟨S, hScard, hS⟩ := H.exists_finset_card_eq_geodesicTransversalNum
    let T : Finset V := S.image attachPendantsProj
    have hIsub : I ⊆ T := fun w hwI ↦ by
      obtain ⟨z, hz_supp, hzS⟩ := hS _ (isMaximalGeodesic_attachPendants_isolated (B := G)
        (count := fun _ ↦ 1) rfl (Finset.mem_filter.mp hwI).2)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz_supp
      exact Finset.mem_image.mpr ⟨z, hzS, by rcases hz_supp with rfl | rfl <;> rfl⟩
    have hvc : G.IsVertexCover ((T \ I : Finset V) : Set V) := fun u v huv ↦ by
      have hpne : (⟨u, 0⟩ : Σ _ : V, Fin 1) ≠ ⟨v, 0⟩ := fun h ↦ huv.ne (congrArg Sigma.fst h)
      obtain ⟨z, hz_supp, hzS⟩ := hS _ (isMaximalGeodesic_liftAttachPendantsWalk (B := G)
        (count := fun _ ↦ 1) hpne (Walk.isGeodesic_cons_nil huv))
      rw [support_liftAttachPendantsWalk] at hz_supp
      simp only [Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz_supp
      have hu_nI : u ∉ I := fun h ↦ (Finset.mem_filter.mp h).2 v huv
      have hv_nI : v ∉ I := fun h ↦ (Finset.mem_filter.mp h).2 u huv.symm
      rcases hz_supp with rfl | rfl | rfl | rfl
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨_, hzS, rfl⟩, hu_nI⟩))
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨_, hzS, rfl⟩, hu_nI⟩))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨_, hzS, rfl⟩, hv_nI⟩))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨_, hzS, rfl⟩, hv_nI⟩))
    have hvc_le : G.vertexCoverNum.toNat ≤ (T \ I).card := by
      rw [← ENat.natCast_le_natCast, G.coe_toNat_vertexCoverNum, ← Set.encard_coe_eq_coe_finsetCard]
      exact hvc.vertexCoverNum_le
    have hsplit : (T \ I).card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hIsub
    have hTle : T.card ≤ S.card := Finset.card_image_le
    dsimp only [H] at hScard
    omega

/-- Unconditional corona formulas for an arbitrary finite simple graph `G` (possibly containing
isolated vertices): `G.coronaK1.geodesicPackingNum = G.maxMatchingSize + G.isolatedCount` and
`G.coronaK1.geodesicTransversalNum = G.vertexCoverNum.toNat + G.isolatedCount`. -/
theorem prp_corona_general {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.coronaK1.geodesicPackingNum = G.maxMatchingSize + G.isolatedCount ∧
      G.coronaK1.geodesicTransversalNum = G.vertexCoverNum.toNat + G.isolatedCount :=
  ⟨geodesicPackingNum_coronaK1_eq G, geodesicTransversalNum_coronaK1_eq G⟩

/-- For every finite simple graph `G` without isolated vertices, the geodesic packing number of
the corona graph `G.coronaK1` equals the matching number `G.maxMatchingSize`. -/
theorem prp_corona_gpack {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) :
    G.coronaK1.geodesicPackingNum = G.maxMatchingSize := by
  rw [geodesicPackingNum_coronaK1_eq, isolatedCount_eq_zero_iff.mpr hG, add_zero]

/-- For every finite simple graph `G` without isolated vertices, the geodesic transversal number of
the corona graph `G.coronaK1` equals the vertex cover number `G.vertexCoverNum.toNat`. -/
theorem prp_corona_gt {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) :
    G.coronaK1.geodesicTransversalNum = G.vertexCoverNum.toNat := by
  have : Fintype V := Fintype.ofFinite V
  rw [geodesicTransversalNum_coronaK1_eq, isolatedCount_eq_zero_iff.mpr hG, add_zero]

/-- Hypothesis-sharpness witness for `Papers.arxiv_2109_09372.prp_corona_gpack` and
`Papers.arxiv_2109_09372.prp_corona_gt` on `⊥ : SimpleGraph (Fin 1)`: the single vertex is
isolated, `isolatedCount = 1`, `maxMatchingSize = 0`, and `vertexCoverNum.toNat = 0`, whereas
`(⊥ : SimpleGraph (Fin 1)).coronaK1` has `geodesicPackingNum = 1` and
`geodesicTransversalNum = 1`. -/
theorem prp_corona_isolated_sharpness :
    ¬ (⊥ : SimpleGraph (Fin 1)).HasNoIsolatedVertices ∧
      (⊥ : SimpleGraph (Fin 1)).isolatedCount = 1 ∧
      (⊥ : SimpleGraph (Fin 1)).maxMatchingSize = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).vertexCoverNum.toNat = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).coronaK1.geodesicPackingNum = 1 ∧
      (⊥ : SimpleGraph (Fin 1)).coronaK1.geodesicTransversalNum = 1 := by
  have hnot : ¬ (⊥ : SimpleGraph (Fin 1)).HasNoIsolatedVertices := fun h ↦
    let ⟨_, hw⟩ := (hasNoIsolatedVertices_iff.mp h) 0; hw
  have hiso : (⊥ : SimpleGraph (Fin 1)).isolatedCount = 1 := by
    rw [isolatedCount_bot, Fintype.card_fin]
  have hmatch : (⊥ : SimpleGraph (Fin 1)).maxMatchingSize = 0 := by
    have hle := two_mul_maxMatchingSize_le_card (⊥ : SimpleGraph (Fin 1))
    simp only [Fintype.card_fin] at hle; omega
  have hvc : (⊥ : SimpleGraph (Fin 1)).vertexCoverNum.toNat = 0 := by
    rw [show (⊥ : SimpleGraph (Fin 1)) = emptyGraph (Fin 1) from rfl, vertexCoverNum_bot]; rfl
  exact ⟨hnot, hiso, hmatch, hvc, by rw [geodesicPackingNum_coronaK1_eq, hmatch, hiso],
    by rw [geodesicTransversalNum_coronaK1_eq, hvc, hiso]⟩

/-- Nontrivial hypothesis-sharpness witness on $K_2 \sqcup K_1$ (`edgePlusIsolatedFin3` on `Fin 3`):
`edgePlusIsolatedFin3 ≠ ⊥` has `maxMatchingSize = 1` and `vertexCoverNum.toNat = 1`, yet its
isolated vertex `2` gives `isolatedCount = 1` and
`edgePlusIsolatedFin3.coronaK1.geodesicPackingNum = 2 =
edgePlusIsolatedFin3.coronaK1.geodesicTransversalNum`. -/
theorem prp_corona_nontrivial_isolated_sharpness :
    edgePlusIsolatedFin3 ≠ ⊥ ∧
      ¬ edgePlusIsolatedFin3.HasNoIsolatedVertices ∧
      edgePlusIsolatedFin3.isolatedCount = 1 ∧
      edgePlusIsolatedFin3.maxMatchingSize = 1 ∧
      edgePlusIsolatedFin3.vertexCoverNum.toNat = 1 ∧
      edgePlusIsolatedFin3.coronaK1.geodesicPackingNum = 2 ∧
      edgePlusIsolatedFin3.coronaK1.geodesicTransversalNum = 2 := by
  have hne : edgePlusIsolatedFin3 ≠ ⊥ := ob_endvertices_left_edge_with_isolated_witness.1
  have hniso : ¬ edgePlusIsolatedFin3.HasNoIsolatedVertices :=
    ob_endvertices_left_edge_with_isolated_witness.2.1
  have hiso : edgePlusIsolatedFin3.isolatedCount = 1 := by
    rw [edgePlusIsolatedFin3.isolatedCount_def]
    decide
  have hmatch : edgePlusIsolatedFin3.maxMatchingSize = 1 := by
    apply le_antisymm
    · have hle := two_mul_maxMatchingSize_le_card edgePlusIsolatedFin3
      simp only [Fintype.card_fin] at hle
      omega
    · refine le_maxMatchingSize_of_hasMatchingOfSize
        ⟨{s((0 : Fin 3), 1)}, ?_, Finset.card_singleton _⟩
      rw [isMatchingSet_iff]
      refine ⟨fun e he ↦ ?_, by simp⟩
      have heq : e = s((0 : Fin 3), 1) := by simpa using he
      exact heq ▸ edgePlusIsolatedFin3.mem_edgeSet.mpr
        (edgePlusIsolatedFin3_adj.mpr (Or.inl ⟨rfl, rfl⟩))
  have hvc : edgePlusIsolatedFin3.vertexCoverNum.toNat = 1 := by
    apply le_antisymm
    · have hcov : edgePlusIsolatedFin3.IsVertexCover (({(0 : Fin 3)} : Finset (Fin 3)) : Set _) :=
        fun u v huv ↦ by
          rcases edgePlusIsolatedFin3_adj.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      rw [← ENat.natCast_le_natCast, edgePlusIsolatedFin3.coe_toNat_vertexCoverNum]
      simpa using hcov.vertexCoverNum_le
    · have hle := edgePlusIsolatedFin3.maxMatchingSize_le_toNat_vertexCoverNum
      omega
  exact ⟨hne, hniso, hiso, hmatch, hvc,
    by rw [geodesicPackingNum_coronaK1_eq, hmatch, hiso],
    by rw [geodesicTransversalNum_coronaK1_eq, hvc, hiso]⟩

/-- For every finite bipartite simple graph `G` (with or without isolated vertices), the corona
graph `G.coronaK1` satisfies `geodesicPackingNum = geodesicTransversalNum`. -/
theorem c_konig {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.coronaK1.geodesicPackingNum = G.coronaK1.geodesicTransversalNum := by
  have : Fintype V := Fintype.ofFinite V
  rw [geodesicPackingNum_coronaK1_eq, geodesicTransversalNum_coronaK1_eq,
    hG.maxMatchingSize_eq_toNat_vertexCoverNum]

end Corona

/-! ### 2. Matching-Controlled Leaf Attachment `G_M` -/

section MatchingLeafAttachment

/-- Leaf multiplicity attached to each vertex `v` in `matchingLeafAttach G M`: `1` if `v` is
covered by `M` and `2` otherwise. -/
def matchingLeafCount {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) (v : V) : ℕ :=
  if v ∈ edgeMatchingVerts M then 1 else 2

/-- Definitional expansion of `Papers.arxiv_2109_09372.matchingLeafCount`. -/
theorem matchingLeafCount_def {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) (v : V) :
    matchingLeafCount M v = if v ∈ edgeMatchingVerts M then 1 else 2 := rfl

/-- Vertices covered by `M` have leaf multiplicity `1`. -/
@[simp]
theorem matchingLeafCount_of_mem {V : Type*} [DecidableEq V] {M : Finset (Sym2 V)} {v : V}
    (hv : v ∈ edgeMatchingVerts M) : matchingLeafCount M v = 1 := by
  simp [matchingLeafCount, hv]

/-- Vertices not covered by `M` have leaf multiplicity `2`. -/
@[simp]
theorem matchingLeafCount_of_notMem {V : Type*} [DecidableEq V] {M : Finset (Sym2 V)} {v : V}
    (hv : v ∉ edgeMatchingVerts M) : matchingLeafCount M v = 2 := by
  simp [matchingLeafCount, hv]

/-- Every vertex receives at least one attached leaf under `matchingLeafCount`. -/
theorem one_le_matchingLeafCount {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) (v : V) :
    1 ≤ matchingLeafCount M v := by
  by_cases hv : v ∈ edgeMatchingVerts M <;> simp [hv]

/-- The matching-controlled leaf-attachment graph `G_M`: attach one pendant leaf to each vertex
covered by `M` and two pendant leaves to each vertex outside `edgeMatchingVerts M`. -/
def matchingLeafAttach {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    SimpleGraph (V ⊕ Σ v : V, Fin (matchingLeafCount M v)) :=
  G.attachPendants (matchingLeafCount M)

/-- Definitional expansion of `Papers.arxiv_2109_09372.matchingLeafAttach`. -/
theorem matchingLeafAttach_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    matchingLeafAttach G M = G.attachPendants (matchingLeafCount M) := rfl

/-- Adjacency between two base vertices in `matchingLeafAttach G M`. -/
@[simp, grind =]
theorem matchingLeafAttach_adj_inl_inl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (u v : V) :
    (matchingLeafAttach G M).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

/-- Adjacency between a base vertex and a pendant leaf in `matchingLeafAttach G M`. -/
@[simp, grind =]
theorem matchingLeafAttach_adj_inl_inr {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (u : V) (p : Σ v : V, Fin (matchingLeafCount M v)) :
    (matchingLeafAttach G M).Adj (Sum.inl u) (Sum.inr p) ↔ u = p.1 := Iff.rfl

/-- Adjacency between a pendant leaf and a base vertex in `matchingLeafAttach G M`. -/
@[simp, grind =]
theorem matchingLeafAttach_adj_inr_inl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (p : Σ v : V, Fin (matchingLeafCount M v)) (u : V) :
    (matchingLeafAttach G M).Adj (Sum.inr p) (Sum.inl u) ↔ u = p.1 := Iff.rfl

/-- Pendant leaves in `matchingLeafAttach G M` are never adjacent. -/
@[simp, grind =]
theorem matchingLeafAttach_adj_inr_inr {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (p q : Σ v : V, Fin (matchingLeafCount M v)) :
    (matchingLeafAttach G M).Adj (Sum.inr p) (Sum.inr q) ↔ False := Iff.rfl

private lemma matchingLeafAttach_endpoints_inr {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    {x y : V ⊕ Σ v : V, Fin (matchingLeafCount M v)}
    {q : (G.attachPendants (matchingLeafCount M)).Walk x y} (hq : q.IsMaximalGeodesic) :
    ∃ p r : Σ v : V, Fin (matchingLeafCount M v),
      p ≠ r ∧ x = Sum.inr p ∧ y = Sum.inr r ∧
        Sum.inl p.1 ∈ q.support ∧ Sum.inl r.1 ∈ q.support ∧
        (p.1 ≠ r.1 → ∃ v : V, G.Adj p.1 v ∧ Sum.inl v ∈ q.support) := by
  rcases exists_mem_support_of_isMaximalGeodesic_attachPendants
      (B := G) (count := matchingLeafCount M) (one_le_matchingLeafCount M) hq with
    hleaf | ⟨w, hcnt, hiso, -⟩
  · exact hleaf
  · exfalso
    have hw : w ∈ edgeMatchingVerts M := by
      by_contra hnot; rw [matchingLeafCount_of_notMem hnot] at hcnt; omega
    obtain ⟨e, heM, hwe⟩ := mem_edgeMatchingVerts_iff.mp hw
    have heG := hM.1 heM
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp heG
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact hiso b hab
    · exact hiso a hab.symm

/-- For every finite simple graph `G` and every matching `M` of `G`, the matching-controlled leaf
attachment `matchingLeafAttach G M` has geodesic packing number `Fintype.card V - M.card`. -/
theorem prp_gpackGM_gpack {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    (matchingLeafAttach G M).geodesicPackingNum = Fintype.card V - M.card := by
  classical
  rw [matchingLeafAttach_def]
  let H := G.attachPendants (matchingLeafCount M)
  let L := Σ v : V, Fin (matchingLeafCount M v)
  let N : Finset V := Finset.univ \ edgeMatchingVerts M
  have hcardVM : (edgeMatchingVerts M).card = 2 * M.card := hM.card_edgeMatchingVerts
  have h2Mle : 2 * M.card ≤ Fintype.card V := hM.two_mul_card_le_card
  have hNcard : N.card = Fintype.card V - 2 * M.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardVM]
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱcard, hℱ⟩ := H.exists_finset_card_eq_geodesicPackingNum
    have hLcard : Fintype.card L = 2 * (Fintype.card V - M.card) := by
      have hsum : Fintype.card L = ∑ v : V, if v ∈ edgeMatchingVerts M then 1 else 2 := by
        simp [L, matchingLeafCount_def]
      rw [hsum, Finset.sum_ite]
      have h1 : (Finset.univ.filter (· ∈ edgeMatchingVerts M)) = edgeMatchingVerts M := by
        ext v; simp
      have h2 : (Finset.univ.filter (· ∉ edgeMatchingVerts M)) = N := by ext v; simp [N]
      rw [h1, h2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hcardVM, hNcard]
      omega
    have hends : ∀ p ∈ ℱ, ∃ a b : L, a ≠ b ∧ p.1 = Sum.inr a ∧ p.2.1 = Sum.inr b := fun p hp ↦ by
      obtain ⟨a, b, hab, ha, hb, -⟩ := matchingLeafAttach_endpoints_inr hM (hℱ.1 p hp)
      exact ⟨a, b, hab, ha, hb⟩
    choose la lb hne hla hlb using hends
    let leafPair : (Σ x y : V ⊕ L, H.Walk x y) → Finset L :=
      fun p ↦ if hp : p ∈ ℱ then {la p hp, lb p hp} else ∅
    have hpair_card : ∀ p ∈ ℱ, (leafPair p).card = 2 := fun p hp ↦ by
      simp only [leafPair, hp, ↓reduceDIte]; exact Finset.card_pair (hne p hp)
    have hpair_mem : ∀ p ∈ ℱ, ∀ ℓ ∈ leafPair p, Sum.inr ℓ ∈ p.2.2.support := fun p hp ℓ hℓ ↦ by
      simp only [leafPair, hp, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl
      · exact hla p hp ▸ p.2.2.start_mem_support
      · exact hlb p hp ▸ p.2.2.end_mem_support
    have hdisj : (ℱ : Set _).PairwiseDisjoint leafPair := fun p hp q hq hpq ↦
      Finset.disjoint_left.mpr fun ℓ hℓp hℓq ↦
        hℱ.2 hp hq hpq (Sum.inr ℓ) (hpair_mem p hp ℓ hℓp) (hpair_mem q hq ℓ hℓq)
    have hmul : 2 * ℱ.card ≤ Fintype.card L := by
      calc 2 * ℱ.card = ∑ p ∈ ℱ, (leafPair p).card := by
            rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = (ℱ.biUnion leafPair).card := (Finset.card_biUnion hdisj).symm
        _ ≤ Fintype.card L := Finset.card_le_univ _
    dsimp only [H] at hℱcard; omega
  · obtain ⟨ℱ₁, hℱ₁card, hℱ₁, hproj₁⟩ := exists_edgeWalk_packing (one_le_matchingLeafCount M) hM
    let nonMatchWalk (u : {u // u ∈ N}) : Σ x y : V ⊕ L, H.Walk x y :=
      have hcnt : matchingLeafCount M u.1 = 2 :=
        matchingLeafCount_of_notMem (Finset.mem_sdiff.mp u.2).2
      ⟨Sum.inr ⟨u.1, ⟨0, by omega⟩⟩, Sum.inr ⟨u.1, ⟨1, by omega⟩⟩,
        liftAttachPendantsWalk (B := G) (count := matchingLeafCount M)
          ⟨u.1, ⟨0, by omega⟩⟩ ⟨u.1, ⟨1, by omega⟩⟩ .nil⟩
    have hnon_proj : ∀ (u : {u // u ∈ N}) (z : V ⊕ L),
        z ∈ (nonMatchWalk u).2.2.support → attachPendantsProj z = u.1 := fun u z hz ↦ by
      dsimp only [nonMatchWalk] at hz
      rw [support_liftAttachPendantsWalk] at hz
      simp only [Walk.support_nil, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> rfl
    let ℱ₂ : Finset (Σ x y : V ⊕ L, H.Walk x y) := N.attach.map
      ⟨nonMatchWalk, fun _ _ h ↦ Subtype.ext <| by
        simpa [nonMatchWalk] using congrArg Sigma.fst (Sum.inr.inj (congrArg Sigma.fst h))⟩
    have hℱ₂ : H.IsGeodesicPacking (ℱ₂ : Set _) := by
      rw [isGeodesicPacking_def]
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq z hzp hzq ↦ ?_⟩
      · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
        have hcnt : matchingLeafCount M u.1 = 2 :=
          matchingLeafCount_of_notMem (Finset.mem_sdiff.mp u.2).2
        have hpne : (⟨u.1, ⟨0, by omega⟩⟩ : L) ≠ ⟨u.1, ⟨1, by omega⟩⟩ := fun h ↦ by
          simpa using congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h).2)
        exact isMaximalGeodesic_liftAttachPendantsWalk (B := G) (count := matchingLeafCount M)
          hpne Walk.isGeodesic_nil
      · obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
        obtain ⟨u₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq)
        exact hpq (congrArg nonMatchWalk
          (Subtype.ext ((hnon_proj u₁ z hzp).symm.trans (hnon_proj u₂ z hzq))))
    have hproj₂ : ∀ p ∈ ℱ₂, ∀ z ∈ p.2.2.support, attachPendantsProj z ∈ N := fun p hp z hz ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hp; exact hnon_proj u z hz ▸ u.2
    obtain ⟨ℱ, hℱcard, hℱ⟩ := exists_isGeodesicPacking_card_add_of_proj_disjoint
      disjoint_sdiff_self_right hℱ₁ hℱ₂ hproj₁ hproj₂
    have hcard_eq : ℱ.card = Fintype.card V - M.card := by
      rw [hℱcard, hℱ₁card, Finset.card_map, Finset.card_attach, hNcard]; omega
    exact hcard_eq ▸ H.card_le_geodesicPackingNum hℱ

/-- Given a matching `M` of `G` and an independent set `M' ⊆ edgeMatchingVerts M` in `G`, the
base vertices outside `M'` (namely
`(Finset.univ \ edgeMatchingVerts M) ∪ (edgeMatchingVerts M \ M')`, which equals
`Finset.univ \ M'`) form a geodesic transversal of `matchingLeafAttach G M` under `Sum.inl`. -/
theorem cla_claim1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) {M' : Finset V}
    (hsub : M' ⊆ edgeMatchingVerts M) (hind : G.IsIndepSet (M' : Set V)) :
    (matchingLeafAttach G M).IsGeodesicTransversal
      (Sum.inl '' ((Finset.univ \ M' : Finset V) : Set V)) := by
  rw [matchingLeafAttach_def, isGeodesicTransversal_def]
  intro x y q hq
  obtain ⟨⟨u, i⟩, ⟨v, j⟩, hpne, -, -, hp_mem, -, hedge⟩ := matchingLeafAttach_endpoints_inr hM hq
  by_cases hpM' : u ∈ M'
  · have hcnt : matchingLeafCount M u = 1 := matchingLeafCount_of_mem (hsub hpM')
    have hne : u ≠ v := fun heq ↦ by
      subst heq
      exact hpne (Sigma.ext rfl (heq_of_eq (Fin.ext (by
        have hi := i.isLt; have hj := j.isLt; dsimp only; omega))))
    obtain ⟨w, huw, hw_mem⟩ := hedge hne
    have hwM' : w ∉ M' := fun hw ↦ hind hpM' hw huw.ne huw
    exact ⟨Sum.inl w, hw_mem, w, by simp [hwM'], rfl⟩
  · exact ⟨Sum.inl u, hp_mem, u, by simp [hpM'], rfl⟩

/-- A subset `M' ⊆ edgeMatchingVerts M` selecting exactly one endpoint from each edge of a matching
`M` has cardinality equal to `M.card`. -/
theorem card_eq_of_forall_card_inter_eq_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) {M' : Finset V}
    (hsub : M' ⊆ edgeMatchingVerts M) (huniq : ∀ e ∈ M, (e.toFinset ∩ M').card = 1) :
    M'.card = M.card := by
  have hbi : M' = M.biUnion fun e ↦ e.toFinset ∩ M' := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter, Sym2.mem_toFinset]
    exact ⟨fun hv ↦ let ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp (hsub hv); ⟨e, heM, hve, hv⟩,
      fun ⟨_, _, _, hv⟩ ↦ hv⟩
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint fun e ↦ e.toFinset ∩ M' :=
    fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      Set.disjoint_left.mp (hM.2 he₁ he₂ hne)
        (Sym2.mem_toFinset.mp (Finset.mem_inter.mp hv₁).1)
        (Sym2.mem_toFinset.mp (Finset.mem_inter.mp hv₂).1)
  rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl huniq]
  simp

/-- If `M` is a matching of a finite simple graph `G` and `M' ⊆ edgeMatchingVerts M` is an
independent set in `G` meeting every edge of `M` in a unique endpoint, then
`(matchingLeafAttach G M).geodesicTransversalNum = Fintype.card V - M.card`. -/
theorem prp_gpackGM_gt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) {M' : Finset V}
    (hsub : M' ⊆ edgeMatchingVerts M) (huniq : ∀ e ∈ M, (e.toFinset ∩ M').card = 1)
    (hind : G.IsIndepSet (M' : Set V)) :
    (matchingLeafAttach G M).geodesicTransversalNum = Fintype.card V - M.card := by
  refine le_antisymm ?_ ?_
  · let S : Finset (V ⊕ Σ v : V, Fin (matchingLeafCount M v)) :=
      (Finset.univ \ M').map ⟨Sum.inl, Sum.inl_injective⟩
    have hScoe : (S : Set (V ⊕ Σ v : V, Fin (matchingLeafCount M v))) =
        Sum.inl '' ((Finset.univ \ M' : Finset V) : Set V) := by ext z; simp [S]
    have hS : (matchingLeafAttach G M).IsGeodesicTransversal
        (S : Set (V ⊕ Σ v : V, Fin (matchingLeafCount M v))) :=
      hScoe ▸ cla_claim1 hM hsub hind
    calc (matchingLeafAttach G M).geodesicTransversalNum ≤ S.card :=
          geodesicTransversalNum_le_of_isGeodesicTransversal hS
      _ = Fintype.card V - M'.card := by
          rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      _ = Fintype.card V - M.card := by rw [card_eq_of_forall_card_inter_eq_one hM hsub huniq]
  · exact (prp_gpackGM_gpack hM).symm.trans_le
      (geodesicPackingNum_le_geodesicTransversalNum _)

/-- Under the hypotheses of `Papers.arxiv_2109_09372.prp_gpackGM_gt`, `matchingLeafAttach G M`
attains equality `geodesicTransversalNum = geodesicPackingNum`. -/
theorem prp_gpackGM_gt_eq_gpack {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) {M' : Finset V}
    (hsub : M' ⊆ edgeMatchingVerts M) (huniq : ∀ e ∈ M, (e.toFinset ∩ M').card = 1)
    (hind : G.IsIndepSet (M' : Set V)) :
    (matchingLeafAttach G M).geodesicTransversalNum =
      (matchingLeafAttach G M).geodesicPackingNum := by
  have hfin : Fintype V := Fintype.ofFinite V
  rw [prp_gpackGM_gt hM hsub huniq hind, prp_gpackGM_gpack hM]

end MatchingLeafAttachment

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `Papers.arxiv_2109_09372.prp_corona_gpack`,
`Papers.arxiv_2109_09372.prp_corona_gt`, and `Papers.arxiv_2109_09372.c_konig` on the bipartite
4-cycle `cycleGraph 4`: `HasNoIsolatedVertices`, `IsBipartite`, `maxMatchingSize = 2`,
`vertexCoverNum.toNat = 2`, and `(cycleGraph 4).coronaK1` satisfies
`geodesicPackingNum = 2 = geodesicTransversalNum`. -/
theorem prp_corona_cycleGraph_four_witness :
    (cycleGraph 4).HasNoIsolatedVertices ∧
      (cycleGraph 4).IsBipartite ∧
      (cycleGraph 4).maxMatchingSize = 2 ∧
      (cycleGraph 4).vertexCoverNum.toNat = 2 ∧
      (cycleGraph 4).coronaK1.geodesicPackingNum = 2 ∧
      (cycleGraph 4).coronaK1.geodesicTransversalNum = 2 ∧
      (cycleGraph 4).coronaK1.geodesicPackingNum =
        (cycleGraph 4).coronaK1.geodesicTransversalNum := by
  have hnoiso : (cycleGraph 4).HasNoIsolatedVertices := fun i ↦
    ⟨i + 1, by fin_cases i <;> decide⟩
  obtain ⟨hbip, hmatch, hvc, _⟩ := cycleGraph_four_konig_witness
  have hgpack := (prp_corona_gpack hnoiso).trans hmatch
  have hgt := (prp_corona_gt hnoiso).trans hvc
  exact ⟨hnoiso, hbip, hmatch, hvc, hgpack, hgt, hgpack.trans hgt.symm⟩

/-- Sharpness witness for `Papers.arxiv_2109_09372.c_konig` on the non-bipartite triangle
`⊤ : SimpleGraph (Fin 3)`: `¬ IsBipartite`, `maxMatchingSize = 1 < 2 = vertexCoverNum.toNat`,
and `(⊤ : SimpleGraph (Fin 3)).coronaK1` exhibits the strict gap
`geodesicPackingNum = 1 < 2 = geodesicTransversalNum`. -/
theorem c_konig_top_fin_three_gap :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).coronaK1.geodesicPackingNum = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).coronaK1.geodesicTransversalNum = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).coronaK1.geodesicPackingNum <
        (⊤ : SimpleGraph (Fin 3)).coronaK1.geodesicTransversalNum := by
  have hnoiso : (⊤ : SimpleGraph (Fin 3)).HasNoIsolatedVertices := fun i ↦
    let ⟨j, hji⟩ := exists_ne i; ⟨j, (top_adj _ _).mpr hji.symm⟩
  obtain ⟨hnbip, hmatch, hvc, _⟩ := completeGraph_fin_three_konig_sharpness
  have hgpack := (prp_corona_gpack hnoiso).trans hmatch
  have hgt := (prp_corona_gt hnoiso).trans hvc
  exact ⟨hnbip, hmatch, hvc, hgpack, hgt, by omega⟩

/-- Non-vacuity witness for `Papers.arxiv_2109_09372.prp_gpackGM_gpack`,
`Papers.arxiv_2109_09372.cla_claim1`, and `Papers.arxiv_2109_09372.prp_gpackGM_gt` on
`cycleGraph 4` with matching `M = {s((0 : Fin 4), 1)}` and independent edge transversal `M' = {0}`:
`Sum.inl '' (Finset.univ \ {0})` is a geodesic transversal and
`matchingLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}` attains
`geodesicPackingNum = 3 = geodesicTransversalNum`. -/
theorem prp_gpackGM_cycleGraph_four_witness :
    (matchingLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).IsGeodesicTransversal
        (Sum.inl '' ((Finset.univ \ ({0} : Finset (Fin 4)) : Finset (Fin 4)) : Set (Fin 4))) ∧
      (matchingLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).geodesicPackingNum = 3 ∧
      (matchingLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).geodesicTransversalNum = 3 ∧
      (matchingLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).geodesicPackingNum =
        (matchingLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).geodesicTransversalNum := by
  let M : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 1)}
  have hM : (cycleGraph 4).IsMatchingSet (M : Set (Sym2 (Fin 4))) := by
    rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, by simp [M]⟩
    have heq : e = s((0 : Fin 4), 1) := by simpa [M] using he
    exact heq ▸ (cycleGraph 4).mem_edgeSet.mpr (by decide)
  let M' : Finset (Fin 4) := {0}
  have hsub : M' ⊆ edgeMatchingVerts M := fun v hv ↦ by
    rw [Finset.mem_singleton.mp hv]
    exact mem_edgeMatchingVerts_iff.mpr ⟨s(0, 1), Finset.mem_singleton_self _, by simp⟩
  have huniq : ∀ e ∈ M, (e.toFinset ∩ M').card = 1 := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]; decide
  have hind : (cycleGraph 4).IsIndepSet (M' : Set (Fin 4)) := fun a ha b hb hab ↦
    (hab ((by simpa [M'] using ha : a = 0).trans (by simpa [M'] using hb : b = 0).symm)).elim
  have hgpack : (matchingLeafAttach (cycleGraph 4) M).geodesicPackingNum = 3 := by
    rw [prp_gpackGM_gpack hM, Fintype.card_fin]; rfl
  have hgt : (matchingLeafAttach (cycleGraph 4) M).geodesicTransversalNum = 3 := by
    rw [prp_gpackGM_gt hM hsub huniq hind, Fintype.card_fin]; rfl
  exact ⟨cla_claim1 hM hsub hind, hgpack, hgt, hgpack.trans hgt.symm⟩

end Witnesses

end Papers.arxiv_2109_09372
