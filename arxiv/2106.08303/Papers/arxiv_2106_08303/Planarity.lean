module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Geneson, Eunjeong Yi, "The distance-k
   dimension of graphs", arXiv:2106.08303v2, https://arxiv.org/abs/2106.08303. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceKMetric
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2106_08303.PlanarCounterexamples

/-!
# Planarity and the Distance-$k$ Dimension of Graphs
Formalizes the planarity implications in Section 4 (`\label{s:planar}`, Figure 1(a)
`\label{fig_planarity}(a)`) of Jesse Geneson and Eunjeong Yi, *The distance-$k$ dimension of
graphs* (`arXiv:2106.08303v2`), on canonical `SimpleGraph` carriers (the constructive
counterexamples using Figure 1(b) and subdivided cliques appear in `PlanarCounterexamples.lean`):
* **Theorem 4.1**: `isTopologicallyPlanar_iff_not_isMinor`
  (and Kuratowski-Wagner equivalence `isKuratowskiPlanar_iff_isWagnerPlanar`).
* **Theorem 4.2(a)**: `not_copy_completeGraph_fin5_of_metricDim_eq_two`,
  `not_copy_completeBipartiteGraph_fin3_of_metricDim_eq_two`.
* **Theorem 4.3(a)**: `fig1aSupergraph_isTopologicallyPlanar`,
  `exists_copy_fig1aSupergraph_of_distKDim_one_eq_two`,
  `isTopologicallyPlanar_of_distKDim_one_eq_two`.
* **Theorem 4.4(a)**: `isTopologicallyPlanar_of_connectedMetricDim_eq_two`.
## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2106_08303
open SimpleGraph
variable {V : Type*}
/-! ### 1. Wagner's Minor-Exclusion Planarity Theorem -/
/-- **Theorem 4.1** (`\label{minor}`, Wagner's planarity theorem): a finite simple graph `G` is
topologically planar (can be drawn in the plane without edge crossings) if and only if neither
`K_5` nor `K_{3,3}` is a minor of `G`. -/
theorem isTopologicallyPlanar_iff_not_isMinor [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔ ¬ IsMinor (completeGraph (Fin 5)) G ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
  (isTopologicallyPlanar_iff_isWagnerPlanar G).trans (isWagnerPlanar_iff G)
/-- Kuratowski-Wagner minor-exclusion equivalence without `[Finite V]`. -/
theorem isKuratowskiPlanar_iff_isWagnerPlanar (G : SimpleGraph V) :
    G.IsKuratowskiPlanar ↔ ¬ IsMinor (completeGraph (Fin 5)) G ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
  (isWagnerPlanar_iff_isKuratowskiPlanar G).symm.trans (isWagnerPlanar_iff G)
/-! ### 2. Metric Dimension $2$ and Forbidden $K_5$ / $K_{3,3}$ Subgraphs -/
private lemma exists_pair_of_sInf_finset_eq_two {P : Set V → Prop}
    (h : sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ P (S : Set V)} = 2) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ P ({u₁, u₂} : Set V) := by
  classical
  obtain ⟨S, hcard, hS⟩ := Nat.sInf_mem (by_contra fun hemp ↦ by
    rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Nat.sInf_empty] at h; omega :
      {m : ℕ | ∃ S : Finset V, S.card = m ∧ P (S : Set V)}.Nonempty)
  obtain ⟨u₁, u₂, hu12, hSeq⟩ := Finset.card_eq_two.mp (hcard.trans h)
  exact ⟨u₁, u₂, hu12, by simpa [hSeq] using hS⟩
private lemma exists_edist_collision_of_prod_lt {G : SimpleGraph V} (s₁ s₂ : V) {P : Finset V}
    (hprod : (P.image (G.edist s₁)).card * (P.image (G.edist s₂)).card < P.card) :
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ G.edist s₁ x = G.edist s₁ y ∧ G.edist s₂ x = G.edist s₂ y := by
  classical
  obtain ⟨x, hx, y, hy, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun z ↦ (G.edist s₁ z, G.edist s₂ z))
    (t := (P.image (G.edist s₁)) ×ˢ (P.image (G.edist s₂))) (by rw [Finset.card_product]; omega)
    (fun z hz ↦ Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem (G.edist s₁) hz, Finset.mem_image_of_mem (G.edist s₂) hz⟩)
  exact ⟨x, hx, y, hy, hne, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
private lemma card_image_le_two_of_const {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (hf : ∀ x ∈ s, ∀ y ∈ s, f x = f y) : (s.image f).card ≤ 2 :=
  (Finset.card_le_one.mpr fun _ ha _ hb ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb; exact hf x hx y hy).trans (by decide)
private lemma card_image_le_two_of_mem_pair {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (u v : β) (hf : ∀ x ∈ s, f x = u ∨ f x = v) : (s.image f).card ≤ 2 :=
  (Finset.card_le_card (t := {u, v}) fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; simp [hf x hx]).trans Finset.card_le_two
private lemma dist_eq_one_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.dist u v = 1 :=
  Nat.cast_injective (h.reachable.coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr h))
private lemma dist_le_add_one_of_adj {G : SimpleGraph V} {s q p : V}
    (hq : G.Reachable s q) (hadj : G.Adj q p) : G.dist s p ≤ G.dist s q + 1 :=
  (hq.dist_triangle_left p).trans_eq (by rw [dist_eq_one_of_adj hadj])
private lemma edist_pair_card_le_four_on_clique {G : SimpleGraph V} (s₁ s₂ : V)
    {C : Finset V} (hC : ∀ ⦃x y : V⦄, x ∈ C → y ∈ C → x ≠ y → G.Adj x y) :
    (∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.edist s₁ x = G.edist s₁ y ∧ G.edist s₂ x = G.edist s₂ y) ∨
      C.card ≤ 4 := by
  classical
  have hrange : ∀ s : V, (C.image (G.edist s)).card ≤ 2 := fun s ↦ by
    by_cases hex : ∃ x₀ ∈ C, G.Reachable s x₀
    · obtain ⟨x₀, hx₀C, hr₀⟩ := hex; have hr : ∀ x ∈ C, G.Reachable s x := fun x hx ↦
        if h : x = x₀ then h ▸ hr₀ else hr₀.trans (hC hx₀C hx (Ne.symm h)).reachable
      have hne : (C.image (G.dist s)).Nonempty := ⟨G.dist s x₀, Finset.mem_image_of_mem _ hx₀C⟩
      let m := (C.image (G.dist s)).min' hne
      obtain ⟨x₁, hx₁C, hx₁eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
      refine card_image_le_two_of_mem_pair C (G.edist s) (m : ℕ∞) ((m + 1 : ℕ) : ℕ∞) fun x hxC ↦ ?_
      rw [← (hr x hxC).coe_dist_eq_edist]
      have hge : m ≤ G.dist s x := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxC)
      have hle : G.dist s x ≤ m + 1 := by
        rcases eq_or_ne x x₁ with rfl | hne; · omega
        change G.dist s x₁ = m at hx₁eq; rw [← hx₁eq]
        exact dist_le_add_one_of_adj (hr x₁ hx₁C) (hC hx₁C hxC hne.symm)
      rcases (by omega : G.dist s x = m ∨ G.dist s x = m + 1) with h | h <;> simp [h]
    · push Not at hex; exact card_image_le_two_of_const C (G.edist s) fun x hx y hy ↦ by
        rw [edist_eq_top_of_not_reachable (hex x hx), edist_eq_top_of_not_reachable (hex y hy)]
  by_cases hle4 : C.card ≤ 4; · exact Or.inr hle4
  exact Or.inl (exists_edist_collision_of_prod_lt s₁ s₂
    (by have := hrange s₁; have := hrange s₂; nlinarith))
/-- **Theorem 4.2(a), first part**: no graph with `G.metricDim = 2` contains $K_5$. -/
theorem not_copy_completeGraph_fin5_of_metricDim_eq_two {G : SimpleGraph V}
    (hdim : G.metricDim = 2) : IsEmpty (Copy (completeGraph (Fin 5)) G) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨s₁, s₂, _, hgen⟩ := exists_pair_of_sInf_finset_eq_two (metricDim_def G ▸ hdim)
  let C : Finset V := Finset.univ.image f.toHom; have hC_card : C.card = 5 := by
    dsimp only [C]; rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]; simp
  rcases edist_pair_card_le_four_on_clique s₁ s₂ (C := C) (fun x y hx hy hne ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact f.toHom.map_adj (fun h ↦ hne (congrArg f h))) with ⟨x, _, y, _, hne, _, _⟩ | hle4
  · obtain ⟨v, hv, hdiff⟩ := hgen hne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> exact hdiff (by assumption)
  · omega
private lemma edist_dichotomy_on_bipartite {G : SimpleGraph V} [DecidableEq V] (s : V)
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    (∀ a₁ ∈ A, ∀ a₂ ∈ A, G.edist s a₁ = G.edist s a₂) ∨
    (∀ b₁ ∈ B, ∀ b₂ ∈ B, G.edist s b₁ = G.edist s b₂) ∨ ((A ∪ B).image (G.edist s)).card ≤ 2 := by
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB; by_cases hreach : G.Reachable s a₀
  · have hreachA : ∀ a ∈ A, G.Reachable s a := fun a ha ↦
      hreach.trans ((hAB a₀ ha₀ b₀ hb₀).reachable.trans (hAB a ha b₀ hb₀).symm.reachable)
    have hreachB : ∀ b ∈ B, G.Reachable s b := fun b hb ↦ hreach.trans (hAB a₀ ha₀ b hb).reachable
    let mA := (A.image (G.dist s)).min' ⟨G.dist s a₀, Finset.mem_image_of_mem _ ha₀⟩
    let mB := (B.image (G.dist s)).min' ⟨G.dist s b₀, Finset.mem_image_of_mem _ hb₀⟩
    obtain ⟨a₁, ha₁, ha₁eq⟩ := Finset.mem_image.mp (Finset.min'_mem (A.image (G.dist s)) _)
    obtain ⟨b₁, hb₁, hb₁eq⟩ := Finset.mem_image.mp (Finset.min'_mem (B.image (G.dist s)) _)
    change G.dist s a₁ = mA at ha₁eq; change G.dist s b₁ = mB at hb₁eq
    have ha_b : ∀ a ∈ A, mA ≤ G.dist s a ∧ G.dist s a ≤ mB + 1 := fun a ha ↦
      ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha),
        by rw [← hb₁eq]; exact dist_le_add_one_of_adj (hreachB b₁ hb₁) (hAB a ha b₁ hb₁).symm⟩
    have hb_b : ∀ b ∈ B, mB ≤ G.dist s b ∧ G.dist s b ≤ mA + 1 := fun b hb ↦
      ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb),
        by rw [← ha₁eq]; exact dist_le_add_one_of_adj (hreachA a₁ ha₁) (hAB a₁ ha₁ b hb)⟩
    have := hb_b b₁ hb₁; have := ha_b a₁ ha₁
    have hconst : ∀ {P : Finset V}, (∀ x ∈ P, G.Reachable s x) → ∀ c,
        (∀ x ∈ P, G.dist s x = c) → ∀ x ∈ P, ∀ y ∈ P, G.edist s x = G.edist s y :=
      fun hrP c hc x hx y hy ↦ by
        rw [← (hrP x hx).coe_dist_eq_edist, ← (hrP y hy).coe_dist_eq_edist, hc x hx, hc y hy]
    by_cases hltA : mB + 1 = mA
    · exact Or.inl (hconst hreachA (mB + 1) fun x hx ↦ by have := ha_b x hx; omega)
    by_cases hltB : mA + 1 = mB
    · exact Or.inr (Or.inl (hconst hreachB (mA + 1) fun x hx ↦ by have := hb_b x hx; omega))
    right; right; refine card_image_le_two_of_mem_pair (A ∪ B) (G.edist s)
      (mA : ℕ∞) ((mA + 1 : ℕ) : ℕ∞) fun x hxAB ↦ ?_
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · rw [← (hreachA x hxA).coe_dist_eq_edist]; have := ha_b x hxA
      rcases (by omega : G.dist s x = mA ∨ G.dist s x = mA + 1) with h | h <;> simp [h]
    · rw [← (hreachB x hxB).coe_dist_eq_edist]; have := hb_b x hxB
      rcases (by omega : G.dist s x = mA ∨ G.dist s x = mA + 1) with h | h <;> simp [h]
  · right; right; exact card_image_le_two_of_const (A ∪ B) (G.edist s) fun x hx y hy ↦ by
      have hall_top : ∀ z ∈ A ∪ B, G.edist s z = ⊤ := fun z hz ↦
        edist_eq_top_of_not_reachable fun hrz ↦ hreach <| by
          rcases Finset.mem_union.mp hz with hzA | hzB
          · exact hrz.trans ((hAB z hzA b₀ hb₀).reachable.trans (hAB a₀ ha₀ b₀ hb₀).symm.reachable)
          · exact hrz.trans (hAB a₀ ha₀ z hzB).symm.reachable
      rw [hall_top x hx, hall_top y hy]
private lemma exists_collision_on_part {G : SimpleGraph V} (s₁ s₂ : V) {P : Finset V}
    (hP : P.card = 3) (h1 : ∀ x ∈ P, ∀ y ∈ P, G.edist s₁ x = G.edist s₁ y)
    (h2 : (P.image (G.edist s₂)).card ≤ 2) :
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ G.edist s₁ x = G.edist s₁ y ∧ G.edist s₂ x = G.edist s₂ y :=
  exists_edist_collision_of_prod_lt s₁ s₂ (by
    have h1' : (P.image (G.edist s₁)).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb; exact h1 x hx y hy
    nlinarith)
private lemma exists_cross_collision_of_const_parts {G : SimpleGraph V} [DecidableEq V] (s₁ s₂ : V)
    {A B : Finset V} (hA : A.card = 3) (hB : B.card = 3) (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (h1A : ∀ a₁ ∈ A, ∀ a₂ ∈ A, G.edist s₁ a₁ = G.edist s₁ a₂)
    (h2B : ∀ b₁ ∈ B, ∀ b₂ ∈ B, G.edist s₂ b₁ = G.edist s₂ b₂) : ∃ x ∈ A ∪ B, ∃ y ∈ A ∪ B, x ≠ y ∧
      G.edist s₁ x = G.edist s₁ y ∧ G.edist s₂ x = G.edist s₂ y := by
  by_cases h1B_le : (B.image (G.edist s₁)).card ≤ 2
  · obtain ⟨x, hx, y, hy, hne, e1, e2⟩ := exists_collision_on_part s₂ s₁ hB h2B h1B_le
    exact ⟨x, Finset.mem_union_right _ hx, y, Finset.mem_union_right _ hy, hne, e2, e1⟩
  by_cases h2A_le : (A.image (G.edist s₂)).card ≤ 2
  · obtain ⟨x, hx, y, hy, hne, e1, e2⟩ := exists_collision_on_part s₁ s₂ hA h1A h2A_le
    exact ⟨x, Finset.mem_union_left _ hx, y, Finset.mem_union_left _ hy, hne, e1, e2⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hex_eq : ∀ (s p₀ : V) (Q : Finset V), (∀ q ∈ Q, G.Adj p₀ q) →
      ¬ (Q.image (G.edist s)).card ≤ 2 →
      G.Reachable s p₀ ∧ ∃ q_star ∈ Q, G.dist s q_star = G.dist s p₀ := by
    intro s p₀ Q hPQ hQ_gt; have hrp : G.Reachable s p₀ := by_contra fun hnr ↦ hQ_gt <|
      card_image_le_two_of_const Q (G.edist s) fun q₁ hq₁ q₂ hq₂ ↦ by
        rw [edist_eq_top_of_not_reachable fun hr ↦ hnr (hr.trans (hPQ q₁ hq₁).symm.reachable),
          edist_eq_top_of_not_reachable fun hr ↦ hnr (hr.trans (hPQ q₂ hq₂).symm.reachable)]
    refine ⟨hrp, by_contra fun hno ↦ hQ_gt ?_⟩; push Not at hno; let c := G.dist s p₀
    refine card_image_le_two_of_mem_pair Q (G.edist s) ((c - 1 : ℕ) : ℕ∞)
      ((c + 1 : ℕ) : ℕ∞) fun q hq ↦ ?_
    have hrq : G.Reachable s q := hrp.trans (hPQ q hq).reachable; rw [← hrq.coe_dist_eq_edist]
    have := dist_le_add_one_of_adj hrp (hPQ q hq)
    have := dist_le_add_one_of_adj hrq (hPQ q hq).symm; have := hno q hq
    rcases (by omega : G.dist s q = c - 1 ∨ G.dist s q = c + 1) with h | h <;> simp [h]
  obtain ⟨hr1, b_star, hb_star, hb_eq⟩ := hex_eq s₁ a₀ B (hAB a₀ ha₀) h1B_le
  obtain ⟨hr2, a_star, ha_star, ha_eq⟩ := hex_eq s₂ b₀ A (fun a ha ↦ (hAB a ha b₀ hb₀).symm) h2A_le
  exact ⟨a_star, Finset.mem_union_left _ ha_star, b_star, Finset.mem_union_right _ hb_star,
    fun h ↦ Finset.disjoint_left.mp hdisj ha_star (h ▸ hb_star),
    by rw [h1A a_star ha_star a₀ ha₀, ← hr1.coe_dist_eq_edist,
      ← (hr1.trans (hAB a₀ ha₀ b_star hb_star).reachable).coe_dist_eq_edist, hb_eq],
    by rw [← (hr2.trans (hAB a_star ha_star b₀ hb₀).symm.reachable).coe_dist_eq_edist,
      ha_eq, h2B b_star hb_star b₀ hb₀, ← hr2.coe_dist_eq_edist]⟩
/-- **Theorem 4.2(a), second part**: no graph with `G.metricDim = 2` contains $K_{3,3}$. -/
theorem not_copy_completeBipartiteGraph_fin3_of_metricDim_eq_two {G : SimpleGraph V}
    (hdim : G.metricDim = 2) : IsEmpty (Copy (completeBipartiteGraph (Fin 3) (Fin 3)) G) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨s₁, s₂, _, hgen⟩ := exists_pair_of_sInf_finset_eq_two (metricDim_def G ▸ hdim)
  let A := Finset.univ.image (f.toHom ∘ Sum.inl); let B := Finset.univ.image (f.toHom ∘ Sum.inr)
  have hA_card : A.card = 3 := by
    dsimp only [A]; rw [Finset.card_image_of_injective _ (f.injective.comp Sum.inl_injective)]; simp
  have hB_card : B.card = 3 := by
    dsimp only [B]; rw [Finset.card_image_of_injective _ (f.injective.comp Sum.inr_injective)]; simp
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxA; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxB
    exact Sum.inl_ne_inr (f.injective (hi.trans hj.symm))
  have hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact f.toHom.map_adj (by simp)
  have hpack : ∀ {P : Finset V}, (∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ G.edist s₁ x = G.edist s₁ y ∧
      G.edist s₂ x = G.edist s₂ y) → False := fun ⟨_, _, _, _, hne, _, _⟩ ↦ by
    obtain ⟨v, hv, hdiff⟩ := hgen hne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> exact hdiff (by assumption)
  have hswap : ∀ {P : Finset V}, (∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ G.edist s₂ x = G.edist s₂ y ∧
      G.edist s₁ x = G.edist s₁ y) → False :=
    fun ⟨x, hx, y, hy, hne, h2, h1⟩ ↦ hpack ⟨x, hx, y, hy, hne, h1, h2⟩
  have hsub_le : ∀ {s : V} {P : Finset V}, P ⊆ A ∪ B →
      ((A ∪ B).image (G.edist s)).card ≤ 2 → (P.image (G.edist s)).card ≤ 2 :=
    fun hsub hle ↦ (Finset.card_le_card (Finset.image_subset_image hsub)).trans hle
  have hposA := Finset.card_pos.mp (by omega : 0 < A.card)
  have hposB := Finset.card_pos.mp (by omega : 0 < B.card)
  rcases edist_dichotomy_on_bipartite s₁ hposA hposB hAB with h1A | h1B | h1AB <;>
    rcases edist_dichotomy_on_bipartite s₂ hposA hposB hAB with h2A | h2B | h2AB
  · exact hpack (exists_collision_on_part s₁ s₂ hA_card h1A (card_image_le_two_of_const A _ h2A))
  · exact hpack (exists_cross_collision_of_const_parts s₁ s₂ hA_card hB_card hdisj hAB h1A h2B)
  · exact hpack (exists_collision_on_part s₁ s₂ hA_card h1A (hsub_le Finset.subset_union_left h2AB))
  · exact hswap (exists_cross_collision_of_const_parts s₂ s₁ hA_card hB_card hdisj hAB h2A h1B)
  · exact hpack (exists_collision_on_part s₁ s₂ hB_card h1B (card_image_le_two_of_const B _ h2B))
  · exact hpack (exists_collision_on_part s₁ s₂ hB_card h1B
      (hsub_le Finset.subset_union_right h2AB))
  · exact hswap (exists_collision_on_part s₂ s₁ hA_card h2A (hsub_le Finset.subset_union_left h1AB))
  · exact hswap (exists_collision_on_part s₂ s₁ hB_card h2B
      (hsub_le Finset.subset_union_right h1AB))
  · exact hpack (exists_edist_collision_of_prod_lt s₁ s₂ (P := A ∪ B)
      (by rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]; nlinarith))
/-! ### 3. Distance-$1$ Dimension $2$ and Planarity (Figure 1(a)) -/
/-- The $6$-vertex supergraph of Figure 1(a): vertices `0, 1` represent
the distance-$1$ resolving pair `u_1, u_2`, and vertices `2, 3, 4, 5` form a $K_4$ representing
the four neighborhood profiles `(1, 0)`, `(1, 1)`, `(0, 1)`, `(0, 0)` wrt `(u_1, u_2)`. -/
def fig1aSupergraph : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ¬ (a = 0 ∧ (b = 4 ∨ b = 5)) ∧ ¬ (b = 0 ∧ (a = 4 ∨ a = 5)) ∧
    ¬ (a = 1 ∧ (b = 2 ∨ b = 5)) ∧ ¬ (b = 1 ∧ (a = 2 ∨ a = 5))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional expansion of `fig1aSupergraph`. -/
theorem fig1aSupergraph_def (a b : Fin 6) :
    fig1aSupergraph.Adj a b ↔ a ≠ b ∧ ¬ (a = 0 ∧ (b = 4 ∨ b = 5)) ∧ ¬ (b = 0 ∧ (a = 4 ∨ a = 5)) ∧
      ¬ (a = 1 ∧ (b = 2 ∨ b = 5)) ∧ ¬ (b = 1 ∧ (a = 2 ∨ a = 5)) := Iff.rfl
private instance instDecidableRelFig1aSupergraphAdj : DecidableRel fig1aSupergraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
/-- The $3$-rd power of the half-line path on `ℕ` (`1 ≤ |m - n| ≤ 3`). -/
private def pathPowerThree : SimpleGraph ℕ where
  Adj m n := m ≠ n ∧ m ≤ n + 3 ∧ n ≤ m + 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
private instance instDecidableRelPathPowerThreeAdj : DecidableRel pathPowerThree.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
private abbrev HitsWindow (S : Set ℕ) (w : ℕ) : Prop := ∃ x ∈ S, w ≤ x ∧ x ≤ w + 2
private lemma walk_mem_window_of_le_of_ge {a b w : ℕ} (p : pathPowerThree.Walk a b)
    (ha : a ≤ w) (hb : w + 2 ≤ b) : ∃ x ∈ p.support, w ≤ x ∧ x ≤ w + 2 := by
  induction p with | nil => omega | @cons x y z hadj q ih =>
    rcases hadj with ⟨_, hxy, hyx⟩; by_cases hyw : y ≤ w
    · obtain ⟨u, hu, h1, h2⟩ := ih hyw hb; exact ⟨u, List.mem_cons_of_mem _ hu, h1, h2⟩
    · by_cases hyw2 : y ≤ w + 2
      · exact ⟨y, List.mem_cons_of_mem _ (Walk.start_mem_support q), by omega, hyw2⟩
      · exact ⟨x, Walk.start_mem_support _, by omega, by omega⟩
private lemma exists_mem_window_of_branch {W : Type*} {H : SimpleGraph W}
    {B : W → Set ℕ} (hB : IsMinorModel H pathPowerThree B) {i : W} {w a b : ℕ}
    (ha : a ∈ B i) (hb : b ∈ B i) (haw : a ≤ w) (hbw : w + 2 ≤ b) : HitsWindow (B i) w := by
  obtain ⟨p⟩ := (hB.connected i) ⟨a, ha⟩ ⟨b, hb⟩; obtain ⟨x, hx, hx1, hx2⟩ :=
    walk_mem_window_of_le_of_ge (p.map (Embedding.induce (B i)).toHom) haw hbw
  rw [Walk.support_map] at hx; obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨y, hy, hx1, hx2⟩
private lemma not_adj_of_branch_separated {W : Type*} {H : SimpleGraph W}
    {B : W → Set ℕ} (hB : IsMinorModel H pathPowerThree B) {i j : W} {w : ℕ}
    (hi : ∀ x ∈ B i, x < w) (hj : ∀ y ∈ B j, w + 3 ≤ y) : ¬ H.Adj i j := fun hadj ↦ by
  obtain ⟨x, hx, y, hy, _, _, _⟩ := hB.exists_adj hadj; have := hi x hx; have := hj y hy; omega
private lemma branch_ge_of_min_gt_of_miss {W : Type*} {H : SimpleGraph W}
    {B : W → Set ℕ} (hB : IsMinorModel H pathPowerThree B) {i : W} {m w : ℕ}
    (hm_mem : m ∈ B i) (hm_gt : w < m) (hmiss : ¬ HitsWindow (B i) w) : ∀ x ∈ B i, w + 3 ≤ x :=
  fun x hx ↦ by_contra fun hlt ↦ hmiss <| if hwx : w ≤ x then ⟨x, hx, hwx, by omega⟩
    else if hm2 : m ≤ w + 1 then ⟨m, hm_mem, by omega, by omega⟩
    else exists_mem_window_of_branch hB hx hm_mem (by omega) (by omega)
private lemma branch_lt_of_min_lt_of_miss {W : Type*} {H : SimpleGraph W}
    {B : W → Set ℕ} (hB : IsMinorModel H pathPowerThree B) {i : W} {m w : ℕ}
    (hm_mem : m ∈ B i) (hm_lt : m < w) (hmiss : ¬ HitsWindow (B i) w) : ∀ x ∈ B i, x < w :=
  fun x hx ↦ by_contra fun hge ↦ hmiss <| if hle : x ≤ w + 2 then ⟨x, hx, by omega, hle⟩
    else exists_mem_window_of_branch hB hm_mem hx (by omega) (by omega)
private lemma miss_window_of_three_hits {W : Type*} {H : SimpleGraph W}
    {B : W → Set ℕ} (hB : IsMinorModel H pathPowerThree B) {w : ℕ}
    {i₀ i₁ i₂ j : W} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (h0j : i₀ ≠ j) (h1j : i₁ ≠ j) (h2j : i₂ ≠ j)
    (hx₀ : HitsWindow (B i₀) w) (hx₁ : HitsWindow (B i₁) w) (hx₂ : HitsWindow (B i₂) w) :
    ¬ HitsWindow (B j) w := by
  obtain ⟨x₀, hx₀B, _, _⟩ := hx₀; obtain ⟨x₁, hx₁B, _, _⟩ := hx₁; obtain ⟨x₂, hx₂B, _, _⟩ := hx₂
  have h01' : x₀ ≠ x₁ := fun h ↦ Set.disjoint_left.mp (hB.disjoint h01) hx₀B (h.symm ▸ hx₁B)
  have h02' : x₀ ≠ x₂ := fun h ↦ Set.disjoint_left.mp (hB.disjoint h02) hx₀B (h.symm ▸ hx₂B)
  have h12' : x₁ ≠ x₂ := fun h ↦ Set.disjoint_left.mp (hB.disjoint h12) hx₁B (h.symm ▸ hx₂B)
  rintro ⟨x, hx, _, _⟩; rcases (by omega : x = x₀ ∨ x = x₁ ∨ x = x₂) with rfl | rfl | rfl <;>
    first | exact Set.disjoint_left.mp (hB.disjoint h0j) hx₀B hx
          | exact Set.disjoint_left.mp (hB.disjoint h1j) hx₁B hx
          | exact Set.disjoint_left.mp (hB.disjoint h2j) hx₂B hx
private lemma exists_sorted_min_branches {W : Type*} [Fintype W] {H : SimpleGraph W}
    {B : W → Set ℕ} (hB : IsMinorModel H pathPowerThree B) {n : ℕ} (hn : Fintype.card W = n) :
    ∃ (m : W → ℕ) (σ : Fin n → W), (∀ i, m i ∈ B i) ∧ (∀ i x, x ∈ B i → m i ≤ x) ∧
      Function.Injective σ ∧ StrictMono (m ∘ σ) := by
  classical
  let m : W → ℕ := fun i ↦ sInf (B i)
  have hm_mem : ∀ i, m i ∈ B i := fun i ↦ Nat.sInf_mem (hB.nonempty i)
  have hm_le : ∀ i x, x ∈ B i → m i ≤ x := fun _ _ hx ↦ Nat.sInf_le hx
  have hm_inj : Function.Injective m := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hB.disjoint hne) (hm_mem i) (hij ▸ hm_mem j)
  let S : Finset ℕ := Finset.univ.image m
  have hScard : S.card = n := by rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, hn]
  let e : Fin n ↪o ℕ := S.orderEmbOfFin hScard
  choose σ hσ_eq using fun r : Fin n ↦ Finset.mem_image.mp (S.orderEmbOfFin_mem hScard r)
  have hmσ : ∀ r : Fin n, m (σ r) = e r := fun r ↦ (hσ_eq r).2
  refine ⟨m, σ, hm_mem, hm_le, fun r₁ r₂ h ↦ e.injective (by rw [← hmσ r₁, ← hmσ r₂, h]),
    fun r₁ r₂ hr ↦ ?_⟩; change m (σ r₁) < m (σ r₂); rw [hmσ, hmσ]; exact e.strictMono hr
private lemma exists_lower_branch_lt_sub_one {W : Type*} {H : SimpleGraph W}
    {B : W → Set ℕ} (hB : IsMinorModel H pathPowerThree B) {m : W → ℕ} (hm_mem : ∀ i, m i ∈ B i)
    {i₀ i₁ : W} (h01 : i₀ ≠ i₁) {z : ℕ} (hm01 : m i₀ < m i₁) (hm1z : m i₁ < z)
    (hlt0 : ∀ x ∈ B i₀, x < z) (hlt1 : ∀ x ∈ B i₁, x < z) :
    (∀ x ∈ B i₀, x < z - 1) ∨ (∀ x ∈ B i₁, x < z - 1) := by
  by_cases hzm1 : z - 1 ∈ B i₀
  · have hmiss1 : ¬ HitsWindow (B i₁) (z - 1) := fun ⟨x, hx, _, _⟩ ↦ Set.disjoint_left.mp
      (hB.disjoint h01) hzm1 ((by have := hlt1 x hx; omega : x = z - 1) ▸ hx)
    have : m i₁ ≠ z - 1 := fun h ↦ hmiss1 ⟨m i₁, hm_mem i₁, by omega, by omega⟩
    exact Or.inr (branch_lt_of_min_lt_of_miss hB (hm_mem i₁) (by omega) hmiss1)
  · exact Or.inl (branch_lt_of_min_lt_of_miss hB (hm_mem i₀) (by omega)
      fun ⟨x, hx, _, _⟩ ↦ hzm1 ((by have := hlt0 x hx; omega : x = z - 1) ▸ hx))
private lemma disjoint_pair_avoided {α : Type*} {A B C : Set α} {x y : α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : ¬ (x ∉ A ∧ y ∉ A)) (hB : ¬ (x ∉ B ∧ y ∉ B)) : x ∉ C ∧ y ∉ C := by
  rw [not_and_or, not_not, not_not] at hA hB
  refine ⟨fun hxC ↦ ?_, fun hyC ↦ ?_⟩ <;> rcases hA with h1 | h1 <;> rcases hB with h2 | h2 <;>
    first | exact Set.disjoint_left.mp hAB h1 h2 | exact Set.disjoint_left.mp hAC h1 ‹_›
          | exact Set.disjoint_left.mp hBC h2 ‹_›
private lemma three_sets_cover_of_step {S₁ S₂ S₃ : Set ℕ} {w hi : ℕ}
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃)
    (hb0 : w ∈ S₁ ∪ S₂ ∪ S₃) (hb1 : w + 1 ∈ S₁ ∪ S₂ ∪ S₃) (hb2 : w + 2 ∈ S₁ ∪ S₂ ∪ S₃)
    (hs1 : ∀ K, w + 2 ≤ K → K < hi → (∀ x, w ≤ x → x ≤ K → x ∈ S₁ ∪ S₂ ∪ S₃) →
      K - 1 ∉ S₁ → K ∉ S₁ → K + 1 ∈ S₁)
    (hs2 : ∀ K, w + 2 ≤ K → K < hi → (∀ x, w ≤ x → x ≤ K → x ∈ S₁ ∪ S₂ ∪ S₃) →
      K - 1 ∉ S₂ → K ∉ S₂ → K + 1 ∈ S₂)
    (hs3 : ∀ K, w + 2 ≤ K → K < hi → (∀ x, w ≤ x → x ≤ K → x ∈ S₁ ∪ S₂ ∪ S₃) →
      K - 1 ∉ S₃ → K ∉ S₃ → K + 1 ∈ S₃) : ∀ n, w ≤ n → n ≤ hi → n ∈ S₁ ∪ S₂ ∪ S₃ := by
  suffices h : ∀ t n, w ≤ n → n ≤ hi → n ≤ w + 2 + t → n ∈ S₁ ∪ S₂ ∪ S₃ from
    fun n hn1 hn2 ↦ h n n hn1 hn2 (by omega)
  intro t; induction t with
  | zero =>
    intro n _ _ _; rcases (by omega : n = w ∨ n = w + 1 ∨ n = w + 2) with rfl | rfl | rfl
    · exact hb0
    · exact hb1
    · exact hb2
  | succ t ih =>
    intro n hn1 hn2 hn3
    by_cases hle : n ≤ w + 2 + t
    · exact ih n hn1 hn2 hle
    have hneq : n = w + 3 + t := by omega
    subst hneq
    set K := w + 2 + t
    have hK1 : K + 1 = w + 3 + t := by omega
    rw [← hK1]
    have ih' : ∀ x, w ≤ x → x ≤ K → x ∈ S₁ ∪ S₂ ∪ S₃ := fun x hx1 hx2 ↦ ih x hx1 (by omega) hx2
    by_cases h1_av : K - 1 ∉ S₁ ∧ K ∉ S₁
    · exact Or.inl (Or.inl (hs1 K (by dsimp only [K]; omega) (by omega) ih' h1_av.1 h1_av.2))
    by_cases h2_av : K - 1 ∉ S₂ ∧ K ∉ S₂
    · exact Or.inl (Or.inr (hs2 K (by dsimp only [K]; omega) (by omega) ih' h2_av.1 h2_av.2))
    obtain ⟨h3Km1, h3K⟩ := disjoint_pair_avoided h12 h13 h23 h1_av h2_av
    exact Or.inr (hs3 K (by dsimp only [K]; omega) (by omega) ih' h3Km1 h3K)
private lemma step_branch_of_avoided {W : Type*} {H : SimpleGraph W} {B : W → Set ℕ}
    (hB : IsMinorModel H pathPowerThree B) {b e : W} {mb K : ℕ} (hK1_pos : 1 ≤ K)
    (hmb_mem : mb ∈ B b) (hmb_le : mb ≤ K) (hadj : H.Adj b e)
    (hge_e : ∀ y ∈ B e, (K - 1) + 3 ≤ y) (hKm1 : K - 1 ∉ B b) (hK : K ∉ B b) : K + 1 ∈ B b := by
  have hmb_lt : mb ≤ K - 1 := by have : mb ≠ K := fun h ↦ hK (h ▸ hmb_mem); omega
  obtain ⟨yb, hyb, hyb_ge⟩ : ∃ y ∈ B b, K - 1 ≤ y := by_contra fun hno ↦
    not_adj_of_branch_separated hB (w := K - 1) (by push Not at hno; exact hno) hge_e hadj
  have : yb ≠ K - 1 := fun h ↦ hKm1 (h ▸ hyb); have : yb ≠ K := fun h ↦ hK (h ▸ hyb)
  obtain ⟨u, hu, _, _⟩ := exists_mem_window_of_branch hB hmb_mem hyb hmb_lt (by omega)
  have : u ≠ K - 1 := fun h ↦ hKm1 (h ▸ hu); have : u ≠ K := fun h ↦ hK (h ▸ hu)
  exact (by omega : u = K + 1) ▸ hu
private lemma miss_of_three_inj {W : Type*} {H : SimpleGraph W}
    {B : W → Set ℕ} (hB : IsMinorModel H pathPowerThree B) {n : ℕ} {σ : Fin n → W}
    (hσ : Function.Injective σ) {w : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : HitsWindow (B (σ a)) w) (hb : HitsWindow (B (σ b)) w) (hc : HitsWindow (B (σ c)) w) :
    ¬ HitsWindow (B (σ d)) w := miss_window_of_three_hits hB (hσ.ne hab) (hσ.ne hac) (hσ.ne hbc)
    (hσ.ne had) (hσ.ne hbd) (hσ.ne hcd) ha hb hc
private lemma not_isMinor_completeGraph_fin5_pathPowerThree :
    ¬ IsMinor (completeGraph (Fin 5)) pathPowerThree := by
  rintro ⟨B, hB⟩; obtain ⟨m, σ, hm_mem, hm_le, hσ_inj, hmono⟩ :=
    exists_sorted_min_branches hB (n := 5) (Fintype.card_fin 5)
  have hlt01 : m (σ 0) < m (σ 1) := hmono (by decide)
  have hlt12 : m (σ 1) < m (σ 2) := hmono (by decide)
  have hlt23 : m (σ 2) < m (σ 3) := hmono (by decide)
  have hlt34 : m (σ 3) < m (σ 4) := hmono (by decide)
  set z := m (σ 2); have hz_eq : z = m (σ 2) := rfl
  have hdisj : ∀ {a b : Fin 5} {x y : ℕ}, a ≠ b → x ∈ B (σ a) → y ∈ B (σ b) → x ≠ y :=
    fun hab hx hy h ↦ Set.disjoint_left.mp (hB.disjoint (hσ_inj.ne hab)) hx (h ▸ hy)
  have hz_hit : HitsWindow (B (σ 2)) z := ⟨z, hm_mem (σ 2), le_rfl, by omega⟩
  have hnot_miss_upper : ∀ j : Fin 5, j = 3 ∨ j = 4 → ¬ HitsWindow (B (σ j)) z → False := by
    intro j hj hmissj; have hgej := branch_ge_of_min_gt_of_miss hB (hm_mem (σ j))
      (by rcases hj with rfl | rfl <;> omega) hmissj
    have hhit_lo : ∀ ℓ : Fin 5, ℓ = 0 ∨ ℓ = 1 → HitsWindow (B (σ ℓ)) z := fun ℓ hℓ ↦ by
      by_contra h0; exact not_adj_of_branch_separated hB
        (branch_lt_of_min_lt_of_miss hB (hm_mem (σ ℓ)) (by rcases hℓ with rfl | rfl <;> omega) h0)
        hgej (hσ_inj.ne (by rcases hℓ with rfl | rfl <;> rcases hj with rfl | rfl <;> decide))
    obtain ⟨x₀, hx₀, _, _⟩ := hhit_lo 0 (Or.inl rfl)
    obtain ⟨x₁, hx₁, _, _⟩ := hhit_lo 1 (Or.inr rfl)
    have := branch_ge_of_min_gt_of_miss hB (hm_mem (σ 3)) (by omega)
      (miss_of_three_inj hB hσ_inj (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hz_hit ⟨x₀, hx₀, ‹_›, ‹_›⟩ ⟨x₁, hx₁, ‹_›, ‹_›⟩)
      (m (σ 3)) (hm_mem (σ 3))
    have := hdisj (by decide : (0 : Fin 5) ≠ 2) hx₀ (hm_mem (σ 2)); have := hz_eq
    have := hdisj (by decide : (1 : Fin 5) ≠ 2) hx₁ (hm_mem (σ 2))
    have := hdisj (by decide : (0 : Fin 5) ≠ 1) hx₀ hx₁
    obtain ⟨ℓ₁, hℓ₁, hz1_mem, ℓ₂, hℓ₂, hz2_mem, hℓ12⟩ :
        ∃ ℓ₁ : Fin 5, (ℓ₁ = 0 ∨ ℓ₁ = 1) ∧ z + 1 ∈ B (σ ℓ₁) ∧
        ∃ ℓ₂ : Fin 5, (ℓ₂ = 0 ∨ ℓ₂ = 1) ∧ z + 2 ∈ B (σ ℓ₂) ∧ ℓ₁ ≠ ℓ₂ := by
      rcases (by omega : x₀ = z + 1 ∨ x₀ = z + 2) with rfl | rfl
      · exact ⟨0, Or.inl rfl, hx₀, 1, Or.inr rfl, (by omega : x₁ = z + 2) ▸ hx₁, by decide⟩
      · exact ⟨1, Or.inr rfl, (by omega : x₁ = z + 1) ▸ hx₁, 0, Or.inl rfl, hx₀, by decide⟩
    have hℓ_ne : ∀ {c : Fin 5}, c = 0 ∨ c = 1 → c ≠ 2 ∧ c ≠ 4 := by rintro c (rfl | rfl) <;> decide
    have hstep5 : ∀ b : Fin 5, (b = 2 ∨ b = ℓ₁ ∨ b = ℓ₂) → ∀ K : ℕ, z + 2 ≤ K →
        (∀ x, z ≤ x → x ≤ K → x ∈ B (σ 2) ∪ B (σ ℓ₁) ∪ B (σ ℓ₂)) →
        K - 1 ∉ B (σ b) → K ∉ B (σ b) → K + 1 ∈ B (σ b) := by
      intro b hb K hK ih hKm1 hK'
      have hm3_ge : K + 1 ≤ m (σ 3) := by_contra fun hlt ↦ by
        rcases ih (m (σ 3)) (by omega) (by omega) with (h | h) | h
        · exact hdisj (by decide : (3 : Fin 5) ≠ 2) (hm_mem (σ 3)) h rfl
        · exact hdisj (by rcases hℓ₁ with rfl | rfl <;> decide : (3 : Fin 5) ≠ ℓ₁)
            (hm_mem (σ 3)) h rfl
        · exact hdisj (by rcases hℓ₂ with rfl | rfl <;> decide : (3 : Fin 5) ≠ ℓ₂)
            (hm_mem (σ 3)) h rfl
      have hmb : m (σ b) ≤ z + 2 := by
        rcases hb with rfl | rfl | rfl
        · omega
        · rcases hℓ₁ with rfl | rfl <;> omega
        · rcases hℓ₂ with rfl | rfl <;> omega
      have hb_ne4 : b ≠ 4 := by
        rcases hb with rfl | rfl | rfl
        · decide
        · exact (hℓ_ne hℓ₁).2
        · exact (hℓ_ne hℓ₂).2
      exact step_branch_of_avoided hB (by omega) (hm_mem (σ b)) (by omega)
        (hσ_inj.ne hb_ne4)
        (fun y hy ↦ by have := hm_le (σ 4) y hy; omega) hKm1 hK'
    rcases three_sets_cover_of_step (hB.disjoint (hσ_inj.ne (hℓ_ne hℓ₁).1.symm))
      (hB.disjoint (hσ_inj.ne (hℓ_ne hℓ₂).1.symm)) (hB.disjoint (hσ_inj.ne hℓ12))
      (Or.inl (Or.inl (hz_eq ▸ hm_mem (σ 2)))) (Or.inl (Or.inr hz1_mem)) (Or.inr hz2_mem)
      (fun K hK _ ih ↦ hstep5 2 (Or.inl rfl) K hK ih)
      (fun K hK _ ih ↦ hstep5 ℓ₁ (Or.inr (Or.inl rfl)) K hK ih)
      (fun K hK _ ih ↦ hstep5 ℓ₂ (Or.inr (Or.inr rfl)) K hK ih)
      (m (σ 4)) (by omega) le_rfl with (h | h) | h <;>
      first | exact hdisj (by decide : (4 : Fin 5) ≠ 2) (hm_mem (σ 4)) h rfl
            | exact hdisj (hℓ_ne ‹_›).2.symm (hm_mem (σ 4)) h rfl
  by_cases hhit3 : HitsWindow (B (σ 3)) z
  · by_cases hhit4 : HitsWindow (B (σ 4)) z
    · have hlt_lo : ∀ c : Fin 5, c = 0 ∨ c = 1 → ∀ x ∈ B (σ c), x < z := fun c hc ↦
        branch_lt_of_min_lt_of_miss hB (hm_mem (σ c)) (by rcases hc with rfl | rfl <;> omega)
          (miss_of_three_inj hB hσ_inj (by decide) (by decide) (by decide)
            (by rcases hc with rfl | rfl <;> decide) (by rcases hc with rfl | rfl <;> decide)
            (by rcases hc with rfl | rfl <;> decide) hz_hit hhit3 hhit4)
      obtain ⟨x₃, hx₃, _, _⟩ := hhit3; obtain ⟨x₄, hx₄, _, _⟩ := hhit4
      have := hm_le (σ 3) x₃ hx₃; have := hm_le (σ 4) x₄ hx₄
      have hge4 : ∀ y ∈ B (σ 4), (z - 1) + 3 ≤ y := fun y hy ↦ by have := hm_le (σ 4) y hy; omega
      rcases exists_lower_branch_lt_sub_one hB hm_mem (hσ_inj.ne (by decide : (0 : Fin 5) ≠ 1))
          hlt01 hlt12 (hlt_lo 0 (Or.inl rfl)) (hlt_lo 1 (Or.inr rfl)) with hlt | hlt <;>
        exact not_adj_of_branch_separated hB hlt hge4 (hσ_inj.ne (by decide))
    · exact hnot_miss_upper 4 (Or.inr rfl) hhit4
  · exact hnot_miss_upper 3 (Or.inl rfl) hhit3
private lemma k33_of_two_nonadj (x a b : Fin 3 ⊕ Fin 3) (hxa_ne : x ≠ a) (hxb_ne : x ≠ b)
    (hab : a ≠ b) (hxa : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x a)
    (hxb : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x b) :
    ∀ y : Fin 3 ⊕ Fin 3, y ≠ x → y ≠ a → y ≠ b →
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a y ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj b y := by
  intro y hyx hya hyb
  rcases x with i | i <;> rcases a with j | j <;> rcases b with k | k <;> rcases y with r | r <;>
    simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
      Sum.isRight_inr, Bool.false_eq_true, not_false_eq_true, not_true_eq_false,
      and_true, and_false, or_false, or_true] at hxa hxb ⊢ <;>
    (fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp_all)
private lemma not_isMinor_completeBipartiteGraph_fin3_pathPowerThree :
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) pathPowerThree := by
  rintro ⟨B, hB⟩
  obtain ⟨m, σ, hm_mem, hm_le, hσ_inj, hmono⟩ := exists_sorted_min_branches hB (n := 6) (by simp)
  generalize hH_eq : completeBipartiteGraph (Fin 3) (Fin 3) = H
  rw [hH_eq] at hB
  have hlt01 : m (σ 0) < m (σ 1) := hmono (by decide)
  have hlt12 : m (σ 1) < m (σ 2) := hmono (by decide)
  have hlt23 : m (σ 2) < m (σ 3) := hmono (by decide)
  have hlt34 : m (σ 3) < m (σ 4) := hmono (by decide)
  have hlt45 : m (σ 4) < m (σ 5) := hmono (by decide)
  generalize hz_eq : m (σ 2) = z; rw [hz_eq] at hlt12 hlt23
  have hdisj : ∀ {a b : Fin 6} {x y : ℕ}, a ≠ b → x ∈ B (σ a) → y ∈ B (σ b) → x ≠ y :=
    fun hab hx hy h ↦ Set.disjoint_left.mp (hB.disjoint (hσ_inj.ne hab)) hx (h ▸ hy)
  have hz_hit : HitsWindow (B (σ 2)) z := ⟨z, hz_eq ▸ hm_mem (σ 2), le_rfl, by omega⟩
  have hadj_window : ∀ {ℓ u : Fin 6}, ℓ = 0 ∨ ℓ = 1 → (u = 3 ∨ u = 4 ∨ u = 5) →
      H.Adj (σ ℓ) (σ u) → ¬ HitsWindow (B (σ u)) z → HitsWindow (B (σ ℓ)) z := by
    intro ℓ u hℓ hu hadj hmissu; by_contra hmissℓ; exact not_adj_of_branch_separated hB
      (branch_lt_of_min_lt_of_miss hB (hm_mem (σ ℓ)) (by rcases hℓ with rfl | rfl <;> omega) hmissℓ)
      (branch_ge_of_min_gt_of_miss hB (hm_mem (σ u))
        (by rcases hu with rfl | rfl | rfl <;> omega) hmissu) hadj
  have hcovered_contra : HitsWindow (B (σ 0)) z → HitsWindow (B (σ 1)) z → False := by
    intro hhit0 hhit1; have := branch_ge_of_min_gt_of_miss hB (hm_mem (σ 3)) (by omega)
      (miss_of_three_inj hB hσ_inj (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hz_hit hhit0 hhit1) (m (σ 3)) (hm_mem (σ 3))
    obtain ⟨x₀, hx₀, _, _⟩ := hhit0; obtain ⟨x₁, hx₁, _, _⟩ := hhit1
    have := hdisj (by decide : (0 : Fin 6) ≠ 2) hx₀ (hm_mem (σ 2))
    have := hdisj (by decide : (0 : Fin 6) ≠ 1) hx₀ hx₁
    have := hdisj (by decide : (1 : Fin 6) ≠ 2) hx₁ (hm_mem (σ 2))
    obtain ⟨ℓ₁, hℓ₁, hz1_mem, ℓ₂, hℓ₂, hz2_mem, hℓ12⟩ : ∃ ℓ₁ : Fin 6, (ℓ₁ = 0 ∨ ℓ₁ = 1) ∧
        z + 1 ∈ B (σ ℓ₁) ∧ ∃ ℓ₂ : Fin 6, (ℓ₂ = 0 ∨ ℓ₂ = 1) ∧ z + 2 ∈ B (σ ℓ₂) ∧ ℓ₁ ≠ ℓ₂ := by
      rcases (by omega : x₀ = z + 1 ∨ x₀ = z + 2) with rfl | rfl
      · exact ⟨0, Or.inl rfl, hx₀, 1, Or.inr rfl, (by omega : x₁ = z + 2) ▸ hx₁, by decide⟩
      · exact ⟨1, Or.inr rfl, (by omega : x₁ = z + 1) ▸ hx₁, 0, Or.inl rfl, hx₀, by decide⟩
    have hℓ_ne : ∀ {c d : Fin 6}, (c = 0 ∨ c = 1) → (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) → c ≠ d := by
      rintro c d (rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
    have hne45 : ∀ {b : Fin 6}, (b = ℓ₁ ∨ b = ℓ₂ ∨ b = 2 ∨ b = 3) → b ≠ 4 ∧ b ≠ 5 := by
      rintro b (rfl | rfl | rfl | rfl) <;>
        first | exact ⟨hℓ_ne ‹_› (by decide), hℓ_ne ‹_› (by decide)⟩ | decide
    have hstep_loc : ∀ {b e : Fin 6} {K : ℕ}, 1 ≤ K → m (σ b) ≤ K → H.Adj (σ b) (σ e) →
        (∀ y ∈ B (σ e), (K - 1) + 3 ≤ y) → K - 1 ∉ B (σ b) → K ∉ B (σ b) → K + 1 ∈ B (σ b) :=
      fun hK1 hmb hadj hge hKm1 hK ↦
        step_branch_of_avoided hB hK1 (hm_mem (σ _)) hmb hadj hge hKm1 hK
    have h3cover : ∀ {b₁ b₂ b₃ : Fin 6} {w : ℕ}, b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
        (∀ b : Fin 6, (b = b₁ ∨ b = b₂ ∨ b = b₃) → b ≠ 4 ∧ b ≠ 5) →
        w + 3 ≤ m (σ 4) → w ∈ B (σ b₁) → w + 1 ∈ B (σ b₂) → w + 2 ∈ B (σ b₃) →
        (∀ b : Fin 6, (b = b₁ ∨ b = b₂ ∨ b = b₃) → H.Adj (σ b) (σ 4) ∨ H.Adj (σ b) (σ 5)) →
        ((∀ b : Fin 6, (b = b₁ ∨ b = b₂ ∨ b = b₃) → H.Adj (σ b) (σ 5)) ∨
          (w ≤ m (σ 3) ∧ b₁ ≠ 3 ∧ b₂ ≠ 3 ∧ b₃ ≠ 3)) → False := by
      intro b₁ b₂ b₃ w h12 h13 h23 hb45 hw4 hm1 hm2 hm3 hadj45 hadj5
      have hnot_u : ∀ u : Fin 6, u = 4 ∨ u = 5 →
          ∀ x ∈ B (σ u), x ∉ B (σ b₁) ∪ B (σ b₂) ∪ B (σ b₃) := fun u hu x hx hmem ↦ by
        rcases hu with rfl | rfl <;> rcases hmem with (h | h) | h
        · exact hdisj (hb45 b₁ (Or.inl rfl)).1.symm hx h rfl
        · exact hdisj (hb45 b₂ (Or.inr (Or.inl rfl))).1.symm hx h rfl
        · exact hdisj (hb45 b₃ (Or.inr (Or.inr rfl))).1.symm hx h rfl
        · exact hdisj (hb45 b₁ (Or.inl rfl)).2.symm hx h rfl
        · exact hdisj (hb45 b₂ (Or.inr (Or.inl rfl))).2.symm hx h rfl
        · exact hdisj (hb45 b₃ (Or.inr (Or.inr rfl))).2.symm hx h rfl
      have hmb_le : ∀ b : Fin 6, (b = b₁ ∨ b = b₂ ∨ b = b₃) → m (σ b) ≤ w + 2 := by
        rintro b (h | h | h) <;> subst b
        · exact (hm_le (σ b₁) w hm1).trans (by omega)
        · exact (hm_le (σ b₂) (w + 1) hm2).trans (by omega)
        · exact hm_le (σ b₃) (w + 2) hm3
      have hstep_b : ∀ b : Fin 6, (b = b₁ ∨ b = b₂ ∨ b = b₃) → ∀ K : ℕ, w + 2 ≤ K →
          (∀ x, w ≤ x → x ≤ K → x ∈ B (σ b₁) ∪ B (σ b₂) ∪ B (σ b₃)) →
          K - 1 ∉ B (σ b) → K ∉ B (σ b) → K + 1 ∈ B (σ b) := by
        intro b hb K hK ih hKm1 hK'; have hmb := hmb_le b hb
        have hm4_ge : K + 1 ≤ m (σ 4) := by_contra fun hlt ↦ hnot_u 4 (Or.inl rfl)
          (m (σ 4)) (hm_mem (σ 4)) (ih (m (σ 4)) (by omega) (by omega))
        have hge5K : ∀ y ∈ B (σ 5), (K - 1) + 3 ≤ y :=
          fun y hy ↦ by have := hm_le (σ 5) y hy; omega
        rcases hadj5 with hall5 | ⟨_, h13', h23', h33'⟩
        · exact hstep_loc (by omega) (by omega) (hall5 b hb) hge5K hKm1 hK'
        · have hm3_ge : K + 1 ≤ m (σ 3) := by_contra fun hlt ↦ by
            rcases ih (m (σ 3)) (by omega) (by omega) with (h | h) | h <;>
              first | exact hdisj h13'.symm (hm_mem (σ 3)) h rfl
                    | exact hdisj h23'.symm (hm_mem (σ 3)) h rfl
                    | exact hdisj h33'.symm (hm_mem (σ 3)) h rfl
          have hge4K : ∀ y ∈ B (σ 4), (K - 1) + 3 ≤ y :=
            fun y hy ↦ by have := hm_le (σ 4) y hy; omega
          rcases hadj45 b hb with h4 | h5
          · exact hstep_loc (by omega) (by omega) h4 hge4K hKm1 hK'
          · exact hstep_loc (by omega) (by omega) h5 hge5K hKm1 hK'
      exact hnot_u 4 (Or.inl rfl) (m (σ 4)) (hm_mem (σ 4))
        (three_sets_cover_of_step (hB.disjoint (hσ_inj.ne h12))
          (hB.disjoint (hσ_inj.ne h13)) (hB.disjoint (hσ_inj.ne h23))
          (Or.inl (Or.inl hm1)) (Or.inl (Or.inr hm2)) (Or.inr hm3)
          (fun K hK _ ih ↦ hstep_b b₁ (Or.inl rfl) K hK ih)
          (fun K hK _ ih ↦ hstep_b b₂ (Or.inr (Or.inl rfl)) K hK ih)
          (fun K hK _ ih ↦ hstep_b b₃ (Or.inr (Or.inr rfl)) K hK ih)
          (m (σ 4)) (by omega) le_rfl)
    by_cases hadj2 : H.Adj (σ 2) (σ 4) ∨ H.Adj (σ 2) (σ 5)
    · have hz3_2 : z + 3 ∈ B (σ 2) := by_contra fun hno ↦ by
        have hlt2 := branch_lt_of_min_lt_of_miss hB (hm_mem (σ 2)) (w := z + 1) (by omega)
          fun ⟨x, hx, _, _⟩ ↦ by
          rcases (by omega : x = z + 1 ∨ x = z + 2 ∨ x = z + 3) with rfl | rfl | rfl
          · exact hdisj (hℓ_ne hℓ₁ (Or.inl rfl)).symm hx hz1_mem rfl
          · exact hdisj (hℓ_ne hℓ₂ (Or.inl rfl)).symm hx hz2_mem rfl
          · exact hno hx
        rcases hadj2 with h4 | h5
        · exact not_adj_of_branch_separated hB hlt2
            (fun y hy ↦ by have := hm_le (σ 4) y hy; omega) h4
        · exact not_adj_of_branch_separated hB hlt2
            (fun y hy ↦ by have := hm_le (σ 5) y hy; omega) h5
      have hk33_iff : ∀ {a b : Fin 3 ⊕ Fin 3}, ¬ H.Adj a b →
          ∀ x : Fin 3 ⊕ Fin 3, H.Adj x a ↔ H.Adj x b := by
        intro a b hno x; rw [← hH_eq] at hno ⊢
        rcases x with _ | _ <;> rcases a with _ | _ <;> rcases b with _ | _ <;>
          simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr,
            Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, not_false_eq_true,
            not_true_eq_false, and_true, and_false, or_false, or_true] at hno ⊢
      by_cases h45 : H.Adj (σ 4) (σ 5)
      · have hadj45_2 : ∀ b : Fin 6, (b = ℓ₁ ∨ b = ℓ₂ ∨ b = 2) →
            H.Adj (σ b) (σ 4) ∨ H.Adj (σ b) (σ 5) := fun b _ ↦ by_contra fun hno ↦ by
          push Not at hno; exact hno.1 ((hk33_iff hno.2 (σ 4)).mpr h45).symm
        have hw4_le : (z + 1) + 3 ≤ m (σ 4) := by omega
        exact h3cover (w := z + 1) hℓ12 (hℓ_ne hℓ₁ (Or.inl rfl)) (hℓ_ne hℓ₂ (Or.inl rfl))
          (fun b hb ↦ hne45 (hb.elim (fun h ↦ Or.inl h)
            (fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl h')) (fun h' ↦ Or.inr (Or.inr (Or.inl h'))))))
          hw4_le hz1_mem hz2_mem hz3_2 hadj45_2
          (Or.inr ⟨by omega, hℓ_ne hℓ₁ (Or.inr (Or.inl rfl)),
            hℓ_ne hℓ₂ (Or.inr (Or.inl rfl)), by decide⟩)
      · have h45_iff := hk33_iff h45
        have h2_4 : H.Adj (σ 2) (σ 4) := hadj2.elim id (h45_iff (σ 2)).mpr
        by_cases hℓ_both : H.Adj (σ ℓ₁) (σ 4) ∧ H.Adj (σ ℓ₂) (σ 4)
        · refine h3cover (w := z + 1) hℓ12 (hℓ_ne hℓ₁ (Or.inl rfl)) (hℓ_ne hℓ₂ (Or.inl rfl))
            (fun b hb ↦ hne45 (hb.elim (fun h ↦ Or.inl h)
              (fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl h'))
                (fun h' ↦ Or.inr (Or.inr (Or.inl h'))))))
            (by omega) hz1_mem hz2_mem hz3_2 (fun b hb ↦ Or.inl (by
              rcases hb with rfl | rfl | rfl <;> [exact hℓ_both.1; exact hℓ_both.2; exact h2_4]))
            (Or.inl fun b hb ↦ (h45_iff (σ b)).mp (by
              rcases hb with rfl | rfl | rfl <;> [exact hℓ_both.1; exact hℓ_both.2; exact h2_4]))
        · obtain ⟨ℓ_ok, ℓ_bad, hℓ_ok, hℓ_bad, hok_adj, hbad_nadj, hok_bad⟩ :
              ∃ ℓ_ok ℓ_bad : Fin 6, (ℓ_ok = 0 ∨ ℓ_ok = 1) ∧ (ℓ_bad = 0 ∨ ℓ_bad = 1) ∧
              H.Adj (σ ℓ_ok) (σ 4) ∧ ¬ H.Adj (σ ℓ_bad) (σ 4) ∧ ℓ_ok ≠ ℓ_bad := by
            by_cases h1 : H.Adj (σ ℓ₁) (σ 4)
            · exact ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, h1, fun h2 ↦ hℓ_both ⟨h1, h2⟩, hℓ12⟩
            · rw [← hH_eq] at h1 h45 ⊢
              have hcls := k33_of_two_nonadj (σ 4) (σ ℓ₁) (σ 5)
                (hσ_inj.ne (hne45 (Or.inl rfl)).1.symm) (hσ_inj.ne (by decide))
                (hσ_inj.ne (hne45 (Or.inl rfl)).2) (fun h ↦ h1 h.symm) h45
              exact ⟨ℓ₂, ℓ₁, hℓ₂, hℓ₁, (hcls (σ ℓ₂) (hσ_inj.ne (hne45 (Or.inr (Or.inl rfl))).1)
                (hσ_inj.ne hℓ12.symm) (hσ_inj.ne (hne45 (Or.inr (Or.inl rfl))).2)).1.symm,
                h1, hℓ12.symm⟩
          have hcls4 := by
            rw [← hH_eq] at hbad_nadj h45
            exact k33_of_two_nonadj (σ 4) (σ ℓ_bad) (σ 5)
              (hσ_inj.ne (hℓ_ne hℓ_bad (by decide)).symm) (hσ_inj.ne (by decide))
              (hσ_inj.ne (hℓ_ne hℓ_bad (by decide))) (fun h ↦ hbad_nadj h.symm) h45
          have h3_4 : H.Adj (σ 3) (σ 4) := by
            rw [← hH_eq]
            exact (hcls4 (σ 3) (hσ_inj.ne (by decide))
              (hσ_inj.ne (hℓ_ne hℓ_bad (by decide)).symm) (hσ_inj.ne (by decide))).1.symm
          have hne_345 : ∀ {b : Fin 6}, (b = 2 ∨ b = ℓ_ok) → b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5 := by
            rintro b (rfl | rfl)
            · exact ⟨by decide, by decide, by decide⟩
            · exact ⟨hℓ_ne hℓ_ok (by decide),
                hℓ_ne hℓ_ok (by decide), hℓ_ne hℓ_ok (by decide)⟩
          have hadj_all : ∀ b : Fin 6, (b = 2 ∨ b = ℓ_ok ∨ b = 3) → H.Adj (σ b) (σ 4) := by
            rintro b (rfl | rfl | rfl)
            · exact h2_4
            · exact hok_adj
            · exact h3_4
          set w := m (σ 3) - 2
          have hw_ge : z + 1 ≤ w := by omega
          have hw4 : w + 3 ≤ m (σ 4) := by omega
          have hhit_w : ∀ c : Fin 6, (c = 2 ∨ c = ℓ_ok) → HitsWindow (B (σ c)) w := by
            intro c hc; by_contra hno
            have hmc : m (σ c) < w := by
              rcases hc with rfl | rfl <;> [omega; rcases hℓ_ok with rfl | rfl <;> omega]
            have hadjc : H.Adj (σ c) (σ 4) := by
              rcases hc with rfl | rfl <;> [exact h2_4; exact hok_adj]
            exact not_adj_of_branch_separated hB
              (branch_lt_of_min_lt_of_miss hB (hm_mem (σ c)) hmc hno)
              (fun y hy ↦ by have := hm_le (σ 4) y hy; omega) hadjc
          obtain ⟨u₂, hu₂, _, _⟩ := hhit_w 2 (Or.inl rfl)
          obtain ⟨u_ok, hu_ok, _, _⟩ := hhit_w ℓ_ok (Or.inr rfl)
          have h2_ne_ok : (2 : Fin 6) ≠ ℓ_ok := (hℓ_ne hℓ_ok (Or.inl rfl)).symm
          have := hdisj h2_ne_ok hu₂ hu_ok
          have := hdisj (by decide : (2 : Fin 6) ≠ 3) hu₂ (hm_mem (σ 3))
          have := hdisj (hℓ_ne hℓ_ok (by decide)) hu_ok (hm_mem (σ 3))
          have hdone3 : ∀ {x y : Fin 6}, (x = 2 ∨ x = ℓ_ok) → (y = 2 ∨ y = ℓ_ok) →
              x ≠ y → w ∈ B (σ x) → w + 1 ∈ B (σ y) → False := fun hx hy hxy hwx hwy ↦
            h3cover hxy (hne_345 hx).1 (hne_345 hy).1
              (fun b hb ↦ by rcases hb with rfl | rfl | rfl <;>
                [exact ⟨(hne_345 hx).2.1, (hne_345 hx).2.2⟩;
                 exact ⟨(hne_345 hy).2.1, (hne_345 hy).2.2⟩; decide])
              hw4 hwx hwy ((by omega : w + 2 = m (σ 3)) ▸ hm_mem (σ 3))
              (fun b hb ↦ Or.inl (hadj_all b (by
                rcases hb with rfl | rfl | rfl
                · exact hx.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
                · exact hy.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
                · exact Or.inr (Or.inr rfl))))
              (Or.inl fun b hb ↦ (h45_iff (σ b)).mp (hadj_all b (by
                rcases hb with rfl | rfl | rfl
                · exact hx.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
                · exact hy.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
                · exact Or.inr (Or.inr rfl))))
          rcases (by omega : u₂ = w ∨ u₂ = w + 1) with rfl | rfl
          · exact hdone3 (Or.inl rfl) (Or.inr rfl) h2_ne_ok hu₂ ((by omega : u_ok = w + 1) ▸ hu_ok)
          · exact hdone3 (Or.inr rfl) (Or.inl rfl) h2_ne_ok.symm
              ((by omega : u_ok = w) ▸ hu_ok) hu₂
    · push Not at hadj2
      have hcls := by
        rw [← hH_eq] at hadj2
        exact k33_of_two_nonadj (σ 2) (σ 4) (σ 5)
          (hσ_inj.ne (by decide : (2 : Fin 6) ≠ 4)) (hσ_inj.ne (by decide : (2 : Fin 6) ≠ 5))
          (hσ_inj.ne (by decide : (4 : Fin 6) ≠ 5)) hadj2.1 hadj2.2
      have hadj5_3 : ∀ b : Fin 6, (b = ℓ₁ ∨ b = ℓ₂ ∨ b = 3) → H.Adj (σ b) (σ 5) := by
        intro b hb
        obtain ⟨hb4, hb5⟩ := hne45 (hb.elim Or.inl
          (fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl h')) (fun h' ↦ Or.inr (Or.inr (Or.inr h')))))
        have hb2 : b ≠ 2 := by
          rcases hb with rfl | rfl | rfl
          · exact hℓ_ne hℓ₁ (Or.inl rfl)
          · exact hℓ_ne hℓ₂ (Or.inl rfl)
          · decide
        rw [← hH_eq]
        exact (hcls (σ b) (hσ_inj.ne hb2) (hσ_inj.ne hb4) (hσ_inj.ne hb5)).2.2.symm
      have hexit3 : ∀ {w : ℕ}, w + 3 ≤ m (σ 4) →
          w ∈ B (σ ℓ₁) → w + 1 ∈ B (σ ℓ₂) → w + 2 ∈ B (σ 3) → False :=
        fun hw4 h1 h2 h3 ↦ h3cover hℓ12 (hℓ_ne hℓ₁ (Or.inr (Or.inl rfl)))
          (hℓ_ne hℓ₂ (Or.inr (Or.inl rfl)))
          (fun b hb ↦ hne45 (hb.elim Or.inl
            (fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl h')) (fun h' ↦ Or.inr (Or.inr (Or.inr h'))))))
          hw4 h1 h2 h3 (fun b hb ↦ Or.inr (hadj5_3 b hb)) (Or.inl hadj5_3)
      have hm3_eq : m (σ 3) = z + 3 := by
        by_contra hne3; have := hdisj (by decide : (0 : Fin 6) ≠ 1) hx₀ hx₁; have := hz_eq
        have h23_adj : H.Adj (σ 2) (σ 3) := by
          rw [← hH_eq]
          exact (hcls (σ 3) (hσ_inj.ne (by decide))
            (hσ_inj.ne (by decide)) (hσ_inj.ne (by decide))).1
        have h1_4 : H.Adj (σ ℓ₁) (σ 4) := by
          rw [← hH_eq]
          exact (hcls (σ ℓ₁) (hσ_inj.ne (hℓ_ne hℓ₁ (Or.inl rfl)))
            (hσ_inj.ne (hne45 (Or.inl rfl)).1) (hσ_inj.ne (hne45 (Or.inl rfl)).2)).2.1.symm
        have h2_4 : H.Adj (σ ℓ₂) (σ 4) := by
          rw [← hH_eq]
          exact (hcls (σ ℓ₂) (hσ_inj.ne (hℓ_ne hℓ₂ (Or.inl rfl))) (hσ_inj.ne
            (hne45 (Or.inr (Or.inl rfl))).1) (hσ_inj.ne (hne45 (Or.inr (Or.inl rfl))).2)).2.1.symm
        have hstep_reach : ∀ {c e : Fin 6} {w : ℕ}, m (σ c) < w → H.Adj (σ c) (σ e) →
            w + 3 ≤ m (σ e) → w ∉ B (σ c) → w + 1 ∉ B (σ c) → w + 2 ∈ B (σ c) := by
          intro c e w hmc hce hme hw0 hw1; by_contra hno2
          exact not_adj_of_branch_separated hB
            (branch_lt_of_min_lt_of_miss hB (hm_mem (σ c)) hmc fun ⟨x, hx, _, _⟩ ↦ by
              rcases (by omega : x = w ∨ x = w + 1 ∨ x = w + 2) with rfl | rfl | rfl <;>
                first | exact hw0 hx | exact hw1 hx | exact hno2 hx)
            (fun y hy ↦ by have := hm_le (σ e) y hy; omega) hce
        have hm3_ge4 : z + 4 ≤ m (σ 3) := by
          have : m (σ 3) ≠ z + 1 := fun h ↦
            hdisj (hℓ_ne hℓ₁ (Or.inr (Or.inl rfl))).symm (h ▸ hm_mem (σ 3)) hz1_mem rfl
          have : m (σ 3) ≠ z + 2 := fun h ↦
            hdisj (hℓ_ne hℓ₂ (Or.inr (Or.inl rfl))).symm (h ▸ hm_mem (σ 3)) hz2_mem rfl
          omega
        have hz3_2 : z + 3 ∈ B (σ 2) := hstep_reach (by omega) h23_adj (by omega)
          (fun h ↦ hdisj (hℓ_ne hℓ₁ (Or.inl rfl)).symm h hz1_mem rfl)
          (fun h ↦ hdisj (hℓ_ne hℓ₂ (Or.inl rfl)).symm h hz2_mem rfl)
        have hper : ∀ k : ℕ, z + 1 + 3 * k ∈ B (σ ℓ₁) ∧ z + 2 + 3 * k ∈ B (σ ℓ₂) ∧
            z + 3 + 3 * k ∈ B (σ 2) ∧ z + 4 + 3 * k ≤ m (σ 3) := by
          intro k
          induction k with
          | zero => exact ⟨hz1_mem, hz2_mem, hz3_2, hm3_ge4⟩
          | succ k ih =>
            obtain ⟨h1, h2, h3, hm3k⟩ := ih
            have h1' : z + 4 + 3 * k ∈ B (σ ℓ₁) := (by omega : z + 2 + 3 * k + 2 = z + 4 + 3 * k) ▸
              hstep_reach (w := z + 2 + 3 * k) (by rcases hℓ₁ with rfl | rfl <;> omega)
                h1_4 (by omega) (fun h ↦ hdisj hℓ12 h h2 (by omega))
                (fun h ↦ hdisj (hℓ_ne hℓ₁ (Or.inl rfl)) h h3 (by omega))
            have : m (σ 3) ≠ z + 4 + 3 * k := fun h ↦
              hdisj (hℓ_ne hℓ₁ (Or.inr (Or.inl rfl))).symm (h ▸ hm_mem (σ 3)) h1' rfl
            have h2' : z + 5 + 3 * k ∈ B (σ ℓ₂) := (by omega : z + 3 + 3 * k + 2 = z + 5 + 3 * k) ▸
              hstep_reach (w := z + 3 + 3 * k) (by rcases hℓ₂ with rfl | rfl <;> omega)
                h2_4 (by omega) (fun h ↦ hdisj (hℓ_ne hℓ₂ (Or.inl rfl)) h h3 (by omega))
                (fun h ↦ hdisj hℓ12.symm h h1' (by omega))
            have : m (σ 3) ≠ z + 5 + 3 * k := fun h ↦
              hdisj (hℓ_ne hℓ₂ (Or.inr (Or.inl rfl))).symm (h ▸ hm_mem (σ 3)) h2' rfl
            by_cases hm3_eq' : m (σ 3) = z + 6 + 3 * k
            · exact absurd (hexit3 (w := z + 4 + 3 * k) (by omega) h1'
                ((by omega : z + 5 + 3 * k = z + 4 + 3 * k + 1) ▸ h2')
                ((by omega : z + 6 + 3 * k = z + 4 + 3 * k + 2) ▸ (hm3_eq' ▸ hm_mem (σ 3)))) id
            · have h3' : z + 6 + 3 * k ∈ B (σ 2) := (by omega : z + 4 + 3 * k + 2 = z + 6 + 3 * k) ▸
                hstep_reach (w := z + 4 + 3 * k) (by omega) h23_adj (by omega)
                  (fun h ↦ hdisj (hℓ_ne hℓ₁ (Or.inl rfl)).symm h h1' (by omega))
                  (fun h ↦ hdisj (hℓ_ne hℓ₂ (Or.inl rfl)).symm h h2' (by omega))
              exact ⟨(by omega : z + 4 + 3 * k = z + 1 + 3 * (k + 1)) ▸ h1',
                (by omega : z + 5 + 3 * k = z + 2 + 3 * (k + 1)) ▸ h2',
                (by omega : z + 6 + 3 * k = z + 3 + 3 * (k + 1)) ▸ h3', by omega⟩
        have := (hper (m (σ 3))).2.2.2; omega
      exact hexit3 (by omega) hz1_mem hz2_mem (hm3_eq ▸ hm_mem (σ 3))
  have htwo_upper_contra : ∀ {j₁ j₂ : Fin 6}, (j₁ = 3 ∨ j₁ = 4 ∨ j₁ = 5) →
      (j₂ = 3 ∨ j₂ = 4 ∨ j₂ = 5) → j₁ < j₂ →
      HitsWindow (B (σ j₁)) z → HitsWindow (B (σ j₂)) z → False := by
    intro j₁ j₂ hj₁ hj₂ hj12 hhit1 hhit2
    have hmiss_lo : ∀ {c : Fin 6}, c = 0 ∨ c = 1 → ¬ HitsWindow (B (σ c)) z := fun {c} hc ↦
      miss_of_three_inj hB hσ_inj (a := (2 : Fin 6)) (b := j₁) (c := j₂) (d := c)
        (by rcases hj₁ with rfl | rfl | rfl <;> decide)
        (by rcases hj₂ with rfl | rfl | rfl <;> decide)
        (by omega) (by rcases hc with rfl | rfl <;> decide)
        (by rcases hj₁ with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;> decide)
        (by rcases hj₂ with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;> decide)
        hz_hit hhit1 hhit2
    obtain ⟨x₁, hx₁, _, _⟩ := hhit1; obtain ⟨x₂, hx₂, _, _⟩ := hhit2
    have hlt0 := branch_lt_of_min_lt_of_miss hB (hm_mem (σ 0)) (by omega) (hmiss_lo (Or.inl rfl))
    have hlt1 := branch_lt_of_min_lt_of_miss hB (hm_mem (σ 1)) (by omega) (hmiss_lo (Or.inr rfl))
    have := hm_le (σ j₁) x₁ hx₁; have := hm_le (σ j₂) x₂ hx₂; have := hmono hj12
    have : z < m (σ j₁) ∧ m (σ 3) = z + 1 ∧ m (σ 4) = z + 2 := by
      rcases hj₁ with rfl | rfl | rfl <;> rcases hj₂ with rfl | rfl | rfl <;> omega
    have hge5 : ∀ y ∈ B (σ 5), z + 3 ≤ y := fun y hy ↦ by have := hm_le (σ 5) y hy; omega
    have hcls := k33_of_two_nonadj (σ 5) (σ 0) (σ 1) (hσ_inj.ne (by decide)) (hσ_inj.ne (by decide))
      (hσ_inj.ne (by decide : (0 : Fin 6) ≠ 1))
      (fun h ↦ not_adj_of_branch_separated hB hlt0 hge5 (hH_eq ▸ h.symm))
      (fun h ↦ not_adj_of_branch_separated hB hlt1 hge5 (hH_eq ▸ h.symm))
    have hzm1 : ∀ c : Fin 6, (∀ x ∈ B (σ c), x < z) → H.Adj (σ c) (σ 4) → z - 1 ∈ B (σ c) :=
      fun c hltc hadjc ↦ by_contra fun hno ↦ not_adj_of_branch_separated hB (w := z - 1)
        (fun x hx ↦ by have := hltc x hx; have : x ≠ z - 1 := fun h ↦ hno (h ▸ hx); omega)
        (fun y hy ↦ by have := hm_le (σ 4) y hy; omega) hadjc
    have hadj4 : H.Adj (σ 5) (σ 4) ∧ H.Adj (σ 0) (σ 4) ∧ H.Adj (σ 1) (σ 4) := by
      rw [← hH_eq]
      exact hcls (σ 4) (hσ_inj.ne (by decide)) (hσ_inj.ne (by decide)) (hσ_inj.ne (by decide))
    exact hdisj (by decide : (0 : Fin 6) ≠ 1) (hzm1 0 hlt0 hadj4.2.1) (hzm1 1 hlt1 hadj4.2.2) rfl
  obtain ⟨u₁, u₂, hu₁, hu₂, hu12, hmissu1, hmissu2⟩ :
      ∃ u₁ u₂ : Fin 6, (u₁ = 3 ∨ u₁ = 4 ∨ u₁ = 5) ∧ (u₂ = 3 ∨ u₂ = 4 ∨ u₂ = 5) ∧ u₁ ≠ u₂ ∧
        ¬ HitsWindow (B (σ u₁)) z ∧ ¬ HitsWindow (B (σ u₂)) z := by
    by_cases h3 : HitsWindow (B (σ 3)) z
    · exact ⟨4, 5, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by decide,
        fun h4 ↦ htwo_upper_contra (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) h3 h4,
        fun h5 ↦ htwo_upper_contra (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) h3 h5⟩
    · by_cases h4 : HitsWindow (B (σ 4)) z
      · exact ⟨3, 5, Or.inl rfl, Or.inr (Or.inr rfl), by decide, h3,
          fun h5 ↦ htwo_upper_contra (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) h4 h5⟩
      · exact ⟨3, 4, Or.inl rfl, Or.inr (Or.inl rfl), by decide, h3, h4⟩
  have hgeu1 := branch_ge_of_min_gt_of_miss hB (hm_mem (σ u₁))
    (by rcases hu₁ with rfl | rfl | rfl <;> omega) hmissu1
  have hgeu2 := branch_ge_of_min_gt_of_miss hB (hm_mem (σ u₂))
    (by rcases hu₂ with rfl | rfl | rfl <;> omega) hmissu2
  have hhit_lo : ∀ ℓ : Fin 6, ℓ = 0 ∨ ℓ = 1 → HitsWindow (B (σ ℓ)) z := by
    intro ℓ hℓ; by_contra hmissℓ; have hltℓ := branch_lt_of_min_lt_of_miss hB (hm_mem (σ ℓ))
      (by rcases hℓ with rfl | rfl <;> omega) hmissℓ
    have hcls := k33_of_two_nonadj _ _ _ (hσ_inj.ne (by rcases hℓ with rfl | rfl <;>
        rcases hu₁ with rfl | rfl | rfl <;> decide))
      (hσ_inj.ne (by rcases hℓ with rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl <;> decide))
      (hσ_inj.ne hu12) (fun h ↦ not_adj_of_branch_separated hB hltℓ hgeu1 (hH_eq ▸ h))
      (fun h ↦ not_adj_of_branch_separated hB hltℓ hgeu2 (hH_eq ▸ h))
    let ℓ' : Fin 6 := if ℓ = 0 then 1 else 0
    let w : Fin 6 := if u₁ ≠ 3 ∧ u₂ ≠ 3 then 3 else if u₁ ≠ 4 ∧ u₂ ≠ 4 then 4 else 5
    have hℓ' : ℓ' = 0 ∨ ℓ' = 1 := by rcases hℓ with rfl | rfl <;> simp [ℓ']
    obtain ⟨hw, hwu1, hwu2⟩ : (w = 3 ∨ w = 4 ∨ w = 5) ∧ w ≠ u₁ ∧ w ≠ u₂ := by
      rcases hu₁ with rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl <;> simp [w]
    obtain ⟨h2_ne_ℓ', h2_ne_w, hℓ'_ne_w⟩ : (2 : Fin 6) ≠ ℓ' ∧ (2 : Fin 6) ≠ w ∧ ℓ' ≠ w := by
      rcases hℓ with rfl | rfl <;> rcases hu₁ with rfl | rfl | rfl <;>
        rcases hu₂ with rfl | rfl | rfl <;> simp [ℓ', w]
    have hne_cls : ∀ {c : Fin 6}, (c = 2 ∨ c = ℓ' ∨ c = w) →
        H.Adj (σ ℓ) (σ c) ∧ H.Adj (σ u₁) (σ c) ∧ H.Adj (σ u₂) (σ c) := by
      have hlo_ne_hi : ∀ {a b : Fin 6}, (a = 0 ∨ a = 1) → (b = 3 ∨ b = 4 ∨ b = 5) → a ≠ b := by
        rintro a b (rfl | rfl) (rfl | rfl | rfl) <;> decide
      rw [← hH_eq]
      rintro c (rfl | rfl | rfl)
      · exact hcls (σ 2) (hσ_inj.ne (by rcases hℓ with rfl | rfl <;> decide))
          (hσ_inj.ne (by rcases hu₁ with rfl | rfl | rfl <;> decide))
          (hσ_inj.ne (by rcases hu₂ with rfl | rfl | rfl <;> decide))
      · exact hcls (σ ℓ') (hσ_inj.ne (by rcases hℓ with rfl | rfl <;> simp [ℓ']))
          (hσ_inj.ne (hlo_ne_hi hℓ' hu₁)) (hσ_inj.ne (hlo_ne_hi hℓ' hu₂))
      · exact hcls (σ w) (hσ_inj.ne (hlo_ne_hi hℓ hw).symm) (hσ_inj.ne hwu1) (hσ_inj.ne hwu2)
    have h2_cls := hne_cls (Or.inl rfl); have hℓ'_cls := hne_cls (Or.inr (Or.inl rfl))
    have hw_cls := hne_cls (Or.inr (Or.inr rfl))
    obtain ⟨x', hx', _, _⟩ := hadj_window hℓ' hu₁ hℓ'_cls.2.1.symm hmissu1
    have hne_u12 : m (σ u₁) ≠ m (σ u₂) := fun h ↦ hu12 (hmono.injective h)
    have hhit2_w1 : HitsWindow (B (σ 2)) (z + 1) := by
      by_contra hno
      have hlt2 := branch_lt_of_min_lt_of_miss hB (hm_mem (σ 2)) (w := z + 1) (by omega) hno
      by_cases hlt12u : m (σ u₁) < m (σ u₂)
      · exact not_adj_of_branch_separated hB (w := z + 1) hlt2
          (fun y hy ↦ by have := hm_le (σ u₂) y hy; have := hgeu1 _ (hm_mem (σ u₁)); omega)
          h2_cls.2.2.symm
      · exact not_adj_of_branch_separated hB (w := z + 1) hlt2
          (fun y hy ↦ by have := hm_le (σ u₁) y hy; have := hgeu2 _ (hm_mem (σ u₂)); omega)
          h2_cls.2.1.symm
    obtain ⟨x₂, hx₂, _, _⟩ := hhit2_w1
    have hmw_le : m (σ w) ≤ z + 2 := by
      by_contra hgt
      exact not_adj_of_branch_separated hB hltℓ (fun y hy ↦ by have := hm_le (σ w) y hy; omega)
        hw_cls.1
    have hmw_gt : z < m (σ w) := by rcases hw with h | h | h <;> rw [h] <;> omega
    have := hdisj h2_ne_ℓ' (hm_mem (σ 2)) hx'; have := hdisj hℓ'_ne_w hx' (hm_mem (σ w))
    have := hdisj h2_ne_ℓ' hx₂ hx'; have := hdisj h2_ne_w hx₂ (hm_mem (σ w))
    have hx2_eq : x₂ = z + 3 := by omega
    have hnot_union : ∀ u : Fin 6, (u = 3 ∨ u = 4 ∨ u = 5) → u ≠ w →
        ∀ x ∈ B (σ u), x ∉ B (σ 2) ∪ B (σ ℓ') ∪ B (σ w) := fun u hu huw x hx hmem ↦ by
      have hu2 : u ≠ 2 := by rcases hu with rfl | rfl | rfl <;> decide
      have huℓ' : u ≠ ℓ' := by rcases hu with rfl | rfl | rfl <;> rcases hℓ' with h | h <;> simp [h]
      rcases hmem with (h | h) | h <;> exact hdisj ‹_› hx h rfl
    have hmℓ'_le : m (σ ℓ') ≤ z + 2 := by rcases hℓ' with h | h <;> rw [h] <;> omega
    have hstep_branch : ∀ b : Fin 6, m (σ b) ≤ z + 2 → H.Adj (σ b) (σ u₁) → H.Adj (σ b) (σ u₂) →
        ∀ K : ℕ, z + 3 ≤ K → (∀ x, z + 1 ≤ x → x ≤ K → x ∈ B (σ 2) ∪ B (σ ℓ') ∪ B (σ w)) →
        K - 1 ∉ B (σ b) → K ∉ B (σ b) → K + 1 ∈ B (σ b) := by
      intro b hmb h1 h2 K hK ih hKm1 hK'
      have hu_ge_K1 : ∀ u : Fin 6, (u = 3 ∨ u = 4 ∨ u = 5) → u ≠ w → (∀ x ∈ B (σ u), z + 3 ≤ x) →
          K + 1 ≤ m (σ u) := fun u hu huw hgeu ↦ by_contra fun hlt_u ↦
        hnot_union u hu huw (m (σ u)) (hm_mem (σ u))
          (ih (m (σ u)) (by have := hgeu _ (hm_mem (σ u)); omega) (by omega))
      have := hu_ge_K1 u₁ hu₁ hwu1.symm hgeu1; have := hu_ge_K1 u₂ hu₂ hwu2.symm hgeu2
      have := fun h ↦ hu12 (hmono.injective h)
      obtain ⟨u_hi, hu_hi, hge_uhi⟩ : ∃ u_hi : Fin 6, (u_hi = u₁ ∨ u_hi = u₂) ∧
          ∀ y ∈ B (σ u_hi), (K - 1) + 3 ≤ y := by
        by_cases hlt12u : m (σ u₁) < m (σ u₂)
        · exact ⟨u₂, Or.inr rfl, fun y hy ↦ by have := hm_le (σ u₂) y hy; omega⟩
        · exact ⟨u₁, Or.inl rfl, fun y hy ↦ by have := hm_le (σ u₁) y hy; omega⟩
      exact step_branch_of_avoided hB (by omega) (hm_mem (σ b)) (by omega)
        (by rcases hu_hi with rfl | rfl <;> assumption) hge_uhi hKm1 hK'
    exact hnot_union u₁ hu₁ hwu1.symm (m (σ u₁)) (hm_mem (σ u₁))
      (three_sets_cover_of_step (hB.disjoint (hσ_inj.ne h2_ne_ℓ'))
        (hB.disjoint (hσ_inj.ne h2_ne_w)) (hB.disjoint (hσ_inj.ne hℓ'_ne_w))
        (by rcases (by omega : x' = z + 1 ∨ m (σ w) = z + 1) with h | h <;>
          [exact Or.inl (Or.inr (h ▸ hx')); exact Or.inr (h ▸ hm_mem (σ w))])
        (by rcases (by omega : x' = z + 2 ∨ m (σ w) = z + 2) with h | h <;>
          [exact Or.inl (Or.inr (h ▸ hx')); exact Or.inr (h ▸ hm_mem (σ w))])
        (Or.inl (Or.inl (hx2_eq ▸ hx₂)))
        (fun K hK _ ih ↦ hstep_branch 2 (by omega) h2_cls.2.1.symm h2_cls.2.2.symm K hK ih)
        (fun K hK _ ih ↦ hstep_branch ℓ' hmℓ'_le hℓ'_cls.2.1.symm hℓ'_cls.2.2.symm K hK ih)
        (fun K hK _ ih ↦ hstep_branch w hmw_le hw_cls.2.1.symm hw_cls.2.2.symm K hK ih)
        (m (σ u₁)) (by have := hgeu1 _ (hm_mem (σ u₁)); omega) le_rfl)
  exact hcovered_contra (hhit_lo 0 (Or.inl rfl)) (hhit_lo 1 (Or.inr rfl))
private lemma pathPowerThree_isWagnerPlanar : pathPowerThree.IsWagnerPlanar :=
  ⟨not_isMinor_completeGraph_fin5_pathPowerThree,
    not_isMinor_completeBipartiteGraph_fin3_pathPowerThree⟩
private lemma fig1aSupergraph_isWagnerPlanar : fig1aSupergraph.IsWagnerPlanar :=
  pathPowerThree_isWagnerPlanar.of_isMinor
    (IsMinor.of_injective_of_adj Fin.val_injective (by decide))
/-- The $6$-vertex supergraph `fig1aSupergraph` of Figure 1(a) is topologically planar. -/
theorem fig1aSupergraph_isTopologicallyPlanar : fig1aSupergraph.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar fig1aSupergraph).mpr fig1aSupergraph_isWagnerPlanar
private lemma two_le_edist_of_not_adj {G : SimpleGraph V} {u x : V} (hne : u ≠ x)
    (hadj : ¬ G.Adj x u) : (2 : ℕ∞) ≤ G.edist u x := by
  by_contra hlt; have hle1 : G.edist u x ≤ 1 := Order.le_of_lt_succ (not_le.mp hlt)
  rcases eq_or_ne (G.edist u x) 0 with h0 | hne0
  · exact hne (SimpleGraph.edist_eq_zero_iff.mp h0)
  · exact hadj (edist_eq_one_iff_adj.mp (le_antisymm hle1 (Order.one_le_iff_ne_zero.mpr hne0))).symm
/-- **Theorem 4.3(a), structural embedding (Figure 1(a))**: every simple graph `G` with
`G.distKDim 1 = 2` embeds as a subgraph of the $6$-vertex planar graph `fig1aSupergraph`. -/
theorem exists_copy_fig1aSupergraph_of_distKDim_one_eq_two {G : SimpleGraph V}
    (hdim : G.distKDim 1 = 2) : Nonempty (Copy G fig1aSupergraph) := by
  classical
  obtain ⟨u₁, u₂, hu12, hgen⟩ := exists_pair_of_sInf_finset_eq_two (distKDim_def G 1 ▸ hdim)
  let p : V → Fin 6 := fun x ↦
    if G.Adj x u₁ then (if G.Adj x u₂ then 3 else 2) else (if G.Adj x u₂ then 4 else 5)
  let f : V → Fin 6 := fun x ↦ if x = u₁ then 0 else if x = u₂ then 1 else p x
  have hp_ge2 : ∀ x : V, p x ≠ 0 ∧ p x ≠ 1 := fun x ↦ by dsimp only [p]; split_ifs <;> decide
  have hf_u1 : f u₁ = 0 := by dsimp only [f]; exact ite_eq_left rfl
  have hf_u2 : f u₂ = 1 := by dsimp only [f]; rw [ite_eq_right hu12.symm, ite_eq_left rfl]
  have hf_other : ∀ {x : V}, x ≠ u₁ → x ≠ u₂ → f x = p x := fun hx1 hx2 ↦ by
    dsimp only [f]; rw [ite_eq_right hx1, ite_eq_right hx2]
  have hed1 : ∀ {u x : V}, u ≠ x → G.edistK 1 u x = (if G.Adj x u then 1 else 2) := by
    intro u x hux
    simp only [edistK_def]
    by_cases hadj : G.Adj x u
    · rw [edist_eq_one_iff_adj.mpr hadj.symm, ite_eq_left hadj]; norm_num
    · rw [min_eq_right (by norm_num; exact two_le_edist_of_not_adj hux hadj), ite_eq_right hadj]
      norm_num
  have hnot_u : ∀ {x y : V}, x ≠ y → f x = f y → x ≠ u₁ ∧ x ≠ u₂ := by
    intro x y hne hxy
    refine ⟨fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩
    · rw [hx1, hf_u1] at hxy
      by_cases hy2 : y = u₂
      · rw [hy2, hf_u2] at hxy; cases hxy
      · exact (hp_ge2 y).1 ((hf_other (hx1 ▸ Ne.symm hne) hy2).symm.trans hxy.symm)
    · rw [hx2, hf_u2] at hxy
      by_cases hy1 : y = u₁
      · rw [hy1, hf_u1] at hxy; cases hxy
      · exact (hp_ge2 y).2 ((hf_other hy1 (hx2 ▸ Ne.symm hne)).symm.trans hxy.symm)
  have hf_inj : Function.Injective f := fun x y hxy ↦ by_contra fun hne_xy ↦ by
    obtain ⟨hxu1, hxu2⟩ := hnot_u hne_xy hxy
    obtain ⟨hyu1, hyu2⟩ := hnot_u (Ne.symm hne_xy) hxy.symm
    rw [hf_other hxu1 hxu2, hf_other hyu1 hyu2] at hxy
    have hadj_eq : (G.Adj x u₁ ↔ G.Adj y u₁) ∧ (G.Adj x u₂ ↔ G.Adj y u₂) := by
      dsimp only [p] at hxy; split_ifs at hxy <;> simp_all
    obtain ⟨v, hv, hdiff⟩ := hgen hne_xy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv; rcases hv with rfl | rfl
    · exact hdiff (by rw [hed1 hxu1.symm, hed1 hyu1.symm]; simp [hadj_eq.1])
    · exact hdiff (by rw [hed1 hxu2.symm, hed1 hyu2.symm]; simp [hadj_eq.2])
  refine ⟨{ toHom := { toFun := f, map_rel' := fun {x y} hadj ↦ ?_ }, injective' := hf_inj }⟩
  have hsymm_adj : ∀ {a b : V}, G.Adj a b → (a = u₁ ∨ a = u₂) → b ≠ u₁ → b ≠ u₂ →
      fig1aSupergraph.Adj (f a) (f b) := by
    rintro a b hab (rfl | rfl) hb1 hb2
    · rw [hf_u1, hf_other hb1 hb2]; dsimp only [p]; rw [ite_eq_left hab.symm]; split_ifs <;> decide
    · rw [hf_u2, hf_other hb1 hb2]; dsimp only [p]
      split_ifs <;> first | exact absurd hab.symm ‹_› | decide
  by_cases hxu : x = u₁ ∨ x = u₂ <;> by_cases hyu : y = u₁ ∨ y = u₂
  · rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl <;>
      first | exact absurd rfl hadj.ne | (rw [hf_u1, hf_u2]; decide)
  · rw [not_or] at hyu; exact hsymm_adj hadj hxu hyu.1 hyu.2
  · rw [not_or] at hxu; exact (hsymm_adj hadj.symm hyu hxu.1 hxu.2).symm
  · rw [not_or] at hxu hyu; have hne_f : f x ≠ f y := hf_inj.ne hadj.ne
    rw [hf_other hxu.1 hxu.2, hf_other hyu.1 hyu.2] at hne_f ⊢; dsimp only [p] at hne_f ⊢
    split_ifs at hne_f ⊢ <;> first | exact absurd rfl hne_f | decide
/-- **Theorem 4.3(a)**: `G.distKDim 1 = 2` implies topologically
planar. -/
theorem isTopologicallyPlanar_of_distKDim_one_eq_two {G : SimpleGraph V} (h : G.distKDim 1 = 2) :
    G.IsTopologicallyPlanar :=
  have ⟨f⟩ := exists_copy_fig1aSupergraph_of_distKDim_one_eq_two h
  f.isTopologicallyPlanar fig1aSupergraph_isTopologicallyPlanar
/-! ### 4. Connected Metric Dimension and Theorem 4.4(a) -/
private lemma adj_of_connected_pair {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hconn : (G.induce ({u, v} : Set V)).Connected) : G.Adj u v := by
  obtain ⟨p⟩ := hconn ⟨u, Or.inl rfl⟩ ⟨v, Or.inr rfl⟩
  cases p with | nil => exact absurd rfl huv | @cons _ w _ hadj _ =>
    rcases w with ⟨w, hw | hw⟩ <;> subst hw <;> first | exact absurd rfl (Adj.ne hadj) | exact hadj
/-- `pathPowerThree` augmented with a single isolated vertex `none`. -/
private def withIsolatedPathPowerThree : SimpleGraph (Option ℕ) where
  Adj x y := ∃ m n, x = some m ∧ y = some n ∧ pathPowerThree.Adj m n
  symm := ⟨by rintro _ _ ⟨m, n, rfl, rfl, h⟩; exact ⟨n, m, rfl, rfl, h.symm⟩⟩
  loopless := ⟨by rintro _ ⟨m, n, rfl, h, hadj⟩; exact hadj.1 (Option.some.inj h)⟩
private lemma isMinor_pathPowerThree_of_connected_of_card_gt_one {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.Connected) (hcard : 1 < Fintype.card W)
    (hminor : IsMinor H withIsolatedPathPowerThree) : IsMinor H pathPowerThree := by
  obtain ⟨B, hB⟩ := hminor; have hnone_not : ∀ u : W, none ∉ B u := fun u hnone ↦ by
    have ⟨v, hvu⟩ : ∃ v : W, v ≠ u := by_contra fun hall ↦ by
      push Not at hall; exact absurd (Fintype.card_le_one_iff_subsingleton.mpr
        ⟨fun a b ↦ (hall a).trans (hall b).symm⟩) (by omega)
    obtain ⟨p⟩ := hH u v; have ⟨w, hadj⟩ : ∃ w : W, H.Adj u w := by
      cases p with | nil => exact absurd rfl hvu | @cons _ _ _ hadj _ => exact ⟨_, hadj⟩
    obtain ⟨x, hx, _, _, m, _, hx_eq, _, _⟩ := hB.exists_adj hadj
    obtain ⟨z⟩ := (hB.connected u) ⟨none, hnone⟩ ⟨x, hx⟩
    cases z with
    | nil => nomatch hx_eq
    | @cons _ b _ hadj_a _ => rcases hadj_a with ⟨_, _, hnone_eq, _, _⟩; nomatch hnone_eq
  have hne_u : ∀ u : W, ∃ m : ℕ, some m ∈ B u := fun u ↦ by
    obtain ⟨x, hx⟩ := hB.nonempty u
    cases x with | none => exact absurd hx (hnone_not u) | some m => exact ⟨m, hx⟩
  refine ⟨fun u ↦ {m : ℕ | some m ∈ B u}, hne_u, fun u ↦ ?_,
    fun u v huv ↦ Set.disjoint_left.mpr fun m hm1 hm2 ↦
      Set.disjoint_left.mp (hB.disjoint huv) hm1 hm2, fun _ _ hadj ↦ ?_⟩
  · obtain ⟨m₀, hm₀⟩ := hne_u u; have : Nonempty {m : ℕ | some m ∈ B u} := ⟨⟨m₀, hm₀⟩⟩
    let φ : (withIsolatedPathPowerThree.induce (B u)) →g
        (pathPowerThree.induce {k : ℕ | some k ∈ B u}) :=
      { toFun := fun x ↦ ⟨x.1.getD 0, by
          rcases x with ⟨_ | k, hx⟩
          · exact absurd hx (hnone_not u)
          · exact hx⟩
        map_rel' := by
          rintro ⟨_ | m, hm⟩ ⟨_ | n, hn⟩ ⟨m', n', hm_eq, hn_eq, hmn⟩
          · exact absurd hm (hnone_not u)
          · exact absurd hm (hnone_not u)
          · exact absurd hn (hnone_not u)
          · cases Option.some.inj hm_eq; cases Option.some.inj hn_eq; exact hmn }
    refine ⟨fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨p⟩ := (hB.connected u) ⟨some m, hm⟩ ⟨some n, hn⟩; exact ⟨p.map φ⟩
  · obtain ⟨_, hx, _, hy, m, n, rfl, rfl, hmn⟩ := hB.exists_adj hadj; exact ⟨m, hx, n, hy, hmn⟩
private lemma withIsolatedPathPowerThree_isWagnerPlanar :
    withIsolatedPathPowerThree.IsWagnerPlanar := by
  have hadj : ∀ i j : Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) :=
    fun i j ↦ by simp [completeBipartiteGraph_adj]
  refine ⟨fun h5 ↦ pathPowerThree_isWagnerPlanar.1
      (isMinor_pathPowerThree_of_connected_of_card_gt_one SimpleGraph.connected_top (by simp) h5),
    fun h33 ↦ pathPowerThree_isWagnerPlanar.2
      (isMinor_pathPowerThree_of_connected_of_card_gt_one ⟨fun x y ↦ ?_⟩ (by simp) h33)⟩
  rcases x with i | i <;> rcases y with j | j <;>
    first | exact ⟨Walk.cons (hadj i j) Walk.nil⟩ | exact ⟨Walk.cons (hadj j i).symm Walk.nil⟩
          | exact ⟨Walk.cons (hadj i 0) (Walk.cons (hadj j 0).symm Walk.nil)⟩
          | exact ⟨Walk.cons (hadj 0 i).symm (Walk.cons (hadj 0 j) Walk.nil)⟩
private lemma isWagnerPlanar_of_connectedMetricDim_eq_two {G : SimpleGraph V}
    (hcdim : connectedMetricDim G = 2) : G.IsWagnerPlanar := by
  classical
  obtain ⟨u, v, huv, hgen2, hconn⟩ :=
    exists_pair_of_sInf_finset_eq_two (connectedMetricDim_def G ▸ hcdim)
  have hadj_uv : G.Adj u v := adj_of_connected_pair huv hconn; have hreach_uv := hadj_uv.reachable
  have htri_l : ∀ {a b : V} (c : V), G.Adj a b → G.dist a c ≤ G.dist b c + 1 := fun c hab ↦
    (hab.reachable.dist_triangle_left c).trans_eq (by rw [dist_eq_one_of_adj hab]; omega)
  let f : V → Option ℕ := fun x ↦
    if G.Reachable u x then some (3 * G.dist u x + (G.dist v x + 1 - G.dist u x)) else none
  have hf_inj : Function.Injective f := fun x y hxy ↦ by_contra fun hne_xy ↦ by
    by_cases hux : G.Reachable u x <;> by_cases huy : G.Reachable u y
    · dsimp only [f] at hxy; rw [ite_eq_left hux, ite_eq_left huy] at hxy
      have heq := Option.some.inj hxy; have := htri_l x hadj_uv.symm; have := htri_l x hadj_uv
      have := htri_l y hadj_uv.symm; have := htri_l y hadj_uv; obtain ⟨w, hw, hdiff⟩ := hgen2 hne_xy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl
      · exact hdiff (by rw [← hux.coe_dist_eq_edist, ← huy.coe_dist_eq_edist]; congr 1; omega)
      · exact hdiff (by rw [← (hreach_uv.symm.trans hux).coe_dist_eq_edist,
          ← (hreach_uv.symm.trans huy).coe_dist_eq_edist]; congr 1; omega)
    · dsimp only [f] at hxy; simp [hux, huy] at hxy
    · dsimp only [f] at hxy; simp [hux, huy] at hxy
    · obtain ⟨w, hw, hdiff⟩ := hgen2 hne_xy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl
      · exact hdiff (by rw [edist_eq_top_of_not_reachable hux, edist_eq_top_of_not_reachable huy])
      · exact hdiff (by rw [edist_eq_top_of_not_reachable fun h ↦ hux (hreach_uv.trans h),
          edist_eq_top_of_not_reachable fun h ↦ huy (hreach_uv.trans h)])
  refine withIsolatedPathPowerThree_isWagnerPlanar.of_isMinor
    (IsMinor.of_injective_of_adj hf_inj fun {x y} hadj ↦ ?_)
  have hreach_iff : G.Reachable u x ↔ G.Reachable u y :=
    ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  have hux : G.Reachable u x := by_contra fun hux ↦ hadj.ne <| hf_inj <| by
    dsimp only [f]; rw [ite_eq_right hux, ite_eq_right (mt hreach_iff.mpr hux)]
  have huy : G.Reachable u y := hreach_iff.mp hux
  have := htri_l x hadj_uv.symm; have := htri_l x hadj_uv
  have := htri_l y hadj_uv.symm; have := htri_l y hadj_uv
  have := dist_le_add_one_of_adj hux hadj; have := dist_le_add_one_of_adj huy hadj.symm
  have := dist_le_add_one_of_adj (hreach_uv.symm.trans hux) hadj
  have := dist_le_add_one_of_adj (hreach_uv.symm.trans huy) hadj.symm
  exact ⟨3 * G.dist u x + (G.dist v x + 1 - G.dist u x),
    3 * G.dist u y + (G.dist v y + 1 - G.dist u y),
    by dsimp only [f]; exact ite_eq_left hux, by dsimp only [f]; exact ite_eq_left huy,
    fun heq ↦ hadj.ne (hf_inj (by dsimp only [f]; rw [ite_eq_left hux, ite_eq_left huy, heq])),
    by omega, by omega⟩
/-- **Theorem 4.4(a), first part**: for a finite simple graph `G`, `connectedMetricDim G = 2`
implies topologically planar. -/
theorem isTopologicallyPlanar_of_connectedMetricDim_eq_two [Finite V] {G : SimpleGraph V}
    (hcdim : connectedMetricDim G = 2) : G.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr
    (isWagnerPlanar_of_connectedMetricDim_eq_two hcdim)
end Papers.arxiv_2106_08303
