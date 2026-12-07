module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ConnectedSetExtremal.UnicyclicMin
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.PanDiamondFree
public import Papers.arxiv_2107_11706.OrderSixSaturable
public import Papers.arxiv_2107_11706.SaturatedGraphs

/-!
# Saturable Graphs of Order Less Than Six

This module supplements `Papers.arxiv_2107_11706.SaturatedGraphs` and
`Papers.arxiv_2107_11706.OrderSixSaturable` by formally refuting the Section 5 remark
(`main.tex:1394`) claiming that there exist only seven saturable graphs of order less than six.

We construct ten explicit pairwise non-isomorphic **connected** simple graphs on at most five
vertices (`completeGraph (Fin 1)`, `pathGraph 3`, `pathGraph 4`, `cycleGraph 5`,
`optionStarGraph 4`, the forked tree `y5Graph`, `panGraph 4`, `tadpoleGraph 5`, `bullGraph`, and
`cricketGraph`), verify each is connected and saturable via `isSaturable_of_card_le_six` and a
`4`-TDL obstruction for `SimpleGraph.pawGraph`, and separate all ten pairwise up to graph
isomorphism via vertex count, degree-multiplicity counts, and triangle-freeness (`CliqueFree 3`).

## Main declarations

- `not_hasTotalDiffLabeling_pawGraph_four` (on canonical `SimpleGraph.pawGraph`)
- `connected_optionStarGraph_four`, `isSaturable_optionStarGraph_four` (on `optionStarGraph 4`)
- `isSaturable_panGraph_four` (on canonical `SimpleGraph.panGraph 4`)
- `connected_tadpoleGraph_five`, `isSaturable_tadpoleGraph_five`
  (on canonical `SimpleGraph.tadpoleGraph 5`)
- `y5Graph`, `bullGraph`, `cricketGraph` (with `connected_*` and `isSaturable_*`)
- `connected_completeGraph_one`, `isSaturable_completeGraph_one`,
  `connected_pathGraph_three`, `isSaturable_pathGraph_three`, `connected_cycleGraph_five`
- `exists_ten_connected_saturable_card_lt_six`

## Source correspondence

- Section 5, line 1394 (`main.tex`, *"It is easier to find by
  hand all saturable graphs with order less than six: There exist only seven of them."*):
  `exists_ten_connected_saturable_card_lt_six`.
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph
open PaperLib.SimpleGraph

section SmallSaturableHelpers

private lemma tdl_fintype_check {V : Type*} {k : ℕ} {G : SimpleGraph V} (f : V → ℕ)
    (h1 : ∀ v : V, f v ∈ Set.Icc 1 k)
    (h2 : ∀ p : V × V,
      G.Adj p.1 p.2 → f p.1 ≠ f p.2 ∧ f p.1 ≠ 2 * f p.2 ∧ f p.2 ≠ 2 * f p.1)
    (h3 : ∀ v : V, ∀ p : V × V,
      G.Adj p.1 v → G.Adj v p.2 → p.1 ≠ p.2 → Nat.dist (f p.1) (f v) ≠ Nat.dist (f v) (f p.2)) :
    IsTotalDiffVertexLabeling G k f := by
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  exact ⟨h1, fun u v huv ↦ h2 (u, v) huv, fun u v w huv hvw huw ↦ h3 v (u, w) huv hvw huw⟩

private lemma deg_count_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (d : ℕ) :
    (Finset.univ.filter fun v ↦ G.degree v = d).card =
      (Finset.univ.filter fun w ↦ H.degree w = d).card := by
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) ?_
  · rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, by rw [e.degree_eq v, hv.2]⟩
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    rw [← e.degree_eq (e.symm w), e.apply_symm_apply w, hw.2]

private lemma cliqueFree_three_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.CliqueFree 3 ↔ H.CliqueFree 3 := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · refine h (s.map e.symm.toEquiv.toEmbedding) ⟨?_, by simp [hs.2]⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_map] at ha hb
    rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
    exact e.symm.map_rel_iff.mpr (hs.1 ha' hb' fun heq ↦ hab (congrArg _ heq))
  · refine h (s.map e.toEquiv.toEmbedding) ⟨?_, by simp [hs.2]⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_map] at ha hb
    rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
    exact e.map_rel_iff.mpr (hs.1 ha' hb' fun heq ↦ hab (congrArg _ heq))

private lemma not_iso_of_card_ne {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Fintype.card V ≠ Fintype.card W) : IsEmpty (G ≃g H) :=
  ⟨fun e ↦ h (Fintype.card_congr e.toEquiv)⟩

private lemma not_iso_of_deg_count_ne {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (d : ℕ)
    (h : (Finset.univ.filter fun v ↦ G.degree v = d).card ≠
      (Finset.univ.filter fun w ↦ H.degree w = d).card) :
    IsEmpty (G ≃g H) :=
  ⟨fun e ↦ h (deg_count_eq_of_iso e d)⟩

private lemma not_iso_of_cliqueFree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : ¬ H.CliqueFree 3) : IsEmpty (G ≃g H) :=
  ⟨fun e ↦ hH ((cliqueFree_three_iff_of_iso e).mp hG)⟩

private lemma isSaturable_of_card_five_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 5)
    (hlow : (5 : ℕ∞) ≤ totalDiffChromaticNumber G) {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G 5 f) : IsSaturable G := by
  have hupp : totalDiffChromaticNumber G ≤ 5 :=
    totalDiffChromaticNumber_le_coe_iff.mpr (hasTotalDiffLabeling_iff_vertex.mpr ⟨f, hf⟩)
  exact isSaturable_of_card_le_six (by omega) (by simpa [hcard] using le_antisymm hupp hlow)

end SmallSaturableHelpers

section PawAndOrderFiveGraphs

/-- The canonical `4`-vertex paw graph `SimpleGraph.pawGraph` admits no proper `4`-total
difference labeling. -/
theorem not_hasTotalDiffLabeling_pawGraph_four :
    ¬ HasTotalDiffLabeling SimpleGraph.pawGraph 4 := by
  rw [hasTotalDiffLabeling_iff_vertex]
  rintro ⟨f, hf⟩
  rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
    hasLabelStaircase_iff] at hf
  obtain ⟨hIcc, hne, hnd, hns, hnst⟩ := hf
  have h01 : SimpleGraph.pawGraph.Adj 0 1 := by decide
  have h02 : SimpleGraph.pawGraph.Adj 0 2 := by decide
  have h12 : SimpleGraph.pawGraph.Adj 1 2 := by decide
  have h23 : SimpleGraph.pawGraph.Adj 2 3 := by decide
  have hf0 := Set.mem_Icc.mp (hIcc 0); have hf1 := Set.mem_Icc.mp (hIcc 1)
  have hf2 := Set.mem_Icc.mp (hIcc 2); have hf3 := Set.mem_Icc.mp (hIcc 3)
  have e01 := hne h01; have e02 := hne h02; have e12 := hne h12; have e23 := hne h23
  have d01 : f 0 ≠ 2 * f 1 ∧ f 1 ≠ 2 * f 0 :=
    ⟨fun h ↦ hnd ⟨0, 1, h01, h⟩, fun h ↦ hnd ⟨1, 0, h01.symm, h⟩⟩
  have d02 : f 0 ≠ 2 * f 2 ∧ f 2 ≠ 2 * f 0 :=
    ⟨fun h ↦ hnd ⟨0, 2, h02, h⟩, fun h ↦ hnd ⟨2, 0, h02.symm, h⟩⟩
  have d12 : f 1 ≠ 2 * f 2 ∧ f 2 ≠ 2 * f 1 :=
    ⟨fun h ↦ hnd ⟨1, 2, h12, h⟩, fun h ↦ hnd ⟨2, 1, h12.symm, h⟩⟩
  have d23 : f 2 ≠ 2 * f 3 ∧ f 3 ≠ 2 * f 2 :=
    ⟨fun h ↦ hnd ⟨2, 3, h23, h⟩, fun h ↦ hnd ⟨3, 2, h23.symm, h⟩⟩
  have s03 : f 0 ≠ f 3 := fun h ↦ hns ⟨0, 2, 3, h02, h23, by decide, h⟩
  have s13 : f 1 ≠ f 3 := fun h ↦ hns ⟨1, 2, 3, h12, h23, by decide, h⟩
  have st0 : f 0 + f 3 ≠ 2 * f 2 := fun h ↦ hnst ⟨0, 2, 3, h02, h23, by decide, h⟩
  have st1 : f 1 + f 3 ≠ 2 * f 2 := fun h ↦ hnst ⟨1, 2, 3, h12, h23, by decide, h⟩
  have st2 : f 0 + f 1 ≠ 2 * f 2 := fun h ↦ hnst ⟨0, 2, 1, h02, h12.symm, by decide, h⟩
  omega

private lemma five_le_of_pawGraph_hom {V : Type*} {G : SimpleGraph V}
    (φ : SimpleGraph.pawGraph →g G) (hφ : Function.Injective φ) :
    (5 : ℕ∞) ≤ totalDiffChromaticNumber G := by
  have hgt : (4 : ℕ∞) < totalDiffChromaticNumber SimpleGraph.pawGraph := by
    rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, coe_lt_totalDiffChromaticNumber_iff]
    exact not_hasTotalDiffLabeling_pawGraph_four
  exact Order.add_one_le_of_lt
    (lt_of_lt_of_le hgt (totalDiffChromaticNumber_le_of_injective_hom φ hφ))

/-- The `5`-vertex forked tree `Y_5` (`0-1, 1-2, 2-3, 1-4`). -/
def y5Graph : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5)))
  symm.symm u v h := by rwa [Sym2.eq_swap (a := v) (b := u)]
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

/-- Definitional expansion of `y5Graph` adjacency. -/
lemma y5Graph_def : y5Graph.Adj = fun u v ↦
    s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) := by rfl

@[simp, grind =]
theorem y5Graph_adj (u v : Fin 5) : y5Graph.Adj u v ↔
    s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) := by rfl

/-- Decidable adjacency for `y5Graph`. -/
instance instDecidableRelY5GraphAdj : DecidableRel y5Graph.Adj := fun u v ↦
  inferInstanceAs
    (Decidable (s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(1, 4)} : Finset (Sym2 (Fin 5)))))

private def tadpoleFiveAux : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(3, 4)} : Finset (Sym2 (Fin 5)))
  symm.symm u v h := by rwa [Sym2.eq_swap (a := v) (b := u)]
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

private instance instDecidableRelTadpoleFiveAuxAdj : DecidableRel tadpoleFiveAux.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(3, 4)} : Finset (Sym2 (Fin 5)))))

private def tadpoleFiveIso : tadpoleGraph 5 ≃g tadpoleFiveAux where
  toFun := Quotient.lift (Sum.elim ![0, 1, 2] ![0, 3, 4]) (glueAt_lift_sound rfl)
  invFun := ![gluingInl _ 0, gluingInl _ 1, gluingInl _ 2, gluingInr _ 1, gluingInr _ 2]
  left_inv x := by
    let φ := pointGluingIso (cycleGraph 3) (pathGraph 3) 0 0
    rcases gluingVertex_eq_inl_or_inr φ (show GluingVertex φ from x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · fin_cases a <;> rfl
    · fin_cases b
      · change gluingInl φ 0 = gluingInr φ 0
        rw [← glueAtRoot_eq_inl, glueAtRoot_eq_inr]
      · rfl
      · rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    let φ := pointGluingIso (cycleGraph 3) (pathGraph 3) 0 0
    rcases gluingVertex_eq_inl_or_inr φ (show GluingVertex φ from x) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases gluingVertex_eq_inl_or_inr φ (show GluingVertex φ from y) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · change tadpoleFiveAux.Adj (![0, 1, 2] a) (![0, 1, 2] b) ↔
        (glueAt (cycleGraph 3) (pathGraph 3) 0 0).Adj (gluingInl φ a) (gluingInl φ b)
      rw [glueAt_adj_inl_inl]
      fin_cases a <;> fin_cases b <;> decide
    · change tadpoleFiveAux.Adj (![0, 1, 2] a) (![0, 3, 4] b) ↔
        (glueAt (cycleGraph 3) (pathGraph 3) 0 0).Adj (gluingInl φ a) (gluingInr φ b)
      rw [glueAt_adj_inl_inr]
      fin_cases a <;> fin_cases b <;> decide
    · change tadpoleFiveAux.Adj (![0, 3, 4] a) (![0, 1, 2] b) ↔
        (glueAt (cycleGraph 3) (pathGraph 3) 0 0).Adj (gluingInr φ a) (gluingInl φ b)
      rw [glueAt_adj_inr_inl]
      fin_cases a <;> fin_cases b <;> decide
    · change tadpoleFiveAux.Adj (![0, 3, 4] a) (![0, 3, 4] b) ↔
        (glueAt (cycleGraph 3) (pathGraph 3) 0 0).Adj (gluingInr φ a) (gluingInr φ b)
      rw [glueAt_adj_inr_inr]
      fin_cases a <;> fin_cases b <;> decide

/-- The `5`-vertex bull graph (`K_3` on `{0, 1, 2}` plus edges `{0, 3}` and `{1, 4}`). -/
def bullGraph : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 4)} : Finset (Sym2 (Fin 5)))
  symm.symm u v h := by rwa [Sym2.eq_swap (a := v) (b := u)]
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

/-- Definitional expansion of `bullGraph` adjacency. -/
lemma bullGraph_def : bullGraph.Adj = fun u v ↦
    s(u, v) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) := by rfl

@[simp, grind =]
theorem bullGraph_adj (u v : Fin 5) : bullGraph.Adj u v ↔
    s(u, v) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) := by rfl

/-- Decidable adjacency for `bullGraph`. -/
instance instDecidableRelBullGraphAdj : DecidableRel bullGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 4)} : Finset (Sym2 (Fin 5)))))

/-- The `5`-vertex cricket graph (`K_3` on `{0, 1, 2}` plus edges `{1, 3}` and `{1, 4}`). -/
def cricketGraph : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(1, 4)} : Finset (Sym2 (Fin 5)))
  symm.symm u v h := by rwa [Sym2.eq_swap (a := v) (b := u)]
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

/-- Definitional expansion of `cricketGraph` adjacency. -/
lemma cricketGraph_def : cricketGraph.Adj = fun u v ↦
    s(u, v) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) := by rfl

@[simp, grind =]
theorem cricketGraph_adj (u v : Fin 5) : cricketGraph.Adj u v ↔
    s(u, v) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(1, 4)} : Finset (Sym2 (Fin 5))) := by rfl

/-- Decidable adjacency for `cricketGraph`. -/
instance instDecidableRelCricketGraphAdj : DecidableRel cricketGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(1, 4)} : Finset (Sym2 (Fin 5)))))

/-- `optionStarGraph 4` (`K_{1,4}`) is connected. -/
theorem connected_optionStarGraph_four : (optionStarGraph 4).Connected := ⟨fun u v ↦ by
  have h0 : ∀ x : Option (Fin 4), (optionStarGraph 4).Reachable none x := fun x ↦ by
    rcases x with _ | i
    · exact Reachable.refl none
    · exact (optionStarGraph_adj_none_some 4 i).reachable
  exact (h0 u).symm.trans (h0 v)⟩

/-- `optionStarGraph 4` (`K_{1,4}`) is saturable. -/
theorem isSaturable_optionStarGraph_four : IsSaturable (optionStarGraph 4) := by
  refine isSaturable_of_card_le_six (by simp [Fintype.card_option, Fintype.card_fin]) ?_
  rw [totalDiffChromaticNumber_optionStarGraph]
  have hev : Even 4 := by decide
  simp [hev, Fintype.card_option, Fintype.card_fin]

/-- `y5Graph` is connected. -/
theorem connected_y5Graph : y5Graph.Connected := ⟨fun u v ↦ by
  have h1 : ∀ x : Fin 5, y5Graph.Reachable 1 x := fun x ↦ by
    fin_cases x
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 1
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : y5Graph.Adj 1 2)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact (h1 u).symm.trans (h1 v)⟩

/-- Canonical `SimpleGraph.tadpoleGraph 5` is connected. -/
theorem connected_tadpoleGraph_five : (tadpoleGraph 5).Connected :=
  ((isUnicyclic_def _).mp (isUnicyclic_tadpoleGraph (by decide : 3 ≤ 5))).1

/-- `bullGraph` is connected. -/
theorem connected_bullGraph : bullGraph.Connected := ⟨fun u v ↦ by
  have h0 : ∀ x : Fin 5, bullGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : bullGraph.Adj 0 1)).trans (Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)⟩

/-- `cricketGraph` is connected. -/
theorem connected_cricketGraph : cricketGraph.Connected := ⟨fun u v ↦ by
  have h1 : ∀ x : Fin 5, cricketGraph.Reachable 1 x := fun x ↦ by
    fin_cases x
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 1
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact (h1 u).symm.trans (h1 v)⟩

/-- `y5Graph` is saturable. -/
theorem isSaturable_y5Graph : IsSaturable y5Graph := by
  refine isSaturable_of_card_five_bounds rfl ?_ (tdl_fintype_check ![4, 5, 3, 2, 1]
    (fun v ↦ by fin_cases v <;> decide)
    (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun v ⟨a, b⟩ ↦ by fin_cases v <;> fin_cases a <;> fin_cases b <;> decide))
  have hstar := totalDiffChromaticNumber_optionStarGraph_le_of_neighbors (G := y5Graph)
    (1 : Fin 5) ![0, 2, 4] (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> decide)
  have hodd : ¬ Even 3 := by decide
  simpa [totalDiffChromaticNumber_optionStarGraph, hodd] using hstar

private def panFourLabel : Option (Fin 4) → ℕ
  | none => 4
  | some i => ![1, 3, 2, 5] i

/-- Canonical `SimpleGraph.panGraph 4` (the `5`-vertex banner graph) is saturable. -/
theorem isSaturable_panGraph_four : IsSaturable (panGraph 4) := by
  refine isSaturable_of_card_five_bounds (by decide) ?_ (tdl_fintype_check panFourLabel
    (fun v ↦ match v with
      | none => by decide
      | some i => by fin_cases i <;> decide)
    (fun ⟨a, b⟩ ↦ by
      rcases a with _ | a <;> rcases b with _ | b
      · decide
      · fin_cases b <;> decide
      · fin_cases a <;> decide
      · fin_cases a <;> fin_cases b <;> decide)
    (fun v ⟨a, b⟩ ↦ by
      rcases v with _ | v <;> rcases a with _ | a <;> rcases b with _ | b
      · decide
      · fin_cases b <;> decide
      · fin_cases a <;> decide
      · fin_cases a <;> fin_cases b <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> fin_cases b <;> decide
      · fin_cases v <;> fin_cases a <;> decide
      · fin_cases v <;> fin_cases a <;> fin_cases b <;> decide))
  let φ : cycleGraph 4 →g panGraph 4 :=
    ⟨some, fun {u v} h ↦ panGraph_adj_some_some.mpr h⟩
  have hcyc := totalDiffChromaticNumber_le_of_injective_hom φ (Option.some_injective _)
  have hc4 : totalDiffChromaticNumber (cycleGraph 4) = 5 := by
    rw [totalDiffChromaticNumber_cycleGraph (by decide)]; decide
  rwa [hc4] at hcyc

/-- Canonical `SimpleGraph.tadpoleGraph 5` is saturable. -/
theorem isSaturable_tadpoleGraph_five : IsSaturable (tadpoleGraph 5) := by
  rw [isSaturable_iff_of_iso tadpoleFiveIso]
  refine isSaturable_of_card_five_bounds rfl ?_ (tdl_fintype_check ![1, 3, 4, 5, 2]
    (fun v ↦ by fin_cases v <;> decide)
    (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun v ⟨a, b⟩ ↦ by fin_cases v <;> fin_cases a <;> fin_cases b <;> decide))
  let φ : SimpleGraph.pawGraph →g tadpoleFiveAux :=
    ⟨![1, 2, 0, 3], fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  exact five_le_of_pawGraph_hom φ fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- `bullGraph` is saturable. -/
theorem isSaturable_bullGraph : IsSaturable bullGraph := by
  refine isSaturable_of_card_five_bounds rfl ?_ (tdl_fintype_check ![1, 5, 4, 3, 2]
    (fun v ↦ by fin_cases v <;> decide)
    (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun v ⟨a, b⟩ ↦ by fin_cases v <;> fin_cases a <;> fin_cases b <;> decide))
  let φ : SimpleGraph.pawGraph →g bullGraph :=
    ⟨![1, 2, 0, 3], fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  exact five_le_of_pawGraph_hom φ fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- `cricketGraph` is saturable. -/
theorem isSaturable_cricketGraph : IsSaturable cricketGraph := by
  refine isSaturable_of_card_five_bounds rfl ?_ (tdl_fintype_check ![1, 5, 4, 2, 3]
    (fun v ↦ by fin_cases v <;> decide)
    (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun v ⟨a, b⟩ ↦ by fin_cases v <;> fin_cases a <;> fin_cases b <;> decide))
  let φ : SimpleGraph.pawGraph →g cricketGraph :=
    ⟨![0, 2, 1, 3], fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  exact five_le_of_pawGraph_hom φ fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> revert h <;> decide

end PawAndOrderFiveGraphs

section TenSmallSaturable

/-- `completeGraph (Fin 1)` is saturable. -/
theorem isSaturable_completeGraph_one : IsSaturable (completeGraph (Fin 1)) :=
  isSaturable_of_card_le_six (by decide) (by simp)

/-- `completeGraph (Fin 1)` is connected. -/
theorem connected_completeGraph_one : (completeGraph (Fin 1)).Connected :=
  ⟨fun u v ↦ by rw [Fin.eq_zero u, Fin.eq_zero v]⟩

/-- `pathGraph 3` is saturable. -/
theorem isSaturable_pathGraph_three : IsSaturable (pathGraph 3) :=
  isSaturable_of_card_le_six (by decide) (by simpa using totalDiffChromaticNumber_pathGraph_three)

/-- `pathGraph 3` is connected. -/
theorem connected_pathGraph_three : (pathGraph 3).Connected :=
  connected_pathGraph.mpr (by decide)

/-- `cycleGraph 5` is connected. -/
theorem connected_cycleGraph_five : (cycleGraph 5).Connected := ⟨fun u v ↦ by
  have h0 : ∀ x : Fin 5, (cycleGraph 5).Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : (cycleGraph 5).Adj 0 1)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : (cycleGraph 5).Adj 0 4)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 v)⟩

private lemma cliqueFree_three_panGraph_four : (panGraph 4).CliqueFree 3 := by
  intro s hs
  have hno : ∀ a b c : Option (Fin 4), a ≠ b → a ≠ c → b ≠ c →
      ¬ ((panGraph 4).Adj a b ∧ (panGraph 4).Adj a c ∧ (panGraph 4).Adj b c) := by
    intro a b c hab hac hbc
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c
    · exact fun _ ↦ hab rfl
    · exact fun _ ↦ hab rfl
    · exact fun _ ↦ hac rfl
    · rintro ⟨h1, h2, _⟩
      simp only [panGraph_adj_none_some] at h1 h2
      exact hbc (congrArg some (Fin.ext (h1.trans h2.symm)))
    · exact fun _ ↦ hbc rfl
    · rintro ⟨h1, _, h3⟩
      simp only [panGraph_adj_some_none, panGraph_adj_none_some] at h1 h3
      exact hac (congrArg some (Fin.ext (h1.trans h3.symm)))
    · rintro ⟨_, h2, h3⟩
      simp only [panGraph_adj_some_none] at h2 h3
      exact hab (congrArg some (Fin.ext (h2.trans h3.symm)))
    · rintro ⟨h1, h2, h3⟩
      simp only [panGraph_adj_some_some] at h1 h2 h3
      fin_cases a <;> fin_cases b <;> fin_cases c <;> revert h1 h2 h3 <;> decide
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  exact hno a b c hab hac hbc
    ⟨hs.1 (by simp) (by simp) hab, hs.1 (by simp) (by simp) hac, hs.1 (by simp) (by simp) hbc⟩

private lemma not_cliqueFree_three_tadpoleGraph_five : ¬ (tadpoleGraph 5).CliqueFree 3 := by
  rw [cliqueFree_three_iff_of_iso tadpoleFiveIso]
  intro h
  refine h {0, 1, 2} ⟨fun a ha b hb hab ↦ ?_, by decide⟩
  fin_cases a <;> fin_cases b <;> revert ha hb hab <;> decide

private lemma not_iso_of_deg_count_ne_tadpole_right {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (d : ℕ)
    (h : (Finset.univ.filter fun v ↦ G.degree v = d).card ≠
      (Finset.univ.filter fun w ↦ tadpoleFiveAux.degree w = d).card) :
    IsEmpty (G ≃g tadpoleGraph 5) :=
  ⟨fun e ↦ (not_iso_of_deg_count_ne d h).false (e.trans tadpoleFiveIso)⟩

private lemma not_iso_of_deg_count_ne_tadpole_left {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (d : ℕ)
    (h : (Finset.univ.filter fun v ↦ tadpoleFiveAux.degree v = d).card ≠
      (Finset.univ.filter fun w ↦ H.degree w = d).card) :
    IsEmpty (tadpoleGraph 5 ≃g H) :=
  ⟨fun e ↦ (not_iso_of_deg_count_ne d h).false (tadpoleFiveIso.symm.trans e)⟩

private def orderFiveVert : Fin 7 → Type
  | ⟨0, _⟩ => Fin 5
  | ⟨1, _⟩ => Option (Fin 4)
  | ⟨2, _⟩ => Fin 5
  | ⟨3, _⟩ => Option (Fin 4)
  | ⟨4, _⟩ => TadpoleVertex 5
  | ⟨5, _⟩ => Fin 5
  | ⟨_ + 6, _⟩ => Fin 5

private def orderFiveGraph : (i : Fin 7) → SimpleGraph (orderFiveVert i)
  | ⟨0, _⟩ => cycleGraph 5
  | ⟨1, _⟩ => optionStarGraph 4
  | ⟨2, _⟩ => y5Graph
  | ⟨3, _⟩ => panGraph 4
  | ⟨4, _⟩ => tadpoleGraph 5
  | ⟨5, _⟩ => bullGraph
  | ⟨_ + 6, _⟩ => cricketGraph

private lemma isEmpty_iso_orderFiveGraph {i j : Fin 7} (hij : i ≠ j) :
    IsEmpty (orderFiveGraph i ≃g orderFiveGraph j) := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  have hne : i ≠ j := fun h ↦ hij (Fin.ext h)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [orderFiveGraph, orderFiveVert]
  all_goals first
    | exact (hne rfl).elim
    | exact not_iso_of_cliqueFree cliqueFree_three_panGraph_four
        not_cliqueFree_three_tadpoleGraph_five
    | exact ⟨fun e ↦ (not_iso_of_cliqueFree cliqueFree_three_panGraph_four
        not_cliqueFree_three_tadpoleGraph_five).false e.symm⟩
    | exact not_iso_of_deg_count_ne_tadpole_right 4 (by decide)
    | exact not_iso_of_deg_count_ne_tadpole_right 3 (by decide)
    | exact not_iso_of_deg_count_ne_tadpole_right 2 (by decide)
    | exact not_iso_of_deg_count_ne_tadpole_left 4 (by decide)
    | exact not_iso_of_deg_count_ne_tadpole_left 3 (by decide)
    | exact not_iso_of_deg_count_ne_tadpole_left 2 (by decide)
    | exact not_iso_of_deg_count_ne 4 (by decide)
    | exact not_iso_of_deg_count_ne 3 (by decide)
    | exact not_iso_of_deg_count_ne 2 (by decide)

private lemma not_iso_orderFive_small {n : ℕ} (j : Fin 7) (hn : n ≠ 5)
    {G : SimpleGraph (Fin n)} : IsEmpty (G ≃g orderFiveGraph j) := by
  rcases j with ⟨j, hj⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  dsimp only [orderFiveGraph, orderFiveVert] <;>
  exact not_iso_of_card_ne (by simp [card_vertex_tadpoleGraph (by decide : 3 ≤ 5), hn])

private def tenSmallVert : Fin 10 → Type
  | ⟨0, _⟩ => Fin 1
  | ⟨1, _⟩ => Fin 3
  | ⟨2, _⟩ => Fin 4
  | ⟨k + 3, hk⟩ => orderFiveVert ⟨k, by omega⟩

private def tenSmallGraph : (i : Fin 10) → SimpleGraph (tenSmallVert i)
  | ⟨0, _⟩ => completeGraph (Fin 1)
  | ⟨1, _⟩ => pathGraph 3
  | ⟨2, _⟩ => pathGraph 4
  | ⟨k + 3, hk⟩ => orderFiveGraph ⟨k, by omega⟩

@[instance_reducible]
private noncomputable def tenSmallFintype : ∀ i, Fintype (tenSmallVert i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 4))
  | ⟨3, _⟩ => inferInstanceAs (Fintype (Fin 5))
  | ⟨4, _⟩ => inferInstanceAs (Fintype (Option (Fin 4)))
  | ⟨5, _⟩ => inferInstanceAs (Fintype (Fin 5))
  | ⟨6, _⟩ => inferInstanceAs (Fintype (Option (Fin 4)))
  | ⟨7, _⟩ => inferInstanceAs (Fintype (TadpoleVertex 5))
  | ⟨8, _⟩ => inferInstanceAs (Fintype (Fin 5))
  | ⟨_ + 9, _⟩ => inferInstanceAs (Fintype (Fin 5))

/-- Refutation of the Section 5 claim (`main.tex:1394`) that only seven saturable graphs of
order less than `6` exist: there exist at least ten pairwise non-isomorphic connected saturable
simple graphs of order strictly less than `6` (`completeGraph (Fin 1)`, `pathGraph 3`,
`pathGraph 4`, `cycleGraph 5`, `optionStarGraph 4`, `y5Graph`, `panGraph 4`, `tadpoleGraph 5`,
`bullGraph`, and `cricketGraph`). -/
theorem exists_ten_connected_saturable_card_lt_six :
    ∃ (V : Fin 10 → Type) (hF : ∀ i, Fintype (V i)) (G : (i : Fin 10) → SimpleGraph (V i)),
      (∀ i, @Fintype.card (V i) (hF i) < 6) ∧
      (∀ i, (G i).Connected) ∧
      (∀ i, @IsSaturable (V i) (hF i) (G i)) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃g G j)) := by
  refine ⟨tenSmallVert, tenSmallFintype, tenSmallGraph, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    all_goals first
      | decide
      | exact show Fintype.card (TadpoleVertex 5) < 6 from by
          rw [card_vertex_tadpoleGraph (by decide : 3 ≤ 5)]; decide
  · intro i
    fin_cases i
    · exact connected_completeGraph_one
    · exact connected_pathGraph_three
    · exact connected_pathGraph_four
    · exact connected_cycleGraph_five
    · exact connected_optionStarGraph_four
    · exact connected_y5Graph
    · exact connected_panGraph 4
    · exact connected_tadpoleGraph_five
    · exact connected_bullGraph
    · exact connected_cricketGraph
  · intro i
    fin_cases i
    · exact isSaturable_completeGraph_one
    · exact isSaturable_pathGraph_three
    · exact isSaturable_pathGraph_four
    · exact isSaturable_cycleGraph_five
    · exact isSaturable_optionStarGraph_four
    · exact isSaturable_y5Graph
    · exact isSaturable_panGraph_four
    · exact isSaturable_tadpoleGraph_five
    · exact isSaturable_bullGraph
    · exact isSaturable_cricketGraph
  · intro i j hij
    rcases i with ⟨_ | _ | _ | ki, hi⟩ <;> rcases j with ⟨_ | _ | _ | kj, hj⟩
    all_goals dsimp only [tenSmallGraph, tenSmallVert]
    · exact (hij rfl).elim
    · exact not_iso_of_card_ne (by decide)
    · exact not_iso_of_card_ne (by decide)
    · exact not_iso_orderFive_small ⟨kj, by omega⟩ (by decide)
    · exact not_iso_of_card_ne (by decide)
    · exact (hij rfl).elim
    · exact not_iso_of_card_ne (by decide)
    · exact not_iso_orderFive_small ⟨kj, by omega⟩ (by decide)
    · exact not_iso_of_card_ne (by decide)
    · exact not_iso_of_card_ne (by decide)
    · exact (hij rfl).elim
    · exact not_iso_orderFive_small ⟨kj, by omega⟩ (by decide)
    · exact ⟨fun e ↦ (not_iso_orderFive_small ⟨ki, by omega⟩ (by decide)).false e.symm⟩
    · exact ⟨fun e ↦ (not_iso_orderFive_small ⟨ki, by omega⟩ (by decide)).false e.symm⟩
    · exact ⟨fun e ↦ (not_iso_orderFive_small ⟨ki, by omega⟩ (by decide)).false e.symm⟩
    · exact isEmpty_iso_orderFiveGraph (show (⟨ki, by omega⟩ : Fin 7) ≠ ⟨kj, by omega⟩ by
        intro h; exact hij (Fin.ext (by simpa using congrArg Fin.val h)))

end TenSmallSaturable

end Papers.arxiv_2107_11706

end
