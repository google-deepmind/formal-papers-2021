module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2101_07155.Algorithm

import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Khosla, Avishek Anand, "Revisiting
   the Auction Algorithm for Weighted Bipartite Perfect Matchings", arXiv:2101.07155 (v1),
   https://arxiv.org/abs/2101.07155. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Statement Discrepancy Counterexamples for `arXiv:2101.07155v1`

Formalizes compiling counterexamples on finite connected bipartite simple graphs
`G : SimpleGraph (Fin m ⊕ Fin n)` for the genuine statement discrepancies in
`approach.tex`:

1. `lemma_one_index_counterexample`: `Lemma 1` (line 145) writes
   `L_p(v_{t/2})` instead of the terminal vertex `L_p(v_{t/2 + 1})` of `B_t`.
2. `corollary_one_unweighted_dist_counterexample`: `Corollary 1` (line 162)
   bounds `L_{P-1}(v)` using the unweighted shortest-path distance `d_{P-1}(v)` rather than the
   shortest alternating-path distance.
3. `paper_threshold_half_n_counterexample`: `Procedure 2` (lines 36
   and 70) uses the stopping threshold `(n / 2) * (w^{max} - w^{min} + ε)` (`paperThreshold`),
   which discards vertices and misses a perfect matching even when one exists.
4. `non_perfect_matching_approx_counterexample`: `Theorem 1` (lines 7–8)
   asserts an `OPT_G + n * ε` approximation guarantee even when no left-perfect matching exists.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2101_07155

section MatchingHelpers

/-- Total weight of all edges in a subgraph `M : G.Subgraph` under symmetric edge weight `w`. -/
@[expose]
noncomputable def matchingWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (M : G.Subgraph) : ℝ :=
  ∑ e ∈ @Finset.filter (Sym2 V) (· ∈ M.edgeSet) (Classical.decPred _) G.edgeFinset, w e

/-- Definitional unfolding of `matchingWeight`. -/
theorem matchingWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (M : G.Subgraph) :
    matchingWeight G w M =
      ∑ e ∈ @Finset.filter (Sym2 V) (· ∈ M.edgeSet) (Classical.decPred _) G.edgeFinset, w e :=
  rfl

/-- A subgraph `M : G.Subgraph` of a finite graph `G` is a maximum-cardinality matching of `G`
if it is a matching and no matching subgraph of `G` has strictly more edges. -/
def IsMaximumMatching {V : Type*} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧
    ∀ M' : G.Subgraph, M'.IsMatching →
      (Set.toFinite M'.edgeSet).toFinset.card ≤ (Set.toFinite M.edgeSet).toFinset.card

/-- Logical characterization of `IsMaximumMatching`. -/
theorem isMaximumMatching_iff {V : Type*} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) :
    IsMaximumMatching G M ↔
      M.IsMatching ∧ ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard := by
  have hnc : ∀ M₀ : G.Subgraph,
      (Set.toFinite M₀.edgeSet).toFinset.card = M₀.edgeSet.ncard := fun M₀ ↦ by
    have hfin := Set.toFinite M₀.edgeSet
    have h := Set.ncard_coe_finset hfin.toFinset
    rw [hfin.coe_toFinset] at h
    exact h.symm
  simp only [IsMaximumMatching, hnc]

end MatchingHelpers

section PrivateGraphAndWeightHelpers

private def bipAdj {m n : ℕ} (r : Fin m → Finset (Fin n)) :
    Fin m ⊕ Fin n → Fin m ⊕ Fin n → Prop
  | Sum.inl u, Sum.inr v => v ∈ r u
  | Sum.inr v, Sum.inl u => v ∈ r u
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

private def bipGraph {m n : ℕ} (r : Fin m → Finset (Fin n)) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj := bipAdj r
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private instance instDecidableRelBipGraph {m n : ℕ} (r : Fin m → Finset (Fin n)) :
    DecidableRel (bipGraph r).Adj
  | Sum.inl u, Sum.inr v => inferInstanceAs (Decidable (v ∈ r u))
  | Sum.inr v, Sum.inl u => inferInstanceAs (Decidable (v ∈ r u))
  | Sum.inl _, Sum.inl _ => isFalse not_false
  | Sum.inr _, Sum.inr _ => isFalse not_false

private lemma bipGraph_adj_inl_inr {m n : ℕ} (r : Fin m → Finset (Fin n))
    (u : Fin m) (v : Fin n) : (bipGraph r).Adj (Sum.inl u) (Sum.inr v) ↔ v ∈ r u := Iff.rfl

private lemma bipGraph_adj_inr_inl {m n : ℕ} (r : Fin m → Finset (Fin n))
    (v : Fin n) (u : Fin m) : (bipGraph r).Adj (Sum.inr v) (Sum.inl u) ↔ v ∈ r u := Iff.rfl

private lemma bipGraph_isBipartiteWith {m n : ℕ} (r : Fin m → Finset (Fin n)) :
    (bipGraph r).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨v, h⟩; cases h
  mem_of_adj := by
    rintro (u | v) (u' | v') hadj
    · exact False.elim hadj
    · exact Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · exact False.elim hadj

private lemma leftNeighbors_bipGraph {m n : ℕ} (r : Fin m → Finset (Fin n)) (u : Fin m) :
    leftNeighbors (bipGraph r) u = r u := by ext v; simp only [mem_leftNeighbors]; rfl

private def mkSym2Weight {m n : ℕ} (f : Fin m → Fin n → ℝ) :
    Sym2 (Fin m ⊕ Fin n) → ℝ :=
  Sym2.lift
    ⟨fun x y ↦ match x, y with
      | Sum.inl u, Sum.inr v => f u v | Sum.inr v, Sum.inl u => f u v | _, _ => 0,
     fun x y ↦ by cases x <;> cases y <;> rfl⟩

private lemma mkSym2Weight_inl_inr {m n : ℕ} (f : Fin m → Fin n → ℝ) (u : Fin m) (v : Fin n) :
    mkSym2Weight f s(Sum.inl u, Sum.inr v) = f u v := rfl

private lemma bipWeight_nonneg {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (f : Fin m → Fin n → ℝ) (hf : ∀ u v, 0 ≤ f u v) (M' : G.Subgraph) :
    0 ≤ matchingWeight G (mkSym2Weight f) M' := by
  rw [matchingWeight_def]; refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with u | v <;> rcases y with u' | v'
    · simp [mkSym2Weight]
    · exact hf u v'
    · rw [Sym2.eq_swap]; exact hf u' v
    · simp [mkSym2Weight]

private lemma fin3_toList_exists :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (Finset.univ : Finset (Fin 3)).toList = [a, b, c] := by
  set l := (Finset.univ : Finset (Fin 3)).toList
  have hlen : l.length = 3 := by simp [l, Finset.length_toList]
  have hnd : l.Nodup := by simp [l, Finset.nodup_toList]
  rcases hl : l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [hl, List.length_cons, List.length_nil] at hlen <;> try omega
  rw [hl] at hnd
  have h1 := List.nodup_cons.mp hnd; have h2 := List.nodup_cons.mp h1.2
  refine ⟨a, b, c, ?_, ?_, ?_, rfl⟩ <;> intro h <;>
    [exact h1.1 (by simp [h]); exact h1.1 (by simp [h]); exact h2.1 (by simp [h])]

private lemma fin4_toList_exists :
    ∃ a b c d : Fin 4,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (Finset.univ : Finset (Fin 4)).toList = [a, b, c, d] := by
  set l := (Finset.univ : Finset (Fin 4)).toList
  have hlen : l.length = 4 := by simp [l, Finset.length_toList]
  have hnd : l.Nodup := by simp [l, Finset.nodup_toList]
  rcases hl : l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp only [hl, List.length_cons, List.length_nil] at hlen <;> try omega
  rw [hl] at hnd
  have h1 := List.nodup_cons.mp hnd; have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intro h <;>
    [exact h1.1 (by simp [h]); exact h1.1 (by simp [h]); exact h1.1 (by simp [h]);
     exact h2.1 (by simp [h]); exact h2.1 (by simp [h]); exact h3.1 (by simp [h])]

private lemma fin4_mem_four {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (u : Fin 4) :
    u = a ∨ u = b ∨ u = c ∨ u = d := by
  simpa using Finset.eq_univ_iff_forall.mp
    (Finset.eq_univ_of_card ({a, b, c, d} : Finset (Fin 4))
      (by simp [hab, hac, had, hbc, hbd, hcd])) u

private lemma fin3_mem_three {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u : Fin 3) : u = a ∨ u = b ∨ u = c := by
  simpa using Finset.eq_univ_iff_forall.mp
    (Finset.eq_univ_of_card ({a, b, c} : Finset (Fin 3)) (by simp [hab, hac, hbc])) u

private lemma bipGraph_hasLPM_fin4 (r : Fin 4 → Finset (Fin 4))
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (v₀ v₁ v₂ v₃ : Fin 4) (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv03 : v₀ ≠ v₃)
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (ha : v₀ ∈ r a) (hb : v₁ ∈ r b) (hc : v₂ ∈ r c) (hd : v₃ ∈ r d) :
    (bipGraph r).HasLeftPerfectMatching := by
  classical
  rw [hasLeftPerfectMatching_iff_exists_injective (bipGraph r) (bipGraph_isBipartiteWith r)]
  let π : Fin 4 → Fin 4 := fun u ↦
    if u = a then v₀ else if u = b then v₁ else if u = c then v₂ else v₃
  refine ⟨π, ?_, ?_⟩
  · intro u₁ u₂ hu
    rcases fin4_mem_four hab hac had hbc hbd hcd u₁ with rfl | rfl | rfl | rfl <;>
      rcases fin4_mem_four hab hac had hbc hbd hcd u₂ with rfl | rfl | rfl | rfl <;>
      dsimp only [π] at hu <;>
      simp only [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, ↓reduceIte] at hu
    all_goals first | rfl | exact absurd hu hv01 | exact absurd hu.symm hv01 |
      exact absurd hu hv02 | exact absurd hu.symm hv02 | exact absurd hu hv03 |
      exact absurd hu.symm hv03 | exact absurd hu hv12 | exact absurd hu.symm hv12 |
      exact absurd hu hv13 | exact absurd hu.symm hv13 | exact absurd hu hv23 |
      exact absurd hu.symm hv23
  · intro u
    rcases fin4_mem_four hab hac had hbc hbd hcd u with rfl | rfl | rfl | rfl <;>
      simp [π, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
        bipGraph_adj_inl_inr, ha, hb, hc, hd]

private lemma mem_bipGraph_edgeWeights {m n : ℕ} (r : Fin m → Finset (Fin n))
    (f : Fin m → Fin n → ℝ) {y : ℝ}
    (hy : y ∈ (bipGraph r).edgeFinset.image (mkSym2Weight f)) :
    ∃ u v, v ∈ r u ∧ y = f u v := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  rw [(bipGraph r).mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with u | v <;> rcases y with u' | v' <;>
      first | exact False.elim he | exact ⟨_, _, he, rfl⟩

private lemma wMax_bipGraph_eq {m n : ℕ} (r : Fin m → Finset (Fin n)) (f : Fin m → Fin n → ℝ)
    (M : ℝ) (u₀ : Fin m) (v₀ : Fin n) (hv₀ : v₀ ∈ r u₀) (hf₀ : f u₀ v₀ = M)
    (hle : ∀ u : Fin m, ∀ v ∈ r u, f u v ≤ M) :
    wMax (bipGraph r) (mkSym2Weight f) = M := by
  have hne : (bipGraph r).edgeFinset.Nonempty :=
    ⟨s(Sum.inl u₀, Sum.inr v₀), (bipGraph r).mem_edgeFinset.mpr hv₀⟩
  rw [wMax_def, dite_eq_left hne]
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ by
      obtain ⟨u, v, hv, rfl⟩ := mem_bipGraph_edgeWeights r f hy; exact hle u v hv)
    (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨s(Sum.inl u₀, Sum.inr v₀),
      (bipGraph r).mem_edgeFinset.mpr hv₀, by rw [mkSym2Weight_inl_inr, hf₀]⟩))

private lemma wMin_bipGraph_eq {m n : ℕ} (r : Fin m → Finset (Fin n)) (f : Fin m → Fin n → ℝ)
    (M : ℝ) (u₀ : Fin m) (v₀ : Fin n) (hv₀ : v₀ ∈ r u₀) (hf₀ : f u₀ v₀ = M)
    (hle : ∀ u : Fin m, ∀ v ∈ r u, M ≤ f u v) :
    wMin (bipGraph r) (mkSym2Weight f) = M := by
  have hne : (bipGraph r).edgeFinset.Nonempty :=
    ⟨s(Sum.inl u₀, Sum.inr v₀), (bipGraph r).mem_edgeFinset.mpr hv₀⟩
  rw [wMin_def, dite_eq_left hne]
  refine le_antisymm
    (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s(Sum.inl u₀, Sum.inr v₀),
      (bipGraph r).mem_edgeFinset.mpr hv₀, by rw [mkSym2Weight_inl_inr, hf₀]⟩))
    (Finset.le_min' _ _ _ fun y hy ↦ by
      obtain ⟨u, v, hv, rfl⟩ := mem_bipGraph_edgeWeights r f hy; exact hle u v hv)

private lemma chooseBest_eq_of_unique_lt {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (label : V → ℝ) (u : U)
    (hN : (leftNeighbors G u).Nonempty) (v₀ : V) (hv₀ : v₀ ∈ leftNeighbors G u)
    (hlt : ∀ v ∈ leftNeighbors G u, v ≠ v₀ →
      label v₀ + w s(Sum.inl u, Sum.inr v₀) < label v + w s(Sum.inl u, Sum.inr v)) :
    chooseBest G w label u hN = v₀ := by
  by_contra hne
  have hmem := chooseBest_mem G w label u hN
  have hle := chooseBest_le G w label u hN hv₀
  have hlt' := hlt _ hmem hne
  linarith

private lemma iterate_auctionStep_add_of_pending_nil {U V : Type*} (G : SimpleGraph (U ⊕ V))
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s : AuctionState U V) (k : ℕ) (hk : ((auctionStep G w ε B)^[k] s).pending = []) (d : ℕ) :
    (auctionStep G w ε B)^[k + d] s = (auctionStep G w ε B)^[k] s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
      auctionStep_of_pending_eq_nil G w ε B hk]

private lemma auctionRun_eq_of_pending_nil {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) (k : ℕ)
    (hk : ((auctionStep G w ε B)^[k] (AuctionState.init U V)).pending = []) :
    auctionRun G w ε B = (auctionStep G w ε B)^[k] (AuctionState.init U V) := by
  rw [auctionRun_def]
  set fuel := auctionDefaultFuel U V B ε
  rcases le_or_gt k fuel with hle | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]; exact iterate_auctionStep_add_of_pending_nil G w ε B _ k hk d
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    have hnil : ((auctionStep G w ε B)^[fuel] (AuctionState.init U V)).pending = [] :=
      auctionRun_pending_eq_nil G w hε B
    have hk_eq : (auctionStep G w ε B)^[k] (AuctionState.init U V) =
        (auctionStep G w ε B)^[fuel] (AuctionState.init U V) := by
      rw [hd]; exact iterate_auctionStep_add_of_pending_nil G w ε B _ fuel hnil d
    exact hk_eq.symm

private lemma step_erase_singleton {m n : ℕ} (r : Fin m → Finset (Fin n))
    (f : Fin m → Fin n → ℝ) (ε B : ℝ) (s : AuctionState (Fin m) (Fin n))
    (u : Fin m) (rest : List (Fin m)) (v_pick v_other : Fin n)
    (hN : (leftNeighbors (bipGraph r) u).Nonempty) (hp : s.pending = u :: rest)
    (hcb : chooseBest (bipGraph r) (mkSym2Weight f) s.label u hN = v_pick)
    (hleB : s.label v_pick ≤ B)
    (her : (leftNeighbors (bipGraph r) u).erase v_pick = {v_other}) :
    auctionStep (bipGraph r) (mkSym2Weight f) ε B s =
      { label := Function.update s.label v_pick (s.label v_other + f u v_other - f u v_pick + ε)
        partner := Function.update s.partner v_pick (some u)
        pending := match s.partner v_pick with | none => rest | some u' => u' :: rest
        moves := s.moves + 1
        discarded := s.discarded } := by
  have hN' : ((leftNeighbors (bipGraph r) u).erase v_pick).Nonempty := by
    rw [her]; exact ⟨v_other, Finset.mem_singleton_self _⟩
  rw [auctionStep_cons_of_le (bipGraph r) (mkSym2Weight f) ε B hp hN (by rw [hcb]; exact hleB),
    hcb, updateLabel_eq_of_erase_nonempty (bipGraph r) (mkSym2Weight f) ε s.label u v_pick hN']
  simp only [her, Finset.image_singleton, Finset.min'_singleton, mkSym2Weight_inl_inr]
  refine AuctionState.ext rfl rfl ?_ rfl rfl
  cases s.partner v_pick <;> rfl

private lemma matching_card_le_vertex_cover {V : Type*} [Finite V] (G : SimpleGraph V)
    (K : Finset V) (hcov : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ K ∨ y ∈ K)
    (M : G.Subgraph) (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ K.card := by
  classical
  have hfin : M.edgeSet.Finite := Set.toFinite _
  have hnc : (hfin.toFinset : Set (Sym2 V)).ncard = hfin.toFinset.card :=
    Set.ncard_coe_finset hfin.toFinset
  rw [hfin.coe_toFinset] at hnc
  rw [hnc, ← Finset.card_image_of_injective K (Option.some_injective V)]
  have hex : ∀ e ∈ hfin.toFinset, ∃ v ∈ K, v ∈ (e : Sym2 V) := by
    intro e he; have heM : e ∈ M.edgeSet := hfin.mem_toFinset.mp he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Subgraph.mem_edgeSet] at heM
      rcases hcov (M.adj_sub heM) with hx | hy
      · exact ⟨x, hx, Sym2.mem_mk_left x y⟩
      · exact ⟨y, hy, Sym2.mem_mk_right x y⟩
  let φ : Sym2 V → Option V := fun e ↦ if h : e ∈ hfin.toFinset then some (hex e h).choose else none
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro e he
    by_cases h : e ∈ hfin.toFinset
    · simp only [φ, h, ↓reduceDIte]; exact Finset.mem_image_of_mem _ (hex e h).choose_spec.1
    · exact absurd he h
  · intro e₁ he₁ e₂ he₂ heq
    have h₁ : e₁ ∈ hfin.toFinset := he₁
    have h₂ : e₂ ∈ hfin.toFinset := he₂
    simp only [φ, h₁, h₂, ↓reduceDIte] at heq
    have heq' : (hex e₁ h₁).choose = (hex e₂ h₂).choose := Option.some.inj heq
    have h1 := (hex e₁ h₁).choose_spec.2
    have h2 := heq' ▸ (hex e₂ h₂).choose_spec.2
    have h1' : e₁ ∈ M.edgeSet := hfin.mem_toFinset.mp he₁
    have h2' : e₂ ∈ M.edgeSet := hfin.mem_toFinset.mp he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        rw [Subgraph.mem_edgeSet] at h1' h2'; simp only [Sym2.mem_iff] at h1 h2
        rcases h1 with hv1 | hv1 <;> rcases h2 with hv2 | hv2
        · rw [← hv1] at h1'; rw [← hv2] at h2'
          rw [hv1.symm.trans hv2, hM.eq_of_adj_left h1' h2']
        · rw [← hv1] at h1'; rw [← hv2] at h2'
          rw [hv1.symm.trans hv2, hM.eq_of_adj_left h1' h2'.symm, Sym2.eq_swap]
        · rw [← hv1] at h1'; rw [← hv2] at h2'
          rw [hv1.symm.trans hv2, hM.eq_of_adj_left h1'.symm h2', Sym2.eq_swap]
        · rw [← hv1] at h1'; rw [← hv2] at h2'
          rw [hv1.symm.trans hv2, hM.eq_of_adj_left h1'.symm h2'.symm]

private lemma mkBipMatching_props {m n k : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    [DecidableRel G.Adj] (w : Sym2 (Fin m ⊕ Fin n) → ℝ)
    (us : Fin k → Fin m) (vs : Fin k → Fin n)
    (hus : Function.Injective us) (hvs : Function.Injective vs)
    (hadj : ∀ i : Fin k, G.Adj (Sum.inl (us i)) (Sum.inr (vs i)))
    (hw0 : ∀ i : Fin k, w s(Sum.inl (us i), Sum.inr (vs i)) = 0) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k ∧ matchingWeight G w M = 0 := by
  classical
  let M : G.Subgraph :=
    { verts := {x | (∃ i, x = Sum.inl (us i)) ∨ (∃ i, x = Sum.inr (vs i))}
      Adj := fun x y ↦
        (∃ i, x = Sum.inl (us i) ∧ y = Sum.inr (vs i)) ∨
        (∃ i, y = Sum.inl (us i) ∧ x = Sum.inr (vs i))
      adj_sub := by
        rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact hadj i
        · exact (hadj i).symm
      edge_vert := by
        rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      symm := ⟨by rintro x y (h | h) <;> [exact Or.inr h; exact Or.inl h]⟩ }
  have hM : M.IsMatching := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨Sum.inr (vs i), Or.inl ⟨i, rfl, rfl⟩, ?_⟩
      rintro y (⟨j, hj, rfl⟩ | ⟨j, _, hj⟩)
      · cases hus (Sum.inl.inj hj); rfl
      · cases hj
    · refine ⟨Sum.inl (us i), Or.inr ⟨i, rfl, rfl⟩, ?_⟩
      rintro y (⟨j, hj, _⟩ | ⟨j, rfl, hj⟩)
      · cases hj
      · cases hvs (Sum.inr.inj hj); rfl
  have hedges : M.edgeSet = Set.range (fun i : Fin k ↦ s(Sum.inl (us i), Sum.inr (vs i))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [Subgraph.mem_edgeSet, Set.mem_range]; constructor
      · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact ⟨i, rfl⟩
        · exact ⟨i, Sym2.eq_swap⟩
      · rintro ⟨i, he⟩; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨i, rfl, rfl⟩
        · exact Or.inr ⟨i, rfl, rfl⟩
  have hinj_e : Function.Injective (fun i : Fin k ↦ s(Sum.inl (us i), Sum.inr (vs i))) := by
    intro i j hij; rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hus (Sum.inl.inj h1)
    · cases h1
  have hncard : M.edgeSet.ncard = k := by
    rw [hedges, Set.ncard_range_of_injective hinj_e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hwt : matchingWeight G w M = 0 := by
    rw [matchingWeight_def]; refine Finset.sum_eq_zero fun e he ↦ ?_
    have heM := (Finset.mem_filter.mp he).2; rw [hedges, Set.mem_range] at heM
    obtain ⟨i, rfl⟩ := heM; exact hw0 i
  exact ⟨M, hM, hncard, hwt⟩

private lemma auctionMatching_edge_eq_image {m n : ℕ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin m ⊕ Fin n) → ℝ) {ε B : ℝ} (hε : 0 < ε) :
    let S := Finset.univ.filter fun v : Fin n ↦ (auctionRun G w ε B).partner v ≠ none
    let φ : Fin n → Sym2 (Fin m ⊕ Fin n) := fun v ↦
      match (auctionRun G w ε B).partner v with
      | none => s(Sum.inr v, Sum.inr v) | some u => s(Sum.inl u, Sum.inr v)
    Set.InjOn φ S ∧ (∀ v ∈ S, φ v ∈ G.edgeFinset) ∧
      (∀ e, e ∈ (auctionMatching G w ε B).edgeSet ↔ e ∈ S.image φ) := by
  classical
  have hinv := auctionInv_run G w hε (B := B)
  let S := Finset.univ.filter fun v : Fin n ↦ (auctionRun G w ε B).partner v ≠ none
  let φ : Fin n → Sym2 (Fin m ⊕ Fin n) := fun v ↦
    match (auctionRun G w ε B).partner v with
    | none => s(Sum.inr v, Sum.inr v) | some u => s(Sum.inl u, Sum.inr v)
  refine ⟨?_, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hv₁).2
    obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hv₂).2
    dsimp only [φ] at heq; rw [hu₁, hu₂] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hvr⟩ | ⟨h1, _⟩ <;> [exact Sum.inr.inj hvr; cases h1]
  · intro v hv
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hv).2
    rw [G.mem_edgeFinset]; dsimp only [φ]; rw [hu]; exact hinv.partner_adj v u hu
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      rw [Subgraph.mem_edgeSet, auctionMatching_adj_iff, Finset.mem_image]; constructor
      · rintro (⟨u, v, rfl, rfl, hp⟩ | ⟨u, v, rfl, rfl, hp⟩)
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩, by simp [hp]⟩
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩,
            by simp [hp, Sym2.eq_swap]⟩
      · rintro ⟨v, hv, heq⟩
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hv).2
        rw [hu] at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨u, v, rfl, rfl, hu⟩
        · exact Or.inr ⟨u, v, rfl, rfl, hu⟩

private lemma auctionMatching_edge_eq_sum {m n : ℕ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin m ⊕ Fin n) → ℝ) {ε B : ℝ} (hε : 0 < ε) :
    matchingWeight G w (auctionMatching G w ε B) =
      ∑ v : Fin n, match (auctionRun G w ε B).partner v with
        | none => 0 | some u => w s(Sum.inl u, Sum.inr v) := by
  classical
  obtain ⟨hinj, hmemG, hmem⟩ := auctionMatching_edge_eq_image G w (ε := ε) (B := B) hε
  let S := Finset.univ.filter fun v : Fin n ↦ (auctionRun G w ε B).partner v ≠ none
  let φ : Fin n → Sym2 (Fin m ⊕ Fin n) := fun v ↦
    match (auctionRun G w ε B).partner v with
    | none => s(Sum.inr v, Sum.inr v) | some u => s(Sum.inl u, Sum.inr v)
  have hfilt : G.edgeFinset.filter (· ∈ (auctionMatching G w ε B).edgeSet) = S.image φ := by
    ext e; rw [Finset.mem_filter, hmem]
    exact ⟨fun h ↦ h.2, fun he ↦
      ⟨let ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp he; hv_eq ▸ hmemG v hv, he⟩⟩
  rw [matchingWeight_def, hfilt, Finset.sum_image (fun v₁ hv₁ v₂ hv₂ h ↦ hinj hv₁ hv₂ h),
    ← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ by
      have hp : (auctionRun G w ε B).partner v = none := by simpa [S] using hv
      simp [hp])]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hv).2; simp [hu]

private lemma auctionMatching_edge_ncard {m n : ℕ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin m ⊕ Fin n) → ℝ) {ε B : ℝ} (hε : 0 < ε) :
    (auctionMatching G w ε B).edgeSet.ncard =
      (Finset.univ.filter fun v : Fin n ↦ (auctionRun G w ε B).partner v ≠ none).card := by
  classical
  obtain ⟨hinj, _, hmem⟩ := auctionMatching_edge_eq_image G w (ε := ε) (B := B) hε
  let S := Finset.univ.filter fun v : Fin n ↦ (auctionRun G w ε B).partner v ≠ none
  let φ : Fin n → Sym2 (Fin m ⊕ Fin n) := fun v ↦
    match (auctionRun G w ε B).partner v with
    | none => s(Sum.inr v, Sum.inr v) | some u => s(Sum.inl u, Sum.inr v)
  have hset : (auctionMatching G w ε B).edgeSet = ↑(S.image φ) := by ext e; exact hmem e
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

private lemma auctionStep_bip_pair {m n : ℕ} (r : Fin m → Finset (Fin n))
    (f : Fin m → Fin n → ℝ) (ε B : ℝ) (s : AuctionState (Fin m) (Fin n))
    (u : Fin m) (rest : List (Fin m)) (v_pick v_other : Fin n)
    (hne : v_pick ≠ v_other) (hp : s.pending = u :: rest) (hr : r u = {v_pick, v_other})
    (hlt : s.label v_pick + f u v_pick < s.label v_other + f u v_other)
    (hleB : s.label v_pick ≤ B) :
    auctionStep (bipGraph r) (mkSym2Weight f) ε B s =
      { label := Function.update s.label v_pick (s.label v_other + f u v_other - f u v_pick + ε)
        partner := Function.update s.partner v_pick (some u)
        pending := match s.partner v_pick with | none => rest | some u' => u' :: rest
        moves := s.moves + 1
        discarded := s.discarded } := by
  have hN : (leftNeighbors (bipGraph r) u).Nonempty := by
    rw [leftNeighbors_bipGraph, hr]; exact ⟨v_pick, by simp⟩
  have hcb : chooseBest (bipGraph r) (mkSym2Weight f) s.label u hN = v_pick := by
    refine chooseBest_eq_of_unique_lt _ _ s.label u hN v_pick
      (by rw [leftNeighbors_bipGraph, hr]; simp) fun v hv hvne ↦ ?_
    rw [leftNeighbors_bipGraph, hr] at hv
    have hvo : v = v_other := by simpa [hvne] using hv
    subst hvo; simpa [mkSym2Weight_inl_inr] using hlt
  have her : (leftNeighbors (bipGraph r) u).erase v_pick = {v_other} := by
    rw [leftNeighbors_bipGraph, hr, Finset.erase_insert (Finset.mem_singleton.not.mpr hne)]
  exact step_erase_singleton r f ε B s u rest v_pick v_other hN hp hcb hleB her

private lemma auctionStep_bip_pair_to {m n : ℕ} (r : Fin m → Finset (Fin n))
    (f : Fin m → Fin n → ℝ) (ε B : ℝ) (s s' : AuctionState (Fin m) (Fin n))
    (u : Fin m) (rest : List (Fin m)) (v_pick v_other : Fin n)
    (hne : v_pick ≠ v_other) (hp : s.pending = u :: rest) (hr : r u = {v_pick, v_other})
    (hlt : s.label v_pick + f u v_pick < s.label v_other + f u v_other)
    (hleB : s.label v_pick ≤ B)
    (hlab : ∀ v, Function.update s.label v_pick
      (s.label v_other + f u v_other - f u v_pick + ε) v = s'.label v)
    (hpart : ∀ v, Function.update s.partner v_pick (some u) v = s'.partner v)
    (hpend : (match s.partner v_pick with | none => rest | some u' => u' :: rest) =
      s'.pending)
    (hmov : s.moves + 1 = s'.moves) (hdisc : s.discarded = s'.discarded) :
    auctionStep (bipGraph r) (mkSym2Weight f) ε B s = s' := by
  rw [auctionStep_bip_pair r f ε B s u rest v_pick v_other hne hp hr hlt hleB]
  exact AuctionState.ext (funext hlab) (funext hpart) hpend hmov hdisc

private def pairState {m n : ℕ} (v₀ v₁ : Fin n) (L₀ L₁ : ℝ)
    (p₀ p₁ : Option (Fin m)) (pend : List (Fin m)) (mov disc : ℕ) :
    AuctionState (Fin m) (Fin n) where
  label := fun v ↦ if v = v₀ then L₀ else if v = v₁ then L₁ else 0
  partner := fun v ↦ if v = v₀ then p₀ else if v = v₁ then p₁ else none
  pending := pend
  moves := mov
  discarded := disc

private lemma pairState_symm {m n : ℕ} (v₀ v₁ : Fin n) (hvne : v₀ ≠ v₁) (L₀ L₁ : ℝ)
    (p₀ p₁ : Option (Fin m)) (pend : List (Fin m)) (mov disc : ℕ) :
    pairState v₁ v₀ L₁ L₀ p₁ p₀ pend mov disc = pairState v₀ v₁ L₀ L₁ p₀ p₁ pend mov disc := by
  refine AuctionState.ext ?_ ?_ rfl rfl rfl <;> funext v <;>
    by_cases h0 : v = v₀ <;> by_cases h1 : v = v₁ <;>
    simp [pairState, h0, h1, hvne, hvne.symm]

private lemma pairState_step_v₀ {m n : ℕ} (r : Fin m → Finset (Fin n))
    (f : Fin m → Fin n → ℝ) (B : ℝ) (v₀ v₁ : Fin n) (hvne : v₀ ≠ v₁)
    (u : Fin m) (rest : List (Fin m)) (L₀ L₁ : ℝ)
    (p₀ p₁ : Option (Fin m)) (u_ev : Fin m) (mov disc : ℕ)
    (hpair : r u = {v₀, v₁}) (hlt : L₀ < L₁) (hleB : L₀ ≤ B)
    (hp0 : p₀ = some u_ev) (hfeq : f u v₀ = f u v₁) :
    auctionStep (bipGraph r) (mkSym2Weight f) 1 B
        (pairState v₀ v₁ L₀ L₁ p₀ p₁ (u :: rest) mov disc) =
      pairState v₀ v₁ (L₁ + 1) L₁ (some u) p₁ (u_ev :: rest) (mov + 1) disc := by
  rw [auctionStep_bip_pair r f 1 B _ u rest v₀ v₁ hvne rfl hpair
    (by simp [pairState, hvne.symm, hfeq]; linarith) (by simpa [pairState] using hleB)]
  refine AuctionState.ext ?_ ?_ (by simp [pairState, hp0]) rfl rfl <;> funext v <;>
    by_cases h0 : v = v₀ <;> by_cases h1 : v = v₁ <;>
    simp [pairState, h0, h1, hvne.symm, hfeq]

private lemma pairState_step_v₁ {m n : ℕ} (r : Fin m → Finset (Fin n))
    (f : Fin m → Fin n → ℝ) (B : ℝ) (v₀ v₁ : Fin n) (hvne : v₀ ≠ v₁)
    (u : Fin m) (rest : List (Fin m)) (L₀ L₁ : ℝ)
    (p₀ p₁ : Option (Fin m)) (u_ev : Fin m) (mov disc : ℕ)
    (hpair : r u = {v₀, v₁}) (hlt : L₁ < L₀) (hleB : L₁ ≤ B)
    (hp1 : p₁ = some u_ev) (hfeq : f u v₀ = f u v₁) :
    auctionStep (bipGraph r) (mkSym2Weight f) 1 B
        (pairState v₀ v₁ L₀ L₁ p₀ p₁ (u :: rest) mov disc) =
      pairState v₀ v₁ L₀ (L₀ + 1) p₀ (some u) (u_ev :: rest) (mov + 1) disc := by
  rw [← pairState_symm v₀ v₁ hvne,
    pairState_step_v₀ r f B v₁ v₀ hvne.symm u rest L₁ L₀ p₁ p₀ u_ev mov disc
      (by rw [hpair, Finset.pair_comm]) hlt hleB hp1 hfeq.symm,
    pairState_symm v₀ v₁ hvne]

private lemma pairState_init_two_steps {m n : ℕ} (r : Fin m → Finset (Fin n))
    (f : Fin m → Fin n → ℝ) (B : ℝ) (hB : 0 ≤ B) (a b : Fin m) (rest : List (Fin m))
    (v₀ v₁ : Fin n) (hvne : v₀ ≠ v₁)
    (hp₀ : (AuctionState.init (Fin m) (Fin n)).pending = a :: b :: rest)
    (hNa : (leftNeighbors (bipGraph r) a).Nonempty)
    (hcb : chooseBest (bipGraph r) (mkSym2Weight f)
      (AuctionState.init (Fin m) (Fin n)).label a hNa = v₀)
    (hra : r a = {v₀, v₁}) (hrb : r b = {v₀, v₁})
    (hfa : f a v₀ = f a v₁) (hfb : f b v₀ = f b v₁) :
    (auctionStep (bipGraph r) (mkSym2Weight f) 1 B)^[2] (AuctionState.init (Fin m) (Fin n)) =
      pairState v₀ v₁ 1 2 (some a) (some b) rest 2 0 := by
  set s₀ := AuctionState.init (Fin m) (Fin n)
  have hs₁ : auctionStep (bipGraph r) (mkSym2Weight f) 1 B s₀ =
      pairState v₀ v₁ 1 0 (some a) none (b :: rest) 1 0 := by
    rw [step_erase_singleton r f 1 B s₀ a (b :: rest) v₀ v₁ hNa hp₀ hcb (by simp [s₀, hB])
      (by rw [leftNeighbors_bipGraph, hra,
        Finset.erase_insert (Finset.mem_singleton.not.mpr hvne)])]
    refine AuctionState.ext ?_ ?_ (by simp [s₀, pairState]) (by simp [s₀, pairState])
      (by simp [s₀, pairState])
    · funext v; by_cases h0 : v = v₀
      · subst h0; simp [pairState, s₀, hfa]
      · simp [pairState, s₀, h0]
    · funext v; by_cases h0 : v = v₀ <;> simp [pairState, s₀, h0]
  rw [Function.iterate_succ_apply', Function.iterate_one, hs₁,
    auctionStep_bip_pair r f 1 B _ b rest v₁ v₀ hvne.symm rfl
      (by rw [hrb, Finset.pair_comm])
      (by simp [pairState, hvne.symm, hfb]) (by simp [pairState, hvne.symm, hB])]
  refine AuctionState.ext ?_ ?_ (by simp [pairState, hvne.symm]) rfl rfl
  · funext v; by_cases h1 : v = v₁
    · subst h1; simp [pairState, hvne.symm, hfb]; norm_num
    · by_cases h0 : v = v₀ <;> simp [pairState, h0, h1, hvne]
  · funext v; by_cases h1 : v = v₁
    · subst h1; simp [pairState, hvne.symm]
    · by_cases h0 : v = v₀ <;> simp [pairState, h0, h1, hvne]

end PrivateGraphAndWeightHelpers

section CounterexampleOne

/-- **Source discrepancy 1 (`approach.tex`, Section 2.3.1, `Lemma 1`, line 145)**:
`Lemma 1` prints `L_p(v_{t/2})` on the left-hand side instead of the terminal vertex
`L_p(v_{t/2 + 1})` of the alternating path `B_t = (v_1, u_2, v_2, ..., u_{t/2+1}, v_{t/2+1})`.
On a connected bipartite graph on `Fin 4 ⊕ Fin 4` (`n = 4`) admitting a left-perfect matching,
at move `p = 3` with `t = 4` (`4 ≤ t ≤ 2 * n - 4`), `ε = 1`, and `B = 100`, the printed bound at
`v_2` fails (`22 > 3`), while the repaired terminal-vertex bound at `v_3` holds (`3 ≤ 3`). -/
theorem lemma_one_index_counterexample :
    ∃ (G : SimpleGraph (Fin 4 ⊕ Fin 4)) (_ : DecidableRel G.Adj)
      (w : Sym2 (Fin 4 ⊕ Fin 4) → ℝ),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      G.Connected ∧ G.HasLeftPerfectMatching ∧
      let s₃ := (auctionStep G w 1 100)^[3] (AuctionState.init (Fin 4) (Fin 4))
      s₃.moves = 3 ∧
      ∃ (vs : Fin 3 → Fin 4) (us : Fin 2 → Fin 4),
        Function.Injective vs ∧ Function.Injective us ∧
        (∀ i : Fin 2,
          G.Adj (Sum.inl (us i)) (Sum.inr (vs i.castSucc)) ∧
          s₃.partner (vs i.castSucc) ≠ some (us i) ∧
          G.Adj (Sum.inl (us i)) (Sum.inr (vs i.succ)) ∧
          s₃.partner (vs i.succ) = some (us i)) ∧
        let rhs :=
          s₃.label (vs 0) +
            (∑ i : Fin 2, w s(Sum.inl (us i), Sum.inr (vs i.castSucc))) -
            (∑ i : Fin 2, w s(Sum.inl (us i), Sum.inr (vs i.succ))) + 2 * (1 : ℝ)
        s₃.label (vs ⟨1, by decide⟩) > rhs ∧
        s₃.label (vs ⟨2, by decide⟩) ≤ rhs := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hlist⟩ := fin4_toList_exists
  let r : Fin 4 → Finset (Fin 4) := fun u ↦
    if u = a then {0, 1} else if u = b then {0, 1} else if u = c then {1, 2} else {2, 3}
  let f : Fin 4 → Fin 4 → ℝ := fun u v ↦
    if u = a then (if v = 1 then 10 else 0)
    else if u = b then (if v = 0 then 10 else 0)
    else if u = c then (if v = 2 then 20 else 0) else 0
  let G := bipGraph r; let w := mkSym2Weight f
  have hbip := bipGraph_isBipartiteWith r
  have hra : r a = {0, 1} := by simp [r]
  have hrb : r b = {0, 1} := by simp [r, hab.symm]
  have hrc : r c = {1, 2} := by simp [r, hac.symm, hbc.symm]
  have hrd : r d = {2, 3} := by simp [r, had.symm, hbd.symm, hcd.symm]
  have hfa : f a = fun v ↦ if v = 1 then 10 else 0 := by ext v; simp [f]
  have hfb : f b = fun v ↦ if v = 0 then 10 else 0 := by ext v; simp [f, hab.symm]
  have hfc : f c = fun v ↦ if v = 2 then 20 else 0 := by ext v; simp [f, hac.symm, hbc.symm]
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl a, ?_⟩
    have ha1 : G.Reachable (Sum.inl a) (Sum.inr 1) :=
      Adj.reachable (by rw [bipGraph_adj_inl_inr, hra]; decide)
    have h1b : G.Reachable (Sum.inr 1) (Sum.inl b) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrb]; decide)
    have h1c : G.Reachable (Sum.inr 1) (Sum.inl c) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrc]; decide)
    have hc2 : G.Reachable (Sum.inl c) (Sum.inr 2) :=
      Adj.reachable (by rw [bipGraph_adj_inl_inr, hrc]; decide)
    have h2d : G.Reachable (Sum.inr 2) (Sum.inl d) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrd]; decide)
    rintro (u | v)
    · rcases fin4_mem_four hab hac had hbc hbd hcd u with rfl | rfl | rfl | rfl <;>
        [exact Reachable.rfl; exact ha1.trans h1b; exact ha1.trans h1c;
         exact ha1.trans (h1c.trans (hc2.trans h2d))]
    · fin_cases v
      · exact Adj.reachable (by rw [bipGraph_adj_inl_inr, hra]; decide)
      · exact ha1
      · exact ha1.trans (h1c.trans hc2)
      · exact ha1.trans (h1c.trans (hc2.trans
          (h2d.trans (Adj.reachable (by rw [bipGraph_adj_inl_inr, hrd]; decide)))))
  have hmatch : G.HasLeftPerfectMatching :=
    bipGraph_hasLPM_fin4 r a b c d hab hac had hbc hbd hcd 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hra]; decide) (by rw [hrb]; decide) (by rw [hrc]; decide) (by rw [hrd]; decide)
  set s₀ := AuctionState.init (Fin 4) (Fin 4); set s₁ := auctionStep G w 1 100 s₀
  set s₂ := auctionStep G w 1 100 s₁; set s₃ := auctionStep G w 1 100 s₂
  have hs₁_eq : s₁ = ⟨![11, 0, 0, 0], ![some a, none, none, none], [b, c, d], 1, 0⟩ :=
    auctionStep_bip_pair_to r f 1 100 s₀ _ a [b, c, d] 0 1 (by decide) (by simp [s₀, hlist]) hra
      (by simp [s₀, hfa]) (by simp [s₀])
      (fun v ↦ by (fin_cases v <;> simp [s₀, hfa]); norm_num)
      (fun v ↦ by fin_cases v <;> simp [s₀]) (by simp [s₀]) (by simp [s₀]) (by simp [s₀])
  have hs₂_eq : s₂ = ⟨![11, 22, 0, 0], ![some a, some b, none, none], [c, d], 2, 0⟩ := by
    dsimp only [s₂]; rw [hs₁_eq]
    exact auctionStep_bip_pair_to r f 1 100 _ _ b [c, d] 1 0 (by decide) rfl
      (by rw [hrb, Finset.pair_comm]) (by simp [hfb]; norm_num) (by norm_num)
      (fun v ↦ by (fin_cases v <;> simp [hfb]); norm_num)
      (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
  have hs₃_eq : s₃ = ⟨![11, 22, 3, 0], ![some a, some b, some c, none], [d], 3, 0⟩ := by
    dsimp only [s₃]; rw [hs₂_eq]
    exact auctionStep_bip_pair_to r f 1 100 _ _ c [d] 2 1 (by decide) rfl
      (by rw [hrc, Finset.pair_comm]) (by simp [hfc]; norm_num) (by norm_num)
      (fun v ↦ by (fin_cases v <;> simp [hfc]); norm_num)
      (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
  have hs₃_iter : (auctionStep G w 1 100)^[3] s₀ = s₃ := rfl
  refine ⟨G, instDecidableRelBipGraph r, w, hbip, hconn, hmatch, by rw [hs₃_iter, hs₃_eq], ?_⟩
  refine ⟨![0, 1, 2], ![b, c], ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [hbc, hbc.symm] at hij ⊢
  · intro i; fin_cases i
    · exact ⟨by simp [G, bipGraph_adj_inl_inr, hrb], by rw [hs₃_iter, hs₃_eq]; simp [hab],
        by simp [G, bipGraph_adj_inl_inr, hrb], by rw [hs₃_iter, hs₃_eq]; simp⟩
    · exact ⟨by simp [G, bipGraph_adj_inl_inr, hrc], by rw [hs₃_iter, hs₃_eq]; simp [hbc],
        by simp [G, bipGraph_adj_inl_inr, hrc], by rw [hs₃_iter, hs₃_eq]; simp⟩
  · rw [hs₃_iter, hs₃_eq]; dsimp only
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.cons_val_two, w, mkSym2Weight_inl_inr, hfb, hfc]
    norm_num

end CounterexampleOne

section CounterexampleTwo

/-- **Source discrepancy 2 (`approach.tex`, Section 2.3.1, `Corollary 1`, line 162)**:
`Corollary 1` bounds `L_{P-1}(v)` by `(d_{P-1}(v) / 2) * (w^{max} - w^{min} + ε)` using the
unweighted shortest-path distance `d_{P-1}(v)` in `G` to a free vertex after move `P - 1`. On a
connected bipartite graph `G : SimpleGraph (Fin 3 ⊕ Fin 3)` admitting a left-perfect matching,
a non-alternating length-`2` path `1 - u_0 - 0` gives `d_{P-1}(1) = 2`, while
`L_{P-1}(1) = 4 > (2 / 2) * (w^{max} - w^{min} + 1) = 2`. -/
theorem corollary_one_unweighted_dist_counterexample :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 3)) (_ : DecidableRel G.Adj)
      (w : Sym2 (Fin 3 ⊕ Fin 3) → ℝ),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      G.Connected ∧ G.HasLeftPerfectMatching ∧
      1 ≤ auctionMoves G w 1 10 ∧
      ∃ m : ℕ,
        let s_prev := (auctionStep G w 1 10)^[m] (AuctionState.init (Fin 3) (Fin 3))
        s_prev.moves = auctionMoves G w 1 10 - 1 ∧
        ((auctionStep G w 1 10)^[m + 1] (AuctionState.init (Fin 3) (Fin 3))).moves =
          auctionMoves G w 1 10 ∧
        ∃ v v_free : Fin 3,
          s_prev.partner v_free = none ∧
          G.dist (Sum.inr v) (Sum.inr v_free) = 2 ∧
          ((G.dist (Sum.inr v) (Sum.inr v_free) : ℝ) / 2) * (wMax G w - wMin G w + 1) <
            s_prev.label v := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hlist⟩ := fin3_toList_exists
  let r : Fin 3 → Finset (Fin 3) := fun u ↦ if u = a then {0, 1, 2} else {1, 2}
  let f : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = a then (if v = 1 then 0 else 1) else 0
  let G := bipGraph r; let w := mkSym2Weight f
  have hbip := bipGraph_isBipartiteWith r
  have hra : r a = {0, 1, 2} := by simp [r]
  have hrb : r b = {1, 2} := by simp [r, hab.symm]
  have hrc : r c = {1, 2} := by simp [r, hac.symm]
  have hfa : f a = fun v ↦ if v = 1 then 0 else 1 := by ext v; simp [f]
  have hfb : f b = fun _ ↦ 0 := by ext v; simp [f, hab.symm]
  have hfc : f c = fun _ ↦ 0 := by ext v; simp [f, hac.symm]
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl a, ?_⟩
    have ha1 : G.Reachable (Sum.inl a) (Sum.inr 1) :=
      Adj.reachable (by rw [bipGraph_adj_inl_inr, hra]; decide)
    have h1b : G.Reachable (Sum.inr 1) (Sum.inl b) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrb]; decide)
    have h1c : G.Reachable (Sum.inr 1) (Sum.inl c) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrc]; decide)
    rintro (u | v)
    · rcases fin3_mem_three hab hac hbc u with rfl | rfl | rfl <;>
        [exact Reachable.rfl; exact ha1.trans h1b; exact ha1.trans h1c]
    · fin_cases v
      · exact Adj.reachable (by rw [bipGraph_adj_inl_inr, hra]; decide)
      · exact ha1
      · exact Adj.reachable (by rw [bipGraph_adj_inl_inr, hra]; decide)
  have hmatch : G.HasLeftPerfectMatching := by
    rw [hasLeftPerfectMatching_iff_exists_injective G hbip]
    let π : Fin 3 → Fin 3 := fun u ↦ if u = a then 0 else if u = b then 1 else 2
    refine ⟨π, ?_, ?_⟩
    · intro u₁ u₂ hu
      rcases fin3_mem_three hab hac hbc u₁ with rfl | rfl | rfl <;>
        rcases fin3_mem_three hab hac hbc u₂ with rfl | rfl | rfl <;>
        simp [π, hab.symm, hac.symm, hbc.symm] at hu ⊢
    · intro u; rcases fin3_mem_three hab hac hbc u with rfl | rfl | rfl <;>
        simp [π, hab.symm, hac.symm, hbc.symm, G, bipGraph_adj_inl_inr, hra, hrb, hrc]
  have hwMax : wMax G w = 1 := by
    refine wMax_bipGraph_eq r f 1 a 0 (by rw [hra]; decide) (by simp [hfa]) fun u v _ ↦ ?_
    (rcases fin3_mem_three hab hac hbc u with rfl | rfl | rfl <;>
      [simp only [hfa]; simp [hfb]; simp [hfc]]); split_ifs <;> norm_num
  have hwMin : wMin G w = 0 := by
    refine wMin_bipGraph_eq r f 0 a 1 (by rw [hra]; decide) (by simp [hfa]) fun u v _ ↦ ?_
    (rcases fin3_mem_three hab hac hbc u with rfl | rfl | rfl <;>
      [simp only [hfa]; simp [hfb]; simp [hfc]]); split_ifs <;> norm_num
  set s₀ := AuctionState.init (Fin 3) (Fin 3)
  set s₁ := auctionStep G w 1 10 s₀; set s₂ := auctionStep G w 1 10 s₁
  set s₃ := auctionStep G w 1 10 s₂; set s₄ := auctionStep G w 1 10 s₃
  have hNa : (leftNeighbors G a).Nonempty := by
    rw [leftNeighbors_bipGraph, hra]; exact ⟨0, by decide⟩
  have hv₀ : chooseBest G w s₀.label a hNa = 1 := by
    refine chooseBest_eq_of_unique_lt G w s₀.label a hNa 1
      (by rw [leftNeighbors_bipGraph, hra]; decide) fun v hv hne ↦ ?_
    rw [leftNeighbors_bipGraph, hra] at hv; simp [s₀, w, mkSym2Weight_inl_inr, hfa, hne]
  have hs₁_eq : s₁ = ⟨![0, 2, 0], ![none, some a, none], [b, c], 1, 0⟩ := by
    have hp₀ : s₀.pending = a :: [b, c] := by simp [s₀, hlist]
    dsimp only [s₁]
    rw [auctionStep_cons_of_le G w 1 10 hp₀ hNa (by rw [hv₀]; simp [s₀]), hv₀]
    have hN' : ((leftNeighbors G a).erase 1).Nonempty := by
      rw [leftNeighbors_bipGraph, hra]; exact ⟨0, by decide⟩
    rw [updateLabel_eq_of_erase_nonempty G w 1 s₀.label a 1 hN']
    have her : (leftNeighbors G a).erase 1 = {0, 2} := by
      rw [leftNeighbors_bipGraph, hra]; decide
    have hmin : (({0, 2} : Finset (Fin 3)).image
        (fun v' ↦ s₀.label v' + w s(Sum.inl a, Sum.inr v'))).min'
        (by rw [← her]; exact hN'.image _) = 1 := by
      refine le_antisymm (Finset.min'_le _ 1 (Finset.mem_image.mpr ⟨0, by decide,
          by simp [s₀, w, mkSym2Weight_inl_inr, hfa]⟩)) ?_
      refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      fin_cases z <;> simp_all [s₀, w, mkSym2Weight_inl_inr]
    refine AuctionState.ext ?_ ?_ (by simp [s₀]) (by simp [s₀]) (by simp [s₀]) <;>
      (funext v; fin_cases v <;> simp [her, s₀, w, mkSym2Weight_inl_inr, hfa]); norm_num
  have hs₂_eq : s₂ = ⟨![0, 2, 3], ![none, some a, some b], [c], 2, 0⟩ := by
    dsimp only [s₂]; rw [hs₁_eq]
    exact auctionStep_bip_pair_to r f 1 10 _ _ b [c] 2 1 (by decide) rfl
      (by rw [hrb, Finset.pair_comm]) (by simp [hfb]) (by norm_num)
      (fun v ↦ by (fin_cases v <;> simp [hfb]); norm_num)
      (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
  have hs₃_eq : s₃ = ⟨![0, 4, 3], ![none, some c, some b], [a], 3, 0⟩ := by
    dsimp only [s₃]; rw [hs₂_eq]
    exact auctionStep_bip_pair_to r f 1 10 _ _ c [] 1 2 (by decide) rfl hrc
      (by simp [hfc]; norm_num) (by norm_num)
      (fun v ↦ by (fin_cases v <;> simp [hfc]); norm_num)
      (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
  have hv₃ : chooseBest G w s₃.label a hNa = 0 := by
    refine chooseBest_eq_of_unique_lt G w s₃.label a hNa 0
      (by rw [leftNeighbors_bipGraph, hra]; decide) fun v hv hne ↦ ?_
    rw [leftNeighbors_bipGraph, hra] at hv; rw [hs₃_eq]
    fin_cases v <;> simp [w, mkSym2Weight_inl_inr, hfa] at hne ⊢
  have hs₄_eq : s₄ = ⟨![4, 4, 3], ![some a, some c, some b], [], 4, 0⟩ := by
    have hp₃ : s₃.pending = a :: [] := by rw [hs₃_eq]
    dsimp only [s₄]
    rw [auctionStep_cons_of_le G w 1 10 hp₃ hNa (by rw [hv₃, hs₃_eq]; norm_num), hv₃]
    have hN' : ((leftNeighbors G a).erase 0).Nonempty := by
      rw [leftNeighbors_bipGraph, hra]; exact ⟨1, by decide⟩
    rw [updateLabel_eq_of_erase_nonempty G w 1 s₃.label a 0 hN']
    have her : (leftNeighbors G a).erase 0 = {1, 2} := by
      rw [leftNeighbors_bipGraph, hra]; decide
    have hmin : (({1, 2} : Finset (Fin 3)).image
        (fun v' ↦ s₃.label v' + w s(Sum.inl a, Sum.inr v'))).min'
        (by rw [← her]; exact hN'.image _) = 4 := by
      refine le_antisymm (Finset.min'_le _ 4 (Finset.mem_image.mpr ⟨1, by decide,
          by rw [hs₃_eq]; simp [w, mkSym2Weight_inl_inr, hfa]⟩)) ?_
      refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      (fin_cases z <;> simp_all [w, mkSym2Weight_inl_inr]); norm_num
    refine AuctionState.ext ?_ ?_ (by rw [hs₃_eq]; rfl) (by rw [hs₃_eq]) (by rw [hs₃_eq]) <;>
      (funext v; fin_cases v <;> simp [her, hs₃_eq, w, mkSym2Weight_inl_inr, hfa]); norm_num
  have hrun : auctionRun G w 1 10 = s₄ :=
    auctionRun_eq_of_pending_nil G w one_pos 10 4
      (by rw [show (auctionStep G w 1 10)^[4] s₀ = s₄ from rfl, hs₄_eq])
  have hmoves : auctionMoves G w 1 10 = 4 := by rw [auctionMoves_def, hrun, hs₄_eq]
  have hed : G.edist (Sum.inr 1) (Sum.inr 0) = 2 := by
    rw [edist_eq_two_iff]; refine ⟨by decide, not_false, Sum.inl a, ?_⟩
    rw [mem_commonNeighbors]
    exact ⟨by rw [bipGraph_adj_inr_inl, hra]; decide,
      by rw [bipGraph_adj_inr_inl, hra]; decide⟩
  have hdist : G.dist (Sum.inr 1) (Sum.inr 0) = 2 := by rw [SimpleGraph.dist, hed]; decide
  refine ⟨G, instDecidableRelBipGraph r, w, hbip, hconn, hmatch, by omega, 3, ?_⟩
  have hs₃_iter : (auctionStep G w 1 10)^[3] s₀ = s₃ := rfl
  have hs₄_iter : (auctionStep G w 1 10)^[4] s₀ = s₄ := rfl
  refine ⟨by rw [hs₃_iter, hs₃_eq, hmoves], by rw [hs₄_iter, hs₄_eq, hmoves], 1, 0, ?_, hdist, ?_⟩
  · rw [hs₃_iter, hs₃_eq]; simp
  · rw [hdist, hwMax, hwMin, hs₃_iter, hs₃_eq]; norm_num

end CounterexampleTwo

section CounterexampleThree

/-- **Source discrepancy 3 (`approach.tex`, Section 2.2, `Procedure 2`, lines 36, 70)**:
Stopping whenever `L(v) > (n / 2) * (w^{max} - w^{min} + ε)` (`paperThreshold G w ε`) is too small
on a connected bipartite path graph on `Fin 4 ⊕ Fin 4` admitting a left-perfect matching: with
`ε = 1`, `paperThreshold G w 1 = 11 / 5` discards one vertex and fails to return a perfect
matching, whereas both `sufficientThreshold G w 1 = 33 / 10` and
`n * (w^{max} - w^{min} + ε) = 22 / 5` discard zero vertices and return a perfect matching. -/
theorem paper_threshold_half_n_counterexample :
    ∃ (G : SimpleGraph (Fin 4 ⊕ Fin 4)) (_ : DecidableRel G.Adj)
      (w : Sym2 (Fin 4 ⊕ Fin 4) → ℝ),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      G.Connected ∧ G.HasLeftPerfectMatching ∧
      let B_paper := paperThreshold G w 1
      let B_suf := sufficientThreshold G w 1
      let B_full := (Fintype.card (Fin 4) : ℝ) * (wMax G w - wMin G w + 1)
      auctionDiscarded G w 1 B_paper = 1 ∧
      (∃ u : Fin 4, Sum.inl u ∉ (auctionMatching G w 1 B_paper).verts) ∧
      ¬ (auctionMatching G w 1 B_paper).IsPerfectMatching ∧
      auctionDiscarded G w 1 B_suf = 0 ∧
      (auctionMatching G w 1 B_suf).IsPerfectMatching ∧
      auctionDiscarded G w 1 B_full = 0 ∧
      (auctionMatching G w 1 B_full).IsPerfectMatching := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hlist⟩ := fin4_toList_exists
  let r : Fin 4 → Finset (Fin 4) := fun u ↦
    if u = a then {2, 3} else if u = b then {1, 2} else if u = c then {0, 1} else {0}
  let f : Fin 4 → Fin 4 → ℝ := fun u v ↦ if u = a ∧ v = 3 then (1 / 10 : ℝ) else 0
  let G := bipGraph r; let w := mkSym2Weight f
  have hbip := bipGraph_isBipartiteWith r
  have hra : r a = {2, 3} := by simp [r]
  have hrb : r b = {1, 2} := by simp [r, hab.symm]
  have hrc : r c = {0, 1} := by simp [r, hac.symm, hbc.symm]
  have hrd : r d = {0} := by simp [r, had.symm, hbd.symm, hcd.symm]
  have hfa : f a = fun v ↦ if v = 3 then (1 / 10 : ℝ) else 0 := by ext v; simp [f]
  have hfb : f b = fun _ ↦ 0 := by ext v; simp [f, hab.symm]
  have hfc : f c = fun _ ↦ 0 := by ext v; simp [f, hac.symm]
  have hfd : f d = fun _ ↦ 0 := by ext v; simp [f, had.symm]
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl a, ?_⟩
    have ha2 : G.Reachable (Sum.inl a) (Sum.inr 2) :=
      Adj.reachable (by rw [bipGraph_adj_inl_inr, hra]; decide)
    have h2b : G.Reachable (Sum.inr 2) (Sum.inl b) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrb]; decide)
    have hb1 : G.Reachable (Sum.inl b) (Sum.inr 1) :=
      Adj.reachable (by rw [bipGraph_adj_inl_inr, hrb]; decide)
    have h1c : G.Reachable (Sum.inr 1) (Sum.inl c) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrc]; decide)
    have hc0 : G.Reachable (Sum.inl c) (Sum.inr 0) :=
      Adj.reachable (by rw [bipGraph_adj_inl_inr, hrc]; decide)
    rintro (u | v)
    · rcases fin4_mem_four hab hac had hbc hbd hcd u with rfl | rfl | rfl | rfl <;>
        [exact Reachable.rfl; exact ha2.trans h2b;
         exact ha2.trans (h2b.trans (hb1.trans h1c));
         exact ha2.trans (h2b.trans (hb1.trans (h1c.trans
           (hc0.trans (Adj.reachable (by rw [bipGraph_adj_inr_inl, hrd]; decide))))))]
    · fin_cases v
      · exact ha2.trans (h2b.trans (hb1.trans (h1c.trans hc0)))
      · exact ha2.trans (h2b.trans hb1)
      · exact ha2
      · exact Adj.reachable (by rw [bipGraph_adj_inl_inr, hra]; decide)
  have hmatch : G.HasLeftPerfectMatching :=
    bipGraph_hasLPM_fin4 r a b c d hab hac had hbc hbd hcd 3 2 1 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hra]; decide) (by rw [hrb]; decide) (by rw [hrc]; decide) (by rw [hrd]; decide)
  have hwMax : wMax G w = 1 / 10 :=
    wMax_bipGraph_eq r f (1 / 10) a 3 (by rw [hra]; decide) (by simp [hfa]) fun u v _ ↦ by
      dsimp only [f]; split_ifs <;> norm_num
  have hwMin : wMin G w = 0 :=
    wMin_bipGraph_eq r f 0 a 2 (by rw [hra]; decide) (by simp [hfa]) fun u v _ ↦ by
      dsimp only [f]; split_ifs <;> norm_num
  have hBpaper : paperThreshold G w 1 = 11 / 5 := by rw [paperThreshold_def, hwMax, hwMin]; norm_num
  have hBsuf : sufficientThreshold G w 1 = 33 / 10 := by
    rw [sufficientThreshold_def, hwMax, hwMin]; norm_num
  have hBfull : (Fintype.card (Fin 4) : ℝ) * (wMax G w - wMin G w + 1) = 22 / 5 := by
    rw [hwMax, hwMin]; norm_num
  have hNd : (leftNeighbors G d).Nonempty := by
    rw [leftNeighbors_bipGraph, hrd]; exact ⟨0, by decide⟩
  have hs₃_common : ∀ B : ℝ, 0 ≤ B →
      (auctionStep G w 1 B)^[3] (AuctionState.init (Fin 4) (Fin 4)) =
        ⟨![31 / 10, 21 / 10, 11 / 10, 0], ![some c, some b, some a, none], [d], 3, 0⟩ := by
    intro B hB
    set s₀ := AuctionState.init (Fin 4) (Fin 4)
    set s₁ := auctionStep G w 1 B s₀; set s₂ := auctionStep G w 1 B s₁
    have hs₁_eq : s₁ = ⟨![0, 0, 11 / 10, 0], ![none, none, some a, none], [b, c, d], 1, 0⟩ :=
      auctionStep_bip_pair_to r f 1 B s₀ _ a [b, c, d] 2 3 (by decide) (by simp [s₀, hlist]) hra
        (by simp [s₀, hfa]) (by simp [s₀, hB])
        (fun v ↦ by (fin_cases v <;> simp [s₀, hfa]); norm_num)
        (fun v ↦ by fin_cases v <;> simp [s₀]) (by simp [s₀]) (by simp [s₀]) (by simp [s₀])
    have hs₂_eq : s₂ =
        ⟨![0, 21 / 10, 11 / 10, 0], ![none, some b, some a, none], [c, d], 2, 0⟩ := by
      dsimp only [s₂]; rw [hs₁_eq]
      exact auctionStep_bip_pair_to r f 1 B _ _ b [c, d] 1 2 (by decide) rfl hrb
        (by simp [hfb]) (by simpa using hB)
        (fun v ↦ by (fin_cases v <;> simp [hfb]); norm_num)
        (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
    change auctionStep G w 1 B s₂ = _; rw [hs₂_eq]
    exact auctionStep_bip_pair_to r f 1 B _ _ c [d] 0 1 (by decide) rfl hrc
      (by simp [hfc]) (by simpa using hB)
      (fun v ↦ by (fin_cases v <;> simp [hfc]); norm_num)
      (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
  have hpaper_part :
      auctionDiscarded G w 1 (11 / 5) = 1 ∧
      (∃ u : Fin 4, Sum.inl u ∉ (auctionMatching G w 1 (11 / 5)).verts) ∧
      ¬ (auctionMatching G w 1 (11 / 5)).IsPerfectMatching := by
    have hs₃ := hs₃_common (11 / 5) (by norm_num)
    set s₃ := (auctionStep G w 1 (11 / 5))^[3] (AuctionState.init (Fin 4) (Fin 4))
    have hv₃ : chooseBest G w s₃.label d hNd = 0 := by
      simpa only [G, leftNeighbors_bipGraph, hrd, Finset.mem_singleton] using
        chooseBest_mem G w s₃.label d hNd
    have hs₄_eq : (auctionStep G w 1 (11 / 5))^[4] (AuctionState.init (Fin 4) (Fin 4)) =
        { s₃ with pending := [], discarded := 1 } := by
      rw [Function.iterate_succ_apply']
      change auctionStep G w 1 (11 / 5) s₃ = _
      rw [auctionStep_cons_of_gt G w 1 (11 / 5) (by rw [hs₃]) hNd (by rw [hv₃, hs₃]; norm_num), hs₃]
    have hrun : auctionRun G w 1 (11 / 5) = { s₃ with pending := [], discarded := 1 } := by
      rw [← hs₄_eq]; exact auctionRun_eq_of_pending_nil G w one_pos (11 / 5) 4 (by rw [hs₄_eq])
    have hnot : Sum.inl d ∉ (auctionMatching G w 1 (11 / 5)).verts := by
      rw [mem_auctionMatching_verts_inl, hrun]; rintro ⟨v, hv⟩; dsimp only at hv; rw [hs₃] at hv
      fin_cases v <;> simp [had, hbd, hcd] at hv
    exact ⟨by rw [auctionDiscarded_def, hrun], ⟨d, hnot⟩, fun hpm ↦ hnot (hpm.2 (Sum.inl d))⟩
  have hrep_part : ∀ B : ℝ, 31 / 10 ≤ B →
      auctionDiscarded G w 1 B = 0 ∧ (auctionMatching G w 1 B).IsPerfectMatching := by
    intro B hB
    have hs₃ := hs₃_common B (by linarith)
    set s₃ := (auctionStep G w 1 B)^[3] (AuctionState.init (Fin 4) (Fin 4))
    set s₄ := auctionStep G w 1 B s₃; set s₅ := auctionStep G w 1 B s₄
    set s₆ := auctionStep G w 1 B s₅; set s₇ := auctionStep G w 1 B s₆
    have hv₃ : chooseBest G w s₃.label d hNd = 0 := by
      simpa only [G, leftNeighbors_bipGraph, hrd, Finset.mem_singleton] using
        chooseBest_mem G w s₃.label d hNd
    have hs₄_eq : s₄ =
        ⟨![41 / 10, 21 / 10, 11 / 10, 0], ![some d, some b, some a, none], [c], 4, 0⟩ := by
      dsimp only [s₄]
      rw [auctionStep_cons_of_le G w 1 B (by rw [hs₃]) hNd (by rw [hv₃, hs₃]; simpa using hB),
        hv₃, show updateLabel G w 1 s₃.label d 0 = s₃.label 0 + 1 from
          dite_eq_right (by rw [leftNeighbors_bipGraph, hrd]; decide)]
      refine AuctionState.ext ?_ ?_ (by rw [hs₃]; rfl) (by rw [hs₃]) (by rw [hs₃]) <;>
        (funext v; fin_cases v <;> simp [hs₃]); norm_num
    have hs₅_eq : s₅ =
        ⟨![41 / 10, 51 / 10, 11 / 10, 0], ![some d, some c, some a, none], [b], 5, 0⟩ := by
      dsimp only [s₅]; rw [hs₄_eq]
      exact auctionStep_bip_pair_to r f 1 B _ _ c [] 1 0 (by decide) rfl
        (by rw [hrc, Finset.pair_comm]) (by simp [hfc]; norm_num) (by simp; linarith)
        (fun v ↦ by (fin_cases v <;> simp [hfc]); norm_num)
        (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
    have hs₆_eq : s₆ =
        ⟨![41 / 10, 51 / 10, 61 / 10, 0], ![some d, some c, some b, none], [a], 6, 0⟩ := by
      dsimp only [s₆]; rw [hs₅_eq]
      exact auctionStep_bip_pair_to r f 1 B _ _ b [] 2 1 (by decide) rfl
        (by rw [hrb, Finset.pair_comm]) (by simp [hfb]; norm_num) (by simp; linarith)
        (fun v ↦ by (fin_cases v <;> simp [hfb]); norm_num)
        (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
    have hs₇_eq : s₇ =
        ⟨![41 / 10, 51 / 10, 61 / 10, 7], ![some d, some c, some b, some a], [], 7, 0⟩ := by
      dsimp only [s₇]; rw [hs₆_eq]
      exact auctionStep_bip_pair_to r f 1 B _ _ a [] 3 2 (by decide) rfl
        (by rw [hra, Finset.pair_comm]) (by simp [hfa]; norm_num) (by simp; linarith)
        (fun v ↦ by (fin_cases v <;> simp [hfa]); norm_num)
        (fun v ↦ by fin_cases v <;> rfl) rfl rfl rfl
    have hrun : auctionRun G w 1 B = s₇ :=
      auctionRun_eq_of_pending_nil G w one_pos B 7
        (by rw [show (auctionStep G w 1 B)^[7] (AuctionState.init (Fin 4) (Fin 4)) = s₇ from rfl,
          hs₇_eq])
    refine ⟨by rw [auctionDiscarded_def, hrun, hs₇_eq],
      auctionMatching_isMatching G w one_pos B, ?_⟩
    rintro (u | v)
    · rw [mem_auctionMatching_verts_inl, hrun, hs₇_eq]
      rcases fin4_mem_four hab hac had hbc hbd hcd u with rfl | rfl | rfl | rfl <;>
        [exact ⟨3, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
    · rw [mem_auctionMatching_verts_inr, hrun, hs₇_eq]; fin_cases v <;> simp
  have hsuf := hrep_part (33 / 10) (by norm_num)
  have hfull := hrep_part (22 / 5) (by norm_num)
  refine ⟨G, instDecidableRelBipGraph r, w, hbip, hconn, hmatch, ?_⟩
  rw [hBpaper, hBsuf, hBfull]
  exact ⟨hpaper_part.1, hpaper_part.2.1, hpaper_part.2.2, hsuf.1, hsuf.2, hfull.1, hfull.2⟩

end CounterexampleThree

section CounterexampleFour

/-- **Source discrepancy 4 (`approach.tex`, Section 1.2, `Theorem 1`, lines 7–8)**:
`Theorem 1` asserts that for every weighted bipartite graph with `|U| ≤ |V| = n`, the auction
algorithm returns a maximum matching of weight at most `OPT_G + n * ε`. On a connected bipartite
graph `G : SimpleGraph (Fin 4 ⊕ Fin 4)` (`|U| = 4 ≤ |V| = 4`) admitting no left-perfect matching,
`OPT_G = 0` is attained by a maximum matching of size `3`, yet both `B = paperThreshold G w 1`
and `B = sufficientThreshold G w 1` produce a size-`3` matching of weight `99 > 0 + 4 * 1`. -/
theorem non_perfect_matching_approx_counterexample :
    ∃ (G : SimpleGraph (Fin 4 ⊕ Fin 4)) (_ : DecidableRel G.Adj)
      (w : Sym2 (Fin 4 ⊕ Fin 4) → ℝ),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      G.Connected ∧ ¬ G.HasLeftPerfectMatching ∧
      ∃ M_opt : G.Subgraph,
        IsMaximumMatching G M_opt ∧
        (∀ M' : G.Subgraph, IsMaximumMatching G M' →
          matchingWeight G w M_opt ≤ matchingWeight G w M') ∧
        let B_paper := paperThreshold G w 1
        let B_suf := sufficientThreshold G w 1
        IsMaximumMatching G (auctionMatching G w 1 B_paper) ∧
        matchingWeight G w M_opt + (Fintype.card (Fin 4) : ℝ) * 1 <
          matchingWeight G w (auctionMatching G w 1 B_paper) ∧
        IsMaximumMatching G (auctionMatching G w 1 B_suf) ∧
        matchingWeight G w M_opt + (Fintype.card (Fin 4) : ℝ) * 1 <
          matchingWeight G w (auctionMatching G w 1 B_suf) := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hlist⟩ := fin4_toList_exists
  let r : Fin 4 → Finset (Fin 4) := fun u ↦ if u = d then {0, 1, 2, 3} else {0, 1}
  let f : Fin 4 → Fin 4 → ℝ := fun u _ ↦ if u = a then 99 else 0
  let G := bipGraph r; let w := mkSym2Weight f
  have hbip := bipGraph_isBipartiteWith r
  have hra : r a = {0, 1} := by simp [r, had]
  have hrb : r b = {0, 1} := by simp [r, hbd]
  have hrc : r c = {0, 1} := by simp [r, hcd]
  have hrd : r d = {0, 1, 2, 3} := by simp [r]
  have hfa : f a = fun _ ↦ 99 := by ext v; simp [f]
  have hfb : f b = fun _ ↦ 0 := by ext v; simp [f, hab.symm]
  have hfc : f c = fun _ ↦ 0 := by ext v; simp [f, hac.symm]
  have hfd : f d = fun _ ↦ 0 := by ext v; simp [f, had.symm]
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl d, ?_⟩
    have hd0 : G.Reachable (Sum.inl d) (Sum.inr 0) :=
      Adj.reachable (by rw [bipGraph_adj_inl_inr, hrd]; decide)
    have h0a : G.Reachable (Sum.inr 0) (Sum.inl a) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hra]; decide)
    have h0b : G.Reachable (Sum.inr 0) (Sum.inl b) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrb]; decide)
    have h0c : G.Reachable (Sum.inr 0) (Sum.inl c) :=
      Adj.reachable (by rw [bipGraph_adj_inr_inl, hrc]; decide)
    rintro (u | v)
    · rcases fin4_mem_four hab hac had hbc hbd hcd u with rfl | rfl | rfl | rfl <;>
        [exact hd0.trans h0a; exact hd0.trans h0b; exact hd0.trans h0c; exact Reachable.rfl]
    · fin_cases v <;> exact Adj.reachable (by rw [bipGraph_adj_inl_inr, hrd]; decide)
  have hno_lpm : ¬ G.HasLeftPerfectMatching := by
    rw [hasLeftPerfectMatching_iff_exists_injective G hbip]; rintro ⟨π, hpinj, hpadj⟩
    have hmem : ∀ u ∈ ({a, b, c} : Finset (Fin 4)), π u ∈ ({0, 1} : Finset (Fin 4)) := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> [exact hra ▸ hpadj u; exact hrb ▸ hpadj u;
        exact hrc ▸ hpadj u]
    have hcard := Finset.card_le_card_of_injOn π hmem (fun u₁ _ u₂ _ h ↦ hpinj h)
    have h3 : ({a, b, c} : Finset (Fin 4)).card = 3 := by simp [hab, hac, hbc]
    have h2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    omega
  have hwMax : wMax G w = 99 :=
    wMax_bipGraph_eq r f 99 a 0 (by rw [hra]; decide) (by simp [hfa]) fun u _ _ ↦ by
      dsimp only [f]; split_ifs <;> norm_num
  have hwMin : wMin G w = 0 :=
    wMin_bipGraph_eq r f 0 b 0 (by rw [hrb]; decide) (by simp [hfb]) fun u _ _ ↦ by
      dsimp only [f]; split_ifs <;> norm_num
  have hBpaper : paperThreshold G w 1 = 200 := by rw [paperThreshold_def, hwMax, hwMin]; norm_num
  have hBsuf : sufficientThreshold G w 1 = 300 := by
    rw [sufficientThreshold_def, hwMax, hwMin]; norm_num
  let K : Finset (Fin 4 ⊕ Fin 4) := {Sum.inl d, Sum.inr 0, Sum.inr 1}
  have hKcard : K.card = 3 := by simp [K]
  have hKcov : ∀ ⦃x y : Fin 4 ⊕ Fin 4⦄, G.Adj x y → x ∈ K ∨ y ∈ K := by
    intro x y hadj
    rcases x with u | v <;> rcases y with u' | v'
    · exact False.elim hadj
    · rw [bipGraph_adj_inl_inr] at hadj; by_cases hu : u = d
      · left; simp [K, hu]
      · right; have h01 : v' = 0 ∨ v' = 1 := by simpa [r, hu] using hadj
        rcases h01 with rfl | rfl <;> simp [K]
    · rw [bipGraph_adj_inr_inl] at hadj; by_cases hu : u' = d
      · right; simp [K, hu]
      · left; have h01 : v = 0 ∨ v = 1 := by simpa [r, hu] using hadj
        rcases h01 with rfl | rfl <;> simp [K]
    · exact False.elim hadj
  have hcard_le_3 : ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ 3 :=
    fun M' hM' ↦ (matching_card_le_vertex_cover G K hKcov M' hM').trans_eq hKcard
  let us_opt : Fin 3 → Fin 4 := ![b, c, d]; let vs_opt : Fin 3 → Fin 4 := ![0, 1, 2]
  have hus_opt : Function.Injective us_opt := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      simp [us_opt, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at hij ⊢
  have hvs_opt : Function.Injective vs_opt := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [vs_opt] at hij ⊢
  have hadj_opt : ∀ i : Fin 3, G.Adj (Sum.inl (us_opt i)) (Sum.inr (vs_opt i)) := fun i ↦ by
    fin_cases i <;> simp [G, bipGraph_adj_inl_inr, us_opt, vs_opt, hrb, hrc, hrd]
  have hw0_opt : ∀ i : Fin 3, w s(Sum.inl (us_opt i), Sum.inr (vs_opt i)) = 0 := by
    intro i; fin_cases i <;> simp [us_opt, vs_opt, w, mkSym2Weight_inl_inr, hfb, hfc, hfd]
  obtain ⟨M_opt, hMopt_match, hMopt_card, hMopt_wt⟩ :=
    mkBipMatching_props G w us_opt vs_opt hus_opt hvs_opt hadj_opt hw0_opt
  have hM_nonneg : ∀ M' : G.Subgraph, 0 ≤ matchingWeight G w M' :=
    bipWeight_nonneg G f fun u _ ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hN : ∀ u : Fin 4, (leftNeighbors G u).Nonempty := fun u ↦ by
    rw [leftNeighbors_bipGraph]
    rcases fin4_mem_four hab hac had hbc hbd hcd u with rfl | rfl | rfl | rfl <;>
      [rw [hra]; rw [hrb]; rw [hrc]; rw [hrd]] <;> exact ⟨0, by decide⟩
  set s₀ := AuctionState.init (Fin 4) (Fin 4)
  set v₀ := chooseBest G w s₀.label a (hN a)
  have hv₀_mem : v₀ = 0 ∨ v₀ = 1 := by
    have hm := chooseBest_mem G w s₀.label a (hN a)
    rw [leftNeighbors_bipGraph, hra] at hm; simpa using hm
  let v₁ : Fin 4 := if v₀ = 0 then 1 else 0
  have hv₁_mem : v₁ = 0 ∨ v₁ = 1 := by rcases hv₀_mem with h | h <;> simp [v₁, h]
  have hv₀_ne_v₁ : v₀ ≠ v₁ := by rcases hv₀_mem with h | h <;> simp [v₁, h]
  have hv₀_ne_2 : v₀ ≠ 2 := by rcases hv₀_mem with h | h <;> simp [h]
  have hv₀_ne_3 : v₀ ≠ 3 := by rcases hv₀_mem with h | h <;> simp [h]
  have hv₁_ne_2 : v₁ ≠ 2 := by rcases hv₁_mem with h | h <;> simp [h]
  have hv₁_ne_3 : v₁ ≠ 3 := by rcases hv₁_mem with h | h <;> simp [h]
  have hpair : ({0, 1} : Finset (Fin 4)) = {v₀, v₁} := by
    rcases hv₀_mem with h | h <;> [rw [show v₁ = 1 by dsimp only [v₁]; rw [h]; rfl, h];
      rw [show v₁ = 0 by dsimp only [v₁]; rw [h]; rfl, h, Finset.pair_comm]]
  have hstep_init : ∀ B : ℝ, 0 ≤ B →
      (auctionStep G w 1 B)^[2] s₀ = pairState v₀ v₁ 1 2 (some a) (some b) [c, d] 2 0 :=
    fun B hB ↦ pairState_init_two_steps r f B hB a b [c, d] v₀ v₁ hv₀_ne_v₁
      (by simp [hlist]) (hN a) rfl (hra.trans hpair) (hrb.trans hpair)
      (by simp [hfa]) (by simp [hfb])
  have hcyc_reach : ∀ (B : ℝ) (k : ℕ), 6 * (k : ℝ) ≤ B →
      (auctionStep G w 1 B)^[2 + 6 * k] s₀ =
        pairState v₀ v₁ (6 * k + 1) (6 * k + 2) (some a) (some b) [c, d] (2 + 6 * k) 0 := by
    intro B k hB
    induction k with
    | zero => have h := hstep_init B (by linarith); norm_num; exact h
    | succ k ih =>
      have hk' : 6 * (k : ℝ) ≤ B := by push_cast at hB; linarith
      have hB' : 6 * (k : ℝ) + 6 ≤ B := by push_cast at hB; linarith
      rw [show 2 + 6 * (k + 1) = 6 + (2 + 6 * k) from by omega, Function.iterate_add_apply,
        ih hk']
      change auctionStep G w 1 B (auctionStep G w 1 B (auctionStep G w 1 B
        (auctionStep G w 1 B (auctionStep G w 1 B (auctionStep G w 1 B
          (pairState v₀ v₁ (6 * k + 1) (6 * k + 2) (some a) (some b) [c, d] (2 + 6 * k) 0)))))) =
        _
      rw [pairState_step_v₀ r f B v₀ v₁ hv₀_ne_v₁ c [d] _ _ _ _ a _ _ (hrc ▸ hpair)
        (by linarith) (by linarith) rfl (by simp [hfc]),
        pairState_step_v₁ r f B v₀ v₁ hv₀_ne_v₁ a [d] _ _ _ _ b _ _ (hra ▸ hpair)
        (by linarith) (by linarith) rfl (by simp [hfa]),
        pairState_step_v₀ r f B v₀ v₁ hv₀_ne_v₁ b [d] _ _ _ _ c _ _ (hrb ▸ hpair)
        (by linarith) (by linarith) rfl (by simp [hfb]),
        pairState_step_v₁ r f B v₀ v₁ hv₀_ne_v₁ c [d] _ _ _ _ a _ _ (hrc ▸ hpair)
        (by linarith) (by linarith) rfl (by simp [hfc]),
        pairState_step_v₀ r f B v₀ v₁ hv₀_ne_v₁ a [d] _ _ _ _ b _ _ (hra ▸ hpair)
        (by linarith) (by linarith) rfl (by simp [hfa]),
        pairState_step_v₁ r f B v₀ v₁ hv₀_ne_v₁ b [d] _ _ _ _ c _ _ (hrb ▸ hpair)
        (by linarith) (by linarith) rfl (by simp [hfb])]
      congr 1 <;> [push_cast; push_cast; omega] <;> ring
  have hfinish_d : ∀ (B : ℝ) (k_steps : ℕ) (L₀ L₁ : ℝ) (u₀ u₁ : Fin 4) (mov : ℕ),
      (auctionStep G w 1 B)^[k_steps] s₀ =
        pairState v₀ v₁ L₀ L₁ (some u₀) (some u₁) [d] mov 1 →
      0 ≤ B → 1 ≤ L₀ → 1 ≤ L₁ → f u₀ v₀ + f u₁ v₁ = 99 →
      IsMaximumMatching G (auctionMatching G w 1 B) ∧
      matchingWeight G w M_opt + (Fintype.card (Fin 4) : ℝ) * 1 <
        matchingWeight G w (auctionMatching G w 1 B) := by
    intro B k_steps L₀ L₁ u₀ u₁ mov hks hB hL₀ hL₁ hfsum
    set sd := (auctionStep G w 1 B)^[k_steps] s₀; set sf := auctionStep G w 1 B sd
    set v₂ := chooseBest G w sd.label d (hN d)
    have hv₂_mem : v₂ = 2 ∨ v₂ = 3 := by
      have hm := chooseBest_mem G w sd.label d (hN d); rw [leftNeighbors_bipGraph, hrd] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hbad : v₂ = 0 ∨ v₂ = 1 → False := fun h01 ↦ by
        have hle := chooseBest_le G w sd.label d (hN d)
          (v' := 2) (by rw [leftNeighbors_bipGraph, hrd]; decide)
        have h0 : sd.label 2 = 0 := by rw [hks]; simp [pairState, hv₀_ne_2.symm, hv₁_ne_2.symm]
        have hv₂_val : sd.label v₂ ≤ 0 := by simpa [w, mkSym2Weight_inl_inr, hfd, h0] using hle
        have hm' : v₂ = v₀ ∨ v₂ = v₁ := by
          rcases hv₀_mem with h | h <;> rcases h01 with h' | h' <;> simp [v₁, h, h']
        rcases hm' with h | h <;> rw [hks, h] at hv₂_val
        · simp [pairState] at hv₂_val; linarith
        · simp [pairState, hv₀_ne_v₁.symm] at hv₂_val; linarith
      rcases hm with h | h | h | h
      · exact (hbad (Or.inl h)).elim
      · exact (hbad (Or.inr h)).elim
      · exact Or.inl h
      · exact Or.inr h
    have hv₂_ne_0 : v₂ ≠ v₀ := by
      rcases hv₂_mem with h | h <;> rw [h] <;> [exact hv₀_ne_2.symm; exact hv₀_ne_3.symm]
    have hv₂_ne_1 : v₂ ≠ v₁ := by
      rcases hv₂_mem with h | h <;> rw [h] <;> [exact hv₁_ne_2.symm; exact hv₁_ne_3.symm]
    have hlab_v₂ : sd.label v₂ ≤ B := by
      rw [hks]; rcases hv₂_mem with h | h <;> rw [h] <;>
        simp [pairState, hv₀_ne_2.symm, hv₁_ne_2.symm, hv₀_ne_3.symm, hv₁_ne_3.symm, hB]
    have hv₂_part : sd.partner v₂ = none := by
      rw [hks]; rcases hv₂_mem with h | h <;> rw [h] <;>
        simp [pairState, hv₀_ne_2.symm, hv₁_ne_2.symm, hv₀_ne_3.symm, hv₁_ne_3.symm]
    have hsf_eq : sf.pending = [] ∧ sf.partner =
        fun v ↦ if v = v₂ then some d else if v = v₀ then some u₀
          else if v = v₁ then some u₁ else none := by
      dsimp only [sf]
      rw [auctionStep_cons_of_le G w 1 B (by rw [hks]; rfl) (hN d) hlab_v₂]
      dsimp only; refine ⟨?_, funext fun v ↦ ?_⟩
      · rw [show sd.partner (chooseBest G w sd.label d (hN d)) = none from hv₂_part]
      · by_cases h2 : v = v₂
        · subst h2; change Function.update sd.partner v₂ (some d) v₂ = _; simp
        · change Function.update sd.partner v₂ (some d) v = _
          rw [Function.update_of_ne h2, hks]; simp [pairState, h2]
    have hrun : auctionRun G w 1 B = sf := by
      have hnil :
          ((auctionStep G w 1 B)^[k_steps + 1] (AuctionState.init (Fin 4) (Fin 4))).pending =
            [] := by
        change ((auctionStep G w 1 B)^[k_steps + 1] s₀).pending = []
        rw [Function.iterate_succ_apply']; exact hsf_eq.1
      exact (auctionRun_eq_of_pending_nil G w one_pos B (k_steps + 1) hnil).trans
        (Function.iterate_succ_apply' _ _ _)
    have hcard_run : (auctionMatching G w 1 B).edgeSet.ncard = 3 := by
      rw [auctionMatching_edge_ncard G w one_pos, hrun, hsf_eq.2]
      let S3 : Finset (Fin 4) := {v₀, v₁, v₂}
      have hS_eq : (Finset.univ.filter fun v : Fin 4 ↦
          (if v = v₂ then some d else if v = v₀ then some u₀
            else if v = v₁ then some u₁ else none) ≠ none) = S3 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S3,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases h2 : v = v₂ <;> by_cases h0 : v = v₀ <;> by_cases h1 : v = v₁ <;>
          simp [h2, h0, h1, hv₂_ne_0.symm, hv₂_ne_1.symm, hv₀_ne_v₁.symm]
      rw [hS_eq, Finset.card_insert_of_notMem (by simp [hv₀_ne_v₁, hv₂_ne_0.symm]),
        Finset.card_insert_of_notMem (by simp [hv₂_ne_1.symm]), Finset.card_singleton]
    have hmax_run : IsMaximumMatching G (auctionMatching G w 1 B) :=
      (isMaximumMatching_iff G _).mpr ⟨auctionMatching_isMatching G w one_pos B,
        fun M' hM' ↦ (hcard_le_3 M' hM').trans_eq hcard_run.symm⟩
    have hwt_run : matchingWeight G w (auctionMatching G w 1 B) = 99 := by
      rw [auctionMatching_edge_eq_sum G w one_pos, hrun, hsf_eq.2]; dsimp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₂),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv₂_ne_0.symm, Finset.mem_univ _⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv₀_ne_v₁.symm,
          Finset.mem_erase.mpr ⟨hv₂_ne_1.symm, Finset.mem_univ _⟩⟩),
        Finset.sum_eq_zero (fun v hv ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
          simp [hv.1, hv.2.1, hv.2.2]),
        add_zero]
      simp only [↓reduceIte, hv₂_ne_0.symm, hv₂_ne_1.symm, hv₀_ne_v₁.symm, w,
        mkSym2Weight_inl_inr, hfd]
      linarith
    refine ⟨hmax_run, ?_⟩; rw [hwt_run, hMopt_wt]; norm_num
  have hpaper_res := by
    have hs200 : (auctionStep G w 1 200)^[200] s₀ =
        pairState v₀ v₁ 199 200 (some a) (some b) [c, d] 200 0 := by
      rw [show (200 : ℕ) = 2 + 6 * 33 from rfl, hcyc_reach 200 33 (by norm_num)]
      congr 1 <;> norm_num
    have hs203 : (auctionStep G w 1 200)^[203] s₀ =
        pairState v₀ v₁ 201 202 (some c) (some a) [d] 202 1 := by
      rw [show 203 = 3 + 200 from rfl, Function.iterate_add_apply, hs200]
      change auctionStep G w 1 200 (auctionStep G w 1 200 (auctionStep G w 1 200
        (pairState v₀ v₁ 199 200 (some a) (some b) [c, d] 200 0))) = _
      rw [pairState_step_v₀ r f 200 v₀ v₁ hv₀_ne_v₁ c [d] _ _ _ _ a _ _ (hrc ▸ hpair)
        (by norm_num) (by norm_num) rfl (by simp [hfc]),
        pairState_step_v₁ r f 200 v₀ v₁ hv₀_ne_v₁ a [d] _ _ _ _ b _ _ (hra ▸ hpair)
        (by norm_num) (by norm_num) rfl (by simp [hfa]),
        show (200 + 1 : ℝ) = 201 by norm_num, show (201 + 1 : ℝ) = 202 by norm_num]
      have hcb203 : chooseBest G w
          (pairState v₀ v₁ 201 202 (some c) (some a) [b, d] 202 0).label b (hN b) = v₀ := by
        refine chooseBest_eq_of_unique_lt G w _ b (hN b) v₀
          (by rw [leftNeighbors_bipGraph, hrb, hpair]; simp) fun v hv hne ↦ ?_
        rw [leftNeighbors_bipGraph, hrb, hpair] at hv
        have : v = v₁ := by simpa [hne] using hv
        subst this; simp [pairState, hv₀_ne_v₁.symm, w, mkSym2Weight_inl_inr, hfb]; norm_num
      rw [auctionStep_cons_of_gt G w 1 200 rfl (hN b)
        (by rw [hcb203]; simp [pairState]; norm_num)]; rfl
    exact hfinish_d 200 203 201 202 c a 202 hs203 (by norm_num) (by norm_num) (by norm_num)
      (by simp [hfc, hfa])
  have hsuf_res := by
    have hs302 : (auctionStep G w 1 300)^[302] s₀ =
        pairState v₀ v₁ 301 302 (some a) (some b) [c, d] 302 0 := by
      rw [show (302 : ℕ) = 2 + 6 * 50 from rfl, hcyc_reach 300 50 (by norm_num)]
      congr 1 <;> norm_num
    have hs303 : (auctionStep G w 1 300)^[303] s₀ =
        pairState v₀ v₁ 301 302 (some a) (some b) [d] 302 1 := by
      rw [show 303 = 1 + 302 from rfl, Function.iterate_add_apply, hs302]
      change auctionStep G w 1 300
        (pairState v₀ v₁ 301 302 (some a) (some b) [c, d] 302 0) = _
      have hcb303 : chooseBest G w
          (pairState v₀ v₁ 301 302 (some a) (some b) [c, d] 302 0).label c (hN c) = v₀ := by
        refine chooseBest_eq_of_unique_lt G w _ c (hN c) v₀
          (by rw [leftNeighbors_bipGraph, hrc, hpair]; simp) fun v hv hne ↦ ?_
        rw [leftNeighbors_bipGraph, hrc, hpair] at hv
        have : v = v₁ := by simpa [hne] using hv
        subst this; simp [pairState, hv₀_ne_v₁.symm, w, mkSym2Weight_inl_inr, hfc]; norm_num
      rw [auctionStep_cons_of_gt G w 1 300 rfl (hN c)
        (by rw [hcb303]; simp [pairState]; norm_num)]; rfl
    exact hfinish_d 300 303 301 302 a b 302 hs303 (by norm_num) (by norm_num) (by norm_num)
      (by simp [hfa, hfb])
  refine ⟨G, instDecidableRelBipGraph r, w, hbip, hconn, hno_lpm, M_opt,
    (isMaximumMatching_iff G M_opt).mpr
      ⟨hMopt_match, fun M' hM' ↦ (hcard_le_3 M' hM').trans_eq hMopt_card.symm⟩,
    fun M' _ ↦ hMopt_wt ▸ hM_nonneg M', ?_⟩
  rw [hBpaper, hBsuf]; exact ⟨hpaper_res.1, hpaper_res.2, hsuf_res.1, hsuf_res.2⟩

end CounterexampleFour

end Papers.arxiv_2101_07155
