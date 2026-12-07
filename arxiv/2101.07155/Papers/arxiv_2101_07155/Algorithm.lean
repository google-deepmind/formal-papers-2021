module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import PaperLib.Combinatorics.RandomBipartite.LocalSearchAllocation
public import Mathlib.Algebra.Order.Floor.Semifield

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
# The Gauss-Seidel Auction Algorithm for Weighted Bipartite Matchings

Formalizes the sequential (Gauss-Seidel) Auction algorithm (`Algorithm 1` and `Procedure 2`,
`MatchVertex`) of Khosla and Anand (`arXiv:2101.07155v1`, Section 2), including the Choice Rule,
Update Rule, state invariants, termination, matching extraction, `Proposition 1`, `Proposition 2`,
the move-count inequality in terms of the `(P - 1)`-th move labels, and the exact specialization
to unweighted Local Search Allocation (`SimpleGraph.lsaRun`) under constant edge weights.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2101_07155

section WeightsAndThresholds

/-- Maximum edge weight `w^{max}` of `w` over `G.edgeFinset` (defaulting to `0` when `G` has no
edges). -/
@[expose]
noncomputable def wMax {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) : ℝ :=
  if h : G.edgeFinset.Nonempty then (G.edgeFinset.image w).max' (h.image w) else 0

/-- Definitional unfolding of `wMax`. -/
theorem wMax_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) :
    wMax G w = if h : G.edgeFinset.Nonempty then (G.edgeFinset.image w).max' (h.image w) else 0 :=
  rfl

/-- Minimum edge weight `w^{min}` of `w` over `G.edgeFinset` (defaulting to `0` when `G` has no
edges). -/
@[expose]
noncomputable def wMin {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) : ℝ :=
  if h : G.edgeFinset.Nonempty then (G.edgeFinset.image w).min' (h.image w) else 0

/-- Definitional unfolding of `wMin`. -/
theorem wMin_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) :
    wMin G w = if h : G.edgeFinset.Nonempty then (G.edgeFinset.image w).min' (h.image w) else 0 :=
  rfl

/-- Every bipartite edge weight is at most `wMax G w`. -/
theorem weight_le_wMax {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {u : U} {v : V} (hadj : G.Adj (Sum.inl u) (Sum.inr v)) :
    w s(Sum.inl u, Sum.inr v) ≤ wMax G w := by
  have he : s(Sum.inl u, Sum.inr v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  have hne : G.edgeFinset.Nonempty := ⟨_, he⟩
  simp only [wMax, hne, ↓reduceDIte]
  exact Finset.le_max' (G.edgeFinset.image w) _ (Finset.mem_image_of_mem w he)

/-- Every bipartite edge weight is at least `wMin G w`. -/
theorem wMin_le_weight {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {u : U} {v : V} (hadj : G.Adj (Sum.inl u) (Sum.inr v)) :
    wMin G w ≤ w s(Sum.inl u, Sum.inr v) := by
  have he : s(Sum.inl u, Sum.inr v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  have hne : G.edgeFinset.Nonempty := ⟨_, he⟩
  simp only [wMin, hne, ↓reduceDIte]
  exact Finset.min'_le (G.edgeFinset.image w) _ (Finset.mem_image_of_mem w he)

/-- `wMin G w ≤ wMax G w` for every graph `G` and weight function `w`. -/
theorem wMin_le_wMax {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) :
    wMin G w ≤ wMax G w := by
  by_cases hne : G.edgeFinset.Nonempty
  · obtain ⟨e, he⟩ := hne
    have hne' : G.edgeFinset.Nonempty := ⟨e, he⟩
    simp only [wMin, wMax, hne', ↓reduceDIte]
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem w he)).trans
      (Finset.le_max' _ _ (Finset.mem_image_of_mem w he))
  · simp [wMin, wMax, hne]

/-- For any bipartite edge `(u, v)`, `0 ≤ w s(Sum.inl u, Sum.inr v) - wMin G w`. -/
theorem weight_sub_wMin_nonneg {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {u : U} {v : V} (hadj : G.Adj (Sum.inl u) (Sum.inr v)) :
    0 ≤ w s(Sum.inl u, Sum.inr v) - wMin G w :=
  sub_nonneg.mpr (wMin_le_weight G w hadj)

/-- For any bipartite edge `(u, v)`, `w s(Sum.inl u, Sum.inr v) - wMin ≤ wMax - wMin`. -/
theorem weight_sub_wMin_le {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {u : U} {v : V} (hadj : G.Adj (Sum.inl u) (Sum.inr v)) :
    w s(Sum.inl u, Sum.inr v) - wMin G w ≤ wMax G w - wMin G w :=
  sub_le_sub_right (weight_le_wMax G w hadj) (wMin G w)

/-- On constant edge weights `w ≡ c₀`, `wMax G w = wMin G w`. -/
theorem wMax_eq_wMin_of_const {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (c₀ : ℝ) :
    wMax G (fun _ ↦ c₀) = wMin G (fun _ ↦ c₀) := by
  refine le_antisymm ?_ (wMin_le_wMax G (fun _ ↦ c₀))
  by_cases hne : G.edgeFinset.Nonempty
  · simp only [wMax, wMin, hne, ↓reduceDIte]
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.le_min' _ _ _ fun z hz ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz
    exact le_rfl
  · simp [wMax, wMin, hne]

/-- The early-exit label threshold `(n / 2) * (w^{max} - w^{min} + ε)` written in Procedure 2
(`MatchVertex`) of `arXiv:2101.07155v1`. -/
@[expose]
noncomputable def paperThreshold {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε : ℝ) : ℝ :=
  ((Fintype.card V : ℝ) / 2) * (wMax G w - wMin G w + ε)

/-- Definitional unfolding of `paperThreshold`. -/
theorem paperThreshold_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε : ℝ) :
    paperThreshold G w ε = ((Fintype.card V : ℝ) / 2) * (wMax G w - wMin G w + ε) := rfl

/-- The alternating-path label bound `(n - 1) * (w^{max} - w^{min} + ε)` from
`label_le_of_leftPerfect` (guaranteeing zero discards on `chooseBest` for arbitrary weights
uses the full threshold `n * (w^{max} - w^{min} + ε)` in
`auctionDiscarded_eq_zero_of_hasLeftPerfectMatching`). -/
@[expose]
noncomputable def sufficientThreshold {U V : Type*} (G : SimpleGraph (U ⊕ V))
    [Fintype U] [Fintype V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε : ℝ) : ℝ :=
  ((Fintype.card V - 1 : ℕ) : ℝ) * (wMax G w - wMin G w + ε)

/-- Definitional unfolding of `sufficientThreshold`. -/
theorem sufficientThreshold_def {U V : Type*} (G : SimpleGraph (U ⊕ V))
    [Fintype U] [Fintype V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε : ℝ) :
    sufficientThreshold G w ε = ((Fintype.card V - 1 : ℕ) : ℝ) * (wMax G w - wMin G w + ε) := rfl

end WeightsAndThresholds

section AlgorithmSemantics

/-- State of the sequential (Gauss-Seidel) Auction algorithm (`Algorithm 1` / `Procedure 2`) on
bipartite graph `U ⊕ V`, maintaining right-vertex labels `label : V → ℝ`, partial assignments
`partner : V → Option U`, the stack `pending : List U` of unassigned left vertices, and counters
`moves` and `discarded`. -/
@[ext]
structure AuctionState (U V : Type*) where
  /-- Current price / label `L(v)` of each right vertex `v ∈ V`. -/
  label : V → ℝ
  /-- Current left vertex `T(v)` assigned to `v`, or `none` if `v` is free. -/
  partner : V → Option U
  /-- Stack of pending left vertices awaiting `MatchVertex`. -/
  pending : List U
  /-- Number of assignment moves executed so far (`P`). -/
  moves : ℕ
  /-- Number of left vertices discarded due to exceeding the label threshold. -/
  discarded : ℕ

/-- Initial state of `Algorithm 1`: `L(v) = 0` and `T(v) = none` for all `v ∈ V`, all left
vertices `U` queued in `pending`, and `moves = discarded = 0`. -/
@[expose]
noncomputable def AuctionState.init (U V : Type*) [Fintype U] : AuctionState U V where
  label := fun _ ↦ 0
  partner := fun _ ↦ none
  pending := Finset.univ.toList
  moves := 0
  discarded := 0

@[simp]
theorem AuctionState.init_label (U V : Type*) [Fintype U] (v : V) :
    (AuctionState.init U V).label v = 0 := rfl

@[simp]
theorem AuctionState.init_partner (U V : Type*) [Fintype U] (v : V) :
    (AuctionState.init U V).partner v = none := rfl

@[simp]
theorem AuctionState.init_pending (U V : Type*) [Fintype U] :
    (AuctionState.init U V).pending = Finset.univ.toList := rfl

@[simp]
theorem AuctionState.init_moves (U V : Type*) [Fintype U] :
    (AuctionState.init U V).moves = 0 := rfl

@[simp]
theorem AuctionState.init_discarded (U V : Type*) [Fintype U] :
    (AuctionState.init U V).discarded = 0 := rfl

/-- **Choice Rule** (`Procedure 2`, line 1; Eq. `(1)`): selects a neighbor `v ∈ N(u)` minimizing
`L(v) + w(u, v)`. -/
noncomputable def chooseBest {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (label : V → ℝ) (u : U)
    (hN : (leftNeighbors G u).Nonempty) : V :=
  (Finset.exists_min_image (leftNeighbors G u)
    (fun v ↦ label v + w s(Sum.inl u, Sum.inr v)) hN).choose

/-- `chooseBest G w label u hN` belongs to `leftNeighbors G u`. -/
theorem chooseBest_mem {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (label : V → ℝ) (u : U)
    (hN : (leftNeighbors G u).Nonempty) :
    chooseBest G w label u hN ∈ leftNeighbors G u :=
  (Finset.exists_min_image (leftNeighbors G u)
    (fun v ↦ label v + w s(Sum.inl u, Sum.inr v)) hN).choose_spec.1

/-- Choice Rule optimality (`Eq. (1)`): for every `v' ∈ N(u)`,
`L(v) + w(u, v) ≤ L(v') + w(u, v')`. -/
theorem chooseBest_le {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (label : V → ℝ) (u : U)
    (hN : (leftNeighbors G u).Nonempty) {v' : V} (hv' : v' ∈ leftNeighbors G u) :
    label (chooseBest G w label u hN) + w s(Sum.inl u, Sum.inr (chooseBest G w label u hN)) ≤
      label v' + w s(Sum.inl u, Sum.inr v') :=
  (Finset.exists_min_image (leftNeighbors G u)
    (fun v ↦ label v + w s(Sum.inl u, Sum.inr v)) hN).choose_spec.2 v' hv'

/-- **Update Rule** (`Procedure 2`, line 5; Eq. `(2)`): computes the updated label of `v` as
`min_{v' ∈ N(u) \ {v}} (L(v') + w(u, v')) - w(u, v) + ε` (and `L(v) + ε` when `N(u) = {v}`). -/
@[expose]
noncomputable def updateLabel {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε : ℝ)
    (label : V → ℝ) (u : U) (v : V) : ℝ :=
  let N' := (leftNeighbors G u).erase v
  if hN' : N'.Nonempty then
    (N'.image fun v' ↦ label v' + w s(Sum.inl u, Sum.inr v')).min' (hN'.image _) -
      w s(Sum.inl u, Sum.inr v) + ε
  else
    label v + ε

/-- When `N(u) \ {v}` is nonempty, `updateLabel` equals the explicit second-best minimum formula
of `Eq. (2)`. -/
theorem updateLabel_eq_of_erase_nonempty {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε : ℝ)
    (label : V → ℝ) (u : U) (v : V)
    (hN' : ((leftNeighbors G u).erase v).Nonempty) :
    updateLabel G w ε label u v =
      (((leftNeighbors G u).erase v).image
        fun v' ↦ label v' + w s(Sum.inl u, Sum.inr v')).min' (hN'.image _) -
        w s(Sum.inl u, Sum.inr v) + ε := by
  simp [updateLabel, hN']

/-- Combining Choice Rule and Update Rule yields `L(v) + ε ≤ updateLabel G w ε label u v`. -/
theorem label_add_eps_le_updateLabel {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε : ℝ)
    (label : V → ℝ) (u : U) (hN : (leftNeighbors G u).Nonempty) :
    label (chooseBest G w label u hN) + ε ≤
      updateLabel G w ε label u (chooseBest G w label u hN) := by
  set v := chooseBest G w label u hN
  set N' := (leftNeighbors G u).erase v
  by_cases hN' : N'.Nonempty
  · rw [updateLabel_eq_of_erase_nonempty G w ε label u v hN']
    have hle : label v + w s(Sum.inl u, Sum.inr v) ≤
        (N'.image fun v' ↦ label v' + w s(Sum.inl u, Sum.inr v')).min' (hN'.image _) := by
      refine Finset.le_min' _ _ _ ?_
      intro y hy
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hy
      exact chooseBest_le G w label u hN (Finset.mem_of_mem_erase hv')
    linarith
  · rw [updateLabel]
    have hN'' : ¬ ((leftNeighbors G u).erase v).Nonempty := hN'
    simp only [hN'', ↓reduceDIte, le_refl]

/-- Upper bound on `updateLabel` against any alternative neighbor `v' ∈ N(u) \ {v}`. -/
theorem updateLabel_le_of_mem_erase {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε : ℝ)
    (label : V → ℝ) (u : U) (v : V) {v' : V} (hv' : v' ∈ (leftNeighbors G u).erase v) :
    updateLabel G w ε label u v ≤
      label v' + w s(Sum.inl u, Sum.inr v') - w s(Sum.inl u, Sum.inr v) + ε := by
  have hN' : ((leftNeighbors G u).erase v).Nonempty := ⟨v', hv'⟩
  rw [updateLabel_eq_of_erase_nonempty G w ε label u v hN']
  have hmin : (((leftNeighbors G u).erase v).image
      fun z ↦ label z + w s(Sum.inl u, Sum.inr z)).min' (hN'.image _) ≤
      label v' + w s(Sum.inl u, Sum.inr v') :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv')
  linarith

/-- Single deterministic step of the Auction algorithm with weight `w`, parameter `ε`, and
label threshold `B`. -/
noncomputable def auctionStep {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s : AuctionState U V) : AuctionState U V :=
  match s.pending with
  | [] => s
  | u :: rest =>
    if hN : (leftNeighbors G u).Nonempty then
      let v := chooseBest G w s.label u hN
      if s.label v ≤ B then
        let newLabel := updateLabel G w ε s.label u v
        { label := Function.update s.label v newLabel
          partner := Function.update s.partner v (some u)
          pending := match s.partner v with
            | none => rest
            | some y => y :: rest
          moves := s.moves + 1
          discarded := s.discarded }
      else
        { s with pending := rest, discarded := s.discarded + 1 }
    else
      { s with pending := rest, discarded := s.discarded + 1 }

@[simp]
theorem auctionStep_of_pending_eq_nil {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    {s : AuctionState U V} (h : s.pending = []) :
    auctionStep G w ε B s = s := by
  simp [auctionStep, h]

/-- `auctionStep` discards `u` when `leftNeighbors G u` is empty. -/
theorem auctionStep_cons_of_not_nonempty {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    {s : AuctionState U V} {u : U} {rest : List U}
    (hpend : s.pending = u :: rest) (hN : ¬ (leftNeighbors G u).Nonempty) :
    auctionStep G w ε B s = { s with pending := rest, discarded := s.discarded + 1 } := by
  rw [auctionStep, hpend]; dsimp only; split_ifs; rfl

/-- `auctionStep` discards `u` when the chosen neighbor's label exceeds `B`. -/
theorem auctionStep_cons_of_gt {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    {s : AuctionState U V} {u : U} {rest : List U}
    (hpend : s.pending = u :: rest) (hN : (leftNeighbors G u).Nonempty)
    (hv_gt : B < s.label (chooseBest G w s.label u hN)) :
    auctionStep G w ε B s = { s with pending := rest, discarded := s.discarded + 1 } := by
  have hnot_le : ¬ s.label (chooseBest G w s.label u hN) ≤ B := not_le.mpr hv_gt
  rw [auctionStep, hpend]; dsimp only; split_ifs; rfl

/-- `auctionStep` updates `label`, `partner`, and `pending` when the chosen neighbor's label is
`≤ B`. -/
theorem auctionStep_cons_of_le {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    {s : AuctionState U V} {u : U} {rest : List U}
    (hpend : s.pending = u :: rest) (hN : (leftNeighbors G u).Nonempty)
    (hv_le : s.label (chooseBest G w s.label u hN) ≤ B) :
    let v := chooseBest G w s.label u hN
    let newLabel := updateLabel G w ε s.label u v
    auctionStep G w ε B s =
      { label := Function.update s.label v newLabel
        partner := Function.update s.partner v (some u)
        pending := match s.partner v with
          | none => rest
          | some y => y :: rest
        moves := s.moves + 1
        discarded := s.discarded } := by
  rw [auctionStep, hpend]; dsimp only; split_ifs; rfl

/-- One-step nondeterministic transition relation for the Auction algorithm allowing arbitrary
tie-breaking among minimum-cost neighbors `v ∈ N(u)` (matching Procedure 2 line 1). -/
noncomputable def AuctionTraceStep {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s s' : AuctionState U V) : Prop :=
  match s.pending with
  | [] => s' = s
  | u :: rest =>
    if (leftNeighbors G u).Nonempty then
      ∃ v ∈ leftNeighbors G u,
        (∀ v' ∈ leftNeighbors G u,
          s.label v + w s(Sum.inl u, Sum.inr v) ≤ s.label v' + w s(Sum.inl u, Sum.inr v')) ∧
        s' =
          if s.label v ≤ B then
            let newLabel := updateLabel G w ε s.label u v
            { label := Function.update s.label v newLabel
              partner := Function.update s.partner v (some u)
              pending := match s.partner v with
                | none => rest
                | some y => y :: rest
              moves := s.moves + 1
              discarded := s.discarded }
          else
            { s with pending := rest, discarded := s.discarded + 1 }
    else
      s' = { s with pending := rest, discarded := s.discarded + 1 }

/-- Every deterministic `auctionStep` transition is a valid `AuctionTraceStep`. -/
theorem auctionStep_traceStep {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s : AuctionState U V) :
    AuctionTraceStep G w ε B s (auctionStep G w ε B s) := by
  rw [AuctionTraceStep, auctionStep]
  cases hp : s.pending with
  | nil => rfl
  | cons u rest =>
    dsimp only
    by_cases hN : (leftNeighbors G u).Nonempty
    · simp only [hN, ↓reduceDIte]
      exact ⟨chooseBest G w s.label u hN, chooseBest_mem G w s.label u hN,
        fun v' hv' ↦ chooseBest_le G w s.label u hN hv', rfl⟩
    · simp [hN]

/-- Sufficient iteration budget `|V| * (⌈max B 0 / ε⌉₊ + 1) + |U| + 1` guaranteeing termination
of `auctionStep G w ε B` for any `ε > 0`. -/
@[expose]
noncomputable def auctionDefaultFuel (U V : Type*) [Fintype U] [Fintype V] (B ε : ℝ) : ℕ :=
  Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) + Fintype.card U + 1

/-- Definitional unfolding of `auctionDefaultFuel`. -/
theorem auctionDefaultFuel_def (U V : Type*) [Fintype U] [Fintype V] (B ε : ℝ) :
    auctionDefaultFuel U V B ε =
      Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) + Fintype.card U + 1 :=
  rfl

/-- Terminal state obtained by running `auctionStep G w ε B` for `auctionDefaultFuel U V B ε`
steps from `AuctionState.init U V`. -/
@[expose]
noncomputable def auctionRun {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) :
    AuctionState U V :=
  (auctionStep G w ε B)^[auctionDefaultFuel U V B ε] (AuctionState.init U V)

/-- Definitional unfolding of `auctionRun`. -/
theorem auctionRun_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) :
    auctionRun G w ε B =
      (auctionStep G w ε B)^[auctionDefaultFuel U V B ε] (AuctionState.init U V) := rfl

/-- Total number of assignment moves `P` executed by `auctionRun G w ε B`. -/
@[expose]
noncomputable def auctionMoves {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) : ℕ :=
  (auctionRun G w ε B).moves

/-- Definitional unfolding of `auctionMoves`. -/
@[simp]
theorem auctionMoves_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) :
    auctionMoves G w ε B = (auctionRun G w ε B).moves := rfl

/-- Total number of left vertices discarded by `auctionRun G w ε B`. -/
@[expose]
noncomputable def auctionDiscarded {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) : ℕ :=
  (auctionRun G w ε B).discarded

/-- Definitional unfolding of `auctionDiscarded`. -/
@[simp]
theorem auctionDiscarded_def {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) :
    auctionDiscarded G w ε B = (auctionRun G w ε B).discarded := rfl

end AlgorithmSemantics

section InvariantsAndProps

/-- Set of currently matched left vertices in `s`. -/
def matchedLeftSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    (s : AuctionState U V) : Finset U :=
  Finset.univ.filter fun u : U ↦ ∃ v : V, s.partner v = some u

/-- Membership characterization for `matchedLeftSet`. -/
@[simp]
theorem mem_matchedLeftSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    (s : AuctionState U V) (u : U) :
    u ∈ matchedLeftSet s ↔ ∃ v : V, s.partner v = some u := by
  simp [matchedLeftSet]

/-- Set of currently matched right vertices in `s`. -/
def matchedRightSet {U V : Type*} [Fintype V] (s : AuctionState U V) : Finset V :=
  Finset.univ.filter fun v : V ↦ s.partner v ≠ none

/-- Membership characterization for `matchedRightSet`. -/
@[simp]
theorem mem_matchedRightSet {U V : Type*} [Fintype V] (s : AuctionState U V) (v : V) :
    v ∈ matchedRightSet s ↔ s.partner v ≠ none := by
  simp [matchedRightSet]

/-- Core structural invariants maintained throughout execution of the Auction algorithm for `ε > 0`.
-/
structure AuctionInv {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s : AuctionState U V) : Prop where
  /-- Every assigned pair `(u, v)` is an edge of `G`. -/
  partner_adj : ∀ v : V, ∀ u : U, s.partner v = some u → G.Adj (Sum.inl u) (Sum.inr v)
  /-- Each left vertex is assigned to at most one right vertex. -/
  partner_inj : ∀ v₁ v₂ : V, ∀ u : U, s.partner v₁ = some u → s.partner v₂ = some u → v₁ = v₂
  /-- The pending stack contains no duplicate left vertices. -/
  nodup_pending : s.pending.Nodup
  /-- Every currently matched left vertex is absent from `s.pending`. -/
  disjoint_pending : ∀ v : V, ∀ u : U, s.partner v = some u → u ∉ s.pending
  /-- Every free right vertex (`partner v = none`) has label `0`. -/
  label_eq_zero_of_partner_none : ∀ v : V, s.partner v = none → s.label v = 0
  /-- Every matched right vertex has label at least `ε`. -/
  eps_le_label_of_partner_some : ∀ v : V, ∀ u : U, s.partner v = some u → ε ≤ s.label v
  /-- Every label is nonnegative. -/
  label_nonneg : ∀ v : V, 0 ≤ s.label v
  /-- Conservation of left vertices across matched, pending, and discarded sets. -/
  card_sum : (matchedLeftSet s).card + s.pending.length + s.discarded = Fintype.card U
  /-- Move-count potential bound `ε * s.moves ≤ ∑_{v ∈ V} min (L(v)) (max B 0 + ε)`. -/
  eps_mul_moves_le_sum_min :
    ε * (s.moves : ℝ) ≤ ∑ v : V, min (s.label v) (max B 0 + ε)
  /-- Move-count lower bound `ε * s.moves ≤ ∑_{v ∈ V} L(v)`. -/
  eps_mul_moves_le_sum_label : ε * (s.moves : ℝ) ≤ ∑ v : V, s.label v
  /-- `Proposition 2`: for every matched edge `(u, v)`,
  `L(v) ≤ L(v') + w(u, v') - w(u, v) + ε` for all `v' ∈ N(u) \ {v}`. -/
  matched_label_le : ∀ v : V, ∀ u : U, s.partner v = some u →
    ∀ v' ∈ (leftNeighbors G u).erase v,
      s.label v ≤ s.label v' + w s(Sum.inl u, Sum.inr v') - w s(Sum.inl u, Sum.inr v) + ε

private lemma matchedLeftSet_update {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (s : AuctionState U V) (u : U) (v : V)
    (hinj : ∀ v₁ v₂ : V, ∀ u' : U, s.partner v₁ = some u' → s.partner v₂ = some u' → v₁ = v₂) :
    matchedLeftSet { s with partner := Function.update s.partner v (some u) } =
      match s.partner v with
      | none => insert u (matchedLeftSet s)
      | some y => insert u ((matchedLeftSet s).erase y) := by
  ext x
  cases hp : s.partner v with
  | none =>
    simp only [matchedLeftSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v', hv'⟩
      by_cases hv : v' = v
      · subst hv; rw [Function.update_self] at hv'; exact Or.inl (Option.some.inj hv').symm
      · rw [Function.update_of_ne hv] at hv'; exact Or.inr ⟨v', hv'⟩
    · rintro (rfl | ⟨v', hv'⟩)
      · exact ⟨v, Function.update_self _ _ _⟩
      · have hv : v' ≠ v := fun h ↦ by subst h; rw [hp] at hv'; cases hv'
        exact ⟨v', by rwa [Function.update_of_ne hv]⟩
  | some y =>
    simp only [matchedLeftSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v', hv'⟩
      by_cases hv : v' = v
      · subst hv; rw [Function.update_self] at hv'; exact Or.inl (Option.some.inj hv').symm
      · rw [Function.update_of_ne hv] at hv'
        refine Or.inr ⟨fun hxy ↦ hv (hinj v' v y (hxy ▸ hv') hp), v', hv'⟩
    · rintro (rfl | ⟨hxy, v', hv'⟩)
      · exact ⟨v, Function.update_self _ _ _⟩
      · have hv : v' ≠ v := fun h ↦ by
          subst h; rw [hp] at hv'; exact hxy (Option.some.inj hv').symm
        exact ⟨v', by rwa [Function.update_of_ne hv]⟩

private lemma matchedLeftSet_card_update {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (s : AuctionState U V)
    (hinj : ∀ v₁ v₂ : V, ∀ u' : U, s.partner v₁ = some u' → s.partner v₂ = some u' → v₁ = v₂)
    (hdisj : ∀ v : V, ∀ u : U, s.partner v = some u → u ∉ s.pending)
    (u : U) (rest : List U) (hpend : s.pending = u :: rest) (v : V) :
    (matchedLeftSet { s with partner := Function.update s.partner v (some u) }).card +
      (match s.partner v with | none => rest | some y => y :: rest).length =
      (matchedLeftSet s).card + s.pending.length := by
  have hu_not_mem : u ∉ matchedLeftSet s := by
    simp only [matchedLeftSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro v' hv'
    exact hdisj v' u hv' (by simp [hpend])
  rw [matchedLeftSet_update s u v hinj]
  cases hp : s.partner v with
  | none =>
    rw [Finset.card_insert_of_notMem hu_not_mem, hpend, List.length_cons]
    dsimp only
    omega
  | some y =>
    have hy_mem : y ∈ matchedLeftSet s := by
      simp only [matchedLeftSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hp⟩
    have hu_not_erase : u ∉ (matchedLeftSet s).erase y :=
      fun h ↦ hu_not_mem (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hu_not_erase, Finset.card_erase_of_mem hy_mem, hpend]
    simp only [List.length_cons]
    have hpos : 1 ≤ (matchedLeftSet s).card := Finset.card_pos.mpr ⟨y, hy_mem⟩
    omega

/-- `AuctionInv` holds on the initial state `AuctionState.init U V` when `0 < ε`. -/
theorem auctionInv_init {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (B : ℝ) :
    AuctionInv G w ε B (AuctionState.init U V) where
  partner_adj := by simp
  partner_inj := by simp
  nodup_pending := Finset.nodup_toList _
  disjoint_pending := by simp
  label_eq_zero_of_partner_none := by simp
  eps_le_label_of_partner_some := by simp
  label_nonneg := by simp
  card_sum := by
    have hemp : matchedLeftSet (AuctionState.init U V) = ∅ := by
      ext u; simp [matchedLeftSet]
    simp [hemp]
  eps_mul_moves_le_sum_min := by
    simp only [AuctionState.init_moves, CharP.cast_eq_zero, mul_zero, AuctionState.init_label]
    refine Finset.sum_nonneg fun _ _ ↦ le_min le_rfl ?_
    linarith [le_max_right B 0]
  eps_mul_moves_le_sum_label := by simp
  matched_label_le := by simp

private lemma auctionInv_move {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε B : ℝ}
    (hε : 0 < ε) (s : AuctionState U V) (u : U) (rest : List U)
    (hpend : s.pending = u :: rest) (hN : (leftNeighbors G u).Nonempty)
    (hv_le : s.label (chooseBest G w s.label u hN) ≤ B)
    (hinv : AuctionInv G w ε B s) :
    let v := chooseBest G w s.label u hN
    let newLabel := updateLabel G w ε s.label u v
    AuctionInv G w ε B
      { label := Function.update s.label v newLabel
        partner := Function.update s.partner v (some u)
        pending := match s.partner v with | none => rest | some y => y :: rest
        moves := s.moves + 1
        discarded := s.discarded } := by
  dsimp only
  set v := chooseBest G w s.label u hN
  set newLabel := updateLabel G w ε s.label u v
  have hv_mem : v ∈ leftNeighbors G u := chooseBest_mem G w s.label u hN
  have hinc : s.label v + ε ≤ newLabel := label_add_eps_le_updateLabel G w ε s.label u hN
  have hnodup_cons : (u :: rest).Nodup := hpend ▸ hinv.nodup_pending
  have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hnodup_cons).1
  have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hnodup_cons).2
  refine
    { partner_adj := ?_
      partner_inj := ?_
      nodup_pending := ?_
      disjoint_pending := ?_
      label_eq_zero_of_partner_none := ?_
      eps_le_label_of_partner_some := ?_
      label_nonneg := ?_
      card_sum := ?_
      eps_mul_moves_le_sum_min := ?_
      eps_mul_moves_le_sum_label := ?_
      matched_label_le := ?_ }
  · intro v' u' hp
    dsimp only at hp
    by_cases hvv' : v' = v
    · rw [hvv', Function.update_self] at hp; cases hp
      rw [hvv']
      exact (mem_leftNeighbors G u v).mp hv_mem
    · rw [Function.update_of_ne hvv'] at hp
      exact hinv.partner_adj v' u' hp
  · intro v₁ v₂ u' hp₁ hp₂
    dsimp only at hp₁ hp₂
    by_cases hv₁ : v₁ = v <;> by_cases hv₂ : v₂ = v
    · exact hv₁.trans hv₂.symm
    · rw [hv₁, Function.update_self] at hp₁; rw [Function.update_of_ne hv₂] at hp₂
      cases hp₁
      exact absurd (by simp [hpend]) (hinv.disjoint_pending v₂ u hp₂)
    · rw [Function.update_of_ne hv₁] at hp₁; rw [hv₂, Function.update_self] at hp₂
      cases hp₂
      exact absurd (by simp [hpend]) (hinv.disjoint_pending v₁ u hp₁)
    · rw [Function.update_of_ne hv₁] at hp₁; rw [Function.update_of_ne hv₂] at hp₂
      exact hinv.partner_inj v₁ v₂ u' hp₁ hp₂
  · dsimp only
    cases hp : s.partner v with
    | none => exact hnodup_rest
    | some y =>
      refine List.nodup_cons.mpr ⟨fun hy ↦ ?_, hnodup_rest⟩
      exact hinv.disjoint_pending v y hp (by simp [hpend, hy])
  · intro v' u' hp hmem
    dsimp only at hp hmem
    by_cases hvv' : v' = v
    · rw [hvv', Function.update_self] at hp; cases hp
      cases hpv : s.partner v with
      | none => rw [hpv] at hmem; exact hu_not_rest hmem
      | some y =>
        rw [hpv] at hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hinv.disjoint_pending v u hpv (by simp [hpend])
        · exact hu_not_rest hmem
    · rw [Function.update_of_ne hvv'] at hp
      cases hpv : s.partner v with
      | none =>
        rw [hpv] at hmem
        exact hinv.disjoint_pending v' u' hp (by simp [hpend, hmem])
      | some y =>
        rw [hpv] at hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hvv' (hinv.partner_inj v' v u' hp hpv)
        · exact hinv.disjoint_pending v' u' hp (by simp [hpend, hmem])
  · intro v' hp
    dsimp only at hp ⊢
    by_cases hvv' : v' = v
    · rw [hvv', Function.update_self] at hp; cases hp
    · rw [Function.update_of_ne hvv'] at hp ⊢
      exact hinv.label_eq_zero_of_partner_none v' hp
  · intro v' u' hp
    dsimp only at hp ⊢
    by_cases hvv' : v' = v
    · rw [hvv', Function.update_self] at hp ⊢
      have := hinv.label_nonneg v
      linarith
    · rw [Function.update_of_ne hvv'] at hp ⊢
      exact hinv.eps_le_label_of_partner_some v' u' hp
  · intro v'
    dsimp only
    by_cases hvv' : v' = v
    · rw [hvv', Function.update_self]
      have := hinv.label_nonneg v
      linarith
    · rw [Function.update_of_ne hvv']
      exact hinv.label_nonneg v'
  · dsimp only
    have hcard := matchedLeftSet_card_update s hinv.partner_inj hinv.disjoint_pending
      u rest hpend v
    have hcs := hinv.card_sum
    change (matchedLeftSet { s with partner := Function.update s.partner v (some u) }).card +
      (match s.partner v with | none => rest | some y => y :: rest).length +
      s.discarded = Fintype.card U
    omega
  · dsimp only
    have hsum_upd : ∑ v' : V, min (Function.update s.label v newLabel v') (max B 0 + ε) =
        (∑ v' : V, min (s.label v') (max B 0 + ε)) - min (s.label v) (max B 0 + ε) +
          min newLabel (max B 0 + ε) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v), Function.update_self]
      have herase : ∑ x ∈ Finset.univ.erase v, min (Function.update s.label v newLabel x)
          (max B 0 + ε) = ∑ x ∈ Finset.univ.erase v, min (s.label x) (max B 0 + ε) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [herase]
      ring
    have hmin_old : min (s.label v) (max B 0 + ε) = s.label v :=
      min_eq_left (by linarith [le_max_left B 0])
    have hmin_new : s.label v + ε ≤ min newLabel (max B 0 + ε) :=
      le_min hinc (by linarith [le_max_left B 0])
    have hprev := hinv.eps_mul_moves_le_sum_min
    push_cast
    linarith
  · dsimp only
    have hsum_upd : ∑ v' : V, Function.update s.label v newLabel v' =
        (∑ v' : V, s.label v') - s.label v + newLabel := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v), Function.update_self]
      have herase : ∑ x ∈ Finset.univ.erase v, Function.update s.label v newLabel x =
          ∑ x ∈ Finset.univ.erase v, s.label x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [herase]
      ring
    have hprev := hinv.eps_mul_moves_le_sum_label
    push_cast
    linarith
  · intro v' u' hp z hz
    dsimp only at hp ⊢
    by_cases hvv' : v' = v
    · rw [hvv', Function.update_self] at hp ⊢
      have hu_eq : u' = u := (Option.some.inj hp).symm
      subst hu_eq
      rw [hvv'] at hz
      have hzv : z ≠ v := Finset.ne_of_mem_erase hz
      rw [Function.update_of_ne hzv]
      exact updateLabel_le_of_mem_erase G w ε s.label u' v hz
    · rw [Function.update_of_ne hvv'] at hp ⊢
      have hold := hinv.matched_label_le v' u' hp z hz
      by_cases hzv : z = v
      · rw [hzv] at hold ⊢; rw [Function.update_self]; linarith
      · rw [Function.update_of_ne hzv]; exact hold

private lemma auctionInv_discard {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (s : AuctionState U V) (u : U) (rest : List U)
    (hpend : s.pending = u :: rest) (hinv : AuctionInv G w ε B s) :
    AuctionInv G w ε B { s with pending := rest, discarded := s.discarded + 1 } := by
  have hnodup_cons : (u :: rest).Nodup := hpend ▸ hinv.nodup_pending
  have hml : matchedLeftSet { s with pending := rest, discarded := s.discarded + 1 } =
      matchedLeftSet s := rfl
  refine
    { partner_adj := hinv.partner_adj
      partner_inj := hinv.partner_inj
      nodup_pending := (List.nodup_cons.mp hnodup_cons).2
      disjoint_pending := fun v u' hp hmem ↦ hinv.disjoint_pending v u' hp (by simp [hpend, hmem])
      label_eq_zero_of_partner_none := hinv.label_eq_zero_of_partner_none
      eps_le_label_of_partner_some := hinv.eps_le_label_of_partner_some
      label_nonneg := hinv.label_nonneg
      card_sum := by
        have hcs := hinv.card_sum
        rw [hpend, List.length_cons] at hcs
        dsimp only
        rw [hml]
        omega
      eps_mul_moves_le_sum_min := hinv.eps_mul_moves_le_sum_min
      eps_mul_moves_le_sum_label := hinv.eps_mul_moves_le_sum_label
      matched_label_le := hinv.matched_label_le }

/-- `AuctionInv` is preserved by `auctionStep G w ε B` for any `ε > 0`. -/
theorem auctionInv_step {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε B : ℝ}
    (hε : 0 < ε) (s : AuctionState U V) (hinv : AuctionInv G w ε B s) :
    AuctionInv G w ε B (auctionStep G w ε B s) := by
  rw [auctionStep]
  cases hp : s.pending with
  | nil => exact hinv
  | cons u rest =>
    dsimp only
    split_ifs with hN hv_le
    · exact auctionInv_move G w hε s u rest hp hN hv_le hinv
    · exact auctionInv_discard G w ε B s u rest hp hinv
    · exact auctionInv_discard G w ε B s u rest hp hinv

/-- `AuctionInv` holds after any number `k` of `auctionStep` iterations when `0 < ε`. -/
theorem auctionInv_iterate {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε B : ℝ}
    (hε : 0 < ε) (k : ℕ) :
    AuctionInv G w ε B ((auctionStep G w ε B)^[k] (AuctionState.init U V)) := by
  induction k with
  | zero => exact auctionInv_init G w hε B
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact auctionInv_step G w hε _ ih

/-- `AuctionInv` holds on the terminal state `auctionRun G w ε B` when `0 < ε`. -/
theorem auctionInv_run {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε B : ℝ}
    (hε : 0 < ε) :
    AuctionInv G w ε B (auctionRun G w ε B) :=
  auctionInv_iterate G w hε _

/-- Move-count upper bound `s.moves ≤ |V| * (⌈max B 0 / ε⌉₊ + 1)` from `AuctionInv`. -/
theorem AuctionInv.moves_le_cap {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {G : SimpleGraph (U ⊕ V)} [DecidableRel G.Adj] {w : Sym2 (U ⊕ V) → ℝ}
    {ε B : ℝ} (hε : 0 < ε) {s : AuctionState U V} (hinv : AuctionInv G w ε B s) :
    s.moves ≤ Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) := by
  have hsum : ∑ v : V, min (s.label v) (max B 0 + ε) ≤
      (Fintype.card V : ℝ) * (max B 0 + ε) := by
    calc
      ∑ v : V, min (s.label v) (max B 0 + ε) ≤ ∑ _v : V, (max B 0 + ε) :=
        Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = (Fintype.card V : ℝ) * (max B 0 + ε) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hceil : max B 0 ≤ ε * (Nat.ceil (max B 0 / ε) : ℝ) := by
    have := Nat.le_ceil (max B 0 / ε)
    exact ((div_le_iff₀ hε).mp this).trans_eq (mul_comm _ _)
  have hmul : ε * (s.moves : ℝ) ≤
      ε * ((Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) : ℕ) : ℝ) := by
    have h1 := hinv.eps_mul_moves_le_sum_min.trans hsum
    have h2 : max B 0 + ε ≤ ε * ((Nat.ceil (max B 0 / ε) : ℝ) + 1) := by linarith
    have h3 : (Fintype.card V : ℝ) * (max B 0 + ε) ≤
        (Fintype.card V : ℝ) * (ε * ((Nat.ceil (max B 0 / ε) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    calc
      ε * (s.moves : ℝ) ≤ (Fintype.card V : ℝ) * (max B 0 + ε) := h1
      _ ≤ (Fintype.card V : ℝ) * (ε * ((Nat.ceil (max B 0 / ε) : ℝ) + 1)) := h3
      _ = ε * ((Fintype.card V * (Nat.ceil (max B 0 / ε) + 1) : ℕ) : ℝ) := by
        push_cast; ring
  exact Nat.cast_le.mp (le_of_mul_le_mul_left hmul hε)

private lemma iterate_pending_nil_of_le {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s : AuctionState U V) {k m : ℕ} (hkm : k ≤ m)
    (hk : ((auctionStep G w ε B)^[k] s).pending = []) :
    ((auctionStep G w ε B)^[m] s).pending = [] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    simp [ih (by omega)]

/-- Termination: for every `ε > 0`, `auctionRun G w ε B` exhausts the pending queue. -/
theorem auctionRun_pending_eq_nil {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    (auctionRun G w ε B).pending = [] := by
  classical
  rw [auctionRun]
  by_contra hne
  set fuel := auctionDefaultFuel U V B ε
  have hstep_sum : ∀ k < fuel,
      ((auctionStep G w ε B)^[k + 1] (AuctionState.init U V)).moves +
      ((auctionStep G w ε B)^[k + 1] (AuctionState.init U V)).discarded =
      ((auctionStep G w ε B)^[k] (AuctionState.init U V)).moves +
      ((auctionStep G w ε B)^[k] (AuctionState.init U V)).discarded + 1 := by
    intro k hk
    have hk_ne : ((auctionStep G w ε B)^[k] (AuctionState.init U V)).pending ≠ [] :=
      fun hnil ↦ hne (iterate_pending_nil_of_le G w ε B _ (by omega) hnil)
    rw [Function.iterate_succ_apply', auctionStep]
    cases hp : ((auctionStep G w ε B)^[k] (AuctionState.init U V)).pending with
    | nil => exact absurd hp hk_ne
    | cons u rest =>
      dsimp only
      split_ifs <;> dsimp only <;> omega
  have hsum_eq : ∀ k ≤ fuel,
      ((auctionStep G w ε B)^[k] (AuctionState.init U V)).moves +
      ((auctionStep G w ε B)^[k] (AuctionState.init U V)).discarded = k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [hstep_sum k (by omega), ih (by omega)]
  have hfin := hsum_eq fuel le_rfl
  have hinv := auctionInv_iterate G w hε fuel (B := B)
  have hcap := hinv.moves_le_cap hε
  have hcs := hinv.card_sum
  have hdisc :
      ((auctionStep G w ε B)^[fuel] (AuctionState.init U V)).discarded ≤ Fintype.card U := by
    omega
  dsimp only [fuel, auctionDefaultFuel] at hfin hcap hdisc
  omega

/-- `Proposition 1`: in every assignment move step, the chosen right vertex
`v` increases in label by at least `ε`, while all other right vertices keep their exact labels. -/
theorem proposition_one {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s : AuctionState U V) (u : U) (rest : List U) (hpend : s.pending = u :: rest)
    (hN : (leftNeighbors G u).Nonempty)
    (hv_le : s.label (chooseBest G w s.label u hN) ≤ B) :
    let s' := auctionStep G w ε B s
    ∃ v : V, s.label v + ε ≤ s'.label v ∧ ∀ v' : V, v' ≠ v → s'.label v' = s.label v' := by
  dsimp only
  refine ⟨chooseBest G w s.label u hN, ?_, ?_⟩
  · rw [auctionStep, hpend]
    simp only [hN, hv_le, ↓reduceDIte, ↓reduceIte, Function.update_self]
    exact label_add_eps_le_updateLabel G w ε s.label u hN
  · intro v' hv'
    rw [auctionStep, hpend]
    simp only [hN, hv_le, ↓reduceDIte, ↓reduceIte]
    rw [Function.update_of_ne hv']

/-- `Proposition 2`: at any iteration `k` (with `ε > 0`), for every
matched pair `(u, v)` and every `v' ∈ N(u) \ {v}`,
`L_k(v) ≤ L_k(v') + w(u, v') - w(u, v) + ε`. -/
theorem proposition_two {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (B : ℝ) (k : ℕ) {v : V} {u : U}
    (hmatched : ((auctionStep G w ε B)^[k] (AuctionState.init U V)).partner v = some u)
    {v' : V} (hv' : v' ∈ (leftNeighbors G u).erase v) :
    ((auctionStep G w ε B)^[k] (AuctionState.init U V)).label v ≤
      ((auctionStep G w ε B)^[k] (AuctionState.init U V)).label v' +
        w s(Sum.inl u, Sum.inr v') - w s(Sum.inl u, Sum.inr v) + ε := by
  classical
  exact (auctionInv_iterate G w hε k).matched_label_le v u hmatched v' hv'

/-- Existence of the pre-final move state `L_{P-1}`: whenever `1 ≤ auctionMoves G w ε B` and
`0 < ε`, there exists a step index `m < auctionDefaultFuel U V B ε` whose state `s_prev` has
`s_prev.moves = auctionMoves G w ε B - 1`, `s_prev.pending ≠ []`, executes a move at step `m`,
and satisfies `(auctionMoves G w ε B : ℝ) ≤ (1 / ε) * (∑ v : V, s_prev.label v) + 1`. -/
theorem exists_prev_move_state {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) (hpos : 1 ≤ auctionMoves G w ε B) :
    ∃ m < auctionDefaultFuel U V B ε,
      let s_prev := (auctionStep G w ε B)^[m] (AuctionState.init U V)
      s_prev.moves = auctionMoves G w ε B - 1 ∧
      s_prev.pending ≠ [] ∧
      ((auctionStep G w ε B)^[m + 1] (AuctionState.init U V)).moves = auctionMoves G w ε B ∧
      (auctionMoves G w ε B : ℝ) ≤ (1 / ε) * (∑ v : V, s_prev.label v) + 1 := by
  classical
  set fuel := auctionDefaultFuel U V B ε
  set P := auctionMoves G w ε B
  have hex : ∃ k : ℕ, ((auctionStep G w ε B)^[k] (AuctionState.init U V)).moves = P :=
    ⟨fuel, rfl⟩
  let k_last := Nat.find hex
  have hk_spec : ((auctionStep G w ε B)^[k_last] (AuctionState.init U V)).moves = P :=
    Nat.find_spec hex
  have hk_le : k_last ≤ fuel := Nat.find_min' hex rfl
  have hk_pos : 1 ≤ k_last := by
    by_contra h0
    have hk0 : k_last = 0 := by omega
    rw [hk0] at hk_spec
    simp at hk_spec
    omega
  set m := k_last - 1
  have hm_succ : m + 1 = k_last := Nat.sub_add_cancel hk_pos
  have hm_lt : m < fuel := lt_of_lt_of_le (Nat.sub_lt hk_pos zero_lt_one) hk_le
  have hm_lt_P : ((auctionStep G w ε B)^[m] (AuctionState.init U V)).moves < P := by
    have hnot := Nat.find_min hex (m := m) (Nat.sub_lt hk_pos zero_lt_one)
    have hmono : ∀ a b : ℕ, a ≤ b →
        ((auctionStep G w ε B)^[a] (AuctionState.init U V)).moves ≤
        ((auctionStep G w ε B)^[b] (AuctionState.init U V)).moves := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', auctionStep]
        cases hp : ((auctionStep G w ε B)^[a + d] (AuctionState.init U V)).pending with
        | nil => exact ih (Nat.le_add_right a d)
        | cons u rest =>
          dsimp only
          split_ifs <;> dsimp only <;> omega
    have hle := hmono m k_last (Nat.sub_le k_last 1)
    rw [hk_spec] at hle
    omega
  have hstep_m : ((auctionStep G w ε B)^[m + 1] (AuctionState.init U V)).moves = P := by
    rwa [hm_succ]
  have hm_moves : ((auctionStep G w ε B)^[m] (AuctionState.init U V)).moves = P - 1 := by
    rw [Function.iterate_succ_apply', auctionStep] at hstep_m
    cases hp : ((auctionStep G w ε B)^[m] (AuctionState.init U V)).pending with
    | nil =>
      rw [hp] at hstep_m
      dsimp only at hstep_m
      omega
    | cons u rest =>
      rw [hp] at hstep_m
      dsimp only at hstep_m
      split_ifs at hstep_m <;> dsimp only at hstep_m <;> omega
  have hm_pend : ((auctionStep G w ε B)^[m] (AuctionState.init U V)).pending ≠ [] := by
    intro hnil
    rw [Function.iterate_succ_apply', auctionStep_of_pending_eq_nil G w ε B hnil] at hstep_m
    omega
  have hinv_m := auctionInv_iterate G w hε m (B := B)
  have hbound : (P : ℝ) ≤
      (1 / ε) * (∑ v : V, ((auctionStep G w ε B)^[m] (AuctionState.init U V)).label v) + 1 := by
    have h1 := hinv_m.eps_mul_moves_le_sum_label
    rw [hm_moves] at h1
    have hcast : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hcast] at h1
    have hdiv : (P : ℝ) - 1 ≤
        (∑ v : V, ((auctionStep G w ε B)^[m] (AuctionState.init U V)).label v) / ε :=
      (le_div_iff₀ hε).mpr (by linarith)
    rw [one_div_mul_eq_div]
    linarith
  dsimp only
  exact ⟨m, hm_lt, hm_moves, hm_pend, hstep_m, hbound⟩

end InvariantsAndProps

section MatchingExtraction

private lemma iterate_partner_adj {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (k : ℕ) :
    ∀ v : V, ∀ u : U,
      ((auctionStep G w ε B)^[k] (AuctionState.init U V)).partner v = some u →
        G.Adj (Sum.inl u) (Sum.inr v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro v u hp
    rw [Function.iterate_succ_apply', auctionStep] at hp
    cases hpend : ((auctionStep G w ε B)^[k] (AuctionState.init U V)).pending with
    | nil => rw [hpend] at hp; exact ih v u hp
    | cons u₀ rest =>
      rw [hpend] at hp
      dsimp only at hp
      split_ifs at hp with hN hv_le
      · dsimp only at hp
        set sk := (auctionStep G w ε B)^[k] (AuctionState.init U V)
        by_cases hvv : v = chooseBest G w sk.label u₀ hN
        · rw [hvv, Function.update_self] at hp; cases hp
          rw [hvv]
          exact (mem_leftNeighbors G u _).mp (chooseBest_mem G w sk.label u hN)
        · rw [Function.update_of_ne hvv] at hp
          exact ih v u hp
      · exact ih v u hp
      · exact ih v u hp

/-- Extracts the matching subgraph `M : G.Subgraph` determined by the final right-to-left
assignments `(auctionRun G w ε B).partner`. -/
@[expose]
noncomputable def auctionMatching {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) : G.Subgraph where
  verts :=
    {x | match x with
      | Sum.inl u => ∃ v : V, (auctionRun G w ε B).partner v = some u
      | Sum.inr v => (auctionRun G w ε B).partner v ≠ none}
  Adj x y :=
    (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (auctionRun G w ε B).partner v = some u) ∨
      (∃ u v, y = Sum.inl u ∧ x = Sum.inr v ∧ (auctionRun G w ε B).partner v = some u)
  adj_sub := by
    rintro x y (⟨u, v, rfl, rfl, hp⟩ | ⟨u, v, rfl, rfl, hp⟩)
    · exact iterate_partner_adj G w ε B _ v u hp
    · exact (iterate_partner_adj G w ε B _ v u hp).symm
  edge_vert := by
    rintro x y (⟨u, v, rfl, _, hp⟩ | ⟨u, v, _, rfl, hp⟩)
    · exact ⟨v, hp⟩
    · simp [hp]
  symm := ⟨fun _ _ h ↦ h.symm⟩

@[simp]
theorem mem_auctionMatching_verts_inl {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (u : U) :
    Sum.inl u ∈ (auctionMatching G w ε B).verts ↔
      ∃ v : V, (auctionRun G w ε B).partner v = some u :=
  Iff.rfl

@[simp]
theorem mem_auctionMatching_verts_inr {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ) (v : V) :
    Sum.inr v ∈ (auctionMatching G w ε B).verts ↔ (auctionRun G w ε B).partner v ≠ none :=
  Iff.rfl

@[simp]
theorem auctionMatching_adj_inl_inr {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (u : U) (v : V) :
    (auctionMatching G w ε B).Adj (Sum.inl u) (Sum.inr v) ↔
      (auctionRun G w ε B).partner v = some u := by
  constructor
  · rintro (⟨u', v', hu, hv, hp⟩ | ⟨_, _, h, _, _⟩)
    · cases Sum.inl.inj hu; cases Sum.inr.inj hv; exact hp
    · cases h
  · intro hp; exact Or.inl ⟨u, v, rfl, rfl, hp⟩

@[simp]
theorem auctionMatching_adj_inr_inl {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (u : U) (v : V) :
    (auctionMatching G w ε B).Adj (Sum.inr v) (Sum.inl u) ↔
      (auctionRun G w ε B).partner v = some u := by
  constructor
  · rintro (⟨_, _, h, _, _⟩ | ⟨u', v', hu, hv, hp⟩)
    · cases h
    · cases Sum.inl.inj hu; cases Sum.inr.inj hv; exact hp
  · intro hp; exact Or.inr ⟨u, v, rfl, rfl, hp⟩

/-- General adjacency characterization for `auctionMatching`. -/
theorem auctionMatching_adj_iff {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U]
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (x y : U ⊕ V) :
    (auctionMatching G w ε B).Adj x y ↔
      (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (auctionRun G w ε B).partner v = some u) ∨
      (∃ u v, y = Sum.inl u ∧ x = Sum.inr v ∧ (auctionRun G w ε B).partner v = some u) :=
  Iff.rfl

/-- For every `ε > 0`, `auctionMatching G w ε B` is a valid matching subgraph of `G`. -/
theorem auctionMatching_isMatching {U V : Type*} (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    (auctionMatching G w ε B).IsMatching := by
  classical
  have hinv := auctionInv_run G w hε (B := B)
  rintro (u | v) hx
  · obtain ⟨v, hv⟩ := (mem_auctionMatching_verts_inl G w ε B u).mp hx
    refine ⟨Sum.inr v, (auctionMatching_adj_inl_inr G w ε B u v).mpr hv, ?_⟩
    rintro (u' | v') hy
    · cases hy with
      | inl h => rcases h with ⟨_, _, _, h, _⟩; nomatch h
      | inr h => rcases h with ⟨_, _, _, h, _⟩; nomatch h
    · rw [auctionMatching_adj_inl_inr] at hy
      exact congrArg Sum.inr (hinv.partner_inj v' v u hy hv)
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp
      ((mem_auctionMatching_verts_inr G w ε B v).mp hx)
    refine ⟨Sum.inl u, (auctionMatching_adj_inr_inl G w ε B u v).mpr hu, ?_⟩
    rintro (u' | v') hy
    · rw [auctionMatching_adj_inr_inl] at hy
      rw [hy] at hu
      exact congrArg Sum.inl (Option.some.inj hu)
    · cases hy with
      | inl h => rcases h with ⟨_, _, h, _, _⟩; nomatch h
      | inr h => rcases h with ⟨_, _, h, _, _⟩; nomatch h

/-- Whenever `auctionDiscarded G w ε B = 0` (and `0 < ε`), every left vertex `u : U` is covered
by `auctionMatching G w ε B`. -/
theorem auctionMatching_isLeftPerfect_of_discarded_eq_zero {U V : Type*}
    (G : SimpleGraph (U ⊕ V)) [Fintype U] [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : Sym2 (U ⊕ V) → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (hdisc : auctionDiscarded G w ε B = 0) :
    ∀ u : U, Sum.inl u ∈ (auctionMatching G w ε B).verts := by
  classical
  have hinv := auctionInv_run G w hε (B := B)
  have hnil : (auctionRun G w ε B).pending = [] := auctionRun_pending_eq_nil G w hε B
  have hcs := hinv.card_sum
  rw [hnil, List.length_nil] at hcs
  change (matchedLeftSet (auctionRun G w ε B)).card + 0 + auctionDiscarded G w ε B =
    Fintype.card U at hcs
  rw [hdisc, add_zero, add_zero] at hcs
  have huniv : matchedLeftSet (auctionRun G w ε B) = Finset.univ :=
    Finset.eq_univ_of_card _ hcs
  intro u
  have hu : u ∈ matchedLeftSet (auctionRun G w ε B) := huniv ▸ Finset.mem_univ u
  simpa [matchedLeftSet] using hu

end MatchingExtraction

section ConstantWeightBridge

private lemma choose_eq_of_pred_eq {α : Type*} (p q : α → Prop) (hpq : p = q)
    (hp : ∃ x, p x) (hq : ∃ x, q x) :
    Classical.choose hp = Classical.choose hq := by
  subst hpq
  rfl

private lemma iterate_const_weight_eq_lsa {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℕ) (k : ℕ) :
    let sa := (auctionStep G (fun _ ↦ c₀) ε (ε * (B : ℝ)))^[k] (AuctionState.init U V)
    let sl := (lsaStep G B)^[k] (LSAState.init U V)
    (∀ v : V, sa.label v = ε * (sl.label v : ℝ)) ∧
    sa.partner = sl.partner ∧
    sa.pending = sl.pending ∧
    sa.moves = sl.moves ∧
    sa.discarded = sl.discarded := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨fun v ↦ by simp [AuctionState.init], funext fun v ↦ by simp [AuctionState.init],
      by simp [AuctionState.init], by simp [AuctionState.init], by simp [AuctionState.init]⟩
  | succ k ih =>
    rcases ih with ⟨hlab, hpart, hpend, hmov, hdisc⟩
    dsimp only
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set sa := (auctionStep G (fun _ ↦ c₀) ε (ε * (B : ℝ)))^[k] (AuctionState.init U V)
    set sl := (lsaStep G B)^[k] (LSAState.init U V)
    cases hp : sl.pending with
    | nil =>
      have hpa : sa.pending = [] := hpend.trans hp
      rw [auctionStep_of_pending_eq_nil G _ ε _ hpa, lsaStep_of_pending_eq_nil G B hp]
      exact ⟨hlab, hpart, hpend, hmov, hdisc⟩
    | cons u rest =>
      have hpa : sa.pending = u :: rest := hpend.trans hp
      rw [auctionStep]
      simp only [hpa]
      by_cases hN : (leftNeighbors G u).Nonempty
      · simp only [hN, ↓reduceDIte]
        have hpred_eq :
            (fun v : V ↦ v ∈ leftNeighbors G u ∧ ∀ v' ∈ leftNeighbors G u,
              sa.label v + c₀ ≤ sa.label v' + c₀) =
            (fun v : V ↦ v ∈ leftNeighbors G u ∧ ∀ v' ∈ leftNeighbors G u,
              sl.label v ≤ sl.label v') := by
          ext v
          refine and_congr_right fun _ ↦ forall₂_congr fun v' _ ↦ ?_
          rw [hlab v, hlab v', add_le_add_iff_right]
          exact ⟨fun h ↦ Nat.cast_le.mp (le_of_mul_le_mul_left h hε),
            fun h ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hε.le⟩
        have hv_eq : chooseBest G (fun _ ↦ c₀) sa.label u hN =
            minNeighbor (leftNeighbors G u) hN sl.label :=
          choose_eq_of_pred_eq _ _ hpred_eq _ _
        set va := chooseBest G (fun _ ↦ c₀) sa.label u hN
        set vl := minNeighbor (leftNeighbors G u) hN sl.label
        have hcond_iff : sa.label va ≤ ε * (B : ℝ) ↔ sl.label vl ≤ B := by
          rw [hv_eq, hlab vl]
          exact ⟨fun h ↦ Nat.cast_le.mp (le_of_mul_le_mul_left h hε),
            fun h ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hε.le⟩
        by_cases hle : sl.label vl ≤ B
        · have hle_a : sa.label va ≤ ε * (B : ℝ) := hcond_iff.mpr hle
          simp only [hle_a, ↓reduceIte]
          rw [lsaStep_cons_of_le G B hp hN hle]
          have hupd_eq : updateLabel G (fun _ ↦ c₀) ε sa.label u va =
              ε * ((if hN' : ((leftNeighbors G u).erase vl).Nonempty then
                (((leftNeighbors G u).erase vl).image sl.label).min' (hN'.image sl.label) + 1
              else sl.label vl + 1 : ℕ) : ℝ) := by
            rw [hv_eq, updateLabel]
            by_cases hN' : ((leftNeighbors G u).erase vl).Nonempty
            · simp only [hN', ↓reduceDIte]
              set S' := (leftNeighbors G u).erase vl
              have hmin_eq :
                  (S'.image fun v' ↦ sa.label v' + c₀).min' (hN'.image _) =
                    ε * ((S'.image sl.label).min' (hN'.image sl.label) : ℝ) + c₀ := by
                apply le_antisymm
                · have hmem := Finset.min'_mem (S'.image sl.label) (hN'.image sl.label)
                  obtain ⟨v₀, hv₀, hmin_w₀⟩ := Finset.mem_image.mp hmem
                  have hle1 : (S'.image fun v' ↦ sa.label v' + c₀).min' (hN'.image _) ≤
                      sa.label v₀ + c₀ :=
                    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv₀)
                  rw [← hmin_w₀, ← hlab v₀]
                  exact hle1
                · refine Finset.le_min' _ _ _ ?_
                  intro y hy
                  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hy
                  rw [hlab v']
                  have h1 : (S'.image sl.label).min' (hN'.image sl.label) ≤ sl.label v' :=
                    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv')
                  have h2 : ((S'.image sl.label).min' (hN'.image sl.label) : ℝ) ≤
                      (sl.label v' : ℝ) := Nat.cast_le.mpr h1
                  linarith [mul_le_mul_of_nonneg_left h2 hε.le]
              rw [hmin_eq]
              push_cast
              ring
            · simp only [hN', ↓reduceDIte, hlab vl]
              push_cast
              ring
          dsimp only [va, vl] at hv_eq hupd_eq ⊢
          refine ⟨fun v ↦ ?_, ?_, ?_, ?_, ?_⟩
          · by_cases hvv : v = minNeighbor (leftNeighbors G u) hN sl.label
            · subst hvv
              simp only [← hv_eq, Function.update_self, hupd_eq]
            · simp only [Function.update_of_ne (hv_eq.symm ▸ hvv), Function.update_of_ne hvv,
                hlab v]
          · rw [hv_eq, hpart]
          · rw [hv_eq, hpart]; rfl
          · exact congrArg (· + 1) hmov
          · exact hdisc
        · have hle_a : ¬ sa.label va ≤ ε * (B : ℝ) := fun h ↦ hle (hcond_iff.mp h)
          simp only [hle_a, ↓reduceIte]
          rw [lsaStep_cons_of_gt G B hp hN (lt_of_not_ge hle)]
          exact ⟨hlab, hpart, rfl, hmov, congrArg (· + 1) hdisc⟩
      · simp only [hN, ↓reduceDIte]
        rw [lsaStep_cons_of_not_nonempty G B hp hN]
        exact ⟨hlab, hpart, rfl, hmov, congrArg (· + 1) hdisc⟩

private lemma iterate_lsaStep_add_of_pending_nil {U V : Type*} (G : SimpleGraph (U ⊕ V))
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (B : ℕ) (s : LSAState U V)
    (k : ℕ) (hk : ((lsaStep G B)^[k] s).pending = []) (d : ℕ) :
    (lsaStep G B)^[k + d] s = (lsaStep G B)^[k] s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, lsaStep_of_pending_eq_nil G B hk]

private lemma iterate_auctionStep_add_of_pending_nil {U V : Type*} (G : SimpleGraph (U ⊕ V))
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 (U ⊕ V) → ℝ) (ε B : ℝ)
    (s : AuctionState U V) (k : ℕ) (hk : ((auctionStep G w ε B)^[k] s).pending = []) (d : ℕ) :
    (auctionStep G w ε B)^[k + d] s = (auctionStep G w ε B)^[k] s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
      auctionStep_of_pending_eq_nil G w ε B hk]

private lemma auctionRun_const_weight_bridge {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    (auctionRun G (fun _ ↦ c₀) ε (ε * (B : ℝ))).moves = (lsaRun G B).moves ∧
    (auctionRun G (fun _ ↦ c₀) ε (ε * (B : ℝ))).discarded = (lsaRun G B).discarded ∧
    (auctionRun G (fun _ ↦ c₀) ε (ε * (B : ℝ))).partner = (lsaRun G B).partner := by
  classical
  set fa := auctionDefaultFuel U V (ε * (B : ℝ)) ε
  set fl := lsaDefaultFuel U V B
  set M := max fa fl
  have hnil_a : ((auctionStep G (fun _ ↦ c₀) ε (ε * (B : ℝ)))^[fa]
      (AuctionState.init U V)).pending = [] :=
    auctionRun_pending_eq_nil G (fun _ ↦ c₀) hε (ε * (B : ℝ))
  have hnil_l : ((lsaStep G B)^[fl] (LSAState.init U V)).pending = [] :=
    lsaRun_pending_eq_nil G B
  have heq_a : (auctionStep G (fun _ ↦ c₀) ε (ε * (B : ℝ)))^[M] (AuctionState.init U V) =
      auctionRun G (fun _ ↦ c₀) ε (ε * (B : ℝ)) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left fa fl)
    have hM : M = fa + d := hd
    rw [hM, iterate_auctionStep_add_of_pending_nil G _ ε _ _ fa hnil_a d]
    rfl
  have heq_l : (lsaStep G B)^[M] (LSAState.init U V) = lsaRun G B := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right fa fl)
    have hM : M = fl + d := hd
    rw [hM, iterate_lsaStep_add_of_pending_nil G B _ fl hnil_l d]
    rfl
  obtain ⟨_, hpart, _, hmov, hdisc⟩ := iterate_const_weight_eq_lsa G c₀ hε B M
  rw [heq_a, heq_l] at hpart hmov hdisc
  exact ⟨hmov, hdisc, hpart⟩

/-- Under constant edge weights `w ≡ c₀` with `0 < ε` and threshold `B = ε * B_nat`, the Auction
algorithm executes the exact same number of moves as unweighted Local Search Allocation
(`SimpleGraph.lsaMoves G B_nat`). -/
theorem auctionMoves_const_weight_eq_lsaMoves {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    auctionMoves G (fun _ ↦ c₀) ε (ε * (B : ℝ)) = lsaMoves G B :=
  (auctionRun_const_weight_bridge G c₀ hε B).1

/-- Under constant edge weights `w ≡ c₀` with `0 < ε` and threshold `B = ε * B_nat`, the Auction
algorithm discards the exact same number of vertices as unweighted Local Search Allocation
(`SimpleGraph.lsaDiscarded G B_nat`). -/
theorem auctionDiscarded_const_weight_eq_lsaDiscarded {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    auctionDiscarded G (fun _ ↦ c₀) ε (ε * (B : ℝ)) = lsaDiscarded G B :=
  (auctionRun_const_weight_bridge G c₀ hε B).2.1

/-- Under constant edge weights `w ≡ c₀` with `0 < ε` and threshold `B = ε * B_nat`, the Auction
algorithm returns the exact same matching subgraph as `SimpleGraph.lsaMatching G B_nat`. -/
theorem auctionMatching_const_weight_eq_lsaMatching {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    auctionMatching G (fun _ ↦ c₀) ε (ε * (B : ℝ)) = lsaMatching G B := by
  have hp := (auctionRun_const_weight_bridge G c₀ hε B).2.2
  refine Subgraph.ext ?_ ?_
  · ext x; cases x <;> simp [auctionMatching, hp]
  · ext x y
    rw [lsaMatching_adj_iff]
    simp [auctionMatching, hp]

end ConstantWeightBridge

end Papers.arxiv_2101_07155


