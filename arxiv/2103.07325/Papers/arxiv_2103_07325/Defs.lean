module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.BoxProductIsoperimetry
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Probability.Percolation.ThinningSprinkling

/-!
# Setup, Box-Product Invariants, Combinatorial Preliminaries, and Degree Geometry

Foundational graph neighborhoods, probability clamping, Cartesian box-product degree and order
invariants, edge-isoperimetric and balanced-cut preliminaries, sharp vertex-degree Lipschitz bounds,
connected subset trimming, greedy vertex-disjoint edge matching, and concrete factor families for
Lyuben Lichev, *The giant component after percolation of product graphs* (`arXiv:2103.07325v3`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Neighborhoods & probability clamping**: `extNeighborSet`,
  `ncard_edgeBoundarySet_le_maxDegree_mul_ncard_extNeighborSet`,
  `clampedUnitProb`, `coe_clampedUnitProb_sub_div`, `coe_clampedUnitProb_add_div`,
  `one_sub_mul_one_sub_sprinklingProb`, `sub_le_coe_sprinklingProb`.
- **Box-product invariants**: `one_le_degree_of_connected_of_edgeSet_nonempty`,
  `one_le_averageDegree_of_connected_of_edgeSet_nonempty`, `degree_piBoxProd_cast_eq_sum`,
  `averageDegree_piBoxProd_of_connected`, `natCast_le_averageDegree_piBoxProd`,
  `averageDegree_piBoxProd_le_mul`, `maxDegree_piBoxProd_fin_le`, `degree_piBoxProd_fin_le`,
  `two_pow_le_card_pi_of_edgeSet_nonempty`.
- **Combinatorial preliminaries**: `chung_tetali_edgeIsoperimetricConst_piBoxProd`,
  `rpow_neg_div_two_le_edgeIsoperimetricConst_piBoxProd`,
  `div_three_lt_largestComponentOrder_of_fin_balanced_cut`,
  `exists_connectedComponent_div_three_lt_of_fin_balanced_cut`,
  `div_three_lt_largestComponentOrder_of_reachable_balanced_cut`.
- **Sharp degree Lipschitz & extraction**: `abs_degree_piBoxProd_sub_le_of_eq_off_coord`,
  `abs_degree_piBoxProd_sub_le_mul_dist`, `abs_degree_piBoxProd_sub_le_sub_one_of_eq_off_singleton`,
  `abs_degree_piBoxProd_sub_le_sub_one_mul_dist`, `div_sub_one_le_dist_piBoxProd`,
  `exists_connected_subset_ncard_eq_and_dist_le`, `exists_pairwise_disjoint_edges_ncard_ge`.
- **Factor witnesses**: `hypercubeFactors`, `heterogeneousFactors`, and their invariant bounds.

## Source correspondence

- `main.tex` (`arXiv:2103.07325v3`):
  - Section 1.2 (lines 124–155), Equation (1): `extNeighborSet`,
    `averageDegree_piBoxProd_of_connected`.
  - Section 2.2 (lines 245–270): Theorem 2.5, Corollary 2.6, Observation 2.7.
  - Section 4 (lines 318–332, 391, 415, 532): Observation 4.1,
    Corollary 4.2, connected cell trimming, and greedy boundary matching.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07325

open SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Finset ENNReal

/-! ### 1. Exterior Set-Neighborhoods and Probability Clamping -/

section SetNeighborhoods

variable {V : Type*}

/-- Exterior vertex neighborhood $N_G(S)$ of `S : Set V`, consisting of vertices outside `S`
adjacent to at least one vertex in `S`. -/
@[nolint defsWithUnderscore]
def extNeighborSet (G : SimpleGraph V) (S : Set V) : Set V :=
  {v : V | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}

theorem extNeighborSet_def (G : SimpleGraph V) (S : Set V) :
    extNeighborSet G S = {v : V | v ∉ S ∧ ∃ u ∈ S, G.Adj u v} := by rfl

@[simp, grind =]
theorem mem_extNeighborSet (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ extNeighborSet G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by rfl

@[simp]
theorem extNeighborSet_empty (G : SimpleGraph V) : extNeighborSet G ∅ = ∅ := by ext v; simp

@[simp]
theorem extNeighborSet_univ (G : SimpleGraph V) : extNeighborSet G Set.univ = ∅ := by ext v; simp

/-- Every vertex set `S` is disjoint from its exterior neighborhood `extNeighborSet G S`. -/
theorem disjoint_extNeighborSet (G : SimpleGraph V) (S : Set V) :
    Disjoint S (extNeighborSet G S) :=
  Set.disjoint_left.mpr fun _ hv hnv ↦ hnv.1 hv

/-- Spanning-subgraph monotonicity of `extNeighborSet`. -/
theorem extNeighborSet_mono_graph {G H : SimpleGraph V} (h : G ≤ H) (S : Set V) :
    extNeighborSet G S ⊆ extNeighborSet H S :=
  fun _ ⟨hv, u, hu, hadj⟩ ↦ ⟨hv, u, hu, h hadj⟩

/-- `extNeighborSet G S` equals `G.setNeighborSet S \ S`. -/
theorem extNeighborSet_eq_setNeighborSet_sdiff (G : SimpleGraph V) (S : Set V) :
    extNeighborSet G S = G.setNeighborSet S \ S := by
  ext v; simp only [mem_extNeighborSet, Set.mem_sdiff, mem_setNeighborSet, and_comm]

/-- Every vertex subset `S` is contained in `G.setClosedNeighborSet S`. -/
theorem subset_setClosedNeighborSet (G : SimpleGraph V) (S : Set V) :
    S ⊆ G.setClosedNeighborSet S :=
  fun _ hv ↦ (G.mem_setClosedNeighborSet S _).mpr (Or.inl hv)

/-- `extNeighborSet G S` is contained in `G.setClosedNeighborSet S`. -/
theorem extNeighborSet_subset_setClosedNeighborSet (G : SimpleGraph V) (S : Set V) :
    extNeighborSet G S ⊆ G.setClosedNeighborSet S :=
  fun _ ⟨_, u, hu, hadj⟩ ↦ (G.mem_setClosedNeighborSet S _).mpr (Or.inr ⟨u, hu, hadj⟩)

/-- Decomposition $N_G[S] = S \cup N_G(S)$ of `G.setClosedNeighborSet S`. -/
theorem setClosedNeighborSet_eq_union_extNeighborSet (G : SimpleGraph V) (S : Set V) :
    G.setClosedNeighborSet S = S ∪ extNeighborSet G S := by
  ext v; simp only [mem_setClosedNeighborSet, Set.mem_union, mem_extNeighborSet]
  by_cases hv : v ∈ S <;> simp [hv]

/-- Exterior-neighborhood degree bound on edge boundaries:
`(G.edgeBoundarySet S).ncard ≤ G.maxDegree * (extNeighborSet G S).ncard`. -/
theorem ncard_edgeBoundarySet_le_maxDegree_mul_ncard_extNeighborSet [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    (G.edgeBoundarySet S).ncard ≤ G.maxDegree * (extNeighborSet G S).ncard := by
  classical
  let Eext : Finset V := (extNeighborSet G S).toFinset
  let B : Finset (Sym2 V) := Eext.biUnion fun v ↦ (G.neighborFinset v).image fun u ↦ s(v, u)
  have hsub : G.edgeBoundarySet S ⊆ (B : Set (Sym2 V)) := by
    intro e he; refine Sym2.ind (fun u v huv ↦ ?_) e he; rw [mem_edgeBoundarySet_mk] at huv
    simp only [B, Eext, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
      Finset.mem_coe, Set.mem_toFinset, mem_extNeighborSet, mem_neighborFinset]
    rcases huv with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨v, ⟨hv, u, hu, hadj⟩, u, hadj.symm, Sym2.eq_swap⟩
    · exact ⟨u, ⟨hu, v, hv, hadj.symm⟩, v, hadj, rfl⟩
  calc
    (G.edgeBoundarySet S).ncard ≤ (B : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet B)
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ ∑ v ∈ Eext, ((G.neighborFinset v).image fun u ↦ s(v, u)).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ Eext, (G.neighborFinset v).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _v ∈ Eext, G.maxDegree := Finset.sum_le_sum fun v _ ↦ by
        simpa only [card_neighborFinset_eq_degree] using G.degree_le_maxDegree v
    _ = G.maxDegree * (extNeighborSet G S).ncard := by
        simp [Eext, mul_comm, Set.ncard_eq_toFinset_card']

/-- Subset-side degree bound `(G.edgeBoundarySet S).ncard ≤ G.maxDegree * S.ncard`. -/
theorem ncard_edgeBoundarySet_le_maxDegree_mul_ncard [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    (G.edgeBoundarySet S).ncard ≤ G.maxDegree * S.ncard :=
  ncard_edgeBoundarySet_le_mul_degree G.degree_le_maxDegree (Set.toFinite S)

end SetNeighborhoods

section ProbabilityClamping

/-- Canonical projection clamping `r : ℝ` into `unitInterval` ($[0, 1]$) via `Set.projIcc`. -/
@[nolint defsWithUnderscore]
noncomputable def clampedUnitProb (r : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one r

theorem clampedUnitProb_def (r : ℝ) : clampedUnitProb r = Set.projIcc 0 1 zero_le_one r := by rfl

/-- When `r ∈ Set.Icc (0 : ℝ) 1`, `(clampedUnitProb r : ℝ) = r`. -/
theorem coe_clampedUnitProb_of_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (clampedUnitProb r : ℝ) = r := by
  rw [clampedUnitProb_def]; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

@[simp, grind =]
theorem clampedUnitProb_coe (p : unitInterval) : clampedUnitProb (p : ℝ) = p := by
  ext; exact coe_clampedUnitProb_of_mem p.2

@[simp, grind =]
theorem clampedUnitProb_zero : clampedUnitProb 0 = 0 := by ext; simp [clampedUnitProb_def]

@[simp, grind =]
theorem clampedUnitProb_one : clampedUnitProb 1 = 1 := by
  ext; exact coe_clampedUnitProb_of_mem ⟨zero_le_one, le_rfl⟩

/-- `clampedUnitProb` is monotone on `ℝ`. -/
theorem clampedUnitProb_mono : Monotone clampedUnitProb :=
  fun _ _ h ↦ Set.monotone_projIcc zero_le_one h

/-- Subcritical density `(1 - ε) / G.averageDegree` lies in `[0, 1]` when `0 ≤ ε ≤ 1` and
`1 ≤ G.averageDegree`. -/
theorem sub_div_mem_Icc_zero_one {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hd : 1 ≤ G.averageDegree) :
    (1 - ε) / G.averageDegree ∈ Set.Icc (0 : ℝ) 1 := by
  have hd0 : 0 < G.averageDegree := by linarith
  exact ⟨div_nonneg (by linarith) hd0.le, (div_le_one hd0).mpr (by linarith)⟩

/-- Exact value of `clampedUnitProb ((1 - ε) / G.averageDegree)` when `0 ≤ ε ≤ 1` and
`1 ≤ G.averageDegree`. -/
theorem coe_clampedUnitProb_sub_div {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hd : 1 ≤ G.averageDegree) :
    (clampedUnitProb ((1 - ε) / G.averageDegree) : ℝ) = (1 - ε) / G.averageDegree :=
  coe_clampedUnitProb_of_mem (sub_div_mem_Icc_zero_one G hε0 hε1 hd)

/-- Supercritical density `(1 + ε) / G.averageDegree` lies in `[0, 1]` when `0 ≤ ε` and
`1 + ε ≤ G.averageDegree`. -/
theorem add_div_mem_Icc_zero_one {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 ≤ ε) (hd : 1 + ε ≤ G.averageDegree) :
    (1 + ε) / G.averageDegree ∈ Set.Icc (0 : ℝ) 1 := by
  have hd0 : 0 < G.averageDegree := by linarith
  exact ⟨div_nonneg (by linarith) hd0.le, (div_le_one hd0).mpr hd⟩

/-- Exact value of `clampedUnitProb ((1 + ε) / G.averageDegree)` when `0 ≤ ε` and
`1 + ε ≤ G.averageDegree`. -/
theorem coe_clampedUnitProb_add_div {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 ≤ ε) (hd : 1 + ε ≤ G.averageDegree) :
    (clampedUnitProb ((1 + ε) / G.averageDegree) : ℝ) = (1 + ε) / G.averageDegree :=
  coe_clampedUnitProb_of_mem (add_div_mem_Icc_zero_one G hε0 hd)

/-- Two-round exposure identity `(1 - q) * (1 - sprinklingProb q p) = 1 - p` for `q ≤ p`, `q < 1`.
-/
theorem one_sub_mul_one_sub_sprinklingProb {q p : unitInterval} (hqp : q ≤ p) (hq : (q : ℝ) < 1) :
    (1 - (q : ℝ)) * (1 - (sprinklingProb q p : ℝ)) = 1 - (p : ℝ) := by
  rw [one_sub_sprinklingProb hqp hq, mul_div_cancel₀ _ (sub_pos.mpr hq).ne']

/-- Lower bound `(p : ℝ) - (q : ℝ) ≤ (sprinklingProb q p : ℝ)` for `q ≤ p` and `(q : ℝ) < 1`. -/
theorem sub_le_coe_sprinklingProb {q p : unitInterval} (hqp : q ≤ p) (hq : (q : ℝ) < 1) :
    (p : ℝ) - (q : ℝ) ≤ (sprinklingProb q p : ℝ) := by
  rw [coe_sprinklingProb hqp hq, le_div_iff₀ (sub_pos.mpr hq)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hqp) (by linarith [q.2.1])

end ProbabilityClamping

/-! ### 2. Factor & Box-Product Invariants and Average-Degree Additivity -/

section FactorAndProductInvariants

/-- Any simple graph with at least one edge has a nontrivial vertex type. -/
theorem nontrivial_of_edgeSet_nonempty {W : Type*} {H : SimpleGraph W}
    (hedge : H.edgeSet.Nonempty) : Nontrivial W := by
  obtain ⟨e, he⟩ := hedge; exact Sym2.ind (fun u v huv ↦ ⟨u, v, (H.mem_edgeSet.mp huv).ne⟩) e he

/-- Any finite simple graph with at least one edge has at least `2` vertices. -/
theorem two_le_card_of_edgeSet_nonempty {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hedge : H.edgeSet.Nonempty) : 2 ≤ Fintype.card W := by
  have _ : Nontrivial W := nontrivial_of_edgeSet_nonempty hedge; exact Fintype.one_lt_card

/-- Every vertex in a finite connected graph with at least one edge has degree at least `1`. -/
theorem one_le_degree_of_connected_of_edgeSet_nonempty {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hedge : H.edgeSet.Nonempty) (v : W) : 1 ≤ H.degree v := by
  have _ : Nontrivial W := nontrivial_of_edgeSet_nonempty hedge
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset v w).mpr hadj⟩

/-- In a finite connected simple graph with at least one edge, `1 ≤ H.averageDegree`. -/
theorem one_le_averageDegree_of_connected_of_edgeSet_nonempty {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hedge : H.edgeSet.Nonempty) : 1 ≤ H.averageDegree := by
  have _ : Nonempty W := hconn.nonempty
  rw [H.averageDegree_eq_sum_degrees_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), one_mul]
  calc (Fintype.card W : ℝ) = ∑ _v : W, (1 : ℝ) := by simp
    _ ≤ ∑ v : W, (H.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ by
        exact_mod_cast one_le_degree_of_connected_of_edgeSet_nonempty hconn hedge v

/-- Any finite simple graph with at least one edge has `1 ≤ H.maxDegree`. -/
theorem one_le_maxDegree_of_edgeSet_nonempty {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hedge : H.edgeSet.Nonempty) : 1 ≤ H.maxDegree := by
  obtain ⟨e, he⟩ := hedge; refine Sym2.ind (fun u v huv ↦ ?_) e he
  have hdeg : 1 ≤ H.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr (H.mem_edgeSet.mp huv)⟩
  exact hdeg.trans (H.degree_le_maxDegree u)

/-- If a finite simple graph `H` has maximum degree at most `C`, then `H.averageDegree ≤ C`. -/
theorem averageDegree_le_of_maxDegree_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {C : ℕ} (hmax : H.maxDegree ≤ C) :
    H.averageDegree ≤ (C : ℝ) := by
  rcases isEmpty_or_nonempty W with _ | _
  · simp
  · rw [H.averageDegree_eq_sum_degrees_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc ∑ v : W, (H.degree v : ℝ) ≤ ∑ _v : W, (C : ℝ) := Finset.sum_le_sum fun v _ ↦ by
          exact_mod_cast (H.degree_le_maxDegree v).trans hmax
      _ = (C : ℝ) * (Fintype.card W : ℝ) := by simp [mul_comm]

/-- Real-cast degree of a vertex `v` in `piBoxProd G` equals the sum of its coordinate degrees. -/
theorem degree_piBoxProd_cast_eq_sum {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (v : ∀ j, V j) :
    ((piBoxProd G).degree v : ℝ) = ∑ j : ι, ((G j).degree (v j) : ℝ) := by
  simp only [← ncard_neighborSet, ncard_neighborSet_piBoxProd, Nat.cast_sum]

/-- Average degree of a box product of finite connected graphs equals the sum of factor averages.
-/
theorem averageDegree_piBoxProd_of_connected {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected) :
    (piBoxProd G).averageDegree = ∑ j : Fin n, (G j).averageDegree := by
  have _ : ∀ j, Nonempty (V j) := fun j ↦ (hconn j).nonempty; exact averageDegree_piBoxProd G

/-- When `1 ≤ n` and every factor has an edge and maximum degree at most `C`, `1 ≤ C`. -/
theorem one_le_of_maxDegree_le {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Type*}
    [∀ j, Fintype (V j)] {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj]
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) : 1 ≤ C :=
  (one_le_maxDegree_of_edgeSet_nonempty (hedge ⟨0, hn⟩)).trans (hmax ⟨0, hn⟩)

/-- Lower bound `(n : ℝ) ≤ (piBoxProd G).averageDegree` when factors are connected with edges. -/
theorem natCast_le_averageDegree_piBoxProd {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) : (n : ℝ) ≤ (piBoxProd G).averageDegree := by
  rw [averageDegree_piBoxProd_of_connected G hconn]
  calc (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ j : Fin n, (G j).averageDegree := Finset.sum_le_sum fun j _ ↦
        one_le_averageDegree_of_connected_of_edgeSet_nonempty (hconn j) (hedge j)

/-- Upper bound `(piBoxProd G).averageDegree ≤ C * n` when factors are connected with
`maxDegree ≤ C`. -/
theorem averageDegree_piBoxProd_le_mul {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) :
    (piBoxProd G).averageDegree ≤ (C : ℝ) * (n : ℝ) := by
  rw [averageDegree_piBoxProd_of_connected G hconn]
  calc ∑ j : Fin n, (G j).averageDegree ≤ ∑ _j : Fin n, (C : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ averageDegree_le_of_maxDegree_le (hmax j)
    _ = (C : ℝ) * (n : ℝ) := by simp [mul_comm]

/-- Maximum degree bound `(piBoxProd G).maxDegree ≤ C * n` when each factor has `maxDegree ≤ C`. -/
theorem maxDegree_piBoxProd_fin_le {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) :
    (piBoxProd G).maxDegree ≤ C * n := by
  simpa only [Fintype.card_fin, mul_comm] using maxDegree_piBoxProd_le G hmax

/-- Pointwise vertex-degree bound `(piBoxProd G).degree v ≤ C * n` when `(G j).maxDegree ≤ C`. -/
theorem degree_piBoxProd_fin_le {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C)
    (v : ∀ j, V j) : (piBoxProd G).degree v ≤ C * n := by
  rw [← ncard_neighborSet, ncard_neighborSet_piBoxProd]
  calc ∑ i : Fin n, ((G i).neighborSet (v i)).ncard
      = ∑ i : Fin n, (G i).degree (v i) := by simp only [ncard_neighborSet]
    _ ≤ ∑ _i : Fin n, C :=
        Finset.sum_le_sum fun i _ ↦ ((G i).degree_le_maxDegree (v i)).trans (hmax i)
    _ = C * n := by simp [mul_comm]

/-- Exponential vertex-count lower bound `2 ^ n ≤ Fintype.card (∀ j : Fin n, V j)`. -/
theorem two_pow_le_card_pi_of_edgeSet_nonempty {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] {G : ∀ j, SimpleGraph (V j)}
    (hedge : ∀ j, (G j).edgeSet.Nonempty) : 2 ^ n ≤ Fintype.card (∀ j : Fin n, V j) := by
  rw [Fintype.card_pi]
  calc 2 ^ n = ∏ _j : Fin n, 2 := by simp
    _ ≤ ∏ j : Fin n, Fintype.card (V j) :=
        Finset.prod_le_prod fun j _ ↦ two_le_card_of_edgeSet_nonempty (hedge j)

end FactorAndProductInvariants

/-! ### 3. Combinatorial Preliminaries (Chung–Tetali and Balanced-Cut Merging) -/

section CombinatorialPreliminaries

/-- Chung–Tetali two-sided edge-isoperimetric inequality for a nonempty finite Cartesian box
product indexed by `Fin n` (`1 ≤ n`). -/
theorem chung_tetali_edgeIsoperimetricConst_piBoxProd {n : ℕ} (hn : 1 ≤ n)
    {V : Fin n → Type*} [∀ k, Finite (V k)] [∀ k, Nontrivial (V k)]
    (G : ∀ k, SimpleGraph (V k)) :
    (1 / 2 : ℝ) * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun k ↦ (G k).edgeIsoperimetricConst) ≤
      (piBoxProd G).edgeIsoperimetricConst ∧
    (piBoxProd G).edgeIsoperimetricConst ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun k ↦ (G k).edgeIsoperimetricConst) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨half_mul_inf'_le_edgeIsoperimetricConst_piBoxProd G,
    edgeIsoperimetricConst_piBoxProd_le_inf' G⟩

/-- Polynomial edge-isoperimetric lower bound
`(n : ℝ) ^ (-γ) / 2 ≤ (piBoxProd G).edgeIsoperimetricConst`. -/
theorem rpow_neg_div_two_le_edgeIsoperimetricConst_piBoxProd {n : ℕ} (hn : 1 ≤ n)
    {V : Fin n → Type*} [∀ k, Finite (V k)] [∀ k, Nontrivial (V k)]
    (G : ∀ k, SimpleGraph (V k)) {γ : ℝ}
    (hiso : ∀ k : Fin n, (n : ℝ) ^ (-γ) ≤ (G k).edgeIsoperimetricConst) :
    (n : ℝ) ^ (-γ) / 2 ≤ (piBoxProd G).edgeIsoperimetricConst := by
  have hinf : (n : ℝ) ^ (-γ) ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun k ↦ (G k).edgeIsoperimetricConst) := Finset.le_inf' _ _ fun k _ ↦ hiso k
  linarith [(chung_tetali_edgeIsoperimetricConst_piBoxProd hn G).1]

/-- Edge-nonemptiness variant of `rpow_neg_div_two_le_edgeIsoperimetricConst_piBoxProd`. -/
theorem rpow_neg_div_two_le_edgeIsoperimetricConst_piBoxProd_of_edgeSet_nonempty
    {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Type*} [∀ k, Finite (V k)]
    (G : ∀ k, SimpleGraph (V k)) (hedge : ∀ k, (G k).edgeSet.Nonempty) {γ : ℝ}
    (hiso : ∀ k : Fin n, (n : ℝ) ^ (-γ) ≤ (G k).edgeIsoperimetricConst) :
    (n : ℝ) ^ (-γ) / 2 ≤ (piBoxProd G).edgeIsoperimetricConst := by
  have _ : ∀ k, Nontrivial (V k) := fun k ↦ nontrivial_of_edgeSet_nonempty (hedge k)
  exact rpow_neg_div_two_le_edgeIsoperimetricConst_piBoxProd hn G hiso

/-- Balanced-cut criterion on `Fin k`: if no sub-union in `[|W|/3, 2|W|/3]` is isolated, then
`(|W| : ℝ) / 3 < H.largestComponentOrder`. -/
theorem div_three_lt_largestComponentOrder_of_fin_balanced_cut {k : ℕ} {W : Type*} [Finite W]
    (H : SimpleGraph W) (C : Fin k → Set W) (hC_ne : ∀ j, (C j).Nonempty)
    (hC_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint C) (hC_union : ⋃ j, C j = Set.univ)
    (hC_conn : ∀ j, (H.induce (C j)).Connected)
    (hcut : ∀ J : Set (Fin k),
      (Nat.card W : ℝ) / 3 ≤ ((⋃ j ∈ J, C j).ncard : ℝ) →
      ((⋃ j ∈ J, C j).ncard : ℝ) ≤ 2 * (Nat.card W : ℝ) / 3 →
      ∃ u ∈ ⋃ j ∈ J, C j, ∃ v ∈ ⋃ j ∈ Jᶜ, C j, H.Adj u v) :
    (Nat.card W : ℝ) / 3 < (H.largestComponentOrder : ℝ) :=
  H.div_three_lt_largestComponentOrder_of_balanced_cut C hC_ne hC_disj hC_union hC_conn hcut

/-- Existential component form of `div_three_lt_largestComponentOrder_of_fin_balanced_cut`. -/
theorem exists_connectedComponent_div_three_lt_of_fin_balanced_cut {k : ℕ} {W : Type*} [Finite W]
    (H : SimpleGraph W) (C : Fin k → Set W) (hC_ne : ∀ j, (C j).Nonempty)
    (hC_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint C) (hC_union : ⋃ j, C j = Set.univ)
    (hC_conn : ∀ j, (H.induce (C j)).Connected)
    (hcut : ∀ J : Set (Fin k),
      (Nat.card W : ℝ) / 3 ≤ ((⋃ j ∈ J, C j).ncard : ℝ) →
      ((⋃ j ∈ J, C j).ncard : ℝ) ≤ 2 * (Nat.card W : ℝ) / 3 →
      ∃ u ∈ ⋃ j ∈ J, C j, ∃ v ∈ ⋃ j ∈ Jᶜ, C j, H.Adj u v) :
    ∃ c : H.ConnectedComponent, (Nat.card W : ℝ) / 3 < (c.supp.ncard : ℝ) := by
  have hlt := div_three_lt_largestComponentOrder_of_fin_balanced_cut H C hC_ne hC_disj hC_union
    hC_conn hcut
  have hpos : 0 < H.largestComponentOrder := by
    exact_mod_cast (lt_of_le_of_lt (by positivity) hlt : (0 : ℝ) < (H.largestComponentOrder : ℝ))
  have _ : Nonempty W := by
    by_contra hnot; have _ : IsEmpty W := not_nonempty_iff.mp hnot; simp at hpos
  obtain ⟨c, hc⟩ := H.exists_connectedComponent_ncard_eq_largestComponentOrder
  exact ⟨c, hc.symm ▸ hlt⟩

/-- Ambient reachability-closure balanced-cut bound for finite disjoint `H`-connected clusters. -/
theorem div_three_lt_largestComponentOrder_of_reachable_balanced_cut {W ι : Type*}
    [Finite W] [Finite ι] (H : SimpleGraph W) (C : ι → Set W) (hC_ne : ∀ j, (C j).Nonempty)
    (hC_disj : (Set.univ : Set ι).PairwiseDisjoint C) (hC_conn : ∀ j, (H.induce (C j)).Connected)
    (hcut : ∀ J : Set ι,
      ((⋃ j, C j).ncard : ℝ) / 3 ≤ ((⋃ j ∈ J, C j).ncard : ℝ) →
      ((⋃ j ∈ J, C j).ncard : ℝ) ≤ 2 * ((⋃ j, C j).ncard : ℝ) / 3 →
      ∃ x ∈ ⋃ j ∈ J, C j, ∃ y ∈ ⋃ j ∈ Jᶜ, C j, H.Reachable x y) :
    ((⋃ j, C j).ncard : ℝ) / 3 < (H.largestComponentOrder : ℝ) := by
  let U : Set W := ⋃ j, C j
  let HU : SimpleGraph U :=
    { Adj := fun a b ↦ a ≠ b ∧ H.Reachable a.1 b.1
      symm.symm := fun _ _ ⟨hne, hr⟩ ↦ ⟨hne.symm, hr.symm⟩
      loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }
  let C' : ι → Set U := fun j ↦ {a : U | a.1 ∈ C j}
  have himg_sub : ∀ J : Set ι, Subtype.val '' (⋃ j ∈ J, C' j) = ⋃ j ∈ J, C j := fun J ↦ by
    ext w; refine ⟨?_, fun hwJ ↦ ?_⟩
    · rintro ⟨⟨u, _⟩, huJ, rfl⟩; rcases Set.mem_iUnion₂.mp huJ with ⟨j, hj, hu⟩
      exact Set.mem_iUnion₂.mpr ⟨j, hj, hu⟩
    · rcases Set.mem_iUnion₂.mp hwJ with ⟨j, hj, hw⟩
      exact ⟨⟨w, Set.mem_iUnion.mpr ⟨j, hw⟩⟩, Set.mem_iUnion₂.mpr ⟨j, hj, hw⟩, rfl⟩
  have hncard_sub : ∀ J : Set ι, (⋃ j ∈ J, C' j).ncard = (⋃ j ∈ J, C j).ncard := fun J ↦ by
    rw [← himg_sub J, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hU_card : Nat.card U = U.ncard := Nat.card_coe_set_eq U
  have hC'_ne : ∀ j, (C' j).Nonempty := fun j ↦ by
    obtain ⟨w, hw⟩ := hC_ne j; exact ⟨⟨w, Set.mem_iUnion.mpr ⟨j, hw⟩⟩, hw⟩
  have hC'_disj : (Set.univ : Set ι).PairwiseDisjoint C' := fun i hi j hj hij ↦
    Set.disjoint_left.mpr fun a hai haj ↦ Set.disjoint_left.mp (hC_disj hi hj hij) hai haj
  have hC'_union : ⋃ j, C' j = Set.univ := by
    ext ⟨w, hw⟩; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw; exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hC'_conn : ∀ j, (HU.induce (C' j)).Connected := fun j ↦ by
    have _ : Nonempty (C' j) := (hC'_ne j).to_subtype
    refine ⟨fun a b ↦ ?_⟩; by_cases hab : a = b
    · exact hab ▸ Reachable.refl a
    · exact Adj.reachable ⟨fun h ↦ hab (Subtype.ext h),
        ((hC_conn j).preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩).map (Embedding.induce (C j)).toHom⟩
  have hcut' : ∀ J : Set ι,
      (Nat.card U : ℝ) / 3 ≤ ((⋃ j ∈ J, C' j).ncard : ℝ) →
      ((⋃ j ∈ J, C' j).ncard : ℝ) ≤ 2 * (Nat.card U : ℝ) / 3 →
      ∃ u ∈ ⋃ j ∈ J, C' j, ∃ v ∈ ⋃ j ∈ Jᶜ, C' j, HU.Adj u v := fun J h1 h2 ↦ by
    rw [hU_card, hncard_sub J] at h1 h2
    obtain ⟨x, hxJ, y, hyJc, hxy⟩ := hcut J h1 h2
    rcases Set.mem_iUnion₂.mp hxJ with ⟨i, hiJ, hxi⟩
    rcases Set.mem_iUnion₂.mp hyJc with ⟨j, hjJc, hyj⟩
    have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨i, hxi⟩
    have hyU : y ∈ U := Set.mem_iUnion.mpr ⟨j, hyj⟩
    have hne_xy : (⟨x, hxU⟩ : U) ≠ ⟨y, hyU⟩ := fun heq ↦ by
      have hxy_eq : x = y := congrArg Subtype.val heq
      exact Set.disjoint_left.mp (hC_disj (Set.mem_univ i) (Set.mem_univ j)
        (fun h ↦ hjJc (h ▸ hiJ))) hxi (hxy_eq ▸ hyj)
    exact ⟨⟨x, hxU⟩, Set.mem_iUnion₂.mpr ⟨i, hiJ, hxi⟩,
      ⟨y, hyU⟩, Set.mem_iUnion₂.mpr ⟨j, hjJc, hyj⟩, hne_xy, hxy⟩
  have hHU := HU.div_three_lt_largestComponentOrder_of_balanced_cut C' hC'_ne hC'_disj hC'_union
    hC'_conn hcut'
  rw [hU_card] at hHU
  have hpos_HU : 0 < HU.largestComponentOrder := by
    exact_mod_cast (lt_of_le_of_lt (by positivity) hHU : (0 : ℝ) < (HU.largestComponentOrder : ℝ))
  have _ : Nonempty U := by
    by_contra hnot; have _ : IsEmpty U := not_nonempty_iff.mp hnot; simp at hpos_HU
  obtain ⟨d, hd⟩ := HU.exists_connectedComponent_ncard_eq_largestComponentOrder
  obtain ⟨a₀, rfl⟩ := d.exists_rep
  have hwalk_HU : ∀ {a b : U}, HU.Walk a b → H.Reachable a.1 b.1 := fun p ↦ by
    induction p with | nil => exact Reachable.refl _ | cons h _ ih => exact h.2.trans ih
  have hsub_supp : Subtype.val '' (HU.connectedComponentMk a₀).supp ⊆
      (H.connectedComponentMk a₀.1).supp := by
    rintro w ⟨b, hb, rfl⟩
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hb ⊢
    obtain ⟨p⟩ := hb; exact hwalk_HU p
  have hle_L : HU.largestComponentOrder ≤ H.largestComponentOrder := by
    rw [← hd, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hsub_supp (Set.toFinite _)).trans
      (H.ncard_connectedComponentMk_supp_le_largestComponentOrder a₀.1)
  exact hHU.trans_le (Nat.cast_le.mpr hle_L)

end CombinatorialPreliminaries

/-! ### 4. Sharp `C - 1` Degree Lipschitz Bounds on `piBoxProd` -/

section DegreeLipschitz

private lemma card_filter_ne_le_dist_piBoxProd {ι : Type*} [Fintype ι]
    {V : ι → Type*} {G : ∀ j, SimpleGraph (V j)} (hconn : ∀ j, (G j).Connected)
    (u v : ∀ j, V j) [DecidablePred fun j ↦ u j ≠ v j] :
    (Finset.univ.filter fun j ↦ u j ≠ v j).card ≤ (piBoxProd G).dist u v := by
  let J := Finset.univ.filter fun j ↦ u j ≠ v j; rw [dist_piBoxProd hconn]
  calc J.card = ∑ _j ∈ J, 1 := by simp
    _ ≤ ∑ j ∈ J, (G j).dist (u j) (v j) := Finset.sum_le_sum fun j hj ↦
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_filter.mp hj).2 ((hconn j).dist_eq_zero_iff.mp h0)
    _ ≤ ∑ j : ι, (G j).dist (u j) (v j) := Finset.sum_le_sum_of_subset (Finset.subset_univ J)

/-- If `u, v : ∀ j, V j` agree outside `J : Finset ι`, then
`|deg(u) - deg(v)| ≤ ∑ j ∈ J, (G j).maxDegree`. -/
theorem abs_degree_piBoxProd_sub_le_of_eq_off_coord {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] {u v : ∀ j, V j} {J : Finset ι}
    (hagree : ∀ j, j ∉ J → u j = v j) :
    |((piBoxProd G).degree u : ℝ) - ((piBoxProd G).degree v : ℝ)| ≤
      ∑ j ∈ J, ((G j).maxDegree : ℝ) := by
  have hdiff : ((piBoxProd G).degree u : ℝ) - ((piBoxProd G).degree v : ℝ) =
      ∑ j ∈ J, (((G j).degree (u j) : ℝ) - ((G j).degree (v j) : ℝ)) := by
    rw [degree_piBoxProd_cast_eq_sum G u, degree_piBoxProd_cast_eq_sum G v,
      ← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by rw [hagree j hj, sub_self]).symm
  rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hu0 : (0 : ℝ) ≤ ((G j).degree (u j) : ℝ) := Nat.cast_nonneg _
  have hu1 : ((G j).degree (u j) : ℝ) ≤ ((G j).maxDegree : ℝ) :=
    Nat.cast_le.mpr ((G j).degree_le_maxDegree (u j))
  have hv0 : (0 : ℝ) ≤ ((G j).degree (v j) : ℝ) := Nat.cast_nonneg _
  have hv1 : ((G j).degree (v j) : ℝ) ≤ ((G j).maxDegree : ℝ) :=
    Nat.cast_le.mpr ((G j).degree_le_maxDegree (v j))
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Degree Lipschitz bound `|deg(u) - deg(v)| ≤ C * dist(u, v)` when `(G j).maxDegree ≤ C`. -/
theorem abs_degree_piBoxProd_sub_le_mul_dist {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected) {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) (u v : ∀ j, V j) :
    |((piBoxProd G).degree u : ℝ) - ((piBoxProd G).degree v : ℝ)| ≤
      (C : ℝ) * ((piBoxProd G).dist u v : ℝ) := by
  classical
  let J : Finset ι := Finset.univ.filter fun j ↦ u j ≠ v j
  have hagree : ∀ j, j ∉ J → u j = v j := fun j hj ↦ by
    by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  calc |((piBoxProd G).degree u : ℝ) - ((piBoxProd G).degree v : ℝ)|
      ≤ ∑ j ∈ J, ((G j).maxDegree : ℝ) := abs_degree_piBoxProd_sub_le_of_eq_off_coord G hagree
    _ ≤ ∑ _j ∈ J, (C : ℝ) := Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr (hmax j)
    _ = (C : ℝ) * (J.card : ℝ) := by simp [mul_comm]
    _ ≤ (C : ℝ) * ((piBoxProd G).dist u v : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_ne_le_dist_piBoxProd hconn u v))
          (Nat.cast_nonneg C)

/-- Parameter-free degree Lipschitz bound via `Finset.univ.sup (fun j ↦ (G j).maxDegree)`. -/
theorem abs_degree_piBoxProd_sub_le_maxDegree_mul_dist {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected) (u v : ∀ j, V j) :
    |((piBoxProd G).degree u : ℝ) - ((piBoxProd G).degree v : ℝ)| ≤
      ((Finset.univ.sup fun j ↦ (G j).maxDegree : ℕ) : ℝ) * ((piBoxProd G).dist u v : ℝ) :=
  abs_degree_piBoxProd_sub_le_mul_dist G hconn
    (fun j ↦ Finset.le_sup (f := fun j ↦ (G j).maxDegree) (Finset.mem_univ j)) u v

/-- Sharp single-coordinate degree difference bound: `|deg(v₁) - deg(v₂)| ≤ C - 1` when `v₁, v₂`
agree outside coordinate `i` and each factor is connected with at least one edge. -/
theorem abs_degree_piBoxProd_sub_le_sub_one_of_eq_off_singleton {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C)
    {i : ι} {v₁ v₂ : ∀ j, V j} (hagree : ∀ j, j ≠ i → v₁ j = v₂ j) :
    |((piBoxProd G).degree v₁ : ℝ) - ((piBoxProd G).degree v₂ : ℝ)| ≤ (C : ℝ) - 1 := by
  have hdiff : ((piBoxProd G).degree v₁ : ℝ) - ((piBoxProd G).degree v₂ : ℝ) =
      ((G i).degree (v₁ i) : ℝ) - ((G i).degree (v₂ i) : ℝ) := by
    rw [degree_piBoxProd_cast_eq_sum G v₁, degree_piBoxProd_cast_eq_sum G v₂,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single i (fun j _ hj ↦ by rw [hagree j hj, sub_self])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
  rw [hdiff, abs_le]
  have hv₁_lo : (1 : ℝ) ≤ ((G i).degree (v₁ i) : ℝ) := by
    exact_mod_cast one_le_degree_of_connected_of_edgeSet_nonempty (hconn i) (hedge i) (v₁ i)
  have hv₁_hi : ((G i).degree (v₁ i) : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast ((G i).degree_le_maxDegree (v₁ i)).trans (hmax i)
  have hv₂_lo : (1 : ℝ) ≤ ((G i).degree (v₂ i) : ℝ) := by
    exact_mod_cast one_le_degree_of_connected_of_edgeSet_nonempty (hconn i) (hedge i) (v₂ i)
  have hv₂_hi : ((G i).degree (v₂ i) : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast ((G i).degree_le_maxDegree (v₂ i)).trans (hmax i)
  exact ⟨by linarith, by linarith⟩

/-- Sharp graph-distance degree Lipschitz bound `|deg(v₁) - deg(v₂)| ≤ (C - 1) * dist(v₁, v₂)`. -/
theorem abs_degree_piBoxProd_sub_le_sub_one_mul_dist {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C)
    (v₁ v₂ : ∀ j, V j) :
    |((piBoxProd G).degree v₁ : ℝ) - ((piBoxProd G).degree v₂ : ℝ)| ≤
      ((C - 1 : ℕ) : ℝ) * ((piBoxProd G).dist v₁ v₂ : ℝ) := by
  classical
  let J : Finset ι := Finset.univ.filter fun j ↦ v₁ j ≠ v₂ j
  have hdiff : ((piBoxProd G).degree v₁ : ℝ) - ((piBoxProd G).degree v₂ : ℝ) =
      ∑ j ∈ J, (((G j).degree (v₁ j) : ℝ) - ((G j).degree (v₂ j) : ℝ)) := by
    rw [degree_piBoxProd_cast_eq_sum G v₁, degree_piBoxProd_cast_eq_sum G v₂,
      ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_).symm
    have heq : v₁ j = v₂ j := by
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [heq, sub_self]
  calc |((piBoxProd G).degree v₁ : ℝ) - ((piBoxProd G).degree v₂ : ℝ)|
      ≤ ∑ j ∈ J, |((G j).degree (v₁ j) : ℝ) - ((G j).degree (v₂ j) : ℝ)| := by
        rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, ((C - 1 : ℕ) : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        have h1 := one_le_degree_of_connected_of_edgeSet_nonempty (hconn j) (hedge j) (v₁ j)
        have h2 := ((G j).degree_le_maxDegree (v₁ j)).trans (hmax j)
        have h3 := one_le_degree_of_connected_of_edgeSet_nonempty (hconn j) (hedge j) (v₂ j)
        have h4 := ((G j).degree_le_maxDegree (v₂ j)).trans (hmax j)
        rw [Nat.cast_sub (h1.trans h2), Nat.cast_one, abs_le]
        exact ⟨by linarith [show (1 : ℝ) ≤ (G j).degree (v₁ j) by exact_mod_cast h1,
                 show ((G j).degree (v₂ j) : ℝ) ≤ C by exact_mod_cast h4],
               by linarith [show (1 : ℝ) ≤ (G j).degree (v₂ j) by exact_mod_cast h3,
                 show ((G j).degree (v₁ j) : ℝ) ≤ C by exact_mod_cast h2]⟩
    _ = ((C - 1 : ℕ) : ℝ) * (J.card : ℝ) := by simp [mul_comm]
    _ ≤ ((C - 1 : ℕ) : ℝ) * ((piBoxProd G).dist v₁ v₂ : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_ne_le_dist_piBoxProd hconn v₁ v₂))
          (Nat.cast_nonneg _)

/-- Graph-distance lower bound `|deg(v₁) - deg(v₂)| / (C - 1) ≤ dist(v₁, v₂)` when `2 ≤ C`. -/
theorem div_sub_one_le_dist_piBoxProd {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C)
    (hC : 2 ≤ C) (v₁ v₂ : ∀ j, V j) :
    |((piBoxProd G).degree v₁ : ℝ) - ((piBoxProd G).degree v₂ : ℝ)| / ((C : ℝ) - 1) ≤
      ((piBoxProd G).dist v₁ v₂ : ℝ) := by
  have hC_real : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < (C : ℝ) - 1), mul_comm]
  have hsub : ((C - 1 : ℕ) : ℝ) = (C : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  simpa only [hsub] using abs_degree_piBoxProd_sub_le_sub_one_mul_dist G hconn hedge hmax v₁ v₂

end DegreeLipschitz

/-! ### 5. Connected Subset Trimming and Greedy Disjoint Edge Matching -/

section ConnectedTrimmingAndMatching

private lemma exists_adj_of_walk_mem_notMem {α : Type*} {G : SimpleGraph α} {T : Set α}
    {a b : α} (p : G.Walk a b) (ha : a ∈ T) (hb : b ∉ T) : ∃ x ∈ T, ∃ y ∉ T, G.Adj x y := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ T
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma exists_connected_subset_walk_le {W : Type*} [Finite W]
    (H : SimpleGraph W) {S : Set W} (hconn : (H.induce S).Connected)
    {w₀ : W} (hw₀ : w₀ ∈ S) {M : ℕ} (hM1 : 1 ≤ M) (hMS : M ≤ S.ncard) :
    ∃ S' : Set W, ∃ hw₀' : w₀ ∈ S', S' ⊆ S ∧ S'.ncard = M ∧
      ∀ u : S', ∃ p : (H.induce S').Walk ⟨w₀, hw₀'⟩ u, p.length ≤ M - 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · refine ⟨{w₀}, Set.mem_singleton w₀, Set.singleton_subset_iff.mpr hw₀, Set.ncard_singleton w₀,
        fun ⟨u, hu⟩ ↦ ?_⟩
      obtain rfl : u = w₀ := Set.mem_singleton_iff.mp hu; exact ⟨Walk.nil, le_rfl⟩
    · obtain ⟨S', hw₀', hS'S, hncard, hwalk⟩ := ih hm (by omega)
      let T : Set S := {a : S | a.1 ∈ S'}
      have himg : Subtype.val '' T = S' := by
        ext z; exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hz ↦ ⟨⟨z, hS'S hz⟩, hz, rfl⟩⟩
      have hT_ncard : T.ncard = m := by
        rw [← hncard, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hTc_ne : (Tᶜ : Set S).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
        have huniv : T.ncard = S.ncard := by rw [hemp, Set.ncard_univ, Nat.card_coe_set_eq]
        omega
      obtain ⟨b, hb⟩ := hTc_ne; obtain ⟨p₀⟩ := hconn ⟨w₀, hw₀⟩ b
      obtain ⟨x, hxT, y, hyT, hadj⟩ := exists_adj_of_walk_mem_notMem p₀ hw₀' hb
      let S'' : Set W := insert y.1 S'
      have hyS' : y.1 ∉ S' := hyT
      refine ⟨S'', Set.mem_insert_of_mem y.1 hw₀', Set.insert_subset y.2 hS'S, ?_, ?_⟩
      · rw [Set.ncard_insert_of_notMem hyS', hncard]
      · let ι : H.induce S' →g H.induce S'' :=
          { toFun := fun v ↦ ⟨v.1, Set.mem_insert_of_mem y.1 v.2⟩, map_rel' := id }
        rintro ⟨u, hu⟩; rcases Set.mem_insert_iff.mp hu with rfl | huS'
        · obtain ⟨px, hpx⟩ := hwalk ⟨x.1, hxT⟩
          have hadj'' : (H.induce S'').Adj (ι ⟨x.1, hxT⟩) ⟨y.1, Set.mem_insert y.1 S'⟩ := hadj
          refine ⟨(px.map ι).append (Walk.cons hadj'' Walk.nil), ?_⟩
          rw [Walk.length_append, Walk.length_map]; change px.length + 1 ≤ m; omega
        · obtain ⟨pu, hpu⟩ := hwalk ⟨u, huS'⟩; exact ⟨pu.map ι, by rw [Walk.length_map]; omega⟩

/-- Connected subset trimming with rooted distance control: for any `H`-connected `S : Set W`
with `w₀ ∈ S` and `1 ≤ M ≤ S.ncard`, there is an `H`-connected `S' ⊆ S` with `w₀ ∈ S'`,
`S'.ncard = M`, and `H.dist w₀ u ≤ M - 1` for all `u ∈ S'`. -/
theorem exists_connected_subset_ncard_eq_and_dist_le {W : Type*} [Finite W]
    (H : SimpleGraph W) {S : Set W} (hconn : (H.induce S).Connected)
    {w₀ : W} (hw₀ : w₀ ∈ S) {M : ℕ} (hM1 : 1 ≤ M) (hMS : M ≤ S.ncard) :
    ∃ S' : Set W, S' ⊆ S ∧ w₀ ∈ S' ∧ S'.ncard = M ∧ (H.induce S').Connected ∧
      ∀ u ∈ S', H.dist w₀ u ≤ M - 1 := by
  obtain ⟨S', hw₀', hS'S, hncard, hwalk⟩ := exists_connected_subset_walk_le H hconn hw₀ hM1 hMS
  have hconn' : (H.induce S').Connected := by
    have _ : Nonempty S' := ⟨⟨w₀, hw₀'⟩⟩
    exact ⟨fun a b ↦ let ⟨pa, _⟩ := hwalk a; let ⟨pb, _⟩ := hwalk b; ⟨pa.reverse.append pb⟩⟩
  refine ⟨S', hS'S, hw₀', hncard, hconn', fun u hu ↦ ?_⟩
  obtain ⟨p, hp⟩ := hwalk ⟨u, hu⟩
  exact (H.dist_le (p.map (Embedding.induce S').toHom)).trans
    (by simpa only [Walk.length_map] using hp)

private lemma ncard_edges_incident_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w : W) : {e : H.edgeSet | w ∈ (e : Sym2 W)}.ncard ≤ H.maxDegree := by
  classical
  let B : Finset (Sym2 W) := (H.neighborFinset w).image fun z ↦ s(w, z)
  have hsub : Subtype.val '' {e : H.edgeSet | w ∈ (e : Sym2 W)} ⊆ (B : Set (Sym2 W)) := by
    rintro _ ⟨⟨e, he⟩, hw, rfl⟩; refine Sym2.ind (fun a b hab hmem ↦ ?_) e he hw
    rw [H.mem_edgeSet] at hab
    simp only [B, Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_neighborFinset]
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, Sym2.eq_swap⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  calc (Subtype.val '' {e : H.edgeSet | w ∈ (e : Sym2 W)}).ncard
      ≤ (B : Set (Sym2 W)).ncard := Set.ncard_le_ncard hsub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ (H.neighborFinset w).card := Finset.card_image_le
    _ = H.degree w := card_neighborFinset_eq_degree H w
    _ ≤ H.maxDegree := H.degree_le_maxDegree w

/-- Greedy vertex-disjoint edge matching lower bound: in any finite simple graph `H` with
`H.maxDegree ≤ D`, every `E : Set H.edgeSet` contains pairwise vertex-disjoint edges `M ⊆ E` with
`(E.ncard : ℝ) ≤ 2 * (D : ℝ) * (M.ncard : ℝ)`. -/
theorem exists_pairwise_disjoint_edges_ncard_ge {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {D : ℕ}
    (hmax : H.maxDegree ≤ D) (E : Set H.edgeSet) :
    ∃ M : Set H.edgeSet, M ⊆ E ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : W, x ∈ (e₁ : Sym2 W) → x ∉ (e₂ : Sym2 W)) ∧
      (E.ncard : ℝ) ≤ 2 * (D : ℝ) * (M.ncard : ℝ) := by
  suffices hnat : ∀ k : ℕ, ∀ E' : Set H.edgeSet, E'.ncard = k →
      ∃ M : Set H.edgeSet, M ⊆ E' ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : W, x ∈ (e₁ : Sym2 W) → x ∉ (e₂ : Sym2 W)) ∧
        E'.ncard ≤ 2 * D * M.ncard by
    obtain ⟨M, hME, hdisj, hle⟩ := hnat E.ncard E rfl
    exact ⟨M, hME, hdisj, by exact_mod_cast hle⟩
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro E' hk
    rcases E'.eq_empty_or_nonempty with rfl | ⟨⟨s₀, hs₀⟩, he₀E⟩
    · exact ⟨∅, Set.empty_subset _, fun _ h ↦ False.elim h, by simp⟩
    · refine Sym2.ind (fun u v hs₀' he₀E' ↦ ?_) s₀ hs₀ he₀E
      let e₀ : H.edgeSet := ⟨s(u, v), hs₀'⟩
      let N : Set H.edgeSet := {e ∈ E' | u ∈ (e : Sym2 W) ∨ v ∈ (e : Sym2 W)}
      have hNE : N ⊆ E' := fun _ h ↦ h.1
      have he₀N : e₀ ∈ N := ⟨he₀E', Or.inl (Sym2.mem_mk_left u v)⟩
      have hN_le : N.ncard ≤ 2 * D := by
        let Au : Set H.edgeSet := {e : H.edgeSet | u ∈ (e : Sym2 W)}
        let Av : Set H.edgeSet := {e : H.edgeSet | v ∈ (e : Sym2 W)}
        calc N.ncard ≤ (Au ∪ Av).ncard := Set.ncard_le_ncard (fun _ h ↦ h.2) (Set.toFinite _)
          _ ≤ Au.ncard + Av.ncard := Set.ncard_union_le Au Av
          _ ≤ H.maxDegree + H.maxDegree :=
              Nat.add_le_add (ncard_edges_incident_le H u) (ncard_edges_incident_le H v)
          _ ≤ 2 * D := by omega
      have hsplit : (E' \ N).ncard + N.ncard = E'.ncard := by
        rw [← Set.ncard_union_eq disjoint_sdiff_left (Set.toFinite _) (Set.toFinite _),
          Set.sdiff_union_of_subset hNE]
      have hN_pos : 1 ≤ N.ncard := (Set.ncard_pos (Set.toFinite N)).mpr ⟨e₀, he₀N⟩
      obtain ⟨M', hM'sub, hM'disj, hM'card⟩ := ih (E' \ N).ncard (by omega) (E' \ N) rfl
      have he₀_notMem : e₀ ∉ M' := fun hm ↦ (hM'sub hm).2 he₀N
      have hdisj₀ : ∀ e ∈ M', ∀ x : W, x ∈ (e₀ : Sym2 W) → x ∉ (e : Sym2 W) := by
        intro e he x hx₀ hxe
        rcases Sym2.mem_iff.mp hx₀ with rfl | rfl
        · exact (hM'sub he).2 ⟨(hM'sub he).1, Or.inl hxe⟩
        · exact (hM'sub he).2 ⟨(hM'sub he).1, Or.inr hxe⟩
      refine ⟨insert e₀ M', Set.insert_subset he₀E' (hM'sub.trans Set.sdiff_subset), ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
        rcases Set.mem_insert_iff.mp he₁ with rfl | he₁'
        · rcases Set.mem_insert_iff.mp he₂ with rfl | he₂'
          · exact hne rfl
          · exact hdisj₀ e₂ he₂' x hx₁ hx₂
        · rcases Set.mem_insert_iff.mp he₂ with rfl | he₂'
          · exact hdisj₀ e₁ he₁' x hx₂ hx₁
          · exact hM'disj e₁ he₁' e₂ he₂' hne x hx₁ hx₂
      · rw [Set.ncard_insert_of_notMem he₀_notMem, Nat.mul_add, Nat.mul_one]; omega

/-- Divided form of `exists_pairwise_disjoint_edges_ncard_ge` when `1 ≤ D`. -/
theorem exists_pairwise_disjoint_edges_div_le_ncard {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {D : ℕ} (hD : 1 ≤ D)
    (hmax : H.maxDegree ≤ D) (E : Set H.edgeSet) :
    ∃ M : Set H.edgeSet, M ⊆ E ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : W, x ∈ (e₁ : Sym2 W) → x ∉ (e₂ : Sym2 W)) ∧
      (E.ncard : ℝ) / (2 * (D : ℝ)) ≤ (M.ncard : ℝ) := by
  obtain ⟨M, hME, hdisj, hle⟩ := exists_pairwise_disjoint_edges_ncard_ge H hmax E
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact ⟨M, hME, hdisj, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

end ConnectedTrimmingAndMatching

/-! ### 6. Concrete Intended-Domain Factor Families (Hypercubes and Path Products) -/

section FactorFamilies

/-- Uniform binary hypercube factor family `Fin n → SimpleGraph (Fin 2)` for $Q_n = K_2^{\Box n}$.
-/
@[nolint defsWithUnderscore]
def hypercubeFactors (n : ℕ) : Fin n → SimpleGraph (Fin 2) := fun _ ↦ ⊤

theorem hypercubeFactors_def (n : ℕ) :
    hypercubeFactors n = fun _ ↦ (⊤ : SimpleGraph (Fin 2)) := by rfl

@[simp, grind =]
theorem hypercubeFactors_apply (n : ℕ) (j : Fin n) : hypercubeFactors n j = ⊤ := by rfl

/-- Every factor in `hypercubeFactors n` is connected. -/
theorem connected_hypercubeFactors (n : ℕ) (j : Fin n) : (hypercubeFactors n j).Connected :=
  connected_top

/-- Every factor in `hypercubeFactors n` has a nonempty edge set. -/
theorem edgeSet_nonempty_hypercubeFactors (n : ℕ) (j : Fin n) :
    (hypercubeFactors n j).edgeSet.Nonempty := ⟨s(0, 1), by simp⟩

/-- Every factor in `hypercubeFactors n` has maximum degree `1`. -/
theorem maxDegree_hypercubeFactors (n : ℕ) (j : Fin n) [DecidableRel (hypercubeFactors n j).Adj] :
    (hypercubeFactors n j).maxDegree = 1 := by
  classical
  have heq : hypercubeFactors n j = (⊤ : SimpleGraph (Fin 2)) := rfl
  simp_rw [heq, maxDegree_top]; simp

/-- Every factor in `hypercubeFactors n` has edge-isoperimetric constant `1`. -/
theorem edgeIsoperimetricConst_hypercubeFactors (n : ℕ) (j : Fin n) :
    (hypercubeFactors n j).edgeIsoperimetricConst = 1 := edgeIsoperimetricConst_top_fin_two

/-- Heterogeneous path-graph factor family of sizes `m j + 2`. -/
@[nolint defsWithUnderscore]
def heterogeneousFactors {n : ℕ} (m : Fin n → ℕ) (j : Fin n) : SimpleGraph (Fin (m j + 2)) :=
  pathGraph (m j + 2)

theorem heterogeneousFactors_def {n : ℕ} (m : Fin n → ℕ) :
    heterogeneousFactors m = fun j ↦ pathGraph (m j + 2) := by rfl

@[simp, grind =]
theorem heterogeneousFactors_apply {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    heterogeneousFactors m j = pathGraph (m j + 2) := by rfl

/-- Every factor in `heterogeneousFactors m` is connected. -/
theorem connected_heterogeneousFactors {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    (heterogeneousFactors m j).Connected := connected_pathGraph.mpr (by omega)

/-- Every factor in `heterogeneousFactors m` has a nonempty edge set. -/
theorem edgeSet_nonempty_heterogeneousFactors {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    (heterogeneousFactors m j).edgeSet.Nonempty :=
  ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pathGraph_adj]⟩

/-- Every factor in `heterogeneousFactors m` has maximum degree at most `2`. -/
theorem maxDegree_heterogeneousFactors_le {n : ℕ} (m : Fin n → ℕ) (j : Fin n)
    [DecidableRel (heterogeneousFactors m j).Adj] : (heterogeneousFactors m j).maxDegree ≤ 2 := by
  classical
  have heq : heterogeneousFactors m j = pathGraph (m j + 2) := rfl
  simp_rw [heq]
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_; rw [← card_neighborFinset_eq_degree]
  have hsub : (pathGraph (m j + 2)).neighborFinset v ⊆
      ({⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) (m j + 1), by omega⟩} : Finset (Fin (m j + 2))) := by
    intro u hu; rw [mem_neighborFinset, pathGraph_adj] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Edge-isoperimetric lower bound `(k : ℝ)⁻¹ ≤ (pathGraph k).edgeIsoperimetricConst` for `2 ≤ k`.
-/
theorem edgeIsoperimetricConst_pathGraph_ge_inv {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ)⁻¹ ≤ (pathGraph k).edgeIsoperimetricConst := by
  have _ : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  rw [le_edgeIsoperimetricConst_iff]; intro S hSne hScard
  have hconn : (pathGraph k).Connected := connected_pathGraph.mpr (by omega)
  have hS_ne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hcard_fin : Nat.card (Fin k) = k := by simp
  have hSk_nat : S.ncard ≤ k := by
    simpa [Set.ncard_univ, hcard_fin] using Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
  have hSc_ne : Sᶜ.Nonempty := by
    have hunion := Set.ncard_union_eq (disjoint_compl_right (a := S)) (Set.toFinite S)
      (Set.toFinite Sᶜ)
    rw [Set.union_compl_self, Set.ncard_univ, hcard_fin] at hunion
    have hScard' : (S.ncard : ℝ) ≤ (k : ℝ) / 2 := by simpa [hcard_fin] using hScard
    have h2 : S.ncard * 2 ≤ k := by exact_mod_cast (by linarith : (S.ncard : ℝ) * 2 ≤ (k : ℝ))
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  have h1 : (1 : ℝ) ≤ (((pathGraph k).edgeBoundarySet S).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr
      (edgeBoundarySet_nonempty_of_connected hconn hS_ne hSc_ne)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (k : ℝ)⁻¹ * (S.ncard : ℝ) ≤ (k : ℝ)⁻¹ * (k : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hSk_nat) (inv_nonneg.mpr hk_pos.le)
    _ = 1 := inv_mul_cancel₀ hk_pos.ne'
    _ ≤ (((pathGraph k).edgeBoundarySet S).ncard : ℝ) := h1

/-- Lower bound `((m j + 2 : ℕ) : ℝ)⁻¹ ≤ (heterogeneousFactors m j).edgeIsoperimetricConst`. -/
theorem edgeIsoperimetricConst_heterogeneousFactors_ge {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    ((m j + 2 : ℕ) : ℝ)⁻¹ ≤ (heterogeneousFactors m j).edgeIsoperimetricConst :=
  edgeIsoperimetricConst_pathGraph_ge_inv (by omega)

end FactorFamilies

end Papers.arxiv_2103_07325

end
