module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Dispersion Problems in a Metric Space", arXiv:2105.09313v2,
   https://arxiv.org/abs/2105.09313v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2105_09313.EncodedDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# $W[1]$-Hardness of the $c$-Dispersion Problem in a Metric Space (Section 4)

This module formalizes Section 4 (`\label{hardness}`,
`main.tex`:L191–L232) of
*Approximation Algorithms For The Dispersion Problems in a Metric Space* (`arXiv:2105.09313`),
including the graph-metric construction, the Claim (`main.tex`:L220), and Theorem 4.1
(`main.tex`:L208–L210) proving that the $c$-dispersion problem in a metric space is $W[1]$-hard
parameterized by $k$ for every fixed $c \ge 1$, reusing `Cslib.Complexity.IndependentSet_wHard`
and `Cslib.Complexity.FPTReducible` from `CslibFrontier`.

## Main definitions

- `Papers.arxiv_2105_09313.GraphMetric`: the canonical $\{0, 1, 2\}$-metric space on the
  vertices of an arbitrary Mathlib `SimpleGraph V` (`d(u, v) = 1` on edges, `2` on distinct
  non-edges, `0` on the diagonal; `main.tex`:L217).
- `Papers.arxiv_2105_09313.MetricDispersion` and
  `Papers.arxiv_2105_09313.MetricDispersionExact`: parameterized decision languages for the
  $c$-dispersion problem in a finite metric space (`cost_c(S) ≥ bound` and the exact-bound
  formulation `cost_c(S) = 2c` from `main.tex`:L203–L206).
- `Papers.arxiv_2105_09313.indepSetToDispersion`: polynomial-time parameterized reduction from
  `Cslib.Complexity.IndependentSet` to `MetricDispersion c` (exact paper construction on
  `c + 1 ≤ k ≤ n`, isolated-vertex padding for `k ≤ c` so `c + 1 ≤ k' ≤ n'`, and a fixed
  all-distance-1 no-instance when `n < k`).

## Main results

- `Papers.arxiv_2105_09313.hasNIndepSet_iff_exists_dispersionCost_eq` and
  `Papers.arxiv_2105_09313.hasNIndepSet_iff_exists_dispersionCost_ge` (**Section 4 Claim**,
  `main.tex`:L220): for any simple graph `G`, `c ≥ 1`, and `c + 1 ≤ k`, `G` has an independent
  set of size `k` iff `GraphMetric G` has a `k`-subset with `dispersionCost c S = 2c` (iff `≥ 2c`).
- `Papers.arxiv_2105_09313.computableInPolyTime_indepSetToDispersion`: the reduction is
  `MultiTapeTM` polynomial-time computable.
- `Papers.arxiv_2105_09313.fptReducible_independentSet_metricDispersion` and
  `Papers.arxiv_2105_09313.metricDispersion_w1Hard` (**Theorem 4.1**, `main.tex`:L208–L232):
  `MetricDispersion c` (and `MetricDispersionExact c`) is `WHard 1` parameterized by `k` for every
  fixed `c ≥ 1`.
-/

public section

namespace Papers.arxiv_2105_09313

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Graph metric space and Section 4 Claim on an arbitrary `SimpleGraph` -/

/-- The point carrier of the $\{0, 1, 2\}$-metric space associated to a simple graph `G`
(`main.tex`:L217): `d(u, v) = 0` if `u = v`, `1` if `G.Adj u v`, and `2` otherwise. -/
@[ext]
structure GraphMetric {V : Type*} (G : SimpleGraph V) where
  /-- Underlying graph vertex. -/
  vertex : V

instance instDecidableEqGraphMetric {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (GraphMetric G) := fun x y ↦
  decidable_of_iff (x.vertex = y.vertex) ⟨GraphMetric.ext, congrArg GraphMetric.vertex⟩

/-- Distance function of `GraphMetric G`: `0` on equal vertices, `1` on edges, `2` otherwise
(`main.tex`:L217). -/
noncomputable def graphMetricDist {V : Type*} (G : SimpleGraph V)
    (x y : GraphMetric G) : ℝ := by
  classical
  exact if x.vertex = y.vertex then 0 else if G.Adj x.vertex y.vertex then 1 else 2

/-- Genuine Mathlib `MetricSpace` instance on `GraphMetric G` (`main.tex`:L217). -/
noncomputable instance instMetricSpaceGraphMetric {V : Type*} (G : SimpleGraph V) :
    MetricSpace (GraphMetric G) where
  dist := graphMetricDist G
  dist_self x := by classical simp [graphMetricDist]
  dist_comm x y := by
    classical
    simp only [graphMetricDist]
    by_cases hxy : x.vertex = y.vertex
    · simp [hxy]
    · have hyx : y.vertex ≠ x.vertex := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]
      by_cases hadj : G.Adj x.vertex y.vertex
      · simp [hadj, (G.adj_comm _ _).mp hadj]
      · have hadj' : ¬G.Adj y.vertex x.vertex := fun h ↦ hadj ((G.adj_comm _ _).mp h)
        simp [hadj, hadj']
  dist_triangle x y z := by
    classical
    simp only [graphMetricDist]
    by_cases hxz : x.vertex = z.vertex
    · simp only [hxz, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases hxy : x.vertex = y.vertex
      · simp [hxy]
      · by_cases hyz : y.vertex = z.vertex
        · simp [hyz]
        · simp only [hxz, hxy, hyz, ↓reduceIte]
          split_ifs <;> norm_num
  eq_of_dist_eq_zero {x y} hxy := by
    classical
    simp only [graphMetricDist] at hxy
    by_contra hne
    have hne' : x.vertex ≠ y.vertex := fun h ↦ hne (GraphMetric.ext h)
    simp only [hne', ↓reduceIte] at hxy
    split_ifs at hxy <;> norm_num at hxy

/-- Distance formula on `GraphMetric G`: equals `1` on adjacent vertices. -/
theorem graphMetric_dist_eq_one {V : Type*} {G : SimpleGraph V} {x y : GraphMetric G}
    (hadj : G.Adj x.vertex y.vertex) :
    dist x y = 1 := by
  classical
  have hne : x.vertex ≠ y.vertex := G.ne_of_adj hadj
  change graphMetricDist G x y = 1
  simp [graphMetricDist, hne, hadj]

/-- Distance formula on `GraphMetric G`: equals `2` on distinct non-adjacent vertices. -/
theorem graphMetric_dist_eq_two {V : Type*} {G : SimpleGraph V} {x y : GraphMetric G}
    (hne : x ≠ y) (hnadj : ¬G.Adj x.vertex y.vertex) :
    dist x y = 2 := by
  classical
  have hne' : x.vertex ≠ y.vertex := fun h ↦ hne (GraphMetric.ext h)
  change graphMetricDist G x y = 2
  simp [graphMetricDist, hne', hnadj]

/-- Every distance in `GraphMetric G` is at most `2`. -/
theorem graphMetric_dist_le_two {V : Type*} {G : SimpleGraph V} (x y : GraphMetric G) :
    dist x y ≤ 2 := by
  classical
  change graphMetricDist G x y ≤ 2
  simp only [graphMetricDist]
  split_ifs <;> norm_num

/-- In `GraphMetric G`, every finite subset `S` with `c + 1 ≤ S.card` has
`dispersionCost c S ≤ 2 * c` (`main.tex`:L227). -/
theorem dispersionCost_graphMetric_le {V : Type*} {G : SimpleGraph V} {c : ℕ}
    {S : Finset (GraphMetric G)} (hcard : c + 1 ≤ S.card) :
    dispersionCost c S ≤ 2 * (c : ℝ) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpS⟩ := hne
  obtain ⟨T, hTS, hpT, hTcard, _⟩ := exists_card_eq_pointDispersionCost (c := c) (p := p) hcard
  calc dispersionCost c S ≤ pointDispersionCost c p S := dispersionCost_le_pointDispersionCost hpS
    _ ≤ ∑ q ∈ T, dist p q := pointDispersionCost_le_sum hTS hpT hTcard
    _ ≤ ∑ _q ∈ T, (2 : ℝ) := Finset.sum_le_sum fun q _ ↦ graphMetric_dist_le_two p q
    _ = 2 * (c : ℝ) := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]; ring

/-- **Section 4 Claim (equality form, `main.tex`:L220–L228)**: for any simple graph `G`, `1 ≤ c`,
and `c + 1 ≤ k`, `G` has an independent set of size `k` if and only if `GraphMetric G` contains a
`k`-element subset `S` with `dispersionCost c S = 2c`. -/
theorem hasNIndepSet_iff_exists_dispersionCost_eq {V : Type*} (G : SimpleGraph V)
    {c k : ℕ} (hc : 1 ≤ c) (hck : c + 1 ≤ k) :
    (∃ I : Finset V, G.IsNIndepSet k I) ↔
      ∃ S : Finset (GraphMetric G), S.card = k ∧ dispersionCost c S = 2 * (c : ℝ) := by
  classical
  constructor
  · -- Necessity (`main.tex`:L222–L223)
    rintro ⟨I, hIindep, hIcard⟩
    let emb : V ↪ GraphMetric G := ⟨GraphMetric.mk, fun _ _ h ↦ congrArg GraphMetric.vertex h⟩
    refine ⟨I.map emb, by rw [Finset.card_map, hIcard], ?_⟩
    have hcardS : c + 1 ≤ (I.map emb).card := by rw [Finset.card_map, hIcard]; exact hck
    apply le_antisymm (dispersionCost_graphMetric_le hcardS)
    have hSne : (I.map emb).Nonempty := Finset.card_pos.mp (by omega)
    refine le_dispersionCost hSne fun p hp ↦ ?_
    refine le_pointDispersionCost hcardS fun T hTS hpT hTcard ↦ ?_
    obtain ⟨u, huI, rfl⟩ := Finset.mem_map.mp hp
    have hsum : ∑ q ∈ T, dist (emb u) q = ∑ _q ∈ T, (2 : ℝ) := by
      refine Finset.sum_congr rfl fun q hqT ↦ ?_
      have hqp : emb u ≠ q := fun h ↦ hpT (h ▸ hqT)
      obtain ⟨v, hvI, rfl⟩ := Finset.mem_map.mp (hTS hqT)
      have huv : u ≠ v := fun h ↦ hqp (congrArg emb h)
      exact graphMetric_dist_eq_two hqp (hIindep huI hvI huv)
    rw [hsum, Finset.sum_const, hTcard, nsmul_eq_mul]
    linarith
  · -- Sufficiency (`main.tex`:L226–L227)
    rintro ⟨S, hScard, hScost⟩
    let proj : GraphMetric G ↪ V := ⟨GraphMetric.vertex, fun _ _ h ↦ GraphMetric.ext h⟩
    refine ⟨S.map proj, ?_, by rw [Finset.card_map, hScard]⟩
    intro u hu v hv huv hadj
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_map.mp hv
    have hxy : x ≠ y := fun h ↦ huv (congrArg GraphMetric.vertex h)
    have hrem_card : c - 1 ≤ ((S.erase x).erase y).card := by
      have hy_mem : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hxS, hScard]
      omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hrem_card
    have hyU : y ∉ U := fun h ↦ (Finset.mem_erase.mp (hUsub h)).1 rfl
    have hxU : x ∉ U := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hUsub h))).1 rfl
    let T : Finset (GraphMetric G) := insert y U
    have hTS : T ⊆ S := Finset.insert_subset hyS fun q hq ↦
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hUsub hq))
    have hxT : x ∉ T := by
      simp [T, hxy, hxU]
    have hTcard : T.card = c := by
      rw [Finset.card_insert_of_notMem hyU, hUcard]
      omega
    have hsum_le : ∑ q ∈ T, dist x q ≤ 1 + 2 * ((c - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_insert hyU, graphMetric_dist_eq_one (x := x) (y := y) hadj]
      have hUsum : ∑ q ∈ U, dist x q ≤ 2 * ((c - 1 : ℕ) : ℝ) := by
        calc ∑ q ∈ U, dist x q ≤ ∑ _q ∈ U, (2 : ℝ) :=
              Finset.sum_le_sum fun q _ ↦ graphMetric_dist_le_two x q
          _ = 2 * ((c - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, hUcard, nsmul_eq_mul]; ring
      linarith
    have hcost_le : 2 * (c : ℝ) ≤ ∑ q ∈ T, dist x q := by
      rw [← hScost]
      exact (dispersionCost_le_pointDispersionCost hxS).trans
        (pointDispersionCost_le_sum hTS hxT hTcard)
    have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by simp [Nat.cast_sub hc]
    linarith

/-- **Section 4 Claim (threshold form, `main.tex`:L220–L228)**: for `1 ≤ c` and `c + 1 ≤ k`, `G`
has an independent set of size `k` iff `GraphMetric G` has a `k`-subset with
`dispersionCost c S ≥ 2c`. -/
theorem hasNIndepSet_iff_exists_dispersionCost_ge {V : Type*} (G : SimpleGraph V)
    {c k : ℕ} (hc : 1 ≤ c) (hck : c + 1 ≤ k) :
    (∃ I : Finset V, G.IsNIndepSet k I) ↔
      ∃ S : Finset (GraphMetric G), S.card = k ∧ 2 * (c : ℝ) ≤ dispersionCost c S := by
  rw [hasNIndepSet_iff_exists_dispersionCost_eq G hc hck]
  constructor
  · rintro ⟨S, hScard, hEq⟩
    exact ⟨S, hScard, le_of_eq hEq.symm⟩
  · rintro ⟨S, hScard, hGe⟩
    exact ⟨S, hScard, le_antisymm (dispersionCost_graphMetric_le (by omega)) hGe⟩

/-! ### Part 2: Parameterized $c$-Dispersion Languages and $W[1]$-Hardness (Theorem 4.1) -/

/-- The parameterized **$c$-Dispersion** decision language (`main.tex`:L203–L206, threshold form):
finite metric instances `(dist, k, bound)` with `c + 1 ≤ k ≤ n` admitting a `k`-element subset
`S` with `dispersionCost c S ≥ bound`. -/
def MetricDispersion (c : ℕ) : Set MetricDispersionInstance :=
  {x | ∃ hD : IsMetricMatrix x.dist, c + 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
    ∃ S : Finset (MetricMatrixPoint x.dist hD),
      S.card = x.k ∧ (x.bound : ℝ) ≤ dispersionCost c S}

/-- The parameterized **$c$-Dispersion** decision language in the exact-equality bound-$2c$
formulation of `main.tex`:L206: finite metric instances with `bound = 2c`, `c + 1 ≤ k ≤ n`, and a
`k`-subset `S` satisfying `dispersionCost c S = 2c`. -/
def MetricDispersionExact (c : ℕ) : Set MetricDispersionInstance :=
  {x | ∃ hD : IsMetricMatrix x.dist, c + 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
    x.bound = 2 * c ∧
    ∃ S : Finset (MetricMatrixPoint x.dist hD),
      S.card = x.k ∧ dispersionCost c S = 2 * (c : ℝ)}

/-- The fixed all-distance-1 metric matrix of size `m`: `0` on the diagonal and `1` off the
diagonal. Used as a canonical no-instance when `k > |V(G)|`. -/
def unitMetricMatrix (m : ℕ) : List (List ℕ) :=
  (List.range m).map fun i ↦ (List.range m).map fun j ↦ if i = j then 0 else 1

/-- The `{0, 1, 2}`-metric matrix of `G.distinctVertices` extended with `pad` isolated vertices
(`main.tex`:L217): when `pad = 0`, this is literally the paper's distance matrix on `V(G)`. -/
def graphDispersionMatrix (G : Graph) (pad : ℕ) : List (List ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  let total := n + pad
  (List.range total).map fun i ↦
    (List.range total).map fun j ↦
      if i = j then 0
      else if decide (i < n) && decide (j < n) && G.adjBool (V.getD i 0) (V.getD j 0) then 1
      else 2

/-- **Parameterized reduction from `k`-Independent Set to `c`-Dispersion** (`main.tex`:L213–L232):
- When `c + 1 ≤ x.m ≤ |V(G)|`, outputs the exact graph metric matrix on `V(G)` with target `k = x.m`
  and bound `2c` (`main.tex`:L217).
- When `x.m < c + 1` and `x.m ≤ |V(G)|`, pads `V(G)` with `c + 1` isolated vertices and sets target
  `k' = x.m + (c + 1)` so that `c + 1 ≤ k' ≤ n'`.
- When `|V(G)| < x.m`, outputs the fixed `(c + 1)`-point unit metric no-instance with target `c + 1`
  and bound `2c`. -/
def indepSetToDispersion (c : ℕ) (x : IndependentSetInstance) : MetricDispersionInstance :=
  let n := x.graph.distinctVertices.length
  if n < x.m then
    ⟨unitMetricMatrix (c + 1), c + 1, 2 * c⟩
  else
    let pad := if x.m < c + 1 then c + 1 else 0
    ⟨graphDispersionMatrix x.graph pad, x.m + pad, 2 * c⟩

private lemma tsp_dist_unitMetricMatrix {m i j : ℕ} (hi : i < m) (hj : j < m) :
    TSP.dist (unitMetricMatrix m) i j = if i = j then 0 else 1 := by
  simp [TSP.dist, unitMetricMatrix, List.getD_eq_getElem?_getD, hi, hj]

private lemma isMetricMatrix_unitMetricMatrix (m : ℕ) : IsMetricMatrix (unitMetricMatrix m) where
  symm i hi j hj := by
    simp only [unitMetricMatrix, List.length_map, List.length_range] at hi hj
    rw [tsp_dist_unitMetricMatrix hi hj, tsp_dist_unitMetricMatrix hj hi]
    split_ifs <;> omega
  triangle i hi j hj l hl := by
    simp only [unitMetricMatrix, List.length_map, List.length_range] at hi hj hl
    rw [tsp_dist_unitMetricMatrix hi hl, tsp_dist_unitMetricMatrix hi hj,
      tsp_dist_unitMetricMatrix hj hl]
    split_ifs <;> omega
  diag_zero i hi := by
    simp only [unitMetricMatrix, List.length_map, List.length_range] at hi
    rw [tsp_dist_unitMetricMatrix hi hi]
    simp
  pos_of_ne i hi j hj hne := by
    simp only [unitMetricMatrix, List.length_map, List.length_range] at hi hj
    rw [tsp_dist_unitMetricMatrix hi hj, ite_eq_right hne]
    omega

private lemma tsp_dist_graphDispersionMatrix (G : Graph) (pad i j : ℕ)
    (hi : i < G.distinctVertices.length + pad) (hj : j < G.distinctVertices.length + pad) :
    TSP.dist (graphDispersionMatrix G pad) i j =
      if i = j then 0
      else if decide (i < G.distinctVertices.length) && decide (j < G.distinctVertices.length) &&
          G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) then 1
      else 2 := by
  simp [TSP.dist, graphDispersionMatrix, List.getD_eq_getElem?_getD, hi, hj]
  simp only [List.getElem_range]

/-- `graphDispersionMatrix G pad` always satisfies `IsMetricMatrix` (`main.tex`:L217). -/
theorem isMetricMatrix_graphDispersionMatrix (G : Graph) (pad : ℕ) :
    IsMetricMatrix (graphDispersionMatrix G pad) where
  symm i hi j hj := by
    simp only [graphDispersionMatrix, List.length_map, List.length_range] at hi hj
    rw [tsp_dist_graphDispersionMatrix G pad i j hi hj,
      tsp_dist_graphDispersionMatrix G pad j i hj hi]
    have hadj : ∀ u v, G.adjBool u v = G.adjBool v u := fun u v ↦
      Bool.eq_iff_iff.mpr (by rw [Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff,
        SimpleGraph.adj_comm])
    by_cases hij : i = j
    · simp [hij]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [hadj (G.distinctVertices.getD j 0) (G.distinctVertices.getD i 0),
        Bool.and_comm (decide (j < G.distinctVertices.length))]
  triangle i hi j hj l hl := by
    simp only [graphDispersionMatrix, List.length_map, List.length_range] at hi hj hl
    rw [tsp_dist_graphDispersionMatrix G pad i l hi hl,
      tsp_dist_graphDispersionMatrix G pad i j hi hj,
      tsp_dist_graphDispersionMatrix G pad j l hj hl]
    by_cases hil : i = l
    · simp [hil]
    · by_cases hij : i = j
      · subst hij; simp [hil]
      · by_cases hjl : j = l
        · subst hjl; simp [hil]
        · simp only [hil, hij, hjl, ↓reduceIte]
          split_ifs <;> omega
  diag_zero i hi := by
    simp only [graphDispersionMatrix, List.length_map, List.length_range] at hi
    rw [tsp_dist_graphDispersionMatrix G pad i i hi hi]
    simp
  pos_of_ne i hi j hj hne := by
    simp only [graphDispersionMatrix, List.length_map, List.length_range] at hi hj
    rw [tsp_dist_graphDispersionMatrix G pad i j hi hj, ite_eq_right hne]
    split_ifs <;> omega

/-- Every instance produced by `indepSetToDispersion` carries a genuine metric matrix. -/
theorem isMetricMatrix_indepSetToDispersion (c : ℕ) (x : IndependentSetInstance) :
    IsMetricMatrix (indepSetToDispersion c x).dist := by
  dsimp only [indepSetToDispersion]
  by_cases hlt : x.graph.distinctVertices.length < x.m
  · rw [ite_eq_left hlt]
    exact isMetricMatrix_unitMetricMatrix (c + 1)
  · rw [ite_eq_right hlt]
    exact isMetricMatrix_graphDispersionMatrix x.graph _

/-- Parameter bound for the reduction: `(indepSetToDispersion c x).k ≤ x.m + (c + 1)`. -/
theorem indepSetToDispersion_k_le (c : ℕ) (x : IndependentSetInstance) :
    (indepSetToDispersion c x).k ≤ x.m + (c + 1) := by
  dsimp only [indepSetToDispersion]
  by_cases hlt : x.graph.distinctVertices.length < x.m
  · rw [ite_eq_left hlt]; dsimp only; omega
  · rw [ite_eq_right hlt]; dsimp only; split_ifs <;> omega

/-- Correctness of the graph-metric matrix with `pad` isolated vertices: for `c ≥ 1` and
`c + 1 ≤ m + pad`, `G` has an `m`-independent set iff `MetricMatrixPoint (graphDispersionMatrix G
pad)` has an `(m + pad)`-subset of dispersion cost `2c` (iff `≥ 2c`). -/
private theorem graphDispersionMatrix_mem_iff {c : ℕ} (hc : 1 ≤ c) (G : Graph) (pad m : ℕ)
    (hck : c + 1 ≤ m + pad) :
    (⟨G, m⟩ : IndependentSetInstance) ∈ IndependentSet ↔
      ∃ S : Finset (MetricMatrixPoint (graphDispersionMatrix G pad)
          (isMetricMatrix_graphDispersionMatrix G pad)),
        S.card = m + pad ∧ dispersionCost c S = 2 * (c : ℝ) := by
  classical
  set D := graphDispersionMatrix G pad
  set hD := isMetricMatrix_graphDispersionMatrix G pad
  have hDlen : D.length = G.distinctVertices.length + pad := by
    simp [D, graphDispersionMatrix]
  -- Define the simple graph `H` on `Fin D.length` whose first `n` vertices carry `G` and whose
  -- last `pad` vertices are isolated.
  let H : SimpleGraph (Fin D.length) :=
    SimpleGraph.fromRel fun i j ↦
      (i : ℕ) < G.distinctVertices.length ∧ (j : ℕ) < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)
  have hH_adj : ∀ i j : Fin D.length,
      H.Adj i j ↔
        (i : ℕ) < G.distinctVertices.length ∧ (j : ℕ) < G.distinctVertices.length ∧
          G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
    intro i j
    simp only [H, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h2, h1, (G.toSimpleGraph.adj_comm _ _).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun hij ↦ G.toSimpleGraph.ne_of_adj h3 (congrArg (fun t : Fin D.length ↦
        G.distinctVertices.getD t 0) hij), Or.inl ⟨h1, h2, h3⟩⟩
  -- Show `MetricMatrixPoint D hD` is isometric to `GraphMetric H`.
  let iso : MetricMatrixPoint D hD ≃ GraphMetric H :=
    { toFun := fun x ↦ ⟨x.idx⟩
      invFun := fun y ↦ ⟨y.vertex⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hiso_dist : ∀ x y : MetricMatrixPoint D hD, dist (iso x) (iso y) = dist x y := by
    intro x y
    rw [metricMatrixPoint_dist_eq]
    have hxi : (x.idx : ℕ) < G.distinctVertices.length + pad := hDlen ▸ x.idx.isLt
    have hyi : (y.idx : ℕ) < G.distinctVertices.length + pad := hDlen ▸ y.idx.isLt
    rw [tsp_dist_graphDispersionMatrix G pad x.idx y.idx hxi hyi]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hxy_val : (x.idx : ℕ) ≠ (y.idx : ℕ) :=
        fun h ↦ hxy (MetricMatrixPoint.ext (Fin.ext h))
      have hiso_ne : iso x ≠ iso y := fun h ↦ hxy (iso.injective h)
      simp only [hxy_val, ↓reduceIte]
      by_cases hadj : H.Adj x.idx y.idx
      · have h1 := (hH_adj x.idx y.idx).mp hadj
        have hbool : G.adjBool (G.distinctVertices.getD x.idx 0)
            (G.distinctVertices.getD y.idx 0) = true :=
          (Graph.adjBool_eq_true_iff G _ _).mpr h1.2.2
        rw [graphMetric_dist_eq_one hadj]
        simp only [h1.1, h1.2.1, decide_true, Bool.true_and, hbool, ↓reduceIte, Nat.cast_one]
      · rw [graphMetric_dist_eq_two hiso_ne hadj]
        have hfalse :
            (decide ((x.idx : ℕ) < G.distinctVertices.length) &&
              decide ((y.idx : ℕ) < G.distinctVertices.length) &&
              G.adjBool (G.distinctVertices.getD x.idx 0)
                (G.distinctVertices.getD y.idx 0)) = false := by
          rw [Bool.eq_false_iff]
          intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at ht
          exact hadj ((hH_adj x.idx y.idx).mpr ⟨ht.1.1, ht.1.2, ht.2⟩)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
  -- Transfer `dispersionCost` along the isometry `iso` on sets of cardinality `≥ c + 1`.
  have hiso_pointCost : ∀ (p : MetricMatrixPoint D hD) (S : Finset (MetricMatrixPoint D hD)),
      c + 1 ≤ S.card →
      pointDispersionCost c (iso p) (S.map iso.toEmbedding) = pointDispersionCost c p S := by
    intro p S hcard
    apply le_antisymm
    · obtain ⟨T, hTS, hpT, hTcard, hTeq⟩ :=
        exists_card_eq_pointDispersionCost (c := c) (p := p) hcard
      rw [hTeq]
      have hsum : ∑ q ∈ T.map iso.toEmbedding, dist (iso p) q = ∑ q ∈ T, dist p q := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun q _ ↦ hiso_dist p q
      rw [← hsum]
      refine pointDispersionCost_le_sum (Finset.map_subset_map.mpr hTS) ?_
        (by rw [Finset.card_map, hTcard])
      intro hmem
      obtain ⟨q, hqT, hqp⟩ := Finset.mem_map.mp hmem
      exact hpT (iso.injective hqp ▸ hqT)
    · have hcard' : c + 1 ≤ (S.map iso.toEmbedding).card := by rw [Finset.card_map]; exact hcard
      obtain ⟨T', hT'S, hpT', hT'card, hT'eq⟩ :=
        exists_card_eq_pointDispersionCost (c := c) (p := iso p) hcard'
      rw [hT'eq]
      let T := T'.map iso.symm.toEmbedding
      have hTS : T ⊆ S := by
        intro q hq
        obtain ⟨y, hyT', rfl⟩ := Finset.mem_map.mp hq
        obtain ⟨z, hzS, hz⟩ := Finset.mem_map.mp (hT'S hyT')
        have : iso.symm y = z := by rw [← hz]; exact iso.symm_apply_apply z
        rwa [Equiv.coe_toEmbedding, this]
      have hpT : p ∉ T := by
        intro hp
        obtain ⟨y, hyT', hyeq⟩ := Finset.mem_map.mp hp
        have : y = iso p := by
          have := congrArg iso hyeq
          simpa using this
        exact hpT' (this ▸ hyT')
      have hsum : ∑ q ∈ T, dist p q = ∑ y ∈ T', dist (iso p) y := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have h1 := hiso_dist p (iso.symm y)
        simpa using h1.symm
      rw [← hsum]
      exact pointDispersionCost_le_sum hTS hpT (by rw [Finset.card_map, hT'card])
  have hiso_cost : ∀ S : Finset (MetricMatrixPoint D hD),
      c + 1 ≤ S.card → dispersionCost c (S.map iso.toEmbedding) = dispersionCost c S := by
    intro S hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSne' : (S.map iso.toEmbedding).Nonempty := hSne.map
    apply le_antisymm
    · obtain ⟨p, hpS, hpeq⟩ := exists_mem_eq_dispersionCost (c := c) hSne
      rw [hpeq, ← hiso_pointCost p S hcard]
      exact dispersionCost_le_pointDispersionCost (Finset.mem_map_of_mem _ hpS)
    · refine le_dispersionCost hSne' fun y hy ↦ ?_
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_map.mp hy
      dsimp only [Equiv.coe_toEmbedding]
      rw [hiso_pointCost p S hcard]
      exact dispersionCost_le_pointDispersionCost hpS
  -- Reduce to `H` via `hasNIndepSet_iff_exists_dispersionCost_eq`.
  have hH_equiv :
      (∃ I : Finset (Fin D.length), H.IsNIndepSet (m + pad) I) ↔
        ∃ S : Finset (MetricMatrixPoint D hD),
          S.card = m + pad ∧ dispersionCost c S = 2 * (c : ℝ) := by
    rw [hasNIndepSet_iff_exists_dispersionCost_eq H hc hck]
    constructor
    · rintro ⟨S', hS'card, hS'cost⟩
      let S := S'.map iso.symm.toEmbedding
      have hScard : S.card = m + pad := by rw [Finset.card_map, hS'card]
      have hmap : S.map iso.toEmbedding = S' := by
        ext y; simp [S]
      exact ⟨S, hScard, by rw [← hiso_cost S (by omega), hmap, hS'cost]⟩
    · rintro ⟨S, hScard, hScost⟩
      exact ⟨S.map iso.toEmbedding, by rw [Finset.card_map, hScard],
        by rw [hiso_cost S (by omega), hScost]⟩
  rw [← hH_equiv, mem_IndependentSet_iff_mk]
  -- Now prove `G` has an `m`-independent set iff `H` (which is `G` plus `pad` isolated vertices)
  -- has an `(m + pad)`-independent set.
  set n := G.distinctVertices.length
  let pads : Finset (Fin D.length) := Finset.univ.filter fun i ↦ n ≤ (i : ℕ)
  have hpads_card : pads.card = pad := by
    have hbij : pads.card = (Finset.range pad).card := by
      refine Finset.card_bij (fun (i : Fin D.length) _ ↦ (i : ℕ) - n) ?_ ?_ ?_
      · intro i hi
        have hge : n ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
        have hlt : (i : ℕ) < n + pad := hDlen ▸ i.isLt
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : n ≤ (i₁ : ℕ) := (Finset.mem_filter.mp hi₁).2
        have h2 : n ≤ (i₂ : ℕ) := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro b hb
        have hblt : b < pad := Finset.mem_range.mp hb
        refine ⟨⟨n + b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        dsimp only; omega
    simpa only [Finset.card_range] using hbij
  constructor
  · rintro ⟨I, hIV, hIindep, hIcard⟩
    -- Map each `v ∈ I` to its unique index `G.distinctVertices.idxOf v` in `Fin D.length`, and
    -- union with the `pad` isolated vertices.
    have hI_dist : ∀ v ∈ I, v ∈ G.distinctVertices := fun v hv ↦
      Graph.mem_distinctVertices.mpr (hIV v hv)
    let toIdx : {v // v ∈ I} → Fin D.length := fun v ↦
      ⟨G.distinctVertices.idxOf v.1, by
        have hlt := List.idxOf_lt_length_iff.mpr (hI_dist v.1 v.2)
        omega⟩
    have htoIdx_inj : Function.Injective toIdx := by
      intro a b hab
      have h1 : G.distinctVertices.idxOf a.1 = G.distinctVertices.idxOf b.1 :=
        congrArg Fin.val hab
      exact Subtype.ext ((List.idxOf_inj (hI_dist a.1 a.2)).mp h1)
    let I_fin : Finset (Fin D.length) := I.attach.image toIdx
    have hI_fin_card : I_fin.card = m := by
      rw [Finset.card_image_of_injective _ htoIdx_inj, Finset.card_attach, hIcard]
    have hI_fin_lt : ∀ i ∈ I_fin, (i : ℕ) < n := by
      intro i hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
      exact List.idxOf_lt_length_iff.mpr (hI_dist v.1 v.2)
    have hdisj : Disjoint I_fin pads := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
      have hlt := hI_fin_lt i hi1
      have hge := (Finset.mem_filter.mp hi2).2
      omega
    refine ⟨I_fin ∪ pads, ?_, ?_⟩
    · intro i hi j hj hij hadj
      obtain ⟨hlti, hltj, hGadj⟩ := (hH_adj i j).mp hadj
      have hiI : i ∈ I_fin := (Finset.mem_union.mp hi).resolve_right fun h ↦ by
        have := (Finset.mem_filter.mp h).2; omega
      have hjI : j ∈ I_fin := (Finset.mem_union.mp hj).resolve_right fun h ↦ by
        have := (Finset.mem_filter.mp h).2; omega
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiI
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hjI
      have hgeta : G.distinctVertices.getD (toIdx a : ℕ) 0 = a.1 := by
        have hlt := List.idxOf_lt_length_iff.mpr (hI_dist a.1 a.2)
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
      have hgetb : G.distinctVertices.getD (toIdx b : ℕ) 0 = b.1 := by
        have hlt := List.idxOf_lt_length_iff.mpr (hI_dist b.1 b.2)
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
      rw [hgeta, hgetb] at hGadj
      exact hIindep a.2 b.2 (G.toSimpleGraph.ne_of_adj hGadj) hGadj
    · rw [Finset.card_union_of_disjoint hdisj, hI_fin_card, hpads_card]
  · rintro ⟨J, hJindep, hJcard⟩
    -- Intersect `J` with the non-padding vertices `{i | i < n}`; its size is at least `m`.
    let J₀ : Finset (Fin D.length) := J.filter fun i ↦ (i : ℕ) < n
    have hJ_split : J ⊆ J₀ ∪ pads := by
      intro i hi
      by_cases hlt : (i : ℕ) < n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hJ₀_ge : m ≤ J₀.card := by
      have hle := (Finset.card_le_card hJ_split).trans (Finset.card_union_le J₀ pads)
      omega
    obtain ⟨K, hKJ₀, hKcard⟩ := Finset.exists_subset_card_eq hJ₀_ge
    let fromIdx : Fin D.length → ℕ := fun i ↦ G.distinctVertices.getD i 0
    have hK_lt : ∀ i ∈ K, (i : ℕ) < n := fun i hi ↦ (Finset.mem_filter.mp (hKJ₀ hi)).2
    have hK_J : ∀ i ∈ K, i ∈ J := fun i hi ↦ (Finset.mem_filter.mp (hKJ₀ hi)).1
    have hinj : Set.InjOn fromIdx K := by
      intro i hi j hj heq
      have h1 := hK_lt i hi
      have h2 := hK_lt j hj
      dsimp only [fromIdx] at heq
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
      exact Fin.ext (G.nodup_distinctVertices.getElem_inj_iff.mp heq)
    refine ⟨K.image fromIdx, ?_, ?_, by rw [Finset.card_image_of_injOn hinj, hKcard]⟩
    · intro v hv
      obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp hv
      have h1 := hK_lt i hiK
      dsimp only [fromIdx]
      rw [List.getD_eq_getElem _ _ h1]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem h1)
    · intro u hu v hv huv hadj
      obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hjK, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h ↦ huv (congrArg fromIdx h)
      exact hJindep (hK_J i hiK) (hK_J j hjK) hij
        ((hH_adj i j).mpr ⟨hK_lt i hiK, hK_lt j hjK, hadj⟩)

/-- **Correctness of the reduction (`MetricDispersion`)**: for `1 ≤ c`,
`indepSetToDispersion c x ∈ MetricDispersion c ↔ x ∈ IndependentSet`. -/
theorem indepSetToDispersion_mem_iff {c : ℕ} (hc : 1 ≤ c) (x : IndependentSetInstance) :
    indepSetToDispersion c x ∈ MetricDispersion c ↔ x ∈ IndependentSet := by
  dsimp only [indepSetToDispersion]
  by_cases hlt : x.graph.distinctVertices.length < x.m
  · rw [ite_eq_left hlt]
    -- `n < x.m`: both sides are false.
    constructor
    · rintro ⟨hD, _, _, S, hScard, hcost⟩
      dsimp only at hScard hcost
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hpS⟩ := hne
      obtain ⟨T, hTS, hpT, hTcard, _⟩ :=
        exists_card_eq_pointDispersionCost (c := c) (p := p) (by omega : c + 1 ≤ S.card)
      have hsum : ∑ q ∈ T, dist p q ≤ (c : ℝ) := by
        calc ∑ q ∈ T, dist p q ≤ ∑ _q ∈ T, (1 : ℝ) := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              rw [metricMatrixPoint_dist_eq]
              have hpi : (p.idx : ℕ) < c + 1 := by
                simpa [unitMetricMatrix] using p.idx.isLt
              have hqi : (q.idx : ℕ) < c + 1 := by
                simpa [unitMetricMatrix] using q.idx.isLt
              rw [tsp_dist_unitMetricMatrix hpi hqi]
              split_ifs <;> norm_num
          _ = (c : ℝ) := by rw [Finset.sum_const, hTcard, nsmul_eq_mul, mul_one]
      have hle : (2 * c : ℝ) ≤ (c : ℝ) := by
        have h1 : ((2 * c : ℕ) : ℝ) ≤ dispersionCost c S := hcost
        have h2 := (dispersionCost_le_pointDispersionCost hpS).trans
          (pointDispersionCost_le_sum hTS hpT hTcard)
        push_cast at h1
        linarith
      have hcpos : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    · intro hmem
      have hle := Graph.le_card_of_mem_IndependentSet hmem
      rw [← Graph.length_distinctVertices] at hle
      omega
  · rw [ite_eq_right hlt]
    -- `x.m ≤ n`: apply `graphDispersionMatrix_mem_iff`.
    push Not at hlt
    set pad := if x.m < c + 1 then c + 1 else 0
    have hck : c + 1 ≤ x.m + pad := by dsimp only [pad]; split_ifs <;> omega
    have hkn : x.m + pad ≤ (graphDispersionMatrix x.graph pad).length := by
      simp only [graphDispersionMatrix, List.length_map, List.length_range]
      omega
    have hD := isMetricMatrix_graphDispersionMatrix x.graph pad
    have hkey := graphDispersionMatrix_mem_iff hc x.graph pad x.m hck
    constructor
    · rintro ⟨hD', _, _, S, hScard, hcost⟩
      dsimp only at hScard hcost
      have hDeq : hD' = hD := Subsingleton.elim _ _
      subst hDeq
      have hle2c : dispersionCost c S ≤ 2 * (c : ℝ) := by
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p, hpS⟩ := hne
        obtain ⟨T, hTS, hpT, hTcard, _⟩ :=
          exists_card_eq_pointDispersionCost (c := c) (p := p) (by omega : c + 1 ≤ S.card)
        calc dispersionCost c S ≤ pointDispersionCost c p S :=
              dispersionCost_le_pointDispersionCost hpS
          _ ≤ ∑ q ∈ T, dist p q := pointDispersionCost_le_sum hTS hpT hTcard
          _ ≤ ∑ _q ∈ T, (2 : ℝ) := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              rw [metricMatrixPoint_dist_eq]
              have hpi : (p.idx : ℕ) < x.graph.distinctVertices.length + pad := by
                simpa [graphDispersionMatrix] using p.idx.isLt
              have hqi : (q.idx : ℕ) < x.graph.distinctVertices.length + pad := by
                simpa [graphDispersionMatrix] using q.idx.isLt
              rw [tsp_dist_graphDispersionMatrix x.graph pad p.idx q.idx hpi hqi]
              split_ifs <;> norm_num
          _ = 2 * (c : ℝ) := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]; ring
      have hge2c : 2 * (c : ℝ) ≤ dispersionCost c S := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using hcost
      exact hkey.mpr ⟨S, hScard, le_antisymm hle2c hge2c⟩
    · intro hmem
      obtain ⟨S, hScard, hScost⟩ := hkey.mp hmem
      refine ⟨hD, hck, hkn, S, hScard, ?_⟩
      dsimp only
      rw [hScost]
      push_cast
      exact le_rfl

/-- **Correctness of the reduction (`MetricDispersionExact`)**: for `1 ≤ c`,
`indepSetToDispersion c x ∈ MetricDispersionExact c ↔ x ∈ IndependentSet`. -/
theorem indepSetToDispersion_mem_exact_iff {c : ℕ} (hc : 1 ≤ c) (x : IndependentSetInstance) :
    indepSetToDispersion c x ∈ MetricDispersionExact c ↔ x ∈ IndependentSet := by
  rw [← indepSetToDispersion_mem_iff hc x]
  constructor
  · rintro ⟨hD, hck, hkn, hbd, S, hScard, hEq⟩
    exact ⟨hD, hck, hkn, S, hScard, by rw [hbd, hEq]; push_cast; exact le_rfl⟩
  · intro hmem
    have hIS : x ∈ IndependentSet := (indepSetToDispersion_mem_iff hc x).mp hmem
    have hle := Graph.le_card_of_mem_IndependentSet hIS
    rw [← Graph.length_distinctVertices] at hle
    have hnotlt : ¬(x.graph.distinctVertices.length < x.m) := by omega
    unfold indepSetToDispersion at *
    rw [ite_eq_right hnotlt] at hmem ⊢
    set pad := if x.m < c + 1 then c + 1 else 0
    have hck : c + 1 ≤ x.m + pad := by dsimp only [pad]; split_ifs <;> omega
    have hkn : x.m + pad ≤ (graphDispersionMatrix x.graph pad).length := by
      simp only [graphDispersionMatrix, List.length_map, List.length_range]
      omega
    obtain ⟨S, hScard, hScost⟩ := (graphDispersionMatrix_mem_iff hc x.graph pad x.m hck).mp hIS
    exact ⟨isMetricMatrix_graphDispersionMatrix x.graph pad, hck, hkn, rfl, S, hScard, hScost⟩

/-- The reduction `indepSetToDispersion c` is `MultiTapeTM` polynomial-time computable
(`main.tex`:L213, L217). -/
@[fun_prop]
theorem computableInPolyTime_indepSetToDispersion (c : ℕ) :
    ComputableInPolyTime (indepSetToDispersion c)
      encIndependentSetInstance encMetricDispersion := by
  have hG : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph)
      encIndependentSetInstance encGraph := by fun_prop
  have hm : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.m)
      encIndependentSetInstance encNat := by fun_prop
  have hV : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary := (length_list _).comp hV
  have hpad : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ if x.m < c + 1 then c + 1 else 0)
      encIndependentSetInstance encUnary :=
    (binary_lt' hm (const (c + 1))).ite_decide (const (c + 1)) (const 0)
  have htot : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        x.graph.distinctVertices.length + if x.m < c + 1 then c + 1 else 0)
      encIndependentSetInstance encUnary := unary_add' hn hpad
  have hidxList : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        List.range (x.graph.distinctVertices.length + if x.m < c + 1 then c + 1 else 0))
      encIndependentSetInstance (encList encUnary) := range.comp htot
  have hentry : ComputableInPolyTime
      (fun r : (IndependentSetInstance × ℕ) × ℕ ↦
        if r.1.2 = r.2 then 0
        else if decide (r.1.2 < r.1.1.graph.distinctVertices.length) &&
            decide (r.2 < r.1.1.graph.distinctVertices.length) &&
            r.1.1.graph.adjBool (r.1.1.graph.distinctVertices.getD r.1.2 0)
              (r.1.1.graph.distinctVertices.getD r.2 0) then 1
        else 2)
      (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat := by
    have hX : ComputableInPolyTime (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.1.1)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary)
        encIndependentSetInstance := by fun_prop
    have hi : ComputableInPolyTime (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.1.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encUnary := by fun_prop
    have hj : ComputableInPolyTime (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encUnary := by fun_prop
    have hVr : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.1.1.graph.distinctVertices)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) (encList encNat) :=
      hV.comp hX
    have hnr : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.1.1.graph.distinctVertices.length)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encUnary :=
      hn.comp hX
    have hvi : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.1.1.graph.distinctVertices.getD r.1.2 0)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      listGetDWithInput hVr hi 0
    have hvj : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.1.1.graph.distinctVertices.getD r.2 0)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      listGetDWithInput hVr hj 0
    have hadj : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦
          r.1.1.graph.adjBool (r.1.1.graph.distinctVertices.getD r.1.2 0)
            (r.1.1.graph.distinctVertices.getD r.2 0))
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encBool :=
      Graph.computableInPolyTime_adjBool_comp (hG.comp hX) hvi hvj
    have hcond : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦
          decide (r.1.2 < r.1.1.graph.distinctVertices.length) &&
            decide (r.2 < r.1.1.graph.distinctVertices.length) &&
            r.1.1.graph.adjBool (r.1.1.graph.distinctVertices.getD r.1.2 0)
              (r.1.1.graph.distinctVertices.getD r.2 0))
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encBool :=
      bool_and' (bool_and' (unary_lt' hi hnr) (unary_lt' hj hnr)) hadj
    exact (unary_eq' hi hj).ite_decide (const 0) (hcond.ite (const 1) (const 2))
  have hrow : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦
        (List.range (p.1.graph.distinctVertices.length + if p.1.m < c + 1 then c + 1 else 0)).map
          fun j ↦
            if p.2 = j then 0
            else if decide (p.2 < p.1.graph.distinctVertices.length) &&
                decide (j < p.1.graph.distinctVertices.length) &&
                p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                  (p.1.graph.distinctVertices.getD j 0) then 1
            else 2)
      (encPair encIndependentSetInstance encUnary) (encList encNat) :=
    mapWithInput (hidxList.comp (fst _ _)) hentry
  have hmat : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        graphDispersionMatrix x.graph (if x.m < c + 1 then c + 1 else 0))
      encIndependentSetInstance (encList (encList encNat)) :=
    mapWithInput hidxList hrow
  have hk' : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ x.m + if x.m < c + 1 then c + 1 else 0)
      encIndependentSetInstance encNat :=
    binary_add' hm (unary_to_binary.comp hpad)
  have hmain : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (⟨graphDispersionMatrix x.graph (if x.m < c + 1 then c + 1 else 0),
          x.m + if x.m < c + 1 then c + 1 else 0, 2 * c⟩ : MetricDispersionInstance))
      encIndependentSetInstance encMetricDispersion :=
    computableInPolyTime_metricDispersion_mk hmat hk' (const (2 * c))
  unfold indepSetToDispersion
  exact (binary_lt' (unary_to_binary.comp hn) hm).ite_decide
    (const (⟨unitMetricMatrix (c + 1), c + 1, 2 * c⟩ : MetricDispersionInstance)) hmain

/-- `IndependentSet` fpt-reduces to `MetricDispersion c` (`main.tex`:L213–L232). -/
theorem fptReducible_independentSet_metricDispersion (c : ℕ) (hc : 1 ≤ c) :
    FPTReducible encIndependentSetInstance encMetricDispersion (·.m) (·.k)
      IndependentSet (MetricDispersion c) :=
  FPTReducible.of_computableInPolyTime
    (f := indepSetToDispersion c) (h := fun k ↦ k + (c + 1))
    (computableInPolyTime_indepSetToDispersion c)
    (indepSetToDispersion_k_le c)
    fun x ↦ (indepSetToDispersion_mem_iff hc x).symm

/-- `IndependentSet` fpt-reduces to `MetricDispersionExact c` (`main.tex`:L206, L213–L232). -/
theorem fptReducible_independentSet_metricDispersionExact (c : ℕ) (hc : 1 ≤ c) :
    FPTReducible encIndependentSetInstance encMetricDispersion (·.m) (·.k)
      IndependentSet (MetricDispersionExact c) :=
  FPTReducible.of_computableInPolyTime
    (f := indepSetToDispersion c) (h := fun k ↦ k + (c + 1))
    (computableInPolyTime_indepSetToDispersion c)
    (indepSetToDispersion_k_le c)
    fun x ↦ (indepSetToDispersion_mem_exact_iff hc x).symm

/-- **Theorem 4.1 (`main.tex`:L208–L232)**: for every fixed `c ≥ 1`, the $c$-dispersion problem in
a metric space (`MetricDispersion c`) is $W[1]$-hard parameterized by `k`. -/
theorem metricDispersion_w1Hard (c : ℕ) (hc : 1 ≤ c) :
    WHard 1 encMetricDispersion (·.k) (MetricDispersion c) :=
  IndependentSet_wHard.trans (fptReducible_independentSet_metricDispersion c hc)

/-- **Theorem 4.1 (exact bound-$2c$ version, `main.tex`:L206–L232)**: for every fixed `c ≥ 1`,
`MetricDispersionExact c` is $W[1]$-hard parameterized by `k`. -/
theorem metricDispersionExact_w1Hard (c : ℕ) (hc : 1 ≤ c) :
    WHard 1 encMetricDispersion (·.k) (MetricDispersionExact c) :=
  IndependentSet_wHard.trans (fptReducible_independentSet_metricDispersionExact c hc)

/-- Consequence of $W[1]$-hardness: if `MetricDispersion c` is fixed-parameter tractable in `k`,
then `W[1] ⊆ FPT` (for every encoding and parameter). -/
theorem W_one_subset_FPT_of_metricDispersion_mem_FPT {c : ℕ} (hc : 1 ≤ c)
    (hFPT : MetricDispersion c ∈ FPT encMetricDispersion (·.k))
    {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ) :
    W 1 encA κA ⊆ FPT encA κA :=
  (metricDispersion_w1Hard c hc).subset_FPT hFPT

/-! ### Non-Vacuity Witness for Section 4 -/

/-- Unconditional non-degenerate intended-domain witness for Section 4: on the 5-vertex path graph
`P_5` (`0-1-2-3-4`), with `c = 2` and `k = 3`, `{0, 2, 4}` is an independent set of size `3`, so
the reduced metric instance belongs to both `MetricDispersion 2` and `MetricDispersionExact 2`
with genuine `IsMetricMatrix`. -/
theorem section4_nonvacuity_witness :
    let G : Graph := ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 3), (3, 4)]⟩
    let x : IndependentSetInstance := ⟨G, 3⟩
    x ∈ IndependentSet ∧
      IsMetricMatrix (indepSetToDispersion 2 x).dist ∧
      indepSetToDispersion 2 x ∈ MetricDispersion 2 ∧
      indepSetToDispersion 2 x ∈ MetricDispersionExact 2 := by
  intro G x
  have hIS : x ∈ IndependentSet := by
    rw [mem_IndependentSet_iff_mk]
    refine ⟨{0, 2, 4}, ?_, ?_, by decide⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [G]
    · intro u hu v hv huv hadj
      rw [Graph.toSimpleGraph_adj] at hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [G] at hadj huv
  exact ⟨hIS, isMetricMatrix_indepSetToDispersion 2 x,
    (indepSetToDispersion_mem_iff (by omega) x).mpr hIS,
    (indepSetToDispersion_mem_exact_iff (by omega) x).mpr hIS⟩

end Papers.arxiv_2105_09313
