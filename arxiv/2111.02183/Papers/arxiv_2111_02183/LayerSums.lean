module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rafael M. Antalan, Jerwin G. De Leon,
   Regine P. Dominguez, "On $k$-dprime Divisor Function Graph", arXiv:2111.02183,
   https://arxiv.org/abs/2111.02183. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Distance
public import Papers.arxiv_2111_02183.EdgesAndDistances

/-!
# $k$-dprime Divisor Function Graphs: $R$-Indices and Master Layer-Sum Reductions

This module formalizes (under standard Lean axioms) the sum, multiplication, and $R$-degrees
$S_v$, $M_v$, $r(v)$, the first, second, and third $R$-indices $R^1(G)$, $R^2(G)$, $R^3(G)$,
and the master vertex and edge $\omega$-layer reduction formulas on the $k$-dprime divisor
function graph $G_{D(n)}$ (denoted $\Gamma_k$), following compiled `CLSUResearch.tex`
(`arXiv:2111.02183v2`) Section 4 (lines 574–914).

## Main declarations

- `Papers.arxiv_2111_02183.sumDegreeComplement`,
  `Papers.arxiv_2111_02183.mulDegreeComplement`,
  `Papers.arxiv_2111_02183.rDegree`: vertex sum degree $S_v$, multiplication degree $M_v$,
  and $R$-degree $r(v) = S_v + M_v$, together with isomorphism invariance and
  `mulDegreeComplement_eq_prod_erase`.
- `Papers.arxiv_2111_02183.firstRIndex`,
  `Papers.arxiv_2111_02183.secondRIndex`,
  `Papers.arxiv_2111_02183.thirdRIndex`: the first, second, and third $R$-indices $R^1(G)$,
  $R^2(G)$, $R^3(G)$, with `edgeWeightSum` bridges and the dart-sum identity
  `thirdRIndex_eq_sum_degree_mul`.
- `Papers.arxiv_2111_02183.sum_omega_divisorFunctionGraph`,
  `Papers.arxiv_2111_02183.prod_omega_divisorFunctionGraph`,
  `Papers.arxiv_2111_02183.sum_edgeFinset_omega_divisorFunctionGraph`: master vertex-sum,
  vertex-product, and edge-sum $\omega$-layer reduction identities on $\Gamma_k$ (plus `ℕ` and
  `ℝ` specializations).
- `Papers.arxiv_2111_02183.layerDegree`,
  `Papers.arxiv_2111_02183.layerTransmission`,
  `Papers.arxiv_2111_02183.layerSumDegree`,
  `Papers.arxiv_2111_02183.layerProdDegree`,
  `Papers.arxiv_2111_02183.layerRDegree`: closed-form $\omega$-layer functions on $\Gamma_k$.
- Layer-sum and closed-form reductions on $\Gamma_k$ for all Section 4 topological indices:
  `firstZagrebIndex_divisorFunctionGraph_eq_layerSum`,
  `secondZagrebIndex_divisorFunctionGraph_eq_layerSum`,
  `harmonicIndex_divisorFunctionGraph_eq_layerSum`,
  `randicIndex_divisorFunctionGraph_eq_layerSum`,
  `balabanIndex_divisorFunctionGraph_eq_layerSum`,
  `mostarIndex_divisorFunctionGraph_eq_layerSum`,
  `firstRIndex_divisorFunctionGraph_eq_layerSum`,
  `secondRIndex_divisorFunctionGraph_eq_layerSum`,
  `thirdRIndex_divisorFunctionGraph_eq_layerSum`,
  `degreeDistanceIndex_divisorFunctionGraph_eq`, and
  `gutmanIndex_divisorFunctionGraph_eq`.

## Source correspondence

Corresponds to compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`), Section 4 (lines 574–914):
- Index display definitions (lines 578–616) and Definition (lines 666–677):
  `sumDegreeComplement`, `mulDegreeComplement`, `rDegree`, `firstRIndex`, `secondRIndex`,
  `thirdRIndex`.
- Layer-grouped evaluation methodology in the proofs of the $\Gamma_3, \Gamma_4, \Gamma_5$
  theorems (lines 679–914): `sum_omega_divisorFunctionGraph`, `prod_omega_divisorFunctionGraph`,
  `sum_edgeFinset_omega_divisorFunctionGraph`, `layerDegree`, `layerTransmission`,
  `layerSumDegree`, `layerProdDegree`, `layerRDegree`, and the topological index reduction
  theorems.

## Formalization Notes

- **Typo in Definition of $R^3(G)$ (`CLSUResearch.tex` line 676)**: Line 676 writes
  "Finally, the first $R$ index of $G$ is ${R^3}(G)=\sum_{uv\in E(G)}[r(u)+r(v)]$", repeating
  "first" instead of "third" (whereas line 611 correctly labels $R^3(G)$ as "Third R-index").
  Formalized as `thirdRIndex`.
-/

public section

namespace Papers.arxiv_2111_02183

open Finset
open scoped ArithmeticFunction.omega Finset

/-! ### 1. $R$-Degrees and $R$-Indices on Finite Simple Graphs -/

section RIndices

variable {V W : Type*}

/-- The **sum degree** $S_v = \left(\sum_{u \in V(G)} \deg_G(u)\right) - \deg_G(v)$ of a vertex
`v` in a finite simple graph `G`. -/
def sumDegreeComplement (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  (∑ u : V, G.degree u) - G.degree v

/-- Definitional unfolding of `sumDegreeComplement`. -/
theorem sumDegreeComplement_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    sumDegreeComplement G v = (∑ u : V, G.degree u) - G.degree v := by
  rfl

/-- Simp unfolding of `sumDegreeComplement`. -/
@[simp, grind =]
theorem sumDegreeComplement_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    sumDegreeComplement G v = (∑ u : V, G.degree u) - G.degree v := by
  rfl

/-- Graph isomorphisms preserve `sumDegreeComplement`. -/
theorem Iso.sumDegreeComplement_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    sumDegreeComplement H (e v) = sumDegreeComplement G v := by
  rw [sumDegreeComplement_def, sumDegreeComplement_def, e.degree_eq v]
  congr 1
  exact Fintype.sum_equiv e.symm.toEquiv (fun w ↦ H.degree w) (fun u ↦ G.degree u) fun w ↦ by
    have hdeg := e.degree_eq (e.symm w)
    rwa [e.apply_symm_apply] at hdeg

/-- The **multiplication degree** $M_v = \left(\prod_{u \in V(G)} \deg_G(u)\right) / \deg_G(v)$
of a vertex `v` in a finite simple graph `G` (using `ℕ` division, which agrees with the product
over `u ≠ v` whenever `0 < G.degree v`). -/
def mulDegreeComplement (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  (∏ u : V, G.degree u) / G.degree v

/-- Definitional unfolding of `mulDegreeComplement`. -/
theorem mulDegreeComplement_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    mulDegreeComplement G v = (∏ u : V, G.degree u) / G.degree v := by
  rfl

/-- Simp unfolding of `mulDegreeComplement`. -/
@[simp, grind =]
theorem mulDegreeComplement_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    mulDegreeComplement G v = (∏ u : V, G.degree u) / G.degree v := by
  rfl

/-- When `0 < G.degree v`, `mulDegreeComplement G v` equals the product of `G.degree u` over all
other vertices `u ∈ Finset.univ.erase v`. -/
theorem mulDegreeComplement_eq_prod_erase (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v : V} (hv : 0 < G.degree v) :
    mulDegreeComplement G v = ∏ u ∈ Finset.univ.erase v, G.degree u := by
  rw [mulDegreeComplement_def,
    ← Finset.mul_prod_erase Finset.univ (fun u ↦ G.degree u) (Finset.mem_univ v),
    Nat.mul_div_right _ hv]

/-- Graph isomorphisms preserve `mulDegreeComplement`. -/
theorem Iso.mulDegreeComplement_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    mulDegreeComplement H (e v) = mulDegreeComplement G v := by
  rw [mulDegreeComplement_def, mulDegreeComplement_def, e.degree_eq v]
  congr 1
  exact Fintype.prod_equiv e.symm.toEquiv (fun w ↦ H.degree w) (fun u ↦ G.degree u) fun w ↦ by
    have hdeg := e.degree_eq (e.symm w)
    rwa [e.apply_symm_apply] at hdeg

/-- The **$R$-degree** $r(v) = S_v + M_v$ of a vertex `v` in a finite simple graph `G`. -/
def rDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  sumDegreeComplement G v + mulDegreeComplement G v

/-- Definitional unfolding of `rDegree`. -/
theorem rDegree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    rDegree G v = sumDegreeComplement G v + mulDegreeComplement G v := by
  rfl

/-- Simp unfolding of `rDegree`. -/
@[simp, grind =]
theorem rDegree_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    rDegree G v = sumDegreeComplement G v + mulDegreeComplement G v := by
  rfl

/-- Graph isomorphisms preserve `rDegree`. -/
theorem Iso.rDegree_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    rDegree H (e v) = rDegree G v := by
  rw [rDegree_def, rDegree_def, Iso.sumDegreeComplement_eq e v, Iso.mulDegreeComplement_eq e v]

/-- The **first $R$-index** $R^1(G) = \sum_{v \in V(G)} r(v)^2$ of a finite simple graph `G`. -/
def firstRIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, (rDegree G v) ^ 2

/-- Definitional unfolding of `firstRIndex`. -/
theorem firstRIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    firstRIndex G = ∑ v : V, (rDegree G v) ^ 2 := by
  rfl

/-- Simp unfolding of `firstRIndex`. -/
@[simp, grind =]
theorem firstRIndex_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    firstRIndex G = ∑ v : V, (rDegree G v) ^ 2 := by
  rfl

/-- Graph isomorphisms preserve `firstRIndex`. -/
theorem Iso.firstRIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    firstRIndex G = firstRIndex H := by
  rw [firstRIndex_def, firstRIndex_def]
  exact Fintype.sum_equiv e.toEquiv (fun v ↦ (rDegree G v) ^ 2) (fun w ↦ (rDegree H w) ^ 2)
    fun v ↦ by rw [← Iso.rDegree_eq e v]; rfl

/-- The **second $R$-index** $R^2(G) = \sum_{uv \in E(G)} r(u)\,r(v)$ of a finite simple graph
`G`. -/
def secondRIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ rDegree G u * rDegree G v, fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional unfolding of `secondRIndex`. -/
theorem secondRIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    secondRIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ rDegree G u * rDegree G v, fun _ _ ↦ mul_comm _ _⟩ e := by
  rfl

/-- Simp unfolding of `secondRIndex`. -/
@[simp, grind =]
theorem secondRIndex_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    secondRIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ rDegree G u * rDegree G v, fun _ _ ↦ mul_comm _ _⟩ e := by
  rfl

/-- Real cast of `secondRIndex` as a `SimpleGraph.edgeWeightSum`. -/
theorem cast_secondRIndex_eq_edgeWeightSum (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    (secondRIndex G : ℝ) =
      G.edgeWeightSum (fun u v ↦ (rDegree G u : ℝ) * (rDegree G v : ℝ))
        (fun _ _ ↦ mul_comm _ _) := by
  rw [secondRIndex_def, SimpleGraph.edgeWeightSum_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp [Nat.cast_mul]

/-- Graph isomorphisms preserve `secondRIndex`. -/
theorem Iso.secondRIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    secondRIndex G = secondRIndex H := by
  rw [secondRIndex_def, secondRIndex_def]
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with
      | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by
      induction a using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk, Sym2.lift_mk]
        rw [Iso.rDegree_eq e u, Iso.rDegree_eq e v])

/-- The **third $R$-index** $R^3(G) = \sum_{uv \in E(G)} (r(u) + r(v))$ of a finite simple graph
`G`. -/
def thirdRIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ rDegree G u + rDegree G v, fun _ _ ↦ add_comm _ _⟩ e

/-- Definitional unfolding of `thirdRIndex`. -/
theorem thirdRIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    thirdRIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ rDegree G u + rDegree G v, fun _ _ ↦ add_comm _ _⟩ e := by
  rfl

/-- Simp unfolding of `thirdRIndex`. -/
@[simp, grind =]
theorem thirdRIndex_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    thirdRIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ rDegree G u + rDegree G v, fun _ _ ↦ add_comm _ _⟩ e := by
  rfl

/-- Real cast of `thirdRIndex` as a `SimpleGraph.edgeWeightSum`. -/
theorem cast_thirdRIndex_eq_edgeWeightSum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (thirdRIndex G : ℝ) =
      G.edgeWeightSum (fun u v ↦ (rDegree G u : ℝ) + (rDegree G v : ℝ))
        (fun _ _ ↦ add_comm _ _) := by
  rw [thirdRIndex_def, SimpleGraph.edgeWeightSum_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp [Nat.cast_add]

/-- Dart-sum vertex-moment identity $R^3(G) = \sum_{u \in V(G)} \deg_G(u)\,r(u)$. -/
theorem thirdRIndex_eq_sum_degree_mul (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    thirdRIndex G = ∑ u : V, G.degree u * rDegree G u := by
  apply Nat.cast_injective (R := ℝ)
  rw [cast_thirdRIndex_eq_edgeWeightSum,
    G.edgeWeightSum_add_eq_sum_degree_mul (fun u ↦ (rDegree G u : ℝ)), Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (Nat.cast_mul _ _).symm

/-- Graph isomorphisms preserve `thirdRIndex`. -/
theorem Iso.thirdRIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    thirdRIndex G = thirdRIndex H := by
  rw [thirdRIndex_eq_sum_degree_mul, thirdRIndex_eq_sum_degree_mul]
  exact Fintype.sum_equiv e.toEquiv (fun u ↦ G.degree u * rDegree G u)
    (fun w ↦ H.degree w * rDegree H w) fun u ↦ by
      simp only [RelIso.coe_fn_toEquiv]
      rw [e.degree_eq u, Iso.rDegree_eq e u]

end RIndices

/-! ### 2. Master Layer-Sum and Layer-Product Theorems on $\Gamma_k$ -/

section MasterLayerSums

private lemma omega_le_of_isKDPrime {k n : ℕ} (h : IsKDPrime k n) (u : ↥n.divisors) :
    ω u.1 ≤ k := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← h.card_primeFactors_eq]
  exact Finset.card_le_card (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors u.2) h.ne_zero)

private lemma omega_lt_of_ne_of_dvd {k n : ℕ} (h : IsKDPrime k n) {u v : ↥n.divisors}
    (hne : u ≠ v) (huv : u.1 ∣ v.1) : ω u.1 < ω v.1 := by
  have hsub : u.1.primeFactors ⊆ v.1.primeFactors :=
    (dvd_iff_primeFactors_subset_of_squarefree h.ne_zero h.squarefree u.2 v.2).mp huv
  have hssub : u.1.primeFactors ⊂ v.1.primeFactors :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hne <| Subtype.ext <|
      Nat.dvd_antisymm huv <|
        (dvd_iff_primeFactors_subset_of_squarefree h.ne_zero h.squarefree v.2 u.2).mpr
          heq.symm.le⟩
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact Finset.card_lt_card hssub

/-- **Master vertex layer-sum theorem on $\Gamma_k$**: for any $k$-dprime integer $n$ and any
function `f : ℕ → M` into an additive commutative monoid, summing `f (ω u)` over all vertices of
$\Gamma_k$ collapses to $\sum_{j=0}^k \binom{k}{j} \cdot f(j)$. -/
theorem sum_omega_divisorFunctionGraph {M : Type*} [AddCommMonoid M] {k n : ℕ}
    (h : IsKDPrime k n) (f : ℕ → M) :
    ∑ u : ↥n.divisors, f (ω u.1) = ∑ j ∈ Finset.range (k + 1), k.choose j • f j := by
  have hmaps : ∀ u ∈ (Finset.univ : Finset ↥n.divisors), ω u.1 ∈ Finset.range (k + 1) :=
    fun u _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (omega_le_of_isKDPrime h u))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f j) (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
    Finset.sum_const, card_divisors_cardDistinctFactors_eq_choose h j]

/-- `ℕ`-valued specialization of `sum_omega_divisorFunctionGraph`. -/
theorem sum_omega_divisorFunctionGraph_nat {k n : ℕ} (h : IsKDPrime k n) (f : ℕ → ℕ) :
    ∑ u : ↥n.divisors, f (ω u.1) = ∑ j ∈ Finset.range (k + 1), k.choose j * f j := by
  simpa [smul_eq_mul] using sum_omega_divisorFunctionGraph h f

/-- `ℝ`-valued specialization of `sum_omega_divisorFunctionGraph`. -/
theorem sum_omega_divisorFunctionGraph_real {k n : ℕ} (h : IsKDPrime k n) (f : ℕ → ℝ) :
    ∑ u : ↥n.divisors, f (ω u.1) = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * f j := by
  simpa [nsmul_eq_mul] using sum_omega_divisorFunctionGraph h f

/-- **Master vertex layer-product theorem on $\Gamma_k$**: for any $k$-dprime integer $n$ and any
function `f : ℕ → M` into a commutative monoid, taking the product of `f (ω u)` over all vertices
of $\Gamma_k$ collapses to $\prod_{j=0}^k f(j)^{\binom{k}{j}}$. -/
theorem prod_omega_divisorFunctionGraph {M : Type*} [CommMonoid M] {k n : ℕ}
    (h : IsKDPrime k n) (f : ℕ → M) :
    ∏ u : ↥n.divisors, f (ω u.1) = ∏ j ∈ Finset.range (k + 1), (f j) ^ (k.choose j) := by
  have hmaps : ∀ u ∈ (Finset.univ : Finset ↥n.divisors), ω u.1 ∈ Finset.range (k + 1) :=
    fun u _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (omega_le_of_isKDPrime h u))
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_congr rfl (g := fun _ ↦ f j) (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
    Finset.prod_const, card_divisors_cardDistinctFactors_eq_choose h j]

private def orderedEdgeFinset (n : ℕ) : Finset (↥n.divisors × ↥n.divisors) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ p.1.1 ∣ p.2.1

private lemma mem_orderedEdgeFinset {n : ℕ} {p : ↥n.divisors × ↥n.divisors} :
    p ∈ orderedEdgeFinset n ↔ p.1 ≠ p.2 ∧ p.1.1 ∣ p.2.1 := by
  simp [orderedEdgeFinset]

/-- **Master edge layer-sum theorem on $\Gamma_k$**: for any $k$-dprime integer $n$ and any
symmetric weight `w : ℕ → ℕ → M` into an additive commutative monoid, summing `w (ω u) (ω v)`
over all edges $uv \in E(\Gamma_k)$ collapses to the double binomial layer sum
$\sum_{i=0}^k \sum_{j=i+1}^k \binom{k}{i}\binom{k-i}{j-i} \cdot w(i, j)$. -/
theorem sum_edgeFinset_omega_divisorFunctionGraph {M : Type*} [AddCommMonoid M] {k n : ℕ}
    (h : IsKDPrime k n) (w : ℕ → ℕ → M) (hw : ∀ i j, w i j = w j i) :
    ∑ e ∈ (divisorFunctionGraph n).edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (ω u.1) (ω v.1), fun _ _ ↦ hw _ _⟩ e =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k, (k.choose i * (k - i).choose (j - i)) • w i j := by
  have hbij :
      ∑ e ∈ (divisorFunctionGraph n).edgeFinset,
          Sym2.lift ⟨fun u v ↦ w (ω u.1) (ω v.1), fun _ _ ↦ hw _ _⟩ e =
        ∑ p ∈ orderedEdgeFinset n, w (ω p.1.1) (ω p.2.1) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_orderedEdgeFinset.mp hp with ⟨hne, hdvd⟩
      exact (divisorFunctionGraph n).mem_edgeFinset.mpr
        ((divisorFunctionGraph_adj n p.1 p.2).mpr ⟨hne, Or.inl hdvd⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases mem_orderedEdgeFinset.mp hp₁ with ⟨hne₁, hdvd₁⟩
      rcases mem_orderedEdgeFinset.mp hp₂ with ⟨_, hdvd₂⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hdvd₂' : p₁.2.1 ∣ p₁.1.1 := by rwa [h2, h1]
        exact hne₁ (Subtype.ext (Nat.dvd_antisymm hdvd₁ hdvd₂'))
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rcases (divisorFunctionGraph_adj n u v).mp
            ((divisorFunctionGraph n).mem_edgeFinset.mp he) with ⟨hne, huv | hvu⟩
        · exact ⟨(u, v), mem_orderedEdgeFinset.mpr ⟨hne, huv⟩, rfl⟩
        · exact ⟨(v, u), mem_orderedEdgeFinset.mpr ⟨hne.symm, hvu⟩, Sym2.eq_swap⟩
    · intro _ _
      rfl
  rw [hbij]
  have hfst :
      ∑ p ∈ orderedEdgeFinset n, w (ω p.1.1) (ω p.2.1) =
        ∑ u : ↥n.divisors,
          ∑ v ∈ (Finset.univ : Finset ↥n.divisors).filter (fun v ↦ u ≠ v ∧ u.1 ∣ v.1),
            w (ω u.1) (ω v.1) := by
    rw [orderedEdgeFinset, Finset.sum_filter,
      Fintype.sum_prod_type (fun a : ↥n.divisors × ↥n.divisors ↦
        if a.1 ≠ a.2 ∧ a.1.1 ∣ a.2.1 then w (ω a.1.1) (ω a.2.1) else 0)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
  rw [hfst]
  have hinner : ∀ u : ↥n.divisors,
      ∑ v ∈ (Finset.univ : Finset ↥n.divisors).filter (fun v ↦ u ≠ v ∧ u.1 ∣ v.1),
          w (ω u.1) (ω v.1) =
        ∑ j ∈ Finset.Ioc (ω u.1) k, (k - ω u.1).choose (j - ω u.1) • w (ω u.1) j := by
    intro u
    let S := (Finset.univ : Finset ↥n.divisors).filter fun v ↦ u ≠ v ∧ u.1 ∣ v.1
    have hmaps : ∀ v ∈ S, ω v.1 ∈ Finset.Ioc (ω u.1) k := fun v hv ↦ by
      rcases (Finset.mem_filter.mp hv).2 with ⟨hne, hdvd⟩
      exact Finset.mem_Ioc.mpr ⟨omega_lt_of_ne_of_dvd h hne hdvd, omega_le_of_isKDPrime h v⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_gt : ω u.1 < j := (Finset.mem_Ioc.mp hj).1
    have hcard_fib :
        #(S.filter fun v ↦ ω v.1 = j) = (k - ω u.1).choose (j - ω u.1) := by
      rw [← card_divisors_dvd_by_and_cardDistinctFactors h u (j - ω u.1)]
      congr 1
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hdvd⟩, hω⟩
        exact ⟨hdvd, by omega⟩
      · rintro ⟨hdvd, hω⟩
        refine ⟨⟨?_, hdvd⟩, by omega⟩
        intro heq
        rw [heq] at hj_gt
        omega
    rw [Finset.sum_congr rfl (g := fun _ ↦ w (ω u.1) j)
        (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]),
      Finset.sum_const, hcard_fib]
  simp_rw [hinner]
  rw [sum_omega_divisorFunctionGraph h
    (fun i ↦ ∑ j ∈ Finset.Ioc i k, (k - i).choose (j - i) • w i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul]

/-- `ℕ`-valued specialization of `sum_edgeFinset_omega_divisorFunctionGraph`. -/
theorem sum_edgeFinset_omega_divisorFunctionGraph_nat {k n : ℕ} (h : IsKDPrime k n)
    (w : ℕ → ℕ → ℕ) (hw : ∀ i j, w i j = w j i) :
    ∑ e ∈ (divisorFunctionGraph n).edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (ω u.1) (ω v.1), fun _ _ ↦ hw _ _⟩ e =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k, (k.choose i * (k - i).choose (j - i)) * w i j := by
  simpa [smul_eq_mul] using sum_edgeFinset_omega_divisorFunctionGraph h w hw

/-- `ℝ`-valued specialization of `sum_edgeFinset_omega_divisorFunctionGraph`. -/
theorem sum_edgeFinset_omega_divisorFunctionGraph_real {k n : ℕ} (h : IsKDPrime k n)
    (w : ℕ → ℕ → ℝ) (hw : ∀ i j, w i j = w j i) :
    ∑ e ∈ (divisorFunctionGraph n).edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (ω u.1) (ω v.1), fun _ _ ↦ hw _ _⟩ e =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k,
          ((k.choose i * (k - i).choose (j - i) : ℕ) : ℝ) * w i j := by
  simpa [nsmul_eq_mul] using sum_edgeFinset_omega_divisorFunctionGraph h w hw

end MasterLayerSums

/-! ### 3. Closed-Form Layer Functions and Index Reductions on $\Gamma_k$ -/

section LayerFunctionsAndReductions

/-- Closed-form vertex degree $d_{k,j} = 2^j + 2^{k-j} - 2$ at $\omega$-layer `j` in $\Gamma_k$.
-/
def layerDegree (k j : ℕ) : ℕ :=
  2 ^ j + 2 ^ (k - j) - 2

/-- Definitional unfolding of `layerDegree`. -/
theorem layerDegree_def (k j : ℕ) :
    layerDegree k j = 2 ^ j + 2 ^ (k - j) - 2 := by
  rfl

/-- Simp unfolding of `layerDegree`. -/
@[simp, grind =]
theorem layerDegree_apply (k j : ℕ) :
    layerDegree k j = 2 ^ j + 2 ^ (k - j) - 2 := by
  rfl

/-- Every vertex `u` of $\Gamma_k$ has degree `layerDegree k (ω u.1)`. -/
theorem degree_divisorFunctionGraph_eq_layerDegree {k n : ℕ} (h : IsKDPrime k n)
    (u : ↥n.divisors) :
    (divisorFunctionGraph n).degree u = layerDegree k (ω u.1) := by
  rw [degree_divisorFunctionGraph_eq h u, layerDegree_def]

/-- Closed-form vertex transmission $D_{k,j} = 2^{k+1} - 2^j - 2^{k-j}$ at $\omega$-layer `j` in
$\Gamma_k$. -/
def layerTransmission (k j : ℕ) : ℕ :=
  2 ^ (k + 1) - 2 ^ j - 2 ^ (k - j)

/-- Definitional unfolding of `layerTransmission`. -/
theorem layerTransmission_def (k j : ℕ) :
    layerTransmission k j = 2 ^ (k + 1) - 2 ^ j - 2 ^ (k - j) := by
  rfl

/-- Simp unfolding of `layerTransmission`. -/
@[simp, grind =]
theorem layerTransmission_apply (k j : ℕ) :
    layerTransmission k j = 2 ^ (k + 1) - 2 ^ j - 2 ^ (k - j) := by
  rfl

/-- Every vertex `u` of $\Gamma_k$ has transmission `layerTransmission k (ω u.1)`. -/
theorem transmission_divisorFunctionGraph_eq_layerTransmission {k n : ℕ} (h : IsKDPrime k n)
    (u : ↥n.divisors) :
    (divisorFunctionGraph n).transmission u = layerTransmission k (ω u.1) := by
  rw [transmission_divisorFunctionGraph_formula h u, layerTransmission_def]

/-- Total degree sum $2(3^k - 2^k)$ of $\Gamma_k$. -/
def layerSumDegree (k : ℕ) : ℕ :=
  2 * (3 ^ k - 2 ^ k)

/-- Definitional unfolding of `layerSumDegree`. -/
theorem layerSumDegree_def (k : ℕ) :
    layerSumDegree k = 2 * (3 ^ k - 2 ^ k) := by
  rfl

/-- Simp unfolding of `layerSumDegree`. -/
@[simp, grind =]
theorem layerSumDegree_apply (k : ℕ) :
    layerSumDegree k = 2 * (3 ^ k - 2 ^ k) := by
  rfl

/-- The sum of all vertex degrees in $\Gamma_k$ equals `layerSumDegree k = 2 * (3 ^ k - 2 ^ k)`.
-/
theorem sum_degree_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) :
    ∑ u : ↥n.divisors, (divisorFunctionGraph n).degree u = layerSumDegree k := by
  rw [(divisorFunctionGraph n).sum_degrees_eq_twice_card_edges,
    card_edgeFinset_divisorFunctionGraph h, layerSumDegree_def]

/-- Total degree product $\prod_{j=0}^k d_{k,j}^{\binom{k}{j}}$ of $\Gamma_k$. -/
def layerProdDegree (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (k + 1), (layerDegree k j) ^ (k.choose j)

/-- Definitional unfolding of `layerProdDegree`. -/
theorem layerProdDegree_def (k : ℕ) :
    layerProdDegree k = ∏ j ∈ Finset.range (k + 1), (layerDegree k j) ^ (k.choose j) := by
  rfl

/-- Simp unfolding of `layerProdDegree`. -/
@[simp, grind =]
theorem layerProdDegree_apply (k : ℕ) :
    layerProdDegree k = ∏ j ∈ Finset.range (k + 1), (layerDegree k j) ^ (k.choose j) := by
  rfl

/-- The product of all vertex degrees in $\Gamma_k$ equals `layerProdDegree k`. -/
theorem prod_degree_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) :
    ∏ u : ↥n.divisors, (divisorFunctionGraph n).degree u = layerProdDegree k := by
  simp_rw [degree_divisorFunctionGraph_eq_layerDegree h]
  rw [prod_omega_divisorFunctionGraph h (layerDegree k), layerProdDegree_def]

/-- Closed-form $R$-degree $(S_{k,j} + M_{k,j})$ at $\omega$-layer `j` in $\Gamma_k$. -/
def layerRDegree (k j : ℕ) : ℕ :=
  (layerSumDegree k - layerDegree k j) + (layerProdDegree k / layerDegree k j)

/-- Definitional unfolding of `layerRDegree`. -/
theorem layerRDegree_def (k j : ℕ) :
    layerRDegree k j =
      (layerSumDegree k - layerDegree k j) + (layerProdDegree k / layerDegree k j) := by
  rfl

/-- Simp unfolding of `layerRDegree`. -/
@[simp, grind =]
theorem layerRDegree_apply (k j : ℕ) :
    layerRDegree k j =
      (layerSumDegree k - layerDegree k j) + (layerProdDegree k / layerDegree k j) := by
  rfl

/-- Every vertex `u` of $\Gamma_k$ has $R$-degree `layerRDegree k (ω u.1)`. -/
theorem rDegree_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) (u : ↥n.divisors) :
    rDegree (divisorFunctionGraph n) u = layerRDegree k (ω u.1) := by
  rw [rDegree_def, sumDegreeComplement_def, mulDegreeComplement_def,
    sum_degree_divisorFunctionGraph_eq h, prod_degree_divisorFunctionGraph_eq h,
    degree_divisorFunctionGraph_eq_layerDegree h u, layerRDegree_def]

/-- Layer-sum reduction for the **first Zagreb index** $M_1(\Gamma_k)$. -/
theorem firstZagrebIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).firstZagrebIndex =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (layerDegree k j : ℝ) ^ 2 := by
  rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
  simp_rw [degree_divisorFunctionGraph_eq_layerDegree h]
  exact sum_omega_divisorFunctionGraph_real h fun j ↦ (layerDegree k j : ℝ) ^ 2

/-- Layer-sum reduction for the **second Zagreb index** $M_2(\Gamma_k)$. -/
theorem secondZagrebIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).secondZagrebIndex =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k,
          ((k.choose i * (k - i).choose (j - i) : ℕ) : ℝ) *
            ((layerDegree k i : ℝ) * (layerDegree k j : ℝ)) := by
  rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def,
    ← sum_edgeFinset_omega_divisorFunctionGraph_real h
      (fun i j ↦ (layerDegree k i : ℝ) * (layerDegree k j : ℝ)) (fun _ _ ↦ mul_comm _ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change ((divisorFunctionGraph n).degree u : ℝ) * ((divisorFunctionGraph n).degree v : ℝ) =
      (layerDegree k (ω u.1) : ℝ) * (layerDegree k (ω v.1) : ℝ)
    rw [degree_divisorFunctionGraph_eq_layerDegree h u,
      degree_divisorFunctionGraph_eq_layerDegree h v]

/-- Layer-sum reduction for the **harmonic index** $Hm(\Gamma_k)$. -/
theorem harmonicIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).harmonicIndex =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k,
          ((k.choose i * (k - i).choose (j - i) : ℕ) : ℝ) *
            (2 / ((layerDegree k i : ℝ) + (layerDegree k j : ℝ))) := by
  rw [SimpleGraph.harmonicIndex_eq_sum_edgeFinset,
    ← sum_edgeFinset_omega_divisorFunctionGraph_real h
      (fun i j ↦ 2 / ((layerDegree k i : ℝ) + (layerDegree k j : ℝ)))
      (fun _ _ ↦ by rw [add_comm])]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change 2 / (((divisorFunctionGraph n).degree u : ℝ) +
      ((divisorFunctionGraph n).degree v : ℝ)) =
      2 / ((layerDegree k (ω u.1) : ℝ) + (layerDegree k (ω v.1) : ℝ))
    rw [degree_divisorFunctionGraph_eq_layerDegree h u,
      degree_divisorFunctionGraph_eq_layerDegree h v]

/-- Layer-sum reduction for the **Randić index** $R(\Gamma_k)$ (`degreeTopologicalIndex` with
`SimpleGraph.randicWeight`). -/
theorem randicIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).degreeTopologicalIndex SimpleGraph.randicWeight =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k,
          ((k.choose i * (k - i).choose (j - i) : ℕ) : ℝ) *
            (1 / Real.sqrt ((layerDegree k i : ℝ) * (layerDegree k j : ℝ))) := by
  rw [(divisorFunctionGraph n).degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.randicWeight
      SimpleGraph.randicWeight_comm,
    SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def,
    ← sum_edgeFinset_omega_divisorFunctionGraph_real h
      (fun i j ↦ 1 / Real.sqrt ((layerDegree k i : ℝ) * (layerDegree k j : ℝ)))
      (fun _ _ ↦ by rw [mul_comm])]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change SimpleGraph.randicWeight
      ((divisorFunctionGraph n).degree u : ℝ) ((divisorFunctionGraph n).degree v : ℝ) =
      1 / Real.sqrt ((layerDegree k (ω u.1) : ℝ) * (layerDegree k (ω v.1) : ℝ))
    rw [SimpleGraph.randicWeight_def, degree_divisorFunctionGraph_eq_layerDegree h u,
      degree_divisorFunctionGraph_eq_layerDegree h v]

/-- `SimpleGraph.edgeDegreeSum` form of the layer-sum reduction for the **Randić index**
$R(\Gamma_k)$. -/
theorem edgeDegreeSum_randicWeight_divisorFunctionGraph_eq_layerSum {k n : ℕ}
    (h : IsKDPrime k n) :
    (divisorFunctionGraph n).edgeDegreeSum
        (fun x y ↦ SimpleGraph.randicWeight (x : ℝ) (y : ℝ))
        (fun _ _ ↦ SimpleGraph.randicWeight_comm _ _) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k,
          ((k.choose i * (k - i).choose (j - i) : ℕ) : ℝ) *
            (1 / Real.sqrt ((layerDegree k i : ℝ) * (layerDegree k j : ℝ))) := by
  rw [← (divisorFunctionGraph n).degreeTopologicalIndex_eq_edgeDegreeSum
      SimpleGraph.randicWeight SimpleGraph.randicWeight_comm]
  exact randicIndex_divisorFunctionGraph_eq_layerSum h

/-- Layer-sum reduction for the **Balaban index** $J(\Gamma_k)$. -/
theorem balabanIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).balabanIndex =
      (((3 ^ k - 2 ^ k : ℕ) : ℝ) / (((3 ^ k - 2 ^ k : ℕ) : ℝ) - (2 ^ k : ℝ) + 2)) *
        ∑ i ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.Ioc i k,
            ((k.choose i * (k - i).choose (j - i) : ℕ) : ℝ) *
              (1 / Real.sqrt ((layerTransmission k i : ℝ) * (layerTransmission k j : ℝ))) := by
  rw [SimpleGraph.balabanIndex_def, card_edgeFinset_divisorFunctionGraph h,
    card_divisors_of_isKDPrime h, Nat.cast_pow, Nat.cast_ofNat, SimpleGraph.edgeWeightSum_def,
    ← sum_edgeFinset_omega_divisorFunctionGraph_real h
      (fun i j ↦ 1 / Real.sqrt ((layerTransmission k i : ℝ) * (layerTransmission k j : ℝ)))
      (fun _ _ ↦ by rw [mul_comm])]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change 1 / Real.sqrt (((divisorFunctionGraph n).transmission u : ℝ) *
      ((divisorFunctionGraph n).transmission v : ℝ)) =
      1 / Real.sqrt ((layerTransmission k (ω u.1) : ℝ) * (layerTransmission k (ω v.1) : ℝ))
    rw [transmission_divisorFunctionGraph_eq_layerTransmission h u,
      transmission_divisorFunctionGraph_eq_layerTransmission h v]

/-- Layer-sum reduction for the **Mostar index** $Mo(\Gamma_k)$ via the $\mathrm{ediam} \le 2$
Albertson identity. -/
theorem mostarIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).mostarIndex =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k,
          (k.choose i * (k - i).choose (j - i)) *
            Int.natAbs ((layerDegree k i : ℤ) - (layerDegree k j : ℤ)) := by
  rw [SimpleGraph.mostarIndex_eq_of_ediam_le_two (ediam_divisorFunctionGraph_le_two h.ne_zero),
    ← sum_edgeFinset_omega_divisorFunctionGraph_nat h
      (fun i j ↦ Int.natAbs ((layerDegree k i : ℤ) - (layerDegree k j : ℤ)))
      (fun _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change Int.natAbs
      (((divisorFunctionGraph n).degree u : ℤ) - ((divisorFunctionGraph n).degree v : ℤ)) =
      Int.natAbs ((layerDegree k (ω u.1) : ℤ) - (layerDegree k (ω v.1) : ℤ))
    rw [degree_divisorFunctionGraph_eq_layerDegree h u,
      degree_divisorFunctionGraph_eq_layerDegree h v]

/-- Layer-sum reduction for the **first $R$-index** $R^1(\Gamma_k)$. -/
theorem firstRIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    firstRIndex (divisorFunctionGraph n) =
      ∑ j ∈ Finset.range (k + 1), k.choose j * (layerRDegree k j) ^ 2 := by
  rw [firstRIndex_def]
  simp_rw [rDegree_divisorFunctionGraph_eq h]
  exact sum_omega_divisorFunctionGraph_nat h fun j ↦ (layerRDegree k j) ^ 2

/-- Layer-sum reduction for the **second $R$-index** $R^2(\Gamma_k)$. -/
theorem secondRIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    secondRIndex (divisorFunctionGraph n) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k,
          (k.choose i * (k - i).choose (j - i)) * (layerRDegree k i * layerRDegree k j) := by
  rw [secondRIndex_def,
    ← sum_edgeFinset_omega_divisorFunctionGraph_nat h
      (fun i j ↦ layerRDegree k i * layerRDegree k j) (fun _ _ ↦ mul_comm _ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change rDegree (divisorFunctionGraph n) u * rDegree (divisorFunctionGraph n) v =
      layerRDegree k (ω u.1) * layerRDegree k (ω v.1)
    rw [rDegree_divisorFunctionGraph_eq h u, rDegree_divisorFunctionGraph_eq h v]

/-- Layer-sum reduction for the **third $R$-index** $R^3(\Gamma_k)$. -/
theorem thirdRIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    thirdRIndex (divisorFunctionGraph n) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Ioc i k,
          (k.choose i * (k - i).choose (j - i)) * (layerRDegree k i + layerRDegree k j) := by
  rw [thirdRIndex_def,
    ← sum_edgeFinset_omega_divisorFunctionGraph_nat h
      (fun i j ↦ layerRDegree k i + layerRDegree k j) (fun _ _ ↦ add_comm _ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change rDegree (divisorFunctionGraph n) u + rDegree (divisorFunctionGraph n) v =
      layerRDegree k (ω u.1) + layerRDegree k (ω v.1)
    rw [rDegree_divisorFunctionGraph_eq h u, rDegree_divisorFunctionGraph_eq h v]

/-- Single-sum vertex-layer reduction for the **third $R$-index** $R^3(\Gamma_k)$ via
`thirdRIndex_eq_sum_degree_mul`. -/
theorem thirdRIndex_divisorFunctionGraph_eq_vertexLayerSum {k n : ℕ} (h : IsKDPrime k n) :
    thirdRIndex (divisorFunctionGraph n) =
      ∑ j ∈ Finset.range (k + 1), k.choose j * (layerDegree k j * layerRDegree k j) := by
  rw [thirdRIndex_eq_sum_degree_mul]
  simp_rw [degree_divisorFunctionGraph_eq_layerDegree h, rDegree_divisorFunctionGraph_eq h]
  exact sum_omega_divisorFunctionGraph_nat h fun j ↦ layerDegree k j * layerRDegree k j

/-- Closed-form reduction for the **degree distance index** $DD(\Gamma_k)$ in terms of
$M_1(\Gamma_k)$. -/
theorem degreeDistanceIndex_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).degreeDistanceIndex =
      4 * ((2 ^ k - 1 : ℕ) : ℝ) * ((3 ^ k - 2 ^ k : ℕ) : ℝ) -
        (divisorFunctionGraph n).firstZagrebIndex := by
  rw [SimpleGraph.degreeDistanceIndex_eq_of_ediam_le_two
      (ediam_divisorFunctionGraph_le_two h.ne_zero),
    card_divisors_of_isKDPrime h, card_edgeFinset_divisorFunctionGraph h]

/-- Layer-sum reduction for the **degree distance index** $DD(\Gamma_k)$. -/
theorem degreeDistanceIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).degreeDistanceIndex =
      4 * ((2 ^ k - 1 : ℕ) : ℝ) * ((3 ^ k - 2 ^ k : ℕ) : ℝ) -
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (layerDegree k j : ℝ) ^ 2 := by
  rw [degreeDistanceIndex_divisorFunctionGraph_eq h,
    firstZagrebIndex_divisorFunctionGraph_eq_layerSum h]

/-- Closed-form reduction for the **Gutman index** $\mathrm{Gut}(\Gamma_k)$ in terms of
$M_1(\Gamma_k)$ and $M_2(\Gamma_k)$. -/
theorem gutmanIndex_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).gutmanIndex =
      4 * ((3 ^ k - 2 ^ k : ℕ) : ℝ) ^ 2 -
        (divisorFunctionGraph n).firstZagrebIndex -
        (divisorFunctionGraph n).secondZagrebIndex := by
  rw [SimpleGraph.gutmanIndex_eq_of_ediam_le_two (ediam_divisorFunctionGraph_le_two h.ne_zero),
    card_edgeFinset_divisorFunctionGraph h]

/-- Layer-sum reduction for the **Gutman index** $\mathrm{Gut}(\Gamma_k)$. -/
theorem gutmanIndex_divisorFunctionGraph_eq_layerSum {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).gutmanIndex =
      4 * ((3 ^ k - 2 ^ k : ℕ) : ℝ) ^ 2 -
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (layerDegree k j : ℝ) ^ 2) -
        ∑ i ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.Ioc i k,
            ((k.choose i * (k - i).choose (j - i) : ℕ) : ℝ) *
              ((layerDegree k i : ℝ) * (layerDegree k j : ℝ)) := by
  rw [gutmanIndex_divisorFunctionGraph_eq h,
    firstZagrebIndex_divisorFunctionGraph_eq_layerSum h,
    secondZagrebIndex_divisorFunctionGraph_eq_layerSum h]

end LayerFunctionsAndReductions

end Papers.arxiv_2111_02183
