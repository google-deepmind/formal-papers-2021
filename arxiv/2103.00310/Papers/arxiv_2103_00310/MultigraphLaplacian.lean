module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Chelpanov, "Alternative proof of
   upper bound of spanning trees in a graph", arXiv:2103.00310 (v3),
   https://arxiv.org/abs/2103.00310. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.SpectralGraph.LaplacianComplement

import PaperLib.Analysis.Matrix.SchurMajorization
import PaperLib.Combinatorics.Graph.ArithmeticalStructure
import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Multigraph Laplacian, Kirchhoff Spectral Formula, and Complement Spectrum

This module formalizes the foundational multigraph Laplacian, Kirchhoff spanning-tree product, and
complement spectral setup for Section 4.1 ("Generalization for multigraphs") of K. V. Chelpanov,
*Alternative proof of upper bound for spanning trees in a graph* (`arXiv:2103.00310v3`), on the
canonical multigraph carrier `Graph α β` under standard Lean axioms.

1. **Multigraph Laplacian and Kirchhoff's spectral formula**: `multigraphLapMatrix G` is real
   symmetric positive semidefinite with diagonal entries `(G.degree x.1 : ℝ)`, off-diagonal
   entries `-(G.edgeMultiplicity x.1 y.1 : ℝ)`, adjugate trace `n * τ(G)`, and spanning-tree
   spectral product `τ(G) = (∏_{k = 1}^{n - 1} μ_k) / n`.
2. **Multigraph complement at multiplicity threshold `Δ`**: `multigraphCompl G` has vertex set
   `V(G)` and edge multiplicity `Δ - G.edgeMultiplicity u v` between distinct `u, v ∈ V(G)`,
   satisfying `multigraphLapMatrix G + multigraphLapMatrix (multigraphCompl G) =
   Δ • (⊤ : SimpleGraph V(G)).lapMatrix ℝ`.
3. **Complement Laplacian spectrum and spectral interval**: the nontrivial ascending Laplacian
   eigenvalues of `multigraphCompl G` are `n * Δ - μ_{n - 1 - k}`, and every Laplacian eigenvalue
   of `G` lies in `[0, n * Δ]`.

## Main declarations

- `Papers.«arxiv-2103.00310».degree_eq_sum_erase_edgeMultiplicity`,
  `Papers.«arxiv-2103.00310».degree_le_card_sub_one_mul_maxMultiplicity`,
  `Papers.«arxiv-2103.00310».multigraphLapMatrix`,
  `Papers.«arxiv-2103.00310».multigraphAscEigenvalue`,
  `Papers.«arxiv-2103.00310».multigraphSortedDegree`,
  `Papers.«arxiv-2103.00310».multigraph_spanningTreeCount_eq_prod_div`: multigraph degree sum,
  Laplacian, ascending eigenvalues, sorted degrees, and Kirchhoff's spectral formula.
- `Papers.«arxiv-2103.00310».abs_multigraphLapMatrix_apply_le_maxMultiplicity`,
  `Papers.«arxiv-2103.00310».two_le_card_of_maxMultiplicity_pos`,
  `Papers.«arxiv-2103.00310».exists_ne_abs_multigraphLapMatrix_eq_maxMultiplicity`,
  `Papers.«arxiv-2103.00310».multigraphCompl`,
  `Papers.«arxiv-2103.00310».edgeMultiplicity_eq_iff_multigraphCompl`,
  `Papers.«arxiv-2103.00310».degree_multigraphCompl`,
  `Papers.«arxiv-2103.00310».multigraphLapMatrix_add_compl`: off-diagonal characterization of `Δ`
  and multigraph complement API.
- `Papers.«arxiv-2103.00310».multigraphAscEigenvalue_compl`,
  `Papers.«arxiv-2103.00310».multigraphAscEigenvalue_mem_Icc`: complement Laplacian spectrum and
  `[0, n * Δ]` spectral interval.

## Source correspondence

`main.tex`, Section 4.1 (`\subsection{Generalization for
multigraphs}`, lines 172–190):
- Unnumbered `Def` (lines 176–182): `abs_multigraphLapMatrix_apply_le_maxMultiplicity`,
  `exists_ne_abs_multigraphLapMatrix_eq_maxMultiplicity`, `multigraphCompl`,
  `edgeMultiplicity_multigraphCompl`, `edgeMultiplicity_eq_iff_multigraphCompl`.
- Proposition 3 (lines 184–186): `multigraphAscEigenvalue_mem_Icc`.
- Proposition 4 (lines 188–190): `multigraphAscEigenvalue_compl`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00310

open Finset Matrix Set
open scoped BigOperators Graph InnerProductSpace

/-! ### 1. Multigraph Laplacian, Sorted Degrees, and Kirchhoff's Spectral Formula -/

private lemma ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun i hi ↦ hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd
      (hfin a (Finset.mem_insert_self a s))
      (s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)),
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

private lemma degree_eq_sum_edgeMultiplicity {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (u : V(G)) :
    G.degree u.1 = ∑ v : V(G), G.edgeMultiplicity u.1 v.1 := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [G.degree_eq_incidenceCount, G.incidenceCount_def]
  have hinc : G.incidenceSet u.1 = ⋃ v ∈ (Finset.univ : Finset V(G)), G.linkEdgeSet u.1 v.1 := by
    ext e
    simp only [Graph.mem_incidenceSet, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
      Graph.mem_linkEdgeSet_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w, hw.right_mem⟩, hw⟩, fun ⟨v, hv⟩ ↦ ⟨v.1, hv⟩⟩
  rw [hinc, ncard_biUnion_finset Finset.univ (fun v : V(G) ↦ G.linkEdgeSet u.1 v.1)
    (fun v₁ _ v₂ _ hne ↦ G.disjoint_linkEdgeSet_of_ne_right u.1 (Subtype.coe_ne_coe.mpr hne))
    (fun v _ ↦ G.finite_linkEdgeSet hEfin u.1 v.1)]
  simp_rw [G.edgeMultiplicity_def]

/-- On a finite loopless multigraph `G`, the degree of `u : V(G)` equals the sum of edge
multiplicities `G.edgeMultiplicity u.1 v.1` over all `v ∈ Finset.univ.erase u`. -/
theorem degree_eq_sum_erase_edgeMultiplicity {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [DecidableEq V(G)] [Finite E(G)] (u : V(G)) :
    G.degree u.1 = ∑ v ∈ Finset.univ.erase u, G.edgeMultiplicity u.1 v.1 := by
  rw [degree_eq_sum_edgeMultiplicity G u, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    G.edgeMultiplicity_self_eq_zero u.1, zero_add]

/-- On a finite loopless multigraph `G`, every vertex degree is at most
`(|V(G)| - 1) * G.maxMultiplicity`. -/
theorem degree_le_card_sub_one_mul_maxMultiplicity {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (u : V(G)) :
    G.degree u.1 ≤ (Fintype.card V(G) - 1) * G.maxMultiplicity := by
  classical
  rw [degree_eq_sum_erase_edgeMultiplicity G u]
  calc
    ∑ v ∈ Finset.univ.erase u, G.edgeMultiplicity u.1 v.1 ≤
        ∑ _v ∈ Finset.univ.erase u, G.maxMultiplicity :=
      Finset.sum_le_sum fun v _ ↦ G.edgeMultiplicity_le_maxMultiplicity u.1 v.1
    _ = (Fintype.card V(G) - 1) * G.maxMultiplicity := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ u)]

/-- Combinatorial Laplacian matrix `L(G) : Matrix V(G) V(G) ℝ` of a multigraph `G`, defined as
the unit-weight Laplacian `G.weightedLaplacian (fun _ ↦ 1)`. -/
noncomputable def multigraphLapMatrix {α β : Type*} (G : Graph α β) : Matrix V(G) V(G) ℝ :=
  G.weightedLaplacian (fun _ ↦ (1 : ℝ))

/-- Definitional expansion of `multigraphLapMatrix`. -/
theorem multigraphLapMatrix_def {α β : Type*} (G : Graph α β) :
    multigraphLapMatrix G = G.weightedLaplacian (fun _ ↦ (1 : ℝ)) := by
  unfold multigraphLapMatrix; rfl

private lemma multigraphLapMatrix_eq_map_graphLaplacian {α β : Type*} (G : Graph α β)
    [DecidableEq α] [Fintype V(G)] [Finite E(G)] :
    multigraphLapMatrix G = (Matrix.graphLaplacian G.adjMatrixInt).map (Int.cast : ℤ → ℝ) := by
  classical
  rw [Graph.graphLaplacian_adjMatrixInt_eq_weightedLaplacian G]
  have hEfin : E(G).Finite := Set.toFinite E(G)
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [multigraphLapMatrix_def, Graph.weightedLaplacian_apply_self, Matrix.map_apply,
      finsum_mem_eq_finite_toFinset_sum _ hEfin, Int.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : G.IsNonloopAt e x.1 <;> simp [h]
  · simp only [multigraphLapMatrix_def, Graph.weightedLaplacian_apply_of_ne _ _ hxy,
      Matrix.map_apply, finsum_mem_eq_finite_toFinset_sum _ hEfin, Int.cast_neg, Int.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : G.IsLink e x.1 y.1 <;> simp [h]

/-- On a finite-edge loopless multigraph, the `(x, x)`-entry of `multigraphLapMatrix G` equals
the vertex degree `(G.degree x.1 : ℝ)`. -/
@[simp]
theorem multigraphLapMatrix_apply_self {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)]
    (x : V(G)) : multigraphLapMatrix G x x = (G.degree x.1 : ℝ) := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [multigraphLapMatrix_def, Graph.weightedLaplacian_apply_self,
    finsum_mem_eq_finite_toFinset_sum _ hEfin, G.degree_eq_incidenceCount, G.incidenceCount_def]
  have hnl : ∀ e : β, G.IsNonloopAt e x.1 ↔ G.Inc e x.1 := fun e ↦
    ⟨fun h ↦ h.inc, fun ⟨y, hy⟩ ↦ ⟨y, fun h ↦ G.not_isLoopAt e x.1 (h ▸ hy), hy⟩⟩
  have hsub : (G.incidenceSet x.1).Finite := G.finite_incidenceSet x.1
  rw [Set.ncard_eq_toFinset_card _ hsub,
    show hsub.toFinset = hEfin.toFinset.filter (fun e ↦ G.IsNonloopAt e x.1) by
      ext e; simp only [Set.Finite.mem_toFinset, Graph.mem_incidenceSet, Finset.mem_filter, hnl]
      exact ⟨fun h ↦ ⟨h.edge_mem, h⟩, fun h ↦ h.2⟩, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : G.IsNonloopAt e x.1 <;> simp [h]

/-- For distinct vertices `x ≠ y` of a finite-edge multigraph, the `(x, y)`-entry of
`multigraphLapMatrix G` is `-(G.edgeMultiplicity x.1 y.1 : ℝ)`. -/
theorem multigraphLapMatrix_apply_of_ne {α β : Type*} (G : Graph α β) [Finite E(G)]
    {x y : V(G)} (hxy : x ≠ y) :
    multigraphLapMatrix G x y = -(G.edgeMultiplicity x.1 y.1 : ℝ) := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [multigraphLapMatrix_def, Graph.weightedLaplacian_apply_of_ne _ _ hxy,
    finsum_mem_eq_finite_toFinset_sum _ hEfin, G.edgeMultiplicity_def]
  have hsub : (G.linkEdgeSet x.1 y.1).Finite := G.finite_linkEdgeSet hEfin x.1 y.1
  rw [Set.ncard_eq_toFinset_card _ hsub,
    show hsub.toFinset = hEfin.toFinset.filter (fun e ↦ G.IsLink e x.1 y.1) by
      ext e; simp only [Set.Finite.mem_toFinset, Graph.mem_linkEdgeSet_iff, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.edge_mem, h⟩, fun h ↦ h.2⟩, Finset.card_filter]
  push_cast; congr 1

/-- The multigraph Laplacian matrix is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_multigraphLapMatrix {α β : Type*} (G : Graph α β) :
    (multigraphLapMatrix G).IsHermitian := by
  ext x y; simpa [multigraphLapMatrix_def] using G.weightedLaplacian_symm (fun _ ↦ (1 : ℝ)) y x

/-- On a finite multigraph, `multigraphLapMatrix G` is positive semidefinite. -/
theorem posSemidef_multigraphLapMatrix {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] : (multigraphLapMatrix G).PosSemidef := by
  let _ := Fintype.ofFinite V(G); let _ := Classical.decEq α
  rw [multigraphLapMatrix_eq_map_graphLaplacian G]
  exact Matrix.posSemidef_map_intCast_real_iff.mp
    (Matrix.posSemidef_graphLaplacian G.isSymm_adjMatrixInt G.adjMatrixInt_nonneg)

/-- The all-ones vector lies in the kernel of `multigraphLapMatrix G`. -/
theorem multigraphLapMatrix_mulVec_one {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] : multigraphLapMatrix G *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  let _ := Classical.decEq α
  rw [multigraphLapMatrix_eq_map_graphLaplacian G]
  ext x
  simp [Matrix.mulVec, dotProduct]

/-- On any nonempty finite multigraph, `multigraphLapMatrix G` has determinant zero. -/
theorem det_multigraphLapMatrix_eq_zero {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] [Finite E(G)] [Nonempty V(G)] :
    (multigraphLapMatrix G).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ ↦ (1 : ℝ), ?_, multigraphLapMatrix_mulVec_one G⟩
  intro h0
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V(G))
  exact one_ne_zero (congr_fun h0 v₀)

/-- The trace of `multigraphLapMatrix G` on a finite loopless multigraph equals the sum of vertex
degrees. -/
theorem trace_multigraphLapMatrix {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] :
    (multigraphLapMatrix G).trace = ∑ v : V(G), (G.degree v.1 : ℝ) := by
  simp [Matrix.trace]

/-- The trace of the adjugate of `multigraphLapMatrix G` equals `|V(G)|` times
`G.spanningTreeCount`. -/
theorem trace_adjugate_multigraphLapMatrix {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] [Finite E(G)] :
    (multigraphLapMatrix G).adjugate.trace =
      (Fintype.card V(G) : ℝ) * (G.spanningTreeCount : ℝ) := by
  let _ := Classical.decEq α
  rw [Matrix.trace]
  have hdiag : ∀ v₀ : V(G), (multigraphLapMatrix G).adjugate v₀ v₀ = (G.spanningTreeCount : ℝ) := by
    intro v₀
    rw [Matrix.adjugate_apply_self_eq_det_submatrix_ne, multigraphLapMatrix_def,
      ← Graph.reducedLaplacian_def]
    convert Graph.det_reducedLaplacian_one G v₀
  simp [hdiag]

/-- Ascending Laplacian eigenvalues `0 = μ₀ ≤ μ₁ ≤ ⋯ ≤ μ_{n - 1}` of a finite multigraph `G`. -/
noncomputable def multigraphAscEigenvalue {α β : Type*} (G : Graph α β)
    [Fintype V(G)] : Fin (Fintype.card V(G)) → ℝ :=
  let _ := Classical.decEq V(G)
  (isHermitian_multigraphLapMatrix G).eigenvaluesInc

/-- Definitional expansion of `multigraphAscEigenvalue` in terms of `eigenvaluesInc`. -/
theorem multigraphAscEigenvalue_def {α β : Type*} (G : Graph α β)
    [Fintype V(G)] :
    multigraphAscEigenvalue G =
      let _ := Classical.decEq V(G)
      (isHermitian_multigraphLapMatrix G).eigenvaluesInc := by
  unfold multigraphAscEigenvalue
  rfl

/-- The ascending Laplacian eigenvalues of `G` form a monotone sequence. -/
theorem multigraphAscEigenvalue_mono {α β : Type*} (G : Graph α β)
    [Fintype V(G)] : Monotone (multigraphAscEigenvalue G) := by
  let _ := Classical.decEq V(G)
  exact (isHermitian_multigraphLapMatrix G).eigenvaluesInc_mono

/-- Every ascending Laplacian eigenvalue of a finite multigraph is nonnegative. -/
theorem multigraphAscEigenvalue_nonneg {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (k : Fin (Fintype.card V(G))) :
    0 ≤ multigraphAscEigenvalue G k := by
  let _ := Classical.decEq V(G)
  exact (posSemidef_multigraphLapMatrix G).eigenvaluesInc_nonneg k

/-- On a nonempty finite multigraph, the smallest Laplacian eigenvalue `μ₀` is `0`. -/
@[simp]
theorem multigraphAscEigenvalue_zero {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] [Nonempty V(G)] :
    multigraphAscEigenvalue G 0 = 0 := by
  let _ := Classical.decEq V(G)
  by_contra hne
  have hpos : 0 < multigraphAscEigenvalue G 0 :=
    lt_of_le_of_ne (multigraphAscEigenvalue_nonneg G _) (Ne.symm hne)
  have hall : ∀ i : V(G), 0 < (isHermitian_multigraphLapMatrix G).eigenvalues i := by
    intro i
    let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))).symm i
    have hk : (isHermitian_multigraphLapMatrix G).eigenvalues i =
        multigraphAscEigenvalue G k.rev := by
      have h0 := (isHermitian_multigraphLapMatrix G).eigenvalues_apply_equivOfCardEq k
      have heq : Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G))) k = i :=
        Equiv.apply_symm_apply _ i
      rw [← heq, h0]
      exact ((isHermitian_multigraphLapMatrix G).eigenvaluesInc_rev_eq_eigenvalues₀ k).symm
    rw [hk]
    exact lt_of_lt_of_le hpos (multigraphAscEigenvalue_mono G (Fin.zero_le _))
  have hpd : (multigraphLapMatrix G).PosDef :=
    (isHermitian_multigraphLapMatrix G).posDef_iff_eigenvalues_pos.mpr hall
  exact hpd.det_pos.ne' (det_multigraphLapMatrix_eq_zero G)

/-- The sum of all ascending Laplacian eigenvalues of a finite loopless multigraph equals the sum
of its vertex degrees. -/
theorem sum_multigraphAscEigenvalue_eq_sum_degree {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] :
    ∑ k : Fin (Fintype.card V(G)), multigraphAscEigenvalue G k =
      ∑ v : V(G), (G.degree v.1 : ℝ) := by
  let _ := Classical.decEq V(G)
  have hmaj := (isHermitian_multigraphLapMatrix G).diag_majorizedBy_eigenvaluesInc
    (Fintype.equivFin V(G)).symm
  rw [multigraphAscEigenvalue_def, ← hmaj.sum_eq, ← trace_multigraphLapMatrix G, Matrix.trace]
  simp only [Matrix.diag]
  exact (Fintype.equivFin V(G)).symm.sum_comp
    (fun v : V(G) ↦ multigraphLapMatrix G v v)

/-- Kirchhoff's spectral spanning-tree identity in product form: `τ(G) * |V(G)|` equals the
product of the top `|V(G)| - 1` ascending Laplacian eigenvalues of `G`. -/
theorem multigraph_spanningTreeCount_mul_card_eq_prod {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] [Nonempty V(G)] :
    (G.spanningTreeCount : ℝ) * (Fintype.card V(G) : ℝ) =
      ∏ k : Fin (Fintype.card V(G) - 1),
        multigraphAscEigenvalue G ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
  let _ := Classical.decEq V(G)
  have hadj := (posSemidef_multigraphLapMatrix G).adjugate_trace_eq_prod_of_det_eq_zero
    (det_multigraphLapMatrix_eq_zero G)
  rw [trace_adjugate_multigraphLapMatrix G, mul_comm] at hadj
  exact hadj

/-- Kirchhoff's spectral spanning-tree formula for multigraphs: `τ(G)` equals the product of the
top `|V(G)| - 1` ascending Laplacian eigenvalues divided by `|V(G)|`. -/
theorem multigraph_spanningTreeCount_eq_prod_div {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] [Nonempty V(G)] :
    (G.spanningTreeCount : ℝ) =
      (∏ k : Fin (Fintype.card V(G) - 1),
        multigraphAscEigenvalue G ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) /
        (Fintype.card V(G) : ℝ) := by
  have hne : (Fintype.card V(G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact eq_div_of_mul_eq hne (multigraph_spanningTreeCount_mul_card_eq_prod G)

/-- Ascending sorted vertex degree sequence `d₀ ≤ d₁ ≤ ⋯ ≤ d_{n - 1}` of a finite multigraph `G`.
-/
noncomputable def multigraphSortedDegree {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    Fin (Fintype.card V(G)) → ℕ :=
  TauCeti.incSort (fun i ↦ G.degree ((Fintype.equivFin V(G)).symm i).1)

/-- Definitional expansion of `multigraphSortedDegree`. -/
theorem multigraphSortedDegree_def {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    multigraphSortedDegree G =
      TauCeti.incSort (fun i ↦ G.degree ((Fintype.equivFin V(G)).symm i).1) := by
  unfold multigraphSortedDegree
  rfl

/-- The sorted multigraph degree sequence `multigraphSortedDegree G` is monotone. -/
theorem multigraphSortedDegree_monotone {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    Monotone (multigraphSortedDegree G) :=
  TauCeti.incSort_monotone _

/-- There exists an equivalence `Fin (Fintype.card V(G)) ≃ V(G)` ordering the vertices of `G`
in ascending degree order `multigraphSortedDegree G`. -/
theorem exists_equiv_multigraphSortedDegree {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    ∃ e : Fin (Fintype.card V(G)) ≃ V(G),
      ∀ i, G.degree (e i).1 = multigraphSortedDegree G i := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort
    (fun i ↦ G.degree ((Fintype.equivFin V(G)).symm i).1)
  exact ⟨σ.trans (Fintype.equivFin V(G)).symm, fun i ↦ (congr_fun hσ i).symm⟩

/-- For any constant shift `c : ℝ`, the product of `c + d_i` over `multigraphSortedDegree G`
equals the product of `c + G.degree v.1` over `V(G)`. -/
theorem prod_add_multigraphSortedDegree {α β : Type*} (G : Graph α β) [Fintype V(G)] (c : ℝ) :
    (∏ i : Fin (Fintype.card V(G)), (c + (multigraphSortedDegree G i : ℝ))) =
      ∏ v : V(G), (c + (G.degree v.1 : ℝ)) := by
  obtain ⟨e, he⟩ := exists_equiv_multigraphSortedDegree G
  simp_rw [← he]
  exact Equiv.prod_comp e fun v : V(G) ↦ c + (G.degree v.1 : ℝ)

/-! ### 2. Off-Diagonal Characterization of `Δ` and Multigraph Complement (`main.tex` L176–182) -/

/-- Every off-diagonal entry of `multigraphLapMatrix G` has absolute value at most
`G.maxMultiplicity`. -/
theorem abs_multigraphLapMatrix_apply_le_maxMultiplicity {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {u v : V(G)} (huv : u ≠ v) :
    |multigraphLapMatrix G u v| ≤ (G.maxMultiplicity : ℝ) := by
  rw [multigraphLapMatrix_apply_of_ne G huv, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast G.edgeMultiplicity_le_maxMultiplicity u.1 v.1

/-- On a loopless finite multigraph, positive maximum multiplicity `0 < G.maxMultiplicity` forces
at least two vertices (`2 ≤ Fintype.card V(G)`). -/
theorem two_le_card_of_maxMultiplicity_pos {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] (hΔ : 0 < G.maxMultiplicity) :
    2 ≤ Fintype.card V(G) := by
  by_contra hlt
  have hall : G.maxMultiplicity ≤ 0 := G.maxMultiplicity_le_iff.mpr fun x hx y hy ↦ by
    have : Subsingleton V(G) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hval : x = y := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : V(G)) ⟨y, hy⟩)
    subst hval; rw [G.edgeMultiplicity_self_eq_zero]
  omega

/-- On any finite loopless multigraph with at least two vertices (`[Nontrivial V(G)]`), `Δ` is
attained as `|multigraphLapMatrix G u v|` for a pair of distinct vertices `u ≠ v`. -/
theorem exists_ne_abs_multigraphLapMatrix_eq_maxMultiplicity {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] [Nontrivial V(G)] :
    ∃ u v : V(G), u ≠ v ∧ |multigraphLapMatrix G u v| = (G.maxMultiplicity : ℝ) := by
  let _ := Fintype.ofFinite V(G)
  rcases Nat.eq_zero_or_pos G.maxMultiplicity with h0 | hpos
  · obtain ⟨u, v, huv⟩ := exists_pair_ne V(G)
    refine ⟨u, v, huv, le_antisymm ?_ (by simp [h0])⟩
    simpa [h0] using abs_multigraphLapMatrix_apply_le_maxMultiplicity G huv
  · let S : Set ℕ := (fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) '' (V(G) ×ˢ V(G))
    have hV : V(G).Finite := Set.finite_coe_iff.mp inferInstance
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V(G))
    have hmem : G.maxMultiplicity ∈ S := by
      rw [G.maxMultiplicity_def]
      exact Nat.sSup_mem ⟨G.edgeMultiplicity v₀.1 v₀.1, (v₀.1, v₀.1), ⟨v₀.2, v₀.2⟩, rfl⟩
        ((hV.prod hV).image _).bddAbove
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy_eq⟩ := hmem
    have hne_val : x ≠ y := fun h ↦ by
      subst h; dsimp only at hxy_eq; rw [G.edgeMultiplicity_self_eq_zero] at hxy_eq; omega
    have huv : (⟨x, hx⟩ : V(G)) ≠ ⟨y, hy⟩ := fun h ↦ hne_val (congrArg Subtype.val h)
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, huv, ?_⟩
    rw [multigraphLapMatrix_apply_of_ne G huv, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hxy_eq

/-- Canonical multigraph complement of `G` at its maximum edge multiplicity `G.maxMultiplicity`,
on vertex set `V(G)` with `G.maxMultiplicity - G.edgeMultiplicity u v` parallel edges between
each pair of distinct vertices `u, v ∈ V(G)`. -/
@[expose, reducible] noncomputable def multigraphCompl {α β : Type*} (G : Graph α β) :
    Graph α (Sym2 α × ℕ) where
  vertexSet := V(G)
  edgeSet := {p | ∃ u ∈ V(G), ∃ v ∈ V(G), u ≠ v ∧ p.1 = s(u, v) ∧
    p.2 < G.maxMultiplicity - G.edgeMultiplicity u v}
  IsLink p u v := u ∈ V(G) ∧ v ∈ V(G) ∧ u ≠ v ∧ p.1 = s(u, v) ∧
    p.2 < G.maxMultiplicity - G.edgeMultiplicity u v
  isLink_symm _ _ := ⟨fun u v ⟨hu, hv, huv, hp1, hp2⟩ ↦
    ⟨hv, hu, huv.symm, hp1.trans Sym2.eq_swap, G.edgeMultiplicity_symm u v ▸ hp2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.2.2.2.1.symm.trans h₂.2.2.2.1) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink _ :=
    ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, v, hu, hv, h⟩, fun ⟨u, v, hu, hv, h⟩ ↦ ⟨u, hu, v, hv, h⟩⟩
  left_mem_of_isLink _ _ _ h := h.1

/-- The multigraph complement `multigraphCompl G` has the same vertex set `V(G)` as `G`. -/
@[simp]
theorem vertexSet_multigraphCompl {α β : Type*} (G : Graph α β) :
    V(multigraphCompl G) = V(G) := rfl

/-- Link characterization in `multigraphCompl G`. -/
@[simp]
theorem isLink_multigraphCompl_iff {α β : Type*} (G : Graph α β) (p : Sym2 α × ℕ) (u v : α) :
    (multigraphCompl G).IsLink p u v ↔
      u ∈ V(G) ∧ v ∈ V(G) ∧ u ≠ v ∧ p.1 = s(u, v) ∧
        p.2 < G.maxMultiplicity - G.edgeMultiplicity u v := Iff.rfl

/-- The multigraph complement `multigraphCompl G` is always loopless. -/
instance instLooplessMultigraphCompl {α β : Type*} (G : Graph α β) :
    (multigraphCompl G).Loopless where
  not_isLoopAt _ _ h := h.2.2.1 rfl

/-- When `V(G)` is finite, the edge set of `multigraphCompl G` is finite. -/
theorem finite_edgeSet_multigraphCompl {α β : Type*} (G : Graph α β) [Finite V(G)] :
    E(multigraphCompl G).Finite := by
  have hV : V(G).Finite := Set.finite_coe_iff.mp inferInstance
  refine ((((hV.prod hV).image (fun q : α × α ↦ s(q.1, q.2))).prod
    (Set.finite_lt_nat G.maxMultiplicity))).subset ?_
  rintro ⟨e, i⟩ ⟨u, hu, v, hv, _, rfl, hi⟩
  exact ⟨⟨(u, v), ⟨hu, hv⟩, rfl⟩, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩

/-- Typeclass instance witnessing `Finite E(multigraphCompl G)` whenever `Finite V(G)`. -/
instance instFiniteEdgeSetMultigraphCompl {α β : Type*} (G : Graph α β) [Finite V(G)] :
    Finite E(multigraphCompl G) :=
  (finite_edgeSet_multigraphCompl G).to_subtype

/-- Between any distinct vertices `u, v ∈ V(G)`, the edge multiplicity in `multigraphCompl G` is
`G.maxMultiplicity - G.edgeMultiplicity u v`. -/
theorem edgeMultiplicity_multigraphCompl {α β : Type*} (G : Graph α β)
    {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) (huv : u ≠ v) :
    (multigraphCompl G).edgeMultiplicity u v = G.maxMultiplicity - G.edgeMultiplicity u v := by
  rw [Graph.edgeMultiplicity_def]
  let m := G.maxMultiplicity - G.edgeMultiplicity u v
  have hset : (multigraphCompl G).linkEdgeSet u v =
      (fun i : Fin m ↦ (s(u, v), i.1)) '' Set.univ := by
    ext ⟨e, k⟩
    simp only [Graph.mem_linkEdgeSet_iff, Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq, m]
    exact ⟨fun ⟨_, _, _, he, hk⟩ ↦ ⟨⟨k, hk⟩, he.symm, rfl⟩,
      fun ⟨i, hi1, hi2⟩ ↦ ⟨hu, hv, huv, hi1.symm, hi2 ▸ i.2⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (fun i j hij ↦ Fin.ext (Prod.mk.inj hij).2),
    Set.ncard_univ, Nat.card_fin]

/-- Complement edge-multiplicity equivalence: for distinct `u, v ∈ V(G)` and any
`k ≤ G.maxMultiplicity`, `G` has `k` edges between `u` and `v` if and only if
`multigraphCompl G` has `G.maxMultiplicity - k` edges between `u` and `v`. -/
theorem edgeMultiplicity_eq_iff_multigraphCompl {α β : Type*} (G : Graph α β) [Finite V(G)]
    {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) (huv : u ≠ v) {k : ℕ}
    (hk : k ≤ G.maxMultiplicity) :
    G.edgeMultiplicity u v = k ↔
      (multigraphCompl G).edgeMultiplicity u v = G.maxMultiplicity - k := by
  rw [edgeMultiplicity_multigraphCompl G hu hv huv]
  have hle := G.edgeMultiplicity_le_maxMultiplicity u v; omega

/-- For every vertex `u : V(G)` of a finite loopless multigraph, the degrees of `u` in `G` and in
`multigraphCompl G` sum to `(|V(G)| - 1) * G.maxMultiplicity`. -/
theorem degree_add_degree_multigraphCompl {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (u : V(G)) :
    G.degree u.1 + (multigraphCompl G).degree u.1 =
      (Fintype.card V(G) - 1) * G.maxMultiplicity := by
  classical
  rw [degree_eq_sum_erase_edgeMultiplicity G u,
    degree_eq_sum_erase_edgeMultiplicity (multigraphCompl G) u, ← Finset.sum_add_distrib]
  calc
    ∑ v ∈ Finset.univ.erase u,
        (G.edgeMultiplicity u.1 v.1 + (multigraphCompl G).edgeMultiplicity u.1 v.1) =
      ∑ _v ∈ Finset.univ.erase u, G.maxMultiplicity := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [edgeMultiplicity_multigraphCompl G u.2 v.2
          (fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h.symm))]
        exact Nat.add_sub_of_le (G.edgeMultiplicity_le_maxMultiplicity u.1 v.1)
    _ = (Fintype.card V(G) - 1) * G.maxMultiplicity := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ u)]

/-- Vertex degree in `multigraphCompl G`: for `u : V(G)`, `(multigraphCompl G).degree u.1` equals
`(|V(G)| - 1) * G.maxMultiplicity - G.degree u.1`. -/
theorem degree_multigraphCompl {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (u : V(G)) :
    (multigraphCompl G).degree u.1 =
      (Fintype.card V(G) - 1) * G.maxMultiplicity - G.degree u.1 := by
  have h := degree_add_degree_multigraphCompl G u; omega

/-- The sum of the Laplacians of `G` and `multigraphCompl G` equals `G.maxMultiplicity` times the
complete simple-graph Laplacian `(⊤ : SimpleGraph V(G)).lapMatrix ℝ`. -/
theorem multigraphLapMatrix_add_compl {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [DecidableEq V(G)] [Finite E(G)] :
    multigraphLapMatrix G + multigraphLapMatrix (multigraphCompl G) =
      (G.maxMultiplicity : ℝ) • (⊤ : SimpleGraph V(G)).lapMatrix ℝ := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have hdeg := congrArg (Nat.cast : ℕ → ℝ) (degree_add_degree_multigraphCompl G x)
    push_cast at hdeg
    change multigraphLapMatrix G x x + multigraphLapMatrix (multigraphCompl G) x x =
      (G.maxMultiplicity : ℝ) * (⊤ : SimpleGraph V(G)).lapMatrix ℝ x x
    rw [multigraphLapMatrix_apply_self G x,
      multigraphLapMatrix_apply_self (multigraphCompl G) x, hdeg,
      PaperLib.SimpleGraph.lapMatrix_apply_same (⊤ : SimpleGraph V(G)) ℝ x,
      SimpleGraph.complete_graph_degree]
    ring
  · have hle := G.edgeMultiplicity_le_maxMultiplicity x.1 y.1
    change multigraphLapMatrix G x y + multigraphLapMatrix (multigraphCompl G) x y =
      (G.maxMultiplicity : ℝ) * (⊤ : SimpleGraph V(G)).lapMatrix ℝ x y
    rw [multigraphLapMatrix_apply_of_ne G hxy,
      multigraphLapMatrix_apply_of_ne (multigraphCompl G) hxy,
      edgeMultiplicity_multigraphCompl G x.2 y.2 (fun h ↦ hxy (Subtype.ext h)), Nat.cast_sub hle,
      PaperLib.SimpleGraph.lapMatrix_top_eq_smul_one_sub_vecMulVec]
    simp [hxy, Matrix.vecMulVec_apply]; ring

/-! ### 3. Complement Laplacian Spectrum and `[0, n * Δ]` Spectral Interval (`main.tex` L184–190) -/

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hTB : ∀ k, T (B k) = lam k • B k := fun k ↦ PiLp.ext fun x ↦ by
    simpa [T, Matrix.toLpLin_apply] using congr_fun (hBeig k) x
  exact hT_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace B hlam hTB

private lemma posSemidef_eigenvalue_nonneg {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) {u : EuclideanSpace ℝ V} (hu : ‖u‖ = 1)
    {μ : ℝ} (heig : A *ᵥ ⇑u = μ • ⇑u) : 0 ≤ μ := by
  have hpsd := hA.dotProduct_mulVec_nonneg ⇑u
  have hu1 : ⇑u ⬝ᵥ ⇑u = 1 := by
    have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hnorm
  simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd

private noncomputable def extendOrthogonalBasis {V : Type*} [Fintype V] [Nonempty V]
    (b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
      (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))ᗮ) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  let n : ℕ := Fintype.card V
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (b ⟨k.val, hk⟩ : EuclideanSpace ℝ V)
    else (1 / Real.sqrt (n : ℝ)) • ones
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp b.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      have horth : ⟪(b ⟨i.val, hi⟩ : EuclideanSpace ℝ V), ones⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨i.val, hi⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right, horth, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (b ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [Real.sq_sqrt hn_pos.le]
  OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge

private lemma extendOrthogonalBasis_apply_lt {V : Type*} [Fintype V] [Nonempty V]
    (b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
      (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))ᗮ)
    {k : Fin (Fintype.card V)} (hk : k.val < Fintype.card V - 1) :
    extendOrthogonalBasis b k = (b ⟨k.val, hk⟩ : EuclideanSpace ℝ V) := by
  dsimp [extendOrthogonalBasis]; rw [OrthonormalBasis.coe_mk]; simp [hk]

private lemma extendOrthogonalBasis_apply_last {V : Type*} [Fintype V] [Nonempty V]
    (b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
      (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))ᗮ)
    {k : Fin (Fintype.card V)} (hk : ¬k.val < Fintype.card V - 1) :
    extendOrthogonalBasis b k =
      (1 / Real.sqrt (Fintype.card V : ℝ)) • WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) := by
  dsimp [extendOrthogonalBasis]; rw [OrthonormalBasis.coe_mk]; simp [hk]

/-- Ascending Laplacian eigenvalues of the multigraph complement `multigraphCompl G`: on a
nonempty finite loopless multigraph, for every `k : Fin (|V(G)| - 1)`, the `(k + 1)`-st ascending
eigenvalue of `multigraphCompl G` equals `|V(G)| * Δ - μ_{|V(G)| - 1 - k}`. -/
theorem multigraphAscEigenvalue_compl {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] [Nonempty V(G)]
    (k : Fin (Fintype.card V(G) - 1)) :
    multigraphAscEigenvalue (multigraphCompl G) ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ =
      (Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ) -
        multigraphAscEigenvalue G ⟨Fintype.card V(G) - 1 - k.1, by omega⟩ := by
  let _ := Classical.decEq V(G)
  let n : ℕ := Fintype.card V(G)
  let Δ : ℝ := (G.maxMultiplicity : ℝ)
  let ones : EuclideanSpace ℝ V(G) := WithLp.toLp 2 (fun _ : V(G) ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V(G)) := (ℝ ∙ ones)ᗮ
  let L : EuclideanSpace ℝ V(G) →ₗ[ℝ] EuclideanSpace ℝ V(G) :=
    Matrix.toEuclideanLin (multigraphLapMatrix G)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_multigraphLapMatrix G)
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones] using congr_fun (multigraphLapMatrix_mulVec_one G) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V(G))
    simpa [ones] using congr_fun (congrArg WithLp.ofLp h0) v₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  have hbW_G : ∀ j : Fin (n - 1),
      multigraphLapMatrix G *ᵥ ⇑(bW j : EuclideanSpace ℝ V(G)) =
        lamW j • ⇑(bW j : EuclideanSpace ℝ V(G)) :=
    fun j ↦ congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
  have htop_W : ∀ v ∈ W, (⊤ : SimpleGraph V(G)).lapMatrix ℝ *ᵥ ⇑v = (n : ℝ) • ⇑v := fun v hv ↦ by
    have hsum0 : ∑ x : V(G), (v : V(G) → ℝ) x = 0 := by
      have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv
      rw [PiLp.inner_apply] at horth; simpa [ones] using horth
    ext i
    rw [PaperLib.SimpleGraph.lapMatrix_top_eq_smul_one_sub_vecMulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    simp [Matrix.vecMulVec_apply, hsum0]
  have hbW_Gc : ∀ j : Fin (n - 1),
      multigraphLapMatrix (multigraphCompl G) *ᵥ ⇑(bW j : EuclideanSpace ℝ V(G)) =
        ((n : ℝ) * Δ - lamW j) • ⇑(bW j : EuclideanSpace ℝ V(G)) := fun j ↦ by
    rw [eq_sub_of_add_eq' (multigraphLapMatrix_add_compl G), Matrix.sub_mulVec,
      Matrix.smul_mulVec, htop_W _ (bW j).2, hbW_G j, smul_smul, mul_comm Δ (n : ℝ), sub_smul]
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦
    posSemidef_eigenvalue_nonneg (posSemidef_multigraphLapMatrix G) (bW.orthonormal.1 j) (hbW_G j)
  have hlamGc_nn : ∀ j : Fin (n - 1), 0 ≤ (n : ℝ) * Δ - lamW j := fun j ↦
    posSemidef_eigenvalue_nonneg (posSemidef_multigraphLapMatrix (multigraphCompl G))
      (bW.orthonormal.1 j) (hbW_Gc j)
  let lamG : Fin n → ℝ := fun r ↦ if hr : r.val < n - 1 then lamW ⟨r.val, hr⟩ else 0
  have hlamG_anti : Antitone lamG := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lamG, hi, hj, ↓reduceDIte]; exact hLW_symm.eigenvalues_antitone hm hij
    · by_cases hi : i.val < n - 1
      · simp only [lamG, hi, hj, ↓reduceDIte]; exact hlamW_nn ⟨i.val, hi⟩
      · simp only [lamG, hi, hj, ↓reduceDIte, le_rfl]
  have heigG : (isHermitian_multigraphLapMatrix G).eigenvalues₀ = lamG :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (isHermitian_multigraphLapMatrix G)
      (extendOrthogonalBasis bW) lamG hlamG_anti fun r ↦ by
        by_cases hr : r.val < n - 1
        · simp only [lamG, hr, ↓reduceDIte]
          rw [extendOrthogonalBasis_apply_lt bW hr]; exact hbW_G ⟨r.val, hr⟩
        · simp only [lamG, hr, ↓reduceDIte, zero_smul]
          rw [extendOrthogonalBasis_apply_last bW hr,
            show (⇑((1 / Real.sqrt (Fintype.card V(G) : ℝ)) •
              WithLp.toLp 2 (fun _ : V(G) ↦ (1 : ℝ))) : V(G) → ℝ) =
              (1 / Real.sqrt (n : ℝ)) • (fun _ ↦ (1 : ℝ)) from rfl,
            Matrix.mulVec_smul, multigraphLapMatrix_mulVec_one G, smul_zero]
  let lamGc : Fin n → ℝ := fun r ↦
    if hr : r.val < n - 1 then (n : ℝ) * Δ - lamW (Fin.revPerm ⟨r.val, hr⟩) else 0
  have hlamGc_anti : Antitone lamGc := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lamGc, hi, hj, ↓reduceDIte]
      exact sub_le_sub_left (hLW_symm.eigenvalues_antitone hm (Fin.rev_le_rev.mpr hij)) _
    · by_cases hi : i.val < n - 1
      · simp only [lamGc, hi, hj, ↓reduceDIte]; exact hlamGc_nn _
      · simp only [lamGc, hi, hj, ↓reduceDIte, le_rfl]
  have heigGc : (isHermitian_multigraphLapMatrix (multigraphCompl G)).eigenvalues₀ = lamGc :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone
      (isHermitian_multigraphLapMatrix (multigraphCompl G))
      (extendOrthogonalBasis (bW.reindex Fin.revPerm)) lamGc hlamGc_anti fun r ↦ by
        by_cases hr : r.val < n - 1
        · have hBGc : extendOrthogonalBasis (bW.reindex Fin.revPerm) r =
              (bW (Fin.revPerm ⟨r.val, hr⟩) : EuclideanSpace ℝ V(G)) := by
            simpa [OrthonormalBasis.reindex_apply, Fin.revPerm_symm] using
              extendOrthogonalBasis_apply_lt (bW.reindex Fin.revPerm) hr
          simp only [lamGc, hr, ↓reduceDIte, hBGc]; exact hbW_Gc (Fin.revPerm ⟨r.val, hr⟩)
        · simp only [lamGc, hr, ↓reduceDIte, zero_smul]
          rw [extendOrthogonalBasis_apply_last (bW.reindex Fin.revPerm) hr,
            show (⇑((1 / Real.sqrt (Fintype.card V(G) : ℝ)) •
              WithLp.toLp 2 (fun _ : V(G) ↦ (1 : ℝ))) : V(G) → ℝ) =
              (1 / Real.sqrt (n : ℝ)) • (fun _ ↦ (1 : ℝ)) from rfl,
            Matrix.mulVec_smul, multigraphLapMatrix_mulVec_one (multigraphCompl G), smul_zero]
  change (isHermitian_multigraphLapMatrix (multigraphCompl G)).eigenvaluesInc
      ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ =
    (n : ℝ) * Δ - (isHermitian_multigraphLapMatrix G).eigenvaluesInc ⟨n - 1 - k.1, by omega⟩
  rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def, heigGc, heigG]
  have hrev_lhs : (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : Fin n).rev.val < n - 1 := by
    simp [Fin.val_rev]; omega
  have hrev_rhs : (⟨n - 1 - k.1, by omega⟩ : Fin n).rev.val < n - 1 := by
    simp only [Fin.val_rev]; have := k.isLt; omega
  dsimp only [lamGc, lamG]
  simp only [hrev_lhs, hrev_rhs, ↓reduceDIte]
  have hidx : Fin.revPerm ⟨(⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : Fin n).rev.val, hrev_lhs⟩ =
      ⟨(⟨n - 1 - k.1, by omega⟩ : Fin n).rev.val, hrev_rhs⟩ := by
    ext; simp only [Fin.revPerm_apply, Fin.val_rev]; have := k.isLt; omega
  rw [hidx]

/-- Every ascending Laplacian eigenvalue of a finite loopless multigraph `G` lies in the closed
interval `[0, |V(G)| * G.maxMultiplicity]`. -/
theorem multigraphAscEigenvalue_mem_Icc {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (k : Fin (Fintype.card V(G))) :
    multigraphAscEigenvalue G k ∈
      Set.Icc 0 ((Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ)) := by
  have hne : Nonempty V(G) := ⟨(Fintype.equivFin V(G)).symm k⟩
  refine ⟨multigraphAscEigenvalue_nonneg G k, ?_⟩
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hk : k = 0 := Fin.ext hk0
    rw [hk, multigraphAscEigenvalue_zero G]; positivity
  · let j : Fin (Fintype.card V(G) - 1) := ⟨Fintype.card V(G) - 1 - k.1, by omega⟩
    have hj : (⟨Fintype.card V(G) - 1 - j.1, by omega⟩ : Fin (Fintype.card V(G))) = k := by
      ext; dsimp [j]; omega
    have hcompl := multigraphAscEigenvalue_compl G j
    have hnn := multigraphAscEigenvalue_nonneg (multigraphCompl G)
      ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
    rw [hj] at hcompl; linarith

end Papers.arxiv_2103_00310
