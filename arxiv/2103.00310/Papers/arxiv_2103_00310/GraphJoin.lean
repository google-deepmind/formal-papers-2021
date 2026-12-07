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

public import PaperLib.Combinatorics.SpectralGraph.LaplacianComplement
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.Analysis.Convex.Karamata
import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues

/-!
# Spanning-Tree Degree Bound and Equality Characterization for Indexed Graph Joins

This module formalizes Section 5.1 ("Product of graphs") of K. V. Chelpanov,
*Alternative proof of upper bound for spanning trees in a graph* (`arXiv:2103.00310v3`).
Given a finite index type `ι` of cardinality at least `2` and a family of nonempty finite simple
graphs `G : ∀ i, SimpleGraph (V i)`, the `n`-fold complete graph join `G₁ ∇ ⋯ ∇ Gₙ` is modeled
canonically by `SimpleGraph.sigmaJoin G` on the dependent sum `Σ i, V i` of total cardinality
`v = Fintype.card (Σ i, V i)`. All results in this module hold unconditionally under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.00310».degree_sigmaJoin`: vertex degree identity
  `(SimpleGraph.sigmaJoin G).degree ⟨i, u⟩ = (v - vᵢ) + (G i).degree u`.
* `Papers.«arxiv-2103.00310».lapMatrix_sigmaSum_eq_blockDiagonal'`: block-diagonal decomposition
  `(SimpleGraph.sigmaSum K).lapMatrix R = Matrix.blockDiagonal' (fun i ↦ (K i).lapMatrix R)`.
* `Papers.«arxiv-2103.00310».card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue`: spectral
  spanning-tree formula
  `τ(SimpleGraph.sigmaJoin G) = v ^ (|ι| - 2) * ∏ i, ∏ j, (v - vᵢ + μᵢ,ⱼ₊₁)`.
* `Papers.«arxiv-2103.00310».prod_shift_ascLapEigenvalue_le_div`,
  `Papers.«arxiv-2103.00310».prod_shift_ascLapEigenvalue_eq_div_iff`: per-factor Schur–Karamata
  shifted eigenvalue-degree product inequality and characterization of equality by `H = ⊥`.
* `Papers.«arxiv-2103.00310».card_spanningTree_sigmaJoin_le`: degree-product upper bound on the
  number of spanning trees of `SimpleGraph.sigmaJoin G`.
* `Papers.«arxiv-2103.00310».card_spanningTree_sigmaJoin_eq_iff`,
  `Papers.«arxiv-2103.00310».sigmaJoin_eq_completeMultipartiteGraph_of_eq`,
  `Papers.«arxiv-2103.00310».card_spanningTree_sigmaJoin_eq_iff_completeMultipartite`: equality
  holds if and only if every factor `G i` is edgeless (`⊥`), equivalently if and only if
  `SimpleGraph.sigmaJoin G` coincides with `completeMultipartiteGraph V`.
* `Papers.«arxiv-2103.00310».completeBipartite_two_two_sigmaJoin_witness`,
  `Papers.«arxiv-2103.00310».top_join_bot_two_two_sigmaJoin_strict_witness`: concrete `4`-vertex
  equality (`4 = 4` on `K₂,₂`) and strict-inequality (`8 < 9` on `K₂ ∇ K̄₂`) witnesses.

## Source correspondence

`main.tex`, Section 5.1 (`L228–254`):
* Definition of `G₁ ∇ ⋯ ∇ Gₙ` (`L230–237`): modeled on `SimpleGraph.sigmaJoin`, with vertex-degree
  and complement-sum Laplacian structure in `degree_sigmaJoin` and
  `lapMatrix_sigmaSum_eq_blockDiagonal'`.
* Spectral spanning-tree formula for `G₁ ∇ ⋯ ∇ Gₙ` (`L239–242`):
  `card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue`.
* Per-factor shifted eigenvalue-degree product estimate (`L244`):
  `prod_shift_ascLapEigenvalue_le_div` and `prod_shift_ascLapEigenvalue_eq_div_iff`.
* Theorem 5.1 (`L245–250`): `card_spanningTree_sigmaJoin_le`.
* Remark on equality (`L252–254`): `card_spanningTree_sigmaJoin_eq_iff`,
  `sigmaJoin_eq_completeMultipartiteGraph_of_eq`, and
  `card_spanningTree_sigmaJoin_eq_iff_completeMultipartite`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00310

/-! ### 1. Vertex Degrees and Block-Diagonal Laplacian of Indexed Sums and Joins -/

section DegreesAndLaplacian

private noncomputable def sigmaSumNeighborEquiv {ι : Type*} {V : ι → Type*}
    (K : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i) :
    (SimpleGraph.sigmaSum K).neighborSet ⟨i, u⟩ ≃ (K i).neighborSet u := by
  classical
  refine
    { toFun := fun x ↦
        ⟨if h : x.1.1 = i then cast (congrArg V h) x.1.2 else u, ?_⟩
      invFun := fun y ↦ ⟨⟨i, y.1⟩, SimpleGraph.sigmaSum_adj_mk_same.mpr y.2⟩
      left_inv := fun x ↦ ?_
      right_inv := fun _ ↦ by simp }
  · rcases x with ⟨⟨j, v⟩, hadj⟩
    obtain ⟨h, hrel⟩ := SimpleGraph.sigmaSum_adj.mp hadj
    dsimp at h hrel
    cases h
    simpa using hrel
  · rcases x with ⟨⟨j, v⟩, hadj⟩
    obtain ⟨h, _⟩ := SimpleGraph.sigmaSum_adj.mp hadj
    dsimp at h
    cases h
    simp

private lemma degree_sigmaSum {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (K : ∀ i, SimpleGraph (V i)) [DecidableRel (SimpleGraph.sigmaSum K).Adj]
    (i : ι) [DecidableRel (K i).Adj] (u : V i) :
    (SimpleGraph.sigmaSum K).degree ⟨i, u⟩ = (K i).degree u := by
  rw [← (SimpleGraph.sigmaSum K).card_neighborSet_eq_degree, ← (K i).card_neighborSet_eq_degree]
  exact Fintype.card_congr (sigmaSumNeighborEquiv K i u)

private noncomputable def sigmaJoinNeighborEquiv {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i) :
    (SimpleGraph.sigmaJoin G).neighborSet ⟨i, u⟩ ≃
      { x : Σ k, V k // x.1 ≠ i } ⊕ (G i).neighborSet u := by
  classical
  refine
    { toFun := fun x ↦
        if h : x.1.1 = i then
          Sum.inr ⟨h ▸ x.1.2, by
            rcases x with ⟨⟨j, v⟩, hadj⟩
            dsimp at h
            subst h
            exact SimpleGraph.sigmaJoin_adj_mk_same.mp hadj⟩
        else
          Sum.inl ⟨x.1, h⟩
      invFun := fun s ↦
        match s with
        | Sum.inl x => ⟨x.1, SimpleGraph.sigmaJoin_adj.mpr (Or.inl x.2.symm)⟩
        | Sum.inr y => ⟨⟨i, y.1⟩, SimpleGraph.sigmaJoin_adj_mk_same.mpr y.2⟩
      left_inv := fun x ↦ ?_
      right_inv := fun s ↦ ?_ }
  · rcases x with ⟨⟨j, v⟩, hadj⟩
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  · rcases s with ⟨⟨j, v⟩, hj⟩ | ⟨v, hv⟩
    · simp [hj]
    · simp

private def sigmaFiberEquiv {ι : Type*} (V : ι → Type*) (i : ι) :
    { x : Σ k, V k // x.1 = i } ≃ V i where
  toFun x := x.2 ▸ x.1.2
  invFun v := ⟨⟨i, v⟩, rfl⟩
  left_inv x := by
    rcases x with ⟨⟨j, v⟩, rfl⟩
    rfl
  right_inv _ := rfl

/-- In the indexed graph join `SimpleGraph.sigmaJoin G`, the degree of vertex `⟨i, u⟩` equals the
number of vertices outside fiber `i` plus the degree of `u` inside `G i`. -/
theorem degree_sigmaJoin {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [DecidableRel (SimpleGraph.sigmaJoin G).Adj]
    (i : ι) [DecidableRel (G i).Adj] (u : V i) :
    (SimpleGraph.sigmaJoin G).degree ⟨i, u⟩ =
      (Fintype.card (Σ k, V k) - Fintype.card (V i)) + (G i).degree u := by
  classical
  rw [← (SimpleGraph.sigmaJoin G).card_neighborSet_eq_degree, ← (G i).card_neighborSet_eq_degree,
    Fintype.card_congr (sigmaJoinNeighborEquiv G i u), Fintype.card_sum]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_congr (sigmaFiberEquiv V i)]

/-- Over any `AddGroupWithOne R`, the combinatorial Laplacian of an indexed disjoint sum
`SimpleGraph.sigmaSum K` is the block-diagonal matrix `Matrix.blockDiagonal'` of the fiber
Laplacians `(K i).lapMatrix R`. -/
theorem lapMatrix_sigmaSum_eq_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (R : Type*) [AddGroupWithOne R] (K : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (K i).Adj] [DecidableRel (SimpleGraph.sigmaSum K).Adj] :
    (SimpleGraph.sigmaSum K).lapMatrix R = Matrix.blockDiagonal' (fun i ↦ (K i).lapMatrix R) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    by_cases huv : u = v
    · subst huv
      rw [PaperLib.SimpleGraph.lapMatrix_apply_same (SimpleGraph.sigmaSum K) R ⟨i, u⟩,
        degree_sigmaSum, Matrix.blockDiagonal'_apply_eq,
        PaperLib.SimpleGraph.lapMatrix_apply_same (K i) R u]
    · have hne : (⟨i, u⟩ : Σ k, V k) ≠ ⟨i, v⟩ :=
        fun h ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [Matrix.blockDiagonal'_apply_eq]
      by_cases hadj : (K i).Adj u v
      · have hsadj : (SimpleGraph.sigmaSum K).Adj ⟨i, u⟩ ⟨i, v⟩ :=
          SimpleGraph.sigmaSum_adj_mk_same.mpr hadj
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
          hne, huv, hadj, hsadj]
      · have hsadj : ¬(SimpleGraph.sigmaSum K).Adj ⟨i, u⟩ ⟨i, v⟩ := by
          simpa [SimpleGraph.sigmaSum_adj_mk_same] using hadj
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
          hne, huv, hadj, hsadj]
  · have hne : (⟨i, u⟩ : Σ k, V k) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    have hsadj : ¬(SimpleGraph.sigmaSum K).Adj ⟨i, u⟩ ⟨j, v⟩ := by
      rw [SimpleGraph.sigmaSum_adj]
      rintro ⟨h, _⟩
      exact hij h
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hne, hsadj]

end DegreesAndLaplacian

/-! ### 2. Laplacian Eigenvalues and Spanning Trees of Indexed Graph Joins -/

section JoinSpectrumAndTrees

private lemma multiset_map_fin_eq_zero_cons_tail {α : Type*} {m : ℕ} (hm : 0 < m)
    (f : Fin m → α) :
    Multiset.map f Finset.univ.val =
      f ⟨0, hm⟩ ::ₘ
        Multiset.map (fun j : Fin (m - 1) ↦ f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
          Finset.univ.val := by
  rcases m with _ | d
  · cases hm
  · have huniv :
        (Finset.univ : Finset (Fin (d + 1))).val =
          (0 : Fin (d + 1)) ::ₘ Multiset.map (Fin.succEmb d) Finset.univ.val := by
      rw [Fin.univ_succ, Finset.cons_val, Finset.map_val]
      rfl
    rw [huniv, Multiset.map_cons, Multiset.map_map]
    rfl

private lemma roots_charpoly_lapMatrix_eq_zero_cons {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    (H.lapMatrix ℝ).charpoly.roots =
      0 ::ₘ Multiset.map
        (fun j : Fin (Fintype.card W - 1) ↦
          H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
        Finset.univ.val := by
  have hroots := (H.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues₀
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] at hroots
  have hperm :
      Multiset.map (H.isHermitian_lapMatrix ℝ).eigenvalues₀ Finset.univ.val =
        Multiset.map H.ascLapEigenvalue Finset.univ.val := by
    have hmap : Multiset.map (⇑Fin.revPerm) (Finset.univ : Finset (Fin (Fintype.card W))).val =
        Finset.univ.val :=
      congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
    calc
      Multiset.map (H.isHermitian_lapMatrix ℝ).eigenvalues₀ Finset.univ.val
          = Multiset.map (H.isHermitian_lapMatrix ℝ).eigenvalues₀
              (Multiset.map (⇑Fin.revPerm) Finset.univ.val) := by rw [hmap]
      _ = Multiset.map H.ascLapEigenvalue Finset.univ.val := by
            rw [Multiset.map_map]
            refine Multiset.map_congr rfl fun k _ ↦ ?_
            exact (H.ascLapEigenvalue_apply k).symm
  rw [hroots, hperm, multiset_map_fin_eq_zero_cons_tail Fintype.card_pos H.ascLapEigenvalue,
    H.ascLapEigenvalue_zero]

private lemma erase_zero_roots_charpoly_lapMatrix {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    (H.lapMatrix ℝ).charpoly.roots.erase 0 =
      Multiset.map
        (fun j : Fin (Fintype.card W - 1) ↦
          H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
        Finset.univ.val := by
  rw [roots_charpoly_lapMatrix_eq_zero_cons, Multiset.erase_cons_head]

private lemma tail_ascLapEigenvalue_compl_multiset {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) :
    Multiset.map
        (fun j : Fin (Fintype.card W - 1) ↦
          Hᶜ.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
        Finset.univ.val =
      (Multiset.map
        (fun j : Fin (Fintype.card W - 1) ↦
          H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
        Finset.univ.val).map (fun x ↦ (Fintype.card W : ℝ) - x) := by
  have hmap : Multiset.map (⇑Fin.revPerm) (Finset.univ : Finset (Fin (Fintype.card W - 1))).val =
      Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
  conv_rhs => rw [← hmap]
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  rw [PaperLib.SimpleGraph.ascLapEigenvalue_compl H k]
  congr 1
  refine congrArg H.ascLapEigenvalue (Fin.ext ?_)
  dsimp [Fin.revPerm, Fin.rev]
  omega

private noncomputable def ascEigenTail {W : Type*} [Fintype W] (H : SimpleGraph W) : Multiset ℝ :=
  Multiset.map
    (fun j : Fin (Fintype.card W - 1) ↦
      H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
    Finset.univ.val

/-- For any family of nonempty finite simple graphs `G : ∀ i, SimpleGraph (V i)` indexed by a
finite type `ι` with `2 ≤ Fintype.card ι`, the number of spanning trees of the complete graph join
`SimpleGraph.sigmaJoin G` equals
`v ^ (|ι| - 2) * ∏ i, ∏ j, (v - vᵢ + (G i).ascLapEigenvalue (j + 1))`, where
`v = Fintype.card (Σ i, V i)` and `vᵢ = Fintype.card (V i)`. -/
theorem card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (G : ∀ i, SimpleGraph (V i))
    (hr : 2 ≤ Fintype.card ι) :
    (Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree : ℝ) =
      (Fintype.card (Σ i, V i) : ℝ) ^ (Fintype.card ι - 2) *
        ∏ i : ι, ∏ j : Fin (Fintype.card (V i) - 1),
          ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) +
            (G i).ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := by
  classical
  have hι_pos : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hι_pos
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty (Σ i, V i) := ⟨⟨i₀, Classical.arbitrary (V i₀)⟩⟩
  let J : SimpleGraph (Σ i, V i) := SimpleGraph.sigmaJoin G
  let v : ℕ := Fintype.card (Σ i, V i)
  have hJ_tail_inv : ascEigenTail J = (ascEigenTail Jᶜ).map (fun y ↦ (v : ℝ) - y) := by
    rw [ascEigenTail, ascEigenTail, tail_ascLapEigenvalue_compl_multiset J, Multiset.map_map]
    simp [Function.comp_def, v]
  have hJc_lap : Jᶜ.lapMatrix ℝ = Matrix.blockDiagonal' (fun i ↦ (G i)ᶜ.lapMatrix ℝ) := by
    have hcompl : Jᶜ = SimpleGraph.sigmaSum (fun i ↦ (G i)ᶜ) := SimpleGraph.compl_sigmaJoin G
    have hlap : Jᶜ.lapMatrix ℝ = (SimpleGraph.sigmaSum (fun i ↦ (G i)ᶜ)).lapMatrix ℝ := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [PaperLib.SimpleGraph.lapMatrix_apply_same]
        congr 1
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun w ↦ by simp [hcompl]))
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hab, SimpleGraph.adjMatrix_apply,
          hcompl]
    rw [hlap, lapMatrix_sigmaSum_eq_blockDiagonal' ℝ (fun i ↦ (G i)ᶜ)]
  have hJc_roots :
      (Jᶜ.lapMatrix ℝ).charpoly.roots =
        Multiset.replicate (Fintype.card ι) 0 +
          ∑ i : ι, (ascEigenTail (G i)).map (fun x ↦ (Fintype.card (V i) : ℝ) - x) := by
    rw [hJc_lap, Matrix.roots_charpoly_blockDiagonal']
    have hach : ∀ i : ι, ((G i)ᶜ.lapMatrix ℝ).charpoly.roots =
        ({(0 : ℝ)} : Multiset ℝ) +
          (ascEigenTail (G i)).map (fun x ↦ (Fintype.card (V i) : ℝ) - x) := fun i ↦ by
      rw [roots_charpoly_lapMatrix_eq_zero_cons (G i)ᶜ,
        tail_ascLapEigenvalue_compl_multiset (G i), Multiset.singleton_add]
      rfl
    simp_rw [hach]
    have hrep_sum :
        (∑ _i : ι, ({(0 : ℝ)} : Multiset ℝ)) = Multiset.replicate (Fintype.card ι) 0 := by
      rw [Finset.sum_const, Finset.card_univ]
      ext x
      by_cases hx : x = 0 <;> simp [hx, Ne.symm, Multiset.count_replicate]
    rw [Finset.sum_add_distrib, hrep_sum]
  have hrep : Multiset.replicate (Fintype.card ι) (0 : ℝ) =
      0 ::ₘ Multiset.replicate (Fintype.card ι - 1) 0 := by
    conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega]
    exact Multiset.replicate_succ 0 (Fintype.card ι - 1)
  have hJc_tail :
      ascEigenTail Jᶜ =
        Multiset.replicate (Fintype.card ι - 1) 0 +
          ∑ i : ι, (ascEigenTail (G i)).map (fun x ↦ (Fintype.card (V i) : ℝ) - x) := by
    rw [ascEigenTail, ← erase_zero_roots_charpoly_lapMatrix Jᶜ, hJc_roots, hrep, Multiset.cons_add,
      Multiset.erase_cons_head]
  have hJ_tail :
      ascEigenTail J =
        Multiset.replicate (Fintype.card ι - 1) (v : ℝ) +
          ∑ i : ι, (ascEigenTail (G i)).map (fun x ↦ (v : ℝ) - (Fintype.card (V i) : ℝ) + x) := by
    have hmap_sum : ∀ s : Finset ι, ∀ f : ι → Multiset ℝ, ∀ g : ℝ → ℝ,
        (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := fun s f g ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [ha, ih]
    rw [hJ_tail_inv, hJc_tail, Multiset.map_add, Multiset.map_replicate, sub_zero, hmap_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ ↦ ?_
    simp only [Function.comp_apply]
    ring
  have hprod_tail :
      (∏ k : Fin (v - 1), J.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) =
        (v : ℝ) ^ (Fintype.card ι - 1) *
          ∏ i : ι, ∏ j : Fin (Fintype.card (V i) - 1),
            ((v : ℝ) - (Fintype.card (V i) : ℝ) +
              (G i).ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := by
    change (ascEigenTail J).prod = _
    rw [hJ_tail, Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [ascEigenTail, Multiset.map_map, Function.comp_def]
    rfl
  have hkirch := PaperLib.SimpleGraph.card_spanningTree_mul_card_eq_prod_ascLapEigenvalue J
  change (Fintype.card J.SpanningTree : ℝ) * (v : ℝ) = _ at hkirch
  rw [hprod_tail] at hkirch
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : (v : ℝ) ^ (Fintype.card ι - 1) = (v : ℝ) ^ (Fintype.card ι - 2) * (v : ℝ) := by
    rw [← pow_succ, show Fintype.card ι - 2 + 1 = Fintype.card ι - 1 by omega]
  refine mul_right_cancel₀ hv_ne ?_
  rw [hkirch, hpow]
  ring

end JoinSpectrumAndTrees

/-! ### 3. Shifted Eigenvalue-Degree Product Bound and Equality Criterion -/

section ShiftedProductBound

private lemma prod_fin_eq_zero_mul_tail {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    (∏ k : Fin m, f k) =
      f ⟨0, hm⟩ * ∏ j : Fin (m - 1), f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
  rcases m with _ | d
  · cases hm
  · exact Fin.prod_univ_succ f

private lemma shift_deg_majorizedBy_shift_ascLapEigenvalue {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (e : Fin (Fintype.card W) ≃ W) (c : ℝ) :
    TauCeti.MajorizedBy (fun k ↦ c + (H.degree (e k) : ℝ))
      (fun k ↦ c + H.ascLapEigenvalue k) :=
  TauCeti.MajorizedBy.add_of_monotone monotone_const H.ascLapEigenvalue_mono
    (TauCeti.MajorizedBy.refl _)
    (PaperLib.SimpleGraph.deg_majorizedBy_ascLapEigenvalue H e)

/-- For any nonempty finite simple graph `H` and positive shift `0 < c`, the product of
`c + H.ascLapEigenvalue (j + 1)` over the `|W| - 1` nontrivial Laplacian eigenvalues is bounded
above by `(∏ w : W, (c + H.degree w)) / c`. -/
theorem prod_shift_ascLapEigenvalue_le_div {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {c : ℝ} (hc : 0 < c) :
    ∏ j : Fin (Fintype.card W - 1),
        (c + H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) ≤
      (∏ w : W, (c + (H.degree w : ℝ))) / c := by
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  have hmaj := shift_deg_majorizedBy_shift_ascLapEigenvalue H e c
  have hy_pos : ∀ k : Fin (Fintype.card W), 0 < c + H.ascLapEigenvalue k := fun k ↦
    add_pos_of_pos_of_nonneg hc (H.ascLapEigenvalue_nonneg k)
  have hprod := Convex.prod_le_prod_of_majorizedBy hmaj hy_pos
  rw [Equiv.prod_comp e (fun w ↦ c + (H.degree w : ℝ)),
    prod_fin_eq_zero_mul_tail Fintype.card_pos, H.ascLapEigenvalue_zero, add_zero,
    mul_comm c] at hprod
  exact (le_div_iff₀ hc).mpr hprod

/-- For any nonempty finite simple graph `H` and positive shift `0 < c`, equality holds in
`prod_shift_ascLapEigenvalue_le_div` if and only if `H` is edgeless (`H = ⊥`). -/
theorem prod_shift_ascLapEigenvalue_eq_div_iff {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {c : ℝ} (hc : 0 < c) :
    ∏ j : Fin (Fintype.card W - 1),
        (c + H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) =
      (∏ w : W, (c + (H.degree w : ℝ))) / c ↔ H = ⊥ := by
  constructor
  · intro heq
    let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    have hmaj := shift_deg_majorizedBy_shift_ascLapEigenvalue H e c
    have hy_pos : ∀ k : Fin (Fintype.card W), 0 < c + H.ascLapEigenvalue k := fun k ↦
      add_pos_of_pos_of_nonneg hc (H.ascLapEigenvalue_nonneg k)
    have hprod_eq :
        (∏ k : Fin (Fintype.card W), (c + H.ascLapEigenvalue k)) =
          ∏ k : Fin (Fintype.card W), (c + (H.degree (e k) : ℝ)) := by
      rw [Equiv.prod_comp e (fun w ↦ c + (H.degree w : ℝ)),
        prod_fin_eq_zero_mul_tail Fintype.card_pos, H.ascLapEigenvalue_zero, add_zero, mul_comm c]
      exact (eq_div_iff hc.ne').mp heq
    obtain ⟨σ, hσ⟩ :=
      (Convex.prod_eq_prod_iff_exists_perm_of_majorizedBy hmaj hy_pos).mp hprod_eq
    have hdeg_eq : ∀ k : Fin (Fintype.card W),
        (H.degree (e k) : ℝ) = H.ascLapEigenvalue (σ k) := fun k ↦ by
      have hk := congrFun hσ k
      dsimp at hk
      linarith
    have hsq_eq : ∑ w : W, (H.degree w : ℝ) ^ 2 =
        ∑ k : Fin (Fintype.card W), H.ascLapEigenvalue k ^ 2 := by
      rw [← Equiv.sum_comp e (fun w ↦ (H.degree w : ℝ) ^ 2)]
      simp_rw [hdeg_eq]
      exact Equiv.sum_comp σ (fun k ↦ H.ascLapEigenvalue k ^ 2)
    have htr_sq := PaperLib.SimpleGraph.sum_sq_ascLapEigenvalue_eq_sum_degree_sq_add_degree H
    rw [Finset.sum_add_distrib, ← hsq_eq] at htr_sq
    have hsum_deg_zero : ∑ w : W, (H.degree w : ℝ) = 0 := by linarith
    have hdeg_zero : ∀ w : W, H.degree w = 0 := fun w ↦ by
      have hw0 : (H.degree w : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Nat.cast_nonneg (H.degree u)).mp
          hsum_deg_zero w (Finset.mem_univ w)
      exact Nat.cast_eq_zero.mp hw0
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    have hpos : 0 < H.degree u := (H.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
    have hzero := hdeg_zero u
    omega
  · rintro rfl
    have hbot_deg : ∀ w : W, (⊥ : SimpleGraph W).degree w = 0 := fun w ↦ by
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      simp
    simp only [PaperLib.SimpleGraph.ascLapEigenvalue_bot, add_zero, hbot_deg, Nat.cast_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rcases m_eq : Fintype.card W with _ | d
    · exact absurd m_eq Fintype.card_ne_zero
    · rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hc.ne']

end ShiftedProductBound

/-! ### 4. Degree Upper Bound and Complete-Multipartite Equality Characterization -/

section MainJoinTheorem

private lemma card_part_lt_card_sigma {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (hr : 2 ≤ Fintype.card ι) (i : ι) :
    Fintype.card (V i) < Fintype.card (Σ k, V k) := by
  classical
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hji⟩ := exists_ne i
  have hpair : Fintype.card (V i) + Fintype.card (V j) ≤ ∑ k : ι, Fintype.card (V k) := by
    simpa [Finset.sum_pair hji.symm] using
      Finset.sum_le_univ_sum_of_nonneg (f := fun k ↦ Fintype.card (V k)) (fun _ ↦ Nat.zero_le _)
        (s := {i, j})
  have hj_pos : 1 ≤ Fintype.card (V j) := Fintype.card_pos
  rw [Fintype.card_sigma]
  omega

private lemma sub_card_part_pos {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (hr : 2 ≤ Fintype.card ι) (i : ι) :
    0 < (Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) :=
  sub_pos.mpr (Nat.cast_lt.mpr (card_part_lt_card_sigma hr i))

private lemma prod_div_eq_prod_sigma_degree {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (G : ∀ i, SimpleGraph (V i))
    [DecidableRel (SimpleGraph.sigmaJoin G).Adj] [∀ i, DecidableRel (G i).Adj]
    (hr : 2 ≤ Fintype.card ι) :
    (∏ i : ι,
        ((∏ u : V i,
            ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) +
              ((G i).degree u : ℝ))) /
          ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ)))) =
      (∏ u : Σ i, V i, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
        ∏ i : ι, ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ)) := by
  rw [Finset.prod_div_distrib, Fintype.prod_sigma]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  have hle : Fintype.card (V i) ≤ Fintype.card (Σ k, V k) :=
    (card_part_lt_card_sigma hr i).le
  rw [degree_sigmaJoin G i u, Nat.cast_add, Nat.cast_sub hle]

private lemma prod_eq_prod_iff_of_pos_of_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 < a i) (hle : ∀ i ∈ s, a i ≤ b i) :
    ∏ i ∈ s, a i = ∏ i ∈ s, b i ↔ ∀ i ∈ s, a i = b i := by
  classical
  refine ⟨fun heq i hi ↦ ?_, fun h ↦ Finset.prod_congr rfl h⟩
  by_contra hne
  have hlt : a i < b i := lt_of_le_of_ne (hle i hi) hne
  have hpos_rest : 0 < ∏ j ∈ s.erase i, a j :=
    Finset.prod_pos fun j hj ↦ ha j (Finset.mem_of_mem_erase hj)
  have hle_rest : ∏ j ∈ s.erase i, a j ≤ ∏ j ∈ s.erase i, b j :=
    Finset.prod_le_prod₀ (fun j hj ↦ (ha j (Finset.mem_of_mem_erase hj)).le)
      (fun j hj ↦ hle j (Finset.mem_of_mem_erase hj))
  have hb_nonneg : 0 ≤ b i := (ha i hi).le.trans (hle i hi)
  have hstrict :
      a i * ∏ j ∈ s.erase i, a j < b i * ∏ j ∈ s.erase i, b j :=
    (mul_lt_mul_of_pos_right hlt hpos_rest).trans_le (mul_le_mul_of_nonneg_left hle_rest hb_nonneg)
  rw [Finset.mul_prod_erase s a hi, Finset.mul_prod_erase s b hi] at hstrict
  exact hstrict.ne heq

/-- For any family of nonempty finite simple graphs `G : ∀ i, SimpleGraph (V i)` indexed by a
finite type `ι` with `2 ≤ Fintype.card ι`, the number of spanning trees of the complete graph join
`SimpleGraph.sigmaJoin G` is bounded above by
`v ^ (|ι| - 2) * (∏ u, d_G(u)) / ∏ i, (v - vᵢ)`, where `v = Fintype.card (Σ i, V i)` and
`vᵢ = Fintype.card (V i)`. -/
theorem card_spanningTree_sigmaJoin_le {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (G : ∀ i, SimpleGraph (V i))
    [DecidableRel (SimpleGraph.sigmaJoin G).Adj] (hr : 2 ≤ Fintype.card ι) :
    (Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree : ℝ) ≤
      (Fintype.card (Σ i, V i) : ℝ) ^ (Fintype.card ι - 2) *
        ((∏ u : Σ i, V i, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
          ∏ i : ι, ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ))) := by
  classical
  rw [card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue G hr,
    ← prod_div_eq_prod_sigma_degree G hr]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦
    add_nonneg (sub_card_part_pos hr i).le ((G i).ascLapEigenvalue_nonneg _)) ?_
  intro i _
  exact prod_shift_ascLapEigenvalue_le_div (G i) (sub_card_part_pos hr i)

/-- Equality holds in `card_spanningTree_sigmaJoin_le` if and only if every factor graph `G i` is
edgeless (`G i = ⊥`). -/
theorem card_spanningTree_sigmaJoin_eq_iff {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (G : ∀ i, SimpleGraph (V i))
    [DecidableRel (SimpleGraph.sigmaJoin G).Adj] (hr : 2 ≤ Fintype.card ι) :
    (Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree : ℝ) =
        (Fintype.card (Σ i, V i) : ℝ) ^ (Fintype.card ι - 2) *
          ((∏ u : Σ i, V i, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
            ∏ i : ι, ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ))) ↔
      ∀ i : ι, G i = ⊥ := by
  classical
  have hι_pos : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hι_pos
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (V i₀))
  have : Nonempty (Σ i, V i) := ⟨⟨i₀, v₀⟩⟩
  have hv_pos : 0 < (Fintype.card (Σ i, V i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_ne : ((Fintype.card (Σ i, V i) : ℝ) ^ (Fintype.card ι - 2)) ≠ 0 :=
    (pow_pos hv_pos _).ne'
  rw [card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue G hr,
    ← prod_div_eq_prod_sigma_degree G hr, mul_right_inj' hpow_ne]
  have ha_pos : ∀ i ∈ (Finset.univ : Finset ι),
      0 < ∏ j : Fin (Fintype.card (V i) - 1),
        ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) +
          (G i).ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := fun i _ ↦
    Finset.prod_pos fun j _ ↦
      add_pos_of_pos_of_nonneg (sub_card_part_pos hr i) ((G i).ascLapEigenvalue_nonneg _)
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      (∏ j : Fin (Fintype.card (V i) - 1),
        ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) +
          (G i).ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) ≤
        (∏ u : V i,
            ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) +
              ((G i).degree u : ℝ))) /
          ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ)) := fun i _ ↦
    prod_shift_ascLapEigenvalue_le_div (G i) (sub_card_part_pos hr i)
  rw [prod_eq_prod_iff_of_pos_of_le Finset.univ ha_pos hle]
  exact ⟨fun h i ↦
      (prod_shift_ascLapEigenvalue_eq_div_iff (G i) (sub_card_part_pos hr i)).mp
        (h i (Finset.mem_univ i)),
    fun h i _ ↦
      (prod_shift_ascLapEigenvalue_eq_div_iff (G i) (sub_card_part_pos hr i)).mpr (h i)⟩

/-- Whenever equality holds in `card_spanningTree_sigmaJoin_le`, the indexed graph join
`SimpleGraph.sigmaJoin G` is the complete multipartite graph
`SimpleGraph.completeMultipartiteGraph V`. -/
theorem sigmaJoin_eq_completeMultipartiteGraph_of_eq {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i, SimpleGraph (V i)) [DecidableRel (SimpleGraph.sigmaJoin G).Adj]
    (hr : 2 ≤ Fintype.card ι)
    (heq : (Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree : ℝ) =
      (Fintype.card (Σ i, V i) : ℝ) ^ (Fintype.card ι - 2) *
        ((∏ u : Σ i, V i, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
          ∏ i : ι, ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ)))) :
    SimpleGraph.sigmaJoin G = SimpleGraph.completeMultipartiteGraph V := by
  have hbot : G = fun _ ↦ ⊥ := funext ((card_spanningTree_sigmaJoin_eq_iff G hr).mp heq)
  rw [hbot, SimpleGraph.sigmaJoin_bot]

/-- Equality holds in `card_spanningTree_sigmaJoin_le` if and only if `SimpleGraph.sigmaJoin G` is
the complete multipartite graph `SimpleGraph.completeMultipartiteGraph V`. -/
theorem card_spanningTree_sigmaJoin_eq_iff_completeMultipartite {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i, SimpleGraph (V i)) [DecidableRel (SimpleGraph.sigmaJoin G).Adj]
    (hr : 2 ≤ Fintype.card ι) :
    (Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree : ℝ) =
        (Fintype.card (Σ i, V i) : ℝ) ^ (Fintype.card ι - 2) *
          ((∏ u : Σ i, V i, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
            ∏ i : ι, ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ))) ↔
      SimpleGraph.sigmaJoin G = SimpleGraph.completeMultipartiteGraph V := by
  rw [card_spanningTree_sigmaJoin_eq_iff G hr]
  refine ⟨fun h ↦ by simp [funext h, SimpleGraph.sigmaJoin_bot], fun h i ↦ ?_⟩
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hcm : (SimpleGraph.completeMultipartiteGraph V).Adj ⟨i, u⟩ ⟨i, v⟩ := by
    rw [← h]
    exact SimpleGraph.sigmaJoin_adj_mk_same.mpr hadj
  exact hcm rfl

end MainJoinTheorem

/-! ### 5. Concrete Non-Vacuity and Strictness Witnesses -/

section Witnesses

/-- Concrete equality witness on `K₂,₂ = K̄₂ ∇ K̄₂` (`ι = Fin 2`, `V _ = Fin 2`, `G _ = ⊥`):
both the spanning-tree count and the degree upper bound equal `4`, and `SimpleGraph.sigmaJoin G`
equals `SimpleGraph.completeMultipartiteGraph (fun _ : Fin 2 ↦ Fin 2)`. -/
theorem completeBipartite_two_two_sigmaJoin_witness :
    let G : ∀ _ : Fin 2, SimpleGraph (Fin 2) := fun _ ↦ ⊥
    have _ : DecidableRel (SimpleGraph.sigmaJoin G).Adj := Classical.decRel _
    Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree = 4 ∧
      (Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) ^ (Fintype.card (Fin 2) - 2) *
          ((∏ u : Σ _ : Fin 2, Fin 2, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
            ∏ _i : Fin 2,
              ((Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) - (Fintype.card (Fin 2) : ℝ))) = 4 ∧
      SimpleGraph.sigmaJoin G =
        SimpleGraph.completeMultipartiteGraph (fun _ : Fin 2 ↦ Fin 2) := by
  intro G _
  have htrees_real : (Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree : ℝ) = 4 := by
    rw [card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue G (by decide)]
    simp only [G, PaperLib.SimpleGraph.ascLapEigenvalue_bot]
    norm_num [Fin.prod_univ_two]
  have htrees : Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree = 4 := by
    exact_mod_cast htrees_real
  have hrhs :
      (Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) ^ (Fintype.card (Fin 2) - 2) *
          ((∏ u : Σ _ : Fin 2, Fin 2, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
            ∏ _i : Fin 2,
              ((Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) - (Fintype.card (Fin 2) : ℝ))) = 4 := by
    have heq := (card_spanningTree_sigmaJoin_eq_iff G (by decide)).mpr (fun _ ↦ rfl)
    linarith
  refine ⟨htrees, hrhs, ?_⟩
  exact sigmaJoin_eq_completeMultipartiteGraph_of_eq G (by decide) (htrees_real.trans hrhs.symm)

/-- Concrete strict-inequality witness on `K₂ ∇ K̄₂` (`ι = Fin 2`, `V _ = Fin 2`, `G 0 = ⊤`,
`G 1 = ⊥`): `SimpleGraph.sigmaJoin G` has exactly `8` spanning trees, the degree upper bound
evaluates to `9`, and strict inequality `8 < 9` holds. -/
theorem top_join_bot_two_two_sigmaJoin_strict_witness :
    let G : ∀ _ : Fin 2, SimpleGraph (Fin 2) := ![⊤, ⊥]
    have _ : DecidableRel (SimpleGraph.sigmaJoin G).Adj := Classical.decRel _
    Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree = 8 ∧
      (Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) ^ (Fintype.card (Fin 2) - 2) *
          ((∏ u : Σ _ : Fin 2, Fin 2, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
            ∏ _i : Fin 2,
              ((Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) - (Fintype.card (Fin 2) : ℝ))) = 9 ∧
      (Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree : ℝ) <
        (Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) ^ (Fintype.card (Fin 2) - 2) *
          ((∏ u : Σ _ : Fin 2, Fin 2, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
            ∏ _i : Fin 2,
              ((Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) - (Fintype.card (Fin 2) : ℝ))) := by
  intro G _
  have _ : ∀ i : Fin 2, DecidableRel (G i).Adj := fun i ↦ by
    classical exact inferInstance
  have htrees_real : (Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree : ℝ) = 8 := by
    rw [card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue G (by decide), Fin.prod_univ_two]
    simp only [G, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      PaperLib.SimpleGraph.ascLapEigenvalue_top, PaperLib.SimpleGraph.ascLapEigenvalue_bot]
    norm_num
  have htrees : Fintype.card (SimpleGraph.sigmaJoin G).SpanningTree = 8 := by
    exact_mod_cast htrees_real
  have hrhs :
      (Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) ^ (Fintype.card (Fin 2) - 2) *
          ((∏ u : Σ _ : Fin 2, Fin 2, ((SimpleGraph.sigmaJoin G).degree u : ℝ)) /
            ∏ _i : Fin 2,
              ((Fintype.card (Σ _ : Fin 2, Fin 2) : ℝ) - (Fintype.card (Fin 2) : ℝ))) = 9 := by
    rw [← prod_div_eq_prod_sigma_degree G (by decide), Fin.prod_univ_two]
    have hd_eq : ∀ {H₁ H₂ : SimpleGraph (Fin 2)} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj],
        H₁ = H₂ → ∀ v : Fin 2, H₁.degree v = H₂.degree v := by
      intro H₁ H₂ _ _ h v
      subst h
      congr!
    have hd00 : (G 0).degree 0 = 1 :=
      (hd_eq (by simp [G]) 0).trans (SimpleGraph.complete_graph_degree 0)
    have hd01 : (G 0).degree 1 = 1 :=
      (hd_eq (by simp [G]) 1).trans (SimpleGraph.complete_graph_degree 1)
    have hd10 : (G 1).degree 0 = 0 := by
      rw [hd_eq (H₂ := ⊥) (by simp [G]) 0, ← SimpleGraph.card_neighborSet_eq_degree]
      simp
    have hd11 : (G 1).degree 1 = 0 := by
      rw [hd_eq (H₂ := ⊥) (by simp [G]) 1, ← SimpleGraph.card_neighborSet_eq_degree]
      simp
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hd00, hd01, hd10, hd11]
    norm_num
  exact ⟨htrees, hrhs, by linarith⟩

end Witnesses

end Papers.arxiv_2103_00310
