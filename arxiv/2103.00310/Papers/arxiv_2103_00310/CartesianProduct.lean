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
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.Matrix.SchurMajorization
import PaperLib.Combinatorics.SpectralGraph.BoxProduct
import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
import Papers.arxiv_2103_00310.GraphJoin

/-!
# Spanning-Tree Spectral Formula and Degree Bound for Cartesian Products

This module formalizes Section 5.2 ("Cartesian product of graphs") of K. V. Chelpanov,
*Alternative proof of upper bound of spanning trees in a graph* (`arXiv:2103.00310v3`).
Given finite simple graphs `G : SimpleGraph V` and `H : SimpleGraph W`, their Cartesian product
`G × H` is modeled canonically by `G □ H` (`SimpleGraph.boxProd`) on `V × W`. All results in
this module hold unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.00310».lapMatrix_boxProd_eq_kroneckerSum`: identification
  `(G □ H).lapMatrix R = (G.lapMatrix R).kroneckerSum (H.lapMatrix R)`.
* `Papers.«arxiv-2103.00310».roots_charpoly_lapMatrix_boxProd`,
  `Papers.«arxiv-2103.00310».exists_equiv_ascLapEigenvalue_boxProd`: characteristic polynomial
  roots and ascending Laplacian eigenvalue bijection for `G □ H` as pairwise eigenvalue sums
  `λᵢ + μⱼ`.
* `Papers.«arxiv-2103.00310».card_spanningTree_boxProd_eq_mul_prod`: exact spectral
  spanning-tree product formula `τ(G □ H) = τ(G) * τ(H) * ∏_{i ≥ 1, j ≥ 1} (λᵢ + μⱼ)`.
* `Papers.«arxiv-2103.00310».prod_ascLapEigenvalue_boxProd_le`,
  `Papers.«arxiv-2103.00310».card_spanningTree_boxProd_le_prod_eig_add_degree`: intermediate
  shifted Schur–Karamata estimates for connected `G`.
* `Papers.«arxiv-2103.00310».card_spanningTree_boxProd_le`,
  `Papers.«arxiv-2103.00310».card_spanningTree_boxProd_le_prod_degree`: degree-product upper
  bound `τ(G □ H) ≤ τ(H) * (∏_{u, v} (d_G(u) + d_H(v))) / (|V| * ∏_v d_H(v))` for connected
  `G` and isolated-vertex-free nonempty `H`.
* `Papers.«arxiv-2103.00310».pathGraph_two_boxProd_witness`,
  `Papers.«arxiv-2103.00310».fin_one_boxProd_pathGraph_two_eq_witness`: concrete non-vacuity
  witnesses on `pathGraph 2 □ pathGraph 2` (`4 < 8`) and `(⊥ : SimpleGraph (Fin 1)) □ pathGraph 2`
  (`1 = 1`).

## Source correspondence

`main.tex`, Section 5.2 (`L256–303`):
* Definition of the Cartesian product `G × H` (`L258–262`): modeled canonically by `G □ H`
  (`SimpleGraph.boxProd`) with degree identity `SimpleGraph.degree_boxProd`.
* Kronecker-sum Laplacian decomposition and Lemma 5.1 (`L264–266`):
  `lapMatrix_boxProd_eq_kroneckerSum`, `roots_charpoly_lapMatrix_boxProd`, and
  `exists_equiv_ascLapEigenvalue_boxProd`.
* Spanning-tree product formula for `G × H` (`L268–275`):
  `card_spanningTree_boxProd_eq_mul_prod`.
* Intermediate Schur–Karamata eigenvalue-degree steps (`L276–295`):
  `prod_ascLapEigenvalue_boxProd_le` and `card_spanningTree_boxProd_le_prod_eig_add_degree`.
* Theorem 5.2 (`L298–303`): `card_spanningTree_boxProd_le` and
  `card_spanningTree_boxProd_le_prod_degree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00310

/-! ### 1. Kronecker-Sum Laplacian and Pairwise-Sum Spectrum of `G □ H` -/

section BoxProdLaplacianAndSpectrum

/-- Over any commutative ring `R`, the combinatorial Laplacian of the Cartesian product `G □ H`
equals the Kronecker sum `(G.lapMatrix R).kroneckerSum (H.lapMatrix R)`. -/
theorem lapMatrix_boxProd_eq_kroneckerSum {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (R : Type*) [CommRing R]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G □ H).Adj] :
    (G □ H).lapMatrix R = (G.lapMatrix R).kroneckerSum (H.lapMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  rw [Matrix.kroneckerSum_apply]
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu
    subst hv
    simp [PaperLib.SimpleGraph.lapMatrix_apply_same, SimpleGraph.degree_boxProd]
  · subst hu
    have hne : (u₁, v₁) ≠ (u₁, v₂) := fun h ↦ hv (congrArg Prod.snd h)
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hne, hv]
  · subst hv
    have hne : (u₁, v₁) ≠ (u₂, v₁) := fun h ↦ hu (congrArg Prod.fst h)
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hne, hu]
  · have hne : (u₁, v₁) ≠ (u₂, v₂) := fun h ↦ hu (congrArg Prod.fst h)
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hne, hu, hv]

private noncomputable def ascIndexEquiv (V : Type*) [Fintype V] : Fin (Fintype.card V) ≃ V :=
  Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))

private lemma eigenvalues_lapMatrix_ascIndexEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues (ascIndexEquiv V i) = G.ascLapEigenvalue i := by
  simp only [ascIndexEquiv, Matrix.IsHermitian.eigenvalues, Equiv.trans_apply,
    Equiv.symm_apply_apply, G.ascLapEigenvalue_apply]
  rfl

private lemma isHermitian_eigenvalues_congr {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (x : α) :
    hA.eigenvalues x = hB.eigenvalues x := by
  subst h
  rfl

/-- The roots of the characteristic polynomial of `(G □ H).lapMatrix ℝ` form the multiset of
all pairwise sums `G.ascLapEigenvalue i + H.ascLapEigenvalue j`. -/
theorem roots_charpoly_lapMatrix_boxProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel (G □ H).Adj] :
    ((G □ H).lapMatrix ℝ).charpoly.roots =
      Multiset.map
        (fun ij : Fin (Fintype.card V) × Fin (Fintype.card W) ↦
          G.ascLapEigenvalue ij.1 + H.ascLapEigenvalue ij.2)
        Finset.univ.val := by
  classical
  rw [lapMatrix_boxProd_eq_kroneckerSum ℝ G H,
    (G.isHermitian_lapMatrix ℝ).roots_charpoly_kroneckerSum (H.isHermitian_lapMatrix ℝ)]
  let e : Fin (Fintype.card V) × Fin (Fintype.card W) ≃ V × W :=
    (ascIndexEquiv V).prodCongr (ascIndexEquiv W)
  have huniv : Multiset.map (⇑e) Finset.univ.val = (Finset.univ : Finset (V × W)).val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  rw [← huniv, Multiset.map_map]
  refine Multiset.map_congr rfl fun ij _ ↦ ?_
  simp [Function.comp_apply, e, eigenvalues_lapMatrix_ascIndexEquiv]

/-- There is a bijection `σ : Fin (Fintype.card (V × W)) ≃ Fin (Fintype.card V) ×
Fin (Fintype.card W)` identifying the ascending Laplacian eigenvalues of `G □ H` with the
pairwise sums `G.ascLapEigenvalue (σ k).1 + H.ascLapEigenvalue (σ k).2`. -/
theorem exists_equiv_ascLapEigenvalue_boxProd {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ σ : Fin (Fintype.card (V × W)) ≃ Fin (Fintype.card V) × Fin (Fintype.card W),
      ∀ k : Fin (Fintype.card (V × W)),
        (G □ H).ascLapEigenvalue k = G.ascLapEigenvalue (σ k).1 + H.ascLapEigenvalue (σ k).2 := by
  classical
  have hG := G.isHermitian_lapMatrix ℝ
  have hH := H.isHermitian_lapMatrix ℝ
  obtain ⟨τ, hτ⟩ := hG.exists_equiv_eigenvalues_kroneckerSum hH
  let eVW : Fin (Fintype.card (V × W)) ≃ V × W := ascIndexEquiv (V × W)
  let eProd : Fin (Fintype.card V) × Fin (Fintype.card W) ≃ V × W :=
    (ascIndexEquiv V).prodCongr (ascIndexEquiv W)
  refine ⟨(eVW.trans τ.symm).trans eProd.symm, fun k ↦ ?_⟩
  have h1 :
      (G □ H).ascLapEigenvalue k = (hG.kroneckerSum hH).eigenvalues (eVW k) := by
    rw [← eigenvalues_lapMatrix_ascIndexEquiv (G □ H) k]
    exact isHermitian_eigenvalues_congr (lapMatrix_boxProd_eq_kroneckerSum ℝ G H)
      ((G □ H).isHermitian_lapMatrix ℝ) (hG.kroneckerSum hH) (eVW k)
  have h2 :
      (hG.kroneckerSum hH).eigenvalues (eVW k) =
        hG.eigenvalues (τ.symm (eVW k)).1 + hH.eigenvalues (τ.symm (eVW k)).2 := by
    simpa [Equiv.apply_symm_apply] using hτ (τ.symm (eVW k))
  have h3 :
      (ascIndexEquiv V ((eVW.trans τ.symm).trans eProd.symm k).1,
        ascIndexEquiv W ((eVW.trans τ.symm).trans eProd.symm k).2) =
        τ.symm (eVW k) := by
    change eProd (eProd.symm (τ.symm (eVW k))) = τ.symm (eVW k)
    exact eProd.apply_symm_apply _
  rw [h1, h2]
  have hf := congrArg Prod.fst h3
  have hs := congrArg Prod.snd h3
  rw [← hf, ← hs, eigenvalues_lapMatrix_ascIndexEquiv G, eigenvalues_lapMatrix_ascIndexEquiv H]

end BoxProdLaplacianAndSpectrum

/-! ### 2. Spectral Spanning-Tree Formula for Cartesian Products -/

section BoxProdSpanningTrees

private def ascTailIdx (m : ℕ) : Multiset (Fin m) :=
  Multiset.map (fun j : Fin (m - 1) ↦ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) Finset.univ.val

private lemma fin_univ_val_eq_zero_cons_tail {m : ℕ} (hm : 0 < m) :
    (Finset.univ : Finset (Fin m)).val = ⟨0, hm⟩ ::ₘ ascTailIdx m := by
  rcases m with _ | d
  · cases hm
  · rw [Fin.univ_succ, Finset.cons_val, Finset.map_val]
    rfl

private lemma erase_zero_roots_charpoly_lapMatrix {U : Type*} [Fintype U] [DecidableEq U]
    [Nonempty U] (K : SimpleGraph U) [DecidableRel K.Adj] :
    (K.lapMatrix ℝ).charpoly.roots.erase 0 =
      Multiset.map K.ascLapEigenvalue (ascTailIdx (Fintype.card U)) := by
  have hroots := (K.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues₀
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] at hroots
  have hmap : Multiset.map (⇑Fin.revPerm) (Finset.univ : Finset (Fin (Fintype.card U))).val =
      Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
  have hperm :
      Multiset.map (K.isHermitian_lapMatrix ℝ).eigenvalues₀ Finset.univ.val =
        Multiset.map K.ascLapEigenvalue Finset.univ.val := by
    conv_lhs => rw [← hmap]
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun k _ ↦ (K.ascLapEigenvalue_apply k).symm
  rw [hroots, hperm, fin_univ_val_eq_zero_cons_tail Fintype.card_pos, Multiset.map_cons,
    K.ascLapEigenvalue_zero, Multiset.erase_cons_head]

private lemma prod_ascTailIdx {U : Type*} [Fintype U] [Nonempty U] (K : SimpleGraph U) :
    (Multiset.map K.ascLapEigenvalue (ascTailIdx (Fintype.card U))).prod =
      (Fintype.card K.SpanningTree : ℝ) * (Fintype.card U : ℝ) := by
  rw [ascTailIdx, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod,
    PaperLib.SimpleGraph.card_spanningTree_mul_card_eq_prod_ascLapEigenvalue K]

/-- **Spectral spanning-tree formula for Cartesian products**: for nonempty finite simple graphs
`G` and `H`, the spanning-tree count of `G □ H` equals
`τ(G) * τ(H) * ∏_{i ≥ 1} ∏_{j ≥ 1} (λᵢ + μⱼ)`. -/
theorem card_spanningTree_boxProd_eq_mul_prod {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (Fintype.card (G □ H).SpanningTree : ℝ) =
      (Fintype.card G.SpanningTree : ℝ) * (Fintype.card H.SpanningTree : ℝ) *
        ∏ i : Fin (Fintype.card V - 1), ∏ j : Fin (Fintype.card W - 1),
          (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ +
            H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := by
  classical
  have hroots := congrArg (fun m : Multiset ℝ ↦ m.erase 0) (roots_charpoly_lapMatrix_boxProd G H)
  rw [erase_zero_roots_charpoly_lapMatrix (G □ H)] at hroots
  have hprod_univ :
      (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).val =
        (Finset.univ : Finset (Fin (Fintype.card V))).val ×ˢ
          (Finset.univ : Finset (Fin (Fintype.card W))).val := by
    rw [← Finset.univ_product_univ, Finset.product_val]
  let tV := ascTailIdx (Fintype.card V)
  let tW := ascTailIdx (Fintype.card W)
  let zV : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let zW : Fin (Fintype.card W) := ⟨0, Fintype.card_pos⟩
  have hsplit_idx :
      (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).val =
        (zV, zW) ::ₘ (tW.map (zV, ·) + (tV.map (·, zW) + tV ×ˢ tW)) := by
    rw [hprod_univ, fin_univ_val_eq_zero_cons_tail Fintype.card_pos,
      fin_univ_val_eq_zero_cons_tail Fintype.card_pos]
    change (zV ::ₘ tV) ×ˢ (zW ::ₘ tW) = _
    rw [Multiset.cons_product, Multiset.product_cons, Multiset.map_cons, Multiset.cons_add]
  have hmap_head :
      (Multiset.map
          (fun ij : Fin (Fintype.card V) × Fin (Fintype.card W) ↦
            G.ascLapEigenvalue ij.1 + H.ascLapEigenvalue ij.2)
          Finset.univ.val).erase 0 =
        tW.map H.ascLapEigenvalue + tV.map G.ascLapEigenvalue +
          (tV ×ˢ tW).map (fun ij ↦ G.ascLapEigenvalue ij.1 + H.ascLapEigenvalue ij.2) := by
    rw [hsplit_idx, Multiset.map_cons, Multiset.map_add, Multiset.map_add,
      Multiset.map_map, Multiset.map_map]
    have hz : G.ascLapEigenvalue zV + H.ascLapEigenvalue zW = 0 := by
      rw [G.ascLapEigenvalue_zero, H.ascLapEigenvalue_zero, add_zero]
    rw [hz, Multiset.erase_cons_head, ← Multiset.add_assoc]
    congr 2
    · refine Multiset.map_congr rfl fun j _ ↦ ?_
      rw [Function.comp_apply, G.ascLapEigenvalue_zero, zero_add]
    · refine Multiset.map_congr rfl fun i _ ↦ ?_
      rw [Function.comp_apply, H.ascLapEigenvalue_zero, add_zero]
  rw [hmap_head] at hroots
  have hprod_eq := congrArg Multiset.prod hroots
  rw [Multiset.prod_add, Multiset.prod_add, prod_ascTailIdx (G □ H), prod_ascTailIdx G,
    prod_ascTailIdx H] at hprod_eq
  have hpair_prod :
      ((tV ×ˢ tW).map (fun ij ↦ G.ascLapEigenvalue ij.1 + H.ascLapEigenvalue ij.2)).prod =
        ∏ i : Fin (Fintype.card V - 1), ∏ j : Fin (Fintype.card W - 1),
          (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ +
            H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := by
    rw [Multiset.prod_map_product_eq_prod_prod]
    simp only [tV, tW, ascTailIdx, Multiset.map_map, Function.comp_apply,
      ← Finset.prod_eq_multiset_prod]
  rw [hpair_prod, Fintype.card_prod, Nat.cast_mul] at hprod_eq
  have hmn_ne : ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) ≠ 0 := by positivity
  refine mul_right_cancel₀ hmn_ne ?_
  calc
    (Fintype.card (G □ H).SpanningTree : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card W : ℝ))
        = (Fintype.card H.SpanningTree : ℝ) * (Fintype.card W : ℝ) *
            ((Fintype.card G.SpanningTree : ℝ) * (Fintype.card V : ℝ)) *
            ∏ i : Fin (Fintype.card V - 1), ∏ j : Fin (Fintype.card W - 1),
              (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ +
                H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := hprod_eq
    _ = (Fintype.card G.SpanningTree : ℝ) * (Fintype.card H.SpanningTree : ℝ) *
            (∏ i : Fin (Fintype.card V - 1), ∏ j : Fin (Fintype.card W - 1),
              (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ +
                H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) *
            ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) := by ring

end BoxProdSpanningTrees

/-! ### 3. Main Spanning-Tree Degree Upper Bound (`Theorem 5.2`) -/

section BoxProdDegreeBound

/-- For connected `G` and nonempty `H`, the double product of pairwise positive-index Laplacian
eigenvalue sums `∏_{i ≥ 1} ∏_{j ≥ 1} (λᵢ + μⱼ)` is bounded above by
`(∏_{v ∈ W} ∏_{i ≥ 1} (λᵢ + d_H(v))) / ∏_{i ≥ 1} λᵢ`. -/
theorem prod_ascLapEigenvalue_boxProd_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hG : G.Connected) [Nonempty W] :
    ∏ i : Fin (Fintype.card V - 1), ∏ j : Fin (Fintype.card W - 1),
        (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ +
          H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) ≤
      (∏ v : W, ∏ i : Fin (Fintype.card V - 1),
          (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ))) /
        ∏ i : Fin (Fintype.card V - 1),
          G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
  have hlam_pos : ∀ i : Fin (Fintype.card V - 1),
      0 < G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := fun i ↦ by
    have hcard : 1 < Fintype.card V := by
      have hi := i.isLt
      omega
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
    have h1 : 0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := hG.ascLapEigenvalue_one_pos
    exact h1.trans_le (G.ascLapEigenvalue_mono (by simp [Fin.le_def]))
  have hbound : ∀ i : Fin (Fintype.card V - 1),
      (∏ j : Fin (Fintype.card W - 1),
          (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ +
            H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) ≤
        (∏ v : W,
            (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ))) /
          G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := fun i ↦
    prod_shift_ascLapEigenvalue_le_div H (hlam_pos i)
  have hprod :
      (∏ i : Fin (Fintype.card V - 1), ∏ j : Fin (Fintype.card W - 1),
          (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ +
            H.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) ≤
        ∏ i : Fin (Fintype.card V - 1),
          ((∏ v : W,
              (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ))) /
            G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) :=
    Finset.prod_le_prod₀
      (fun i _ ↦ Finset.prod_nonneg fun j _ ↦
        add_nonneg (G.ascLapEigenvalue_nonneg _) (H.ascLapEigenvalue_nonneg _))
      (fun i _ ↦ hbound i)
  rw [Finset.prod_div_distrib] at hprod
  conv_rhs at hprod => rw [Finset.prod_comm]
  exact hprod

/-- Intermediate bound for connected `G` and nonempty `H`:
`τ(G □ H) ≤ (τ(H) / |V|) * ∏_{v ∈ W} ∏_{i ≥ 1} (λᵢ + d_H(v))`. -/
theorem card_spanningTree_boxProd_le_prod_eig_add_degree {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hG : G.Connected) [Nonempty W] :
    (Fintype.card (G □ H).SpanningTree : ℝ) ≤
      ((Fintype.card H.SpanningTree : ℝ) / (Fintype.card V : ℝ)) *
        ∏ v : W, ∏ i : Fin (Fintype.card V - 1),
          (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ)) := by
  have _ : Nonempty V := hG.nonempty
  have htauG_pos : (0 : ℝ) < (Fintype.card G.SpanningTree : ℝ) := by
    rw [← G.spanningTreeCount_eq_fintype_card]
    exact Nat.cast_pos.mpr hG.spanningTreeCount_pos
  have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul :
      (Fintype.card (G □ H).SpanningTree : ℝ) ≤
        (Fintype.card G.SpanningTree : ℝ) * (Fintype.card H.SpanningTree : ℝ) *
          ((∏ v : W, ∏ i : Fin (Fintype.card V - 1),
              (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ))) /
            ∏ i : Fin (Fintype.card V - 1),
              G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) := by
    rw [card_spanningTree_boxProd_eq_mul_prod G H]
    exact mul_le_mul_of_nonneg_left (prod_ascLapEigenvalue_boxProd_le G H hG) (by positivity)
  rw [← PaperLib.SimpleGraph.card_spanningTree_mul_card_eq_prod_ascLapEigenvalue G] at hmul
  have hrew :
      (Fintype.card G.SpanningTree : ℝ) * (Fintype.card H.SpanningTree : ℝ) *
          ((∏ v : W, ∏ i : Fin (Fintype.card V - 1),
              (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ))) /
            ((Fintype.card G.SpanningTree : ℝ) * (Fintype.card V : ℝ))) =
        ((Fintype.card H.SpanningTree : ℝ) / (Fintype.card V : ℝ)) *
          ∏ v : W, ∏ i : Fin (Fintype.card V - 1),
            (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ)) := by
    field_simp [htauG_pos.ne', hm_pos.ne']
  exact hmul.trans_eq hrew

/-- **Theorem 5.2 (Cartesian-product spanning-tree bound)**: if `G` is connected and `H` is
nonempty with no isolated vertices (`∀ v : W, 0 < H.degree v`), then
`τ(G □ H) ≤ τ(H) * (∏ u : V, ∏ v : W, (d_G(u) + d_H(v))) / (|V| * ∏ v : W, d_H(v))`. -/
theorem card_spanningTree_boxProd_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) [Nonempty W] (hH : ∀ v : W, 0 < H.degree v) :
    (Fintype.card (G □ H).SpanningTree : ℝ) ≤
      (Fintype.card H.SpanningTree : ℝ) *
        ((∏ u : V, ∏ v : W, ((G.degree u : ℝ) + (H.degree v : ℝ))) /
          ((Fintype.card V : ℝ) * ∏ v : W, (H.degree v : ℝ))) := by
  have _ : Nonempty V := hG.nonempty
  have hstep := card_spanningTree_boxProd_le_prod_eig_add_degree G H hG
  have hfactor : ∀ v : W,
      (∏ i : Fin (Fintype.card V - 1),
          (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ))) ≤
        (∏ u : V, ((G.degree u : ℝ) + (H.degree v : ℝ))) / (H.degree v : ℝ) := fun v ↦ by
    have hv : (0 : ℝ) < (H.degree v : ℝ) := Nat.cast_pos.mpr (hH v)
    simpa [add_comm] using prod_shift_ascLapEigenvalue_le_div G hv
  have hprod :
      (∏ v : W, ∏ i : Fin (Fintype.card V - 1),
          (G.ascLapEigenvalue ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ + (H.degree v : ℝ))) ≤
        ∏ v : W, ((∏ u : V, ((G.degree u : ℝ) + (H.degree v : ℝ))) / (H.degree v : ℝ)) :=
    Finset.prod_le_prod₀
      (fun v _ ↦ Finset.prod_nonneg fun i _ ↦
        add_nonneg (G.ascLapEigenvalue_nonneg _) (Nat.cast_nonneg _))
      (fun v _ ↦ hfactor v)
  rw [Finset.prod_div_distrib] at hprod
  conv_rhs at hprod => rw [Finset.prod_comm]
  have hmul := hstep.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hrew :
      ((Fintype.card H.SpanningTree : ℝ) / (Fintype.card V : ℝ)) *
          ((∏ u : V, ∏ v : W, ((G.degree u : ℝ) + (H.degree v : ℝ))) /
            ∏ v : W, (H.degree v : ℝ)) =
        (Fintype.card H.SpanningTree : ℝ) *
          ((∏ u : V, ∏ v : W, ((G.degree u : ℝ) + (H.degree v : ℝ))) /
            ((Fintype.card V : ℝ) * ∏ v : W, (H.degree v : ℝ))) := by
    ring
  exact hmul.trans_eq hrew

/-- Degree-product corollary of `card_spanningTree_boxProd_le`, rewriting the numerator as
`∏ uv : V × W, ((G □ H).degree uv : ℝ)`. -/
theorem card_spanningTree_boxProd_le_prod_degree {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) [Nonempty W] (hH : ∀ v : W, 0 < H.degree v) :
    (Fintype.card (G □ H).SpanningTree : ℝ) ≤
      (Fintype.card H.SpanningTree : ℝ) *
        ((∏ uv : V × W, ((G □ H).degree uv : ℝ)) /
          ((Fintype.card V : ℝ) * ∏ v : W, (H.degree v : ℝ))) := by
  have hnum :
      (∏ uv : V × W, ((G □ H).degree uv : ℝ)) =
        ∏ u : V, ∏ v : W, ((G.degree u : ℝ) + (H.degree v : ℝ)) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
    rw [SimpleGraph.degree_boxProd, Nat.cast_add]
  rw [hnum]
  exact card_spanningTree_boxProd_le G H hG hH

end BoxProdDegreeBound

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete strict-inequality witness on `P₂ □ P₂ ≅ C₄`: all hypotheses of
`card_spanningTree_boxProd_le` hold jointly, `Fintype.card (P₂ □ P₂).SpanningTree = 4`, and the
upper bound evaluates to `8` (`4 ≤ 8` and `4 < 8`). -/
theorem pathGraph_two_boxProd_witness :
    let P₂ : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
    P₂.Connected ∧ (∀ v : Fin 2, 0 < P₂.degree v) ∧
      Fintype.card (P₂ □ P₂).SpanningTree = 4 ∧
      (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 2, ∏ v : Fin 2, ((P₂.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 2) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) = 8 ∧
      (Fintype.card (P₂ □ P₂).SpanningTree : ℝ) ≤
        (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 2, ∏ v : Fin 2, ((P₂.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 2) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) ∧
      (Fintype.card (P₂ □ P₂).SpanningTree : ℝ) <
        (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 2, ∏ v : Fin 2, ((P₂.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 2) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) := by
  intro P₂
  have hconn : P₂.Connected := SimpleGraph.connected_pathGraph.mpr (by decide)
  have hdeg : ∀ v : Fin 2, P₂.degree v = 1 := fun v ↦ by
    fin_cases v <;> decide
  have hnoiso : ∀ v : Fin 2, 0 < P₂.degree v := fun v ↦ by
    rw [hdeg v]
    decide
  have hbox_trees : Fintype.card (P₂ □ P₂).SpanningTree = 4 := by
    rw [← SimpleGraph.spanningTreeCount_eq_fintype_card]
    exact SimpleGraph.spanningTreeCount_boxProd_pathGraph_two
  have hP₂_trees : Fintype.card P₂.SpanningTree = 1 := by
    rw [← SimpleGraph.spanningTreeCount_eq_fintype_card]
    exact SimpleGraph.spanningTreeCount_pathGraph (by decide : 1 ≤ 2)
  have hrhs :
      (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 2, ∏ v : Fin 2, ((P₂.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 2) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) = 8 := by
    simp [hP₂_trees, hdeg]
    norm_num
  have hle :
      (Fintype.card (P₂ □ P₂).SpanningTree : ℝ) ≤
        (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 2, ∏ v : Fin 2, ((P₂.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 2) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) :=
    card_spanningTree_boxProd_le P₂ P₂ hconn hnoiso
  have hlt :
      (Fintype.card (P₂ □ P₂).SpanningTree : ℝ) <
        (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 2, ∏ v : Fin 2, ((P₂.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 2) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) := by
    rw [hbox_trees, hrhs]
    norm_num
  exact ⟨hconn, hnoiso, hbox_trees, hrhs, hle, hlt⟩

/-- Concrete equality witness on `(⊥ : SimpleGraph (Fin 1)) □ pathGraph 2`: all hypotheses of
`card_spanningTree_boxProd_le` hold jointly, and both sides evaluate to `1`. -/
theorem fin_one_boxProd_pathGraph_two_eq_witness :
    let K₁ : SimpleGraph (Fin 1) := ⊥
    let P₂ : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
    K₁.Connected ∧ (∀ v : Fin 2, 0 < P₂.degree v) ∧
      Fintype.card (K₁ □ P₂).SpanningTree = 1 ∧
      (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 1, ∏ v : Fin 2, ((K₁.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 1) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) = 1 ∧
      (Fintype.card (K₁ □ P₂).SpanningTree : ℝ) =
        (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 1, ∏ v : Fin 2, ((K₁.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 1) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) := by
  intro K₁ P₂
  have hK₁_eq : K₁ = SimpleGraph.pathGraph 1 := by
    ext u v
    fin_cases u
    fin_cases v
    decide
  have hconn : K₁.Connected := by
    rw [hK₁_eq]
    exact SimpleGraph.connected_pathGraph.mpr (by decide)
  have hdeg_P₂ : ∀ v : Fin 2, P₂.degree v = 1 := fun v ↦ by
    fin_cases v <;> decide
  have hnoiso : ∀ v : Fin 2, 0 < P₂.degree v := fun v ↦ by
    rw [hdeg_P₂ v]
    decide
  have hP₂_trees : Fintype.card P₂.SpanningTree = 1 := by
    rw [← SimpleGraph.spanningTreeCount_eq_fintype_card]
    exact SimpleGraph.spanningTreeCount_pathGraph (by decide : 1 ≤ 2)
  have hK₁_trees : Fintype.card K₁.SpanningTree = 1 := by
    rw [← SimpleGraph.spanningTreeCount_eq_fintype_card, hK₁_eq]
    exact SimpleGraph.spanningTreeCount_pathGraph (by decide : 1 ≤ 1)
  have hbox_trees_real : (Fintype.card (K₁ □ P₂).SpanningTree : ℝ) = 1 := by
    rw [card_spanningTree_boxProd_eq_mul_prod K₁ P₂, hK₁_trees, hP₂_trees]
    simp
  have hbox_trees : Fintype.card (K₁ □ P₂).SpanningTree = 1 := by
    exact_mod_cast hbox_trees_real
  have hrhs :
      (Fintype.card P₂.SpanningTree : ℝ) *
          ((∏ u : Fin 1, ∏ v : Fin 2, ((K₁.degree u : ℝ) + (P₂.degree v : ℝ))) /
            ((Fintype.card (Fin 1) : ℝ) * ∏ v : Fin 2, (P₂.degree v : ℝ))) = 1 := by
    simp [hP₂_trees, hdeg_P₂]
  exact ⟨hconn, hnoiso, hbox_trees, hrhs, hbox_trees_real.trans hrhs.symm⟩

end Witnesses

end Papers.arxiv_2103_00310
