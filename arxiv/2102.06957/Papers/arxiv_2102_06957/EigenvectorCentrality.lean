module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitambar Khanra, Subrata Ghosh, Karin
   Alfaro-Bittner, Prosenjit Kundu, Stefano Boccaletti, Chittaranjan Hens, Pinaki Pal,
   "Identifying symmetries and predicting cluster synchronization in complex networks",
   arXiv:2102.06957 (v2), https://arxiv.org/abs/2102.06957, DOI:
   https://doi.org/10.1016/j.chaos.2021.111703. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron–Frobenius Eigenvector Centrality, Network Symmetries, and Spectral Enclosures

This module formalizes permutation matrices of graph automorphisms, the Perron–Frobenius
eigenvector centrality `evc` of finite simple graphs, symmetry invariance along automorphism orbits,
positive-semidefiniteness properties of graph matrices, and the Rayleigh–residual eigenvector
enclosure used to certify orbit separation.

## Main declarations

* **Automorphism permutation matrices**: `autPermMatrix`, `autPermMatrix_def`,
  `autPermMatrix_apply`, `autPermMatrix_mulVec`, `autPermMatrix_mul_inv`, `autPermMatrix_inv_mul`,
  `autPermMatrix_inv`, `autPermMatrix_mul_adjMatrix`, `autPermMatrix_conj_adjMatrix`,
  `autPermMatrix_mul_adjMatrix_mul_inv`, `adjMatrix_mulVec_comp_aut`.
* **Eigenvector centrality (`evc`)**: `evc`, `evc_def`, `evc_of_not_connected`, `evc_pos`,
  `evc_nonneg`, `evc_dotProduct_self`, `evc_ne_zero`, `evc_eq_one_of_subsingleton`,
  `adjMatrix_mulVec_evc`, `eq_smul_evc_of_mulVec_eq`, `eq_evc_of_pos_mulVec_eq_smul`,
  `eq_evc_of_nonneg_norm`.
* **Symmetry invariance and orbits**: `sameSubgroupOrbit`, `sameSubgroupOrbit_def`,
  `sameOrbit`, `sameOrbit_def`, `sameOrbit_iff`, `equivalence_sameSubgroupOrbit`,
  `equivalence_sameOrbit`, `autPermMatrix_mulVec_evc`, `evc_comp_aut`,
  `invariant_iff_const_on_orbits`, `evc_eq_of_sameOrbit`, `not_sameOrbit_of_evc_ne`,
  `subsingleton_aut_of_injective_evc`, `evc_eq_iff_sameOrbit_iff`.
* **Positive-semidefiniteness note**: `not_posSemidef_adjMatrix_of_nontrivial`,
  `lapMatrix_posSemidef`.
* **Rayleigh–residual enclosure and diagonal dominance**:
  `dotProduct_mulVec_nonneg_of_diagDom`, `psd_of_diagDom`, `rayleigh_residual_evc_dist_le`,
  `evc_ne_of_rayleigh_residual`.

## Source correspondence

* `Paper_Cluster.tex`, lines 125–153 and Eq. `(1)` (``): `autPermMatrix`,
  `autPermMatrix_conj_adjMatrix`, `sameOrbit`, `autPermMatrix_mulVec_evc`, `evc_comp_aut`,
  `invariant_iff_const_on_orbits`, `evc_eq_of_sameOrbit`, `not_sameOrbit_of_evc_ne`,
  `subsingleton_aut_of_injective_evc`, `evc_eq_iff_sameOrbit_iff`.
* `Paper_Cluster.tex`, lines 109 and 188: `not_posSemidef_adjMatrix_of_nontrivial`,
  `lapMatrix_posSemidef`.

## Formalization Notes

None in this module's formalized statements; the positive-semidefiniteness remark
(`G.adjMatrix ℝ` vs. `G.lapMatrix ℝ`) is clarified by `not_posSemidef_adjMatrix_of_nontrivial` and
`lapMatrix_posSemidef`, and the converse orbit-separation claim is isolated as a hypothesis in
`evc_eq_iff_sameOrbit_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2102_06957

open Matrix SimpleGraph

/-! ### 1. Permutation Matrices of Graph Automorphisms -/

section PermutationMatrices

/-- The real permutation matrix associated with a vertex permutation `φ : Equiv.Perm V`. -/
def autPermMatrix {V : Type*} [DecidableEq V] (φ : Equiv.Perm V) : Matrix V V ℝ :=
  φ.permMatrix ℝ

/-- Definitional unfolding of `autPermMatrix`. -/
theorem autPermMatrix_def {V : Type*} [DecidableEq V] (φ : Equiv.Perm V) :
    autPermMatrix φ = φ.permMatrix ℝ :=
  rfl

/-- Entrywise characterization of `autPermMatrix`. -/
@[simp, grind =]
theorem autPermMatrix_apply {V : Type*} [DecidableEq V] (φ : Equiv.Perm V) (i j : V) :
    autPermMatrix φ i j = if φ i = j then 1 else 0 := by
  simp [autPermMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Left multiplication by `autPermMatrix φ` acts by precomposition with `φ`. -/
theorem autPermMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] (φ : Equiv.Perm V)
    (v : V → ℝ) :
    autPermMatrix φ *ᵥ v = v ∘ φ :=
  Matrix.permMatrix_mulVec φ

/-- Right-inverse identity for `autPermMatrix`. -/
@[simp]
theorem autPermMatrix_mul_inv {V : Type*} [Fintype V] [DecidableEq V] (φ : Equiv.Perm V) :
    autPermMatrix φ * autPermMatrix φ⁻¹ = 1 := by
  rw [autPermMatrix_def, autPermMatrix_def, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Left-inverse identity for `autPermMatrix`. -/
@[simp]
theorem autPermMatrix_inv_mul {V : Type*} [Fintype V] [DecidableEq V] (φ : Equiv.Perm V) :
    autPermMatrix φ⁻¹ * autPermMatrix φ = 1 := by
  rw [autPermMatrix_def, autPermMatrix_def, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- Matrix inverse of `autPermMatrix φ` equals `autPermMatrix φ⁻¹`. -/
@[simp]
theorem autPermMatrix_inv {V : Type*} [Fintype V] [DecidableEq V] (φ : Equiv.Perm V) :
    (autPermMatrix φ)⁻¹ = autPermMatrix φ⁻¹ :=
  Matrix.inv_eq_right_inv (autPermMatrix_mul_inv φ)

/-- The permutation matrix of a graph automorphism commutes with the adjacency matrix. -/
theorem autPermMatrix_mul_adjMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : G ≃g G) :
    autPermMatrix φ.toEquiv * G.adjMatrix ℝ = G.adjMatrix ℝ * autPermMatrix φ.toEquiv := by
  rw [autPermMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, adjMatrix_apply, RelIso.coe_fn_toEquiv]
  change (if G.Adj (φ i) j then (1 : ℝ) else 0) = if G.Adj i (φ.symm j) then 1 else 0
  have hadj : G.Adj (φ i) j ↔ G.Adj i (φ.symm j) := by
    simpa [φ.apply_symm_apply] using φ.map_rel_iff (a := i) (b := φ.symm j)
  rw [if_congr hadj rfl rfl]

/-- Conjugation by `autPermMatrix φ.toEquiv` fixes `G.adjMatrix ℝ`. -/
theorem autPermMatrix_conj_adjMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : G ≃g G) :
    autPermMatrix φ.toEquiv * G.adjMatrix ℝ * (autPermMatrix φ.toEquiv)⁻¹ = G.adjMatrix ℝ := by
  rw [autPermMatrix_mul_adjMatrix, mul_assoc, autPermMatrix_inv, autPermMatrix_mul_inv, mul_one]

/-- Conjugation identity using `autPermMatrix φ.toEquiv⁻¹`. -/
theorem autPermMatrix_mul_adjMatrix_mul_inv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G) :
    autPermMatrix φ.toEquiv * G.adjMatrix ℝ * autPermMatrix φ.toEquiv⁻¹ = G.adjMatrix ℝ := by
  rw [← autPermMatrix_inv, autPermMatrix_conj_adjMatrix]

/-- Multiplication by `G.adjMatrix ℝ` commutes with precomposition by a graph automorphism. -/
theorem adjMatrix_mulVec_comp_aut {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : G ≃g G) (w : V → ℝ) :
    G.adjMatrix ℝ *ᵥ (w ∘ φ) = (G.adjMatrix ℝ *ᵥ w) ∘ φ := by
  classical
  change G.adjMatrix ℝ *ᵥ (w ∘ φ.toEquiv) = (G.adjMatrix ℝ *ᵥ w) ∘ φ.toEquiv
  rw [← autPermMatrix_mulVec φ.toEquiv w, Matrix.mulVec_mulVec,
    ← autPermMatrix_mul_adjMatrix G φ, ← Matrix.mulVec_mulVec, autPermMatrix_mulVec]

end PermutationMatrices

/-! ### 2. Perron–Frobenius Eigenvector Centrality -/

section EigenvectorCentrality

/-- The Perron–Frobenius eigenvector centrality of a finite simple graph `G`: the unique
entrywise strictly positive unit eigenvector of `G.adjMatrix ℝ` for `G.adjSpectralRadius`
when `G` is connected, and `0` otherwise. -/
noncomputable def evc {V : Type*} [Fintype V] (G : SimpleGraph V) : V → ℝ := by
  classical
  exact if hG : G.Connected then
    Classical.choose hG.exists_pos_unit_eigenvector_adjSpectralRadius
  else 0

/-- Definitional unfolding of `evc`. -/
theorem evc_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evc G = by
      classical
      exact if hG : G.Connected then
        Classical.choose hG.exists_pos_unit_eigenvector_adjSpectralRadius
      else 0 :=
  rfl

/-- For a disconnected (or empty) graph, `evc G` vanishes identically. -/
theorem evc_of_not_connected {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : ¬ G.Connected) :
    evc G = 0 := by
  classical
  rw [evc_def]
  split_ifs
  rfl

/-- Every entry of `evc G` is strictly positive when `G` is connected. -/
theorem evc_pos {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    0 < evc G i := by
  classical
  rw [evc_def]
  split_ifs
  exact (Classical.choose_spec hG.exists_pos_unit_eigenvector_adjSpectralRadius).1 i

/-- Every entry of `evc G` is nonnegative for any finite simple graph `G`. -/
theorem evc_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) : 0 ≤ evc G i := by
  by_cases hG : G.Connected
  · exact (evc_pos hG i).le
  · simp [evc_of_not_connected hG]

/-- The eigenvector centrality of a connected finite simple graph has unit Euclidean norm. -/
theorem evc_dotProduct_self {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    evc G ⬝ᵥ evc G = 1 := by
  classical
  rw [evc_def]
  split_ifs
  exact (Classical.choose_spec hG.exists_pos_unit_eigenvector_adjSpectralRadius).2.1

/-- The eigenvector centrality of a connected finite simple graph is nonzero. -/
theorem evc_ne_zero {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    evc G ≠ 0 := fun h0 ↦ by
  have h1 := evc_dotProduct_self hG
  simp [h0] at h1

/-- On a connected single-vertex graph, every entry of `evc G` equals `1`. -/
theorem evc_eq_one_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V] {G : SimpleGraph V}
    (hG : G.Connected) (i : V) :
    evc G i = 1 := by
  have h1 : evc G i * evc G i = 1 := by
    simpa [dotProduct, Fintype.sum_subsingleton _ i] using evc_dotProduct_self hG
  have hsq : (evc G i - 1) * (evc G i + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hsq with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · linarith [evc_pos hG i]

private lemma adjMatrix_congr_dec {V : Type*} (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjMatrix ℝ V G d₁ _ _ = @SimpleGraph.adjMatrix ℝ V G d₂ _ _ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- `evc G` is an eigenvector of `G.adjMatrix ℝ` with eigenvalue `G.adjSpectralRadius`. -/
theorem adjMatrix_mulVec_evc {V : Type*} [Fintype V] {G : SimpleGraph V} [d : DecidableRel G.Adj]
    (hG : G.Connected) :
    G.adjMatrix ℝ *ᵥ evc G = G.adjSpectralRadius • evc G := by
  classical
  rw [evc_def]
  split_ifs
  have hspec := (Classical.choose_spec
    (@SimpleGraph.Connected.exists_pos_unit_eigenvector_adjSpectralRadius
      V _ G (Classical.decRel G.Adj) hG)).2.2
  refine (congrArg (· *ᵥ _) (adjMatrix_congr_dec G d (Classical.decRel G.Adj))).trans ?_
  refine hspec.trans ?_
  exact congrArg (· • _) (SimpleGraph.adjSpectralRadius_congr (Classical.decRel G.Adj) d)

/-- Simplicity of the Perron eigenvalue: for a connected finite simple graph, every eigenvector of
`G.adjMatrix ℝ` for `G.adjSpectralRadius` is a scalar multiple of `evc G`. -/
theorem eq_smul_evc_of_mulVec_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {w : V → ℝ} (heig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w) :
    ∃ c : ℝ, w = c • evc G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨i₀⟩ := hG.nonempty
    refine ⟨w i₀ / evc G i₀, funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i i₀, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ (evc_pos hG i₀).ne']
  · exact hG.isIrreducible_adjMatrix.exists_eq_smul_of_mulVec_eq_smul
      (evc_pos hG) (adjMatrix_mulVec_evc hG) heig

/-- Any entrywise strictly positive eigenvector of `G.adjMatrix ℝ` on a connected graph is a
positive scalar multiple of `evc G` and has eigenvalue `G.adjSpectralRadius`. -/
theorem eq_evc_of_pos_mulVec_eq_smul {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 < w i) {r : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ w = r • w) :
    (∃ c : ℝ, 0 < c ∧ w = c • evc G) ∧ r = G.adjSpectralRadius := by
  obtain ⟨i₀⟩ := hG.nonempty
  have hw0 : w ≠ 0 := fun h0 ↦ (hw i₀).ne' (congrFun h0 i₀)
  have hr : r = G.adjSpectralRadius :=
    hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun i ↦ (hw i).le) hw0 heig
  obtain ⟨c, rfl⟩ := eq_smul_evc_of_mulVec_eq hG (hr ▸ heig)
  have hci : 0 < c * evc G i₀ := hw i₀
  have hc : 0 < c := pos_of_mul_pos_left hci (evc_pos hG i₀).le
  exact ⟨⟨c, hc, rfl⟩, hr⟩

/-- Uniqueness of the unit nonnegative eigenvector: any entrywise nonnegative unit eigenvector of
`G.adjMatrix ℝ` on a connected finite simple graph equals `evc G`. -/
theorem eq_evc_of_nonneg_norm {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : w ⬝ᵥ w = 1) {r : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ w = r • w) :
    w = evc G := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hr : r = G.adjSpectralRadius :=
    hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hw hw0 heig
  obtain ⟨c, rfl⟩ := eq_smul_evc_of_mulVec_eq hG (hr ▸ heig)
  have hc2 : c * c = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, evc_dotProduct_self hG,
      mul_one] at hnorm
    exact hnorm
  obtain ⟨i₀⟩ := hG.nonempty
  have hc_nonneg : 0 ≤ c := nonneg_of_mul_nonneg_left (hw i₀) (evc_pos hG i₀)
  have hfact : (c - 1) * (c + 1) = 0 := by linear_combination hc2
  rcases mul_eq_zero.mp hfact with hsub | hadd
  · rw [sub_eq_zero.mp hsub, one_smul]
  · exfalso
    linarith

end EigenvectorCentrality

/-! ### 3. Symmetry Invariance and Automorphism Orbits -/

section OrbitsAndInvariance

/-- Two vertices `u` and `v` lie in the same orbit under a subgroup `H ≤ Aut(G)` when some
automorphism `φ ∈ H` maps `u` to `v`. -/
def sameSubgroupOrbit {V : Type*} (G : SimpleGraph V) (H : Subgroup (G ≃g G)) (u v : V) : Prop :=
  ∃ φ ∈ H, φ u = v

/-- Definitional unfolding of `sameSubgroupOrbit`. -/
theorem sameSubgroupOrbit_def {V : Type*} (G : SimpleGraph V) (H : Subgroup (G ≃g G)) (u v : V) :
    sameSubgroupOrbit G H u v = ∃ φ ∈ H, φ u = v :=
  rfl

/-- Two vertices `u` and `v` lie in the same full automorphism orbit of `G`. -/
def sameOrbit {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  sameSubgroupOrbit G ⊤ u v

/-- Definitional unfolding of `sameOrbit`. -/
theorem sameOrbit_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    sameOrbit G u v = sameSubgroupOrbit G ⊤ u v :=
  rfl

/-- Characterization of `sameOrbit G u v` via existence of a graph automorphism mapping `u` to `v`.
-/
theorem sameOrbit_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    sameOrbit G u v ↔ ∃ φ : G ≃g G, φ u = v := by
  simp [sameOrbit_def, sameSubgroupOrbit_def]

/-- Reflexivity of `sameSubgroupOrbit`. -/
theorem sameSubgroupOrbit_refl {V : Type*} (G : SimpleGraph V) (H : Subgroup (G ≃g G)) (u : V) :
    sameSubgroupOrbit G H u u :=
  ⟨1, H.one_mem, rfl⟩

/-- Symmetry of `sameSubgroupOrbit`. -/
theorem sameSubgroupOrbit_symm {V : Type*} (G : SimpleGraph V) (H : Subgroup (G ≃g G)) {u v : V}
    (h : sameSubgroupOrbit G H u v) :
    sameSubgroupOrbit G H v u := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨φ⁻¹, H.inv_mem hφ, by simp⟩

/-- Transitivity of `sameSubgroupOrbit`. -/
theorem sameSubgroupOrbit_trans {V : Type*} (G : SimpleGraph V) (H : Subgroup (G ≃g G))
    {u v w : V} (h1 : sameSubgroupOrbit G H u v) (h2 : sameSubgroupOrbit G H v w) :
    sameSubgroupOrbit G H u w := by
  obtain ⟨φ, hφ, rfl⟩ := h1
  obtain ⟨ψ, hψ, rfl⟩ := h2
  exact ⟨ψ * φ, H.mul_mem hψ hφ, rfl⟩

/-- `sameSubgroupOrbit G H` is an equivalence relation on `V`. -/
theorem equivalence_sameSubgroupOrbit {V : Type*} (G : SimpleGraph V) (H : Subgroup (G ≃g G)) :
    Equivalence (sameSubgroupOrbit G H) :=
  ⟨sameSubgroupOrbit_refl G H, fun h ↦ sameSubgroupOrbit_symm G H h,
    fun h1 h2 ↦ sameSubgroupOrbit_trans G H h1 h2⟩

/-- Reflexivity of `sameOrbit`. -/
theorem sameOrbit_refl {V : Type*} (G : SimpleGraph V) (u : V) : sameOrbit G u u :=
  sameSubgroupOrbit_refl G ⊤ u

/-- Symmetry of `sameOrbit`. -/
theorem sameOrbit_symm {V : Type*} (G : SimpleGraph V) {u v : V} (h : sameOrbit G u v) :
    sameOrbit G v u :=
  sameSubgroupOrbit_symm G ⊤ h

/-- Transitivity of `sameOrbit`. -/
theorem sameOrbit_trans {V : Type*} (G : SimpleGraph V) {u v w : V} (h1 : sameOrbit G u v)
    (h2 : sameOrbit G v w) :
    sameOrbit G u w :=
  sameSubgroupOrbit_trans G ⊤ h1 h2

/-- `sameOrbit G` is an equivalence relation on `V`. -/
theorem equivalence_sameOrbit {V : Type*} (G : SimpleGraph V) : Equivalence (sameOrbit G) :=
  equivalence_sameSubgroupOrbit G ⊤

/-- The eigenvector centrality of a connected graph is fixed by every automorphism permutation
matrix: `P *ᵥ evc G = evc G`. -/
theorem autPermMatrix_mulVec_evc {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (φ : G ≃g G) :
    autPermMatrix φ.toEquiv *ᵥ evc G = evc G := by
  classical
  let y : V → ℝ := autPermMatrix φ.toEquiv *ᵥ evc G
  have hy_comp : y = evc G ∘ φ.toEquiv := autPermMatrix_mulVec φ.toEquiv (evc G)
  have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ by
    rw [hy_comp]
    exact evc_nonneg G (φ i)
  have hy_norm : y ⬝ᵥ y = 1 := by
    simp only [dotProduct, hy_comp, Function.comp_apply]
    exact (Equiv.sum_comp φ.toEquiv fun j ↦ evc G j * evc G j).trans (evc_dotProduct_self hG)
  have hy_eig : G.adjMatrix ℝ *ᵥ y = G.adjSpectralRadius • y := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, ← autPermMatrix_mul_adjMatrix G φ, ← Matrix.mulVec_mulVec,
      adjMatrix_mulVec_evc hG, Matrix.mulVec_smul]
  exact eq_evc_of_nonneg_norm hG hy_nn hy_norm hy_eig

/-- Automorphism invariance of `evc G` entrywise: `evc G (φ v) = evc G v`. -/
theorem evc_comp_aut {V : Type*} [Fintype V] (G : SimpleGraph V) (φ : G ≃g G) (v : V) :
    evc G (φ v) = evc G v := by
  classical
  by_cases hG : G.Connected
  · have h := congrFun (autPermMatrix_mulVec_evc hG φ) v
    simpa [autPermMatrix_mulVec] using h
  · simp [evc_of_not_connected hG]

/-- A vector `w : V → ℝ` is invariant under the permutation matrices of a subgroup `H ≤ Aut(G)`
if and only if `w` is constant on every `H`-orbit. -/
theorem invariant_iff_const_on_orbits {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (H : Subgroup (G ≃g G)) (w : V → ℝ) :
    (∀ φ ∈ H, autPermMatrix φ.toEquiv *ᵥ w = w) ↔
      (∀ u v, sameSubgroupOrbit G H u v → w u = w v) := by
  refine ⟨fun hinv u v ⟨φ, hφ, hφu⟩ ↦ ?_, fun hconst φ hφ ↦ ?_⟩
  · subst hφu
    have h := congrFun (hinv φ hφ) u
    rw [autPermMatrix_mulVec] at h
    exact h.symm
  · ext u
    rw [autPermMatrix_mulVec]
    exact (hconst u (φ u) ⟨φ, hφ, rfl⟩).symm

/-- Vertices in the same automorphism orbit of a connected graph have equal eigenvector centrality.
-/
theorem evc_eq_of_sameOrbit {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (huv : sameOrbit G u v) :
    evc G u = evc G v := by
  classical
  obtain ⟨φ, -, rfl⟩ := huv
  have h := congrFun (autPermMatrix_mulVec_evc hG φ) u
  simpa [autPermMatrix_mulVec] using h.symm

/-- Distinct eigenvector centralities certify distinct automorphism orbits in a connected graph. -/
theorem not_sameOrbit_of_evc_ne {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (hne : evc G u ≠ evc G v) :
    ¬ sameOrbit G u v :=
  fun huv ↦ hne (evc_eq_of_sameOrbit hG huv)

/-- If `evc G` is injective on a connected finite simple graph `G`, then `G` is asymmetric (has
trivial automorphism group). -/
theorem subsingleton_aut_of_injective_evc {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hinj : Function.Injective (evc G)) :
    Subsingleton (G ≃g G) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  ext v
  exact hinj ((evc_eq_of_sameOrbit hG ((sameOrbit_iff G v (φ v)).mpr ⟨φ, rfl⟩)).symm.trans
    (evc_eq_of_sameOrbit hG ((sameOrbit_iff G v (ψ v)).mpr ⟨ψ, rfl⟩)))

/-- Equivalence reducing orbit coincidence with equal EVC to the converse direction alone. -/
theorem evc_eq_iff_sameOrbit_iff {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    (∀ u v, evc G u = evc G v ↔ sameOrbit G u v) ↔
      (∀ u v, evc G u = evc G v → sameOrbit G u v) :=
  ⟨fun h u v heq ↦ (h u v).mp heq, fun h u v ↦ ⟨h u v, evc_eq_of_sameOrbit hG⟩⟩

end OrbitsAndInvariance

/-! ### 4. Positive-Semidefiniteness Note for Adjacency and Laplacian Matrices -/

section PositiveSemidefiniteness

/-- The real adjacency matrix of a connected simple graph on `|V| ≥ 2` vertices is never positive
semidefinite. -/
theorem not_posSemidef_adjMatrix_of_nontrivial {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ¬ (G.adjMatrix ℝ).PosSemidef := by
  intro hpsd
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hG u v
  have ⟨u', hadj⟩ : ∃ u', G.Adj u u' := by
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ b _ hadj _ => exact ⟨b, hadj⟩
  let x : V →₀ ℝ := Finsupp.single u 1 + Finsupp.single u' (-1)
  have hnn : 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * G.adjMatrix ℝ i j * xj :=
    hpsd.2 x
  have hinner (i : V) (xi : ℝ) :
      (x.sum fun j xj ↦ star xi * G.adjMatrix ℝ i j * xj) =
        star xi * (G.adjMatrix ℝ i u - G.adjMatrix ℝ i u') := by
    dsimp only [x]
    rw [Finsupp.sum_add_index' (fun _ ↦ by rw [mul_zero]) (fun _ _ _ ↦ by rw [mul_add]),
      Finsupp.sum_single_index (by rw [mul_zero]), Finsupp.sum_single_index (by rw [mul_zero])]
    ring
  have houter :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * G.adjMatrix ℝ i j * xj) =
        (G.adjMatrix ℝ u u - G.adjMatrix ℝ u u') -
          (G.adjMatrix ℝ u' u - G.adjMatrix ℝ u' u') := by
    simp_rw [hinner]
    dsimp only [x]
    rw [Finsupp.sum_add_index' (fun _ ↦ by rw [star_zero, zero_mul])
        (fun _ _ _ ↦ by rw [star_add, add_mul]),
      Finsupp.sum_single_index (by rw [star_zero, zero_mul]),
      Finsupp.sum_single_index (by rw [star_zero, zero_mul]),
      star_one, star_neg, star_one]
    ring
  rw [houter, adjMatrix_apply, adjMatrix_apply, adjMatrix_apply, adjMatrix_apply] at hnn
  have h1 : ¬ G.Adj u u := G.loopless.irrefl u
  have h2 : ¬ G.Adj u' u' := G.loopless.irrefl u'
  have h3 : G.Adj u' u := hadj.symm
  simp only [h1, h2, hadj, h3, ↓reduceIte] at hnn
  linarith

/-- The real Laplacian matrix of any finite simple graph is positive semidefinite. -/
theorem lapMatrix_posSemidef {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).PosSemidef :=
  SimpleGraph.posSemidef_lapMatrix ℝ G

end PositiveSemidefiniteness

/-! ### 5. Rayleigh–Residual Eigenvector Enclosure and Diagonal Dominance -/

section RayleighResidualEnclosure

private lemma two_mul_apply_le_sq_add_sq (a b c : ℝ) :
    -(2 * a * b * c) ≤ |a| * (b ^ 2 + c ^ 2) := by
  have h1 : -(2 * a * b * c) ≤ |2 * a * b * c| := neg_le_abs _
  have h2 : |2 * a * b * c| = |a| * (2 * |b| * |c|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    ring
  have h3 : 2 * |b| * |c| ≤ b ^ 2 + c ^ 2 := by
    nlinarith [sq_abs b, sq_abs c, sq_nonneg (|b| - |c|)]
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (abs_nonneg a))

/-- A symmetric diagonally dominant real matrix is quadratic-form nonnegative. -/
theorem dotProduct_mulVec_nonneg_of_diagDom {V : Type*} [Fintype V] [DecidableEq V]
    {R : Matrix V V ℝ} (hR : R.IsSymm) (hdom : ∀ i, ∑ j with j ≠ i, |R i j| ≤ R i i)
    (y : V → ℝ) :
    0 ≤ y ⬝ᵥ (R *ᵥ y) := by
  have hfilter : ∀ i : V, Finset.univ.filter (· ≠ i) = Finset.univ.erase i := fun i ↦ by
    ext j
    simp
  have hquad : y ⬝ᵥ (R *ᵥ y) =
      ∑ i : V, R i i * y i ^ 2 +
        ∑ i : V, ∑ j with j ≠ i, R i j * y i * y j := by
    have hsplit : ∀ i : V, ∑ j : V, R i j * y i * y j =
        R i i * y i ^ 2 + ∑ j with j ≠ i, R i j * y i * y j := fun i ↦ by
      rw [hfilter i, ← Finset.add_sum_erase Finset.univ (fun j ↦ R i j * y i * y j)
        (Finset.mem_univ i)]
      ring_nf
    calc y ⬝ᵥ (R *ᵥ y) = ∑ i : V, ∑ j : V, R i j * y i * y j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ i : V, (R i i * y i ^ 2 + ∑ j with j ≠ i, R i j * y i * y j) :=
          Finset.sum_congr rfl fun i _ ↦ hsplit i
      _ = ∑ i : V, R i i * y i ^ 2 + ∑ i : V, ∑ j with j ≠ i, R i j * y i * y j :=
          Finset.sum_add_distrib
  have hswap : ∑ i : V, ∑ j with j ≠ i, |R i j| * y j ^ 2 =
      ∑ j : V, ∑ i with i ≠ j, |R j i| * y j ^ 2 := by
    simp only [Finset.sum_filter, ne_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij, Ne.symm hij, hR.apply j i]
  have hdom_sq₁ : ∑ i : V, ∑ j with j ≠ i, |R i j| * y i ^ 2 ≤ ∑ i : V, R i i * y i ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)
  have hdom_sq₂ : ∑ i : V, ∑ j with j ≠ i, |R i j| * y j ^ 2 ≤ ∑ j : V, R j j * y j ^ 2 := by
    rw [hswap]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hdom j) (sq_nonneg _)
  have hterm : -∑ i : V, ∑ j with j ≠ i, 2 * R i j * y i * y j ≤
      ∑ i : V, ∑ j with j ≠ i, (|R i j| * y i ^ 2 + |R i j| * y j ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [mul_add] using two_mul_apply_le_sq_add_sq (R i j) (y i) (y j)
  have hsum_add : ∑ i : V, ∑ j with j ≠ i, (|R i j| * y i ^ 2 + |R i j| * y j ^ 2) =
      ∑ i : V, ∑ j with j ≠ i, |R i j| * y i ^ 2 +
        ∑ i : V, ∑ j with j ≠ i, |R i j| * y j ^ 2 := by
    simp only [Finset.sum_add_distrib]
  have h2 : 0 ≤ 2 * (y ⬝ᵥ (R *ᵥ y)) := by
    rw [hquad]
    have hmul2 : ∑ i : V, ∑ j with j ≠ i, 2 * R i j * y i * y j =
        2 * ∑ i : V, ∑ j with j ≠ i, R i j * y i * y j := by
      simp only [Finset.mul_sum, mul_assoc]
    linarith
  linarith

/-- A symmetric diagonally dominant real matrix is positive semidefinite. -/
theorem psd_of_diagDom {V : Type*} [Fintype V] [DecidableEq V] {R : Matrix V V ℝ}
    (hR : R.IsSymm) (hdom : ∀ i, ∑ j with j ≠ i, |R i j| ≤ R i i) :
    R.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hR) fun y ↦ by
    simpa only [star_trivial] using dotProduct_mulVec_nonneg_of_diagDom hR hdom y

private lemma eigenvalue_orth_evc_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (w : V → ℝ) {c μ : ℝ}
    (hray : ∀ y : V → ℝ,
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - c * (w ⬝ᵥ y) ^ 2 ≤ μ * (y ⬝ᵥ y))
    {v : V → ℝ} (hv_ne : v ≠ 0) {lam : ℝ} (hv_eig : G.adjMatrix ℝ *ᵥ v = lam • v)
    (hv_orth : v ⬝ᵥ evc G = 0) :
    lam ≤ μ := by
  have hv_pos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := v)).mpr hv_ne
  have hlam_le_rho : lam ≤ G.adjSpectralRadius := by
    have hray_v := G.adjSpectralRadius_dotProduct_mulVec_le v
    rw [hv_eig, dotProduct_smul, smul_eq_mul] at hray_v
    exact le_of_mul_le_mul_right hray_v hv_pos
  by_cases hwv : w ⬝ᵥ v = 0
  · have h := hray v
    rw [hwv, sq, mul_zero, mul_zero, sub_zero, hv_eig, dotProduct_smul, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h hv_pos
  · let a : ℝ := w ⬝ᵥ v
    let b : ℝ := -(w ⬝ᵥ evc G)
    let y : V → ℝ := a • evc G + b • v
    have hy_w : w ⬝ᵥ y = 0 := by
      simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, a, b]
      ring
    have hy_evc : y ⬝ᵥ evc G = a := by
      simp only [y, add_dotProduct, smul_dotProduct, smul_eq_mul, evc_dotProduct_self hG, hv_orth]
      ring
    have hy_ne : y ≠ 0 := fun h0 ↦ hwv (by simpa [h0, a] using hy_evc.symm)
    have hy_pos : 0 < y ⬝ᵥ y := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr hy_ne
    have hevc_v : evc G ⬝ᵥ v = 0 := dotProduct_comm (evc G) v ▸ hv_orth
    have hy_norm : y ⬝ᵥ y = a ^ 2 + b ^ 2 * (v ⬝ᵥ v) := by
      simp only [y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        evc_dotProduct_self hG, hv_orth, hevc_v]
      ring
    have hy_ray : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
        a ^ 2 * G.adjSpectralRadius + b ^ 2 * lam * (v ⬝ᵥ v) := by
      have hAy : G.adjMatrix ℝ *ᵥ y =
          (a * G.adjSpectralRadius) • evc G + (b * lam) • v := by
        simp only [y, Matrix.mulVec_add, Matrix.mulVec_smul, adjMatrix_mulVec_evc hG, hv_eig,
          smul_smul]
      rw [hAy]
      simp only [y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        evc_dotProduct_self hG, hv_orth, hevc_v]
      ring
    have hlam_y : lam * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
      rw [hy_norm, hy_ray]
      nlinarith [sq_nonneg a]
    have h := hray y
    rw [hy_w, sq, mul_zero, mul_zero, sub_zero] at h
    exact le_of_mul_le_mul_right (hlam_y.trans h) hy_pos

private lemma spectral_dotProduct_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hH : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ x = ∑ k : V, (hH.eigenvectorBasis.repr (WithLp.toLp 2 x) k) ^ 2 := by
  let b := hH.eigenvectorBasis
  let xLp : EuclideanSpace ℝ V := WithLp.toLp 2 x
  calc x ⬝ᵥ x = ∑ i : V, x i ^ 2 := by simp [dotProduct, sq]
    _ = ‖xLp‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq xLp).symm
    _ = ‖b.repr xLp‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
    _ = ∑ k : V, (b.repr xLp k) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr xLp)

/-- Rayleigh–residual eigenvector enclosure bound: if `G` is connected and the quadratic form of
`G.adjMatrix ℝ` minus `c (w ⬝ᵥ y)^2` is bounded above by `μ ‖y‖^2` with `μ < lamHat`, then the
orthogonal component `r = w - (evc G ⬝ᵥ w) • evc G` satisfies
`(lamHat - μ)^2 * ‖r‖^2 ≤ ‖G.adjMatrix ℝ *ᵥ w - lamHat • w‖^2`. -/
theorem rayleigh_residual_evc_dist_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (w : V → ℝ) {c μ lamHat : ℝ}
    (hμ : μ < lamHat)
    (hray : ∀ y : V → ℝ,
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - c * (w ⬝ᵥ y) ^ 2 ≤ μ * (y ⬝ᵥ y)) :
    (lamHat - μ) ^ 2 *
        ((w - (evc G ⬝ᵥ w) • evc G) ⬝ᵥ (w - (evc G ⬝ᵥ w) • evc G)) ≤
      (G.adjMatrix ℝ *ᵥ w - lamHat • w) ⬝ᵥ (G.adjMatrix ℝ *ᵥ w - lamHat • w) := by
  classical
  let hH := G.isHermitian_adjMatrix_real
  let b := hH.eigenvectorBasis
  let α : ℝ := evc G ⬝ᵥ w
  let r : V → ℝ := w - α • evc G
  let res : V → ℝ := G.adjMatrix ℝ *ᵥ w - lamHat • w
  change (lamHat - μ) ^ 2 * (r ⬝ᵥ r) ≤ res ⬝ᵥ res
  rw [spectral_dotProduct_eq_sum hH r, spectral_dotProduct_eq_sum hH res, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let bk : V → ℝ := ⇑(b k)
  let lamk : ℝ := hH.eigenvalues k
  have hbk_ne : bk ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (b.orthonormal.ne_zero k)
  have hbk_eig : G.adjMatrix ℝ *ᵥ bk = lamk • bk := hH.mulVec_eigenvectorBasis k
  have hrepr_apply : ∀ u : V → ℝ, b.repr (WithLp.toLp 2 u) k = bk ⬝ᵥ u := fun u ↦ by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  by_cases hrho : lamk = G.adjSpectralRadius
  · obtain ⟨s, hs⟩ := eq_smul_evc_of_mulVec_eq hG (hrho ▸ hbk_eig)
    have hr_evc : evc G ⬝ᵥ r = 0 := by
      simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, evc_dotProduct_self hG, α]
      ring
    have hcoeff : b.repr (WithLp.toLp 2 r) k = 0 := by
      rw [hrepr_apply r, hs, smul_dotProduct, smul_eq_mul, hr_evc, mul_zero]
    rw [hcoeff, zero_pow two_ne_zero, mul_zero]
    exact sq_nonneg _
  · have hbk_orth : bk ⬝ᵥ evc G = 0 := by
      have hcomm : lamk * (bk ⬝ᵥ evc G) = G.adjSpectralRadius * (bk ⬝ᵥ evc G) := by
        calc lamk * (bk ⬝ᵥ evc G) = (lamk • bk) ⬝ᵥ evc G := by rw [smul_dotProduct, smul_eq_mul]
          _ = (G.adjMatrix ℝ *ᵥ bk) ⬝ᵥ evc G := by rw [hbk_eig]
          _ = bk ⬝ᵥ (G.adjMatrix ℝ *ᵥ evc G) := by
            rw [dotProduct_comm, (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
              dotProduct_comm]
          _ = bk ⬝ᵥ (G.adjSpectralRadius • evc G) := by rw [adjMatrix_mulVec_evc hG]
          _ = G.adjSpectralRadius * (bk ⬝ᵥ evc G) := by rw [dotProduct_smul, smul_eq_mul]
      have hdiff : (lamk - G.adjSpectralRadius) * (bk ⬝ᵥ evc G) = 0 := by
        linear_combination hcomm
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hrho)
    have hlam_le : lamk ≤ μ := eigenvalue_orth_evc_le hG w hray hbk_ne hbk_eig hbk_orth
    have hgap_sq : (lamHat - μ) ^ 2 ≤ (lamk - lamHat) ^ 2 := by
      nlinarith [hμ, hlam_le]
    have hbk_r : bk ⬝ᵥ r = bk ⬝ᵥ w := by
      simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, hbk_orth, mul_zero, sub_zero]
    have hbk_res : bk ⬝ᵥ res = (lamk - lamHat) * (bk ⬝ᵥ r) := by
      have hsym : bk ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = lamk * (bk ⬝ᵥ w) := by
        calc bk ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = w ⬝ᵥ (G.adjMatrix ℝ *ᵥ bk) :=
              (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm
          _ = w ⬝ᵥ (lamk • bk) := by rw [hbk_eig]
          _ = lamk * (bk ⬝ᵥ w) := by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      simp only [res, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsym, hbk_r]
      ring
    rw [hrepr_apply r, hrepr_apply res, hbk_res, mul_pow]
    exact mul_le_mul_of_nonneg_right hgap_sq (sq_nonneg _)

/-- Rayleigh–residual orbit separation: if the residual bound holds and
`2 * ‖A *ᵥ w - lamHat • w‖^2 < (lamHat - μ)^2 * (w u - w v)^2`, then `evc G u ≠ evc G v`. -/
theorem evc_ne_of_rayleigh_residual {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} {c μ lamHat : ℝ}
    (hμ : μ < lamHat)
    (hray : ∀ y : V → ℝ,
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - c * (w ⬝ᵥ y) ^ 2 ≤ μ * (y ⬝ᵥ y))
    {u v : V}
    (hgap : 2 * ((G.adjMatrix ℝ *ᵥ w - lamHat • w) ⬝ᵥ (G.adjMatrix ℝ *ᵥ w - lamHat • w)) <
      (lamHat - μ) ^ 2 * (w u - w v) ^ 2) :
    evc G u ≠ evc G v := by
  classical
  intro heq
  let α : ℝ := evc G ⬝ᵥ w
  let r : V → ℝ := w - α • evc G
  let res : V → ℝ := G.adjMatrix ℝ *ᵥ w - lamHat • w
  have hencl : (lamHat - μ) ^ 2 * (r ⬝ᵥ r) ≤ res ⬝ᵥ res :=
    rayleigh_residual_evc_dist_le hG w hμ hray
  have hr_diff : r u - r v = w u - w v := by
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heq]
    ring
  have huv : u ≠ v := by
    rintro rfl
    have hres_nonneg : 0 ≤ res ⬝ᵥ res :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (res i)
    linarith
  have hsq_uv : r u ^ 2 + r v ^ 2 ≤ r ⬝ᵥ r := by
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ sq_nonneg (r i)
    rw [Finset.sum_pair huv] at hsum
    simpa only [dotProduct, sq] using hsum
  have hdiff_sq : (w u - w v) ^ 2 ≤ 2 * (r ⬝ᵥ r) := by
    rw [← hr_diff]
    have h2 : (r u - r v) ^ 2 ≤ 2 * (r u ^ 2 + r v ^ 2) := by nlinarith [sq_nonneg (r u + r v)]
    linarith
  have hmul : (lamHat - μ) ^ 2 * (w u - w v) ^ 2 ≤ 2 * ((lamHat - μ) ^ 2 * (r ⬝ᵥ r)) := by
    have h2 := mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg (lamHat - μ))
    linarith
  linarith

end RayleighResidualEnclosure

end Papers.arxiv_2102_06957
