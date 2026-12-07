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
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.PosDef

/-!
# Cluster Manifolds, Quotient Laplacians, and Master Stability Decoupling

Formalizes the diffusive-coupling Laplacian identity, equitable orbit partitions of graph
automorphism subgroups, the quotient Laplacian matrix, complete cluster synchronization (CCS)
and global synchronization (GS) manifold invariance, Fréchet linearization of the coupled
network vector field, and modal decoupling of the GS variational equations into Master Stability
Function (MSF) modes over an arbitrary real normed space.

## Main declarations

* `sum_lapMatrix_row`, `diffusiveCoupling_eq_neg_lapMatrix`: row-sum vanishing and Laplacian
  reformulation of diffusive network coupling.
* `orbitSetoid`, `orbitSetoid_iff`, `OrbitType`, `orbitProj`, `orbitProj_def`,
  `orbitProj_eq_iff`, `orbitProj_apply_mem`: orbit partition induced by an automorphism subgroup.
* `orbitPartition_adjMatrix_equitable`, `orbitPartition_lapMatrix_equitable`: equitability of
  the adjacency and Laplacian matrices across automorphism orbits.
* `quotientLaplacian`, `quotientLaplacian_def`, `quotientLaplacian_apply`,
  `sum_quotientLaplacian_row`, `lapMatrix_smul_comp_orbit`: quotient Laplacian on `OrbitType`.
* `networkRHS`, `networkRHS_def`, `networkRHS_eq_laplacian`, `CoupledNetworkSol`,
  `coupledNetworkSol_iff`, `quotientRHS`, `quotientRHS_def`, `networkRHS_comp_orbit`,
  `QuotientClusterSol`, `quotientClusterSol_iff`, `ccs_manifold_invariant`,
  `gs_manifold_invariant`, `gs_is_ccs`: coupled ODE dynamics and CCS/GS manifold invariance.
* `networkRHSFDeriv`, `networkRHSFDeriv_apply`, `networkRHS_hasFDerivAt`,
  `networkRHS_hasFDerivAt_ccs`, `CCSVariationalSol`, `ccsVariationalSol_iff`: Fréchet
  derivative of the coupled vector field and the CCS variational equation.
* `modalCoord`, `modalCoord_def`, `modalLift`, `modalLift_def`, `modalCoord_modalLift`,
  `modalLift_modalCoord`, `modalCoord_lapMatrix_apply`, `GSVariationalSol`, `MSFVariationalSol`,
  `gsVariationalSol_iff_msf`, `lapMatrix_eigenvalues_nonneg`,
  `exists_lapMatrix_eigenvalue_zero`: eigenbasis change of coordinates and MSF decoupling.

## Source correspondence

* `Paper_Cluster.tex` Eq. (2) and `Supplementary.tex` Sec. III:
  `diffusiveCoupling_eq_neg_lapMatrix`, `sum_lapMatrix_row`, `orbitSetoid`, `OrbitType`,
  `orbitProj`, `orbitPartition_lapMatrix_equitable`, `quotientLaplacian`,
  `quotientLaplacian_apply`, `ccs_manifold_invariant`, `networkRHS_hasFDerivAt`,
  `CCSVariationalSol`.
* `Supplementary.tex` Sec. IV: `gs_manifold_invariant`, `gs_is_ccs`, `modalCoord`, `modalLift`,
  `modalCoord_lapMatrix_apply`, `GSVariationalSol`, `MSFVariationalSol`,
  `gsVariationalSol_iff_msf`, `lapMatrix_eigenvalues_nonneg`, `exists_lapMatrix_eigenvalue_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06957

open Finset Matrix

/-! ### 1. Diffusive Coupling and Graph Laplacian -/

section DiffusiveCoupling

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma lapMatrix_apply_eq (i j : V) :
    G.lapMatrix ℝ i j = (if i = j then (G.degree i : ℝ) else 0) - G.adjMatrix ℝ i j := by
  let e : V → ℝ := Pi.single j 1
  have hmv : (G.lapMatrix ℝ *ᵥ e) i = G.lapMatrix ℝ i j := by simp [e]
  rw [← hmv, G.lapMatrix_mulVec_apply]
  have he : ∀ u : V, e u = if u = j then 1 else 0 := fun u ↦ by simp [e, Pi.single_apply]
  simp only [he, Finset.sum_ite_eq', G.mem_neighborFinset, SimpleGraph.adjMatrix_apply, mul_ite,
    mul_one, mul_zero]

/-- Every row of the real graph Laplacian `G.lapMatrix ℝ` sums to `0`. -/
theorem sum_lapMatrix_row (i : V) : ∑ j : V, G.lapMatrix ℝ i j = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) i

/-- Diffusive coupling along a simple graph equals minus the Laplacian matrix action. -/
theorem diffusiveCoupling_eq_neg_lapMatrix {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : E → E) (x : V → E) (i : V) :
    ∑ j : V, G.adjMatrix ℝ i j • (H (x j) - H (x i)) =
      - ∑ j : V, G.lapMatrix ℝ i j • H (x j) := by
  have hdeg : (∑ j : V, G.adjMatrix ℝ i j) = G.degree i := by
    simpa [mulVec, dotProduct] using G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := i)
  have hdiff : ∑ j : V, G.adjMatrix ℝ i j • (H (x j) - H (x i)) =
      (∑ j : V, G.adjMatrix ℝ i j • H (x j)) - (G.degree i : ℝ) • H (x i) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hdeg]
  have hlap : ∑ j : V, G.lapMatrix ℝ i j • H (x j) =
      (G.degree i : ℝ) • H (x i) - ∑ j : V, G.adjMatrix ℝ i j • H (x j) := by
    have hs := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
      congrArg (· • H (x j)) (lapMatrix_apply_eq G i j)
    simpa [sub_smul, Finset.sum_sub_distrib] using hs
  rw [hdiff, hlap, neg_sub]

end DiffusiveCoupling

/-! ### 2. Orbit Partitions, Equitability, and Quotient Laplacian -/

section OrbitPartition

variable {V : Type*}

/-- Equivalence relation on vertices induced by the action of a subgroup `K` of graph
automorphisms of `G`. -/
def orbitSetoid (G : SimpleGraph V) (K : Subgroup (G ≃g G)) : Setoid V where
  r u v := ∃ φ ∈ K, φ u = v
  iseqv :=
    { refl := fun u ↦ ⟨1, K.one_mem, rfl⟩
      symm := fun ⟨φ, hφ, h⟩ ↦ ⟨φ⁻¹, K.inv_mem hφ, by simp [← h]⟩
      trans := fun ⟨φ, hφ, h₁⟩ ⟨ψ, hψ, h₂⟩ ↦
        ⟨ψ * φ, K.mul_mem hψ hφ, by simp [RelIso.mul_apply, h₁, h₂]⟩ }

/-- Characterization of vertex equivalence under `orbitSetoid`. -/
theorem orbitSetoid_iff {G : SimpleGraph V} {K : Subgroup (G ≃g G)} {u v : V} :
    (orbitSetoid G K).r u v ↔ ∃ φ ∈ K, φ u = v := Iff.rfl

/-- Type of automorphism-group orbits (clusters) of `G` under `K`. -/
abbrev OrbitType (G : SimpleGraph V) (K : Subgroup (G ≃g G)) := Quotient (orbitSetoid G K)

/-- Quotient projection mapping each vertex to its `K`-orbit. -/
def orbitProj (G : SimpleGraph V) (K : Subgroup (G ≃g G)) : V → OrbitType G K := Quotient.mk _

/-- Definitional unfolding of `orbitProj`. -/
theorem orbitProj_def (G : SimpleGraph V) (K : Subgroup (G ≃g G)) (u : V) :
    orbitProj G K u = Quotient.mk (orbitSetoid G K) u := rfl

/-- Two vertices have the same orbit projection if and only if some automorphism in `K` maps one
to the other. -/
theorem orbitProj_eq_iff {G : SimpleGraph V} {K : Subgroup (G ≃g G)} {u v : V} :
    orbitProj G K u = orbitProj G K v ↔ ∃ φ ∈ K, φ u = v :=
  Quotient.eq (r := orbitSetoid G K)

/-- Every element of `K` preserves orbit projections. -/
theorem orbitProj_apply_mem {G : SimpleGraph V} {K : Subgroup (G ≃g G)}
    {φ : G ≃g G} (hφ : φ ∈ K) (u : V) :
    orbitProj G K (φ u) = orbitProj G K u :=
  orbitProj_eq_iff.mpr ⟨φ⁻¹, K.inv_mem hφ, by simp⟩

/-- Classical finiteness of the orbit quotient on a finite vertex type. -/
noncomputable instance instFintypeOrbitType [Fintype V] (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) : Fintype (OrbitType G K) := Fintype.ofFinite _

/-- Classical decidable equality on the orbit quotient `OrbitType G K`. -/
noncomputable instance instDecidableEqOrbitType (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) : DecidableEq (OrbitType G K) := Classical.decEq _

private lemma adjMatrix_apply_iso (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : G ≃g G) (i j : V) : G.adjMatrix ℝ (φ i) (φ j) = G.adjMatrix ℝ i j := by
  simp [SimpleGraph.adjMatrix_apply, φ.map_adj_iff]

private lemma lapMatrix_apply_iso [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G) (i j : V) :
    G.lapMatrix ℝ (φ i) (φ j) = G.lapMatrix ℝ i j := by
  have hdeg : G.degree (φ i) = G.degree i := by
    rw [← G.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr (φ.mapNeighborSet i).symm
  rw [lapMatrix_apply_eq, lapMatrix_apply_eq, adjMatrix_apply_iso, hdeg]
  simp [φ.apply_eq_iff_eq]

private lemma orbit_sum_bij [Fintype V] (G : SimpleGraph V) (K : Subgroup (G ≃g G))
    (f : V → V → ℝ) {i : V} {φ : G ≃g G} (hφ : φ ∈ K) (hinv : ∀ j, f (φ i) (φ j) = f i j)
    (v : OrbitType G K) :
    ∑ j : V with orbitProj G K j = v, f i j = ∑ j : V with orbitProj G K j = v, f (φ i) j := by
  refine Finset.sum_bij (fun j _ ↦ φ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
    (fun j' hj' ↦ ⟨φ⁻¹ j', ?_, by simp⟩) (fun j _ ↦ (hinv j).symm)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [orbitProj_apply_mem hφ, hj]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    rw [orbitProj_apply_mem (K.inv_mem hφ), hj']

/-- The adjacency matrix of `G` has constant row sums over each `K`-orbit cell for vertices in
the same `K`-orbit. -/
theorem orbitPartition_adjMatrix_equitable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Subgroup (G ≃g G)) {i i' : V} (hii' : orbitProj G K i = orbitProj G K i')
    (v : OrbitType G K) :
    ∑ j : V with orbitProj G K j = v, G.adjMatrix ℝ i j =
      ∑ j : V with orbitProj G K j = v, G.adjMatrix ℝ i' j := by
  obtain ⟨φ, hφ, rfl⟩ := orbitProj_eq_iff.mp hii'
  exact orbit_sum_bij G K (G.adjMatrix ℝ) hφ (adjMatrix_apply_iso G φ i) v

end OrbitPartition

section QuotientLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (K : Subgroup (G ≃g G))

/-- The Laplacian matrix of `G` has constant row sums over each `K`-orbit cell for vertices in
the same `K`-orbit. -/
theorem orbitPartition_lapMatrix_equitable {i i' : V}
    (hii' : orbitProj G K i = orbitProj G K i') (v : OrbitType G K) :
    ∑ j : V with orbitProj G K j = v, G.lapMatrix ℝ i j =
      ∑ j : V with orbitProj G K j = v, G.lapMatrix ℝ i' j := by
  obtain ⟨φ, hφ, rfl⟩ := orbitProj_eq_iff.mp hii'
  exact orbit_sum_bij G K (G.lapMatrix ℝ) hφ (lapMatrix_apply_iso G φ i) v

/-- Quotient Laplacian matrix on `OrbitType G K`, summing row entries of `G.lapMatrix ℝ` over
each target orbit from `Quotient.out u`. -/
noncomputable def quotientLaplacian : Matrix (OrbitType G K) (OrbitType G K) ℝ :=
  Matrix.of fun u v ↦ ∑ j : V with orbitProj G K j = v, G.lapMatrix ℝ (Quotient.out u) j

/-- Definitional unfolding of `quotientLaplacian`. -/
theorem quotientLaplacian_def (u v : OrbitType G K) :
    quotientLaplacian G K u v =
      ∑ j : V with orbitProj G K j = v, G.lapMatrix ℝ (Quotient.out u) j := rfl

/-- The `(u, v)`-entry of `quotientLaplacian G K` equals the row sum over the orbit `v` from any
vertex representative `i` of `u`. -/
theorem quotientLaplacian_apply {i : V} {u v : OrbitType G K} (hi : orbitProj G K i = u) :
    quotientLaplacian G K u v = ∑ j : V with orbitProj G K j = v, G.lapMatrix ℝ i j :=
  orbitPartition_lapMatrix_equitable G K ((Quotient.out_eq u).trans hi.symm) v

/-- Every row of `quotientLaplacian G K` sums to `0`. -/
theorem sum_quotientLaplacian_row (u : OrbitType G K) :
    ∑ v : OrbitType G K, quotientLaplacian G K u v = 0 := by
  simp_rw [quotientLaplacian_def]
  rw [Finset.sum_fiberwise Finset.univ (orbitProj G K) (G.lapMatrix ℝ (Quotient.out u))]
  exact sum_lapMatrix_row G (Quotient.out u)

/-- Action of the graph Laplacian on any function constant on `K`-orbits reduces to the action of
`quotientLaplacian G K`. -/
theorem lapMatrix_smul_comp_orbit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : OrbitType G K → E) (i : V) :
    ∑ j : V, G.lapMatrix ℝ i j • S (orbitProj G K j) =
      ∑ v : OrbitType G K, quotientLaplacian G K (orbitProj G K i) v • S v := by
  rw [← Finset.sum_fiberwise Finset.univ (orbitProj G K)
    (fun j ↦ G.lapMatrix ℝ i j • S (orbitProj G K j))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [quotientLaplacian_apply G K rfl, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

end QuotientLaplacian

/-! ### 3. Coupled Network ODE, CCS, and GS Manifold Invariance -/

section NetworkODE

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Right-hand side of the diffusively coupled network ODE at vertex `i` for local vector field
`F`, coupling operator `Ecpl`, and coupling map `H`. -/
def networkRHS (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E) (x : V → E) (i : V) : E :=
  F (x i) + Ecpl (∑ j : V, G.adjMatrix ℝ i j • (H (x j) - H (x i)))

/-- Definitional unfolding of `networkRHS`. -/
theorem networkRHS_def (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E) (x : V → E) (i : V) :
    networkRHS G F Ecpl H x i =
      F (x i) + Ecpl (∑ j : V, G.adjMatrix ℝ i j • (H (x j) - H (x i))) := rfl

/-- Laplacian form of `networkRHS`. -/
theorem networkRHS_eq_laplacian [DecidableEq V] (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E)
    (x : V → E) (i : V) :
    networkRHS G F Ecpl H x i = F (x i) - Ecpl (∑ j : V, G.lapMatrix ℝ i j • H (x j)) := by
  rw [networkRHS_def, diffusiveCoupling_eq_neg_lapMatrix, Ecpl.map_neg, ← sub_eq_add_neg]

/-- Predicate asserting that `x : ℝ → V → E` solves the coupled network ODE on `G`. -/
def CoupledNetworkSol (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E) (x : ℝ → V → E) : Prop :=
  ∀ t i, HasDerivAt (fun τ ↦ x τ i) (networkRHS G F Ecpl H (x t) i) t

/-- Characterization of `CoupledNetworkSol`. -/
theorem coupledNetworkSol_iff (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E) (x : ℝ → V → E) :
    CoupledNetworkSol G F Ecpl H x ↔
      ∀ t i, HasDerivAt (fun τ ↦ x τ i) (networkRHS G F Ecpl H (x t) i) t := Iff.rfl

/-- Global Synchronization (GS) manifold invariance on a nonempty vertex set: a trajectory `s`
solves the uncoupled nodal ODE `s' = F(s)` if and only if `fun t _ ↦ s t` solves the coupled
network ODE. -/
theorem gs_manifold_invariant [Nonempty V] (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E)
    (s : ℝ → E) :
    (∀ t, HasDerivAt s (F (s t)) t) ↔ CoupledNetworkSol G F Ecpl H (fun t _ ↦ s t) := by
  have hconst : ∀ (t : ℝ) (i : V), networkRHS G F Ecpl H (fun _ ↦ s t) i = F (s t) :=
    fun t i ↦ by simp [networkRHS_def]
  refine ⟨fun hs t i ↦ ?_, fun hx t ↦ ?_⟩
  · rw [hconst]; exact hs t
  · obtain ⟨i⟩ := ‹Nonempty V›
    simpa [hconst] using hx t i

end NetworkODE

section CCSManifold

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (K : Subgroup (G ≃g G))

/-- Reduced right-hand side on `OrbitType G K` induced by `quotientLaplacian`. -/
noncomputable def quotientRHS (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E)
    (S : OrbitType G K → E) (u : OrbitType G K) : E :=
  F (S u) - Ecpl (∑ v : OrbitType G K, quotientLaplacian G K u v • H (S v))

/-- Definitional unfolding of `quotientRHS`. -/
theorem quotientRHS_def (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E)
    (S : OrbitType G K → E) (u : OrbitType G K) :
    quotientRHS G K F Ecpl H S u =
      F (S u) - Ecpl (∑ v : OrbitType G K, quotientLaplacian G K u v • H (S v)) := rfl

/-- On states constant along `K`-orbits, `networkRHS` reduces to `quotientRHS`. -/
theorem networkRHS_comp_orbit (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E)
    (S : OrbitType G K → E) (i : V) :
    networkRHS G F Ecpl H (fun j ↦ S (orbitProj G K j)) i =
      quotientRHS G K F Ecpl H S (orbitProj G K i) := by
  rw [networkRHS_eq_laplacian, quotientRHS_def]; congr 2
  exact lapMatrix_smul_comp_orbit G K (fun u ↦ H (S u)) i

/-- Predicate asserting that `S : ℝ → OrbitType G K → E` solves the reduced quotient ODE for the
orbit partition induced by `K`. -/
def QuotientClusterSol (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E)
    (S : ℝ → OrbitType G K → E) : Prop :=
  ∀ t u, HasDerivAt (fun τ ↦ S τ u) (quotientRHS G K F Ecpl H (S t) u) t

/-- Characterization of `QuotientClusterSol`. -/
theorem quotientClusterSol_iff (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E)
    (S : ℝ → OrbitType G K → E) :
    QuotientClusterSol G K F Ecpl H S ↔
      ∀ t u, HasDerivAt (fun τ ↦ S τ u) (quotientRHS G K F Ecpl H (S t) u) t := Iff.rfl

/-- Complete Cluster Synchronization (CCS) manifold invariance: an orbit-indexed trajectory `S`
solves the quotient ODE if and only if its lift `fun t i ↦ S t (orbitProj G K i)` solves the full
coupled network ODE. -/
theorem ccs_manifold_invariant (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E)
    (S : ℝ → OrbitType G K → E) :
    QuotientClusterSol G K F Ecpl H S ↔
      CoupledNetworkSol G F Ecpl H (fun t i ↦ S t (orbitProj G K i)) := by
  refine ⟨fun hS t i ↦ ?_, fun hx t u ↦ ?_⟩
  · rw [networkRHS_comp_orbit]; exact hS t (orbitProj G K i)
  · obtain ⟨i, rfl⟩ := (Quotient.mk_surjective : Function.Surjective (orbitProj G K)) u
    have hi := hx t i
    rwa [networkRHS_comp_orbit] at hi

/-- Every solution of the uncoupled nodal ODE induces a synchronous solution of the CCS quotient
ODE. -/
theorem gs_is_ccs (F : E → E) (Ecpl : E →L[ℝ] E) (H : E → E) (s : ℝ → E) :
    (∀ t, HasDerivAt s (F (s t)) t) → QuotientClusterSol G K F Ecpl H (fun t _ ↦ s t) := by
  intro hs t u
  simpa [quotientRHS_def, ← Finset.sum_smul, sum_quotientLaplacian_row] using hs t

end CCSManifold

/-! ### 4. Variational Linearization and Master Stability Decoupling -/

section Linearization

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Continuous linear map representing the Fréchet derivative of `networkRHS G F Ecpl H` at
state `x : V → E` given nodal Jacobians `DF` and `DH`. -/
noncomputable def networkRHSFDeriv (DF : E → E →L[ℝ] E) (Ecpl : E →L[ℝ] E) (DH : E → E →L[ℝ] E)
    (x : V → E) : (V → E) →L[ℝ] (V → E) :=
  ContinuousLinearMap.pi fun i ↦
    (DF (x i)).comp (ContinuousLinearMap.proj i) -
      Ecpl.comp (∑ j : V, G.lapMatrix ℝ i j • ((DH (x j)).comp (ContinuousLinearMap.proj j)))

/-- Coordinate evaluation of `networkRHSFDeriv`. -/
@[simp]
theorem networkRHSFDeriv_apply (DF : E → E →L[ℝ] E) (Ecpl : E →L[ℝ] E) (DH : E → E →L[ℝ] E)
    (x δx : V → E) (i : V) :
    networkRHSFDeriv G DF Ecpl DH x δx i =
      DF (x i) (δx i) - Ecpl (∑ j : V, G.lapMatrix ℝ i j • DH (x j) (δx j)) := by
  simp [networkRHSFDeriv]

/-- Fréchet differentiability of the coupled network right-hand side `networkRHS G F Ecpl H` at
state `x` with explicit derivative `networkRHSFDeriv G DF Ecpl DH x`. -/
theorem networkRHS_hasFDerivAt {F : E → E} {DF : E → E →L[ℝ] E} (Ecpl : E →L[ℝ] E)
    {H : E → E} {DH : E → E →L[ℝ] E} {x : V → E}
    (hF : ∀ i, HasFDerivAt F (DF (x i)) (x i)) (hH : ∀ i, HasFDerivAt H (DH (x i)) (x i)) :
    HasFDerivAt (fun y : V → E ↦ networkRHS G F Ecpl H y)
      (networkRHSFDeriv G DF Ecpl DH x) x := by
  have heq : (fun y : V → E ↦ networkRHS G F Ecpl H y) =
      fun y i ↦ F (y i) - Ecpl (∑ j : V, G.lapMatrix ℝ i j • H (y j)) := by
    ext y i; exact networkRHS_eq_laplacian G F Ecpl H y i
  rw [heq, hasFDerivAt_pi']
  intro i
  exact ((hF i).comp x (hasFDerivAt_apply i x)).sub <|
    Ecpl.hasFDerivAt.comp x <| HasFDerivAt.fun_sum fun j _ ↦
      ((hH j).comp x (hasFDerivAt_apply j x)).const_smul (G.lapMatrix ℝ i j)

/-- Specialization of `networkRHS_hasFDerivAt` along a CCS state `fun i ↦ S (orbitProj G K i)`. -/
theorem networkRHS_hasFDerivAt_ccs (K : Subgroup (G ≃g G)) {F : E → E} {DF : E → E →L[ℝ] E}
    (Ecpl : E →L[ℝ] E) {H : E → E} {DH : E → E →L[ℝ] E} {S : OrbitType G K → E}
    (hF : ∀ u, HasFDerivAt F (DF (S u)) (S u)) (hH : ∀ u, HasFDerivAt H (DH (S u)) (S u)) :
    HasFDerivAt (fun y : V → E ↦ networkRHS G F Ecpl H y)
      (networkRHSFDeriv G DF Ecpl DH (fun i ↦ S (orbitProj G K i)))
      (fun i ↦ S (orbitProj G K i)) :=
  networkRHS_hasFDerivAt G Ecpl (fun i ↦ hF (orbitProj G K i)) (fun i ↦ hH (orbitProj G K i))

/-- Linearized variational ODE along a CCS trajectory `S : ℝ → OrbitType G K → E`. -/
def CCSVariationalSol (K : Subgroup (G ≃g G)) (DF : E → E →L[ℝ] E) (Ecpl : E →L[ℝ] E)
    (DH : E → E →L[ℝ] E) (S : ℝ → OrbitType G K → E) (δx : ℝ → V → E) : Prop :=
  ∀ t i, HasDerivAt (fun τ ↦ δx τ i)
    (DF (S t (orbitProj G K i)) (δx t i) -
      Ecpl (∑ j : V, G.lapMatrix ℝ i j • DH (S t (orbitProj G K j)) (δx t j))) t

/-- Characterization of `CCSVariationalSol`. -/
theorem ccsVariationalSol_iff (K : Subgroup (G ≃g G)) (DF : E → E →L[ℝ] E) (Ecpl : E →L[ℝ] E)
    (DH : E → E →L[ℝ] E) (S : ℝ → OrbitType G K → E) (δx : ℝ → V → E) :
    CCSVariationalSol G K DF Ecpl DH S δx ↔
      ∀ t i, HasDerivAt (fun τ ↦ δx τ i)
        (networkRHSFDeriv G DF Ecpl DH (fun j ↦ S t (orbitProj G K j)) (δx t) i) t := by
  simp [CCSVariationalSol]

end Linearization

section ModalCoords

variable {V E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Projection of a perturbation field `δx : V → E` onto the `k`-th orthonormal Laplacian
eigenmode. -/
noncomputable def modalCoord [AddCommGroup E] [Module ℝ E] (δx : V → E) (k : V) : E :=
  ∑ i : V, ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp i • δx i

/-- Definitional unfolding of `modalCoord`. -/
theorem modalCoord_def [AddCommGroup E] [Module ℝ E] (δx : V → E) (k : V) :
    modalCoord G δx k =
      ∑ i : V, ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp i • δx i := rfl

/-- Reconstruction of a node-space perturbation field from its Laplacian modal coordinates `ξ`. -/
noncomputable def modalLift [AddCommGroup E] [Module ℝ E] (ξ : V → E) (i : V) : E :=
  ∑ k : V, ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp i • ξ k

/-- Definitional unfolding of `modalLift`. -/
theorem modalLift_def [AddCommGroup E] [Module ℝ E] (ξ : V → E) (i : V) :
    modalLift G ξ i =
      ∑ k : V, ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp i • ξ k := rfl

private lemma eigenvectorBasis_inner_eq (k k' : V) :
    ∑ i : V, ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp i *
        ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k').ofLp i =
      if k = k' then 1 else 0 := by
  have horth := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.inner_eq_ite k k'
  rw [PiLp.inner_apply] at horth; simpa [RCLike.inner_apply, mul_comm] using horth

private lemma eigenvectorBasis_sum_repr_entry (i j : V) :
    ∑ k : V, ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp i *
        ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp j =
      if i = j then 1 else 0 := by
  let b := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis
  have hi := congrArg (fun v : EuclideanSpace ℝ V ↦ v.ofLp i)
    (b.sum_repr' (EuclideanSpace.single j (1 : ℝ)))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul] at hi
  simpa [EuclideanSpace.single, PiLp.single_apply, mul_comm] using hi

/-- `modalCoord G` is a left inverse to `modalLift G`. -/
@[simp]
theorem modalCoord_modalLift [AddCommGroup E] [Module ℝ E] (ξ : V → E) (k : V) :
    modalCoord G (modalLift G ξ) k = ξ k := by
  simp_rw [modalCoord_def, modalLift_def, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, eigenvectorBasis_inner_eq G k, ite_smul, one_smul, zero_smul]
  simp

/-- `modalLift G` is a left inverse to `modalCoord G`. -/
@[simp]
theorem modalLift_modalCoord [AddCommGroup E] [Module ℝ E] (δx : V → E) (i : V) :
    modalLift G (modalCoord G δx) i = δx i := by
  simp_rw [modalLift_def, modalCoord_def, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, eigenvectorBasis_sum_repr_entry G i, ite_smul, one_smul, zero_smul]
  simp

private lemma sum_eigenvectorBasis_mul_lapMatrix (k j : V) :
    ∑ i : V, G.lapMatrix ℝ i j * ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp i =
      (G.isHermitian_lapMatrix ℝ).eigenvalues k *
        ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp j := by
  have heig := congrFun ((G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis k) j
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans heig
  rw [(G.isSymm_lapMatrix ℝ).apply i j]

/-- Diagonalization identity for `modalCoord G` against the Laplacian matrix and any continuous
linear operator `L : E →L[ℝ] E`. -/
theorem modalCoord_lapMatrix_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (δx : V → E) (k : V) :
    ∑ i : V, ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k).ofLp i •
        (∑ j : V, G.lapMatrix ℝ i j • L (δx j)) =
      (G.isHermitian_lapMatrix ℝ).eigenvalues k • L (modalCoord G δx k) := by
  let b := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis
  let lam := (G.isHermitian_lapMatrix ℝ).eigenvalues
  calc ∑ i : V, (b k).ofLp i • (∑ j : V, G.lapMatrix ℝ i j • L (δx j))
      = ∑ j : V, (∑ i : V, G.lapMatrix ℝ i j * (b k).ofLp i) • L (δx j) := by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    _ = ∑ j : V, (lam k * (b k).ofLp j) • L (δx j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [sum_eigenvectorBasis_mul_lapMatrix]
    _ = lam k • L (modalCoord G δx k) := by
        rw [modalCoord_def, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [L.map_smul, smul_smul]

/-- All Laplacian eigenvalues of a finite simple graph are nonnegative. -/
theorem lapMatrix_eigenvalues_nonneg (k : V) :
    0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues k :=
  (G.isHermitian_lapMatrix ℝ).posSemidef_iff_eigenvalues_nonneg.mp (G.posSemidef_lapMatrix ℝ) k

/-- On a nonempty finite vertex set, `0` occurs among the Laplacian eigenvalues of `G`. -/
theorem exists_lapMatrix_eigenvalue_zero [Nonempty V] :
    ∃ k : V, (G.isHermitian_lapMatrix ℝ).eigenvalues k = 0 := by
  have hmem := G.zero_mem_spectrum_lapMatrix ℝ
  rwa [(G.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues, Set.mem_range] at hmem

end ModalCoords

section MSFDecoupling

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearized variational ODE around the Global Synchronization (GS) manifold `s : ℝ → E`. -/
def GSVariationalSol [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (DF : E → E →L[ℝ] E) (Ecpl : E →L[ℝ] E) (DH : E → E →L[ℝ] E)
    (s : ℝ → E) (δx : ℝ → V → E) : Prop :=
  ∀ t i, HasDerivAt (fun τ ↦ δx τ i)
    (DF (s t) (δx t i) - Ecpl (∑ j : V, G.lapMatrix ℝ i j • DH (s t) (δx t j))) t

/-- Master Stability Function (MSF) variational ODE at scalar Laplacian eigenvalue `μ`. -/
def MSFVariationalSol (DF : E → E →L[ℝ] E) (Ecpl : E →L[ℝ] E) (DH : E → E →L[ℝ] E)
    (μ : ℝ) (s : ℝ → E) (ξ : ℝ → E) : Prop :=
  ∀ t, HasDerivAt ξ (DF (s t) (ξ t) - μ • Ecpl (DH (s t) (ξ t))) t

/-- Spectral decoupling equivalence between the GS variational system and the family of decoupled
MSF variational equations indexed by the Laplacian eigenvalues. -/
theorem gsVariationalSol_iff_msf [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (DF : E → E →L[ℝ] E) (Ecpl : E →L[ℝ] E) (DH : E → E →L[ℝ] E)
    (s : ℝ → E) (δx : ℝ → V → E) :
    GSVariationalSol G DF Ecpl DH s δx ↔
      ∀ k : V, MSFVariationalSol DF Ecpl DH
        ((G.isHermitian_lapMatrix ℝ).eigenvalues k) s (fun τ ↦ modalCoord G (δx τ) k) := by
  let b := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis
  let lam := (G.isHermitian_lapMatrix ℝ).eigenvalues
  refine ⟨fun h k t ↦ ?_, fun h t i ↦ ?_⟩
  · have hsum : HasDerivAt (fun τ ↦ modalCoord G (δx τ) k)
        (∑ i : V, (b k).ofLp i •
          (DF (s t) (δx t i) - Ecpl (∑ j : V, G.lapMatrix ℝ i j • DH (s t) (δx t j)))) t := by
      simp_rw [modalCoord_def]; exact HasDerivAt.fun_sum fun i _ ↦ (h t i).const_smul ((b k).ofLp i)
    have hval :
        ∑ i : V, (b k).ofLp i •
            (DF (s t) (δx t i) - Ecpl (∑ j : V, G.lapMatrix ℝ i j • DH (s t) (δx t j))) =
          DF (s t) (modalCoord G (δx t) k) -
            lam k • Ecpl (DH (s t) (modalCoord G (δx t) k)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]; congr 1
      · rw [modalCoord_def, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ ((DF (s t)).map_smul _ _).symm
      · simp_rw [← Ecpl.map_smul]
        rw [← map_sum Ecpl, modalCoord_lapMatrix_apply G (DH (s t)) (δx t) k, Ecpl.map_smul]
    rwa [hval] at hsum
  · have hsum : HasDerivAt (fun τ ↦ δx τ i)
        (∑ k : V, (b k).ofLp i •
          (DF (s t) (modalCoord G (δx t) k) -
            lam k • Ecpl (DH (s t) (modalCoord G (δx t) k)))) t := by
      have hfun : (fun τ ↦ δx τ i) = fun τ ↦ ∑ k : V, (b k).ofLp i • modalCoord G (δx τ) k :=
        funext fun τ ↦ (modalLift_modalCoord G (δx τ) i).symm
      rw [hfun]; exact HasDerivAt.fun_sum fun k _ ↦ (h k t).const_smul ((b k).ofLp i)
    have hval :
        ∑ k : V, (b k).ofLp i •
            (DF (s t) (modalCoord G (δx t) k) -
              lam k • Ecpl (DH (s t) (modalCoord G (δx t) k))) =
          DF (s t) (δx t i) - Ecpl (∑ j : V, G.lapMatrix ℝ i j • DH (s t) (δx t j)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]; congr 1
      · conv_rhs => rw [← modalLift_modalCoord G (δx t) i, modalLift_def, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ ((DF (s t)).map_smul _ _).symm
      · simp_rw [← Ecpl.map_smul]; rw [← map_sum Ecpl]; congr 1
        conv_rhs =>
          rw [← modalLift_modalCoord G (fun i' ↦ ∑ j : V, G.lapMatrix ℝ i' j • DH (s t) (δx t j)) i,
            modalLift_def]
        exact Finset.sum_congr rfl fun k _ ↦
          congrArg ((b k).ofLp i • ·) (modalCoord_lapMatrix_apply G (DH (s t)) (δx t) k).symm
    rwa [hval] at hsum

end MSFDecoupling

end Papers.arxiv_2102_06957
