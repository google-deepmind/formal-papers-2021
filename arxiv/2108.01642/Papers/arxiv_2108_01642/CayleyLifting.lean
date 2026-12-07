module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Lifting Chromatic Recurrence from Topological Abelian Groups

This module formalizes Section 5 of John T. Griesmer,
*Separating topological recurrence from measurable recurrence: exposition and extension of Kriz's
example* (`arXiv:2108.01642v4`), under standard Lean axioms: given an abelian group `G`, a
Hausdorff topological abelian group
`K`, a homomorphism `ρ : G →+ K`, a subset `E : Set G` with `Dense (ρ '' E)`, and an open subset
`U : Set K`, every finite graph admitting a copy in `SimpleGraph.addCayley U` (in particular,
every finite subgraph of `SimpleGraph.addCayley U`) admits a copy in
`SimpleGraph.addCayley (S₀ : Set G)` for some finite subset `S₀ : Finset G` satisfying
`(S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E)` and `(0 : G) ∉ S₀`, and hence also in
`SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))`. Consequently, chromatic number lower bounds for finite
subgraphs of `SimpleGraph.addCayley U` lift to `SimpleGraph.addCayley (S₀ : Set G)` and
`SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))`.

## Main declarations

- `Papers.arxiv_2108_01642.exists_inj_map_mem_preimage_of_dense`: selects an injective map
  `g : V → G` into `E` preserving differences lying in an open set `U : Set K` along `ρ`.
- `Papers.arxiv_2108_01642.exists_finset_copy_addCayley_of_copy`: lifts a `SimpleGraph.Copy` of
  a finite graph `ℋ` in `SimpleGraph.addCayley U` to `SimpleGraph.addCayley (S₀ : Set G)` for a
  finite zero-free subset `S₀ ⊆ ρ ⁻¹' U ∩ (E - E)`.
- `Papers.arxiv_2108_01642.exists_copy_addCayley_of_copy`: `SimpleGraph.Copy` form of Cayley
  graph lifting into `SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))`.
- `Papers.arxiv_2108_01642.exists_finset_copy_addCayley_of_finite_subgraph`: finite-subgraph
  form of Cayley graph lifting into `SimpleGraph.addCayley (S₀ : Set G)` for finite zero-free
  `S₀ ⊆ ρ ⁻¹' U ∩ (E - E)`.
- `Papers.arxiv_2108_01642.exists_copy_addCayley_of_finite_subgraph`: finite-subgraph form of
  Cayley graph lifting into `SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))`.
- `Papers.arxiv_2108_01642.exists_finset_chromaticNumber_le_addCayley_of_copy` and
  `Papers.arxiv_2108_01642.chromaticNumber_le_addCayley_of_copy`: chromatic number lower-bound
  lifting from a finite graph `ℋ` admitting a copy in `SimpleGraph.addCayley U`.
- `Papers.arxiv_2108_01642.exists_finset_chromaticNumber_le_addCayley` and
  `Papers.arxiv_2108_01642.chromaticNumber_le_addCayley_of_finite_subgraph`: chromatic number
  lower-bound lifting from a finite subgraph of `SimpleGraph.addCayley U`.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`
(`KrizInDiff_revised_denseness.tex`):
  - Section 5 (`\label{sec:CopyCayley}`, lines 730–756):
    - Lemma `\label{lem:CopyCayley}` (first assertion, `Copy` and `Subgraph` forms):
      `Papers.arxiv_2108_01642.exists_inj_map_mem_preimage_of_dense`,
      `Papers.arxiv_2108_01642.exists_finset_copy_addCayley_of_copy`,
      `Papers.arxiv_2108_01642.exists_copy_addCayley_of_copy`,
      `Papers.arxiv_2108_01642.exists_finset_copy_addCayley_of_finite_subgraph`,
      `Papers.arxiv_2108_01642.exists_copy_addCayley_of_finite_subgraph`.
    - Lemma `\label{lem:CopyCayley}` (second assertion, chromatic number lifting):
      `Papers.arxiv_2108_01642.exists_finset_chromaticNumber_le_addCayley_of_copy`,
      `Papers.arxiv_2108_01642.chromaticNumber_le_addCayley_of_copy`,
      `Papers.arxiv_2108_01642.exists_finset_chromaticNumber_le_addCayley`,
      `Papers.arxiv_2108_01642.chromaticNumber_le_addCayley_of_finite_subgraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_01642

open scoped Pointwise
open Topology

section CayleyLifting

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [TopologicalSpace K]
  [IsTopologicalAddGroup K] [T2Space K] {ρ : G →+ K} {E : Set G}

/-- Given a homomorphism `ρ : G →+ K` into a Hausdorff topological abelian group `K`, a subset
`E : Set G` with `ρ '' E` dense in `K`, an open set `U : Set K`, and a finite set `V : Finset K`,
there exists an injective map `g : V → G` with values in `E` such that `v.1 - v'.1 ∈ U` implies
`g v - g v' ∈ ρ ⁻¹' U` (and hence `g v - g v' ∈ ρ ⁻¹' U ∩ (E - E)`). -/
theorem exists_inj_map_mem_preimage_of_dense (hE : Dense (ρ '' E)) {U : Set K}
    (hU : IsOpen U) (V : Finset K) :
    ∃ g : V → G, Function.Injective g ∧ (∀ v : V, g v ∈ E) ∧
      ∀ v v' : V, (v : K) - v' ∈ U → g v - g v' ∈ ρ ⁻¹' U := by
  classical
  let P_U : Finset (K × K) := (V ×ˢ V).filter fun p ↦ p.1 - p.2 ∈ U
  let P_ne : Finset (K × K) := (V ×ˢ V).filter fun p ↦ p.1 ≠ p.2
  let W₁ : Set K := ⋂ p ∈ P_U, (fun w ↦ (p.1 - p.2) + w) ⁻¹' U
  let W₂ : Set K := ⋂ p ∈ P_ne, ({p.1 - p.2} : Set K)ᶜ
  have hW₁_open : IsOpen W₁ :=
    isOpen_biInter_finset fun _ _ ↦ hU.preimage (continuous_const.add continuous_id)
  have hW₁_zero : (0 : K) ∈ W₁ := by
    simp only [W₁, Set.mem_iInter, Set.mem_preimage, add_zero, P_U, Finset.mem_filter]
    exact fun _ h ↦ h.2
  have hW₂_open : IsOpen W₂ :=
    isOpen_biInter_finset fun _ _ ↦ isClosed_singleton.isOpen_compl
  have hW₂_zero : (0 : K) ∈ W₂ := by
    simp only [W₂, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff, P_ne,
      Finset.mem_filter]
    intro p hp h0
    exact hp.2 (sub_eq_zero.mp h0.symm)
  have hW_nhds : W₁ ∩ W₂ ∈ 𝓝 (0 : K) :=
    (hW₁_open.inter hW₂_open).mem_nhds ⟨hW₁_zero, hW₂_zero⟩
  obtain ⟨W₀, hW₀_nhds, hW₀_sub⟩ := exists_nhds_half_neg hW_nhds
  obtain ⟨W', hW'_sub, hW'_open, h0_W'⟩ := mem_nhds_iff.mp hW₀_nhds
  have h_choice : ∀ v : V, ∃ a ∈ E, ρ a - (v : K) ∈ W' := by
    intro v
    have hO_open : IsOpen ((fun x : K ↦ x - (v : K)) ⁻¹' W') :=
      hW'_open.preimage (continuous_id.sub continuous_const)
    have hO_ne : ((fun x : K ↦ x - (v : K)) ⁻¹' W').Nonempty :=
      ⟨(v : K), by simpa using h0_W'⟩
    obtain ⟨y, ⟨a, haE, rfl⟩, hyW'⟩ := hE.exists_mem_open hO_open hO_ne
    exact ⟨a, haE, hyW'⟩
  choose g hgE hgW' using h_choice
  refine ⟨g, fun v v' hvv' ↦ ?_, hgE, fun v v' hsub ↦ ?_⟩
  · by_contra hne
    have hne' : (v' : K) ≠ (v : K) := fun h ↦ hne (Subtype.ext h.symm)
    have hmem_W₂ : (ρ (g v) - (v : K)) - (ρ (g v') - (v' : K)) ∈ W₂ :=
      (hW₀_sub _ (hW'_sub (hgW' v)) _ (hW'_sub (hgW' v'))).2
    have hmem_P : ((v' : K), (v : K)) ∈ P_ne :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨v'.2, v.2⟩, hne'⟩
    have h_not_eq := Set.mem_iInter₂.mp hmem_W₂ ((v' : K), (v : K)) hmem_P
    apply h_not_eq
    rw [Set.mem_singleton_iff, hvv']
    abel
  · have hmem_W₁ : (ρ (g v) - (v : K)) - (ρ (g v') - (v' : K)) ∈ W₁ :=
      (hW₀_sub _ (hW'_sub (hgW' v)) _ (hW'_sub (hgW' v'))).1
    have hmem_P : ((v : K), (v' : K)) ∈ P_U :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨v.2, v'.2⟩, hsub⟩
    have hU_mem := Set.mem_iInter₂.mp hmem_W₁ ((v : K), (v' : K)) hmem_P
    simp only [Set.mem_preimage] at hU_mem
    have h_eq : ρ (g v - g v') =
        ((v : K) - (v' : K)) + ((ρ (g v) - (v : K)) - (ρ (g v') - (v' : K))) := by
      rw [map_sub]
      abel
    rw [Set.mem_preimage, h_eq]
    exact hU_mem

/-- Any finite graph admitting a `SimpleGraph.Copy` in `SimpleGraph.addCayley U` (for open
`U : Set K`) also admits a `SimpleGraph.Copy` in `SimpleGraph.addCayley (S₀ : Set G)` for some
finite zero-free subset `S₀ : Finset G` with `(S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E)`. -/
theorem exists_finset_copy_addCayley_of_copy (hE : Dense (ρ '' E)) {U : Set K}
    (hU : IsOpen U) {V : Type*} [Finite V] {ℋ : SimpleGraph V}
    (φ : SimpleGraph.Copy ℋ (SimpleGraph.addCayley U)) :
    ∃ S₀ : Finset G, (S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E) ∧ (0 : G) ∉ S₀ ∧
      Nonempty (SimpleGraph.Copy ℋ (SimpleGraph.addCayley (S₀ : Set G))) := by
  classical
  cases nonempty_fintype V
  let V_K : Finset K := Finset.univ.image φ
  obtain ⟨g, hg_inj, hgE, hg_diff⟩ := exists_inj_map_mem_preimage_of_dense hE hU V_K
  let f : V → G := fun x ↦ g ⟨φ x, Finset.mem_image_of_mem φ (Finset.mem_univ x)⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    exact φ.injective (Subtype.ext_iff.mp (hg_inj hxy))
  let S₀ : Finset G :=
    ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
      p.1 ≠ p.2 ∧ f p.1 - f p.2 ∈ ρ ⁻¹' U).image fun p ↦ f p.1 - f p.2
  refine ⟨S₀, ?_, ?_, ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩⟩
  · intro s hs
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, Prod.exists, S₀] at hs
    obtain ⟨x, y, ⟨_, hxyU⟩, rfl⟩ := hs
    exact ⟨hxyU, Set.sub_mem_sub (hgE _) (hgE _)⟩
  · intro h0
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Prod.exists, S₀] at h0
    obtain ⟨x, y, ⟨hne, _⟩, hxy⟩ := h0
    exact hne (hf_inj (sub_eq_zero.mp hxy))
  · intro x y hadj
    have hφ_adj : (SimpleGraph.addCayley U).Adj (φ x) (φ y) := φ.toHom.map_adj hadj
    rw [SimpleGraph.addCayley_adj] at hφ_adj ⊢
    refine ⟨hf_inj.ne hadj.ne, ?_⟩
    rcases hφ_adj.2 with h1 | h2
    · left
      rw [neg_add_eq_sub] at h1 ⊢
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(y, x), ?_, rfl⟩)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ y, Finset.mem_univ x⟩,
          hadj.ne.symm, hg_diff _ _ h1⟩
    · right
      rw [neg_add_eq_sub] at h2 ⊢
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ x, Finset.mem_univ y⟩,
          hadj.ne, hg_diff _ _ h2⟩

/-- Any finite graph admitting a `SimpleGraph.Copy` in `SimpleGraph.addCayley U` (for open
`U : Set K`) also admits a `SimpleGraph.Copy` in `SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))`. -/
theorem exists_copy_addCayley_of_copy (hE : Dense (ρ '' E)) {U : Set K} (hU : IsOpen U)
    {V : Type*} [Finite V] {ℋ : SimpleGraph V}
    (φ : SimpleGraph.Copy ℋ (SimpleGraph.addCayley U)) :
    Nonempty (SimpleGraph.Copy ℋ (SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E)))) := by
  obtain ⟨S₀, hS₀_sub, _, ⟨ψ⟩⟩ := exists_finset_copy_addCayley_of_copy hE hU φ
  exact ⟨(SimpleGraph.Copy.ofLE _ _ (SimpleGraph.addCayley_mono hS₀_sub)).comp ψ⟩

/-- Every finite subgraph of `SimpleGraph.addCayley U` (for open `U : Set K`) admits a
`SimpleGraph.Copy` in `SimpleGraph.addCayley (S₀ : Set G)` for some finite zero-free subset
`S₀ : Finset G` with `(S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E)`. -/
theorem exists_finset_copy_addCayley_of_finite_subgraph (hE : Dense (ρ '' E)) {U : Set K}
    (hU : IsOpen U) {ℋ : (SimpleGraph.addCayley U).Subgraph} (hℋ : ℋ.verts.Finite) :
    ∃ S₀ : Finset G, (S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E) ∧ (0 : G) ∉ S₀ ∧
      Nonempty (SimpleGraph.Copy ℋ.coe (SimpleGraph.addCayley (S₀ : Set G))) := by
  have : Finite ℋ.verts := hℋ.to_subtype
  exact exists_finset_copy_addCayley_of_copy hE hU ℋ.coeCopy

/-- Every finite subgraph of `SimpleGraph.addCayley U` (for open `U : Set K`) admits a
`SimpleGraph.Copy` in `SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))`. -/
theorem exists_copy_addCayley_of_finite_subgraph (hE : Dense (ρ '' E)) {U : Set K}
    (hU : IsOpen U) {ℋ : (SimpleGraph.addCayley U).Subgraph} (hℋ : ℋ.verts.Finite) :
    Nonempty (SimpleGraph.Copy ℋ.coe (SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E)))) := by
  have : Finite ℋ.verts := hℋ.to_subtype
  exact exists_copy_addCayley_of_copy hE hU ℋ.coeCopy

/-- If a finite graph `ℋ` with chromatic number at least `k` admits a `SimpleGraph.Copy` in
`SimpleGraph.addCayley U` (for open `U : Set K`), then there exists a finite zero-free subset
`S₀ : Finset G` with `(S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E)` such that
`k ≤ (SimpleGraph.addCayley (S₀ : Set G)).chromaticNumber`. -/
theorem exists_finset_chromaticNumber_le_addCayley_of_copy (hE : Dense (ρ '' E)) {U : Set K}
    (hU : IsOpen U) {V : Type*} [Finite V] {ℋ : SimpleGraph V}
    (φ : SimpleGraph.Copy ℋ (SimpleGraph.addCayley U)) {k : ℕ∞}
    (hk : k ≤ ℋ.chromaticNumber) :
    ∃ S₀ : Finset G, (S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E) ∧ (0 : G) ∉ S₀ ∧
      k ≤ (SimpleGraph.addCayley (S₀ : Set G)).chromaticNumber := by
  obtain ⟨S₀, hS₀_sub, h0, ⟨ψ⟩⟩ := exists_finset_copy_addCayley_of_copy hE hU φ
  exact ⟨S₀, hS₀_sub, h0, hk.trans (SimpleGraph.chromaticNumber_mono_of_hom ψ.toHom)⟩

/-- If a finite graph `ℋ` with chromatic number at least `k` admits a `SimpleGraph.Copy` in
`SimpleGraph.addCayley U` (for open `U : Set K`), then
`k ≤ (SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))).chromaticNumber`. -/
theorem chromaticNumber_le_addCayley_of_copy (hE : Dense (ρ '' E)) {U : Set K}
    (hU : IsOpen U) {V : Type*} [Finite V] {ℋ : SimpleGraph V}
    (φ : SimpleGraph.Copy ℋ (SimpleGraph.addCayley U)) {k : ℕ∞}
    (hk : k ≤ ℋ.chromaticNumber) :
    k ≤ (SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))).chromaticNumber := by
  obtain ⟨ψ⟩ := exists_copy_addCayley_of_copy hE hU φ
  exact hk.trans (SimpleGraph.chromaticNumber_mono_of_hom ψ.toHom)

/-- If `SimpleGraph.addCayley U` (for open `U : Set K`) contains a finite subgraph `ℋ` with
`k ≤ ℋ.coe.chromaticNumber`, then there exists a finite zero-free subset `S₀ : Finset G` with
`(S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E)` and
`k ≤ (SimpleGraph.addCayley (S₀ : Set G)).chromaticNumber`. -/
theorem exists_finset_chromaticNumber_le_addCayley (hE : Dense (ρ '' E)) {U : Set K}
    (hU : IsOpen U) {ℋ : (SimpleGraph.addCayley U).Subgraph} (hℋ : ℋ.verts.Finite)
    {k : ℕ∞} (hk : k ≤ ℋ.coe.chromaticNumber) :
    ∃ S₀ : Finset G, (S₀ : Set G) ⊆ ρ ⁻¹' U ∩ (E - E) ∧ (0 : G) ∉ S₀ ∧
      k ≤ (SimpleGraph.addCayley (S₀ : Set G)).chromaticNumber := by
  have : Finite ℋ.verts := hℋ.to_subtype
  exact exists_finset_chromaticNumber_le_addCayley_of_copy hE hU ℋ.coeCopy hk

/-- If `SimpleGraph.addCayley U` (for open `U : Set K`) contains a finite subgraph `ℋ` with
`k ≤ ℋ.coe.chromaticNumber`, then
`k ≤ (SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))).chromaticNumber`. -/
theorem chromaticNumber_le_addCayley_of_finite_subgraph (hE : Dense (ρ '' E)) {U : Set K}
    (hU : IsOpen U) {ℋ : (SimpleGraph.addCayley U).Subgraph} (hℋ : ℋ.verts.Finite)
    {k : ℕ∞} (hk : k ≤ ℋ.coe.chromaticNumber) :
    k ≤ (SimpleGraph.addCayley (ρ ⁻¹' U ∩ (E - E))).chromaticNumber := by
  have : Finite ℋ.verts := hℋ.to_subtype
  exact chromaticNumber_le_addCayley_of_copy hE hU ℋ.coeCopy hk

end CayleyLifting

end Papers.arxiv_2108_01642
