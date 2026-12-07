module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chengyuan Wu, "Weighted
   Simplicial Complexes and Weighted Analytic Torsions", arXiv:2103.04252,
   https://arxiv.org/abs/2103.04252. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04252.AnalyticTorsion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Section 4 Triangle Examples (``) and Unit-Weight Chain Helpers

Formalization of `Example~\ref{ex-1}` (1) and (2) (Section 4, lines 826–895) of Shiquan Ren and
Chengyuan Wu, *Weighted Simplicial Complexes and Weighted Analytic Torsions*
(`arXiv:2103.04252v2`), proved under standard Lean axioms, together with reusable unit-weight
chain-basis and Hodge-Laplacian evaluation helpers used across the Section 4 examples.

## Main declarations

- `Papers.arxiv_2103_04252.unitChain`,
  `Papers.arxiv_2103_04252.unitChainBasis`,
  `Papers.arxiv_2103_04252.hodgeLaplacian_zero_apply_equiv`,
  `Papers.arxiv_2103_04252.inner_hodgeLaplacian_one_eq_of_isEmpty`,
  `Papers.arxiv_2103_04252.det_eq_det_inner_gram`
- `Papers.arxiv_2103_04252.ex1SolidTriangle`,
  `Papers.arxiv_2103_04252.ex1SolidCore`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_ex1SolidTriangle` (`` (1))
- `Papers.arxiv_2103_04252.ex1HollowTriangle`,
  `Papers.arxiv_2103_04252.ex1HollowCore`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_ex1HollowTriangle`,
  `Papers.arxiv_2103_04252.erratum_ex1HollowTriangle_counterexample` (`` (2))

## Source correspondence

- `main.tex` lines 826–895:
  - Example `\ref{ex-1}` (1) (lines 830–845): `ex1SolidTriangle`,
    `weightedAnalyticTorsion_ex1SolidTriangle`.
  - Example `\ref{ex-1}` (2) (lines 847–894): `ex1HollowTriangle`,
    `weightedAnalyticTorsion_ex1HollowTriangle`, `erratum_ex1HollowTriangle_counterexample`.

## Formalization Notes

- Example `\ref{ex-1}` (2) (lines 877–893): the harmonic generator `h_1` is not normalized by
  `1 / √(∑ (f(v_i) / g(v_i))^2)`, leading to `√(∑ (f(v_i) / g(v_i))^2)` instead of the true
  weighted analytic torsion `∑ (f(v_i) / g(v_i))^2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04252

open scoped InnerProductSpace RealInnerProductSpace

universe u

/-! ### 1. Orthonormal basis, boundary, and determinant helpers for unit-weighted complexes -/

section UnitChainHelpers

/-- Vertex embeddings and `0`/`1`-faces of a `1`-simplex `{a, b}` (`a < b`) in `Fin N`. -/
theorem simplex_face_pair {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    (e : Simplex K 1) {a b : Fin N} (hab : a < b) (hset : e.1.1 = {a, b}) :
    e.vertexEmbedding 0 = a ∧ e.vertexEmbedding 1 = b ∧
      (e.face 0).1.1 = {b} ∧ (e.face 1).1.1 = {a} := by
  have hlt : e.vertexEmbedding 0 < e.vertexEmbedding 1 :=
    e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have hm0 : e.vertexEmbedding 0 ∈ ({a, b} : Finset (Fin N)) :=
    hset ▸ e.vertexEmbedding_mem 0
  have hm1 : e.vertexEmbedding 1 ∈ ({a, b} : Finset (Fin N)) :=
    hset ▸ e.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have h0 : e.vertexEmbedding 0 = a := by
    rcases hm0 with rfl | h0b
    · rfl
    · rcases hm1 with h1a | h1b <;> omega
  have h1 : e.vertexEmbedding 1 = b := by
    rcases hm1 with h1a | rfl
    · omega
    · rfl
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [Simplex.face_val, h0, hset]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_left hx, fun hx ↦ ⟨hx ▸ hab.ne.symm, Or.inr hx⟩⟩
  · rw [Simplex.face_val, h1, hset]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_right hx, fun hx ↦ ⟨hx ▸ hab.ne, Or.inl hx⟩⟩

/-- Unit `n`-chain basis element corresponding to `σ` in `WeightedChainInnerSpace K 1 n`. -/
def unitChain {V : Type u} (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (σ : Simplex (nonvanishingSubcomplex K 1) n) : WeightedChainInnerSpace K (1 : V → ℝ) n :=
  (WithFormInner.toLinear _ _).symm (Finsupp.single σ (1 : ℝ))

/-- Orthonormality of `unitChain` in `WeightedChainInnerSpace K 1 n`. -/
theorem inner_unitChain {V : Type u} [LinearOrder V] (K : PreAbstractSimplicialComplex V)
    (n : ℕ) (σ τ : Simplex (nonvanishingSubcomplex K 1) n) :
    ⟪unitChain K n σ, unitChain K n τ⟫_ℝ =
      (by classical exact if σ = τ then (1 : ℝ) else 0) := by
  classical
  rw [inner_withFormInner, unitChain, unitChain, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, weightedChainForm_single_one]
  simp only [simplexWeight_one, mul_one]

/-- Coordinate extraction `⟪unitChain K n σ, x⟫_ℝ = (WithFormInner.toLinear _ _ x) σ`. -/
theorem inner_unitChain_left {V : Type u}
    (K : PreAbstractSimplicialComplex V) (n : ℕ) (σ : Simplex (nonvanishingSubcomplex K 1) n)
    (x : WeightedChainInnerSpace K (1 : V → ℝ) n) :
    ⟪unitChain K n σ, x⟫_ℝ = (WithFormInner.toLinear _ _ x) σ := by
  rw [inner_withFormInner, unitChain, LinearEquiv.apply_symm_apply,
    weightedChainForm_single_left, simplexWeight_one]
  ring

/-- Extensionality in `WeightedChainInnerSpace K 1 n` via inner products against `unitChain`. -/
theorem eq_of_inner_unitChain_eq {V : Type u}
    (K : PreAbstractSimplicialComplex V) (n : ℕ)
    {x y : WeightedChainInnerSpace K (1 : V → ℝ) n}
    (h : ∀ σ : Simplex (nonvanishingSubcomplex K 1) n,
      ⟪unitChain K n σ, x⟫_ℝ = ⟪unitChain K n σ, y⟫_ℝ) :
    x = y := by
  apply (WithFormInner.toLinear _ _).injective
  ext σ
  simpa only [← inner_unitChain_left] using h σ

/-- Canonical vector-space basis of `WeightedChainInnerSpace K 1 n`. -/
def unitChainBasis {V : Type u} (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Module.Basis (Simplex (nonvanishingSubcomplex K 1) n) ℝ
      (WeightedChainInnerSpace K (1 : V → ℝ) n) :=
  Finsupp.basisSingleOne.map (WithFormInner.toLinear _ _).symm

theorem unitChainBasis_apply {V : Type u}
    (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (σ : Simplex (nonvanishingSubcomplex K 1) n) :
    unitChainBasis K n σ = unitChain K n σ := by
  rfl

/-- Expansion of any chain in `WeightedChainInnerSpace K 1 n` along a finite indexing `e`. -/
theorem expand_unitChain_equiv {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) {k : ℕ}
    (e : Fin k ≃ Simplex (nonvanishingSubcomplex K 1) n)
    (x : WeightedChainInnerSpace K (1 : V → ℝ) n) :
    x = ∑ i : Fin k, ⟪unitChain K n (e i), x⟫_ℝ • unitChain K n (e i) := by
  refine eq_of_inner_unitChain_eq K n fun σ ↦ ?_
  obtain ⟨j, rfl⟩ := e.surjective σ
  rw [inner_sum]
  simp only [inner_smul_right, inner_unitChain]
  classical
  have hsum : ∑ i : Fin k, ⟪unitChain K n (e i), x⟫_ℝ *
      (if e j = e i then (1 : ℝ) else 0) =
      ∑ i : Fin k, if i = j then ⟪unitChain K n (e i), x⟫_ℝ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e j ≠ e i := fun h ↦ hij (e.injective h).symm
      simp [hij, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Action of `subcomplexBoundaryInner K r 1 0` on a `1`-simplex `unitChain`. -/
theorem subcomplexBoundaryInner_unitChain_edge {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (r : V → ℝ)
    (e : Simplex (nonvanishingSubcomplex K 1) 1) :
    subcomplexBoundaryInner K r 1 0 (unitChain K 1 e) =
      r (e.vertexEmbedding 0) • unitChain K 0 (e.face 0) -
        r (e.vertexEmbedding 1) • unitChain K 0 (e.face 1) := by
  apply (WithFormInner.toLinear _ _).injective
  rw [toLinear_subcomplexBoundaryInner_apply, unitChain, LinearEquiv.apply_symm_apply,
    weightedBoundary_single, Fin.sum_univ_two, map_sub, map_smul, map_smul, unitChain, unitChain,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp [sub_eq_add_neg]

/-- Expansion of `hodgeLaplacian K r 1 0 x` along an enumeration `e₁` of `1`-simplices. -/
theorem hodgeLaplacian_zero_apply_equiv {V : Type u} [Finite V] [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (r : V → ℝ) {m : ℕ}
    (e₁ : Fin m ≃ Simplex (nonvanishingSubcomplex K 1) 1)
    (x : WeightedChainInnerSpace K (1 : V → ℝ) 0) :
    hodgeLaplacian K r 1 0 x =
      ∑ c : Fin m, ⟪subcomplexBoundaryInner K r 1 0 (unitChain K 1 (e₁ c)), x⟫_ℝ •
        subcomplexBoundaryInner K r 1 0 (unitChain K 1 (e₁ c)) := by
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [hodgeLaplacian_zero, LinearMap.coe_comp, Function.comp_apply,
    ← LinearMap.adjoint_inner_left (subcomplexBoundaryInner K r 1 0), inner_sum]
  conv_lhs =>
    rw [expand_unitChain_equiv K 1 e₁ ((subcomplexBoundaryInner K r 1 0).adjoint x)]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [inner_smul_right, inner_smul_right, LinearMap.adjoint_inner_right,
    LinearMap.adjoint_inner_left]

/-- When `K` has no `2`-simplices, `⟪x, Δ₁ y⟫ = ⟪d₀ x, d₀ y⟫` for unit `g = 1`. -/
theorem inner_hodgeLaplacian_one_eq_of_isEmpty {V : Type u} [Finite V] [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (r : V → ℝ)
    (hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K 1) 2))
    (x y : WeightedChainInnerSpace K (1 : V → ℝ) 1) :
    ⟪x, hodgeLaplacian K r 1 1 y⟫_ℝ =
      ⟪subcomplexBoundaryInner K r 1 0 x, subcomplexBoundaryInner K r 1 0 y⟫_ℝ := by
  have hd1 : subcomplexBoundaryInner K r 1 1 = 0 := by
    ext z
    apply (WithFormInner.toLinear _ _).injective
    rw [LinearMap.zero_apply, map_zero, toLinear_subcomplexBoundaryInner_apply]
    have hz : WithFormInner.toLinear _ _ z = 0 := Finsupp.ext fun σ ↦ (hEmpty.false σ).elim
    rw [hz, map_zero]
  rw [hodgeLaplacian_succ, hd1, LinearMap.zero_comp, add_zero, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.adjoint_inner_right]

/-- Determinant of a linear endomorphism on `WeightedChainInnerSpace K 1 n` via its Gram
matrix in an orthonormal enumeration `e`. -/
theorem det_eq_det_inner_gram {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) {k : ℕ}
    (e : Fin k ≃ Simplex (nonvanishingSubcomplex K 1) n)
    (T : WeightedChainInnerSpace K (1 : V → ℝ) n →ₗ[ℝ]
      WeightedChainInnerSpace K (1 : V → ℝ) n) :
    LinearMap.det T =
      (Matrix.of fun i j : Fin k ↦
        ⟪unitChain K n (e i), T (unitChain K n (e j))⟫_ℝ).det := by
  let b : Module.Basis (Fin k) ℝ (WeightedChainInnerSpace K (1 : V → ℝ) n) :=
    (unitChainBasis K n).reindex e.symm
  rw [← LinearMap.det_toMatrix b T]
  congr 1
  ext i j
  have hrep : T (unitChain K n (e j)) =
      ∑ l : Fin k, ⟪unitChain K n (e l), T (unitChain K n (e j))⟫_ℝ •
        unitChain K n (e l) :=
    expand_unitChain_equiv K n e (T (unitChain K n (e j)))
  have hbj : b j = unitChain K n (e j) := by
    simp [b, unitChainBasis_apply]
  rw [LinearMap.toMatrix_apply, hbj, hrep, map_sum]
  simp only [map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  have hbl : ∀ l : Fin k, b.repr (unitChain K n (e l)) i = if l = i then (1 : ℝ) else 0 := by
    intro l
    have hl : unitChain K n (e l) = b l := by simp [b, unitChainBasis_apply]
    rw [hl, b.repr_self, Finsupp.single_apply]
  simp_rw [hbl]
  simp

/-- Dimension formula `finrank ℝ (WeightedChainInnerSpace K 1 n) = k` from `Fin k ≃ Simplex`. -/
theorem card_subcomplex_simplex_finrank {V : Type u}
    (K : PreAbstractSimplicialComplex V) (n k : ℕ)
    (e : Fin k ≃ Simplex (nonvanishingSubcomplex K 1) n) :
    Module.finrank ℝ (WeightedChainInnerSpace K (1 : V → ℝ) n) = k := by
  let b : Module.Basis (Fin k) ℝ (WeightedChainInnerSpace K (1 : V → ℝ) n) :=
    (unitChainBasis K n).reindex e.symm
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private theorem fin4_subset_012_cases {σ : Finset (Fin 4)} (hne : σ.Nonempty)
    (hsub : σ ⊆ {0, 1, 2}) :
    (σ.card = 1 ∧ (σ = {0} ∨ σ = {1} ∨ σ = {2})) ∨
      (σ.card = 2 ∧ (σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {1, 2})) ∨
      (σ.card = 3 ∧ σ = {0, 1, 2}) := by
  have hle : σ.card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by decide : ({0, 1, 2} : Finset (Fin 4)).card ≤ 3)
  have hpos : 0 < σ.card := Finset.card_pos.mpr hne
  have hmem_elt : ∀ x ∈ σ, x = (0 : Fin 4) ∨ x = 1 ∨ x = 2 := by
    intro x hx
    have := hsub hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases Nat.lt_trichotomy σ.card 2 with h1 | h2 | h3
  · have hc1 : σ.card = 1 := by omega
    left
    refine ⟨hc1, ?_⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    rcases hmem_elt x (Finset.mem_singleton_self x) with rfl | rfl | rfl <;> simp
  · right; left
    refine ⟨h2, ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    rcases hmem_elt x (by simp) with rfl | rfl | rfl <;>
      rcases hmem_elt y (by simp) with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm 1 0)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm 2 0))
    · exact Or.inr (Or.inr (Finset.pair_comm 2 1))
    · exact absurd rfl hxy
  · have hc3 : σ.card = 3 := by omega
    right; right
    exact ⟨hc3, Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; decide)⟩

end UnitChainHelpers

/-! ### 2. Example 4.1 (``) and Erratum 2 -/

section Example1

/-- Solid triangle on `{0, 1, 2}` with cone edges to `3` in `Fin 4` (`` (1)). -/
def ex1SolidTriangle : PreAbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧
    (σ ⊆ {0, 1, 2} ∨ σ = {0, 3} ∨ σ = {1, 3} ∨ σ = {2, 3} ∨ σ = {3})}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    rcases hσ.2 with h012 | h03 | h13 | h23 | h3
    · exact Or.inl (hτσ.trans h012)
    · have hsub : τ ⊆ {0, 3} := h03 ▸ hτσ
      by_cases h0 : (0 : Fin 4) ∈ τ <;> by_cases h3' : (3 : Fin 4) ∈ τ
      · exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hsub
          (Finset.one_lt_card.mpr ⟨0, h0, 3, h3', by decide⟩)))
      · refine Or.inl fun x hx ↦ ?_
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact by decide
        · exact absurd hx h3'
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Finset.eq_singleton_iff_unique_mem.mpr
          ⟨h3', fun x hx ↦ ?_⟩))))
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        exact hx'.resolve_left (fun hx0 ↦ h0 (hx0 ▸ hx))
      · obtain ⟨x, hx⟩ := hτne
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl <;> contradiction
    · have hsub : τ ⊆ {1, 3} := h13 ▸ hτσ
      by_cases h1 : (1 : Fin 4) ∈ τ <;> by_cases h3' : (3 : Fin 4) ∈ τ
      · exact Or.inr (Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hsub
          (Finset.one_lt_card.mpr ⟨1, h1, 3, h3', by decide⟩))))
      · refine Or.inl fun x hx ↦ ?_
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact by decide
        · exact absurd hx h3'
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Finset.eq_singleton_iff_unique_mem.mpr
          ⟨h3', fun x hx ↦ ?_⟩))))
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        exact hx'.resolve_left (fun hx1 ↦ h1 (hx1 ▸ hx))
      · obtain ⟨x, hx⟩ := hτne
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl <;> contradiction
    · have hsub : τ ⊆ {2, 3} := h23 ▸ hτσ
      by_cases h2 : (2 : Fin 4) ∈ τ <;> by_cases h3' : (3 : Fin 4) ∈ τ
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hsub
          (Finset.one_lt_card.mpr ⟨2, h2, 3, h3', by decide⟩)))))
      · refine Or.inl fun x hx ↦ ?_
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact by decide
        · exact absurd hx h3'
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Finset.eq_singleton_iff_unique_mem.mpr
          ⟨h3', fun x hx ↦ ?_⟩))))
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        exact hx'.resolve_left (fun hx2 ↦ h2 (hx2 ▸ hx))
      · obtain ⟨x, hx⟩ := hτne
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl <;> contradiction
    · have hsub : τ ⊆ {3} := h3 ▸ hτσ
      obtain ⟨x, hx⟩ := hτne
      have hx3 : x = 3 := Finset.mem_singleton.mp (hsub hx)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hx3 ▸ hx, fun y hy ↦ Finset.mem_singleton.mp (hsub hy)⟩))))

/-- Solid triangle on `{0, 1, 2}` inside `Fin 4` (the nonvanishing subcomplex
`ex1SolidTriangle_g^×` when `g 0, g 1, g 2 ≠ 0` and `g 3 = 0`). -/
def ex1SolidCore : PreAbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ σ ⊆ {0, 1, 2}}
  isRelLowerSet_faces _ hσ := ⟨hσ.1, fun _ hτσ hτne ↦ ⟨hτne, hτσ.trans hσ.2⟩⟩

private theorem nonvanishingSubcomplex_ex1SolidTriangle (g : Fin 4 → ℝ)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 = 0) :
    nonvanishingSubcomplex ex1SolidTriangle g = ex1SolidCore := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_nonvanishingSubcomplex_iff_forall]
  change (σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ = {0, 3} ∨ σ = {1, 3} ∨ σ = {2, 3} ∨ σ = {3})) ∧
      (∀ v ∈ σ, g v ≠ 0) ↔ σ.Nonempty ∧ σ ⊆ {0, 1, 2}
  constructor
  · rintro ⟨⟨hne, hcases⟩, hg⟩
    refine ⟨hne, ?_⟩
    rcases hcases with h012 | h03 | h13 | h23 | h3
    · exact h012
    · exact absurd (hg 3 (by simp [h03])) (by simp [hg3])
    · exact absurd (hg 3 (by simp [h13])) (by simp [hg3])
    · exact absurd (hg 3 (by simp [h23])) (by simp [hg3])
    · exact absurd (hg 3 (by simp [h3])) (by simp [hg3])
  · rintro ⟨hne, h012⟩
    refine ⟨⟨hne, Or.inl h012⟩, fun v hv ↦ ?_⟩
    have hv' := h012 hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl <;> assumption

private def ex1SolidCoreEquiv1 :
    Fin 3 ≃ Simplex (nonvanishingSubcomplex ex1SolidCore 1) 1 where
  toFun
    | 0 => ⟨⟨{0, 1}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 1 => ⟨⟨{0, 2}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 2 => ⟨⟨{1, 2}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
  invFun s :=
    if s.1.1 = {0, 1} then 0 else if s.1.1 = {0, 2} then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv s := by
    have hs := (mem_nonvanishingSubcomplex_iff.mp s.1.2).1
    have hcard := s.2
    rcases fin4_subset_012_cases hs.1 hs.2 with ⟨hc, _⟩ | ⟨_, h2⟩ | ⟨hc, _⟩
    · omega
    · rcases h2 with h | h | h
      · exact Simplex.ext (by simp [h])
      · exact Simplex.ext (by simp [h, show ({0, 2} : Finset (Fin 4)) ≠ {0, 1} by decide])
      · exact Simplex.ext (by simp [h, show ({1, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
          show ({1, 2} : Finset (Fin 4)) ≠ {0, 2} by decide])
    · omega

private def ex1SolidCoreEquiv2 :
    Fin 1 ≃ Simplex (nonvanishingSubcomplex ex1SolidCore 1) 2 where
  toFun _ := ⟨⟨{0, 1, 2}, mem_nonvanishingSubcomplex_iff.mpr
    ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
  invFun _ := 0
  left_inv i := by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  right_inv s := by
    have hs := (mem_nonvanishingSubcomplex_iff.mp s.1.2).1
    have hcard := s.2
    rcases fin4_subset_012_cases hs.1 hs.2 with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, h3⟩
    · omega
    · omega
    · exact Simplex.ext h3.symm

private theorem ex1SolidCore_face_012 :
    let t := (ex1SolidCoreEquiv2 0)
    t.vertexEmbedding 0 = 0 ∧ t.vertexEmbedding 1 = 1 ∧ t.vertexEmbedding 2 = 2 ∧
      t.face 0 = ex1SolidCoreEquiv1 2 ∧
      t.face 1 = ex1SolidCoreEquiv1 1 ∧
      t.face 2 = ex1SolidCoreEquiv1 0 := by
  intro t
  have hlt01 : t.vertexEmbedding 0 < t.vertexEmbedding 1 :=
    t.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have hlt12 : t.vertexEmbedding 1 < t.vertexEmbedding 2 :=
    t.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have hm0 : t.vertexEmbedding 0 ∈ ({0, 1, 2} : Finset (Fin 4)) := t.vertexEmbedding_mem 0
  have hm1 : t.vertexEmbedding 1 ∈ ({0, 1, 2} : Finset (Fin 4)) := t.vertexEmbedding_mem 1
  have hm2 : t.vertexEmbedding 2 ∈ ({0, 1, 2} : Finset (Fin 4)) := t.vertexEmbedding_mem 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hv0 : t.vertexEmbedding 0 = 0 := by omega
  have hv1 : t.vertexEmbedding 1 = 1 := by omega
  have hv2 : t.vertexEmbedding 2 = 2 := by omega
  refine ⟨hv0, hv1, hv2, ?_, ?_, ?_⟩
  · exact Simplex.ext (by simp only [Simplex.face_val, hv0]; decide)
  · exact Simplex.ext (by simp only [Simplex.face_val, hv1]; decide)
  · exact Simplex.ext (by simp only [Simplex.face_val, hv2]; decide)

/-- Example `\ref{ex-1}` (1) (`main.tex` lines 830–845): for `ex1SolidTriangle` with `f`
nonvanishing on `Fin 4`, `g 0, g 1, g 2 ≠ 0`, and `g 3 = 0`, the weighted analytic torsion is
`√(∑_{i=0}^2 (f(v_i) / g(v_i))^2)`. -/
theorem weightedAnalyticTorsion_ex1SolidTriangle (f g : Fin 4 → ℝ)
    (hf : ∀ i : Fin 4, f i ≠ 0) (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0)
    (hg3 : g 3 = 0) :
    weightedAnalyticTorsion ex1SolidTriangle f g =
      Real.sqrt (∑ i : Fin 3, (f i.castSucc / g i.castSucc) ^ 2) := by
  rw [weightedAnalyticTorsion_eq_div_one,
    nonvanishingSubcomplex_ex1SolidTriangle g hg0 hg1 hg2 hg3]
  let r : Fin 4 → ℝ := fun i ↦ f i / g i
  let S : ℝ := (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2
  have hSpos : 0 < S := by
    have hr0 : r 0 ≠ 0 := div_ne_zero (hf 0) hg0
    nlinarith [sq_pos_of_ne_zero hr0, sq_nonneg (r 1), sq_nonneg (r 2)]
  have hEmpty3 : IsEmpty (Simplex (nonvanishingSubcomplex ex1SolidCore 1) 3) := ⟨fun σ ↦ by
    have hs := (mem_nonvanishingSubcomplex_iff.mp σ.1.2).1
    have hcard : σ.1.1.card ≤ 3 :=
      (Finset.card_le_card hs.2).trans (by decide : ({0, 1, 2} : Finset (Fin 4)).card ≤ 3)
    have h4 := σ.2
    omega⟩
  rw [weightedAnalyticTorsion_of_isEmpty_three ex1SolidCore r 1 hEmpty3]
  let b0 : Fin 3 → WeightedChainInnerSpace ex1SolidCore (1 : Fin 4 → ℝ) 0 := fun i ↦
    unitChain ex1SolidCore 0
      ⟨⟨{i.castSucc}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨Finset.singleton_nonempty _, by fin_cases i <;> decide⟩, by simp⟩⟩, by simp⟩
  let b1 : Fin 3 → WeightedChainInnerSpace ex1SolidCore (1 : Fin 4 → ℝ) 1 :=
    fun k ↦ unitChain ex1SolidCore 1 (ex1SolidCoreEquiv1 k)
  let b2 : Fin 1 → WeightedChainInnerSpace ex1SolidCore (1 : Fin 4 → ℝ) 2 :=
    fun k ↦ unitChain ex1SolidCore 2 (ex1SolidCoreEquiv2 k)
  have hb0_orth : ∀ i j : Fin 3, ⟪b0 i, b0 j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    dsimp only [b0]
    rw [inner_unitChain]
    fin_cases i <;> fin_cases j <;> simp
  have hd0 : subcomplexBoundaryInner ex1SolidCore r 1 0 (b1 0) =
        r 0 • b0 1 - r 1 • b0 0 ∧
      subcomplexBoundaryInner ex1SolidCore r 1 0 (b1 1) = r 0 • b0 2 - r 2 • b0 0 ∧
      subcomplexBoundaryInner ex1SolidCore r 1 0 (b1 2) = r 1 • b0 2 - r 2 • b0 1 := by
    have hp0 := simplex_face_pair (ex1SolidCoreEquiv1 0) (by decide : (0 : Fin 4) < 1) rfl
    have hp1 := simplex_face_pair (ex1SolidCoreEquiv1 1) (by decide : (0 : Fin 4) < 2) rfl
    have hp2 := simplex_face_pair (ex1SolidCoreEquiv1 2) (by decide : (1 : Fin 4) < 2) rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp0.1, hp0.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp0.2.2.1
      · congr 2; exact Simplex.ext hp0.2.2.2
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp1.1, hp1.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp1.2.2.1
      · congr 2; exact Simplex.ext hp1.2.2.2
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp2.1, hp2.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp2.2.2.1
      · congr 2; exact Simplex.ext hp2.2.2.2
  have hd1 : subcomplexBoundaryInner ex1SolidCore r 1 1 (b2 0) =
      r 0 • b1 2 - r 1 • b1 1 + r 2 • b1 0 := by
    obtain ⟨hv0, hv1, hv2, hf0, hf1, hf2⟩ := ex1SolidCore_face_012
    apply (WithFormInner.toLinear _ _).injective
    rw [toLinear_subcomplexBoundaryInner_apply]
    dsimp only [b2, b1, unitChain]
    rw [LinearEquiv.apply_symm_apply, weightedBoundary_single, Fin.sum_univ_three, hv0, hv1, hv2,
      hf0, hf1, hf2]
    simp only [map_add, map_sub, map_smul, LinearEquiv.apply_symm_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_one_mul,
      neg_one_sq]
    module
  have hb1_orth : ∀ i j : Fin 3, ⟪b1 i, b1 j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j; dsimp only [b1]; rw [inner_unitChain]; fin_cases i <;> fin_cases j <;> simp
  have hb2_norm : ⟪b2 0, b2 0⟫_ℝ = 1 := by dsimp only [b2]; rw [inner_unitChain]; simp
  have hAdj1 :
      (subcomplexBoundaryInner ex1SolidCore r 1 1).adjoint (b1 0) = r 2 • b2 0 ∧
      (subcomplexBoundaryInner ex1SolidCore r 1 1).adjoint (b1 1) = (-r 1) • b2 0 ∧
      (subcomplexBoundaryInner ex1SolidCore r 1 1).adjoint (b1 2) = r 0 • b2 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · refine ext_inner_left ℝ fun y ↦ ?_
      rw [expand_unitChain_equiv ex1SolidCore 2 ex1SolidCoreEquiv2 y, sum_inner]
      simp_rw [Fin.sum_univ_one]
      change ⟪⟪b2 0, y⟫_ℝ • b2 0, _⟫_ℝ = ⟪⟪b2 0, y⟫_ℝ • b2 0, _⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_left]
      congr 1
      rw [LinearMap.adjoint_inner_right, hd1, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, hb1_orth, hb1_orth, hb1_orth, hb2_norm]
      norm_num
  have hd0_fn (i : Fin 3) : subcomplexBoundaryInner ex1SolidCore r 1 0 (b1 i) =
      if i = 0 then r 0 • b0 1 - r 1 • b0 0
      else if i = 1 then r 0 • b0 2 - r 2 • b0 0
      else r 1 • b0 2 - r 2 • b0 1 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp [hd0.1]
    · simp [hd0.2.1]
    · simp [hd0.2.2]
  have hAdj1_fn (i : Fin 3) : (subcomplexBoundaryInner ex1SolidCore r 1 1).adjoint (b1 i) =
      (if i = 0 then r 2 else if i = 1 then -r 1 else r 0) • b2 0 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp [hAdj1.1]
    · simp [hAdj1.2.1]
    · simp [hAdj1.2.2]
  have hdiag1 : ∀ k : Fin 3,
      hodgeLaplacian ex1SolidCore r 1 1 (b1 k) = S • b1 k := by
    intro k
    refine eq_of_inner_unitChain_eq ex1SolidCore 1 fun σ ↦ ?_
    obtain ⟨j, rfl⟩ := ex1SolidCoreEquiv1.surjective σ
    change ⟪b1 j, hodgeLaplacian ex1SolidCore r 1 1 (b1 k)⟫_ℝ = ⟪b1 j, S • b1 k⟫_ℝ
    rw [hodgeLaplacian_succ, LinearMap.add_apply, LinearMap.coe_comp, LinearMap.coe_comp,
      Function.comp_apply, Function.comp_apply, inner_add_right, LinearMap.adjoint_inner_right,
      ← LinearMap.adjoint_inner_left (subcomplexBoundaryInner ex1SolidCore r 1 1),
      hd0_fn j, hd0_fn k, hAdj1_fn j, hAdj1_fn k]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      · simp only [Fin.reduceEq, ↓reduceIte, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, hb0_orth, hb1_orth, hb2_norm]
        dsimp only [S]
        ring
  have hdiag2 : ∀ k : Fin 1,
      hodgeLaplacian ex1SolidCore r 1 2 (b2 k) = S • b2 k := by
    intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    refine eq_of_inner_unitChain_eq ex1SolidCore 2 fun σ ↦ ?_
    obtain ⟨j, rfl⟩ := ex1SolidCoreEquiv2.surjective σ
    obtain rfl : j = 0 := Subsingleton.elim j 0
    change ⟪b2 0, hodgeLaplacian ex1SolidCore r 1 2 (b2 0)⟫_ℝ = ⟪b2 0, S • b2 0⟫_ℝ
    have hd2 : subcomplexBoundaryInner ex1SolidCore r 1 2 = 0 := by
      ext z
      apply (WithFormInner.toLinear _ _).injective
      rw [LinearMap.zero_apply, map_zero, toLinear_subcomplexBoundaryInner_apply]
      have hz : WithFormInner.toLinear _ _ z = 0 := Finsupp.ext fun τ ↦ (hEmpty3.false τ).elim
      rw [hz, map_zero]
    rw [hodgeLaplacian_succ, hd2, LinearMap.zero_comp, add_zero, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.adjoint_inner_right, hd1]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hb1_orth, hb2_norm, Fin.reduceEq, ↓reduceIte]
    dsimp only [S]
    ring
  let B1 : Module.Basis (Fin 3) ℝ (WeightedChainInnerSpace ex1SolidCore (1 : Fin 4 → ℝ) 1) :=
    (unitChainBasis ex1SolidCore 1).reindex ex1SolidCoreEquiv1.symm
  let B2 : Module.Basis (Fin 1) ℝ (WeightedChainInnerSpace ex1SolidCore (1 : Fin 4 → ℝ) 2) :=
    (unitChainBasis ex1SolidCore 2).reindex ex1SolidCoreEquiv2.symm
  have hp1 := prod_pos_eigenvalues_of_basis_eigenvector
    (isSymmetric_hodgeLaplacian ex1SolidCore r 1 1)
    B1 (fun _ ↦ S) fun k ↦ by simpa [B1, unitChainBasis_apply] using hdiag1 k
  have hp2 := prod_pos_eigenvalues_of_basis_eigenvector
    (isSymmetric_hodgeLaplacian ex1SolidCore r 1 2)
    B2 (fun _ ↦ S) fun k ↦ by simpa [B2, unitChainBasis_apply] using hdiag2 k
  simp only [hodgeLaplacianEigenvalues_def]
  rw [hp1, hp2]
  have hf1 : (Finset.univ.filter fun _ : Fin 3 ↦ 0 < S) = Finset.univ := by
    ext i; simp [hSpos]
  have hf2 : (Finset.univ.filter fun _ : Fin 1 ↦ 0 < S) = Finset.univ := by
    ext i; simp [hSpos]
  rw [hf1, hf2, Finset.prod_const, Finset.card_fin, Finset.prod_const, Finset.card_fin, pow_one]
  have hsum : ∑ i : Fin 3, (f i.castSucc / g i.castSucc) ^ 2 = S := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hsum, show S ^ 3 = S ^ 2 * S by ring, Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hSpos.le,
    mul_div_cancel_left₀ _ hSpos.ne']

/-- Hollow triangle on `{0, 1, 2}` with cone edges to `3` in `Fin 4` (`` (2)). -/
def ex1HollowTriangle : PreAbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧
    ((σ ⊆ {0, 1, 2} ∧ σ.card ≤ 2) ∨ σ = {0, 3} ∨ σ = {1, 3} ∨ σ = {2, 3} ∨ σ = {3})}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    have hmem := (ex1SolidTriangle.isRelLowerSet_faces.mem_of_le
      (⟨hσ.1, by rcases hσ.2 with ⟨h, _⟩ | h | h | h | h <;> simp [h]⟩) hτσ hτne).2
    rcases hσ.2 with ⟨h012, hcard⟩ | h03 | h13 | h23 | h3
    · exact Or.inl ⟨hτσ.trans h012, (Finset.card_le_card hτσ).trans hcard⟩
    · rcases hmem with h012 | h | h | h | h
      · exact Or.inl ⟨h012, (Finset.card_le_card hτσ).trans (by rw [h03]; decide)⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases hmem with h012 | h | h | h | h
      · exact Or.inl ⟨h012, (Finset.card_le_card hτσ).trans (by rw [h13]; decide)⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases hmem with h012 | h | h | h | h
      · exact Or.inl ⟨h012, (Finset.card_le_card hτσ).trans (by rw [h23]; decide)⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · have hsub : τ ⊆ {3} := h3 ▸ hτσ
      obtain ⟨x, hx⟩ := hτne
      have hx3 : x = 3 := Finset.mem_singleton.mp (hsub hx)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hx3 ▸ hx, fun y hy ↦ Finset.mem_singleton.mp (hsub hy)⟩))))

/-- Hollow triangle on `{0, 1, 2}` inside `Fin 4` (the nonvanishing subcomplex
`ex1HollowTriangle_g^×` when `g 0, g 1, g 2 ≠ 0` and `g 3 = 0`). -/
def ex1HollowCore : PreAbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ σ ⊆ {0, 1, 2} ∧ σ.card ≤ 2}
  isRelLowerSet_faces _ hσ := ⟨hσ.1, fun _ hτσ hτne ↦
    ⟨hτne, hτσ.trans hσ.2.1, (Finset.card_le_card hτσ).trans hσ.2.2⟩⟩

private theorem nonvanishingSubcomplex_ex1HollowTriangle (g : Fin 4 → ℝ)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 = 0) :
    nonvanishingSubcomplex ex1HollowTriangle g = ex1HollowCore := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_nonvanishingSubcomplex_iff_forall]
  change (σ.Nonempty ∧ ((σ ⊆ {0, 1, 2} ∧ σ.card ≤ 2) ∨
      σ = {0, 3} ∨ σ = {1, 3} ∨ σ = {2, 3} ∨ σ = {3})) ∧ (∀ v ∈ σ, g v ≠ 0) ↔
      σ.Nonempty ∧ σ ⊆ {0, 1, 2} ∧ σ.card ≤ 2
  constructor
  · rintro ⟨⟨hne, hcases⟩, hg⟩
    refine ⟨hne, ?_⟩
    rcases hcases with h012 | h03 | h13 | h23 | h3
    · exact h012
    · exact absurd (hg 3 (by simp [h03])) (by simp [hg3])
    · exact absurd (hg 3 (by simp [h13])) (by simp [hg3])
    · exact absurd (hg 3 (by simp [h23])) (by simp [hg3])
    · exact absurd (hg 3 (by simp [h3])) (by simp [hg3])
  · rintro ⟨hne, h012, hcard⟩
    refine ⟨⟨hne, Or.inl ⟨h012, hcard⟩⟩, fun v hv ↦ ?_⟩
    have hv' := h012 hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl <;> assumption

private def ex1HollowCoreEquiv0 :
    Fin 3 ≃ Simplex (nonvanishingSubcomplex ex1HollowCore 1) 0 where
  toFun i := ⟨⟨{i.castSucc}, mem_nonvanishingSubcomplex_iff.mpr
    ⟨⟨Finset.singleton_nonempty _, by fin_cases i <;> decide, by simp⟩, by simp⟩⟩, by simp⟩
  invFun s :=
    if s.1.1 = {0} then 0 else if s.1.1 = {1} then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv s := by
    have hs := (mem_nonvanishingSubcomplex_iff.mp s.1.2).1
    have hcard := s.2
    rcases fin4_subset_012_cases hs.1 hs.2.1 with ⟨_, h1⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
    · rcases h1 with h | h | h <;> exact Simplex.ext (by simp [h])
    · omega
    · omega

private def ex1HollowCoreEquiv1 :
    Fin 3 ≃ Simplex (nonvanishingSubcomplex ex1HollowCore 1) 1 where
  toFun
    | 0 => ⟨⟨{0, 1}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 1 => ⟨⟨{0, 2}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 2 => ⟨⟨{1, 2}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
  invFun s := if s.1.1 = {0, 1} then 0 else if s.1.1 = {0, 2} then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv s := by
    have hs := (mem_nonvanishingSubcomplex_iff.mp s.1.2).1
    have hcard := s.2
    rcases fin4_subset_012_cases hs.1 hs.2.1 with ⟨hc, _⟩ | ⟨_, h2⟩ | ⟨hc, _⟩
    · omega
    · rcases h2 with h | h | h
      · exact Simplex.ext (by simp [h])
      · exact Simplex.ext (by simp [h, show ({0, 2} : Finset (Fin 4)) ≠ {0, 1} by decide])
      · exact Simplex.ext (by simp [h, show ({1, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
          show ({1, 2} : Finset (Fin 4)) ≠ {0, 2} by decide])
    · omega

/-- Sharp repair for `Example~\ref{ex-1}` (2) (`main.tex` lines 847–894): the true weighted
analytic torsion of the hollow triangle `ex1HollowTriangle` is `∑_{i=0}^2 (f(v_i) / g(v_i))^2`,
rather than its square root. -/
theorem weightedAnalyticTorsion_ex1HollowTriangle (f g : Fin 4 → ℝ)
    (hf : ∀ i : Fin 4, f i ≠ 0) (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0)
    (hg3 : g 3 = 0) :
    weightedAnalyticTorsion ex1HollowTriangle f g =
      ∑ i : Fin 3, (f i.castSucc / g i.castSucc) ^ 2 := by
  rw [weightedAnalyticTorsion_eq_div_one,
    nonvanishingSubcomplex_ex1HollowTriangle g hg0 hg1 hg2 hg3]
  let r : Fin 4 → ℝ := fun i ↦ f i / g i
  let S : ℝ := (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2
  have hr0 : r 0 ≠ 0 := div_ne_zero (hf 0) hg0
  have hSpos : 0 < S := by nlinarith [sq_pos_of_ne_zero hr0, sq_nonneg (r 1), sq_nonneg (r 2)]
  have hEmpty2 : IsEmpty (Simplex (nonvanishingSubcomplex ex1HollowCore 1) 2) := ⟨fun σ ↦ by
    have hle := (mem_nonvanishingSubcomplex_iff.mp σ.1.2).1.2.2
    have h3 := σ.2
    omega⟩
  rw [weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_zero ex1HollowCore r 1 hEmpty2]
  let b0 : Fin 3 → WeightedChainInnerSpace ex1HollowCore (1 : Fin 4 → ℝ) 0 :=
    fun i ↦ unitChain ex1HollowCore 0 (ex1HollowCoreEquiv0 i)
  let b1 : Fin 3 → WeightedChainInnerSpace ex1HollowCore (1 : Fin 4 → ℝ) 1 :=
    fun k ↦ unitChain ex1HollowCore 1 (ex1HollowCoreEquiv1 k)
  have hb0_orth : ∀ i j : Fin 3, ⟪b0 i, b0 j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j; dsimp only [b0]; rw [inner_unitChain]; fin_cases i <;> fin_cases j <;> simp
  have hd0 : subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 0) =
        r 0 • b0 1 - r 1 • b0 0 ∧
      subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 1) = r 0 • b0 2 - r 2 • b0 0 ∧
      subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 2) = r 1 • b0 2 - r 2 • b0 1 := by
    have hp0 := simplex_face_pair (ex1HollowCoreEquiv1 0) (by decide : (0 : Fin 4) < 1) rfl
    have hp1 := simplex_face_pair (ex1HollowCoreEquiv1 1) (by decide : (0 : Fin 4) < 2) rfl
    have hp2 := simplex_face_pair (ex1HollowCoreEquiv1 2) (by decide : (1 : Fin 4) < 2) rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp0.1, hp0.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp0.2.2.1
      · congr 2; exact Simplex.ext hp0.2.2.2
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp1.1, hp1.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp1.2.2.1
      · congr 2; exact Simplex.ext hp1.2.2.2
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp2.1, hp2.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp2.2.2.1
      · congr 2; exact Simplex.ext hp2.2.2.2
  have hLap : ∀ x : WeightedChainInnerSpace ex1HollowCore (1 : Fin 4 → ℝ) 0,
      hodgeLaplacian ex1HollowCore r 1 0 x =
        S • x - (r 0 * ⟪b0 0, x⟫_ℝ + r 1 * ⟪b0 1, x⟫_ℝ + r 2 * ⟪b0 2, x⟫_ℝ) •
          (r 0 • b0 0 + r 1 • b0 1 + r 2 • b0 2) := by
    intro x
    rw [hodgeLaplacian_zero_apply_equiv ex1HollowCore r ex1HollowCoreEquiv1 x, Fin.sum_univ_three]
    change ⟪subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 0), x⟫_ℝ •
          subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 0) +
        ⟪subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 1), x⟫_ℝ •
          subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 1) +
        ⟪subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 2), x⟫_ℝ •
          subcomplexBoundaryInner ex1HollowCore r 1 0 (b1 2) = _
    rw [hd0.1, hd0.2.1, hd0.2.2]
    refine eq_of_inner_unitChain_eq ex1HollowCore 0 fun σ ↦ ?_
    obtain ⟨j, rfl⟩ := ex1HollowCoreEquiv0.surjective σ
    change ⟪b0 j, _⟫_ℝ = ⟪b0 j, _⟫_ℝ
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    · simp only [inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte]
      dsimp only [S]
      ring
  let u : Fin 3 → WeightedChainInnerSpace ex1HollowCore (1 : Fin 4 → ℝ) 0 := fun i ↦
    match i with
    | 0 => r 0 • b0 0 + r 1 • b0 1 + r 2 • b0 2
    | 1 => r 1 • b0 0 - r 0 • b0 1
    | 2 => r 2 • b0 0 - r 0 • b0 2
  have hu0 : u 0 = r 0 • b0 0 + r 1 • b0 1 + r 2 • b0 2 := rfl
  have hu1 : u 1 = r 1 • b0 0 - r 0 • b0 1 := rfl
  have hu2 : u 2 = r 2 • b0 0 - r 0 • b0 2 := rfl
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three, hu0, hu1, hu2] at hc
    have h0 := congrArg (fun v ↦ ⟪b0 0, v⟫_ℝ) hc
    have h1 := congrArg (fun v ↦ ⟪b0 1, v⟫_ℝ) hc
    have h2 := congrArg (fun v ↦ ⟪b0 2, v⟫_ℝ) hc
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right,
      hb0_orth, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub] at h0 h1 h2
    have hS0 : c 0 * S = 0 := by
      calc c 0 * S = (c 0 * r 0 + c 1 * r 1 + c 2 * r 2) * r 0 +
              (c 0 * r 1 + c 1 * -r 0) * r 1 + (c 0 * r 2 + c 2 * -r 0) * r 2 := by
            dsimp only [S]; ring
        _ = 0 := by rw [h0, h1, h2]; ring
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hS0).resolve_right hSpos.ne'
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_mul, zero_add, mul_neg] at h1
      exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hr0
    have hc2 : c 2 = 0 := by
      rw [hc0, zero_mul, zero_add, mul_neg] at h2
      exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_right hr0
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption
  have hcard : Fintype.card (Fin 3) =
      Module.finrank ℝ (WeightedChainInnerSpace ex1HollowCore (1 : Fin 4 → ℝ) 0) := by
    rw [card_subcomplex_simplex_finrank ex1HollowCore 0 3 ex1HollowCoreEquiv0, Fintype.card_fin]
  let Bu := basisOfLinearIndependentOfCardEqFinrank hu_li hcard
  let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else S
  have hdiag : ∀ i : Fin 3,
      hodgeLaplacian ex1HollowCore r 1 0 (Bu i) = d i • Bu i := by
    intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [hu0, hLap]
      simp only [d, ↓reduceIte, zero_smul, inner_add_right, real_inner_smul_right, hb0_orth,
        Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
      dsimp only [S]
      module
    · have hz1 : r 0 * ⟪b0 0, u 1⟫_ℝ + r 1 * ⟪b0 1, u 1⟫_ℝ + r 2 * ⟪b0 2, u 1⟫_ℝ = 0 := by
        simp only [hu1, inner_sub_right, real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hu1, hLap, ← hu1, hz1, zero_smul, sub_zero]
      simp [d]
    · have hz2 : r 0 * ⟪b0 0, u 2⟫_ℝ + r 1 * ⟪b0 1, u 2⟫_ℝ + r 2 * ⟪b0 2, u 2⟫_ℝ = 0 := by
        simp only [hu2, inner_sub_right, real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hu2, hLap, ← hu2, hz2, zero_smul, sub_zero]
      simp [d]
  simp only [hodgeLaplacianEigenvalues_def]
  rw [prod_pos_eigenvalues_of_basis_eigenvector
    (isSymmetric_hodgeLaplacian ex1HollowCore r 1 0) Bu d hdiag]
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 0 < d i) = {1, 2} := by
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [d, hSpos]
  rw [hfilt, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hd12 : d 1 * d 2 = S ^ 2 := by
    have h1 : d 1 = S := by simp [d]
    have h2 : d 2 = S := by simp [d]
    rw [h1, h2, sq]
  rw [hd12, Real.sqrt_sq hSpos.le, Fin.sum_univ_three]
  rfl

/-- Erratum 2 counterexample (`Example~\ref{ex-1}` (2), `main.tex` lines 877–893): for
`f ≡ 1` and `g = (1, 1, 1, 0)` on `ex1HollowTriangle`, `T = 3 ≠ √3`. -/
theorem erratum_ex1HollowTriangle_counterexample :
    ∃ f g : Fin 4 → ℝ,
      (∀ i : Fin 4, f i ≠ 0) ∧ g 0 ≠ 0 ∧ g 1 ≠ 0 ∧ g 2 ≠ 0 ∧ g 3 = 0 ∧
      weightedAnalyticTorsion ex1HollowTriangle f g ≠
        Real.sqrt (∑ i : Fin 3, (f i.castSucc / g i.castSucc) ^ 2) := by
  let f : Fin 4 → ℝ := fun _ ↦ 1
  let g : Fin 4 → ℝ := fun i ↦ if i = 3 then 0 else 1
  refine ⟨f, g, fun _ ↦ one_ne_zero, by norm_num [g], by norm_num [g], by norm_num [g],
    by simp [g], ?_⟩
  rw [weightedAnalyticTorsion_ex1HollowTriangle f g (fun _ ↦ one_ne_zero)
    (by norm_num [g]) (by norm_num [g]) (by norm_num [g]) (by simp [g])]
  have hsum : ∑ i : Fin 3, (f i.castSucc / g i.castSucc) ^ 2 = 3 := by
    rw [Fin.sum_univ_three]
    norm_num [f, g]
  rw [hsum]
  intro h
  have hsq := congrArg (fun t ↦ t ^ 2) h
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq

end Example1

end Papers.arxiv_2103_04252
