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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2103_04252.Defs
public import Papers.arxiv_2103_04252.QuadraticQuotient
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Weighted Chain Complexes, Null Subspaces, and Reduced Chain Complexes

Formalization of the first half of Section 3 (``, lines 390–515) of Shiquan Ren and
Chengyuan Wu, *Weighted Simplicial Complexes and Weighted Analytic Torsions*
(`arXiv:2103.04252v2`), proved under standard Lean axioms.

We establish:
- positive-semidefiniteness of the induced bilinear form on categorical and concrete weighted
  homology (`weightedChainComplexHomologyForm`, ``),
- the sharp positive-definiteness criterion `N_n ⊓ ker ∂^f_n ≤ im ∂^f_{n+1}` repairing the
  paper's Corollary (lines 409–412) together with an explicit counterexample on `Fin 5` to the
  unrestricted `"only if"` claim,
- characterization of the chain null subspace `N_n(K, g; ℝ)` via the union of open stars of
  `g`-vanishing vertices (``) and its explicit simplex basis
  `chainNullSubspaceBasis`,
- characterization of the maximal `g`-nonvanishing subcomplex `K_g^×` and the canonical linear
  isometry `ι_n : C_n(K_g^×; ℝ) ≃ₗᵢ[ℝ] C_n(K; ℝ) ⧸ N_n(K, g; ℝ)` (``),
- the reduced boundary operator `reducedWeightedBoundary` (`\tilde{∂}^f_{n+1}`), reduced chain
  complex `reducedWeightedChainComplex`, its isometric chain isomorphism `reducedChainComplexIso`
  with `weightedChainComplex (nonvanishingSubcomplex K g) f` (``), and the induced
  homology linear isometry equivalence `weightedHomologySubcomplexEquiv` (``).

## Main declarations

- `Papers.arxiv_2103_04252.weightedChainComplexHomologyForm`,
  `Papers.arxiv_2103_04252.isPosDef_weightedHomologyForm_of_chainNullSubspace_le`,
  `Papers.arxiv_2103_04252.isPosDef_weightedHomologyForm_iff`,
  `Papers.arxiv_2103_04252.erratum_cor3_2_counterexample`
- `Papers.arxiv_2103_04252.simplexWeight_eq_zero_iff_mem_iUnion_openStar`,
  `Papers.arxiv_2103_04252.chainNullSubspaceBasis`
- `Papers.arxiv_2103_04252.nonvanishingSubcomplex_eq_sdiff_iUnion_openStar`,
  `Papers.arxiv_2103_04252.isGreatest_nonvanishingSubcomplex`,
  `Papers.arxiv_2103_04252.iotaChainLinearEquiv`,
  `Papers.arxiv_2103_04252.quotientNullForm_iotaChainLinearEquiv`,
  `Papers.arxiv_2103_04252.iotaChainEquiv`
- `Papers.arxiv_2103_04252.reducedWeightedBoundary`,
  `Papers.arxiv_2103_04252.reducedWeightedOutBoundary`,
  `Papers.arxiv_2103_04252.reducedWeightedChainComplex`,
  `Papers.arxiv_2103_04252.reducedChainComplexIso`,
  `Papers.arxiv_2103_04252.reducedChainComplexIso_inv_hom_isometry`,
  `Papers.arxiv_2103_04252.ReducedWeightedHomology`,
  `Papers.arxiv_2103_04252.reducedWeightedHomologyForm`,
  `Papers.arxiv_2103_04252.isPosDef_reducedWeightedHomologyForm`,
  `Papers.arxiv_2103_04252.ReducedWeightedHomologyInnerSpace`,
  `Papers.arxiv_2103_04252.weightedHomologySubcomplexEquiv`

## Source correspondence

- `main.tex`, Section 3 (``, lines 390–515):
  - Theorem `\ref{pr-3.19.g}` (lines 390–397): `weightedChainComplexHomologyForm`,
    `isPosSemidef_weightedHomologyForm` (in `Defs.lean`).
  - Corollary (lines 409–412): `isPosDef_weightedHomologyForm_of_chainNullSubspace_le`,
    `isPosDef_weightedHomologyForm_iff`, `erratum_cor3_2_counterexample`.
  - Lemma `\ref{le-2.3}`, `\ref{eq-2.8}`, `\ref{eq-2.11}` (lines 427–441):
    `simplexWeight_eq_zero_iff_mem_iUnion_openStar`, `chainNullSubspaceBasis`.
  - Lemma `\ref{le-2.3y}`, `\ref{eq-3.19-1}` (lines 447–471):
    `nonvanishingSubcomplex_eq_sdiff_iUnion_openStar`, `isGreatest_nonvanishingSubcomplex`,
    `iotaChainLinearEquiv`, `quotientNullForm_iotaChainLinearEquiv`, `iotaChainEquiv`.
  - Reduced boundary `\ref{eq-3.22-1}`–`\ref{eq-3.22-3}`, Proposition `\ref{pr-zzz}`, and
    Corollary `\ref{co-3.19.x}` (lines 475–515): `reducedWeightedBoundary`,
    `reducedWeightedChainComplex`, `reducedChainComplexIso`,
    `reducedChainComplexIso_inv_hom_isometry`, `weightedHomologySubcomplexEquiv`.

## Formalization Notes

- Corollary (lines 409–412): The `"if"` direction holds, as does the general criterion
  `N_n(K, g; ℝ) ∩ ker ∂^f_n ≤ im ∂^f_{n+1}` (`isPosDef_weightedHomologyForm_iff`), whereas the
  paper's stated `"only if"` assertion `N_n(K, g; ℝ) ≤ im ∂^f_{n+1}` is false in general when
  `N_n(K, g; ℝ)` contains non-cycles (`erratum_cor3_2_counterexample`). The display also writes
  `∂^f_{n+1} C_n(K; ℝ)` instead of `∂^f_{n+1} C_{n+1}(K; ℝ)`.
- Equations `\ref{eq-3.22-1}` and `\ref{eq-3.22-2}` (lines 477–482): The codomain of
  `\tilde{∂}^f_n` is `C_{n-1}(K; ℝ) / N_{n-1}(K, g; ℝ)` and the left composition factor is
  `ι_{n-1}` rather than `C_n(K; ℝ) / N_n(K, g; ℝ)` and `ι_n`, matching `\ref{eq-3.22-3}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04252

open CategoryTheory Finsupp
open scoped InnerProductSpace

universe u

/-! ### 1. Homology quadratic forms, positive-definiteness criterion, and Erratum 1 -/

section WeightedHomologyForm

variable {V : Type u} [LinearOrder V]

/-- A cycle `x : ker ∂^f_n` lies in the null subspace of the restricted bilinear form
`⟨·, ·⟩_g|_{ker ∂^f_n}` if and only if `x.1 ∈ N_n(K, g; ℝ)`. -/
theorem mem_nullSubspace_restrict_weightedChainForm_iff (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) (x : LinearMap.ker (weightedOutBoundary K f n)) :
    x ∈ nullSubspace ((weightedChainForm K g n).restrict
      (LinearMap.ker (weightedOutBoundary K f n))) ↔
      x.1 ∈ chainNullSubspace K g n := by
  have hpsd := (isPosSemidef_weightedChainForm K g n).restrict
    (LinearMap.ker (weightedOutBoundary K f n))
  rw [mem_nullSubspace_iff_self_eq_zero hpsd, mem_chainNullSubspace_iff]
  rfl

/-- The `g`-weighted bilinear form transported to the categorical homology
`(weightedChainComplex K f).homology n` via `weightedChainComplexHomologyEquiv`. -/
def weightedChainComplexHomologyForm [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    LinearMap.BilinForm ℝ ((weightedChainComplex K f).homology n : Type u) :=
  (weightedHomologyForm K f g n).compl₁₂
    (weightedChainComplexHomologyEquiv K f n).toLinearMap
    (weightedChainComplexHomologyEquiv K f n).toLinearMap

@[simp]
theorem weightedChainComplexHomologyForm_apply [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) (x y : (weightedChainComplex K f).homology n) :
    weightedChainComplexHomologyForm K f g n x y =
      weightedHomologyForm K f g n (weightedChainComplexHomologyEquiv K f n x)
        (weightedChainComplexHomologyEquiv K f n y) := by
  rfl

theorem weightedHomologyForm_weightedChainComplexHomologyEquiv [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ)
    (x y : WeightedHomology K f n) :
    weightedHomologyForm K f g n x y =
      weightedChainComplexHomologyForm K f g n
        ((weightedChainComplexHomologyEquiv K f n).symm x)
        ((weightedChainComplexHomologyEquiv K f n).symm y) := by
  simp

theorem isPosSemidef_weightedChainComplexHomologyForm [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    (weightedChainComplexHomologyForm K f g n).IsPosSemidef :=
  ⟨⟨fun _ _ ↦ (isPosSemidef_weightedHomologyForm K f g n).isSymm.eq _ _⟩,
    ⟨fun _ ↦ (isPosSemidef_weightedHomologyForm K f g n).isNonneg.nonneg _⟩⟩

theorem isPosDef_weightedChainComplexHomologyForm_iff [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    (weightedChainComplexHomologyForm K f g n).IsPosDef ↔
      (weightedHomologyForm K f g n).IsPosDef := by
  constructor
  · intro h
    have h' := h.compl₁₂_of_injective
      (weightedChainComplexHomologyEquiv K f n).symm.injective
    have heq :
        ((weightedChainComplexHomologyForm K f g n).compl₁₂
          (weightedChainComplexHomologyEquiv K f n).symm.toLinearMap
          (weightedChainComplexHomologyEquiv K f n).symm.toLinearMap) =
        weightedHomologyForm K f g n := by
      ext x y
      simp
    rwa [heq] at h'
  · intro h
    exact h.compl₁₂_of_injective (weightedChainComplexHomologyEquiv K f n).injective

/-- Evaluation of `weightedHomologyForm K f g n` via a three-way decomposition inside
`ker ∂^f_n` (`v = u + v₂ + z` with `u ∈ im ∂^f_{n+1}`, `v₂ ⊥ im ∂^f_{n+1}`, and
`z ∈ N_n ∩ ker ∂^f_n`). -/
theorem weightedHomologyForm_mk_eq_of_decomp [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) {v u v₂ z v' u' v'₂ z' : LinearMap.ker (weightedOutBoundary K f n)}
    (hv : v = u + v₂ + z) (hu : u ∈ weightedBoundariesInCycles K f n)
    (hv₂ : v₂ ∈ ((weightedChainForm K g n).restrict
      (LinearMap.ker (weightedOutBoundary K f n))).orthogonal
        (weightedBoundariesInCycles K f n))
    (hz : z.1 ∈ chainNullSubspace K g n)
    (hv' : v' = u' + v'₂ + z') (hu' : u' ∈ weightedBoundariesInCycles K f n)
    (hv'₂ : v'₂ ∈ ((weightedChainForm K g n).restrict
      (LinearMap.ker (weightedOutBoundary K f n))).orthogonal
        (weightedBoundariesInCycles K f n))
    (hz' : z'.1 ∈ chainNullSubspace K g n) :
    weightedHomologyForm K f g n (Submodule.Quotient.mk v) (Submodule.Quotient.mk v') =
      weightedChainForm K g n v₂.1 v'₂.1 := by
  rw [weightedHomologyForm_mk]
  exact quotientSubspaceForm_eq_of_decomp
    ((isPosSemidef_weightedChainForm K g n).restrict _) (weightedBoundariesInCycles K f n)
    hv hu hv₂ ((mem_nullSubspace_restrict_weightedChainForm_iff K f g n z).mpr hz)
    hv' hu' hv'₂ ((mem_nullSubspace_restrict_weightedChainForm_iff K f g n z').mpr hz')

/-- Inner product identity on `WeightedHomologyInnerSpace K f g n`. -/
theorem inner_weightedHomologyInnerSpace [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) (x y : WeightedHomologyInnerSpace K f g n) :
    ⟪x, y⟫_ℝ = weightedHomologyForm (nonvanishingSubcomplex K g) f g n
      (WithFormInner.toLinear _ _ x) (WithFormInner.toLinear _ _ y) :=
  inner_withFormInner _ _ x y

/-- Sharp characterization of when `weightedHomologyForm K f g n` is strictly positive-definite
on `WeightedHomology K f n`: if and only if every null `n`-cycle is a boundary, i.e.,
`N_n(K, g; ℝ) ⊓ ker ∂^f_n ≤ im ∂^f_{n+1}`. -/
theorem isPosDef_weightedHomologyForm_iff [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    (weightedHomologyForm K f g n).IsPosDef ↔
      chainNullSubspace K g n ⊓ LinearMap.ker (weightedOutBoundary K f n) ≤
        LinearMap.range (weightedBoundary K f n) := by
  rw [weightedHomologyForm_def, isPosDef_quotientSubspaceForm_iff]
  constructor
  · intro h y hy
    have hyk : y ∈ LinearMap.ker (weightedOutBoundary K f n) := hy.2
    exact h ((mem_nullSubspace_restrict_weightedChainForm_iff K f g n ⟨y, hyk⟩).mpr hy.1)
  · intro h x hx
    exact h ⟨(mem_nullSubspace_restrict_weightedChainForm_iff K f g n x).mp hx, x.2⟩

/-- Sufficient condition (`"if"` direction of Corollary, lines 409–412): if
`N_n(K, g; ℝ) ≤ im ∂^f_{n+1}`, then `weightedHomologyForm K f g n` is an inner product on
`WeightedHomology K f n`. -/
theorem isPosDef_weightedHomologyForm_of_chainNullSubspace_le [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ)
    (h : chainNullSubspace K g n ≤ LinearMap.range (weightedBoundary K f n)) :
    (weightedHomologyForm K f g n).IsPosDef :=
  (isPosDef_weightedHomologyForm_iff K f g n).mpr (inf_le_left.trans h)

/-- When `g` is non-vanishing on `V`, `weightedHomologyForm K f g n` is an inner product on
`WeightedHomology K f n` in every degree `n`. -/
theorem isPosDef_weightedHomologyForm_of_nonvanishing [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) (hg : ∀ v : V, g v ≠ 0) :
    (weightedHomologyForm K f g n).IsPosDef :=
  isPosDef_weightedHomologyForm_of_forall_ne_zero K f g n fun _ ↦
    simplexWeight_ne_zero_iff.mpr fun v _ ↦ hg v

private def erratumCor32Complex : PreAbstractSimplicialComplex (Fin 5) where
  faces :=
    {σ : Finset (Fin 5) | σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ (σ ⊆ {2, 3, 4} ∧ σ.card ≤ 2))}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    rcases hσ.2 with h01 | ⟨h234, hcard⟩
    · exact Or.inl (hτσ.trans h01)
    · exact Or.inr ⟨hτσ.trans h234, (Finset.card_le_card hτσ).trans hcard⟩

private theorem mem_erratumCor32Complex_iff {σ : Finset (Fin 5)} :
    σ ∈ erratumCor32Complex ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ (σ ⊆ {2, 3, 4} ∧ σ.card ≤ 2)) :=
  Iff.rfl

private theorem face_pair {K : PreAbstractSimplicialComplex (Fin 5)}
    (e : Simplex K 1) {a b : Fin 5} (hab : a < b) (hset : e.1.1 = {a, b}) :
    (e.face 0).1.1 = {b} ∧ (e.face 1).1.1 = {a} := by
  have hlt : e.vertexEmbedding 0 < e.vertexEmbedding 1 :=
    e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have hm0 : e.vertexEmbedding 0 ∈ ({a, b} : Finset (Fin 5)) :=
    hset ▸ e.vertexEmbedding_mem 0
  have hm1 : e.vertexEmbedding 1 ∈ ({a, b} : Finset (Fin 5)) :=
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
  constructor
  · rw [Simplex.face_val, h0, hset]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_left hx,
      fun hx ↦ ⟨hx ▸ hab.ne.symm, Or.inr hx⟩⟩
  · rw [Simplex.face_val, h1, hset]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_right hx,
      fun hx ↦ ⟨hx ▸ hab.ne, Or.inl hx⟩⟩

/-- Erratum 1 counterexample (Corollary, lines 409–412): on `Fin 5`, taking `K` to be the
disjoint union of the 1-simplex `{0, 1}` and the hollow triangle on `{2, 3, 4}` with `f ≡ 1`,
`g 0 = 0`, `g i = 1` for `i ≠ 0`, and `n = 1`, the induced homology form on `H₁` is strictly
positive-definite and `H₁` is nontrivial, yet `N₁(K, g; ℝ)` is not contained in `im ∂^f₂`. -/
theorem erratum_cor3_2_counterexample :
    ∃ (K : PreAbstractSimplicialComplex (Fin 5)) (f g : Fin 5 → ℝ),
      (weightedHomologyForm K f g 1).IsPosDef ∧
      Nontrivial (WeightedHomology K f 1) ∧
      ¬ (chainNullSubspace K g 1 ≤ LinearMap.range (weightedBoundary K f 1)) := by
  let K := erratumCor32Complex
  let f : Fin 5 → ℝ := fun _ ↦ 1
  let g : Fin 5 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let e0 : Simplex K 1 := ⟨⟨{0, 1}, mem_erratumCor32Complex_iff.mpr
    ⟨by decide, Or.inl Finset.Subset.rfl⟩⟩, by decide⟩
  let e1 : Simplex K 1 := ⟨⟨{2, 3}, mem_erratumCor32Complex_iff.mpr
    ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩⟩, by decide⟩
  let e2 : Simplex K 1 := ⟨⟨{2, 4}, mem_erratumCor32Complex_iff.mpr
    ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩⟩, by decide⟩
  let e3 : Simplex K 1 := ⟨⟨{3, 4}, mem_erratumCor32Complex_iff.mpr
    ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩⟩, by decide⟩
  let v2 : Simplex K 0 := ⟨⟨{2}, mem_erratumCor32Complex_iff.mpr
    ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩⟩, by decide⟩
  let v3 : Simplex K 0 := ⟨⟨{3}, mem_erratumCor32Complex_iff.mpr
    ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩⟩, by decide⟩
  let v4 : Simplex K 0 := ⟨⟨{4}, mem_erratumCor32Complex_iff.mpr
    ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩⟩, by decide⟩
  have hEmpty2 : IsEmpty (Simplex K 2) := ⟨fun σ ↦ by
    have hmem := mem_erratumCor32Complex_iff.mp σ.1.2
    have hcard : σ.1.1.card = 3 := σ.2
    rcases hmem.2 with h01 | ⟨_, hle⟩
    · have := Finset.card_le_card h01
      have h01card : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
      omega
    · omega⟩
  have hRange0 : LinearMap.range (weightedBoundary K f 1) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨w, rfl⟩
    have hw : w = 0 := Subsingleton.elim w 0
    simp [hw]
  refine ⟨K, f, g, ?_, ?_, ?_⟩
  · rw [isPosDef_weightedHomologyForm_iff]
    intro x ⟨hxN, hxK⟩
    have hx_eq : ∀ σ : Simplex K 1, σ ≠ e0 → x σ = 0 := by
      intro σ hσne
      have hform := (weightedChainForm_self_eq_zero_iff K g 1 x).mp
        (mem_chainNullSubspace_iff.mp hxN) σ
      rcases hform with h0 | hg0
      · exact h0
      · rw [simplexWeight_eq_zero_iff] at hg0
        obtain ⟨v, hvσ, hgv⟩ := hg0
        have hv0 : v = 0 := by
          dsimp [g] at hgv
          split_ifs at hgv with hv0
          · exact hv0
          · norm_num at hgv
        subst hv0
        have hmem := mem_erratumCor32Complex_iff.mp σ.1.2
        have h01 : σ.1.1 ⊆ {0, 1} := by
          rcases hmem.2 with h01 | ⟨h234, _⟩
          · exact h01
          · exact absurd (h234 hvσ) (by decide)
        have hcard : ({0, 1} : Finset (Fin 5)).card ≤ σ.1.1.card := by
          rw [σ.2]
          decide
        exact False.elim (hσne (Simplex.ext (Finset.eq_of_subset_of_card_le h01 hcard)))
    have hx_single : x = single e0 (x e0) := by
      ext σ
      by_cases hσ : σ = e0
      · subst hσ; simp
      · simp [hx_eq σ hσ, hσ]
    have hbd : weightedBoundary K f 0 (single e0 (x e0)) = 0 := by
      have hker : weightedOutBoundary K f 1 x = 0 := LinearMap.mem_ker.mp hxK
      rw [weightedOutBoundary_succ] at hker
      rw [← hx_single]
      exact hker
    have heval := congrArg (fun c : SimplicialChain K 0 ↦ c (e0.face 0)) hbd
    rw [weightedBoundary_single, Finsupp.finsetSum_apply, Finset.sum_eq_single 0] at heval
    · have hf0 : f (e0.vertexEmbedding 0) = 1 := rfl
      simp only [Fin.val_zero, pow_zero, hf0, mul_one, single_apply, ite_true,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.zero_apply] at heval
      have hx0 : x = 0 := by
        rw [hx_single, heval, single_zero]
      rw [hx0]
      exact zero_mem _
    · intro i _ hi
      have hne : e0.face i ≠ e0.face 0 := fun h ↦ hi (e0.face_injective h)
      simp [hne]
    · simp
  · have h1 := face_pair e1 (by decide : (2 : Fin 5) < 3) rfl
    have h2 := face_pair e2 (by decide : (2 : Fin 5) < 4) rfl
    have h3 := face_pair e3 (by decide : (3 : Fin 5) < 4) rfl
    have he10 : e1.face 0 = v3 := Simplex.ext h1.1
    have he11 : e1.face 1 = v2 := Simplex.ext h1.2
    have he20 : e2.face 0 = v4 := Simplex.ext h2.1
    have he21 : e2.face 1 = v2 := Simplex.ext h2.2
    have he30 : e3.face 0 = v4 := Simplex.ext h3.1
    have he31 : e3.face 1 = v3 := Simplex.ext h3.2
    let z : SimplicialChain K 1 := single e1 1 - single e2 1 + single e3 1
    have hz_ker : z ∈ LinearMap.ker (weightedOutBoundary K f 1) := by
      have hb : ∀ (e : Simplex K 1),
          weightedBoundary K f 0 (single e 1) = single (e.face 0) 1 - single (e.face 1) 1 := by
        intro e
        rw [weightedBoundary_single, Fin.sum_univ_two]
        simp [f, sub_eq_add_neg]
      have hz0 : weightedBoundary K f 0 z = 0 := by
        dsimp only [z]
        rw [map_add, map_sub, hb, hb, hb, he10, he11, he20, he21, he30, he31]
        abel
      rw [LinearMap.mem_ker, weightedOutBoundary_succ]
      exact hz0
    refine ⟨⟨Submodule.Quotient.mk ⟨z, hz_ker⟩, 0, fun hq ↦ ?_⟩⟩
    rw [Submodule.Quotient.mk_eq_zero] at hq
    have hmem : z ∈ LinearMap.range (weightedBoundary K f 1) := hq
    rw [hRange0, Submodule.mem_bot] at hmem
    have hze1 := congrArg (fun c : SimplicialChain K 1 ↦ c e1) hmem
    have h12 : e2 ≠ e1 := fun h ↦ by
      have := congrArg (fun s : Simplex K 1 ↦ s.1.1) h
      exact absurd this (by decide)
    have h13 : e3 ≠ e1 := fun h ↦ by
      have := congrArg (fun s : Simplex K 1 ↦ s.1.1) h
      exact absurd this (by decide)
    simp [z, h12, h13] at hze1
  · intro hle
    have he0_weight : simplexWeight g e0.1.1 = 0 := by
      rw [simplexWeight_eq_zero_iff]
      exact ⟨0, by decide, rfl⟩
    have he0_mem : single e0 (1 : ℝ) ∈ chainNullSubspace K g 1 := by
      rw [mem_chainNullSubspace_iff, weightedChainForm_single]
      simp [he0_weight]
    have hmem := hle he0_mem
    rw [hRange0, Submodule.mem_bot] at hmem
    exact Finsupp.single_ne_zero.mpr one_ne_zero hmem

end WeightedHomologyForm

/-! ### 2. Open star union and basis of `N_n(K, g; ℝ)` (``) -/

section NullSubspaceBasis

variable {V : Type u}

/-- A simplex `σ ∈ K` has `g(σ) = 0` if and only if `σ` lies in the union of open stars of
vertices where `g` vanishes (``). -/
theorem simplexWeight_eq_zero_iff_mem_iUnion_openStar (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) {σ : Finset V} (hσ : σ ∈ K) :
    simplexWeight g σ = 0 ↔ σ ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v := by
  simp [Set.mem_iUnion, mem_openStar_iff, hσ, simplexWeight_eq_zero_iff, and_comm]

/-- A nonzero multiple of a basis simplex `single σ a` lies in `N_n(K, g; ℝ)` if and only if
`σ` belongs to the union of open stars of `g`-vanishing vertices. -/
theorem single_mem_chainNullSubspace_iff {K : PreAbstractSimplicialComplex V} {g : V → ℝ} {n : ℕ}
    {σ : Simplex K n} {a : ℝ} (ha : a ≠ 0) :
    single σ a ∈ chainNullSubspace K g n ↔
      σ.1.1 ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v := by
  rw [mem_chainNullSubspace_iff, weightedChainForm_single_left]
  simp only [single_eq_same]
  rw [← simplexWeight_eq_zero_iff_mem_iUnion_openStar K g σ.1.2]
  constructor
  · intro h
    have hsq : (a * simplexWeight g σ.1.1) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left ha
  · intro h
    simp [h]

/-- As a submodule of `C_n(K; ℝ)`, `N_n(K, g; ℝ)` consists exactly of the chains supported on
`n`-simplices in `⋃ v ∈ {v : V | g v = 0}, openStar K v`. -/
theorem chainNullSubspace_eq_supported (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    chainNullSubspace K g n =
      Finsupp.supported ℝ ℝ
        {σ : Simplex K n | σ.1.1 ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v} := by
  ext b
  rw [mem_chainNullSubspace_iff, weightedChainForm_self_eq_zero_iff, Finsupp.mem_supported']
  constructor
  · intro h σ hσnot
    rcases h σ with h0 | hg0
    · exact h0
    · exact False.elim
        (hσnot ((simplexWeight_eq_zero_iff_mem_iUnion_openStar K g σ.1.2).mp hg0))
  · intro h σ
    by_cases hσ : σ.1.1 ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v
    · exact Or.inr ((simplexWeight_eq_zero_iff_mem_iUnion_openStar K g σ.1.2).mpr hσ)
    · exact Or.inl (h σ hσ)

/-- Canonical basis of `N_n(K, g; ℝ)` indexed by all `n`-simplices in
`⋃ v ∈ {v : V | g v = 0}, openStar K v` (``, ``). -/
def chainNullSubspaceBasis (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    Module.Basis {σ : Simplex K n // σ.1.1 ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v} ℝ
      (chainNullSubspace K g n) :=
  Module.Basis.ofRepr
    ((LinearEquiv.ofEq (chainNullSubspace K g n)
      (Finsupp.supported ℝ ℝ
        {σ : Simplex K n | σ.1.1 ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v})
      (chainNullSubspace_eq_supported K g n)).trans
      (Finsupp.supportedEquivFinsupp
        {σ : Simplex K n | σ.1.1 ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v}))

@[simp]
theorem chainNullSubspaceBasis_apply (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (σ : {σ : Simplex K n // σ.1.1 ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v}) :
    chainNullSubspaceBasis K g n σ =
      ⟨single σ.1 (1 : ℝ), (single_mem_chainNullSubspace_iff one_ne_zero).mpr σ.2⟩ := by
  apply Subtype.ext
  rw [chainNullSubspaceBasis, Module.Basis.coe_ofRepr]
  dsimp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  rw [LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  exact Finsupp.supportedEquivFinsupp_symm_single
    {τ : Simplex K n | τ.1.1 ∈ ⋃ v ∈ {v : V | g v = 0}, openStar K v} σ (1 : ℝ)

end NullSubspaceBasis

/-! ### 3. Maximal non-vanishing subcomplex `K_g^×` and isometry `ι_n` (``) -/

section IotaIsometry

variable {V : Type u}

/-- The faces of `K_g^×` are obtained from `K` by removing the union of open stars of all
`g`-vanishing vertices. -/
theorem nonvanishingSubcomplex_eq_sdiff_iUnion_openStar (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) :
    (nonvanishingSubcomplex K g).faces =
      K.faces \ ⋃ v ∈ {v : V | g v = 0}, openStar K v := by
  ext σ
  change σ ∈ nonvanishingSubcomplex K g ↔ σ ∈ K ∧ σ ∉ ⋃ v ∈ {v : V | g v = 0}, openStar K v
  rw [mem_nonvanishingSubcomplex_iff]
  constructor
  · rintro ⟨hσ, hg⟩
    exact ⟨hσ, fun hmem ↦ hg ((simplexWeight_eq_zero_iff_mem_iUnion_openStar K g hσ).mpr hmem)⟩
  · rintro ⟨hσ, hnot⟩
    exact ⟨hσ, fun hg ↦ hnot ((simplexWeight_eq_zero_iff_mem_iUnion_openStar K g hσ).mp hg)⟩

/-- `K_g^×` is the greatest sub-simplicial complex of `K` on whose vertices `g` never vanishes. -/
theorem isGreatest_nonvanishingSubcomplex (K : PreAbstractSimplicialComplex V) (g : V → ℝ) :
    IsGreatest {L : PreAbstractSimplicialComplex V | L ≤ K ∧ ∀ σ ∈ L, ∀ v ∈ σ, g v ≠ 0}
      (nonvanishingSubcomplex K g) := by
  refine ⟨⟨nonvanishingSubcomplex_le K g, fun σ hσ ↦ ?_⟩, fun L ⟨hLK, hLg⟩ σ hσ ↦ ?_⟩
  · exact (mem_nonvanishingSubcomplex_iff_forall.mp hσ).2
  · exact mem_nonvanishingSubcomplex_iff_forall.mpr ⟨hLK hσ, hLg σ hσ⟩

private def chainRestrictNonvanishing (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    SimplicialChain K n →ₗ[ℝ] SimplicialChain (nonvanishingSubcomplex K g) n :=
  Finsupp.linearCombination ℝ fun σ : Simplex K n ↦ by
    classical
    exact if h : simplexWeight g σ.1.1 ≠ 0 then
      single ⟨⟨σ.1.1, mem_nonvanishingSubcomplex_iff.mpr ⟨σ.1.2, h⟩⟩, σ.2⟩ (1 : ℝ)
    else 0

private theorem chainRestrictNonvanishing_single_of_ne_zero
    (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (σ : Simplex (nonvanishingSubcomplex K g) n) :
    chainRestrictNonvanishing K g n (single (Simplex.mapLe (nonvanishingSubcomplex_le K g) σ) 1) =
      single σ (1 : ℝ) := by
  classical
  have hg : simplexWeight g (Simplex.mapLe (nonvanishingSubcomplex_le K g) σ).1.1 ≠ 0 := by
    rw [Simplex.mapLe_val]
    exact (mem_nonvanishingSubcomplex_iff.mp σ.1.2).2
  rw [chainRestrictNonvanishing, Finsupp.linearCombination_single, one_smul]
  simp only [hg, ne_eq, not_false_eq_true, ↓reduceDIte]
  congr 1
  exact Simplex.ext (Simplex.mapLe_val _ _)

private theorem chainNullSubspace_le_ker_chainRestrictNonvanishing
    (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    chainNullSubspace K g n ≤ LinearMap.ker (chainRestrictNonvanishing K g n) := by
  classical
  intro b hb
  rw [LinearMap.mem_ker, chainRestrictNonvanishing, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hmem := (weightedChainForm_self_eq_zero_iff K g n b).mp
    (mem_chainNullSubspace_iff.mp hb) σ
  have hb0 : b σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
  have hg0 : simplexWeight g σ.1.1 = 0 := hmem.resolve_left hb0
  simp [hg0]

/-- Canonical linear isomorphism `ι_n : C_n(K_g^×; ℝ) ≃ₗ[ℝ] C_n(K; ℝ) ⧸ N_n(K, g; ℝ)` sending
each `n`-simplex `σ ∈ K_g^×` to its coset `σ + N_n(K, g; ℝ)` (``). -/
def iotaChainLinearEquiv (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    SimplicialChain (nonvanishingSubcomplex K g) n ≃ₗ[ℝ]
      (SimplicialChain K n ⧸ chainNullSubspace K g n) where
  toLinearMap :=
    (chainNullSubspace K g n).mkQ.comp (subcomplexChainMap (nonvanishingSubcomplex_le K g) n)
  invFun :=
    (chainNullSubspace K g n).liftQ (chainRestrictNonvanishing K g n)
      (chainNullSubspace_le_ker_chainRestrictNonvanishing K g n)
  left_inv := by
    intro a
    change (chainRestrictNonvanishing K g n)
      (subcomplexChainMap (nonvanishingSubcomplex_le K g) n a) = a
    have hcomp :
        (chainRestrictNonvanishing K g n).comp
          (subcomplexChainMap (nonvanishingSubcomplex_le K g) n) = LinearMap.id := by
      refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
      simp [chainRestrictNonvanishing_single_of_ne_zero]
    exact LinearMap.congr_fun hcomp a
  right_inv := by
    intro x
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (chainNullSubspace K g n).mkQ
      (subcomplexChainMap (nonvanishingSubcomplex_le K g) n (chainRestrictNonvanishing K g n c)) =
      (chainNullSubspace K g n).mkQ c
    have hcomp :
        ((chainNullSubspace K g n).mkQ.comp
          ((subcomplexChainMap (nonvanishingSubcomplex_le K g) n).comp
            (chainRestrictNonvanishing K g n))) = (chainNullSubspace K g n).mkQ := by
      classical
      refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply,
        chainRestrictNonvanishing, Finsupp.linearCombination_single, one_smul]
      by_cases hg : simplexWeight g σ.1.1 = 0
      · simp only [hg, ne_eq, not_true_eq_false, ↓reduceDIte, map_zero, Submodule.mkQ_apply]
        symm
        rw [Submodule.Quotient.mk_eq_zero, mem_chainNullSubspace_iff, weightedChainForm_single]
        simp [hg]
      · simp only [ne_eq, hg, not_false_eq_true, ↓reduceDIte, subcomplexChainMap_single]
        exact congrArg (fun τ ↦ (chainNullSubspace K g n).mkQ (single τ 1))
          (Simplex.ext (Simplex.mapLe_val _ _))
    exact LinearMap.congr_fun hcomp c

@[simp]
theorem iotaChainLinearEquiv_single (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (σ : Simplex (nonvanishingSubcomplex K g) n) (a : ℝ) :
    iotaChainLinearEquiv K g n (single σ a) =
      Submodule.Quotient.mk (single (Simplex.mapLe (nonvanishingSubcomplex_le K g) σ) a) := by
  change (chainNullSubspace K g n).mkQ
    (subcomplexChainMap (nonvanishingSubcomplex_le K g) n (single σ a)) = _
  rw [subcomplexChainMap_single, Submodule.mkQ_apply]

theorem iotaChainLinearEquiv_apply (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (a : SimplicialChain (nonvanishingSubcomplex K g) n) :
    iotaChainLinearEquiv K g n a =
      Submodule.Quotient.mk (subcomplexChainMap (nonvanishingSubcomplex_le K g) n a) := by
  rw [iotaChainLinearEquiv]
  rfl

/-- Canonical linear equivalence identifying `C_n(K; ℝ) ⧸ N_n(K, g; ℝ)` with
`C_n(K; ℝ) ⧸ nullSubspace (weightedChainForm K g n)`. -/
def chainQuotientNullEquiv (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    (SimplicialChain K n ⧸ chainNullSubspace K g n) ≃ₗ[ℝ]
      (SimplicialChain K n ⧸ nullSubspace (weightedChainForm K g n)) :=
  Submodule.quotEquivOfEq (chainNullSubspace K g n) (nullSubspace (weightedChainForm K g n))
    (chainNullSubspace_def K g n)

@[simp]
theorem chainQuotientNullEquiv_mk (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (a : SimplicialChain K n) :
    chainQuotientNullEquiv K g n (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := by
  rw [chainQuotientNullEquiv]
  rfl

/-- The strictly positive-definite `g`-weighted bilinear form on `C_n(K; ℝ) ⧸ N_n(K, g; ℝ)`. -/
def chainQuotientNullForm (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    LinearMap.BilinForm ℝ (SimplicialChain K n ⧸ chainNullSubspace K g n) :=
  (quotientNullForm (weightedChainForm K g n) (isPosSemidef_weightedChainForm K g n)).compl₁₂
    (chainQuotientNullEquiv K g n).toLinearMap
    (chainQuotientNullEquiv K g n).toLinearMap

@[simp]
theorem chainQuotientNullForm_mk (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (a b : SimplicialChain K n) :
    chainQuotientNullForm K g n (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      weightedChainForm K g n a b := by
  rw [chainQuotientNullForm]
  simp

/-- `chainQuotientNullForm K g n` is symmetric and strictly positive-definite. -/
theorem isPosDef_chainQuotientNullForm (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    (chainQuotientNullForm K g n).IsPosDef :=
  (isPosDef_quotientNullForm (weightedChainForm K g n)
    (isPosSemidef_weightedChainForm K g n)).compl₁₂_of_injective
    (chainQuotientNullEquiv K g n).injective

/-- `iotaChainLinearEquiv` preserves the `g`-weighted bilinear form (``). -/
theorem quotientNullForm_iotaChainLinearEquiv (K : PreAbstractSimplicialComplex V) (g : V → ℝ)
    (n : ℕ) (a b : SimplicialChain (nonvanishingSubcomplex K g) n) :
    quotientNullForm (weightedChainForm K g n) (isPosSemidef_weightedChainForm K g n)
      (chainQuotientNullEquiv K g n (iotaChainLinearEquiv K g n a))
      (chainQuotientNullEquiv K g n (iotaChainLinearEquiv K g n b)) =
      weightedChainForm (nonvanishingSubcomplex K g) g n a b := by
  rw [iotaChainLinearEquiv_apply, iotaChainLinearEquiv_apply, chainQuotientNullEquiv_mk,
    chainQuotientNullEquiv_mk, quotientNullForm_mk, weightedChainForm_subcomplexChainMap]

theorem chainQuotientNullForm_iotaChainLinearEquiv (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) (n : ℕ) (a b : SimplicialChain (nonvanishingSubcomplex K g) n) :
    chainQuotientNullForm K g n (iotaChainLinearEquiv K g n a) (iotaChainLinearEquiv K g n b) =
      weightedChainForm (nonvanishingSubcomplex K g) g n a b := by
  rw [chainQuotientNullForm]
  simpa using quotientNullForm_iotaChainLinearEquiv K g n a b

/-- Canonical linear isometry equivalence
`ι_n : (C_n(K_g^×; ℝ), ⟨·, ·⟩_g) ≃ₗᵢ[ℝ] (C_n(K; ℝ) ⧸ N_n(K, g; ℝ), ⟨·, ·⟩_g)`
(``). -/
def iotaChainEquiv (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    WeightedChainInnerSpace K g n ≃ₗᵢ[ℝ]
      QuotientNullInnerSpace (weightedChainForm K g n) (isPosSemidef_weightedChainForm K g n) :=
  WithFormInner.linearIsometryEquivOfFormEq
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K g n)
    (isPosDef_quotientNullForm (weightedChainForm K g n) (isPosSemidef_weightedChainForm K g n))
    ((iotaChainLinearEquiv K g n).trans (chainQuotientNullEquiv K g n))
    (quotientNullForm_iotaChainLinearEquiv K g n)

@[simp]
theorem toLinear_iotaChainEquiv_apply (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (x : WeightedChainInnerSpace K g n) :
    WithFormInner.toLinear _ _ (iotaChainEquiv K g n x) =
      chainQuotientNullEquiv K g n (iotaChainLinearEquiv K g n (WithFormInner.toLinear _ _ x)) :=
  WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply _ _ _ _ x

@[simp]
theorem toLinear_iotaChainEquiv_symm_apply (K : PreAbstractSimplicialComplex V) (g : V → ℝ)
    (n : ℕ)
    (y : QuotientNullInnerSpace (weightedChainForm K g n)
      (isPosSemidef_weightedChainForm K g n)) :
    WithFormInner.toLinear _ _ ((iotaChainEquiv K g n).symm y) =
      (iotaChainLinearEquiv K g n).symm
        ((chainQuotientNullEquiv K g n).symm (WithFormInner.toLinear _ _ y)) :=
  WithFormInner.toLinear_linearIsometryEquivOfFormEq_symm_apply _ _ _ _ y

end IotaIsometry

/-! ### 4. Reduced chain complex, ``, and `` -/

section ReducedChainComplex

variable {V : Type u}

/-- Target null subspace in degree `n` for the outgoing reduced boundary: `⊥` in degree `0` and
`chainNullSubspace K g m` in degree `m + 1`. -/
@[expose]
def prevChainNullSubspace (K : PreAbstractSimplicialComplex V) (g : V → ℝ) :
    (n : ℕ) → Submodule ℝ (PrevSimplicialChain K n)
  | 0 => ⊥
  | n + 1 => chainNullSubspace K g n

/-- Target reduced chain module `C_{n-1}(K; ℝ) ⧸ N_{n-1}(K, g; ℝ)` (`0` at `n = 0`) of the
outgoing reduced boundary in degree `n`. -/
abbrev PrevReducedChain (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) : Type u :=
  PrevSimplicialChain K n ⧸ prevChainNullSubspace K g n

private theorem prevSimplicialChain_zero_eq (K : PreAbstractSimplicialComplex V)
    (a b : PrevSimplicialChain K 0) : a = b :=
  Finsupp.ext fun x ↦ PEmpty.elim x

private theorem prevReducedChain_zero_eq (K : PreAbstractSimplicialComplex V) (g : V → ℝ)
    (x y : PrevReducedChain K g 0) : x = y := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  congr 1
  exact prevSimplicialChain_zero_eq K a b

private def iotaPrevEquiv (K : PreAbstractSimplicialComplex V) (g : V → ℝ) :
    (n : ℕ) → PrevSimplicialChain (nonvanishingSubcomplex K g) n ≃ₗ[ℝ] PrevReducedChain K g n
  | 0 =>
    { toFun := 0
      invFun := 0
      left_inv := fun _ ↦ prevSimplicialChain_zero_eq _ _ _
      right_inv := fun _ ↦ prevReducedChain_zero_eq _ _ _ _
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  | n + 1 => iotaChainLinearEquiv K g n

variable [LinearOrder V]

/-- The `f`-weighted reduced boundary operator
`\tilde{∂}^f_{n+1} : C_{n+1}(K; ℝ) ⧸ N_{n+1}(K, g; ℝ) →ₗ[ℝ] C_n(K; ℝ) ⧸ N_n(K, g; ℝ)`
defined by `ι_n ∘ (∂^f_{n+1}|_{K_g^×}) ∘ ι_{n+1}⁻¹` (``–``,
with codomain corrected to degree `n`). -/
def reducedWeightedBoundary (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    (SimplicialChain K (n + 1) ⧸ chainNullSubspace K g (n + 1)) →ₗ[ℝ]
      (SimplicialChain K n ⧸ chainNullSubspace K g n) :=
  (iotaChainLinearEquiv K g n).toLinearMap.comp
    ((weightedBoundary (nonvanishingSubcomplex K g) f n).comp
      (iotaChainLinearEquiv K g (n + 1)).symm.toLinearMap)

theorem reducedWeightedBoundary_def (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    reducedWeightedBoundary K f g n =
      (iotaChainLinearEquiv K g n).toLinearMap.comp
        ((weightedBoundary (nonvanishingSubcomplex K g) f n).comp
          (iotaChainLinearEquiv K g (n + 1)).symm.toLinearMap) := by
  rw [reducedWeightedBoundary]

@[simp]
theorem reducedWeightedBoundary_iotaChainLinearEquiv (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) (a : SimplicialChain (nonvanishingSubcomplex K g) (n + 1)) :
    reducedWeightedBoundary K f g n (iotaChainLinearEquiv K g (n + 1) a) =
      iotaChainLinearEquiv K g n (weightedBoundary (nonvanishingSubcomplex K g) f n a) := by
  simp [reducedWeightedBoundary_def]

theorem iotaChainLinearEquiv_symm_reducedWeightedBoundary (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) (x : SimplicialChain K (n + 1) ⧸ chainNullSubspace K g (n + 1)) :
    (iotaChainLinearEquiv K g n).symm (reducedWeightedBoundary K f g n x) =
      weightedBoundary (nonvanishingSubcomplex K g) f n
        ((iotaChainLinearEquiv K g (n + 1)).symm x) := by
  simp [reducedWeightedBoundary_def]

/-- Square-zero identity `\tilde{∂}^f_{n+1} ∘ \tilde{∂}^f_{n+2} = 0`. -/
@[simp, grind =]
theorem reducedWeightedBoundary_comp_reducedWeightedBoundary
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    (reducedWeightedBoundary K f g n).comp (reducedWeightedBoundary K f g (n + 1)) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
  obtain ⟨a, rfl⟩ := (iotaChainLinearEquiv K g (n + 2)).surjective x
  rw [reducedWeightedBoundary_iotaChainLinearEquiv,
    reducedWeightedBoundary_iotaChainLinearEquiv]
  have h0 : weightedBoundary (nonvanishingSubcomplex K g) f n
      (weightedBoundary (nonvanishingSubcomplex K g) f (n + 1) a) = 0 := by
    change ((weightedBoundary (nonvanishingSubcomplex K g) f n).comp
      (weightedBoundary (nonvanishingSubcomplex K g) f (n + 1))) a = 0
    rw [weightedBoundary_comp_weightedBoundary, LinearMap.zero_apply]
  rw [h0, map_zero]

/-- Degree-indexed outgoing `f`-weighted reduced boundary
`\tilde{∂}^f_n : C_n(K; ℝ) ⧸ N_n(K, g; ℝ) →ₗ[ℝ] PrevReducedChain K g n` (`0` in degree `0` and
`reducedWeightedBoundary K f g m` in degree `m + 1`). -/
def reducedWeightedOutBoundary (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    (n : ℕ) → (SimplicialChain K n ⧸ chainNullSubspace K g n) →ₗ[ℝ] PrevReducedChain K g n
  | 0 => 0
  | n + 1 => reducedWeightedBoundary K f g n

@[simp, grind =]
theorem reducedWeightedOutBoundary_zero (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    reducedWeightedOutBoundary K f g 0 = 0 := by
  rfl

@[simp, grind =]
theorem reducedWeightedOutBoundary_succ (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) :
    reducedWeightedOutBoundary K f g (n + 1) = reducedWeightedBoundary K f g n := by
  rfl

private theorem reducedWeightedOutBoundary_iotaChainLinearEquiv
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    (n : ℕ) → (a : SimplicialChain (nonvanishingSubcomplex K g) n) →
      reducedWeightedOutBoundary K f g n (iotaChainLinearEquiv K g n a) =
        iotaPrevEquiv K g n (weightedOutBoundary (nonvanishingSubcomplex K g) f n a)
  | 0, _ => prevReducedChain_zero_eq K g _ _
  | n + 1, a => by
    rw [reducedWeightedOutBoundary_succ, weightedOutBoundary_succ]
    dsimp only [iotaPrevEquiv]
    exact reducedWeightedBoundary_iotaChainLinearEquiv K f g n a

@[simp, grind =]
theorem reducedWeightedOutBoundary_comp_reducedWeightedBoundary
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    (n : ℕ) →
      (reducedWeightedOutBoundary K f g n).comp (reducedWeightedBoundary K f g n) = 0
  | 0 => by ext; simp
  | n + 1 => reducedWeightedBoundary_comp_reducedWeightedBoundary K f g n

/-- Categorical reduced `f`-weighted chain complex
`\tilde{C}_*(K, f, g; ℝ) = {C_n(K; ℝ) ⧸ N_n(K, g; ℝ), \tilde{∂}^f_n}_{n ≥ 0}` in
`ChainComplex (ModuleCat ℝ) ℕ`. -/
def reducedWeightedChainComplex (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  ChainComplex.of
    (fun n ↦ ModuleCat.of ℝ (SimplicialChain K n ⧸ chainNullSubspace K g n))
    (fun n ↦ ModuleCat.ofHom (reducedWeightedBoundary K f g n))
    fun n ↦ by
      rw [← ModuleCat.ofHom_comp, reducedWeightedBoundary_comp_reducedWeightedBoundary]
      rfl

@[simp]
theorem reducedWeightedChainComplex_X (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) :
    (reducedWeightedChainComplex K f g).X n =
      ModuleCat.of ℝ (SimplicialChain K n ⧸ chainNullSubspace K g n) := by
  rfl

@[simp]
theorem reducedWeightedChainComplex_d (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) :
    (reducedWeightedChainComplex K f g).d (n + 1) n =
      eqToHom (reducedWeightedChainComplex_X K f g (n + 1)) ≫
        ModuleCat.ofHom (reducedWeightedBoundary K f g n) ≫
          eqToHom (reducedWeightedChainComplex_X K f g n).symm := by
  erw [Category.id_comp, Category.comp_id]
  exact ChainComplex.of_d
    (fun m ↦ ModuleCat.of ℝ (SimplicialChain K m ⧸ chainNullSubspace K g m))
    (fun m ↦ ModuleCat.ofHom (reducedWeightedBoundary K f g m)) n

/-- Chain isomorphism `ι_* : \tilde{C}_*(K, f, g; ℝ) ≅ C_*(K_g^×, f; ℝ)`
(`Proposition~\ref{pr-zzz}`). -/
def reducedChainComplexIso (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    reducedWeightedChainComplex K f g ≅ weightedChainComplex (nonvanishingSubcomplex K g) f :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      eqToIso (reducedWeightedChainComplex_X K f g n) ≪≫
        (iotaChainLinearEquiv K g n).symm.toModuleIso ≪≫
        (eqToIso (weightedChainComplex_X (nonvanishingSubcomplex K g) f n)).symm)
    fun i j hij ↦ by
      have hrel : j + 1 = i := hij
      subst hrel
      rw [reducedWeightedChainComplex_d, weightedChainComplex_d]
      simp only [Iso.trans_hom, eqToIso.hom, LinearEquiv.toModuleIso_hom, Iso.symm_hom,
        eqToIso.inv, Category.assoc]
      have hcancel : ∀ {A B C : ModuleCat.{u} ℝ} (h : A = B) (m : B ⟶ C),
          eqToHom h.symm ≫ eqToHom h ≫ m = m := fun h m ↦ by
        subst h
        simp
      rw [hcancel, hcancel]
      congr 1
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
      congr 1
      refine LinearMap.ext fun x ↦ ?_
      exact (iotaChainLinearEquiv_symm_reducedWeightedBoundary K f g j x).symm

@[simp]
theorem reducedChainComplexIso_hom_f_apply (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) (x : (reducedWeightedChainComplex K f g).X n) :
    (eqToIso (weightedChainComplex_X (nonvanishingSubcomplex K g) f n)).toLinearEquiv
      (((reducedChainComplexIso K f g).hom.f n).hom x) =
      (iotaChainLinearEquiv K g n).symm
        ((eqToIso (reducedWeightedChainComplex_X K f g n)).toLinearEquiv x) := by
  simp only [reducedChainComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.trans_hom, eqToIso.hom, LinearEquiv.toModuleIso_hom, Iso.symm_hom,
    eqToIso.inv, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [Iso.toLinearEquiv_apply, eqToIso.hom, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    eqToHom_trans, eqToHom_refl]
  simp only [ModuleCat.hom_id, LinearMap.id_apply]
  rw [Iso.toLinearEquiv_apply, eqToIso.hom]
  rfl

@[simp]
theorem reducedChainComplexIso_inv_f_apply (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) (a : (weightedChainComplex (nonvanishingSubcomplex K g) f).X n) :
    (eqToIso (reducedWeightedChainComplex_X K f g n)).toLinearEquiv
      (((reducedChainComplexIso K f g).inv.f n).hom a) =
      iotaChainLinearEquiv K g n
        ((eqToIso (weightedChainComplex_X (nonvanishingSubcomplex K g) f n)).toLinearEquiv
          a) := by
  simp only [reducedChainComplexIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    Iso.trans_inv, Iso.symm_inv, eqToIso.hom, LinearEquiv.toModuleIso_inv,
    eqToIso.inv, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [Iso.toLinearEquiv_apply, eqToIso.hom, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    eqToHom_trans, eqToHom_refl]
  simp only [ModuleCat.hom_id, LinearMap.id_apply]
  rw [Iso.toLinearEquiv_apply, eqToIso.hom]
  rfl

/-- Each degree of `(reducedChainComplexIso K f g).inv` coincides with the linear isometry
`iotaChainEquiv K g n` (`Proposition~\ref{pr-zzz}`). -/
theorem reducedChainComplexIso_inv_hom_isometry (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) (a b : SimplicialChain (nonvanishingSubcomplex K g) n) :
    let eW := (eqToIso (weightedChainComplex_X (nonvanishingSubcomplex K g) f n)).toLinearEquiv
    let eR := (eqToIso (reducedWeightedChainComplex_X K f g n)).toLinearEquiv
    chainQuotientNullForm K g n
      (eR (((reducedChainComplexIso K f g).inv.f n).hom (eW.symm a)))
      (eR (((reducedChainComplexIso K f g).inv.f n).hom (eW.symm b))) =
      weightedChainForm (nonvanishingSubcomplex K g) g n a b := by
  dsimp only
  rw [reducedChainComplexIso_inv_f_apply, reducedChainComplexIso_inv_f_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    chainQuotientNullForm_iotaChainLinearEquiv]

/-- Submodule of reduced `n`-boundaries inside `ker \tilde{∂}^f_n`. -/
abbrev reducedWeightedBoundariesInCycles (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) : Submodule ℝ (LinearMap.ker (reducedWeightedOutBoundary K f g n)) :=
  (LinearMap.range (reducedWeightedBoundary K f g n)).comap
    (LinearMap.ker (reducedWeightedOutBoundary K f g n)).subtype

/-- Concrete `n`-th reduced `(f, g)`-weighted homology module
`H_n(\tilde{C}_*(K, f, g; ℝ)) = ker \tilde{∂}^f_n ⧸ im \tilde{∂}^f_{n+1}`. -/
abbrev ReducedWeightedHomology (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    Type u :=
  LinearMap.ker (reducedWeightedOutBoundary K f g n) ⧸
    reducedWeightedBoundariesInCycles K f g n

private theorem d_apply_eq_reducedWeightedBoundary (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) (w : (reducedWeightedChainComplex K f g).X (n + 1)) :
    (eqToIso (reducedWeightedChainComplex_X K f g n)).toLinearEquiv
      (((reducedWeightedChainComplex K f g).d (n + 1) n).hom w) =
    reducedWeightedBoundary K f g n
      ((eqToIso (reducedWeightedChainComplex_X K f g (n + 1))).toLinearEquiv w) := by
  have hd : (reducedWeightedChainComplex K f g).d (n + 1) n ≫
      eqToHom (reducedWeightedChainComplex_X K f g n) =
      eqToHom (reducedWeightedChainComplex_X K f g (n + 1)) ≫
        ModuleCat.ofHom (reducedWeightedBoundary K f g n) := by
    simp [reducedWeightedChainComplex_d]
  exact congr(($hd).hom w)

/-- Canonical `ℝ`-linear isomorphism between categorical homology
`(reducedWeightedChainComplex K f g).homology n` and `ReducedWeightedHomology K f g n`. -/
def reducedWeightedChainComplexHomologyEquiv (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    (n : ℕ) →
      ((reducedWeightedChainComplex K f g).homology n : Type u) ≃ₗ[ℝ]
        ReducedWeightedHomology K f g n
  | 0 =>
    let C := reducedWeightedChainComplex K f g
    let S' := C.sc' 1 0 0
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
    let eX0 := (eqToIso (reducedWeightedChainComplex_X K f g 0)).toLinearEquiv
    let eX1 := (eqToIso (reducedWeightedChainComplex_X K f g 1)).toLinearEquiv
    let fK : (S'.g.hom.ker : Type u) ≃ₗ[ℝ]
        LinearMap.ker (reducedWeightedOutBoundary K f g 0) :=
      { toFun := fun x ↦ ⟨eX0 x.1, by simp⟩
        invFun := fun y ↦ ⟨eX0.symm y.1, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y.1) = 0
          rw [hd0]; rfl)⟩
        left_inv := fun x ↦ Subtype.ext (eX0.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eX0.apply_symm_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX0 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX0 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX1 w, ?_⟩
        have hw' : (C.d 1 0).hom w = x := congrArg Subtype.val hw
        have hy' : eX0 x = y := congrArg Subtype.val hxy
        rw [← d_apply_eq_reducedWeightedBoundary K f g 0 w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX0.symm y, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y) = 0
          rw [hd0]; rfl)⟩, ⟨eX1.symm u, Subtype.ext ?_⟩, Subtype.ext (eX0.apply_symm_apply y)⟩
        apply eX0.injective
        change eX0 ((C.d 1 0).hom (eX1.symm u)) = eX0 (eX0.symm y)
        rw [d_apply_eq_reducedWeightedBoundary K f g 0 (eX1.symm u), eX1.apply_symm_apply,
          eX0.apply_symm_apply, hu]))
  | n + 1 =>
    let C := reducedWeightedChainComplex K f g
    let S' := C.sc' (n + 2) (n + 1) n
    let e0 : C.homology (n + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' (n + 2) (n + 1) n (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    let eX0 := (eqToIso (reducedWeightedChainComplex_X K f g n)).toLinearEquiv
    let eX1 := (eqToIso (reducedWeightedChainComplex_X K f g (n + 1))).toLinearEquiv
    let eX2 := (eqToIso (reducedWeightedChainComplex_X K f g (n + 2))).toLinearEquiv
    let fK : (S'.g.hom.ker : Type u) ≃ₗ[ℝ]
        LinearMap.ker (reducedWeightedOutBoundary K f g (n + 1)) :=
      { toFun := fun x ↦ ⟨eX1 x.1, LinearMap.mem_ker.mpr (by
          change reducedWeightedBoundary K f g n (eX1 x.1) = 0
          rw [← d_apply_eq_reducedWeightedBoundary K f g n x.1]
          have hx : (C.d (n + 1) n).hom x.1 = 0 := LinearMap.mem_ker.mp x.2
          rw [hx, map_zero])⟩
        invFun := fun y ↦ ⟨eX1.symm y.1, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (n + 1) n).hom (eX1.symm y.1)) = eX0 0
          rw [d_apply_eq_reducedWeightedBoundary K f g n (eX1.symm y.1),
            eX1.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp y.2)⟩
        left_inv := fun x ↦ Subtype.ext (eX1.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX2 w, ?_⟩
        have hw' : (C.d (n + 2) (n + 1)).hom w = x := congrArg Subtype.val hw
        have hy' : eX1 x = y := congrArg Subtype.val hxy
        rw [← d_apply_eq_reducedWeightedBoundary K f g (n + 1) w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX1.symm y, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (n + 1) n).hom (eX1.symm y)) = eX0 0
          rw [d_apply_eq_reducedWeightedBoundary K f g n (eX1.symm y),
            eX1.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp hy)⟩,
          ⟨eX2.symm u, Subtype.ext ?_⟩, Subtype.ext (eX1.apply_symm_apply y)⟩
        apply eX1.injective
        change eX1 ((C.d (n + 2) (n + 1)).hom (eX2.symm u)) = eX1 (eX1.symm y)
        rw [d_apply_eq_reducedWeightedBoundary K f g (n + 1) (eX2.symm u),
          eX2.apply_symm_apply, eX1.apply_symm_apply, hu]))

private def iotaKerEquiv (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    LinearMap.ker (weightedOutBoundary (nonvanishingSubcomplex K g) f n) ≃ₗ[ℝ]
      LinearMap.ker (reducedWeightedOutBoundary K f g n) where
  toFun x := ⟨iotaChainLinearEquiv K g n x.1, by
    rw [LinearMap.mem_ker, reducedWeightedOutBoundary_iotaChainLinearEquiv,
      LinearMap.mem_ker.mp x.2, map_zero]⟩
  invFun y := ⟨(iotaChainLinearEquiv K g n).symm y.1, by
    rw [LinearMap.mem_ker]
    apply (iotaPrevEquiv K g n).injective
    rw [← reducedWeightedOutBoundary_iotaChainLinearEquiv,
      (iotaChainLinearEquiv K g n).apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩
  left_inv x := Subtype.ext ((iotaChainLinearEquiv K g n).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((iotaChainLinearEquiv K g n).apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private theorem iotaKerEquiv_map_boundaries (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    (weightedBoundariesInCycles (nonvanishingSubcomplex K g) f n).map
      (iotaKerEquiv K f g n).toLinearMap =
      reducedWeightedBoundariesInCycles K f g n := by
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.mem_range, iotaKerEquiv]
  constructor
  · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
    refine ⟨iotaChainLinearEquiv K g (n + 1) w, ?_⟩
    have hxy' : iotaChainLinearEquiv K g n x = y := congrArg Subtype.val hxy
    rw [reducedWeightedBoundary_iotaChainLinearEquiv, hw, hxy']
  · rintro ⟨z, hz⟩
    refine ⟨⟨(iotaChainLinearEquiv K g n).symm y, ?_⟩,
      ⟨(iotaChainLinearEquiv K g (n + 1)).symm z, ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker]
      apply (iotaPrevEquiv K g n).injective
      rw [← reducedWeightedOutBoundary_iotaChainLinearEquiv,
        (iotaChainLinearEquiv K g n).apply_symm_apply, LinearMap.mem_ker.mp hy, map_zero]
    · rw [← iotaChainLinearEquiv_symm_reducedWeightedBoundary, hz]
    · simp

/-- Linear isomorphism `H_n(K_g^×, f; ℝ) ≃ₗ[ℝ] H_n(\tilde{C}_*(K, f, g; ℝ))` induced by `ι_*`. -/
def weightedHomologySubcomplexLinearEquiv (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) :
    WeightedHomology (nonvanishingSubcomplex K g) f n ≃ₗ[ℝ] ReducedWeightedHomology K f g n :=
  Submodule.Quotient.equiv _ _ (iotaKerEquiv K f g n) (iotaKerEquiv_map_boundaries K f g n)

@[simp]
theorem weightedHomologySubcomplexLinearEquiv_mk (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ)
    (x : LinearMap.ker (weightedOutBoundary (nonvanishingSubcomplex K g) f n)) :
    weightedHomologySubcomplexLinearEquiv K f g n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨iotaChainLinearEquiv K g n x.1, by
        rw [LinearMap.mem_ker, reducedWeightedOutBoundary_iotaChainLinearEquiv,
          LinearMap.mem_ker.mp x.2, map_zero]⟩ := by
  rw [weightedHomologySubcomplexLinearEquiv]
  rfl

/-- The inner product induced on `ReducedWeightedHomology K f g n` from
`chainQuotientNullForm`. -/
def reducedWeightedHomologyForm [Finite V] (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) : LinearMap.BilinForm ℝ (ReducedWeightedHomology K f g n) :=
  quotientSubspaceForm
    ((chainQuotientNullForm K g n).restrict (LinearMap.ker (reducedWeightedOutBoundary K f g n)))
    ((LinearMap.BilinForm.isPosSemidef_iff.mpr
      (isPosDef_chainQuotientNullForm K g n).isPosSemidef).restrict
      (LinearMap.ker (reducedWeightedOutBoundary K f g n)))
    (reducedWeightedBoundariesInCycles K f g n)

theorem reducedWeightedHomologyForm_def [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    reducedWeightedHomologyForm K f g n =
      quotientSubspaceForm
        ((chainQuotientNullForm K g n).restrict
          (LinearMap.ker (reducedWeightedOutBoundary K f g n)))
        ((LinearMap.BilinForm.isPosSemidef_iff.mpr
          (isPosDef_chainQuotientNullForm K g n).isPosSemidef).restrict
          (LinearMap.ker (reducedWeightedOutBoundary K f g n)))
        (reducedWeightedBoundariesInCycles K f g n) := by
  rw [reducedWeightedHomologyForm]

@[simp]
theorem reducedWeightedHomologyForm_mk [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) (a b : LinearMap.ker (reducedWeightedOutBoundary K f g n)) :
    reducedWeightedHomologyForm K f g n (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      quotientSubspaceForm
        ((chainQuotientNullForm K g n).restrict
          (LinearMap.ker (reducedWeightedOutBoundary K f g n)))
        ((LinearMap.BilinForm.isPosSemidef_iff.mpr
          (isPosDef_chainQuotientNullForm K g n).isPosSemidef).restrict
          (LinearMap.ker (reducedWeightedOutBoundary K f g n)))
        (reducedWeightedBoundariesInCycles K f g n)
        (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) := by
  rw [reducedWeightedHomologyForm_def]

/-- `reducedWeightedHomologyForm K f g n` is symmetric and strictly positive-definite. -/
theorem isPosDef_reducedWeightedHomologyForm [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) : (reducedWeightedHomologyForm K f g n).IsPosDef := by
  rw [reducedWeightedHomologyForm_def, isPosDef_quotientSubspaceForm_iff]
  intro x hx
  have hpd := isPosDef_chainQuotientNullForm K g n
  have hpsd := (LinearMap.BilinForm.isPosSemidef_iff.mpr hpd.isPosSemidef).restrict
    (LinearMap.ker (reducedWeightedOutBoundary K f g n))
  rw [mem_nullSubspace_iff_self_eq_zero hpsd] at hx
  have hx0 : x.1 = 0 := hpd.apply_self_eq_zero_iff.mp hx
  have hxbot : x = 0 := Subtype.ext hx0
  rw [hxbot]
  exact zero_mem _

/-- The real inner product space `(H_n(\tilde{C}_*(K, f, g; ℝ)), ⟨·, ·⟩_g)`. -/
abbrev ReducedWeightedHomologyInnerSpace [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) : Type u :=
  WithFormInner (reducedWeightedHomologyForm K f g n)
    (isPosDef_reducedWeightedHomologyForm K f g n)

theorem reducedWeightedHomologyForm_weightedHomologySubcomplexLinearEquiv [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ)
    (x y : WeightedHomology (nonvanishingSubcomplex K g) f n) :
    reducedWeightedHomologyForm K f g n
      (weightedHomologySubcomplexLinearEquiv K f g n x)
      (weightedHomologySubcomplexLinearEquiv K f g n y) =
      weightedHomologyForm (nonvanishingSubcomplex K g) f g n x y := by
  rw [reducedWeightedHomologyForm_def, weightedHomologyForm_def,
    weightedHomologySubcomplexLinearEquiv]
  exact quotientSubspaceForm_equiv
    ((isPosSemidef_weightedChainForm (nonvanishingSubcomplex K g) g n).restrict _)
    ((LinearMap.BilinForm.isPosSemidef_iff.mpr
      (isPosDef_chainQuotientNullForm K g n).isPosSemidef).restrict _)
    (iotaKerEquiv K f g n)
    (fun a b ↦ chainQuotientNullForm_iotaChainLinearEquiv K g n a.1 b.1)
    (weightedBoundariesInCycles (nonvanishingSubcomplex K g) f n)
    (reducedWeightedBoundariesInCycles K f g n)
    (iotaKerEquiv_map_boundaries K f g n)
    x y

/-- Canonical linear isometry equivalence
`H_n(K_g^×, f, g; ℝ) ≃ₗᵢ[ℝ] H_n(\tilde{C}_*(K, f, g; ℝ))` (`Corollary~\ref{co-3.19.x}`). -/
def weightedHomologySubcomplexEquiv [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    WeightedHomologyInnerSpace K f g n ≃ₗᵢ[ℝ] ReducedWeightedHomologyInnerSpace K f g n :=
  WithFormInner.linearIsometryEquivOfFormEq
    (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K f g n)
    (isPosDef_reducedWeightedHomologyForm K f g n)
    (weightedHomologySubcomplexLinearEquiv K f g n)
    (reducedWeightedHomologyForm_weightedHomologySubcomplexLinearEquiv K f g n)

@[simp]
theorem toLinear_weightedHomologySubcomplexEquiv_apply [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ)
    (x : WeightedHomologyInnerSpace K f g n) :
    WithFormInner.toLinear _ _ (weightedHomologySubcomplexEquiv K f g n x) =
      weightedHomologySubcomplexLinearEquiv K f g n (WithFormInner.toLinear _ _ x) :=
  WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply _ _ _ _ x

@[simp]
theorem toLinear_weightedHomologySubcomplexEquiv_symm_apply [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ)
    (y : ReducedWeightedHomologyInnerSpace K f g n) :
    WithFormInner.toLinear _ _ ((weightedHomologySubcomplexEquiv K f g n).symm y) =
      (weightedHomologySubcomplexLinearEquiv K f g n).symm (WithFormInner.toLinear _ _ y) :=
  WithFormInner.toLinear_linearIsometryEquivOfFormEq_symm_apply _ _ _ _ y

end ReducedChainComplex

end Papers.arxiv_2103_04252
