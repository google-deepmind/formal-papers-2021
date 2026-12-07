module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Jadczyk, "On the bundle of
   Clifford algebras over the space of quadratic forms", arXiv:2103.09767 (v4),
   https://arxiv.org/abs/2103.09767, DOI: https://doi.org/10.1007/s00006-022-01251-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09767.CliffordDescent

/-!
# Automorphisms, Parallelizations, and Product Deformations in the Bundle of Clifford Algebras

This module formalizes Section 3.3 (`\label{sec:aut}`) and Introduction equations (1)–(3) of
Arkadiusz Jadczyk, *On the bundle of Clifford algebras over the space of quadratic forms*
(`arXiv:2103.09767v4`, `main.tex`, lines 122–128 and 756–804)
under standard Lean axioms:

1. **Bundle of Clifford algebras and lifted action `λ̃` (Section 3.3, Figure 1)**:
   `CliffordBundle R M := Σ Q : QuadraticForm R M, CliffordAlgebra Q` with base projection `proj`
   and `ℤ/2ℤ`-homogeneity predicate `IsHomogeneous`; lifted bundle map `liftMap` and equivalence
   `liftEquiv`, equivariant `MulAction` of `Multiplicative (BilinForm R M)`, grading preservation,
   and vertical gauge automorphisms induced by alternating bilinear forms.
2. **Parallelizations in characteristic `≠ 2` and arbitrary characteristic (lines 793–794)**:
   canonical symmetric-shift parallelization `canonicalParallelEquiv` and global trivialization
   `canonicalBundleTrivialization` when `2` is invertible (plus `ringChar K ≠ 2` vector-space
   versions), ordered-basis parallelization `basisParallelEquiv` and `basisBundleTrivialization`
   in arbitrary characteristic, and basis dependence on `(ZMod 2)²` in characteristic `2`.
3. **Deformed Clifford product `u *_F v` and exterior twists (lines 122–128, 796–803)**:
   `deformedMul`, `deformedShiftMul`, `deformedAltMul`, the `R`-algebra carrier `DeformedClifford`
   with `deformedCliffordAlgEquiv : DeformedClifford h ≃ₐ[R] CliffordAlgebra Q'`, generator
   identities (`\label{eq:uvf1}`, `\label{eq:xFv}`), and exterior-algebra (`Q = 0`) twist formulas.

## Main declarations

- **Bundle & gauge action**: `CliffordBundle`, `CliffordBundle.proj`,
  `CliffordBundle.IsHomogeneous`, `CliffordBundle.liftMap`, `CliffordBundle.liftEquiv`,
  `CliffordBundle.instMulActionMultiplicativeCliffordBundle`,
  `CliffordBundle.liftMap_isHomogeneous_iff`,
  `CliffordBundle.forall_proj_liftMap_zero_eq_iff_isAlt`, `CliffordBundle.liftMap_mk_of_isAlt`.
- **Parallelizations**: `CliffordAlgebra.associated_sub_apply`,
  `CliffordAlgebra.canonicalParallelEquiv`, `CliffordBundle.canonicalBundleTrivialization`,
  `CliffordAlgebra.canonicalParallelEquivOfField`,
  `CliffordBundle.canonicalBundleTrivializationOfField`, `CliffordAlgebra.basisParallelEquiv`,
  `CliffordBundle.basisBundleTrivialization`,
  `CliffordAlgebra.basisParallelEquiv_zmod2CrossForm_ne_swap`,
  `CliffordBundle.basisBundleTrivialization_zmod2_ne_swap`.
- **Deformed products**: `CliffordAlgebra.deformedMul`, `CliffordAlgebra.deformedShiftMul`,
  `CliffordAlgebra.deformedAltMul`, `CliffordAlgebra.deformedMul_ι_eq_bourbakiEquiv`,
  `CliffordAlgebra.deformedMul_ι`, `CliffordAlgebra.deformedShiftMul_zero_exterior_ι`,
  `CliffordAlgebra.deformedShiftMul_zero_add_isAlt_ι`,
  `CliffordAlgebra.deformedShiftMul_zero_add_ι`,
  `CliffordAlgebra.bourbakiAltEquiv_deformedShiftMul_zero_ι`,
  `CliffordAlgebra.DeformedClifford`, `CliffordAlgebra.deformedCliffordAlgEquiv`.

## Source correspondence

- `\label{sec:aut}`, `\label{fig:bca}`, `\label{fig:1}` (lines 756–790): `CliffordBundle`,
  `CliffordBundle.liftMap`, `CliffordBundle.liftEquiv`, `CliffordBundle.proj_liftMap`,
  `CliffordBundle.forall_proj_liftMap_zero_eq_iff_isAlt`, `CliffordBundle.liftMap_mk_of_isAlt`.
- Bundle parallelizations (lines 793–794): `CliffordAlgebra.canonicalParallelEquiv`,
  `CliffordBundle.canonicalBundleTrivialization`, `CliffordAlgebra.basisParallelEquiv`,
  `CliffordBundle.basisBundleTrivialization`,
  `CliffordAlgebra.basisParallelEquiv_zmod2CrossForm_ne_swap`.
- `\label{eq:uvf1}`, `\label{eq:xFv}` (lines 796–803) and Introduction equations (1)–(3)
  (lines 122–128): `CliffordAlgebra.deformedMul`, `CliffordAlgebra.DeformedClifford`,
  `CliffordAlgebra.deformedCliffordAlgEquiv`, `CliffordAlgebra.deformedMul_ι_eq_bourbakiEquiv`,
  `CliffordAlgebra.deformedMul_ι`, `CliffordAlgebra.deformedShiftMul_zero_exterior_ι`,
  `CliffordAlgebra.deformedShiftMul_zero_add_isAlt_ι`,
  `CliffordAlgebra.deformedShiftMul_zero_add_ι`,
  `CliffordAlgebra.bourbakiAltEquiv_deformedShiftMul_zero_ι`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09767

open _root_.LinearMap (BilinForm)
open scoped Papers.arxiv_2103_09767.QuadraticForm
open scoped Papers.arxiv_2103_09767.LinearMap.BilinForm

/-! ### 1. Bundle of Clifford algebras and lifted action `λ̃` -/

/-- Total space `Σ Q : QuadraticForm R M, CliffordAlgebra Q` of the bundle of Clifford algebras
over the space of quadratic forms on `M`. -/
@[expose]
def CliffordBundle (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Type _ :=
  Σ Q : QuadraticForm R M, CliffordAlgebra Q

namespace CliffordBundle

section CommRing
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Base projection `CliffordBundle R M → QuadraticForm R M` sending `⟨Q, u⟩` to `Q`. -/
def proj (p : CliffordBundle R M) : QuadraticForm R M := p.1

theorem proj_def : proj (R := R) (M := M) = Sigma.fst := by rfl

@[simp, grind =]
theorem proj_mk (Q : QuadraticForm R M) (u : CliffordAlgebra Q) :
    proj (⟨Q, u⟩ : CliffordBundle R M) = Q := by rfl

/-- `ℤ/2ℤ`-homogeneity predicate on `CliffordBundle R M`: `p` has parity `i : ZMod 2` when its
fiber element `p.2` belongs to `CliffordAlgebra.evenOdd p.1 i`. -/
def IsHomogeneous (i : ZMod 2) (p : CliffordBundle R M) : Prop :=
  p.2 ∈ CliffordAlgebra.evenOdd p.1 i

theorem isHomogeneous_def (i : ZMod 2) (p : CliffordBundle R M) :
    p.IsHomogeneous i = (p.2 ∈ CliffordAlgebra.evenOdd p.1 i) := by rfl

@[simp, grind =]
theorem isHomogeneous_iff (i : ZMod 2) (p : CliffordBundle R M) :
    p.IsHomogeneous i ↔ p.2 ∈ CliffordAlgebra.evenOdd p.1 i := by rfl

/-- The fiberwise `R`-linear isomorphism `(bourbakiShiftEquiv Q F).symm` preserves `evenOdd`. -/
@[simp, grind =]
theorem bourbakiShiftEquiv_symm_mem_evenOdd_iff (Q : QuadraticForm R M) (F : BilinForm R M)
    (i : ZMod 2) (u : CliffordAlgebra Q) :
    (CliffordAlgebra.bourbakiShiftEquiv Q F).symm u ∈
        CliffordAlgebra.evenOdd (LinearMap.BilinForm.shiftQuad F Q) i ↔
      u ∈ CliffordAlgebra.evenOdd Q i := by
  rw [← CliffordAlgebra.bourbakiShiftMap_mem_evenOdd_iff Q F i,
    ← CliffordAlgebra.bourbakiShiftEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Lifted bundle map sending `⟨Q, u⟩` to `⟨shiftQuad F Q, (bourbakiShiftEquiv Q F).symm u⟩`. -/
def liftMap (F : BilinForm R M) (p : CliffordBundle R M) : CliffordBundle R M :=
  ⟨LinearMap.BilinForm.shiftQuad F p.1, (CliffordAlgebra.bourbakiShiftEquiv p.1 F).symm p.2⟩

theorem liftMap_def (F : BilinForm R M) (p : CliffordBundle R M) :
    liftMap F p = ⟨LinearMap.BilinForm.shiftQuad F p.1,
      (CliffordAlgebra.bourbakiShiftEquiv p.1 F).symm p.2⟩ := by rfl

@[simp, grind =]
theorem liftMap_mk (F : BilinForm R M) (Q : QuadraticForm R M) (u : CliffordAlgebra Q) :
    liftMap F ⟨Q, u⟩ =
      ⟨LinearMap.BilinForm.shiftQuad F Q, (CliffordAlgebra.bourbakiShiftEquiv Q F).symm u⟩ := by
  rfl

/-- Base-projection equivariance: `liftMap F` covers `LinearMap.BilinForm.shiftQuad F`. -/
@[simp, grind =]
theorem proj_liftMap (F : BilinForm R M) (p : CliffordBundle R M) :
    (liftMap F p).proj = LinearMap.BilinForm.shiftQuad F p.proj := by rfl

private theorem sigma_bourbakiEquiv_symm_congr {Q Q₁ Q₂ : QuadraticForm R M} {F : BilinForm R M}
    (h₁ : Q₁ = Q + F.toQuadraticMap) (h₂ : Q₂ = Q + F.toQuadraticMap) (u : CliffordAlgebra Q) :
    (⟨Q₁, (CliffordAlgebra.bourbakiEquiv h₁).symm u⟩ : CliffordBundle R M) =
      ⟨Q₂, (CliffordAlgebra.bourbakiEquiv h₂).symm u⟩ := by
  obtain rfl : Q₁ = Q₂ := h₁.trans h₂.symm; rfl

/-- Identity law `liftMap 0 p = p` for the lifted bundle action. -/
@[simp, grind =]
theorem liftMap_zero (p : CliffordBundle R M) : liftMap (0 : BilinForm R M) p = p := by
  rcases p with ⟨Q, u⟩
  rw [liftMap_mk, CliffordAlgebra.bourbakiShiftEquiv_def,
    sigma_bourbakiEquiv_symm_congr (LinearMap.BilinForm.shiftQuad_def 0 Q)
      (CliffordAlgebra.bourbakiMap.zero_proof Q) u, CliffordAlgebra.bourbakiEquiv_zero]
  rfl

private theorem bourbakiEquiv_congr_bilin {Q Q' : QuadraticForm R M} {F₁ F₂ : BilinForm R M}
    (hF : F₁ = F₂) (h₁ : Q' = Q + F₁.toQuadraticMap) (h₂ : Q' = Q + F₂.toQuadraticMap) :
    CliffordAlgebra.bourbakiEquiv h₁ = CliffordAlgebra.bourbakiEquiv h₂ := by subst hF; rfl

/-- Additive group action law `liftMap (F + G) p = liftMap F (liftMap G p)`. -/
theorem liftMap_add (F G : BilinForm R M) (p : CliffordBundle R M) :
    liftMap (F + G) p = liftMap F (liftMap G p) := by
  rcases p with ⟨Q, u⟩
  simp only [liftMap_mk, CliffordAlgebra.bourbakiShiftEquiv_def]
  have hG := LinearMap.BilinForm.shiftQuad_def G Q
  have hF := LinearMap.BilinForm.shiftQuad_def F (LinearMap.BilinForm.shiftQuad G Q)
  have hGF := CliffordAlgebra.bourbakiMap.add_proof hG hF
  have hFG₂ : _ = Q + (F + G).toQuadraticMap := add_comm G F ▸ hGF
  rw [sigma_bourbakiEquiv_symm_congr (LinearMap.BilinForm.shiftQuad_def (F + G) Q) hFG₂ u]
  congr 1
  apply (CliffordAlgebra.bourbakiEquiv hFG₂).injective
  have htr := (bourbakiEquiv_congr_bilin (add_comm F G) hFG₂ hGF).trans
    (CliffordAlgebra.bourbakiEquiv_trans hG hF hGF).symm
  rw [LinearEquiv.apply_symm_apply, htr, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Bundle equivalence `CliffordBundle R M ≃ CliffordBundle R M` induced by `F`, with inverse
`liftMap (-F)`. -/
def liftEquiv (F : BilinForm R M) : CliffordBundle R M ≃ CliffordBundle R M where
  toFun := liftMap F
  invFun := liftMap (-F)
  left_inv p := by rw [← liftMap_add, neg_add_cancel, liftMap_zero]
  right_inv p := by rw [← liftMap_add, add_neg_cancel, liftMap_zero]

@[simp, grind =]
theorem liftEquiv_apply (F : BilinForm R M) (p : CliffordBundle R M) :
    liftEquiv F p = liftMap F p := by rfl

@[simp, grind =]
theorem liftEquiv_symm (F : BilinForm R M) : (liftEquiv F).symm = liftEquiv (-F) := by
  ext p : 1; rfl

/-- Composition law `(liftEquiv G).trans (liftEquiv F) = liftEquiv (F + G)`. -/
theorem liftEquiv_trans (F G : BilinForm R M) :
    (liftEquiv G).trans (liftEquiv F) = liftEquiv (F + G) := by
  ext p; exact (liftMap_add F G p).symm

/-- Action of `Multiplicative (LinearMap.BilinForm R M)` on `CliffordBundle R M` via `liftMap`. -/
scoped instance instMulActionMultiplicativeCliffordBundle :
    MulAction (Multiplicative (BilinForm R M)) (CliffordBundle R M) where
  smul g p := liftMap (Multiplicative.toAdd g) p
  one_smul := liftMap_zero
  mul_smul f g p := liftMap_add (Multiplicative.toAdd f) (Multiplicative.toAdd g) p

theorem multiplicative_smul_cliffordBundle (g : Multiplicative (BilinForm R M))
    (p : CliffordBundle R M) : g • p = liftMap (Multiplicative.toAdd g) p := by rfl

attribute [scoped simp] multiplicative_smul_cliffordBundle

/-- Equivariance of `CliffordBundle.proj` under `Multiplicative (BilinForm R M)`. -/
theorem proj_smul (g : Multiplicative (BilinForm R M)) (p : CliffordBundle R M) :
    (g • p).proj = g • p.proj := by rfl

/-- `CliffordBundle.liftMap F` preserves `ℤ/2ℤ`-homogeneity of degree `i : ZMod 2`. -/
@[grind =]
theorem liftMap_isHomogeneous_iff (F : BilinForm R M) (i : ZMod 2) (p : CliffordBundle R M) :
    (liftMap F p).IsHomogeneous i ↔ p.IsHomogeneous i := by
  rw [isHomogeneous_iff, isHomogeneous_iff, liftMap_def]
  exact bourbakiShiftEquiv_symm_mem_evenOdd_iff p.1 F i p.2

/-- `liftMap F` fixes every base point along the zero section if and only if `F` is alternating. -/
theorem forall_proj_liftMap_zero_eq_iff_isAlt (F : BilinForm R M) :
    (∀ Q : QuadraticForm R M, (liftMap F ⟨Q, 0⟩).proj = Q) ↔ F.IsAlt := by
  refine ⟨fun h ↦ ?_, fun hF Q ↦ ?_⟩
  · have h0 : LinearMap.BilinForm.shiftQuad F 0 = 0 := h 0
    rwa [_root_.Papers.arxiv_2103_09767.LinearMap.BilinForm.shiftQuad_eq_self_iff] at h0
  · change LinearMap.BilinForm.shiftQuad F Q = Q
    rwa [_root_.Papers.arxiv_2103_09767.LinearMap.BilinForm.shiftQuad_eq_self_iff]

/-- `liftMap F` preserves `proj` at every bundle point if and only if `F` is alternating. -/
theorem forall_proj_liftMap_eq_iff_isAlt (F : BilinForm R M) :
    (∀ p : CliffordBundle R M, (liftMap F p).proj = p.proj) ↔ F.IsAlt :=
  ⟨fun h ↦ (forall_proj_liftMap_zero_eq_iff_isAlt F).mp fun Q ↦ h ⟨Q, 0⟩, fun hF p ↦ by
    rw [proj_liftMap, _root_.Papers.arxiv_2103_09767.LinearMap.BilinForm.shiftQuad_eq_self_iff]
    exact hF⟩

/-- For an alternating bilinear form `A`, `liftMap A ⟨Q, u⟩` projects to the same base point `Q`.
-/
theorem proj_liftMap_mk_of_isAlt {A : BilinForm R M} (hA : A.IsAlt)
    (Q : QuadraticForm R M) (u : CliffordAlgebra Q) : (liftMap A ⟨Q, u⟩).proj = Q :=
  (forall_proj_liftMap_eq_iff_isAlt A).mpr hA ⟨Q, u⟩

/-- Vertical gauge action: for `hA : A.IsAlt`, `liftMap A` acts on each fiber `⟨Q, u⟩` via
`(CliffordAlgebra.bourbakiAltEquiv Q hA).symm` (`= bourbakiAltEquiv Q hA.neg`). -/
theorem liftMap_mk_of_isAlt {A : BilinForm R M} (hA : A.IsAlt)
    (Q : QuadraticForm R M) (u : CliffordAlgebra Q) :
    liftMap A ⟨Q, u⟩ = ⟨Q, (CliffordAlgebra.bourbakiAltEquiv Q hA).symm u⟩ := by
  rw [liftMap_mk, CliffordAlgebra.bourbakiShiftEquiv_def, CliffordAlgebra.bourbakiAltEquiv_def]
  exact sigma_bourbakiEquiv_symm_congr (LinearMap.BilinForm.shiftQuad_def A Q)
    (CliffordAlgebra.bourbakiAltMap.alt_proof Q hA) u

/-- Equivalent vertical gauge action formula in terms of `bourbakiAltEquiv Q hA.neg`. -/
theorem liftMap_mk_of_isAlt_eq_neg {A : BilinForm R M} (hA : A.IsAlt)
    (Q : QuadraticForm R M) (u : CliffordAlgebra Q) :
    liftMap A ⟨Q, u⟩ = ⟨Q, CliffordAlgebra.bourbakiAltEquiv Q hA.neg u⟩ := by
  rw [liftMap_mk_of_isAlt hA Q u, CliffordAlgebra.bourbakiAltEquiv_symm]

/-- `(bourbakiAltEquiv Q hA).symm` preserves membership in `CliffordAlgebra.evenOdd Q i`. -/
@[grind =]
theorem bourbakiAltEquiv_symm_mem_evenOdd_iff {A : BilinForm R M} (hA : A.IsAlt)
    (Q : QuadraticForm R M) (i : ZMod 2) (u : CliffordAlgebra Q) :
    (CliffordAlgebra.bourbakiAltEquiv Q hA).symm u ∈ CliffordAlgebra.evenOdd Q i ↔
      u ∈ CliffordAlgebra.evenOdd Q i := by
  rw [CliffordAlgebra.bourbakiAltEquiv_symm, CliffordAlgebra.bourbakiAltEquiv_apply,
    CliffordAlgebra.bourbakiAltMap_mem_evenOdd_iff]

end CommRing
end CliffordBundle

/-! ### 2. Parallelizations of the `ℤ/2ℤ`-graded Clifford bundle -/

section Parallelizations

namespace CliffordAlgebra

open _root_.CliffordAlgebra

private theorem bourbakiEquiv_congr_bilin {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q Q' : QuadraticForm R M} {F₁ F₂ : BilinForm R M}
    (hF : F₁ = F₂) (h₁ : Q' = Q + F₁.toQuadraticMap) (h₂ : Q' = Q + F₂.toQuadraticMap) :
    bourbakiEquiv h₁ = bourbakiEquiv h₂ := by subst hF; rfl

section InvertibleTwo
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)]

/-- Polar-difference formula for `QuadraticMap.associated (Q' - Q)` when `2` is invertible in `R`.
-/
theorem associated_sub_apply (Q Q' : QuadraticForm R M) (x y : M) :
    QuadraticMap.associated (R := R) (Q' - Q) x y =
      ⅟(2 : R) * (QuadraticMap.polar Q' x y - QuadraticMap.polar Q x y) := by
  have hpol := LinearMap.BilinMap.polar_toQuadraticMap
    (B := QuadraticMap.associated (R := R) (Q' - Q)) x y
  rw [QuadraticMap.toQuadraticMap_associated,
    ((QuadraticForm.associated_isSymm R (Q' - Q)).eq x y).symm, RingHom.id_apply, ← two_mul] at hpol
  calc QuadraticMap.associated (R := R) (Q' - Q) x y
      = ⅟(2 : R) * (2 * QuadraticMap.associated (R := R) (Q' - Q) x y) := by
        rw [invOf_mul_cancel_left]
    _ = ⅟(2 : R) * QuadraticMap.polar (Q' - Q) x y := by rw [hpol]
    _ = ⅟(2 : R) * (QuadraticMap.polar Q' x y - QuadraticMap.polar Q x y) := by
        congr 1; simp only [QuadraticMap.polar, sub_apply]; ring

/-- Auxiliary identity `Q' = Q + (associated (Q' - Q)).toQuadraticMap` when `2` is invertible. -/
theorem canonicalParallel_proof (Q Q' : QuadraticForm R M) :
    Q' = Q + (QuadraticMap.associated (R := R) (Q' - Q)).toQuadraticMap := by
  rw [QuadraticMap.toQuadraticMap_associated, add_sub_cancel]

/-- Canonical symmetric-shift `ℤ/2ℤ`-graded `R`-linear isomorphism
`CliffordAlgebra Q' ≃ₗ[R] CliffordAlgebra Q` when `2` is invertible in `R`. -/
def canonicalParallelEquiv (Q Q' : QuadraticForm R M) :
    CliffordAlgebra Q' ≃ₗ[R] CliffordAlgebra Q :=
  bourbakiEquiv (canonicalParallel_proof Q Q')

theorem canonicalParallelEquiv_def (Q Q' : QuadraticForm R M) :
    canonicalParallelEquiv Q Q' = bourbakiEquiv (canonicalParallel_proof Q Q') := by rfl

/-- Uniqueness: for any symmetric bilinear form `F` with `h : Q' = Q + F.toQuadraticMap`,
`bourbakiEquiv h` coincides with `canonicalParallelEquiv Q Q'`. -/
theorem bourbakiEquiv_eq_canonicalParallelEquiv_of_isSymm {Q Q' : QuadraticForm R M}
    {F : BilinForm R M} (hSymm : LinearMap.IsSymm F) (h : Q' = Q + F.toQuadraticMap) :
    bourbakiEquiv h = canonicalParallelEquiv Q Q' := by
  have hF : F = QuadraticMap.associated (R := R) (Q' - Q) :=
    LinearMap.BilinForm.isSymm_and_shiftQuad_eq_iff_associated.mp
      ⟨hSymm, (LinearMap.BilinForm.shiftQuad_def F Q).trans h.symm⟩
  subst hF; rfl

@[simp, grind =]
theorem canonicalParallelEquiv_reverse (Q Q' : QuadraticForm R M) (u : CliffordAlgebra Q') :
    canonicalParallelEquiv Q Q' (reverse u) = reverse (canonicalParallelEquiv Q Q' u) := by
  rw [canonicalParallelEquiv_def, bourbakiEquiv_apply, bourbakiEquiv_apply]
  exact bourbakiMap_reverse (canonicalParallel_proof Q Q')
    ⟨(QuadraticForm.associated_isSymm R (Q' - Q)).eq⟩ u

@[simp, grind =]
theorem canonicalParallelEquiv_mem_evenOdd_iff (Q Q' : QuadraticForm R M) (i : ZMod 2)
    (u : CliffordAlgebra Q') :
    canonicalParallelEquiv Q Q' u ∈ evenOdd Q i ↔ u ∈ evenOdd Q' i := by
  rw [canonicalParallelEquiv_def, bourbakiEquiv_apply, bourbakiMap_mem_evenOdd_iff]

@[simp]
theorem canonicalParallelEquiv_self (Q : QuadraticForm R M) :
    canonicalParallelEquiv Q Q = LinearEquiv.refl R (CliffordAlgebra Q) := by
  have h0 : QuadraticMap.associated (R := R) (Q - Q) = 0 := by simp
  rw [canonicalParallelEquiv_def,
    bourbakiEquiv_congr_bilin h0 (canonicalParallel_proof Q Q) (bourbakiMap.zero_proof Q),
    bourbakiEquiv_zero]

/-- Transitivity `(canonicalParallelEquiv Q' Q'').trans (canonicalParallelEquiv Q Q') =
canonicalParallelEquiv Q Q''` of the canonical parallelization. -/
theorem canonicalParallelEquiv_trans (Q Q' Q'' : QuadraticForm R M) :
    (canonicalParallelEquiv Q' Q'').trans (canonicalParallelEquiv Q Q') =
      canonicalParallelEquiv Q Q'' := by
  have hadd : QuadraticMap.associated (R := R) (Q' - Q) +
      QuadraticMap.associated (R := R) (Q'' - Q') = QuadraticMap.associated (R := R) (Q'' - Q) := by
    rw [← map_add]; congr 1; abel
  rw [canonicalParallelEquiv_def, canonicalParallelEquiv_def,
    bourbakiEquiv_trans (canonicalParallel_proof Q Q') (canonicalParallel_proof Q' Q''),
    canonicalParallelEquiv_def]
  exact bourbakiEquiv_congr_bilin hadd _ _

@[simp]
theorem canonicalParallelEquiv_symm (Q Q' : QuadraticForm R M) :
    (canonicalParallelEquiv Q Q').symm = canonicalParallelEquiv Q' Q := by
  ext u; apply (canonicalParallelEquiv Q Q').injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, canonicalParallelEquiv_trans,
    canonicalParallelEquiv_self, LinearEquiv.refl_apply]

end InvertibleTwo

section FieldCharNeTwo
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem two_ne_zero_of_ringChar_ne_two' (hchar : ringChar K ≠ 2) : (2 : K) ≠ 0 :=
  fun h2 ↦ hchar <|
    ((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd (by exact_mod_cast h2))).resolve_left
      CharP.ringChar_ne_one

/-- Canonical `ℤ/2ℤ`-graded `K`-linear isomorphism `CliffordAlgebra Q' ≃ₗ[K] CliffordAlgebra Q`
over a field `K` with `ringChar K ≠ 2`. -/
noncomputable def canonicalParallelEquivOfField (hchar : ringChar K ≠ 2)
    (Q Q' : QuadraticForm K V) : CliffordAlgebra Q' ≃ₗ[K] CliffordAlgebra Q := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two' hchar)
  exact canonicalParallelEquiv Q Q'

@[simp, grind =]
theorem canonicalParallelEquivOfField_mem_evenOdd_iff (hchar : ringChar K ≠ 2)
    (Q Q' : QuadraticForm K V) (i : ZMod 2) (u : CliffordAlgebra Q') :
    canonicalParallelEquivOfField hchar Q Q' u ∈ evenOdd Q i ↔ u ∈ evenOdd Q' i := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two' hchar)
  exact canonicalParallelEquiv_mem_evenOdd_iff Q Q' i u

/-- Transitivity of `canonicalParallelEquivOfField` over a field `K` with `ringChar K ≠ 2`. -/
theorem canonicalParallelEquivOfField_trans (hchar : ringChar K ≠ 2)
    (Q Q' Q'' : QuadraticForm K V) :
    (canonicalParallelEquivOfField hchar Q' Q'').trans
        (canonicalParallelEquivOfField hchar Q Q') =
      canonicalParallelEquivOfField hchar Q Q'' := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two' hchar)
  exact canonicalParallelEquiv_trans Q Q' Q''

end FieldCharNeTwo

section OrderedBasis
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]

/-- Auxiliary identity `Q' = Q + ((Q' - Q).toBilin b).toQuadraticMap` along an ordered basis `b`. -/
theorem basisParallel_proof (b : Module.Basis I R M) (Q Q' : QuadraticForm R M) :
    Q' = Q + ((Q' - Q).toBilin b).toQuadraticMap := by
  rw [QuadraticMap.toQuadraticMap_toBilin, add_sub_cancel]

/-- Basis-induced `ℤ/2ℤ`-graded `R`-linear isomorphism
`CliffordAlgebra Q' ≃ₗ[R] CliffordAlgebra Q` in arbitrary characteristic. -/
noncomputable def basisParallelEquiv (b : Module.Basis I R M) (Q Q' : QuadraticForm R M) :
    CliffordAlgebra Q' ≃ₗ[R] CliffordAlgebra Q :=
  bourbakiEquiv (basisParallel_proof b Q Q')

theorem basisParallelEquiv_def (b : Module.Basis I R M) (Q Q' : QuadraticForm R M) :
    basisParallelEquiv b Q Q' = bourbakiEquiv (basisParallel_proof b Q Q') := by rfl

@[simp, grind =]
theorem basisParallelEquiv_mem_evenOdd_iff (b : Module.Basis I R M) (Q Q' : QuadraticForm R M)
    (i : ZMod 2) (u : CliffordAlgebra Q') :
    basisParallelEquiv b Q Q' u ∈ evenOdd Q i ↔ u ∈ evenOdd Q' i := by
  rw [basisParallelEquiv_def, bourbakiEquiv_apply, bourbakiMap_mem_evenOdd_iff]

@[simp]
theorem basisParallelEquiv_self (b : Module.Basis I R M) (Q : QuadraticForm R M) :
    basisParallelEquiv b Q Q = LinearEquiv.refl R (CliffordAlgebra Q) := by
  have h0 : (Q - Q).toBilin b = 0 := by
    rw [sub_self]; exact map_zero (QuadraticMap.toBilinHom (S := R) b)
  rw [basisParallelEquiv_def,
    bourbakiEquiv_congr_bilin h0 (basisParallel_proof b Q Q) (bourbakiMap.zero_proof Q),
    bourbakiEquiv_zero]

/-- Transitivity `(basisParallelEquiv b Q' Q'').trans (basisParallelEquiv b Q Q') =
basisParallelEquiv b Q Q''` for a fixed linearly ordered basis `b`. -/
theorem basisParallelEquiv_trans (b : Module.Basis I R M) (Q Q' Q'' : QuadraticForm R M) :
    (basisParallelEquiv b Q' Q'').trans (basisParallelEquiv b Q Q') =
      basisParallelEquiv b Q Q'' := by
  have hadd : (Q' - Q).toBilin b + (Q'' - Q').toBilin b = (Q'' - Q).toBilin b := by
    change QuadraticMap.toBilinHom (S := R) b (Q' - Q) +
      QuadraticMap.toBilinHom (S := R) b (Q'' - Q') = QuadraticMap.toBilinHom (S := R) b (Q'' - Q)
    rw [← map_add]; congr 1; abel
  rw [basisParallelEquiv_def, basisParallelEquiv_def,
    bourbakiEquiv_trans (basisParallel_proof b Q Q') (basisParallel_proof b Q' Q''),
    basisParallelEquiv_def]
  exact bourbakiEquiv_congr_bilin hadd _ _

@[simp]
theorem basisParallelEquiv_symm (b : Module.Basis I R M) (Q Q' : QuadraticForm R M) :
    (basisParallelEquiv b Q Q').symm = basisParallelEquiv b Q' Q := by
  ext u; apply (basisParallelEquiv b Q Q').injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, basisParallelEquiv_trans,
    basisParallelEquiv_self, LinearEquiv.refl_apply]

end OrderedBasis
end CliffordAlgebra

namespace CliffordBundle

section InvertibleTwo
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)]

/-- Canonical global trivialization `CliffordBundle R M ≃ QuadraticForm R M × ExteriorAlgebra R M`
when `2` is invertible in `R`. -/
def canonicalBundleTrivialization :
    CliffordBundle R M ≃ QuadraticForm R M × ExteriorAlgebra R M where
  toFun p := (p.1, CliffordAlgebra.canonicalParallelEquiv (0 : QuadraticForm R M) p.1 p.2)
  invFun q := ⟨q.1, CliffordAlgebra.canonicalParallelEquiv q.1 (0 : QuadraticForm R M) q.2⟩
  left_inv p := by
    rcases p with ⟨Q, u⟩; simp only; congr 1
    rw [← LinearEquiv.trans_apply, CliffordAlgebra.canonicalParallelEquiv_trans,
      CliffordAlgebra.canonicalParallelEquiv_self, LinearEquiv.refl_apply]
  right_inv q := by
    rcases q with ⟨Q, w⟩; simp only [Prod.mk.injEq, true_and]
    rw [← LinearEquiv.trans_apply, CliffordAlgebra.canonicalParallelEquiv_trans,
      CliffordAlgebra.canonicalParallelEquiv_self, LinearEquiv.refl_apply]

@[simp, grind =]
theorem canonicalBundleTrivialization_mk (Q : QuadraticForm R M) (u : CliffordAlgebra Q) :
    canonicalBundleTrivialization ⟨Q, u⟩ =
      (Q, CliffordAlgebra.canonicalParallelEquiv (0 : QuadraticForm R M) Q u) := by rfl

@[simp, grind =]
theorem canonicalBundleTrivialization_symm_apply (Q : QuadraticForm R M)
    (w : ExteriorAlgebra R M) :
    canonicalBundleTrivialization.symm (Q, w) =
      ⟨Q, CliffordAlgebra.canonicalParallelEquiv Q (0 : QuadraticForm R M) w⟩ := by rfl

@[simp, grind =]
theorem fst_canonicalBundleTrivialization (p : CliffordBundle R M) :
    (canonicalBundleTrivialization p).1 = p.proj := by rfl

@[simp, grind =]
theorem snd_canonicalBundleTrivialization_mem_evenOdd_iff (i : ZMod 2) (p : CliffordBundle R M) :
    (canonicalBundleTrivialization p).2 ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i ↔
      p.IsHomogeneous i := by
  exact CliffordAlgebra.canonicalParallelEquiv_mem_evenOdd_iff 0 p.1 i p.2

end InvertibleTwo

section FieldCharNeTwo
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Canonical global bundle trivialization
`CliffordBundle K V ≃ QuadraticForm K V × ExteriorAlgebra K V` when `ringChar K ≠ 2`. -/
noncomputable def canonicalBundleTrivializationOfField (hchar : ringChar K ≠ 2) :
    CliffordBundle K V ≃ QuadraticForm K V × ExteriorAlgebra K V := by
  let _ : Invertible (2 : K) := invertibleOfNonzero
    (fun h2 ↦ hchar <| ((Nat.dvd_prime Nat.prime_two).mp
      (ringChar.dvd (by exact_mod_cast h2))).resolve_left CharP.ringChar_ne_one)
  exact canonicalBundleTrivialization

@[simp, grind =]
theorem canonicalBundleTrivializationOfField_mk (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) (u : CliffordAlgebra Q) :
    canonicalBundleTrivializationOfField hchar ⟨Q, u⟩ =
      (Q, CliffordAlgebra.canonicalParallelEquivOfField hchar 0 Q u) := by rfl

@[simp, grind =]
theorem fst_canonicalBundleTrivializationOfField (hchar : ringChar K ≠ 2)
    (p : CliffordBundle K V) :
    (canonicalBundleTrivializationOfField hchar p).1 = p.proj := by rfl

@[simp, grind =]
theorem snd_canonicalBundleTrivializationOfField_mem_evenOdd_iff (hchar : ringChar K ≠ 2)
    (i : ZMod 2) (p : CliffordBundle K V) :
    (canonicalBundleTrivializationOfField hchar p).2 ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm K V) i ↔ p.IsHomogeneous i := by
  exact CliffordAlgebra.canonicalParallelEquivOfField_mem_evenOdd_iff hchar 0 p.1 i p.2

end FieldCharNeTwo

section OrderedBasis
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]

/-- Global bundle trivialization `CliffordBundle R M ≃ QuadraticForm R M × ExteriorAlgebra R M`
induced in arbitrary characteristic by a linearly ordered basis `b : Module.Basis I R M`. -/
noncomputable def basisBundleTrivialization (b : Module.Basis I R M) :
    CliffordBundle R M ≃ QuadraticForm R M × ExteriorAlgebra R M where
  toFun p := (p.1, CliffordAlgebra.basisParallelEquiv b (0 : QuadraticForm R M) p.1 p.2)
  invFun q := ⟨q.1, CliffordAlgebra.basisParallelEquiv b q.1 (0 : QuadraticForm R M) q.2⟩
  left_inv p := by
    rcases p with ⟨Q, u⟩; simp only; congr 1
    rw [← LinearEquiv.trans_apply, CliffordAlgebra.basisParallelEquiv_trans,
      CliffordAlgebra.basisParallelEquiv_self, LinearEquiv.refl_apply]
  right_inv q := by
    rcases q with ⟨Q, w⟩; simp only [Prod.mk.injEq, true_and]
    rw [← LinearEquiv.trans_apply, CliffordAlgebra.basisParallelEquiv_trans,
      CliffordAlgebra.basisParallelEquiv_self, LinearEquiv.refl_apply]

@[simp, grind =]
theorem basisBundleTrivialization_mk (b : Module.Basis I R M)
    (Q : QuadraticForm R M) (u : CliffordAlgebra Q) :
    basisBundleTrivialization b ⟨Q, u⟩ =
      (Q, CliffordAlgebra.basisParallelEquiv b (0 : QuadraticForm R M) Q u) := by rfl

@[simp, grind =]
theorem basisBundleTrivialization_symm_apply (b : Module.Basis I R M)
    (Q : QuadraticForm R M) (w : ExteriorAlgebra R M) :
    (basisBundleTrivialization b).symm (Q, w) =
      ⟨Q, CliffordAlgebra.basisParallelEquiv b Q (0 : QuadraticForm R M) w⟩ := by rfl

@[simp, grind =]
theorem fst_basisBundleTrivialization (b : Module.Basis I R M) (p : CliffordBundle R M) :
    (basisBundleTrivialization b p).1 = p.proj := by rfl

@[simp, grind =]
theorem snd_basisBundleTrivialization_mem_evenOdd_iff (b : Module.Basis I R M)
    (i : ZMod 2) (p : CliffordBundle R M) :
    (basisBundleTrivialization b p).2 ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i ↔
      p.IsHomogeneous i := by
  exact CliffordAlgebra.basisParallelEquiv_mem_evenOdd_iff b 0 p.1 i p.2

end OrderedBasis
end CliffordBundle

/-! #### Basis dependence of parallelization in characteristic `2` -/

section CharTwoBasisDependence

namespace CliffordAlgebra

/-- In characteristic `2`, the parallelization equivalences `basisParallelEquiv` on
`QuadraticForm.zmod2CrossForm` induced by the standard ordered basis of `(ZMod 2)²` and its swapped
ordered basis are distinct. -/
theorem basisParallelEquiv_zmod2CrossForm_ne_swap :
    basisParallelEquiv (Pi.basisFun (ZMod 2) (Fin 2))
        (0 : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2)) QuadraticForm.zmod2CrossForm ≠
      basisParallelEquiv ((Pi.basisFun (ZMod 2) (Fin 2)).reindex (Equiv.swap (0 : Fin 2) 1))
        (0 : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2)) QuadraticForm.zmod2CrossForm := by
  intro heq
  set b₁ := Pi.basisFun (ZMod 2) (Fin 2)
  set b₂ := b₁.reindex (Equiv.swap (0 : Fin 2) 1)
  let e₀ : Fin 2 → ZMod 2 := b₁ 0
  let e₁ : Fin 2 → ZMod 2 := b₁ 1
  have hval := LinearEquiv.congr_fun heq
    (CliffordAlgebra.ι QuadraticForm.zmod2CrossForm e₀ *
      CliffordAlgebra.ι QuadraticForm.zmod2CrossForm e₁)
  simp only [basisParallelEquiv_def, bourbakiEquiv_apply, bourbakiMap_ι_mul_ι, sub_zero] at hval
  have hF₁ : QuadraticForm.zmod2CrossForm.toBilin b₁ e₀ e₁ = 1 := by
    rw [QuadraticForm.toBilin_apply_of_lt _ b₁ (by decide : (0 : Fin 2) < 1)]
    change QuadraticForm.zmod2CrossForm (e₀ + e₁) - QuadraticForm.zmod2CrossForm e₀ -
      QuadraticForm.zmod2CrossForm e₁ = 1
    simp only [QuadraticForm.zmod2CrossForm_apply, Pi.add_apply, e₀, e₁, b₁, Pi.basisFun_apply]
    decide
  have hF₂ : QuadraticForm.zmod2CrossForm.toBilin b₂ e₀ e₁ = 0 := by
    have hb₂0 : b₂ 0 = e₁ := by simp [b₂, e₁]
    have hb₂1 : b₂ 1 = e₀ := by simp [b₂, e₀]
    rw [← hb₂1, ← hb₂0]
    exact QuadraticForm.toBilin_apply_of_gt _ b₂ (by decide : (0 : Fin 2) < 1)
  rw [hF₁, hF₂, map_one, map_zero, zero_add] at hval
  exact one_ne_zero (add_right_cancel (hval.trans (zero_add _).symm))

end CliffordAlgebra

namespace CliffordBundle

/-- In characteristic `2`, the global bundle trivializations `basisBundleTrivialization` of
`CliffordBundle (ZMod 2) (Fin 2 → ZMod 2)` for the standard and swapped bases are distinct. -/
theorem basisBundleTrivialization_zmod2_ne_swap :
    basisBundleTrivialization (Pi.basisFun (ZMod 2) (Fin 2)) ≠
      basisBundleTrivialization
        ((Pi.basisFun (ZMod 2) (Fin 2)).reindex (Equiv.swap (0 : Fin 2) 1)) := by
  intro heq; apply CliffordAlgebra.basisParallelEquiv_zmod2CrossForm_ne_swap; ext u
  exact congrArg Prod.snd (Equiv.congr_fun heq ⟨QuadraticForm.zmod2CrossForm, u⟩)

end CliffordBundle
end CharTwoBasisDependence
end Parallelizations

/-! ### 3. Deformed Clifford algebra product `u *_F v` within `Cl(Q)` and exterior twists -/

section DeformedProduct

namespace CliffordAlgebra

open _root_.CliffordAlgebra

section CommRing
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Deformed Clifford multiplication `u *_F v := bourbakiEquiv h ((bourbakiEquiv h).symm u *
(bourbakiEquiv h).symm v)` on `CliffordAlgebra Q` when `h : Q' = Q + F.toQuadraticMap`. -/
def deformedMul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u v : CliffordAlgebra Q) : CliffordAlgebra Q :=
  bourbakiEquiv h ((bourbakiEquiv h).symm u * (bourbakiEquiv h).symm v)

theorem deformedMul_def {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u v : CliffordAlgebra Q) :
    deformedMul h u v =
      bourbakiEquiv h ((bourbakiEquiv h).symm u * (bourbakiEquiv h).symm v) := by rfl

/-- Expression of `deformedMul h u v` directly via `bourbakiMap` for `F` and `-F`. -/
theorem deformedMul_eq_bourbakiMap {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap)
    (hsymm : Q = Q' + (-F).toQuadraticMap := bourbakiMap.symm_proof h)
    (u v : CliffordAlgebra Q) :
    deformedMul h u v = bourbakiMap h (bourbakiMap hsymm u * bourbakiMap hsymm v) := by
  rw [deformedMul_def, bourbakiEquiv_symm_apply h hsymm, bourbakiEquiv_symm_apply h hsymm,
    bourbakiEquiv_apply]

theorem deformedMul_congr_quad {Q Q₁ Q₂ : QuadraticForm R M} {F : BilinForm R M}
    (h₁ : Q₁ = Q + F.toQuadraticMap) (h₂ : Q₂ = Q + F.toQuadraticMap)
    (u v : CliffordAlgebra Q) : deformedMul h₁ u v = deformedMul h₂ u v := by
  obtain rfl : Q₁ = Q₂ := h₁.trans h₂.symm; rfl

/-- Cast-free deformed Clifford product on `CliffordAlgebra Q` via `shiftQuad F Q`. -/
def deformedShiftMul (Q : QuadraticForm R M) (F : BilinForm R M)
    (u v : CliffordAlgebra Q) : CliffordAlgebra Q :=
  deformedMul (LinearMap.BilinForm.shiftQuad_def F Q) u v

theorem deformedShiftMul_def (Q : QuadraticForm R M) (F : BilinForm R M)
    (u v : CliffordAlgebra Q) :
    deformedShiftMul Q F u v = deformedMul (LinearMap.BilinForm.shiftQuad_def F Q) u v := by rfl

theorem deformedMul_eq_deformedShiftMul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u v : CliffordAlgebra Q) :
    deformedMul h u v = deformedShiftMul Q F u v :=
  deformedMul_congr_quad h (LinearMap.BilinForm.shiftQuad_def F Q) u v

/-- Deformed Clifford product on `CliffordAlgebra Q` induced by an alternating bilinear form `A`.
-/
def deformedAltMul (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt)
    (u v : CliffordAlgebra Q) : CliffordAlgebra Q :=
  deformedMul (bourbakiAltMap.alt_proof Q hA) u v

theorem deformedAltMul_def (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt)
    (u v : CliffordAlgebra Q) :
    deformedAltMul Q hA u v = deformedMul (bourbakiAltMap.alt_proof Q hA) u v := by rfl

@[simp, grind =]
theorem deformedShiftMul_zero_form (Q : QuadraticForm R M) (u v : CliffordAlgebra Q) :
    deformedShiftMul Q (0 : BilinForm R M) u v = u * v := by
  rw [← deformedMul_eq_deformedShiftMul (bourbakiMap.zero_proof Q), deformedMul_def,
    bourbakiEquiv_zero]; rfl

/-- Associativity of `deformedMul h`. -/
theorem deformedMul_assoc {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u v w : CliffordAlgebra Q) :
    deformedMul h (deformedMul h u v) w = deformedMul h u (deformedMul h v w) := by
  rw [deformedMul_def, deformedMul_def, LinearEquiv.symm_apply_apply, deformedMul_def,
    deformedMul_def, LinearEquiv.symm_apply_apply, mul_assoc]

@[simp, grind =]
theorem one_deformedMul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (v : CliffordAlgebra Q) : deformedMul h 1 v = v := by
  rw [deformedMul_def, bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h) 1,
    bourbakiMap_one, one_mul, LinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem deformedMul_one {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u : CliffordAlgebra Q) : deformedMul h u 1 = u := by
  rw [deformedMul_def, bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h) 1,
    bourbakiMap_one, mul_one, LinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem zero_deformedMul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (v : CliffordAlgebra Q) : deformedMul h 0 v = 0 := by
  simp [deformedMul_def]

@[simp, grind =]
theorem deformedMul_zero {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u : CliffordAlgebra Q) : deformedMul h u 0 = 0 := by
  simp [deformedMul_def]

/-- Left distributivity of `deformedMul h` over addition. -/
theorem add_deformedMul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u₁ u₂ v : CliffordAlgebra Q) :
    deformedMul h (u₁ + u₂) v = deformedMul h u₁ v + deformedMul h u₂ v := by
  simp [deformedMul_def, add_mul]

/-- Right distributivity of `deformedMul h` over addition. -/
theorem deformedMul_add {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u v₁ v₂ : CliffordAlgebra Q) :
    deformedMul h u (v₁ + v₂) = deformedMul h u v₁ + deformedMul h u v₂ := by
  simp [deformedMul_def, mul_add]

/-- Left `R`-scalar linearity of `deformedMul h`. -/
theorem smul_deformedMul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (r : R) (u v : CliffordAlgebra Q) :
    deformedMul h (r • u) v = r • deformedMul h u v := by simp [deformedMul_def]

/-- Right `R`-scalar linearity of `deformedMul h`. -/
theorem deformedMul_smul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (r : R) (u v : CliffordAlgebra Q) :
    deformedMul h u (r • v) = r • deformedMul h u v := by simp [deformedMul_def]

/-- `deformedMul h` respects the `ℤ/2ℤ`-grading `evenOdd Q` on `CliffordAlgebra Q`. -/
theorem deformedMul_mem_evenOdd {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {i j : ZMod 2} {u v : CliffordAlgebra Q}
    (hu : u ∈ evenOdd Q i) (hv : v ∈ evenOdd Q j) : deformedMul h u v ∈ evenOdd Q (i + j) := by
  rw [deformedMul_def, bourbakiEquiv_apply, bourbakiMap_mem_evenOdd_iff]
  refine SetLike.mul_mem_graded ?_ ?_
  · rwa [← bourbakiMap_mem_evenOdd_iff h i, ← bourbakiEquiv_apply, LinearEquiv.apply_symm_apply]
  · rwa [← bourbakiMap_mem_evenOdd_iff h j, ← bourbakiEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Deformed Clifford square of a generator `ι Q x` equals `algebraMap R _ (Q' x)`. -/
@[simp, grind =]
theorem deformedMul_ι_self {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) :
    deformedMul h (CliffordAlgebra.ι Q x) (CliffordAlgebra.ι Q x) =
      algebraMap R (CliffordAlgebra Q) (Q' x) := by
  rw [deformedMul_def, bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h), bourbakiMap_ι,
    CliffordAlgebra.ι_sq_scalar, bourbakiEquiv_apply, bourbakiMap_algebraMap]

/-- Left multiplication of `v : CliffordAlgebra Q` by `ι Q x` under `deformedMul h` expressed as
`bourbakiEquiv h (ι Q' x * (bourbakiEquiv h).symm v)`. -/
theorem deformedMul_ι_eq_bourbakiEquiv {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) (v : CliffordAlgebra Q) :
    deformedMul h (CliffordAlgebra.ι Q x) v =
      bourbakiEquiv h (CliffordAlgebra.ι Q' x * (bourbakiEquiv h).symm v) := by
  rw [deformedMul_def,
    bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h) (CliffordAlgebra.ι Q x), bourbakiMap_ι]

/-- Explicit contraction formula `deformedMul h (ι Q x) v = ι Q x * v + contractBilin Q F x v`. -/
theorem deformedMul_ι {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) (v : CliffordAlgebra Q) :
    deformedMul h (CliffordAlgebra.ι Q x) v =
      CliffordAlgebra.ι Q x * v + contractBilin Q F x v := by
  rw [deformedMul_ι_eq_bourbakiEquiv, bourbakiEquiv_apply, bourbakiMap_ι_mul,
    ← bourbakiEquiv_apply, LinearEquiv.apply_symm_apply, add_comm]

theorem deformedShiftMul_ι_eq_bourbakiShiftEquiv (Q : QuadraticForm R M) (F : BilinForm R M)
    (x : M) (v : CliffordAlgebra Q) :
    deformedShiftMul Q F (CliffordAlgebra.ι Q x) v =
      bourbakiShiftEquiv Q F (CliffordAlgebra.ι (LinearMap.BilinForm.shiftQuad F Q) x *
        (bourbakiShiftEquiv Q F).symm v) := by
  rw [deformedShiftMul_def, deformedMul_ι_eq_bourbakiEquiv, ← bourbakiShiftEquiv_def]

theorem deformedShiftMul_ι (Q : QuadraticForm R M) (F : BilinForm R M)
    (x : M) (v : CliffordAlgebra Q) :
    deformedShiftMul Q F (CliffordAlgebra.ι Q x) v =
      CliffordAlgebra.ι Q x * v + contractBilin Q F x v :=
  deformedMul_ι (LinearMap.BilinForm.shiftQuad_def F Q) x v

theorem deformedAltMul_ι (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt)
    (x : M) (v : CliffordAlgebra Q) :
    deformedAltMul Q hA (CliffordAlgebra.ι Q x) v =
      CliffordAlgebra.ι Q x * v + contractBilin Q A x v :=
  deformedMul_ι (bourbakiAltMap.alt_proof Q hA) x v

/-- Intertwining of deformed products under `bourbakiEquiv`. -/
theorem bourbakiEquiv_deformedMul {Q Q' Q'' : QuadraticForm R M} {F G : BilinForm R M}
    (hF : Q' = Q + F.toQuadraticMap) (hG : Q'' = Q' + G.toQuadraticMap)
    (hFG : Q'' = Q + (F + G).toQuadraticMap := bourbakiMap.add_proof hF hG)
    (u v : CliffordAlgebra Q') :
    bourbakiEquiv hF (deformedMul hG u v) =
      deformedMul hFG (bourbakiEquiv hF u) (bourbakiEquiv hF v) := by
  have hsymm : ∀ w : CliffordAlgebra Q',
      (bourbakiEquiv hFG).symm (bourbakiEquiv hF w) = (bourbakiEquiv hG).symm w := fun w ↦ by
    apply (bourbakiEquiv hFG).injective
    rw [LinearEquiv.apply_symm_apply, ← bourbakiEquiv_trans hF hG hFG, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  rw [deformedMul_def, deformedMul_def, hsymm u, hsymm v, ← LinearEquiv.trans_apply,
    bourbakiEquiv_trans hF hG hFG]

/-- Twisting `deformedShiftMul Q g` by `bourbakiAltEquiv Q hA` yields `deformedShiftMul Q (g + A)`.
-/
theorem deformedShiftMul_add_isAlt (Q : QuadraticForm R M) (g : BilinForm R M)
    {A : BilinForm R M} (hA : A.IsAlt) (u v : CliffordAlgebra Q) :
    deformedShiftMul Q (g + A) u v =
      bourbakiAltEquiv Q hA (deformedShiftMul Q g
        ((bourbakiAltEquiv Q hA).symm u) ((bourbakiAltEquiv Q hA).symm v)) := by
  have hAg := bourbakiMap.add_proof (bourbakiAltMap.alt_proof Q hA)
    (LinearMap.BilinForm.shiftQuad_def g Q)
  have hgA : LinearMap.BilinForm.shiftQuad g Q = Q + (g + A).toQuadraticMap := add_comm A g ▸ hAg
  rw [← deformedMul_eq_deformedShiftMul hgA, bourbakiAltEquiv_def, deformedShiftMul_def,
    bourbakiEquiv_deformedMul (bourbakiAltMap.alt_proof Q hA)
      (LinearMap.BilinForm.shiftQuad_def g Q) hAg,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, deformedMul_def, deformedMul_def,
    bourbakiEquiv_congr_bilin (add_comm g A) hgA hAg]

/-- Exterior-algebra background specialization of deformed left generator multiplication via
`bourbakiShiftEquiv 0 F`. -/
theorem deformedShiftMul_zero_exterior_ι_eq (F : BilinForm R M) (x : M)
    (u : ExteriorAlgebra R M) :
    deformedShiftMul (0 : QuadraticForm R M) F (ExteriorAlgebra.ι R x) u =
      bourbakiShiftEquiv (0 : QuadraticForm R M) F
        (CliffordAlgebra.ι (LinearMap.BilinForm.shiftQuad F 0) x *
          (bourbakiShiftEquiv (0 : QuadraticForm R M) F).symm u) :=
  deformedShiftMul_ι_eq_bourbakiShiftEquiv (0 : QuadraticForm R M) F x u

/-- Exterior-algebra contraction formula `deformedShiftMul 0 F (ExteriorAlgebra.ι R x) u =
ExteriorAlgebra.ι R x * u + contractBilin 0 F x u`. -/
theorem deformedShiftMul_zero_exterior_ι (F : BilinForm R M) (x : M)
    (u : ExteriorAlgebra R M) :
    deformedShiftMul (0 : QuadraticForm R M) F (ExteriorAlgebra.ι R x) u =
      ExteriorAlgebra.ι R x * u + contractBilin (0 : QuadraticForm R M) F x u :=
  deformedShiftMul_ι (0 : QuadraticForm R M) F x u

/-- Alternating-twist formula on `ExteriorAlgebra R M` for `F = g + A` with `hA : A.IsAlt`. -/
theorem deformedShiftMul_zero_add_isAlt_ι (g : BilinForm R M) {A : BilinForm R M}
    (hA : A.IsAlt) (x : M) (u : ExteriorAlgebra R M) :
    deformedShiftMul (0 : QuadraticForm R M) (g + A) (ExteriorAlgebra.ι R x) u =
      bourbakiAltEquiv (0 : QuadraticForm R M) hA
        (deformedShiftMul (0 : QuadraticForm R M) g (ExteriorAlgebra.ι R x)
          ((bourbakiAltEquiv (0 : QuadraticForm R M) hA).symm u)) := by
  have hι : (bourbakiAltEquiv (0 : QuadraticForm R M) hA).symm (ExteriorAlgebra.ι R x) =
      ExteriorAlgebra.ι R x := by
    rw [bourbakiAltEquiv_symm, bourbakiAltEquiv_apply]
    exact bourbakiAltMap_ι (0 : QuadraticForm R M) hA.neg x
  rw [deformedShiftMul_add_isAlt (0 : QuadraticForm R M) g hA, hι]

/-- Additive contraction expansion on `ExteriorAlgebra R M` for a sum `g + B` of bilinear forms. -/
theorem deformedShiftMul_zero_add_ι (g B : BilinForm R M) (x : M) (u : ExteriorAlgebra R M) :
    deformedShiftMul (0 : QuadraticForm R M) (g + B) (ExteriorAlgebra.ι R x) u =
      ExteriorAlgebra.ι R x * u + contractBilin (0 : QuadraticForm R M) g x u +
        contractBilin (0 : QuadraticForm R M) B x u := by
  rw [deformedShiftMul_zero_exterior_ι, contractBilin_apply_apply, contractBilin_apply_apply,
    contractBilin_apply_apply, LinearMap.add_apply, map_add, LinearMap.add_apply, add_assoc]

/-- Evaluating the alternating twist `λ̄_A(x ⋅_g λ̄_A⁻¹(u))` on `ExteriorAlgebra R M` yields
`x ∧ u + ī_x^g(u) + ī_x^A(u)`. -/
theorem bourbakiAltEquiv_deformedShiftMul_zero_ι (g : BilinForm R M) {A : BilinForm R M}
    (hA : A.IsAlt) (x : M) (u : ExteriorAlgebra R M) :
    bourbakiAltEquiv (0 : QuadraticForm R M) hA
        (deformedShiftMul (0 : QuadraticForm R M) g (ExteriorAlgebra.ι R x)
          ((bourbakiAltEquiv (0 : QuadraticForm R M) hA).symm u)) =
      ExteriorAlgebra.ι R x * u + contractBilin (0 : QuadraticForm R M) g x u +
        contractBilin (0 : QuadraticForm R M) A x u := by
  rw [← deformedShiftMul_zero_add_isAlt_ι g hA x u, deformedShiftMul_zero_add_ι]

/-! #### Deformed algebra carrier `DeformedClifford h` and `R`-algebra isomorphism -/

/-- Type copy of `CliffordAlgebra Q` equipped with the deformed `R`-algebra multiplication
`deformedMul h` induced from `CliffordAlgebra Q'` when `h : Q' = Q + F.toQuadraticMap`. -/
@[ext]
structure DeformedClifford {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) where
  /-- Wraps an element of `CliffordAlgebra Q` in `DeformedClifford h`. -/
  ofBase ::
  /-- Extracts the underlying element of `CliffordAlgebra Q`. -/
  toBase : CliffordAlgebra Q

namespace DeformedClifford

variable {Q Q' : QuadraticForm R M} {F : BilinForm R M} {h : Q' = Q + F.toQuadraticMap}

@[simp] theorem toBase_ofBase (u : CliffordAlgebra Q) : (ofBase (h := h) u).toBase = u := by rfl
@[simp] theorem ofBase_toBase (a : DeformedClifford h) : ofBase a.toBase = a := by rfl

/-- Zero element of `DeformedClifford h`. -/
instance instZero : Zero (DeformedClifford h) := ⟨⟨0⟩⟩
/-- Multiplicative identity of `DeformedClifford h`. -/
instance instOne : One (DeformedClifford h) := ⟨⟨1⟩⟩
/-- Addition on `DeformedClifford h` inherited from `CliffordAlgebra Q`. -/
instance instAdd : Add (DeformedClifford h) := ⟨fun a b ↦ ⟨a.toBase + b.toBase⟩⟩
/-- Negation on `DeformedClifford h` inherited from `CliffordAlgebra Q`. -/
instance instNeg : Neg (DeformedClifford h) := ⟨fun a ↦ ⟨-a.toBase⟩⟩
/-- Subtraction on `DeformedClifford h` inherited from `CliffordAlgebra Q`. -/
instance instSub : Sub (DeformedClifford h) := ⟨fun a b ↦ ⟨a.toBase - b.toBase⟩⟩
/-- Deformed multiplication on `DeformedClifford h` given by `deformedMul h`. -/
instance instMul : Mul (DeformedClifford h) := ⟨fun a b ↦ ⟨deformedMul h a.toBase b.toBase⟩⟩
/-- Scalar multiplication on `DeformedClifford h` inherited from `CliffordAlgebra Q`. -/
instance instSMul {S : Type*} [SMul S (CliffordAlgebra Q)] : SMul S (DeformedClifford h) :=
  ⟨fun s a ↦ ⟨s • a.toBase⟩⟩
/-- Natural-number cast on `DeformedClifford h`. -/
instance instNatCast : NatCast (DeformedClifford h) := ⟨fun n ↦ ⟨n⟩⟩
/-- Integer cast on `DeformedClifford h`. -/
instance instIntCast : IntCast (DeformedClifford h) := ⟨fun z ↦ ⟨z⟩⟩
/-- Natural-number power on `DeformedClifford h` transported along `bourbakiEquiv h`. -/
instance instPowNat : Pow (DeformedClifford h) ℕ :=
  ⟨fun a n ↦ ⟨bourbakiEquiv h (((bourbakiEquiv h).symm a.toBase) ^ n)⟩⟩

@[simp, grind =] theorem toBase_zero : (0 : DeformedClifford h).toBase = 0 := by rfl
@[simp, grind =] theorem toBase_one : (1 : DeformedClifford h).toBase = 1 := by rfl
@[simp, grind =]
theorem toBase_add (a b : DeformedClifford h) : (a + b).toBase = a.toBase + b.toBase := by rfl
@[simp, grind =] theorem toBase_neg (a : DeformedClifford h) : (-a).toBase = -a.toBase := by rfl
@[simp, grind =]
theorem toBase_sub (a b : DeformedClifford h) : (a - b).toBase = a.toBase - b.toBase := by rfl
@[simp, grind =]
theorem toBase_mul (a b : DeformedClifford h) :
    (a * b).toBase = deformedMul h a.toBase b.toBase := by rfl
@[simp, grind =]
theorem toBase_smul {S : Type*} [SMul S (CliffordAlgebra Q)] (s : S) (a : DeformedClifford h) :
    (s • a).toBase = s • a.toBase := by rfl
@[simp, grind =] theorem toBase_natCast (n : ℕ) : (n : DeformedClifford h).toBase = n := by rfl
@[simp, grind =] theorem toBase_intCast (z : ℤ) : (z : DeformedClifford h).toBase = z := by rfl
@[simp, grind =]
theorem toBase_pow (a : DeformedClifford h) (n : ℕ) :
    (a ^ n).toBase = bourbakiEquiv h (((bourbakiEquiv h).symm a.toBase) ^ n) := by rfl

/-- `Ring` structure on `DeformedClifford h` whose multiplication is `deformedMul h`. -/
instance instRing : Ring (DeformedClifford h) := by
  refine Function.Injective.ring (fun a : DeformedClifford h ↦ (bourbakiEquiv h).symm a.toBase)
    (fun _ _ hab ↦ DeformedClifford.ext ((bourbakiEquiv h).symm.injective hab)) (by simp)
    (by rw [toBase_one, bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h), bourbakiMap_one])
    (fun _ _ ↦ by rw [toBase_add, map_add])
    (fun a b ↦ by rw [toBase_mul, deformedMul_def, LinearEquiv.symm_apply_apply])
    (fun _ ↦ by rw [toBase_neg, map_neg]) (fun _ _ ↦ by rw [toBase_sub, map_sub])
    (fun _ _ ↦ by rw [toBase_smul, map_nsmul]) (fun _ _ ↦ by rw [toBase_smul, map_zsmul])
    (fun a n ↦ by rw [toBase_pow, LinearEquiv.symm_apply_apply]) (fun n ↦ ?_) (fun z ↦ ?_)
  · rw [toBase_natCast, ← nsmul_one n, map_nsmul,
      bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h), bourbakiMap_one, nsmul_one]
  · rw [toBase_intCast, ← zsmul_one z, map_zsmul,
      bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h), bourbakiMap_one, zsmul_one]

/-- `R`-module structure on `DeformedClifford h` matching `CliffordAlgebra Q`. -/
instance instModule : Module R (DeformedClifford h) where
  one_smul a := by ext; simp
  mul_smul r s a := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r a b := by ext; simp [smul_add]
  add_smul r s a := by ext; simp [add_smul]
  zero_smul a := by ext; simp

/-- `R`-algebra structure on `DeformedClifford h` with multiplication `deformedMul h`. -/
instance instAlgebra : Algebra R (DeformedClifford h) :=
  Algebra.ofModule (fun r a b ↦ by ext; simp [smul_deformedMul])
    (fun r a b ↦ by ext; simp [deformedMul_smul])

@[simp, grind =]
theorem toBase_algebraMap (r : R) :
    (algebraMap R (DeformedClifford h) r).toBase = algebraMap R (CliffordAlgebra Q) r := by
  rw [Algebra.algebraMap_eq_smul_one, toBase_smul, toBase_one, ← Algebra.algebraMap_eq_smul_one]

/-- Underlying `R`-linear equivalence `DeformedClifford h ≃ₗ[R] CliffordAlgebra Q`. -/
def toBaseLinearEquiv (h : Q' = Q + F.toQuadraticMap) :
    DeformedClifford h ≃ₗ[R] CliffordAlgebra Q where
  toFun := toBase
  invFun := ofBase
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem toBaseLinearEquiv_apply (a : DeformedClifford h) :
    toBaseLinearEquiv h a = a.toBase := by rfl

@[simp, grind =]
theorem toBaseLinearEquiv_symm_apply (u : CliffordAlgebra Q) :
    (toBaseLinearEquiv h).symm u = ofBase u := by rfl

/-- Canonical `R`-linear generator map `M →ₗ[R] DeformedClifford h` sending `x` to
`ofBase (CliffordAlgebra.ι Q x)`. -/
def ι (h : Q' = Q + F.toQuadraticMap) : M →ₗ[R] DeformedClifford h :=
  (toBaseLinearEquiv h).symm.toLinearMap ∘ₗ CliffordAlgebra.ι Q

@[simp, grind =]
theorem toBase_ι (x : M) : (DeformedClifford.ι h x).toBase = CliffordAlgebra.ι Q x := by rfl

@[simp, grind =]
theorem ι_sq_scalar (x : M) :
    DeformedClifford.ι h x * DeformedClifford.ι h x =
      algebraMap R (DeformedClifford h) (Q' x) := by ext; simp

end DeformedClifford

/-- Explicit `R`-algebra isomorphism `DeformedClifford h ≃ₐ[R] CliffordAlgebra Q'` induced by
`(bourbakiEquiv h).symm` on `toBase`, realizing `CliffordAlgebra Q'` as the deformed product
`deformedMul h` on `CliffordAlgebra Q`. -/
def deformedCliffordAlgEquiv {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) : DeformedClifford h ≃ₐ[R] CliffordAlgebra Q' where
  toFun a := (bourbakiEquiv h).symm a.toBase
  invFun w := DeformedClifford.ofBase (bourbakiEquiv h w)
  left_inv a := DeformedClifford.ext (LinearEquiv.apply_symm_apply (bourbakiEquiv h) a.toBase)
  right_inv w := LinearEquiv.symm_apply_apply (bourbakiEquiv h) w
  map_mul' a b := by
    rw [DeformedClifford.toBase_mul, deformedMul_def, LinearEquiv.symm_apply_apply]
  map_add' a b := by rw [DeformedClifford.toBase_add, map_add]
  commutes' r := by
    rw [DeformedClifford.toBase_algebraMap,
      bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h), bourbakiMap_algebraMap]

@[simp, grind =]
theorem deformedCliffordAlgEquiv_apply {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (a : DeformedClifford h) :
    deformedCliffordAlgEquiv h a = (bourbakiEquiv h).symm a.toBase := by rfl

@[simp, grind =]
theorem deformedCliffordAlgEquiv_symm_apply {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (w : CliffordAlgebra Q') :
    (deformedCliffordAlgEquiv h).symm w = DeformedClifford.ofBase (bourbakiEquiv h w) := by rfl

/-- `deformedCliffordAlgEquiv h` maps the deformed generator `DeformedClifford.ι h x` to
`CliffordAlgebra.ι Q' x`. -/
@[grind =]
theorem deformedCliffordAlgEquiv_ι {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) :
    deformedCliffordAlgEquiv h (DeformedClifford.ι h x) = CliffordAlgebra.ι Q' x := by
  rw [deformedCliffordAlgEquiv_apply, DeformedClifford.toBase_ι,
    bourbakiEquiv_symm_apply h (bourbakiMap.symm_proof h), bourbakiMap_ι]

end CommRing
end CliffordAlgebra
end DeformedProduct
end Papers.arxiv_2103_09767
