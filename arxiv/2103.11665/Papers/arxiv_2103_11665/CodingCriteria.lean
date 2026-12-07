module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ziteng Huang, Weijun Fang, Fang-Wei Fu, "New constructions of MDS self-dual and self-orthogonal
codes via GRS codes", arXiv:2103.11665 (v2), https://arxiv.org/abs/2103.11665. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
public import Papers.arxiv_2103_11665.SquareField

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.InformationTheory.Coding.Duality

/-!
# Coding-Theoretic Criteria and Coset Finsets

This module develops the foundational coding-theoretic definitions, GRS/extended-GRS criteria,
and multiplicative coset API inside `namespace Papers.arxiv_2103_11665`, building on canonical
`TauCeti` and `PaperLib` coding-theory declarations.

## Main declarations

* `Papers.arxiv_2103_11665.IsAlmostSelfDual`,
  `Papers.arxiv_2103_11665.isAlmostSelfDual_iff`,
  `Papers.arxiv_2103_11665.isAlmostSelfDual_of_isSelfOrthogonal_of_card_eq`,
  `Papers.arxiv_2103_11665.isAlmostSelfDual_reindex_iff`: Euclidean almost self-dual linear
  codes (`C ≤ Cᗮ` and `dim(Cᗮ) = dim(C) + 1`).
* `Papers.arxiv_2103_11665.grsCode_isMDS`,
  `Papers.arxiv_2103_11665.euclideanDual_grsCode_isMDS`,
  `Papers.arxiv_2103_11665.extendedGRSCode_isMDS`,
  `Papers.arxiv_2103_11665.euclideanDual_extendedGRSCode_isMDS`: MDS property of GRS and
  extended GRS codes and their Euclidean duals.
* `Papers.arxiv_2103_11665.eval_nodal_subgroup_eq`,
  `Papers.arxiv_2103_11665.nodalDeriv_subgroup_eq`,
  `Papers.arxiv_2103_11665.exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq`,
  `Papers.arxiv_2103_11665.exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv`,
  `Papers.arxiv_2103_11665.exists_grsCode_isSelfOrthogonal_of_poly`,
  `Papers.arxiv_2103_11665.exists_extendedGRSCode_isSelfOrthogonal_of_poly`,
  `Papers.arxiv_2103_11665.exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv`: nodal-derivative
  and quadratic-character criteria for MDS self-dual and self-orthogonal codes, together with
  Finset specializations.
* `Papers.arxiv_2103_11665.cosetFinset`: finite-set representation of multiplicative subgroup
  cosets `c H ⊆ F` and their nodal and quadratic-character identities.

## Source correspondence

* `New-constr-of-MDS-self-dual.tex` (`arXiv:2103.11665v2`):
  * Sec. 1 (p. 2): definition of Euclidean almost self-dual code (`IsAlmostSelfDual`).
  * Sec. 2 (p. 3): MDS property of GRS and extended GRS codes and their duals; Lemma 1(i)–(ii)
    (`eval_nodal_subgroup_eq`, `nodalDeriv_subgroup_eq`); Lemma 2
    (`exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq`,
    `exists_isMDS_isSelfDual_of_finset_even_quadraticChar_eq`); Lemma 3
    (`exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv`); Lemma 4
    (`exists_grsCode_isSelfOrthogonal_of_poly`, `exists_isMDS_isSelfOrthogonal_of_finset_const`,
    `exists_isMDS_isSelfOrthogonal_of_finset_mul_self`); Lemma 5
    (`exists_extendedGRSCode_isSelfOrthogonal_of_poly`,
    `exists_isMDS_isAlmostSelfDual_of_finset_even`); Corollary 1
    (`exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv`,
    `exists_isMDS_isSelfDual_of_finset_quadraticChar_nodalDeriv`).

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti Polynomial

namespace Papers.arxiv_2103_11665

/-! ### 1. Euclidean Almost Self-Dual Codes -/

section AlmostSelfDual

variable {F ι : Type*} [Field F] [Fintype ι]

/-- A linear code `C : LinearCode F ι` is Euclidean almost self-dual if it is Euclidean
self-orthogonal (`C ≤ Cᗮ`) and `dim(Cᗮ) = dim(C) + 1`. -/
def IsAlmostSelfDual (C : LinearCode F ι) : Prop :=
  C.IsSelfOrthogonal ∧
    Module.finrank F (Submodule.euclideanDual C) = Module.finrank F C + 1

/-- Explicit definition of `IsAlmostSelfDual`. -/
theorem isAlmostSelfDual_def (C : LinearCode F ι) :
    IsAlmostSelfDual C =
      (C.IsSelfOrthogonal ∧
        Module.finrank F (Submodule.euclideanDual C) = Module.finrank F C + 1) := (rfl)

/-- Characterization of `IsAlmostSelfDual`. -/
@[simp, grind =]
theorem isAlmostSelfDual_iff (C : LinearCode F ι) :
    IsAlmostSelfDual C ↔
      C.IsSelfOrthogonal ∧
        Module.finrank F (Submodule.euclideanDual C) = Module.finrank F C + 1 := Iff.rfl

/-- A `[2 * k + 1, k]` Euclidean self-orthogonal code is Euclidean almost self-dual. -/
theorem isAlmostSelfDual_of_isSelfOrthogonal_of_card_eq {C : LinearCode F ι} {k : ℕ}
    (hSO : C.IsSelfOrthogonal) (hcard : Fintype.card ι = 2 * k + 1)
    (hdim : Module.finrank F C = k) :
    IsAlmostSelfDual C := by
  refine ⟨hSO, ?_⟩
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  omega

/-- Reindexing coordinates preserves `IsSelfOrthogonal`. -/
theorem isSelfOrthogonal_reindex_iff {κ : Type*} [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    (reindex C e).IsSelfOrthogonal ↔ C.IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le, Submodule.isSelfOrthogonal_iff_le,
    euclideanDual_reindex, reindex_def, reindex_def,
    Submodule.map_le_map_iff_of_injective (LinearEquiv.funCongrLeft F F e).injective]

/-- Reindexing coordinates preserves `IsAlmostSelfDual`. -/
theorem isAlmostSelfDual_reindex_iff {κ : Type*} [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    IsAlmostSelfDual (reindex C e) ↔ IsAlmostSelfDual C := by
  rw [isAlmostSelfDual_iff, isAlmostSelfDual_iff, isSelfOrthogonal_reindex_iff,
    euclideanDual_reindex, finrank_reindex, finrank_reindex]

end AlmostSelfDual

/-! ### 2. MDS, Nodal-Derivative, and Quadratic-Character Coding Criteria -/

section CodingTheoryRecalls

variable {F ι : Type*} [Field F] [DecidableEq F]

/-- Generalized Reed–Solomon codes are MDS when `1 ≤ k ≤ Fintype.card ι` and `α` is
injective. -/
theorem grsCode_isMDS [Fintype ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsMDS (grsCode α v k) :=
  TauCeti.isMDS_grsCode hα v hk1 hk

/-- The Euclidean dual of a GRS code is MDS when `1 ≤ k < Fintype.card ι` and `α` is
injective. -/
theorem euclideanDual_grsCode_isMDS [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) :
    IsMDS (Submodule.euclideanDual (grsCode α v k)) := by
  have hMDS : IsMDS (grsCode α v k) := TauCeti.isMDS_grsCode hα v hk1 hk.le
  have htop : grsCode α v k ≠ ⊤ := by
    intro h
    have hdim := TauCeti.finrank_grsCode hα v hk.le
    rw [h, finrank_top, Module.finrank_pi] at hdim
    omega
  exact hMDS.euclideanDual htop

/-- Extended generalized Reed–Solomon codes are MDS when `1 ≤ k ≤ Fintype.card ι + 1` and `α`
is injective. -/
theorem extendedGRSCode_isMDS [Fintype ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    IsMDS (extendedGRSCode α v k) :=
  TauCeti.isMDS_extendedGRSCode hα v hk1 hk

/-- The Euclidean dual of an extended GRS code is MDS when `1 ≤ k ≤ Fintype.card ι` and `α` is
injective. -/
theorem euclideanDual_extendedGRSCode_isMDS [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) :
    IsMDS (Submodule.euclideanDual (extendedGRSCode α v k)) := by
  have hle : k ≤ Fintype.card ι + 1 := hk.trans (Nat.le_succ _)
  have hMDS : IsMDS (extendedGRSCode α v k) := TauCeti.isMDS_extendedGRSCode hα v hk1 hle
  have htop : extendedGRSCode α v k ≠ ⊤ := by
    intro h
    have hdim := TauCeti.finrank_extendedGRSCode hα v hle
    rw [h, finrank_top, Module.finrank_pi, Fintype.card_option] at hdim
    omega
  exact hMDS.euclideanDual htop

/-- Evaluation of the nodal polynomial of a finite multiplicative subgroup `A ≤ Fˣ` at any
nonzero field element `a : Fˣ` equals `(a : F) ^ Fintype.card A - 1`. -/
theorem eval_nodal_subgroup_eq (A : Subgroup Fˣ) [Fintype A] (a : Fˣ) :
    (Lagrange.nodal ((A : Set Fˣ).toFinset.image Units.val) id).eval (a : F) =
      (a : F) ^ Fintype.card A - 1 :=
  TauCeti.eval_nodal_subgroup A (a : F)

/-- Nodal derivative of a finite multiplicative subgroup `A ≤ Fˣ` at any element `a ∈ A` equals
`(Fintype.card A : F) * (a : F)⁻¹`. -/
theorem nodalDeriv_subgroup_eq (A : Subgroup Fˣ) [Fintype A] {a : Fˣ} (ha : a ∈ A) :
    nodalDeriv ((A : Set Fˣ).toFinset.image Units.val) (a : F) =
      (Fintype.card A : F) * (a : F)⁻¹ :=
  TauCeti.nodalDeriv_subgroup A ha

variable [Fintype F]

/-- Self-dual GRS code criterion from constant quadratic character of nodal derivatives on an
even-sized injective evaluation locus. -/
theorem exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq
    [Fintype ι] [Nonempty ι] {α : ι → F} (hα : Function.Injective α)
    (heven : Even (Fintype.card ι))
    (hconst : ∃ c : ℤ, ∀ i : ι,
      quadraticChar F (nodalDeriv (Finset.image α Finset.univ) (α i)) = c) :
    ∃ (lam : Fˣ) (v : ι → Fˣ),
      (∀ i : ι, (v i : F) ^ 2 =
        (lam : F) * (nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹) ∧
      (grsCode α v (Fintype.card ι / 2)).IsSelfDual ∧
      IsMDS (grsCode α v (Fintype.card ι / 2)) :=
  TauCeti.exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq hα heven hconst

/-- Finset-indexed MDS self-dual GRS code criterion from constant quadratic character of nodal
derivatives on a nonempty even-sized subset of `F`. -/
theorem exists_isMDS_isSelfDual_of_finset_even_quadraticChar_eq
    {A : Finset F} (hne : A.Nonempty) (heven : Even A.card)
    (hconst : ∃ c : ℤ, ∀ a ∈ A, quadraticChar F (nodalDeriv A a) = c) :
    ∃ C : LinearCode F (Fin A.card), IsMDS C ∧ C.IsSelfDual :=
  TauCeti.exists_isMDS_isSelfDual_of_finset_even_quadraticChar_eq hne heven hconst

/-- Self-dual extended GRS code criterion on an odd-sized injective evaluation locus satisfying
`quadraticChar F (-nodalDeriv _ (α i)) = 1`. -/
theorem exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv
    [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (hodd : Odd (Fintype.card ι))
    (hsq : ∀ i : ι,
      quadraticChar F (-nodalDeriv (Finset.image α Finset.univ) (α i)) = 1) :
    ∃ v : ι → Fˣ,
      (∀ i : ι, (v i : F) ^ 2 =
        -(nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹) ∧
      (extendedGRSCode α v ((Fintype.card ι + 1) / 2)).IsSelfDual ∧
      IsMDS (extendedGRSCode α v ((Fintype.card ι + 1) / 2)) :=
  TauCeti.exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv hα hodd hsq

/-- Self-orthogonal GRS code criterion using a nonzero polynomial `ω : F[X]` of degree at most
`Fintype.card ι - 2 * k`. -/
theorem exists_grsCode_isSelfOrthogonal_of_poly
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι / 2)
    {ω : F[X]} (hω0 : ω ≠ 0) (hωdeg : ω.natDegree ≤ Fintype.card ι - 2 * k)
    (hsq : ∀ i : ι,
      quadraticChar F (ω.eval (α i) * nodalDeriv (Finset.image α Finset.univ) (α i)) = 1) :
    ∃ v : ι → Fˣ,
      (∀ i : ι, (v i : F) ^ 2 =
        ω.eval (α i) * (nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹) ∧
      (grsCode α v k).IsSelfOrthogonal ∧
      IsMDS (grsCode α v k) ∧
      Module.finrank F (grsCode α v k) = k :=
  TauCeti.exists_grsCode_isSelfOrthogonal_of_poly hα hk1 hk hω0 hωdeg hsq

/-- Self-orthogonal extended GRS code criterion using a polynomial `ω : F[X]` of degree at most
`Fintype.card ι + 1 - 2 * k` with leading-position coefficient `-1`. -/
theorem exists_extendedGRSCode_isSelfOrthogonal_of_poly
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ (Fintype.card ι + 1) / 2)
    {ω : F[X]} (hωdeg : ω.natDegree ≤ Fintype.card ι + 1 - 2 * k)
    (hωlead : ω.coeff (Fintype.card ι + 1 - 2 * k) = -1)
    (hsq : ∀ i : ι,
      quadraticChar F (ω.eval (α i) * nodalDeriv (Finset.image α Finset.univ) (α i)) = 1) :
    ∃ v : ι → Fˣ,
      (∀ i : ι, (v i : F) ^ 2 =
        ω.eval (α i) * (nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹) ∧
      (extendedGRSCode α v k).IsSelfOrthogonal ∧
      IsMDS (extendedGRSCode α v k) ∧
      Module.finrank F (extendedGRSCode α v k) = k :=
  TauCeti.exists_extendedGRSCode_isSelfOrthogonal_of_poly hα hk1 hk hωdeg hωlead hsq

/-- Translation-infinity self-dual MDS criterion of length `Fintype.card ι + 2` from an
even-sized locus in `Fˣ` satisfying `quadraticChar F (-α i * nodalDeriv _ (α i)) = 1` and
`quadraticChar F (-(∏ i, α i)) = 1`. -/
theorem exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv
    [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (hle : Fintype.card ι ≤ Fintype.card F - 1) (heven : Even (Fintype.card ι))
    (h1 : ∀ i : ι,
      quadraticChar F (-α i * nodalDeriv (Finset.image α Finset.univ) (α i)) = 1)
    (h2 : quadraticChar F (-(∏ i : ι, α i)) = 1) :
    ∃ C : LinearCode F (Fin (Fintype.card ι + 2)), IsMDS C ∧ C.IsSelfDual :=
  TauCeti.exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv hα hle heven h1 h2

/-- Finset-indexed translation-infinity self-dual MDS criterion of length `A.card + 2`. -/
theorem exists_isMDS_isSelfDual_of_finset_quadraticChar_nodalDeriv
    {A : Finset F} (hle : A.card ≤ Fintype.card F - 1) (heven : Even A.card)
    (h1 : ∀ a ∈ A, quadraticChar F (-a * nodalDeriv A a) = 1)
    (h2 : quadraticChar F (-(∏ a ∈ A, a)) = 1) :
    ∃ C : LinearCode F (Fin (A.card + 2)), IsMDS C ∧ C.IsSelfDual :=
  TauCeti.exists_isMDS_isSelfDual_of_finset_quadraticChar_nodalDeriv hle heven h1 h2

omit [Fintype F] in
private lemma isMDS_isSelfOrthogonal_finrank_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {k : ℕ} (hMDS : IsMDS C) (hSO : C.IsSelfOrthogonal)
    (hdim : Module.finrank F C = k) (e : κ ≃ ι) :
    IsMDS (reindex C e) ∧ (reindex C e).IsSelfOrthogonal ∧
      Module.finrank F (reindex C e) = k :=
  ⟨(isMDS_reindex_iff C e).mpr hMDS, (isSelfOrthogonal_reindex_iff C e).mpr hSO,
    by rw [finrank_reindex, hdim]⟩

/-- Constant-polynomial self-orthogonal GRS criterion: if `A : Finset F`, `1 ≤ k ≤ A.card / 2`,
and `c ≠ 0` satisfies `quadraticChar F (c * nodalDeriv A a) = 1` for all `a ∈ A`, then there
exists an `[A.card, k]`-MDS Euclidean self-orthogonal code over `F`. -/
theorem exists_isMDS_isSelfOrthogonal_of_finset_const {A : Finset F} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ A.card / 2) {c : F} (hc0 : c ≠ 0)
    (hsq : ∀ a ∈ A, quadraticChar F (c * nodalDeriv A a) = 1) :
    ∃ C : LinearCode F (Fin A.card),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank F C = k := by
  classical
  have hkA : k ≤ Fintype.card A / 2 := by simpa [Fintype.card_coe] using hk
  have himg : Finset.image (Subtype.val : A → F) Finset.univ = A := by ext x; simp
  have hω0 : (Polynomial.C c : F[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hc0
  have hωdeg : (Polynomial.C c : F[X]).natDegree ≤ Fintype.card A - 2 * k := by simp
  have hsqA : ∀ i : A, quadraticChar F ((Polynomial.C c).eval i.1 *
      nodalDeriv (Finset.image (Subtype.val : A → F) Finset.univ) i.1) = 1 := by
    intro i
    rw [himg, Polynomial.eval_C]
    exact hsq i.1 i.2
  obtain ⟨v, _, hSO, hMDS, hdim⟩ :=
    exists_grsCode_isSelfOrthogonal_of_poly Subtype.coe_injective hk1 hkA hω0 hωdeg hsqA
  have hcard : Fintype.card A = A.card := Fintype.card_coe A
  exact ⟨reindex (grsCode (Subtype.val : A → F) v k) (Fintype.equivFinOfCardEq hcard).symm,
    isMDS_isSelfOrthogonal_finrank_reindex hMDS hSO hdim _⟩

/-- Linear-monomial self-orthogonal GRS criterion: if `A : Finset F`, `1 ≤ k`, `2 * k + 1 ≤ A.card`,
and `quadraticChar F (a * nodalDeriv A a) = 1` for all `a ∈ A`, then there exists an
`[A.card, k]`-MDS Euclidean self-orthogonal code over `F`. -/
theorem exists_isMDS_isSelfOrthogonal_of_finset_mul_self {A : Finset F} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 2 * k + 1 ≤ A.card)
    (hsq : ∀ a ∈ A, quadraticChar F (a * nodalDeriv A a) = 1) :
    ∃ C : LinearCode F (Fin A.card),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank F C = k := by
  classical
  have hkA : k ≤ Fintype.card A / 2 := by
    rw [Fintype.card_coe]
    omega
  have himg : Finset.image (Subtype.val : A → F) Finset.univ = A := by ext x; simp
  have hω0 : (Polynomial.X : F[X]) ≠ 0 := Polynomial.X_ne_zero
  have hωdeg : (Polynomial.X : F[X]).natDegree ≤ Fintype.card A - 2 * k := by
    rw [Polynomial.natDegree_X, Fintype.card_coe]
    omega
  have hsqA : ∀ i : A, quadraticChar F ((Polynomial.X : F[X]).eval i.1 *
      nodalDeriv (Finset.image (Subtype.val : A → F) Finset.univ) i.1) = 1 := by
    intro i
    rw [himg, Polynomial.eval_X]
    exact hsq i.1 i.2
  obtain ⟨v, _, hSO, hMDS, hdim⟩ :=
    exists_grsCode_isSelfOrthogonal_of_poly Subtype.coe_injective hk1 hkA hω0 hωdeg hsqA
  have hcard : Fintype.card A = A.card := Fintype.card_coe A
  exact ⟨reindex (grsCode (Subtype.val : A → F) v k) (Fintype.equivFinOfCardEq hcard).symm,
    isMDS_isSelfOrthogonal_finrank_reindex hMDS hSO hdim _⟩

/-- Finset almost self-dual extended GRS criterion: if `A : Finset F` is nonempty of even
cardinality and satisfies `quadraticChar F (-a * nodalDeriv A a) = 1` for all `a ∈ A`, then there
exists an MDS Euclidean almost self-dual code of length `A.card + 1` over `F`. -/
theorem exists_isMDS_isAlmostSelfDual_of_finset_even {A : Finset F}
    (hne : A.Nonempty) (heven : Even A.card)
    (hsq : ∀ a ∈ A, quadraticChar F (-a * nodalDeriv A a) = 1) :
    ∃ C : LinearCode F (Fin (A.card + 1)), IsMDS C ∧ IsAlmostSelfDual C := by
  classical
  have hpos : 0 < A.card := Finset.Nonempty.card_pos hne
  have hk1 : 1 ≤ A.card / 2 := by
    rcases heven with ⟨m, hm⟩
    omega
  have hk_le : A.card / 2 ≤ (Fintype.card A + 1) / 2 := by
    rw [Fintype.card_coe]
    exact Nat.div_le_div_right (Nat.le_succ _)
  have hsub : Fintype.card A + 1 - 2 * (A.card / 2) = 1 := by
    rw [Fintype.card_coe]
    rcases heven with ⟨m, hm⟩
    omega
  have hωdeg : (-Polynomial.X : F[X]).natDegree ≤ Fintype.card A + 1 - 2 * (A.card / 2) := by
    rw [hsub, Polynomial.natDegree_neg, Polynomial.natDegree_X]
  have hωlead : (-Polynomial.X : F[X]).coeff (Fintype.card A + 1 - 2 * (A.card / 2)) = -1 := by
    rw [hsub, Polynomial.coeff_neg, Polynomial.coeff_X_one]
  have himg : Finset.image (Subtype.val : A → F) Finset.univ = A := by ext x; simp
  have hsqA : ∀ i : A, quadraticChar F ((-Polynomial.X : F[X]).eval i.1 *
      nodalDeriv (Finset.image (Subtype.val : A → F) Finset.univ) i.1) = 1 := by
    intro i
    rw [himg, Polynomial.eval_neg, Polynomial.eval_X]
    exact hsq i.1 i.2
  obtain ⟨v, _, hSO, hMDS, hdim⟩ :=
    exists_extendedGRSCode_isSelfOrthogonal_of_poly Subtype.coe_injective hk1 hk_le hωdeg
      hωlead hsqA
  have hcard_opt : Fintype.card (Option A) = 2 * (A.card / 2) + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    rcases heven with ⟨m, hm⟩
    omega
  have hASD : IsAlmostSelfDual (extendedGRSCode (Subtype.val : A → F) v (A.card / 2)) :=
    isAlmostSelfDual_of_isSelfOrthogonal_of_card_eq hSO hcard_opt hdim
  have hcard_eq : Fintype.card (Option A) = A.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  let e := (Fintype.equivFinOfCardEq hcard_eq).symm
  exact ⟨reindex (extendedGRSCode (Subtype.val : A → F) v (A.card / 2)) e,
    (isMDS_reindex_iff _ e).mpr hMDS, (isAlmostSelfDual_reindex_iff _ e).mpr hASD⟩

end CodingTheoryRecalls

/-! ### 3. Multiplicative Coset Finsets and Subgroup Power Identities -/

section CosetFinset

variable {F : Type*} [Field F] [DecidableEq F]

/-- The finite subset `c H ⊆ F` obtained by translating a finite multiplicative subgroup
`H ≤ Fˣ` by `c : Fˣ` and coercing to `F`. -/
def cosetFinset (H : Subgroup Fˣ) [Fintype H] (c : Fˣ) : Finset F :=
  (H : Set Fˣ).toFinset.image fun u : Fˣ ↦ (c : F) * (u : F)

/-- Defining formula for `cosetFinset`. -/
theorem cosetFinset_def (H : Subgroup Fˣ) [Fintype H] (c : Fˣ) :
    cosetFinset H c = (H : Set Fˣ).toFinset.image fun u : Fˣ ↦ (c : F) * (u : F) := (rfl)

@[simp]
theorem mem_cosetFinset {H : Subgroup Fˣ} [Fintype H] {c : Fˣ} {x : F} :
    x ∈ cosetFinset H c ↔ ∃ u ∈ H, (c : F) * (u : F) = x := by
  simp [cosetFinset_def]

/-- Every element of `cosetFinset H c` is nonzero in `F`. -/
theorem ne_zero_of_mem_cosetFinset {H : Subgroup Fˣ} [Fintype H] {c : Fˣ} {x : F}
    (hx : x ∈ cosetFinset H c) : x ≠ 0 := by
  obtain ⟨u, _, rfl⟩ := mem_cosetFinset.mp hx
  exact mul_ne_zero c.ne_zero u.ne_zero

/-- The cardinality of `cosetFinset H c` is `Fintype.card H`. -/
@[simp]
theorem card_cosetFinset (H : Subgroup Fˣ) [Fintype H] (c : Fˣ) :
    (cosetFinset H c).card = Fintype.card H := by
  rw [cosetFinset_def, Finset.card_image_of_injective _ (fun x y hxy ↦
    Units.val_injective ((mul_right_injective₀ c.ne_zero) hxy)), Set.toFinset_card]
  rfl

/-- Evaluating the nodal polynomial of `cosetFinset H c` at `x : F` gives
`x ^ Fintype.card H - (c : F) ^ Fintype.card H`. -/
theorem eval_nodal_cosetFinset (H : Subgroup Fˣ) [Fintype H] (c : Fˣ) (x : F) :
    (Lagrange.nodal (cosetFinset H c) id).eval x =
      x ^ Fintype.card H - (c : F) ^ Fintype.card H :=
  eval_nodal_coset H c x

/-- Every element `x ∈ cosetFinset H c` satisfies
`x ^ Fintype.card H = (c : F) ^ Fintype.card H`. -/
theorem pow_card_eq_of_mem_cosetFinset {H : Subgroup Fˣ} [Fintype H] {c : Fˣ} {x : F}
    (hx : x ∈ cosetFinset H c) :
    x ^ Fintype.card H = (c : F) ^ Fintype.card H := by
  have hev : (Lagrange.nodal (cosetFinset H c) id).eval x = 0 := by
    rw [Lagrange.eval_nodal]
    exact Finset.prod_eq_zero hx (sub_self x)
  rw [eval_nodal_cosetFinset] at hev
  exact sub_eq_zero.mp hev

/-- Two cosets `cosetFinset H c₁` and `cosetFinset H c₂` are disjoint whenever
`(c₁ : F) ^ Fintype.card H ≠ (c₂ : F) ^ Fintype.card H`. -/
theorem disjoint_cosetFinset_of_pow_card_ne {H : Subgroup Fˣ} [Fintype H] {c₁ c₂ : Fˣ}
    (hne : (c₁ : F) ^ Fintype.card H ≠ (c₂ : F) ^ Fintype.card H) :
    Disjoint (cosetFinset H c₁) (cosetFinset H c₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rw [← pow_card_eq_of_mem_cosetFinset hx₁, pow_card_eq_of_mem_cosetFinset hx₂]

/-- For any `x ∈ cosetFinset H c`,
`nodalDeriv (cosetFinset H c) x = (Fintype.card H : F) * (c : F) ^ Fintype.card H * x⁻¹`. -/
theorem nodalDeriv_cosetFinset {H : Subgroup Fˣ} [Fintype H] {c : Fˣ} {x : F}
    (hx : x ∈ cosetFinset H c) :
    nodalDeriv (cosetFinset H c) x =
      (Fintype.card H : F) * (c : F) ^ Fintype.card H * x⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := mem_cosetFinset.mp hx
  exact nodalDeriv_coset H c hu

/-- If `g ^ N = 1` in a group and `u ∈ Subgroup.zpowers g`, then `u ^ N = 1`. -/
theorem pow_eq_one_of_mem_zpowers {G : Type*} [Group G] {g u : G} {N : ℕ}
    (hg : g ^ N = 1) (hu : u ∈ Subgroup.zpowers g) : u ^ N = 1 := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]

variable [Fintype F]

/-- If `quadraticChar F (g : F) = 1` and `u ∈ Subgroup.zpowers g`, then
`quadraticChar F (u : F) = 1`. -/
theorem quadraticChar_eq_one_of_mem_zpowers {g u : Fˣ}
    (hg : quadraticChar F (g : F) = 1) (hu : u ∈ Subgroup.zpowers g) :
    quadraticChar F (u : F) = 1 := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  cases z with
  | ofNat n =>
    simp [Units.val_pow_eq_pow_val, map_pow, hg]
  | negSucc n =>
    have hval : ((g ^ Int.negSucc n : Fˣ) : F) = ((g : F) ^ (n + 1))⁻¹ := by
      rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rw [hval, quadraticChar_inv, map_pow, hg, one_pow]

/-- If `quadraticChar F (g : F) = 1` and `x ∈ cosetFinset (Subgroup.zpowers g) c`, then
`quadraticChar F x = quadraticChar F (c : F)`. -/
theorem quadraticChar_of_mem_cosetFinset_zpowers {g c : Fˣ}
    [Fintype (Subgroup.zpowers g)]
    (hg : quadraticChar F (g : F) = 1)
    {x : F} (hx : x ∈ cosetFinset (Subgroup.zpowers g) c) :
    quadraticChar F x = quadraticChar F (c : F) := by
  obtain ⟨u, hu, rfl⟩ := mem_cosetFinset.mp hx
  rw [map_mul, quadraticChar_eq_one_of_mem_zpowers hg hu, mul_one]

private lemma natCast_ne_zero_of_dvd_card_sub_one {K : Type*} [Field K] [Fintype K]
    {m : ℕ} (hm : m ∣ Fintype.card K - 1) :
    (m : K) ≠ 0 := by
  obtain ⟨k, hk⟩ := hm
  intro hm0
  have h1 : ((Fintype.card K - 1 : ℕ) : K) = 0 := by
    rw [hk, Nat.cast_mul, hm0, zero_mul]
  have h2 : ((Fintype.card K - 1 + 1 : ℕ) : K) = (Fintype.card K : K) := by
    congr 1
    have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
    omega
  rw [Nat.cast_add, Nat.cast_one, h1, zero_add, Nat.cast_card_eq_zero] at h2
  exact one_ne_zero h2

private lemma quadraticChar_pow_even_eq_one {x : F} (hx : x ≠ 0) {m : ℕ} (hm : Even m) :
    quadraticChar F (x ^ m) = 1 := by
  rcases hm with ⟨k, rfl⟩
  rw [← two_mul, map_pow, pow_mul]
  rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

/-- On a coset `cosetFinset (Subgroup.zpowers g) c` of even cardinality dividing
`Fintype.card F - 1` with `quadraticChar F (g : F) = 1` in an odd-square field, the nodal
derivative at `x ∈ cosetFinset (Subgroup.zpowers g) c` has
`quadraticChar F (nodalDeriv _ x) = quadraticChar F (c : F)`. -/
theorem quadraticChar_nodalDeriv_cosetFinset_zpowers {r : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {g c : Fˣ}
    [Fintype (Subgroup.zpowers g)]
    (hdvd : Fintype.card (Subgroup.zpowers g) ∣ Fintype.card F - 1)
    (heven : Even (Fintype.card (Subgroup.zpowers g)))
    (hg : quadraticChar F (g : F) = 1)
    {x : F} (hx : x ∈ cosetFinset (Subgroup.zpowers g) c) :
    quadraticChar F (nodalDeriv (cosetFinset (Subgroup.zpowers g) c) x) =
      quadraticChar F (c : F) := by
  rw [nodalDeriv_cosetFinset hx, map_mul, map_mul,
    quadraticChar_natCast_of_card_sq hF hr (natCast_ne_zero_of_dvd_card_sub_one hdvd),
    quadraticChar_pow_even_eq_one c.ne_zero heven, one_mul, one_mul, quadraticChar_inv,
    quadraticChar_of_mem_cosetFinset_zpowers hg hx]

/-- When `Even (Fintype.card (Subgroup.zpowers g))` and `quadraticChar F (g : F) = 1`, the
product of all elements in `cosetFinset (Subgroup.zpowers g) c` has `quadraticChar F = 1`. -/
theorem quadraticChar_prod_cosetFinset_zpowers {g c : Fˣ}
    [Fintype (Subgroup.zpowers g)]
    (heven : Even (Fintype.card (Subgroup.zpowers g)))
    (hg : quadraticChar F (g : F) = 1) :
    quadraticChar F (∏ x ∈ cosetFinset (Subgroup.zpowers g) c, x) = 1 := by
  rw [map_prod]
  have hcongr : ∏ x ∈ cosetFinset (Subgroup.zpowers g) c, quadraticChar F x =
      ∏ x ∈ cosetFinset (Subgroup.zpowers g) c, quadraticChar F (c : F) :=
    Finset.prod_congr rfl fun x hx ↦ quadraticChar_of_mem_cosetFinset_zpowers hg hx
  rw [hcongr, Finset.prod_const, card_cosetFinset, ← map_pow]
  exact quadraticChar_pow_even_eq_one c.ne_zero heven

/-- If `orderOf θ = N` and `a ∣ N`, then `Fintype.card (Subgroup.zpowers (θ ^ a)) = N / a`. -/
theorem card_zpowers_pow_of_orderOf {G : Type*} [Group G] [Finite G] {θ : G} {N a : ℕ}
    [Fintype (Subgroup.zpowers (θ ^ a))] (hθ : orderOf θ = N) (ha : a ∣ N) :
    Fintype.card (Subgroup.zpowers (θ ^ a)) = N / a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hN0 : N = 0 := zero_dvd_iff.mp ha
    have hpos : 0 < N := hθ ▸ orderOf_pos θ
    omega
  · rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, orderOf_pow' θ ha0, hθ,
      Nat.gcd_eq_right ha]

end CosetFinset

end Papers.arxiv_2103_11665
