module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, "ISOMETRIES AND HERMITIAN
   OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS", arXiv:2106.11546,
   https://arxiv.org/abs/2106.11546, DOI: https://doi.org/10.1017/s1474748023000415. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11546.HermitianOperators
public import Papers.arxiv_2106_11546.TSetExtension

import Mathlib.Algebra.Central.Matrix

/-!
# Unital Isometries on Lipschitz Spaces with Values in Factor $C^*$-Algebras

This module formalizes Section 4 and the main isometry classification theorems (Section 1) of
Shiho Oi, *"Isometries and hermitian operators on spaces of vector-valued Lipschitz maps"*
(`arXiv:2106.11546v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Using the characterization of Hermitian operators on `LipschitzSum X A` (`theorem_hermitian`) and
Sinclair's characterization of Hermitian operators on unital $C^*$-algebras (`theorem_Si`), we
prove that a unital surjective complex linear isometry `U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ]
LipschitzSum X₂ A₂` between Lipschitz spaces over nonempty compact metric spaces taking values in
nontrivial unital factor $C^*$-algebras acts as a weighted composition `U F y = ψ (F (φ y))` for
a unital surjective complex linear isometry `ψ : A₁ ≃ₗᵢ[ℂ] A₂` and a surjective metric isometry
`φ : X₂ ≃ᵢ X₁`. Specializing to finite complex matrices `Matrix (Fin n) (Fin n) ℂ` with the L2
operator norm recovers the matrix-valued characterization (Theorem 3.3 in `[hermitian1]`).

## Main declarations

* `Papers.arxiv_2106_11546.isStarDerivation_map_one`: any continuous $*$-derivation annihilates
  `1`.
* `Papers.arxiv_2106_11546.theorem_Si`: Sinclair's characterization of Hermitian operators on a
  unital $C^*$-algebra.
* `Papers.arxiv_2106_11546.prop_0`: characterization of Hermitian operators on
  `LipschitzSum X A` as `mulLeftConst h + Complex.I • liftDerivation D`.
* `Papers.arxiv_2106_11546.prop_iti`: invariance of Hermitian operators under conjugation by a
  surjective complex linear isometry.
* `Papers.arxiv_2106_11546.lemma_1`, `Papers.arxiv_2106_11546.psi0`,
  `Papers.arxiv_2106_11546.lemma_2`, `Papers.arxiv_2106_11546.psi`,
  `Papers.arxiv_2106_11546.lemma_3`: preservation of constant functions and induced unital
  isometry `ψ : A₁ ≃ₗᵢ[ℂ] A₂`.
* `Papers.arxiv_2106_11546.lemma_4`: induced metric isometry `φ : X₂ ≃ᵢ X₁` via inner
  derivations and triviality of the factor center.
* `Papers.arxiv_2106_11546.theorem_isometrydd`,
  `Papers.arxiv_2106_11546.theorem_isometrydd_equiv`: complete characterization of unital
  surjective complex linear isometries on `LipschitzSum X A` for factor $C^*$-algebras `A`.
* `Papers.arxiv_2106_11546.isFactorCStarAlgebra_matrix`,
  `Papers.arxiv_2106_11546.theorem_matrix_isometry`: specialization to
  `Matrix (Fin n) (Fin n) ℂ` with the L2 operator norm.
* `Papers.arxiv_2106_11546.matrixTwo_bool_transpose_isometry_witness`: concrete non-degenerate
  witness on `Bool` and `Matrix (Fin 2) (Fin 2) ℂ`.

## Source correspondence

* `main.tex` (`arXiv:2106.11546v2`):
  - Section 4, `$*$-derivation` and `D(1) = 0` (L873–882, correcting prose `$D(1)=1$` at L882):
    `isStarDerivation_map_one`.
  - Section 4, Theorem `` (L889–892): `theorem_Si`.
  - Section 4, Definition `` (L895–904): `mulLeftConst`, `liftDerivation` (in
    `Defs.lean`).
  - Section 4, Proposition `` / `` (L906–911): `prop_0`.
  - Section 4, Proposition `` (L942–944): `prop_iti`.
  - Section 4, Lemma `` (L950–955): `lemma_1`.
  - Section 4, Map `ψ₀` and Lemma `` (L972–980): `psi0`, `lemma_2`.
  - Section 4, Map `ψ` and Lemma `` (L1001–1014): `psi`, `lemma_3`.
  - Section 4, Lemma `` (L1025–1032): `lemma_4`.
  - Section 1 & Section 4, Theorem `` (L227–232, L1098–1127):
    `theorem_isometrydd`, `theorem_isometrydd_equiv`.
  - Section 1, Theorem 3.3 in `[hermitian1]` (L211–222): `isFactorCStarAlgebra_matrix`,
    `theorem_matrix_isometry`.

## Formalization Notes

None.

-/

public section

namespace Papers.arxiv_2106_11546

open Filter Function Set PaperLib
open scoped ComplexStarModule

section HermitianAndConjugation

/-- Every continuous $*$-derivation on a unital $*$-ring annihilates `1` (correcting the prose
typographical slip `$D(1)=1$` in the source text; the source proofs immediately use `D 1 = 0`). -/
theorem isStarDerivation_map_one {A : Type*} [Ring A] [Star A] [TopologicalSpace A] [Module ℂ A]
    {D : A →L[ℂ] A} (hD : CStarAlgebra.IsStarDerivation D) : D 1 = 0 :=
  hD.map_one

/-- Sinclair's theorem: a continuous `ℂ`-linear operator `T` on a unital $C^*$-algebra `A` is
Hermitian if and only if `T = ContinuousLinearMap.mul ℂ A h + Complex.I • D` for some
self-adjoint `h : A` and continuous $*$-derivation `D : A →L[ℂ] A`. -/
theorem theorem_Si {A : Type*} [CStarAlgebra A] (T : A →L[ℂ] A) :
    NormedSpace.IsHermitianOperator T ↔
      ∃ (h : A) (D : A →L[ℂ] A),
        IsSelfAdjoint h ∧ CStarAlgebra.IsStarDerivation D ∧
          T = ContinuousLinearMap.mul ℂ A h + Complex.I • D :=
  CStarAlgebra.isHermitianOperator_iff_exists_isStarDerivation

/-- Characterization of Hermitian operators on `LipschitzSum X A`: an operator `T` is Hermitian if
and only if `T = mulLeftConst h + Complex.I • liftDerivation D` for some self-adjoint `h : A` and
continuous $*$-derivation `D : A →L[ℂ] A`. -/
theorem prop_0 {X A : Type*} [MetricSpace X] [CompactSpace X] [CStarAlgebra A]
    (T : LipschitzSum X A →L[ℂ] LipschitzSum X A) :
    NormedSpace.IsHermitianOperator T ↔
      ∃ (h : A) (D : A →L[ℂ] A),
        IsSelfAdjoint h ∧ CStarAlgebra.IsStarDerivation D ∧
          T = mulLeftConst h + Complex.I • liftDerivation D := by
  constructor
  · intro hT
    obtain ⟨φ, hφ, hTφ⟩ := (theorem_hermitian T).mp hT
    obtain ⟨h, D, hh, hD, rfl⟩ := (theorem_Si φ).mp hφ
    refine ⟨h, D, hh, hD, ?_⟩
    ext F x
    simp [hTφ F x]
  · rintro ⟨h, D, hh, hD, rfl⟩
    let φ : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A h + Complex.I • D
    have hφ : NormedSpace.IsHermitianOperator φ :=
      (theorem_Si φ).mpr ⟨h, D, hh, hD, rfl⟩
    refine (theorem_hermitian _).mpr ⟨φ, hφ, fun F x ↦ ?_⟩
    simp [φ]

/-- Conjugating a Hermitian operator between complex normed spaces (in particular, Banach
algebras) by a surjective complex linear isometry produces a Hermitian operator. -/
theorem prop_iti {B₁ B₂ : Type*}
    [SeminormedAddCommGroup B₁] [NormedSpace ℂ B₁]
    [SeminormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (U : B₁ ≃ₗᵢ[ℂ] B₂) {T : B₁ →L[ℂ] B₁} (hT : NormedSpace.IsHermitianOperator T) :
    NormedSpace.IsHermitianOperator
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) :=
  hT.conj_linearIsometryEquiv U

end HermitianAndConjugation

section ConstantPreservation

private lemma isHermitianOperator_mulLeftConst {X A : Type*} [MetricSpace X] [CompactSpace X]
    [CStarAlgebra A] {h : A} (hh : IsSelfAdjoint h) :
    NormedSpace.IsHermitianOperator (mulLeftConst (X := X) h) := by
  refine (prop_0 (mulLeftConst (X := X) h)).mpr ⟨h, 0, hh, ?_, ?_⟩
  · exact (CStarAlgebra.isStarDerivation_iff 0).mpr ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  · ext F x
    simp

private lemma symm_map_one {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [One E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [One E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (hU1 : U 1 = 1) : U.symm 1 = 1 :=
  U.symm_apply_eq.mpr hU1.symm

/-- Any unital surjective complex linear isometry `U` maps self-adjoint constant functions to
self-adjoint constant functions. -/
theorem lemma_1 {X₁ X₂ A₁ A₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1)
    (h : A₁) (hh : IsSelfAdjoint h) :
    ∃ h' : A₂, IsSelfAdjoint h' ∧ U (LipschitzSum.const h) = LipschitzSum.const h' := by
  let T₁ : LipschitzSum X₁ A₁ →L[ℂ] LipschitzSum X₁ A₁ := mulLeftConst h
  have hT₁ : NormedSpace.IsHermitianOperator T₁ := isHermitianOperator_mulLeftConst hh
  let T₂ : LipschitzSum X₂ A₂ →L[ℂ] LipschitzSum X₂ A₂ :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T₁.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hT₂ : NormedSpace.IsHermitianOperator T₂ := prop_iti U hT₁
  obtain ⟨h', D, hh', hD, hT₂_eq⟩ := (prop_0 T₂).mp hT₂
  refine ⟨h', hh', ?_⟩
  have hLHS : T₂ 1 = U (LipschitzSum.const h) := by
    change U (T₁ (U.symm 1)) = U (LipschitzSum.const h)
    rw [symm_map_one U hU1]
    congr 1
    ext x
    simp [T₁]
  have hRHS : T₂ 1 = LipschitzSum.const h' := by
    rw [hT₂_eq]
    ext y
    simp [hD.map_one]
  exact hLHS.symm.trans hRHS

section NonemptyConstants

variable {X₁ X₂ A₁ A₂ : Type*}
  [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
  [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
  [CStarAlgebra A₁] [CStarAlgebra A₂]

omit [Nonempty X₁] in
private lemma const_isSelfAdjoint_spec
    (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1)
    (h : selfAdjoint A₁) :
    IsSelfAdjoint (U (LipschitzSum.const (h : A₁)) (Classical.arbitrary X₂)) ∧
      U (LipschitzSum.const (h : A₁)) =
        LipschitzSum.const (U (LipschitzSum.const (h : A₁)) (Classical.arbitrary X₂)) := by
  obtain ⟨h', hh', hU_eq⟩ := lemma_1 U hU1 (h : A₁) h.2
  have heval : U (LipschitzSum.const (h : A₁)) (Classical.arbitrary X₂) = h' := by
    rw [hU_eq, LipschitzSum.const_apply]
  rw [heval]
  exact ⟨hh', hU_eq⟩

/-- The induced real linear surjective isometry `ψ₀ : selfAdjoint A₁ ≃ₗᵢ[ℝ] selfAdjoint A₂`
determined by `U (const h) = const (ψ₀ h)`. -/
noncomputable def psi0 (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) :
    selfAdjoint A₁ ≃ₗᵢ[ℝ] selfAdjoint A₂ where
  toFun h :=
    ⟨U (LipschitzSum.const (h : A₁)) (Classical.arbitrary X₂),
      (const_isSelfAdjoint_spec U hU1 h).1⟩
  invFun k :=
    ⟨U.symm (LipschitzSum.const (k : A₂)) (Classical.arbitrary X₁),
      (const_isSelfAdjoint_spec U.symm (symm_map_one U hU1) k).1⟩
  left_inv h := Subtype.ext <| by
    have h1 := (const_isSelfAdjoint_spec U hU1 h).2
    have h2 : U.symm (LipschitzSum.const
        (U (LipschitzSum.const (h : A₁)) (Classical.arbitrary X₂))) =
        LipschitzSum.const (h : A₁) := by
      rw [← h1, U.symm_apply_apply]
    have heval := congrArg (fun F : LipschitzSum X₁ A₁ ↦ F (Classical.arbitrary X₁)) h2
    simpa using heval
  right_inv k := Subtype.ext <| by
    have h1 := (const_isSelfAdjoint_spec U.symm (symm_map_one U hU1) k).2
    have h2 : U (LipschitzSum.const
        (U.symm (LipschitzSum.const (k : A₂)) (Classical.arbitrary X₁))) =
        LipschitzSum.const (k : A₂) := by
      rw [← h1, U.apply_symm_apply]
    have heval := congrArg (fun F : LipschitzSum X₂ A₂ ↦ F (Classical.arbitrary X₂)) h2
    simpa using heval
  map_add' h₁ h₂ := Subtype.ext <| by
    have hconst : LipschitzSum.const (X := X₁) ((h₁ + h₂ : selfAdjoint A₁) : A₁) =
        LipschitzSum.const (h₁ : A₁) + LipschitzSum.const (h₂ : A₁) := by
      ext x
      simp
    change U (LipschitzSum.const ((h₁ + h₂ : selfAdjoint A₁) : A₁)) (Classical.arbitrary X₂) =
      U (LipschitzSum.const (h₁ : A₁)) (Classical.arbitrary X₂) +
        U (LipschitzSum.const (h₂ : A₁)) (Classical.arbitrary X₂)
    rw [hconst, U.map_add, LipschitzSum.add_apply]
  map_smul' r h := Subtype.ext <| by
    have hconst : LipschitzSum.const (X := X₁) ((r • h : selfAdjoint A₁) : A₁) =
        (r : ℂ) • LipschitzSum.const (h : A₁) := by
      ext x
      simp [Complex.coe_smul]
    change U (LipschitzSum.const ((r • h : selfAdjoint A₁) : A₁)) (Classical.arbitrary X₂) =
      r • U (LipschitzSum.const (h : A₁)) (Classical.arbitrary X₂)
    rw [hconst, U.map_smul, LipschitzSum.smul_apply, Complex.coe_smul]
  norm_map' h := by
    change ‖U (LipschitzSum.const (h : A₁)) (Classical.arbitrary X₂)‖ = ‖(h : A₁)‖
    rw [← LipschitzSum.norm_const (X := X₂), ← (const_isSelfAdjoint_spec U hU1 h).2,
      U.norm_map, LipschitzSum.norm_const (X := X₁)]

/-- Definitional unfolding of `psi0` on elements of `selfAdjoint A₁`. -/
theorem psi0_def (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1)
    (h : selfAdjoint A₁) :
    (psi0 U hU1 h : A₂) = U (LipschitzSum.const (h : A₁)) (Classical.arbitrary X₂) := by
  rfl

/-- Constant-function relation `U (const h) = const (psi0 U hU1 h)`. -/
theorem const_psi0 (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1)
    (h : selfAdjoint A₁) :
    U (LipschitzSum.const (h : A₁)) =
      LipschitzSum.const ((psi0 U hU1 h : selfAdjoint A₂) : A₂) :=
  (const_isSelfAdjoint_spec U hU1 h).2

/-- `psi0` sends `1` to `1`. -/
@[simp]
theorem psi0_one (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) :
    psi0 U hU1 1 = 1 :=
  Subtype.ext <| by
    have h1 : LipschitzSum.const (X := X₁) (1 : A₁) = 1 := by
      ext x
      simp
    rw [psi0_def]
    change U (LipschitzSum.const (1 : A₁)) (Classical.arbitrary X₂) = 1
    rw [h1, hU1, LipschitzSum.one_apply]

/-- Lemma for `ψ₀`: `psi0` is a real linear surjective isometry satisfying
`U (const h) = const (psi0 h)` and `psi0 1 = 1`. -/
theorem lemma_2 (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1)
    (h : selfAdjoint A₁) :
    U (LipschitzSum.const (h : A₁)) =
      LipschitzSum.const ((psi0 U hU1 h : selfAdjoint A₂) : A₂) ∧ psi0 U hU1 1 = 1 :=
  ⟨const_psi0 U hU1 h, psi0_one U hU1⟩

omit [CompactSpace X₁] [Nonempty X₁] in
private lemma const_complex_decomp (a : A₁) :
    LipschitzSum.const (X := X₁) a =
      LipschitzSum.const (X := X₁) (ℜ a : A₁) +
        Complex.I • LipschitzSum.const (X := X₁) (ℑ a : A₁) := by
  ext x
  simp [realPart_add_I_smul_imaginaryPart a]

private noncomputable def psiFun (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂)
    (hU1 : U 1 = 1) (a : A₁) : A₂ :=
  (psi0 U hU1 (ℜ a) : A₂) + Complex.I • (psi0 U hU1 (ℑ a) : A₂)

private lemma const_psiFun (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂)
    (hU1 : U 1 = 1) (a : A₁) :
    U (LipschitzSum.const a) = LipschitzSum.const (psiFun U hU1 a) := by
  rw [const_complex_decomp a, map_add, map_smul, const_psi0 U hU1 (ℜ a),
    const_psi0 U hU1 (ℑ a)]
  ext y
  simp [psiFun]

private lemma const_psiInvFun (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂)
    (hU1 : U 1 = 1) (b : A₂) :
    U.symm (LipschitzSum.const b) =
      LipschitzSum.const
        (((psi0 U hU1).symm (ℜ b) : A₁) + Complex.I • ((psi0 U hU1).symm (ℑ b) : A₁)) := by
  have h1 : ∀ k : selfAdjoint A₂,
      U.symm (LipschitzSum.const (k : A₂)) =
        LipschitzSum.const (((psi0 U hU1).symm k : selfAdjoint A₁) : A₁) := fun k ↦ by
    have hc := const_psi0 U hU1 ((psi0 U hU1).symm k)
    rw [LinearIsometryEquiv.apply_symm_apply] at hc
    exact U.symm_apply_eq.mpr hc.symm
  have hdecomp : LipschitzSum.const (X := X₂) b =
      LipschitzSum.const (X := X₂) (ℜ b : A₂) +
        Complex.I • LipschitzSum.const (X := X₂) (ℑ b : A₂) := by
    ext y
    simp [realPart_add_I_smul_imaginaryPart b]
  rw [hdecomp, map_add, map_smul, h1 (ℜ b), h1 (ℑ b)]
  ext x
  simp

/-- The complexification `ψ : A₁ ≃ₗᵢ[ℂ] A₂` of `psi0 U hU1`, defined via the Cartesian
self-adjoint decomposition `a = (ℜ a : A₁) + i • (ℑ a : A₁)` and satisfying
`U (const a) = const (psi a)`. -/
noncomputable def psi (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) :
    A₁ ≃ₗᵢ[ℂ] A₂ where
  toFun := psiFun U hU1
  invFun b := ((psi0 U hU1).symm (ℜ b) : A₁) + Complex.I • ((psi0 U hU1).symm (ℑ b) : A₁)
  left_inv a := by
    have h1 := congrArg U.symm (const_psiFun U hU1 a)
    rw [U.symm_apply_apply, const_psiInvFun U hU1 (psiFun U hU1 a)] at h1
    have heval := congrArg (fun F : LipschitzSum X₁ A₁ ↦ F (Classical.arbitrary X₁)) h1
    simpa using heval.symm
  right_inv b := by
    have h1 := congrArg U (const_psiInvFun U hU1 b)
    rw [U.apply_symm_apply, const_psiFun U hU1] at h1
    have heval := congrArg (fun F : LipschitzSum X₂ A₂ ↦ F (Classical.arbitrary X₂)) h1
    simpa using heval.symm
  map_add' a₁ a₂ := by
    have hconst : LipschitzSum.const (X := X₁) (a₁ + a₂) =
        LipschitzSum.const a₁ + LipschitzSum.const a₂ := by
      ext x
      simp
    have h1 : LipschitzSum.const (X := X₂) (psiFun U hU1 (a₁ + a₂)) =
        LipschitzSum.const (psiFun U hU1 a₁ + psiFun U hU1 a₂) := by
      rw [← const_psiFun U hU1 (a₁ + a₂), hconst, map_add,
        const_psiFun U hU1 a₁, const_psiFun U hU1 a₂]
      ext y
      simp
    have heval := congrArg (fun F : LipschitzSum X₂ A₂ ↦ F (Classical.arbitrary X₂)) h1
    simpa using heval
  map_smul' c a := by
    have hconst : LipschitzSum.const (X := X₁) (c • a) = c • LipschitzSum.const a := by
      ext x
      simp
    have h1 : LipschitzSum.const (X := X₂) (psiFun U hU1 (c • a)) =
        LipschitzSum.const (c • psiFun U hU1 a) := by
      rw [← const_psiFun U hU1 (c • a), hconst, map_smul, const_psiFun U hU1 a]
      ext y
      simp
    have heval := congrArg (fun F : LipschitzSum X₂ A₂ ↦ F (Classical.arbitrary X₂)) h1
    simpa using heval
  norm_map' a := by
    change ‖psiFun U hU1 a‖ = ‖a‖
    rw [← LipschitzSum.norm_const (X := X₂), ← const_psiFun U hU1 a, U.norm_map,
      LipschitzSum.norm_const (X := X₁)]

/-- Definitional unfolding of `psi` via `psi0` and the Cartesian self-adjoint decomposition. -/
theorem psi_def (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) (a : A₁) :
    psi U hU1 a = (psi0 U hU1 (ℜ a) : A₂) + Complex.I • (psi0 U hU1 (ℑ a) : A₂) := by
  rfl

/-- Constant-function relation `U (const a) = const (psi U hU1 a)`. -/
theorem const_psi (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) (a : A₁) :
    U (LipschitzSum.const a) = LipschitzSum.const (psi U hU1 a) :=
  const_psiFun U hU1 a

/-- Pointwise evaluation formula `psi U hU1 a = U (const a) y`. -/
theorem psi_eq_apply_const (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1)
    (a : A₁) (y : X₂) :
    psi U hU1 a = U (LipschitzSum.const a) y := by
  rw [const_psi U hU1 a, LipschitzSum.const_apply]

/-- `psi` restricts to `psi0` on self-adjoint elements. -/
@[simp]
theorem psi_coe_selfAdjoint (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1)
    (h : selfAdjoint A₁) :
    psi U hU1 (h : A₁) = (psi0 U hU1 h : A₂) := by
  have heval := congrArg (fun F : LipschitzSum X₂ A₂ ↦ F (Classical.arbitrary X₂))
    ((const_psi U hU1 (h : A₁)).symm.trans (const_psi0 U hU1 h))
  simpa using heval

/-- `psi` sends `1` to `1`. -/
@[simp]
theorem psi_one (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) :
    psi U hU1 1 = 1 := by
  have heval := congrArg (fun F : LipschitzSum X₂ A₂ ↦ F (Classical.arbitrary X₂))
    (const_psi U hU1 1)
  have h1 : LipschitzSum.const (X := X₁) (1 : A₁) = 1 := by
    ext x
    simp
  rw [h1, hU1, LipschitzSum.one_apply, LipschitzSum.const_apply] at heval
  exact heval.symm

/-- Lemma for `ψ`: `psi` is a surjective complex linear isometry satisfying
`U (const a) = const (psi a)` and `psi 1 = 1`. -/
theorem lemma_3 (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) (a : A₁) :
    U (LipschitzSum.const a) = LipschitzSum.const (psi U hU1 a) ∧ psi U hU1 1 = 1 :=
  ⟨const_psi U hU1 a, psi_one U hU1⟩

end NonemptyConstants

end ConstantPreservation

section FactorAndTensorOne

private lemma tensor_one_inj {X A : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup A]
    [NormedSpace ℂ A] [One A] [NeZero (1 : A)] {f₁ f₂ : LipschitzSum X ℂ}
    (h : LipschitzSum.tensor f₁ (1 : A) = LipschitzSum.tensor f₂ (1 : A)) :
    f₁ = f₂ := by
  ext x
  have hx := congrArg (fun F : LipschitzSum X A ↦ F x) h
  simp only [LipschitzSum.tensor_apply] at hx
  exact smul_left_injective ℂ (NeZero.ne (1 : A)) hx

private lemma exists_tensor_one_eq_of_isFactor {Y₁ Y₂ B₁ B₂ : Type*}
    [MetricSpace Y₁] [CompactSpace Y₁] [Nonempty Y₁]
    [MetricSpace Y₂] [CompactSpace Y₂]
    [CStarAlgebra B₁] [CStarAlgebra B₂]
    (hB₂ : IsFactorCStarAlgebra B₂)
    (V : LipschitzSum Y₁ B₁ ≃ₗᵢ[ℂ] LipschitzSum Y₂ B₂) (hV1 : V 1 = 1)
    (f : LipschitzSum Y₁ ℂ) :
    ∀ (y : Y₂), ∃ c : ℂ, V (LipschitzSum.tensor f 1) y = c • (1 : B₂) := by
  have hcomm_skew : ∀ (b : B₂), star b = -b →
      ∀ (y : Y₂), b * V (LipschitzSum.tensor f 1) y = V (LipschitzSum.tensor f 1) y * b := by
    intro b hb y
    let D : B₂ →L[ℂ] B₂ := CStarAlgebra.innerStarDerivation b
    have hD : CStarAlgebra.IsStarDerivation D :=
      CStarAlgebra.isStarDerivation_innerStarDerivation hb
    let T₂ : LipschitzSum Y₂ B₂ →L[ℂ] LipschitzSum Y₂ B₂ := Complex.I • liftDerivation D
    have hT₂ : NormedSpace.IsHermitianOperator T₂ := by
      refine (prop_0 T₂).mpr ⟨0, D, IsSelfAdjoint.zero B₂, hD, ?_⟩
      ext G z
      simp [T₂]
    let T₁ : LipschitzSum Y₁ B₁ →L[ℂ] LipschitzSum Y₁ B₁ :=
      V.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T₂.comp V.toContinuousLinearEquiv.toContinuousLinearMap)
    have hT₁ : NormedSpace.IsHermitianOperator T₁ := by
      simpa [T₁] using prop_iti V.symm hT₂
    obtain ⟨h, D', hh, hD', hT₁_eq⟩ := (prop_0 T₁).mp hT₁
    have hT₁_one : T₁ 1 = 0 := by
      change V.symm (T₂ (V 1)) = 0
      rw [hV1]
      have hT₂_one : T₂ 1 = 0 := by
        ext z
        simp [T₂, hD.map_one]
      rw [hT₂_one, map_zero]
    have hh_zero : h = 0 := by
      have hconst_h : LipschitzSum.const (X := Y₁) h = 0 := by
        have h_eval := hT₁_one.symm.trans
          (congrArg (fun S : LipschitzSum Y₁ B₁ →L[ℂ] LipschitzSum Y₁ B₁ ↦ S 1) hT₁_eq)
        have hRHS : ((mulLeftConst (X := Y₁) h +
            Complex.I • liftDerivation (X := Y₁) D' :
            LipschitzSum Y₁ B₁ →L[ℂ] LipschitzSum Y₁ B₁) 1) =
            LipschitzSum.const h := by
          ext x
          simp [hD'.map_one]
        exact (h_eval.trans hRHS).symm
      have heval := congrArg (fun G : LipschitzSum Y₁ B₁ ↦ G (Classical.arbitrary Y₁)) hconst_h
      simpa using heval
    have hT₁_tens : T₁ (LipschitzSum.tensor f 1) = 0 := by
      rw [hT₁_eq, hh_zero]
      ext x
      simp [hD'.map_one]
    have hT₂_tens : T₂ (V (LipschitzSum.tensor f 1)) = 0 := by
      have hV_apply : V (T₁ (LipschitzSum.tensor f 1)) = T₂ (V (LipschitzSum.tensor f 1)) := by
        change V (V.symm (T₂ (V (LipschitzSum.tensor f 1)))) = _
        rw [V.apply_symm_apply]
      rw [← hV_apply, hT₁_tens, map_zero]
    have hI_mul : Complex.I • D (V (LipschitzSum.tensor f 1) y) = 0 := by
      have hy := congrArg (fun G : LipschitzSum Y₂ B₂ ↦ G y) hT₂_tens
      simpa [T₂] using hy
    have hD_zero : D (V (LipschitzSum.tensor f 1) y) = 0 :=
      (smul_eq_zero.mp hI_mul).resolve_left Complex.I_ne_zero
    have hsub : b * V (LipschitzSum.tensor f 1) y - V (LipschitzSum.tensor f 1) y * b = 0 := by
      simpa [D, CStarAlgebra.innerStarDerivation_apply] using hD_zero
    exact sub_eq_zero.mp hsub
  intro y
  refine hB₂.exists_eq_smul_one_of_forall_comm fun a ↦ ?_
  let b₁ : B₂ := Complex.I • (ℜ a : B₂)
  let b₂ : B₂ := Complex.I • (ℑ a : B₂)
  have hb₁ : star b₁ = -b₁ := by
    simp [b₁, star_smul, (ℜ a).2.star_eq]
  have hb₂ : star b₂ = -b₂ := by
    simp [b₂, star_smul, (ℑ a).2.star_eq]
  have ha : a = (-Complex.I) • b₁ + b₂ := by
    have h1 : (-Complex.I) • b₁ = (ℜ a : B₂) := by
      simp [b₁, smul_smul]
    rw [h1]
    exact (realPart_add_I_smul_imaginaryPart a).symm
  have hc₁ := hcomm_skew b₁ hb₁ y
  have hc₂ := hcomm_skew b₂ hb₂ y
  rw [ha, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hc₁, hc₂]

private noncomputable def factorScalarFun {Y₁ Y₂ B₁ B₂ : Type*}
    [PseudoMetricSpace Y₁] [MetricSpace Y₂] [CompactSpace Y₂]
    [NormedRing B₁] [NormedAlgebra ℂ B₁] [NormedRing B₂] [NormedAlgebra ℂ B₂]
    (V : LipschitzSum Y₁ B₁ ≃ₗᵢ[ℂ] LipschitzSum Y₂ B₂)
    (ω : StrongDual ℂ B₂) (f : LipschitzSum Y₁ ℂ) : LipschitzSum Y₂ ℂ :=
  LipschitzSum.ofIsLipschitz (fun y ↦ ω (V (LipschitzSum.tensor f 1) y))
    (Metric.isLipschitz_iff_exists_real.mpr
      ⟨‖ω‖ * (V (LipschitzSum.tensor f 1)).lipConst,
        mul_nonneg (norm_nonneg ω) (V (LipschitzSum.tensor f 1)).lipConst_nonneg,
        fun y₁ y₂ ↦ by
          rw [dist_eq_norm, ← map_sub, mul_assoc]
          exact (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((V (LipschitzSum.tensor f 1)).norm_sub_apply_le_lipConst_mul_dist y₁ y₂)
            (norm_nonneg ω))⟩)

private lemma tensor_factorScalarFun {Y₁ Y₂ B₁ B₂ : Type*}
    [MetricSpace Y₁] [CompactSpace Y₁] [Nonempty Y₁]
    [MetricSpace Y₂] [CompactSpace Y₂]
    [CStarAlgebra B₁] [CStarAlgebra B₂]
    (hB₂ : IsFactorCStarAlgebra B₂)
    (V : LipschitzSum Y₁ B₁ ≃ₗᵢ[ℂ] LipschitzSum Y₂ B₂) (hV1 : V 1 = 1)
    (ω : StrongDual ℂ B₂) (hω1 : ω 1 = 1) (f : LipschitzSum Y₁ ℂ) :
    LipschitzSum.tensor (factorScalarFun V ω f) (1 : B₂) =
      V (LipschitzSum.tensor f 1) := by
  ext y
  obtain ⟨c, hc⟩ := exists_tensor_one_eq_of_isFactor hB₂ V hV1 f y
  rw [LipschitzSum.tensor_apply]
  dsimp only [factorScalarFun]
  rw [LipschitzSum.ofIsLipschitz_apply, hc, map_smul, smul_eq_mul, hω1, mul_one]

/-- For nontrivial unital factor $C^*$-algebras `A₁, A₂` and a unital surjective complex linear
isometry `U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂`, there exists a surjective metric
isometry `φ : X₂ ≃ᵢ X₁` such that `U (tensor f 1) y = f (φ y) • 1` for all
`f : LipschitzSum X₁ ℂ` and `y : X₂`. -/
theorem lemma_4 {X₁ X₂ A₁ A₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂] [Nontrivial A₁] [Nontrivial A₂]
    (hA₁ : IsFactorCStarAlgebra A₁) (hA₂ : IsFactorCStarAlgebra A₂)
    (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) :
    ∃ φ : X₂ ≃ᵢ X₁, ∀ (f : LipschitzSum X₁ ℂ) (y : X₂),
      U (LipschitzSum.tensor f 1) y = f (φ y) • (1 : A₂) := by
  obtain ⟨ω₂, hω₂⟩ := TauCeti.dualitySet_nonempty ℂ (1 : A₂)
  obtain ⟨hω₂_1, -⟩ := TauCeti.mem_dualitySet_iff.mp hω₂
  simp only [norm_one, RCLike.ofReal_one, one_pow] at hω₂_1
  obtain ⟨ω₁, hω₁⟩ := TauCeti.dualitySet_nonempty ℂ (1 : A₁)
  obtain ⟨hω₁_1, -⟩ := TauCeti.mem_dualitySet_iff.mp hω₁
  simp only [norm_one, RCLike.ofReal_one, one_pow] at hω₁_1
  let hUsymm1 : U.symm 1 = 1 := symm_map_one U hU1
  let toP : LipschitzSum X₁ ℂ → LipschitzSum X₂ ℂ := factorScalarFun U ω₂
  let invP : LipschitzSum X₂ ℂ → LipschitzSum X₁ ℂ := factorScalarFun U.symm ω₁
  have htoP_tens : ∀ f, LipschitzSum.tensor (toP f) (1 : A₂) = U (LipschitzSum.tensor f 1) :=
    tensor_factorScalarFun hA₂ U hU1 ω₂ hω₂_1
  have hinvP_tens :
      ∀ g, LipschitzSum.tensor (invP g) (1 : A₁) = U.symm (LipschitzSum.tensor g 1) :=
    tensor_factorScalarFun hA₁ U.symm hUsymm1 ω₁ hω₁_1
  have : NeZero (1 : A₁) := ⟨one_ne_zero⟩
  have : NeZero (1 : A₂) := ⟨one_ne_zero⟩
  let P_U : LipschitzSum X₁ ℂ ≃ₗᵢ[ℂ] LipschitzSum X₂ ℂ :=
    { toFun := toP
      invFun := invP
      left_inv := fun f ↦ tensor_one_inj (A := A₁) <| by
        rw [hinvP_tens, htoP_tens, U.symm_apply_apply]
      right_inv := fun g ↦ tensor_one_inj (A := A₂) <| by
        rw [htoP_tens, hinvP_tens, U.apply_symm_apply]
      map_add' := fun f₁ f₂ ↦ tensor_one_inj (A := A₂) <| by
        have hadd : LipschitzSum.tensor (f₁ + f₂) (1 : A₁) =
            LipschitzSum.tensor f₁ 1 + LipschitzSum.tensor f₂ 1 := by
          ext x
          simp [add_smul]
        have hadd2 : LipschitzSum.tensor (toP f₁ + toP f₂) (1 : A₂) =
            LipschitzSum.tensor (toP f₁) 1 + LipschitzSum.tensor (toP f₂) 1 := by
          ext y
          simp [add_smul]
        rw [htoP_tens, hadd, map_add, ← htoP_tens, ← htoP_tens, hadd2]
      map_smul' := fun c f ↦ tensor_one_inj (A := A₂) <| by
        have hsmul : LipschitzSum.tensor (c • f) (1 : A₁) = c • LipschitzSum.tensor f 1 := by
          ext x
          simp [smul_smul]
        have hsmul2 : LipschitzSum.tensor (c • toP f) (1 : A₂) =
            c • LipschitzSum.tensor (toP f) 1 := by
          ext y
          simp [smul_smul]
        simp only [RingHom.id_apply]
        rw [htoP_tens, hsmul, map_smul, ← htoP_tens, hsmul2]
      norm_map' := fun f ↦ by
        calc ‖toP f‖ = ‖toP f‖ * ‖(1 : A₂)‖ := by rw [norm_one, mul_one]
          _ = ‖LipschitzSum.tensor (toP f) (1 : A₂)‖ := (LipschitzSum.norm_tensor _ _).symm
          _ = ‖U (LipschitzSum.tensor f 1)‖ := by rw [htoP_tens]
          _ = ‖LipschitzSum.tensor f (1 : A₁)‖ := U.norm_map _
          _ = ‖f‖ * ‖(1 : A₁)‖ := LipschitzSum.norm_tensor _ _
          _ = ‖f‖ := by rw [norm_one, mul_one] }
  have hPU1 : P_U 1 = 1 := tensor_one_inj (A := A₂) <| by
    have h1 : LipschitzSum.tensor (1 : LipschitzSum X₁ ℂ) (1 : A₁) = 1 := by
      ext x
      simp
    have h2 : LipschitzSum.tensor (1 : LipschitzSum X₂ ℂ) (1 : A₂) = 1 := by
      ext y
      simp
    change LipschitzSum.tensor (toP 1) (1 : A₂) = _
    rw [htoP_tens, h1, hU1, h2]
  obtain ⟨φ, hφ⟩ := LipschitzSum.eq_comp_of_linearIsometryEquiv_of_map_one P_U hPU1
  refine ⟨φ, fun f y ↦ ?_⟩
  have heval := congrArg (fun G : LipschitzSum X₂ A₂ ↦ G y) (htoP_tens f)
  rw [LipschitzSum.tensor_apply] at heval
  have hPy : toP f y = P_U f y := rfl
  rw [← heval, hPy, hφ f y]

end FactorAndTensorOne

section MainClassification

private noncomputable def weightedCompFun {X₁ X₂ E₁ E₂ : Type*}
    [PseudoMetricSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (ψ : E₁ ≃ₗᵢ[ℂ] E₂) (φ : X₂ ≃ᵢ X₁) (F : LipschitzSum X₁ E₁) : LipschitzSum X₂ E₂ :=
  LipschitzSum.ofIsLipschitz (fun y ↦ ψ (F (φ y)))
    (Metric.isLipschitz_iff_exists_real.mpr ⟨F.lipConst, F.lipConst_nonneg, fun y₁ y₂ ↦ by
      rw [dist_eq_norm, ← map_sub, ψ.norm_map, ← dist_eq_norm, ← φ.dist_eq y₁ y₂]
      exact F.dist_apply_le_lipConst_mul_dist (φ y₁) (φ y₂)⟩)

private lemma weightedCompFun_apply {X₁ X₂ E₁ E₂ : Type*}
    [PseudoMetricSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (ψ : E₁ ≃ₗᵢ[ℂ] E₂) (φ : X₂ ≃ᵢ X₁) (F : LipschitzSum X₁ E₁) (y : X₂) :
    weightedCompFun ψ φ F y = ψ (F (φ y)) :=
  LipschitzSum.ofIsLipschitz_apply _ _ y

private lemma norm_weightedCompFun_le {X₁ X₂ E₁ E₂ : Type*}
    [PseudoMetricSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (ψ : E₁ ≃ₗᵢ[ℂ] E₂) (φ : X₂ ≃ᵢ X₁) (F : LipschitzSum X₁ E₁) :
    ‖weightedCompFun ψ φ F‖ ≤ ‖F‖ := by
  have hsup : (weightedCompFun ψ φ F).supNorm ≤ F.supNorm := by
    refine ((weightedCompFun ψ φ F).supNorm_le_iff F.supNorm_nonneg).mpr fun y ↦ ?_
    rw [weightedCompFun_apply, ψ.norm_map]
    exact F.norm_apply_le_supNorm (φ y)
  have hlip : (weightedCompFun ψ φ F).lipConst ≤ F.lipConst := by
    refine ((weightedCompFun ψ φ F).lipConst_le_iff F.lipConst_nonneg).mpr fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, weightedCompFun_apply, weightedCompFun_apply, ← map_sub, ψ.norm_map,
      ← dist_eq_norm, ← φ.dist_eq y₁ y₂]
    exact F.dist_apply_le_lipConst_mul_dist (φ y₁) (φ y₂)
  rw [LipschitzSum.norm_eq_supNorm_add_lipConst, LipschitzSum.norm_eq_supNorm_add_lipConst]
  exact add_le_add hsup hlip

private noncomputable def weightedCompEquiv {X₁ X₂ E₁ E₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (ψ : E₁ ≃ₗᵢ[ℂ] E₂) (φ : X₂ ≃ᵢ X₁) :
    LipschitzSum X₁ E₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ E₂ where
  toFun := weightedCompFun ψ φ
  invFun := weightedCompFun ψ.symm φ.symm
  left_inv F := LipschitzSum.ext fun x ↦ by
    simp [weightedCompFun_apply]
  right_inv G := LipschitzSum.ext fun y ↦ by
    simp [weightedCompFun_apply]
  map_add' F₁ F₂ := LipschitzSum.ext fun y ↦ by
    simp [weightedCompFun_apply]
  map_smul' c F := LipschitzSum.ext fun y ↦ by
    simp [weightedCompFun_apply]
  norm_map' F := by
    refine le_antisymm (norm_weightedCompFun_le ψ φ F) ?_
    have hinv := norm_weightedCompFun_le ψ.symm φ.symm (weightedCompFun ψ φ F)
    have hid : weightedCompFun ψ.symm φ.symm (weightedCompFun ψ φ F) = F :=
      LipschitzSum.ext fun x ↦ by simp [weightedCompFun_apply]
    rwa [hid] at hinv

private lemma weightedCompEquiv_apply {X₁ X₂ E₁ E₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (ψ : E₁ ≃ₗᵢ[ℂ] E₂) (φ : X₂ ≃ᵢ X₁) (F : LipschitzSum X₁ E₁) (y : X₂) :
    weightedCompEquiv ψ φ F y = ψ (F (φ y)) :=
  weightedCompFun_apply ψ φ F y

private lemma mulLeftConst_tensor_one {X A : Type*} [PseudoMetricSpace X] [NormedRing A]
    [NormedAlgebra ℂ A] (h : A) (f : LipschitzSum X ℂ) :
    LipschitzSum.tensor f h = mulLeftConst h (LipschitzSum.tensor f 1) := by
  ext x
  simp [Algebra.mul_smul_comm]

/-- Main isometry classification (equivalence form): every unital surjective complex linear
isometry `U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂` between Lipschitz spaces over nonempty
compact metric spaces taking values in nontrivial unital factor $C^*$-algebras has the weighted
composition form `U F y = ψ (F (φ y))`. -/
theorem theorem_isometrydd_equiv {X₁ X₂ A₁ A₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂] [Nontrivial A₁] [Nontrivial A₂]
    (hA₁ : IsFactorCStarAlgebra A₁) (hA₂ : IsFactorCStarAlgebra A₂)
    (U : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂) (hU1 : U 1 = 1) :
    ∃ (ψ : A₁ ≃ₗᵢ[ℂ] A₂) (φ : X₂ ≃ᵢ X₁),
      ψ 1 = 1 ∧ ∀ (F : LipschitzSum X₁ A₁) (y : X₂), U F y = ψ (F (φ y)) := by
  let ψ : A₁ ≃ₗᵢ[ℂ] A₂ := psi U hU1
  obtain ⟨φ, hφ⟩ := lemma_4 hA₁ hA₂ U hU1
  have hself : ∀ (f : LipschitzSum X₁ ℂ) (h : selfAdjoint A₁) (y : X₂),
      U (LipschitzSum.tensor f (h : A₁)) y = f (φ y) • (psi0 U hU1 h : A₂) := by
    intro f h y
    let T₁ : LipschitzSum X₁ A₁ →L[ℂ] LipschitzSum X₁ A₁ := mulLeftConst (h : A₁)
    let T₂ : LipschitzSum X₂ A₂ →L[ℂ] LipschitzSum X₂ A₂ :=
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T₁.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    have hT₂ : NormedSpace.IsHermitianOperator T₂ :=
      prop_iti U (isHermitianOperator_mulLeftConst h.2)
    obtain ⟨h', D, hh', hD, hT₂_eq⟩ := (prop_0 T₂).mp hT₂
    have h_eq : h' = (psi0 U hU1 h : A₂) := by
      have hLHS : T₂ 1 = LipschitzSum.const (psi0 U hU1 h : A₂) := by
        change U (T₁ (U.symm 1)) = _
        rw [symm_map_one U hU1]
        have h1 : T₁ 1 = LipschitzSum.const (h : A₁) := by
          ext x
          simp [T₁]
        rw [h1, const_psi0 U hU1 h]
      have hRHS : T₂ 1 = LipschitzSum.const h' := by
        rw [hT₂_eq]
        ext z
        simp [hD.map_one]
      have heval := congrArg (fun G : LipschitzSum X₂ A₂ ↦ G (Classical.arbitrary X₂))
        (hLHS.symm.trans hRHS)
      simpa using heval.symm
    have hUT : U (LipschitzSum.tensor f (h : A₁)) = T₂ (U (LipschitzSum.tensor f 1)) := by
      change U (LipschitzSum.tensor f (h : A₁)) = U (T₁ (U.symm (U (LipschitzSum.tensor f 1))))
      rw [U.symm_apply_apply, ← mulLeftConst_tensor_one (h : A₁) f]
    rw [hUT, hT₂_eq, h_eq]
    simp only [add_apply, smul_apply, LipschitzSum.add_apply, LipschitzSum.smul_apply,
      mulLeftConst_apply, liftDerivation_apply]
    rw [hφ f y, Algebra.mul_smul_comm, mul_one, map_smul, hD.map_one, smul_zero, smul_zero,
      add_zero]
  have htens : ∀ (f : LipschitzSum X₁ ℂ) (a : A₁) (y : X₂),
      U (LipschitzSum.tensor f a) y = ψ (f (φ y) • a) := by
    intro f a y
    have hdecomp : LipschitzSum.tensor f a =
        LipschitzSum.tensor f (ℜ a : A₁) + Complex.I • LipschitzSum.tensor f (ℑ a : A₁) := by
      ext x
      have ha : a = (ℜ a : A₁) + Complex.I • (ℑ a : A₁) :=
        (realPart_add_I_smul_imaginaryPart a).symm
      simp only [LipschitzSum.tensor_apply, LipschitzSum.add_apply, LipschitzSum.smul_apply]
      conv_lhs => rw [ha]
      rw [smul_add, smul_comm (f x) Complex.I (ℑ a : A₁)]
    rw [hdecomp, map_add, map_smul, LipschitzSum.add_apply, LipschitzSum.smul_apply,
      hself f (ℜ a) y, hself f (ℑ a) y]
    rw [ψ.map_smul, psi_def U hU1 a, smul_add, smul_comm (f (φ y)) Complex.I]
  exact ⟨ψ, φ, psi_one U hU1, fun F y ↦ prop_3_6 U ψ φ htens F y⟩

/-- Main isometry classification: a map `U : LipschitzSum X₁ A₁ → LipschitzSum X₂ A₂` between
Lipschitz spaces over nonempty compact metric spaces taking values in nontrivial unital factor
$C^*$-algebras is a unital surjective complex linear isometry if and only if there exist a unital
surjective complex linear isometry `ψ : A₁ ≃ₗᵢ[ℂ] A₂` and a surjective metric isometry
`φ : X₂ ≃ᵢ X₁` such that `U F y = ψ (F (φ y))` for all `F` and `y`. -/
theorem theorem_isometrydd {X₁ X₂ A₁ A₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂] [Nontrivial A₁] [Nontrivial A₂]
    (hA₁ : IsFactorCStarAlgebra A₁) (hA₂ : IsFactorCStarAlgebra A₂)
    (U : LipschitzSum X₁ A₁ → LipschitzSum X₂ A₂) :
    (∃ e : LipschitzSum X₁ A₁ ≃ₗᵢ[ℂ] LipschitzSum X₂ A₂, (⇑e = U) ∧ e 1 = 1) ↔
      ∃ (ψ : A₁ ≃ₗᵢ[ℂ] A₂) (φ : X₂ ≃ᵢ X₁),
        ψ 1 = 1 ∧ ∀ (F : LipschitzSum X₁ A₁) (y : X₂), U F y = ψ (F (φ y)) := by
  constructor
  · rintro ⟨e, rfl, he1⟩
    exact theorem_isometrydd_equiv hA₁ hA₂ e he1
  · rintro ⟨ψ, φ, hψ1, hU⟩
    refine ⟨weightedCompEquiv ψ φ, funext fun F ↦ LipschitzSum.ext fun y ↦ ?_, ?_⟩
    · rw [weightedCompEquiv_apply, hU F y]
    · ext y
      rw [weightedCompEquiv_apply]
      simp [hψ1]

end MainClassification

section MatrixIsometry

open scoped Matrix Matrix.Norms.L2Operator

/-- Every finite complex matrix algebra `Matrix (Fin n) (Fin n) ℂ` with the L2 operator norm is a
unital factor $C^*$-algebra. -/
theorem isFactorCStarAlgebra_matrix (n : ℕ) :
    IsFactorCStarAlgebra (Matrix (Fin n) (Fin n) ℂ) := by
  rw [isFactorCStarAlgebra_iff, eq_bot_iff]
  intro Z hZ
  have hZc : Z ∈ Subring.center (Matrix (Fin n) (Fin n) ℂ) :=
    Subring.mem_center_iff.mpr fun A ↦ (Subalgebra.mem_center_iff.mp hZ A)
  rw [Matrix.subringCenter_eq_scalar_map] at hZc
  obtain ⟨c, -, hc⟩ := hZc
  rw [← hc]
  refine Algebra.mem_bot.mpr ⟨c, ?_⟩
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, Algebra.algebraMap_eq_smul_one, hij]

private noncomputable def unitaryConjEquiv {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let hVV1 : V * star V = 1 := Unitary.mul_star_self_of_mem hV
  let hV1V : star V * V = 1 := Unitary.star_mul_self_of_mem hV
  let toL : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun X ↦ V * X * star V
      map_add' := fun X Y ↦ by simp [mul_add, add_mul]
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply]
        rw [mul_smul_comm, smul_mul_assoc] }
  let hhom : VonNeumannAlgebra.IsNonUnitalStarHom toL := by
    refine ⟨fun X ↦ ?_, fun X Y ↦ ?_⟩
    · simp [toL, star_mul, mul_assoc]
    · simp only [toL, LinearMap.coe_mk, AddHom.coe_mk]
      calc
        V * (X * Y) * star V = V * X * (star V * V) * Y * star V := by
            simp only [hV1V, mul_one, mul_assoc]
        _ = (V * X * star V) * (V * Y * star V) := by simp only [mul_assoc]
  { toFun := fun X ↦ V * X * star V
    invFun := fun Y ↦ star V * Y * V
    left_inv := fun X ↦ by
      calc
        star V * (V * X * star V) * V = (star V * V) * X * (star V * V) := by
            simp only [mul_assoc]
        _ = X := by rw [hV1V, one_mul, mul_one]
    right_inv := fun Y ↦ by
      calc
        V * (star V * Y * V) * star V = (V * star V) * Y * (V * star V) := by
            simp only [mul_assoc]
        _ = Y := by rw [hVV1, one_mul, mul_one]
    map_add' := toL.map_add'
    map_smul' := toL.map_smul'
    norm_map' := fun X ↦ hhom.norm_map_eq (fun X₁ X₂ hX ↦ by
      have h' := congrArg (fun M ↦ star V * M * V) hX
      have h1 : star V * toL X₁ * V = X₁ := by
        dsimp [toL]
        calc
          star V * (V * X₁ * star V) * V = (star V * V) * X₁ * (star V * V) := by
              simp only [mul_assoc]
          _ = X₁ := by rw [hV1V, one_mul, mul_one]
      have h2 : star V * toL X₂ * V = X₂ := by
        dsimp [toL]
        calc
          star V * (V * X₂ * star V) * V = (star V * V) * X₂ * (star V * V) := by
              simp only [mul_assoc]
          _ = X₂ := by rw [hV1V, one_mul, mul_one]
      exact h1.symm.trans (h'.trans h2)) X }

private noncomputable def unitaryTransposeConjEquiv {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let hVV1 : V * star V = 1 := Unitary.mul_star_self_of_mem hV
  let hV1V : star V * V = 1 := Unitary.star_mul_self_of_mem hV
  let toL : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun X ↦ V * Xᵀ * star V
      map_add' := fun X Y ↦ by simp [Matrix.transpose_add, mul_add, add_mul]
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, Matrix.transpose_smul]
        rw [mul_smul_comm, smul_mul_assoc] }
  let hanti : VonNeumannAlgebra.IsNonUnitalStarAntiHom toL := by
    refine ⟨fun X ↦ ?_, fun X Y ↦ ?_⟩
    · simp only [toL, LinearMap.coe_mk, AddHom.coe_mk, star_mul, star_star, mul_assoc]
      have hst : star (Xᵀ) = (star X)ᵀ := by
        ext i j
        simp [Matrix.star_apply]
      rw [hst]
    · simp only [toL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_mul]
      calc
        V * (Yᵀ * Xᵀ) * star V = V * Yᵀ * (star V * V) * Xᵀ * star V := by
            simp only [hV1V, mul_one, mul_assoc]
        _ = (V * Yᵀ * star V) * (V * Xᵀ * star V) := by simp only [mul_assoc]
  { toFun := fun X ↦ V * Xᵀ * star V
    invFun := fun Y ↦ (star V * Y * V)ᵀ
    left_inv := fun X ↦ by
      dsimp only
      have h : star V * (V * Xᵀ * star V) * V = Xᵀ := by
        calc
          star V * (V * Xᵀ * star V) * V = (star V * V) * Xᵀ * (star V * V) := by
              simp only [mul_assoc]
          _ = Xᵀ := by rw [hV1V, one_mul, mul_one]
      rw [h, Matrix.transpose_transpose]
    right_inv := fun Y ↦ by
      dsimp only
      rw [Matrix.transpose_transpose]
      calc
        V * (star V * Y * V) * star V = (V * star V) * Y * (V * star V) := by
            simp only [mul_assoc]
        _ = Y := by rw [hVV1, one_mul, mul_one]
    map_add' := toL.map_add'
    map_smul' := toL.map_smul'
    norm_map' := fun X ↦ hanti.norm_map_eq (fun X₁ X₂ hX ↦ by
      have h' := congrArg (fun M ↦ (star V * M * V)ᵀ) hX
      have h1 : (star V * toL X₁ * V)ᵀ = X₁ := by
        dsimp [toL]
        calc
          (star V * (V * X₁ᵀ * star V) * V)ᵀ = ((star V * V) * X₁ᵀ * (star V * V))ᵀ := by
              simp only [mul_assoc]
          _ = X₁ := by rw [hV1V, one_mul, mul_one, Matrix.transpose_transpose]
      have h2 : (star V * toL X₂ * V)ᵀ = X₂ := by
        dsimp [toL]
        calc
          (star V * (V * X₂ᵀ * star V) * V)ᵀ = ((star V * V) * X₂ᵀ * (star V * V))ᵀ := by
              simp only [mul_assoc]
          _ = X₂ := by rw [hV1V, one_mul, mul_one, Matrix.transpose_transpose]
      exact h1.symm.trans (h'.trans h2)) X }

/-- Matrix-valued specialization: a map
`U : LipschitzSum X₁ (Matrix (Fin n) (Fin n) ℂ) → LipschitzSum X₂ (Matrix (Fin n) (Fin n) ℂ)`
(`n ≥ 1`, under the L2 operator norm) is a unital surjective complex linear isometry if and
only if there exist a unitary matrix `V ∈ Matrix.unitaryGroup (Fin n) ℂ` and a surjective
isometry `φ : X₂ ≃ᵢ X₁` such that either `U F x = V * F (φ x) * V⁻¹` for all `F, x` or
`U F x = V * (F (φ x))ᵀ * V⁻¹` for all `F, x`. -/
theorem theorem_matrix_isometry {X₁ X₂ : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    {n : ℕ} [NeZero n]
    (U : LipschitzSum X₁ (Matrix (Fin n) (Fin n) ℂ) →
      LipschitzSum X₂ (Matrix (Fin n) (Fin n) ℂ)) :
    (∃ e : LipschitzSum X₁ (Matrix (Fin n) (Fin n) ℂ) ≃ₗᵢ[ℂ]
        LipschitzSum X₂ (Matrix (Fin n) (Fin n) ℂ),
      (⇑e = U) ∧ e 1 = 1) ↔
      ∃ (V : Matrix (Fin n) (Fin n) ℂ) (φ : X₂ ≃ᵢ X₁),
        V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
          ((∀ (F : LipschitzSum X₁ (Matrix (Fin n) (Fin n) ℂ)) (x : X₂),
              U F x = V * F (φ x) * V⁻¹) ∨
           (∀ (F : LipschitzSum X₁ (Matrix (Fin n) (Fin n) ℂ)) (x : X₂),
              U F x = V * (F (φ x))ᵀ * V⁻¹)) := by
  have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := ⟨⟨1, 0, one_ne_zero⟩⟩
  have hfac := isFactorCStarAlgebra_matrix n
  constructor
  · intro hU
    obtain ⟨ψ, φ, hψ1, hrep⟩ := (theorem_isometrydd hfac hfac U).mp hU
    obtain ⟨V, hV, hcases⟩ :=
      CStarAlgebra.exists_unitary_conj_or_transpose_of_matrix_linearIsometryEquiv ψ hψ1
    have hV_inv : star V = V⁻¹ :=
      (Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hV)).symm
    refine ⟨V, φ, hV, ?_⟩
    rcases hcases with hconj | htrans
    · exact Or.inl fun F x ↦ by rw [hrep F x, hconj (F (φ x)), hV_inv]
    · exact Or.inr fun F x ↦ by rw [hrep F x, htrans (F (φ x)), hV_inv]
  · rintro ⟨V, φ, hV, hcases⟩
    have hV_inv : V⁻¹ = star V :=
      Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hV)
    rcases hcases with hconj | htrans
    · let ψ : Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
        unitaryConjEquiv hV
      have hψ1 : ψ 1 = 1 := by
        change V * 1 * star V = 1
        rw [mul_one, Unitary.mul_star_self_of_mem hV]
      refine (theorem_isometrydd hfac hfac U).mpr ⟨ψ, φ, hψ1, fun F x ↦ ?_⟩
      change U F x = V * F (φ x) * star V
      rw [← hV_inv, hconj F x]
    · let ψ : Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
        unitaryTransposeConjEquiv hV
      have hψ1 : ψ 1 = 1 := by
        change V * (1 : Matrix (Fin n) (Fin n) ℂ)ᵀ * star V = 1
        rw [Matrix.transpose_one, mul_one, Unitary.mul_star_self_of_mem hV]
      refine (theorem_isometrydd hfac hfac U).mpr ⟨ψ, φ, hψ1, fun F x ↦ ?_⟩
      change U F x = V * (F (φ x))ᵀ * star V
      rw [← hV_inv, htrans F x]

end MatrixIsometry

section Witnesses

open scoped Matrix Matrix.Norms.L2Operator

@[instance_reducible]
private noncomputable def discreteBoolMetric : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun _ ↦ by simp) (fun a b ↦ by cases a <;> cases b <;> simp)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun _ ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦
      (by by_contra hne; simp [hne] at hy; linarith : x = y) ▸ hx⟩,
      fun _ ↦ isOpen_discrete _⟩)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

private lemma discreteBool_isLipschitz {E : Type*} [SeminormedAddCommGroup E] (g : Bool → E) :
    let _ := discreteBoolMetric
    Metric.IsLipschitz g := by
  let _ := discreteBoolMetric
  refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖g true - g false‖, norm_nonneg _, fun a b ↦ ?_⟩
  have htf : dist true false = (1 : ℝ) := rfl
  have hft : dist false true = (1 : ℝ) := rfl
  cases a <;> cases b <;> simp [dist_eq_norm, norm_sub_rev, htf, hft]

/-- Concrete non-degenerate witness on `Bool` and `Matrix (Fin 2) (Fin 2) ℂ`: flipping `Bool`
composed with unitary transpose conjugation by `V = !![0, 1; 1, 0]` defines a unital surjective
complex linear isometry on `LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ)` that satisfies the
matrix-isometry representation and is not representable by pure unitary conjugation without
transposition. -/
theorem matrixTwo_bool_transpose_isometry_witness :
    ∃ (m : MetricSpace Bool), let _ := m
      IsFactorCStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ) ∧
        ∃ (V : Matrix (Fin 2) (Fin 2) ℂ) (φ : Bool ≃ᵢ Bool)
          (U : LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ) →
            LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ)),
          V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
            φ ≠ IsometryEquiv.refl Bool ∧
            (∀ F x, U F x = V * (F (φ x))ᵀ * V⁻¹) ∧
            (∃ e : LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ) ≃ₗᵢ[ℂ]
                LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ),
              (⇑e = U) ∧ e 1 = 1) ∧
            ¬ ∃ (W : Matrix (Fin 2) (Fin 2) ℂ) (φ' : Bool ≃ᵢ Bool),
              W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
                ∀ F x, U F x = W * F (φ' x) * W⁻¹ := by
  refine ⟨discreteBoolMetric, ?_⟩
  let _ := discreteBoolMetric
  refine ⟨isFactorCStarAlgebra_matrix 2, ?_⟩
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![0, (1 : ℂ); 1, 0]
  have hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]
  have hV_inv : V⁻¹ = star V :=
    Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hV)
  let φ : Bool ≃ᵢ Bool :=
    { toFun := fun b ↦ !b
      invFun := fun b ↦ !b
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      isometry_toFun := isometry_iff_dist_eq.mpr fun a b ↦ by
        cases a <;> cases b <;> rfl }
  have hφ_ne : φ ≠ IsometryEquiv.refl Bool := fun h ↦ by
    have ht := DFunLike.congr_fun h true
    change false = true at ht
    cases ht
  let U : LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ) →
      LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ) := fun F ↦
    LipschitzSum.ofIsLipschitz (fun b ↦ V * (F (φ b))ᵀ * V⁻¹)
      (discreteBool_isLipschitz _)
  have hU_apply : ∀ F b, U F b = V * (F (φ b))ᵀ * V⁻¹ := fun F b ↦
    LipschitzSum.ofIsLipschitz_apply _ _ b
  have hex : ∃ e : LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ) ≃ₗᵢ[ℂ]
      LipschitzSum Bool (Matrix (Fin 2) (Fin 2) ℂ), (⇑e = U) ∧ e 1 = 1 :=
    (theorem_matrix_isometry U).mpr ⟨V, φ, hV, Or.inr hU_apply⟩
  refine ⟨V, φ, U, hV, hφ_ne, hU_apply, hex, ?_⟩
  rintro ⟨W, φ', hW, hconj⟩
  have hW_inv : W⁻¹ = star W :=
    Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hW)
  have hW_star_W : star W * W = 1 := Unitary.star_mul_self_of_mem hW
  let e01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 (1 : ℂ)
  let e10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 (1 : ℂ)
  have hrep : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      V * Xᵀ * star V = W * X * star W := fun X ↦ by
    have h1 := (hU_apply (LipschitzSum.const X) true).symm.trans
      (hconj (LipschitzSum.const X) true)
    simpa [LipschitzSum.const_apply, hV_inv, hW_inv] using h1
  have hmul : V * (e01 * e10)ᵀ * star V =
      (V * e01ᵀ * star V) * (V * e10ᵀ * star V) := by
    calc
      V * (e01 * e10)ᵀ * star V = W * (e01 * e10) * star W := hrep (e01 * e10)
      _ = W * e01 * (star W * W) * e10 * star W := by
          simp only [hW_star_W, mul_one, mul_assoc]
      _ = (W * e01 * star W) * (W * e10 * star W) := by simp only [mul_assoc]
      _ = (V * e01ᵀ * star V) * (V * e10ᵀ * star V) := by
          rw [← hrep e01, ← hrep e10]
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hmul
  have hV_star : star V = V := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V]
  rw [hV_star] at h11
  simp [V, e01, e10, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h11

end Witnesses

end Papers.arxiv_2106_11546
