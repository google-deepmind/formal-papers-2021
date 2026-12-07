module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshuo Guo, Fang-Wei Fu, "Polynomial-Time
   Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes", arXiv:2112.15466
   (v1), https://arxiv.org/abs/2112.15466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.InformationTheory.Coding.GabidulinDual
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral

import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Normal Basis Vectors, Moore Matrices, Gabidulin Codes, and Partial Circulant Matrices

This module formalizes Section 2 ("Preliminaries") of Wenshuo Guo and Fang-Wei Fu,
*Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes*
(`arXiv:2112.15466v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.frobPow`, `Papers.arxiv_2112_15466.frobPowVec`,
  `Papers.arxiv_2112_15466.frobPowMatrix`, `Papers.arxiv_2112_15466.frobPowCode`:
  Frobenius powers of scalars, vectors, matrices, and linear codes (`Section 2.2`, lines 138, 149).
* `Papers.arxiv_2112_15466.IsBasisVector`, `Papers.arxiv_2112_15466.normalBasisVector`,
  `Papers.arxiv_2112_15466.IsNormalBasisVector`,
  `Papers.arxiv_2112_15466.exists_isNormalBasisVector`: basis vectors and descending Frobenius
  normal basis vectors $(\alpha^{q^{m-1}}, \alpha^{q^{m-2}}, \dots, \alpha)$ of $E / F$.
* `Papers.arxiv_2112_15466.proposition1_part1_mooreMatrix_add`,
  `Papers.arxiv_2112_15466.proposition1_part2_mooreMatrix_mul`,
  `Papers.arxiv_2112_15466.proposition1_part3_mooreMatrix_normalForm`,
  `Papers.arxiv_2112_15466.proposition1_part4_rank_mooreMatrix`: algebraic properties,
  $\mathrm{GL}_n(F)$ normal form, and full row rank of Moore matrices.
* `Papers.arxiv_2112_15466.proposition2_mooreMatrix_decomposition`,
  `Papers.arxiv_2112_15466.proposition2_mooreMatrix_decomposition_unique`: base-field
  decomposition $M' = \mathrm{Mr}_k(\bm{a}) Q$ of Moore matrices over a basis vector $\bm{a}$.
* `Papers.arxiv_2112_15466.IsGeneratingVector`,
  `Papers.arxiv_2112_15466.IsStandardGeneratorMatrix`,
  `Papers.arxiv_2112_15466.remark1_gabidulin_rankMinDist_and_unique_decoding`,
  `Papers.arxiv_2112_15466.remark1_gabidulin_euclideanDual`: generating vectors, standard
  generator matrices, MRD minimum rank distance, unique decoding, and Euclidean duality.
* `Papers.arxiv_2112_15466.cyclicShiftRight`,
  `Papers.arxiv_2112_15466.partialCirculantMatrix`,
  `Papers.arxiv_2112_15466.partialCirculantMatrix_eq_rowCirculant`,
  `Papers.arxiv_2112_15466.partialCirculantMatrix_eq_submatrix_rowCirculant`,
  `Papers.arxiv_2112_15466.IsNormalBasisVector.partialCirculantMatrix_eq_mooreMatrix`,
  `Papers.arxiv_2112_15466.IsNormalBasisVector.rowCirculant_eq_mooreMatrix`: partial circulant
  matrices bridged to canonical `Matrix.rowCirculant` and the identity
  $\mathrm{Cir}_k(\bm{a}) = \mathrm{Mr}_k(\bm{a})$ for normal basis vectors $\bm{a}$.

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`, Section 2 `\label{section2}`):
  - Section 2.1 (lines 130–134): basis vectors and normal basis vectors.
  - Definition 1 (lines 137–147) and line 149: Moore matrices and Frobenius powers.
  - Proposition 1 (`\label{proposition5}`, lines 152–165): properties (1)–(4) of Moore matrices.
  - Proposition 2 (`\label{proposition3}`, lines 168–170): Moore matrix decomposition.
  - Definition 2 (`\label{gabidulin}`, lines 173–175) and Remark 1 (lines 177–179): Gabidulin
    codes, standard generator matrices, generating vectors, Euclidean dual, and MRD property.
  - Definition 3 (lines 182–184) and Remark 2 (lines 186–188): circulant and partial circulant
    matrices and $\mathrm{Cir}_k(\bm{a}) = \mathrm{Mr}_k(\bm{a})$ for normal basis vectors.
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. Section 2.2: Frobenius Powers of Scalars, Vectors, Matrices, and Linear Codes -/

section FrobeniusPowers

/-- The `i`-th `|F|`-Frobenius power $\alpha^{[i]} = \alpha^{|F|^i}$. -/
@[expose] def frobPow (F : Type*) [Fintype F] {E : Type*} [Pow E ℕ] (i : ℕ) (α : E) : E :=
  α ^ (Fintype.card F ^ i)

/-- Definitional unfolding of `frobPow`. -/
theorem frobPow_def (F : Type*) [Fintype F] {E : Type*} [Pow E ℕ] (i : ℕ) (α : E) :
    frobPow F i α = α ^ (Fintype.card F ^ i) := rfl

/-- The `0`-th Frobenius power is the identity. -/
@[simp]
theorem frobPow_zero (F : Type*) [Fintype F] {E : Type*} [Monoid E] (α : E) :
    frobPow F 0 α = α := by
  simp [frobPow_def]

/-- `frobPow` adds exponents under composition: `frobPow F i (frobPow F j α) = frobPow F (i + j) α`.
-/
theorem frobPow_add (F : Type*) [Fintype F] {E : Type*} [Monoid E] (i j : ℕ) (α : E) :
    frobPow F i (frobPow F j α) = frobPow F (i + j) α := by
  simp [frobPow_def, ← pow_mul, ← pow_add, mul_comm]

/-- Successor identity for `frobPow`. -/
theorem frobPow_succ (F : Type*) [Fintype F] {E : Type*} [Monoid E] (i : ℕ) (α : E) :
    frobPow F (i + 1) α = frobPow F 1 (frobPow F i α) := by
  rw [add_comm]
  exact (frobPow_add F 1 i α).symm

/-- Agreement of `frobPow F i α` with `(FiniteField.frobeniusAlgHom F E ^ i) α`. -/
theorem frobPow_eq_frobeniusAlgHom_pow (F : Type*) [Field F] [Fintype F] {E : Type*} [CommRing E]
    [Algebra F E] (i : ℕ) (α : E) :
    frobPow F i α = ((FiniteField.frobeniusAlgHom F E) ^ i) α := by
  rw [frobPow_def, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

/-- Over a finite extension `E / F`, raising to the `[E : F]`-th Frobenius power is the identity.
-/
theorem frobPow_finrank_eq_self (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
    [Algebra F E] (α : E) :
    frobPow F (Module.finrank F E) α = α := by
  let _ := Fintype.ofFinite E
  have _ : Module.Finite F E := Module.Finite.of_finite
  rw [frobPow_def, ← Module.card_eq_pow_finrank (K := F) (V := E), FiniteField.pow_card]

/-- `frobPow F i α = 0` holds if and only if `α = 0` over a field `E`. -/
@[simp]
theorem frobPow_eq_zero_iff (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] (i : ℕ)
    {α : E} :
    frobPow F i α = 0 ↔ α = 0 :=
  pow_eq_zero_iff (pow_ne_zero i Fintype.card_ne_zero)

/-- `frobPow F i` is injective on an `F`-algebra field `E`. -/
theorem frobPow_injective (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (i : ℕ) :
    Function.Injective (frobPow F (E := E) i) := by
  intro x y hxy
  have h : ((FiniteField.frobeniusAlgHom F E) ^ i) x =
      ((FiniteField.frobeniusAlgHom F E) ^ i) y := by
    simpa [frobPow_eq_frobeniusAlgHom_pow] using hxy
  exact (RingHom.injective ((FiniteField.frobeniusAlgHom F E) ^ i).toRingHom) h

/-- `frobPow F i` is surjective on a finite extension field `E / F`. -/
theorem frobPow_surjective (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
    [Algebra F E] (i : ℕ) :
    Function.Surjective (frobPow F (E := E) i) :=
  Finite.surjective_of_injective (frobPow_injective F i)

/-- The `i`-th entrywise Frobenius power $\bm{v}^{[i]}$ of a vector $\bm{v} : \iota \to E$. -/
@[expose] def frobPowVec (F : Type*) [Fintype F] {E ι : Type*} [Pow E ℕ] (i : ℕ)
    (v : ι → E) : ι → E :=
  fun j ↦ frobPow F i (v j)

/-- Definitional unfolding of `frobPowVec`. -/
theorem frobPowVec_def (F : Type*) [Fintype F] {E ι : Type*} [Pow E ℕ] (i : ℕ) (v : ι → E) :
    frobPowVec F i v = fun j ↦ frobPow F i (v j) := rfl

/-- Coordinate evaluation of `frobPowVec`. -/
@[simp, grind =]
theorem frobPowVec_apply (F : Type*) [Fintype F] {E ι : Type*} [Pow E ℕ] (i : ℕ) (v : ι → E)
    (j : ι) :
    frobPowVec F i v j = frobPow F i (v j) := rfl

/-- The `0`-th Frobenius power of a vector is itself. -/
@[simp]
theorem frobPowVec_zero (F : Type*) [Fintype F] {E ι : Type*} [Monoid E] (v : ι → E) :
    frobPowVec F 0 v = v := by
  ext j; simp

/-- Entrywise Frobenius power of the zero vector is zero. -/
@[simp]
theorem frobPowVec_zero_vec (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] (i : ℕ) :
    frobPowVec F i (0 : ι → E) = 0 := by
  ext j; simp

/-- `frobPowVec` distributes over addition over an `F`-algebra `E`. -/
theorem frobPowVec_add (F : Type*) [Field F] [Fintype F] {E ι : Type*} [CommRing E] [Algebra F E]
    (i : ℕ) (u v : ι → E) :
    frobPowVec F i (u + v) = frobPowVec F i u + frobPowVec F i v := by
  ext j
  simp [frobPowVec_apply, frobPow_eq_frobeniusAlgHom_pow, map_add]

/-- `frobPowVec` commutes with `frobPow`-twisted scalar multiplication. -/
theorem frobPowVec_smul (F : Type*) [Fintype F] {E ι : Type*} [CommMonoid E] (i : ℕ) (c : E)
    (v : ι → E) :
    frobPowVec F i (c • v) = frobPow F i c • frobPowVec F i v := by
  ext j
  simp [frobPowVec_apply, frobPow_def, mul_pow]

/-- `frobPowVec F i` is injective on `ι → E`. -/
theorem frobPowVec_injective (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E]
    [Algebra F E] (i : ℕ) :
    Function.Injective (frobPowVec F (E := E) (ι := ι) i) := by
  intro u v huv
  ext j
  exact frobPow_injective F i (congrFun huv j)

/-- Entrywise Frobenius power preserves vector rank weight over a finite extension `E / F`. -/
theorem rankWeight_frobPowVec (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E]
    [Finite E] [Algebra F E] (l : ℕ) (v : ι → E) :
    RankMetric.rankWeight F E (frobPowVec F l v) = RankMetric.rankWeight F E v := by
  let φ : E →ₐ[F] E := (FiniteField.frobeniusAlgHom F E) ^ l
  have hbij : Function.Bijective φ :=
    ⟨RingHom.injective φ.toRingHom, Finite.surjective_of_injective (RingHom.injective φ.toRingHom)⟩
  let e : E ≃ₐ[F] E := AlgEquiv.ofBijective φ hbij
  have hmap : RankMetric.colSupport F E (frobPowVec F l v) =
      (RankMetric.colSupport F E v).map e.toLinearMap := by
    have heq : frobPowVec F l v = fun j ↦ φ (v j) := by
      ext j
      simp [frobPowVec_apply, frobPow_eq_frobeniusAlgHom_pow, φ]
    rw [heq]
    apply le_antisymm
    · rw [RankMetric.colSupport_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, RankMetric.colSupport_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
  rw [RankMetric.rankWeight_def, hmap, LinearEquiv.finrank_map_eq, ← RankMetric.rankWeight_def]

/-- The `l`-th entrywise Frobenius power $M^{[l]}$ of a matrix $M \in \mathcal{M}_{\rho, \iota}(E)$.
-/
@[expose] def frobPowMatrix (F : Type*) [Fintype F] {E ρ ι : Type*} [Pow E ℕ] (l : ℕ)
    (M : Matrix ρ ι E) : Matrix ρ ι E :=
  Matrix.of fun i j ↦ frobPow F l (M i j)

/-- Definitional unfolding of `frobPowMatrix`. -/
theorem frobPowMatrix_def (F : Type*) [Fintype F] {E ρ ι : Type*} [Pow E ℕ] (l : ℕ)
    (M : Matrix ρ ι E) :
    frobPowMatrix F l M = Matrix.of fun i j ↦ frobPow F l (M i j) := rfl

/-- Entry evaluation of `frobPowMatrix`. -/
@[simp, grind =]
theorem frobPowMatrix_apply (F : Type*) [Fintype F] {E ρ ι : Type*} [Pow E ℕ] (l : ℕ)
    (M : Matrix ρ ι E) (i : ρ) (j : ι) :
    frobPowMatrix F l M i j = frobPow F l (M i j) := rfl

/-- Applying `frobPowMatrix F l` to `FiniteField.mooreMatrix F E k g` yields
`FiniteField.mooreMatrix F E k (frobPowVec F l g)`. -/
theorem frobPowMatrix_mooreMatrix (F : Type*) [Fintype F] {E : Type*} [Field E]
    (l k : ℕ) {n : ℕ} (g : Fin n → E) :
    frobPowMatrix F l (FiniteField.mooreMatrix F E k g) =
      FiniteField.mooreMatrix F E k (frobPowVec F l g) := by
  ext i j
  simp [frobPowMatrix_apply, FiniteField.mooreMatrix_apply, frobPowVec_apply, frobPow_def,
    ← pow_mul, ← pow_add, add_comm]

/-- The `l`-th Frobenius power $\mathcal{C}^{[l]} = \{\bm{v}^{[l]} : \bm{v} \in \mathcal{C}\}$ of
a linear code $\mathcal{C} \le E^\iota$. -/
@[expose] def frobPowCode (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Finite E]
    [Algebra F E] (l : ℕ) (C : TauCeti.LinearCode E ι) : TauCeti.LinearCode E ι where
  carrier := {w | ∃ v ∈ C, frobPowVec F l v = w}
  add_mem' := by
    rintro w₁ w₂ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
    exact ⟨v₁ + v₂, C.add_mem hv₁ hv₂, frobPowVec_add F l v₁ v₂⟩
  zero_mem' := ⟨0, C.zero_mem, frobPowVec_zero_vec F l⟩
  smul_mem' c w := by
    rintro ⟨v, hv, rfl⟩
    obtain ⟨c₀, rfl⟩ := frobPow_surjective F (E := E) l c
    exact ⟨c₀ • v, C.smul_mem c₀ hv, frobPowVec_smul F l c₀ v⟩

/-- Definitional unfolding of `frobPowCode`. -/
theorem frobPowCode_def (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Finite E]
    [Algebra F E] (l : ℕ) (C : TauCeti.LinearCode E ι) :
    (frobPowCode F l C : Set (ι → E)) = {w | ∃ v ∈ C, frobPowVec F l v = w} := rfl

/-- Membership characterization of `frobPowCode`. -/
@[simp, grind =]
theorem mem_frobPowCode_iff (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Finite E]
    [Algebra F E] {l : ℕ} {C : TauCeti.LinearCode E ι} {w : ι → E} :
    w ∈ frobPowCode F l C ↔ ∃ v ∈ C, frobPowVec F l v = w := Iff.rfl

end FrobeniusPowers

/-! ### 2. Section 2.1: Basis Vectors and Normal Basis Vectors -/

section BasisVectors

/-- A vector `a : Fin m → E` is a *basis vector* of the field extension `E / F` if its components
are `F`-linearly independent and span `E` over `F`. -/
@[expose] def IsBasisVector (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    (a : Fin m → E) : Prop :=
  LinearIndependent F a ∧ RankMetric.colSupport F E a = ⊤

/-- Definitional unfolding of `IsBasisVector`. -/
theorem isBasisVector_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    (a : Fin m → E) :
    IsBasisVector F a ↔ LinearIndependent F a ∧ RankMetric.colSupport F E a = ⊤ :=
  Iff.rfl

/-- Characterization of `IsBasisVector`. -/
@[simp, grind =]
theorem isBasisVector_iff (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} :
    IsBasisVector F a ↔ LinearIndependent F a ∧ RankMetric.colSupport F E a = ⊤ :=
  Iff.rfl

/-- Components of a basis vector are `F`-linearly independent. -/
theorem IsBasisVector.linearIndependent {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) :
    LinearIndependent F a :=
  ha.1

/-- The column support of a basis vector over `F` is the entire extension field `E`. -/
theorem IsBasisVector.colSupport_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) :
    RankMetric.colSupport F E a = ⊤ :=
  ha.2

/-- A basis vector `a : Fin m → E` has rank weight `m` over `F`. -/
theorem IsBasisVector.rankWeight_eq {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) :
    RankMetric.rankWeight F E a = m :=
  ((RankMetric.rankWeight_eq_card_iff_linearIndependent F a).mpr ha.1).trans
    (Fintype.card_fin m)

/-- The `F`-basis of `E` induced by a basis vector `a : Fin m → E`. -/
noncomputable def IsBasisVector.basis {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) :
    Module.Basis (Fin m) F E :=
  Module.Basis.mk ha.1 (by rw [← RankMetric.colSupport_def, ha.2])

/-- Coercion of `IsBasisVector.basis` to a function recovers `a`. -/
@[simp]
theorem IsBasisVector.coe_basis {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) :
    ⇑ha.basis = a :=
  Module.Basis.coe_mk ha.1 _

/-- Evaluating `IsBasisVector.basis` at `j : Fin m` returns `a j`. -/
@[simp]
theorem IsBasisVector.basis_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (j : Fin m) :
    ha.basis j = a j := by
  rw [ha.coe_basis]

/-- If `a : Fin m → E` is a basis vector of `E / F`, then `Module.finrank F E = m`. -/
theorem IsBasisVector.finrank_eq {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) :
    Module.finrank F E = m :=
  (Module.finrank_eq_card_basis ha.basis).trans (Fintype.card_fin m)

/-- The descending Frobenius tuple $(\alpha^{q^{m-1}}, \alpha^{q^{m-2}}, \dots, \alpha) \in E^m$
associated with $\alpha \in E$. -/
@[expose] def normalBasisVector (F : Type*) [Fintype F] {E : Type*} [Pow E ℕ] (m : ℕ)
    (α : E) : Fin m → E :=
  fun j ↦ frobPow F (m - 1 - (j : ℕ)) α

/-- Definitional unfolding of `normalBasisVector`. -/
theorem normalBasisVector_def (F : Type*) [Fintype F] {E : Type*} [Pow E ℕ] (m : ℕ) (α : E) :
    normalBasisVector F m α = fun j : Fin m ↦ frobPow F (m - 1 - (j : ℕ)) α :=
  rfl

/-- Coordinate evaluation of `normalBasisVector`. -/
@[simp, grind =]
theorem normalBasisVector_apply (F : Type*) [Fintype F] {E : Type*} [Pow E ℕ] (m : ℕ) (α : E)
    (j : Fin m) :
    normalBasisVector F m α j = frobPow F (m - 1 - (j : ℕ)) α :=
  rfl

/-- Reversing the ascending Frobenius orbit tuple `FiniteField.frobeniusOrbitTuple` yields
`normalBasisVector`. -/
theorem normalBasisVector_eq_frobeniusOrbitTuple_comp_revPerm (F : Type*) [Field F] [Fintype F]
    {E : Type*} [CommRing E] [Algebra F E] (m : ℕ) (α : E) :
    normalBasisVector F m α = FiniteField.frobeniusOrbitTuple F E m α ∘ Fin.revPerm := by
  ext j
  simp only [normalBasisVector_apply, Function.comp_apply, Fin.revPerm_apply,
    FiniteField.frobeniusOrbitTuple_apply, frobPow_def]
  have hj : m - 1 - (j : ℕ) = (j.rev : ℕ) := by
    rw [Fin.val_rev]
    omega
  rw [hj]

/-- A vector `a : Fin m → E` is a *normal basis vector* of `E / F` if it is a basis vector of
`E / F` of the form `normalBasisVector F m α = (α^{q^{m-1}}, α^{q^{m-2}}, …, α)` for some
nonzero `α ∈ E`. -/
@[expose] def IsNormalBasisVector (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m : ℕ} (a : Fin m → E) : Prop :=
  IsBasisVector F a ∧ ∃ α : E, α ≠ 0 ∧ a = normalBasisVector F m α

/-- Definitional unfolding of `IsNormalBasisVector`. -/
theorem isNormalBasisVector_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m : ℕ} (a : Fin m → E) :
    IsNormalBasisVector F a ↔
      IsBasisVector F a ∧ ∃ α : E, α ≠ 0 ∧ a = normalBasisVector F m α :=
  Iff.rfl

/-- Characterization of `IsNormalBasisVector`. -/
@[simp, grind =]
theorem isNormalBasisVector_iff (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m : ℕ} {a : Fin m → E} :
    IsNormalBasisVector F a ↔
      IsBasisVector F a ∧ ∃ α : E, α ≠ 0 ∧ a = normalBasisVector F m α :=
  Iff.rfl

/-- Every normal basis vector is a basis vector. -/
theorem IsNormalBasisVector.isBasisVector {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} {a : Fin m → E} (ha : IsNormalBasisVector F a) :
    IsBasisVector F a :=
  ha.1

/-- Every normal element `α ∈ E` over a finite field `F` generates a normal basis vector
`normalBasisVector F (Module.finrank F E) α`. -/
theorem isNormalBasisVector_normalBasisVector_of_isNormalElement (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Finite E] [Algebra F E] {α : E}
    (hα : FiniteField.IsNormalElement F α) :
    IsNormalBasisVector F (normalBasisVector F (Module.finrank F E) α) := by
  have hrev :=
    normalBasisVector_eq_frobeniusOrbitTuple_comp_revPerm F (Module.finrank F E) α
  have hα_li :
      LinearIndependent F (FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α) := by
    rwa [← FiniteField.isNormalElement_def]
  have hli : LinearIndependent F (normalBasisVector F (Module.finrank F E) α) := by
    rw [hrev]
    exact hα_li.comp Fin.revPerm Fin.revPerm.injective
  have hsupp : RankMetric.colSupport F E (normalBasisVector F (Module.finrank F E) α) = ⊤ := by
    rw [hrev, RankMetric.colSupport_comp_equiv, RankMetric.colSupport_def]
    exact (FiniteField.isNormalElement_iff_span_eq_top F).mp hα
  have hne : α ≠ 0 := by
    rintro rfl
    have htr := hα.trace_ne_zero F
    rw [map_zero] at htr
    exact htr rfl
  exact ⟨⟨hli, hsupp⟩, α, hne, rfl⟩

/-- Every finite field extension `E / F` admits a normal basis vector
`a : Fin (Module.finrank F E) → E`. -/
theorem exists_isNormalBasisVector (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] :
    ∃ a : Fin (Module.finrank F E) → E, IsNormalBasisVector F a := by
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement F E
  exact ⟨normalBasisVector F (Module.finrank F E) α,
    isNormalBasisVector_normalBasisVector_of_isNormalElement F hα⟩

/-- Every finite field extension `E / F` admits a basis vector
`a : Fin (Module.finrank F E) → E`. -/
theorem exists_isBasisVector (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] :
    ∃ a : Fin (Module.finrank F E) → E, IsBasisVector F a := by
  let _ := Fintype.ofFinite F
  obtain ⟨a, ha⟩ := exists_isNormalBasisVector F E
  exact ⟨a, ha.isBasisVector⟩

end BasisVectors

/-! ### 3. Section 2.2: Moore Matrices, Propositions 1 and 2, Definition 2, and Remark 1 -/

section MooreAndGabidulin

variable (F : Type*) [Field F] [Fintype F]

/-- The sum of two `k × n` Moore matrices is a `k × n` Moore matrix. -/
theorem proposition1_part1_mooreMatrix_add {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {A B : Matrix (Fin k) (Fin n) E}
    (hA : RankMetric.IsMooreMatrix F A) (hB : RankMetric.IsMooreMatrix F B) :
    RankMetric.IsMooreMatrix F (A + B) :=
  hA.add F hB

/-- The product of a `k × n` Moore matrix `M` over `E` and an `n × l` matrix `Q` over `F` is a
`k × l` Moore matrix. -/
theorem proposition1_part2_mooreMatrix_mul {E : Type*} [Field E] [Algebra F E] {k n l : ℕ}
    {M : Matrix (Fin k) (Fin n) E} (hM : RankMetric.IsMooreMatrix F M)
    (Q : Matrix (Fin n) (Fin l) F) :
    RankMetric.IsMooreMatrix F (M * Q.map (algebraMap F E)) :=
  hM.mul_map_algebraMap F Q

/-- For any `a : Fin n → E` of rank weight `l = rankWeight F E a`, there exist `a' : Fin l → E`
with `rankWeight F E a' = l` and an invertible matrix `Q ∈ GL_n(F)` such that `a = (a', 0) Q` and
`Mr_k(a) = [Mr_k(a') | 0] Q`. -/
theorem proposition1_part3_mooreMatrix_normalForm {E : Type*} [Field E] [Algebra F E] {n : ℕ}
    (k : ℕ) (a : Fin n → E) :
    ∃ (a' : Fin (RankMetric.rankWeight F E a) → E) (Q : Matrix (Fin n) (Fin n) F),
      IsUnit Q ∧ RankMetric.rankWeight F E a' = RankMetric.rankWeight F E a ∧
        a = RankMetric.padRightZero n a' ᵥ* Q.map (algebraMap F E) ∧
        FiniteField.mooreMatrix F E k a =
          RankMetric.padColsRightZero n (FiniteField.mooreMatrix F E k a') *
            Q.map (algebraMap F E) :=
  RankMetric.exists_mooreMatrix_padColsRightZero_mul_unit F k a

/-- For `k ≤ n` and `a : Fin n → E` of full rank weight `n`, the Moore matrix `Mr_k(a)` has rank
`k`. -/
theorem proposition1_part4_rank_mooreMatrix {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {a : Fin n → E} (ha : RankMetric.rankWeight F E a = n) (hk : k ≤ n) :
    (FiniteField.mooreMatrix F E k a).rank = k := by
  have hli : LinearIndependent F a := by
    rw [← RankMetric.rankWeight_eq_card_iff_linearIndependent, Fintype.card_fin]
    exact ha
  exact FiniteField.rank_mooreMatrix_of_le hk hli

/-- **Moore matrix decomposition**: if `a : Fin m → E` is a basis vector of `E / F`, then for any
`k × n` Moore matrix `M'`, there exists a base-field matrix `Q` over `F` such that
`M' = Mr_k(a) * Q`. -/
theorem proposition2_mooreMatrix_decomposition {E : Type*} [Field E] [Algebra F E] {m k n : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) {M' : Matrix (Fin k) (Fin n) E}
    (hM' : RankMetric.IsMooreMatrix F M') :
    ∃ Q : Matrix (Fin m) (Fin n) F,
      M' = FiniteField.mooreMatrix F E k a * Q.map (algebraMap F E) := by
  rcases hM' with ⟨a', rfl⟩
  obtain ⟨Q, _, hQ⟩ :=
    RankMetric.mooreMatrix_eq_mul_of_colSupport_eq_top F ha.colSupport_eq_top a'
  exact ⟨Q, hQ k⟩

/-- **Unique Moore matrix decomposition**: when `1 ≤ k` and `a : Fin m → E` is a basis vector of
`E / F`, the base-field matrix `Q` satisfying `M' = Mr_k(a) * Q` for a `k × n` Moore matrix `M'`
is unique. -/
theorem proposition2_mooreMatrix_decomposition_unique {E : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} (hk : 1 ≤ k) {a : Fin m → E} (ha : IsBasisVector F a)
    {M' : Matrix (Fin k) (Fin n) E} (hM' : RankMetric.IsMooreMatrix F M') :
    ∃! Q : Matrix (Fin m) (Fin n) F,
      M' = FiniteField.mooreMatrix F E k a * Q.map (algebraMap F E) := by
  rcases hM' with ⟨a', rfl⟩
  exact RankMetric.existsUnique_mooreMatrix_eq_mul_of_linearIndependent F hk
    ha.linearIndependent ha.colSupport_eq_top a'

/-- A vector `a : ι → E` is a *generating vector* of the `[n, k]` Gabidulin code `C` if `a` has
full rank weight `|ι|` over `F` and `C = gabidulinCode F a k`. -/
@[expose] def IsGeneratingVector {E ι : Type*} [Field E] [Algebra F E] [Fintype ι] (k : ℕ)
    (C : TauCeti.LinearCode E ι) (a : ι → E) : Prop :=
  RankMetric.rankWeight F E a = Fintype.card ι ∧ C = RankMetric.gabidulinCode F a k

/-- Definitional unfolding of `IsGeneratingVector`. -/
theorem isGeneratingVector_def {E ι : Type*} [Field E] [Algebra F E] [Fintype ι] (k : ℕ)
    (C : TauCeti.LinearCode E ι) (a : ι → E) :
    IsGeneratingVector F k C a ↔
      RankMetric.rankWeight F E a = Fintype.card ι ∧ C = RankMetric.gabidulinCode F a k :=
  Iff.rfl

/-- Characterization of `IsGeneratingVector`. -/
@[simp, grind =]
theorem isGeneratingVector_iff {E ι : Type*} [Field E] [Algebra F E] [Fintype ι] {k : ℕ}
    {C : TauCeti.LinearCode E ι} {a : ι → E} :
    IsGeneratingVector F k C a ↔
      RankMetric.rankWeight F E a = Fintype.card ι ∧ C = RankMetric.gabidulinCode F a k :=
  Iff.rfl

variable {F} in
/-- Every generating vector `a : ι → E` has full rank weight `Fintype.card ι`. -/
theorem IsGeneratingVector.rankWeight_eq {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {a : ι → E} (ha : IsGeneratingVector F k C a) :
    RankMetric.rankWeight F E a = Fintype.card ι :=
  ha.1

variable {F} in
/-- A generating vector `a` of `C` realizes `C = gabidulinCode F a k`. -/
theorem IsGeneratingVector.code_eq {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {a : ι → E} (ha : IsGeneratingVector F k C a) :
    C = RankMetric.gabidulinCode F a k :=
  ha.2

variable {F} in
/-- When `1 ≤ k`, every generating vector `a` of `C` is itself a codeword of `C`. -/
theorem IsGeneratingVector.mem_code {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {a : ι → E} (ha : IsGeneratingVector F k C a)
    (hk : 1 ≤ k) :
    a ∈ C := by
  rw [ha.code_eq]
  exact RankMetric.mem_gabidulinCode_self F hk a

variable {F} in
/-- When `1 ≤ k ≤ |ι|`, a code `C` admitting a generating vector is an `[n, k]` Gabidulin code. -/
theorem IsGeneratingVector.isGabidulinCode {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {a : ι → E} (ha : IsGeneratingVector F k C a)
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    RankMetric.IsGabidulinCode F k C :=
  ⟨hk1, hkn, a, ha.1, ha.2⟩

/-- A `k × n` matrix `G` is a *standard generator matrix* of `C` if `G = Mr_k(a)` for some
generating vector `a` of `C`. -/
@[expose] def IsStandardGeneratorMatrix {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) (G : Matrix (Fin k) (Fin n) E) : Prop :=
  ∃ a : Fin n → E, IsGeneratingVector F k C a ∧ G = FiniteField.mooreMatrix F E k a

/-- Definitional unfolding of `IsStandardGeneratorMatrix`. -/
theorem isStandardGeneratorMatrix_def {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) (G : Matrix (Fin k) (Fin n) E) :
    IsStandardGeneratorMatrix F C G ↔
      ∃ a : Fin n → E, IsGeneratingVector F k C a ∧ G = FiniteField.mooreMatrix F E k a :=
  Iff.rfl

/-- Characterization of `IsStandardGeneratorMatrix`. -/
@[simp, grind =]
theorem isStandardGeneratorMatrix_iff {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E} :
    IsStandardGeneratorMatrix F C G ↔
      ∃ a : Fin n → E, IsGeneratingVector F k C a ∧ G = FiniteField.mooreMatrix F E k a :=
  Iff.rfl

variable {F} in
/-- Every standard generator matrix is a Moore matrix. -/
theorem IsStandardGeneratorMatrix.isMooreMatrix {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : IsStandardGeneratorMatrix F C G) :
    RankMetric.IsMooreMatrix F G := by
  rcases hG with ⟨a, _, rfl⟩
  exact RankMetric.isMooreMatrix_mooreMatrix F a

variable {F} in
/-- Every standard generator matrix of `C` generates `C` as a linear code. -/
theorem IsStandardGeneratorMatrix.isGeneratorMatrix {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : IsStandardGeneratorMatrix F C G) :
    C.IsGeneratorMatrix G := by
  rcases hG with ⟨a, ⟨_, rfl⟩, rfl⟩
  exact RankMetric.isGeneratorMatrix_mooreMatrix F k a

variable {F} in
/-- When `k ≤ n`, the rows of any standard generator matrix are `E`-linearly independent. -/
theorem IsStandardGeneratorMatrix.linearIndependent_row {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : IsStandardGeneratorMatrix F C G) (hkn : k ≤ n) :
    LinearIndependent E G.row := by
  rcases hG with ⟨a, ⟨ha, _⟩, rfl⟩
  have ha_li : LinearIndependent F a :=
    (RankMetric.rankWeight_eq_card_iff_linearIndependent F a).mp ha
  exact FiniteField.linearIndependent_row_mooreMatrix hkn ha_li

variable {F} in
/-- When `k ≤ n`, any `k × n` standard generator matrix has rank `k`. -/
theorem IsStandardGeneratorMatrix.rank_eq {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : IsStandardGeneratorMatrix F C G) (hkn : k ≤ n) :
    G.rank = k := by
  rcases hG with ⟨a, ⟨ha, _⟩, rfl⟩
  exact proposition1_part4_rank_mooreMatrix F (by simpa [Fintype.card_fin] using ha) hkn

/-- An `[n, k]` Gabidulin code `C` has minimum rank distance `n - k + 1` and uniquely corrects up
to `⌊(n - k) / 2⌋` rank errors. -/
theorem remark1_gabidulin_rankMinDist_and_unique_decoding {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] {k : ℕ} {C : TauCeti.LinearCode E ι}
    (hC : RankMetric.IsGabidulinCode F k C) :
    RankMetric.rankMinDist F E C = Fintype.card ι - k + 1 ∧
      ∀ (r : ℕ), r ≤ (Fintype.card ι - k) / 2 →
        ∀ (y c₁ c₂ : ι → E), c₁ ∈ C → c₂ ∈ C →
          RankMetric.vectorRankDist F E y c₁ ≤ r →
          RankMetric.vectorRankDist F E y c₂ ≤ r → c₁ = c₂ := by
  refine ⟨hC.rankMinDist_eq F, fun r hr y c₁ c₂ hc₁ hc₂ hd₁ hd₂ ↦ ?_⟩
  exact hC.eq_of_vectorRankDist_le F (by omega) hc₁ hc₂ hd₁ hd₂

/-- An `[n, k]` Gabidulin code `C` (with `k < n`) has an `[n, n - k]` Gabidulin code as its
Euclidean dual, and admits a Moore parity-check matrix `FiniteField.mooreMatrix F E (n - k) b`
with `rankWeight F E b = n`. -/
theorem remark1_gabidulin_euclideanDual {E : Type*} [Field E] [Finite E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hC : RankMetric.IsGabidulinCode F k C)
    (hkn : k < n) :
    RankMetric.IsGabidulinCode F (n - k) C.euclideanDual ∧
      ∃ b : Fin n → E, RankMetric.rankWeight F E b = n ∧
        C.IsParityCheckMatrix (FiniteField.mooreMatrix F E (n - k) b) ∧
        C.euclideanDual = RankMetric.gabidulinCode F b (n - k) := by
  refine ⟨?_, hC.exists_mooreMatrix_isParityCheckMatrix F hkn⟩
  simpa [Fintype.card_fin] using hC.euclideanDual F (by simpa [Fintype.card_fin] using hkn)

end MooreAndGabidulin

/-! ### 4. Section 2.2: Definition 3 (Circulant and Partial Circulant Matrices) and Remark 2 -/

section CirculantMatrices

/-- Cyclic right shift of a length-`n` vector `a : Fin n → E`, sending index `0` to `a (n - 1)`
and index `j > 0` to `a (j - 1)`. -/
@[expose] def cyclicShiftRight {E : Type*} {n : ℕ} (a : Fin n → E) : Fin n → E :=
  fun j ↦ a ⟨((j : ℕ) + n - 1) % n, Nat.mod_lt _ j.pos⟩

/-- Definitional unfolding of `cyclicShiftRight`. -/
theorem cyclicShiftRight_def {E : Type*} {n : ℕ} (a : Fin n → E) :
    cyclicShiftRight a = fun j : Fin n ↦ a ⟨((j : ℕ) + n - 1) % n, Nat.mod_lt _ j.pos⟩ :=
  rfl

/-- Coordinate evaluation of `cyclicShiftRight`. -/
@[simp, grind =]
theorem cyclicShiftRight_apply {E : Type*} {n : ℕ} (a : Fin n → E) (j : Fin n) :
    cyclicShiftRight a j = a ⟨((j : ℕ) + n - 1) % n, Nat.mod_lt _ j.pos⟩ :=
  rfl

private lemma cyclicShiftRight_index_succ {n : ℕ} (i : ℕ) (j : Fin n) :
    ((((j : ℕ) + n - 1) % n) + n - i % n) % n = ((j : ℕ) + n - (i + 1) % n) % n := by
  have hn : 0 < n := j.pos
  have hj : (j : ℕ) < n := j.isLt
  have hr : i % n < n := Nat.mod_lt i hn
  have hmod_succ : (i + 1) % n = (i % n + 1) % n := by
    conv_lhs => rw [← Nat.div_add_mod i n]
    have hrew : n * (i / n) + i % n + 1 = (i % n + 1) + n * (i / n) := by omega
    rw [hrew, Nat.add_mul_mod_self_left]
  by_cases hj0 : (j : ℕ) = 0
  · have h1 : ((j : ℕ) + n - 1) % n = n - 1 := by
      rw [hj0, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (n - 1 + n - i % n) % n = n - 1 - i % n := by
      have hrew : n - 1 + n - i % n = (n - 1 - i % n) + n := by omega
      rw [hrew, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, hmod_succ, hj0, zero_add]
    by_cases hr1 : i % n + 1 < n
    · rw [Nat.mod_eq_of_lt hr1]
      have hrew : n - (i % n + 1) = n - 1 - i % n := by omega
      rw [hrew]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · have hr_eq : i % n + 1 = n := by omega
      rw [hr_eq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      omega
  · have h1 : ((j : ℕ) + n - 1) % n = (j : ℕ) - 1 := by
      have hrew : (j : ℕ) + n - 1 = ((j : ℕ) - 1) + n := by omega
      rw [hrew, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, hmod_succ]
    by_cases hr1 : i % n + 1 < n
    · rw [Nat.mod_eq_of_lt hr1]
      have hrew : (j : ℕ) - 1 + n - i % n = (j : ℕ) + n - (i % n + 1) := by omega
      rw [hrew]
    · have hr_eq : i % n + 1 = n := by omega
      rw [hr_eq, Nat.mod_self, Nat.sub_zero]
      have hrew : (j : ℕ) - 1 + n - i % n = j := by omega
      rw [hrew, Nat.add_mod_right]

/-- Iterating `cyclicShiftRight` `i` times shifts coordinates cyclically right by `i % n`. -/
theorem cyclicShiftRight_iterate_apply {E : Type*} {n : ℕ} (i : ℕ) (a : Fin n → E) (j : Fin n) :
    (cyclicShiftRight^[i] a) j = a ⟨((j : ℕ) + n - i % n) % n, Nat.mod_lt _ j.pos⟩ := by
  induction i generalizing j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  | succ i ih =>
    rw [Function.iterate_succ_apply', cyclicShiftRight_apply, ih]
    congr 1
    exact Fin.ext (cyclicShiftRight_index_succ i j)

/-- The `k × n` *partial circulant matrix* $\mathrm{Cir}_k(a)$ whose `i`-th row ($0 \le i < k$) is
obtained by cyclically shifting `a` to the right `i` times. -/
@[expose] def partialCirculantMatrix {E : Type*} (k : ℕ) {n : ℕ} (a : Fin n → E) :
    Matrix (Fin k) (Fin n) E :=
  Matrix.of fun (i : Fin k) (j : Fin n) ↦ (cyclicShiftRight^[(i : ℕ)] a) j

/-- Definitional unfolding of `partialCirculantMatrix`. -/
theorem partialCirculantMatrix_def {E : Type*} (k : ℕ) {n : ℕ} (a : Fin n → E) :
    partialCirculantMatrix k a =
      Matrix.of fun (i : Fin k) (j : Fin n) ↦ (cyclicShiftRight^[(i : ℕ)] a) j :=
  rfl

/-- Entrywise evaluation of `partialCirculantMatrix`. -/
@[simp, grind =]
theorem partialCirculantMatrix_apply {E : Type*} (k : ℕ) {n : ℕ} (a : Fin n → E)
    (i : Fin k) (j : Fin n) :
    partialCirculantMatrix k a i j = (cyclicShiftRight^[(i : ℕ)] a) j :=
  rfl

/-- The `i`-th row of `partialCirculantMatrix k a` is `cyclicShiftRight^[i] a`. -/
theorem partialCirculantMatrix_row {E : Type*} (k : ℕ) {n : ℕ} (a : Fin n → E) (i : Fin k) :
    (partialCirculantMatrix k a).row i = cyclicShiftRight^[(i : ℕ)] a :=
  rfl

/-- The first row of `partialCirculantMatrix (k + 1) a` is `a`. -/
@[simp]
theorem partialCirculantMatrix_row_zero {E : Type*} (k : ℕ) {n : ℕ} (a : Fin n → E) :
    (partialCirculantMatrix (k + 1) a).row 0 = a :=
  rfl

/-- Row `i + 1` of `partialCirculantMatrix k a` is the cyclic right shift of row `i`. -/
theorem partialCirculantMatrix_row_succ {E : Type*} {k n : ℕ} (a : Fin n → E) (i : ℕ)
    (hi : i + 1 < k) :
    (partialCirculantMatrix k a).row ⟨i + 1, hi⟩ =
      cyclicShiftRight ((partialCirculantMatrix k a).row ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  rw [partialCirculantMatrix_row, partialCirculantMatrix_row]
  exact Function.iterate_succ_apply' cyclicShiftRight i a

/-- The full `n × n` partial circulant matrix `partialCirculantMatrix n a` coincides with the
canonical right-shift row-circulant matrix `Matrix.rowCirculant a`. -/
theorem partialCirculantMatrix_eq_rowCirculant {E : Type*} {n : ℕ} (a : Fin n → E) :
    partialCirculantMatrix n a = Matrix.rowCirculant a := by
  ext i j
  rw [partialCirculantMatrix_apply, cyclicShiftRight_iterate_apply, Matrix.rowCirculant_apply]
  congr 1
  apply Fin.ext
  rw [Fin.sub_def, Nat.mod_eq_of_lt i.isLt]
  have hrew : (j : ℕ) + n - (i : ℕ) = n - (i : ℕ) + (j : ℕ) := by omega
  rw [hrew]

/-- For `k ≤ n`, `partialCirculantMatrix k a` consists of the first `k` rows of the canonical
row-circulant matrix `Matrix.rowCirculant a`. -/
theorem partialCirculantMatrix_eq_submatrix_rowCirculant {E : Type*} {k n : ℕ}
    (hkn : k ≤ n) (a : Fin n → E) :
    partialCirculantMatrix k a = (Matrix.rowCirculant a).submatrix (Fin.castLE hkn) id := by
  rw [← partialCirculantMatrix_eq_rowCirculant]
  rfl

/-- Row `i + 1` of `Matrix.rowCirculant a` is the cyclic right shift of row `i`. -/
theorem rowCirculant_row_succ {E : Type*} {n : ℕ} (a : Fin n → E) (i : ℕ) (hi : i + 1 < n) :
    (Matrix.rowCirculant a).row ⟨i + 1, hi⟩ =
      cyclicShiftRight ((Matrix.rowCirculant a).row ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  rw [← partialCirculantMatrix_eq_rowCirculant]
  exact partialCirculantMatrix_row_succ a i hi

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E] [Algebra F E]

/-- Applying the first Frobenius power to `normalBasisVector F (Module.finrank F E) α` equals
cyclically right-shifting `normalBasisVector F (Module.finrank F E) α` by one position. -/
theorem frobPowVec_one_normalBasisVector_eq_cyclicShiftRight (α : E) :
    frobPowVec F 1 (normalBasisVector F (Module.finrank F E) α) =
      cyclicShiftRight (normalBasisVector F (Module.finrank F E) α) := by
  let m := Module.finrank F E
  ext j
  have hj : (j : ℕ) < m := j.isLt
  simp only [frobPowVec_apply, normalBasisVector_apply, cyclicShiftRight_apply, frobPow_add]
  by_cases hj0 : (j : ℕ) = 0
  · have h1 : 1 + (m - 1 - (j : ℕ)) = m := by omega
    have h2 : ((j : ℕ) + m - 1) % m = m - 1 := by
      rw [hj0, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have h3 : m - 1 - (m - 1) = 0 := Nat.sub_self (m - 1)
    rw [h1, h2, h3, frobPow_finrank_eq_self, frobPow_zero]
  · have h2 : ((j : ℕ) + m - 1) % m = (j : ℕ) - 1 := by
      have hrew : (j : ℕ) + m - 1 = ((j : ℕ) - 1) + m := by omega
      rw [hrew, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h2]
    have h3 : 1 + (m - 1 - (j : ℕ)) = m - 1 - ((j : ℕ) - 1) := by omega
    rw [h3]

/-- Applying the `i`-th Frobenius power to `normalBasisVector F (Module.finrank F E) α` equals
iterating `cyclicShiftRight` `i` times. -/
theorem frobPowVec_normalBasisVector_eq_iterate_cyclicShiftRight (i : ℕ) (α : E) :
    frobPowVec F i (normalBasisVector F (Module.finrank F E) α) =
      (cyclicShiftRight^[i]) (normalBasisVector F (Module.finrank F E) α) := by
  induction i with
  | zero =>
    ext j
    simp
  | succ i ih =>
    have hcomp :
        frobPowVec F (i + 1) (normalBasisVector F (Module.finrank F E) α) =
          frobPowVec F i
            (frobPowVec F 1 (normalBasisVector F (Module.finrank F E) α)) := by
      ext j
      simp [frobPow_add, add_assoc]
    rw [hcomp, frobPowVec_one_normalBasisVector_eq_cyclicShiftRight]
    change cyclicShiftRight
        (frobPowVec F i (normalBasisVector F (Module.finrank F E) α)) =
      (cyclicShiftRight^[i + 1]) (normalBasisVector F (Module.finrank F E) α)
    rw [ih, Function.iterate_succ_apply']

/-- For any `α ∈ E`, the `k × m` partial circulant matrix induced by
`normalBasisVector F (Module.finrank F E) α` equals the `k × m` Moore matrix generated by it. -/
theorem partialCirculantMatrix_normalBasisVector_eq_mooreMatrix (k : ℕ) (α : E) :
    partialCirculantMatrix k (normalBasisVector F (Module.finrank F E) α) =
      FiniteField.mooreMatrix F E k (normalBasisVector F (Module.finrank F E) α) := by
  ext i j
  rw [partialCirculantMatrix_apply, ← frobPowVec_normalBasisVector_eq_iterate_cyclicShiftRight,
    frobPowVec_apply, frobPow_def, FiniteField.mooreMatrix_apply]

variable {F} in
/-- For every normal basis vector `a : Fin (Module.finrank F E) → E` of `E / F`, the `k × m`
partial circulant matrix induced by `a` equals the `k × m` Moore matrix generated by `a`. -/
theorem IsNormalBasisVector.partialCirculantMatrix_eq_mooreMatrix
    {a : Fin (Module.finrank F E) → E} (ha : IsNormalBasisVector F a) (k : ℕ) :
    partialCirculantMatrix k a = FiniteField.mooreMatrix F E k a := by
  rcases ha with ⟨_, α, _, rfl⟩
  exact partialCirculantMatrix_normalBasisVector_eq_mooreMatrix F k α

variable {F} in
/-- For every normal basis vector `a : Fin m → E` of `E / F`, the canonical `m × m` row-circulant
matrix `Matrix.rowCirculant a` equals the `m × m` Moore matrix `FiniteField.mooreMatrix F E m a`.
-/
theorem IsNormalBasisVector.rowCirculant_eq_mooreMatrix {m : ℕ}
    {a : Fin m → E} (ha : IsNormalBasisVector F a) :
    Matrix.rowCirculant a = FiniteField.mooreMatrix F E m a := by
  have hm : m = Module.finrank F E := ha.isBasisVector.finrank_eq.symm
  subst hm
  rw [← partialCirculantMatrix_eq_rowCirculant]
  exact ha.partialCirculantMatrix_eq_mooreMatrix (Module.finrank F E)

end CirculantMatrices

end Papers.arxiv_2112_15466
