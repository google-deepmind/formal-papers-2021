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

public import Papers.arxiv_2112_15466.QuadraticTSystem

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linearized System and Algorithm 1 for Recovering the Secret Matrix $T$

This module formalizes the linearized $T$-recovery system of Section 4.2 ("Recovering the secret
$T$", lines 283–319: Equation (4) `\label{equation2}`, Remark 3 `\label{remark1}`, the
minimal-dimension attack assumption, and Algorithm 1 `\label{algorithm1}`)
together with the Section 4.4 normal-basis circulant substitution for Algorithm 1 (line 351) of
Wenshuo Guo and Fang-Wei Fu, *Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem
Based on Gabidulin Codes* (`arXiv:2112.15466v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.linearizedTMap`,
  `Papers.arxiv_2112_15466.linearizedTSolutionSpace`,
  `Papers.arxiv_2112_15466.subfieldExpandedTMap`,
  `Papers.arxiv_2112_15466.ker_subfieldExpandedTMap`,
  `Papers.arxiv_2112_15466.subfieldExpandedTMap_dimensions`: the linearized matrix equation
  $G_{\mathrm{pub}} X^T M^T - \mathrm{Cir}_k(\bm{u}) Y^T M^T = 0$ and its base-field expansion
  over $F$ with $2 m n$ variables and $m k (n - k)$ equations.
* `Papers.arxiv_2112_15466.canonicalLinearizedSubspace`,
  `Papers.arxiv_2112_15466.finrank_canonicalLinearizedSubspace`,
  `Papers.arxiv_2112_15466.natCard_canonicalLinearizedSubspace`: the $m$-dimensional true-key
  subspace $\{(X, X T^T) \mid G_{\mathrm{pub}} X^T M^T - \mathrm{Cir}_k(\bm{u}) T X^T M^T = 0\}$.
* `Papers.arxiv_2112_15466.remark3_mem_linearizedTSolutionSpace_of_isQuadraticTSolution`,
  `Papers.arxiv_2112_15466.LinearizedSystemMinimalDimAssumption`,
  `Papers.arxiv_2112_15466.not_linearizedSystemMinimalDimAssumption_of_lt`,
  `Papers.arxiv_2112_15466.remark3_converse_of_minimalDimAssumption`: forward and converse
  quadratic-to-linearized correspondence, minimal-dimension assumption, and underdetermined
  rank-nullity obstruction when $k(n - k) + 1 < 2 n$.
* `Papers.arxiv_2112_15466.exists_nonzero_mem_ker_subfieldExpandedTMap`,
  `Papers.arxiv_2112_15466.unique_secret_T_of_nonzero_mem_ker_subfieldExpandedTMap`,
  `Papers.arxiv_2112_15466.algorithm1_unique_secret_T_recovery`,
  `Papers.arxiv_2112_15466.algorithm1_normalBasis_unique_secret_T_recovery`: existence of a
  nonzero solution over $F$ and unique recovery of $T$ from every nonzero solution $(X, Y)$ via
  $Y = X {T^*}^T$, including the Frobenius-free normal-basis circulant variant.

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`):
  - Section 4.2, lines 283–288, Equation (4): linearization $Y = X {T^*}^T$
    and Subfield Expanding Transform ($m k (n - k)$ equations in $2 m n$ variables over $F$).
  - Section 4.2, lines 289–291, Remark 3: $\ge q^m$ linearized solutions and
    unique recovery of $T = T^*$ from any nonzero solution when the solution count is $q^m$.
  - Section 4.2, lines 293, 300–319, Algorithm 1 (`\label{algorithm1}`, Equation (5)
    `\label{equation3}`): minimal-dimension assumption and $T$-recovering algorithm.
  - Section 4.4, line 351: normal-basis circulant substitution $M = \mathrm{Cir}_{n - k}(\bm{a})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. Section 4.2: Linearized System and Subfield Expanding Transform -/

section LinearizedSystem

private lemma map_algebraMap_mul_transpose {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {m n l : ℕ} (X : Matrix (Fin m) (Fin n) F) (Z : Matrix (Fin l) (Fin n) F) :
    ((X * Zᵀ).map (algebraMap F E))ᵀ = Z.map (algebraMap F E) * (X.map (algebraMap F E))ᵀ := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma finrank_map_of_injective {F V W : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (p : Submodule F V) {f : V →ₗ[F] W}
    (hf : Function.Injective f) :
    Module.finrank F (p.map f) = Module.finrank F p := by
  have hrange : p.map f = LinearMap.range (f.comp p.subtype) := by ext x; simp
  rw [hrange]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

/-- The `F`-linear map sending `(X, Y) ∈ M_{m, n}(F) × M_{m, n}(F)` to
`G_pub * Xᵀ * (Mr_{n - k}(a))ᵀ - Cir_k(u) * Yᵀ * (Mr_{n - k}(a))ᵀ ∈ M_{k, n - k}(E)`. -/
noncomputable def linearizedTMap (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) →ₗ[F]
      Matrix (Fin k) (Fin (n - k)) E :=
  (matrixTransposeSandwichLinearMap F G_pub (FiniteField.mooreMatrix F E (n - k) a)ᵀ).comp
      (LinearMap.fst F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) -
    (matrixTransposeSandwichLinearMap F (partialCirculantMatrix k u)
        (FiniteField.mooreMatrix F E (n - k) a)ᵀ).comp
      (LinearMap.snd F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F))

/-- Definitional unfolding of `linearizedTMap`. -/
theorem linearizedTMap_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E) :
    linearizedTMap F G_pub u a =
      (matrixTransposeSandwichLinearMap F G_pub (FiniteField.mooreMatrix F E (n - k) a)ᵀ).comp
          (LinearMap.fst F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) -
        (matrixTransposeSandwichLinearMap F (partialCirculantMatrix k u)
            (FiniteField.mooreMatrix F E (n - k) a)ᵀ).comp
          (LinearMap.snd F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) := by rfl

/-- Evaluation of `linearizedTMap` on `(X, Y)`. -/
@[simp, grind =]
theorem linearizedTMap_apply (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :
    linearizedTMap F G_pub u a p =
      G_pub * (p.1.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ -
        partialCirculantMatrix k u * (p.2.map (algebraMap F E))ᵀ *
          (FiniteField.mooreMatrix F E (n - k) a)ᵀ := by
  simp [linearizedTMap]

/-- The `F`-linear solution space `ker (linearizedTMap F G_pub u a)` of
`G_pub * Xᵀ * (Mr_{n - k}(a))ᵀ - Cir_k(u) * Yᵀ * (Mr_{n - k}(a))ᵀ = 0`. -/
noncomputable def linearizedTSolutionSpace (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    Submodule F (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :=
  LinearMap.ker (linearizedTMap F G_pub u a)

/-- Definitional unfolding of `linearizedTSolutionSpace`. -/
theorem linearizedTSolutionSpace_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    linearizedTSolutionSpace F G_pub u a = LinearMap.ker (linearizedTMap F G_pub u a) := by rfl

/-- Membership characterization of `linearizedTSolutionSpace`. -/
@[simp, grind =]
theorem mem_linearizedTSolutionSpace_iff (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} {G_pub : Matrix (Fin k) (Fin n) E} {u : Fin n → E} {a : Fin m → E}
    {p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F} :
    p ∈ linearizedTSolutionSpace F G_pub u a ↔
      G_pub * (p.1.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ -
        partialCirculantMatrix k u * (p.2.map (algebraMap F E))ᵀ *
          (FiniteField.mooreMatrix F E (n - k) a)ᵀ = 0 := by
  simp [linearizedTSolutionSpace]

/-- Equality-form characterization of `linearizedTSolutionSpace`. -/
theorem mem_linearizedTSolutionSpace_iff_eq (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} {G_pub : Matrix (Fin k) (Fin n) E} {u : Fin n → E} {a : Fin m → E}
    {p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F} :
    p ∈ linearizedTSolutionSpace F G_pub u a ↔
      G_pub * (p.1.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ =
        partialCirculantMatrix k u * (p.2.map (algebraMap F E))ᵀ *
          (FiniteField.mooreMatrix F E (n - k) a)ᵀ := by
  rw [mem_linearizedTSolutionSpace_iff, sub_eq_zero]

/-- Subfield-expanded `F`-linear map associated with `linearizedTMap F G_pub u a`, mapping the
`2 m n` base-field variables `(X, Y)` to `m k (n - k)` linear equations over `F`. -/
noncomputable def subfieldExpandedTMap {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) :
    (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) →ₗ[F]
      (Fin k × Fin (n - k) × Fin m → F) :=
  subfieldExpandMatrixLinearMap ha (linearizedTMap F G_pub u a)

/-- Definitional unfolding of `subfieldExpandedTMap`. -/
theorem subfieldExpandedTMap_def {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) :
    subfieldExpandedTMap ha G_pub u =
      subfieldExpandMatrixLinearMap ha (linearizedTMap F G_pub u a) := by rfl

/-- Coordinate evaluation of `subfieldExpandedTMap`. -/
@[simp, grind =]
theorem subfieldExpandedTMap_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F)
    (idx : Fin k × Fin (n - k) × Fin m) :
    subfieldExpandedTMap ha G_pub u p idx =
      ha.basis.repr (linearizedTMap F G_pub u a p idx.1 idx.2.1) idx.2.2 := by
  rw [subfieldExpandedTMap_def, subfieldExpandMatrixLinearMap_apply]

/-- `subfieldExpandedTMap ha G_pub u p = 0` holds if and only if `linearizedTMap F G_pub u a p = 0`.
-/
@[simp]
theorem subfieldExpandedTMap_eq_zero_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :
    subfieldExpandedTMap ha G_pub u p = 0 ↔ linearizedTMap F G_pub u a p = 0 :=
  subfieldExpandMatrixLinearMap_eq_zero_iff ha (linearizedTMap F G_pub u a) p

/-- The subfield-expanded `T`-recovery system over `F` has the exact same solution space as the
linearized matrix equation over `E`. -/
@[simp]
theorem ker_subfieldExpandedTMap {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) :
    LinearMap.ker (subfieldExpandedTMap ha G_pub u) = linearizedTSolutionSpace F G_pub u a :=
  ker_subfieldExpandMatrixLinearMap ha (linearizedTMap F G_pub u a)

/-- Variable and equation dimensions over `F` of `subfieldExpandedTMap`: `2 * m * n` variables and
`m * k * (n - k)` linear equations over `F`. -/
theorem subfieldExpandedTMap_dimensions (F : Type*) [Field F] (m k n : ℕ) :
    Module.finrank F (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) = 2 * m * n ∧
      Module.finrank F (Fin k × Fin (n - k) × Fin m → F) = m * k * (n - k) :=
  ⟨finrank_prod_matrix_fin F m n, finrank_pi_fin_prod_three F k (n - k) m⟩

/-- Rank-nullity lower bound `2 * m * n - m * k * (n - k) ≤ finrank` on the `F`-dimension of
`linearizedTSolutionSpace F G_pub u a` for any `F`-basis vector `a : Fin m → E`. -/
theorem sub_le_finrank_linearizedTSolutionSpace {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) :
    2 * m * n - m * k * (n - k) ≤ Module.finrank F (linearizedTSolutionSpace F G_pub u a) := by
  let f := subfieldExpandedTMap ha G_pub u
  have hdom_cod := subfieldExpandedTMap_dimensions F m k n
  have hrn := f.finrank_range_add_finrank_ker
  have hrle : Module.finrank F (LinearMap.range f) ≤ m * k * (n - k) := by
    simpa [hdom_cod.2] using (LinearMap.range f).finrank_le
  rw [hdom_cod.1, ker_subfieldExpandedTMap] at hrn
  omega

/-- The injective `F`-linear graph map `X ↦ (X, X * T_starᵀ)` embedding `M_{m, n}(F)` into
`M_{m, n}(F) × M_{m, n}(F)`. -/
def rightMulTransposeGraphLinearMap (F : Type*) [CommSemiring F] {m n : ℕ}
    (T_star : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin m) (Fin n) F →ₗ[F] (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) where
  toFun X := (X, X * T_starᵀ)
  map_add' X₁ X₂ := by ext <;> simp [Matrix.add_mul]
  map_smul' c X := by ext <;> simp [Matrix.smul_mul]

/-- Definitional unfolding of `rightMulTransposeGraphLinearMap`. -/
theorem rightMulTransposeGraphLinearMap_def (F : Type*) [CommSemiring F] {m n : ℕ}
    (T_star : Matrix (Fin n) (Fin n) F) :
    ⇑(rightMulTransposeGraphLinearMap F T_star) =
      fun X : Matrix (Fin m) (Fin n) F ↦ (X, X * T_starᵀ) := by rfl

/-- Evaluation of `rightMulTransposeGraphLinearMap`. -/
@[simp, grind =]
theorem rightMulTransposeGraphLinearMap_apply (F : Type*) [CommSemiring F] {m n : ℕ}
    (T_star : Matrix (Fin n) (Fin n) F) (X : Matrix (Fin m) (Fin n) F) :
    rightMulTransposeGraphLinearMap F T_star X = (X, X * T_starᵀ) := by rfl

/-- `rightMulTransposeGraphLinearMap F T_star` is injective for every `T_star`. -/
theorem rightMulTransposeGraphLinearMap_injective (F : Type*) [CommSemiring F] {m n : ℕ}
    (T_star : Matrix (Fin n) (Fin n) F) :
    Function.Injective (rightMulTransposeGraphLinearMap F (m := m) T_star) :=
  fun _ _ h ↦ (Prod.mk.inj h).1

/-- Substituting `Y = X * T_starᵀ` into `linearizedTMap` recovers the quadratic left-hand side
`(G_pub - Cir_k(u) * T_star) * (Mr_{n - k}(a) * X)ᵀ`. -/
theorem linearizedTMap_graph_eq (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (X : Matrix (Fin m) (Fin n) F) (T_star : Matrix (Fin n) (Fin n) F) :
    linearizedTMap F G_pub u a (X, X * T_starᵀ) =
      (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) *
        (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ := by
  rw [linearizedTMap_apply, unmasked_mul_moore_transpose_eq_expanded]
  dsimp only
  simp only [map_algebraMap_mul_transpose X T_star, Matrix.mul_assoc]

/-- The canonical `F`-subspace of `linearizedTSolutionSpace F G_pub u a` consisting of solutions
of the form `(X, X * Tᵀ)`. -/
noncomputable def canonicalLinearizedSubspace (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) (T : Matrix (Fin n) (Fin n) F) :
    Submodule F (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :=
  ((linearizedTSolutionSpace F G_pub u a).comap (rightMulTransposeGraphLinearMap F T)).map
    (rightMulTransposeGraphLinearMap F T)

/-- Definitional unfolding of `canonicalLinearizedSubspace`. -/
theorem canonicalLinearizedSubspace_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) (T : Matrix (Fin n) (Fin n) F) :
    canonicalLinearizedSubspace F G_pub u a T =
      ((linearizedTSolutionSpace F G_pub u a).comap (rightMulTransposeGraphLinearMap F T)).map
        (rightMulTransposeGraphLinearMap F T) := by rfl

/-- Membership characterization of `canonicalLinearizedSubspace`. -/
@[simp, grind =]
theorem mem_canonicalLinearizedSubspace_iff (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} {G_pub : Matrix (Fin k) (Fin n) E} {u : Fin n → E} {a : Fin m → E}
    {T : Matrix (Fin n) (Fin n) F}
    {p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F} :
    p ∈ canonicalLinearizedSubspace F G_pub u a T ↔
      p ∈ linearizedTSolutionSpace F G_pub u a ∧ p.2 = p.1 * Tᵀ := by
  rw [canonicalLinearizedSubspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨hX, rfl⟩
  · rintro ⟨hp, hp2⟩
    refine ⟨p.1, ?_, Prod.ext rfl hp2.symm⟩
    change (p.1, p.1 * Tᵀ) ∈ linearizedTSolutionSpace F G_pub u a
    rwa [← hp2]

/-- `canonicalLinearizedSubspace F G_pub u a T` is always an `F`-subspace of
`linearizedTSolutionSpace F G_pub u a`. -/
theorem canonicalLinearizedSubspace_le (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) (T : Matrix (Fin n) (Fin n) F) :
    canonicalLinearizedSubspace F G_pub u a T ≤ linearizedTSolutionSpace F G_pub u a :=
  fun _ hp ↦ ((mem_canonicalLinearizedSubspace_iff F).mp hp).1

/-- For a valid Lau-Tan key pair, `rightMulTransposeGraphLinearMap F T` maps
`dualMooreNullspace F (S * G) a` onto `canonicalLinearizedSubspace F G_pub u a T`. -/
theorem map_dualMooreNullspace_eq_canonicalLinearizedSubspace {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (a : Fin m → E) :
    (dualMooreNullspace F (S * G) a).map (rightMulTransposeGraphLinearMap F T) =
      canonicalLinearizedSubspace F G_pub u a T := by
  rw [canonicalLinearizedSubspace_def]
  congr 1
  ext X
  rw [Submodule.mem_comap, rightMulTransposeGraphLinearMap_apply, linearizedTSolutionSpace_def,
    LinearMap.mem_ker, linearizedTMap_graph_eq,
    ← isQuadraticTSolution_slice_T_iff_mem_dualMooreNullspace hkey a X, isQuadraticTSolution_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hkey.isUnit_T, h⟩⟩

/-- For a valid Lau-Tan key pair and `F`-basis vector `a : Fin m → E`, the true-key subspace
`canonicalLinearizedSubspace F G_pub u a T` has `F`-dimension `m`. -/
theorem finrank_canonicalLinearizedSubspace {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    Module.finrank F (canonicalLinearizedSubspace F G_pub u a T) = m := by
  rw [← map_dualMooreNullspace_eq_canonicalLinearizedSubspace hkey a,
    finrank_map_of_injective _ (rightMulTransposeGraphLinearMap_injective F T)]
  exact finrank_dualMooreNullspace F hkey.isGabidulinCode hkey.k_lt_n hkey.isGeneratorMatrix_mul ha

/-- Exact cardinality `Nat.card E = Nat.card F ^ m` of `canonicalLinearizedSubspace F G_pub u a T`
for a valid Lau-Tan key pair and `F`-basis vector `a : Fin m → E`. -/
theorem natCard_canonicalLinearizedSubspace {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    Nat.card (canonicalLinearizedSubspace F G_pub u a T) = Nat.card E ∧
      Nat.card (canonicalLinearizedSubspace F G_pub u a T) = Nat.card F ^ m := by
  have _ : Module.Finite F E := Module.Finite.of_basis ha.basis
  have hpow : Nat.card (canonicalLinearizedSubspace F G_pub u a T) = Nat.card F ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := canonicalLinearizedSubspace F G_pub u a T),
      finrank_canonicalLinearizedSubspace hkey ha]
  refine ⟨hpow.trans ?_, hpow⟩
  rw [Module.natCard_eq_pow_finrank (K := F) (V := E), ha.finrank_eq]

end LinearizedSystem

/-! ### 2. Section 4.2: Quadratic-Linearized Correspondence, Minimal Dimension, and Recovery -/

section Remark3AndAlgorithm1

/-- Every solution `(X, T_star)` of the quadratic system yields a solution `(X, X * T_starᵀ)` of
the linearized system. -/
theorem remark3_mem_linearizedTSolutionSpace_of_isQuadraticTSolution {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m k n : ℕ} {G_pub : Matrix (Fin k) (Fin n) E}
    {u : Fin n → E} {a : Fin m → E} {X : Matrix (Fin m) (Fin n) F}
    {T_star : Matrix (Fin n) (Fin n) F} (h : IsQuadraticTSolution F G_pub u a X T_star) :
    (X, X * T_starᵀ) ∈ linearizedTSolutionSpace F G_pub u a := by
  rw [linearizedTSolutionSpace_def, LinearMap.mem_ker, linearizedTMap_graph_eq]
  exact h.mul_eq_zero

/-- For invertible `T_star`, `(X, X * T_starᵀ)` lies in `linearizedTSolutionSpace F G_pub u a` if
and only if `IsQuadraticTSolution F G_pub u a X T_star`. -/
theorem graph_mem_linearizedTSolutionSpace_iff_isQuadraticTSolution {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) (a : Fin m → E) (X : Matrix (Fin m) (Fin n) F)
    {T_star : Matrix (Fin n) (Fin n) F} (hT : IsUnit T_star) :
    (X, X * T_starᵀ) ∈ linearizedTSolutionSpace F G_pub u a ↔
      IsQuadraticTSolution F G_pub u a X T_star := by
  rw [linearizedTSolutionSpace_def, LinearMap.mem_ker, linearizedTMap_graph_eq,
    isQuadraticTSolution_iff]
  exact ⟨fun h ↦ ⟨hT, h⟩, fun h ↦ h.2⟩

/-- For any valid Lau-Tan key pair and `F`-basis vector `a : Fin m → E`, the linearized solution
space has `F`-dimension at least `m`. -/
theorem finrank_linearizedTSolutionSpace_ge {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    m ≤ Module.finrank F (linearizedTSolutionSpace F G_pub u a) := by
  calc m = Module.finrank F (canonicalLinearizedSubspace F G_pub u a T) :=
        (finrank_canonicalLinearizedSubspace hkey ha).symm
    _ ≤ Module.finrank F (linearizedTSolutionSpace F G_pub u a) :=
        Submodule.finrank_mono (canonicalLinearizedSubspace_le F G_pub u a T)

/-- For any valid Lau-Tan key pair and `F`-basis vector `a : Fin m → E`, the linearized solution
space contains at least `Nat.card E = Nat.card F ^ m` solutions. -/
theorem natCard_linearizedTSolutionSpace_ge {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    Nat.card E ≤ Nat.card (linearizedTSolutionSpace F G_pub u a) ∧
      Nat.card F ^ m ≤ Nat.card (linearizedTSolutionSpace F G_pub u a) := by
  have _ : Module.Finite F E := Module.Finite.of_basis ha.basis
  have hpow : Nat.card F ^ m ≤ Nat.card (linearizedTSolutionSpace F G_pub u a) := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := linearizedTSolutionSpace F G_pub u a)]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (Nat.card_pos.ne'))
      (finrank_linearizedTSolutionSpace_ge hkey ha)
  refine ⟨?_, hpow⟩
  rwa [Module.natCard_eq_pow_finrank (K := F) (V := E), ha.finrank_eq]

/-- Attack assumption asserting that the `F`-linear solution space of the linearized `T`-recovery
system has minimal possible `F`-dimension (`≤ m`). -/
def LinearizedSystemMinimalDimAssumption (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) : Prop :=
  Module.finrank F (linearizedTSolutionSpace F G_pub u a) ≤ m

/-- Definitional unfolding of `LinearizedSystemMinimalDimAssumption`. -/
theorem linearizedSystemMinimalDimAssumption_def (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    LinearizedSystemMinimalDimAssumption F G_pub u a ↔
      Module.finrank F (linearizedTSolutionSpace F G_pub u a) ≤ m := by rfl

/-- Characterization of `LinearizedSystemMinimalDimAssumption`. -/
@[simp, grind =]
theorem linearizedSystemMinimalDimAssumption_iff (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} {G_pub : Matrix (Fin k) (Fin n) E} {u : Fin n → E}
    {a : Fin m → E} :
    LinearizedSystemMinimalDimAssumption F G_pub u a ↔
      Module.finrank F (linearizedTSolutionSpace F G_pub u a) ≤ m := by rfl

/-- In the underdetermined parameter regime `0 < m` and `k * (n - k) + 1 < 2 * n`, rank-nullity
forces `m < Module.finrank F (linearizedTSolutionSpace F G_pub u a)`, so
`LinearizedSystemMinimalDimAssumption F G_pub u a` cannot hold for any `(G_pub, u)` — confirming
why cryptographic parameters satisfy `m * k * (n - k) ≥ 2 * m * n`. -/
theorem not_linearizedSystemMinimalDimAssumption_of_lt {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m k n : ℕ} (hm : 0 < m) (hunder : k * (n - k) + 1 < 2 * n)
    {a : Fin m → E} (ha : IsBasisVector F a) (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) :
    m < Module.finrank F (linearizedTSolutionSpace F G_pub u a) ∧
      ¬ LinearizedSystemMinimalDimAssumption F G_pub u a := by
  have hle := sub_le_finrank_linearizedTSolutionSpace ha G_pub u
  have hmul : m * (k * (n - k) + 2) ≤ m * (2 * n) := Nat.mul_le_mul_left m (by omega)
  have hlt : m < 2 * m * n - m * k * (n - k) := by
    have h1 : m * k * (n - k) + 2 * m ≤ 2 * m * n := by
      calc m * k * (n - k) + 2 * m = m * (k * (n - k) + 2) := by ring
        _ ≤ m * (2 * n) := hmul
        _ = 2 * m * n := by ring
    omega
  have hfin_gt : m < Module.finrank F (linearizedTSolutionSpace F G_pub u a) :=
    lt_of_lt_of_le hlt hle
  exact ⟨hfin_gt, by rw [linearizedSystemMinimalDimAssumption_iff]; omega⟩

/-- Under a valid Lau-Tan key pair and `F`-basis vector `a`, the minimal-dimension assumption
holds if and only if `Module.finrank F (linearizedTSolutionSpace F G_pub u a) = m`. -/
theorem linearizedSystemMinimalDimAssumption_iff_finrank_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    LinearizedSystemMinimalDimAssumption F G_pub u a ↔
      Module.finrank F (linearizedTSolutionSpace F G_pub u a) = m := by
  rw [linearizedSystemMinimalDimAssumption_iff]
  exact ⟨fun hle ↦ le_antisymm hle (finrank_linearizedTSolutionSpace_ge hkey ha), le_of_eq⟩

/-- Under a valid Lau-Tan key pair and `F`-basis vector `a`, the minimal-dimension assumption
holds if and only if the linearized system has exactly `Nat.card E` (`= Nat.card F ^ m`)
solutions. -/
theorem linearizedSystemMinimalDimAssumption_iff_natCard_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    LinearizedSystemMinimalDimAssumption F G_pub u a ↔
      Nat.card (linearizedTSolutionSpace F G_pub u a) = Nat.card E := by
  have _ : Module.Finite F E := Module.Finite.of_basis ha.basis
  rw [linearizedSystemMinimalDimAssumption_iff_finrank_eq hkey ha,
    Module.natCard_eq_pow_finrank (K := F) (V := linearizedTSolutionSpace F G_pub u a),
    Module.natCard_eq_pow_finrank (K := F) (V := E), ha.finrank_eq]
  exact (Nat.pow_right_injective (Nat.succ_le_of_lt (Finite.one_lt_card (α := F)))).eq_iff.symm

/-- Under a valid Lau-Tan key pair and `F`-basis vector `a`, the minimal-dimension assumption
holds if and only if `canonicalLinearizedSubspace F G_pub u a T = linearizedTSolutionSpace ...`. -/
theorem linearizedSystemMinimalDimAssumption_iff_canonical_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    LinearizedSystemMinimalDimAssumption F G_pub u a ↔
      canonicalLinearizedSubspace F G_pub u a T = linearizedTSolutionSpace F G_pub u a := by
  rw [linearizedSystemMinimalDimAssumption_iff_finrank_eq hkey ha]
  constructor
  · intro hfin
    refine Submodule.eq_of_le_of_finrank_eq (canonicalLinearizedSubspace_le F G_pub u a T) ?_
    rw [finrank_canonicalLinearizedSubspace hkey ha, hfin]
  · intro heq
    rw [← heq, finrank_canonicalLinearizedSubspace hkey ha]

/-- **Converse of the quadratic-to-linearized correspondence**: when the linearized system has
exact `F`-dimension `m` (`Nat.card E` solutions), every solution `(X, Y)` of the linearized system
satisfies `Y = X * Tᵀ` and comes from a quadratic solution `(X, T)` on the `T_star = T` slice. -/
theorem remark3_converse_of_minimalDimAssumption {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a)
    (hassump : LinearizedSystemMinimalDimAssumption F G_pub u a)
    {X Y : Matrix (Fin m) (Fin n) F}
    (hmem : (X, Y) ∈ linearizedTSolutionSpace F G_pub u a) :
    Y = X * Tᵀ ∧ IsQuadraticTSolution F G_pub u a X T := by
  have heq := (linearizedSystemMinimalDimAssumption_iff_canonical_eq hkey ha).mp hassump
  have hcan : (X, Y) ∈ canonicalLinearizedSubspace F G_pub u a T := heq.symm ▸ hmem
  have hY : Y = X * Tᵀ := ((mem_canonicalLinearizedSubspace_iff F).mp hcan).2
  refine ⟨hY, ?_⟩
  refine (graph_mem_linearizedTSolutionSpace_iff_isQuadraticTSolution G_pub u a X
    hkey.isUnit_T).mp ?_
  rwa [← hY]

/-- For any valid Lau-Tan key pair and `F`-basis vector `a : Fin m → E`, the subfield-expanded
linear system `subfieldExpandedTMap ha G_pub u` admits a nonzero solution `(X, Y) ≠ 0`. -/
theorem exists_nonzero_mem_ker_subfieldExpandedTMap {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    ∃ p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F,
      p ∈ LinearMap.ker (subfieldExpandedTMap ha G_pub u) ∧ p ≠ 0 := by
  have hm_pos : 0 < m := by
    have hk := hkey.k_pos
    have hkn := hkey.k_lt_n
    have hnm := hkey.le_of_isBasisVector ha
    omega
  have hfin_pos : 0 < Module.finrank F (LinearMap.ker (subfieldExpandedTMap ha G_pub u)) := by
    rw [ker_subfieldExpandedTMap]
    exact lt_of_lt_of_le hm_pos (finrank_linearizedTSolutionSpace_ge hkey ha)
  have hne_bot : LinearMap.ker (subfieldExpandedTMap ha G_pub u) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin_pos
    exact Nat.lt_irrefl 0 hfin_pos
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne_bot

/-- Under `LinearizedSystemMinimalDimAssumption`, for **every** nonzero solution `(X, Y)` of the
subfield-expanded linear system `subfieldExpandedTMap ha G_pub u`:
1. `X ≠ 0`, the columns of `X` are `F`-linearly independent, and `X.rank = n`;
2. `T` is the **unique** matrix `T_star : Matrix (Fin n) (Fin n) F` satisfying `Y = X * T_starᵀ`. -/
theorem unique_secret_T_of_nonzero_mem_ker_subfieldExpandedTMap {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a)
    (hassump : LinearizedSystemMinimalDimAssumption F G_pub u a)
    {X Y : Matrix (Fin m) (Fin n) F}
    (hker : (X, Y) ∈ LinearMap.ker (subfieldExpandedTMap ha G_pub u))
    (hne : (X, Y) ≠ 0) :
    X ≠ 0 ∧ LinearIndependent F X.col ∧ X.rank = n ∧
      (∃! T_star : Matrix (Fin n) (Fin n) F, Y = X * T_starᵀ) ∧
      (∀ T_star : Matrix (Fin n) (Fin n) F, Y = X * T_starᵀ → T_star = T) := by
  rw [ker_subfieldExpandedTMap] at hker
  obtain ⟨hY, hsol⟩ := remark3_converse_of_minimalDimAssumption hkey ha hassump hker
  have hX : X ≠ 0 := by
    rintro rfl
    rw [Matrix.zero_mul] at hY
    exact hne (Prod.ext rfl hY)
  obtain ⟨hcol, hrow, hrk, _⟩ :=
    linearIndependent_col_and_rank_of_isQuadraticTSolution_slice_T hkey ha hsol hX
  have huniq : ∀ T_star : Matrix (Fin n) (Fin n) F, Y = X * T_starᵀ → T_star = T := by
    intro T_star hT_star
    have hmul : T_star * Xᵀ = T * Xᵀ := by
      have ht := congrArg Matrix.transpose (hT_star.symm.trans hY)
      simpa [Matrix.transpose_mul] using ht
    exact eq_of_mul_eq_mul_of_linearIndependent_row hrow hmul
  exact ⟨hX, hcol, hrk, ⟨T, hY, huniq⟩, huniq⟩

/-- **Complete correctness of the `T`-recovering linear-system reduction**: given a valid Lau-Tan
key pair `IsLauTanKeyPair F g S G T u G_pub`, an `F`-basis vector `a : Fin m → E`, and
`LinearizedSystemMinimalDimAssumption F G_pub u a`:
1. Every `(X, Y)` in the linearized solution space satisfies `Y = X * Tᵀ` and
   `IsQuadraticTSolution F G_pub u a X T`;
2. The subfield-expanded linear system over `F` admits a nonzero solution `(X, Y) ≠ 0`;
3. For every nonzero solution `(X, Y)` of the subfield-expanded system, `X ≠ 0`, `X.rank = n`
   (`LinearIndependent F X.col`), and `T` is the unique matrix `T_star` solving `Y = X * T_starᵀ`.
-/
theorem algorithm1_unique_secret_T_recovery {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a)
    (hassump : LinearizedSystemMinimalDimAssumption F G_pub u a) :
    (∀ X Y : Matrix (Fin m) (Fin n) F,
      (X, Y) ∈ linearizedTSolutionSpace F G_pub u a →
        Y = X * Tᵀ ∧ IsQuadraticTSolution F G_pub u a X T) ∧
    (∃ p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F,
      p ∈ LinearMap.ker (subfieldExpandedTMap ha G_pub u) ∧ p ≠ 0) ∧
    (∀ X Y : Matrix (Fin m) (Fin n) F,
      (X, Y) ∈ LinearMap.ker (subfieldExpandedTMap ha G_pub u) → (X, Y) ≠ 0 →
        X ≠ 0 ∧ LinearIndependent F X.col ∧ X.rank = n ∧
          (∃! T_star : Matrix (Fin n) (Fin n) F, Y = X * T_starᵀ) ∧
          (∀ T_star : Matrix (Fin n) (Fin n) F, Y = X * T_starᵀ → T_star = T)) :=
  ⟨fun _ _ hmem ↦ remark3_converse_of_minimalDimAssumption hkey ha hassump hmem,
    exists_nonzero_mem_ker_subfieldExpandedTMap hkey ha,
    fun _ _ hker hne ↦
      unique_secret_T_of_nonzero_mem_ker_subfieldExpandedTMap hkey ha hassump hker hne⟩

end Remark3AndAlgorithm1

/-! ### 3. Section 4.4: Normal-Basis Circulant Substitution for Secret `T` Recovery -/

section NormalBasisAlgorithm1

/-- For any normal basis vector `a : Fin m → E` of a finite field extension `E / F` and any row
count `l`, `partialCirculantMatrix l a` equals `FiniteField.mooreMatrix F E l a`. -/
theorem IsNormalBasisVector.partialCirculantMatrix_eq_mooreMatrix_of_fin {F E : Type*} [Field F]
    [Fintype F] [Field E] [Finite E] [Algebra F E] {m : ℕ} {a : Fin m → E}
    (ha : IsNormalBasisVector F a) (l : ℕ) :
    partialCirculantMatrix l a = FiniteField.mooreMatrix F E l a := by
  have hm : m = Module.finrank F E := ha.isBasisVector.finrank_eq.symm
  subst hm
  exact ha.partialCirculantMatrix_eq_mooreMatrix l

/-- Frobenius-free `F`-linearized map obtained by replacing `FiniteField.mooreMatrix F E (n - k) a`
with `partialCirculantMatrix (n - k) a`. -/
def circulantLinearizedTMap (F : Type*) [CommRing F] {E : Type*} [CommRing E] [Algebra F E]
    {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E) :
    (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) →ₗ[F]
      Matrix (Fin k) (Fin (n - k)) E :=
  (matrixTransposeSandwichLinearMap F G_pub (partialCirculantMatrix (n - k) a)ᵀ).comp
      (LinearMap.fst F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) -
    (matrixTransposeSandwichLinearMap F (partialCirculantMatrix k u)
        (partialCirculantMatrix (n - k) a)ᵀ).comp
      (LinearMap.snd F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F))

/-- Definitional unfolding of `circulantLinearizedTMap`. -/
theorem circulantLinearizedTMap_def (F : Type*) [CommRing F] {E : Type*} [CommRing E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    circulantLinearizedTMap F G_pub u a =
      (matrixTransposeSandwichLinearMap F G_pub (partialCirculantMatrix (n - k) a)ᵀ).comp
          (LinearMap.fst F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) -
        (matrixTransposeSandwichLinearMap F (partialCirculantMatrix k u)
            (partialCirculantMatrix (n - k) a)ᵀ).comp
          (LinearMap.snd F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) := by rfl

/-- Evaluation of `circulantLinearizedTMap` on `(X, Y)`. -/
@[simp, grind =]
theorem circulantLinearizedTMap_apply (F : Type*) [CommRing F] {E : Type*} [CommRing E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :
    circulantLinearizedTMap F G_pub u a p =
      G_pub * (p.1.map (algebraMap F E))ᵀ * (partialCirculantMatrix (n - k) a)ᵀ -
        partialCirculantMatrix k u * (p.2.map (algebraMap F E))ᵀ *
          (partialCirculantMatrix (n - k) a)ᵀ := by
  simp [circulantLinearizedTMap]

/-- Subfield-expanded `F`-linear map associated with `circulantLinearizedTMap F G_pub u a`. -/
noncomputable def subfieldExpandedCirculantTMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) :
    (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) →ₗ[F]
      (Fin k × Fin (n - k) × Fin m → F) :=
  subfieldExpandMatrixLinearMap ha (circulantLinearizedTMap F G_pub u a)

/-- Definitional unfolding of `subfieldExpandedCirculantTMap`. -/
theorem subfieldExpandedCirculantTMap_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) :
    subfieldExpandedCirculantTMap ha G_pub u =
      subfieldExpandMatrixLinearMap ha (circulantLinearizedTMap F G_pub u a) := by rfl

/-- Coordinate evaluation of `subfieldExpandedCirculantTMap`. -/
@[simp, grind =]
theorem subfieldExpandedCirculantTMap_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (G_pub : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F)
    (idx : Fin k × Fin (n - k) × Fin m) :
    subfieldExpandedCirculantTMap ha G_pub u p idx =
      ha.basis.repr (circulantLinearizedTMap F G_pub u a p idx.1 idx.2.1) idx.2.2 := by
  rw [subfieldExpandedCirculantTMap_def, subfieldExpandMatrixLinearMap_apply]

/-- When `a` is a normal basis vector of `E / F`, replacing
`FiniteField.mooreMatrix F E (n - k) a` by `partialCirculantMatrix (n - k) a` yields the exact
same `F`-linearized map `linearizedTMap`. -/
theorem circulantLinearizedTMap_eq_linearizedTMap {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {a : Fin m → E} (ha : IsNormalBasisVector F a)
    (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) :
    circulantLinearizedTMap F G_pub u a = linearizedTMap F G_pub u a := by
  apply LinearMap.ext
  intro p
  ext r s
  simp [ha.partialCirculantMatrix_eq_mooreMatrix_of_fin (n - k)]

/-- When `a` is a normal basis vector of `E / F`, `subfieldExpandedCirculantTMap` coincides
identically with `subfieldExpandedTMap` and shares the exact kernel `linearizedTSolutionSpace`. -/
theorem subfieldExpandedCirculantTMap_eq_subfieldExpandedTMap {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m k n : ℕ} {a : Fin m → E} (ha : IsNormalBasisVector F a)
    (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) :
    subfieldExpandedCirculantTMap ha.isBasisVector G_pub u =
        subfieldExpandedTMap ha.isBasisVector G_pub u ∧
      LinearMap.ker (subfieldExpandedCirculantTMap ha.isBasisVector G_pub u) =
        linearizedTSolutionSpace F G_pub u a := by
  have heq : subfieldExpandedCirculantTMap ha.isBasisVector G_pub u =
      subfieldExpandedTMap ha.isBasisVector G_pub u := by
    rw [subfieldExpandedCirculantTMap_def, subfieldExpandedTMap_def,
      circulantLinearizedTMap_eq_linearizedTMap ha]
  exact ⟨heq, by rw [heq, ker_subfieldExpandedTMap]⟩

/-- Normal-basis circulant version of unique secret-`T` recovery: using `M = Cir_{n - k}(a)` for a
normal basis vector `a` admits a nonzero solution `(X, Y)` over `F` and uniquely recovers `T` from
every nonzero solution via `Y = X * T_starᵀ`. -/
theorem algorithm1_normalBasis_unique_secret_T_recovery {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsNormalBasisVector F a)
    (hassump : LinearizedSystemMinimalDimAssumption F G_pub u a) :
    (∃ p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F,
      p ∈ LinearMap.ker (subfieldExpandedCirculantTMap ha.isBasisVector G_pub u) ∧ p ≠ 0) ∧
    (∀ X Y : Matrix (Fin m) (Fin n) F,
      (X, Y) ∈ LinearMap.ker (subfieldExpandedCirculantTMap ha.isBasisVector G_pub u) →
        (X, Y) ≠ 0 →
        X ≠ 0 ∧ LinearIndependent F X.col ∧ X.rank = n ∧
          (∃! T_star : Matrix (Fin n) (Fin n) F, Y = X * T_starᵀ) ∧
          (∀ T_star : Matrix (Fin n) (Fin n) F, Y = X * T_starᵀ → T_star = T)) := by
  rw [(subfieldExpandedCirculantTMap_eq_subfieldExpandedTMap ha G_pub u).1]
  have halg := algorithm1_unique_secret_T_recovery hkey ha.isBasisVector hassump
  exact ⟨halg.2.1, halg.2.2⟩

end NormalBasisAlgorithm1

end Papers.arxiv_2112_15466
