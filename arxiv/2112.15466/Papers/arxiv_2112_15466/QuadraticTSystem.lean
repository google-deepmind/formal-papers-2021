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

public import Papers.arxiv_2112_15466.GabidulinStructure
public import Papers.arxiv_2112_15466.LauTanCryptosystem
public import Papers.arxiv_2112_15466.SubfieldExpanding

import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Multivariate Quadratic System and Solution Lower Bound for Recovering $T$

This module formalizes the first half of Section 4.2 ("Recovering the secret $T$", lines 266–282:
Equation (3) `\label{equation1}` and Proposition 5) of Wenshuo Guo and Fang-Wei Fu,
*Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes*
(`arXiv:2112.15466v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.IsQuadraticTSolution`,
  `Papers.arxiv_2112_15466.isQuadraticTSolution_iff_expanded`,
  `Papers.arxiv_2112_15466.rows_mem_iff_mul_moore_transpose_eq_zero`,
  `Papers.arxiv_2112_15466.finrank_quadraticTVariables`,
  `Papers.arxiv_2112_15466.finrank_quadraticTEquations`: the multivariate quadratic system
  $(G_{\mathrm{pub}} - U T^*)(M X)^T = 0$ with $T^* \in \mathrm{GL}_n(F)$, its expanded form, and
  its variable/equation counts $n(m + n)$ over $F$ and $k(n - k)$ over $E$.
* `Papers.arxiv_2112_15466.dualMooreNullspace`,
  `Papers.arxiv_2112_15466.mem_dualMooreNullspace_iff_eq_zero_or_isStandardGeneratorMatrix`,
  `Papers.arxiv_2112_15466.linearIndependent_col_and_rank_of_isStandardGeneratorMatrix_moore_mul`,
  `Papers.arxiv_2112_15466.finrank_dualMooreNullspace`: characterization, full column rank, and
  $F$-dimension $m$ of the dual Moore nullspace $\{X \in M_{m,n}(F) \mid G_{\mathrm{gen}} X^T M^T
  = 0\}$.
* `Papers.arxiv_2112_15466.isQuadraticTSolution_slice_T_iff`,
  `Papers.arxiv_2112_15466.linearIndependent_col_and_rank_of_isQuadraticTSolution_slice_T`,
  `Papers.arxiv_2112_15466.ncard_quadraticTSolution_slice_T_eq_pow`,
  `Papers.arxiv_2112_15466.proposition5_ncard_quadraticTSolution_ge`,
  `Papers.arxiv_2112_15466.proposition5_ncard_quadraticTSolution_ge_pow`: exact count $q^m$ and
  full column rank $n$ on the true-key slice $T^* = T$, implying at least $q^m$ quadratic
  solutions overall.

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`, Section 4.2):
  - Lines 266–270, Equation (3): quadratic system formulation.
  - Lines 272–281, Proposition 5 (unlabelled): $\ge q^m$ solutions and full rank of $X$.

## Formalization Notes

None (note that Equation (3) is quadratic in $(X, T^*)$, although the prose statement of
Proposition 5 on line 273 calls Equation (3) "The linear system (\ref{equation1})" before line 283
explicitly refers to it as "a multivariate quadratic system").
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. Section 4.2: Multivariate Quadratic System for Secret `T` -/

section QuadraticSystem

/-- Left multiplication by `FiniteField.mooreMatrix F E r a` (`1 ≤ r`) for an `F`-basis vector `a`
is injective on base-field matrices `X.map (algebraMap F E)`. -/
theorem mooreMatrix_mul_map_injective {F E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m r : ℕ} (hr : 1 ≤ r) {a : Fin m → E} (ha : IsBasisVector F a)
    {X₁ X₂ : Matrix (Fin m) ι F}
    (hmul : FiniteField.mooreMatrix F E r a * X₁.map (algebraMap F E) =
      FiniteField.mooreMatrix F E r a * X₂.map (algebraMap F E)) :
    X₁ = X₂ := by
  ext i j
  have hij := congrFun (congrFun hmul ⟨0, hr⟩) j
  simp only [Matrix.mul_apply, FiniteField.mooreMatrix_apply, pow_zero, pow_one,
    Matrix.map_apply] at hij
  have hdiff : ∑ s : Fin m, (X₁ s j - X₂ s j) • a s = 0 := by
    rw [Finset.sum_congr rfl fun s _ ↦ sub_smul (X₁ s j) (X₂ s j) (a s), Finset.sum_sub_distrib]
    simp only [Algebra.smul_def]
    simp only [mul_comm (algebraMap F E _)]
    exact sub_eq_zero.mpr hij
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp ha.linearIndependent) _ hdiff i)

/-- For `1 ≤ r` and an `F`-basis vector `a`,
`FiniteField.mooreMatrix F E r a * X.map (algebraMap F E) = 0` holds if and only if `X = 0`. -/
theorem mooreMatrix_mul_map_eq_zero_iff {F E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m r : ℕ} (hr : 1 ≤ r) {a : Fin m → E} (ha : IsBasisVector F a)
    (X : Matrix (Fin m) ι F) :
    FiniteField.mooreMatrix F E r a * X.map (algebraMap F E) = 0 ↔ X = 0 := by
  constructor
  · intro h0
    refine mooreMatrix_mul_map_injective hr ha (X₁ := X) (X₂ := 0) ?_
    have hz : (0 : Matrix (Fin m) ι F).map (algebraMap F E) = 0 := by ext; simp
    rw [h0, hz, Matrix.mul_zero]
  · rintro rfl
    have hz : (0 : Matrix (Fin m) ι F).map (algebraMap F E) = 0 := by ext; simp
    rw [hz, Matrix.mul_zero]

/-- Every `[n, k]` Gabidulin code (`k < n`) over a finite extension `E / F` with basis vector
`a : Fin m → E` admits a standard-form parity-check matrix `H = Mr_{n - k}(a) * X` for a nonzero
base-field matrix `X : Matrix (Fin m) (Fin n) F`. -/
theorem exists_standardParityCheck_moore_decomposition (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Finite E] [Algebra F E] {m k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {a : Fin m → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hkn : k < n) (ha : IsBasisVector F a) :
    ∃ (H : Matrix (Fin (n - k)) (Fin n) E) (X : Matrix (Fin m) (Fin n) F),
      X ≠ 0 ∧ C.IsParityCheckMatrix H ∧ IsStandardGeneratorMatrix F C.euclideanDual H ∧
        H = FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E) := by
  obtain ⟨b, hb_wt, hH_pc, hdual_eq⟩ := hC.exists_mooreMatrix_isParityCheckMatrix F hkn
  let H : Matrix (Fin (n - k)) (Fin n) E := FiniteField.mooreMatrix F E (n - k) b
  have hH_std : IsStandardGeneratorMatrix F C.euclideanDual H :=
    ⟨b, ⟨by simpa [Fintype.card_fin] using hb_wt, hdual_eq⟩, rfl⟩
  obtain ⟨X, hX_eq, _⟩ := proposition2_mooreMatrix_decomposition_unique F (by omega : 1 ≤ n - k)
    ha (RankMetric.isMooreMatrix_mooreMatrix F b)
  have hX_ne : X ≠ 0 := by
    rintro rfl
    have hH0 : H = 0 := by
      dsimp only [H]
      rw [hX_eq]
      exact (mooreMatrix_mul_map_eq_zero_iff (by omega : 1 ≤ n - k) ha 0).mpr rfl
    have hrk : H.rank = n - k := hH_std.rank_eq (by simp)
    rw [hH0, Matrix.rank_zero] at hrk
    omega
  exact ⟨H, X, hX_ne, hH_pc, hH_std, hX_eq⟩

/-- Solution predicate for the multivariate quadratic system
`T_star ∈ GL_n(F)` and `(G_pub - Cir_k(u) * T_star) * (Mr_{n - k}(a) * X)ᵀ = 0` over `E / F`. -/
def IsQuadraticTSolution (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (X : Matrix (Fin m) (Fin n) F) (T_star : Matrix (Fin n) (Fin n) F) : Prop :=
  IsUnit T_star ∧
    (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) *
      (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ = 0

/-- Definitional unfolding of `IsQuadraticTSolution`. -/
theorem isQuadraticTSolution_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (X : Matrix (Fin m) (Fin n) F) (T_star : Matrix (Fin n) (Fin n) F) :
    IsQuadraticTSolution F G_pub u a X T_star ↔
      IsUnit T_star ∧
        (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) *
          (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ = 0 := by rfl

/-- Characterization of `IsQuadraticTSolution`. -/
@[simp, grind =]
theorem isQuadraticTSolution_iff (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} {G_pub : Matrix (Fin k) (Fin n) E} {u : Fin n → E} {a : Fin m → E}
    {X : Matrix (Fin m) (Fin n) F} {T_star : Matrix (Fin n) (Fin n) F} :
    IsQuadraticTSolution F G_pub u a X T_star ↔
      IsUnit T_star ∧
        (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) *
          (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ = 0 := by rfl

/-- Every quadratic solution `(X, T_star)` has invertible `T_star`. -/
theorem IsQuadraticTSolution.isUnit {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m k n : ℕ} {G_pub : Matrix (Fin k) (Fin n) E} {u : Fin n → E} {a : Fin m → E}
    {X : Matrix (Fin m) (Fin n) F} {T_star : Matrix (Fin n) (Fin n) F}
    (h : IsQuadraticTSolution F G_pub u a X T_star) : IsUnit T_star := h.1

/-- Matrix orthogonality equation satisfied by a quadratic solution `(X, T_star)`. -/
theorem IsQuadraticTSolution.mul_eq_zero {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m k n : ℕ} {G_pub : Matrix (Fin k) (Fin n) E} {u : Fin n → E} {a : Fin m → E}
    {X : Matrix (Fin m) (Fin n) F} {T_star : Matrix (Fin n) (Fin n) F}
    (h : IsQuadraticTSolution F G_pub u a X T_star) :
    (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) *
      (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ = 0 := h.2

/-- Algebraic expansion `(G_pub - U * T_star) * (M * X)ᵀ = G_pub * Xᵀ * Mᵀ - U * T_star * Xᵀ * Mᵀ`
over `E`. -/
theorem unmasked_mul_moore_transpose_eq_expanded (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) (X : Matrix (Fin m) (Fin n) F) (T_star : Matrix (Fin n) (Fin n) F) :
    (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) *
        (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ =
      G_pub * (X.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ -
        partialCirculantMatrix k u * T_star.map (algebraMap F E) *
          (X.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Equivalence of `IsQuadraticTSolution` with the expanded quadratic form
`G_pub * Xᵀ * Mᵀ - Cir_k(u) * T_star * Xᵀ * Mᵀ = 0`. -/
theorem isQuadraticTSolution_iff_expanded (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (X : Matrix (Fin m) (Fin n) F) (T_star : Matrix (Fin n) (Fin n) F) :
    IsQuadraticTSolution F G_pub u a X T_star ↔
      IsUnit T_star ∧
        G_pub * (X.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ -
           partialCirculantMatrix k u * T_star.map (algebraMap F E) *
            (X.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ = 0 := by
  rw [isQuadraticTSolution_iff, unmasked_mul_moore_transpose_eq_expanded]

/-- When `Mr_{n - k}(a) * X` is a parity-check matrix of `C`, all rows of
`G_pub - Cir_k(u) * T_star` belong to `C` if and only if
`(G_pub - Cir_k(u) * T_star) * (Mr_{n - k}(a) * X)ᵀ = 0`. -/
theorem rows_mem_iff_mul_moore_transpose_eq_zero (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (X : Matrix (Fin m) (Fin n) F) (T_star : Matrix (Fin n) (Fin n) F)
    (hH : C.IsParityCheckMatrix
      (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))) :
    (∀ i : Fin k,
        (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)).row i ∈ C) ↔
      (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) *
        (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ = 0 := by
  let A := G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)
  let H := FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E)
  rw [← Matrix.generatedBy_le_iff, ← (TauCeti.LinearCode.isParityCheckMatrix_def C H).mp hH,
    Matrix.generatedBy_le_checkedBy_iff]
  change H * Aᵀ = 0 ↔ A * Hᵀ = 0
  constructor <;> intro h
  · simpa using congrArg Matrix.transpose h
  · simpa using congrArg Matrix.transpose h

/-- Under row linear independence of `G_pub - Cir_k(u) * T_star` for a dimension-`k` code `C` with
parity-check matrix `Mr_{n - k}(a) * X`, `G_pub - Cir_k(u) * T_star` is a generator matrix of `C`
if and only if `(G_pub - Cir_k(u) * T_star) * (Mr_{n - k}(a) * X)ᵀ = 0`. -/
theorem isGeneratorMatrix_iff_mul_moore_transpose_eq_zero (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (X : Matrix (Fin m) (Fin n) F) (T_star : Matrix (Fin n) (Fin n) F)
    (hfin : Module.finrank E C = k)
    (hH : C.IsParityCheckMatrix
      (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E)))
    (hli : LinearIndependent E
      (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)).row) :
    C.IsGeneratorMatrix (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) ↔
      (G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) *
        (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ = 0 := by
  rw [← rows_mem_iff_mul_moore_transpose_eq_zero F G_pub u a X T_star hH,
    ← Matrix.generatedBy_le_iff, TauCeti.LinearCode.isGeneratorMatrix_def]
  constructor
  · intro heq; exact heq.le
  · intro hle
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin, hfin]

/-- Dimension over `F` of the quadratic variable space
`Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin n) F`, equaling `n * (m + n)`. -/
theorem finrank_quadraticTVariables (F : Type*) [Field F] (m n : ℕ) :
    Module.finrank F (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin n) F) = n * (m + n) := by
  rw [Module.finrank_prod, finrank_matrix_fin, finrank_matrix_fin]
  ring

/-- Dimension over `E` of the matrix equation codomain `Matrix (Fin k) (Fin (n - k)) E`, equaling
`k * (n - k)`. -/
theorem finrank_quadraticTEquations (E : Type*) [Field E] (k n : ℕ) :
    Module.finrank E (Matrix (Fin k) (Fin (n - k)) E) = k * (n - k) :=
  finrank_matrix_fin E k (n - k)

end QuadraticSystem

/-! ### 2. Section 4.2, Proposition 5: True-Key Slice, Full Rank of `X`, and Solution Count -/

section Proposition5

/-- In any valid Lau-Tan key pair over `E / F` with `F`-basis vector `a : Fin m → E`, the code
length `n` satisfies `n ≤ m`. -/
theorem IsLauTanKeyPair.le_of_isBasisVector {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    n ≤ m := by
  have _ : FiniteDimensional F E := Module.Finite.of_basis ha.basis
  calc n = RankMetric.rankWeight F E g := hkey.rankWeight_g.symm
    _ ≤ Module.finrank F E := RankMetric.rankWeight_le_finrank F E g
    _ = m := ha.finrank_eq

/-- The `F`-submodule of base-field matrices `X : Matrix (Fin m) (Fin n) F` satisfying
`G_gen * (X.map (algebraMap F E))ᵀ * (Mr_{n - k}(a))ᵀ = 0`. -/
noncomputable def dualMooreNullspace (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (a : Fin m → E) :
    Submodule F (Matrix (Fin m) (Fin n) F) :=
  LinearMap.ker
    (matrixTransposeSandwichLinearMap F G_gen (FiniteField.mooreMatrix F E (n - k) a)ᵀ)

/-- Definitional unfolding of `dualMooreNullspace`. -/
theorem dualMooreNullspace_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (a : Fin m → E) :
    dualMooreNullspace F G_gen a =
      LinearMap.ker
        (matrixTransposeSandwichLinearMap F G_gen (FiniteField.mooreMatrix F E (n - k) a)ᵀ) := by
  rfl

/-- Membership characterization of `dualMooreNullspace`. -/
@[simp, grind =]
theorem mem_dualMooreNullspace_iff (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    {X : Matrix (Fin m) (Fin n) F} :
    X ∈ dualMooreNullspace F G_gen a ↔
      G_gen * (X.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ = 0 := by
  simp [dualMooreNullspace]

/-- Alternative transpose-factored characterization of `dualMooreNullspace`:
`X ∈ dualMooreNullspace F G_gen a ↔ G_gen * (Mr_{n - k}(a) * X)ᵀ = 0`. -/
theorem mem_dualMooreNullspace_iff_mul_transpose (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    {X : Matrix (Fin m) (Fin n) F} :
    X ∈ dualMooreNullspace F G_gen a ↔
      G_gen * (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))ᵀ = 0 := by
  rw [mem_dualMooreNullspace_iff, Matrix.transpose_mul, Matrix.mul_assoc]

/-- For any `[n, k]` Gabidulin code `C` (`k < n`) over a finite extension `E / F`, any generator
matrix `G_gen` of `C`, and any `F`-basis vector `a : Fin m → E`, `X ∈ dualMooreNullspace F G_gen a`
holds if and only if `X = 0` or `Mr_{n - k}(a) * X` is a standard generator matrix of
`C.euclideanDual`. -/
theorem mem_dualMooreNullspace_iff_eq_zero_or_isStandardGeneratorMatrix (F : Type*) [Field F]
    [Fintype F] {E : Type*} [Field E] [Finite E] [Algebra F E] {m k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hkn : k < n) (hG_gen : C.IsGeneratorMatrix G_gen)
    (ha : IsBasisVector F a) (X : Matrix (Fin m) (Fin n) F) :
    X ∈ dualMooreNullspace F G_gen a ↔
      X = 0 ∨ IsStandardGeneratorMatrix F C.euclideanDual
        (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E)) := by
  rw [mem_dualMooreNullspace_iff_mul_transpose]
  let MX := FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E)
  have hchk : G_gen.checkedBy = C.euclideanDual := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy,
      (TauCeti.LinearCode.isGeneratorMatrix_def C G_gen).mp hG_gen]
  have horth : G_gen * MXᵀ = 0 ↔ ∀ i : Fin (n - k), MX.row i ∈ C.euclideanDual := by
    rw [← Matrix.generatedBy_le_checkedBy_iff, hchk, Matrix.generatedBy_le_iff]
  rw [horth]
  constructor
  · intro hrows
    by_cases hX : X = 0
    · exact Or.inl hX
    · refine Or.inr ?_
      have hMX_ne : MX ≠ 0 := by
        rwa [ne_eq, mooreMatrix_mul_map_eq_zero_iff (by omega : 1 ≤ n - k) ha X]
      have hdual : RankMetric.IsGabidulinCode F (n - k) C.euclideanDual := by
        simpa using hC.euclideanDual F (by simpa using hkn)
      have hk_pos : 1 ≤ k := hC.1
      have hmoore : RankMetric.IsMooreMatrix F MX :=
        (RankMetric.isMooreMatrix_mooreMatrix F a).mul_map_algebraMap F X
      exact (lemma5_isGeneratorMatrix_of_mooreMatrix_rows_mem F
        (by omega : n - k < n) hdual hmoore hMX_ne hrows).2.2
  · rintro (rfl | hstd)
    · intro i
      have hz : MX = 0 := (mooreMatrix_mul_map_eq_zero_iff (by omega : 1 ≤ n - k) ha 0).mpr rfl
      rw [hz]
      exact C.euclideanDual.zero_mem
    · exact Matrix.generatedBy_le_iff.mp
        ((TauCeti.LinearCode.isGeneratorMatrix_def C.euclideanDual MX).mp hstd.isGeneratorMatrix).le

/-- Whenever `Mr_r(a) * X` (`1 ≤ r`) is a standard generator matrix of a code `D` of length `n`,
the columns of `X : Matrix (Fin m) (Fin n) F` are `F`-linearly independent and `X` has full column
rank `X.rank = n`. -/
theorem linearIndependent_col_and_rank_of_isStandardGeneratorMatrix_moore_mul (F : Type*)
    [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E] {m r n : ℕ}
    {D : TauCeti.LinearCode E (Fin n)} {a : Fin m → E} {X : Matrix (Fin m) (Fin n) F}
    (hr : 1 ≤ r) (hstd : IsStandardGeneratorMatrix F D
      (FiniteField.mooreMatrix F E r a * X.map (algebraMap F E))) :
    LinearIndependent F X.col ∧ LinearIndependent F Xᵀ.row ∧ X.rank = n := by
  rcases hstd with ⟨h, hh, hM_eq⟩
  rw [RankMetric.mooreMatrix_mul_map_algebraMap] at hM_eq
  have haX_eq : a ᵥ* X.map (algebraMap F E) = h := RankMetric.mooreMatrix_injective F hr hM_eq
  have hli_h : LinearIndependent F (a ᵥ* X.map (algebraMap F E)) := by
    rw [haX_eq, ← RankMetric.rankWeight_eq_card_iff_linearIndependent]
    exact hh.rankWeight_eq
  have hcol : LinearIndependent F X.col := by
    rw [Fintype.linearIndependent_iff] at hli_h ⊢
    intro c hc
    refine hli_h c ?_
    have hsum :
        ∑ j : Fin n, c j • (a ᵥ* X.map (algebraMap F E)) j =
          ∑ i : Fin m, (∑ j : Fin n, c j • X.col j) i • a i := by
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
        Matrix.col_apply, smul_eq_mul]
      conv_lhs =>
        arg 2
        ext j
        rw [Algebra.smul_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      ring
    rw [hsum, hc]
    simp
  have hrow : LinearIndependent F Xᵀ.row := hcol
  have hrk : X.rank = n := by
    rw [← Matrix.rank_transpose, hrow.rank_matrix, Fintype.card_fin]
  exact ⟨hcol, hrow, hrk⟩

/-- Exact cardinality `{X | X ∈ dualMooreNullspace F G_gen a}.ncard = Nat.card E` for any
generator matrix `G_gen` of an `[n, k]` Gabidulin code `C` (`k < n`) and basis vector `a`. -/
theorem ncard_dualMooreNullspace (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hkn : k < n) (hG_gen : C.IsGeneratorMatrix G_gen)
    (ha : IsBasisVector F a) :
    (dualMooreNullspace F G_gen a : Set (Matrix (Fin m) (Fin n) F)).ncard = Nat.card E := by
  let S_std : Set (Matrix (Fin m) (Fin n) F) :=
    {X | IsStandardGeneratorMatrix F C.euclideanDual
      (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E))}
  let T_std : Set (Matrix (Fin (n - k)) (Fin n) E) :=
    {H | IsStandardGeneratorMatrix F C.euclideanDual H}
  let f : Matrix (Fin m) (Fin n) F → Matrix (Fin (n - k)) (Fin n) E :=
    fun X ↦ FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E)
  have hf_inj : Function.Injective f := fun X₁ X₂ h ↦
    mooreMatrix_mul_map_injective (by omega : 1 ≤ n - k) ha h
  have hf_img : f '' S_std = T_std := by
    ext H
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact hX
    · intro hH
      obtain ⟨X, hX_eq⟩ := proposition2_mooreMatrix_decomposition F ha hH.isMooreMatrix
      have hX_std : X ∈ S_std := by
        change IsStandardGeneratorMatrix F C.euclideanDual _
        rwa [← hX_eq]
      exact ⟨X, hX_std, hX_eq.symm⟩
  have hdual : RankMetric.IsGabidulinCode F (n - k) C.euclideanDual := by
    simpa using hC.euclideanDual F (by simpa using hkn)
  have hk_pos : 1 ≤ k := hC.1
  have hcard_S : S_std.ncard = Nat.card E - 1 := by
    rw [← Set.ncard_image_of_injective S_std hf_inj, hf_img]
    exact corollary1_ncard_isStandardGeneratorMatrix F (by omega : n - k < n) hdual
  have h0_notMem : (0 : Matrix (Fin m) (Fin n) F) ∉ S_std := by
    intro h0
    have hz : f 0 = 0 := (mooreMatrix_mul_map_eq_zero_iff (by omega : 1 ≤ n - k) ha 0).mpr rfl
    have hrk : (f 0).rank = n - k := h0.rank_eq (by simp)
    rw [hz, Matrix.rank_zero] at hrk
    omega
  have hset_eq : (dualMooreNullspace F G_gen a : Set (Matrix (Fin m) (Fin n) F)) =
      insert 0 S_std := by
    ext X
    rw [SetLike.mem_coe,
      mem_dualMooreNullspace_iff_eq_zero_or_isStandardGeneratorMatrix F hC hkn hG_gen ha X,
      Set.mem_insert_iff]
    rfl
  have hE_gt : 1 < Nat.card E := Finite.one_lt_card
  rw [hset_eq, Set.ncard_insert_of_notMem h0_notMem, hcard_S]
  omega

/-- Exact `Nat.card` of `dualMooreNullspace F G_gen a`, equaling `Nat.card E = Nat.card F ^ m`. -/
theorem natCard_dualMooreNullspace (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hkn : k < n) (hG_gen : C.IsGeneratorMatrix G_gen)
    (ha : IsBasisVector F a) :
    Nat.card (dualMooreNullspace F G_gen a) = Nat.card E ∧
      Nat.card (dualMooreNullspace F G_gen a) = Nat.card F ^ m := by
  have _ : Module.Finite F E := Module.Finite.of_basis ha.basis
  have h1 : Nat.card (dualMooreNullspace F G_gen a) = Nat.card E := by
    rw [← ncard_dualMooreNullspace F hC hkn hG_gen ha, ← Nat.card_coe_set_eq]
    rfl
  refine ⟨h1, h1.trans ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := F) (V := E), ha.finrank_eq]

/-- For any generator matrix `G_gen` of an `[n, k]` Gabidulin code `C` (`k < n`) and basis vector
`a : Fin m → E`, `dualMooreNullspace F G_gen a` has `F`-dimension `m`. -/
theorem finrank_dualMooreNullspace (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hkn : k < n) (hG_gen : C.IsGeneratorMatrix G_gen)
    (ha : IsBasisVector F a) :
    Module.finrank F (dualMooreNullspace F G_gen a) = m := by
  have hcard := (natCard_dualMooreNullspace F hC hkn hG_gen ha).2
  rw [Module.natCard_eq_pow_finrank (K := F) (V := dualMooreNullspace F G_gen a)] at hcard
  exact Nat.pow_right_injective (Nat.succ_le_of_lt (Finite.one_lt_card (α := F))) hcard

/-- On the true-key slice `T_star = T` of a Lau-Tan key pair, `IsQuadraticTSolution` coincides
with membership in `dualMooreNullspace F (S * G) a`. -/
theorem isQuadraticTSolution_slice_T_iff_mem_dualMooreNullspace {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (a : Fin m → E) (X : Matrix (Fin m) (Fin n) F) :
    IsQuadraticTSolution F G_pub u a X T ↔ X ∈ dualMooreNullspace F (S * G) a := by
  rw [isQuadraticTSolution_iff, hkey.G_pub_eq, lauTanPublicKeyMatrix_sub_partialCirculant_mul,
    mem_dualMooreNullspace_iff_mul_transpose]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hkey.isUnit_T, h⟩⟩

/-- **Slice characterization at `T_star = T`**: for a valid Lau-Tan key pair and basis vector `a`,
`(X, T)` solves the quadratic system if and only if `X = 0` or `Mr_{n - k}(a) * X` is a standard
generator matrix of the Euclidean dual `(gabidulinCode F g k).euclideanDual`. -/
theorem isQuadraticTSolution_slice_T_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a)
    (X : Matrix (Fin m) (Fin n) F) :
    IsQuadraticTSolution F G_pub u a X T ↔
      X = 0 ∨ IsStandardGeneratorMatrix F (RankMetric.gabidulinCode F g k).euclideanDual
        (FiniteField.mooreMatrix F E (n - k) a * X.map (algebraMap F E)) := by
  rw [isQuadraticTSolution_slice_T_iff_mem_dualMooreNullspace hkey a X]
  exact mem_dualMooreNullspace_iff_eq_zero_or_isStandardGeneratorMatrix F hkey.isGabidulinCode
    hkey.k_lt_n hkey.isGeneratorMatrix_mul ha X

/-- Every nonzero `X : Matrix (Fin m) (Fin n) F` solving `IsQuadraticTSolution F G_pub u a X T` has
`F`-linearly independent columns and full rank `X.rank = n` (with `n ≤ m`). -/
theorem linearIndependent_col_and_rank_of_isQuadraticTSolution_slice_T {F E : Type*} [Field F]
    [Fintype F] [Field E] [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E} {X : Matrix (Fin m) (Fin n) F}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a)
    (hsol : IsQuadraticTSolution F G_pub u a X T) (hX : X ≠ 0) :
    LinearIndependent F X.col ∧ LinearIndependent F Xᵀ.row ∧ X.rank = n ∧ n ≤ m := by
  rcases (isQuadraticTSolution_slice_T_iff hkey ha X).mp hsol with rfl | hstd
  · exact absurd rfl hX
  · have h := hkey.k_lt_n
    obtain ⟨hcol, hrow, hrk⟩ :=
      linearIndependent_col_and_rank_of_isStandardGeneratorMatrix_moore_mul F
        (by omega : 1 ≤ n - k) hstd
    exact ⟨hcol, hrow, hrk, hkey.le_of_isBasisVector ha⟩

/-- Exact cardinality `Nat.card E` of the `T_star = T` slice of quadratic solutions. -/
theorem ncard_quadraticTSolution_slice_T {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    {X : Matrix (Fin m) (Fin n) F | IsQuadraticTSolution F G_pub u a X T}.ncard = Nat.card E := by
  have hset :
      {X : Matrix (Fin m) (Fin n) F | IsQuadraticTSolution F G_pub u a X T} =
        (dualMooreNullspace F (S * G) a : Set (Matrix (Fin m) (Fin n) F)) := by
    ext X
    exact isQuadraticTSolution_slice_T_iff_mem_dualMooreNullspace hkey a X
  rw [hset]
  exact ncard_dualMooreNullspace F hkey.isGabidulinCode hkey.k_lt_n hkey.isGeneratorMatrix_mul ha

/-- Exact cardinality `Nat.card F ^ m` of the `T_star = T` slice of quadratic solutions. -/
theorem ncard_quadraticTSolution_slice_T_eq_pow {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    {X : Matrix (Fin m) (Fin n) F | IsQuadraticTSolution F G_pub u a X T}.ncard =
      Nat.card F ^ m := by
  have _ : Module.Finite F E := Module.Finite.of_basis ha.basis
  rw [ncard_quadraticTSolution_slice_T hkey ha,
    Module.natCard_eq_pow_finrank (K := F) (V := E), ha.finrank_eq]

/-- The quadratic system for recovering `T` admits at least `Nat.card E` solutions `(X, T_star)`. -/
theorem proposition5_ncard_quadraticTSolution_ge {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    Nat.card E ≤
      {p : Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin n) F |
        IsQuadraticTSolution F G_pub u a p.1 p.2}.ncard := by
  let slice : Set (Matrix (Fin m) (Fin n) F) :=
    {X | IsQuadraticTSolution F G_pub u a X T}
  let emb : Matrix (Fin m) (Fin n) F → Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin n) F :=
    fun X ↦ (X, T)
  have hinj : Function.Injective emb := fun _ _ h ↦ (Prod.mk.inj h).1
  have hsub : emb '' slice ⊆
      {p : Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin n) F |
        IsQuadraticTSolution F G_pub u a p.1 p.2} := by
    rintro _ ⟨X, hX, rfl⟩
    exact hX
  rw [← ncard_quadraticTSolution_slice_T hkey ha, ← Set.ncard_image_of_injective slice hinj]
  exact Set.ncard_le_ncard hsub

/-- Power-form lower bound `Nat.card F ^ m ≤ ncard` on the number of solutions to the quadratic
system for recovering `T`. -/
theorem proposition5_ncard_quadraticTSolution_ge_pow {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    Nat.card F ^ m ≤
      {p : Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin n) F |
        IsQuadraticTSolution F G_pub u a p.1 p.2}.ncard := by
  have _ : Module.Finite F E := Module.Finite.of_basis ha.basis
  simpa [Module.natCard_eq_pow_finrank (K := F) (V := E), ha.finrank_eq] using
    proposition5_ncard_quadraticTSolution_ge hkey ha

end Proposition5

end Papers.arxiv_2112_15466
