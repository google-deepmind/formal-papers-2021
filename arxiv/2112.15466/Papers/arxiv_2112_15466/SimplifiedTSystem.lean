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

public import Papers.arxiv_2112_15466.SecretTRecovery

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Simplified Linearized System and Shear Equivalence for Secret $T$ Recovery

This module formalizes the simplified linearized system and its equivalence to the Section 4.2
minimal-dimension assumption (lines 293–297) in Wenshuo Guo and Fang-Wei Fu, *Polynomial-Time Key
Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes* (`arXiv:2112.15466v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.simplifiedLinearizedMap`,
  `Papers.arxiv_2112_15466.simplifiedLinearizedSolutionSpace`,
  `Papers.arxiv_2112_15466.subfieldExpandedSimplifiedMap`,
  `Papers.arxiv_2112_15466.ker_subfieldExpandedSimplifiedMap`: the simplified system
  $G_{\mathrm{gen}} X^T M^T + \mathrm{Cir}_k(\bm{u}) Y^T M^T = 0$ and its base-field expansion
  over $F$.
* `Papers.arxiv_2112_15466.simplifiedZeroYSubspace`,
  `Papers.arxiv_2112_15466.finrank_simplifiedZeroYSubspace`,
  `Papers.arxiv_2112_15466.finrank_simplifiedLinearizedSolutionSpace_eq_iff_snd_eq_zero`,
  `Papers.arxiv_2112_15466.finrank_ker_subfieldExpandedSimplifiedMap_eq_iff_snd_eq_zero`:
  characterizing solution-space dimension $m$ of the simplified system by $Y = 0$ on every
  solution $(X, Y)$.
* `Papers.arxiv_2112_15466.shearTransposeLinearEquiv`,
  `Papers.arxiv_2112_15466.simplifiedLinearizedMap_shearTransposeLinearEquiv`,
  `Papers.arxiv_2112_15466.linearizedTSolutionSpaceEquivSimplified`,
  `Papers.arxiv_2112_15466.finrank_linearizedTSolutionSpace_eq_simplified`,
  `Papers.arxiv_2112_15466.linearizedSystemMinimalDimAssumption_iff_simplified`: the involutive
  $F$-linear shear $(X, Y) \mapsto (X, X T^T - Y)$ identifying the full $T$-recovery solution
  space for $G_{\mathrm{pub}} = S G + \mathrm{Cir}_k(\bm{u}) T$ with the simplified solution space
  for $S G$.

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`, Section 4.2, lines 293–297):
  simplified matrix equation $G X^T M^T + \mathrm{Cir}_k(\bm{u}) Y^T M^T = 0$, Subfield Expanding
  Transform, and equivalence between solution-space dimension $m$ and $Y = 0$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. Simplified Linearized System and `Y = 0` Dimension Criterion -/

section SimplifiedSystem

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

/-- The simplified `F`-linearized map sending `(X, Y)` to
`G_gen * Xᵀ * (Mr_{n - k}(a))ᵀ + Cir_k(u) * Yᵀ * (Mr_{n - k}(a))ᵀ`. -/
noncomputable def simplifiedLinearizedMap (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) →ₗ[F]
      Matrix (Fin k) (Fin (n - k)) E :=
  (matrixTransposeSandwichLinearMap F G_gen (FiniteField.mooreMatrix F E (n - k) a)ᵀ).comp
      (LinearMap.fst F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) +
    (matrixTransposeSandwichLinearMap F (partialCirculantMatrix k u)
        (FiniteField.mooreMatrix F E (n - k) a)ᵀ).comp
      (LinearMap.snd F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F))

/-- Definitional unfolding of `simplifiedLinearizedMap`. -/
theorem simplifiedLinearizedMap_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    simplifiedLinearizedMap F G_gen u a =
      (matrixTransposeSandwichLinearMap F G_gen (FiniteField.mooreMatrix F E (n - k) a)ᵀ).comp
          (LinearMap.fst F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) +
        (matrixTransposeSandwichLinearMap F (partialCirculantMatrix k u)
            (FiniteField.mooreMatrix F E (n - k) a)ᵀ).comp
          (LinearMap.snd F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) := by rfl

/-- Evaluation of `simplifiedLinearizedMap` on `(X, Y)`. -/
@[simp, grind =]
theorem simplifiedLinearizedMap_apply (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E)
    (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :
    simplifiedLinearizedMap F G_gen u a p =
      G_gen * (p.1.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ +
        partialCirculantMatrix k u * (p.2.map (algebraMap F E))ᵀ *
          (FiniteField.mooreMatrix F E (n - k) a)ᵀ := by
  simp [simplifiedLinearizedMap]

/-- Solution space `ker (simplifiedLinearizedMap F G_gen u a)` of
`G_gen * Xᵀ * (Mr_{n - k}(a))ᵀ + Cir_k(u) * Yᵀ * (Mr_{n - k}(a))ᵀ = 0`. -/
noncomputable def simplifiedLinearizedSolutionSpace (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    Submodule F (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :=
  LinearMap.ker (simplifiedLinearizedMap F G_gen u a)

/-- Definitional unfolding of `simplifiedLinearizedSolutionSpace`. -/
theorem simplifiedLinearizedSolutionSpace_def (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (a : Fin m → E) :
    simplifiedLinearizedSolutionSpace F G_gen u a =
      LinearMap.ker (simplifiedLinearizedMap F G_gen u a) := by rfl

/-- Membership characterization of `simplifiedLinearizedSolutionSpace`. -/
@[simp, grind =]
theorem mem_simplifiedLinearizedSolutionSpace_iff (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} {G_gen : Matrix (Fin k) (Fin n) E} {u : Fin n → E}
    {a : Fin m → E} {p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F} :
    p ∈ simplifiedLinearizedSolutionSpace F G_gen u a ↔
      G_gen * (p.1.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ +
        partialCirculantMatrix k u * (p.2.map (algebraMap F E))ᵀ *
          (FiniteField.mooreMatrix F E (n - k) a)ᵀ = 0 := by
  simp [simplifiedLinearizedSolutionSpace]

/-- Subfield-expanded `F`-linear map of `simplifiedLinearizedMap F G_gen u a`. -/
noncomputable def subfieldExpandedSimplifiedMap {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E) :
    (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) →ₗ[F]
      (Fin k × Fin (n - k) × Fin m → F) :=
  subfieldExpandMatrixLinearMap ha (simplifiedLinearizedMap F G_gen u a)

/-- Definitional unfolding of `subfieldExpandedSimplifiedMap`. -/
theorem subfieldExpandedSimplifiedMap_def {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E) :
    subfieldExpandedSimplifiedMap ha G_gen u =
      subfieldExpandMatrixLinearMap ha (simplifiedLinearizedMap F G_gen u a) := by rfl

/-- Coordinate evaluation of `subfieldExpandedSimplifiedMap`. -/
@[simp, grind =]
theorem subfieldExpandedSimplifiedMap_apply {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F)
    (idx : Fin k × Fin (n - k) × Fin m) :
    subfieldExpandedSimplifiedMap ha G_gen u p idx =
      ha.basis.repr (simplifiedLinearizedMap F G_gen u a p idx.1 idx.2.1) idx.2.2 := by
  rw [subfieldExpandedSimplifiedMap_def, subfieldExpandMatrixLinearMap_apply]

/-- Kernel preservation of `subfieldExpandedSimplifiedMap`. -/
@[simp]
theorem ker_subfieldExpandedSimplifiedMap {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m k n : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E) :
    LinearMap.ker (subfieldExpandedSimplifiedMap ha G_gen u) =
      simplifiedLinearizedSolutionSpace F G_gen u a :=
  ker_subfieldExpandMatrixLinearMap ha (simplifiedLinearizedMap F G_gen u a)

/-- The canonical `(X, 0)` subspace `{(X, 0) | G_gen * Xᵀ * (Mr_{n - k}(a))ᵀ = 0}` inside
`simplifiedLinearizedSolutionSpace F G_gen u a`. -/
noncomputable def simplifiedZeroYSubspace (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (a : Fin m → E) :
    Submodule F (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :=
  (dualMooreNullspace F G_gen a).map
    (LinearMap.inl F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F))

/-- Definitional unfolding of `simplifiedZeroYSubspace`. -/
theorem simplifiedZeroYSubspace_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (a : Fin m → E) :
    simplifiedZeroYSubspace F G_gen a =
      (dualMooreNullspace F G_gen a).map
        (LinearMap.inl F (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F)) := by rfl

/-- Membership characterization of `simplifiedZeroYSubspace`. -/
@[simp, grind =]
theorem mem_simplifiedZeroYSubspace_iff (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    {p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F} :
    p ∈ simplifiedZeroYSubspace F G_gen a ↔
      G_gen * (p.1.map (algebraMap F E))ᵀ * (FiniteField.mooreMatrix F E (n - k) a)ᵀ = 0 ∧
        p.2 = 0 := by
  rw [simplifiedZeroYSubspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨(mem_dualMooreNullspace_iff F).mp hX, rfl⟩
  · rintro ⟨hp1, hp2⟩
    exact ⟨p.1, (mem_dualMooreNullspace_iff F).mpr hp1, Prod.ext rfl hp2.symm⟩

/-- `simplifiedZeroYSubspace F G_gen a` is contained in
`simplifiedLinearizedSolutionSpace F G_gen u a` for every `u`. -/
theorem simplifiedZeroYSubspace_le (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m k n : ℕ} (G_gen : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (a : Fin m → E) :
    simplifiedZeroYSubspace F G_gen a ≤ simplifiedLinearizedSolutionSpace F G_gen u a := by
  intro p hp
  rcases (mem_simplifiedZeroYSubspace_iff F).mp hp with ⟨hp1, hp2⟩
  rw [mem_simplifiedLinearizedSolutionSpace_iff, hp1, hp2, zero_add]
  have hz : ((0 : Matrix (Fin m) (Fin n) F).map (algebraMap F E))ᵀ = 0 := by ext; simp
  rw [hz, Matrix.mul_zero, Matrix.zero_mul]

/-- For any generator matrix `G_gen` of an `[n, k]` Gabidulin code `C` (`k < n`) and basis vector
`a : Fin m → E`, `simplifiedZeroYSubspace F G_gen a` has `F`-dimension `m`. -/
theorem finrank_simplifiedZeroYSubspace (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Finite E] [Algebra F E] {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hkn : k < n) (hG_gen : C.IsGeneratorMatrix G_gen)
    (ha : IsBasisVector F a) :
    Module.finrank F (simplifiedZeroYSubspace F G_gen a) = m := by
  rw [simplifiedZeroYSubspace_def, finrank_map_of_injective _ LinearMap.inl_injective]
  exact finrank_dualMooreNullspace F hC hkn hG_gen ha

/-- For any generator matrix `G_gen` of an `[n, k]` Gabidulin code `C` (`k < n`), any basis vector
`a : Fin m → E`, and any `u : Fin n → E`, the simplified system has solution dimension `m` if and
only if every solution `(X, Y)` satisfies `Y = 0`. -/
theorem finrank_simplifiedLinearizedSolutionSpace_eq_iff_snd_eq_zero (F : Type*) [Field F]
    [Fintype F] {E : Type*} [Field E] [Finite E] [Algebra F E] {m k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hkn : k < n) (hG_gen : C.IsGeneratorMatrix G_gen)
    (ha : IsBasisVector F a) (u : Fin n → E) :
    Module.finrank F (simplifiedLinearizedSolutionSpace F G_gen u a) = m ↔
      ∀ X Y : Matrix (Fin m) (Fin n) F,
        (X, Y) ∈ simplifiedLinearizedSolutionSpace F G_gen u a → Y = 0 := by
  have hsub := simplifiedZeroYSubspace_le F G_gen u a
  have hfin0 := finrank_simplifiedZeroYSubspace F hC hkn hG_gen ha
  constructor
  · intro hfin X Y hXY
    have heq : simplifiedZeroYSubspace F G_gen a =
        simplifiedLinearizedSolutionSpace F G_gen u a :=
      Submodule.eq_of_le_of_finrank_eq hsub (hfin0.trans hfin.symm)
    exact ((mem_simplifiedZeroYSubspace_iff F).mp (heq.symm ▸ hXY)).2
  · intro hY0
    have hle' : simplifiedLinearizedSolutionSpace F G_gen u a ≤
        simplifiedZeroYSubspace F G_gen a := by
      intro p hp
      have hp2 : p.2 = 0 := hY0 p.1 p.2 hp
      rw [mem_simplifiedZeroYSubspace_iff]
      refine ⟨?_, hp2⟩
      have hmem := (mem_simplifiedLinearizedSolutionSpace_iff F).mp hp
      have hz : ((0 : Matrix (Fin m) (Fin n) F).map (algebraMap F E))ᵀ = 0 := by ext; simp
      rwa [hp2, hz, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hmem
    rw [le_antisymm hle' hsub, hfin0]

/-- Subfield-expanded formulation of `finrank_simplifiedLinearizedSolutionSpace_eq_iff_snd_eq_zero`:
the kernel of `subfieldExpandedSimplifiedMap ha G_gen u` over `F` has dimension `m` if and only if
every solution `(X, Y)` satisfies `Y = 0`. -/
theorem finrank_ker_subfieldExpandedSimplifiedMap_eq_iff_snd_eq_zero (F : Type*) [Field F]
    [Fintype F] {E : Type*} [Field E] [Finite E] [Algebra F E] {m k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G_gen : Matrix (Fin k) (Fin n) E} {a : Fin m → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hkn : k < n) (hG_gen : C.IsGeneratorMatrix G_gen)
    (ha : IsBasisVector F a) (u : Fin n → E) :
    Module.finrank F (LinearMap.ker (subfieldExpandedSimplifiedMap ha G_gen u)) = m ↔
      ∀ X Y : Matrix (Fin m) (Fin n) F,
        (X, Y) ∈ LinearMap.ker (subfieldExpandedSimplifiedMap ha G_gen u) → Y = 0 := by
  rw [ker_subfieldExpandedSimplifiedMap]
  exact finrank_simplifiedLinearizedSolutionSpace_eq_iff_snd_eq_zero F hC hkn hG_gen ha u

/-! ### 2. Shear Equivalence Between the Full and Simplified Linearized Systems -/

/-- Involutive `F`-linear shear `(X, Y) ↦ (X, X * Tᵀ - Y)` on `M_{m, n}(F) × M_{m, n}(F)`. -/
def shearTransposeLinearEquiv (F : Type*) [CommRing F] {m n : ℕ}
    (T : Matrix (Fin n) (Fin n) F) :
    (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) ≃ₗ[F]
      (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) where
  toFun p := (p.1, p.1 * Tᵀ - p.2)
  invFun q := (q.1, q.1 * Tᵀ - q.2)
  map_add' p₁ p₂ := by ext <;> simp [Matrix.add_mul]; abel
  map_smul' c p := by ext <;> simp [Matrix.smul_mul, smul_sub]
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Evaluation of `shearTransposeLinearEquiv`. -/
@[simp, grind =]
theorem shearTransposeLinearEquiv_apply (F : Type*) [CommRing F] {m n : ℕ}
    (T : Matrix (Fin n) (Fin n) F) (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :
    shearTransposeLinearEquiv F T p = (p.1, p.1 * Tᵀ - p.2) := by rfl

/-- Evaluation of `(shearTransposeLinearEquiv F T).symm`. -/
@[simp, grind =]
theorem shearTransposeLinearEquiv_symm_apply (F : Type*) [CommRing F] {m n : ℕ}
    (T : Matrix (Fin n) (Fin n) F) (q : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :
    (shearTransposeLinearEquiv F T).symm q = (q.1, q.1 * Tᵀ - q.2) := by rfl

/-- Composing `simplifiedLinearizedMap F (S * G) u a` with `shearTransposeLinearEquiv F T`
recovers `linearizedTMap F (lauTanPublicKeyMatrix F S G u T) u a` identically. -/
theorem simplifiedLinearizedMap_shearTransposeLinearEquiv (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {m k n : ℕ} (S : Matrix (Fin k) (Fin k) E)
    (G : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (T : Matrix (Fin n) (Fin n) F)
    (a : Fin m → E) (p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :
    simplifiedLinearizedMap F (S * G) u a (shearTransposeLinearEquiv F T p) =
      linearizedTMap F (lauTanPublicKeyMatrix F S G u T) u a p := by
  rw [shearTransposeLinearEquiv_apply, simplifiedLinearizedMap_apply, linearizedTMap_apply,
    lauTanPublicKeyMatrix_def]
  have hsub :
      ((p.1 * Tᵀ - p.2).map (algebraMap F E))ᵀ =
        T.map (algebraMap F E) * (p.1.map (algebraMap F E))ᵀ - (p.2.map (algebraMap F E))ᵀ := by
    have hmap : (p.1 * Tᵀ - p.2).map (algebraMap F E) =
        (p.1 * Tᵀ).map (algebraMap F E) - p.2.map (algebraMap F E) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    rw [hmap, Matrix.transpose_sub, map_algebraMap_mul_transpose p.1 T]
  simp only [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- `shearTransposeLinearEquiv F T` maps `linearizedTSolutionSpace` for
`G_pub = lauTanPublicKeyMatrix F S G u T` isomorphically onto
`simplifiedLinearizedSolutionSpace F (S * G) u a`. -/
noncomputable def linearizedTSolutionSpaceEquivSimplified (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {m k n : ℕ} (S : Matrix (Fin k) (Fin k) E)
    (G G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (T : Matrix (Fin n) (Fin n) F)
    (a : Fin m → E) (hG_pub : G_pub = lauTanPublicKeyMatrix F S G u T) :
    linearizedTSolutionSpace F G_pub u a ≃ₗ[F]
      simplifiedLinearizedSolutionSpace F (S * G) u a :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (simplifiedLinearizedSolutionSpace F (S * G) u a)
      ((shearTransposeLinearEquiv F T).toLinearMap.comp
        (linearizedTSolutionSpace F G_pub u a).subtype)
      fun ⟨p, hp⟩ ↦ by
        subst hG_pub
        rw [simplifiedLinearizedSolutionSpace_def, LinearMap.mem_ker]
        change simplifiedLinearizedMap F (S * G) u a (shearTransposeLinearEquiv F T p) = 0
        rw [simplifiedLinearizedMap_shearTransposeLinearEquiv]
        rwa [linearizedTSolutionSpace_def, LinearMap.mem_ker] at hp)
    ⟨fun ⟨p₁, _⟩ ⟨p₂, _⟩ h ↦ Subtype.ext
        ((shearTransposeLinearEquiv F T).injective (congrArg Subtype.val h)),
      fun ⟨q, hq⟩ ↦ by
        refine ⟨⟨(shearTransposeLinearEquiv F T).symm q, ?_⟩,
          Subtype.ext ((shearTransposeLinearEquiv F T).apply_symm_apply q)⟩
        subst hG_pub
        rw [linearizedTSolutionSpace_def, LinearMap.mem_ker,
          ← simplifiedLinearizedMap_shearTransposeLinearEquiv,
          (shearTransposeLinearEquiv F T).apply_symm_apply]
        rwa [simplifiedLinearizedSolutionSpace_def, LinearMap.mem_ker] at hq⟩

/-- Equality of `F`-dimensions between `linearizedTSolutionSpace` for `G_pub = S * G + Cir_k(u) T`
and `simplifiedLinearizedSolutionSpace` for `G_gen = S * G`. -/
theorem finrank_linearizedTSolutionSpace_eq_simplified (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {m k n : ℕ} (S : Matrix (Fin k) (Fin k) E)
    (G G_pub : Matrix (Fin k) (Fin n) E) (u : Fin n → E) (T : Matrix (Fin n) (Fin n) F)
    (a : Fin m → E) (hG_pub : G_pub = lauTanPublicKeyMatrix F S G u T) :
    Module.finrank F (linearizedTSolutionSpace F G_pub u a) =
      Module.finrank F (simplifiedLinearizedSolutionSpace F (S * G) u a) :=
  LinearEquiv.finrank_eq (linearizedTSolutionSpaceEquivSimplified F S G G_pub u T a hG_pub)

/-- Under a valid Lau-Tan key pair and `F`-basis vector `a : Fin m → E`,
`LinearizedSystemMinimalDimAssumption F G_pub u a` holds if and only if the simplified system for
`S * G` has solution dimension `m` (equivalently, every simplified solution `(X, Y)` has `Y = 0`).
-/
theorem linearizedSystemMinimalDimAssumption_iff_simplified {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {a : Fin m → E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) (ha : IsBasisVector F a) :
    (LinearizedSystemMinimalDimAssumption F G_pub u a ↔
      Module.finrank F (simplifiedLinearizedSolutionSpace F (S * G) u a) = m) ∧
    (LinearizedSystemMinimalDimAssumption F G_pub u a ↔
      ∀ X Y : Matrix (Fin m) (Fin n) F,
        (X, Y) ∈ simplifiedLinearizedSolutionSpace F (S * G) u a → Y = 0) := by
  have h1 : LinearizedSystemMinimalDimAssumption F G_pub u a ↔
      Module.finrank F (simplifiedLinearizedSolutionSpace F (S * G) u a) = m := by
    rw [linearizedSystemMinimalDimAssumption_iff_finrank_eq hkey ha,
      finrank_linearizedTSolutionSpace_eq_simplified F S G G_pub u T a hkey.G_pub_eq]
  refine ⟨h1, h1.trans ?_⟩
  exact finrank_simplifiedLinearizedSolutionSpace_eq_iff_snd_eq_zero F hkey.isGabidulinCode
    hkey.k_lt_n hkey.isGeneratorMatrix_mul ha u

end SimplifiedSystem

end Papers.arxiv_2112_15466
