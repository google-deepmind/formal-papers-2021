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

public import Papers.arxiv_2112_15466.NormalBasisCirculant

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Subfield Expanding Transform and Full-Row-Rank Generator Matrix Change of Basis

This module formalizes Section 4.2 (lines 256–265) and
the generator-matrix change-of-basis theorem for Section 4.3 (Algorithm 2, Step 7) of Wenshuo Guo
and Fang-Wei Fu, *Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem Based on
Gabidulin Codes* (`arXiv:2112.15466v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.subfieldExpandCoord`,
  `Papers.arxiv_2112_15466.eq5_sum_smul_iff_eq6`,
  `Papers.arxiv_2112_15466.eq5SolutionSpace`, `Papers.arxiv_2112_15466.eq6SolutionSpace`,
  `Papers.arxiv_2112_15466.eq5SolutionSpace_eq_eq6SolutionSpace`: vector Subfield Expanding
  Transform reducing $\sum_{j=1}^n x_j \beta_j = 0$ over $E$ to $\sum_{j=1}^n x_j \bm{b}_j = 0$
  over $F^m$ with identical $F$-linear solution spaces.
* `Papers.arxiv_2112_15466.subfieldExpandEquiv`,
  `Papers.arxiv_2112_15466.subfieldExpandLinearMap`,
  `Papers.arxiv_2112_15466.subfieldExpandMatrixLinearMap`,
  `Papers.arxiv_2112_15466.ker_subfieldExpandMatrixLinearMap`,
  `Papers.arxiv_2112_15466.matrixSandwichLinearMap`,
  `Papers.arxiv_2112_15466.matrixTransposeSandwichLinearMap`,
  `Papers.arxiv_2112_15466.finrank_pi_fin_prod_three`,
  `Papers.arxiv_2112_15466.finrank_matrix_fin`,
  `Papers.arxiv_2112_15466.finrank_prod_matrix_fin`: general $F$-linear and matrix Subfield
  Expanding Transforms and variable/equation dimension formulas over $F$.
* `Papers.arxiv_2112_15466.existsUnique_isUnit_mul_eq_of_isGeneratorMatrix`,
  `Papers.arxiv_2112_15466.existsUnique_isUnit_mul_eq_of_isStandardGeneratorMatrix`: unique
  invertible row-change-of-basis matrix $S' \in \mathrm{GL}_k(E)$ satisfying $S' G' = S G$.

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`):
  - Section 4.2, Subfield Expanding Transform (lines 256–265, Equation (1) `\label{equation5}`
    and Equation (2) `\label{equation6}`).
  - Section 4.3, Algorithm 2 (`\label{algorithm2}`, Step 7, line 343).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. Section 4.2: Vector Subfield Expanding Transform -/

section VectorSubfieldExpanding

/-- Coordinate vectors `b_j : Fin m → F` of a family `β : ι → E` with respect to an `F`-basis
vector `a : Fin m → E` of `E / F`. -/
noncomputable def subfieldExpandCoord {F E ι : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) : ι → Fin m → F :=
  fun j i ↦ ha.basis.repr (β j) i

/-- Definitional unfolding of `subfieldExpandCoord`. -/
theorem subfieldExpandCoord_def {F E ι : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) :
    subfieldExpandCoord ha β = fun j i ↦ ha.basis.repr (β j) i := by rfl

/-- Coordinate evaluation of `subfieldExpandCoord`. -/
@[simp, grind =]
theorem subfieldExpandCoord_apply {F E ι : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) (j : ι) (i : Fin m) :
    subfieldExpandCoord ha β j i = ha.basis.repr (β j) i := by rfl

/-- Reconstructing `β j` as the `F`-linear combination `∑ i, b_{j, i} • a_i` of `a`. -/
theorem sum_subfieldExpandCoord_smul_eq {F E ι : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) (j : ι) :
    ∑ i : Fin m, subfieldExpandCoord ha β j i • a i = β j := by
  simpa [subfieldExpandCoord_apply, ha.basis_apply] using ha.basis.sum_repr (β j)

/-- Dot-product form `b_j aᵀ = β_j` over `E` via `algebraMap F E`. -/
theorem dotProduct_subfieldExpandCoord_eq {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) (j : ι) :
    (fun i : Fin m ↦ algebraMap F E (subfieldExpandCoord ha β j i)) ⬝ᵥ a = β j := by
  simp only [dotProduct, ← Algebra.smul_def]
  exact sum_subfieldExpandCoord_smul_eq ha β j

/-- Uniqueness of the coordinate expansion `b_j ∈ F^m` satisfying `∑ i, b_i • a_i = β j`. -/
theorem eq_subfieldExpandCoord_iff_sum_smul_eq {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) (j : ι) (b : Fin m → F) :
    b = subfieldExpandCoord ha β j ↔ ∑ i : Fin m, b i • a i = β j := by
  constructor
  · rintro rfl
    exact sum_subfieldExpandCoord_smul_eq ha β j
  · intro hb
    have hdiff : ∑ i : Fin m, (b i - subfieldExpandCoord ha β j i) • a i = 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ sub_smul (b i) (subfieldExpandCoord ha β j i) (a i),
        Finset.sum_sub_distrib, hb, sum_subfieldExpandCoord_smul_eq, sub_self]
    have hzero := (Fintype.linearIndependent_iff.mp ha.linearIndependent)
      (fun i ↦ b i - subfieldExpandCoord ha β j i) hdiff
    ext i
    exact sub_eq_zero.mp (hzero i)

/-- Expanding an `F`-linear combination `∑ j, x_j • β_j` in the basis `a` yields
`∑ i, (∑ j, x_j • b_j)_i • a_i`. -/
theorem sum_smul_eq_sum_subfieldExpandCoord_smul {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E)
    (x : ι → F) :
    ∑ j : ι, x j • β j =
      ∑ i : Fin m, (∑ j : ι, x j • subfieldExpandCoord ha β j) i • a i := by
  conv_lhs =>
    arg 2
    ext j
    rw [← sum_subfieldExpandCoord_smul_eq ha β j, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul]

/-- Dot-product form of the identity `∑ j, x_j β_j = (∑ j, x_j b_j) aᵀ`. -/
theorem sum_algebraMap_mul_eq_dotProduct_subfieldExpandCoord {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E)
    (x : ι → F) :
    ∑ j : ι, algebraMap F E (x j) * β j =
      (fun i : Fin m ↦ algebraMap F E ((∑ j : ι, x j • subfieldExpandCoord ha β j) i)) ⬝ᵥ a := by
  simp only [dotProduct, ← Algebra.smul_def]
  exact sum_smul_eq_sum_subfieldExpandCoord_smul ha β x

/-- Equivalence between `∑ j, x_j • β_j = 0` over `E` and `∑ j, x_j • b_j = 0` over `F^m`. -/
theorem eq5_sum_smul_iff_eq6 {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) (x : ι → F) :
    (∑ j : ι, x j • β j = 0) ↔ (∑ j : ι, x j • subfieldExpandCoord ha β j = 0) := by
  rw [sum_smul_eq_sum_subfieldExpandCoord_smul ha β x]
  constructor
  · intro h
    have hzero := (Fintype.linearIndependent_iff.mp ha.linearIndependent)
      (fun i ↦ (∑ j : ι, x j • subfieldExpandCoord ha β j) i) h
    ext i
    exact hzero i
  · intro h
    rw [h]
    simp

/-- Equivalence between `∑ j, algebraMap F E (x_j) * β_j = 0` over `E` and
`∑ j, x_j • b_j = 0` over `F^m`. -/
theorem eq5_sum_algebraMap_mul_iff_eq6 {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) (x : ι → F) :
    (∑ j : ι, algebraMap F E (x j) * β j = 0) ↔
      (∑ j : ι, x j • subfieldExpandCoord ha β j = 0) := by
  simp only [← Algebra.smul_def]
  exact eq5_sum_smul_iff_eq6 ha β x

/-- The `F`-submodule `{x ∈ F^ι | ∑ j, x_j • β_j = 0}` of base-field solutions to
`∑ j, x_j β_j = 0`. -/
def eq5SolutionSpace (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    (β : ι → E) : Submodule F (ι → F) where
  carrier := {x | ∑ j : ι, x j • β j = 0}
  add_mem' {x y} hx hy := by
    change ∑ j : ι, (x j + y j) • β j = 0
    simp_rw [add_smul]; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ j : ι, (c * x j) • β j = 0
    simp_rw [mul_smul]; rw [← Finset.smul_sum, hx, smul_zero]

/-- Definitional unfolding of `eq5SolutionSpace` via its carrier set. -/
theorem eq5SolutionSpace_def (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] (β : ι → E) :
    (eq5SolutionSpace F β : Set (ι → F)) = {x | ∑ j : ι, x j • β j = 0} := by rfl

/-- Membership characterization of `eq5SolutionSpace`. -/
@[simp, grind =]
theorem mem_eq5SolutionSpace_iff (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] {β : ι → E} {x : ι → F} :
    x ∈ eq5SolutionSpace F β ↔ ∑ j : ι, x j • β j = 0 := by rfl

/-- Membership characterization of `eq5SolutionSpace` via `algebraMap F E`. -/
theorem mem_eq5SolutionSpace_iff_sum_algebraMap_mul (F : Type*) [Field F] {E ι : Type*}
    [Field E] [Algebra F E] [Fintype ι] {β : ι → E} {x : ι → F} :
    x ∈ eq5SolutionSpace F β ↔ ∑ j : ι, algebraMap F E (x j) * β j = 0 := by
  simp [Algebra.smul_def]

/-- The `F`-submodule `{x ∈ F^ι | ∑ j, x_j • b_j = 0}` of base-field solutions to the subfield
expanded system `∑ j, x_j b_j = 0`. -/
noncomputable def eq6SolutionSpace (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) :
    Submodule F (ι → F) where
  carrier := {x | ∑ j : ι, x j • subfieldExpandCoord ha β j = 0}
  add_mem' {x y} hx hy := by
    change ∑ j : ι, (x j + y j) • subfieldExpandCoord ha β j = 0
    simp_rw [add_smul]; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ j : ι, (c * x j) • subfieldExpandCoord ha β j = 0
    simp_rw [mul_smul]; rw [← Finset.smul_sum, hx, smul_zero]

/-- Definitional unfolding of `eq6SolutionSpace` via its carrier set. -/
theorem eq6SolutionSpace_def (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) :
    (eq6SolutionSpace F ha β : Set (ι → F)) =
      {x | ∑ j : ι, x j • subfieldExpandCoord ha β j = 0} := by rfl

/-- Membership characterization of `eq6SolutionSpace`. -/
@[simp, grind =]
theorem mem_eq6SolutionSpace_iff (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) {β : ι → E} {x : ι → F} :
    x ∈ eq6SolutionSpace F ha β ↔ ∑ j : ι, x j • subfieldExpandCoord ha β j = 0 := by rfl

/-- The linear equation `∑ j, x_j β_j = 0` over `E` and its subfield-expanded linear system
`∑ j, x_j b_j = 0` over `F` have identical `F`-linear solution spaces. -/
theorem eq5SolutionSpace_eq_eq6SolutionSpace {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a) (β : ι → E) :
    eq5SolutionSpace F β = eq6SolutionSpace F ha β := by
  ext x; exact eq5_sum_smul_iff_eq6 ha β x

end VectorSubfieldExpanding

/-! ### 2. General `F`-Linear Map and Matrix Subfield Expanding Transform -/

section LinearMapSubfieldExpanding

/-- The canonical `F`-linear equivalence `(κ → E) ≃ₗ[F] (κ × Fin m → F)` expanding each `E`-entry
with respect to an `F`-basis vector `a : Fin m → E`. -/
noncomputable def subfieldExpandEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (κ : Type*) :
    (κ → E) ≃ₗ[F] (κ × Fin m → F) where
  toFun f p := ha.basis.repr (f p.1) p.2
  invFun g q := ∑ i : Fin m, g (q, i) • a i
  map_add' f₁ f₂ := by ext p; simp
  map_smul' c f := by ext p; simp
  left_inv f := by
    ext q
    simpa [ha.basis_apply] using ha.basis.sum_repr (f q)
  right_inv g := by
    ext ⟨q, i⟩
    classical
    have hsum : ha.basis.coord i (∑ j : Fin m, g (q, j) • ha.basis j) = g (q, i) := by
      rw [map_sum]
      simp_rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    simpa only [Module.Basis.coord_apply, ha.basis_apply] using hsum

/-- Evaluation of `subfieldExpandEquiv`. -/
@[simp, grind =]
theorem subfieldExpandEquiv_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (κ : Type*) (f : κ → E) (p : κ × Fin m) :
    subfieldExpandEquiv ha κ f p = ha.basis.repr (f p.1) p.2 := by rfl

/-- Evaluation of `(subfieldExpandEquiv ha κ).symm`. -/
@[simp, grind =]
theorem subfieldExpandEquiv_symm_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (κ : Type*) (g : κ × Fin m → F) (q : κ) :
    (subfieldExpandEquiv ha κ).symm g q = ∑ i : Fin m, g (q, i) • a i := by rfl

/-- Subfield Expanding Transform of an `F`-linear map `L : V →ₗ[F] (κ → E)`, sending `v : V` to
`fun p : κ × Fin m ↦ ha.basis.repr (L v p.1) p.2`. -/
noncomputable def subfieldExpandLinearMap {F E V κ : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] (κ → E)) : V →ₗ[F] (κ × Fin m → F) :=
  (subfieldExpandEquiv ha κ).toLinearMap.comp L

/-- Definitional unfolding of `subfieldExpandLinearMap` on vectors. -/
theorem subfieldExpandLinearMap_def {F E V κ : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] (κ → E)) :
    subfieldExpandLinearMap ha L = (subfieldExpandEquiv ha κ).toLinearMap.comp L := by rfl

/-- Coordinate evaluation of `subfieldExpandLinearMap`. -/
@[simp, grind =]
theorem subfieldExpandLinearMap_apply {F E V κ : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] (κ → E)) (v : V) (p : κ × Fin m) :
    subfieldExpandLinearMap ha L v p = ha.basis.repr (L v p.1) p.2 := by rfl

/-- `subfieldExpandLinearMap` agrees pointwise with `subfieldExpandCoord ha (L v)`. -/
theorem subfieldExpandLinearMap_apply_eq_subfieldExpandCoord {F E V κ : Type*} [Field F]
    [Field E] [Algebra F E] [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E}
    (ha : IsBasisVector F a) (L : V →ₗ[F] (κ → E)) (v : V) (p : κ × Fin m) :
    subfieldExpandLinearMap ha L v p = subfieldExpandCoord ha (L v) p.1 p.2 := by rfl

/-- `subfieldExpandLinearMap ha L v = 0` holds if and only if `L v = 0`. -/
@[simp]
theorem subfieldExpandLinearMap_eq_zero_iff {F E V κ : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] (κ → E)) (v : V) :
    subfieldExpandLinearMap ha L v = 0 ↔ L v = 0 := by
  change subfieldExpandEquiv ha κ (L v) = 0 ↔ L v = 0
  exact LinearEquiv.map_eq_zero_iff (subfieldExpandEquiv ha κ)

/-- The Subfield Expanding Transform preserves the exact `F`-linear solution space (kernel) of
any `F`-linear map `L : V →ₗ[F] (κ → E)`. -/
@[simp]
theorem ker_subfieldExpandLinearMap {F E V κ : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] (κ → E)) :
    LinearMap.ker (subfieldExpandLinearMap ha L) = LinearMap.ker L := by
  ext v
  simp only [LinearMap.mem_ker, subfieldExpandLinearMap_eq_zero_iff]

/-- On a coordinate space `V = (ι → F)`, each row `q : κ` of `subfieldExpandLinearMap ha L`
equals the subfield-expanded linear combination of the column images `j ↦ L (Pi.single j 1) q`. -/
theorem subfieldExpandLinearMap_pi_eq_sum_subfieldExpandCoord {F E ι κ : Type*} [Field F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] {m : ℕ} {a : Fin m → E}
    (ha : IsBasisVector F a) (L : (ι → F) →ₗ[F] (κ → E)) (x : ι → F) (q : κ) (i : Fin m) :
    subfieldExpandLinearMap ha L x (q, i) =
      (∑ j : ι, x j • subfieldExpandCoord ha (fun j ↦ L (Pi.single j 1) q) j) i := by
  have hx : x = ∑ j : ι, x j • Pi.single j (1 : F) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, Finset.sum_apply, subfieldExpandCoord_apply]

/-- Subfield Expanding Transform of a matrix-valued `F`-linear map `L : V →ₗ[F] Matrix ρ σ E`,
producing an `F`-linear map `V →ₗ[F] (ρ × σ × Fin m → F)`. -/
noncomputable def subfieldExpandMatrixLinearMap {F E V ρ σ : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] Matrix ρ σ E) : V →ₗ[F] (ρ × σ × Fin m → F) where
  toFun v p := ha.basis.repr (L v p.1 p.2.1) p.2.2
  map_add' v₁ v₂ := by ext p; simp
  map_smul' c v := by ext p; simp

/-- Definitional unfolding of `subfieldExpandMatrixLinearMap`. -/
theorem subfieldExpandMatrixLinearMap_def {F E V ρ σ : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] Matrix ρ σ E) :
    ⇑(subfieldExpandMatrixLinearMap ha L) =
      fun (v : V) (p : ρ × σ × Fin m) ↦ ha.basis.repr (L v p.1 p.2.1) p.2.2 := by rfl

/-- Coordinate evaluation of `subfieldExpandMatrixLinearMap`. -/
@[simp, grind =]
theorem subfieldExpandMatrixLinearMap_apply {F E V ρ σ : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] Matrix ρ σ E) (v : V) (p : ρ × σ × Fin m) :
    subfieldExpandMatrixLinearMap ha L v p = ha.basis.repr (L v p.1 p.2.1) p.2.2 := by rfl

/-- `subfieldExpandMatrixLinearMap ha L v = 0` holds if and only if `L v = 0`. -/
@[simp]
theorem subfieldExpandMatrixLinearMap_eq_zero_iff {F E V ρ σ : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] Matrix ρ σ E) (v : V) :
    subfieldExpandMatrixLinearMap ha L v = 0 ↔ L v = 0 := by
  constructor
  · intro hv
    ext r s
    apply ha.basis.repr.injective
    rw [Matrix.zero_apply, map_zero]
    ext i
    simpa [subfieldExpandMatrixLinearMap_apply] using congr_fun hv (r, s, i)
  · intro hv
    ext p
    simp [hv]

/-- The matrix Subfield Expanding Transform preserves the exact `F`-linear kernel of `L`. -/
@[simp]
theorem ker_subfieldExpandMatrixLinearMap {F E V ρ σ : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {m : ℕ} {a : Fin m → E} (ha : IsBasisVector F a)
    (L : V →ₗ[F] Matrix ρ σ E) :
    LinearMap.ker (subfieldExpandMatrixLinearMap ha L) = LinearMap.ker L := by
  ext v
  simp only [LinearMap.mem_ker, subfieldExpandMatrixLinearMap_eq_zero_iff]

/-- The `F`-linear map sending a base-field matrix `X : Matrix τ σ F` to
`A * X.map (algebraMap F E) * B : Matrix ρ₁ ρ₂ E`. -/
def matrixSandwichLinearMap (F : Type*) [CommSemiring F] {E ρ₁ τ σ ρ₂ : Type*} [Semiring E]
    [Algebra F E] [Fintype τ] [Fintype σ] (A : Matrix ρ₁ τ E) (B : Matrix σ ρ₂ E) :
    Matrix τ σ F →ₗ[F] Matrix ρ₁ ρ₂ E where
  toFun X := A * X.map (algebraMap F E) * B
  map_add' X Y := by
    rw [show (X + Y).map (algebraMap F E) = X.map (algebraMap F E) + Y.map (algebraMap F E) by
      ext; simp, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [show (c • X).map (algebraMap F E) = c • X.map (algebraMap F E) by
      ext; simp [Algebra.smul_def], Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional unfolding of `matrixSandwichLinearMap`. -/
theorem matrixSandwichLinearMap_def (F : Type*) [CommSemiring F] {E ρ₁ τ σ ρ₂ : Type*}
    [Semiring E] [Algebra F E] [Fintype τ] [Fintype σ] (A : Matrix ρ₁ τ E) (B : Matrix σ ρ₂ E) :
    ⇑(matrixSandwichLinearMap F A B) =
      fun X : Matrix τ σ F ↦ A * X.map (algebraMap F E) * B := by rfl

/-- Evaluation of `matrixSandwichLinearMap`. -/
@[simp, grind =]
theorem matrixSandwichLinearMap_apply (F : Type*) [CommSemiring F] {E ρ₁ τ σ ρ₂ : Type*}
    [Semiring E] [Algebra F E] [Fintype τ] [Fintype σ] (A : Matrix ρ₁ τ E) (B : Matrix σ ρ₂ E)
    (X : Matrix τ σ F) :
    matrixSandwichLinearMap F A B X = A * X.map (algebraMap F E) * B := by rfl

/-- The `F`-linear map sending a base-field matrix `X : Matrix τ σ F` to
`A * (X.map (algebraMap F E))ᵀ * B : Matrix ρ₁ ρ₂ E`. -/
def matrixTransposeSandwichLinearMap (F : Type*) [CommSemiring F] {E ρ₁ τ σ ρ₂ : Type*}
    [Semiring E] [Algebra F E] [Fintype σ] [Fintype τ] (A : Matrix ρ₁ σ E) (B : Matrix τ ρ₂ E) :
    Matrix τ σ F →ₗ[F] Matrix ρ₁ ρ₂ E where
  toFun X := A * (X.map (algebraMap F E))ᵀ * B
  map_add' X Y := by
    rw [show ((X + Y).map (algebraMap F E))ᵀ =
        (X.map (algebraMap F E))ᵀ + (Y.map (algebraMap F E))ᵀ by ext; simp,
      Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [show ((c • X).map (algebraMap F E))ᵀ = c • (X.map (algebraMap F E))ᵀ by
      ext; simp [Algebra.smul_def], Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional unfolding of `matrixTransposeSandwichLinearMap`. -/
theorem matrixTransposeSandwichLinearMap_def (F : Type*) [CommSemiring F] {E ρ₁ τ σ ρ₂ : Type*}
    [Semiring E] [Algebra F E] [Fintype σ] [Fintype τ] (A : Matrix ρ₁ σ E) (B : Matrix τ ρ₂ E) :
    ⇑(matrixTransposeSandwichLinearMap F A B) =
      fun X : Matrix τ σ F ↦ A * (X.map (algebraMap F E))ᵀ * B := by rfl

/-- Evaluation of `matrixTransposeSandwichLinearMap`. -/
@[simp, grind =]
theorem matrixTransposeSandwichLinearMap_apply (F : Type*) [CommSemiring F]
    {E ρ₁ τ σ ρ₂ : Type*} [Semiring E] [Algebra F E] [Fintype σ] [Fintype τ] (A : Matrix ρ₁ σ E)
    (B : Matrix τ ρ₂ E) (X : Matrix τ σ F) :
    matrixTransposeSandwichLinearMap F A B X = A * (X.map (algebraMap F E))ᵀ * B := by rfl

/-- Dimension over `F` of the subfield-expanded codomain `κ × Fin m → F` associated with an
`F`-basis vector `a : Fin m → E`. -/
theorem finrank_subfieldExpandCodomain {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    {a : Fin m → E} (ha : IsBasisVector F a) (κ : Type*) [Fintype κ] :
    Module.finrank F (κ × Fin m → F) = m * Fintype.card κ ∧
      Module.finrank F (κ × Fin m → F) = Module.finrank F E * Fintype.card κ := by
  have h1 : Module.finrank F (κ × Fin m → F) = m * Fintype.card κ := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, mul_comm]
  exact ⟨h1, h1.trans (by rw [ha.finrank_eq])⟩

/-- Dimension over `F` of the subfield-expanded matrix codomain `Fin k × Fin l × Fin m → F`,
equaling `m * k * l` equations over `F`. -/
theorem finrank_pi_fin_prod_three (F : Type*) [Field F] (k l m : ℕ) :
    Module.finrank F (Fin k × Fin l × Fin m → F) = m * k * l := by
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- Dimension over `F` of the single-matrix variable space `Matrix (Fin m) (Fin n) F`. -/
theorem finrank_matrix_fin (F : Type*) [Field F] (m n : ℕ) :
    Module.finrank F (Matrix (Fin m) (Fin n) F) = m * n := by
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Dimension over `F` of the paired-matrix variable space
`Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F`. -/
theorem finrank_prod_matrix_fin (F : Type*) [Field F] (m n : ℕ) :
    Module.finrank F (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) = 2 * m * n := by
  rw [Module.finrank_prod, finrank_matrix_fin]
  ring

end LinearMapSubfieldExpanding

/-! ### 3. Section 4.3: Full-Row-Rank Generator Matrix Change of Basis -/

section GeneratorMatrixChangeOfBasis

/-- Any `k × |ι|` generator matrix `G` of a linear code `C` of dimension `k` over `E` has
`E`-linearly independent rows. -/
theorem linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq {E ι : Type*} [Field E] {k : ℕ}
    {C : TauCeti.LinearCode E ι} {G : Matrix (Fin k) ι E} (hG : C.IsGeneratorMatrix G)
    (hfin : Module.finrank E C = k) :
    LinearIndependent E G.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    ← Matrix.generatedBy_eq_span_rows, (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG,
    hfin]

/-- Right-cancellation of matrix multiplication by a matrix `G` with linearly independent rows. -/
theorem eq_of_mul_eq_mul_of_linearIndependent_row {E ρ σ ι : Type*} [Field E] [Fintype σ]
    {M₁ M₂ : Matrix ρ σ E} {G : Matrix σ ι E} (hli : LinearIndependent E G.row)
    (hmul : M₁ * G = M₂ * G) :
    M₁ = M₂ := by
  have hinj : Function.Injective G.vecMul := Matrix.vecMul_injective_iff.mpr hli
  ext i j
  have hrow : M₁.row i ᵥ* G = M₂.row i ᵥ* G := by
    ext c
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congr_arg (fun A ↦ A i c) hmul
  exact congr_fun (hinj hrow) j

private lemma changeOfBasis_mul_generatorMatrix {E ι : Type*} [Field E] {k : ℕ}
    {C : TauCeti.LinearCode E ι} {G₁ G₂ : Matrix (Fin k) ι E}
    (hG₁ : C.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent E G₁.row)
    (hG₂ : C.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent E G₂.row) :
    (Matrix.of fun i j : Fin k ↦ (hG₂.basis hli₂).repr ((hG₁.basis hli₁) i) j) * G₂ = G₁ := by
  ext i c
  have hsum :
      ∑ j : Fin k, (hG₂.basis hli₂).repr ((hG₁.basis hli₁) i) j • (hG₂.basis hli₂) j =
        (hG₁.basis hli₁) i :=
    (hG₂.basis hli₂).sum_repr ((hG₁.basis hli₁) i)
  have hcoe := congr_arg (fun v : C ↦ C.subtype v c) hsum
  simp only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, TauCeti.LinearCode.IsGeneratorMatrix.coe_basis_apply] at hcoe
  simpa [Matrix.mul_apply] using hcoe

/-- For any two `k × |ι|` generator matrices `G₁, G₂` of a dimension-`k` linear code `C`, there
exists a unique `k × k` matrix `S'` satisfying `S' * G₂ = G₁`, and every matrix `S'` satisfying
`S' * G₂ = G₁` is invertible (`IsUnit S'`). -/
theorem existsUnique_isUnit_mul_eq_of_isGeneratorMatrix {E ι : Type*} [Field E] {k : ℕ}
    {C : TauCeti.LinearCode E ι} {G₁ G₂ : Matrix (Fin k) ι E} (hfin : Module.finrank E C = k)
    (hG₁ : C.IsGeneratorMatrix G₁) (hG₂ : C.IsGeneratorMatrix G₂) :
    (∃! S' : Matrix (Fin k) (Fin k) E, S' * G₂ = G₁) ∧
      ∀ S' : Matrix (Fin k) (Fin k) E, S' * G₂ = G₁ → IsUnit S' := by
  have hli₁ := linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hG₁ hfin
  have hli₂ := linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hG₂ hfin
  let S₀ : Matrix (Fin k) (Fin k) E :=
    Matrix.of fun i j : Fin k ↦ (hG₂.basis hli₂).repr ((hG₁.basis hli₁) i) j
  let T₀ : Matrix (Fin k) (Fin k) E :=
    Matrix.of fun i j : Fin k ↦ (hG₁.basis hli₁).repr ((hG₂.basis hli₂) i) j
  have hS₀ : S₀ * G₂ = G₁ := changeOfBasis_mul_generatorMatrix hG₁ hli₁ hG₂ hli₂
  have hT₀ : T₀ * G₁ = G₂ := changeOfBasis_mul_generatorMatrix hG₂ hli₂ hG₁ hli₁
  have huniq : ∀ S' : Matrix (Fin k) (Fin k) E, S' * G₂ = G₁ → S' = S₀ := fun S' hS' ↦
    eq_of_mul_eq_mul_of_linearIndependent_row hli₂ (hS'.trans hS₀.symm)
  have hST : S₀ * T₀ = 1 := eq_of_mul_eq_mul_of_linearIndependent_row hli₁
    (by rw [Matrix.mul_assoc, hT₀, hS₀, Matrix.one_mul])
  have hTS : T₀ * S₀ = 1 := eq_of_mul_eq_mul_of_linearIndependent_row hli₂
    (by rw [Matrix.mul_assoc, hS₀, hT₀, Matrix.one_mul])
  have hUnit₀ : IsUnit S₀ := ⟨⟨S₀, T₀, hST, hTS⟩, rfl⟩
  exact ⟨⟨S₀, hS₀, huniq⟩, fun S' hS' ↦ huniq S' hS' ▸ hUnit₀⟩

/-- Any `k × k` matrix `S'` with `S' * G₂ = G₁` between `k × |ι|` generator matrices of a
dimension-`k` linear code `C` is invertible. -/
theorem isUnit_of_mul_eq_of_isGeneratorMatrix {E ι : Type*} [Field E] {k : ℕ}
    {C : TauCeti.LinearCode E ι} {G₁ G₂ : Matrix (Fin k) ι E} {S' : Matrix (Fin k) (Fin k) E}
    (hfin : Module.finrank E C = k) (hG₁ : C.IsGeneratorMatrix G₁)
    (hG₂ : C.IsGeneratorMatrix G₂) (hS' : S' * G₂ = G₁) : IsUnit S' :=
  (existsUnique_isUnit_mul_eq_of_isGeneratorMatrix hfin hG₁ hG₂).2 S' hS'

/-- Unique existence of an invertible `k × k` matrix `S'` satisfying `S' * G₂ = G₁` between two
`k × |ι|` generator matrices of a dimension-`k` linear code `C`. -/
theorem existsUnique_isUnit_and_mul_eq_of_isGeneratorMatrix {E ι : Type*} [Field E] {k : ℕ}
    {C : TauCeti.LinearCode E ι} {G₁ G₂ : Matrix (Fin k) ι E} (hfin : Module.finrank E C = k)
    (hG₁ : C.IsGeneratorMatrix G₁) (hG₂ : C.IsGeneratorMatrix G₂) :
    ∃! S' : Matrix (Fin k) (Fin k) E, IsUnit S' ∧ S' * G₂ = G₁ := by
  obtain ⟨⟨S₀, hS₀, huniq⟩, hunit⟩ :=
    existsUnique_isUnit_mul_eq_of_isGeneratorMatrix hfin hG₁ hG₂
  exact ⟨S₀, ⟨hunit S₀ hS₀, hS₀⟩, fun S' ⟨_, hS'⟩ ↦ huniq S' hS'⟩

/-- Existence of an invertible `k × k` matrix `S'` satisfying `S' * G₂ = G₁` between two `k × |ι|`
generator matrices of a dimension-`k` linear code `C`. -/
theorem exists_isUnit_mul_eq_of_isGeneratorMatrix {E ι : Type*} [Field E] {k : ℕ}
    {C : TauCeti.LinearCode E ι} {G₁ G₂ : Matrix (Fin k) ι E} (hfin : Module.finrank E C = k)
    (hG₁ : C.IsGeneratorMatrix G₁) (hG₂ : C.IsGeneratorMatrix G₂) :
    ∃ S' : Matrix (Fin k) (Fin k) E, IsUnit S' ∧ S' * G₂ = G₁ :=
  (existsUnique_isUnit_and_mul_eq_of_isGeneratorMatrix hfin hG₁ hG₂).exists

/-- For an `[n, k]` Gabidulin code `C`, any `k × n` generator matrix `SG` of `C`, and any standard
generator matrix `G'` of `C`, there is a unique `S'` with `S' * G' = SG`, and `IsUnit S'`. -/
theorem existsUnique_isUnit_mul_eq_of_isStandardGeneratorMatrix {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {SG G' : Matrix (Fin k) (Fin n) E} (hC : RankMetric.IsGabidulinCode F k C)
    (hSG : C.IsGeneratorMatrix SG) (hG' : IsStandardGeneratorMatrix F C G') :
    (∃! S' : Matrix (Fin k) (Fin k) E, S' * G' = SG) ∧
      ∀ S' : Matrix (Fin k) (Fin k) E, S' * G' = SG → IsUnit S' :=
  existsUnique_isUnit_mul_eq_of_isGeneratorMatrix (hC.finrank_eq F) hSG hG'.isGeneratorMatrix

end GeneratorMatrixChangeOfBasis

end Papers.arxiv_2112_15466
