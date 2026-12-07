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

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Symbol Map, Quantization Map, and Orthogonal Generator Products

This module formalizes the first half of Section 3.4 of Arkadiusz Jadczyk, *On the bundle of
Clifford algebras over the space of quadratic forms* (`arXiv:2103.09767v4`,
`main.tex`, lines 872–884), under standard Lean axioms:

1. **Symbol map `σ_Q` and quantization map `q_Q` (lines 872–879)**:
   specialization of Bourbaki's linear equivalence `CliffordAlgebra.bourbakiMap` /
   `CliffordAlgebra.bourbakiEquiv` to the associated symmetric bilinear form
   `F = QuadraticMap.associated Q` (`= ½ Φ`), defining `CliffordAlgebra.symbolMap`,
   `CliffordAlgebra.quantizationMap`, and `CliffordAlgebra.symbolEquiv` over any commutative ring
   with `Invertible (2 : R)`, proving mutual invertibility and equivalence with
   `CliffordAlgebra.equivExterior`, and providing exact `ringChar K ≠ 2` field specializations
   `CliffordAlgebra.symbolMapOfCharNeTwo`, `CliffordAlgebra.quantizationMapOfCharNeTwo`, and
   `CliffordAlgebra.symbolEquivOfCharNeTwo`.
2. **Pairwise orthogonal generator products (`\label{cor:3c1}`, `\label{eq:3c1}`, lines 881–884)**:
   `symbolMap_prod_ofFn_ι_of_lt_eq_zero`, `symbolMap_list_prod_ofFn_ι_of_pairwise_ortho`,
   `symbolMap_list_prod_ofFn_ι_of_pairwise_isOrtho`,
   `symbolMap_list_prod_map_ι_of_pairwise_isOrtho`, and the characteristic-`≠ 2` field theorem
   `symbolMapOfCharNeTwo_prod_ofFn_ι` showing `σ_Q(x₁ ⋯ xₙ) = x₁ ∧ ⋯ ∧ xₙ` for pairwise
   orthogonal vectors.

## Main declarations

- `CliffordAlgebra.symbolMap`, `CliffordAlgebra.quantizationMap`, `CliffordAlgebra.symbolEquiv`,
  `CliffordAlgebra.symbolEquiv_eq_equivExterior`.
- `CliffordAlgebra.symbolMapOfCharNeTwo`, `CliffordAlgebra.quantizationMapOfCharNeTwo`,
  `CliffordAlgebra.symbolEquivOfCharNeTwo`.
- `CliffordAlgebra.symbolMap_list_prod_ofFn_ι_of_pairwise_ortho`,
  `CliffordAlgebra.symbolMap_list_prod_ofFn_ι_of_pairwise_isOrtho`,
  `CliffordAlgebra.symbolMapOfCharNeTwo_prod_ofFn_ι`,
  `CliffordAlgebra.symbolMapOfCharNeTwo_prod_ofFn_ι_of_half_polar`.

## Source correspondence

- Lines 872–879 (`\sigma_Q = \bl_F`, `q_Q = \sigma_Q^{-1} = \bl_{-F}`):
  `CliffordAlgebra.symbolMap`, `CliffordAlgebra.quantizationMap`, `CliffordAlgebra.symbolEquiv`,
  `CliffordAlgebra.symbolMapOfCharNeTwo`, `CliffordAlgebra.quantizationMapOfCharNeTwo`,
  `CliffordAlgebra.symbolEquivOfCharNeTwo`.
- `\label{cor:3c1}`, `\label{eq:3c1}` (lines 881–884):
  `CliffordAlgebra.symbolMap_list_prod_ofFn_ι_of_pairwise_ortho`,
  `CliffordAlgebra.symbolMap_list_prod_ofFn_ι_of_pairwise_isOrtho`,
  `CliffordAlgebra.symbolMapOfCharNeTwo_prod_ofFn_ι`,
  `CliffordAlgebra.symbolMapOfCharNeTwo_prod_ofFn_ι_of_half_polar`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09767

open _root_.LinearMap (BilinForm)
open scoped Papers.arxiv_2103_09767.TensorAlgebra
open scoped Papers.arxiv_2103_09767.QuadraticForm
open scoped Papers.arxiv_2103_09767.LinearMap.BilinForm
open scoped Papers.arxiv_2103_09767.CliffordAlgebra

namespace CliffordAlgebra

open _root_.CliffordAlgebra

/-! ### 1. Symbol map and quantization map (`[Invertible (2 : R)]` and `ringChar K ≠ 2`) -/

section SymbolAndQuantization

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- The symbol map `σ_Q : CliffordAlgebra Q →ₗ[R] ExteriorAlgebra R M`, defined as Bourbaki's
map `λ̄_F` for the associated symmetric bilinear form `F = QuadraticMap.associated Q`. -/
def symbolMap (Q : QuadraticForm R M) : CliffordAlgebra Q →ₗ[R] ExteriorAlgebra R M :=
  bourbakiMap (Q := (0 : QuadraticForm R M)) (Q' := Q) (F := QuadraticMap.associated Q)
    (by simp [QuadraticMap.toQuadraticMap_associated])

/-- Definitional unfolding of `CliffordAlgebra.symbolMap`. -/
theorem symbolMap_def (Q : QuadraticForm R M) :
    symbolMap Q =
      bourbakiMap (Q := (0 : QuadraticForm R M)) (Q' := Q) (F := QuadraticMap.associated Q)
        (by simp [QuadraticMap.toQuadraticMap_associated]) := by
  rfl

/-- The quantization map `q_Q : ExteriorAlgebra R M →ₗ[R] CliffordAlgebra Q`, defined as
Bourbaki's map `λ̄_{-F}` for `F = QuadraticMap.associated Q`. -/
def quantizationMap (Q : QuadraticForm R M) : ExteriorAlgebra R M →ₗ[R] CliffordAlgebra Q :=
  bourbakiMap (Q := Q) (Q' := (0 : QuadraticForm R M)) (F := -QuadraticMap.associated Q)
    (by simp [QuadraticMap.toQuadraticMap_associated])

/-- Definitional unfolding of `CliffordAlgebra.quantizationMap`. -/
theorem quantizationMap_def (Q : QuadraticForm R M) :
    quantizationMap Q =
      bourbakiMap (Q := Q) (Q' := (0 : QuadraticForm R M)) (F := -QuadraticMap.associated Q)
        (by simp [QuadraticMap.toQuadraticMap_associated]) := by
  rfl

/-- The symbol linear equivalence `CliffordAlgebra Q ≃ₗ[R] ExteriorAlgebra R M` induced by the
associated symmetric bilinear form `QuadraticMap.associated Q`. -/
def symbolEquiv (Q : QuadraticForm R M) : CliffordAlgebra Q ≃ₗ[R] ExteriorAlgebra R M :=
  bourbakiEquiv (Q := (0 : QuadraticForm R M)) (Q' := Q) (F := QuadraticMap.associated Q)
    (by simp [QuadraticMap.toQuadraticMap_associated])

/-- Definitional unfolding of `CliffordAlgebra.symbolEquiv`. -/
theorem symbolEquiv_def (Q : QuadraticForm R M) :
    symbolEquiv Q =
      bourbakiEquiv (Q := (0 : QuadraticForm R M)) (Q' := Q) (F := QuadraticMap.associated Q)
        (by simp [QuadraticMap.toQuadraticMap_associated]) := by
  rfl

/-- Applying `CliffordAlgebra.symbolEquiv Q` evaluates `CliffordAlgebra.symbolMap Q`. -/
@[simp, grind =]
theorem symbolEquiv_apply (Q : QuadraticForm R M) (u : CliffordAlgebra Q) :
    symbolEquiv Q u = symbolMap Q u := by
  rw [symbolEquiv_def, symbolMap_def, bourbakiEquiv_apply]

/-- Coercing `CliffordAlgebra.symbolEquiv Q` to a linear map gives `CliffordAlgebra.symbolMap Q`.
-/
@[simp]
theorem symbolEquiv_toLinearMap (Q : QuadraticForm R M) :
    (symbolEquiv Q).toLinearMap = symbolMap Q := by
  rw [symbolEquiv_def, symbolMap_def, bourbakiEquiv_toLinearMap]

/-- Evaluating `(CliffordAlgebra.symbolEquiv Q).symm` recovers `CliffordAlgebra.quantizationMap Q`.
-/
@[simp, grind =]
theorem symbolEquiv_symm_apply (Q : QuadraticForm R M) (w : ExteriorAlgebra R M) :
    (symbolEquiv Q).symm w = quantizationMap Q w := by
  rw [symbolEquiv_def, bourbakiEquiv_symm_apply, quantizationMap_def]

/-- Coercing `(CliffordAlgebra.symbolEquiv Q).symm` to a linear map gives
`CliffordAlgebra.quantizationMap Q`. -/
@[simp]
theorem symbolEquiv_symm_toLinearMap (Q : QuadraticForm R M) :
    (symbolEquiv Q).symm.toLinearMap = quantizationMap Q :=
  LinearMap.ext fun w ↦ symbolEquiv_symm_apply Q w

/-- `symbolMap Q ∘ₗ quantizationMap Q = LinearMap.id`. -/
@[simp]
theorem symbolMap_comp_quantizationMap (Q : QuadraticForm R M) :
    symbolMap Q ∘ₗ quantizationMap Q = LinearMap.id := by
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← symbolEquiv_symm_apply, ← symbolEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- `quantizationMap Q ∘ₗ symbolMap Q = LinearMap.id`. -/
@[simp]
theorem quantizationMap_comp_symbolMap (Q : QuadraticForm R M) :
    quantizationMap Q ∘ₗ symbolMap Q = LinearMap.id := by
  refine LinearMap.ext fun u ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← symbolEquiv_apply, ← symbolEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- Applying `symbolMap Q` after `quantizationMap Q` is the identity on `ExteriorAlgebra R M`. -/
@[simp]
theorem symbolMap_quantizationMap (Q : QuadraticForm R M) (w : ExteriorAlgebra R M) :
    symbolMap Q (quantizationMap Q w) = w :=
  LinearMap.congr_fun (symbolMap_comp_quantizationMap Q) w

/-- Applying `quantizationMap Q` after `symbolMap Q` is the identity on `CliffordAlgebra Q`. -/
@[simp]
theorem quantizationMap_symbolMap (Q : QuadraticForm R M) (u : CliffordAlgebra Q) :
    quantizationMap Q (symbolMap Q u) = u :=
  LinearMap.congr_fun (quantizationMap_comp_symbolMap Q) u

/-- `CliffordAlgebra.symbolMap Q` agrees with the underlying linear map of Mathlib's
`CliffordAlgebra.equivExterior Q`. -/
theorem symbolMap_eq_equivExterior_toLinearMap (Q : QuadraticForm R M) :
    symbolMap Q = (CliffordAlgebra.equivExterior Q).toLinearMap := by
  rw [symbolMap_def, bourbakiMap_def]
  ext u
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r => simp [equivExterior]
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | ι_mul a x ih =>
    simp only [LinearEquiv.coe_coe, equivExterior_ι_mul, changeForm_ι_mul, ih]
    have hassoc : (-QuadraticMap.associated (R := R) Q) x =
        QuadraticMap.associated (R := R) (-Q) x := by simp
    rw [← hassoc, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, sub_neg_eq_add]

/-- `CliffordAlgebra.symbolEquiv Q` coincides with Mathlib's `CliffordAlgebra.equivExterior Q`. -/
theorem symbolEquiv_eq_equivExterior (Q : QuadraticForm R M) :
    symbolEquiv Q = CliffordAlgebra.equivExterior Q :=
  LinearEquiv.toLinearMap_inj.mp
    ((symbolEquiv_toLinearMap Q).trans (symbolMap_eq_equivExterior_toLinearMap Q))

@[simp, grind =]
theorem symbolMap_one (Q : QuadraticForm R M) : symbolMap Q 1 = 1 := by
  rw [symbolMap_def, bourbakiMap_one]

@[simp, grind =]
theorem symbolMap_algebraMap (Q : QuadraticForm R M) (r : R) :
    symbolMap Q (algebraMap R (CliffordAlgebra Q) r) = algebraMap R (ExteriorAlgebra R M) r := by
  rw [symbolMap_def, bourbakiMap_algebraMap]

@[simp, grind =]
theorem symbolMap_ι (Q : QuadraticForm R M) (x : M) :
    symbolMap Q (CliffordAlgebra.ι Q x) = ExteriorAlgebra.ι R x := by
  rw [symbolMap_def, bourbakiMap_ι]

/-- Left generator-product recursion for `CliffordAlgebra.symbolMap Q`. -/
theorem symbolMap_ι_mul (Q : QuadraticForm R M) (x : M) (w : CliffordAlgebra Q) :
    symbolMap Q (CliffordAlgebra.ι Q x * w) =
      CliffordAlgebra.contractLeft (QuadraticMap.associated Q x) (symbolMap Q w) +
        ExteriorAlgebra.ι R x * symbolMap Q w := by
  rw [symbolMap_def, bourbakiMap_ι_mul, contractBilin_apply]

/-- Two-vector formula `σ_Q (x y) = F(x, y) · 1 + x ∧ y` for `CliffordAlgebra.symbolMap Q`. -/
theorem symbolMap_ι_mul_ι (Q : QuadraticForm R M) (x y : M) :
    symbolMap Q (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y) =
      algebraMap R (ExteriorAlgebra R M) (QuadraticMap.associated Q x y) +
        ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y := by
  rw [symbolMap_def, bourbakiMap_ι_mul_ι]

/-- `CliffordAlgebra.symbolMap Q` commutes with left contraction `CliffordAlgebra.contractLeft`. -/
theorem symbolMap_contractLeft (Q : QuadraticForm R M) (f : Module.Dual R M)
    (w : CliffordAlgebra Q) :
    symbolMap Q (CliffordAlgebra.contractLeft f w) =
      CliffordAlgebra.contractLeft f (symbolMap Q w) := by
  rw [symbolMap_def, bourbakiMap_contractLeft]

/-- `CliffordAlgebra.symbolMap Q` commutes with `CliffordAlgebra.involute`. -/
@[simp, grind =]
theorem symbolMap_involute (Q : QuadraticForm R M) (w : CliffordAlgebra Q) :
    symbolMap Q (involute w) = involute (symbolMap Q w) := by
  rw [symbolMap_def, bourbakiMap_involute]

/-- `CliffordAlgebra.symbolMap Q` commutes with `CliffordAlgebra.reverse`. -/
theorem symbolMap_reverse (Q : QuadraticForm R M) (w : CliffordAlgebra Q) :
    symbolMap Q (reverse w) = reverse (symbolMap Q w) := by
  rw [symbolMap_def]
  exact bourbakiMap_reverse _ ⟨fun x y ↦ QuadraticMap.associated_isSymm R Q x y⟩ w

/-- `CliffordAlgebra.symbolMap Q` preserves the `ℤ/2ℤ`-parity grading `evenOdd`. -/
@[simp, grind =]
theorem symbolMap_mem_evenOdd_iff (Q : QuadraticForm R M) (i : ZMod 2) (w : CliffordAlgebra Q) :
    symbolMap Q w ∈ evenOdd (0 : QuadraticForm R M) i ↔ w ∈ evenOdd Q i := by
  rw [symbolMap_def, bourbakiMap_mem_evenOdd_iff]

theorem symbolMap_bijective (Q : QuadraticForm R M) : Function.Bijective (symbolMap Q) := by
  rw [show (⇑(symbolMap Q) : _ → _) = ⇑(symbolEquiv Q) from
    funext fun u ↦ (symbolEquiv_apply Q u).symm]
  exact (symbolEquiv Q).bijective

theorem symbolMap_injective (Q : QuadraticForm R M) : Function.Injective (symbolMap Q) :=
  (symbolMap_bijective Q).injective

theorem symbolMap_surjective (Q : QuadraticForm R M) : Function.Surjective (symbolMap Q) :=
  (symbolMap_bijective Q).surjective

@[simp, grind =]
theorem quantizationMap_one (Q : QuadraticForm R M) : quantizationMap Q 1 = 1 := by
  rw [quantizationMap_def, bourbakiMap_one]

@[simp, grind =]
theorem quantizationMap_algebraMap (Q : QuadraticForm R M) (r : R) :
    quantizationMap Q (algebraMap R (ExteriorAlgebra R M) r) =
      algebraMap R (CliffordAlgebra Q) r := by
  rw [quantizationMap_def, bourbakiMap_algebraMap]

@[simp, grind =]
theorem quantizationMap_ι (Q : QuadraticForm R M) (x : M) :
    quantizationMap Q (ExteriorAlgebra.ι R x) = CliffordAlgebra.ι Q x := by
  rw [quantizationMap_def, bourbakiMap_ι]

/-- Left generator-product recursion for `CliffordAlgebra.quantizationMap Q`. -/
theorem quantizationMap_ι_mul (Q : QuadraticForm R M) (x : M) (w : ExteriorAlgebra R M) :
    quantizationMap Q (ExteriorAlgebra.ι R x * w) =
      CliffordAlgebra.ι Q x * quantizationMap Q w -
        CliffordAlgebra.contractLeft (QuadraticMap.associated Q x) (quantizationMap Q w) := by
  rw [quantizationMap_def, bourbakiMap_ι_mul, contractBilin_apply, LinearMap.neg_apply, map_neg,
    LinearMap.neg_apply, sub_eq_add_neg, add_comm]

/-- Two-vector formula `q_Q (x ∧ y) = x y - F(x, y) · 1` for `CliffordAlgebra.quantizationMap Q`.
-/
theorem quantizationMap_ι_mul_ι (Q : QuadraticForm R M) (x y : M) :
    quantizationMap Q (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y) =
      CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y -
        algebraMap R (CliffordAlgebra Q) (QuadraticMap.associated Q x y) := by
  rw [quantizationMap_ι_mul, quantizationMap_ι, CliffordAlgebra.contractLeft_ι]

/-- `CliffordAlgebra.quantizationMap Q` commutes with left contraction
`CliffordAlgebra.contractLeft`. -/
theorem quantizationMap_contractLeft (Q : QuadraticForm R M) (f : Module.Dual R M)
    (w : ExteriorAlgebra R M) :
    quantizationMap Q (CliffordAlgebra.contractLeft f w) =
      CliffordAlgebra.contractLeft f (quantizationMap Q w) := by
  rw [quantizationMap_def, bourbakiMap_contractLeft]

/-- `CliffordAlgebra.quantizationMap Q` commutes with `CliffordAlgebra.involute`. -/
@[simp, grind =]
theorem quantizationMap_involute (Q : QuadraticForm R M) (w : ExteriorAlgebra R M) :
    quantizationMap Q (involute w) = involute (quantizationMap Q w) := by
  rw [quantizationMap_def, bourbakiMap_involute]

/-- `CliffordAlgebra.quantizationMap Q` commutes with `CliffordAlgebra.reverse`. -/
theorem quantizationMap_reverse (Q : QuadraticForm R M) (w : ExteriorAlgebra R M) :
    quantizationMap Q (reverse w) = reverse (quantizationMap Q w) := by
  rw [quantizationMap_def]
  exact bourbakiMap_reverse _ ⟨fun x y ↦ by simp [QuadraticMap.associated_isSymm]⟩ w

/-- `CliffordAlgebra.quantizationMap Q` preserves the `ℤ/2ℤ`-parity grading `evenOdd`. -/
@[simp, grind =]
theorem quantizationMap_mem_evenOdd_iff (Q : QuadraticForm R M) (i : ZMod 2)
    (w : ExteriorAlgebra R M) :
    quantizationMap Q w ∈ evenOdd Q i ↔ w ∈ evenOdd (0 : QuadraticForm R M) i := by
  rw [quantizationMap_def, bourbakiMap_mem_evenOdd_iff]

theorem quantizationMap_bijective (Q : QuadraticForm R M) :
    Function.Bijective (quantizationMap Q) := by
  rw [show (⇑(quantizationMap Q) : _ → _) = ⇑(symbolEquiv Q).symm from
    funext fun w ↦ (symbolEquiv_symm_apply Q w).symm]
  exact (symbolEquiv Q).symm.bijective

theorem quantizationMap_injective (Q : QuadraticForm R M) :
    Function.Injective (quantizationMap Q) :=
  (quantizationMap_bijective Q).injective

theorem quantizationMap_surjective (Q : QuadraticForm R M) :
    Function.Surjective (quantizationMap Q) :=
  (quantizationMap_bijective Q).surjective

end SymbolAndQuantization

section CharNeTwoField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

@[instance_reducible]
private def invertibleTwoOfRingCharNeTwo (hchar : ringChar K ≠ 2) : Invertible (2 : K) :=
  invertibleOfNonzero (Ring.two_ne_zero hchar)

/-- Symbol map `σ_Q : CliffordAlgebra Q →ₗ[K] ExteriorAlgebra K V` over any field `K` of
characteristic `≠ 2`, requiring only `hchar : ringChar K ≠ 2`. -/
def symbolMapOfCharNeTwo (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    CliffordAlgebra Q →ₗ[K] ExteriorAlgebra K V :=
  let _ := invertibleTwoOfRingCharNeTwo hchar
  symbolMap Q

/-- Definitional unfolding of `CliffordAlgebra.symbolMapOfCharNeTwo`. -/
theorem symbolMapOfCharNeTwo_def (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    symbolMapOfCharNeTwo hchar Q =
      let _ : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hchar)
      symbolMap Q := by
  rfl

/-- Agreement between `CliffordAlgebra.symbolMapOfCharNeTwo` and `CliffordAlgebra.symbolMap` when
`[Invertible (2 : K)]` is in scope. -/
theorem symbolMapOfCharNeTwo_eq_symbolMap [Invertible (2 : K)] (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) :
    symbolMapOfCharNeTwo hchar Q = symbolMap Q := by
  rw [symbolMapOfCharNeTwo_def]
  exact congrArg (fun inst ↦ @symbolMap K V _ inst _ _ Q) (Subsingleton.elim _ _)

/-- Quantization map `q_Q : ExteriorAlgebra K V →ₗ[K] CliffordAlgebra Q` over any field `K` of
characteristic `≠ 2`, requiring only `hchar : ringChar K ≠ 2`. -/
def quantizationMapOfCharNeTwo (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    ExteriorAlgebra K V →ₗ[K] CliffordAlgebra Q :=
  let _ := invertibleTwoOfRingCharNeTwo hchar
  quantizationMap Q

/-- Definitional unfolding of `CliffordAlgebra.quantizationMapOfCharNeTwo`. -/
theorem quantizationMapOfCharNeTwo_def (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    quantizationMapOfCharNeTwo hchar Q =
      let _ : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hchar)
      quantizationMap Q := by
  rfl

/-- Agreement between `CliffordAlgebra.quantizationMapOfCharNeTwo` and
`CliffordAlgebra.quantizationMap` when `[Invertible (2 : K)]` is in scope. -/
theorem quantizationMapOfCharNeTwo_eq_quantizationMap [Invertible (2 : K)]
    (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    quantizationMapOfCharNeTwo hchar Q = quantizationMap Q := by
  rw [quantizationMapOfCharNeTwo_def]
  exact congrArg (fun inst ↦ @quantizationMap K V _ inst _ _ Q) (Subsingleton.elim _ _)

/-- Symbol linear equivalence `CliffordAlgebra Q ≃ₗ[K] ExteriorAlgebra K V` over any field `K` of
characteristic `≠ 2`, requiring only `hchar : ringChar K ≠ 2`. -/
def symbolEquivOfCharNeTwo (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    CliffordAlgebra Q ≃ₗ[K] ExteriorAlgebra K V :=
  let _ := invertibleTwoOfRingCharNeTwo hchar
  symbolEquiv Q

/-- Definitional unfolding of `CliffordAlgebra.symbolEquivOfCharNeTwo`. -/
theorem symbolEquivOfCharNeTwo_def (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    symbolEquivOfCharNeTwo hchar Q =
      let _ : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hchar)
      symbolEquiv Q := by
  rfl

/-- Agreement between `CliffordAlgebra.symbolEquivOfCharNeTwo` and `CliffordAlgebra.symbolEquiv`
when `[Invertible (2 : K)]` is in scope. -/
theorem symbolEquivOfCharNeTwo_eq_symbolEquiv [Invertible (2 : K)] (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) :
    symbolEquivOfCharNeTwo hchar Q = symbolEquiv Q := by
  rw [symbolEquivOfCharNeTwo_def]
  exact congrArg (fun inst ↦ @symbolEquiv K V _ inst _ _ Q) (Subsingleton.elim _ _)

@[simp, grind =]
theorem symbolEquivOfCharNeTwo_apply (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V)
    (u : CliffordAlgebra Q) :
    symbolEquivOfCharNeTwo hchar Q u = symbolMapOfCharNeTwo hchar Q u := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolEquivOfCharNeTwo_eq_symbolEquiv hchar Q,
    symbolMapOfCharNeTwo_eq_symbolMap hchar Q, symbolEquiv_apply]

@[simp]
theorem symbolEquivOfCharNeTwo_toLinearMap (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    (symbolEquivOfCharNeTwo hchar Q).toLinearMap = symbolMapOfCharNeTwo hchar Q := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolEquivOfCharNeTwo_eq_symbolEquiv hchar Q,
    symbolMapOfCharNeTwo_eq_symbolMap hchar Q, symbolEquiv_toLinearMap]

@[simp, grind =]
theorem symbolEquivOfCharNeTwo_symm_apply (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V)
    (w : ExteriorAlgebra K V) :
    (symbolEquivOfCharNeTwo hchar Q).symm w = quantizationMapOfCharNeTwo hchar Q w := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolEquivOfCharNeTwo_eq_symbolEquiv hchar Q,
    quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q]
  exact symbolEquiv_symm_apply Q w

@[simp]
theorem symbolEquivOfCharNeTwo_symm_toLinearMap (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) :
    (symbolEquivOfCharNeTwo hchar Q).symm.toLinearMap = quantizationMapOfCharNeTwo hchar Q :=
  LinearMap.ext fun w ↦ symbolEquivOfCharNeTwo_symm_apply hchar Q w

@[simp]
theorem symbolMapOfCharNeTwo_comp_quantizationMapOfCharNeTwo (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) :
    symbolMapOfCharNeTwo hchar Q ∘ₗ quantizationMapOfCharNeTwo hchar Q = LinearMap.id := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolMapOfCharNeTwo_eq_symbolMap hchar Q,
    quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q]
  exact symbolMap_comp_quantizationMap Q

@[simp]
theorem quantizationMapOfCharNeTwo_comp_symbolMapOfCharNeTwo (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) :
    quantizationMapOfCharNeTwo hchar Q ∘ₗ symbolMapOfCharNeTwo hchar Q = LinearMap.id := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolMapOfCharNeTwo_eq_symbolMap hchar Q,
    quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q]
  exact quantizationMap_comp_symbolMap Q

@[simp]
theorem symbolMapOfCharNeTwo_quantizationMapOfCharNeTwo (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) (w : ExteriorAlgebra K V) :
    symbolMapOfCharNeTwo hchar Q (quantizationMapOfCharNeTwo hchar Q w) = w :=
  LinearMap.congr_fun (symbolMapOfCharNeTwo_comp_quantizationMapOfCharNeTwo hchar Q) w

@[simp]
theorem quantizationMapOfCharNeTwo_symbolMapOfCharNeTwo (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) (u : CliffordAlgebra Q) :
    quantizationMapOfCharNeTwo hchar Q (symbolMapOfCharNeTwo hchar Q u) = u :=
  LinearMap.congr_fun (quantizationMapOfCharNeTwo_comp_symbolMapOfCharNeTwo hchar Q) u

@[simp, grind =]
theorem symbolMapOfCharNeTwo_one (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    symbolMapOfCharNeTwo hchar Q 1 = 1 := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolMapOfCharNeTwo_eq_symbolMap hchar Q, symbolMap_one]

@[simp, grind =]
theorem symbolMapOfCharNeTwo_algebraMap (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V)
    (r : K) :
    symbolMapOfCharNeTwo hchar Q (algebraMap K (CliffordAlgebra Q) r) =
      algebraMap K (ExteriorAlgebra K V) r := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolMapOfCharNeTwo_eq_symbolMap hchar Q, symbolMap_algebraMap]

@[simp, grind =]
theorem symbolMapOfCharNeTwo_ι (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) (x : V) :
    symbolMapOfCharNeTwo hchar Q (CliffordAlgebra.ι Q x) = ExteriorAlgebra.ι K x := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolMapOfCharNeTwo_eq_symbolMap hchar Q, symbolMap_ι]

/-- Left generator-product recursion for `CliffordAlgebra.symbolMapOfCharNeTwo`. -/
theorem symbolMapOfCharNeTwo_ι_mul (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) (x : V)
    (w : CliffordAlgebra Q) :
    symbolMapOfCharNeTwo hchar Q (CliffordAlgebra.ι Q x * w) =
      CliffordAlgebra.contractLeft ((2 : K)⁻¹ • Q.polarBilin x)
          (symbolMapOfCharNeTwo hchar Q w) +
        ExteriorAlgebra.ι K x * symbolMapOfCharNeTwo hchar Q w := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolMapOfCharNeTwo_eq_symbolMap hchar Q, symbolMap_ι_mul]
  have hdual : QuadraticMap.associated (R := K) Q x = (2 : K)⁻¹ • Q.polarBilin x := by
    ext y
    rw [QuadraticMap.associated_apply, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
      Module.End.smul_def, QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul,
      smul_eq_mul, invOf_eq_inv]
    rfl
  rw [hdual]

@[simp, grind =]
theorem quantizationMapOfCharNeTwo_one (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    quantizationMapOfCharNeTwo hchar Q 1 = 1 := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q, quantizationMap_one]

@[simp, grind =]
theorem quantizationMapOfCharNeTwo_algebraMap (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V)
    (r : K) :
    quantizationMapOfCharNeTwo hchar Q (algebraMap K (ExteriorAlgebra K V) r) =
      algebraMap K (CliffordAlgebra Q) r := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q, quantizationMap_algebraMap]

@[simp, grind =]
theorem quantizationMapOfCharNeTwo_ι (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) (x : V) :
    quantizationMapOfCharNeTwo hchar Q (ExteriorAlgebra.ι K x) = CliffordAlgebra.ι Q x := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q, quantizationMap_ι]

/-- Left generator-product recursion for `CliffordAlgebra.quantizationMapOfCharNeTwo`. -/
theorem quantizationMapOfCharNeTwo_ι_mul (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V)
    (x : V) (w : ExteriorAlgebra K V) :
    quantizationMapOfCharNeTwo hchar Q (ExteriorAlgebra.ι K x * w) =
      CliffordAlgebra.ι Q x * quantizationMapOfCharNeTwo hchar Q w -
        CliffordAlgebra.contractLeft ((2 : K)⁻¹ • Q.polarBilin x)
          (quantizationMapOfCharNeTwo hchar Q w) := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q, quantizationMap_ι_mul]
  have hdual : QuadraticMap.associated (R := K) Q x = (2 : K)⁻¹ • Q.polarBilin x := by
    ext y
    rw [QuadraticMap.associated_apply, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
      Module.End.smul_def, QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul,
      smul_eq_mul, invOf_eq_inv]
    rfl
  rw [hdual]

/-- `CliffordAlgebra.symbolMapOfCharNeTwo hchar Q` is bijective. -/
theorem symbolMapOfCharNeTwo_bijective (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    Function.Bijective (symbolMapOfCharNeTwo hchar Q) := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolMapOfCharNeTwo_eq_symbolMap hchar Q]
  exact symbolMap_bijective Q

/-- `CliffordAlgebra.symbolMapOfCharNeTwo hchar Q` is injective. -/
theorem symbolMapOfCharNeTwo_injective (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    Function.Injective (symbolMapOfCharNeTwo hchar Q) :=
  (symbolMapOfCharNeTwo_bijective hchar Q).injective

/-- `CliffordAlgebra.symbolMapOfCharNeTwo hchar Q` is surjective. -/
theorem symbolMapOfCharNeTwo_surjective (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    Function.Surjective (symbolMapOfCharNeTwo hchar Q) :=
  (symbolMapOfCharNeTwo_bijective hchar Q).surjective

/-- `CliffordAlgebra.quantizationMapOfCharNeTwo hchar Q` is bijective. -/
theorem quantizationMapOfCharNeTwo_bijective (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    Function.Bijective (quantizationMapOfCharNeTwo hchar Q) := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [quantizationMapOfCharNeTwo_eq_quantizationMap hchar Q]
  exact quantizationMap_bijective Q

/-- `CliffordAlgebra.quantizationMapOfCharNeTwo hchar Q` is injective. -/
theorem quantizationMapOfCharNeTwo_injective (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    Function.Injective (quantizationMapOfCharNeTwo hchar Q) :=
  (quantizationMapOfCharNeTwo_bijective hchar Q).injective

/-- `CliffordAlgebra.quantizationMapOfCharNeTwo hchar Q` is surjective. -/
theorem quantizationMapOfCharNeTwo_surjective (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V) :
    Function.Surjective (quantizationMapOfCharNeTwo hchar Q) :=
  (quantizationMapOfCharNeTwo_bijective hchar Q).surjective

end CharNeTwoField

/-! ### 2. Symbol map on pairwise orthogonal generator products -/

section OrthogonalProducts

section CommRing

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- If `x : Fin n → M` satisfies `QuadraticMap.associated Q (x i) (x j) = 0` for all `i < j`,
then `CliffordAlgebra.symbolMap Q` sends `(List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod` to the
corresponding exterior product `(List.ofFn (ExteriorAlgebra.ι R ∘ x)).prod`. -/
theorem symbolMap_prod_ofFn_ι_of_lt_eq_zero (Q : QuadraticForm R M) {n : ℕ} (x : Fin n → M)
    (hortho : ∀ i j : Fin n, i < j → QuadraticMap.associated (R := R) Q (x i) (x j) = 0) :
    symbolMap Q (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod =
      (List.ofFn (ExteriorAlgebra.ι R ∘ x)).prod := by
  rw [symbolMap_def]
  exact bourbakiMap_prod_ofFn_ι_of_lt_eq_zero _ x hortho

/-- If `x : Fin n → M` is pairwise orthogonal with respect to `QuadraticMap.associated Q`, then
`CliffordAlgebra.symbolMap Q` maps `(List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod` to
`(List.ofFn (ExteriorAlgebra.ι R ∘ x)).prod`. -/
theorem symbolMap_list_prod_ofFn_ι_of_pairwise_ortho (Q : QuadraticForm R M) {n : ℕ}
    (x : Fin n → M)
    (hortho : ∀ i j : Fin n, i ≠ j → QuadraticMap.associated (R := R) Q (x i) (x j) = 0) :
    symbolMap Q (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod =
      (List.ofFn (ExteriorAlgebra.ι R ∘ x)).prod :=
  symbolMap_prod_ofFn_ι_of_lt_eq_zero Q x fun i j hij ↦ hortho i j hij.ne

/-- Orthogonality form using `QuadraticMap.IsOrtho`: if `x : Fin n → M` satisfies
`Q.IsOrtho (x i) (x j)` for all `i ≠ j`, then `symbolMap Q` preserves the ordered generator
product. -/
theorem symbolMap_list_prod_ofFn_ι_of_pairwise_isOrtho (Q : QuadraticForm R M) {n : ℕ}
    (x : Fin n → M) (hortho : ∀ i j : Fin n, i ≠ j → Q.IsOrtho (x i) (x j)) :
    symbolMap Q (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod =
      (List.ofFn (ExteriorAlgebra.ι R ∘ x)).prod :=
  symbolMap_list_prod_ofFn_ι_of_pairwise_ortho Q x fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)

/-- List-pairwise form via `equivExterior_prod_map_ι_of_pairwise_isOrtho`: if
`l.Pairwise Q.IsOrtho`, then `symbolMap Q (l.map (CliffordAlgebra.ι Q)).prod` equals
`(l.map (ExteriorAlgebra.ι R)).prod`. -/
theorem symbolMap_list_prod_map_ι_of_pairwise_isOrtho (Q : QuadraticForm R M) {l : List M}
    (hl : l.Pairwise Q.IsOrtho) :
    symbolMap Q (l.map (CliffordAlgebra.ι Q)).prod = (l.map (ExteriorAlgebra.ι R)).prod := by
  rw [symbolMap_eq_equivExterior_toLinearMap, LinearEquiv.coe_coe]
  exact equivExterior_prod_map_ι_of_pairwise_isOrtho Q hl

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field `K` of characteristic `≠ 2`, if `x : Fin n → V` is pairwise orthogonal
(`∀ i j, i ≠ j → Q.IsOrtho (x i) (x j)`), then `symbolMapOfCharNeTwo hchar Q` maps
`(List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod` to `(List.ofFn (ExteriorAlgebra.ι K ∘ x)).prod`. -/
theorem symbolMapOfCharNeTwo_prod_ofFn_ι (hchar : ringChar K ≠ 2) (Q : QuadraticForm K V)
    {n : ℕ} (x : Fin n → V) (hortho : ∀ i j : Fin n, i ≠ j → Q.IsOrtho (x i) (x j)) :
    symbolMapOfCharNeTwo hchar Q (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod =
      (List.ofFn (ExteriorAlgebra.ι K ∘ x)).prod := by
  let _ := invertibleTwoOfRingCharNeTwo hchar
  rw [symbolMapOfCharNeTwo_eq_symbolMap hchar Q]
  exact symbolMap_list_prod_ofFn_ι_of_pairwise_isOrtho Q x hortho

/-- Half-polar form over a field `K` of characteristic `≠ 2`: if `x : Fin n → V` satisfies
`(2 : K)⁻¹ * QuadraticMap.polar Q (x i) (x j) = 0` for `i ≠ j`, then
`symbolMapOfCharNeTwo hchar Q` preserves the ordered generator product. -/
theorem symbolMapOfCharNeTwo_prod_ofFn_ι_of_half_polar (hchar : ringChar K ≠ 2)
    (Q : QuadraticForm K V) {n : ℕ} (x : Fin n → V)
    (hortho : ∀ i j : Fin n, i ≠ j → (2 : K)⁻¹ * QuadraticMap.polar Q (x i) (x j) = 0) :
    symbolMapOfCharNeTwo hchar Q (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod =
      (List.ofFn (ExteriorAlgebra.ι K ∘ x)).prod := by
  refine symbolMapOfCharNeTwo_prod_ofFn_ι hchar Q x fun i j hij ↦ ?_
  rw [← QuadraticMap.isOrtho_polarBilin, QuadraticMap.polarBilin_apply_apply]
  exact (mul_eq_zero.mp (hortho i j hij)).resolve_left (inv_ne_zero (Ring.two_ne_zero hchar))

end Field

end OrthogonalProducts

end CliffordAlgebra

end Papers.arxiv_2103_09767
