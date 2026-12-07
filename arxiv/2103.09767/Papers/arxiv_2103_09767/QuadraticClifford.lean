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

public import PaperLib.LinearAlgebra.TensorAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
import Mathlib.Algebra.BigOperators.Sym
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Quadratic Forms and Clifford Algebras in Arbitrary Characteristic

This module formalizes Section 2 of Arkadiusz Jadczyk, *On the bundle of Clifford algebras over
the space of quadratic forms* (`arXiv:2103.09767v4`, `main.tex`,
lines 451–559), under standard Lean axioms:

1. **Polar forms and quadratic form definitions (Section 2.1)**: homogeneous scaling, polar
   bilinearity and symmetry, alternating and skew-symmetric polar forms in characteristic `2`,
   recovery of `Q` from its polar form when `x ↦ 2 • x` is surjective in `M` or `α ↦ 2 * α` is
   injective in `R`, and comparison between Chevalley's polar definition (`QuadraticForm R M`) and
   realizability as the diagonal of a bilinear form (`QuadraticMap.IsBilinearDiagonal`).
2. **Constructing a bilinear form in arbitrary characteristic (Section 2.1.1)**: coordinate
   expansion of `Q` along any linearly ordered basis (without assuming finite dimensionality),
   the triangular bilinear form `QuadraticMap.toBilin`, and existence of a bilinear form realizing
   any quadratic form on a vector space over an arbitrary field.
3. **Affine action of bilinear forms on quadratic forms (Section 2.1.2)**: the shift action
   `LinearMap.BilinForm.shiftQuad` and its `MulAction` instance, stabilizer equal to alternating
   bilinear forms, transitivity over free modules and fields, unique symmetric shift representative
   `QuadraticMap.associated (Q' - Q)` when `2` is invertible (or `ringChar K ≠ 2`), and the
   characteristic-`2` counterexample `QuadraticForm.zmod2CrossForm` on `(ZMod 2)²`.
4. **Clifford algebra quotient presentation, universal property, and `ℤ/2ℤ`-grading (Section 2.2)**:
   the two-sided defining ideal `CliffordAlgebra.relIdeal Q` in `TensorAlgebra R M`, surjectivity
   and kernel of `TensorAlgebra.toClifford`, the quotient algebra isomorphism
   `CliffordAlgebra.quotientRelIdealEquiv`, characteristic-free properness `1 ∉ relIdeal Q` and
   nontriviality of `CliffordAlgebra Q` over free modules and fields, ungraded and `ℤ/2ℤ`-graded
   universal properties, the exterior algebra specialization `Q = 0`, and descent of the grade
   involution and reversal from `TensorAlgebra R M` to `CliffordAlgebra Q` together with the
   `±1`-eigenspace characterization of `CliffordAlgebra.evenOdd Q`.

## Main declarations

- **Section 2.1**: `QuadraticForm.map_smul_sq`, `QuadraticForm.polarBilin_apply_eq_sub`,
  `QuadraticForm.polarBilin_isSymm`, `QuadraticForm.map_smul_add_smul`,
  `QuadraticForm.polar_self_eq_two_nsmul`, `QuadraticForm.polar_self_eq_zero_of_char_two`,
  `QuadraticForm.isAlt_polarBilin_of_char_two`, `QuadraticForm.polar_eq_neg_polar_of_char_two`,
  `QuadraticMap.apply_two_nsmul`, `QuadraticMap.ext_of_polar_of_two_nsmul_surjective`,
  `QuadraticMap.ext_of_polar_of_two_mul_injective`, `QuadraticMap.apply_eq_invOf_two_mul_polar`,
  `QuadraticMap.IsBilinearDiagonal`, `QuadraticMap.isBilinearDiagonal_def`,
  `QuadraticMap.isBilinearDiagonal_iff`, `QuadraticMap.IsBilinearDiagonal.map_smul`,
  `QuadraticMap.IsBilinearDiagonal.exists_polar_bilinForm`,
  `LinearMap.BilinForm.polar_toQuadraticMap_eq`, `QuadraticMap.isBilinearDiagonal_toQuadraticMap`,
  `QuadraticMap.isBilinearDiagonal_coe_iff`, `QuadraticMap.isBilinearDiagonal_of_free`,
  `QuadraticMap.isBilinearDiagonal_of_field`.
- **Section 2.1.1**: `QuadraticForm.apply_linearCombination_eq_sum_lt`,
  `QuadraticForm.apply_eq_sum_repr_sq_add_sum_lt_polar`, `QuadraticForm.toBilin_apply_self`,
  `QuadraticForm.toBilin_apply_of_lt`, `QuadraticForm.toBilin_apply_of_gt`,
  `QuadraticForm.toQuadraticMap_toBilin_eq`, `QuadraticForm.exists_bilinForm_toQuadraticMap`.
- **Section 2.1.2**: `LinearMap.BilinForm.shiftQuad`, `LinearMap.BilinForm.shiftQuad_def`,
  `LinearMap.BilinForm.shiftQuad_apply`, `LinearMap.BilinForm.shiftQuad_zero`,
  `LinearMap.BilinForm.shiftQuad_add`,
  `LinearMap.BilinForm.instMulActionMultiplicativeQuadraticForm`,
  `LinearMap.BilinForm.multiplicative_smul_quadraticForm`,
  `LinearMap.BilinForm.shiftQuad_eq_self_iff`,
  `LinearMap.BilinForm.mem_stabilizer_quadraticForm_iff`,
  `LinearMap.BilinForm.exists_shiftQuad_eq_of_free`,
  `LinearMap.BilinForm.instIsPretransitiveMultiplicativeQuadraticForm`,
  `LinearMap.BilinForm.exists_shiftQuad_eq`,
  `LinearMap.BilinForm.isPretransitive_multiplicative_quadraticForm`,
  `LinearMap.BilinForm.isSymm_and_shiftQuad_eq_iff_associated`,
  `LinearMap.BilinForm.existsUnique_isSymm_shiftQuad_eq_of_invertible_two`,
  `LinearMap.BilinForm.existsUnique_isSymm_shiftQuad_eq_of_ringChar_ne_two`,
  `QuadraticForm.zmod2CrossForm`, `QuadraticForm.zmod2CrossForm_def`,
  `QuadraticForm.zmod2CrossForm_apply`,
  `QuadraticForm.not_exists_isSymm_toQuadraticMap_eq_zmod2CrossForm`,
  `QuadraticForm.not_exists_isSymm_shiftQuad_zero_eq_zmod2CrossForm`.
- **Section 2.2**: `CliffordAlgebra.relIdeal`, `CliffordAlgebra.relIdeal_def`,
  `CliffordAlgebra.instIsTwoSidedRelIdeal`, `CliffordAlgebra.ι_mul_ι_sub_mem_relIdeal`,
  `CliffordAlgebra.mul_ι_mul_ι_sub_mul_mem_relIdeal`,
  `CliffordAlgebra.relIdeal_eq_ideal_span_twoSided`, `CliffordAlgebra.mk_ι_sq_eq_algebraMap`,
  `CliffordAlgebra.toQuotientRelIdeal`, `CliffordAlgebra.toQuotientRelIdeal_def`,
  `CliffordAlgebra.toQuotientRelIdeal_ι`, `CliffordAlgebra.quotientRelIdealEquiv`,
  `CliffordAlgebra.quotientRelIdealEquiv_def`, `CliffordAlgebra.quotientRelIdealEquiv_mk`,
  `CliffordAlgebra.quotientRelIdealEquiv_symm_ι`,
  `CliffordAlgebra.quotientRelIdealEquiv_symm_toClifford`, `TensorAlgebra.toClifford_comp_ι`,
  `TensorAlgebra.toClifford_surjective`, `TensorAlgebra.ker_toClifford`,
  `CliffordAlgebra.nontrivial_of_free`, `CliffordAlgebra.one_notMem_relIdeal_of_free`,
  `CliffordAlgebra.relIdeal_ne_top_of_free`, `CliffordAlgebra.nontrivial_of_field`,
  `CliffordAlgebra.one_notMem_relIdeal`, `CliffordAlgebra.relIdeal_ne_top`,
  `TensorAlgebra.toClifford_ι_sq`, `TensorAlgebra.toClifford_ι_mul_add_swap`,
  `TensorAlgebra.toClifford_ι_injective_of_free`, `TensorAlgebra.toClifford_ι_injective`,
  `CliffordAlgebra.existsUnique_algHom_comp_ι`, `CliffordAlgebra.lift_mem_graded`,
  `CliffordAlgebra.relIdeal_zero`, `TensorAlgebra.toClifford_zero_comp_ι`,
  `TensorAlgebra.toClifford_zero_comp_ι_injective`, `CliffordAlgebra.ι_mem_relIdeal_zero_iff`,
  `TensorAlgebra.toClifford_involute`, `TensorAlgebra.toClifford_reverse`,
  `CliffordAlgebra.involute_mem_relIdeal`, `CliffordAlgebra.involute_mem_relIdeal_iff`,
  `CliffordAlgebra.reverse_mem_relIdeal`, `CliffordAlgebra.reverse_mem_relIdeal_iff`,
  `CliffordAlgebra.mem_evenOdd_zero_iff_involute_of_two_nsmul_injective`,
  `CliffordAlgebra.mem_evenOdd_one_iff_involute_of_two_nsmul_injective`,
  `CliffordAlgebra.mem_evenOdd_zero_iff_involute_of_ringChar_ne_two`,
  `CliffordAlgebra.mem_evenOdd_one_iff_involute_of_ringChar_ne_two`,
  `CliffordAlgebra.evenOdd_zero_mul_evenOdd_zero_le`,
  `CliffordAlgebra.evenOdd_zero_mul_evenOdd_one_le`,
  `CliffordAlgebra.evenOdd_one_mul_evenOdd_zero_le`,
  `CliffordAlgebra.evenOdd_one_mul_evenOdd_one_le`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 451–559):
- `\label{def:chev}`, `\label{eq:qa}`, `\label{eq:beta}`, `\label{eq:qab}`, `\label{eq:q2}`,
  Note 2.2, and lines 478–479: `QuadraticForm.map_smul_sq`, `QuadraticForm.polarBilin_apply_eq_sub`,
  `QuadraticForm.polarBilin_isSymm`, `QuadraticForm.map_smul_add_smul`,
  `QuadraticForm.polar_self_eq_two_nsmul`, `QuadraticForm.polar_self_eq_zero_of_char_two`,
  `QuadraticForm.isAlt_polarBilin_of_char_two`, `QuadraticForm.polar_eq_neg_polar_of_char_two`,
  `QuadraticMap.apply_two_nsmul`, `QuadraticMap.ext_of_polar_of_two_nsmul_surjective`,
  `QuadraticMap.ext_of_polar_of_two_mul_injective`, `QuadraticMap.apply_eq_invOf_two_mul_polar`.
- `\label{def:sul}`, `\label{eq:qsul}`, `\label{eq:bb}`, `\label{rem:qb}`, `\label{def:qb}`
  (lines 481–492): `QuadraticMap.IsBilinearDiagonal`, `QuadraticMap.IsBilinearDiagonal.map_smul`,
  `QuadraticMap.IsBilinearDiagonal.exists_polar_bilinForm`,
  `LinearMap.BilinForm.polar_toQuadraticMap_eq`, `QuadraticMap.isBilinearDiagonal_coe_iff`,
  `QuadraticMap.isBilinearDiagonal_of_free`, `QuadraticMap.isBilinearDiagonal_of_field`.
- `\label{sec:bf2}`, `\label{eq:rec1}`, `\label{eq:rec2}` (lines 493–518):
  `QuadraticForm.apply_linearCombination_eq_sum_lt`,
  `QuadraticForm.apply_eq_sum_repr_sq_add_sum_lt_polar`, `QuadraticForm.toBilin_apply_self`,
  `QuadraticForm.toBilin_apply_of_lt`, `QuadraticForm.toBilin_apply_of_gt`,
  `QuadraticForm.toQuadraticMap_toBilin_eq`, `QuadraticForm.exists_bilinForm_toQuadraticMap`.
- `\label{sec:abf}` and footnote 19 (lines 518–520): `LinearMap.BilinForm.shiftQuad`,
  `LinearMap.BilinForm.instMulActionMultiplicativeQuadraticForm`,
  `LinearMap.BilinForm.shiftQuad_eq_self_iff`, `LinearMap.BilinForm.exists_shiftQuad_eq`,
  `LinearMap.BilinForm.existsUnique_isSymm_shiftQuad_eq_of_invertible_two`,
  `LinearMap.BilinForm.existsUnique_isSymm_shiftQuad_eq_of_ringChar_ne_two`,
  `QuadraticForm.zmod2CrossForm`,
  `QuadraticForm.not_exists_isSymm_toQuadraticMap_eq_zmod2CrossForm`.
- `\label{sec:cad}`, `\label{def:cli}`, `\label{rem:1}`, `\label{pro:up}`, `\label{eq:eo}`
  (lines 520–559): `CliffordAlgebra.relIdeal`, `TensorAlgebra.toClifford_surjective`,
  `TensorAlgebra.ker_toClifford`, `CliffordAlgebra.quotientRelIdealEquiv`,
  `CliffordAlgebra.one_notMem_relIdeal_of_free`, `CliffordAlgebra.one_notMem_relIdeal`,
  `CliffordAlgebra.existsUnique_algHom_comp_ι`, `CliffordAlgebra.lift_mem_graded`,
  `CliffordAlgebra.relIdeal_zero`, `TensorAlgebra.toClifford_zero_comp_ι_injective`,
  `TensorAlgebra.toClifford_involute`, `TensorAlgebra.toClifford_reverse`,
  `CliffordAlgebra.involute_mem_relIdeal`, `CliffordAlgebra.reverse_mem_relIdeal`,
  `CliffordAlgebra.mem_evenOdd_zero_iff_involute_of_two_nsmul_injective`,
  `CliffordAlgebra.mem_evenOdd_one_iff_involute_of_two_nsmul_injective`,
  `CliffordAlgebra.evenOdd_zero_mul_evenOdd_zero_le`,
  `CliffordAlgebra.evenOdd_zero_mul_evenOdd_one_le`,
  `CliffordAlgebra.evenOdd_one_mul_evenOdd_one_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09767

/-! ### 1. Quadratic forms I & II and polar form properties -/

section PolarAndQuadraticForms

namespace QuadraticForm

open _root_.QuadraticForm

section CommRing
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Homogeneous degree-`2` scaling `Q (α • x) = (α ^ 2) • Q x` of a quadratic form. -/
theorem map_smul_sq (Q : QuadraticForm R M) (α : R) (x : M) :
    Q (α • x) = (α ^ 2) • Q x := by
  rw [Q.map_smul, sq]

/-- The polar bilinear form `Q.polarBilin` evaluates to `Q (x + y) - Q x - Q y`. -/
theorem polarBilin_apply_eq_sub (Q : QuadraticForm R M) (x y : M) :
    Q.polarBilin x y = Q (x + y) - Q x - Q y := by rfl

/-- The polar bilinear form `Q.polarBilin` of any quadratic form is symmetric. -/
theorem polarBilin_isSymm (Q : QuadraticForm R M) : Q.polarBilin.IsSymm :=
  ⟨fun x y ↦ QuadraticMap.polar_comm Q x y⟩

/-- Expansion of `Q (α • x + β • y)` in terms of `Q x`, `Q y`, and `QuadraticMap.polar Q x y`. -/
theorem map_smul_add_smul (Q : QuadraticForm R M) (α β : R) (x y : M) :
    Q (α • x + β • y) =
      (α ^ 2) • Q x + (β ^ 2) • Q y + (α * β) • QuadraticMap.polar Q x y := by
  rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, ← mul_smul, ← sq, ← sq]

/-- Evaluating the polar form on the diagonal yields `QuadraticMap.polar Q x x = 2 • Q x`. -/
theorem polar_self_eq_two_nsmul (Q : QuadraticForm R M) (x : M) :
    QuadraticMap.polar Q x x = 2 • Q x :=
  QuadraticMap.polar_self Q x

end CommRing

section CharTwo
variable {R M : Type*} [CommRing R] [CharP R 2] [AddCommGroup M] [Module R M]

/-- Over a commutative ring of characteristic `2`, the polar form vanishes on the diagonal. -/
theorem polar_self_eq_zero_of_char_two (Q : QuadraticForm R M) (x : M) :
    QuadraticMap.polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]

/-- Over a commutative ring of characteristic `2`, the polar bilinear form is alternating. -/
theorem isAlt_polarBilin_of_char_two (Q : QuadraticForm R M) : Q.polarBilin.IsAlt :=
  fun x ↦ polar_self_eq_zero_of_char_two Q x

/-- Over a commutative ring of characteristic `2`, the polar form is antisymmetric. -/
theorem polar_eq_neg_polar_of_char_two (Q : QuadraticForm R M) (x y : M) :
    QuadraticMap.polar Q x y = -QuadraticMap.polar Q y x := by
  have h := (isAlt_polarBilin_of_char_two Q).neg x y
  simp only [QuadraticMap.polarBilin_apply_apply] at h
  exact neg_eq_iff_eq_neg.mp h

end CharTwo

end QuadraticForm

namespace QuadraticMap

open _root_.QuadraticMap

section PolarDetermination
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Evaluating `Q` on `(2 : ℕ) • x` equals `(2 : ℕ) • QuadraticMap.polar Q x x`. -/
theorem apply_two_nsmul (Q : QuadraticForm R M) (x : M) :
    Q ((2 : ℕ) • x) = (2 : ℕ) • polar Q x x := by
  rw [two_nsmul, Q.map_add_self, polar_self, ← mul_nsmul]

/-- If `x ↦ (2 : ℕ) • x` is surjective on `M`, then a quadratic form is uniquely determined by its
polar form. -/
theorem ext_of_polar_of_two_nsmul_surjective {Q Q' : QuadraticForm R M}
    (hsurj : Function.Surjective (fun x : M ↦ (2 : ℕ) • x))
    (hpolar : polar Q = polar Q') : Q = Q' := by
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  dsimp only
  rw [apply_two_nsmul, apply_two_nsmul, hpolar]

/-- If multiplication by `2` is injective on `R`, then a quadratic form is uniquely determined by
its polar form. -/
theorem ext_of_polar_of_two_mul_injective {Q Q' : QuadraticForm R M}
    (hinj : Function.Injective (fun α : R ↦ 2 * α))
    (hpolar : polar Q = polar Q') : Q = Q' := by
  ext x
  apply hinj
  have hxx := congrFun (congrFun hpolar x) x
  simpa only [polar_self, two_nsmul, two_mul] using hxx

/-- When `2` is invertible in `R`, `Q x` is recovered from the polar diagonal as
`⅟(2 : R) * QuadraticMap.polar Q x x`. -/
theorem apply_eq_invOf_two_mul_polar [Invertible (2 : R)] (Q : QuadraticForm R M) (x : M) :
    Q x = ⅟(2 : R) * polar Q x x := by
  rw [polar_self, ← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat, smul_eq_mul, invOf_mul_cancel_left]

end PolarDetermination

section BilinearDiagonal
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Predicate asserting that `Q : M → R` arises as the diagonal `x ↦ F x x` of an `R`-bilinear form
`F : _root_.LinearMap.BilinForm R M`. -/
def IsBilinearDiagonal (Q : M → R) : Prop :=
  ∃ F : _root_.LinearMap.BilinForm R M, ∀ x, Q x = F x x

/-- Definitional unfolding of `QuadraticMap.IsBilinearDiagonal`. -/
theorem isBilinearDiagonal_def (Q : M → R) :
    IsBilinearDiagonal Q = (∃ F : _root_.LinearMap.BilinForm R M, ∀ x, Q x = F x x) := by rfl

/-- Characterization of `QuadraticMap.IsBilinearDiagonal` by an explicit bilinear witness. -/
@[simp, grind =]
theorem isBilinearDiagonal_iff {Q : M → R} :
    IsBilinearDiagonal Q ↔ ∃ F : _root_.LinearMap.BilinForm R M, ∀ x, Q x = F x x := by rfl

/-- Any function `Q : M → R` satisfying `IsBilinearDiagonal Q` is homogeneous of degree `2`. -/
theorem IsBilinearDiagonal.map_smul {Q : M → R} (hQ : IsBilinearDiagonal Q) (α : R) (x : M) :
    Q (α • x) = (α ^ 2) • Q x := by
  obtain ⟨F, hF⟩ := hQ
  rw [hF, hF, ← LinearMap.BilinMap.toQuadraticMap_apply,
    ← LinearMap.BilinMap.toQuadraticMap_apply, F.toQuadraticMap.map_smul, _root_.sq]

/-- Any function `Q : M → R` satisfying `IsBilinearDiagonal Q` admits a bilinear polar form
`Φ(x, y) = F(x, y) + F(y, x)` satisfying `Φ(x, y) = Q(x + y) - Q(x) - Q(y)`. -/
theorem IsBilinearDiagonal.exists_polar_bilinForm {Q : M → R} (hQ : IsBilinearDiagonal Q) :
    ∃ Φ : _root_.LinearMap.BilinForm R M, ∀ x y, Φ x y = Q (x + y) - Q x - Q y := by
  obtain ⟨F, hF⟩ := hQ
  refine ⟨F + F.flip, fun x y ↦ ?_⟩
  simp only [LinearMap.add_apply, hF, map_add]
  abel

/-- Every quadratic form `F.toQuadraticMap` induced by a bilinear form satisfies
`IsBilinearDiagonal`. -/
theorem isBilinearDiagonal_toQuadraticMap (F : _root_.LinearMap.BilinForm R M) :
    IsBilinearDiagonal ⇑F.toQuadraticMap :=
  ⟨F, fun _ ↦ rfl⟩

/-- A `QuadraticForm R M` satisfies `IsBilinearDiagonal` if and only if it belongs to the range of
`LinearMap.BilinMap.toQuadraticMap`. -/
theorem isBilinearDiagonal_coe_iff (Q : QuadraticForm R M) :
    IsBilinearDiagonal ⇑Q ↔
      Q ∈ Set.range
        (LinearMap.BilinMap.toQuadraticMap :
          _root_.LinearMap.BilinForm R M → QuadraticForm R M) := by
  rw [isBilinearDiagonal_iff, Set.mem_range]
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F, QuadraticMap.ext fun x ↦ (hF x).symm⟩, ?_⟩
  rintro ⟨F, rfl⟩
  exact ⟨F, fun _ ↦ rfl⟩

/-- On any free `R`-module `M`, every `Q : QuadraticForm R M` is the diagonal of an `R`-bilinear
form. -/
theorem isBilinearDiagonal_of_free [Module.Free R M] (Q : QuadraticForm R M) :
    IsBilinearDiagonal ⇑Q := by
  rw [isBilinearDiagonal_coe_iff]
  exact LinearMap.BilinMap.toQuadraticMap_surjective Q

/-- On any vector space `V` over a field `K`, every `Q : QuadraticForm K V` is the diagonal of a
`K`-bilinear form. -/
theorem isBilinearDiagonal_of_field {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : IsBilinearDiagonal ⇑Q :=
  isBilinearDiagonal_of_free Q

end BilinearDiagonal

end QuadraticMap

namespace LinearMap.BilinForm

open _root_.LinearMap.BilinForm
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The polar form of the quadratic form `F.toQuadraticMap` associated to a bilinear form `F` is
`F x y + F y x`. -/
theorem polar_toQuadraticMap_eq (F : _root_.LinearMap.BilinForm R M) (x y : M) :
    QuadraticMap.polar F.toQuadraticMap x y = F x y + F y x :=
  LinearMap.BilinMap.polar_toQuadraticMap x y

end LinearMap.BilinForm

end PolarAndQuadraticForms

/-! ### 2. Constructing a bilinear form via linearly ordered bases -/

section OrderedBasisBilinForm

namespace QuadraticForm

open _root_.QuadraticForm

section OrderedBasis
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]

/-- Coordinate expansion of `Q (Finsupp.linearCombination R b α)` along a linearly ordered basis
`b : Module.Basis I R M`, summing diagonal squares and strictly ordered off-diagonal polar
terms over `α.support`. -/
theorem apply_linearCombination_eq_sum_lt (Q : QuadraticForm R M) (b : Module.Basis I R M)
    (α : I →₀ R) :
    Q (Finsupp.linearCombination R b α) =
      ∑ i ∈ α.support, (α i) ^ 2 * Q (b i) +
        ∑ p ∈ (α.support ×ˢ α.support).filter (fun p ↦ p.1 < p.2),
          α p.1 * α p.2 * QuadraticMap.polar Q (b p.1) (b p.2) := by
  rw [Finsupp.linearCombination_apply, QuadraticMap.map_finsuppSum]
  congr 1
  · simp only [Finsupp.sum, Q.map_smul, smul_eq_mul, sq]
  · rw [Finset.sum_sym2_filter_not_isDiag]
    have hset : α.support.offDiag.filter (fun p ↦ p.1 < p.2) =
        (α.support ×ˢ α.support).filter (fun p ↦ p.1 < p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
      exact ⟨fun ⟨⟨hi, hj, _⟩, hij⟩ ↦ ⟨⟨hi, hj⟩, hij⟩,
        fun ⟨⟨hi, hj⟩, hij⟩ ↦ ⟨⟨hi, hj, ne_of_lt hij⟩, hij⟩⟩
    rw [hset]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    rw [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul, ← mul_assoc]

/-- Coordinate expansion of `Q x` with respect to a linearly ordered basis
`b : Module.Basis I R M` (with no finiteness assumption on `I`). -/
theorem apply_eq_sum_repr_sq_add_sum_lt_polar (Q : QuadraticForm R M) (b : Module.Basis I R M)
    (x : M) :
    Q x =
      ∑ i ∈ (b.repr x).support, (b.repr x i) ^ 2 * Q (b i) +
        ∑ p ∈ ((b.repr x).support ×ˢ (b.repr x).support).filter (fun p ↦ p.1 < p.2),
          b.repr x p.1 * b.repr x p.2 * QuadraticMap.polar Q (b p.1) (b p.2) := by
  conv_lhs => rw [← b.linearCombination_repr x]
  exact apply_linearCombination_eq_sum_lt Q b (b.repr x)

/-- On diagonal basis pairs `(b i, b i)`, `Q.toBilin b` evaluates to `Q (b i)`. -/
theorem toBilin_apply_self (Q : QuadraticForm R M) (b : Module.Basis I R M) (i : I) :
    Q.toBilin b (b i) (b i) = Q (b i) := by
  simp [_root_.QuadraticMap.toBilin_apply]

attribute [scoped simp] toBilin_apply_self

/-- Strictly above the diagonal (`i < j`), `Q.toBilin b (b i) (b j)` equals
`QuadraticMap.polar Q (b i) (b j)`. -/
theorem toBilin_apply_of_lt (Q : QuadraticForm R M) (b : Module.Basis I R M) {i j : I}
    (hij : i < j) : Q.toBilin b (b i) (b j) = QuadraticMap.polar Q (b i) (b j) := by
  simp [QuadraticMap.toBilin_apply, ne_of_lt hij, hij]

/-- Strictly below the diagonal (`j < i`), `Q.toBilin b (b i) (b j)` vanishes. -/
theorem toBilin_apply_of_gt (Q : QuadraticForm R M) (b : Module.Basis I R M) {i j : I}
    (hji : j < i) : Q.toBilin b (b i) (b j) = 0 := by
  simp [QuadraticMap.toBilin_apply, ne_of_gt hji, not_lt_of_gt hji]

/-- The diagonal quadratic form of `Q.toBilin b` recovers `Q`. -/
theorem toQuadraticMap_toBilin_eq (Q : QuadraticForm R M) (b : Module.Basis I R M) :
    (Q.toBilin b).toQuadraticMap = Q :=
  QuadraticMap.toQuadraticMap_toBilin Q b

end OrderedBasis

section VectorSpace
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every quadratic form `Q` on a vector space `V` over an arbitrary field `K` is realized as
`F.toQuadraticMap` for some bilinear form `F : _root_.LinearMap.BilinForm K V`. -/
theorem exists_bilinForm_toQuadraticMap (Q : QuadraticForm K V) :
    ∃ F : _root_.LinearMap.BilinForm K V, F.toQuadraticMap = Q :=
  LinearMap.BilinMap.toQuadraticMap_surjective Q

end VectorSpace

end QuadraticForm

end OrderedBasisBilinForm

/-! ### 3. Action of bilinear forms on quadratic forms -/

section BilinFormAction

private theorem two_ne_zero_of_ringChar_ne_two {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) : (2 : K) ≠ 0 :=
  fun h2 ↦ hchar <|
    ((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd (by exact_mod_cast h2))).resolve_left
      CharP.ringChar_ne_one

namespace LinearMap.BilinForm

open _root_.LinearMap.BilinForm

section CommRing
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Affine shift of a quadratic form `Q` by the diagonal quadratic form `F.toQuadraticMap` of a
bilinear form `F`. -/
def shiftQuad (F : _root_.LinearMap.BilinForm R M) (Q : QuadraticForm R M) : QuadraticForm R M :=
  Q + F.toQuadraticMap

/-- Definitional unfolding of `LinearMap.BilinForm.shiftQuad`. -/
theorem shiftQuad_def (F : _root_.LinearMap.BilinForm R M) (Q : QuadraticForm R M) :
    shiftQuad F Q = Q + F.toQuadraticMap := by rfl

/-- Pointwise evaluation of `shiftQuad F Q` at `x : M`. -/
@[simp, grind =]
theorem shiftQuad_apply (F : _root_.LinearMap.BilinForm R M) (Q : QuadraticForm R M) (x : M) :
    shiftQuad F Q x = Q x + F x x := by rfl

/-- Shifting a quadratic form `Q` by the zero bilinear form leaves `Q` unchanged. -/
@[simp]
theorem shiftQuad_zero (Q : QuadraticForm R M) :
    shiftQuad (0 : _root_.LinearMap.BilinForm R M) Q = Q := by
  simp [shiftQuad_def]

/-- Additivity of `shiftQuad`: shifting by `F + G` equals shifting by `G` followed by `F`. -/
theorem shiftQuad_add (F G : _root_.LinearMap.BilinForm R M) (Q : QuadraticForm R M) :
    shiftQuad (F + G) Q = shiftQuad F (shiftQuad G Q) := by
  rw [shiftQuad_def, shiftQuad_def, shiftQuad_def, LinearMap.BilinMap.toQuadraticMap_add]
  abel

/-- Group action of `Multiplicative (LinearMap.BilinForm R M)` on `QuadraticForm R M` via
`LinearMap.BilinForm.shiftQuad`. -/
scoped instance instMulActionMultiplicativeQuadraticForm :
    MulAction (Multiplicative (_root_.LinearMap.BilinForm R M)) (QuadraticForm R M) where
  smul g Q := shiftQuad (Multiplicative.toAdd g) Q
  one_smul Q := shiftQuad_zero Q
  mul_smul f g Q := shiftQuad_add (Multiplicative.toAdd f) (Multiplicative.toAdd g) Q

/-- Evaluation of the `Multiplicative (LinearMap.BilinForm R M)` action on `QuadraticForm R M`. -/
theorem multiplicative_smul_quadraticForm (g : Multiplicative (LinearMap.BilinForm R M))
    (Q : QuadraticForm R M) : g • Q = shiftQuad (Multiplicative.toAdd g) Q := by rfl

attribute [scoped simp] multiplicative_smul_quadraticForm

/-- A bilinear form `F` fixes `Q` under `shiftQuad` if and only if `F` is alternating. -/
@[simp]
theorem shiftQuad_eq_self_iff (F : _root_.LinearMap.BilinForm R M) (Q : QuadraticForm R M) :
    shiftQuad F Q = Q ↔ F.IsAlt := by
  rw [shiftQuad_def, add_eq_left, LinearMap.BilinMap.toQuadraticMap_eq_zero]

/-- Characterization of `MulAction.stabilizer` of any `Q : QuadraticForm R M` under the
`Multiplicative (LinearMap.BilinForm R M)` action as the subgroup of alternating bilinear forms. -/
theorem mem_stabilizer_quadraticForm_iff (g : Multiplicative (LinearMap.BilinForm R M))
    (Q : QuadraticForm R M) :
    g ∈ MulAction.stabilizer (Multiplicative (_root_.LinearMap.BilinForm R M)) Q ↔
      (Multiplicative.toAdd g).IsAlt := by
  rw [MulAction.mem_stabilizer_iff, multiplicative_smul_quadraticForm, shiftQuad_eq_self_iff]

/-- Over a free `R`-module `M`, any two quadratic forms `Q, Q'` are connected by `shiftQuad`. -/
theorem exists_shiftQuad_eq_of_free [Module.Free R M] (Q Q' : QuadraticForm R M) :
    ∃ F : _root_.LinearMap.BilinForm R M, shiftQuad F Q = Q' := by
  obtain ⟨F, hF⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (Q' - Q)
  exact ⟨F, by rw [shiftQuad_def, hF, add_sub_cancel]⟩

/-- Over a free `R`-module `M`, the action of `Multiplicative (LinearMap.BilinForm R M)` on
`QuadraticForm R M` is transitive. -/
scoped instance instIsPretransitiveMultiplicativeQuadraticForm [Module.Free R M] :
    MulAction.IsPretransitive
      (Multiplicative (_root_.LinearMap.BilinForm R M)) (QuadraticForm R M) where
  exists_smul_eq Q Q' := by
    obtain ⟨F, hF⟩ := exists_shiftQuad_eq_of_free Q Q'
    exact ⟨Multiplicative.ofAdd F, hF⟩

/-- When `2` is invertible in `R`, a bilinear form `F` is symmetric and shifts `Q` to `Q'` if and
only if `F = QuadraticMap.associated (Q' - Q)`. -/
theorem isSymm_and_shiftQuad_eq_iff_associated [Invertible (2 : R)]
    {F : _root_.LinearMap.BilinForm R M} {Q Q' : QuadraticForm R M} :
    F.IsSymm ∧ shiftQuad F Q = Q' ↔ F = QuadraticMap.associated (R := R) (Q' - Q) := by
  constructor
  · rintro ⟨hSymm, hShift⟩
    rw [shiftQuad_def] at hShift
    have hto : F.toQuadraticMap = Q' - Q := eq_sub_of_add_eq' hShift
    rw [← hto]
    exact (QuadraticMap.associated_left_inverse R hSymm.eq).symm
  · rintro rfl
    exact ⟨QuadraticForm.associated_isSymm R (Q' - Q), by
      rw [shiftQuad_def, QuadraticMap.toQuadraticMap_associated, add_sub_cancel]⟩

/-- When `2` is invertible in `R`, for any `Q, Q' : QuadraticForm R M` there exists a unique
symmetric bilinear form `F` such that `shiftQuad F Q = Q'`. -/
theorem existsUnique_isSymm_shiftQuad_eq_of_invertible_two [Invertible (2 : R)]
    (Q Q' : QuadraticForm R M) :
    ∃! F : _root_.LinearMap.BilinForm R M, F.IsSymm ∧ shiftQuad F Q = Q' :=
  ⟨QuadraticMap.associated (R := R) (Q' - Q),
    isSymm_and_shiftQuad_eq_iff_associated.mpr rfl,
    fun _ hF ↦ isSymm_and_shiftQuad_eq_iff_associated.mp hF⟩

end CommRing

section Field
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over any field `K`, for any two quadratic forms `Q, Q'` on `V`, there exists a bilinear form
`F` shifting `Q` to `Q'`. -/
theorem exists_shiftQuad_eq (Q Q' : QuadraticForm K V) :
    ∃ F : _root_.LinearMap.BilinForm K V, shiftQuad F Q = Q' :=
  exists_shiftQuad_eq_of_free Q Q'

/-- Over any field `K`, `Multiplicative (LinearMap.BilinForm K V)` acts transitively on
`QuadraticForm K V`. -/
theorem isPretransitive_multiplicative_quadraticForm :
    MulAction.IsPretransitive
      (Multiplicative (_root_.LinearMap.BilinForm K V)) (QuadraticForm K V) :=
  inferInstance

/-- Over a field `K` of characteristic `≠ 2`, for any `Q, Q' : QuadraticForm K V` there exists a
unique symmetric bilinear form `F` satisfying `shiftQuad F Q = Q'`. -/
theorem existsUnique_isSymm_shiftQuad_eq_of_ringChar_ne_two (hchar : ringChar K ≠ 2)
    (Q Q' : QuadraticForm K V) :
    ∃! F : _root_.LinearMap.BilinForm K V, F.IsSymm ∧ shiftQuad F Q = Q' := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  exact existsUnique_isSymm_shiftQuad_eq_of_invertible_two Q Q'

end Field

end LinearMap.BilinForm

namespace QuadraticForm

open _root_.QuadraticForm

/-- The cross-product quadratic form `Q(x) = x 0 * x 1` on `Fin 2 → ZMod 2`. -/
def zmod2CrossForm : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2)

/-- Definitional unfolding of `QuadraticForm.zmod2CrossForm`. -/
theorem zmod2CrossForm_def :
    zmod2CrossForm =
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2) := by rfl

/-- Pointwise evaluation `zmod2CrossForm x = x 0 * x 1`. -/
@[simp, grind =]
theorem zmod2CrossForm_apply (x : Fin 2 → ZMod 2) : zmod2CrossForm x = x 0 * x 1 := by rfl

/-- In characteristic `2`, `zmod2CrossForm` on `(ZMod 2)²` is not of the form `F.toQuadraticMap`
for any symmetric bilinear form `F`. -/
theorem not_exists_isSymm_toQuadraticMap_eq_zmod2CrossForm :
    ¬ ∃ F : _root_.LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2),
        F.IsSymm ∧ F.toQuadraticMap = zmod2CrossForm := by
  rintro ⟨F, hSymm, hF⟩
  let e₀ : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
  have hsym : F e₁ e₀ = F e₀ e₁ := hSymm.eq e₁ e₀
  have hpol₁ : QuadraticMap.polar F.toQuadraticMap e₀ e₁ = 0 := by
    rw [LinearMap.BilinMap.polar_toQuadraticMap, hsym]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) (F e₀ e₁)
  have hpol₂ : QuadraticMap.polar zmod2CrossForm e₀ e₁ = 1 := by
    simp only [QuadraticMap.polar, Pi.add_apply, zmod2CrossForm_apply, e₀, e₁]
    decide
  rw [hF, hpol₂] at hpol₁
  exact one_ne_zero hpol₁

/-- Consequence for the shift action in characteristic `2`: no symmetric bilinear form shifts `0`
to `zmod2CrossForm`. -/
theorem not_exists_isSymm_shiftQuad_zero_eq_zmod2CrossForm :
    ¬ ∃ F : _root_.LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2),
        F.IsSymm ∧ LinearMap.BilinForm.shiftQuad F 0 = zmod2CrossForm := by
  rintro ⟨F, hSymm, hShift⟩
  rw [LinearMap.BilinForm.shiftQuad_def, zero_add] at hShift
  exact not_exists_isSymm_toQuadraticMap_eq_zmod2CrossForm ⟨F, hSymm, hShift⟩

end QuadraticForm

end BilinFormAction

/-! ### 4. Clifford algebra quotient presentation, universal property, and `ℤ/2ℤ`-grading -/

section CliffordQuotientAndGrading

namespace CliffordAlgebra

open _root_.CliffordAlgebra

section RelIdeal
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The two-sided defining ideal `I(Q)` of `TensorAlgebra R M` generated by
`x ⊗ x - Q(x) · 1` for `x : M`. -/
def relIdeal (Q : QuadraticForm R M) : Ideal (TensorAlgebra R M) :=
  (TwoSidedIdeal.span
    (Set.range fun x : M ↦
      TensorAlgebra.ι R x * TensorAlgebra.ι R x -
        algebraMap R (TensorAlgebra R M) (Q x))).asIdeal

/-- Definitional unfolding of `CliffordAlgebra.relIdeal`. -/
theorem relIdeal_def (Q : QuadraticForm R M) :
    relIdeal Q =
      (TwoSidedIdeal.span
        (Set.range fun x : M ↦
          TensorAlgebra.ι R x * TensorAlgebra.ι R x -
            algebraMap R (TensorAlgebra R M) (Q x))).asIdeal := by rfl

/-- `CliffordAlgebra.relIdeal Q` is a two-sided ideal of `TensorAlgebra R M`. -/
instance instIsTwoSidedRelIdeal (Q : QuadraticForm R M) : (relIdeal Q).IsTwoSided :=
  inferInstanceAs ((TwoSidedIdeal.span _).asIdeal.IsTwoSided)

/-- Every generator `ι R x * ι R x - algebraMap R _ (Q x)` belongs to `relIdeal Q`. -/
theorem ι_mul_ι_sub_mem_relIdeal (Q : QuadraticForm R M) (x : M) :
    TensorAlgebra.ι R x * TensorAlgebra.ι R x -
        algebraMap R (TensorAlgebra R M) (Q x) ∈ relIdeal Q := by
  rw [relIdeal_def, TwoSidedIdeal.mem_asIdeal]
  exact TwoSidedIdeal.subset_span ⟨x, rfl⟩

/-- Every two-sided multiple `u * (ι R x * ι R x - algebraMap R _ (Q x)) * v` belongs to
`relIdeal Q`. -/
theorem mul_ι_mul_ι_sub_mul_mem_relIdeal (Q : QuadraticForm R M)
    (u : TensorAlgebra R M) (x : M) (v : TensorAlgebra R M) :
    u * (TensorAlgebra.ι R x * TensorAlgebra.ι R x -
        algebraMap R (TensorAlgebra R M) (Q x)) * v ∈ relIdeal Q :=
  Ideal.mul_mem_right v (relIdeal Q)
    (Ideal.mul_mem_left (relIdeal Q) u (ι_mul_ι_sub_mem_relIdeal Q x))

/-- Explicit description of `relIdeal Q` as the `Ideal.span` of two-sided multiples
`u * (ι R x * ι R x - Q(x) · 1) * v`. -/
theorem relIdeal_eq_ideal_span_twoSided (Q : QuadraticForm R M) :
    relIdeal Q =
      Ideal.span
        {z : TensorAlgebra R M |
          ∃ (u : TensorAlgebra R M) (x : M) (v : TensorAlgebra R M),
            z = u * (TensorAlgebra.ι R x * TensorAlgebra.ι R x -
              algebraMap R (TensorAlgebra R M) (Q x)) * v} := by
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [relIdeal_def, TwoSidedIdeal.mem_asIdeal] at hz
    refine TwoSidedIdeal.span_induction (p := fun w _ ↦ w ∈ Ideal.span _)
      (fun w hw ↦ ?_) (Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun a _ ha ↦ Submodule.neg_mem _ ha)
      (fun a w _ hw ↦ Ideal.mul_mem_left _ a hw)
      (fun b w _ hw ↦ ?_) hz
    · rcases hw with ⟨x, rfl⟩
      exact Ideal.subset_span ⟨1, x, 1, by simp⟩
    · refine Submodule.span_induction (p := fun w _ ↦ w * b ∈ Ideal.span _)
        (fun y hy ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hx) hw
      rcases hy with ⟨u, x, v, rfl⟩
      exact Ideal.subset_span ⟨u, x, v * b, by rw [mul_assoc]⟩
  · rw [Ideal.span_le]
    rintro _ ⟨u, x, v, rfl⟩
    exact mul_ι_mul_ι_sub_mul_mem_relIdeal Q u x v

private theorem toClifford_eq_zero_of_mem_relIdeal (Q : QuadraticForm R M)
    {u : TensorAlgebra R M} (hu : u ∈ relIdeal Q) :
    TensorAlgebra.toClifford (Q := Q) u = 0 := by
  have hle : relIdeal Q ≤ RingHom.ker (TensorAlgebra.toClifford (Q := Q)).toRingHom := by
    intro w hw
    rw [relIdeal_def, TwoSidedIdeal.mem_asIdeal] at hw
    have hker :
        TwoSidedIdeal.span
          (Set.range fun x : M ↦
            TensorAlgebra.ι R x * TensorAlgebra.ι R x -
              algebraMap R (TensorAlgebra R M) (Q x)) ≤
          (RingHom.ker (TensorAlgebra.toClifford (Q := Q)).toRingHom).toTwoSided := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨x, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_toTwoSided, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sub, map_mul, TensorAlgebra.toClifford_ι, AlgHom.commutes,
        CliffordAlgebra.ι_sq_scalar, sub_self]
    exact Ideal.mem_toTwoSided.mp (hker hw)
  exact RingHom.mem_ker.mp (hle hu)

/-- In the quotient algebra `TensorAlgebra R M ⧸ relIdeal Q`, the coset of any vector `x : M`
squares to `algebraMap R _ (Q x)`. -/
theorem mk_ι_sq_eq_algebraMap (Q : QuadraticForm R M) (x : M) :
    ((Ideal.Quotient.mkₐ R (relIdeal Q)).toLinearMap ∘ₗ TensorAlgebra.ι R) x *
      ((Ideal.Quotient.mkₐ R (relIdeal Q)).toLinearMap ∘ₗ TensorAlgebra.ι R) x =
      algebraMap R (TensorAlgebra R M ⧸ relIdeal Q) (Q x) := by
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_mul]
  rw [← Ideal.Quotient.mk_algebraMap R (relIdeal Q) (Q x), Ideal.Quotient.eq]
  exact ι_mul_ι_sub_mem_relIdeal Q x

/-- Canonical `R`-algebra homomorphism `CliffordAlgebra Q →ₐ[R] TensorAlgebra R M ⧸ relIdeal Q`
sending `CliffordAlgebra.ι Q x` to the coset of `TensorAlgebra.ι R x`. -/
def toQuotientRelIdeal (Q : QuadraticForm R M) :
    CliffordAlgebra Q →ₐ[R] TensorAlgebra R M ⧸ relIdeal Q :=
  CliffordAlgebra.lift Q
    ⟨(Ideal.Quotient.mkₐ R (relIdeal Q)).toLinearMap ∘ₗ TensorAlgebra.ι R,
      mk_ι_sq_eq_algebraMap Q⟩

/-- Definitional unfolding of `CliffordAlgebra.toQuotientRelIdeal`. -/
theorem toQuotientRelIdeal_def (Q : QuadraticForm R M) :
    toQuotientRelIdeal Q =
      CliffordAlgebra.lift Q
        ⟨(Ideal.Quotient.mkₐ R (relIdeal Q)).toLinearMap ∘ₗ TensorAlgebra.ι R,
          mk_ι_sq_eq_algebraMap Q⟩ := by rfl

/-- `CliffordAlgebra.toQuotientRelIdeal Q` sends `CliffordAlgebra.ι Q x` to the coset of
`TensorAlgebra.ι R x`. -/
@[simp, grind =]
theorem toQuotientRelIdeal_ι (Q : QuadraticForm R M) (x : M) :
    toQuotientRelIdeal Q (CliffordAlgebra.ι Q x) =
      Ideal.Quotient.mk (relIdeal Q) (TensorAlgebra.ι R x) := by
  rw [toQuotientRelIdeal_def, CliffordAlgebra.lift_ι_apply]
  rfl

private theorem lift_toClifford_comp_toQuotientRelIdeal (Q : QuadraticForm R M) :
    (Ideal.Quotient.liftₐ (relIdeal Q) (TensorAlgebra.toClifford (Q := Q))
      fun _ ↦ toClifford_eq_zero_of_mem_relIdeal Q).comp (toQuotientRelIdeal Q) =
      AlgHom.id R (CliffordAlgebra Q) := by
  refine CliffordAlgebra.hom_ext <| LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, toQuotientRelIdeal_ι,
    Ideal.Quotient.liftₐ_apply]
  exact TensorAlgebra.toClifford_ι x

private theorem toQuotientRelIdeal_comp_lift_toClifford (Q : QuadraticForm R M) :
    (toQuotientRelIdeal Q).comp
      (Ideal.Quotient.liftₐ (relIdeal Q) (TensorAlgebra.toClifford (Q := Q))
        fun _ ↦ toClifford_eq_zero_of_mem_relIdeal Q) =
      AlgHom.id R (TensorAlgebra R M ⧸ relIdeal Q) := by
  refine Ideal.Quotient.algHom_ext _ <| TensorAlgebra.hom_ext <| LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply, AlgHom.id_apply]
  change toQuotientRelIdeal Q (TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.ι R x)) =
    Ideal.Quotient.mk (relIdeal Q) (TensorAlgebra.ι R x)
  rw [TensorAlgebra.toClifford_ι, toQuotientRelIdeal_ι]

/-- Canonical `R`-algebra isomorphism `(TensorAlgebra R M ⧸ relIdeal Q) ≃ₐ[R] CliffordAlgebra Q`
identifying `CliffordAlgebra Q` with the quotient of the tensor algebra by `relIdeal Q`. -/
def quotientRelIdealEquiv (Q : QuadraticForm R M) :
    (TensorAlgebra R M ⧸ relIdeal Q) ≃ₐ[R] CliffordAlgebra Q :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (relIdeal Q) (TensorAlgebra.toClifford (Q := Q))
      fun _ ↦ toClifford_eq_zero_of_mem_relIdeal Q)
    (toQuotientRelIdeal Q)
    (lift_toClifford_comp_toQuotientRelIdeal Q)
    (toQuotientRelIdeal_comp_lift_toClifford Q)

/-- Characterization of `(quotientRelIdealEquiv Q).symm` as `toQuotientRelIdeal Q`. -/
theorem quotientRelIdealEquiv_def (Q : QuadraticForm R M) :
    (quotientRelIdealEquiv Q).symm.toAlgHom = toQuotientRelIdeal Q := by rfl

/-- Evaluating `quotientRelIdealEquiv Q` on a coset `mk (relIdeal Q) u` gives
`TensorAlgebra.toClifford u`. -/
@[simp, grind =]
theorem quotientRelIdealEquiv_mk (Q : QuadraticForm R M) (u : TensorAlgebra R M) :
    quotientRelIdealEquiv Q (Ideal.Quotient.mk (relIdeal Q) u) =
      TensorAlgebra.toClifford (Q := Q) u := by rfl

/-- Evaluating `(quotientRelIdealEquiv Q).symm` on `CliffordAlgebra.ι Q x` gives the coset of
`TensorAlgebra.ι R x`. -/
@[simp, grind =]
theorem quotientRelIdealEquiv_symm_ι (Q : QuadraticForm R M) (x : M) :
    (quotientRelIdealEquiv Q).symm (CliffordAlgebra.ι Q x) =
      Ideal.Quotient.mk (relIdeal Q) (TensorAlgebra.ι R x) :=
  toQuotientRelIdeal_ι Q x

/-- Evaluating `(quotientRelIdealEquiv Q).symm` on `TensorAlgebra.toClifford u` recovers the coset
`mk (relIdeal Q) u`. -/
@[simp]
theorem quotientRelIdealEquiv_symm_toClifford (Q : QuadraticForm R M) (u : TensorAlgebra R M) :
    (quotientRelIdealEquiv Q).symm (TensorAlgebra.toClifford (Q := Q) u) =
      Ideal.Quotient.mk (relIdeal Q) u := by
  apply (quotientRelIdealEquiv Q).injective
  simp

end RelIdeal

end CliffordAlgebra

namespace TensorAlgebra

open _root_.TensorAlgebra

section ToCliffordAndConjugation
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Precomposing `TensorAlgebra.toClifford` with `TensorAlgebra.ι R` recovers
`CliffordAlgebra.ι Q`. -/
theorem toClifford_comp_ι (Q : QuadraticForm R M) :
    (TensorAlgebra.toClifford (Q := Q)).toLinearMap ∘ₗ TensorAlgebra.ι R =
      CliffordAlgebra.ι Q :=
  LinearMap.ext fun x ↦ _root_.TensorAlgebra.toClifford_ι x

attribute [scoped simp] toClifford_comp_ι

/-- The canonical quotient homomorphism `π_Q : TensorAlgebra R M →ₐ[R] CliffordAlgebra Q` is
surjective over every commutative ring `R`. -/
theorem toClifford_surjective (Q : QuadraticForm R M) :
    Function.Surjective (TensorAlgebra.toClifford (Q := Q)) := by
  intro w
  refine ⟨Quotient.out ((CliffordAlgebra.quotientRelIdealEquiv Q).symm w), ?_⟩
  rw [← CliffordAlgebra.quotientRelIdealEquiv_mk Q, Ideal.Quotient.mk_out,
    AlgEquiv.apply_symm_apply]

/-- The kernel of `TensorAlgebra.toClifford` equals the two-sided ideal
`CliffordAlgebra.relIdeal Q`. -/
theorem ker_toClifford (Q : QuadraticForm R M) :
    RingHom.ker (TensorAlgebra.toClifford (Q := Q)).toRingHom = CliffordAlgebra.relIdeal Q := by
  ext u
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← CliffordAlgebra.quotientRelIdealEquiv_mk Q,
    ← map_zero (CliffordAlgebra.quotientRelIdealEquiv Q),
    (CliffordAlgebra.quotientRelIdealEquiv Q).injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- In `CliffordAlgebra Q`, the image `π_Q(x)` of any vector `x : M` squares to `Q(x) · 1`. -/
theorem toClifford_ι_sq (Q : QuadraticForm R M) (x : M) :
    (TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.ι R x)) ^ 2 =
      algebraMap R (CliffordAlgebra Q) (Q x) := by
  rw [sq, toClifford_ι, CliffordAlgebra.ι_sq_scalar]

/-- Polarization identity `π_Q(x) π_Q(y) + π_Q(y) π_Q(x) = polar Q x y · 1` in
`CliffordAlgebra Q`. -/
theorem toClifford_ι_mul_add_swap (Q : QuadraticForm R M) (x y : M) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.ι R x) *
        TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.ι R y) +
      TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.ι R y) *
        TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.ι R x) =
      algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q x y) := by
  rw [toClifford_ι, toClifford_ι, CliffordAlgebra.ι_mul_ι_add_swap]

/-- Over a free `R`-module `M`, the composite `x ↦ π_Q(ι R x)` embedding `M` into
`CliffordAlgebra Q` is injective in every characteristic. -/
theorem toClifford_ι_injective_of_free [Module.Free R M] (Q : QuadraticForm R M) :
    Function.Injective (fun x : M ↦ TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.ι R x)) := by
  simpa only [toClifford_ι] using CliffordAlgebra.ι_injective_of_free Q

/-- Over any field `K`, the composite `x ↦ π_Q(ι K x)` embedding `V` into `CliffordAlgebra Q` is
injective. -/
theorem toClifford_ι_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) :
    Function.Injective (fun x : V ↦ TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.ι K x)) :=
  toClifford_ι_injective_of_free Q

/-- For `Q = 0`, `TensorAlgebra.toClifford ∘ₗ TensorAlgebra.ι R` coincides with
`ExteriorAlgebra.ι R`. -/
theorem toClifford_zero_comp_ι :
    (TensorAlgebra.toClifford (Q := (0 : QuadraticForm R M))).toLinearMap ∘ₗ TensorAlgebra.ι R =
      ExteriorAlgebra.ι R :=
  toClifford_comp_ι (0 : QuadraticForm R M)

/-- Over any commutative ring `R` and any `R`-module `M`, the map
`TensorAlgebra.toClifford (Q := 0) ∘ₗ TensorAlgebra.ι R` into
`CliffordAlgebra 0 = ExteriorAlgebra R M` is injective. -/
theorem toClifford_zero_comp_ι_injective :
    Function.Injective
      ((TensorAlgebra.toClifford (Q := (0 : QuadraticForm R M))).toLinearMap ∘ₗ
        TensorAlgebra.ι R) := by
  rw [toClifford_zero_comp_ι]
  exact ExteriorAlgebra.ι_leftInverse.injective

/-- `TensorAlgebra.toClifford` intertwines `TensorAlgebra.involute` with
`CliffordAlgebra.involute`. -/
theorem toClifford_involute (Q : QuadraticForm R M) (u : TensorAlgebra R M) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.involute u) =
      CliffordAlgebra.involute (TensorAlgebra.toClifford (Q := Q) u) := by
  have hext :
      (TensorAlgebra.toClifford (Q := Q)).comp TensorAlgebra.involute =
        CliffordAlgebra.involute.comp (TensorAlgebra.toClifford (Q := Q)) := by
    ext x
    simp
  exact AlgHom.congr_fun hext u

attribute [scoped simp] toClifford_involute

/-- `TensorAlgebra.toClifford` intertwines `TensorAlgebra.reverse` with
`CliffordAlgebra.reverse`. -/
theorem toClifford_reverse (Q : QuadraticForm R M) (u : TensorAlgebra R M) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.reverse u) =
      CliffordAlgebra.reverse (TensorAlgebra.toClifford (Q := Q) u) := by
  induction u using TensorAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp
  | mul a b ha hb =>
    simp only [TensorAlgebra.reverse_mul, map_mul, CliffordAlgebra.reverse.map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

attribute [scoped simp] toClifford_reverse

end ToCliffordAndConjugation

end TensorAlgebra

namespace CliffordAlgebra

open _root_.CliffordAlgebra

section NontrivialityFree
variable {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M] [Module.Free R M]

/-- Over a nontrivial commutative ring `R` and a free `R`-module `M`, `CliffordAlgebra Q` is
nontrivial in every characteristic (without assuming `2` is invertible). -/
theorem nontrivial_of_free (Q : QuadraticForm R M) : Nontrivial (CliffordAlgebra Q) :=
  (CliffordAlgebra.algebraMap_injective_of_free Q).nontrivial

/-- Over a nontrivial commutative ring `R` and a free `R`-module `M`, the multiplicative identity
`1` of `TensorAlgebra R M` does not belong to `CliffordAlgebra.relIdeal Q`. -/
theorem one_notMem_relIdeal_of_free (Q : QuadraticForm R M) :
    (1 : TensorAlgebra R M) ∉ relIdeal Q := by
  let _ : Nontrivial (CliffordAlgebra Q) := nontrivial_of_free Q
  rw [← TensorAlgebra.ker_toClifford Q, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_one]
  exact one_ne_zero

/-- Over a nontrivial commutative ring `R` and a free `R`-module `M`, the defining ideal
`CliffordAlgebra.relIdeal Q` is a proper ideal of `TensorAlgebra R M`. -/
theorem relIdeal_ne_top_of_free (Q : QuadraticForm R M) : relIdeal Q ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one]
  exact one_notMem_relIdeal_of_free Q

end NontrivialityFree

section NontrivialityField
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over any field `K` (including characteristic `2`), `CliffordAlgebra Q` is nontrivial. -/
theorem nontrivial_of_field (Q : QuadraticForm K V) : Nontrivial (CliffordAlgebra Q) :=
  nontrivial_of_free Q

/-- Over any field `K` (including characteristic `2`), `(1 : TensorAlgebra K V)` does not belong to
`CliffordAlgebra.relIdeal Q`. -/
theorem one_notMem_relIdeal (Q : QuadraticForm K V) : (1 : TensorAlgebra K V) ∉ relIdeal Q :=
  one_notMem_relIdeal_of_free Q

/-- Over any field `K` (including characteristic `2`), `CliffordAlgebra.relIdeal Q` is a proper
ideal of `TensorAlgebra K V`. -/
theorem relIdeal_ne_top (Q : QuadraticForm K V) : relIdeal Q ≠ ⊤ :=
  relIdeal_ne_top_of_free Q

end NontrivialityField

section UniversalProperty
variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Semiring A] [Algebra R A]

/-- Ungraded universal property of `CliffordAlgebra Q`: every linear map `φ : M →ₗ[R] A` satisfying
`φ x * φ x = algebraMap R A (Q x)` extends to a unique `R`-algebra homomorphism
`φ_bar : CliffordAlgebra Q →ₐ[R] A` with `φ_bar ∘ₗ ι Q = φ`. -/
theorem existsUnique_algHom_comp_ι (Q : QuadraticForm R M) (φ : M →ₗ[R] A)
    (hφ : ∀ x : M, φ x * φ x = algebraMap R A (Q x)) :
    ∃! φ_bar : CliffordAlgebra Q →ₐ[R] A, φ_bar.toLinearMap ∘ₗ CliffordAlgebra.ι Q = φ :=
  ⟨CliffordAlgebra.lift Q ⟨φ, hφ⟩, CliffordAlgebra.ι_comp_lift φ hφ,
    fun ψ hψ ↦ (CliffordAlgebra.lift_unique φ hφ ψ).mp hψ⟩

/-- `ℤ/2ℤ`-graded universal property of `CliffordAlgebra Q`: if `A` carries a `ZMod 2`-graded
algebra multiplication `𝒜 : ZMod 2 → Submodule R A` and `φ` maps `M` into the odd component
`𝒜 1`, then `CliffordAlgebra.lift Q ⟨φ, hφ⟩` maps `evenOdd Q i` into `𝒜 i` for both `i : ZMod 2`. -/
theorem lift_mem_graded (Q : QuadraticForm R M) (𝒜 : ZMod 2 → Submodule R A)
    [SetLike.GradedMonoid 𝒜] (φ : M →ₗ[R] A)
    (hφ : ∀ x : M, φ x * φ x = algebraMap R A (Q x)) (hodd : ∀ x : M, φ x ∈ 𝒜 1)
    (i : ZMod 2) {u : CliffordAlgebra Q} (hu : u ∈ evenOdd Q i) :
    CliffordAlgebra.lift Q ⟨φ, hφ⟩ u ∈ 𝒜 i := by
  induction u, hu using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) i with rfl | rfl
    · obtain ⟨r, rfl⟩ := exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [AlgHom.commutes]
      exact SetLike.algebraMap_mem_graded 𝒜 r
    · obtain ⟨x, rfl⟩ := exists_ι_of_mem_range_ι_pow_one hv
      rw [lift_ι_apply]
      exact hodd x
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem (𝒜 i) ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [map_mul, map_mul, lift_ι_apply, lift_ι_apply]
    have hm : φ m₁ * φ m₂ ∈ 𝒜 0 := by
      simpa only [(by decide : (1 + 1 : ZMod 2) = 0)] using
        SetLike.mul_mem_graded (hodd m₁) (hodd m₂)
    simpa only [zero_add] using SetLike.mul_mem_graded hm ih

end UniversalProperty

section ExteriorAndGrading
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- For the zero quadratic form `Q = 0`, `CliffordAlgebra.relIdeal 0` is the two-sided ideal
generated by homogeneous squares `ι R x * ι R x`. -/
theorem relIdeal_zero :
    relIdeal (0 : QuadraticForm R M) =
      (TwoSidedIdeal.span
        (Set.range fun x : M ↦ TensorAlgebra.ι R x * TensorAlgebra.ι R x)).asIdeal := by
  simp [relIdeal_def]

/-- Over any commutative ring `R`, a degree-`1` tensor generator `TensorAlgebra.ι R x` belongs to
`relIdeal (0 : QuadraticForm R M)` if and only if `x = 0`. -/
@[simp, grind =]
theorem ι_mem_relIdeal_zero_iff (x : M) :
    TensorAlgebra.ι R x ∈ relIdeal (0 : QuadraticForm R M) ↔ x = 0 := by
  rw [← TensorAlgebra.ker_toClifford, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, TensorAlgebra.toClifford_ι]
  exact ExteriorAlgebra.ι_eq_zero_iff x

/-- The defining ideal `CliffordAlgebra.relIdeal Q` is stable under `TensorAlgebra.involute`. -/
theorem involute_mem_relIdeal {u : TensorAlgebra R M} (hu : u ∈ relIdeal Q) :
    TensorAlgebra.involute u ∈ relIdeal Q := by
  rw [← TensorAlgebra.ker_toClifford, RingHom.mem_ker] at hu ⊢
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TensorAlgebra.toClifford_involute] at hu ⊢
  rw [hu, map_zero]

/-- Membership in `CliffordAlgebra.relIdeal Q` is invariant under `TensorAlgebra.involute`. -/
@[simp, grind =]
theorem involute_mem_relIdeal_iff {u : TensorAlgebra R M} :
    TensorAlgebra.involute u ∈ relIdeal Q ↔ u ∈ relIdeal Q :=
  ⟨fun h ↦ TensorAlgebra.involute_involute u ▸ involute_mem_relIdeal h, involute_mem_relIdeal⟩

/-- The defining ideal `CliffordAlgebra.relIdeal Q` is stable under `TensorAlgebra.reverse`. -/
theorem reverse_mem_relIdeal {u : TensorAlgebra R M} (hu : u ∈ relIdeal Q) :
    TensorAlgebra.reverse u ∈ relIdeal Q := by
  rw [← TensorAlgebra.ker_toClifford, RingHom.mem_ker] at hu ⊢
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TensorAlgebra.toClifford_reverse] at hu ⊢
  rw [hu, map_zero]

/-- Membership in `CliffordAlgebra.relIdeal Q` is invariant under `TensorAlgebra.reverse`. -/
@[simp, grind =]
theorem reverse_mem_relIdeal_iff {u : TensorAlgebra R M} :
    TensorAlgebra.reverse u ∈ relIdeal Q ↔ u ∈ relIdeal Q :=
  ⟨fun h ↦ TensorAlgebra.reverse_reverse u ▸ reverse_mem_relIdeal h, reverse_mem_relIdeal⟩

/-- If `u ↦ (2 : ℕ) • u` is injective on `CliffordAlgebra Q`, then the even submodule
`evenOdd Q 0` coincides with the `+1`-eigenspace `{u | involute u = u}`. -/
theorem mem_evenOdd_zero_iff_involute_of_two_nsmul_injective
    (hinj : Function.Injective (fun u : CliffordAlgebra Q ↦ (2 : ℕ) • u))
    (u : CliffordAlgebra Q) : u ∈ evenOdd Q 0 ↔ involute u = u := by
  refine ⟨involute_eq_of_mem_even, fun hu ↦ ?_⟩
  obtain ⟨e, he, o, ho, rfl⟩ :=
    Submodule.mem_sup.mp ((evenOdd_isCompl Q).sup_eq_top ▸ Submodule.mem_top (x := u))
  rw [map_add, involute_eq_of_mem_even he, involute_eq_of_mem_odd ho] at hu
  have h2o : (2 : ℕ) • o = (2 : ℕ) • (0 : CliffordAlgebra Q) := by
    rw [two_nsmul, smul_zero]
    calc o + o = (e + o) - (e + -o) := by abel
      _ = 0 := sub_eq_zero.mpr hu.symm
  rw [hinj h2o, add_zero]
  exact he

/-- If `u ↦ (2 : ℕ) • u` is injective on `CliffordAlgebra Q`, then the odd submodule
`evenOdd Q 1` coincides with the `-1`-eigenspace `{u | involute u = -u}`. -/
theorem mem_evenOdd_one_iff_involute_of_two_nsmul_injective
    (hinj : Function.Injective (fun u : CliffordAlgebra Q ↦ (2 : ℕ) • u))
    (u : CliffordAlgebra Q) : u ∈ evenOdd Q 1 ↔ involute u = -u := by
  refine ⟨involute_eq_of_mem_odd, fun hu ↦ ?_⟩
  obtain ⟨e, he, o, ho, rfl⟩ :=
    Submodule.mem_sup.mp ((evenOdd_isCompl Q).sup_eq_top ▸ Submodule.mem_top (x := u))
  rw [map_add, involute_eq_of_mem_even he, involute_eq_of_mem_odd ho, neg_add] at hu
  have h2e : (2 : ℕ) • e = (2 : ℕ) • (0 : CliffordAlgebra Q) := by
    rw [two_nsmul, smul_zero]
    calc e + e = (e + -o) - (-e + -o) := by abel
      _ = 0 := sub_eq_zero.mpr hu
  rw [hinj h2e, zero_add]
  exact ho

/-- Product of two even Clifford elements is even (`Cl⁺(Q) · Cl⁺(Q) ⊆ Cl⁺(Q)`). -/
theorem evenOdd_zero_mul_evenOdd_zero_le (Q : QuadraticForm R M) :
    evenOdd Q 0 * evenOdd Q 0 ≤ evenOdd Q 0 := by
  simpa using evenOdd_mul_le Q 0 0

/-- Product of an even and an odd Clifford element is odd (`Cl⁺(Q) · Cl⁻(Q) ⊆ Cl⁻(Q)`). -/
theorem evenOdd_zero_mul_evenOdd_one_le (Q : QuadraticForm R M) :
    evenOdd Q 0 * evenOdd Q 1 ≤ evenOdd Q 1 := by
  simpa using evenOdd_mul_le Q 0 1

/-- Product of an odd and an even Clifford element is odd (`Cl⁻(Q) · Cl⁺(Q) ⊆ Cl⁻(Q)`). -/
theorem evenOdd_one_mul_evenOdd_zero_le (Q : QuadraticForm R M) :
    evenOdd Q 1 * evenOdd Q 0 ≤ evenOdd Q 1 := by
  simpa using evenOdd_mul_le Q 1 0

/-- Product of two odd Clifford elements is even (`Cl⁻(Q) · Cl⁻(Q) ⊆ Cl⁺(Q)`). -/
theorem evenOdd_one_mul_evenOdd_one_le (Q : QuadraticForm R M) :
    evenOdd Q 1 * evenOdd Q 1 ≤ evenOdd Q 0 := by
  simpa only [(by decide : (1 + 1 : ZMod 2) = 0)] using evenOdd_mul_le Q 1 1

end ExteriorAndGrading

section FieldCharNeTwo
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem two_nsmul_injective_of_ringChar_ne_two (Q : QuadraticForm K V)
    (hchar : ringChar K ≠ 2) :
    Function.Injective (fun u : CliffordAlgebra Q ↦ (2 : ℕ) • u) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  intro u₁ u₂ h
  apply (isUnit_of_invertible (2 : K)).smul_left_cancel.mp
  simpa only [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat] using h

/-- Over a field `K` of characteristic `≠ 2`, `evenOdd Q 0` is `{u | involute u = u}`. -/
theorem mem_evenOdd_zero_iff_involute_of_ringChar_ne_two (Q : QuadraticForm K V)
    (hchar : ringChar K ≠ 2) (u : CliffordAlgebra Q) :
    u ∈ evenOdd Q 0 ↔ involute u = u :=
  mem_evenOdd_zero_iff_involute_of_two_nsmul_injective
    (two_nsmul_injective_of_ringChar_ne_two Q hchar) u

/-- Over a field `K` of characteristic `≠ 2`, `evenOdd Q 1` is `{u | involute u = -u}`. -/
theorem mem_evenOdd_one_iff_involute_of_ringChar_ne_two (Q : QuadraticForm K V)
    (hchar : ringChar K ≠ 2) (u : CliffordAlgebra Q) :
    u ∈ evenOdd Q 1 ↔ involute u = -u :=
  mem_evenOdd_one_iff_involute_of_two_nsmul_injective
    (two_nsmul_injective_of_ringChar_ne_two Q hchar) u

end FieldCharNeTwo

end CliffordAlgebra

end CliffordQuotientAndGrading

end Papers.arxiv_2103_09767
