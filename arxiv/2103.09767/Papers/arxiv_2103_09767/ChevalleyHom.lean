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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2103_09767.CliffordDescent

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Generalized Chevalley Homomorphism and Right-Radical Cocycle Identity

This module formalizes Section 3.2.1 (`\label{sec:bLF}`) of Arkadiusz Jadczyk, *On the bundle of
Clifford algebras over the space of quadratic forms* (`arXiv:2103.09767v4`,
`main.tex`, lines 684–726), under standard Lean axioms:

1. **Generalized Chevalley homomorphism `Λ̄_F` (`\label{sec:bLF}`)**:
   the generator operator `CliffordAlgebra.chevalleyGen Q F = lmulGenHom Q + contractBilin Q F`
   satisfying `(chevalleyGen Q F x) ^ 2 = (Q x + F x x) • LinearMap.id`, the universal unital
   algebra homomorphism
   `CliffordAlgebra.chevalleyHom : CliffordAlgebra Q' →ₐ[R] Module.End R (CliffordAlgebra Q)` for
   `Q' = Q + F.toQuadraticMap` (together with `CliffordAlgebra.chevalleyShiftHom`), its
   `ZMod 2`-graded algebra homomorphism property into `CliffordAlgebra.gradedEndSubmodule Q`,
   quotient intertwining `chevalleyHom_toClifford` (`\label{eq:LbL}`) with
   `TensorAlgebra.bourbakiLift F`, the right-radical subalgebra
   `CliffordAlgebra.rightRadicalSubalgebra Q G` and its identification with the range of
   `CliffordAlgebra.map` from `Q.comp (rightRadical G).subtype`, the radical composition identity
   `chevalleyHom_apply_chevalleyHom_of_mem_rightRadical` (`\label{eq:bLFG}`), evaluation at `1`
   recovering `CliffordAlgebra.bourbakiMap` (`\label{eq:lL1}`), injectivity
   `chevalleyHom_injective`, and the graded algebra isomorphism
   `CliffordAlgebra.chevalleyEquivRange` onto its image.
2. **Counterexample to the printed inner subscript in Eq. `\eqref{eq:bLFG}` on `ℝ³`**:
   explicit Euclidean form `euclidThreeForm` and nonzero alternating forms `altForm01`,
   `altForm12` on `Fin 3 → ℝ` refuting the printed subscript `G` on the inner right-hand operator
   of Eq. `\eqref{eq:bLFG}` both for `w = 1` and for `w = ι Q e₀ ∈ rightRadicalSubalgebra Q G`.

## Main declarations

- `CliffordAlgebra.chevalleyGen`, `CliffordAlgebra.chevalleyHom`,
  `CliffordAlgebra.chevalleyShiftHom`, `CliffordAlgebra.gradedEndSubmodule`,
  `CliffordAlgebra.instGradedMonoidGradedEndSubmodule`,
  `CliffordAlgebra.chevalleyHom_toClifford`, `CliffordAlgebra.rightRadicalSubalgebra`,
  `CliffordAlgebra.range_map_rightRadical_eq_rightRadicalSubalgebra`,
  `CliffordAlgebra.chevalleyHom_apply_chevalleyHom_of_mem_rightRadical`,
  `CliffordAlgebra.chevalleyHom_apply_one`, `CliffordAlgebra.chevalleyHom_injective`,
  `CliffordAlgebra.chevalleyEquivRange`.
- `CliffordAlgebra.euclidThreeForm`, `CliffordAlgebra.altForm01`, `CliffordAlgebra.altForm12`,
  `CliffordAlgebra.chevalleyHom_printed_eq_bLFG_counterexample`,
  `CliffordAlgebra.chevalleyHom_printed_eq_bLFG_counterexample_iota`.

## Source correspondence

- `\label{sec:bLF}` (lines 684–700): `CliffordAlgebra.chevalleyGen`,
  `CliffordAlgebra.chevalleyGen_sq`, `CliffordAlgebra.chevalleyHom`,
  `CliffordAlgebra.chevalleyShiftHom`, `CliffordAlgebra.chevalleyHom_list_prod_ofFn_ι`,
  `CliffordAlgebra.gradedEndSubmodule`, `CliffordAlgebra.chevalleyHom_mem_gradedEndSubmodule`.
- `\label{eq:LbL}` (line 702): `CliffordAlgebra.chevalleyHom_toClifford`.
- `\label{eq:bLFG}` (lines 703–705): `CliffordAlgebra.rightRadicalSubalgebra`,
  `CliffordAlgebra.range_map_rightRadical_eq_rightRadicalSubalgebra`,
  `CliffordAlgebra.chevalleyHom_apply_chevalleyHom_of_mem_rightRadical`.
- `\label{eq:lL1}` (lines 708–720): `CliffordAlgebra.chevalleyHom_apply_one`,
  `CliffordAlgebra.applyₗ_one_comp_chevalleyHom`,
  `CliffordAlgebra.chevalleyHom_apply_eq_bourbakiMap_mul`,
  `CliffordAlgebra.chevalleyHom_injective`, `CliffordAlgebra.chevalleyEquivRange`.

## Formalization notes

In `arXiv:2103.09767v4` (`main.tex`, lines 704–705,
Eq. `\eqref{eq:bLFG}`), the right-hand side is printed as `\bL_{F+G}(u)(\bL_G(v)(w))` with
subscript `G` on the inner operator alongside `v \in \cl(Q + Q_F)`. Matching Eq. `\eqref{eq:LFG}`
(line 263) and the proof of the equivalence proposition in Section 3.2.2 (line 740), the inner
operator on the right-hand side is `\bL_F(v)(w)`
(`CliffordAlgebra.chevalleyHom_apply_chevalleyHom_of_mem_rightRadical`). Even when `F, G` are
alternating forms on Euclidean `ℝ³` so that `Q + Q_F = Q + Q_G = Q + Q_{F+G} = Q`, the printed
inner subscript `G` fails, as shown by `chevalleyHom_printed_eq_bLFG_counterexample` and
`chevalleyHom_printed_eq_bLFG_counterexample_iota`.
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

/-! ### 1. Generalized Chevalley homomorphism `Λ̄_F` (Section 3.2.1) -/

section ChevalleyHomCore

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The generalized Chevalley generator operator `Λ̄_x^F = ē_x + ī_x^F` on `CliffordAlgebra Q` as
an `R`-linear map `M →ₗ[R] Module.End R (CliffordAlgebra Q)`. -/
def chevalleyGen (Q : QuadraticForm R M) (F : BilinForm R M) :
    M →ₗ[R] Module.End R (CliffordAlgebra Q) :=
  lmulGenHom Q + contractBilin Q F

/-- Definitional unfolding of `CliffordAlgebra.chevalleyGen`. -/
theorem chevalleyGen_def (Q : QuadraticForm R M) (F : BilinForm R M) :
    chevalleyGen Q F = lmulGenHom Q + contractBilin Q F := by
  rfl

/-- Evaluating `CliffordAlgebra.chevalleyGen Q F` at `x` yields `lmulGen Q x + contractBilin Q F x`.
-/
@[simp, grind =]
theorem chevalleyGen_apply (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    chevalleyGen Q F x = lmulGen Q x + contractBilin Q F x := by
  rw [chevalleyGen_def, LinearMap.add_apply, lmulGenHom_apply]

/-- Pointwise action `chevalleyGen Q F x w = ι Q x * w + contractLeft (F x) w`. -/
theorem chevalleyGen_apply_apply (Q : QuadraticForm R M) (F : BilinForm R M) (x : M)
    (w : CliffordAlgebra Q) :
    chevalleyGen Q F x w = CliffordAlgebra.ι Q x * w + CliffordAlgebra.contractLeft (F x) w := by
  rw [chevalleyGen_apply, LinearMap.add_apply, lmulGen_apply, contractBilin_apply]

/-- Composition identity `chevalleyGen Q F x ∘ₗ chevalleyGen Q F x = (Q x + F x x) • LinearMap.id`.
-/
theorem chevalleyGen_comp_self (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    chevalleyGen Q F x ∘ₗ chevalleyGen Q F x = (Q x + F x x) • LinearMap.id := by
  rw [chevalleyGen_apply, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
    lmulGen_comp_self, contractBilin_comp_self, add_zero, contractBilin_apply]
  have hcomm := contractLeft_comp_lmulGen_add (Q := Q) (F x) x
  rw [add_assoc (Q x • LinearMap.id),
    add_comm (lmulGen Q x ∘ₗ contractLeft (F x)) (contractLeft (F x) ∘ₗ lmulGen Q x),
    hcomm, ← add_smul]

/-- Square identity `(chevalleyGen Q F x) ^ 2 = (Q x + F x x) • LinearMap.id` in
`Module.End R (CliffordAlgebra Q)`. -/
theorem chevalleyGen_sq (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    chevalleyGen Q F x ^ 2 = (Q x + F x x) • LinearMap.id := by
  rw [sq, Module.End.mul_eq_comp, chevalleyGen_comp_self]

/-- Algebraic square condition `chevalleyGen Q F x * chevalleyGen Q F x = algebraMap R _ (Q' x)`
for lifting `chevalleyGen Q F` through `CliffordAlgebra Q'` when `Q' = Q + F.toQuadraticMap`. -/
theorem chevalleyGen_mul_self_of_eq {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) :
    chevalleyGen Q F x * chevalleyGen Q F x =
      algebraMap R (Module.End R (CliffordAlgebra Q)) (Q' x) := by
  have hQ' : Q' x = Q x + F x x := by
    rw [h]
    rfl
  rw [← sq, chevalleyGen_sq, hQ', Module.algebraMap_end_eq_smul_id]

/-- The generalized Chevalley `R`-algebra homomorphism
`Λ̄_F : CliffordAlgebra Q' →ₐ[R] Module.End R (CliffordAlgebra Q)` associated to
`h : Q' = Q + F.toQuadraticMap`. -/
def chevalleyHom {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) : CliffordAlgebra Q' →ₐ[R] Module.End R (CliffordAlgebra Q) :=
  CliffordAlgebra.lift Q' ⟨chevalleyGen Q F, chevalleyGen_mul_self_of_eq h⟩

/-- Definitional unfolding of `CliffordAlgebra.chevalleyHom`. -/
theorem chevalleyHom_def {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    chevalleyHom h = CliffordAlgebra.lift Q' ⟨chevalleyGen Q F, chevalleyGen_mul_self_of_eq h⟩ := by
  rfl

/-- Evaluating `CliffordAlgebra.chevalleyHom h` on a generator `CliffordAlgebra.ι Q' x` gives
`chevalleyGen Q F x`. -/
@[simp, grind =]
theorem chevalleyHom_ι {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) :
    chevalleyHom h (CliffordAlgebra.ι Q' x) = chevalleyGen Q F x := by
  rw [chevalleyHom_def, CliffordAlgebra.lift_ι_apply]

/-- Precomposing `CliffordAlgebra.chevalleyHom h` with `CliffordAlgebra.ι Q'` recovers
`chevalleyGen Q F`. -/
theorem chevalleyHom_comp_ι {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    (chevalleyHom h).toLinearMap ∘ₗ CliffordAlgebra.ι Q' = chevalleyGen Q F := by
  rw [chevalleyHom_def]
  exact CliffordAlgebra.ι_comp_lift _ _

/-- Product expansion `Λ̄_F(x₁ ⋯ x_p) = (ē_{x₁} + ī_{x₁}^F) ⋯ (ē_{x_p} + ī_{x_p}^F)` for
indexed products of Clifford generators. -/
theorem chevalleyHom_list_prod_ofFn_ι {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {p : ℕ} (x : Fin p → M) :
    chevalleyHom h (List.ofFn (CliffordAlgebra.ι Q' ∘ x)).prod =
      (List.ofFn fun i : Fin p ↦ lmulGen Q (x i) + contractBilin Q F (x i)).prod := by
  rw [map_list_prod, List.map_ofFn]
  congr 1
  ext i
  simp [chevalleyHom_ι]

/-- Cast-free specialization of `CliffordAlgebra.chevalleyHom` to
`LinearMap.BilinForm.shiftQuad F Q`. -/
def chevalleyShiftHom (Q : QuadraticForm R M) (F : BilinForm R M) :
    CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q) →ₐ[R] Module.End R (CliffordAlgebra Q) :=
  chevalleyHom (LinearMap.BilinForm.shiftQuad_def F Q)

/-- Definitional unfolding of `CliffordAlgebra.chevalleyShiftHom`. -/
theorem chevalleyShiftHom_def (Q : QuadraticForm R M) (F : BilinForm R M) :
    chevalleyShiftHom Q F = chevalleyHom (LinearMap.BilinForm.shiftQuad_def F Q) := by
  rfl

/-- Evaluating `CliffordAlgebra.chevalleyShiftHom Q F` on a generator
`CliffordAlgebra.ι (LinearMap.BilinForm.shiftQuad F Q) x` yields `chevalleyGen Q F x`. -/
@[simp, grind =]
theorem chevalleyShiftHom_ι (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    chevalleyShiftHom Q F (CliffordAlgebra.ι (LinearMap.BilinForm.shiftQuad F Q) x) =
      chevalleyGen Q F x := by
  rw [chevalleyShiftHom_def, chevalleyHom_ι]

end ChevalleyHomCore

/-! ### 2. `ℤ/2ℤ`-graded algebra homomorphism property -/

section GradedEndomorphisms

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The homogeneous `R`-submodule of `Module.End R (CliffordAlgebra Q)` of degree `k : ZMod 2`,
consisting of linear endomorphisms mapping `evenOdd Q i` into `evenOdd Q (i + k)` for all
`i : ZMod 2`. -/
def gradedEndSubmodule (Q : QuadraticForm R M) (k : ZMod 2) :
    Submodule R (Module.End R (CliffordAlgebra Q)) where
  carrier := {φ | ∀ i : ZMod 2, ∀ u ∈ evenOdd Q i, φ u ∈ evenOdd Q (i + k)}
  add_mem' hφ hψ i u hu := Submodule.add_mem _ (hφ i u hu) (hψ i u hu)
  zero_mem' _ _ _ := Submodule.zero_mem _
  smul_mem' c _ hφ i u hu := Submodule.smul_mem _ c (hφ i u hu)

/-- Definitional unfolding of `CliffordAlgebra.gradedEndSubmodule`. -/
theorem gradedEndSubmodule_def (Q : QuadraticForm R M) (k : ZMod 2) :
    gradedEndSubmodule Q k =
      { carrier := {φ | ∀ i : ZMod 2, ∀ u ∈ evenOdd Q i, φ u ∈ evenOdd Q (i + k)}
        add_mem' := fun hφ hψ i u hu ↦ Submodule.add_mem _ (hφ i u hu) (hψ i u hu)
        zero_mem' := fun _ _ _ ↦ Submodule.zero_mem _
        smul_mem' := fun c _ hφ i u hu ↦ Submodule.smul_mem _ c (hφ i u hu) } := by
  rfl

/-- Characterization of membership in `CliffordAlgebra.gradedEndSubmodule Q k`. -/
@[simp, grind =]
theorem mem_gradedEndSubmodule {Q : QuadraticForm R M} {k : ZMod 2}
    {φ : Module.End R (CliffordAlgebra Q)} :
    φ ∈ gradedEndSubmodule Q k ↔ ∀ i : ZMod 2, ∀ u ∈ evenOdd Q i, φ u ∈ evenOdd Q (i + k) := by
  rfl

/-- Multiplicative `ZMod 2`-grading instance on `CliffordAlgebra.gradedEndSubmodule Q`. -/
instance instGradedMonoidGradedEndSubmodule (Q : QuadraticForm R M) :
    SetLike.GradedMonoid (gradedEndSubmodule Q) where
  one_mem i u hu := by
    simpa only [add_zero, one_apply_eq_self] using hu
  mul_mem {k₁ k₂ φ ψ} hφ hψ i u hu := by
    have hψu : ψ u ∈ evenOdd Q (i + k₂) := hψ i u hu
    have hφψu : φ (ψ u) ∈ evenOdd Q ((i + k₂) + k₁) := hφ (i + k₂) (ψ u) hψu
    simpa only [mul_apply_eq_comp, add_assoc, add_comm k₂ k₁] using hφψu

/-- Left generator multiplication `lmulGen Q x` is an odd endomorphism (`degree 1`). -/
theorem lmulGen_mem_gradedEndSubmodule (Q : QuadraticForm R M) (x : M) :
    lmulGen Q x ∈ gradedEndSubmodule Q 1 := by
  rw [mem_gradedEndSubmodule]
  intro i u hu
  rw [lmulGen_apply, add_comm i 1]
  exact SetLike.mul_mem_graded (ι_mem_evenOdd_one Q x) hu

/-- Bilinear left contraction `contractBilin Q F x` is an odd endomorphism (`degree 1`). -/
theorem contractBilin_mem_gradedEndSubmodule (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    contractBilin Q F x ∈ gradedEndSubmodule Q 1 := by
  rw [mem_gradedEndSubmodule]
  intro i u hu
  rw [contractBilin_apply]
  exact CliffordAlgebra.contractLeft_mem_evenOdd (F x) hu

/-- The generalized Chevalley generator `chevalleyGen Q F x` lies in the odd endomorphism submodule
`gradedEndSubmodule Q 1`. -/
theorem chevalleyGen_mem_gradedEndSubmodule (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    chevalleyGen Q F x ∈ gradedEndSubmodule Q 1 := by
  rw [chevalleyGen_apply]
  exact Submodule.add_mem _ (lmulGen_mem_gradedEndSubmodule Q x)
    (contractBilin_mem_gradedEndSubmodule Q F x)

/-- `CliffordAlgebra.chevalleyHom h` is a `ZMod 2`-graded algebra homomorphism: homogeneous
elements of parity `k` map into `gradedEndSubmodule Q k`. -/
theorem chevalleyHom_mem_gradedEndSubmodule {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (k : ZMod 2) {u : CliffordAlgebra Q'}
    (hu : u ∈ evenOdd Q' k) :
    chevalleyHom h u ∈ gradedEndSubmodule Q k := by
  rw [chevalleyHom_def]
  exact CliffordAlgebra.lift_mem_graded Q' (gradedEndSubmodule Q) (chevalleyGen Q F)
    (chevalleyGen_mul_self_of_eq h) (chevalleyGen_mem_gradedEndSubmodule Q F) k hu

/-- Homogeneous application property: if `u ∈ evenOdd Q' k` and `w ∈ evenOdd Q i`, then
`chevalleyHom h u w ∈ evenOdd Q (i + k)`. -/
theorem chevalleyHom_apply_mem_evenOdd {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {k i : ZMod 2} {u : CliffordAlgebra Q'}
    {w : CliffordAlgebra Q} (hu : u ∈ evenOdd Q' k) (hw : w ∈ evenOdd Q i) :
    chevalleyHom h u w ∈ evenOdd Q (i + k) :=
  (mem_gradedEndSubmodule.mp (chevalleyHom_mem_gradedEndSubmodule h k hu)) i w hw

end GradedEndomorphisms

/-! ### 3. Quotient intertwining, right-radical subalgebra, and repaired Eq. `(eq:bLFG)` -/

section QuotientAndRadicalComposition

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Quotient intertwining `Λ̄_F (π_{Q'} u) (π_Q v) = π_Q (Λ_F u v)` between
`CliffordAlgebra.chevalleyHom` and `TensorAlgebra.bourbakiLift`. -/
theorem chevalleyHom_toClifford {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u v : TensorAlgebra R M) :
    chevalleyHom h (TensorAlgebra.toClifford (Q := Q') u) (TensorAlgebra.toClifford (Q := Q) v) =
      TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.bourbakiLift F u v) := by
  induction u using TensorAlgebra.induction generalizing v with
  | algebraMap r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι x =>
    rw [TensorAlgebra.toClifford_ι, chevalleyHom_ι, chevalleyGen_apply, LinearMap.add_apply,
      lmulGen_apply, contractBilin_apply, TensorAlgebra.bourbakiLift_ι, LinearMap.add_apply,
      map_add, TensorAlgebra.toClifford_lmulGen, lmulGen_apply,
      TensorAlgebra.toClifford_contractBilin, contractBilin_apply]
  | mul a b ha hb =>
    rw [map_mul, map_mul, mul_apply_eq_comp, hb v, ha (TensorAlgebra.bourbakiLift F b v),
      TensorAlgebra.bourbakiLift_mul, LinearMap.comp_apply]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha v, hb v]

/-- The right-radical subalgebra `π_Q(T(Rad_R(G)))` inside `CliffordAlgebra Q`. -/
def rightRadicalSubalgebra (Q : QuadraticForm R M) (G : BilinForm R M) :
    Subalgebra R (CliffordAlgebra Q) :=
  (TensorAlgebra.rightRadicalSubalgebra G).map (TensorAlgebra.toClifford (Q := Q))

/-- Definitional unfolding of `CliffordAlgebra.rightRadicalSubalgebra`. -/
theorem rightRadicalSubalgebra_def (Q : QuadraticForm R M) (G : BilinForm R M) :
    rightRadicalSubalgebra Q G =
      (TensorAlgebra.rightRadicalSubalgebra G).map (TensorAlgebra.toClifford (Q := Q)) := by
  rfl

/-- Membership characterization for `CliffordAlgebra.rightRadicalSubalgebra Q G`. -/
theorem mem_rightRadicalSubalgebra_iff (Q : QuadraticForm R M) (G : BilinForm R M)
    (w : CliffordAlgebra Q) :
    w ∈ rightRadicalSubalgebra Q G ↔
      ∃ u ∈ TensorAlgebra.rightRadicalSubalgebra G, TensorAlgebra.toClifford (Q := Q) u = w := by
  rw [rightRadicalSubalgebra_def]
  exact Subalgebra.mem_map

/-- Every generator `CliffordAlgebra.ι Q x` with `x ∈ LinearMap.BilinForm.rightRadical G` lies in
`CliffordAlgebra.rightRadicalSubalgebra Q G`. -/
theorem ι_mem_rightRadicalSubalgebra_of_mem (Q : QuadraticForm R M) {G : BilinForm R M}
    {x : M} (hx : x ∈ LinearMap.BilinForm.rightRadical G) :
    CliffordAlgebra.ι Q x ∈ rightRadicalSubalgebra Q G := by
  refine (mem_rightRadicalSubalgebra_iff Q G _).mpr ⟨TensorAlgebra.ι R x, ?_, ?_⟩
  · rw [TensorAlgebra.rightRadicalSubalgebra_def]
    exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  · exact TensorAlgebra.toClifford_ι x

/-- `CliffordAlgebra.rightRadicalSubalgebra Q G` equals the subalgebra of `CliffordAlgebra Q`
generated by `CliffordAlgebra.ι Q '' LinearMap.BilinForm.rightRadical G`. -/
theorem rightRadicalSubalgebra_eq_adjoin (Q : QuadraticForm R M) (G : BilinForm R M) :
    rightRadicalSubalgebra Q G =
      Algebra.adjoin R (CliffordAlgebra.ι Q '' (LinearMap.BilinForm.rightRadical G : Set M)) := by
  rw [rightRadicalSubalgebra_def, TensorAlgebra.rightRadicalSubalgebra_def, AlgHom.map_adjoin,
    ← Set.image_comp]
  congr 1
  ext y
  simp only [Set.mem_image, Function.comp_apply, TensorAlgebra.toClifford_ι]

/-- Identification of `rightRadicalSubalgebra Q G` with the image of `CliffordAlgebra.map` from
the restricted quadratic space
`(LinearMap.BilinForm.rightRadical G, Q.comp (LinearMap.BilinForm.rightRadical G).subtype)`. -/
theorem range_map_rightRadical_eq_rightRadicalSubalgebra (Q : QuadraticForm R M)
    (G : BilinForm R M) :
    (CliffordAlgebra.map
      (⟨(LinearMap.BilinForm.rightRadical G).subtype, fun _ ↦ rfl⟩ :
        Q.comp (LinearMap.BilinForm.rightRadical G).subtype →qᵢ Q)).range =
      rightRadicalSubalgebra Q G := by
  rw [rightRadicalSubalgebra_eq_adjoin, CliffordAlgebra.map, CliffordAlgebra.range_lift]
  congr 1
  ext y
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, Set.mem_range, Subtype.exists,
    Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩

/-- When `G` is nondegenerate, `CliffordAlgebra.rightRadicalSubalgebra Q G` reduces to `⊥`. -/
theorem rightRadicalSubalgebra_eq_bot_of_nondegenerate (Q : QuadraticForm R M)
    {G : BilinForm R M} (hG : G.Nondegenerate) :
    rightRadicalSubalgebra Q G = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro _ ⟨u, hu, rfl⟩
  rw [TensorAlgebra.rightRadicalSubalgebra_eq_bot_of_nondegenerate hG] at hu
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hu
  exact Algebra.mem_bot.mpr ⟨r, (AlgHom.commutes _ r).symm⟩

/-- Repaired Eq. `(eq:bLFG)`: for `Q' = Q + F.toQuadraticMap`, `Q'' = Q' + G.toQuadraticMap`,
`Q'' = Q + (F + G).toQuadraticMap`, and `w ∈ rightRadicalSubalgebra Q G`,
`Λ̄_F (Λ̄_G u v) w = Λ̄_{F + G} u (Λ̄_F v w)`. -/
theorem chevalleyHom_apply_chevalleyHom_of_mem_rightRadical
    {Q Q' Q'' : QuadraticForm R M} {F G : BilinForm R M}
    (hF : Q' = Q + F.toQuadraticMap) (hG : Q'' = Q' + G.toQuadraticMap)
    (hFG : Q'' = Q + (F + G).toQuadraticMap := bourbakiMap.add_proof hF hG)
    (u : CliffordAlgebra Q'') (v : CliffordAlgebra Q') {w : CliffordAlgebra Q}
    (hw : w ∈ rightRadicalSubalgebra Q G) :
    chevalleyHom hF (chevalleyHom hG u v) w =
      chevalleyHom hFG u (chevalleyHom hF v w) := by
  obtain ⟨u₀, rfl⟩ := TensorAlgebra.toClifford_surjective Q'' u
  obtain ⟨v₀, rfl⟩ := TensorAlgebra.toClifford_surjective Q' v
  obtain ⟨w₀, hw₀, rfl⟩ := (mem_rightRadicalSubalgebra_iff Q G w).mp hw
  rw [chevalleyHom_toClifford hG u₀ v₀, chevalleyHom_toClifford hF _ w₀,
    chevalleyHom_toClifford hF v₀ w₀, chevalleyHom_toClifford hFG u₀ _,
    TensorAlgebra.bourbakiLift_apply_bourbakiLift_of_mem_rightRadical F G u₀ v₀ hw₀]

end QuotientAndRadicalComposition

/-! ### 4. Evaluation at `1`, conjugation formula, and injectivity (Eq. `(eq:lL1)`) -/

section EvaluationAndInjectivity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Evaluation at `1`: `Λ̄_F(u)(1) = λ̄_F(u)` for all `u : CliffordAlgebra Q'`. -/
theorem chevalleyHom_apply_one {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u : CliffordAlgebra Q') :
    chevalleyHom h u 1 = bourbakiMap h u := by
  obtain ⟨u₀, rfl⟩ := TensorAlgebra.toClifford_surjective Q' u
  have h1 : (1 : CliffordAlgebra Q) = TensorAlgebra.toClifford (Q := Q) 1 := (map_one _).symm
  rw [h1, chevalleyHom_toClifford h u₀ 1, ← TensorAlgebra.bourbakiMap_def,
    TensorAlgebra.toClifford_bourbakiMap h]

/-- Commutative-triangle composition `(ev(·, 1)) ∘ₗ Λ̄_F = λ̄_F`. -/
theorem applyₗ_one_comp_chevalleyHom {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    (LinearMap.applyₗ (R := R) (1 : CliffordAlgebra Q)) ∘ₗ (chevalleyHom h).toLinearMap =
      bourbakiMap h := by
  ext u
  exact chevalleyHom_apply_one h u

/-- Exact conjugation formula `Λ̄_F(u)(w) = λ̄_F(u * λ̄_F⁻¹(w))` expressing the generalized
Chevalley action via `bourbakiMap` and `bourbakiEquiv`. -/
theorem chevalleyHom_apply_eq_bourbakiMap_mul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u : CliffordAlgebra Q') (w : CliffordAlgebra Q) :
    chevalleyHom h u w = bourbakiMap h (u * (bourbakiEquiv h).symm w) := by
  have hw : w = chevalleyHom h ((bourbakiEquiv h).symm w) 1 := by
    rw [chevalleyHom_apply_one h, ← bourbakiEquiv_apply h, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [hw]
  rw [← mul_apply_eq_comp, ← map_mul, chevalleyHom_apply_one h]

/-- Injectivity of the generalized Chevalley homomorphism `CliffordAlgebra.chevalleyHom h`. -/
theorem chevalleyHom_injective {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) : Function.Injective (chevalleyHom h) := by
  intro u₁ u₂ hu
  have h1 := LinearMap.congr_fun hu 1
  rw [chevalleyHom_apply_one h, chevalleyHom_apply_one h] at h1
  exact bourbakiMap_injective h h1

/-- Exact parity preservation: `chevalleyHom h u ∈ gradedEndSubmodule Q k ↔ u ∈ evenOdd Q' k`. -/
theorem chevalleyHom_mem_gradedEndSubmodule_iff {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (k : ZMod 2) (u : CliffordAlgebra Q') :
    chevalleyHom h u ∈ gradedEndSubmodule Q k ↔ u ∈ evenOdd Q' k := by
  refine ⟨fun hu ↦ ?_, chevalleyHom_mem_gradedEndSubmodule h k⟩
  have h01 : (1 : CliffordAlgebra Q) ∈ evenOdd Q 0 := SetLike.one_mem_graded (evenOdd Q)
  have hu1 : chevalleyHom h u 1 ∈ evenOdd Q k := by
    simpa only [zero_add] using (mem_gradedEndSubmodule.mp hu) 0 1 h01
  rw [chevalleyHom_apply_one h] at hu1
  exact (bourbakiMap_mem_evenOdd_iff h k u).mp hu1

/-- Algebra isomorphism `CliffordAlgebra Q' ≃ₐ[R] (chevalleyHom h).range` induced by
`chevalleyHom_injective h`. -/
noncomputable def chevalleyEquivRange {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) : CliffordAlgebra Q' ≃ₐ[R] (chevalleyHom h).range :=
  AlgEquiv.ofInjective (chevalleyHom h) (chevalleyHom_injective h)

/-- Definitional unfolding of `CliffordAlgebra.chevalleyEquivRange`. -/
theorem chevalleyEquivRange_def {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    chevalleyEquivRange h = AlgEquiv.ofInjective (chevalleyHom h) (chevalleyHom_injective h) := by
  rfl

/-- Coercion of `CliffordAlgebra.chevalleyEquivRange h u` to `Module.End R (CliffordAlgebra Q)`
equals `chevalleyHom h u`. -/
@[simp]
theorem coe_chevalleyEquivRange_apply {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u : CliffordAlgebra Q') :
    (chevalleyEquivRange h u : Module.End R (CliffordAlgebra Q)) = chevalleyHom h u := by
  rfl

end EvaluationAndInjectivity

/-! ### 5. Disproof of the printed subscript in Eq. `(eq:bLFG)` on `ℝ³` -/

section PrintedSubscriptCounterexample

/-- The standard Euclidean quadratic form `Q(x) = x₀² + x₁² + x₂²` on `Fin 3 → ℝ`. -/
@[expose] def euclidThreeForm : QuadraticForm ℝ (Fin 3 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (1 : Fin 3 → ℝ)

/-- Definitional unfolding of `CliffordAlgebra.euclidThreeForm`. -/
theorem euclidThreeForm_def :
    euclidThreeForm = QuadraticMap.weightedSumSquares ℝ (1 : Fin 3 → ℝ) := rfl

/-- Evaluation formula `euclidThreeForm x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2`. -/
@[simp, grind =]
theorem euclidThreeForm_apply (x : Fin 3 → ℝ) :
    euclidThreeForm x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [euclidThreeForm_def, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  simp [sq]

/-- The polar bilinear form of `CliffordAlgebra.euclidThreeForm` is nondegenerate. -/
theorem nondegenerate_polarBilin_euclidThreeForm : euclidThreeForm.polarBilin.Nondegenerate := by
  have hsep : euclidThreeForm.polarBilin.SeparatingLeft := by
    intro x hx
    have hxx := hx x
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] at hxx
    simp only [Pi.add_apply, euclidThreeForm_apply] at hxx
    have hsum : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 0 := by linarith
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> assumption
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    exact hy x⟩

/-- The alternating bilinear form `F(x, y) = x₀ y₁ - x₁ y₀` on `Fin 3 → ℝ`. -/
@[expose] def altForm01 : BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `CliffordAlgebra.altForm01`. -/
theorem altForm01_def :
    altForm01 = LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 1 - x 1 * y 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) := rfl

/-- Evaluation formula `altForm01 x y = x 0 * y 1 - x 1 * y 0`. -/
@[simp, grind =]
theorem altForm01_apply (x y : Fin 3 → ℝ) : altForm01 x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- The alternating bilinear form `G(x, y) = x₁ y₂ - x₂ y₁` on `Fin 3 → ℝ`. -/
@[expose] def altForm12 : BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x 1 * y 2 - x 2 * y 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `CliffordAlgebra.altForm12`. -/
theorem altForm12_def :
    altForm12 = LinearMap.mk₂ ℝ (fun x y ↦ x 1 * y 2 - x 2 * y 1)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) := rfl

/-- Evaluation formula `altForm12 x y = x 1 * y 2 - x 2 * y 1`. -/
@[simp, grind =]
theorem altForm12_apply (x y : Fin 3 → ℝ) : altForm12 x y = x 1 * y 2 - x 2 * y 1 := rfl

/-- `CliffordAlgebra.altForm01` is alternating. -/
theorem isAlt_altForm01 : altForm01.IsAlt := by
  intro x
  rw [altForm01_apply, mul_comm (x 1) (x 0), sub_self]

/-- `CliffordAlgebra.altForm01` is nonzero. -/
theorem altForm01_ne_zero : altForm01 ≠ 0 := by
  intro h
  have h01 := LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) (Pi.single 1 1)
  simp at h01

/-- `CliffordAlgebra.altForm12` is alternating. -/
theorem isAlt_altForm12 : altForm12.IsAlt := by
  intro x
  rw [altForm12_apply, mul_comm (x 2) (x 1), sub_self]

/-- `CliffordAlgebra.altForm12` is nonzero. -/
theorem altForm12_ne_zero : altForm12 ≠ 0 := by
  intro h
  have h12 := LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 1 1)) (Pi.single 2 1)
  simp at h12

/-- `euclidThreeForm + altForm01.toQuadraticMap = euclidThreeForm`. -/
theorem euclidThreeForm_add_altForm01 :
    euclidThreeForm + altForm01.toQuadraticMap = euclidThreeForm := by
  ext x
  simp [isAlt_altForm01 x]

/-- `euclidThreeForm + altForm12.toQuadraticMap = euclidThreeForm`. -/
theorem euclidThreeForm_add_altForm12 :
    euclidThreeForm + altForm12.toQuadraticMap = euclidThreeForm := by
  ext x
  simp [isAlt_altForm12 x]

/-- `euclidThreeForm + (altForm01 + altForm12).toQuadraticMap = euclidThreeForm`. -/
theorem euclidThreeForm_add_altForm01_add_altForm12 :
    euclidThreeForm + (altForm01 + altForm12).toQuadraticMap = euclidThreeForm := by
  ext x
  simp [isAlt_altForm01 x, isAlt_altForm12 x]

/-- The first coordinate unit vector `Pi.single 0 (1 : ℝ)` lies in
`LinearMap.BilinForm.rightRadical altForm12`. -/
theorem single_zero_mem_rightRadical_altForm12 :
    Pi.single 0 (1 : ℝ) ∈ LinearMap.BilinForm.rightRadical altForm12 := by
  rw [LinearMap.BilinForm.mem_rightRadical]
  intro v
  simp

/-- `ι euclidThreeForm (Pi.single 0 1)` lies in `rightRadicalSubalgebra euclidThreeForm altForm12`.
-/
theorem iota_single_zero_mem_rightRadicalSubalgebra_altForm12 :
    CliffordAlgebra.ι euclidThreeForm (Pi.single 0 (1 : ℝ)) ∈
      rightRadicalSubalgebra euclidThreeForm altForm12 :=
  ι_mem_rightRadicalSubalgebra_of_mem euclidThreeForm single_zero_mem_rightRadical_altForm12

/-- Counterexample on Euclidean `ℝ³` showing that replacing the inner operator `Λ̄_F` by `Λ̄_G`
in the right-radical cocycle identity `Λ̄_F(Λ̄_G(u)(v))(w) = Λ̄_{F + G}(u)(Λ̄_F(v)(w))` fails at
`w = 1 ∈ rightRadicalSubalgebra`. -/
theorem chevalleyHom_printed_eq_bLFG_counterexample
    (hF : euclidThreeForm = euclidThreeForm + altForm01.toQuadraticMap :=
      euclidThreeForm_add_altForm01.symm)
    (hG : euclidThreeForm = euclidThreeForm + altForm12.toQuadraticMap :=
      euclidThreeForm_add_altForm12.symm)
    (hFG : euclidThreeForm = euclidThreeForm + (altForm01 + altForm12).toQuadraticMap :=
      euclidThreeForm_add_altForm01_add_altForm12.symm) :
    (1 : CliffordAlgebra euclidThreeForm) ∈ rightRadicalSubalgebra euclidThreeForm altForm12 ∧
      chevalleyHom hF
          (chevalleyHom hG (1 : CliffordAlgebra euclidThreeForm)
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) *
              CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1)))
          1 ≠
        chevalleyHom hFG (1 : CliffordAlgebra euclidThreeForm)
          (chevalleyHom hG
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) *
              CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1))
            1) := by
  refine ⟨one_mem _, ?_⟩
  let _ : Nontrivial (CliffordAlgebra euclidThreeForm) := nontrivial_of_field euclidThreeForm
  have hstep1 :
      chevalleyHom hF
          (chevalleyHom hG (1 : CliffordAlgebra euclidThreeForm)
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) *
              CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1)))
          1 =
        (1 : CliffordAlgebra euclidThreeForm) +
          CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) *
            CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1) := by
    rw [map_one (chevalleyHom hG), Module.End.one_eq_id, LinearMap.id_apply,
      chevalleyHom_apply_one hF, bourbakiMap_ι_mul_ι, altForm01_apply]
    simp
  have hstep2 :
      chevalleyHom hFG (1 : CliffordAlgebra euclidThreeForm)
          (chevalleyHom hG
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) *
              CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1))
            1) =
        CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) *
          CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1) := by
    rw [map_one (chevalleyHom hFG), Module.End.one_eq_id, LinearMap.id_apply,
      chevalleyHom_apply_one hG, bourbakiMap_ι_mul_ι, altForm12_apply]
    simp
  rw [hstep1, hstep2]
  intro heq
  have h10 : (1 : CliffordAlgebra euclidThreeForm) = 0 := by
    simpa using sub_eq_zero.mpr heq
  exact one_ne_zero h10

/-- Non-scalar right-radical counterexample on Euclidean `ℝ³` showing that replacing the inner
operator `Λ̄_F` by `Λ̄_G` in the right-radical cocycle identity fails for
`w = ι Q e₀ ∈ rightRadicalSubalgebra`. -/
theorem chevalleyHom_printed_eq_bLFG_counterexample_iota
    (hF : euclidThreeForm = euclidThreeForm + altForm01.toQuadraticMap :=
      euclidThreeForm_add_altForm01.symm)
    (hG : euclidThreeForm = euclidThreeForm + altForm12.toQuadraticMap :=
      euclidThreeForm_add_altForm12.symm)
    (hFG : euclidThreeForm = euclidThreeForm + (altForm01 + altForm12).toQuadraticMap :=
      euclidThreeForm_add_altForm01_add_altForm12.symm) :
    CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) ∈
        rightRadicalSubalgebra euclidThreeForm altForm12 ∧
      chevalleyHom hF
          (chevalleyHom hG (1 : CliffordAlgebra euclidThreeForm)
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1)))
          (CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1)) ≠
        chevalleyHom hFG (1 : CliffordAlgebra euclidThreeForm)
          (chevalleyHom hG
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1))
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1))) := by
  refine ⟨iota_single_zero_mem_rightRadicalSubalgebra_altForm12, ?_⟩
  let _ : Nontrivial (CliffordAlgebra euclidThreeForm) := nontrivial_of_field euclidThreeForm
  have hlhs :
      chevalleyHom hF
          (chevalleyHom hG (1 : CliffordAlgebra euclidThreeForm)
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1)))
          (CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1)) =
        CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1) *
            CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) -
          1 := by
    rw [map_one (chevalleyHom hG), Module.End.one_eq_id, LinearMap.id_apply, chevalleyHom_ι,
      chevalleyGen_apply, LinearMap.add_apply, lmulGen_apply, contractBilin_apply,
      CliffordAlgebra.contractLeft_ι, altForm01_apply]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), mul_zero, mul_one]
    rw [zero_sub, map_neg, map_one, ← sub_eq_add_neg]
  have hrhs :
      chevalleyHom hFG (1 : CliffordAlgebra euclidThreeForm)
          (chevalleyHom hG
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1))
            (CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1))) =
        CliffordAlgebra.ι euclidThreeForm (Pi.single 1 1) *
          CliffordAlgebra.ι euclidThreeForm (Pi.single 0 1) := by
    rw [map_one (chevalleyHom hFG), Module.End.one_eq_id, LinearMap.id_apply, chevalleyHom_ι,
      chevalleyGen_apply, LinearMap.add_apply, lmulGen_apply, contractBilin_apply,
      CliffordAlgebra.contractLeft_ι, altForm12_apply]
    simp
  rw [hlhs, hrhs]
  intro heq
  have h10 : (-1 : CliffordAlgebra euclidThreeForm) = 0 := by
    simpa using sub_eq_zero.mpr heq
  exact neg_ne_zero.mpr (one_ne_zero (α := CliffordAlgebra euclidThreeForm)) h10

end PrintedSubscriptCounterexample

end CliffordAlgebra

end Papers.arxiv_2103_09767
