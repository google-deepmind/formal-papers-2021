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
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.RingTheory.Nilpotent.Exp
public import Papers.arxiv_2103_09767.CliffordDescent
public import TauCeti.LinearAlgebra.End.Exp

import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration

/-!
# The Action of Alternating Forms and Exponential Gauge Formula on Clifford Algebras

This module formalizes Section 3.3.1 ("The action of alternating forms", `\label{sec:aaf}`) of
Arkadiusz Jadczyk, *On the bundle of Clifford algebras over the space of quadratic forms*
(`arXiv:2103.09767v4`, `main.tex`, lines 805–871) under standard
Lean axioms:

1. **Duality between `⋀[R]^2 (Module.Dual R M)` and alternating bilinear forms `Alt(M)`**
   (`\label{eq:fwg}`, `\label{eq:axy}`, `\label{eq:Axy}`, lines 809–814):
   `LinearMap.BilinForm.altSubmodule`, `LinearMap.BilinForm.alternatingTwoEquivAlt`, the signed
   pairing `LinearMap.BilinForm.dualExteriorTwoPairing := -exteriorPower.pairingDual R M 2`
   evaluating on decomposable elements to `⟨f ∧ g, x ∧ y⟩ = g(x) f(y) - f(x) g(y)`, the induced
   maps `dualExteriorTwoToAlt` and `dualExteriorTwoToBilin`, and—on finite free modules and
   finite-dimensional vector spaces—bijectivity, `dualExteriorTwoAltEquiv`, and `altDualTwoForm`.
2. **Interior-product action of `ExteriorAlgebra R (Module.Dual R M)` on `CliffordAlgebra Q`**
   (`\label{eq:ibfg}`, lines 815–819): `CliffordAlgebra.exteriorDualContract`, uniqueness,
   `ī_{f ∧ g} = ī_f ∘ₗ ī_g`, the degree-`2` restriction `CliffordAlgebra.exteriorTwoContract`,
   vanishing on `1` and generators `ι Q x`, and commutation `[ī_{A^*}, ī_f] = 0`.
3. **Action on left generator products, commutator, and Wick-conjugation critique**
   (`\label{eq:prA}`, `\label{eq:gxfu}`, `\label{eq:iaxu}`, `\label{eq:cie}`, `\label{n:wick}`,
   lines 820–857): `ī_{A^*}(x * u) = x * ī_{A^*}(u) + ī_x^A(u)` and
   `⁅ī_{A^*}, ē_x⁆ = ī_x^A` over arbitrary commutative rings and specialized to
   `altDualTwoForm hA` on finite free modules and finite-dimensional vector spaces, together with
   `φ⁻¹ ∧ z ∧ φ = z` for even units `φ ∈ (ExteriorAlgebra R M)ˣ` and the `+1` vs. `-1` degree
   mismatch between `z ↦ (x ⌟_g B) ∧ z` (`B ∈ ⋀[R]^2 M`) and `ī_x^A`.
4. **Nilpotence and characteristic-zero exponential gauge formula** (`\label{eq:blexp}`,
   `\label{eq:exe}`, `\label{eq:eias}`, `\label{eq:xAv}`, lines 858–871): power-commutator
   identity, higher-commutator vanishing, local nilpotence over arbitrary commutative rings,
   global nilpotence on finite free modules, and `exp(ī_{A^*}) = λ̄_A` via both
   `Module.End.locallyNilpotentExp` and `IsNilpotent.exp`, together with a concrete non-vacuity
   verification on `Fin 4 → ℝ`.

## Main declarations

- **Alternating duality**: `LinearMap.BilinForm.altSubmodule`,
  `LinearMap.BilinForm.alternatingTwoEquivAlt`, `LinearMap.BilinForm.dualExteriorTwoPairing`,
  `LinearMap.BilinForm.dualExteriorTwoToAlt`, `LinearMap.BilinForm.dualExteriorTwoToBilin`,
  `LinearMap.BilinForm.bijective_dualExteriorTwoToAlt`,
  `LinearMap.BilinForm.dualExteriorTwoAltEquiv`, `LinearMap.BilinForm.altDualTwoForm`,
  `LinearMap.BilinForm.dualExteriorTwoAltEquiv_field`,
  `LinearMap.BilinForm.bijective_dualExteriorTwoToAlt_field`.
- **Dual interior-product action & commutator**: `CliffordAlgebra.exteriorDualContract`,
  `CliffordAlgebra.exteriorDualContract_unique`, `CliffordAlgebra.exteriorTwoContract`,
  `CliffordAlgebra.exteriorTwoContract_comp_contractLeft`,
  `CliffordAlgebra.contractBilin_dualExteriorTwoToBilin_ιMulti`,
  `CliffordAlgebra.exteriorTwoContract_comp_lmulGen_sub`,
  `CliffordAlgebra.commutator_exteriorTwoContract_lmulGen`,
  `CliffordAlgebra.exteriorTwoContract_ι_mul`,
  `CliffordAlgebra.exteriorTwoContract_altDualTwoForm_ι_mul`,
  `CliffordAlgebra.commutator_exteriorTwoContract_altDualTwoForm_lmulGen`,
  `CliffordAlgebra.exteriorTwoContract_altDualTwoForm_ι_mul_field`.
- **Even exterior conjugation & degree mismatch**:
  `ExteriorAlgebra.units_inv_mul_mul_of_mem_evenOdd_zero`,
  `ExteriorAlgebra.contractBilin_zero_mem_exteriorPower_one`,
  `ExteriorAlgebra.mul_contractBilin_zero_mem_exteriorPower_succ`,
  `ExteriorAlgebra.contractBilin_zero_mem_exteriorPower_pred`,
  `ExteriorAlgebra.mulLeft_contractBilin_zero_ne_contractBilin`.
- **Exponential gauge formula**: `CliffordAlgebra.exists_pow_exteriorTwoContract_apply_eq_zero`,
  `CliffordAlgebra.isNilpotent_exteriorTwoContract`,
  `CliffordAlgebra.locallyNilpotentExp_exteriorTwoContract_conj_lmulGen`,
  `CliffordAlgebra.locallyNilpotentExp_exteriorTwoContract_eq_bourbakiAltEquiv`,
  `CliffordAlgebra.bourbakiAltEquiv_ι_mul_symm_eq_locallyNilpotentExp`,
  `CliffordAlgebra.exp_exteriorTwoContract_altDualTwoForm`,
  `CliffordAlgebra.exp_exteriorTwoContract_altDualTwoForm_apply_field`,
  `CliffordAlgebra.bourbakiAltMap_ι_mul_symm_eq_exp_field`,
  `CliffordAlgebra.finFourReal_exp_exteriorTwoContract_nonvacuous`.

## Source correspondence

- `\label{eq:fwg}`, `\label{eq:axy}`, `\label{eq:Axy}` (lines 809–814):
  `LinearMap.BilinForm.altSubmodule`, `LinearMap.BilinForm.dualExteriorTwoPairing`,
  `LinearMap.BilinForm.dualExteriorTwoPairing_ιMulti`, `LinearMap.BilinForm.dualExteriorTwoToAlt`,
  `LinearMap.BilinForm.dualExteriorTwoToBilin`, `LinearMap.BilinForm.dualExteriorTwoToBilin_ιMulti`,
  `LinearMap.BilinForm.bijective_dualExteriorTwoToAlt`,
  `LinearMap.BilinForm.dualExteriorTwoAltEquiv`, `LinearMap.BilinForm.altDualTwoForm`.
- `\label{eq:ibfg}` (lines 815–819): `CliffordAlgebra.exteriorDualContract`,
  `CliffordAlgebra.exteriorDualContract_ι_mul_ι`, `CliffordAlgebra.exteriorTwoContract`,
  `CliffordAlgebra.exteriorTwoContract_one`.
- `\label{eq:prA}`, `\label{eq:gxfu}`, `\label{eq:iaxu}`, `\label{eq:cie}` (lines 820–843):
  `CliffordAlgebra.contractBilin_dualExteriorTwoToBilin_ιMulti`,
  `CliffordAlgebra.exteriorTwoContract_ι_mul`,
  `CliffordAlgebra.exteriorTwoContract_altDualTwoForm_ι_mul`,
  `CliffordAlgebra.commutator_exteriorTwoContract_lmulGen`,
  `CliffordAlgebra.commutator_exteriorTwoContract_altDualTwoForm_lmulGen`.
- `\label{n:wick}` (lines 846–857): `ExteriorAlgebra.units_inv_mul_mul_of_mem_evenOdd_zero`,
  `ExteriorAlgebra.contractBilin_zero_mem_exteriorPower_one`,
  `ExteriorAlgebra.mul_contractBilin_zero_mem_exteriorPower_succ`,
  `ExteriorAlgebra.contractBilin_zero_mem_exteriorPower_pred`,
  `ExteriorAlgebra.mulLeft_contractBilin_zero_ne_contractBilin`.
- `\label{eq:blexp}`, `\label{eq:exe}`, `\label{eq:eias}`, `\label{eq:xAv}`, `\label{sec:aaf}`
  (lines 858–871): `CliffordAlgebra.locallyNilpotentExp_exteriorTwoContract_conj_lmulGen`,
  `CliffordAlgebra.locallyNilpotentExp_exteriorTwoContract_ι_mul`,
  `CliffordAlgebra.locallyNilpotentExp_exteriorTwoContract_eq_bourbakiAltEquiv`,
  `CliffordAlgebra.exp_exteriorTwoContract_altDualTwoForm_apply_field`,
  `CliffordAlgebra.bourbakiAltMap_ι_mul_symm_eq_exp_field`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09767

/-! ### 1. Duality between `⋀²(M*)` and alternating forms (`\label{eq:fwg}`–`\label{eq:Axy}`) -/

namespace LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm

section CommRing

private theorem update_pair_zero {α : Type*} (a b c : α) :
    Function.update (![a, b] : Fin 2 → α) 0 c = ![c, b] := by ext i; fin_cases i <;> rfl

private theorem update_pair_one {α : Type*} (a b c : α) :
    Function.update (![a, b] : Fin 2 → α) 1 c = ![a, c] := by ext i; fin_cases i <;> rfl

/-- The `R`-submodule `Alt(M)` of alternating bilinear forms inside `LinearMap.BilinForm R M`. -/
def altSubmodule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Submodule R (BilinForm R M) where
  carrier := {B | B.IsAlt}
  zero_mem' := isAlt_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Membership in `LinearMap.BilinForm.altSubmodule R M` is equivalent to `B.IsAlt`. -/
@[simp, grind =]
theorem mem_altSubmodule {B : BilinForm R M} : B ∈ altSubmodule R M ↔ B.IsAlt := by rfl

private def alternatingTwoToBilin (α : M [⋀^Fin 2]→ₗ[R] R) : BilinForm R M :=
  LinearMap.mk₂ R (fun x y ↦ α ![x, y])
    (fun x₁ x₂ y ↦ by simpa only [update_pair_zero] using α.map_update_add ![x₁, y] 0 x₁ x₂)
    (fun c x y ↦ by simpa only [update_pair_zero] using α.map_update_smul ![x, y] 0 c x)
    (fun x y₁ y₂ ↦ by simpa only [update_pair_one] using α.map_update_add ![x, y₁] 1 y₁ y₂)
    (fun c x y ↦ by simpa only [update_pair_one] using α.map_update_smul ![x, y] 1 c y)

private theorem isAlt_alternatingTwoToBilin (α : M [⋀^Fin 2]→ₗ[R] R) :
    (alternatingTwoToBilin α).IsAlt := fun x ↦
  α.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private def bilinAltToAlternatingTwo (B : altSubmodule R M) : M [⋀^Fin 2]→ₗ[R] R where
  toFun v := B.1 (v 0) (v 1)
  map_update_add' m i x y := by fin_cases i <;> simp
  map_update_smul' m i c x := by fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hv ▸ mem_altSubmodule.mp B.2 (v 1)
    · exact hv.symm ▸ mem_altSubmodule.mp B.2 (v 1)
    · exact absurd rfl hij

/-- Canonical `R`-linear equivalence between `2`-alternating maps `M [⋀^Fin 2]→ₗ[R] R` and
`altSubmodule R M`, sending `α` to `(x, y) ↦ α ![x, y]`. -/
def alternatingTwoEquivAlt : (M [⋀^Fin 2]→ₗ[R] R) ≃ₗ[R] altSubmodule R M where
  toFun α := ⟨alternatingTwoToBilin α, mem_altSubmodule.mpr (isAlt_alternatingTwoToBilin α)⟩
  map_add' _ _ := by ext x y; rfl
  map_smul' _ _ := by ext x y; rfl
  invFun := bilinAltToAlternatingTwo
  left_inv α := by
    ext v
    exact congrArg α (by ext i; fin_cases i <;> rfl : (![v 0, v 1] : Fin 2 → M) = v)
  right_inv _ := by ext x y; rfl

/-- Evaluating `alternatingTwoEquivAlt α` as a bilinear form at `(x, y)` gives `α ![x, y]`. -/
@[simp, grind =]
theorem coe_alternatingTwoEquivAlt_apply (α : M [⋀^Fin 2]→ₗ[R] R) (x y : M) :
    (alternatingTwoEquivAlt α : BilinForm R M) x y = α ![x, y] := by rfl

/-- Evaluating `alternatingTwoEquivAlt.symm B` at `v : Fin 2 → M` gives `B (v 0) (v 1)`. -/
@[simp, grind =]
theorem alternatingTwoEquivAlt_symm_apply (B : altSubmodule R M) (v : Fin 2 → M) :
    alternatingTwoEquivAlt.symm B v = (B : BilinForm R M) (v 0) (v 1) := by rfl

/-- Signed dual `2`-form pairing `-exteriorPower.pairingDual R M 2`, satisfying
`⟨f ∧ g, x ∧ y⟩ = g(x) f(y) - f(x) g(y)`. -/
noncomputable def dualExteriorTwoPairing :
    ⋀[R]^2 (Module.Dual R M) →ₗ[R] Module.Dual R (⋀[R]^2 M) :=
  -exteriorPower.pairingDual R M 2

/-- Definitional unfolding of `LinearMap.BilinForm.dualExteriorTwoPairing`. -/
theorem dualExteriorTwoPairing_def :
    dualExteriorTwoPairing (R := R) (M := M) = -exteriorPower.pairingDual R M 2 := by rfl

/-- On decomposable `2`-vectors `f ∧ g` and `x ∧ y`, `dualExteriorTwoPairing` evaluates to
`g(x) * f(y) - f(x) * g(y)`. -/
@[simp, grind =]
theorem dualExteriorTwoPairing_ιMulti (f g : Module.Dual R M) (x y : M) :
    dualExteriorTwoPairing (exteriorPower.ιMulti R 2 ![f, g])
        (exteriorPower.ιMulti R 2 ![x, y]) = g x * f y - f x * g y := by
  rw [dualExteriorTwoPairing_def, LinearMap.neg_apply, LinearMap.neg_apply,
    exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Canonical `R`-linear map `⋀[R]^2 (Module.Dual R M) →ₗ[R] altSubmodule R M` sending `ω` to the
alternating bilinear form `(x, y) ↦ ⟨ω, x ∧ y⟩`. -/
noncomputable def dualExteriorTwoToAlt :
    ⋀[R]^2 (Module.Dual R M) →ₗ[R] altSubmodule R M :=
  alternatingTwoEquivAlt.toLinearMap ∘ₗ
    (exteriorPower.alternatingMapLinearEquiv (R := R) (M := M) (N := R) (n := 2)).symm.toLinearMap
      ∘ₗ dualExteriorTwoPairing

/-- Canonical `R`-linear map `⋀[R]^2 (Module.Dual R M) →ₗ[R] BilinForm R M` sending a dual
`2`-form `ω` to `(x, y) ↦ dualExteriorTwoPairing ω (ιMulti R 2 ![x, y])`. -/
noncomputable def dualExteriorTwoToBilin :
    ⋀[R]^2 (Module.Dual R M) →ₗ[R] BilinForm R M :=
  (altSubmodule R M).subtype ∘ₗ dualExteriorTwoToAlt

/-- Coercing `dualExteriorTwoToAlt ω` to `BilinForm R M` gives `dualExteriorTwoToBilin ω`. -/
@[simp, grind =]
theorem coe_dualExteriorTwoToAlt (ω : ⋀[R]^2 (Module.Dual R M)) :
    (dualExteriorTwoToAlt ω : BilinForm R M) = dualExteriorTwoToBilin ω := by rfl

/-- Pointwise evaluation `dualExteriorTwoToBilin ω x y = ⟨ω, x ∧ y⟩`. -/
@[simp, grind =]
theorem dualExteriorTwoToBilin_apply (ω : ⋀[R]^2 (Module.Dual R M)) (x y : M) :
    dualExteriorTwoToBilin ω x y = dualExteriorTwoPairing ω (exteriorPower.ιMulti R 2 ![x, y]) := by
  rfl

/-- Every bilinear form in the image of `dualExteriorTwoToBilin` is alternating. -/
theorem isAlt_dualExteriorTwoToBilin (ω : ⋀[R]^2 (Module.Dual R M)) :
    (dualExteriorTwoToBilin ω).IsAlt :=
  mem_altSubmodule.mp (dualExteriorTwoToAlt ω).2

/-- On `f ∧ g`, `dualExteriorTwoToBilin` evaluates at `(x, y)` to `g(x) * f(y) - f(x) * g(y)`. -/
@[grind =]
theorem dualExteriorTwoToBilin_ιMulti (f g : Module.Dual R M) (x y : M) :
    dualExteriorTwoToBilin (exteriorPower.ιMulti R 2 ![f, g]) x y = g x * f y - f x * g y := by
  rw [dualExteriorTwoToBilin_apply, dualExteriorTwoPairing_ιMulti]

end CommRing

section FiniteFree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- When `M` is a finitely generated free `R`-module, `dualExteriorTwoToAlt` is bijective. -/
theorem bijective_dualExteriorTwoToAlt :
    Function.Bijective (dualExteriorTwoToAlt (R := R) (M := M)) := by
  have hneg : Function.Bijective (dualExteriorTwoPairing (R := R) (M := M)) := by
    have hbij := exteriorPower.bijective_pairingDual R M 2
    refine ⟨fun a b hab ↦ hbij.1 (neg_inj.mp hab), fun φ ↦ ?_⟩
    obtain ⟨ω, hω⟩ := hbij.2 (-φ)
    exact ⟨ω, by rw [dualExteriorTwoPairing_def, LinearMap.neg_apply, hω, neg_neg]⟩
  let eAlt := (exteriorPower.alternatingMapLinearEquiv (R := R) (M := M) (N := R) (n := 2)).symm
  exact alternatingTwoEquivAlt.bijective.comp (eAlt.bijective.comp hneg)

/-- Canonical `R`-linear isomorphism `⋀[R]^2 (Module.Dual R M) ≃ₗ[R] altSubmodule R M` for a
finitely generated free `R`-module `M`. -/
noncomputable def dualExteriorTwoAltEquiv :
    ⋀[R]^2 (Module.Dual R M) ≃ₗ[R] altSubmodule R M :=
  LinearEquiv.ofBijective dualExteriorTwoToAlt bijective_dualExteriorTwoToAlt

/-- Applying `dualExteriorTwoAltEquiv` evaluates `dualExteriorTwoToAlt`. -/
@[simp, grind =]
theorem dualExteriorTwoAltEquiv_apply (ω : ⋀[R]^2 (Module.Dual R M)) :
    dualExteriorTwoAltEquiv ω = dualExteriorTwoToAlt ω := by rfl

/-- The unique dual `2`-form `A^* ∈ ⋀[R]^2 (Module.Dual R M)` representing an alternating bilinear
form `A` on a finitely generated free `R`-module `M` via `A(x, y) = ⟨A^*, x ∧ y⟩`. -/
noncomputable def altDualTwoForm {A : BilinForm R M} (hA : A.IsAlt) :
    ⋀[R]^2 (Module.Dual R M) :=
  dualExteriorTwoAltEquiv.symm ⟨A, mem_altSubmodule.mpr hA⟩

/-- `dualExteriorTwoAltEquiv` sends `altDualTwoForm hA` back to `⟨A, hA⟩`. -/
@[grind =]
theorem dualExteriorTwoAltEquiv_altDualTwoForm {A : BilinForm R M} (hA : A.IsAlt) :
    dualExteriorTwoAltEquiv (altDualTwoForm hA) = ⟨A, mem_altSubmodule.mpr hA⟩ :=
  dualExteriorTwoAltEquiv.apply_symm_apply ⟨A, mem_altSubmodule.mpr hA⟩

/-- `dualExteriorTwoToBilin` recovers `A` from `altDualTwoForm hA`. -/
@[simp, grind =]
theorem dualExteriorTwoToBilin_altDualTwoForm {A : BilinForm R M} (hA : A.IsAlt) :
    dualExteriorTwoToBilin (altDualTwoForm hA) = A := by
  rw [← coe_dualExteriorTwoToAlt, ← dualExteriorTwoAltEquiv_apply,
    dualExteriorTwoAltEquiv_altDualTwoForm]

/-- `altDualTwoForm` is left-inverse to `dualExteriorTwoToBilin` on all `ω : ⋀[R]^2 (Dual R M)`. -/
@[simp, grind =]
theorem altDualTwoForm_dualExteriorTwoToBilin (ω : ⋀[R]^2 (Module.Dual R M)) :
    altDualTwoForm (isAlt_dualExteriorTwoToBilin ω) = ω :=
  dualExteriorTwoAltEquiv.symm_apply_apply ω

/-- `altDualTwoForm` commutes with negation of alternating bilinear forms. -/
@[simp]
theorem altDualTwoForm_neg {A : BilinForm R M} (hA : A.IsAlt) :
    altDualTwoForm hA.neg = -altDualTwoForm hA := by
  apply dualExteriorTwoAltEquiv.injective
  ext x y; simp [dualExteriorTwoAltEquiv_apply]

end FiniteFree

section FiniteDimensionalField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Finite-dimensional vector-space specialization of `⋀[K]^2 (Dual K V) ≃ₗ[K] altSubmodule K V`. -/
noncomputable abbrev dualExteriorTwoAltEquiv_field :
    ⋀[K]^2 (Module.Dual K V) ≃ₗ[K] altSubmodule K V :=
  dualExteriorTwoAltEquiv

/-- Bijectivity of `dualExteriorTwoToAlt` for a finite-dimensional vector space `V` over `K`. -/
theorem bijective_dualExteriorTwoToAlt_field :
    Function.Bijective (dualExteriorTwoToAlt (R := K) (M := V)) :=
  bijective_dualExteriorTwoToAlt

end FiniteDimensionalField

end LinearMap.BilinForm

/-! ### 2. Interior-product action of `⋀(M*)` on `Cl(M, Q)` (`\label{eq:ibfg}`) -/

namespace CliffordAlgebra

open _root_.LinearMap (BilinForm)
open _root_.CliffordAlgebra
open Papers.arxiv_2103_09767.LinearMap.BilinForm

section ExteriorDualAction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem exteriorPower_two_linearMap_ext {N P : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] {L₁ L₂ : ⋀[R]^2 N →ₗ[R] P}
    (h : ∀ f g : N, L₁ (exteriorPower.ιMulti R 2 ![f, g]) = L₂ (exteriorPower.ιMulti R 2 ![f, g])) :
    L₁ = L₂ := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ ?_)
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hm]
  exact h (m 0) (m 1)

/-- Square-zero multiplication identity `ī_f * ī_f = 0` in `Module.End R (CliffordAlgebra Q)`. -/
theorem contractLeft_mul_self (Q : QuadraticForm R M) (f : Module.Dual R M) :
    CliffordAlgebra.contractLeft (Q := Q) f * CliffordAlgebra.contractLeft (Q := Q) f = 0 := by
  rw [Module.End.mul_eq_comp, contractLeft_comp_self]

/-- Universal `R`-algebra homomorphism `ExteriorAlgebra R (Dual R M) →ₐ[R] End R (Cl Q)` extending
`f ↦ CliffordAlgebra.contractLeft f`, giving the interior-product action `u^* ↦ ī_{u^*}`. -/
def exteriorDualContract (Q : QuadraticForm R M) :
    ExteriorAlgebra R (Module.Dual R M) →ₐ[R] Module.End R (CliffordAlgebra Q) :=
  ExteriorAlgebra.lift R ⟨CliffordAlgebra.contractLeft (Q := Q), contractLeft_mul_self Q⟩

/-- Definitional unfolding of `CliffordAlgebra.exteriorDualContract`. -/
theorem exteriorDualContract_def (Q : QuadraticForm R M) :
    exteriorDualContract Q =
      ExteriorAlgebra.lift R ⟨CliffordAlgebra.contractLeft (Q := Q), contractLeft_mul_self Q⟩ := by
  rfl

/-- On generators `ExteriorAlgebra.ι R f`, `exteriorDualContract Q` gives `contractLeft f`. -/
@[simp, grind =]
theorem exteriorDualContract_ι (Q : QuadraticForm R M) (f : Module.Dual R M) :
    exteriorDualContract Q (ExteriorAlgebra.ι R f) = CliffordAlgebra.contractLeft f := by
  rw [exteriorDualContract_def]
  exact ExteriorAlgebra.lift_ι_apply R (CliffordAlgebra.contractLeft (Q := Q))
    (contractLeft_mul_self Q) f

/-- Uniqueness of `exteriorDualContract Q` among `R`-algebra homomorphisms extending
`CliffordAlgebra.contractLeft`. -/
theorem exteriorDualContract_unique (Q : QuadraticForm R M)
    {Φ : ExteriorAlgebra R (Module.Dual R M) →ₐ[R] Module.End R (CliffordAlgebra Q)}
    (hΦ : ∀ f : Module.Dual R M, Φ (ExteriorAlgebra.ι R f) = CliffordAlgebra.contractLeft f) :
    Φ = exteriorDualContract Q := by
  apply ExteriorAlgebra.hom_ext; ext f; simp [hΦ f]

/-- Multiplicativity on binary wedges `ī_{f ∧ g} = ī_f ∘ₗ ī_g` inside
`ExteriorAlgebra R (Module.Dual R M)`. -/
@[simp, grind =]
theorem exteriorDualContract_ι_mul_ι (Q : QuadraticForm R M) (f g : Module.Dual R M) :
    exteriorDualContract Q (ExteriorAlgebra.ι R f * ExteriorAlgebra.ι R g) =
      CliffordAlgebra.contractLeft f ∘ₗ CliffordAlgebra.contractLeft g := by
  rw [map_mul, exteriorDualContract_ι, exteriorDualContract_ι, Module.End.mul_eq_comp]

/-- Degree-`2` interior-product action `⋀[R]^2 (Module.Dual R M) →ₗ[R] Module.End R (Cl Q)`
obtained by restricting `exteriorDualContract Q` to `⋀[R]^2 (Module.Dual R M)`. -/
def exteriorTwoContract (Q : QuadraticForm R M) :
    ⋀[R]^2 (Module.Dual R M) →ₗ[R] Module.End R (CliffordAlgebra Q) :=
  (exteriorDualContract Q).toLinearMap ∘ₗ (⋀[R]^2 (Module.Dual R M)).subtype

/-- Definitional unfolding of `CliffordAlgebra.exteriorTwoContract`. -/
theorem exteriorTwoContract_def (Q : QuadraticForm R M) :
    exteriorTwoContract Q =
      (exteriorDualContract Q).toLinearMap ∘ₗ (⋀[R]^2 (Module.Dual R M)).subtype := by rfl

/-- Applying `exteriorTwoContract Q` to `ω` evaluates `exteriorDualContract Q ω.1`. -/
theorem exteriorTwoContract_apply (Q : QuadraticForm R M) (ω : ⋀[R]^2 (Module.Dual R M)) :
    exteriorTwoContract Q ω = exteriorDualContract Q ω.1 := by rfl

/-- On decomposable `2`-forms `f ∧ g`, `exteriorTwoContract Q` acts as `ī_f ∘ₗ ī_g`. -/
@[simp, grind =]
theorem exteriorTwoContract_ιMulti (Q : QuadraticForm R M) (f g : Module.Dual R M) :
    exteriorTwoContract Q (exteriorPower.ιMulti R 2 ![f, g]) =
      CliffordAlgebra.contractLeft f ∘ₗ CliffordAlgebra.contractLeft g := by
  rw [exteriorTwoContract_apply, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, map_mul, exteriorDualContract_ι, Module.End.mul_eq_comp]
  rfl

/-- `exteriorTwoContract Q ω` annihilates `1 : CliffordAlgebra Q`. -/
@[simp, grind =]
theorem exteriorTwoContract_one (Q : QuadraticForm R M) (ω : ⋀[R]^2 (Module.Dual R M)) :
    exteriorTwoContract Q ω 1 = 0 :=
  LinearMap.congr_fun (R := R) (M := ⋀[R]^2 (Module.Dual R M))
    (exteriorPower_two_linearMap_ext (L₁ := LinearMap.applyₗ 1 ∘ₗ exteriorTwoContract Q) (L₂ := 0)
      fun _ _ ↦ by simp) ω

/-- `exteriorTwoContract Q ω` annihilates embedded scalars `algebraMap R (CliffordAlgebra Q) r`. -/
@[simp, grind =]
theorem exteriorTwoContract_algebraMap (Q : QuadraticForm R M) (ω : ⋀[R]^2 (Module.Dual R M))
    (r : R) : exteriorTwoContract Q ω (algebraMap R (CliffordAlgebra Q) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, exteriorTwoContract_one, smul_zero]

/-- `exteriorTwoContract Q ω` annihilates every Clifford generator `CliffordAlgebra.ι Q x`. -/
@[simp, grind =]
theorem exteriorTwoContract_ι (Q : QuadraticForm R M) (ω : ⋀[R]^2 (Module.Dual R M)) (x : M) :
    exteriorTwoContract Q ω (CliffordAlgebra.ι Q x) = 0 :=
  LinearMap.congr_fun (R := R) (M := ⋀[R]^2 (Module.Dual R M))
    (exteriorPower_two_linearMap_ext
      (L₁ := LinearMap.applyₗ (CliffordAlgebra.ι Q x) ∘ₗ exteriorTwoContract Q) (L₂ := 0)
      fun _ _ ↦ by simp) ω

/-- Every degree-`2` dual contraction `exteriorTwoContract Q ω` commutes with `contractLeft f`. -/
theorem exteriorTwoContract_comp_contractLeft (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (f : Module.Dual R M) :
    exteriorTwoContract Q ω ∘ₗ CliffordAlgebra.contractLeft f =
      CliffordAlgebra.contractLeft f ∘ₗ exteriorTwoContract Q ω := by
  let L₁ := LinearMap.mulRight R (CliffordAlgebra.contractLeft (Q := Q) f) ∘ₗ exteriorTwoContract Q
  let L₂ := LinearMap.mulLeft R (CliffordAlgebra.contractLeft (Q := Q) f) ∘ₗ exteriorTwoContract Q
  have hext : L₁ = L₂ := exteriorPower_two_linearMap_ext fun g h ↦ by
    ext w
    simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      Module.End.mul_eq_comp, exteriorTwoContract_ιMulti]
    rw [CliffordAlgebra.contractLeft_comm h f w, map_neg,
      CliffordAlgebra.contractLeft_comm g f (CliffordAlgebra.contractLeft h w), neg_neg]
  exact LinearMap.congr_fun hext ω

/-- Pointwise commutation of `exteriorTwoContract Q ω` with `CliffordAlgebra.contractLeft f`. -/
theorem exteriorTwoContract_contractLeft (Q : QuadraticForm R M) (ω : ⋀[R]^2 (Module.Dual R M))
    (f : Module.Dual R M) (u : CliffordAlgebra Q) :
    exteriorTwoContract Q ω (CliffordAlgebra.contractLeft f u) =
      CliffordAlgebra.contractLeft f (exteriorTwoContract Q ω u) :=
  LinearMap.congr_fun (exteriorTwoContract_comp_contractLeft Q ω f) u

/-- Commutation of `exteriorTwoContract Q ω` with any bilinear contraction `contractBilin Q B y`. -/
theorem exteriorTwoContract_comp_contractBilin (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (B : BilinForm R M) (y : M) :
    exteriorTwoContract Q ω ∘ₗ contractBilin Q B y =
      contractBilin Q B y ∘ₗ exteriorTwoContract Q ω := by
  rw [contractBilin_apply]
  exact exteriorTwoContract_comp_contractLeft Q ω (B y)

end ExteriorDualAction

/-! ### 3. Action on left generator products and commutator (`\label{eq:prA}`, `\label{eq:cie}`) -/

section PropositionThreeEight

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For `A = dualExteriorTwoToBilin (f ∧ g)`, `contractBilin Q A x = g(x) • ī_f - f(x) • ī_g`. -/
theorem contractBilin_dualExteriorTwoToBilin_ιMulti (Q : QuadraticForm R M)
    (f g : Module.Dual R M) (x : M) :
    contractBilin Q (dualExteriorTwoToBilin (exteriorPower.ιMulti R 2 ![f, g])) x =
      g x • CliffordAlgebra.contractLeft f - f x • CliffordAlgebra.contractLeft g := by
  have hlin : dualExteriorTwoToBilin (exteriorPower.ιMulti R 2 ![f, g]) x = g x • f - f x • g := by
    ext y; simp [smul_eq_mul]
  rw [contractBilin_apply, hlin, map_sub, map_smul, map_smul]

/-- Operator commutator identity `ī_{ω} ∘ₗ ē_x - ē_x ∘ₗ ī_{ω} = ī_x^A` for
`A = dualExteriorTwoToBilin ω`. -/
theorem exteriorTwoContract_comp_lmulGen_sub (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (x : M) :
    exteriorTwoContract Q ω ∘ₗ lmulGen Q x - lmulGen Q x ∘ₗ exteriorTwoContract Q ω =
      contractBilin Q (dualExteriorTwoToBilin ω) x := by
  let L₁ := (LinearMap.mulRight R (lmulGen Q x) - LinearMap.mulLeft R (lmulGen Q x)) ∘ₗ
    exteriorTwoContract Q
  let L₂ := CliffordAlgebra.contractLeft (Q := Q) ∘ₗ LinearMap.applyₗ x ∘ₗ dualExteriorTwoToBilin
  have hext : L₁ = L₂ := exteriorPower_two_linearMap_ext fun f g ↦ by
    ext u
    simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, LinearMap.applyₗ_apply_apply, Module.End.mul_eq_comp,
      exteriorTwoContract_ιMulti, lmulGen_apply]
    rw [← contractBilin_apply, contractBilin_dualExteriorTwoToBilin_ιMulti,
      CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, CliffordAlgebra.contractLeft_ι_mul,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    abel
  simpa only [L₁, L₂, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.applyₗ_apply_apply, Module.End.mul_eq_comp,
    ← contractBilin_apply] using LinearMap.congr_fun hext ω

/-- Bracket commutator form `⁅exteriorTwoContract Q ω, lmulGen Q x⁆ = contractBilin Q A x` for
`A = dualExteriorTwoToBilin ω`. -/
theorem commutator_exteriorTwoContract_lmulGen (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (x : M) :
    ⁅exteriorTwoContract Q ω, lmulGen Q x⁆ = contractBilin Q (dualExteriorTwoToBilin ω) x := by
  rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact exteriorTwoContract_comp_lmulGen_sub Q ω x

/-- Action of a dual `2`-form `ω` on a left generator product:
`ī_{ω}(x * u) = x * ī_{ω}(u) + ī_x^A(u)` where `A = dualExteriorTwoToBilin ω`. -/
theorem exteriorTwoContract_ι_mul (Q : QuadraticForm R M) (ω : ⋀[R]^2 (Module.Dual R M))
    (x : M) (u : CliffordAlgebra Q) :
    exteriorTwoContract Q ω (CliffordAlgebra.ι Q x * u) =
      CliffordAlgebra.ι Q x * exteriorTwoContract Q ω u +
        contractBilin Q (dualExteriorTwoToBilin ω) x u := by
  have h := LinearMap.congr_fun (exteriorTwoContract_comp_lmulGen_sub Q ω x) u
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, lmulGen_apply] at h
  rw [← h]; abel

/-- Finite-free form of `ī_{A^*}(x * u) = x * ī_{A^*}(u) + ī_x^A(u)` via `altDualTwoForm hA`. -/
theorem exteriorTwoContract_altDualTwoForm_ι_mul [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) (x : M) (u : CliffordAlgebra Q) :
    exteriorTwoContract Q (altDualTwoForm hA) (CliffordAlgebra.ι Q x * u) =
      CliffordAlgebra.ι Q x * exteriorTwoContract Q (altDualTwoForm hA) u +
        contractBilin Q A x u := by
  rw [exteriorTwoContract_ι_mul, dualExteriorTwoToBilin_altDualTwoForm]

/-- Finite-free commutator form `⁅ī_{A^*}, ē_x⁆ = ī_x^A` via `altDualTwoForm hA`. -/
theorem commutator_exteriorTwoContract_altDualTwoForm_lmulGen [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) (x : M) :
    ⁅exteriorTwoContract Q (altDualTwoForm hA), lmulGen Q x⁆ = contractBilin Q A x := by
  rw [commutator_exteriorTwoContract_lmulGen, dualExteriorTwoToBilin_altDualTwoForm]

/-- Finite-dimensional vector-space form of `ī_{A^*}(x * u) = x * ī_{A^*}(u) + ī_x^A(u)` over an
arbitrary field `K`. -/
theorem exteriorTwoContract_altDualTwoForm_ι_mul_field {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (Q : QuadraticForm K V) {A : BilinForm K V} (hA : A.IsAlt)
    (x : V) (u : CliffordAlgebra Q) :
    exteriorTwoContract Q (altDualTwoForm hA) (CliffordAlgebra.ι Q x * u) =
      CliffordAlgebra.ι Q x * exteriorTwoContract Q (altDualTwoForm hA) u +
        contractBilin Q A x u :=
  exteriorTwoContract_altDualTwoForm_ι_mul Q hA x u

end PropositionThreeEight

end CliffordAlgebra

/-! ### 3b. Even exterior unit conjugation and contraction degree mismatch (`\label{n:wick}`) -/

namespace ExteriorAlgebra

open _root_.LinearMap (BilinForm)
open _root_.ExteriorAlgebra

section WickCritique

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Conjugating any multivector `z : ExteriorAlgebra R M` by an invertible even element
`φ : (ExteriorAlgebra R M)ˣ` (`(φ : ExteriorAlgebra R M) ∈ CliffordAlgebra.evenOdd 0 0`) yields
`φ⁻¹ ∧ z ∧ φ = z`, since `CliffordAlgebra.evenOdd 0 0` lies in the center of `ExteriorAlgebra R M`.
-/
theorem units_inv_mul_mul_of_mem_evenOdd_zero (φ : (ExteriorAlgebra R M)ˣ)
    (hφ : (φ : ExteriorAlgebra R M) ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0)
    (z : ExteriorAlgebra R M) :
    (↑φ⁻¹ : ExteriorAlgebra R M) * z * ↑φ = z := by
  rw [mul_assoc, (_root_.ExteriorAlgebra.commute_of_mem_evenOdd_zero hφ z).symm.eq, ← mul_assoc,
    Units.inv_mul, one_mul]

/-- Contracting a `2`-vector `B ∈ ⋀[R]^2 M` with `x` via `g : BilinForm R M` produces a `1`-vector
`x ⌟_g B ∈ ⋀[R]^1 M`. -/
theorem contractBilin_zero_mem_exteriorPower_one (g : BilinForm R M) (x : M)
    {B : ExteriorAlgebra R M} (hB : B ∈ ⋀[R]^2 M) :
    CliffordAlgebra.contractBilin (0 : QuadraticForm R M) g x B ∈ ⋀[R]^1 M := by
  have hη : ExteriorAlgebra.ι R (g x) ∈ ⋀[R]^1 (Module.Dual R M) := by
    change _ ∈ LinearMap.range _ ^ 1; rw [pow_one]; exact LinearMap.mem_range_self _ _
  have hmem := _root_.ExteriorAlgebra.contractLeftAlgHom_mem_exteriorPower (a := 1) (b := 1) hη hB
  rwa [_root_.ExteriorAlgebra.contractLeftAlgHom_ι_apply,
    ← CliffordAlgebra.contractBilin_apply_apply] at hmem

/-- Left wedge multiplication `z ↦ (x ⌟_g B) ∧ z` for `B ∈ ⋀[R]^2 M` is homogeneous of degree `+1`,
mapping `⋀[R]^p M` into `⋀[R]^(p + 1) M`. -/
theorem mul_contractBilin_zero_mem_exteriorPower_succ (g : BilinForm R M) (x : M)
    {B : ExteriorAlgebra R M} (hB : B ∈ ⋀[R]^2 M) {p : ℕ} {z : ExteriorAlgebra R M}
    (hz : z ∈ ⋀[R]^p M) :
    CliffordAlgebra.contractBilin (0 : QuadraticForm R M) g x B * z ∈ ⋀[R]^(p + 1) M := by
  have h1 := contractBilin_zero_mem_exteriorPower_one g x hB
  simpa only [Nat.add_comm 1 p] using SetLike.mul_mem_graded h1 hz

/-- By contrast, genuine bilinear interior contraction `ī_x^A` on `ExteriorAlgebra R M` is
homogeneous of degree `-1`, mapping `⋀[R]^(p + 1) M` into `⋀[R]^p M`. -/
theorem contractBilin_zero_mem_exteriorPower_pred (A : BilinForm R M) (x : M) {p : ℕ}
    {z : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^(p + 1) M) :
    CliffordAlgebra.contractBilin (0 : QuadraticForm R M) A x z ∈ ⋀[R]^p M := by
  have hη : ExteriorAlgebra.ι R (A x) ∈ ⋀[R]^1 (Module.Dual R M) := by
    change _ ∈ LinearMap.range _ ^ 1; rw [pow_one]; exact LinearMap.mem_range_self _ _
  have hz' : z ∈ ⋀[R]^(1 + p) M := by simpa only [Nat.add_comm p 1] using hz
  have hmem := _root_.ExteriorAlgebra.contractLeftAlgHom_mem_exteriorPower (a := 1) (b := p) hη hz'
  rwa [_root_.ExteriorAlgebra.contractLeftAlgHom_ι_apply,
    ← CliffordAlgebra.contractBilin_apply_apply] at hmem

/-- Whenever `x ⌟_g B ≠ 0`, the degree-`+1` operator `z ↦ (x ⌟_g B) ∧ z` cannot equal the
degree-`-1` contraction operator `ī_x^A` for any bilinear form `A`. -/
theorem mulLeft_contractBilin_zero_ne_contractBilin (g A : BilinForm R M) (x : M)
    (B : ExteriorAlgebra R M)
    (hBne : CliffordAlgebra.contractBilin (0 : QuadraticForm R M) g x B ≠ 0) :
    LinearMap.mulLeft R (CliffordAlgebra.contractBilin (0 : QuadraticForm R M) g x B) ≠
      CliffordAlgebra.contractBilin (0 : QuadraticForm R M) A x := by
  intro heq
  have h1 := LinearMap.congr_fun heq 1
  rw [LinearMap.mulLeft_apply, mul_one,
    CliffordAlgebra.contractBilin_apply_apply (0 : QuadraticForm R M) A x 1,
    _root_.CliffordAlgebra.contractLeft_one] at h1
  exact hBne h1

end WickCritique

end ExteriorAlgebra

namespace CliffordAlgebra

open _root_.LinearMap (BilinForm)
open _root_.CliffordAlgebra
open Papers.arxiv_2103_09767.LinearMap.BilinForm

/-! ### 4. Nilpotence and exponential gauge formula (`\label{eq:blexp}`–`\label{eq:xAv}`) -/

section NilpotenceAndExponential

section ArbitraryCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Vanishing double commutator `⁅ī_{ω}, ī_x^B⁆ = 0` showing that the adjoint series of
`exteriorTwoContract Q ω` on `lmulGen Q x` terminates at first order. -/
theorem commutator_exteriorTwoContract_contractBilin_eq_zero (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (B : BilinForm R M) (x : M) :
    ⁅exteriorTwoContract Q ω, contractBilin Q B x⁆ = 0 := by
  rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    exteriorTwoContract_comp_contractBilin, sub_self]

/-- Iterated power-commutator identity for `exteriorTwoContract Q ω`:
`(ī_{ω} ^ (k + 1))(x * u) = x * (ī_{ω} ^ (k + 1))(u) + (k + 1) • ī_x^A((ī_{ω} ^ k)(u))`. -/
theorem pow_succ_exteriorTwoContract_ι_mul (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (k : ℕ) (x : M) (u : CliffordAlgebra Q) :
    (exteriorTwoContract Q ω ^ (k + 1)) (CliffordAlgebra.ι Q x * u) =
      CliffordAlgebra.ι Q x * (exteriorTwoContract Q ω ^ (k + 1)) u +
        (k + 1) • contractBilin Q (dualExteriorTwoToBilin ω) x
          ((exteriorTwoContract Q ω ^ k) u) := by
  induction k with
  | zero => simpa using exteriorTwoContract_ι_mul Q ω x u
  | succ k ih =>
    have hpow : ∀ (m : ℕ) (w : CliffordAlgebra Q),
        (exteriorTwoContract Q ω ^ (m + 1)) w =
          exteriorTwoContract Q ω ((exteriorTwoContract Q ω ^ m) w) := fun m w ↦ by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hpow (k + 1), ih, map_add, map_nsmul, exteriorTwoContract_ι_mul, contractBilin_apply,
      exteriorTwoContract_contractLeft, ← contractBilin_apply, ← hpow k, ← hpow (k + 1)]
    simp only [add_nsmul, one_nsmul]; abel

private theorem exteriorTwoContract_mem_filtration (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) {k : ℕ} {u : CliffordAlgebra Q}
    (hu : u ∈ CliffordAlgebra.filtration Q (k + 2)) :
    exteriorTwoContract Q ω u ∈ CliffordAlgebra.filtration Q k := by
  let S := (CliffordAlgebra.filtration Q k).comap
    (LinearMap.applyₗ (R := R) u ∘ₗ exteriorTwoContract Q)
  have hspan : (⊤ : Submodule R (⋀[R]^2 (Module.Dual R M))) ≤ S := by
    rw [← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
      hm, exteriorTwoContract_ιMulti, LinearMap.comp_apply]
    exact CliffordAlgebra.contractLeft_mem_filtration_succ Q (m 0)
      (CliffordAlgebra.contractLeft_mem_filtration_succ Q (m 1) hu)
  exact hspan Submodule.mem_top

private theorem pow_succ_exteriorTwoContract_eq_zero_of_mem_filtration (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) :
    ∀ (n : ℕ) {u : CliffordAlgebra Q},
      u ∈ CliffordAlgebra.filtration Q (2 * n + 1) → (exteriorTwoContract Q ω ^ (n + 1)) u = 0
  | 0, u, hu => by
    have hle : CliffordAlgebra.filtration Q 1 ≤ LinearMap.ker (exteriorTwoContract Q ω) := by
      rw [CliffordAlgebra.filtration_le_iff]
      intro l hl
      match l with
      | [] => simp
      | [x] => simp
      | _ :: _ :: _ => simp at hl
    simpa using hle hu
  | n + 1, u, hu => by
    have hu' := exteriorTwoContract_mem_filtration Q ω (k := 2 * n + 1)
      (by simpa [Nat.mul_add] using hu)
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
    exact pow_succ_exteriorTwoContract_eq_zero_of_mem_filtration Q ω n hu'

/-- Local nilpotence of `exteriorTwoContract Q ω` over every commutative ring `R` and `R`-module
`M`: for every `u : CliffordAlgebra Q`, some power `(exteriorTwoContract Q ω ^ n)` kills `u`. -/
theorem exists_pow_exteriorTwoContract_apply_eq_zero (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (u : CliffordAlgebra Q) :
    ∃ n : ℕ, (exteriorTwoContract Q ω ^ n) u = 0 := by
  have hfilt : ∃ p : ℕ, u ∈ CliffordAlgebra.filtration Q p := by
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r => exact ⟨0, CliffordAlgebra.algebraMap_mem_filtration Q r 0⟩
    | add a b iha ihb =>
      obtain ⟨pa, ha⟩ := iha; obtain ⟨pb, hb⟩ := ihb
      exact ⟨max pa pb, Submodule.add_mem _
        (CliffordAlgebra.filtration_mono Q (le_max_left _ _) ha)
        (CliffordAlgebra.filtration_mono Q (le_max_right _ _) hb)⟩
    | ι_mul a x iha =>
      obtain ⟨pa, ha⟩ := iha
      exact ⟨1 + pa, CliffordAlgebra.mul_mem_filtration Q
        (CliffordAlgebra.ι_mem_filtration_one Q x) ha⟩
  obtain ⟨p, hp⟩ := hfilt
  exact ⟨p + 1, pow_succ_exteriorTwoContract_eq_zero_of_mem_filtration Q ω p
    (CliffordAlgebra.filtration_mono Q (by omega) hp)⟩

/-- Global nilpotence of `exteriorTwoContract Q ω` on any finitely generated free `R`-module `M`. -/
theorem isNilpotent_exteriorTwoContract [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (ω : ⋀[R]^2 (Module.Dual R M)) :
    IsNilpotent (exteriorTwoContract Q ω) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (CliffordAlgebra Q) := Module.subsingleton R _
    exact ⟨1, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  · classical
    let b := Module.Free.chooseBasis R M
    have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
    let _ : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
    let m := Fintype.card (Module.Free.ChooseBasisIndex R M)
    have hm := CliffordAlgebra.filtration_eq_top_of_basis Q (b.reindex (Fintype.equivFin _))
    refine ⟨m / 2 + 1, LinearMap.ext fun u ↦ ?_⟩
    exact pow_succ_exteriorTwoContract_eq_zero_of_mem_filtration Q ω (m / 2)
      (CliffordAlgebra.filtration_mono Q (by omega) (hm ▸ Submodule.mem_top))

end ArbitraryCommRing

/-! #### Characteristic-zero locally nilpotent and nilpotent exponentials -/

section RatAlgebra

/-- Scoped `ℚ`-module structure on `CliffordAlgebra Q` induced by `[Algebra ℚ R]`. -/
scoped instance instModuleRatOfAlgebra {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) :
    Module ℚ (CliffordAlgebra Q) :=
  Module.compHom (CliffordAlgebra Q) (algebraMap ℚ R)

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- The locally nilpotent exponential `exp(ī_{ω})` fixes `1 : CliffordAlgebra Q`. -/
@[simp, grind =]
theorem locallyNilpotentExp_exteriorTwoContract_one (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) :
    Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
      (exists_pow_exteriorTwoContract_apply_eq_zero Q ω) 1 = 1 := by
  have hk : (exteriorTwoContract Q ω ^ 1) (1 : CliffordAlgebra Q) = 0 := by simp
  rw [Module.End.locallyNilpotentExp_apply_eq_sum _ _ hk]; simp

/-- Action of `exp(ī_{ω})` on a left generator product `x * u`:
`exp(ī_{ω})(x * u) = x * exp(ī_{ω})(u) + ī_x^A(exp(ī_{ω})(u))` for
`A = dualExteriorTwoToBilin ω`. -/
theorem locallyNilpotentExp_exteriorTwoContract_ι_mul (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (x : M) (u : CliffordAlgebra Q) :
    Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
        (exists_pow_exteriorTwoContract_apply_eq_zero Q ω) (CliffordAlgebra.ι Q x * u) =
      CliffordAlgebra.ι Q x *
          Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
            (exists_pow_exteriorTwoContract_apply_eq_zero Q ω) u +
        contractBilin Q (dualExteriorTwoToBilin ω) x
          (Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
            (exists_pow_exteriorTwoContract_apply_eq_zero Q ω) u) := by
  set D := exteriorTwoContract Q ω
  set C := contractBilin Q (dualExteriorTwoToBilin ω) x
  set E := Module.End.locallyNilpotentExp D (exists_pow_exteriorTwoContract_apply_eq_zero Q ω)
  obtain ⟨N, hN⟩ := exists_pow_exteriorTwoContract_apply_eq_zero Q ω u
  have hN1 : (D ^ (N + 1)) u = 0 := by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, hN, map_zero]
  have hNxu : (D ^ (N + 1)) (CliffordAlgebra.ι Q x * u) = 0 := by
    rw [pow_succ_exteriorTwoContract_ι_mul, hN1, hN, mul_zero, map_zero, smul_zero, add_zero]
  have hCE : C (E u) = C (∑ i ∈ Finset.range N, (i.factorial : ℚ)⁻¹ • (D ^ i) u) :=
    congrArg C (Module.End.locallyNilpotentExp_apply_eq_sum _ _ hN)
  have hE1 : E u = ∑ i ∈ Finset.range (N + 1), (i.factorial : ℚ)⁻¹ • (D ^ i) u :=
    Module.End.locallyNilpotentExp_apply_eq_sum _ _ hN1
  have hExu : E (CliffordAlgebra.ι Q x * u) =
      ∑ i ∈ Finset.range (N + 1), (i.factorial : ℚ)⁻¹ • (D ^ i) (CliffordAlgebra.ι Q x * u) :=
    Module.End.locallyNilpotentExp_apply_eq_sum _ _ hNxu
  rw [hExu, hCE, hE1, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_apply_eq_self, one_smul]
  have hsplit :
      (∑ k ∈ Finset.range N,
        ((k + 1).factorial : ℚ)⁻¹ • (D ^ (k + 1)) (CliffordAlgebra.ι Q x * u)) =
      (∑ k ∈ Finset.range N,
        ((k + 1).factorial : ℚ)⁻¹ • (CliffordAlgebra.ι Q x * (D ^ (k + 1)) u)) +
      ∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • C ((D ^ k) u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ_exteriorTwoContract_ι_mul, smul_add]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ (k + 1), smul_smul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hk0 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hfac : (((k : ℚ) + 1) * (k.factorial : ℚ))⁻¹ * ((k : ℚ) + 1) = (k.factorial : ℚ)⁻¹ := by
      field_simp
    rw [hfac]
  rw [hsplit, mul_add, Finset.mul_sum, map_sum]
  have hmul :
      (∑ k ∈ Finset.range N,
        ((k + 1).factorial : ℚ)⁻¹ • (CliffordAlgebra.ι Q x * (D ^ (k + 1)) u)) =
      ∑ k ∈ Finset.range N,
        CliffordAlgebra.ι Q x * (((k + 1).factorial : ℚ)⁻¹ • (D ^ (k + 1)) u) :=
    Finset.sum_congr rfl fun k _ ↦ (mul_smul_comm _ _ _).symm
  have hC :
      (∑ k ∈ Finset.range N, C ((k.factorial : ℚ)⁻¹ • (D ^ k) u)) =
      ∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • C ((D ^ k) u) :=
    Finset.sum_congr rfl fun k _ ↦ map_rat_smul C _ _
  rw [hmul, hC]; abel

/-- Conjugation formula `exp(ī_{ω}) ∘ₗ ē_x ∘ₗ exp(-ī_{ω}) = ē_x + ī_x^A` on `Cl(M, Q)`. -/
theorem locallyNilpotentExp_exteriorTwoContract_conj_lmulGen (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (x : M) :
    (Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
        (exists_pow_exteriorTwoContract_apply_eq_zero Q ω)).toLinearMap ∘ₗ
      lmulGen Q x ∘ₗ
      (Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
        (exists_pow_exteriorTwoContract_apply_eq_zero Q ω)).symm.toLinearMap =
      lmulGen Q x + contractBilin Q (dualExteriorTwoToBilin ω) x := by
  ext v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lmulGen_apply, LinearMap.add_apply]
  rw [locallyNilpotentExp_exteriorTwoContract_ι_mul, LinearEquiv.apply_symm_apply]

/-- Exponential gauge identity `exp(ī_{ω}) = λ̄_A` equating `locallyNilpotentExp (ī_{ω})` with
Bourbaki's vertical gauge automorphism `bourbakiAltEquiv Q` for `A = dualExteriorTwoToBilin ω`. -/
theorem locallyNilpotentExp_exteriorTwoContract_eq_bourbakiAltEquiv (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) :
    Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
      (exists_pow_exteriorTwoContract_apply_eq_zero Q ω) =
      bourbakiAltEquiv Q (isAlt_dualExteriorTwoToBilin ω) := by
  apply LinearEquiv.toLinearMap_inj.mp
  rw [bourbakiAltEquiv_def, bourbakiEquiv_toLinearMap]
  refine bourbakiMap_unique (bourbakiAltMap.alt_proof Q (isAlt_dualExteriorTwoToBilin ω))
    (locallyNilpotentExp_exteriorTwoContract_one Q ω) fun x w ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, locallyNilpotentExp_exteriorTwoContract_ι_mul, add_comm]

/-- Pointwise evaluation `locallyNilpotentExp (ī_{ω}) _ u = bourbakiAltMap Q _ u`. -/
theorem locallyNilpotentExp_exteriorTwoContract_apply (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (u : CliffordAlgebra Q) :
    Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
        (exists_pow_exteriorTwoContract_apply_eq_zero Q ω) u =
      bourbakiAltMap Q (isAlt_dualExteriorTwoToBilin ω) u := by
  rw [locallyNilpotentExp_exteriorTwoContract_eq_bourbakiAltEquiv, bourbakiAltEquiv_apply]

/-- Deformed generator-product formula `λ̄_A(x * λ̄_{-A}(v)) = exp(ī_{ω})(x * exp(-ī_{ω})(v))`
for `A = dualExteriorTwoToBilin ω`. -/
theorem bourbakiAltEquiv_ι_mul_symm_eq_locallyNilpotentExp (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) (x : M) (v : CliffordAlgebra Q) :
    bourbakiAltEquiv Q (isAlt_dualExteriorTwoToBilin ω)
        (CliffordAlgebra.ι Q x *
          (bourbakiAltEquiv Q (isAlt_dualExteriorTwoToBilin ω)).symm v) =
      Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
        (exists_pow_exteriorTwoContract_apply_eq_zero Q ω)
        (CliffordAlgebra.ι Q x *
          (Module.End.locallyNilpotentExp (exteriorTwoContract Q ω)
            (exists_pow_exteriorTwoContract_apply_eq_zero Q ω)).symm v) := by
  rw [locallyNilpotentExp_exteriorTwoContract_eq_bourbakiAltEquiv]

section FiniteFreeRat

variable [Module.Free R M] [Module.Finite R M]

/-- On a finitely generated free `R`-module over a `ℚ`-algebra `R`, `IsNilpotent.exp (ī_{ω})`
equals `bourbakiAltMap Q (isAlt_dualExteriorTwoToBilin ω)`. -/
theorem exp_exteriorTwoContract_eq_bourbakiAltMap (Q : QuadraticForm R M)
    (ω : ⋀[R]^2 (Module.Dual R M)) :
    IsNilpotent.exp (exteriorTwoContract Q ω) =
      bourbakiAltMap Q (isAlt_dualExteriorTwoToBilin ω) := by
  refine (Module.End.locallyNilpotentExp_eq_exp (exteriorTwoContract Q ω)
    (isNilpotent_exteriorTwoContract Q ω)).symm.trans ?_
  ext u; exact locallyNilpotentExp_exteriorTwoContract_apply Q ω u

/-- Operator identity `IsNilpotent.exp (ī_{A^*}) = bourbakiAltMap Q hA` on a finitely generated
free `R`-module over a `ℚ`-algebra `R`. -/
theorem exp_exteriorTwoContract_altDualTwoForm (Q : QuadraticForm R M)
    {A : BilinForm R M} (hA : A.IsAlt) :
    IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA)) = bourbakiAltMap Q hA := by
  ext u; rw [exp_exteriorTwoContract_eq_bourbakiAltMap]; simp [bourbakiAltMap_def]

/-- Pointwise identity `IsNilpotent.exp (ī_{A^*}) u = bourbakiAltMap Q hA u` on a finitely
generated free `R`-module over a `ℚ`-algebra `R`. -/
theorem exp_exteriorTwoContract_altDualTwoForm_apply (Q : QuadraticForm R M)
    {A : BilinForm R M} (hA : A.IsAlt) (u : CliffordAlgebra Q) :
    IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA)) u = bourbakiAltMap Q hA u := by
  rw [exp_exteriorTwoContract_altDualTwoForm]

/-- Equivalence identity `locallyNilpotentExp (ī_{A^*}) = bourbakiAltEquiv Q hA` on a finitely
generated free `R`-module over a `ℚ`-algebra `R`. -/
theorem locallyNilpotentExp_exteriorTwoContract_altDualTwoForm (Q : QuadraticForm R M)
    {A : BilinForm R M} (hA : A.IsAlt) :
    Module.End.locallyNilpotentExp (exteriorTwoContract Q (altDualTwoForm hA))
      (exists_pow_exteriorTwoContract_apply_eq_zero Q (altDualTwoForm hA)) =
      bourbakiAltEquiv Q hA := by
  ext u; rw [locallyNilpotentExp_exteriorTwoContract_apply]; simp [bourbakiAltMap_def]

end FiniteFreeRat

end RatAlgebra

/-! #### Characteristic-zero finite-dimensional vector-space specialization and non-vacuity -/

section CharZeroField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Over a field `K` of characteristic zero and finite-dimensional vector space `V`, for every
alternating bilinear form `A` and `u : CliffordAlgebra Q`, `exp(ī_{A^*})(u) = λ̄_A(u)`. -/
theorem exp_exteriorTwoContract_altDualTwoForm_apply_field (Q : QuadraticForm K V)
    {A : BilinForm K V} (hA : A.IsAlt) (u : CliffordAlgebra Q) :
    IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA)) u = bourbakiAltMap Q hA u :=
  exp_exteriorTwoContract_altDualTwoForm_apply Q hA u

/-- Equivalence equality `locallyNilpotentExp (ī_{A^*}) = bourbakiAltEquiv Q hA` over a
characteristic-zero field `K` and finite-dimensional vector space `V`. -/
theorem locallyNilpotentExp_exteriorTwoContract_altDualTwoForm_field (Q : QuadraticForm K V)
    {A : BilinForm K V} (hA : A.IsAlt) :
    Module.End.locallyNilpotentExp (exteriorTwoContract Q (altDualTwoForm hA))
      (exists_pow_exteriorTwoContract_apply_eq_zero Q (altDualTwoForm hA)) =
      bourbakiAltEquiv Q hA :=
  locallyNilpotentExp_exteriorTwoContract_altDualTwoForm Q hA

/-- Deformed generator-product formula `λ̄_A(x * λ̄_{-A}(v)) = exp(ī_{A^*})(x * exp(-ī_{A^*})(v))`
and its evaluation `x * v + ī_x^A(v)` over a characteristic-zero field `K`. -/
theorem bourbakiAltMap_ι_mul_symm_eq_exp_field (Q : QuadraticForm K V)
    {A : BilinForm K V} (hA : A.IsAlt) (x : V) (v : CliffordAlgebra Q) :
    bourbakiAltMap Q hA (CliffordAlgebra.ι Q x * (bourbakiAltEquiv Q hA).symm v) =
      IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA))
        (CliffordAlgebra.ι Q x *
          IsNilpotent.exp (-exteriorTwoContract Q (altDualTwoForm hA)) v) ∧
      IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA))
        (CliffordAlgebra.ι Q x *
          IsNilpotent.exp (-exteriorTwoContract Q (altDualTwoForm hA)) v) =
        CliffordAlgebra.ι Q x * v + contractBilin Q A x v := by
  have hneg : -exteriorTwoContract Q (altDualTwoForm hA) =
      exteriorTwoContract Q (altDualTwoForm hA.neg) := by rw [altDualTwoForm_neg, map_neg]
  have hexp :
      IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA))
        (CliffordAlgebra.ι Q x *
          IsNilpotent.exp (-exteriorTwoContract Q (altDualTwoForm hA)) v) =
      bourbakiAltMap Q hA (CliffordAlgebra.ι Q x * (bourbakiAltEquiv Q hA).symm v) := by
    rw [hneg, exp_exteriorTwoContract_altDualTwoForm_apply,
      exp_exteriorTwoContract_altDualTwoForm_apply, bourbakiAltEquiv_symm, bourbakiAltEquiv_apply]
  refine ⟨hexp.symm, ?_⟩
  rw [hexp, bourbakiAltMap_ι_mul, ← bourbakiAltEquiv_apply, LinearEquiv.apply_symm_apply, add_comm]

end CharZeroField

/-- Concrete non-vacuity verification on `4`-dimensional Minkowski space `(Fin 4 → ℝ, Q)` with
nonzero Lorentzian quadratic form `Q` and nonzero alternating bilinear form `A(x, y) = x₀y₁ - x₁y₀`,
confirming `exp(ī_{A^*})(e₀ * e₁) = e₀ * e₁ + A(e₀, e₁) · 1 ≠ e₀ * e₁`. -/
theorem finFourReal_exp_exteriorTwoContract_nonvacuous :
    ∃ (Q : QuadraticForm ℝ (Fin 4 → ℝ)) (A : BilinForm ℝ (Fin 4 → ℝ)) (hA : A.IsAlt)
      (e₀ e₁ : Fin 4 → ℝ),
      Q ≠ 0 ∧ A ≠ 0 ∧
      IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA))
          (CliffordAlgebra.ι Q e₀ * CliffordAlgebra.ι Q e₁) =
        CliffordAlgebra.ι Q e₀ * CliffordAlgebra.ι Q e₁ +
          algebraMap ℝ (CliffordAlgebra Q) (A e₀ e₁) ∧
      IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA))
          (CliffordAlgebra.ι Q e₀ * CliffordAlgebra.ι Q e₁) ≠
        CliffordAlgebra.ι Q e₀ * CliffordAlgebra.ι Q e₁ := by
  let p : Fin 4 → Module.Dual ℝ (Fin 4 → ℝ) := fun i ↦ LinearMap.proj i
  let Q : QuadraticForm ℝ (Fin 4 → ℝ) :=
    QuadraticMap.sq.comp (p 0) - QuadraticMap.sq.comp (p 1) -
      QuadraticMap.sq.comp (p 2) - QuadraticMap.sq.comp (p 3)
  let ω₀ : ⋀[ℝ]^2 (Module.Dual ℝ (Fin 4 → ℝ)) := exteriorPower.ιMulti ℝ 2 ![p 1, p 0]
  let A : BilinForm ℝ (Fin 4 → ℝ) := dualExteriorTwoToBilin ω₀
  have hA : A.IsAlt := isAlt_dualExteriorTwoToBilin ω₀
  let e₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
  let e₁ : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hQ0 : Q e₀ = 1 := by simp [Q, p, e₀]
  have hA01 : A e₀ e₁ = 1 := by simp [A, ω₀, p, e₀, e₁]
  have hQne : Q ≠ 0 := fun h ↦ one_ne_zero (hQ0 ▸ DFunLike.congr_fun h e₀)
  have hAne : A ≠ 0 := fun h ↦ one_ne_zero (hA01.symm.trans (by simp [h]))
  have heval :
      IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA))
          (CliffordAlgebra.ι Q e₀ * CliffordAlgebra.ι Q e₁) =
        CliffordAlgebra.ι Q e₀ * CliffordAlgebra.ι Q e₁ +
          algebraMap ℝ (CliffordAlgebra Q) (A e₀ e₁) := by
    rw [exp_exteriorTwoContract_altDualTwoForm_apply, bourbakiAltMap_def, bourbakiMap_ι_mul_ι,
      add_comm]
  refine ⟨Q, A, hA, e₀, e₁, hQne, hAne, heval, fun heq ↦ ?_⟩
  have halg : algebraMap ℝ (CliffordAlgebra Q) (A e₀ e₁) = 0 := add_eq_left.mp (heval ▸ heq)
  rw [hA01, map_one] at halg
  exact one_ne_zero ((CliffordAlgebra.algebraMap_injective_of_free Q)
    (halg.trans (map_zero _).symm))

end NilpotenceAndExponential

end CliffordAlgebra

end Papers.arxiv_2103_09767
