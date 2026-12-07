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

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Papers.arxiv_2103_09767.BourbakiDividedPowers
public import Papers.arxiv_2103_09767.QuadraticClifford

import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Quotient Contractions, Exterior Contraction Lifts, and Bourbaki's Isomorphism on Clifford Algebras

This module formalizes Sections 3.1 and 3.2 of Arkadiusz Jadczyk, *On the bundle of Clifford
algebras over the space of quadratic forms* (`arXiv:2103.09767v4`,
`main.tex`, lines 560–683), under standard Lean axioms:

1. **Quotient anti-derivations, generator injectivity, and exterior contractions (Section 3.1)**:
   stability of the defining two-sided ideal `CliffordAlgebra.relIdeal Q` under left tensor
   contractions `TensorAlgebra.contractLeft f`, quotient intertwining
   `π_Q ∘ i_f = ī_f ∘ π_Q` with `CliffordAlgebra.contractLeft f`, Jadczyk's dual-functional proof
   of generator injectivity `CliffordAlgebra.ι_injective_of_field` over arbitrary fields, left
   generator multiplication `CliffordAlgebra.lmulGen`, its Clifford square and polarization
   anticommutator, canonical anticommutation `ī_f ∘ ē_x + ē_x ∘ ī_f = f(x) • id`, alternating
   deletion sums for `CliffordAlgebra.contractLeft` on generator products, bilinear contractions
   `CliffordAlgebra.contractBilin`, and the universal algebra homomorphism
   `CliffordAlgebra.exteriorContractBilin`
   (`ExteriorAlgebra R M →ₐ[R] Module.End R (CliffordAlgebra Q)`)
   together with its exterior-algebra specialization `ExteriorAlgebra.exteriorContractBilin`.
2. **Bourbaki's quotient map `λ̄_F` and linear equivalence (Section 3.2)**:
   transport of defining ideals `λ_F(I(Q')) = I(Q)` whenever `Q' = Q + F.toQuadraticMap`,
   quotient intertwining `π_Q ∘ λ_F = λ̄_F ∘ π_{Q'}` between `TensorAlgebra.bourbakiMap` and
   `CliffordAlgebra.bourbakiMap` (bridging Jadczyk's `+`-sign convention with Mathlib's
   `CliffordAlgebra.changeForm` for `-F`), recursive generator-product characterization and
   uniqueness, commutation with `contractLeft`, `involute`, `reverse` (for symmetric `F`), and
   `ℤ/2ℤ`-parity submodules `CliffordAlgebra.evenOdd`, explicit `k`-pairing permutation sum
   expansion via `CliffordAlgebra.omitPairedProd`, additive composition `λ̄_F ∘ λ̄_G = λ̄_{F + G}`,
   invertibility `(λ̄_F)⁻¹ = λ̄_{-F}`, cast-free shift and alternating specializations
   (`bourbakiShiftMap`, `bourbakiShiftEquiv`, `bourbakiAltMap`, `bourbakiAltEquiv`), and
   preservation of ordered generator products when `F(x_i, x_j) = 0` for `i < j`.

## Main declarations

- **Section 3.1**: `TensorAlgebra.toClifford_tprod`, `TensorAlgebra.toClifford_contractLeft`,
  `TensorAlgebra.toClifford_comp_contractLeft`,
  `CliffordAlgebra.contractLeft_ι_mul_ι_sub_algebraMap`,
  `CliffordAlgebra.contractLeft_mem_relIdeal`, `CliffordAlgebra.map_contractLeft_relIdeal_le`,
  `CliffordAlgebra.image_contractLeft_relIdeal_subset`, `CliffordAlgebra.ι_injective_of_field`,
  `CliffordAlgebra.toClifford_comp_ι_injective_of_field`, `CliffordAlgebra.lmulGen`,
  `CliffordAlgebra.lmulGen_def`, `CliffordAlgebra.lmulGen_apply`, `CliffordAlgebra.lmulGen_zero`,
  `CliffordAlgebra.lmulGen_add`, `CliffordAlgebra.lmulGen_smul`, `CliffordAlgebra.lmulGenHom`,
  `CliffordAlgebra.lmulGenHom_def`, `CliffordAlgebra.lmulGenHom_apply`,
  `CliffordAlgebra.lmulGen_mem_relIdeal`, `TensorAlgebra.toClifford_lmulGen`,
  `TensorAlgebra.toClifford_comp_lmulGen`, `CliffordAlgebra.lmulGen_comp_self`,
  `CliffordAlgebra.lmulGen_sq`, `CliffordAlgebra.lmulGen_anticomm`,
  `CliffordAlgebra.contractLeft_comp_self`, `CliffordAlgebra.contractLeft_sq`,
  `CliffordAlgebra.contractLeft_comp_add_comm`, `CliffordAlgebra.contractLeft_comp_lmulGen_add`,
  `CliffordAlgebra.contractLeft_unique`, `CliffordAlgebra.contractLeft_list_prod_map_ι`,
  `CliffordAlgebra.contractLeft_prod_ofFn_ι`, `CliffordAlgebra.contractLeft_prod_ofFn_ι_succ`,
  `CliffordAlgebra.contractBilin`, `CliffordAlgebra.contractBilin_def`,
  `CliffordAlgebra.contractBilin_apply`, `CliffordAlgebra.contractBilin_apply_apply`,
  `TensorAlgebra.toClifford_contractBilin`, `CliffordAlgebra.contractBilin_comp_self`,
  `CliffordAlgebra.contractBilin_mul_self`, `CliffordAlgebra.contractBilin_sq_eq_zero`,
  `CliffordAlgebra.exteriorContractBilin`, `CliffordAlgebra.exteriorContractBilin_def`,
  `CliffordAlgebra.exteriorContractBilin_ι`, `CliffordAlgebra.exteriorContractBilin_comp_ι`,
  `CliffordAlgebra.exteriorContractBilin_comp_ι_iff`,
  `CliffordAlgebra.exteriorContractBilin_unique`,
  `ExteriorAlgebra.exteriorContractBilin`, `ExteriorAlgebra.exteriorContractBilin_def`,
  `ExteriorAlgebra.exteriorContractBilin_ι`.
- **Section 3.2**: `CliffordAlgebra.bourbakiMap.neg_proof`,
  `CliffordAlgebra.bourbakiMap.add_proof`, `CliffordAlgebra.bourbakiMap.symm_proof`,
  `CliffordAlgebra.bourbakiMap.zero_proof`, `CliffordAlgebra.bourbakiMap`,
  `CliffordAlgebra.bourbakiMap_def`, `CliffordAlgebra.bourbakiMap_eq_changeForm`,
  `CliffordAlgebra.bourbakiEquiv`, `CliffordAlgebra.bourbakiEquiv_def`,
  `CliffordAlgebra.bourbakiEquiv_eq_changeFormEquiv`, `CliffordAlgebra.bourbakiEquiv_apply`,
  `CliffordAlgebra.bourbakiEquiv_toLinearMap`, `CliffordAlgebra.bourbakiMap_one`,
  `CliffordAlgebra.bourbakiMap_algebraMap`, `CliffordAlgebra.bourbakiMap_ι`,
  `CliffordAlgebra.bourbakiMap_ι_mul`, `CliffordAlgebra.bourbakiMap_ι_mul_ι`,
  `CliffordAlgebra.bourbakiMap_unique`, `TensorAlgebra.toClifford_bourbakiMap`,
  `TensorAlgebra.toClifford_comp_bourbakiMap`, `CliffordAlgebra.bourbakiMap_ι_sq_sub_mul`,
  `CliffordAlgebra.bourbakiMap_mem_relIdeal`, `CliffordAlgebra.bourbakiMap_mem_relIdeal_iff`,
  `CliffordAlgebra.map_bourbakiMap_relIdeal`, `CliffordAlgebra.image_bourbakiMap_relIdeal`,
  `CliffordAlgebra.bourbakiMap_contractLeft`, `CliffordAlgebra.bourbakiMap_comp_contractLeft`,
  `CliffordAlgebra.bourbakiMap_contractBilin`, `CliffordAlgebra.bourbakiMap_involute`,
  `CliffordAlgebra.bourbakiMap_reverse`, `CliffordAlgebra.bourbakiMap_mem_evenOdd`,
  `CliffordAlgebra.bourbakiMap_mem_evenOdd_iff`, `CliffordAlgebra.bourbakiEquiv_map_evenOdd`,
  `CliffordAlgebra.omitPairedProd`, `CliffordAlgebra.omitPairedProd_def`,
  `CliffordAlgebra.omitPairedProd_zero_one`, `TensorAlgebra.toClifford_omitPairedTprod`,
  `CliffordAlgebra.bourbakiMap_list_prod_ofFn_ι`, `CliffordAlgebra.bourbakiMap_comp_bourbakiMap`,
  `CliffordAlgebra.bourbakiMap_bourbakiMap`, `CliffordAlgebra.bourbakiEquiv_trans`,
  `CliffordAlgebra.bourbakiMap_zero`, `CliffordAlgebra.bourbakiEquiv_zero`,
  `CliffordAlgebra.bourbakiEquiv_symm`, `CliffordAlgebra.bourbakiEquiv_symm_apply`,
  `CliffordAlgebra.bourbakiMap_bijective`, `CliffordAlgebra.bourbakiMap_injective`,
  `CliffordAlgebra.bourbakiMap_surjective`, `CliffordAlgebra.bourbakiShiftMap`,
  `CliffordAlgebra.bourbakiShiftMap_def`, `CliffordAlgebra.bourbakiShiftEquiv`,
  `CliffordAlgebra.bourbakiShiftEquiv_def`, `CliffordAlgebra.bourbakiShiftEquiv_apply`,
  `CliffordAlgebra.bourbakiShiftMap_one`, `CliffordAlgebra.bourbakiShiftMap_algebraMap`,
  `CliffordAlgebra.bourbakiShiftMap_ι`, `CliffordAlgebra.bourbakiShiftMap_ι_mul`,
  `CliffordAlgebra.bourbakiShiftMap_contractLeft`, `CliffordAlgebra.bourbakiShiftMap_involute`,
  `CliffordAlgebra.bourbakiShiftMap_mem_evenOdd_iff`,
  `CliffordAlgebra.bourbakiShiftEquiv_symm_one`,
  `CliffordAlgebra.bourbakiShiftEquiv_symm_algebraMap`,
  `CliffordAlgebra.bourbakiShiftEquiv_symm_ι`, `CliffordAlgebra.bourbakiShiftEquiv_symm_ι_mul`,
  `CliffordAlgebra.bourbakiAltMap.alt_proof`, `CliffordAlgebra.bourbakiAltMap`,
  `CliffordAlgebra.bourbakiAltMap_def`, `CliffordAlgebra.bourbakiAltEquiv`,
  `CliffordAlgebra.bourbakiAltEquiv_def`, `CliffordAlgebra.bourbakiAltEquiv_apply`,
  `CliffordAlgebra.bourbakiAltMap_one`, `CliffordAlgebra.bourbakiAltMap_algebraMap`,
  `CliffordAlgebra.bourbakiAltMap_ι`, `CliffordAlgebra.bourbakiAltMap_ι_mul`,
  `CliffordAlgebra.bourbakiAltMap_contractLeft`, `CliffordAlgebra.bourbakiAltMap_involute`,
  `CliffordAlgebra.bourbakiAltMap_mem_evenOdd_iff`,
  `CliffordAlgebra.bourbakiAltMap_comp_bourbakiAltMap`, `CliffordAlgebra.bourbakiAltEquiv_trans`,
  `CliffordAlgebra.bourbakiAltEquiv_symm`, `CliffordAlgebra.bourbakiMap_prod_ofFn_ι_of_lt_eq_zero`,
  `CliffordAlgebra.bourbakiMap_list_prod_map_ι_of_pairwise`.

## Source correspondence

Corresponds to Sections 3.1 and 3.2 of `main.tex` (lines 560–683):
- `\label{sec:ibf}`, `\label{lem:ibf}`, `\label{eq:ifb}`, `\label{eq:ibf}` (lines 562–574):
  `CliffordAlgebra.contractLeft_ι_mul_ι_sub_algebraMap`,
  `CliffordAlgebra.contractLeft_mem_relIdeal`, `CliffordAlgebra.map_contractLeft_relIdeal_le`,
  `CliffordAlgebra.image_contractLeft_relIdeal_subset`, `TensorAlgebra.toClifford_contractLeft`,
  `TensorAlgebra.toClifford_comp_contractLeft`, `CliffordAlgebra.contractLeft_one` (Mathlib).
- `\label{cor:inj}`, `\label{eq:ifp1}` (lines 575–583):
  `CliffordAlgebra.ι_injective_of_field`, `CliffordAlgebra.toClifford_comp_ι_injective_of_field`.
- `\label{eq:expi}`, `\label{eq:bex}` (lines 585–589):
  `CliffordAlgebra.lmulGen`, `CliffordAlgebra.lmulGenHom`, `CliffordAlgebra.lmulGen_mem_relIdeal`,
  `TensorAlgebra.toClifford_lmulGen`, `TensorAlgebra.toClifford_comp_lmulGen`,
  `CliffordAlgebra.lmulGen_sq`, `CliffordAlgebra.lmulGen_anticomm`.
- `\label{prop:if2}`, `\label{eq:bif2}`, `\label{eq:iepei}`, `\label{eq:ifp}`, `\label{eq:ifx2p}`
  (lines 590–606): `CliffordAlgebra.contractLeft_one` (Mathlib),
  `CliffordAlgebra.contractLeft_comp_self`, `CliffordAlgebra.contractLeft_sq`,
  `CliffordAlgebra.contractLeft_comp_add_comm`, `CliffordAlgebra.contractLeft_comp_lmulGen_add`,
  `CliffordAlgebra.contractLeft_ι_mul` (Mathlib), `CliffordAlgebra.contractLeft_unique`,
  `CliffordAlgebra.contractLeft_list_prod_map_ι`, `CliffordAlgebra.contractLeft_prod_ofFn_ι`,
  `CliffordAlgebra.contractLeft_prod_ofFn_ι_succ`.
- Lines 607–611 (`\bi_x^F` and `\bi_u^F`): `CliffordAlgebra.contractBilin`,
  `TensorAlgebra.toClifford_contractBilin`, `CliffordAlgebra.contractBilin_sq_eq_zero`,
  `CliffordAlgebra.exteriorContractBilin`, `CliffordAlgebra.exteriorContractBilin_unique`,
  `ExteriorAlgebra.exteriorContractBilin`.
- `\label{prop:ll}`, `\label{eq:blam}` (lines 612–636):
  `CliffordAlgebra.bourbakiMap`, `CliffordAlgebra.bourbakiEquiv`,
  `TensorAlgebra.toClifford_bourbakiMap`, `TensorAlgebra.toClifford_comp_bourbakiMap`,
  `CliffordAlgebra.bourbakiMap_ι_sq_sub_mul`, `CliffordAlgebra.bourbakiMap_mem_relIdeal_iff`,
  `CliffordAlgebra.map_bourbakiMap_relIdeal`, `CliffordAlgebra.image_bourbakiMap_relIdeal`.
- `\label{prop:bl}`, `\label{eq:lb1}`, `\label{eq:lb2}`, `\label{eq:lb3}`, `\label{eq:lsq}`,
  `\label{eq:lbc}`, `\label{eq:lbcd}`, `\label{eq:lfmin}` (lines 639–674):
  `CliffordAlgebra.bourbakiMap_one`, `CliffordAlgebra.bourbakiMap_algebraMap`,
  `CliffordAlgebra.bourbakiMap_ι`, `CliffordAlgebra.bourbakiMap_ι_mul`,
  `CliffordAlgebra.bourbakiMap_unique`, `CliffordAlgebra.bourbakiMap_contractLeft`,
  `CliffordAlgebra.bourbakiMap_involute`, `CliffordAlgebra.bourbakiMap_mem_evenOdd`,
  `CliffordAlgebra.bourbakiMap_mem_evenOdd_iff`, `CliffordAlgebra.omitPairedProd`,
  `CliffordAlgebra.bourbakiMap_list_prod_ofFn_ι`, `CliffordAlgebra.bourbakiMap_comp_bourbakiMap`,
  `CliffordAlgebra.bourbakiEquiv_trans`, `CliffordAlgebra.bourbakiEquiv_symm`,
  `CliffordAlgebra.bourbakiMap_bijective`, `CliffordAlgebra.bourbakiMap_injective`.
- `\label{cor:sqo}` (lines 676–683):
  `CliffordAlgebra.bourbakiMap_prod_ofFn_ι_of_lt_eq_zero`,
  `CliffordAlgebra.bourbakiMap_list_prod_map_ι_of_pairwise`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09767

open _root_.LinearMap (BilinForm)
open scoped Papers.arxiv_2103_09767.TensorAlgebra
open scoped Papers.arxiv_2103_09767.QuadraticForm
open scoped Papers.arxiv_2103_09767.LinearMap.BilinForm

/-! ### 1. Quotient anti-derivations, generator injectivity, and exterior contractions -/

section AntiDerivationsAndContractions

section TensorToCliffordHelpers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem tensor_linearMap_ext_one_ι_mul {E : Type*} [AddCommGroup E] [Module R E]
    {L₁ L₂ : TensorAlgebra R M →ₗ[R] E} (h1 : L₁ 1 = L₂ 1)
    (hι : ∀ (x : M) (u : TensorAlgebra R M), L₁ u = L₂ u →
      L₁ (TensorAlgebra.ι R x * u) = L₂ (TensorAlgebra.ι R x * u)) :
    L₁ = L₂ := by
  suffices hmul : ∀ a u : TensorAlgebra R M, L₁ u = L₂ u → L₁ (a * u) = L₂ (a * u) by
    ext a
    simpa using hmul a 1 h1
  intro a
  induction a using TensorAlgebra.induction with
  | algebraMap r =>
    intro u hu
    rw [← Algebra.smul_def, map_smul, map_smul, hu]
  | ι x => exact hι x
  | mul a b iha ihb =>
    intro u hu
    rw [mul_assoc]
    exact iha (b * u) (ihb u hu)
  | add a b iha ihb =>
    intro u hu
    rw [add_mul, map_add, map_add, iha u hu, ihb u hu]

namespace TensorAlgebra

open _root_.TensorAlgebra

/-- `TensorAlgebra.toClifford` maps the pure tensor word `tprod R M p x` to the ordered Clifford
generator product `(List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod`. -/
theorem toClifford_tprod (Q : QuadraticForm R M) (p : ℕ) (x : Fin p → M) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.tprod R M p x) =
      (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod := by
  rw [TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn]
  congr 1
  ext i
  simp

/-- Quotient intertwining `π_Q (i_f u) = ī_f (π_Q u)` between `TensorAlgebra.contractLeft` and
`CliffordAlgebra.contractLeft`. -/
@[simp, grind =]
theorem toClifford_contractLeft (Q : QuadraticForm R M) (f : Module.Dual R M)
    (u : TensorAlgebra R M) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.contractLeft f u) =
      CliffordAlgebra.contractLeft f (TensorAlgebra.toClifford (Q := Q) u) := by
  induction u using TensorAlgebra.induction with
  | algebraMap r =>
    rw [TensorAlgebra.contractLeft_algebraMap, map_zero, AlgHom.commutes,
      CliffordAlgebra.contractLeft_algebraMap]
  | ι x =>
    rw [TensorAlgebra.contractLeft_ι, AlgHom.commutes, TensorAlgebra.toClifford_ι,
      CliffordAlgebra.contractLeft_ι]
  | mul a b iha ihb =>
    rw [TensorAlgebra.contractLeft_mul, map_add, map_mul, map_mul, iha, ihb,
      TensorAlgebra.toClifford_involute, map_mul, CliffordAlgebra.contractLeft_mul]
  | add a b iha ihb =>
    simp only [map_add, iha, ihb]

/-- Linear-map composition form `π_Q ∘ₗ i_f = ī_f ∘ₗ π_Q` of quotient contraction intertwining. -/
theorem toClifford_comp_contractLeft (Q : QuadraticForm R M) (f : Module.Dual R M) :
    (TensorAlgebra.toClifford (Q := Q)).toLinearMap ∘ₗ TensorAlgebra.contractLeft f =
      CliffordAlgebra.contractLeft f ∘ₗ (TensorAlgebra.toClifford (Q := Q)).toLinearMap :=
  LinearMap.ext (toClifford_contractLeft Q f)

end TensorAlgebra

end TensorToCliffordHelpers

namespace CliffordAlgebra

open _root_.CliffordAlgebra

section RelIdealContraction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left tensor contraction `TensorAlgebra.contractLeft f` annihilates every Clifford relation
generator `ι R x * ι R x - algebraMap R _ (Q x)`. -/
theorem contractLeft_ι_mul_ι_sub_algebraMap (Q : QuadraticForm R M) (f : Module.Dual R M)
    (x : M) :
    TensorAlgebra.contractLeft f
        (TensorAlgebra.ι R x * TensorAlgebra.ι R x -
          algebraMap R (TensorAlgebra R M) (Q x)) = 0 := by
  rw [map_sub, TensorAlgebra.contractLeft_ι_mul, TensorAlgebra.contractLeft_ι,
    TensorAlgebra.contractLeft_algebraMap, sub_zero, ← Algebra.commutes, ← Algebra.smul_def,
    sub_self]

/-- The defining ideal `CliffordAlgebra.relIdeal Q` is stable under `TensorAlgebra.contractLeft f`.
-/
theorem contractLeft_mem_relIdeal (Q : QuadraticForm R M) (f : Module.Dual R M)
    {u : TensorAlgebra R M} (hu : u ∈ CliffordAlgebra.relIdeal Q) :
    TensorAlgebra.contractLeft f u ∈ CliffordAlgebra.relIdeal Q := by
  rw [← TensorAlgebra.ker_toClifford Q, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at hu ⊢
  rw [TensorAlgebra.toClifford_contractLeft, hu, map_zero]

/-- Submodule-map form `i_f(I(Q)) ≤ I(Q)` of ideal stability under left tensor contraction. -/
theorem map_contractLeft_relIdeal_le (Q : QuadraticForm R M) (f : Module.Dual R M) :
    Submodule.map (TensorAlgebra.contractLeft f)
        ((CliffordAlgebra.relIdeal Q).restrictScalars R) ≤
      (CliffordAlgebra.relIdeal Q).restrictScalars R := by
  rintro _ ⟨u, hu, rfl⟩
  exact contractLeft_mem_relIdeal Q f hu

/-- Set-image form `i_f '' I(Q) ⊆ I(Q)` of ideal stability under left tensor contraction. -/
theorem image_contractLeft_relIdeal_subset (Q : QuadraticForm R M) (f : Module.Dual R M) :
    TensorAlgebra.contractLeft f '' (CliffordAlgebra.relIdeal Q : Set (TensorAlgebra R M)) ⊆
      CliffordAlgebra.relIdeal Q :=
  map_contractLeft_relIdeal_le Q f

end RelIdealContraction

section FieldInjectivity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over an arbitrary field `K` (including characteristic `2`), the canonical linear map
`CliffordAlgebra.ι Q : V →ₗ[K] CliffordAlgebra Q` is injective, proved via dual functionals and
quotient left contractions. -/
theorem ι_injective_of_field (Q : QuadraticForm K V) :
    Function.Injective (CliffordAlgebra.ι Q) := by
  let _ : Nontrivial (CliffordAlgebra Q) := nontrivial_of_field Q
  intro x y hxy
  by_contra hne
  have hz : CliffordAlgebra.ι Q (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hxy
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (R := K) (V := V) (sub_ne_zero.mpr hne)
  have hcon := congrArg (CliffordAlgebra.contractLeft (Q := Q) f) hz
  rw [CliffordAlgebra.contractLeft_ι, map_zero] at hcon
  exact hf ((RingHom.injective (algebraMap K (CliffordAlgebra Q)))
    (hcon.trans (map_zero _).symm))

/-- Over an arbitrary field `K`, the composite linear map
`(TensorAlgebra.toClifford (Q := Q)).toLinearMap ∘ₗ TensorAlgebra.ι K` is injective. -/
theorem toClifford_comp_ι_injective_of_field (Q : QuadraticForm K V) :
    Function.Injective ((TensorAlgebra.toClifford (Q := Q)).toLinearMap ∘ₗ TensorAlgebra.ι K) := by
  rw [TensorAlgebra.toClifford_comp_ι]
  exact ι_injective_of_field Q

end FieldInjectivity

section LeftMultiplication

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left multiplication operator `ē_x : Module.End R (CliffordAlgebra Q)` by the generator
`CliffordAlgebra.ι Q x`. -/
def lmulGen (Q : QuadraticForm R M) (x : M) : Module.End R (CliffordAlgebra Q) :=
  Algebra.lmul R (CliffordAlgebra Q) (CliffordAlgebra.ι Q x)

/-- Definitional unfolding of `CliffordAlgebra.lmulGen`. -/
theorem lmulGen_def (Q : QuadraticForm R M) (x : M) :
    lmulGen Q x = Algebra.lmul R (CliffordAlgebra Q) (CliffordAlgebra.ι Q x) := by
  rfl

/-- Applying `CliffordAlgebra.lmulGen Q x` left-multiplies by `CliffordAlgebra.ι Q x`. -/
@[simp, grind =]
theorem lmulGen_apply (Q : QuadraticForm R M) (x : M) (w : CliffordAlgebra Q) :
    lmulGen Q x w = CliffordAlgebra.ι Q x * w := by
  rfl

@[simp]
theorem lmulGen_zero (Q : QuadraticForm R M) :
    lmulGen Q (0 : M) = (0 : Module.End R (CliffordAlgebra Q)) := by
  ext w
  simp

theorem lmulGen_add (Q : QuadraticForm R M) (x y : M) :
    lmulGen Q (x + y) = lmulGen Q x + lmulGen Q y := by
  ext w
  simp [add_mul]

theorem lmulGen_smul (Q : QuadraticForm R M) (c : R) (x : M) :
    lmulGen Q (c • x) = c • lmulGen Q x := by
  ext w
  simp

/-- `R`-linear map `x ↦ ē_x` sending `M` into `Module.End R (CliffordAlgebra Q)`. -/
def lmulGenHom (Q : QuadraticForm R M) : M →ₗ[R] Module.End R (CliffordAlgebra Q) :=
  (Algebra.lmul R (CliffordAlgebra Q)).toLinearMap ∘ₗ CliffordAlgebra.ι Q

/-- Definitional unfolding of `CliffordAlgebra.lmulGenHom`. -/
theorem lmulGenHom_def (Q : QuadraticForm R M) :
    lmulGenHom Q = (Algebra.lmul R (CliffordAlgebra Q)).toLinearMap ∘ₗ CliffordAlgebra.ι Q := by
  rfl

/-- Evaluating `CliffordAlgebra.lmulGenHom Q` at `x` yields `CliffordAlgebra.lmulGen Q x`. -/
@[simp, grind =]
theorem lmulGenHom_apply (Q : QuadraticForm R M) (x : M) :
    lmulGenHom Q x = lmulGen Q x := by
  rfl

/-- The defining ideal `CliffordAlgebra.relIdeal Q` is stable under left tensor generator
multiplication `TensorAlgebra.lmulGen x`. -/
theorem lmulGen_mem_relIdeal (Q : QuadraticForm R M) (x : M) {u : TensorAlgebra R M}
    (hu : u ∈ CliffordAlgebra.relIdeal Q) :
    TensorAlgebra.lmulGen x u ∈ CliffordAlgebra.relIdeal Q := by
  rw [TensorAlgebra.lmulGen_apply]
  exact Ideal.mul_mem_left (CliffordAlgebra.relIdeal Q) (TensorAlgebra.ι R x) hu

/-- Clifford square identity `ē_x ∘ₗ ē_x = Q(x) • id` in `Module.End R (CliffordAlgebra Q)`. -/
theorem lmulGen_comp_self (Q : QuadraticForm R M) (x : M) :
    lmulGen Q x ∘ₗ lmulGen Q x = Q x • LinearMap.id := by
  ext w
  simp only [LinearMap.comp_apply, lmulGen_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, Algebra.smul_def]

/-- Clifford square identity `ē_x ^ 2 = Q(x) • id` in `Module.End R (CliffordAlgebra Q)`. -/
theorem lmulGen_sq (Q : QuadraticForm R M) (x : M) :
    lmulGen Q x ^ 2 = Q x • LinearMap.id := by
  rw [sq, Module.End.mul_eq_comp, lmulGen_comp_self]

/-- Polarization anticommutator `ē_x ∘ₗ ē_y + ē_y ∘ₗ ē_x = polar Q x y • id` in
`Module.End R (CliffordAlgebra Q)`. -/
theorem lmulGen_anticomm (Q : QuadraticForm R M) (x y : M) :
    lmulGen Q x ∘ₗ lmulGen Q y + lmulGen Q y ∘ₗ lmulGen Q x =
      QuadraticMap.polar Q x y • LinearMap.id := by
  ext w
  simp only [LinearMap.add_apply, LinearMap.comp_apply, lmulGen_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, CliffordAlgebra.ι_mul_ι_add_swap, Algebra.smul_def]

end LeftMultiplication

end CliffordAlgebra

namespace TensorAlgebra

open _root_.TensorAlgebra

section LeftMultiplicationIntertwining

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Quotient intertwining `π_Q (e_x u) = ē_x (π_Q u)` for left generator multiplication. -/
@[grind =]
theorem toClifford_lmulGen (Q : QuadraticForm R M) (x : M) (u : TensorAlgebra R M) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.lmulGen x u) =
      CliffordAlgebra.lmulGen Q x (TensorAlgebra.toClifford (Q := Q) u) := by
  rw [TensorAlgebra.lmulGen_apply, map_mul, TensorAlgebra.toClifford_ι,
    CliffordAlgebra.lmulGen_apply]

/-- Linear-map composition form `π_Q ∘ₗ e_x = ē_x ∘ₗ π_Q` of left-multiplication intertwining. -/
theorem toClifford_comp_lmulGen (Q : QuadraticForm R M) (x : M) :
    (TensorAlgebra.toClifford (Q := Q)).toLinearMap ∘ₗ TensorAlgebra.lmulGen x =
      CliffordAlgebra.lmulGen Q x ∘ₗ (TensorAlgebra.toClifford (Q := Q)).toLinearMap :=
  LinearMap.ext (toClifford_lmulGen Q x)

end LeftMultiplicationIntertwining

end TensorAlgebra

namespace CliffordAlgebra

open _root_.CliffordAlgebra

section ContractionIdentities

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- Square-zero composition identity `ī_f ∘ₗ ī_f = 0` on `CliffordAlgebra Q`. -/
theorem contractLeft_comp_self (f : Module.Dual R M) :
    CliffordAlgebra.contractLeft (Q := Q) f ∘ₗ CliffordAlgebra.contractLeft f = 0 :=
  LinearMap.ext (CliffordAlgebra.contractLeft_contractLeft f)

attribute [scoped simp] contractLeft_comp_self

/-- Square-zero power identity `(ī_f) ^ 2 = 0` in `Module.End R (CliffordAlgebra Q)`. -/
theorem contractLeft_sq (f : Module.Dual R M) :
    (CliffordAlgebra.contractLeft (Q := Q) f) ^ 2 = 0 := by
  rw [sq, Module.End.mul_eq_comp, contractLeft_comp_self]

attribute [scoped simp] contractLeft_sq

/-- Anticommutativity `ī_f ∘ₗ ī_g + ī_g ∘ₗ ī_f = 0` of left contractions on
`CliffordAlgebra Q`. -/
theorem contractLeft_comp_add_comm (f g : Module.Dual R M) :
    CliffordAlgebra.contractLeft (Q := Q) f ∘ₗ CliffordAlgebra.contractLeft g +
      CliffordAlgebra.contractLeft g ∘ₗ CliffordAlgebra.contractLeft f = 0 := by
  ext w
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  rw [CliffordAlgebra.contractLeft_comm f g w, neg_add_cancel]

/-- Canonical anticommutation `ī_f ∘ₗ ē_x + ē_x ∘ₗ ī_f = f(x) • id` on `CliffordAlgebra Q`. -/
theorem contractLeft_comp_lmulGen_add (f : Module.Dual R M) (x : M) :
    CliffordAlgebra.contractLeft (Q := Q) f ∘ₗ CliffordAlgebra.lmulGen Q x +
      CliffordAlgebra.lmulGen Q x ∘ₗ CliffordAlgebra.contractLeft f =
      f x • LinearMap.id := by
  ext w
  simp [CliffordAlgebra.contractLeft_ι_mul]

/-- Uniqueness of `CliffordAlgebra.contractLeft f`: any `R`-linear endomorphism `D` of
`CliffordAlgebra Q` satisfying `D 1 = 0` and `D ∘ₗ ē_x + ē_x ∘ₗ D = f(x) • id` for all `x : M`
coincides with `CliffordAlgebra.contractLeft f`. -/
theorem contractLeft_unique {f : Module.Dual R M} {D : Module.End R (CliffordAlgebra Q)}
    (h1 : D 1 = 0)
    (hx : ∀ x : M, D ∘ₗ lmulGen Q x + lmulGen Q x ∘ₗ D = f x • LinearMap.id) :
    D = CliffordAlgebra.contractLeft f := by
  ext w
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, CliffordAlgebra.contractLeft_one]
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb]
  | ι_mul a x ih =>
    have hDx := LinearMap.congr_fun (hx x) a
    simp only [LinearMap.add_apply, LinearMap.comp_apply, lmulGen_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hDx
    rw [eq_sub_of_add_eq hDx, ih, CliffordAlgebra.contractLeft_ι_mul]

private theorem toClifford_list_prod_map_ι (l : List M) :
    TensorAlgebra.toClifford (Q := Q) (l.map (TensorAlgebra.ι R)).prod =
      (l.map (CliffordAlgebra.ι Q)).prod := by
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun y _ ↦ TensorAlgebra.toClifford_ι y

/-- Alternating deletion expansion of `CliffordAlgebra.contractLeft f` on the product of a list of
Clifford generators. -/
theorem contractLeft_list_prod_map_ι (f : Module.Dual R M) (l : List M) :
    CliffordAlgebra.contractLeft f (l.map (CliffordAlgebra.ι Q)).prod =
      ∑ i : Fin l.length,
        (-1 : R) ^ (i : ℕ) • f l[i] •
          ((l.eraseIdx (i : ℕ)).map (CliffordAlgebra.ι Q)).prod := by
  rw [← toClifford_list_prod_map_ι (Q := Q) l, ← TensorAlgebra.toClifford_contractLeft,
    TensorAlgebra.contractLeft_list_prod_map_ι, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_smul, toClifford_list_prod_map_ι]

/-- Alternating deletion expansion of `CliffordAlgebra.contractLeft f` on an indexed product
`(List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod` of `p` Clifford generators. -/
theorem contractLeft_prod_ofFn_ι (f : Module.Dual R M) {p : ℕ} (x : Fin p → M) :
    CliffordAlgebra.contractLeft f (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod =
      ∑ i : Fin p,
        (-1 : R) ^ (i : ℕ) • f (x i) •
          (((List.ofFn x).eraseIdx (i : ℕ)).map (CliffordAlgebra.ι Q)).prod := by
  rw [← TensorAlgebra.toClifford_tprod Q p x, ← TensorAlgebra.toClifford_contractLeft,
    TensorAlgebra.contractLeft_tprod, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_smul, toClifford_list_prod_map_ι]

/-- Alternating deletion expansion of `CliffordAlgebra.contractLeft f` on `p + 1` Clifford
generators expressed via `Fin.succAbove`. -/
theorem contractLeft_prod_ofFn_ι_succ (f : Module.Dual R M) {p : ℕ} (x : Fin (p + 1) → M) :
    CliffordAlgebra.contractLeft f (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod =
      ∑ i : Fin (p + 1),
        (-1 : R) ^ (i : ℕ) • f (x i) •
          (List.ofFn (CliffordAlgebra.ι Q ∘ x ∘ i.succAbove)).prod := by
  rw [← TensorAlgebra.toClifford_tprod Q (p + 1) x, ← TensorAlgebra.toClifford_contractLeft,
    TensorAlgebra.contractLeft_tprod_succ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_smul, TensorAlgebra.toClifford_tprod]

end ContractionIdentities

section BilinearAndExteriorContraction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Bilinear left contraction `ī_x^F : M →ₗ[R] Module.End R (CliffordAlgebra Q)` associated to
`F : LinearMap.BilinForm R M`, sending `x` to `CliffordAlgebra.contractLeft (F x)`. -/
def contractBilin (Q : QuadraticForm R M) (F : BilinForm R M) :
    M →ₗ[R] Module.End R (CliffordAlgebra Q) :=
  CliffordAlgebra.contractLeft (Q := Q) ∘ₗ F

/-- Definitional unfolding of `CliffordAlgebra.contractBilin`. -/
theorem contractBilin_def (Q : QuadraticForm R M) (F : BilinForm R M) :
    contractBilin Q F = CliffordAlgebra.contractLeft (Q := Q) ∘ₗ F := by
  rfl

/-- Evaluating `CliffordAlgebra.contractBilin Q F` at `x` yields
`CliffordAlgebra.contractLeft (F x)`. -/
@[simp, grind =]
theorem contractBilin_apply (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    contractBilin Q F x = CliffordAlgebra.contractLeft (Q := Q) (F x) := by
  rfl

/-- Pointwise evaluation `contractBilin Q F x w = contractLeft (F x) w`. -/
theorem contractBilin_apply_apply (Q : QuadraticForm R M) (F : BilinForm R M) (x : M)
    (w : CliffordAlgebra Q) :
    contractBilin Q F x w = CliffordAlgebra.contractLeft (F x) w := by
  rfl

/-- Square-zero composition `ī_x^F ∘ₗ ī_x^F = 0` on `CliffordAlgebra Q`. -/
theorem contractBilin_comp_self (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    contractBilin Q F x ∘ₗ contractBilin Q F x = 0 := by
  simp

/-- Square-zero product `ī_x^F * ī_x^F = 0` in `Module.End R (CliffordAlgebra Q)`. -/
theorem contractBilin_mul_self (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    contractBilin Q F x * contractBilin Q F x = 0 := by
  rw [Module.End.mul_eq_comp, contractBilin_comp_self]

/-- Square-zero power `(ī_x^F) ^ 2 = 0` in `Module.End R (CliffordAlgebra Q)`. -/
theorem contractBilin_sq_eq_zero (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    contractBilin Q F x ^ 2 = 0 := by
  rw [sq, contractBilin_mul_self]

/-- Universal `R`-algebra homomorphism
`ī^F : ExteriorAlgebra R M →ₐ[R] Module.End R (CliffordAlgebra Q)` extending `x ↦ ī_x^F`. -/
def exteriorContractBilin (Q : QuadraticForm R M) (F : BilinForm R M) :
    ExteriorAlgebra R M →ₐ[R] Module.End R (CliffordAlgebra Q) :=
  ExteriorAlgebra.lift R ⟨contractBilin Q F, contractBilin_mul_self Q F⟩

/-- Definitional unfolding of `CliffordAlgebra.exteriorContractBilin`. -/
theorem exteriorContractBilin_def (Q : QuadraticForm R M) (F : BilinForm R M) :
    exteriorContractBilin Q F =
      ExteriorAlgebra.lift R ⟨contractBilin Q F, contractBilin_mul_self Q F⟩ := by
  rfl

/-- On exterior generators `ExteriorAlgebra.ι R x`, `exteriorContractBilin Q F` evaluates to
`contractBilin Q F x`. -/
@[simp, grind =]
theorem exteriorContractBilin_ι (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    exteriorContractBilin Q F (ExteriorAlgebra.ι R x) = contractBilin Q F x := by
  rw [exteriorContractBilin_def]
  exact ExteriorAlgebra.lift_ι_apply R (contractBilin Q F) (contractBilin_mul_self Q F) x

/-- Precomposing `exteriorContractBilin Q F` with `ExteriorAlgebra.ι R` recovers
`contractBilin Q F`. -/
theorem exteriorContractBilin_comp_ι (Q : QuadraticForm R M) (F : BilinForm R M) :
    (exteriorContractBilin Q F).toLinearMap ∘ₗ ExteriorAlgebra.ι R = contractBilin Q F := by
  rw [exteriorContractBilin_def]
  exact ExteriorAlgebra.ι_comp_lift R (contractBilin Q F) (contractBilin_mul_self Q F)

/-- Universal uniqueness characterization of `CliffordAlgebra.exteriorContractBilin Q F`. -/
theorem exteriorContractBilin_comp_ι_iff (Q : QuadraticForm R M) (F : BilinForm R M)
    (φ : ExteriorAlgebra R M →ₐ[R] Module.End R (CliffordAlgebra Q)) :
    φ.toLinearMap ∘ₗ ExteriorAlgebra.ι R = contractBilin Q F ↔
      φ = exteriorContractBilin Q F := by
  rw [exteriorContractBilin_def]
  exact ExteriorAlgebra.lift_unique R (contractBilin Q F) (contractBilin_mul_self Q F) φ

/-- Any `R`-algebra homomorphism `φ : ExteriorAlgebra R M →ₐ[R] Module.End R (CliffordAlgebra Q)`
agreeing with `contractBilin Q F` on generators equals `exteriorContractBilin Q F`. -/
theorem exteriorContractBilin_unique (Q : QuadraticForm R M) (F : BilinForm R M)
    {φ : ExteriorAlgebra R M →ₐ[R] Module.End R (CliffordAlgebra Q)}
    (hφ : ∀ x : M, φ (ExteriorAlgebra.ι R x) = contractBilin Q F x) :
    φ = exteriorContractBilin Q F :=
  (exteriorContractBilin_comp_ι_iff Q F φ).mp (LinearMap.ext hφ)

end BilinearAndExteriorContraction

end CliffordAlgebra

namespace TensorAlgebra

open _root_.TensorAlgebra

section BilinearContractionIntertwining

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Quotient intertwining `π_Q (i_x^F u) = ī_x^F (π_Q u)` for bilinear contractions. -/
@[simp, grind =]
theorem toClifford_contractBilin (Q : QuadraticForm R M) (F : BilinForm R M) (x : M)
    (u : TensorAlgebra R M) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.contractBilin F x u) =
      CliffordAlgebra.contractBilin Q F x (TensorAlgebra.toClifford (Q := Q) u) := by
  rw [TensorAlgebra.contractBilin_eq_contractLeft, TensorAlgebra.toClifford_contractLeft,
    CliffordAlgebra.contractBilin_apply]

end BilinearContractionIntertwining

end TensorAlgebra

namespace ExteriorAlgebra

open _root_.ExteriorAlgebra

section ZeroQuadraticFormContraction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Specialization of `CliffordAlgebra.exteriorContractBilin` to `Q = 0`, giving the interior
contraction action `u ↦ (v ↦ u ⌋_F v)` of `ExteriorAlgebra R M` on itself. -/
def exteriorContractBilin (F : BilinForm R M) :
    ExteriorAlgebra R M →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  CliffordAlgebra.exteriorContractBilin (0 : QuadraticForm R M) F

/-- Definitional unfolding of `ExteriorAlgebra.exteriorContractBilin`. -/
theorem exteriorContractBilin_def (F : BilinForm R M) :
    exteriorContractBilin F =
      CliffordAlgebra.exteriorContractBilin (0 : QuadraticForm R M) F := by
  rfl

/-- On exterior generators `ExteriorAlgebra.ι R x`, `ExteriorAlgebra.exteriorContractBilin F` acts
by `CliffordAlgebra.contractLeft (F x)`. -/
@[simp, grind =]
theorem exteriorContractBilin_ι (F : BilinForm R M) (x : M) :
    exteriorContractBilin F (ExteriorAlgebra.ι R x) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (F x) := by
  rw [exteriorContractBilin_def, CliffordAlgebra.exteriorContractBilin_ι,
    CliffordAlgebra.contractBilin_apply]

end ZeroQuadraticFormContraction

end ExteriorAlgebra

end AntiDerivationsAndContractions

/-! ### 2. Bourbaki's quotient map `λ̄_F`, ideal transport, and pairing expansion -/

section BourbakiQuotientDescent

namespace CliffordAlgebra

open _root_.CliffordAlgebra

section BourbakiMapCore

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Auxiliary quadratic-form identity `(-F).toQuadraticMap = Q - Q'` derived from
`Q' = Q + F.toQuadraticMap`, bridging Jadczyk's `+`-sign convention with
`CliffordAlgebra.changeForm`. -/
theorem bourbakiMap.neg_proof {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) : (-F).toQuadraticMap = Q - Q' := by
  ext x
  simp [h]

/-- Auxiliary quadratic-form transitivity identity `Q'' = Q + (F + G).toQuadraticMap` from
`Q' = Q + F.toQuadraticMap` and `Q'' = Q' + G.toQuadraticMap`. -/
theorem bourbakiMap.add_proof {Q Q' Q'' : QuadraticForm R M} {F G : BilinForm R M}
    (hF : Q' = Q + F.toQuadraticMap) (hG : Q'' = Q' + G.toQuadraticMap) :
    Q'' = Q + (F + G).toQuadraticMap := by
  ext x
  simp [hF, hG, add_assoc]

/-- Auxiliary quadratic-form symmetry identity `Q = Q' + (-F).toQuadraticMap` from
`Q' = Q + F.toQuadraticMap`. -/
theorem bourbakiMap.symm_proof {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) : Q = Q' + (-F).toQuadraticMap := by
  ext x
  simp [h]

/-- Auxiliary quadratic-form identity `Q = Q + (0 : BilinForm R M).toQuadraticMap`. -/
theorem bourbakiMap.zero_proof (Q : QuadraticForm R M) :
    Q = Q + (0 : BilinForm R M).toQuadraticMap := by
  ext x
  simp

/-- Bourbaki's quotient `R`-linear map `λ̄_F : CliffordAlgebra Q' →ₗ[R] CliffordAlgebra Q`
associated to `h : Q' = Q + F.toQuadraticMap`, satisfying
`λ̄_F (ι Q' x * w) = ī_x^F (λ̄_F w) + ι Q x * λ̄_F w`. -/
def bourbakiMap {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) : CliffordAlgebra Q' →ₗ[R] CliffordAlgebra Q :=
  changeForm (bourbakiMap.neg_proof h)

/-- Definitional unfolding of `CliffordAlgebra.bourbakiMap`. -/
theorem bourbakiMap_def {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    bourbakiMap h = changeForm (bourbakiMap.neg_proof h) := by
  rfl

/-- Agreement of `CliffordAlgebra.bourbakiMap h` with `CliffordAlgebra.changeForm hneg` for any
proof `hneg : (-F).toQuadraticMap = Q - Q'`. -/
theorem bourbakiMap_eq_changeForm {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (hneg : (-F).toQuadraticMap = Q - Q') :
    bourbakiMap h = changeForm hneg := by
  rfl

/-- Bourbaki's quotient `R`-linear equivalence `λ̄_F : CliffordAlgebra Q' ≃ₗ[R] CliffordAlgebra Q`
associated to `h : Q' = Q + F.toQuadraticMap`, with inverse `λ̄_{-F}`. -/
def bourbakiEquiv {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) : CliffordAlgebra Q' ≃ₗ[R] CliffordAlgebra Q :=
  changeFormEquiv (bourbakiMap.neg_proof h)

/-- Definitional unfolding of `CliffordAlgebra.bourbakiEquiv`. -/
theorem bourbakiEquiv_def {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    bourbakiEquiv h = changeFormEquiv (bourbakiMap.neg_proof h) := by
  rfl

/-- Agreement of `CliffordAlgebra.bourbakiEquiv h` with `CliffordAlgebra.changeFormEquiv hneg` for
any proof `hneg : (-F).toQuadraticMap = Q - Q'`. -/
theorem bourbakiEquiv_eq_changeFormEquiv {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (hneg : (-F).toQuadraticMap = Q - Q') :
    bourbakiEquiv h = changeFormEquiv hneg := by
  rfl

/-- Applying `bourbakiEquiv h` evaluates `bourbakiMap h`. -/
@[simp, grind =]
theorem bourbakiEquiv_apply {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u : CliffordAlgebra Q') :
    bourbakiEquiv h u = bourbakiMap h u := by
  rfl

/-- Coercing `bourbakiEquiv h` to a linear map recovers `bourbakiMap h`. -/
@[simp]
theorem bourbakiEquiv_toLinearMap {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    (bourbakiEquiv h).toLinearMap = bourbakiMap h := by
  rfl

/-- `CliffordAlgebra.bourbakiMap h` maps `1` to `1`. -/
@[simp, grind =]
theorem bourbakiMap_one {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    bourbakiMap h 1 = 1 :=
  changeForm_one (bourbakiMap.neg_proof h)

/-- `CliffordAlgebra.bourbakiMap h` preserves embedded scalars. -/
@[simp, grind =]
theorem bourbakiMap_algebraMap {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (r : R) :
    bourbakiMap h (algebraMap R (CliffordAlgebra Q') r) =
      algebraMap R (CliffordAlgebra Q) r :=
  changeForm_algebraMap (bourbakiMap.neg_proof h) r

/-- `CliffordAlgebra.bourbakiMap h` maps each generator `CliffordAlgebra.ι Q' x` to
`CliffordAlgebra.ι Q x`. -/
@[simp, grind =]
theorem bourbakiMap_ι {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) :
    bourbakiMap h (CliffordAlgebra.ι Q' x) = CliffordAlgebra.ι Q x :=
  changeForm_ι (bourbakiMap.neg_proof h) x

/-- Recursive left generator-product formula
`λ̄_F (ι Q' x * w) = ī_x^F (λ̄_F w) + ι Q x * λ̄_F w`. -/
theorem bourbakiMap_ι_mul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) (w : CliffordAlgebra Q') :
    bourbakiMap h (CliffordAlgebra.ι Q' x * w) =
      contractBilin Q F x (bourbakiMap h w) + CliffordAlgebra.ι Q x * bourbakiMap h w := by
  rw [bourbakiMap_def, changeForm_ι_mul, LinearMap.neg_apply, map_neg, LinearMap.neg_apply,
    sub_neg_eq_add, add_comm, contractBilin_apply]

/-- Two-vector product formula `λ̄_F (ι Q' x * ι Q' y) = F(x, y) · 1 + ι Q x * ι Q y`. -/
theorem bourbakiMap_ι_mul_ι {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x y : M) :
    bourbakiMap h (CliffordAlgebra.ι Q' x * CliffordAlgebra.ι Q' y) =
      algebraMap R (CliffordAlgebra Q) (F x y) +
        CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y := by
  rw [bourbakiMap_ι_mul, bourbakiMap_ι, contractBilin_apply, CliffordAlgebra.contractLeft_ι]

/-- Uniqueness of `CliffordAlgebra.bourbakiMap h`: any `R`-linear map
`L : CliffordAlgebra Q' →ₗ[R] CliffordAlgebra Q` satisfying `L 1 = 1` and
`L (ι Q' x * w) = ī_x^F (L w) + ι Q x * L w` for all `x, w` equals `bourbakiMap h`. -/
theorem bourbakiMap_unique {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {L : CliffordAlgebra Q' →ₗ[R] CliffordAlgebra Q}
    (h1 : L 1 = 1)
    (hι : ∀ (x : M) (w : CliffordAlgebra Q'),
      L (CliffordAlgebra.ι Q' x * w) =
        contractBilin Q F x (L w) + CliffordAlgebra.ι Q x * L w) :
    L = bourbakiMap h := by
  ext w
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [bourbakiMap_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, h1]
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb]
  | ι_mul a x ih =>
    rw [hι, ih, bourbakiMap_ι_mul]

end BourbakiMapCore

end CliffordAlgebra

namespace TensorAlgebra

open _root_.TensorAlgebra

section BourbakiMapIntertwining

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Quotient intertwining `π_Q (λ_F u) = λ̄_F (π_{Q'} u)` between `TensorAlgebra.bourbakiMap F`
and `CliffordAlgebra.bourbakiMap h`. -/
theorem toClifford_bourbakiMap {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (u : TensorAlgebra R M) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.bourbakiMap F u) =
      CliffordAlgebra.bourbakiMap h (TensorAlgebra.toClifford (Q := Q') u) := by
  have hext :
      (TensorAlgebra.toClifford (Q := Q)).toLinearMap ∘ₗ TensorAlgebra.bourbakiMap F =
        CliffordAlgebra.bourbakiMap h ∘ₗ
          (TensorAlgebra.toClifford (Q := Q')).toLinearMap := by
    refine tensor_linearMap_ext_one_ι_mul ?_ fun x v ih ↦ ?_
    · simp
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at ih ⊢
      rw [TensorAlgebra.bourbakiMap_ι_mul, map_add, TensorAlgebra.toClifford_contractBilin,
        map_mul, TensorAlgebra.toClifford_ι, ih, map_mul, TensorAlgebra.toClifford_ι,
        CliffordAlgebra.bourbakiMap_ι_mul]
  exact LinearMap.congr_fun hext u

/-- Linear-map composition form `π_Q ∘ₗ λ_F = λ̄_F ∘ₗ π_{Q'}` of Bourbaki quotient intertwining. -/
theorem toClifford_comp_bourbakiMap {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    (TensorAlgebra.toClifford (Q := Q)).toLinearMap ∘ₗ TensorAlgebra.bourbakiMap F =
      CliffordAlgebra.bourbakiMap h ∘ₗ (TensorAlgebra.toClifford (Q := Q')).toLinearMap :=
  LinearMap.ext (toClifford_bourbakiMap h)

end BourbakiMapIntertwining

end TensorAlgebra

namespace CliffordAlgebra

open _root_.CliffordAlgebra

section RelIdealTransportAndProperties

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Right-ideal generator transport identity
`λ_F ((ι R x * ι R x - Q'(x) · 1) * u) = (ι R x * ι R x - Q(x) · 1) * λ_F u` in
`TensorAlgebra R M` when `Q' = Q + F.toQuadraticMap`. -/
theorem bourbakiMap_ι_sq_sub_mul {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (x : M) (u : TensorAlgebra R M) :
    TensorAlgebra.bourbakiMap F
        ((TensorAlgebra.ι R x * TensorAlgebra.ι R x -
          algebraMap R (TensorAlgebra R M) (Q' x)) * u) =
      (TensorAlgebra.ι R x * TensorAlgebra.ι R x -
        algebraMap R (TensorAlgebra R M) (Q x)) * TensorAlgebra.bourbakiMap F u := by
  have hQ' : Q' x = Q x + F x x := by
    rw [h]
    rfl
  rw [sub_mul, map_sub, mul_assoc, TensorAlgebra.bourbakiMap_ι_mul,
    TensorAlgebra.bourbakiMap_ι_mul, map_add, TensorAlgebra.contractBilin_eq_contractLeft,
    TensorAlgebra.contractLeft_contractLeft, zero_add, TensorAlgebra.contractLeft_ι_mul,
    mul_add, ← mul_assoc, ← Algebra.smul_def, map_smul, sub_mul, ← Algebra.smul_def,
    hQ', add_smul]
  abel

/-- Whenever `Q' = Q + F.toQuadraticMap`, `TensorAlgebra.bourbakiMap F` maps
`CliffordAlgebra.relIdeal Q'` into `CliffordAlgebra.relIdeal Q`. -/
theorem bourbakiMap_mem_relIdeal {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {u : TensorAlgebra R M}
    (hu : u ∈ CliffordAlgebra.relIdeal Q') :
    TensorAlgebra.bourbakiMap F u ∈ CliffordAlgebra.relIdeal Q := by
  rw [← TensorAlgebra.ker_toClifford, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at hu ⊢
  rw [TensorAlgebra.toClifford_bourbakiMap h, hu, map_zero]

/-- Exact preimage characterization `λ_F u ∈ I(Q) ↔ u ∈ I(Q')` for `Q' = Q + F.toQuadraticMap`. -/
theorem bourbakiMap_mem_relIdeal_iff {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {u : TensorAlgebra R M} :
    TensorAlgebra.bourbakiMap F u ∈ CliffordAlgebra.relIdeal Q ↔
      u ∈ CliffordAlgebra.relIdeal Q' := by
  refine ⟨fun hu ↦ ?_, bourbakiMap_mem_relIdeal h⟩
  have h1 := bourbakiMap_mem_relIdeal (bourbakiMap.symm_proof h) hu
  rwa [TensorAlgebra.bourbakiMap_bourbakiMap, neg_add_cancel, TensorAlgebra.bourbakiMap_zero,
    LinearMap.id_apply] at h1

/-- Ideal transport `Submodule.map (λ_F) I(Q') = I(Q)` for `Q' = Q + F.toQuadraticMap`. -/
theorem map_bourbakiMap_relIdeal {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    Submodule.map (TensorAlgebra.bourbakiMap F)
        ((CliffordAlgebra.relIdeal Q').restrictScalars R) =
      (CliffordAlgebra.relIdeal Q).restrictScalars R := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact bourbakiMap_mem_relIdeal h hu
  · intro w hw
    refine ⟨TensorAlgebra.bourbakiMap (-F) w,
      bourbakiMap_mem_relIdeal (bourbakiMap.symm_proof h) hw, ?_⟩
    rw [TensorAlgebra.bourbakiMap_bourbakiMap, add_neg_cancel, TensorAlgebra.bourbakiMap_zero,
      LinearMap.id_apply]

/-- Set-image form `λ_F '' I(Q') = I(Q)` of ideal transport under `TensorAlgebra.bourbakiMap F`. -/
theorem image_bourbakiMap_relIdeal {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    TensorAlgebra.bourbakiMap F '' (CliffordAlgebra.relIdeal Q' : Set (TensorAlgebra R M)) =
      CliffordAlgebra.relIdeal Q :=
  congrArg SetLike.coe (map_bourbakiMap_relIdeal h)

/-- `CliffordAlgebra.bourbakiMap h` commutes with `CliffordAlgebra.contractLeft f` on elements. -/
theorem bourbakiMap_contractLeft {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (f : Module.Dual R M) (w : CliffordAlgebra Q') :
    bourbakiMap h (contractLeft f w) = contractLeft f (bourbakiMap h w) :=
  changeForm_contractLeft (bourbakiMap.neg_proof h) f w

/-- Linear-map composition form `λ̄_F ∘ₗ ī_f = ī_f ∘ₗ λ̄_F` of contraction commutation. -/
theorem bourbakiMap_comp_contractLeft {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (f : Module.Dual R M) :
    bourbakiMap h ∘ₗ contractLeft f = contractLeft f ∘ₗ bourbakiMap h :=
  LinearMap.ext (bourbakiMap_contractLeft h f)

/-- `CliffordAlgebra.bourbakiMap h` commutes with bilinear contractions `contractBilin`. -/
theorem bourbakiMap_contractBilin {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (G : BilinForm R M) (x : M) (w : CliffordAlgebra Q') :
    bourbakiMap h (contractBilin Q' G x w) = contractBilin Q G x (bourbakiMap h w) :=
  bourbakiMap_contractLeft h (G x) w

/-- `CliffordAlgebra.bourbakiMap h` commutes with the grade involution `CliffordAlgebra.involute`.
-/
@[simp, grind =]
theorem bourbakiMap_involute {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (w : CliffordAlgebra Q') :
    bourbakiMap h (involute w) = involute (bourbakiMap h w) :=
  changeForm_involute (bourbakiMap.neg_proof h) w

/-- When `F` is symmetric, `CliffordAlgebra.bourbakiMap h` commutes with `CliffordAlgebra.reverse`.
-/
theorem bourbakiMap_reverse {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (hF : F.IsSymm) (w : CliffordAlgebra Q') :
    bourbakiMap h (reverse w) = reverse (bourbakiMap h w) :=
  changeForm_reverse (bourbakiMap.neg_proof h) ⟨fun x y ↦ by simp [hF.eq x y]⟩ w

/-- `CliffordAlgebra.bourbakiMap h` preserves the `ℤ/2ℤ`-parity submodules `evenOdd` over every
commutative ring `R` (including characteristic `2`). -/
theorem bourbakiMap_mem_evenOdd {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {i : ZMod 2} {w : CliffordAlgebra Q'}
    (hw : w ∈ evenOdd Q' i) :
    bourbakiMap h w ∈ evenOdd Q i :=
  changeForm_mem_evenOdd (bourbakiMap.neg_proof h) hw

/-- Membership in `evenOdd` is invariant under `CliffordAlgebra.bourbakiMap h` in every
characteristic. -/
@[simp, grind =]
theorem bourbakiMap_mem_evenOdd_iff {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (i : ZMod 2) (w : CliffordAlgebra Q') :
    bourbakiMap h w ∈ evenOdd Q i ↔ w ∈ evenOdd Q' i :=
  changeForm_mem_evenOdd_iff (bourbakiMap.neg_proof h) i w

/-- `CliffordAlgebra.bourbakiEquiv h` maps `evenOdd Q' i` onto `evenOdd Q i`. -/
theorem bourbakiEquiv_map_evenOdd {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) (i : ZMod 2) :
    (evenOdd Q' i).map (bourbakiEquiv h).toLinearMap = evenOdd Q i :=
  changeFormEquiv_map_evenOdd (bourbakiMap.neg_proof h) i

/-- The ordered Clifford product in `CliffordAlgebra Q` obtained from `x : Fin p → M` by omitting
the `2 * k` factors paired by `π : Equiv.Perm (Fin p)` and retaining the trailing `p - 2 * k`
factors in order. -/
def omitPairedProd (Q : QuadraticForm R M) {p : ℕ} (x : Fin p → M) (k : ℕ) (hk : 2 * k ≤ p)
    (π : Equiv.Perm (Fin p)) : CliffordAlgebra Q :=
  (List.ofFn (fun r : Fin (p - 2 * k) ↦
    CliffordAlgebra.ι Q (x (π ⟨2 * k + r.1, by omega⟩)))).prod

/-- Definitional unfolding of `CliffordAlgebra.omitPairedProd`. -/
theorem omitPairedProd_def (Q : QuadraticForm R M) {p : ℕ} (x : Fin p → M) (k : ℕ)
    (hk : 2 * k ≤ p) (π : Equiv.Perm (Fin p)) :
    omitPairedProd Q x k hk π =
      (List.ofFn (fun r : Fin (p - 2 * k) ↦
        CliffordAlgebra.ι Q (x (π ⟨2 * k + r.1, by omega⟩)))).prod := by
  rfl

end RelIdealTransportAndProperties

end CliffordAlgebra

namespace TensorAlgebra

open _root_.TensorAlgebra

/-- `TensorAlgebra.toClifford` maps `TensorAlgebra.omitPairedTprod` to
`CliffordAlgebra.omitPairedProd`. -/
@[simp, grind =]
theorem toClifford_omitPairedTprod {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) {p : ℕ} (x : Fin p → M) (k : ℕ) (hk : 2 * k ≤ p)
    (π : Equiv.Perm (Fin p)) :
    TensorAlgebra.toClifford (Q := Q) (TensorAlgebra.omitPairedTprod x k hk π) =
      CliffordAlgebra.omitPairedProd Q x k hk π := by
  rw [TensorAlgebra.omitPairedTprod_def, TensorAlgebra.toClifford_tprod,
    CliffordAlgebra.omitPairedProd_def]
  rfl

end TensorAlgebra

namespace CliffordAlgebra

open _root_.CliffordAlgebra

section PairingCompositionAndSpecializations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- At `k = 0` and `π = 1`, `omitPairedProd` equals the full generator product
`(List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod`. -/
@[simp]
theorem omitPairedProd_zero_one (Q : QuadraticForm R M) {p : ℕ} (x : Fin p → M) :
    omitPairedProd Q x 0 (Nat.zero_le p) 1 = (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod := by
  have h := congrArg (TensorAlgebra.toClifford (Q := Q))
    (TensorAlgebra.omitPairedTprod_zero_one (R := R) x)
  rwa [TensorAlgebra.toClifford_omitPairedTprod, TensorAlgebra.toClifford_tprod] at h

/-- Explicit `k`-pairing permutation expansion of `CliffordAlgebra.bourbakiMap h` on an ordered
product `(List.ofFn (CliffordAlgebra.ι Q' ∘ x)).prod` of `p` Clifford generators (valid for all
`p : ℕ`; `Finset.Icc 1 (p / 2)` is empty for `p < 2` and runs over `1 ≤ k ≤ p / 2` for `2 ≤ p`). -/
theorem bourbakiMap_list_prod_ofFn_ι {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {p : ℕ} (x : Fin p → M) :
    bourbakiMap h (List.ofFn (CliffordAlgebra.ι Q' ∘ x)).prod =
      (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod +
        ∑ k ∈ (Finset.Icc 1 (p / 2)).attach,
          ∑ π : Equiv.Perm (Fin p) with TensorAlgebra.IsPairingPerm p k.1 π,
            (Equiv.Perm.sign π : R) •
              (∏ s : Fin k.1, F (x (π ⟨2 * s.1, by
                have := Finset.mem_Icc.mp k.2
                omega⟩)) (x (π ⟨2 * s.1 + 1, by
                have := Finset.mem_Icc.mp k.2
                omega⟩))) •
                omitPairedProd Q x k.1 (by
                  have := Finset.mem_Icc.mp k.2
                  omega) π := by
  have hsum := congrArg (TensorAlgebra.toClifford (Q := Q))
    (TensorAlgebra.bourbakiMap_tprod_eq_sum F p x)
  rw [TensorAlgebra.toClifford_bourbakiMap h, TensorAlgebra.toClifford_tprod,
    map_add, TensorAlgebra.toClifford_tprod, map_sum] at hsum
  refine hsum.trans (congrArg _ <| Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [map_smul, map_smul, TensorAlgebra.toClifford_omitPairedTprod]

/-- Composition law `λ̄_F ∘ₗ λ̄_G = λ̄_{F + G}` for `Q' = Q + F.toQuadraticMap` and
`Q'' = Q' + G.toQuadraticMap`. -/
theorem bourbakiMap_comp_bourbakiMap {Q Q' Q'' : QuadraticForm R M} {F G : BilinForm R M}
    (hF : Q' = Q + F.toQuadraticMap) (hG : Q'' = Q' + G.toQuadraticMap)
    (hFG : Q'' = Q + (F + G).toQuadraticMap := bourbakiMap.add_proof hF hG) :
    bourbakiMap hF ∘ₗ bourbakiMap hG = bourbakiMap hFG := by
  ext w
  obtain ⟨u, rfl⟩ := TensorAlgebra.toClifford_surjective Q'' w
  simp only [LinearMap.comp_apply]
  rw [← TensorAlgebra.toClifford_bourbakiMap hG, ← TensorAlgebra.toClifford_bourbakiMap hF,
    TensorAlgebra.bourbakiMap_bourbakiMap, TensorAlgebra.toClifford_bourbakiMap hFG]

/-- Pointwise composition law `λ̄_F (λ̄_G w) = λ̄_{F + G} w`. -/
theorem bourbakiMap_bourbakiMap {Q Q' Q'' : QuadraticForm R M} {F G : BilinForm R M}
    (hF : Q' = Q + F.toQuadraticMap) (hG : Q'' = Q' + G.toQuadraticMap)
    (hFG : Q'' = Q + (F + G).toQuadraticMap := bourbakiMap.add_proof hF hG)
    (w : CliffordAlgebra Q'') :
    bourbakiMap hF (bourbakiMap hG w) = bourbakiMap hFG w :=
  LinearMap.congr_fun (bourbakiMap_comp_bourbakiMap hF hG hFG) w

/-- Transitivity `(bourbakiEquiv hG).trans (bourbakiEquiv hF) = bourbakiEquiv hFG` of Bourbaki's
linear equivalences. -/
theorem bourbakiEquiv_trans {Q Q' Q'' : QuadraticForm R M} {F G : BilinForm R M}
    (hF : Q' = Q + F.toQuadraticMap) (hG : Q'' = Q' + G.toQuadraticMap)
    (hFG : Q'' = Q + (F + G).toQuadraticMap := bourbakiMap.add_proof hF hG) :
    (bourbakiEquiv hG).trans (bourbakiEquiv hF) = bourbakiEquiv hFG :=
  LinearEquiv.ext (bourbakiMap_bourbakiMap hF hG hFG)

/-- For the zero bilinear form, `bourbakiMap h0` is the identity linear map. -/
theorem bourbakiMap_zero {Q : QuadraticForm R M}
    (h0 : Q = Q + (0 : BilinForm R M).toQuadraticMap) :
    bourbakiMap h0 = LinearMap.id := by
  ext w
  obtain ⟨u, rfl⟩ := TensorAlgebra.toClifford_surjective Q w
  rw [← TensorAlgebra.toClifford_bourbakiMap h0, TensorAlgebra.bourbakiMap_zero,
    LinearMap.id_apply, LinearMap.id_apply]

/-- For the zero bilinear form, `bourbakiEquiv h0` is the reflexive linear equivalence. -/
theorem bourbakiEquiv_zero {Q : QuadraticForm R M}
    (h0 : Q = Q + (0 : BilinForm R M).toQuadraticMap) :
    bourbakiEquiv h0 = LinearEquiv.refl R (CliffordAlgebra Q) :=
  LinearEquiv.toLinearMap_inj.mp (bourbakiMap_zero h0)

/-- Inverse formula `(λ̄_F)⁻¹ = λ̄_{-F}` for `CliffordAlgebra.bourbakiEquiv`. -/
@[simp]
theorem bourbakiEquiv_symm {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    (bourbakiEquiv h).symm = bourbakiEquiv (F := -F) (bourbakiMap.symm_proof h) := by
  rw [bourbakiEquiv_def, changeFormEquiv_symm, bourbakiEquiv_def]

/-- Pointwise evaluation `(bourbakiEquiv h).symm w = bourbakiMap hsymm w`. -/
theorem bourbakiEquiv_symm_apply {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap)
    (hsymm : Q = Q' + (-F).toQuadraticMap := bourbakiMap.symm_proof h)
    (w : CliffordAlgebra Q) :
    (bourbakiEquiv h).symm w = bourbakiMap hsymm w := by
  rw [bourbakiEquiv_symm, bourbakiEquiv_apply]

/-- `CliffordAlgebra.bourbakiMap h` is bijective over every commutative ring `R`. -/
theorem bourbakiMap_bijective {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    Function.Bijective (bourbakiMap h) :=
  (bourbakiEquiv h).bijective

/-- `CliffordAlgebra.bourbakiMap h` is injective over every commutative ring `R`. -/
theorem bourbakiMap_injective {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    Function.Injective (bourbakiMap h) :=
  (bourbakiEquiv h).injective

/-- `CliffordAlgebra.bourbakiMap h` is surjective over every commutative ring `R`. -/
theorem bourbakiMap_surjective {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) :
    Function.Surjective (bourbakiMap h) :=
  (bourbakiEquiv h).surjective

/-! #### Cast-free specializations for `shiftQuad` and alternating bilinear forms -/

/-- Cast-free specialization of `CliffordAlgebra.bourbakiMap` from
`CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q)` to `CliffordAlgebra Q`. -/
def bourbakiShiftMap (Q : QuadraticForm R M) (F : BilinForm R M) :
    CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q) →ₗ[R] CliffordAlgebra Q :=
  bourbakiMap (LinearMap.BilinForm.shiftQuad_def F Q)

/-- Definitional unfolding of `CliffordAlgebra.bourbakiShiftMap`. -/
theorem bourbakiShiftMap_def (Q : QuadraticForm R M) (F : BilinForm R M) :
    bourbakiShiftMap Q F = bourbakiMap (LinearMap.BilinForm.shiftQuad_def F Q) := by
  rfl

/-- Cast-free specialization of `CliffordAlgebra.bourbakiEquiv` giving a linear equivalence
`CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q) ≃ₗ[R] CliffordAlgebra Q`. -/
def bourbakiShiftEquiv (Q : QuadraticForm R M) (F : BilinForm R M) :
    CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q) ≃ₗ[R] CliffordAlgebra Q :=
  bourbakiEquiv (LinearMap.BilinForm.shiftQuad_def F Q)

/-- Definitional unfolding of `CliffordAlgebra.bourbakiShiftEquiv`. -/
theorem bourbakiShiftEquiv_def (Q : QuadraticForm R M) (F : BilinForm R M) :
    bourbakiShiftEquiv Q F = bourbakiEquiv (LinearMap.BilinForm.shiftQuad_def F Q) := by
  rfl

/-- Applying `bourbakiShiftEquiv Q F` evaluates `bourbakiShiftMap Q F`. -/
@[simp, grind =]
theorem bourbakiShiftEquiv_apply (Q : QuadraticForm R M) (F : BilinForm R M)
    (u : CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q)) :
    bourbakiShiftEquiv Q F u = bourbakiShiftMap Q F u := by
  rfl

@[simp, grind =]
theorem bourbakiShiftMap_one (Q : QuadraticForm R M) (F : BilinForm R M) :
    bourbakiShiftMap Q F 1 = 1 :=
  bourbakiMap_one (LinearMap.BilinForm.shiftQuad_def F Q)

@[simp, grind =]
theorem bourbakiShiftMap_algebraMap (Q : QuadraticForm R M) (F : BilinForm R M) (r : R) :
    bourbakiShiftMap Q F (algebraMap R (CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q)) r) =
      algebraMap R (CliffordAlgebra Q) r :=
  bourbakiMap_algebraMap (LinearMap.BilinForm.shiftQuad_def F Q) r

@[simp, grind =]
theorem bourbakiShiftMap_ι (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    bourbakiShiftMap Q F (CliffordAlgebra.ι (LinearMap.BilinForm.shiftQuad F Q) x) =
      CliffordAlgebra.ι Q x :=
  bourbakiMap_ι (LinearMap.BilinForm.shiftQuad_def F Q) x

/-- Recursive left generator-product formula for `bourbakiShiftMap Q F`. -/
theorem bourbakiShiftMap_ι_mul (Q : QuadraticForm R M) (F : BilinForm R M) (x : M)
    (w : CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q)) :
    bourbakiShiftMap Q F (CliffordAlgebra.ι (LinearMap.BilinForm.shiftQuad F Q) x * w) =
      contractBilin Q F x (bourbakiShiftMap Q F w) +
        CliffordAlgebra.ι Q x * bourbakiShiftMap Q F w :=
  bourbakiMap_ι_mul (LinearMap.BilinForm.shiftQuad_def F Q) x w

/-- `bourbakiShiftMap Q F` commutes with `CliffordAlgebra.contractLeft f`. -/
theorem bourbakiShiftMap_contractLeft (Q : QuadraticForm R M) (F : BilinForm R M)
    (f : Module.Dual R M) (w : CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q)) :
    bourbakiShiftMap Q F (contractLeft f w) = contractLeft f (bourbakiShiftMap Q F w) :=
  bourbakiMap_contractLeft (LinearMap.BilinForm.shiftQuad_def F Q) f w

/-- `bourbakiShiftMap Q F` commutes with `CliffordAlgebra.involute`. -/
@[simp, grind =]
theorem bourbakiShiftMap_involute (Q : QuadraticForm R M) (F : BilinForm R M)
    (w : CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q)) :
    bourbakiShiftMap Q F (involute w) = involute (bourbakiShiftMap Q F w) :=
  bourbakiMap_involute (LinearMap.BilinForm.shiftQuad_def F Q) w

/-- `bourbakiShiftMap Q F` preserves `ℤ/2ℤ`-parity membership. -/
@[simp, grind =]
theorem bourbakiShiftMap_mem_evenOdd_iff (Q : QuadraticForm R M) (F : BilinForm R M)
    (i : ZMod 2) (w : CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q)) :
    bourbakiShiftMap Q F w ∈ evenOdd Q i ↔ w ∈ evenOdd (LinearMap.BilinForm.shiftQuad F Q) i :=
  bourbakiMap_mem_evenOdd_iff (LinearMap.BilinForm.shiftQuad_def F Q) i w

@[simp, grind =]
theorem bourbakiShiftEquiv_symm_one (Q : QuadraticForm R M) (F : BilinForm R M) :
    (bourbakiShiftEquiv Q F).symm 1 = 1 := by
  rw [bourbakiShiftEquiv_def, bourbakiEquiv_symm_apply, bourbakiMap_one]

@[simp, grind =]
theorem bourbakiShiftEquiv_symm_algebraMap (Q : QuadraticForm R M) (F : BilinForm R M) (r : R) :
    (bourbakiShiftEquiv Q F).symm (algebraMap R (CliffordAlgebra Q) r) =
      algebraMap R (CliffordAlgebra (LinearMap.BilinForm.shiftQuad F Q)) r := by
  rw [bourbakiShiftEquiv_def, bourbakiEquiv_symm_apply, bourbakiMap_algebraMap]

@[simp, grind =]
theorem bourbakiShiftEquiv_symm_ι (Q : QuadraticForm R M) (F : BilinForm R M) (x : M) :
    (bourbakiShiftEquiv Q F).symm (CliffordAlgebra.ι Q x) =
      CliffordAlgebra.ι (LinearMap.BilinForm.shiftQuad F Q) x := by
  rw [bourbakiShiftEquiv_def, bourbakiEquiv_symm_apply, bourbakiMap_ι]

/-- Recursive left generator-product formula for `(bourbakiShiftEquiv Q F).symm` (`λ̄_{-F}`). -/
theorem bourbakiShiftEquiv_symm_ι_mul (Q : QuadraticForm R M) (F : BilinForm R M) (x : M)
    (w : CliffordAlgebra Q) :
    (bourbakiShiftEquiv Q F).symm (CliffordAlgebra.ι Q x * w) =
      -contractBilin (LinearMap.BilinForm.shiftQuad F Q) F x ((bourbakiShiftEquiv Q F).symm w) +
        CliffordAlgebra.ι (LinearMap.BilinForm.shiftQuad F Q) x *
          (bourbakiShiftEquiv Q F).symm w := by
  rw [bourbakiShiftEquiv_def, bourbakiEquiv_symm_apply, bourbakiMap_ι_mul, contractBilin_apply,
    LinearMap.neg_apply, map_neg, LinearMap.neg_apply, ← contractBilin_apply,
    ← bourbakiEquiv_symm_apply]

/-- Auxiliary quadratic-form identity `Q = Q + A.toQuadraticMap` for an alternating bilinear form
`A : LinearMap.BilinForm R M`. -/
theorem bourbakiAltMap.alt_proof (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) :
    Q = Q + A.toQuadraticMap := by
  ext x
  simp [hA x]

/-- Vertical gauge endomorphism `λ̄_A : Module.End R (CliffordAlgebra Q)` induced on a single
Clifford fiber `CliffordAlgebra Q` by an alternating bilinear form `A`. -/
def bourbakiAltMap (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) :
    Module.End R (CliffordAlgebra Q) :=
  bourbakiMap (F := A) (bourbakiAltMap.alt_proof Q hA)

/-- Definitional unfolding of `CliffordAlgebra.bourbakiAltMap`. -/
theorem bourbakiAltMap_def (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) :
    bourbakiAltMap Q hA = bourbakiMap (F := A) (bourbakiAltMap.alt_proof Q hA) := by
  rfl

/-- Vertical gauge linear automorphism `λ̄_A : CliffordAlgebra Q ≃ₗ[R] CliffordAlgebra Q` induced by
an alternating bilinear form `A`. -/
def bourbakiAltEquiv (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) :
    CliffordAlgebra Q ≃ₗ[R] CliffordAlgebra Q :=
  bourbakiEquiv (F := A) (bourbakiAltMap.alt_proof Q hA)

/-- Definitional unfolding of `CliffordAlgebra.bourbakiAltEquiv`. -/
theorem bourbakiAltEquiv_def (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) :
    bourbakiAltEquiv Q hA = bourbakiEquiv (F := A) (bourbakiAltMap.alt_proof Q hA) := by
  rfl

/-- Applying `bourbakiAltEquiv Q hA` evaluates `bourbakiAltMap Q hA`. -/
@[simp, grind =]
theorem bourbakiAltEquiv_apply (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt)
    (u : CliffordAlgebra Q) :
    bourbakiAltEquiv Q hA u = bourbakiAltMap Q hA u := by
  rfl

@[simp, grind =]
theorem bourbakiAltMap_one (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) :
    bourbakiAltMap Q hA 1 = 1 :=
  bourbakiMap_one (bourbakiAltMap.alt_proof Q hA)

@[simp, grind =]
theorem bourbakiAltMap_algebraMap (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt)
    (r : R) :
    bourbakiAltMap Q hA (algebraMap R (CliffordAlgebra Q) r) =
      algebraMap R (CliffordAlgebra Q) r :=
  bourbakiMap_algebraMap (bourbakiAltMap.alt_proof Q hA) r

@[simp, grind =]
theorem bourbakiAltMap_ι (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) (x : M) :
    bourbakiAltMap Q hA (CliffordAlgebra.ι Q x) = CliffordAlgebra.ι Q x :=
  bourbakiMap_ι (bourbakiAltMap.alt_proof Q hA) x

/-- Recursive left generator-product formula for `bourbakiAltMap Q hA`. -/
theorem bourbakiAltMap_ι_mul (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) (x : M)
    (w : CliffordAlgebra Q) :
    bourbakiAltMap Q hA (CliffordAlgebra.ι Q x * w) =
      contractBilin Q A x (bourbakiAltMap Q hA w) +
        CliffordAlgebra.ι Q x * bourbakiAltMap Q hA w :=
  bourbakiMap_ι_mul (bourbakiAltMap.alt_proof Q hA) x w

/-- `bourbakiAltMap Q hA` commutes with `CliffordAlgebra.contractLeft f`. -/
theorem bourbakiAltMap_contractLeft (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt)
    (f : Module.Dual R M) (w : CliffordAlgebra Q) :
    bourbakiAltMap Q hA (contractLeft f w) = contractLeft f (bourbakiAltMap Q hA w) :=
  bourbakiMap_contractLeft (bourbakiAltMap.alt_proof Q hA) f w

/-- `bourbakiAltMap Q hA` commutes with `CliffordAlgebra.involute`. -/
@[simp, grind =]
theorem bourbakiAltMap_involute (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt)
    (w : CliffordAlgebra Q) :
    bourbakiAltMap Q hA (involute w) = involute (bourbakiAltMap Q hA w) :=
  bourbakiMap_involute (bourbakiAltMap.alt_proof Q hA) w

/-- `bourbakiAltMap Q hA` preserves `ℤ/2ℤ`-parity membership on `CliffordAlgebra Q`. -/
@[simp, grind =]
theorem bourbakiAltMap_mem_evenOdd_iff (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt)
    (i : ZMod 2) (w : CliffordAlgebra Q) :
    bourbakiAltMap Q hA w ∈ evenOdd Q i ↔ w ∈ evenOdd Q i :=
  bourbakiMap_mem_evenOdd_iff (bourbakiAltMap.alt_proof Q hA) i w

/-- Composition law `λ̄_A ∘ₗ λ̄_B = λ̄_{A + B}` for alternating bilinear forms `A, B`. -/
theorem bourbakiAltMap_comp_bourbakiAltMap (Q : QuadraticForm R M) {A B : BilinForm R M}
    (hA : A.IsAlt) (hB : B.IsAlt) (hAB : (A + B).IsAlt := hA.add hB) :
    bourbakiAltMap Q hA ∘ₗ bourbakiAltMap Q hB = bourbakiAltMap Q hAB :=
  bourbakiMap_comp_bourbakiMap (bourbakiAltMap.alt_proof Q hA) (bourbakiAltMap.alt_proof Q hB)
    (bourbakiAltMap.alt_proof Q hAB)

/-- Group homomorphism law `(bourbakiAltEquiv Q hB).trans (bourbakiAltEquiv Q hA)` for alternating
bilinear forms. -/
theorem bourbakiAltEquiv_trans (Q : QuadraticForm R M) {A B : BilinForm R M}
    (hA : A.IsAlt) (hB : B.IsAlt) (hAB : (A + B).IsAlt := hA.add hB) :
    (bourbakiAltEquiv Q hB).trans (bourbakiAltEquiv Q hA) = bourbakiAltEquiv Q hAB :=
  bourbakiEquiv_trans (bourbakiAltMap.alt_proof Q hA) (bourbakiAltMap.alt_proof Q hB)
    (bourbakiAltMap.alt_proof Q hAB)

/-- Inverse formula `(bourbakiAltEquiv Q hA).symm = bourbakiAltEquiv Q (-A)` for alternating
bilinear forms. -/
@[simp]
theorem bourbakiAltEquiv_symm (Q : QuadraticForm R M) {A : BilinForm R M} (hA : A.IsAlt) :
    (bourbakiAltEquiv Q hA).symm = bourbakiAltEquiv Q hA.neg := by
  ext w
  rw [bourbakiAltEquiv_def, bourbakiEquiv_symm_apply _ (bourbakiAltMap.alt_proof Q hA.neg),
    bourbakiAltEquiv_apply, bourbakiAltMap_def]

/-! #### Preservation of strictly upper-orthogonal generator products -/

/-- If `x : Fin n → M` satisfies `F (x i) (x j) = 0` whenever `i < j`, then
`CliffordAlgebra.bourbakiMap h` maps the ordered product of `x` in `CliffordAlgebra Q'` to the
ordered product of `x` in `CliffordAlgebra Q`. -/
theorem bourbakiMap_prod_ofFn_ι_of_lt_eq_zero {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {n : ℕ} (x : Fin n → M)
    (hF : ∀ i j : Fin n, i < j → F (x i) (x j) = 0) :
    bourbakiMap h (List.ofFn (CliffordAlgebra.ι Q' ∘ x)).prod =
      (List.ofFn (CliffordAlgebra.ι Q ∘ x)).prod := by
  rw [bourbakiMap_list_prod_ofFn_ι h x]
  suffices hz :
      (∑ k ∈ (Finset.Icc 1 (n / 2)).attach,
        ∑ π : Equiv.Perm (Fin n) with TensorAlgebra.IsPairingPerm n k.1 π,
          (Equiv.Perm.sign π : R) •
            (∏ s : Fin k.1, F (x (π ⟨2 * s.1, by
              have := Finset.mem_Icc.mp k.2
              omega⟩)) (x (π ⟨2 * s.1 + 1, by
              have := Finset.mem_Icc.mp k.2
              omega⟩))) •
              omitPairedProd Q x k.1 (by
                have := Finset.mem_Icc.mp k.2
                omega) π) = 0 by
    rw [hz, add_zero]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun π hπ ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
  have hpair := (TensorAlgebra.isPairingPerm_iff.mp (Finset.mem_filter.mp hπ).2).2.1
    ⟨0, by omega⟩
  have hprod0 :
      (∏ s : Fin k.1, F (x (π ⟨2 * s.1, by
        have := Finset.mem_Icc.mp k.2
        omega⟩)) (x (π ⟨2 * s.1 + 1, by
        have := Finset.mem_Icc.mp k.2
        omega⟩))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k.1)) (hF _ _ hpair)
  rw [hprod0, zero_smul, smul_zero]

/-- List-pairwise form: if `l : List M` satisfies `l.Pairwise (fun u v ↦ F u v = 0)`, then
`CliffordAlgebra.bourbakiMap h` maps `(l.map (CliffordAlgebra.ι Q')).prod` to
`(l.map (CliffordAlgebra.ι Q)).prod`. -/
theorem bourbakiMap_list_prod_map_ι_of_pairwise {Q Q' : QuadraticForm R M} {F : BilinForm R M}
    (h : Q' = Q + F.toQuadraticMap) {l : List M} (hl : l.Pairwise (fun u v ↦ F u v = 0)) :
    bourbakiMap h (l.map (CliffordAlgebra.ι Q')).prod =
      (l.map (CliffordAlgebra.ι Q)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    rw [bourbakiMap_ι_mul, ih hl.2, contractBilin_apply,
      contractLeft_prod_map_ι_eq_zero _ (fun m hm ↦ hl.1 m hm), zero_add]

end PairingCompositionAndSpecializations

end CliffordAlgebra

end BourbakiQuotientDescent

end Papers.arxiv_2103_09767
