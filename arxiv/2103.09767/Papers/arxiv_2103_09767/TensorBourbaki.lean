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
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tensor Algebra Operators, Parity Grading, and Bourbaki's Map

Given a commutative ring `R` and an `R`-module `M`, this module develops the graded operator
calculus on `TensorAlgebra R M` underlying Bourbaki's deformation theory of tensor and Clifford
algebras, formalizing Section 1 (through `\label{lem:par}` and pairing definitions) of Jadczyk
(`arXiv:2103.09767v4`, `main.tex`, lines 143–328):

1. **Grade involution, word reversal, and `ℤ₂`-parity (`TensorAlgebra.evenOdd`)**: pure-tensor
   and homogeneous-component formulas for `TensorAlgebra.involute` and `TensorAlgebra.reverse`,
   the `ZMod 2`-graded parity submodules `TensorAlgebra.evenOdd R M i`, internal direct-sum
   complementarity `evenOdd R M 0 ⊔ evenOdd R M 1 = ⊤` and
   `Disjoint (evenOdd R M 0) (evenOdd R M 1)`, and action of `involute` on even and odd elements.
2. **Creation and contraction operators (`lmulGen`, `contractLeft`, `contractBilin`)**: left
   generator multiplication `e_x`, the unique `ℤ₂`-graded antiderivation `i_f` associated to
   `f : Module.Dual R M`, its Koszul Leibniz rule, degree lowering, square-zero and
   anticommutation identities, explicit alternating pure-tensor contractions, and bilinear
   contractions `i_x^F`.
3. **Bourbaki's algebra lift `Λ_F` and linear equivalence `λ_F` (`bourbakiLift`, `bourbakiMap`,
   `bourbakiEquiv`)**: the universal lift of `x ↦ e_x + i_x^F`, graded commutation with `i_f`,
   the right radical `LinearMap.BilinForm.rightRadical` and right-radical subalgebra
   `TensorAlgebra.rightRadicalSubalgebra`, the cocycle action identity on the right-radical
   subalgebra, additivity `λ_F ∘ λ_G = λ_{F + G}`, invertibility with inverse `λ_{-F}`, parity
   preservation, degree vanishing above `p` and for opposite parity, and the pairing-permutation
   primitives `TensorAlgebra.IsPairingPerm` and `TensorAlgebra.omitPairedTprod`.

## Main declarations

- `LinearMap.BilinForm.rightRadical`, `LinearMap.BilinForm.IsAlt.eq_neg`.
- `TensorAlgebra.evenOdd`, `TensorAlgebra.instGradedMonoidEvenOdd`,
  `TensorAlgebra.instGradedAlgebraEvenOdd`, `TensorAlgebra.evenOdd_isCompl`,
  `TensorAlgebra.evenOdd_sup_eq_top`, `TensorAlgebra.evenOdd_disjoint`,
  `TensorAlgebra.involute_of_mem_pow_range_ι`, `TensorAlgebra.involute_prod_ofFn_ι`,
  `TensorAlgebra.reverse_prod_ofFn_ι`, `TensorAlgebra.involute_eq_self_of_mem_evenOdd_zero`,
  `TensorAlgebra.involute_eq_neg_of_mem_evenOdd_one`.
- `TensorAlgebra.lmulGen`, `TensorAlgebra.contractLeft`, `TensorAlgebra.contractLeft_unique`,
  `TensorAlgebra.contractBilin`.
- `TensorAlgebra.bourbakiLift`, `TensorAlgebra.rightRadicalSubalgebra`,
  `TensorAlgebra.bourbakiMap`, `TensorAlgebra.bourbakiEquiv`, `TensorAlgebra.gradedProj`,
  `TensorAlgebra.gradedProj_bourbakiMap_tprod_eq_zero_of_gt`,
  `TensorAlgebra.gradedProj_bourbakiMap_tprod_eq_zero_of_parity_ne`,
  `TensorAlgebra.IsPairingPerm`, `TensorAlgebra.omitPairedTprod`.

## Source correspondence

- `\label{sec:scl}`: `TensorAlgebra.exists_contractLeft_ι_ne_zero`.
- `\label{eq:alpha}`, `\label{eq:tau}`: `TensorAlgebra.involute_of_mem_pow_range_ι`,
  `TensorAlgebra.involute_prod_ofFn_ι`, `TensorAlgebra.reverse_prod_ofFn_ι`,
  `TensorAlgebra.evenOdd`, `TensorAlgebra.evenOdd_sup_eq_top`, `TensorAlgebra.evenOdd_disjoint`,
  `TensorAlgebra.involute_eq_self_of_mem_evenOdd_zero`,
  `TensorAlgebra.involute_eq_neg_of_mem_evenOdd_one`.
- `\label{sec:ops}`, `\label{prop:if}`, `\label{prop:if0}`, `\label{eq:if1}`, `\label{eq:if2a}`,
  `\label{eq:ift}`, `\label{eq:ifx1p}`: `TensorAlgebra.lmulGen`, `TensorAlgebra.contractLeft`,
  `TensorAlgebra.contractLeft_one`, `TensorAlgebra.lmulGen_comp_contractLeft_add`,
  `TensorAlgebra.contractLeft_unique`, `TensorAlgebra.contractLeft_ι_mul`,
  `TensorAlgebra.contractLeft_mul`, `TensorAlgebra.contractLeft_mem_pow_range_ι`,
  `TensorAlgebra.contractLeft_contractLeft`, `TensorAlgebra.contractLeft_comp_add_comm`,
  `TensorAlgebra.contractLeft_tprod_succ`, `TensorAlgebra.contractLeft_tprod`.
- `\label{def:ixf}`, `\label{eq:iFx0}`, `\label{prop:ixf1}`: `TensorAlgebra.contractBilin`,
  `TensorAlgebra.contractBilin_one`, `TensorAlgebra.contractBilin_ι_mul`,
  `TensorAlgebra.contractBilin_tprod_succ`, `TensorAlgebra.contractBilin_tprod`.
- `\label{eq:L1}`, `\label{eq:Lfxu}`, `\label{eq:L1p}`, `\label{eq:iFu}`, `\label{eq:LFG}`:
  `TensorAlgebra.bourbakiLift`, `TensorAlgebra.bourbakiLift_one`,
  `TensorAlgebra.bourbakiLift_ι_mul`, `TensorAlgebra.bourbakiLift_tprod`,
  `TensorAlgebra.contractLeft_comp_bourbakiLift`,
  `TensorAlgebra.contractLeft_comp_bourbakiLift_of_mem`,
  `LinearMap.BilinForm.rightRadical`, `TensorAlgebra.rightRadicalSubalgebra`,
  `TensorAlgebra.bourbakiLift_apply_bourbakiLift_of_mem_rightRadical`.
- `\label{eq:lf1}`, `\label{prop:7}`, `\label{eq:l1}`, `\label{eq:lb}`, `\label{eq:iii}`,
  `\label{eq:lbc0}`, `\label{lem:par}`: `TensorAlgebra.bourbakiMap`,
  `TensorAlgebra.bourbakiEquiv`, `TensorAlgebra.gradedProj`,
  `TensorAlgebra.gradedProj_bourbakiMap_tprod_eq_zero_of_gt`.

## Formalization notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2103_09767

open scoped DirectSum
open _root_.LinearMap (BilinForm)

/-! ### Bilinear right radical and alternating Gram matrices -/

namespace LinearMap.BilinForm

open _root_.LinearMap.BilinForm

section RightRadical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The right radical `{w ∈ M | ∀ v, G v w = 0}` of a bilinear form `G : BilinForm R M`, defined
as the kernel of `G.flip`. -/
def rightRadical (G : BilinForm R M) : Submodule R M :=
  LinearMap.ker G.flip

/-- Definitional unfolding of `LinearMap.BilinForm.rightRadical` as `LinearMap.ker G.flip`. -/
theorem rightRadical_def (G : BilinForm R M) : rightRadical G = LinearMap.ker G.flip :=
  rfl

/-- An element `w : M` belongs to `rightRadical G` if and only if `G v w = 0` for all `v : M`. -/
@[simp, grind =]
theorem mem_rightRadical {G : BilinForm R M} {w : M} :
    w ∈ rightRadical G ↔ ∀ v : M, G v w = 0 := by
  simp [rightRadical_def, LinearMap.ext_iff]

/-- A nondegenerate bilinear form has trivial right radical. -/
theorem rightRadical_eq_bot_of_nondegenerate {G : BilinForm R M} (hG : G.Nondegenerate) :
    rightRadical G = ⊥ :=
  eq_bot_iff.mpr fun w hw ↦ (hG.2 w (mem_rightRadical.mp hw)).symm ▸ zero_mem _

end RightRadical

section Alternating

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every alternating bilinear form `F` is skew-symmetric: `F x y = -F y x`. -/
theorem IsAlt.eq_neg {F : BilinForm R M} (hF : F.IsAlt) (x y : M) : F x y = -F y x :=
  neg_eq_iff_eq_neg.mp (hF.neg_eq x y)

end Alternating

end LinearMap.BilinForm

namespace TensorAlgebra

open _root_.TensorAlgebra

/-! ### Internal extensionality and homogeneous-component helpers -/

section Helpers

variable {R M E : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E]

private theorem linearMap_ext_tprod {L₁ L₂ : TensorAlgebra R M →ₗ[R] E}
    (h : ∀ (n : ℕ) (m : Fin n → M), L₁ (tprod R M n m) = L₂ (tprod R M n m)) : L₁ = L₂ := by
  ext x
  rw [← ofDirectSum_toDirectSum x]
  generalize toDirectSum x = y
  induction y using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | of d z =>
    induction z using PiTensorProduct.induction_on with
    | add u v hu hv => simp only [map_add, hu, hv]
    | smul_tprod r m =>
      rw [DirectSum.of_smul, map_smul, map_smul, map_smul, ofDirectSum_of_tprod, h]

private theorem linearMap_ext_one_ι_mul {L₁ L₂ : TensorAlgebra R M →ₗ[R] E}
    (h1 : L₁ 1 = L₂ 1)
    (hι : ∀ (x : M) (u : TensorAlgebra R M), L₁ u = L₂ u → L₁ (ι R x * u) = L₂ (ι R x * u)) :
    L₁ = L₂ := by
  have hlist : ∀ l : List M, L₁ (l.map (ι R)).prod = L₂ (l.map (ι R)).prod := by
    intro l
    induction l with
    | nil => simpa using h1
    | cons x xs ih => simpa only [List.map_cons, List.prod_cons] using hι x _ ih
  refine linearMap_ext_tprod fun n m ↦ ?_
  have hm := hlist (List.ofFn m)
  rwa [List.map_ofFn] at hm

end Helpers

/-! ### 1. Grade involution, word reversal, and `ℤ₂`-grading (`evenOdd`) -/

section EvenOdd

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every pure tensor word `tprod R M p x` lies in the `p`-th power of `(TensorAlgebra.ι R).range`.
-/
theorem tprod_mem_pow_range_ι (p : ℕ) (x : Fin p → M) :
    tprod R M p x ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p := by
  induction p with
  | zero =>
    rw [pow_zero]
    have h0 : tprod R M 0 x = 1 := by simp [tprod_apply]
    rw [h0]
    exact Submodule.one_le.mp le_rfl
  | succ p ih =>
    rw [pow_succ']
    have hcons : tprod R M (p + 1) x = ι R (x 0) * tprod R M p (x ∘ Fin.succ) := by
      simp [tprod_apply, List.ofFn_succ, Function.comp_def]
    rw [hcons]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self (ι R) (x 0)) (ih (x ∘ Fin.succ))

/-- On any homogeneous element `u` of degree `p`, the grade involution `TensorAlgebra.involute`
acts as multiplication by `(-1 : R) ^ p`. -/
theorem involute_of_mem_pow_range_ι {p : ℕ} {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    involute u = (-1 : R) ^ p • u := by
  induction hu using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i _ _ ihx ihy => simp [map_add, ihx, ihy, smul_add]
  | mem_mul m hm i x _ ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, involute_ι, ih, neg_mul, mul_smul_comm, pow_succ', mul_smul, ← neg_one_smul R,
      smul_smul, neg_one_mul]

/-- Pure-tensor generator-product form of `TensorAlgebra.involute`: applying `involute` to
`(List.ofFn fun i : Fin p ↦ ι R (x i)).prod` scales it by `(-1 : R) ^ p`. -/
theorem involute_prod_ofFn_ι (p : ℕ) (x : Fin p → M) :
    involute (List.ofFn fun i : Fin p ↦ ι R (x i)).prod =
      (-1 : R) ^ p • (List.ofFn fun i : Fin p ↦ ι R (x i)).prod :=
  involute_tprod p x

/-- Pure-tensor generator-product form of `TensorAlgebra.reverse`: applying `reverse` to
`(List.ofFn fun i : Fin p ↦ ι R (x i)).prod` reverses the factor order via `Fin.rev`. -/
theorem reverse_prod_ofFn_ι (p : ℕ) (x : Fin p → M) :
    reverse (List.ofFn fun i : Fin p ↦ ι R (x i)).prod =
      (List.ofFn fun i : Fin p ↦ ι R (x (Fin.rev i))).prod :=
  reverse_tprod p x

variable (R M) in
/-- The `ℤ₂`-parity submodules of `TensorAlgebra R M`: `evenOdd R M 0` is the even submodule and
`evenOdd R M 1` is the odd submodule, defined as the supremum of `(TensorAlgebra.ι R).range ^ p`
over `p : ℕ` with `(p : ZMod 2) = i`. -/
def evenOdd (i : ZMod 2) : Submodule R (TensorAlgebra R M) :=
  ⨆ j : { p : ℕ // (p : ZMod 2) = i },
    LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (j : ℕ)

/-- Definitional unfolding of `TensorAlgebra.evenOdd`. -/
theorem evenOdd_def (i : ZMod 2) :
    evenOdd R M i =
      ⨆ j : { p : ℕ // (p : ZMod 2) = i },
        LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (j : ℕ) :=
  rfl

/-- Every homogeneous piece `(TensorAlgebra.ι R).range ^ p` with `(p : ZMod 2) = i` is contained in
`evenOdd R M i`. -/
theorem pow_range_ι_le_evenOdd {p : ℕ} {i : ZMod 2} (hp : (p : ZMod 2) = i) :
    LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p ≤ evenOdd R M i :=
  le_iSup (fun j : { n : ℕ // (n : ZMod 2) = i } ↦
    LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (j : ℕ)) ⟨p, hp⟩

/-- The unit submodule `1` is contained in the even submodule `evenOdd R M 0`. -/
theorem one_le_evenOdd_zero : 1 ≤ evenOdd R M 0 :=
  (pow_zero (LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M))).ge.trans
    (pow_range_ι_le_evenOdd Nat.cast_zero)

/-- The generator submodule `(TensorAlgebra.ι R).range` is contained in `evenOdd R M 1`. -/
theorem range_ι_le_evenOdd_one :
    LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ≤ evenOdd R M 1 :=
  (pow_one (LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M))).ge.trans
    (pow_range_ι_le_evenOdd Nat.cast_one)

/-- Every generator `ι R m` lies in the odd submodule `evenOdd R M 1`. -/
theorem ι_mem_evenOdd_one (m : M) : ι R m ∈ evenOdd R M 1 :=
  range_ι_le_evenOdd_one (LinearMap.mem_range_self (ι R) m)

/-- Multiplication of `ℤ₂`-parity submodules adds parities in `ZMod 2`. -/
theorem evenOdd_mul_le (i j : ZMod 2) :
    evenOdd R M i * evenOdd R M j ≤ evenOdd R M (i + j) := by
  simp_rw [evenOdd_def, Submodule.iSup_eq_span, Submodule.span_mul_span]
  apply Submodule.span_mono
  simp_rw [Set.iUnion_mul, Set.mul_iUnion, Set.iUnion_subset_iff, Set.mul_subset_iff]
  rintro ⟨xi, rfl⟩ ⟨yi, rfl⟩ x hx y hy
  refine Set.mem_iUnion.mpr ⟨⟨xi + yi, Nat.cast_add xi yi⟩, ?_⟩
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

/-- Multiplicative `ZMod 2`-grading instance on `TensorAlgebra.evenOdd R M`. -/
instance instGradedMonoidEvenOdd : SetLike.GradedMonoid (evenOdd R M) where
  one_mem := Submodule.one_le.mp one_le_evenOdd_zero
  mul_mem _i _j _p _q hp hq := Submodule.mul_le.mp (evenOdd_mul_le _ _) _ hp _ hq

/-- Internal `ZMod 2`-graded algebra structure on `TensorAlgebra R M` via `evenOdd R M`. -/
instance instGradedAlgebraEvenOdd : GradedAlgebra (evenOdd R M) :=
  GradedAlgebra.ofAlgHom (evenOdd R M)
    (lift R
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(evenOdd R M i)) 1 ∘ₗ
        (ι R).codRestrict _ ι_mem_evenOdd_one))
    (by
      ext m
      dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        AlgHom.id_apply]
      rw [lift_ι_apply]
      change (DirectSum.coeAlgHom (evenOdd R M))
        (DirectSum.of (fun i ↦ ↥(evenOdd R M i)) 1 ⟨ι R m, ι_mem_evenOdd_one m⟩) = ι R m
      rw [DirectSum.coeAlgHom_of])
    (fun i' x' ↦ by
      obtain ⟨x', hx'⟩ := x'
      dsimp only
      induction hx' using Submodule.iSup_induction' with
      | mem j x hx =>
        obtain ⟨j, rfl⟩ := j
        dsimp only at hx
        induction hx using Submodule.pow_induction_on_left' with
        | algebraMap r =>
          rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
        | add x y k _ _ ihx ihy =>
          rw [map_add, ihx, ihy, ← map_add]; rfl
        | mem_mul m hm k x _ ih =>
          obtain ⟨v, rfl⟩ := hm
          rw [map_mul, ih, lift_ι_apply]
          change DirectSum.of (fun i ↦ ↥(evenOdd R M i)) 1 ⟨ι R v, ι_mem_evenOdd_one v⟩ *
              DirectSum.of (fun i ↦ ↥(evenOdd R M i)) (k : ZMod 2) _ = _
          rw [DirectSum.of_mul_of]
          refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext ?_ rfl)
          dsimp only [GradedMonoid.mk, Subtype.coe_mk]
          rw [Nat.succ_eq_add_one, add_comm, Nat.cast_add, Nat.cast_one]
      | zero =>
        rw [map_zero]
        exact (DFinsupp.single_eq_zero.mpr rfl).symm
      | add x y _ _ ihx ihy =>
        rw [map_add, ihx, ihy, ← map_add]; rfl)

/-- The even and odd submodules `evenOdd R M 0` and `evenOdd R M 1` are complementary in
`TensorAlgebra R M`. -/
theorem evenOdd_isCompl : IsCompl (evenOdd R M 0) (evenOdd R M 1) :=
  (DirectSum.Decomposition.isInternal (evenOdd R M)).isCompl zero_ne_one <|
    Set.ext fun x ↦ ⟨fun _ ↦ by fin_cases x; exacts [Or.inl rfl, Or.inr rfl], fun _ ↦ trivial⟩

/-- The even and odd submodules span the entire tensor algebra:
`evenOdd R M 0 ⊔ evenOdd R M 1 = ⊤`. -/
@[simp]
theorem evenOdd_sup_eq_top : evenOdd R M 0 ⊔ evenOdd R M 1 = ⊤ :=
  evenOdd_isCompl.sup_eq_top

/-- The even and odd submodules of `TensorAlgebra R M` have trivial intersection. -/
theorem evenOdd_disjoint : Disjoint (evenOdd R M 0) (evenOdd R M 1) :=
  evenOdd_isCompl.disjoint

/-- The grade involution `TensorAlgebra.involute` fixes every even element `u ∈ evenOdd R M 0`. -/
theorem involute_eq_self_of_mem_evenOdd_zero {u : TensorAlgebra R M} (hu : u ∈ evenOdd R M 0) :
    involute u = u := by
  induction hu using Submodule.iSup_induction' with
  | mem j x hx =>
    have heven : Even j.1 := (ZMod.natCast_eq_zero_iff_even).mp j.2
    rw [involute_of_mem_pow_range_ι hx, heven.neg_one_pow, one_smul]
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy]

/-- The grade involution `TensorAlgebra.involute` negates every odd element `u ∈ evenOdd R M 1`. -/
theorem involute_eq_neg_of_mem_evenOdd_one {u : TensorAlgebra R M} (hu : u ∈ evenOdd R M 1) :
    involute u = -u := by
  induction hu using Submodule.iSup_induction' with
  | mem j x hx =>
    have hnot_even : ¬ Even j.1 := by
      rw [← ZMod.natCast_eq_zero_iff_even, j.2]
      exact one_ne_zero
    have hodd : Odd j.1 := Nat.not_even_iff_odd.mp hnot_even
    rw [involute_of_mem_pow_range_ι hx, hodd.neg_one_pow, neg_one_smul]
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, neg_add]

end EvenOdd

/-! ### 2. Operators `e_x`, `i_f`, and `i_x^F` (`lmulGen`, `contractLeft`, `contractBilin`) -/

section Operators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left multiplication `e_x` on `TensorAlgebra R M` by a generator `ι R x`. -/
def lmulGen (x : M) : Module.End R (TensorAlgebra R M) :=
  LinearMap.mulLeft R (ι R x)

/-- Definitional unfolding of `TensorAlgebra.lmulGen` as `LinearMap.mulLeft R (ι R x)`. -/
theorem lmulGen_def (x : M) : lmulGen x = LinearMap.mulLeft R (ι R x) :=
  rfl

/-- Applying `lmulGen x` left-multiplies by `ι R x`. -/
@[simp, grind =]
theorem lmulGen_apply (x : M) (u : TensorAlgebra R M) : lmulGen x u = ι R x * u :=
  rfl

@[simp]
theorem lmulGen_zero : lmulGen (0 : M) = (0 : Module.End R (TensorAlgebra R M)) := by
  ext u; simp

theorem lmulGen_add (x y : M) : lmulGen (R := R) (x + y) = lmulGen x + lmulGen y := by
  ext u; simp [add_mul]

theorem lmulGen_smul (c : R) (x : M) : lmulGen (R := R) (c • x) = c • lmulGen x := by
  ext u; simp

/-- Left multiplication `lmulGen x` shifts homogeneous degree from `p` to `p + 1`. -/
theorem lmulGen_mem_pow_range_ι (x : M) {p : ℕ} {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    lmulGen x u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (p + 1) := by
  rw [lmulGen_apply, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self (ι R) x) hu

private def contractMatrixGen (f : Module.Dual R M) :
    M →ₗ[R] Matrix (Fin 2) (Fin 2) (TensorAlgebra R M) where
  toFun v :=
    Matrix.of ![![involute (ι R v), algebraMap R (TensorAlgebra R M) (f v)], ![0, ι R v]]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_smul]

private theorem contractMatrixLift_entries (f : Module.Dual R M) (u : TensorAlgebra R M) :
    lift R (contractMatrixGen f) u 0 0 = involute u ∧
      lift R (contractMatrixGen f) u 1 0 = 0 ∧
      lift R (contractMatrixGen f) u 1 1 = u := by
  induction u using TensorAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    simp [contractMatrixGen]
  | mul a b ha hb =>
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    simp
  | add a b ha hb =>
    simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

private theorem contractLeftFun_one (f : Module.Dual R M) :
    lift R (contractMatrixGen f) 1 0 1 = 0 := by
  rw [map_one]
  rfl

private theorem contractLeftFun_ι (f : Module.Dual R M) (x : M) :
    lift R (contractMatrixGen f) (ι R x) 0 1 = algebraMap R (TensorAlgebra R M) (f x) := by
  simp [contractMatrixGen]

private theorem contractLeftFun_mul (f : Module.Dual R M) (u v : TensorAlgebra R M) :
    lift R (contractMatrixGen f) (u * v) 0 1 =
      lift R (contractMatrixGen f) u 0 1 * v +
        involute u * lift R (contractMatrixGen f) v 0 1 := by
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two,
    (contractMatrixLift_entries f u).1, (contractMatrixLift_entries f v).2.2, add_comm]

private theorem contractLeftFun_ι_mul (f : Module.Dual R M) (x : M) (u : TensorAlgebra R M) :
    lift R (contractMatrixGen f) (ι R x * u) 0 1 =
      f x • u - ι R x * lift R (contractMatrixGen f) u 0 1 := by
  rw [contractLeftFun_mul, contractLeftFun_ι, involute_ι, ← Algebra.smul_def, neg_mul,
    sub_eq_add_neg]

private theorem contractLeftFun_add (f g : Module.Dual R M) (u : TensorAlgebra R M) :
    lift R (contractMatrixGen (f + g)) u 0 1 =
      lift R (contractMatrixGen f) u 0 1 + lift R (contractMatrixGen g) u 0 1 := by
  let L₁ : TensorAlgebra R M →ₗ[R] TensorAlgebra R M :=
    { toFun := fun w ↦ lift R (contractMatrixGen (f + g)) w 0 1
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  let L₂ : TensorAlgebra R M →ₗ[R] TensorAlgebra R M :=
    { toFun := fun w ↦ lift R (contractMatrixGen f) w 0 1 + lift R (contractMatrixGen g) w 0 1
      map_add' := fun a b ↦ by simp; abel
      map_smul' := fun c a ↦ by simp [smul_add] }
  have hext : L₁ = L₂ := linearMap_ext_one_ι_mul (by simp [L₁, L₂, contractLeftFun_one])
    fun x v ih ↦ by
      change lift R (contractMatrixGen (f + g)) (ι R x * v) 0 1 =
        lift R (contractMatrixGen f) (ι R x * v) 0 1 +
          lift R (contractMatrixGen g) (ι R x * v) 0 1
      change lift R (contractMatrixGen (f + g)) v 0 1 =
        lift R (contractMatrixGen f) v 0 1 + lift R (contractMatrixGen g) v 0 1 at ih
      rw [contractLeftFun_ι_mul, contractLeftFun_ι_mul, contractLeftFun_ι_mul, ih,
        LinearMap.add_apply, add_smul, mul_add]
      abel
  exact LinearMap.congr_fun hext u

private theorem contractLeftFun_smul (c : R) (f : Module.Dual R M) (u : TensorAlgebra R M) :
    lift R (contractMatrixGen (c • f)) u 0 1 = c • lift R (contractMatrixGen f) u 0 1 := by
  let L₁ : TensorAlgebra R M →ₗ[R] TensorAlgebra R M :=
    { toFun := fun w ↦ lift R (contractMatrixGen (c • f)) w 0 1
      map_add' := fun a b ↦ by rw [map_add, Matrix.add_apply]
      map_smul' := fun d a ↦ by rw [map_smul, Matrix.smul_apply]; rfl }
  let L₂ : TensorAlgebra R M →ₗ[R] TensorAlgebra R M :=
    { toFun := fun w ↦ c • lift R (contractMatrixGen f) w 0 1
      map_add' := fun a b ↦ by rw [map_add, Matrix.add_apply, smul_add]
      map_smul' := fun d a ↦ by rw [map_smul, Matrix.smul_apply, smul_comm]; rfl }
  have hext : L₁ = L₂ := linearMap_ext_one_ι_mul
    (by
      change lift R (contractMatrixGen (c • f)) 1 0 1 = c • lift R (contractMatrixGen f) 1 0 1
      rw [contractLeftFun_one, contractLeftFun_one, smul_zero])
    fun x v ih ↦ by
      change lift R (contractMatrixGen (c • f)) (ι R x * v) 0 1 =
        c • lift R (contractMatrixGen f) (ι R x * v) 0 1
      change lift R (contractMatrixGen (c • f)) v 0 1 =
        c • lift R (contractMatrixGen f) v 0 1 at ih
      rw [contractLeftFun_ι_mul, contractLeftFun_ι_mul, ih, LinearMap.smul_apply, smul_eq_mul,
        mul_smul_comm, smul_sub, smul_smul]
  exact LinearMap.congr_fun hext u

/-- Left contraction `i_f : Module.End R (TensorAlgebra R M)` associated linearly to a dual form
`f : Module.Dual R M`, defined as the `(0, 1)` entry of the upper-triangular `2 × 2` matrix lift
sending `v ↦ ![![involute (ι R v), algebraMap R _ (f v)], ![0, ι R v]]`. -/
def contractLeft : Module.Dual R M →ₗ[R] Module.End R (TensorAlgebra R M) where
  toFun f :=
    { toFun := fun u ↦
        lift R
          { toFun := fun v ↦ Matrix.of
              ![![involute (ι R v), algebraMap R (TensorAlgebra R M) (f v)], ![0, ι R v]]
            map_add' := fun v w ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
            map_smul' := fun c v ↦ by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_smul] }
          u 0 1
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  map_add' f g := LinearMap.ext fun u ↦ by exact contractLeftFun_add f g u
  map_smul' c f := LinearMap.ext fun u ↦ by exact contractLeftFun_smul c f u

/-- Definitional unfolding of `TensorAlgebra.contractLeft` on `(f, u)` as entry `(0, 1)` of the
`2 × 2` matrix algebra lift. -/
theorem contractLeft_def (f : Module.Dual R M) (u : TensorAlgebra R M) :
    contractLeft f u =
      lift R
        { toFun := fun v ↦ Matrix.of
            ![![involute (ι R v), algebraMap R (TensorAlgebra R M) (f v)], ![0, ι R v]]
          map_add' := fun v w ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
          map_smul' := fun c v ↦ by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_smul] }
        u 0 1 :=
  rfl

/-- Left contraction vanishes on `1 : TensorAlgebra R M`. -/
@[simp, grind =]
theorem contractLeft_one (f : Module.Dual R M) : contractLeft f 1 = 0 :=
  contractLeftFun_one f

/-- Left contraction vanishes on embedded scalars `algebraMap R (TensorAlgebra R M) r`. -/
@[simp, grind =]
theorem contractLeft_algebraMap (f : Module.Dual R M) (r : R) :
    contractLeft f (algebraMap R (TensorAlgebra R M) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, contractLeft_one, smul_zero]

/-- Left contraction on a generator `ι R x` evaluates `f x` inside scalars. -/
@[simp, grind =]
theorem contractLeft_ι (f : Module.Dual R M) (x : M) :
    contractLeft f (ι R x) = algebraMap R (TensorAlgebra R M) (f x) :=
  contractLeftFun_ι f x

/-- Over a field `K`, any nonzero vector `x : V` is separated by `contractLeft f (ι K x) ≠ 0` for
some linear functional `f : Module.Dual K V`. -/
theorem exists_contractLeft_ι_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x : V} (hx : x ≠ 0) :
    ∃ f : Module.Dual K V, contractLeft f (ι K x) ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (R := K) (V := V) hx
  exact ⟨f, by simpa using hf⟩

/-- Koszul graded Leibniz rule for `contractLeft f` on arbitrary products `u * v`. -/
theorem contractLeft_mul (f : Module.Dual R M) (u v : TensorAlgebra R M) :
    contractLeft f (u * v) = contractLeft f u * v + involute u * contractLeft f v :=
  contractLeftFun_mul f u v

/-- Recursive generator-product rule `i_f (ι x * u) = f x • u - ι x * i_f u`. -/
@[simp, grind =]
theorem contractLeft_ι_mul (f : Module.Dual R M) (x : M) (u : TensorAlgebra R M) :
    contractLeft f (ι R x * u) = f x • u - ι R x * contractLeft f u :=
  contractLeftFun_ι_mul f x u

/-- Canonical anticommutation `e_x ∘ i_f + i_f ∘ e_x = f(x) • id` on `TensorAlgebra R M`. -/
theorem lmulGen_comp_contractLeft_add (f : Module.Dual R M) (x : M) :
    lmulGen x ∘ₗ contractLeft f + contractLeft f ∘ₗ lmulGen x = f x • LinearMap.id := by
  ext u
  simp [contractLeft_ι_mul]

/-- Uniqueness of `contractLeft f`: any `R`-linear endomorphism `D` vanishing at `1` and satisfying
`e_x ∘ D + D ∘ e_x = f x • id` for all `x : M` equals `contractLeft f`. -/
theorem contractLeft_unique {f : Module.Dual R M} {D : Module.End R (TensorAlgebra R M)}
    (h1 : D 1 = 0)
    (hx : ∀ x : M, lmulGen x ∘ₗ D + D ∘ₗ lmulGen x = f x • LinearMap.id) :
    D = contractLeft f := by
  refine linearMap_ext_one_ι_mul (h1.trans (contractLeft_one f).symm) fun x u ih ↦ ?_
  have hDu := LinearMap.congr_fun (hx x) u
  simp only [LinearMap.add_apply, LinearMap.comp_apply, lmulGen_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at hDu
  rw [eq_sub_of_add_eq' hDu, ih, contractLeft_ι_mul]

/-- The grade involution `involute` anticommutes with `contractLeft f`. -/
@[simp, grind =]
theorem involute_contractLeft (f : Module.Dual R M) (u : TensorAlgebra R M) :
    involute (contractLeft f u) = -contractLeft f (involute u) := by
  have hext :
      involute.toLinearMap ∘ₗ contractLeft f = -(contractLeft f ∘ₗ involute.toLinearMap) := by
    refine linearMap_ext_one_ι_mul (by simp) fun x v ih ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.neg_apply] at ih ⊢
    rw [contractLeft_ι_mul, map_sub, map_smul, map_mul, involute_ι, ih, map_mul, involute_ι,
      neg_mul, mul_neg, sub_neg_eq_add]
    rw [show -(ι R x) * involute v = -(ι R x * involute v) from neg_mul _ _, map_neg,
      contractLeft_ι_mul, neg_sub]
    abel
  exact LinearMap.congr_fun hext u

/-- `contractLeft f` vanishes on the degree-`0` homogeneous piece `(TensorAlgebra.ι R).range ^ 0`.
-/
theorem contractLeft_pow_range_ι_zero (f : Module.Dual R M) {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ 0) :
    contractLeft f u = 0 := by
  rw [pow_zero] at hu
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu
  exact contractLeft_algebraMap f r

/-- `contractLeft f` maps homogeneous elements of degree `p + 1` into degree `p`. -/
theorem contractLeft_mem_pow_range_ι_succ (f : Module.Dual R M) {p : ℕ} {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (p + 1)) :
    contractLeft f u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p := by
  induction p generalizing u with
  | zero =>
    rw [pow_one] at hu
    rw [pow_zero]
    obtain ⟨x, rfl⟩ := hu
    rw [contractLeft_ι]
    exact Submodule.mem_one.mpr ⟨f x, rfl⟩
  | succ p ih =>
    rw [pow_succ'] at hu
    have hind : ∀ w ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) *
        LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (p + 1),
        contractLeft f w ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (p + 1) := by
      intro w hw
      refine Submodule.mul_induction_on' ?_ ?_ hw
      · rintro m ⟨x, rfl⟩ v hv
        rw [contractLeft_ι_mul]
        refine sub_mem (Submodule.smul_mem _ _ hv) ?_
        rw [pow_succ']
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self (ι R) x) (ih hv)
      · intro a _ b _ iha ihb
        rw [map_add]
        exact Submodule.add_mem _ iha ihb
    exact hind u hu

/-- For `1 ≤ p`, `contractLeft f` lowers homogeneous degree from `p` to `p - 1`. -/
theorem contractLeft_mem_pow_range_ι (f : Module.Dual R M) {p : ℕ} (hp : 1 ≤ p)
    {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    contractLeft f u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (p - 1) := by
  cases p with
  | zero => omega
  | succ q => exact contractLeft_mem_pow_range_ι_succ f hu

/-- Applying `contractLeft f` shifts `ℤ₂`-parity by `1` in `ZMod 2`. -/
theorem contractLeft_mem_evenOdd (f : Module.Dual R M) {i : ZMod 2} {u : TensorAlgebra R M}
    (hu : u ∈ evenOdd R M i) :
    contractLeft f u ∈ evenOdd R M (i + 1) := by
  induction hu using Submodule.iSup_induction' with
  | mem j x hx =>
    obtain ⟨p, rfl⟩ := j
    cases p with
    | zero =>
      rw [contractLeft_pow_range_ι_zero f hx]
      exact zero_mem _
    | succ q =>
      refine pow_range_ι_le_evenOdd ?_ (contractLeft_mem_pow_range_ι_succ f hx)
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, add_zero]
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy

/-- Square-zero property `i_f (i_f u) = 0` on elements. -/
@[simp]
theorem contractLeft_contractLeft (f : Module.Dual R M) (u : TensorAlgebra R M) :
    contractLeft f (contractLeft f u) = 0 := by
  have hext : contractLeft f ∘ₗ contractLeft f = 0 := by
    refine linearMap_ext_one_ι_mul (by simp) fun x v ih ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at ih ⊢
    rw [contractLeft_ι_mul, map_sub, map_smul, contractLeft_ι_mul, ih, mul_zero, sub_zero,
      sub_self]
  exact LinearMap.congr_fun hext u

/-- Square-zero property `i_f ∘ i_f = 0` in `Module.End R (TensorAlgebra R M)`. -/
@[simp]
theorem contractLeft_comp_self (f : Module.Dual R M) :
    contractLeft f ∘ₗ contractLeft f = 0 :=
  LinearMap.ext (contractLeft_contractLeft f)

/-- Anticommutativity `i_f ∘ i_g + i_g ∘ i_f = 0` for all `f, g : Module.Dual R M`. -/
theorem contractLeft_comp_add_comm (f g : Module.Dual R M) :
    contractLeft f ∘ₗ contractLeft g + contractLeft g ∘ₗ contractLeft f = 0 := by
  have h := contractLeft_comp_self (f + g)
  simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, contractLeft_comp_self, zero_add,
    add_zero] at h
  rwa [add_comm] at h

/-- Pointwise anticommutativity `i_f (i_g u) = -i_g (i_f u)` for all `f, g : Module.Dual R M`. -/
theorem contractLeft_anticomm (f g : Module.Dual R M) (u : TensorAlgebra R M) :
    contractLeft f (contractLeft g u) = -contractLeft g (contractLeft f u) :=
  eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (contractLeft_comp_add_comm f g) u)

/-- Explicit alternating contraction formula on a product of generator list elements. -/
theorem contractLeft_list_prod_map_ι (f : Module.Dual R M) :
    ∀ l : List M,
      contractLeft f (l.map (ι R)).prod =
        ∑ i : Fin l.length,
          ((-1 : R) ^ (i : ℕ) * f l[i]) • ((l.eraseIdx (i : ℕ)).map (ι R)).prod
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, contractLeft_ι_mul, List.length_cons]
    rw [Fin.sum_univ_succ, contractLeft_list_prod_map_ι f xs, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, List.eraseIdx_zero, List.tail_cons, Fin.val_succ,
      List.eraseIdx_cons_succ, List.map_cons, List.prod_cons]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', neg_one_mul, neg_mul, neg_smul, mul_smul_comm]
    rfl

/-- Explicit alternating contraction formula on pure tensor words `tprod R M p v` for arbitrary
`p : ℕ`. -/
theorem contractLeft_tprod (f : Module.Dual R M) (p : ℕ) (v : Fin p → M) :
    contractLeft f (tprod R M p v) =
      ∑ i : Fin p,
        ((-1 : R) ^ (i : ℕ) * f (v i)) • (((List.ofFn v).eraseIdx (i : ℕ)).map (ι R)).prod := by
  have h := contractLeft_list_prod_map_ι f (List.ofFn v)
  rw [List.map_ofFn] at h
  refine h.trans ?_
  refine Finset.sum_equiv (finCongr (List.length_ofFn (f := v))) (by simp) fun i _ ↦ ?_
  simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_ofFn]
  rfl

/-- Explicit alternating contraction formula on `tprod R M (p + 1) v` via `Fin.succAbove`. -/
theorem contractLeft_tprod_succ (f : Module.Dual R M) (p : ℕ) (v : Fin (p + 1) → M) :
    contractLeft f (tprod R M (p + 1) v) =
      ∑ i : Fin (p + 1), ((-1 : R) ^ (i : ℕ) * f (v i)) • tprod R M p (v ∘ i.succAbove) := by
  rw [contractLeft_tprod]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  have herase : (List.ofFn v).eraseIdx (i : ℕ) = List.ofFn (v ∘ i.succAbove) := by
    refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
    · simp only [List.length_eraseIdx, List.length_ofFn, Fin.isLt, ↓reduceIte,
        Nat.add_sub_cancel]
    · simp only [List.getElem_eraseIdx, List.getElem_ofFn, Function.comp_apply, Fin.succAbove,
        Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> rfl
  rw [herase, List.map_ofFn, tprod_apply]
  rfl

/-- Bilinear left contraction `i_x^F = contractLeft ∘ₗ F` associated to a bilinear form
`F : LinearMap.BilinForm R M`. -/
def contractBilin (F : LinearMap.BilinForm R M) : M →ₗ[R] Module.End R (TensorAlgebra R M) :=
  contractLeft.comp F

/-- Definitional unfolding of `TensorAlgebra.contractBilin` as `contractLeft.comp F`. -/
theorem contractBilin_def (F : LinearMap.BilinForm R M) : contractBilin F = contractLeft.comp F :=
  rfl

/-- Applying `contractBilin F` at `x : M` yields `contractLeft (F x)`. -/
theorem contractBilin_eq_contractLeft (F : LinearMap.BilinForm R M) (x : M) :
    contractBilin F x = contractLeft (F x) :=
  rfl

/-- `contractBilin F x` vanishes on `1 : TensorAlgebra R M`. -/
@[simp, grind =]
theorem contractBilin_one (F : LinearMap.BilinForm R M) (x : M) : contractBilin F x 1 = 0 :=
  contractLeft_one (F x)

/-- `contractBilin F x` vanishes on embedded scalars. -/
@[simp, grind =]
theorem contractBilin_algebraMap (F : LinearMap.BilinForm R M) (x : M) (r : R) :
    contractBilin F x (algebraMap R (TensorAlgebra R M) r) = 0 :=
  contractLeft_algebraMap (F x) r

/-- `contractBilin F x` on a generator `ι R y` equals `algebraMap R _ (F x y)`. -/
@[simp, grind =]
theorem contractBilin_ι (F : LinearMap.BilinForm R M) (x y : M) :
    contractBilin F x (ι R y) = algebraMap R (TensorAlgebra R M) (F x y) :=
  contractLeft_ι (F x) y

/-- Recursive generator-product rule `i_x^F (ι y * w) = F x y • w - ι y * i_x^F w`. -/
@[simp, grind =]
theorem contractBilin_ι_mul (F : LinearMap.BilinForm R M) (x y : M) (w : TensorAlgebra R M) :
    contractBilin F x (ι R y * w) = F x y • w - ι R y * contractBilin F x w :=
  contractLeft_ι_mul (F x) y w

@[simp]
theorem contractBilin_zero_left (x : M) :
    contractBilin (0 : LinearMap.BilinForm R M) x = 0 := by
  simp [contractBilin_def]

theorem contractBilin_add_left (F G : LinearMap.BilinForm R M) (x : M) :
    contractBilin (F + G) x = contractBilin F x + contractBilin G x := by
  simp [contractBilin_def]

/-- Explicit alternating contraction formula for `contractBilin F x` on `tprod R M n y`. -/
theorem contractBilin_tprod (F : LinearMap.BilinForm R M) (x : M) (n : ℕ) (y : Fin n → M) :
    contractBilin F x (tprod R M n y) =
      ∑ j : Fin n,
        ((-1 : R) ^ (j : ℕ) * F x (y j)) • (((List.ofFn y).eraseIdx (j : ℕ)).map (ι R)).prod :=
  contractLeft_tprod (F x) n y

/-- Explicit alternating contraction formula for `contractBilin F x` on `tprod R M (n + 1) y` via
`Fin.succAbove`. -/
theorem contractBilin_tprod_succ (F : LinearMap.BilinForm R M) (x : M) (n : ℕ)
    (y : Fin (n + 1) → M) :
    contractBilin F x (tprod R M (n + 1) y) =
      ∑ j : Fin (n + 1), ((-1 : R) ^ (j : ℕ) * F x (y j)) • tprod R M n (y ∘ j.succAbove) :=
  contractLeft_tprod_succ (F x) n y

end Operators

/-! ### 3. Bourbaki's maps `Λ_F` and `λ_F` (`bourbakiLift`, `bourbakiMap`, `bourbakiEquiv`) -/

section BourbakiMaps

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Bourbaki's algebra homomorphism `Λ_F : TensorAlgebra R M →ₐ[R] Module.End R (TensorAlgebra R M)`
lifting `x ↦ lmulGen x + contractBilin F x`. -/
def bourbakiLift (F : LinearMap.BilinForm R M) :
    TensorAlgebra R M →ₐ[R] Module.End R (TensorAlgebra R M) :=
  lift R (((Algebra.lmul R (TensorAlgebra R M)).toLinearMap ∘ₗ ι R) + contractBilin F)

/-- Definitional unfolding of `TensorAlgebra.bourbakiLift`. -/
theorem bourbakiLift_def (F : LinearMap.BilinForm R M) :
    bourbakiLift F =
      lift R (((Algebra.lmul R (TensorAlgebra R M)).toLinearMap ∘ₗ ι R) + contractBilin F) :=
  rfl

/-- `bourbakiLift F` maps `1` to `LinearMap.id`. -/
theorem bourbakiLift_one (F : LinearMap.BilinForm R M) : bourbakiLift F 1 = LinearMap.id :=
  map_one (bourbakiLift F)

/-- `bourbakiLift F` maps multiplication to linear-map composition. -/
theorem bourbakiLift_mul (F : LinearMap.BilinForm R M) (u v : TensorAlgebra R M) :
    bourbakiLift F (u * v) = bourbakiLift F u ∘ₗ bourbakiLift F v :=
  map_mul (bourbakiLift F) u v

/-- `bourbakiLift F` maps each generator `ι R x` to `lmulGen x + contractBilin F x`. -/
@[simp, grind =]
theorem bourbakiLift_ι (F : LinearMap.BilinForm R M) (x : M) :
    bourbakiLift F (ι R x) = lmulGen x + contractBilin F x :=
  lift_ι_apply _ x

/-- Left generator-product formula `Λ_F (ι x * u) = (e_x + i_x^F) ∘ Λ_F u`. -/
theorem bourbakiLift_ι_mul (F : LinearMap.BilinForm R M) (x : M) (u : TensorAlgebra R M) :
    bourbakiLift F (ι R x * u) = (lmulGen x + contractBilin F x) ∘ₗ bourbakiLift F u := by
  rw [bourbakiLift_mul, bourbakiLift_ι]

/-- Product expansion of `bourbakiLift F` on a list of generators. -/
theorem bourbakiLift_list_prod_map_ι (F : LinearMap.BilinForm R M) (l : List M) :
    bourbakiLift F (l.map (ι R)).prod = (l.map fun x ↦ lmulGen x + contractBilin F x).prod := by
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  exact bourbakiLift_ι F x

/-- Product expansion of `bourbakiLift F` on a pure tensor word `tprod R M p x`. -/
theorem bourbakiLift_tprod (F : LinearMap.BilinForm R M) (p : ℕ) (x : Fin p → M) :
    bourbakiLift F (tprod R M p x) =
      (List.ofFn fun i : Fin p ↦ lmulGen (x i) + contractBilin F (x i)).prod := by
  have h := bourbakiLift_list_prod_map_ι F (List.ofFn x)
  rwa [List.map_ofFn, List.map_ofFn] at h

/-- Koszul graded commutation of `contractLeft f` with `bourbakiLift F u` for arbitrary
`u : TensorAlgebra R M`: `i_f ∘ Λ_F(u) = Λ_F(i_f u) + Λ_F(involute u) ∘ i_f`. -/
theorem contractLeft_comp_bourbakiLift (F : LinearMap.BilinForm R M) (f : Module.Dual R M)
    (u : TensorAlgebra R M) :
    contractLeft f ∘ₗ bourbakiLift F u =
      bourbakiLift F (contractLeft f u) + bourbakiLift F (involute u) ∘ₗ contractLeft f := by
  induction u using TensorAlgebra.induction with
  | algebraMap r =>
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  | ι x =>
    rw [bourbakiLift_ι, contractLeft_ι, involute_ι, AlgHom.commutes, map_neg, LinearMap.comp_add,
      Algebra.algebraMap_eq_smul_one]
    have h1 := eq_sub_of_add_eq' (lmulGen_comp_contractLeft_add f x)
    have h2 := eq_neg_of_add_eq_zero_left (contractLeft_comp_add_comm f (F x))
    rw [h1, contractBilin_eq_contractLeft, h2]
    ext v
    simp [Module.End.one_eq_id]
    abel
  | mul a b ha hb =>
    rw [bourbakiLift_mul, ← LinearMap.comp_assoc, ha, LinearMap.add_comp, LinearMap.comp_assoc,
      hb, LinearMap.comp_add, ← LinearMap.comp_assoc, ← bourbakiLift_mul, ← bourbakiLift_mul,
      ← bourbakiLift_mul, ← map_mul, ← add_assoc, ← map_add, contractLeft_mul]
  | add a b ha hb =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
    abel

/-- Homogeneous graded commutation `i_f ∘ Λ_F(u) = Λ_F(i_f u) + (-1)^p • (Λ_F(u) ∘ i_f)` for
`u ∈ (TensorAlgebra.ι R).range ^ p`. -/
theorem contractLeft_comp_bourbakiLift_of_mem (F : LinearMap.BilinForm R M) (f : Module.Dual R M)
    {p : ℕ} {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    contractLeft f ∘ₗ bourbakiLift F u =
      bourbakiLift F (contractLeft f u) + (-1 : R) ^ p • (bourbakiLift F u ∘ₗ contractLeft f) := by
  rw [contractLeft_comp_bourbakiLift, involute_of_mem_pow_range_ι hu, map_smul,
    LinearMap.smul_comp]

/-- The subalgebra `T(Rad_R(G)) ⊆ TensorAlgebra R M` generated by the image of `G.rightRadical`
under `TensorAlgebra.ι R`. -/
def rightRadicalSubalgebra (G : LinearMap.BilinForm R M) : Subalgebra R (TensorAlgebra R M) :=
  Algebra.adjoin R (ι R '' (LinearMap.BilinForm.rightRadical G : Set M))

/-- Definitional unfolding of `TensorAlgebra.rightRadicalSubalgebra`. -/
theorem rightRadicalSubalgebra_def (G : LinearMap.BilinForm R M) :
    rightRadicalSubalgebra G =
      Algebra.adjoin R (ι R '' (LinearMap.BilinForm.rightRadical G : Set M)) :=
  rfl

/-- `rightRadicalSubalgebra G` coincides with the range of
`TensorAlgebra.map G.rightRadical.subtype`. -/
theorem rightRadicalSubalgebra_eq_range_map (G : LinearMap.BilinForm R M) :
    rightRadicalSubalgebra G =
      (TensorAlgebra.map (LinearMap.BilinForm.rightRadical G).subtype).range := by
  rw [rightRadicalSubalgebra_def, map_def, range_lift]
  change Algebra.adjoin R (ι R '' (LinearMap.BilinForm.rightRadical G : Set M)) =
    Algebra.adjoin R (Set.range (fun x : LinearMap.BilinForm.rightRadical G ↦ ι R x.1))
  rw [Set.range_comp', Subtype.range_coe_subtype]
  rfl

/-- When `G.rightRadical = ⊥`, `rightRadicalSubalgebra G` reduces to the scalar subalgebra `⊥`. -/
theorem rightRadicalSubalgebra_eq_bot_of_rightRadical_eq_bot {G : LinearMap.BilinForm R M}
    (hG : LinearMap.BilinForm.rightRadical G = ⊥) :
    rightRadicalSubalgebra G = ⊥ := by
  rw [rightRadicalSubalgebra_def, hG]
  simp

/-- When `G` is nondegenerate, `rightRadicalSubalgebra G` reduces to the scalar subalgebra `⊥`. -/
theorem rightRadicalSubalgebra_eq_bot_of_nondegenerate {G : LinearMap.BilinForm R M}
    (hG : G.Nondegenerate) :
    rightRadicalSubalgebra G = ⊥ :=
  rightRadicalSubalgebra_eq_bot_of_rightRadical_eq_bot
    (LinearMap.BilinForm.rightRadical_eq_bot_of_nondegenerate hG)

private theorem contractBilin_eq_zero_of_mem_rightRadicalSubalgebra {G : LinearMap.BilinForm R M}
    {w : TensorAlgebra R M} (hw : w ∈ rightRadicalSubalgebra G) (x : M) :
    contractBilin G x w = 0 := by
  let S : Subalgebra R (TensorAlgebra R M) :=
    { carrier := { z | ∀ y : M, contractBilin G y z = 0 }
      mul_mem' := fun {a b} ha hb y ↦ by
        rw [contractBilin_eq_contractLeft, contractLeft_mul]
        have ha' := ha y
        have hb' := hb y
        rw [contractBilin_eq_contractLeft] at ha' hb'
        rw [ha', hb', zero_mul, mul_zero, add_zero]
      one_mem' := fun y ↦ contractBilin_one G y
      add_mem' := fun {a b} ha hb y ↦ by rw [map_add, ha y, hb y, add_zero]
      zero_mem' := fun y ↦ map_zero _
      algebraMap_mem' := fun r y ↦ contractBilin_algebraMap G y r }
  have hle : rightRadicalSubalgebra G ≤ S := by
    rw [rightRadicalSubalgebra_def, Algebra.adjoin_le_iff]
    rintro _ ⟨z, hz, rfl⟩ y
    rw [contractBilin_ι, LinearMap.BilinForm.mem_rightRadical.mp hz y, map_zero]
  exact hle hw x

/-- Action cocycle identity `Λ_F (Λ_G u v) w = Λ_{F + G} u (Λ_F v w)` for all `u, v` and all
`w ∈ rightRadicalSubalgebra G`. -/
theorem bourbakiLift_apply_bourbakiLift_of_mem_rightRadical (F G : LinearMap.BilinForm R M)
    (u v : TensorAlgebra R M) {w : TensorAlgebra R M} (hw : w ∈ rightRadicalSubalgebra G) :
    bourbakiLift F (bourbakiLift G u v) w = bourbakiLift (F + G) u (bourbakiLift F v w) := by
  induction u using TensorAlgebra.induction generalizing v with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | ι x =>
    rw [bourbakiLift_ι, bourbakiLift_ι, LinearMap.add_apply, map_add, LinearMap.add_apply,
      lmulGen_apply, bourbakiLift_ι_mul, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.add_apply, contractBilin_add_left, LinearMap.add_apply]
    have hcomm := LinearMap.congr_fun (contractLeft_comp_bourbakiLift F (G x) v) w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, ← contractBilin_eq_contractLeft] at hcomm
    rw [contractBilin_eq_zero_of_mem_rightRadicalSubalgebra hw x, map_zero, add_zero] at hcomm
    rw [← hcomm, add_assoc]
  | mul a b ha hb =>
    rw [bourbakiLift_mul, LinearMap.comp_apply, ha (bourbakiLift G b v), hb v, bourbakiLift_mul,
      LinearMap.comp_apply]
  | add a b ha hb =>
    simp [ha v, hb v]

/-- Bourbaki's linear map `λ_F : Module.End R (TensorAlgebra R M)`, defined by `λ_F(u) = Λ_F(u)(1)`.
-/
def bourbakiMap (F : LinearMap.BilinForm R M) : Module.End R (TensorAlgebra R M) where
  toFun u := bourbakiLift F u 1
  map_add' u v := by simp
  map_smul' c u := by simp

/-- Definitional unfolding of `TensorAlgebra.bourbakiMap` as `bourbakiLift F u 1`. -/
theorem bourbakiMap_def (F : LinearMap.BilinForm R M) (u : TensorAlgebra R M) :
    bourbakiMap F u = bourbakiLift F u 1 :=
  rfl

/-- `bourbakiMap F` fixes `1 : TensorAlgebra R M`. -/
@[simp, grind =]
theorem bourbakiMap_one (F : LinearMap.BilinForm R M) : bourbakiMap F 1 = 1 := by
  simp [bourbakiMap_def]

/-- `bourbakiMap F` fixes every embedded scalar `algebraMap R (TensorAlgebra R M) r`. -/
@[simp, grind =]
theorem bourbakiMap_algebraMap (F : LinearMap.BilinForm R M) (r : R) :
    bourbakiMap F (algebraMap R (TensorAlgebra R M) r) = algebraMap R (TensorAlgebra R M) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, bourbakiMap_one]

/-- `bourbakiMap F` fixes every generator `ι R x`. -/
@[simp, grind =]
theorem bourbakiMap_ι (F : LinearMap.BilinForm R M) (x : M) :
    bourbakiMap F (ι R x) = ι R x := by
  simp [bourbakiMap_def]

/-- Recursive generator-product rule `λ_F (ι x * u) = i_x^F (λ_F u) + ι x * λ_F u`. -/
theorem bourbakiMap_ι_mul (F : LinearMap.BilinForm R M) (x : M) (u : TensorAlgebra R M) :
    bourbakiMap F (ι R x * u) = contractBilin F x (bourbakiMap F u) + ι R x * bourbakiMap F u := by
  rw [bourbakiMap_def, bourbakiLift_ι_mul, LinearMap.comp_apply, LinearMap.add_apply, lmulGen_apply,
    ← bourbakiMap_def, add_comm]

/-- `bourbakiMap F` commutes with `contractLeft f` as linear endomorphisms. -/
theorem bourbakiMap_comp_contractLeft (F : LinearMap.BilinForm R M) (f : Module.Dual R M) :
    bourbakiMap F ∘ₗ contractLeft f = contractLeft f ∘ₗ bourbakiMap F := by
  ext u
  have h := LinearMap.congr_fun (contractLeft_comp_bourbakiLift F f u) 1
  simpa [bourbakiMap_def] using h.symm

/-- `bourbakiMap F` commutes with `contractLeft f` on elements. -/
theorem bourbakiMap_contractLeft (F : LinearMap.BilinForm R M) (f : Module.Dual R M)
    (u : TensorAlgebra R M) :
    bourbakiMap F (contractLeft f u) = contractLeft f (bourbakiMap F u) :=
  LinearMap.congr_fun (bourbakiMap_comp_contractLeft F f) u

/-- `bourbakiMap F` commutes with `contractBilin G x` on elements. -/
theorem bourbakiMap_contractBilin (F G : LinearMap.BilinForm R M) (x : M)
    (u : TensorAlgebra R M) :
    bourbakiMap F (contractBilin G x u) = contractBilin G x (bourbakiMap F u) :=
  bourbakiMap_contractLeft F (G x) u

/-- Composition law `λ_F ∘ λ_G = λ_{F + G}` for bilinear forms `F` and `G`. -/
theorem bourbakiMap_comp_bourbakiMap (F G : LinearMap.BilinForm R M) :
    bourbakiMap F ∘ₗ bourbakiMap G = bourbakiMap (F + G) := by
  ext u
  have h := bourbakiLift_apply_bourbakiLift_of_mem_rightRadical F G u 1
    (one_mem (rightRadicalSubalgebra G))
  simpa [bourbakiMap_def] using h

/-- Pointwise composition law `λ_F (λ_G u) = λ_{F + G} u`. -/
theorem bourbakiMap_bourbakiMap (F G : LinearMap.BilinForm R M) (u : TensorAlgebra R M) :
    bourbakiMap F (bourbakiMap G u) = bourbakiMap (F + G) u :=
  LinearMap.congr_fun (bourbakiMap_comp_bourbakiMap F G) u

/-- For the zero bilinear form, `bourbakiMap 0` is the identity endomorphism. -/
@[simp]
theorem bourbakiMap_zero : bourbakiMap (0 : LinearMap.BilinForm R M) = LinearMap.id := by
  have hlift : bourbakiLift (0 : LinearMap.BilinForm R M) = Algebra.lmul R (TensorAlgebra R M) := by
    ext x
    simp
  ext u
  simp [bourbakiMap_def, hlift]

/-- Bourbaki's map `λ_F` packaged as an `R`-linear self-equivalence of `TensorAlgebra R M` with
inverse `λ_{-F}`. -/
def bourbakiEquiv (F : LinearMap.BilinForm R M) : TensorAlgebra R M ≃ₗ[R] TensorAlgebra R M :=
  LinearEquiv.ofLinearMap (bourbakiMap F) (bourbakiMap (-F))
    (by rw [bourbakiMap_comp_bourbakiMap, add_neg_cancel, bourbakiMap_zero])
    (by rw [bourbakiMap_comp_bourbakiMap, neg_add_cancel, bourbakiMap_zero])

/-- Definitional unfolding of `TensorAlgebra.bourbakiEquiv`. -/
theorem bourbakiEquiv_def (F : LinearMap.BilinForm R M) :
    bourbakiEquiv F =
      LinearEquiv.ofLinearMap (bourbakiMap F) (bourbakiMap (-F))
        (by rw [bourbakiMap_comp_bourbakiMap, add_neg_cancel, bourbakiMap_zero])
        (by rw [bourbakiMap_comp_bourbakiMap, neg_add_cancel, bourbakiMap_zero]) :=
  rfl

/-- Applying `bourbakiEquiv F` to `u` equals `bourbakiMap F u`. -/
@[simp, grind =]
theorem bourbakiEquiv_apply (F : LinearMap.BilinForm R M) (u : TensorAlgebra R M) :
    bourbakiEquiv F u = bourbakiMap F u :=
  rfl

/-- Applying `(bourbakiEquiv F).symm` to `u` equals `bourbakiMap (-F) u`. -/
@[simp, grind =]
theorem bourbakiEquiv_symm_apply (F : LinearMap.BilinForm R M) (u : TensorAlgebra R M) :
    (bourbakiEquiv F).symm u = bourbakiMap (-F) u :=
  rfl

/-- The inverse of `bourbakiEquiv F` is `bourbakiEquiv (-F)`. -/
theorem bourbakiEquiv_symm (F : LinearMap.BilinForm R M) :
    (bourbakiEquiv F).symm = bourbakiEquiv (-F) := by
  ext u
  simp

/-- For every bilinear form `F`, `bourbakiMap F` is bijective. -/
theorem bourbakiMap_bijective (F : LinearMap.BilinForm R M) :
    Function.Bijective (bourbakiMap F) :=
  (bourbakiEquiv F).bijective

/-- `bourbakiMap F` commutes with the grade involution `TensorAlgebra.involute`. -/
@[simp, grind =]
theorem involute_bourbakiMap (F : LinearMap.BilinForm R M) (u : TensorAlgebra R M) :
    involute (bourbakiMap F u) = bourbakiMap F (involute u) := by
  have hext : involute.toLinearMap ∘ₗ bourbakiMap F = bourbakiMap F ∘ₗ involute.toLinearMap := by
    refine linearMap_ext_one_ι_mul (by simp) fun x v ih ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at ih ⊢
    rw [bourbakiMap_ι_mul, map_add, contractBilin_eq_contractLeft, involute_contractLeft, map_mul,
      involute_ι, ih, map_mul, involute_ι, neg_mul]
    rw [show -(ι R x) * involute v = -(ι R x * involute v) from neg_mul _ _, map_neg,
      bourbakiMap_ι_mul, contractBilin_eq_contractLeft]
    abel
  exact LinearMap.congr_fun hext u

/-- `bourbakiMap F` preserves the `ℤ₂`-parity submodules `evenOdd R M i` over every commutative
ring `R` (including characteristic `2`). -/
theorem bourbakiMap_mem_evenOdd (F : LinearMap.BilinForm R M) {i : ZMod 2} {u : TensorAlgebra R M}
    (hu : u ∈ evenOdd R M i) :
    bourbakiMap F u ∈ evenOdd R M i := by
  have hpow : ∀ (p : ℕ) {w : TensorAlgebra R M},
      w ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p →
        bourbakiMap F w ∈ evenOdd R M (p : ZMod 2) := by
    intro p w hw
    induction hw using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [bourbakiMap_algebraMap, Nat.cast_zero]
      exact one_le_evenOdd_zero (Submodule.mem_one.mpr ⟨r, rfl⟩)
    | add a b k _ _ iha ihb =>
      rw [map_add]
      exact add_mem iha ihb
    | mem_mul m hm k x _ ih =>
      obtain ⟨v, rfl⟩ := hm
      rw [bourbakiMap_ι_mul, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      refine add_mem ?_ ?_
      · rw [contractBilin_eq_contractLeft]
        exact contractLeft_mem_evenOdd (F v) ih
      · rw [add_comm (k : ZMod 2) 1]
        exact SetLike.mul_mem_graded (ι_mem_evenOdd_one v) ih
  induction hu using Submodule.iSup_induction' with
  | mem j x hx =>
    obtain ⟨p, rfl⟩ := j
    exact hpow p hx
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy

/-- Applying `involute` to `bourbakiMap F (tprod R M p x)` scales it by `(-1 : R) ^ p`. -/
theorem involute_bourbakiMap_tprod (F : LinearMap.BilinForm R M) (p : ℕ) (x : Fin p → M) :
    involute (bourbakiMap F (tprod R M p x)) =
      (-1 : R) ^ p • bourbakiMap F (tprod R M p x) := by
  rw [involute_bourbakiMap, involute_tprod, map_smul]

/-- The `R`-linear projection `TensorAlgebra R M →ₗ[R] TensorAlgebra R M` onto the `p`-th
homogeneous submodule `(TensorAlgebra.ι R).range ^ p`. -/
def gradedProj (p : ℕ) : TensorAlgebra R M →ₗ[R] TensorAlgebra R M :=
  GradedAlgebra.proj (fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i) p

/-- Definitional unfolding of `TensorAlgebra.gradedProj` via `GradedAlgebra.proj`. -/
theorem gradedProj_def (p : ℕ) :
    gradedProj (R := R) (M := M) p =
      GradedAlgebra.proj (fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i) p :=
  rfl

/-- Agreement of `gradedProj p u` with `GradedRing.proj`. -/
theorem gradedProj_apply_eq_gradedRingProj (p : ℕ) (u : TensorAlgebra R M) :
    gradedProj p u =
      GradedRing.proj (fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i) p u :=
  rfl

/-- `gradedProj p u` always lies in `(TensorAlgebra.ι R).range ^ p`. -/
theorem gradedProj_mem (p : ℕ) (u : TensorAlgebra R M) :
    gradedProj p u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p :=
  (DirectSum.decompose
    (fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i) u p).2

/-- `gradedProj p` acts as the identity on `(TensorAlgebra.ι R).range ^ p`. -/
theorem gradedProj_eq_self_of_mem {p : ℕ} {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    gradedProj p u = u := by
  rw [gradedProj_def, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ hu]

/-- `gradedProj p` vanishes on homogeneous elements of any degree `q ≠ p`. -/
theorem gradedProj_eq_zero_of_mem_ne {p q : ℕ} (hq : q ≠ p) {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ q) :
    gradedProj p u = 0 := by
  rw [gradedProj_def, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_ne
      (fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i) hu hq]

@[simp]
theorem gradedProj_one_zero : gradedProj 0 (1 : TensorAlgebra R M) = 1 :=
  gradedProj_eq_self_of_mem (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)

theorem gradedProj_ι_mul_zero (x : M) (u : TensorAlgebra R M) :
    gradedProj 0 (ι R x * u) = 0 := by
  have hext : gradedProj (R := R) (M := M) 0 ∘ₗ lmulGen x = 0 := by
    refine linearMap_ext_tprod fun n m ↦ ?_
    simp only [LinearMap.comp_apply, lmulGen_apply, LinearMap.zero_apply]
    exact gradedProj_eq_zero_of_mem_ne (Nat.succ_ne_zero n)
      (lmulGen_mem_pow_range_ι x (tprod_mem_pow_range_ι n m))
  exact LinearMap.congr_fun hext u

theorem gradedProj_ι_mul_succ (p : ℕ) (x : M) (u : TensorAlgebra R M) :
    gradedProj (p + 1) (ι R x * u) = ι R x * gradedProj p u := by
  have hmem : ι R x ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ 1 := by
    rw [pow_one]
    exact LinearMap.mem_range_self (ι R) x
  have h := DirectSum.coe_decompose_mul_add_of_left_mem
    (fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i) (j := p) (b := u) hmem
  rwa [Nat.add_comm 1 p] at h

theorem gradedProj_contractLeft (p : ℕ) (f : Module.Dual R M) (u : TensorAlgebra R M) :
    gradedProj p (contractLeft f u) = contractLeft f (gradedProj (p + 1) u) := by
  have hext :
      gradedProj (R := R) (M := M) p ∘ₗ contractLeft f =
        contractLeft f ∘ₗ gradedProj (R := R) (M := M) (p + 1) := by
    refine linearMap_ext_tprod fun n m ↦ ?_
    simp only [LinearMap.comp_apply]
    cases n with
    | zero =>
      have hm0 := tprod_mem_pow_range_ι (R := R) 0 m
      rw [contractLeft_pow_range_ι_zero f hm0, map_zero,
        gradedProj_eq_zero_of_mem_ne (R := R) (M := M) (p := p + 1) (Nat.zero_ne_add_one p) hm0,
        map_zero]
    | succ q =>
      have hmq := tprod_mem_pow_range_ι (R := R) (q + 1) m
      have hcf := contractLeft_mem_pow_range_ι_succ f hmq
      by_cases hqp : q = p
      · subst hqp
        rw [gradedProj_eq_self_of_mem hcf, gradedProj_eq_self_of_mem hmq]
      · rw [gradedProj_eq_zero_of_mem_ne (p := p) hqp hcf,
          gradedProj_eq_zero_of_mem_ne (R := R) (M := M) (p := p + 1)
            (Nat.succ_ne_succ_iff.mpr hqp) hmq,
          map_zero]
  exact LinearMap.congr_fun hext u

/-- For any homogeneous element `u` of degree `p` and any `q > p`, the degree-`q` projection of
`bourbakiMap F u` vanishes. -/
theorem gradedProj_bourbakiMap_eq_zero_of_lt (F : LinearMap.BilinForm R M) {p q : ℕ} (hpq : p < q)
    {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    gradedProj q (bourbakiMap F u) = 0 := by
  induction hu using Submodule.pow_induction_on_left' generalizing q with
  | algebraMap r =>
    rw [bourbakiMap_algebraMap]
    exact gradedProj_eq_zero_of_mem_ne (Nat.ne_of_lt hpq)
      (by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩)
  | add x y k _ _ ihx ihy =>
    rw [map_add, map_add, ihx hpq, ihy hpq, add_zero]
  | mem_mul m hm k x _ ih =>
    obtain ⟨v, rfl⟩ := hm
    cases q with
    | zero => cases Nat.not_lt_zero _ hpq
    | succ r =>
      rw [bourbakiMap_ι_mul, map_add, contractBilin_eq_contractLeft, gradedProj_contractLeft,
        gradedProj_ι_mul_succ]
      have ih1 : gradedProj (r + 1 + 1) (bourbakiMap F x) = 0 :=
        ih (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_trans hpq (Nat.lt_succ_self (r + 1))))
      have ih2 : gradedProj r (bourbakiMap F x) = 0 := ih (Nat.succ_lt_succ_iff.mp hpq)
      rw [ih1, ih2, map_zero, mul_zero, add_zero]

/-- The top homogeneous component of `bourbakiMap F u` for `u ∈ (TensorAlgebra.ι R).range ^ p` is
`u` itself. -/
theorem gradedProj_bourbakiMap_self_of_mem (F : LinearMap.BilinForm R M) {p : ℕ}
    {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    gradedProj p (bourbakiMap F u) = u := by
  induction hu using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [bourbakiMap_algebraMap]
    exact gradedProj_eq_self_of_mem (by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩)
  | add x y k _ _ ihx ihy =>
    rw [map_add, map_add, ihx, ihy]
  | mem_mul m hm k x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [Nat.succ_eq_add_one, bourbakiMap_ι_mul, map_add, contractBilin_eq_contractLeft,
      gradedProj_contractLeft, gradedProj_ι_mul_succ,
      gradedProj_bourbakiMap_eq_zero_of_lt F (Nat.lt_trans (Nat.lt_succ_self k)
        (Nat.lt_succ_self (k + 1))) hx, map_zero, zero_add, ih]

/-- For `p < q`, the `q`-th graded component of `bourbakiMap F (tprod R M p x)` vanishes. -/
theorem gradedProj_bourbakiMap_tprod_eq_zero_of_lt (F : LinearMap.BilinForm R M) {p q : ℕ}
    (hpq : p < q) (x : Fin p → M) :
    gradedProj q (bourbakiMap F (tprod R M p x)) = 0 :=
  gradedProj_bourbakiMap_eq_zero_of_lt F hpq (tprod_mem_pow_range_ι p x)

/-- For `0 < k`, the `(p + k)`-th graded component of `bourbakiMap F (tprod R M p x)` vanishes. -/
theorem gradedProj_bourbakiMap_tprod_eq_zero_of_gt (F : LinearMap.BilinForm R M) {p k : ℕ}
    (hk : 0 < k) (x : Fin p → M) :
    gradedProj (p + k) (bourbakiMap F (tprod R M p x)) = 0 :=
  gradedProj_bourbakiMap_tprod_eq_zero_of_lt F (by omega) x

/-- Odd-difference vanishing: the homogeneous component of `bourbakiMap F (tprod R M p x)` in
any degree `q` whose parity differs from `p` vanishes over every commutative ring `R`. -/
theorem gradedProj_bourbakiMap_tprod_eq_zero_of_parity_ne (F : LinearMap.BilinForm R M)
    {p q : ℕ} (hpq : (p : ZMod 2) ≠ (q : ZMod 2)) (x : Fin p → M) :
    gradedProj q (bourbakiMap F (tprod R M p x)) = 0 := by
  induction p generalizing q with
  | zero =>
    have h0 : tprod R M 0 x = 1 := by simp [tprod_apply]
    rw [h0, bourbakiMap_one]
    exact gradedProj_eq_zero_of_mem_ne (p := q) (q := 0) (fun hq0 ↦ hpq (by rw [hq0]))
      (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
  | succ p ih =>
    have hcons : tprod R M (p + 1) x = ι R (x 0) * tprod R M p (x ∘ Fin.succ) := by
      simp [tprod_apply, List.ofFn_succ, Function.comp_def]
    rw [hcons, bourbakiMap_ι_mul, map_add, contractBilin_eq_contractLeft]
    cases q with
    | zero =>
      rw [gradedProj_ι_mul_zero, add_zero, gradedProj_contractLeft]
      have hne : (p : ZMod 2) ≠ ((1 : ℕ) : ZMod 2) := by
        intro heq
        apply hpq
        rw [Nat.cast_add, Nat.cast_one, heq, Nat.cast_one, Nat.cast_zero]
        decide
      rw [ih hne (x ∘ Fin.succ), map_zero]
    | succ r =>
      rw [gradedProj_contractLeft, gradedProj_ι_mul_succ]
      have h1 : gradedProj (r + 1 + 1) (bourbakiMap F (tprod R M p (x ∘ Fin.succ))) = 0 := by
        refine ih (fun heq ↦ hpq ?_) (x ∘ Fin.succ)
        rw [Nat.cast_add, Nat.cast_one, heq, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [add_assoc (r : ZMod 2) 1 1, h2, add_zero]
      have h2 : gradedProj r (bourbakiMap F (tprod R M p (x ∘ Fin.succ))) = 0 := by
        refine ih (fun heq ↦ hpq ?_) (x ∘ Fin.succ)
        rw [Nat.cast_add, Nat.cast_one, heq, Nat.cast_add, Nat.cast_one]
      rw [h1, h2, map_zero, mul_zero, add_zero]

/-- A permutation `π : Equiv.Perm (Fin p)` is a `k`-pairing permutation (`2 * k ≤ p`) if the
first `k` consecutive pairs `(π(2s), π(2s + 1))` satisfy `π(2s) < π(2s + 1)` with strictly
increasing leading entries `π(0) < π(2) < ⋯ < π(2k - 2)`, and the remaining `p - 2k` entries
`π(2k), …, π(p - 1)` are strictly increasing. -/
def IsPairingPerm (p k : ℕ) (π : Equiv.Perm (Fin p)) : Prop :=
  ∃ hk : 2 * k ≤ p,
    (∀ s : Fin k, π ⟨2 * s.1, by omega⟩ < π ⟨2 * s.1 + 1, by omega⟩) ∧
      (∀ s₁ s₂ : Fin k, s₁ < s₂ → π ⟨2 * s₁.1, by omega⟩ < π ⟨2 * s₂.1, by omega⟩) ∧
      (∀ r₁ r₂ : Fin (p - 2 * k), r₁ < r₂ →
        π ⟨2 * k + r₁.1, by omega⟩ < π ⟨2 * k + r₂.1, by omega⟩)

/-- Definitional unfolding of `TensorAlgebra.IsPairingPerm`. -/
theorem isPairingPerm_def (p k : ℕ) (π : Equiv.Perm (Fin p)) :
    IsPairingPerm p k π =
      (∃ hk : 2 * k ≤ p,
        (∀ s : Fin k, π ⟨2 * s.1, by omega⟩ < π ⟨2 * s.1 + 1, by omega⟩) ∧
          (∀ s₁ s₂ : Fin k, s₁ < s₂ → π ⟨2 * s₁.1, by omega⟩ < π ⟨2 * s₂.1, by omega⟩) ∧
          (∀ r₁ r₂ : Fin (p - 2 * k), r₁ < r₂ →
            π ⟨2 * k + r₁.1, by omega⟩ < π ⟨2 * k + r₂.1, by omega⟩)) :=
  rfl

/-- Characterization of `TensorAlgebra.IsPairingPerm`. -/
@[simp, grind =]
theorem isPairingPerm_iff {p k : ℕ} {π : Equiv.Perm (Fin p)} :
    IsPairingPerm p k π ↔
      ∃ hk : 2 * k ≤ p,
        (∀ s : Fin k, π ⟨2 * s.1, by omega⟩ < π ⟨2 * s.1 + 1, by omega⟩) ∧
          (∀ s₁ s₂ : Fin k, s₁ < s₂ → π ⟨2 * s₁.1, by omega⟩ < π ⟨2 * s₂.1, by omega⟩) ∧
          (∀ r₁ r₂ : Fin (p - 2 * k), r₁ < r₂ →
            π ⟨2 * k + r₁.1, by omega⟩ < π ⟨2 * k + r₂.1, by omega⟩) :=
  Iff.rfl

instance instDecidablePredIsPairingPerm (p k : ℕ) : DecidablePred (IsPairingPerm p k) :=
  fun π ↦ by rw [isPairingPerm_def]; infer_instance

/-- The pure tensor word obtained from `x : Fin p → M` by omitting the `2 * k` factors paired by
a permutation `π : Equiv.Perm (Fin p)` and retaining the trailing `p - 2 * k` factors in order. -/
def omitPairedTprod {p : ℕ} (x : Fin p → M) (k : ℕ) (hk : 2 * k ≤ p)
    (π : Equiv.Perm (Fin p)) : TensorAlgebra R M :=
  tprod R M (p - 2 * k) (fun r : Fin (p - 2 * k) ↦ x (π ⟨2 * k + r.1, by omega⟩))

/-- Definitional unfolding of `TensorAlgebra.omitPairedTprod`. -/
theorem omitPairedTprod_def {p : ℕ} (x : Fin p → M) (k : ℕ) (hk : 2 * k ≤ p)
    (π : Equiv.Perm (Fin p)) :
    omitPairedTprod (R := R) x k hk π =
      tprod R M (p - 2 * k) (fun r : Fin (p - 2 * k) ↦ x (π ⟨2 * k + r.1, by omega⟩)) :=
  rfl

end BourbakiMaps
end TensorAlgebra

end Papers.arxiv_2103_09767

