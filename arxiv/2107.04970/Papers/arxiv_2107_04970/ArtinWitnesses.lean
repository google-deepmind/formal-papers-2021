module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Agore, G. Militaru, "Unified products
   for Jordan algebras. Applications", arXiv:2107.04970v4, https://arxiv.org/abs/2107.04970, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107268. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2107_04970.ArtinInvariants

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Spin-Factor Witnesses for Jordan Invariant Reconstruction

Concrete non-associative finite-group action witnesses instantiating the Artin-type invariant
reconstruction theorem and cyclic trace-kernel characterization of `arXiv:2107.04970v4`:

1. **Order-`2` coordinate-swap action on `SpinFactor (dotBilinPi ℚ (Fin 3))`**:
   `spinSwap01Action` with `3`-dimensional invariant subalgebra, `1`-dimensional trace kernel, and
   simultaneously nonzero `cocycle` and `rightAct` (`artin_and_hilbert_spinSwap01`).
2. **Order-`3` cyclic-shift action on `ZMod 3 → SpinFactor (dotBilin ℚ)`**:
   `spinTripleCycleAction` with simultaneously nonzero `cocycle`, `mulV`, and `rightAct`
   (`cocycle_and_mulV_ne_zero_spinTripleCycle`).

## Main declarations

- `dotBilinPi`, `spinFactor_dotBilinPi_fin_three_not_associative`
- `spinSwap01Aut`, `spinSwap01Action`, `finrank_invariantSubalgebra_spinSwap01`,
  `finrank_ker_trace_spinSwap01`, `cocycle_ne_zero_spinSwap01`, `artin_and_hilbert_spinSwap01`
- `pi_zmod_three_spinFactor_not_associative`, `spinTripleCycleAction`,
  `cocycle_and_mulV_ne_zero_spinTripleCycle`

## Source correspondence

- `main.tex` (Section 2, ``):
  - Intended-domain non-vacuity witnesses for `` and `` —
    `artin_and_hilbert_spinSwap01`, `cocycle_and_mulV_ne_zero_spinTripleCycle`

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan
open PaperLib.CommJordan

/-! ### 1. Concrete non-degenerate intended-domain witnesses -/

section ConcreteWitnesses

/-- The standard symmetric dot-product bilinear form `∑ i, u i * v i` on `ι → R`. -/
def dotBilinPi (R ι : Type*) [CommRing R] [Fintype ι] : LinearMap.BilinForm R (ι → R) :=
  LinearMap.mk₂ R (fun u v ↦ ∑ i : ι, u i * v i)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])

/-- Pointwise evaluation of `dotBilinPi`. -/
@[simp, grind =]
theorem dotBilinPi_apply {R ι : Type*} [CommRing R] [Fintype ι] (u v : ι → R) :
    dotBilinPi R ι u v = ∑ i : ι, u i * v i := rfl

/-- `dotBilinPi R ι` is symmetric over every commutative ring `R`. -/
theorem dotBilinPi_isSymm (R ι : Type*) [CommRing R] [Fintype ι] :
    (dotBilinPi R ι).IsSymm :=
  ⟨fun _ _ ↦ by simp only [dotBilinPi_apply, mul_comm]⟩

/-- Symmetry `Fact` instance equipping `SpinFactor (dotBilinPi R ι)` with `NonAssocCommRing`
and `IsCommJordan`. -/
instance instFactDotBilinPiIsSymm (R ι : Type*) [CommRing R] [Fintype ι] :
    Fact (dotBilinPi R ι).IsSymm :=
  ⟨dotBilinPi_isSymm R ι⟩

/-- `dotBilinPi R ι` is left-separating over every commutative ring `R`. -/
theorem dotBilinPi_separatingLeft (R ι : Type*) [CommRing R] [Fintype ι] :
    (dotBilinPi R ι).SeparatingLeft := by
  classical
  intro u hu
  ext i
  have hi := hu (Pi.single i 1)
  simpa [dotBilinPi_apply, Pi.single_apply] using hi

/-- The `4`-dimensional rational spin factor `SpinFactor (dotBilinPi ℚ (Fin 3))` is
nonassociative. -/
theorem spinFactor_dotBilinPi_fin_three_not_associative :
    ¬ Std.Associative (· * · : SpinFactor (dotBilinPi ℚ (Fin 3)) →
      SpinFactor (dotBilinPi ℚ (Fin 3)) → SpinFactor (dotBilinPi ℚ (Fin 3))) := by
  intro ⟨hassoc⟩
  let x : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨0, ![1, 0, 0]⟩
  let y : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨0, ![0, 1, 0]⟩
  let z : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨0, ![0, 1, 0]⟩
  have h := congrArg (fun w : SpinFactor (dotBilinPi ℚ (Fin 3)) ↦ w.vec 0) (hassoc x y z)
  simp only [x, y, z, SpinFactor.mul_vec, SpinFactor.mul_scalar, dotBilinPi_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    mul_zero, mul_one, add_zero, zero_add, zero_smul, Pi.add_apply] at h
  norm_num at h

/-- Coordinate-swap involution on `SpinFactor (dotBilinPi ℚ (Fin 3))` exchanging indices `0 ↔ 1`
and fixing index `2`. -/
def spinSwap01Aut :
    SpinFactor (dotBilinPi ℚ (Fin 3)) ≃ₙₐ[ℚ] SpinFactor (dotBilinPi ℚ (Fin 3)) where
  toFun x := ⟨x.scalar, fun i ↦ x.vec (Equiv.swap (0 : Fin 3) 1 i)⟩
  invFun x := ⟨x.scalar, fun i ↦ x.vec (Equiv.swap (0 : Fin 3) 1 i)⟩
  left_inv x := SpinFactor.ext rfl (funext fun i ↦ by simp)
  right_inv x := SpinFactor.ext rfl (funext fun i ↦ by simp)
  map_mul' x y := SpinFactor.ext
    (by
      simp only [SpinFactor.mul_scalar, dotBilinPi_apply]
      congr 1
      refine Fintype.sum_equiv (Equiv.swap (0 : Fin 3) 1) _ _ fun i ↦ by simp)
    (funext fun i ↦ by simp [SpinFactor.mul_vec])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem spinSwap01Aut_scalar (x : SpinFactor (dotBilinPi ℚ (Fin 3))) :
    (spinSwap01Aut x).scalar = x.scalar := rfl

@[simp, grind =]
theorem spinSwap01Aut_vec (x : SpinFactor (dotBilinPi ℚ (Fin 3))) (i : Fin 3) :
    (spinSwap01Aut x).vec i = x.vec (Equiv.swap (0 : Fin 3) 1 i) := rfl

/-- `spinSwap01Aut` is an involution in the automorphism group. -/
theorem spinSwap01Aut_mul_self : spinSwap01Aut * spinSwap01Aut = 1 :=
  NonUnitalAlgEquiv.ext fun x ↦ SpinFactor.ext rfl (funext fun i ↦ by simp)

/-- Group action of `Multiplicative (ZMod 2)` on `SpinFactor (dotBilinPi ℚ (Fin 3))` by Jordan
algebra automorphisms, sending the generator to `spinSwap01Aut`. -/
def spinSwap01Action :
    Multiplicative (ZMod 2) →*
      (SpinFactor (dotBilinPi ℚ (Fin 3)) ≃ₙₐ[ℚ] SpinFactor (dotBilinPi ℚ (Fin 3))) where
  toFun g := if g.toAdd = 0 then 1 else spinSwap01Aut
  map_one' := by simp
  map_mul' g h := by
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 g.toAdd with hg0 | hg1 <;> rcases hz2 h.toAdd with hh0 | hh1
    · simp [hg0, hh0]
    · simp [hg0, hh1]
    · simp [hg1, hh0]
    · have hsum : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hg1, hh1, hsum, spinSwap01Aut_mul_self]

@[simp, grind =]
theorem spinSwap01Action_one : spinSwap01Action 1 = 1 := rfl

@[simp, grind =]
theorem spinSwap01Action_ofAdd_one :
    spinSwap01Action (Multiplicative.ofAdd (1 : ZMod 2)) = spinSwap01Aut := by
  simp [spinSwap01Action]

/-- The group action `spinSwap01Action` is nontrivial. -/
theorem spinSwap01Action_nontrivial :
    spinSwap01Action (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  intro h
  have hv := congrArg
    (fun σ : SpinFactor (dotBilinPi ℚ (Fin 3)) ≃ₙₐ[ℚ] SpinFactor (dotBilinPi ℚ (Fin 3)) ↦
      (σ ⟨0, ![1, 0, 0]⟩).vec 0) h
  simp at hv

/-- `Multiplicative (ZMod 2)` is generated by `Multiplicative.ofAdd 1`. -/
theorem mem_zpowers_multiplicative_ofAdd_one_zmod_two (h : Multiplicative (ZMod 2)) :
    h ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2)) := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz2 h.toAdd with ha0 | ha1
  · exact ⟨0, Multiplicative.ext (by simpa using ha0.symm)⟩
  · exact ⟨1, Multiplicative.ext (by simpa using ha1.symm)⟩

/-- The order of `Multiplicative (ZMod 2)` is nonzero in `ℚ`. -/
theorem natCard_multiplicative_zmod_two_ne_zero :
    (Nat.card (Multiplicative (ZMod 2)) : ℚ) ≠ 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  norm_num

private def spinFactorFinThreeEquiv :
    SpinFactor (dotBilinPi ℚ (Fin 3)) ≃ₗ[ℚ] ℚ × (Fin 3 → ℚ) where
  toFun x := (x.scalar, x.vec)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finite_spinFactor_fin_three :
    Module.Finite ℚ (SpinFactor (dotBilinPi ℚ (Fin 3))) :=
  Module.Finite.equiv spinFactorFinThreeEquiv.symm

private lemma mem_invariantSubalgebra_spinSwap01_iff
    (x : SpinFactor (dotBilinPi ℚ (Fin 3))) :
    x ∈ invariantSubalgebra spinSwap01Action ↔ x.vec 0 = x.vec 1 := by
  rw [mem_invariantSubalgebra_iff]
  constructor
  · intro h
    have h0 := congrArg (fun y : SpinFactor (dotBilinPi ℚ (Fin 3)) ↦ y.vec 0)
      (h (Multiplicative.ofAdd 1))
    simpa [spinSwap01Action_ofAdd_one] using h0.symm
  · intro h01 g
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 g.toAdd with hg0 | hg1
    · have hg_one : g = 1 := Multiplicative.ext (by simpa using hg0)
      simp [hg_one]
    · have hg_gen : g = Multiplicative.ofAdd (1 : ZMod 2) :=
        Multiplicative.ext (by simpa using hg1)
      rw [hg_gen, spinSwap01Action_ofAdd_one]
      refine SpinFactor.ext rfl (funext fun i ↦ ?_)
      fin_cases i
      · simp [h01]
      · simp [h01]
      · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
          (by decide : (2 : Fin 3) ≠ 1)]

/-- The invariant subalgebra `invariantSubalgebra spinSwap01Action` is finite-dimensional of
dimension `3 ≥ 2` over `ℚ`. -/
theorem finrank_invariantSubalgebra_spinSwap01 :
    Module.Finite ℚ (invariantSubalgebra spinSwap01Action) ∧
      Module.finrank ℚ (invariantSubalgebra spinSwap01Action) = 3 := by
  have _ : Module.Finite ℚ (SpinFactor (dotBilinPi ℚ (Fin 3))) := finite_spinFactor_fin_three
  have hfin : Module.Finite ℚ (invariantSubalgebra spinSwap01Action) :=
    Module.Finite.equiv (invariantSubalgebra spinSwap01Action).toSubmoduleEquiv
  let b0 : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨1, ![0, 0, 0]⟩
  let b1 : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨0, ![1, 1, 0]⟩
  let b2 : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨0, ![0, 0, 1]⟩
  have hb0 : b0 ∈ invariantSubalgebra spinSwap01Action :=
    (mem_invariantSubalgebra_spinSwap01_iff b0).mpr rfl
  have hb1 : b1 ∈ invariantSubalgebra spinSwap01Action :=
    (mem_invariantSubalgebra_spinSwap01_iff b1).mpr rfl
  have hb2 : b2 ∈ invariantSubalgebra spinSwap01Action :=
    (mem_invariantSubalgebra_spinSwap01_iff b2).mpr rfl
  let B : Fin 3 → invariantSubalgebra spinSwap01Action
    | 0 => ⟨b0, hb0⟩
    | 1 => ⟨b1, hb1⟩
    | 2 => ⟨b2, hb2⟩
  have hli : LinearIndependent ℚ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval := congrArg Subtype.val hc
    rw [Fin.sum_univ_three] at hval
    have hs := congrArg SpinFactor.scalar hval
    have hv0 := congrArg (fun x : SpinFactor (dotBilinPi ℚ (Fin 3)) ↦ x.vec 0) hval
    have hv2 := congrArg (fun x : SpinFactor (dotBilinPi ℚ (Fin 3)) ↦ x.vec 2) hval
    have hc0 : c 0 = 0 := by simpa [B, b0, b1, b2] using hs
    have hc1 : c 1 = 0 := by simpa [B, b0, b1, b2] using hv0
    have hc2 : c 2 = 0 := by simpa [B, b0, b1, b2] using hv2
    fin_cases i <;> assumption
  have hspan : Submodule.span ℚ (Set.range B) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx01 : x.vec 0 = x.vec 1 := (mem_invariantSubalgebra_spinSwap01_iff x).mp hx
    have hdecomp : (⟨x, hx⟩ : invariantSubalgebra spinSwap01Action) =
        x.scalar • B 0 + x.vec 0 • B 1 + x.vec 2 • B 2 := by
      refine Subtype.ext (SpinFactor.ext ?_ (funext fun i ↦ ?_))
      · simp [B, b0, b1, b2]
      · fin_cases i <;> simp [B, b0, b1, b2, hx01]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hbasis := Module.Basis.mk hli (le_of_eq hspan.symm)
  exact ⟨hfin, by rw [Module.finrank_eq_card_basis hbasis, Fintype.card_fin]⟩

private lemma mem_ker_trace_spinSwap01_iff
    (x : SpinFactor (dotBilinPi ℚ (Fin 3))) :
    x ∈ LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero) ↔
      x.scalar = 0 ∧ x.vec 1 = -x.vec 0 ∧ x.vec 2 = 0 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, traceLinearMap_apply]
  have hsum : (∑ g : Multiplicative (ZMod 2), spinSwap01Action g x) =
      x + spinSwap01Aut x := by
    calc ∑ g : Multiplicative (ZMod 2), spinSwap01Action g x
        = ∑ g : ZMod 2, spinSwap01Action (Multiplicative.ofAdd g) x :=
          Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ ↦ rfl
      _ = spinSwap01Action (Multiplicative.ofAdd 0) x +
            spinSwap01Action (Multiplicative.ofAdd 1) x := Fin.sum_univ_two _
      _ = x + spinSwap01Aut x := by simp
  rw [hsum]
  constructor
  · intro h
    have h0 := congrArg ((Nat.card (Multiplicative (ZMod 2)) : ℚ) • ·) h
    rw [smul_smul, mul_inv_cancel₀ natCard_multiplicative_zmod_two_ne_zero, one_smul,
      smul_zero] at h0
    have hs := congrArg SpinFactor.scalar h0
    have hv0 := congrArg (fun y : SpinFactor (dotBilinPi ℚ (Fin 3)) ↦ y.vec 0) h0
    have hv2 := congrArg (fun y : SpinFactor (dotBilinPi ℚ (Fin 3)) ↦ y.vec 2) h0
    simp only [SpinFactor.add_scalar, spinSwap01Aut_scalar, SpinFactor.zero_scalar,
      SpinFactor.add_vec, Pi.add_apply, spinSwap01Aut_vec, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
      SpinFactor.zero_vec, Pi.zero_apply] at hs hv0 hv2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hs, hv1, hv2⟩
    suffices h0 : x + spinSwap01Aut x = 0 by rw [h0, smul_zero]
    refine SpinFactor.ext (by simp [hs]) (funext fun i ↦ ?_)
    fin_cases i
    · simp [hv1]
    · simp [hv1]
    · simp [hv2, Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
        (by decide : (2 : Fin 3) ≠ 1)]

/-- The trace kernel `LinearMap.ker (traceLinearMap spinSwap01Action _)` is finite-dimensional of
dimension `1` over `ℚ`. -/
theorem finrank_ker_trace_spinSwap01 :
    Module.Finite ℚ
        (LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero)) ∧
      Module.finrank ℚ
        (LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero)) =
        1 := by
  have _ : Module.Finite ℚ (SpinFactor (dotBilinPi ℚ (Fin 3))) := finite_spinFactor_fin_three
  have hfin : Module.Finite ℚ
      (LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero)) :=
    inferInstance
  let w : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨0, ![1, -1, 0]⟩
  have hw : w ∈
      LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero) :=
    (mem_ker_trace_spinSwap01_iff w).mpr ⟨rfl, by simp [w], rfl⟩
  let B : Fin 1 →
      LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero) :=
    fun _ ↦ ⟨w, hw⟩
  have hli : LinearIndependent ℚ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hv0 := congrArg
      (fun y : SpinFactor (dotBilinPi ℚ (Fin 3)) ↦ y.vec 0) (congrArg Subtype.val hc)
    simp only [B, Fin.sum_univ_one, SetLike.val_smul, SpinFactor.smul_vec, Pi.smul_apply,
      smul_eq_mul, w, Matrix.cons_val_zero, mul_one] at hv0
    fin_cases i
    exact hv0
  have hspan : Submodule.span ℚ (Set.range B) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨hs, hv1, hv2⟩ := (mem_ker_trace_spinSwap01_iff x).mp hx
    have hdecomp :
        (⟨x, hx⟩ : LinearMap.ker
          (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero)) =
        x.vec 0 • B 0 := by
      refine Subtype.ext (SpinFactor.ext (by simp [B, w, hs]) (funext fun i ↦ ?_))
      fin_cases i <;> simp [B, w, hv1, hv2]
    rw [hdecomp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hbasis := Module.Basis.mk hli (le_of_eq hspan.symm)
  exact ⟨hfin, by rw [Module.finrank_eq_card_basis hbasis, Fintype.card_fin]⟩

/-- For the concrete `ZMod 2` action `spinSwap01Action` on `SpinFactor (dotBilinPi ℚ (Fin 3))`,
both the cocycle `cocycle` and the right action `rightAct` of the canonical twisted extending
structure are nonzero. -/
theorem cocycle_ne_zero_spinSwap01 :
    let Ω := retractionJordanStruct
      (NonUnitalSubalgebraClass.subtype (invariantSubalgebra spinSwap01Action))
      (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero)
      (fun a ↦ traceLinearMap_retraction spinSwap01Action natCard_multiplicative_zmod_two_ne_zero a)
    Ω.toDatum.cocycle ≠ 0 ∧ Ω.toDatum.rightAct ≠ 0 := by
  let w : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨0, ![1, -1, 0]⟩
  have hw : w ∈
      LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero) :=
    (mem_ker_trace_spinSwap01_iff w).mpr ⟨rfl, by simp [w], rfl⟩
  let e1 : SpinFactor (dotBilinPi ℚ (Fin 3)) := ⟨1, ![0, 0, 0]⟩
  have he1 : e1 ∈ invariantSubalgebra spinSwap01Action :=
    (mem_invariantSubalgebra_spinSwap01_iff e1).mpr rfl
  have hww_inv : w * w ∈ invariantSubalgebra spinSwap01Action :=
    (mem_invariantSubalgebra_spinSwap01_iff (w * w)).mpr (by simp [w])
  constructor
  · intro h0
    have hc := DFunLike.congr_fun (DFunLike.congr_fun h0 ⟨w, hw⟩) ⟨w, hw⟩
    have hval : (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero
        (w * w) : SpinFactor (dotBilinPi ℚ (Fin 3))) = 0 := congrArg Subtype.val hc
    have hret := traceLinearMap_retraction spinSwap01Action
      natCard_multiplicative_zmod_two_ne_zero ⟨w * w, hww_inv⟩
    have hww0 : w * w = 0 :=
      (congrArg Subtype.val hret).symm.trans hval
    have hs := congrArg SpinFactor.scalar hww0
    simp only [w, SpinFactor.mul_scalar, dotBilinPi_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_zero, zero_add,
      mul_one, mul_neg, neg_neg, SpinFactor.zero_scalar] at hs
    norm_num at hs
  · intro h0
    have hr := DFunLike.congr_fun (DFunLike.congr_fun h0 ⟨w, hw⟩) ⟨e1, he1⟩
    have hval : w * e1 - (traceLinearMap spinSwap01Action
        natCard_multiplicative_zmod_two_ne_zero (w * e1) :
        SpinFactor (dotBilinPi ℚ (Fin 3))) = 0 := congrArg Subtype.val hr
    have hwe1 : w * e1 = w := SpinFactor.ext
      (by simp [w, e1, dotBilinPi_apply, Fin.sum_univ_three])
      (funext fun i ↦ by fin_cases i <;> simp [w, e1])
    have htw : traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero w = 0 :=
      LinearMap.mem_ker.mp hw
    rw [hwe1, htw, ZeroMemClass.coe_zero, sub_zero] at hval
    have hv0 := congrArg (fun y : SpinFactor (dotBilinPi ℚ (Fin 3)) ↦ y.vec 0) hval
    simp [w] at hv0

/-- Twisted-product invariant reconstruction and cyclic trace-kernel description for the concrete
`ZMod 2` action `spinSwap01Action` on `SpinFactor (dotBilinPi ℚ (Fin 3))`. -/
theorem artin_and_hilbert_spinSwap01 :
    (∃ Ω : JordanExtendingStruct ℚ (invariantSubalgebra spinSwap01Action)
        (LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero)),
      IsTwistedStruct Ω ∧
        ∃ ψ : JordanUnifiedProd Ω ≃ₙₐ[ℚ] SpinFactor (dotBilinPi ℚ (Fin 3)),
          ∀ a : invariantSubalgebra spinSwap01Action, ψ (JordanUnifiedProd.iA Ω a) = a.1) ∧
    (LinearMap.ker (traceLinearMap spinSwap01Action natCard_multiplicative_zmod_two_ne_zero) :
        Set (SpinFactor (dotBilinPi ℚ (Fin 3)))) =
      { x | ∃ a : SpinFactor (dotBilinPi ℚ (Fin 3)), a - spinSwap01Aut a = x } := by
  refine ⟨exists_twistedUnifiedProd_equiv_of_compl natCard_multiplicative_zmod_two_ne_zero
      spinSwap01Action (isCompl_invariantSubalgebra_ker_trace spinSwap01Action
        natCard_multiplicative_zmod_two_ne_zero), ?_⟩
  have h := coe_ker_traceLinearMap_eq_image_sub natCard_multiplicative_zmod_two_ne_zero
    spinSwap01Action mem_zpowers_multiplicative_ofAdd_one_zmod_two
  simpa [spinSwap01Action_ofAdd_one] using h

/-- File-local `NonUnitalNonAssocCommRing` instance on function spaces `ι → J`. -/
local instance instNonUnitalNonAssocCommRingPi {ι J : Type*} [NonUnitalNonAssocCommRing J] :
    NonUnitalNonAssocCommRing (ι → J) where
  __ := (inferInstance : NonUnitalNonAssocRing (ι → J))
  mul_comm a b := funext fun i ↦ mul_comm (a i) (b i)

/-- File-local `IsCommJordan` instance on function spaces `ι → J`. -/
local instance instIsCommJordanPi {ι J : Type*} [CommMagma J] [IsCommJordan J] :
    IsCommJordan (ι → J) where
  lmul_comm_rmul_rmul a b := funext fun i ↦ IsCommJordan.lmul_comm_rmul_rmul (a i) (b i)

/-- The `9`-dimensional rational Jordan algebra `ZMod 3 → SpinFactor (dotBilin ℚ)` is
nonassociative. -/
theorem pi_zmod_three_spinFactor_not_associative :
    ¬ Std.Associative (· * · : (ZMod 3 → SpinFactor (dotBilin ℚ)) →
      (ZMod 3 → SpinFactor (dotBilin ℚ)) → (ZMod 3 → SpinFactor (dotBilin ℚ))) := by
  intro ⟨hassoc⟩
  obtain ⟨x, y, z, hne⟩ := exists_mul_assoc_ne_spinFactor_dotBilin ℚ
  exact hne (congrFun (hassoc (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ z)) 0)

/-- Group action of `Multiplicative (ZMod 3)` on `ZMod 3 → SpinFactor (dotBilin ℚ)` by cyclic
shift of coordinates. -/
def spinTripleCycleAction :
    Multiplicative (ZMod 3) →*
      ((ZMod 3 → SpinFactor (dotBilin ℚ)) ≃ₙₐ[ℚ] (ZMod 3 → SpinFactor (dotBilin ℚ))) where
  toFun g :=
    { toFun := fun f i ↦ f (i + g.toAdd)
      invFun := fun f i ↦ f (i - g.toAdd)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun f ↦ funext fun i ↦ by simp
      map_mul' := fun f₁ f₂ ↦ funext fun i ↦ rfl
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ rfl
      map_smul' := fun r f ↦ funext fun i ↦ rfl }
  map_one' := NonUnitalAlgEquiv.ext fun f ↦ funext fun i ↦ by simp
  map_mul' g h := NonUnitalAlgEquiv.ext fun f ↦ funext fun i ↦ by
    dsimp [NonUnitalAlgEquiv.mul_apply_eq]
    congr 1
    ring

/-- The order of `Multiplicative (ZMod 3)` is nonzero in `ℚ`. -/
theorem natCard_multiplicative_zmod_three_ne_zero :
    (Nat.card (Multiplicative (ZMod 3)) : ℚ) ≠ 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- `Multiplicative (ZMod 3)` is generated by `Multiplicative.ofAdd 1`. -/
theorem mem_zpowers_multiplicative_ofAdd_one_zmod_three (h : Multiplicative (ZMod 3)) :
    h ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3)) := by
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hz3 h.toAdd with ha0 | ha1 | ha2
  · exact ⟨0, Multiplicative.ext (by simpa using ha0.symm)⟩
  · exact ⟨1, Multiplicative.ext (by simpa using ha1.symm)⟩
  · refine ⟨2, Multiplicative.ext ?_⟩
    have h2' : (Multiplicative.ofAdd (1 : ZMod 3) ^ (2 : ℤ)).toAdd = 2 := by decide
    exact h2'.trans ha2.symm

/-- For the cyclic `ZMod 3` shift action `spinTripleCycleAction` on
`ZMod 3 → SpinFactor (dotBilin ℚ)`, the canonical twisted extending structure has simultaneously
nonzero `cocycle`, nonzero `mulV`, and nonzero `rightAct`. -/
theorem cocycle_and_mulV_ne_zero_spinTripleCycle :
    let ι : invariantSubalgebra spinTripleCycleAction →ₙₐ[ℚ]
        (ZMod 3 → SpinFactor (dotBilin ℚ)) :=
      NonUnitalSubalgebraClass.subtype (invariantSubalgebra spinTripleCycleAction)
    let p := traceLinearMap spinTripleCycleAction natCard_multiplicative_zmod_three_ne_zero
    let hp : ∀ a, p (ι a) = a := fun a ↦
      traceLinearMap_retraction spinTripleCycleAction natCard_multiplicative_zmod_three_ne_zero a
    let Ω := retractionJordanStruct ι p hp
    Ω.toDatum.cocycle ≠ 0 ∧ Ω.toDatum.mulV ≠ 0 ∧ Ω.toDatum.rightAct ≠ 0 := by
  let x : ZMod 3 → SpinFactor (dotBilin ℚ) :=
    fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = -1 := by simp [x]
  have hx2 : x 2 = 0 := by
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp [x, h20, h21]
  have hz3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have h11 : (1 + 1 : ZMod 3) = 2 := by decide
  have h12 : (1 + 2 : ZMod 3) = 0 := by decide
  have h21 : (2 + 1 : ZMod 3) = 0 := by decide
  have h22 : (2 + 2 : ZMod 3) = 1 := by decide
  have hsum3 : ∀ f : ZMod 3 → SpinFactor (dotBilin ℚ),
      (∑ g : ZMod 3, f g) = f 0 + f 1 + f 2 := fun f ↦ by
    calc ∑ g : ZMod 3, f g = ∑ g : Fin 3, f g :=
        Fintype.sum_equiv (ZMod.finEquiv 3).symm _ _ fun _ ↦ rfl
      _ = f 0 + f 1 + f 2 := Fin.sum_univ_three _
  have hxsum : ∀ i : ZMod 3, (∑ g : Multiplicative (ZMod 3), spinTripleCycleAction g x) i = 0 := by
    intro i
    have hsum : (∑ g : Multiplicative (ZMod 3), spinTripleCycleAction g x) i =
        ∑ g : ZMod 3, x (i + g) := by
      rw [Finset.sum_apply]
      exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ ↦ rfl
    rw [hsum, hsum3]
    rcases hz3 i with rfl | rfl | rfl
    · rw [add_zero, zero_add, zero_add, hx0, hx1, hx2]; abel
    · rw [add_zero, h11, h12, hx0, hx1, hx2]; abel
    · rw [add_zero, h21, h22, hx0, hx1, hx2]; abel
  have hx : x ∈ LinearMap.ker
      (traceLinearMap spinTripleCycleAction natCard_multiplicative_zmod_three_ne_zero) := by
    rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, traceLinearMap_apply]
    have h0 : (∑ g : Multiplicative (ZMod 3), spinTripleCycleAction g x) = 0 := funext hxsum
    rw [h0, smul_zero]
  have hxx_sum : ∀ i : ZMod 3,
      (∑ g : Multiplicative (ZMod 3), spinTripleCycleAction g (x * x)) i = 2 := by
    intro i
    have hsum : (∑ g : Multiplicative (ZMod 3), spinTripleCycleAction g (x * x)) i =
        ∑ g : ZMod 3, (x * x) (i + g) := by
      rw [Finset.sum_apply]
      exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ ↦ rfl
    rw [hsum, hsum3]
    simp only [Pi.mul_apply]
    rcases hz3 i with rfl | rfl | rfl
    · rw [add_zero, zero_add, zero_add, hx0, hx1, hx2]
      simp [one_add_one_eq_two]
    · rw [add_zero, h11, h12, hx0, hx1, hx2]
      simp [one_add_one_eq_two]
    · rw [add_zero, h21, h22, hx0, hx1, hx2]
      simp [one_add_one_eq_two]
  have htrace_xx : (traceLinearMap spinTripleCycleAction
      natCard_multiplicative_zmod_three_ne_zero (x * x) : ZMod 3 → SpinFactor (dotBilin ℚ)) 0 =
      (2 / 3 : ℚ) • (1 : SpinFactor (dotBilin ℚ)) := by
    rw [traceLinearMap_apply, Pi.smul_apply, hxx_sum 0, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
    refine SpinFactor.ext ?_ ?_
    · simp only [SpinFactor.smul_scalar, SpinFactor.one_scalar, smul_eq_mul, Nat.cast_ofNat]
      change (3 : ℚ)⁻¹ * (2 : ℚ) = 2 / 3 * 1
      norm_num
    · have h2v : (2 : SpinFactor (dotBilin ℚ)).vec = 0 := rfl
      simp only [SpinFactor.smul_vec, SpinFactor.one_vec, smul_zero, h2v]
  let c1 : ZMod 3 → SpinFactor (dotBilin ℚ) := fun _ ↦ 1
  have hc1 : c1 ∈ invariantSubalgebra spinTripleCycleAction := by
    rw [mem_invariantSubalgebra_iff]
    intro g
    ext i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hc := DFunLike.congr_fun (DFunLike.congr_fun h0 ⟨x, hx⟩) ⟨x, hx⟩
    have hval : (traceLinearMap spinTripleCycleAction natCard_multiplicative_zmod_three_ne_zero
        (x * x) : ZMod 3 → SpinFactor (dotBilin ℚ)) 0 = 0 :=
      congrArg (fun y ↦ (y.1 : ZMod 3 → SpinFactor (dotBilin ℚ)) 0) hc
    rw [htrace_xx] at hval
    have hs := congrArg SpinFactor.scalar hval
    simp only [SpinFactor.smul_scalar, SpinFactor.one_scalar, smul_eq_mul,
      SpinFactor.zero_scalar] at hs
    norm_num at hs
  · intro h0
    have hm := DFunLike.congr_fun (DFunLike.congr_fun h0 ⟨x, hx⟩) ⟨x, hx⟩
    have hval : ((x * x) 0 - (traceLinearMap spinTripleCycleAction
        natCard_multiplicative_zmod_three_ne_zero (x * x) :
        ZMod 3 → SpinFactor (dotBilin ℚ)) 0) = 0 :=
      congrArg (fun y ↦ (y.1 : ZMod 3 → SpinFactor (dotBilin ℚ)) 0) hm
    rw [htrace_xx] at hval
    have hs := congrArg SpinFactor.scalar hval
    have hxx0 : (x * x) 0 = 1 := by simp [Pi.mul_apply, hx0]
    rw [SpinFactor.sub_scalar, hxx0, SpinFactor.one_scalar, SpinFactor.smul_scalar,
      SpinFactor.one_scalar, SpinFactor.zero_scalar, smul_eq_mul, mul_one] at hs
    norm_num at hs
  · intro h0
    have hr := DFunLike.congr_fun (DFunLike.congr_fun h0 ⟨x, hx⟩) ⟨c1, hc1⟩
    have hval : ((x * c1) 0 - (traceLinearMap spinTripleCycleAction
        natCard_multiplicative_zmod_three_ne_zero (x * c1) :
        ZMod 3 → SpinFactor (dotBilin ℚ)) 0) = 0 :=
      congrArg (fun y ↦ (y.1 : ZMod 3 → SpinFactor (dotBilin ℚ)) 0) hr
    have hxc1 : x * c1 = x := funext fun i ↦ by simp [c1, Pi.mul_apply]
    have htx : traceLinearMap spinTripleCycleAction natCard_multiplicative_zmod_three_ne_zero x =
        0 := LinearMap.mem_ker.mp hx
    rw [hxc1, htx, ZeroMemClass.coe_zero, Pi.zero_apply, sub_zero, hx0] at hval
    have hs := congrArg SpinFactor.scalar hval
    simp at hs

end ConcreteWitnesses

end Papers.arxiv_2107_04970
