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

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2107_04970.ExtensionCohomology

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# One-Dimensional Non-Abelian Jordan Cohomology (`H^2_nab(k_ε, A)`)

Formalization of Example `` (Section 3, ``, and Abstract /
Introduction) of A. L. Agore and G. Militaru, *Unified products for Jordan algebras. Applications*
(`arXiv:2107.04970v4`), together with formal disproofs and sharp repairs of the source
discrepancies:

1. **General `1`-dimensional crossed systems and cohomology**: equivalence
   `preCrossedSystemEquivOneDim : PreCrossedSystem k A (OneDimJordan k ε) ≃ Module.End k A × A`,
   the complete `7`-equation characterization `isCrossedSystem_oneDim_iff` restoring all `ε`
   factors in `(CP2)`–`(CP5)` (without the spurious condition `ε D(a_0) = D(a_0)`),
   `OneDimCrossedDatum`, and `jordanH2NabEquivOneDim`.
2. **Abelian specializations (`ε = 1` and `ε = 0`)**:
   - `isCrossedSystem_oneDim_of_mul_eq_zero_iff`: `D(D a_0) = ε • D a_0` and
     `2 D^3 - 3 ε D^2 + ε^2 D = 0`.
   - Sharp `ε = 1` matrix theorem (`jordanH2NabOneAbelianFinEquiv`,
     `jordanExtOneAbelianFinEquiv`):
     `H^2_nab(k_1, k_0^n) ≃ Ext(k_1, k_0^n) ≃ { D ∈ M_n(k) // 2 D^3 - 3 D^2 + D = 0 }`.
   - Sharp `ε = 0` classification (`jordanH2NabZeroEquivOfMulEqZero`,
     `jordanH2NabZeroAbelianFinEquiv`): `D^3 = 0` and `D^2(a_0) = 0`, modulo `a_0' = a_0 - 2 D r`.
3. **Erratum 3 disproofs**: counterexamples to `SatisfiesPaperOneDimEqs` at `ε = 0`
   (`paper_1420_1422_counterexample` on `Abelian (Fin 2 → ℚ)`, `paper_1423_1424_counterexample`
   on the `4`-dimensional nilpotent algebra `Nilp4`), and the `n = 1, 2` refutations
   (`paper_h2nab_zero_matrix_counterexamples`, including `IsEmpty` of the bijection claimed for
   `H^2_nab(ℚ_0, ℚ_0)`).

## Main declarations

- `preCrossedSystemEquivOneDim`, `isCrossedSystem_oneDim_iff`, `OneDimCrossedDatum`,
  `OneDimCrossedDatum.Cohomologous`, `jordanH2NabEquivOneDim`
- `isCrossedSystem_oneDim_of_mul_eq_zero_iff`, `jordanH2NabOneEquivOfMulEqZero`,
  `jordanH2NabOneAbelianFinEquiv`, `jordanExtOneAbelianFinEquiv`
- `ZeroCrossedDatum`, `ZeroCrossedDatum.Equiv`, `jordanH2NabZeroEquivOfMulEqZero`,
  `ZeroAbelianMatrixDatum`, `jordanH2NabZeroAbelianFinEquiv`
- `Nilp4`, `SatisfiesPaperOneDimEqs`, `paper_1420_1422_counterexample`,
  `paper_1423_1424_counterexample`, `paper_h2nab_zero_matrix_counterexamples`

## Source correspondence

- `main.tex`:
  - Section 3 (``), Abstract, Introduction — `preCrossedSystemEquivOneDim`,
    `isCrossedSystem_oneDim_iff`, `jordanH2NabEquivOneDim`, `jordanH2NabOneAbelianFinEquiv`,
    `jordanH2NabZeroAbelianFinEquiv`

## Formalization Notes

- In `` (`arXiv:2107.04970v4`), the paper lists `ε D(a_0) = D(a_0)` and drops
  factors of `ε` in `(CP5)` (effectively fixing `ε = 1` while asserting the equations for
  `ε ∈ {0, 1}`), and consequently asserts
  `H^2_nab(k_0, k_0^n) ≅ {D ∈ M_n(k) | 2 D^3 - 3 D^2 + D = 0}` in Abstract, Introduction, and
  ``. Both the general system and the matrix bijection fail at `ε = 0`
  (`paper_1420_1422_counterexample`, `paper_1423_1424_counterexample`,
  `paper_h2nab_zero_matrix_counterexamples`), whereas the cubic matrix bijection holds sharply for
  `ε = 1` (`jordanH2NabOneAbelianFinEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2107_04970

open CommJordan Matrix

/-! ### 1. General `1`-dimensional crossed systems and `H^2_nab(k_ε, A)` -/

section GeneralOneDim

/-- Bijection between `PreCrossedSystem k A (OneDimJordan k ε)` and `Module.End k A × A`. -/
def preCrossedSystemEquivOneDim (k A : Type*) [CommRing k] [AddCommGroup A] [Module k A]
    (ε : k) : PreCrossedSystem k A (OneDimJordan k ε) ≃ Module.End k A × A where
  toFun P := (P.leftAct ⟨1⟩, P.cocycle ⟨1⟩ ⟨1⟩)
  invFun p :=
    { leftAct :=
        { toFun := fun x ↦ x.val • p.1
          map_add' := fun _ _ ↦ add_smul _ _ _
          map_smul' := fun _ _ ↦ mul_smul _ _ _ }
      cocycle :=
        { toFun := fun x ↦
            { toFun := fun y ↦ (x.val * y.val) • p.2
              map_add' := fun y₁ y₂ ↦ by
                change (x.val * (y₁.val + y₂.val)) • p.2 =
                  (x.val * y₁.val) • p.2 + (x.val * y₂.val) • p.2
                rw [mul_add, add_smul]
              map_smul' := fun r y ↦ by
                change (x.val * (r * y.val)) • p.2 = r • ((x.val * y.val) • p.2)
                rw [mul_left_comm, mul_smul] }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
            change ((x₁.val + x₂.val) * y.val) • p.2 =
              (x₁.val * y.val) • p.2 + (x₂.val * y.val) • p.2
            rw [add_mul, add_smul]
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
            change ((r * x.val) * y.val) • p.2 = r • ((x.val * y.val) • p.2)
            rw [mul_assoc, mul_smul] } }
  left_inv P := by
    have hx : ∀ x : OneDimJordan k ε, x = x.val • (⟨1⟩ : OneDimJordan k ε) := fun x ↦
      OneDimJordan.ext (by simp)
    refine PreCrossedSystem.ext (LinearMap.ext fun x ↦ LinearMap.ext fun a ↦ ?_)
      (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
    · conv_rhs => rw [hx x]
      simp only [map_smul, LinearMap.smul_apply]; rfl
    · conv_rhs => rw [hx x, hx y]
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      change (x.val * y.val) • (P.cocycle ⟨1⟩) ⟨1⟩ = (y.val * x.val) • (P.cocycle ⟨1⟩) ⟨1⟩
      rw [mul_comm x.val y.val]
  right_inv p := Prod.ext (LinearMap.ext fun _ ↦ one_smul k _) (by dsimp; rw [mul_one, one_smul])

@[simp, grind =] theorem preCrossedSystemEquivOneDim_apply {k A : Type*} [CommRing k]
    [AddCommGroup A] [Module k A] (ε : k) (P : PreCrossedSystem k A (OneDimJordan k ε)) :
    preCrossedSystemEquivOneDim k A ε P = (P.leftAct ⟨1⟩, P.cocycle ⟨1⟩ ⟨1⟩) := rfl

@[simp, grind =] theorem preCrossedSystemEquivOneDim_symm_leftAct {k A : Type*} [CommRing k]
    [AddCommGroup A] [Module k A] (ε : k) (D : Module.End k A) (a0 : A)
    (x : OneDimJordan k ε) (a : A) :
    ((preCrossedSystemEquivOneDim k A ε).symm (D, a0)).leftAct x a = x.val • D a := rfl

@[simp, grind =] theorem preCrossedSystemEquivOneDim_symm_cocycle {k A : Type*} [CommRing k]
    [AddCommGroup A] [Module k A] (ε : k) (D : Module.End k A) (a0 : A)
    (x y : OneDimJordan k ε) :
    ((preCrossedSystemEquivOneDim k A ε).symm (D, a0)).cocycle x y = (x.val * y.val) • a0 := rfl

section Compatibilities

variable {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A]

private lemma polarizationMap_smul_left {W : Type*} [NonUnitalNonAssocRing W] [Module k W]
    [SMulCommClass k W W] [IsScalarTower k W W] (c : k) (x y z : W) :
    polarizationMap (c • x) y z = (c ^ 2) • polarizationMap x y z := by
  simp only [polarizationMap_apply, associator_apply, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, ← Nat.cast_smul_eq_nsmul k 2, smul_smul, sq, mul_comm (↑(2 : ℕ) : k) (c * c)]

private lemma polarizationMap_smul_mid {W : Type*} [NonUnitalNonAssocRing W] [Module k W]
    [SMulCommClass k W W] [IsScalarTower k W W] (c : k) (x y z : W) :
    polarizationMap x (c • y) z = c • polarizationMap x y z := by
  simp only [polarizationMap_apply, associator_apply, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, ← Nat.cast_smul_eq_nsmul k 2, smul_smul, mul_comm (↑(2 : ℕ) : k) c]

private lemma polarizationMap_smul_right {W : Type*} [NonUnitalNonAssocRing W] [Module k W]
    [SMulCommClass k W W] [IsScalarTower k W W] (c : k) (x y z : W) :
    polarizationMap x y (c • z) = c • polarizationMap x y z := by
  simp only [polarizationMap_apply, associator_apply, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, ← Nat.cast_smul_eq_nsmul k 2, smul_smul, mul_comm (↑(2 : ℕ) : k) c]

omit [SMulCommClass k A A] in
private lemma cp5_unit_terms (ε : k) (D : Module.End k A) (a0 a b : A) :
    let P := (preCrossedSystemEquivOneDim k A ε).symm (D, a0)
    let Ω := P.toExtendingDatum
    let T1 : A := D (a * a * b) - a * a * D b + (2 : k) • (D a * b * a - D a * (b * a))
    let T2 : A := a0 * b * a + ε • (D b * a) - a0 * (b * a) - ε • D (b * a) +
      (2 : k) • (D (D a * b) - D a * D b)
    let T3 : A := D (D (a * a)) - a * a * a0 - ε • D (a * a) + (2 : k) • (D (D a) * a - D a * D a)
    let T4 : A := (2 : k) • D (D (D a)) - (3 * ε) • D (D a) + (ε ^ 2) • D a +
      a * D a0 + ε • (a0 * a) - (3 : k) • (a0 * D a)
    polarizationMap (UnifiedProd.inl Ω a) (UnifiedProd.inl Ω b) (UnifiedProd.inr Ω ⟨1⟩) =
        ⟨T1, 0⟩ ∧
      polarizationMap (UnifiedProd.inr Ω ⟨1⟩) (UnifiedProd.inl Ω b) (UnifiedProd.inl Ω a) =
        ⟨T2, 0⟩ ∧
      polarizationMap (UnifiedProd.inl Ω a) (UnifiedProd.inr Ω ⟨1⟩) (UnifiedProd.inr Ω ⟨1⟩) =
        ⟨T3, 0⟩ ∧
      polarizationMap (UnifiedProd.inr Ω ⟨1⟩) (UnifiedProd.inr Ω ⟨1⟩) (UnifiedProd.inl Ω a) =
        ⟨T4, 0⟩ := by
  intro P Ω T1 T2 T3 T4
  have hinl : ∀ u : A, UnifiedProd.inl Ω u = ⟨u, ⟨0⟩⟩ := fun _ ↦ rfl
  have hinr : UnifiedProd.inr Ω ⟨1⟩ = ⟨0, ⟨1⟩⟩ := rfl
  have hmul : ∀ (u₁ u₂ : A) (x₁ x₂ : k),
      (⟨u₁, ⟨x₁⟩⟩ : UnifiedProd Ω) * ⟨u₂, ⟨x₂⟩⟩ =
        ⟨u₁ * u₂ + x₁ • D u₂ + x₂ • D u₁ + (x₁ * x₂) • a0, ⟨ε * x₁ * x₂⟩⟩ :=
    fun u₁ u₂ x₁ x₂ ↦ UnifiedProd.ext rfl
      (by change 0 + 0 + (⟨x₁⟩ * ⟨x₂⟩ : OneDimJordan k ε) = ⟨ε * x₁ * x₂⟩
          rw [zero_add, zero_add]; rfl)
  refine ⟨UnifiedProd.ext ?_ (OneDimJordan.ext ?_), UnifiedProd.ext ?_ (OneDimJordan.ext ?_),
    UnifiedProd.ext ?_ (OneDimJordan.ext ?_), UnifiedProd.ext ?_ (OneDimJordan.ext ?_)⟩
  · simp only [polarizationMap_apply, associator_apply, hinl, hinr, UnifiedProd.add_fst,
      UnifiedProd.sub_fst, UnifiedProd.smul_fst, ← Nat.cast_smul_eq_nsmul k 2, hmul,
      zero_smul, zero_mul, mul_zero, one_smul, add_zero, zero_add]
    dsimp only [T1]; abel
  · simp only [polarizationMap_apply, associator_apply, hinl, hinr, UnifiedProd.add_snd,
      UnifiedProd.sub_snd, UnifiedProd.smul_snd, ← Nat.cast_smul_eq_nsmul k 2, hmul,
      OneDimJordan.val_add, OneDimJordan.val_smul, OneDimJordan.val_zero, mul_zero, zero_mul,
      sub_self, add_zero]
  · simp only [polarizationMap_apply, associator_apply, hinl, hinr, UnifiedProd.add_fst,
      UnifiedProd.sub_fst, UnifiedProd.smul_fst, ← Nat.cast_smul_eq_nsmul k 2, hmul,
      map_zero, map_add, map_smul, zero_smul, smul_zero, zero_mul, mul_zero, one_smul, mul_one,
      add_zero, zero_add, add_mul, smul_mul_assoc]
    dsimp only [T2]; simp only [smul_sub]; abel
  · simp only [polarizationMap_apply, associator_apply, hinl, hinr, UnifiedProd.add_snd,
      UnifiedProd.sub_snd, UnifiedProd.smul_snd, ← Nat.cast_smul_eq_nsmul k 2, hmul,
      OneDimJordan.val_add, OneDimJordan.val_smul, OneDimJordan.val_zero, mul_zero, zero_mul,
      sub_self, add_zero]
  · simp only [polarizationMap_apply, associator_apply, hinl, hinr, UnifiedProd.add_fst,
      UnifiedProd.sub_fst, UnifiedProd.smul_fst, ← Nat.cast_smul_eq_nsmul k 2, hmul,
      map_zero, zero_smul, smul_zero, zero_mul, mul_zero, one_smul, mul_one, add_zero, zero_add]
    dsimp only [T3]; simp only [smul_sub]; abel
  · simp only [polarizationMap_apply, associator_apply, hinl, hinr, UnifiedProd.add_snd,
      UnifiedProd.sub_snd, UnifiedProd.smul_snd, ← Nat.cast_smul_eq_nsmul k 2, hmul,
      OneDimJordan.val_add, OneDimJordan.val_smul, OneDimJordan.val_zero, mul_zero, zero_mul,
      sub_self, add_zero]
  · simp only [polarizationMap_apply, associator_apply, hinl, hinr, UnifiedProd.add_fst,
      UnifiedProd.sub_fst, UnifiedProd.smul_fst, ← Nat.cast_smul_eq_nsmul k 2, Nat.cast_ofNat,
      hmul, map_zero, map_add, map_smul, zero_smul, smul_zero, zero_mul, mul_zero, one_smul,
      mul_one, add_zero, zero_add, add_mul, smul_mul_assoc, smul_add, smul_smul,
      mul_comm (D a) a0, mul_comm (D a0) a]
    have h3D2 : (3 * ε) • D (D a) = ε • D (D a) + (2 : k) • (ε • D (D a)) := by
      rw [smul_smul, ← add_smul]; congr 1; ring
    have h3a0 : (3 : k) • (a0 * D a) = a0 * D a + (2 : k) • (a0 * D a) := by
      rw [show (3 : k) = 1 + 2 by norm_num, add_smul, one_smul]
    dsimp only [T4]
    rw [h3D2, h3a0, show ε * ε = ε ^ 2 by ring,
      show (2 : k) • (D (D (D a)) - (a0 * D a + ε • D (D a))) =
        (2 : k) • D (D (D a)) - (2 : k) • (a0 * D a) - (2 : k) • (ε • D (D a)) by
        simp only [smul_sub, smul_add]; abel]
    abel
  · simp only [polarizationMap_apply, associator_apply, hinl, hinr, UnifiedProd.add_snd,
      UnifiedProd.sub_snd, UnifiedProd.smul_snd, ← Nat.cast_smul_eq_nsmul k 2, hmul,
      OneDimJordan.val_add, OneDimJordan.val_smul, OneDimJordan.val_zero, mul_zero, zero_mul,
      sub_self, add_zero]

/-- Complete repaired characterization of `1`-dimensional Jordan crossed systems
`IsCrossedSystem ((preCrossedSystemEquivOneDim k A ε).symm (D, a_0))` over any commutative ring
`k` with `Invertible (2 : k)`, restoring all `ε` factors and dropping the spurious constraint
`ε D(a_0) = D(a_0)`. -/
theorem isCrossedSystem_oneDim_iff [Invertible (2 : k)] [IsCommJordan A] (ε : k)
    (D : Module.End k A) (a0 : A) :
    IsCrossedSystem ((preCrossedSystemEquivOneDim k A ε).symm (D, a0)) ↔
      (∀ a : A, a * D (a * a) = a * a * D a) ∧
      (∀ a : A, D (a0 * a) = a0 * D a) ∧
      (D (D a0) = a0 * a0 + ε • D a0) ∧
      (∀ a b : A, D (a * a * b) - a * a * D b + (2 : k) • (D a * b * a - D a * (b * a)) = 0) ∧
      (∀ a b : A, a0 * b * a + ε • (D b * a) - a0 * (b * a) - ε • D (b * a) +
        (2 : k) • (D (D a * b) - D a * D b) = 0) ∧
      (∀ a : A, D (D (a * a)) - a * a * a0 - ε • D (a * a) +
        (2 : k) • (D (D a) * a - D a * D a) = 0) ∧
      (∀ a : A, (2 : k) • D (D (D a)) - (3 * ε) • D (D a) + (ε ^ 2) • D a +
        a * D a0 + ε • (a0 * a) - (3 : k) • (a0 * D a) = 0) := by
  let P := (preCrossedSystemEquivOneDim k A ε).symm (D, a0)
  rw [isCrossedSystem_iff_CP1_to_CP5]
  have hCP1 : P.SatisfiesCP1 := fun x y ↦ by
    simp only [P, preCrossedSystemEquivOneDim_symm_cocycle, mul_comm x.val y.val]
  have hCP2 : P.SatisfiesCP2 ↔ ∀ a : A, a * D (a * a) = a * a * D a := by
    rw [PreCrossedSystem.satisfiesCP2_def]
    refine ⟨fun h a ↦ by simpa [P] using h a ⟨1⟩, fun h a x ↦ ?_⟩
    simp only [P, preCrossedSystemEquivOneDim_symm_leftAct, mul_smul_comm, h a]
  have hCP3 : P.SatisfiesCP3 ↔ ∀ a : A, D (a0 * a) = a0 * D a := by
    rw [PreCrossedSystem.satisfiesCP3_def]
    refine ⟨fun h a ↦ ?_, fun h a x ↦ ?_⟩
    · have h1 := h a ⟨1⟩
      simp only [P, preCrossedSystemEquivOneDim_symm_leftAct,
        preCrossedSystemEquivOneDim_symm_cocycle, OneDimJordan.val_mul, mul_one,
        one_smul, map_smul] at h1
      exact add_right_cancel h1
    · simp only [P, preCrossedSystemEquivOneDim_symm_leftAct,
        preCrossedSystemEquivOneDim_symm_cocycle, OneDimJordan.val_mul, smul_mul_assoc,
        mul_smul_comm, map_smul, smul_smul, h a]
      rw [congrArg (· • D (D a))
          (by ring : x.val * (ε * x.val * x.val) = ε * x.val * x.val * x.val),
        congrArg (· • (a0 * D a)) (by ring : x.val * x.val * x.val = x.val * (x.val * x.val))]
  have hCP4 : P.SatisfiesCP4 ↔ D (D a0) = a0 * a0 + ε • D a0 := by
    rw [PreCrossedSystem.satisfiesCP4_def]
    refine ⟨fun h ↦ ?_, fun h x y ↦ ?_⟩
    · have h1 := h ⟨1⟩ ⟨1⟩
      simp only [P, preCrossedSystemEquivOneDim_symm_leftAct,
        preCrossedSystemEquivOneDim_symm_cocycle, OneDimJordan.val_mul, mul_one,
        one_smul, map_smul] at h1
      have hadd := add_right_cancel h1
      have hadd' : D (D a0) + ε • D a0 = (a0 * a0 + ε • D a0) + ε • D a0 := by
        rw [hadd, add_assoc]
      exact add_right_cancel hadd'
    · simp only [P, preCrossedSystemEquivOneDim_symm_leftAct,
        preCrossedSystemEquivOneDim_symm_cocycle, OneDimJordan.val_mul, smul_mul_assoc,
        mul_smul_comm, map_smul, smul_smul, h, smul_add]
      rw [congrArg (· • (a0 * a0))
          (by ring : x.val * x.val * y.val * x.val = x.val * y.val * (x.val * x.val)),
        congrArg (· • D a0)
          (by ring : x.val * x.val * y.val * (x.val * ε) = x.val * y.val * (ε * x.val * x.val)),
        congrArg (· • D a0)
          (by ring : ε * x.val * x.val * y.val * x.val = x.val * x.val * (ε * x.val * y.val)),
        congrArg (· • a0)
          (by ring :
            ε * (ε * x.val * x.val) * y.val * x.val = ε * x.val * x.val * (ε * x.val * y.val))]
  have hCP5 : P.SatisfiesCP5 ↔
      (∀ a b : A, D (a * a * b) - a * a * D b + (2 : k) • (D a * b * a - D a * (b * a)) = 0) ∧
      (∀ a b : A, a0 * b * a + ε • (D b * a) - a0 * (b * a) - ε • D (b * a) +
        (2 : k) • (D (D a * b) - D a * D b) = 0) ∧
      (∀ a : A, D (D (a * a)) - a * a * a0 - ε • D (a * a) +
        (2 : k) • (D (D a) * a - D a * D a) = 0) ∧
      (∀ a : A, (2 : k) • D (D (D a)) - (3 * ε) • D (D a) + (ε ^ 2) • D a +
        a * D a0 + ε • (a0 * a) - (3 : k) • (a0 * D a) = 0) := by
    rw [PreCrossedSystem.satisfiesCP5_def, ExtendingDatum.satisfiesE8_def]
    have hsum : ∀ (a b : A) (x y : OneDimJordan k ε),
        let T1 := D (a * a * b) - a * a * D b + (2 : k) • (D a * b * a - D a * (b * a))
        let T2 := a0 * b * a + ε • (D b * a) - a0 * (b * a) - ε • D (b * a) +
          (2 : k) • (D (D a * b) - D a * D b)
        let T3 := D (D (a * a)) - a * a * a0 - ε • D (a * a) + (2 : k) • (D (D a) * a - D a * D a)
        let T4 := (2 : k) • D (D (D a)) - (3 * ε) • D (D a) + (ε ^ 2) • D a +
          a * D a0 + ε • (a0 * a) - (3 : k) • (a0 * D a)
        (polarizationMap (UnifiedProd.inl P.toExtendingDatum a)
            (UnifiedProd.inl P.toExtendingDatum b) (UnifiedProd.inr P.toExtendingDatum x) +
          polarizationMap (UnifiedProd.inr P.toExtendingDatum x)
            (UnifiedProd.inl P.toExtendingDatum b) (UnifiedProd.inl P.toExtendingDatum a) +
          polarizationMap (UnifiedProd.inl P.toExtendingDatum a)
            (UnifiedProd.inr P.toExtendingDatum y) (UnifiedProd.inr P.toExtendingDatum x) +
          polarizationMap (UnifiedProd.inr P.toExtendingDatum x)
            (UnifiedProd.inr P.toExtendingDatum y) (UnifiedProd.inl P.toExtendingDatum a) = 0) ↔
          x.val • T1 + (x.val ^ 2) • T2 + (x.val * y.val) • T3 + (x.val ^ 2 * y.val) • T4 = 0 := by
      intro a b x y T1 T2 T3 T4
      have hx_eq : UnifiedProd.inr P.toExtendingDatum x =
          x.val • UnifiedProd.inr P.toExtendingDatum ⟨1⟩ := by
        rw [← map_smul]; congr 1; exact OneDimJordan.ext (by simp)
      have hy_eq : UnifiedProd.inr P.toExtendingDatum y =
          y.val • UnifiedProd.inr P.toExtendingDatum ⟨1⟩ := by
        rw [← map_smul]; congr 1; exact OneDimJordan.ext (by simp)
      rw [hx_eq, hy_eq, polarizationMap_smul_right, polarizationMap_smul_left,
        polarizationMap_smul_mid, polarizationMap_smul_right, smul_smul,
        polarizationMap_smul_left, polarizationMap_smul_mid, smul_smul]
      obtain ⟨h1, h2, h3, h4⟩ := cp5_unit_terms ε D a0 a b
      rw [h1, h2, h3, h4, UnifiedProd.ext_iff]
      simp only [UnifiedProd.add_fst, UnifiedProd.smul_fst, UnifiedProd.zero_fst,
        UnifiedProd.add_snd, UnifiedProd.smul_snd, UnifiedProd.zero_snd, smul_zero, add_zero,
        and_true]
      dsimp only [T1, T2, T3, T4]
      rw [mul_comm y.val x.val]
    constructor
    · intro hE8
      have hT12 : ∀ a b : A,
          (D (a * a * b) - a * a * D b + (2 : k) • (D a * b * a - D a * (b * a)) = 0) ∧
          (a0 * b * a + ε • (D b * a) - a0 * (b * a) - ε • D (b * a) +
            (2 : k) • (D (D a * b) - D a * D b) = 0) := by
        intro a b
        have hp := (hsum a b ⟨1⟩ ⟨0⟩).mp (hE8 a b ⟨1⟩ ⟨0⟩)
        have hm := (hsum a b ⟨-1⟩ ⟨0⟩).mp (hE8 a b ⟨-1⟩ ⟨0⟩)
        dsimp at hp hm
        simp only [one_smul, one_pow, mul_zero, zero_smul, add_zero, neg_smul, neg_sq] at hp hm
        have h2T1 : (2 : k) • (D (a * a * b) - a * a * D b +
            (2 : k) • (D a * b * a - D a * (b * a))) = 0 := by
          have hsub := congrArg₂ (· - ·) hp hm
          rw [sub_self] at hsub
          rw [two_smul, ← hsub]
          abel
        have h2T2 : (2 : k) • (a0 * b * a + ε • (D b * a) - a0 * (b * a) - ε • D (b * a) +
            (2 : k) • (D (D a * b) - D a * D b)) = 0 := by
          have hadd := congrArg₂ (· + ·) hp hm
          rw [add_zero] at hadd
          rw [two_smul, ← hadd]
          abel
        exact ⟨by simpa [smul_smul] using congrArg (⅟(2 : k) • ·) h2T1,
          by simpa [smul_smul] using congrArg (⅟(2 : k) • ·) h2T2⟩
      refine ⟨fun a b ↦ (hT12 a b).1, fun a b ↦ (hT12 a b).2, fun a ↦ ?_, fun a ↦ ?_⟩
      · have hp := (hsum a 0 ⟨1⟩ ⟨1⟩).mp (hE8 a 0 ⟨1⟩ ⟨1⟩)
        have hm := (hsum a 0 ⟨-1⟩ ⟨1⟩).mp (hE8 a 0 ⟨-1⟩ ⟨1⟩)
        dsimp at hp hm
        rw [(hT12 a 0).1, (hT12 a 0).2] at hp hm
        simp only [smul_zero, zero_add, one_mul, one_smul, one_pow, neg_mul, neg_sq,
          neg_smul] at hp hm
        have h2T3 : (2 : k) • (D (D (a * a)) - a * a * a0 - ε • D (a * a) +
            (2 : k) • (D (D a) * a - D a * D a)) = 0 := by
          have hsub := congrArg₂ (· - ·) hp hm
          rw [sub_self] at hsub
          rw [two_smul, ← hsub]
          abel
        simpa [smul_smul] using congrArg (⅟(2 : k) • ·) h2T3
      · have hp := (hsum a 0 ⟨1⟩ ⟨1⟩).mp (hE8 a 0 ⟨1⟩ ⟨1⟩)
        have hm := (hsum a 0 ⟨-1⟩ ⟨1⟩).mp (hE8 a 0 ⟨-1⟩ ⟨1⟩)
        dsimp at hp hm
        rw [(hT12 a 0).1, (hT12 a 0).2] at hp hm
        simp only [smul_zero, zero_add, one_mul, one_smul, one_pow, neg_mul, neg_sq,
          neg_smul] at hp hm
        have h2T4 : (2 : k) • ((2 : k) • D (D (D a)) - (3 * ε) • D (D a) + (ε ^ 2) • D a +
            a * D a0 + ε • (a0 * a) - (3 : k) • (a0 * D a)) = 0 := by
          have hadd := congrArg₂ (· + ·) hp hm
          rw [add_zero] at hadd
          rw [two_smul, ← hadd]
          abel
        simpa [smul_smul] using congrArg (⅟(2 : k) • ·) h2T4
    · rintro ⟨h1, h2, h3, h4⟩ a b x y
      exact (hsum a b x y).mpr (by simp only [h1 a b, h2 a b, h3 a, h4 a, smul_zero, add_zero])
  rw [hCP2, hCP3, hCP4, hCP5]
  exact ⟨fun ⟨_, c2, c3, c4, c1, c2', c3', c4'⟩ ↦ ⟨c2, c3, c4, c1, c2', c3', c4'⟩,
    fun ⟨c2, c3, c4, c1, c2', c3', c4'⟩ ↦ ⟨hCP1, c2, c3, c4, c1, c2', c3', c4'⟩⟩

end Compatibilities

section CohomologyDatum

variable (k A : Type*) [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A] (ε : k)

/-- Bundled `1`-dimensional crossed system datum `(D, a_0) ∈ End_k(A) × A` over `OneDimJordan k ε`
satisfying the complete `7` compatibility equations. -/
@[ext]
structure OneDimCrossedDatum where
  /-- Linear endomorphism `D ∈ End_k(A)`. -/
  D : Module.End k A
  /-- Cocycle element `a_0 ∈ A`. -/
  a0 : A
  /-- `(CP2)`: `a * D(a^2) = a^2 * D(a)`. -/
  cp2 : ∀ a : A, a * D (a * a) = a * a * D a
  /-- `(CP3)`: `D(a_0 * a) = a_0 * D(a)`. -/
  cp3 : ∀ a : A, D (a0 * a) = a0 * D a
  /-- `(CP4)`: `D^2(a_0) = a_0^2 + ε D(a_0)`. -/
  cp4 : D (D a0) = a0 * a0 + ε • D a0
  /-- First component of `(CP5)` (homogeneous degree `(2, 1)` in `(A, k)`). -/
  cp5_t1 : ∀ a b : A, D (a * a * b) - a * a * D b + (2 : k) • (D a * b * a - D a * (b * a)) = 0
  /-- Second component of `(CP5)` (homogeneous degree `(1, 1)` in `(a, b)` and `2` in `k`). -/
  cp5_t2 : ∀ a b : A, a0 * b * a + ε • (D b * a) - a0 * (b * a) - ε • D (b * a) +
    (2 : k) • (D (D a * b) - D a * D b) = 0
  /-- Third component of `(CP5)` (homogeneous degree `(2, 2)` in `(A, k)`). -/
  cp5_t3 : ∀ a : A, D (D (a * a)) - a * a * a0 - ε • D (a * a) +
    (2 : k) • (D (D a) * a - D a * D a) = 0
  /-- Fourth component of `(CP5)` (homogeneous degree `(1, 3)` in `(A, k)`). -/
  cp5_t4 : ∀ a : A, (2 : k) • D (D (D a)) - (3 * ε) • D (D a) + (ε ^ 2) • D a +
    a * D a0 + ε • (a0 * a) - (3 : k) • (a0 * D a) = 0

namespace OneDimCrossedDatum

variable {k A ε}

theorem ext_fields {P Q : OneDimCrossedDatum k A ε} (hD : P.D = Q.D) (ha0 : P.a0 = Q.a0) :
    P = Q := by
  cases P; cases Q; cases hD; cases ha0; rfl

/-- Trivial zero crossed system datum `(0, 0)`. -/
def zero : OneDimCrossedDatum k A ε where
  D := 0; a0 := 0
  cp2 := fun _ ↦ by simp
  cp3 := fun _ ↦ by simp
  cp4 := by simp
  cp5_t1 := fun _ _ ↦ by simp
  cp5_t2 := fun _ _ ↦ by simp
  cp5_t3 := fun _ ↦ by simp
  cp5_t4 := fun _ ↦ by simp

instance instInhabited : Inhabited (OneDimCrossedDatum k A ε) := ⟨zero⟩

/-- Cohomology equivalence `(D, a_0) ≈ (D', a_0')` on `OneDimCrossedDatum k A ε`. -/
def Cohomologous (P P' : OneDimCrossedDatum k A ε) : Prop :=
  ∃ r : A, (∀ a : A, P'.D a = P.D a - a * r) ∧ P'.a0 = P.a0 + r * r - (2 : k) • P.D r + ε • r

@[simp, grind =] theorem cohomologous_iff (P P' : OneDimCrossedDatum k A ε) :
    Cohomologous P P' ↔
      ∃ r : A, (∀ a : A, P'.D a = P.D a - a * r) ∧
        P'.a0 = P.a0 + r * r - (2 : k) • P.D r + ε • r := Iff.rfl

section OverInvertibleTwo

variable [SMulCommClass k A A] [IsScalarTower k A A] [Invertible (2 : k)] [IsCommJordan A]

/-- Construct a `CrossedSystem k A (OneDimJordan k ε)` from `P : OneDimCrossedDatum k A ε`. -/
def toCrossedSystem (P : OneDimCrossedDatum k A ε) :
    CrossedSystem k A (OneDimJordan k ε) where
  toPreCrossedSystem := (preCrossedSystemEquivOneDim k A ε).symm (P.D, P.a0)
  isCrossed := (isCrossedSystem_oneDim_iff ε P.D P.a0).mpr
    ⟨P.cp2, P.cp3, P.cp4, P.cp5_t1, P.cp5_t2, P.cp5_t3, P.cp5_t4⟩

/-- Equivalence `CrossedSystem k A (OneDimJordan k ε) ≃ OneDimCrossedDatum k A ε`. -/
def crossedSystemEquiv : CrossedSystem k A (OneDimJordan k ε) ≃ OneDimCrossedDatum k A ε where
  toFun C :=
    let p := preCrossedSystemEquivOneDim k A ε C.toPreCrossedSystem
    have h := (isCrossedSystem_oneDim_iff ε p.1 p.2).mp <| by
      have heq : (preCrossedSystemEquivOneDim k A ε).symm p = C.toPreCrossedSystem :=
        (preCrossedSystemEquivOneDim k A ε).left_inv C.toPreCrossedSystem
      rw [heq]; exact C.isCrossed
    { D := p.1, a0 := p.2, cp2 := h.1, cp3 := h.2.1, cp4 := h.2.2.1, cp5_t1 := h.2.2.2.1,
      cp5_t2 := h.2.2.2.2.1, cp5_t3 := h.2.2.2.2.2.1, cp5_t4 := h.2.2.2.2.2.2 }
  invFun := toCrossedSystem
  left_inv C := CrossedSystem.ext
    (congrArg PreCrossedSystem.leftAct
      ((preCrossedSystemEquivOneDim k A ε).left_inv C.toPreCrossedSystem))
    (congrArg PreCrossedSystem.cocycle
      ((preCrossedSystemEquivOneDim k A ε).left_inv C.toPreCrossedSystem))
  right_inv P := ext_fields
    (congrArg Prod.fst ((preCrossedSystemEquivOneDim k A ε).right_inv (P.D, P.a0)))
    (congrArg Prod.snd ((preCrossedSystemEquivOneDim k A ε).right_inv (P.D, P.a0)))

theorem cohomologous_iff_crossedSystem (P P' : OneDimCrossedDatum k A ε) :
    P.Cohomologous P' ↔ P.toCrossedSystem.Cohomologous P'.toCrossedSystem := by
  rw [cohomologous_iff, CrossedSystem.cohomologous_iff]
  constructor
  · rintro ⟨r₀, hD, ha0⟩
    let r : OneDimJordan k ε →ₗ[k] A :=
      { toFun := fun x ↦ x.val • r₀, map_add' := fun _ _ ↦ add_smul _ _ _,
        map_smul' := fun _ _ ↦ mul_smul _ _ _ }
    refine ⟨r, fun a x ↦ ?_, fun x y ↦ ?_⟩
    · simp only [toCrossedSystem, preCrossedSystemEquivOneDim_symm_leftAct]
      have hrx : r x = x.val • r₀ := rfl
      rw [hD a, hrx, smul_sub, ← mul_smul_comm]
    · simp only [toCrossedSystem, preCrossedSystemEquivOneDim_symm_cocycle,
        preCrossedSystemEquivOneDim_symm_leftAct]
      change (x.val * y.val) • P'.a0 =
        (x.val * y.val) • P.a0 + (ε * x.val * y.val) • r₀ +
          (x.val • r₀) * (y.val • r₀) - x.val • P.D (y.val • r₀) - y.val • P.D (x.val • r₀)
      rw [ha0, smul_add, smul_sub, smul_add, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
        smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      rw [congrArg (· • r₀) (by ring : ε * x.val * y.val = x.val * y.val * ε),
        congrArg (· • P.D r₀) (by ring : x.val * y.val * 2 = x.val * y.val + y.val * x.val),
        add_smul]
      abel
  · rintro ⟨r, h1, h2⟩
    refine ⟨r ⟨1⟩, fun a ↦ by simpa [toCrossedSystem] using h1 a ⟨1⟩, ?_⟩
    have h21 := h2 ⟨1⟩ ⟨1⟩
    simp only [toCrossedSystem, preCrossedSystemEquivOneDim_symm_cocycle,
      preCrossedSystemEquivOneDim_symm_leftAct, mul_one, one_smul] at h21
    have h11 : (⟨1⟩ : OneDimJordan k ε) * ⟨1⟩ = ⟨ε⟩ := OneDimJordan.ext (by simp)
    have hr : r ⟨ε⟩ = ε • r ⟨1⟩ := by
      have : (⟨ε⟩ : OneDimJordan k ε) = ε • ⟨1⟩ := OneDimJordan.ext (by simp)
      rw [this, map_smul]
    rw [h11, hr] at h21
    rw [h21, ← one_add_one_eq_two, add_smul, one_smul]
    abel

theorem equivalence_cohomologous : Equivalence (Cohomologous (k := k) (A := A) (ε := ε)) :=
  ⟨fun P ↦ (cohomologous_iff_crossedSystem P P).mpr (CrossedSystem.equivalence_cohomologous.refl _),
   fun {P₁ P₂} h ↦ (cohomologous_iff_crossedSystem P₂ P₁).mpr
     (CrossedSystem.equivalence_cohomologous.symm ((cohomologous_iff_crossedSystem P₁ P₂).mp h)),
   fun {P₁ P₂ P₃} h₁₂ h₂₃ ↦ (cohomologous_iff_crossedSystem P₁ P₃).mpr
     (CrossedSystem.equivalence_cohomologous.trans
       ((cohomologous_iff_crossedSystem P₁ P₂).mp h₁₂)
       ((cohomologous_iff_crossedSystem P₂ P₃).mp h₂₃))⟩

variable (k A ε) in
/-- Setoid on `OneDimCrossedDatum k A ε`. -/
def setoid : Setoid (OneDimCrossedDatum k A ε) := ⟨Cohomologous, equivalence_cohomologous⟩

end OverInvertibleTwo

end OneDimCrossedDatum

end CohomologyDatum

/-- Explicit parametrization of `H^2_nab(OneDimJordan k ε, A)` via `OneDimCrossedDatum k A ε`. -/
def jordanH2NabEquivOneDim (k A : Type*) [Field k] [Invertible (2 : k)]
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A] (ε : k) :
    JordanH2Nab k (OneDimJordan k ε) A ≃ Quotient (OneDimCrossedDatum.setoid k A ε) :=
  let e := OneDimCrossedDatum.crossedSystemEquiv (k := k) (A := A) (ε := ε)
  { toFun := Quotient.lift (fun C ↦ Quotient.mk (OneDimCrossedDatum.setoid k A ε) (e C))
      fun C₁ C₂ (h : C₁.Cohomologous C₂) ↦ Quotient.sound <|
        (OneDimCrossedDatum.cohomologous_iff_crossedSystem (e C₁) (e C₂)).mpr <| by
          change (e.symm (e C₁)).Cohomologous (e.symm (e C₂))
          rwa [e.symm_apply_apply, e.symm_apply_apply]
    invFun := Quotient.lift
      (fun P ↦ Quotient.mk (CrossedSystem.setoid k A (OneDimJordan k ε)) P.toCrossedSystem)
      fun P₁ P₂ h ↦ Quotient.sound ((OneDimCrossedDatum.cohomologous_iff_crossedSystem P₁ P₂).mp h)
    left_inv := fun q ↦ Quotient.inductionOn q fun C ↦
      congrArg (Quotient.mk (CrossedSystem.setoid k A (OneDimJordan k ε))) (e.left_inv C)
    right_inv := fun q ↦ Quotient.inductionOn q fun P ↦
      congrArg (Quotient.mk (OneDimCrossedDatum.setoid k A ε)) (e.right_inv P) }

end GeneralOneDim

/-! ### 2. Abelian specializations (`ε = 1` and `ε = 0`) -/

section AbelianSpecializations

/-- Canonical `k`-algebra isomorphism between `n × n` matrices and `Module.End k` on
`CommJordan.Abelian (Fin n → k)`. -/
def endMatAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) k ≃ₐ[k] Module.End k (CommJordan.Abelian (Fin n → k)) :=
  let e := CommJordan.Abelian.toLinearEquiv k (Fin n → k)
  { toFun := fun M ↦ e.symm.toLinearMap.comp ((Matrix.toLinAlgEquiv' M).comp e.toLinearMap)
    invFun := fun D ↦
      LinearMap.toMatrixAlgEquiv' (e.toLinearMap.comp (D.comp e.symm.toLinearMap))
    left_inv := fun M ↦ by
      have hc : (e.toLinearMap.comp ((e.symm.toLinearMap.comp
          ((Matrix.toLinAlgEquiv' M).comp e.toLinearMap)).comp e.symm.toLinearMap)) =
          Matrix.toLinAlgEquiv' M := by
        ext v i
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      dsimp only
      rw [hc, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
    right_inv := fun D ↦ by
      ext v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', LinearEquiv.symm_apply_apply]
    map_mul' := fun M N ↦ LinearMap.ext fun v ↦ by
      simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_mulVec]
    map_add' := fun M N ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        map_add, Matrix.toLinAlgEquiv'_apply]
    commutes' := fun r ↦ LinearMap.ext fun v ↦ by
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
        one_apply_eq_self, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] }

@[simp, grind =] theorem endMatAlgEquiv_apply {k : Type*} [CommRing k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) (a : CommJordan.Abelian (Fin n → k)) :
    endMatAlgEquiv k n M a =
      (CommJordan.Abelian.toLinearEquiv k (Fin n → k)).symm (M *ᵥ a.val) := rfl

@[simp, grind =] theorem endMatAlgEquiv_symm_mulVec {k : Type*} [CommRing k] {n : ℕ}
    (D : Module.End k (CommJordan.Abelian (Fin n → k))) (a : CommJordan.Abelian (Fin n → k)) :
    ((endMatAlgEquiv k n).symm D) *ᵥ a.val = (D a).val := by
  have h := LinearMap.congr_fun ((endMatAlgEquiv k n).apply_symm_apply D) a
  exact congrArg CommJordan.Abelian.val h

/-- Characterization of `1`-dimensional crossed systems over an abelian algebra `A` (`a * b = 0`)
and any `ε : k`: `D(D a_0) = ε D(a_0)` and `2 D^3 - 3 ε D^2 + ε^2 D = 0`. -/
theorem isCrossedSystem_oneDim_of_mul_eq_zero_iff {k A : Type*} [CommRing k]
    [Invertible (2 : k)] [NonUnitalNonAssocCommRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A]
    (hmul : ∀ a b : A, a * b = 0) (ε : k) (D : Module.End k A) (a0 : A) :
    IsCrossedSystem ((preCrossedSystemEquivOneDim k A ε).symm (D, a0)) ↔
      D (D a0) = ε • D a0 ∧ (2 : k) • D ^ 3 - (3 * ε) • D ^ 2 + (ε ^ 2) • D = 0 := by
  have : IsCommJordan A := isCommJordan_of_jordan_eq fun a b ↦ by simp [hmul]
  rw [isCrossedSystem_oneDim_iff]
  simp only [hmul, map_zero, smul_zero, sub_zero, zero_add, add_zero, sub_self,
    forall_const, true_and]
  refine ⟨fun ⟨h4, h7⟩ ↦ ⟨h4, LinearMap.ext fun a ↦ ?_⟩, fun ⟨h4, h7⟩ ↦ ⟨h4, fun a ↦ ?_⟩⟩
  · simpa [mul_apply_eq_comp, pow_succ, pow_zero, one_apply_eq_self] using h7 a
  · have ha := LinearMap.congr_fun h7 a
    simpa [mul_apply_eq_comp, pow_succ, pow_zero, one_apply_eq_self] using ha

/-- Sharp `ε = 1` cohomology theorem for abelian Jordan algebras:
`H^2_nab(OneDimJordan k 1, A) ≃ { D : Module.End k A // 2 D^3 - 3 D^2 + D = 0 }`. -/
noncomputable def jordanH2NabOneEquivOfMulEqZero {k A : Type*} [Field k] [Invertible (2 : k)]
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A] (hmul : ∀ a b : A, a * b = 0) :
    JordanH2Nab k (OneDimJordan k 1) A ≃
      { D : Module.End k A // (2 : k) • D ^ 3 - (3 : k) • D ^ 2 + D = 0 } := by
  let toFun : JordanH2Nab k (OneDimJordan k 1) A →
      { D : Module.End k A // (2 : k) • D ^ 3 - (3 : k) • D ^ 2 + D = 0 } :=
    Quotient.lift (fun C ↦ ⟨C.leftAct ⟨1⟩, by
      let p := preCrossedSystemEquivOneDim k A 1 C.toPreCrossedSystem
      have hc : (preCrossedSystemEquivOneDim k A 1).symm p = C.toPreCrossedSystem :=
        (preCrossedSystemEquivOneDim k A 1).left_inv C.toPreCrossedSystem
      have h := ((isCrossedSystem_oneDim_of_mul_eq_zero_iff hmul 1 p.1 p.2).mp
        (hc ▸ C.isCrossed)).2
      simpa [p] using h⟩) fun C₁ C₂ h ↦ Subtype.ext <| by
        obtain ⟨r, h1, -⟩ := (CrossedSystem.cohomologous_iff _ _).mp h
        have hr := h1 0 ⟨1⟩
        simp only [hmul, sub_zero] at hr
        ext a
        have ha := h1 a ⟨1⟩
        rw [hmul, sub_zero] at ha
        exact ha.symm
  refine Equiv.ofBijective toFun ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨D, hD⟩ ↦ ?_⟩
  · refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ Quotient.sound ?_) hq
    have hD_eq : C₁.leftAct ⟨1⟩ = C₂.leftAct ⟨1⟩ := congrArg Subtype.val h
    have hx : ∀ x : OneDimJordan k 1, x = x.val • (⟨1⟩ : OneDimJordan k 1) := fun x ↦
      OneDimJordan.ext (by simp)
    have hact : C₁.leftAct = C₂.leftAct := LinearMap.ext fun x ↦ by
      rw [hx x, map_smul, map_smul, hD_eq]
    have h4₁ : C₁.leftAct ⟨1⟩ (C₁.leftAct ⟨1⟩ (C₁.cocycle ⟨1⟩ ⟨1⟩)) =
        C₁.leftAct ⟨1⟩ (C₁.cocycle ⟨1⟩ ⟨1⟩) := by
      let p := preCrossedSystemEquivOneDim k A 1 C₁.toPreCrossedSystem
      have hc : (preCrossedSystemEquivOneDim k A 1).symm p = C₁.toPreCrossedSystem :=
        (preCrossedSystemEquivOneDim k A 1).left_inv C₁.toPreCrossedSystem
      have h := ((isCrossedSystem_oneDim_of_mul_eq_zero_iff hmul 1 p.1 p.2).mp
        (hc ▸ C₁.isCrossed)).1
      simpa [p] using h
    have h4₂ : C₁.leftAct ⟨1⟩ (C₁.leftAct ⟨1⟩ (C₂.cocycle ⟨1⟩ ⟨1⟩)) =
        C₁.leftAct ⟨1⟩ (C₂.cocycle ⟨1⟩ ⟨1⟩) := by
      let p := preCrossedSystemEquivOneDim k A 1 C₂.toPreCrossedSystem
      have hc : (preCrossedSystemEquivOneDim k A 1).symm p = C₂.toPreCrossedSystem :=
        (preCrossedSystemEquivOneDim k A 1).left_inv C₂.toPreCrossedSystem
      have h := ((isCrossedSystem_oneDim_of_mul_eq_zero_iff hmul 1 p.1 p.2).mp
        (hc ▸ C₂.isCrossed)).1
      simpa [p, hD_eq] using h
    let r0 : A := (2 : k) • C₁.leftAct ⟨1⟩ (C₁.cocycle ⟨1⟩ ⟨1⟩ - C₂.cocycle ⟨1⟩ ⟨1⟩) -
      (C₁.cocycle ⟨1⟩ ⟨1⟩ - C₂.cocycle ⟨1⟩ ⟨1⟩)
    let r : OneDimJordan k 1 →ₗ[k] A :=
      { toFun := fun x ↦ x.val • r0, map_add' := fun _ _ ↦ add_smul _ _ _,
        map_smul' := fun _ _ ↦ mul_smul _ _ _ }
    refine (CrossedSystem.cohomologous_iff_of_mul_eq_zero hmul C₁ C₂).mpr ⟨hact, r, fun x y ↦ ?_⟩
    have hcoc_eq : ∀ (C : CrossedSystem k A (OneDimJordan k 1)) (u v : OneDimJordan k 1),
        C.cocycle u v = (u.val * v.val) • C.cocycle ⟨1⟩ ⟨1⟩ := fun C u v ↦ by
      conv_lhs => rw [hx u, hx v]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm v.val u.val]
    have hact_eq : ∀ (C : CrossedSystem k A (OneDimJordan k 1)) (u : OneDimJordan k 1) (a : A),
        C.leftAct u a = u.val • C.leftAct ⟨1⟩ a := fun C u a ↦ by
      conv_lhs => rw [hx u]
      simp only [map_smul, LinearMap.smul_apply]
    rw [hcoc_eq C₂ x y, hcoc_eq C₁ x y, hact_eq C₁ x _, hact_eq C₁ y _]
    have hr_val : ∀ z : OneDimJordan k 1, r z = z.val • r0 := fun _ ↦ rfl
    rw [hr_val (x * y), hr_val y, hr_val x, OneDimJordan.val_mul, one_mul, map_smul, map_smul,
      smul_smul, smul_smul]
    have hk : C₁.cocycle ⟨1⟩ ⟨1⟩ - (2 : k) • C₁.leftAct ⟨1⟩ r0 + r0 = C₂.cocycle ⟨1⟩ ⟨1⟩ := by
      have hDD : C₁.leftAct ⟨1⟩ (C₁.leftAct ⟨1⟩ (C₁.cocycle ⟨1⟩ ⟨1⟩ - C₂.cocycle ⟨1⟩ ⟨1⟩)) =
          C₁.leftAct ⟨1⟩ (C₁.cocycle ⟨1⟩ ⟨1⟩ - C₂.cocycle ⟨1⟩ ⟨1⟩) := by
        simp only [map_sub, h4₁, h4₂]
      have hDr0 : C₁.leftAct ⟨1⟩ r0 =
          C₁.leftAct ⟨1⟩ (C₁.cocycle ⟨1⟩ ⟨1⟩ - C₂.cocycle ⟨1⟩ ⟨1⟩) := by
        dsimp only [r0]
        rw [map_sub, map_smul, hDD, ← one_add_one_eq_two, add_smul, one_smul]
        abel
      rw [hDr0]
      dsimp only [r0]
      abel
    have hscaled := congrArg ((x.val * y.val) • ·) hk
    simp only [smul_add, smul_sub, smul_smul] at hscaled
    rw [congrArg (· • C₁.leftAct ⟨1⟩ r0)
        (by rw [← one_add_one_eq_two, mul_add, mul_one] :
          x.val * y.val * 2 = x.val * y.val + x.val * y.val),
      add_smul] at hscaled
    rw [← hscaled, mul_comm y.val x.val]
    abel
  · let P : PreCrossedSystem k A (OneDimJordan k 1) :=
      (preCrossedSystemEquivOneDim k A 1).symm (D, 0)
    have hP : IsCrossedSystem P := (isCrossedSystem_oneDim_of_mul_eq_zero_iff hmul 1 D 0).mpr
      ⟨by simp, by simpa using hD⟩
    refine ⟨Quotient.mk (CrossedSystem.setoid k A (OneDimJordan k 1)) ⟨P, hP⟩, Subtype.ext ?_⟩
    change P.leftAct ⟨1⟩ = D
    ext a
    simp [P]

/-- Sharp `ε = 1` matrix theorem (`arXiv:2107.04970v4`, repaired from `ε = 0`):
`H^2_nab(OneDimJordan k 1, Abelian (Fin n → k)) ≃ { D ∈ M_n(k) // 2 D^3 - 3 D^2 + D = 0 }`. -/
noncomputable def jordanH2NabOneAbelianFinEquiv (k : Type*) [Field k] [Invertible (2 : k)]
    (n : ℕ) :
    JordanH2Nab k (OneDimJordan k 1) (CommJordan.Abelian (Fin n → k)) ≃
      { D : Matrix (Fin n) (Fin n) k // (2 : k) • D ^ 3 - (3 : k) • D ^ 2 + D = 0 } :=
  let e1 := jordanH2NabOneEquivOfMulEqZero (k := k) (A := CommJordan.Abelian (Fin n → k))
    CommJordan.Abelian.mul_eq_zero
  let eAlg := endMatAlgEquiv k n
  let e2 : { D : Module.End k (CommJordan.Abelian (Fin n → k)) //
      (2 : k) • D ^ 3 - (3 : k) • D ^ 2 + D = 0 } ≃
      { D : Matrix (Fin n) (Fin n) k // (2 : k) • D ^ 3 - (3 : k) • D ^ 2 + D = 0 } :=
    { toFun := fun D ↦ ⟨eAlg.symm D.1, by
        have h := congrArg eAlg.symm D.2
        simpa [map_add, map_sub, map_smul, map_pow] using h⟩
      invFun := fun M ↦ ⟨eAlg M.1, by
        have h := congrArg eAlg M.2
        simpa [map_add, map_sub, map_smul, map_pow] using h⟩
      left_inv := fun D ↦ Subtype.ext (eAlg.apply_symm_apply D.1)
      right_inv := fun M ↦ Subtype.ext (eAlg.symm_apply_apply M.1) }
  e1.trans e2

/-- Extension-class version of the sharp `ε = 1` matrix theorem:
`JordanExt k (OneDimJordan k 1) (Abelian (Fin n → k)) ≃ { D ∈ M_n(k) // 2 D^3 - 3 D^2 + D = 0 }`. -/
noncomputable def jordanExtOneAbelianFinEquiv (k : Type*) [Field k] [Invertible (2 : k)]
    (n : ℕ) :
    JordanExt k (OneDimJordan k 1) (CommJordan.Abelian (Fin n → k)) ≃
      { D : Matrix (Fin n) (Fin n) k // (2 : k) • D ^ 3 - (3 : k) • D ^ 2 + D = 0 } :=
  (jordanH2NabEquivExt (k := k) (V := OneDimJordan k 1)
    (A := CommJordan.Abelian (Fin n → k))).symm.trans (jordanH2NabOneAbelianFinEquiv k n)

/-- Repaired `ε = 0` crossed datum `(D, a_0)` for an abelian Jordan algebra `A` (`a * b = 0`):
`D^3 = 0` and `D(D a_0) = 0`. -/
@[ext]
structure ZeroCrossedDatum (k A : Type*) [CommRing k] [AddCommGroup A] [Module k A] where
  /-- Nilpotent endomorphism `D ∈ End_k(A)` with `D^3 = 0`. -/
  D : Module.End k A
  /-- Cocycle element `a_0 ∈ A` with `D^2(a_0) = 0`. -/
  a0 : A
  /-- Nilpotency `D^3 = 0`. -/
  cube_D : D ^ 3 = 0
  /-- Kernel condition `D(D a_0) = 0`. -/
  d_sq_a0 : D (D a0) = 0

namespace ZeroCrossedDatum

variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

theorem ext_fields {P Q : ZeroCrossedDatum k A} (hD : P.D = Q.D) (ha0 : P.a0 = Q.a0) :
    P = Q := by
  cases P; cases Q; cases hD; cases ha0; rfl

/-- Zero crossed datum `(0, 0)` at `ε = 0`. -/
def zero : ZeroCrossedDatum k A where
  D := 0
  a0 := 0
  cube_D := by simp
  d_sq_a0 := rfl

instance instInhabited : Inhabited (ZeroCrossedDatum k A) := ⟨zero⟩

/-- Equivalence relation `(D, a_0) ≈ (D', a_0')` at `ε = 0` on abelian `A`:
`D' = D` and `a_0' - a_0 ∈ 2 • range D`. -/
def Equiv (P P' : ZeroCrossedDatum k A) : Prop :=
  P'.D = P.D ∧ ∃ r : A, P'.a0 = P.a0 - (2 : k) • P.D r

theorem equiv_refl (P : ZeroCrossedDatum k A) : P.Equiv P :=
  ⟨rfl, 0, by simp⟩

theorem equiv_symm {P P' : ZeroCrossedDatum k A} (h : P.Equiv P') : P'.Equiv P := by
  obtain ⟨hD, r, ha0⟩ := h
  refine ⟨hD.symm, -r, ?_⟩
  rw [hD, ha0, map_neg, smul_neg]; abel

theorem equiv_trans {P₁ P₂ P₃ : ZeroCrossedDatum k A} (h₁₂ : P₁.Equiv P₂) (h₂₃ : P₂.Equiv P₃) :
    P₁.Equiv P₃ := by
  obtain ⟨hD₁, r₁, ha₁⟩ := h₁₂
  obtain ⟨hD₂, r₂, ha₂⟩ := h₂₃
  refine ⟨hD₂.trans hD₁, r₁ + r₂, ?_⟩
  rw [ha₂, ha₁, hD₁, map_add, smul_add]; abel

theorem equivalence_equiv : Equivalence (Equiv (k := k) (A := A)) :=
  ⟨equiv_refl, equiv_symm, equiv_trans⟩

variable (k A) in
/-- Setoid on `ZeroCrossedDatum k A`. -/
def setoid : Setoid (ZeroCrossedDatum k A) := ⟨Equiv, equivalence_equiv⟩

end ZeroCrossedDatum

/-- Sharp `ε = 0` cohomology theorem for any abelian Jordan algebra `A` (`a * b = 0`):
`H^2_nab(OneDimJordan k 0, A) ≃ Quotient (ZeroCrossedDatum.setoid k A)`. -/
def jordanH2NabZeroEquivOfMulEqZero {k A : Type*} [Field k] [Invertible (2 : k)]
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A] (hmul : ∀ a b : A, a * b = 0) :
    JordanH2Nab k (OneDimJordan k 0) A ≃ Quotient (ZeroCrossedDatum.setoid k A) := by
  let equivSys : CrossedSystem k A (OneDimJordan k 0) ≃ ZeroCrossedDatum k A :=
    { toFun := fun C ↦
        let p := preCrossedSystemEquivOneDim k A 0 C.toPreCrossedSystem
        have hc : (preCrossedSystemEquivOneDim k A 0).symm p = C.toPreCrossedSystem :=
          (preCrossedSystemEquivOneDim k A 0).left_inv C.toPreCrossedSystem
        have h := (isCrossedSystem_oneDim_of_mul_eq_zero_iff hmul 0 p.1 p.2).mp
          (hc ▸ C.isCrossed)
        have hcube : p.1 ^ 3 = 0 := by
          have h2 : (2 : k) • p.1 ^ 3 = 0 := by simpa using h.2
          simpa [smul_smul] using congrArg (⅟(2 : k) • ·) h2
        { D := p.1, a0 := p.2, cube_D := hcube, d_sq_a0 := by simpa using h.1 }
      invFun := fun P ↦
        { toPreCrossedSystem := (preCrossedSystemEquivOneDim k A 0).symm (P.D, P.a0)
          isCrossed := (isCrossedSystem_oneDim_of_mul_eq_zero_iff hmul 0 P.D P.a0).mpr
            ⟨by simpa using P.d_sq_a0, by simp [P.cube_D]⟩ }
      left_inv := fun C ↦ CrossedSystem.ext
        (congrArg PreCrossedSystem.leftAct
          ((preCrossedSystemEquivOneDim k A 0).left_inv C.toPreCrossedSystem))
        (congrArg PreCrossedSystem.cocycle
          ((preCrossedSystemEquivOneDim k A 0).left_inv C.toPreCrossedSystem))
      right_inv := fun P ↦ ZeroCrossedDatum.ext_fields
        (congrArg Prod.fst ((preCrossedSystemEquivOneDim k A 0).right_inv (P.D, P.a0)))
        (congrArg Prod.snd ((preCrossedSystemEquivOneDim k A 0).right_inv (P.D, P.a0))) }
  have hrel : ∀ P P' : ZeroCrossedDatum k A,
      P.Equiv P' ↔ (equivSys.symm P).Cohomologous (equivSys.symm P') := by
    intro P P'
    rw [CrossedSystem.cohomologous_iff_of_mul_eq_zero hmul]
    have hx : ∀ x : OneDimJordan k 0, x = x.val • (⟨1⟩ : OneDimJordan k 0) := fun x ↦
      OneDimJordan.ext (by simp)
    constructor
    · rintro ⟨hD, r₀, ha0⟩
      refine ⟨LinearMap.ext fun x ↦ by
          change x.val • P.D = x.val • P'.D; rw [hD],
        { toFun := fun x ↦ x.val • r₀, map_add' := fun _ _ ↦ add_smul _ _ _,
          map_smul' := fun _ _ ↦ mul_smul _ _ _ },
        fun x y ↦ ?_⟩
      change (x.val * y.val) • P'.a0 =
        (x.val * y.val) • P.a0 + ((0 : k) * x.val * y.val) • r₀ -
          x.val • P.D (y.val • r₀) - y.val • P.D (x.val • r₀)
      simp only [zero_mul, zero_smul, add_zero, map_smul, smul_smul]
      have h2 := congrArg ((x.val * y.val) • ·) ha0
      simp only [smul_sub, two_smul, smul_add] at h2 ⊢
      rw [h2, mul_comm y.val x.val]; abel
    · rintro ⟨hact, r, hcoc⟩
      have hD : P'.D = P.D := by
        refine LinearMap.ext fun a ↦ ?_
        have h1 := LinearMap.congr_fun (LinearMap.congr_fun hact ⟨1⟩) a
        simp only [equivSys, Equiv.coe_fn_symm_mk, preCrossedSystemEquivOneDim_symm_leftAct,
          one_smul] at h1
        exact h1.symm
      have ha0 : P'.a0 = P.a0 - (2 : k) • P.D (r ⟨1⟩) := by
        have h11 := hcoc ⟨1⟩ ⟨1⟩
        simp only [equivSys, Equiv.coe_fn_symm_mk, preCrossedSystemEquivOneDim_symm_cocycle,
          preCrossedSystemEquivOneDim_symm_leftAct, mul_one, one_smul] at h11
        have hr0 : r ⟨0⟩ = 0 := map_zero r
        have h01 : (⟨1⟩ : OneDimJordan k 0) * ⟨1⟩ = ⟨0⟩ := OneDimJordan.ext (by simp)
        rw [h01, hr0, add_zero] at h11
        rw [h11, ← one_add_one_eq_two, add_smul, one_smul]; abel
      exact ⟨hD, r ⟨1⟩, ha0⟩
  exact
    { toFun := Quotient.lift (fun C ↦ Quotient.mk (ZeroCrossedDatum.setoid k A) (equivSys C))
        fun C₁ C₂ (h : C₁.Cohomologous C₂) ↦
          Quotient.sound (s := ZeroCrossedDatum.setoid k A) <|
            (hrel (equivSys C₁) (equivSys C₂)).mpr <| by
              rwa [equivSys.symm_apply_apply, equivSys.symm_apply_apply]
      invFun := Quotient.lift
        (fun P ↦ Quotient.mk (CrossedSystem.setoid k A (OneDimJordan k 0)) (equivSys.symm P))
        fun P₁ P₂ (h : P₁.Equiv P₂) ↦
          Quotient.sound (s := CrossedSystem.setoid k A (OneDimJordan k 0)) ((hrel P₁ P₂).mp h)
      left_inv := fun q ↦ Quotient.inductionOn q fun C ↦
        congrArg (Quotient.mk (CrossedSystem.setoid k A (OneDimJordan k 0)))
          (equivSys.symm_apply_apply C)
      right_inv := fun q ↦ Quotient.inductionOn q fun P ↦
        congrArg (Quotient.mk (ZeroCrossedDatum.setoid k A)) (equivSys.apply_symm_apply P) }

/-- Repaired `ε = 0` matrix crossed datum `(D, a_0) ∈ M_n(k) × k^n` on
`CommJordan.Abelian (Fin n → k)`. -/
@[ext]
structure ZeroAbelianMatrixDatum (k : Type*) [CommRing k] (n : ℕ) where
  /-- Nilpotent matrix `D ∈ M_n(k)` with `D^3 = 0`. -/
  D : Matrix (Fin n) (Fin n) k
  /-- Vector `a_0 ∈ k^n` with `D^2 a_0 = 0`. -/
  a0 : Fin n → k
  /-- Nilpotency `D^3 = 0`. -/
  cube_D : D ^ 3 = 0
  /-- Kernel condition `D(D a_0) = 0`. -/
  d_sq_a0 : D *ᵥ (D *ᵥ a0) = 0

namespace ZeroAbelianMatrixDatum

variable {k : Type*} [CommRing k] {n : ℕ}

theorem ext_fields {P Q : ZeroAbelianMatrixDatum k n} (hD : P.D = Q.D) (ha0 : P.a0 = Q.a0) :
    P = Q := by
  cases P; cases Q; cases hD; cases ha0; rfl

/-- Equivalence relation `(D, a_0) ≈ (D', a_0')` on `ZeroAbelianMatrixDatum k n`. -/
def Equiv (P P' : ZeroAbelianMatrixDatum k n) : Prop :=
  P'.D = P.D ∧ ∃ r : Fin n → k, P'.a0 = P.a0 - (2 : k) • (P.D *ᵥ r)

theorem equivalence_equiv : Equivalence (Equiv (k := k) (n := n)) :=
  ⟨fun _ ↦ ⟨rfl, 0, by simp⟩,
   fun {P P'} ⟨hD, r, ha⟩ ↦ ⟨hD.symm, -r, by rw [hD, ha, Matrix.mulVec_neg, smul_neg]; abel⟩,
   fun {P₁ P₂ P₃} ⟨hD₁, r₁, ha₁⟩ ⟨hD₂, r₂, ha₂⟩ ↦
     ⟨hD₂.trans hD₁, r₁ + r₂, by rw [ha₂, ha₁, hD₁, Matrix.mulVec_add, smul_add]; abel⟩⟩

variable (k n) in
/-- Setoid on `ZeroAbelianMatrixDatum k n`. -/
def setoid : Setoid (ZeroAbelianMatrixDatum k n) := ⟨Equiv, equivalence_equiv⟩

end ZeroAbelianMatrixDatum

/-- Sharp `ε = 0` matrix cohomology theorem:
`H^2_nab(OneDimJordan k 0, Abelian (Fin n → k)) ≃ Quotient (ZeroAbelianMatrixDatum.setoid k n)`. -/
noncomputable def jordanH2NabZeroAbelianFinEquiv (k : Type*) [Field k] [Invertible (2 : k)]
    (n : ℕ) :
    JordanH2Nab k (OneDimJordan k 0) (CommJordan.Abelian (Fin n → k)) ≃
      Quotient (ZeroAbelianMatrixDatum.setoid k n) :=
  let e1 := jordanH2NabZeroEquivOfMulEqZero (k := k) (A := CommJordan.Abelian (Fin n → k))
    CommJordan.Abelian.mul_eq_zero
  let eAlg := endMatAlgEquiv k n
  let eLin := CommJordan.Abelian.toLinearEquiv k (Fin n → k)
  let eqv : ZeroCrossedDatum k (CommJordan.Abelian (Fin n → k)) ≃ ZeroAbelianMatrixDatum k n :=
    { toFun := fun P ↦
        { D := eAlg.symm P.D, a0 := P.a0.val,
          cube_D := by simpa [map_pow] using congrArg eAlg.symm P.cube_D
          d_sq_a0 := by
            simpa [eAlg, endMatAlgEquiv_symm_mulVec] using
              congrArg CommJordan.Abelian.val P.d_sq_a0 }
      invFun := fun M ↦
        { D := eAlg M.D, a0 := eLin.symm M.a0,
          cube_D := by simpa [map_pow] using congrArg eAlg M.cube_D
          d_sq_a0 := CommJordan.Abelian.ext <| by simpa [eAlg, eLin] using M.d_sq_a0 }
      left_inv := fun P ↦ ZeroCrossedDatum.ext_fields (eAlg.apply_symm_apply P.D)
        (CommJordan.Abelian.ext rfl)
      right_inv := fun M ↦ ZeroAbelianMatrixDatum.ext_fields (eAlg.symm_apply_apply M.D) rfl }
  have hrel : ∀ P P' : ZeroCrossedDatum k (CommJordan.Abelian (Fin n → k)),
      P.Equiv P' ↔ (eqv P).Equiv (eqv P') := by
    intro P P'
    constructor
    · rintro ⟨hD, r, ha0⟩
      refine ⟨congrArg eAlg.symm hD, r.val, ?_⟩
      have ha' := congrArg CommJordan.Abelian.val ha0
      simpa [eqv, eAlg, endMatAlgEquiv_symm_mulVec] using ha'
    · rintro ⟨hD, r, ha0⟩
      refine ⟨by simpa [eqv] using congrArg eAlg hD, eLin.symm r, CommJordan.Abelian.ext ?_⟩
      have hm := endMatAlgEquiv_symm_mulVec P.D (eLin.symm r)
      simp only [eLin, CommJordan.Abelian.toLinearEquiv_symm_apply] at hm
      simpa [eqv, eAlg, hm] using ha0
  let e2 : Quotient (ZeroCrossedDatum.setoid k (CommJordan.Abelian (Fin n → k))) ≃
      Quotient (ZeroAbelianMatrixDatum.setoid k n) :=
    { toFun := Quotient.lift (fun P ↦ Quotient.mk (ZeroAbelianMatrixDatum.setoid k n) (eqv P))
        fun P₁ P₂ h ↦ Quotient.sound ((hrel P₁ P₂).mp h)
      invFun := Quotient.lift
        (fun M ↦ Quotient.mk (ZeroCrossedDatum.setoid k _) (eqv.symm M))
        fun M₁ M₂ (h : M₁.Equiv M₂) ↦ Quotient.sound <|
          (hrel (eqv.symm M₁) (eqv.symm M₂)).mpr <| by
            rwa [eqv.apply_symm_apply, eqv.apply_symm_apply]
      left_inv := fun q ↦ Quotient.inductionOn q fun P ↦
        congrArg (Quotient.mk (ZeroCrossedDatum.setoid k _)) (eqv.symm_apply_apply P)
      right_inv := fun q ↦ Quotient.inductionOn q fun M ↦
        congrArg (Quotient.mk (ZeroAbelianMatrixDatum.setoid k n)) (eqv.apply_symm_apply M) }
  e1.trans e2

end AbelianSpecializations

/-! ### 3. Erratum 3 disproofs (`main.tex:1419–1424` and `main.tex:1452`) -/

section Erratum3Disproofs

/-- The `4`-dimensional commutative associative nilpotent `ℚ`-algebra with `e₀ * e₁ = e₂` (all
other basis products zero). -/
@[ext]
structure Nilp4 where
  /-- Coordinate vector in `Fin 4 → ℚ`. -/
  val : Fin 4 → ℚ

namespace Nilp4

/-- Underlying bijection `Nilp4 ≃ (Fin 4 → ℚ)`. -/
def equivPi : Nilp4 ≃ (Fin 4 → ℚ) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup Nilp4 := equivPi.addCommGroup
instance instModule : Module ℚ Nilp4 := (equivPi.addEquiv).module ℚ
instance instInhabited : Inhabited Nilp4 := ⟨0⟩
instance instMul : Mul Nilp4 :=
  ⟨fun x y ↦ ⟨fun i ↦ if i = 2 then x.val 0 * y.val 1 + x.val 1 * y.val 0 else 0⟩⟩

@[simp] theorem val_zero : (0 : Nilp4).val = 0 := rfl
@[simp] theorem val_add (x y : Nilp4) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_smul (r : ℚ) (x : Nilp4) : (r • x).val = r • x.val := rfl
@[simp] theorem val_mul (x y : Nilp4) (i : Fin 4) :
    (x * y).val i = if i = 2 then x.val 0 * y.val 1 + x.val 1 * y.val 0 else 0 := rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing Nilp4 where
  __ := instAddCommGroup
  left_distrib _ _ _ := Nilp4.ext <| funext fun i ↦ by
    by_cases hi : i = 2
    · simp [hi]; ring
    · simp [hi]
  right_distrib _ _ _ := Nilp4.ext <| funext fun i ↦ by
    by_cases hi : i = 2
    · simp [hi]; ring
    · simp [hi]
  zero_mul _ := Nilp4.ext <| funext fun i ↦ by simp
  mul_zero _ := Nilp4.ext <| funext fun i ↦ by simp
  mul_comm _ _ := Nilp4.ext <| funext fun i ↦ by
    by_cases hi : i = 2
    · simp [hi]; ring
    · simp [hi]

instance instSMulCommClass : SMulCommClass ℚ Nilp4 Nilp4 :=
  ⟨fun r x y ↦ Nilp4.ext <| funext fun i ↦ by
    by_cases hi : i = 2
    · simp [hi]; ring
    · simp [hi]⟩

instance instIsScalarTower : IsScalarTower ℚ Nilp4 Nilp4 :=
  ⟨fun r x y ↦ Nilp4.ext <| funext fun i ↦ by
    by_cases hi : i = 2
    · simp [hi]; ring
    · simp [hi]⟩

theorem mul_mul_eq_zero (x y z : Nilp4) : x * y * z = 0 :=
  Nilp4.ext <| funext fun i ↦ by fin_cases i <;> simp

instance instIsCommJordan : IsCommJordan Nilp4 :=
  isCommJordan_of_jordan_eq fun x y ↦ by rw [mul_mul_eq_zero, mul_comm y x, mul_mul_eq_zero]

end Nilp4

/-- Literal statement of the six compatibilities in `main.tex:1419–1424` (`\exlabel{nonexcoho}`)
as printed in `arXiv:2107.04970v4` (including the spurious `ε D(a_0) = D(a_0)` and the omitted
`ε` factors in lines 1421–1424). -/
def SatisfiesPaperOneDimEqs {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    (ε : k) (D : Module.End k A) (a0 : A) : Prop :=
  (∀ a : A, a * D (a * a) = a * a * D a) ∧
  (∀ a : A, D (a0 * a) = a0 * D a) ∧
  (D (D a0) = a0 * a0 + ε • D a0) ∧
  (ε • D a0 = D a0) ∧
  (∀ a : A, (2 : k) • (a * D (D a)) + a * D a0 + a0 * a + D a + D (D (a * a)) +
      (2 : k) • D (D (D a)) =
    a * a * a0 + (2 : k) • (D a * D a) + (3 : k) • (a0 * D a) + D (a * a) +
      (3 : k) • D (D a)) ∧
  (∀ a b : A, (2 : k) • (D a * b * a) + a0 * b * a + a * D b + D (a * a * b) +
      (2 : k) • D (D a * b) =
    a * a * D b + (2 : k) • (D a * (b * a)) + (2 : k) • (D a * D b) + a0 * (b * a) + D (b * a))

/-- Counterexample refuting `main.tex:1420` (`ε D(a_0) = D(a_0)`) and `main.tex:1421–1422` at
`ε = 0` on `CommJordan.Abelian (Fin 2 → ℚ)`. -/
theorem paper_1420_1422_counterexample :
    ∃ (D : Module.End ℚ (CommJordan.Abelian (Fin 2 → ℚ)))
      (a0 : CommJordan.Abelian (Fin 2 → ℚ)),
      IsCrossedSystem ((preCrossedSystemEquivOneDim ℚ _ 0).symm (D, a0)) ∧
        (0 : ℚ) • D a0 ≠ D a0 ∧
        (∃ a, (2 : ℚ) • (a * D (D a)) + a * D a0 + a0 * a + D a + D (D (a * a)) +
            (2 : ℚ) • D (D (D a)) ≠
          a * a * a0 + (2 : ℚ) • (D a * D a) + (3 : ℚ) • (a0 * D a) + D (a * a) +
            (3 : ℚ) • D (D a)) ∧
        ¬ SatisfiesPaperOneDimEqs 0 D a0 := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
  let D : Module.End ℚ (CommJordan.Abelian (Fin 2 → ℚ)) := endMatAlgEquiv ℚ 2 M
  let a0 : CommJordan.Abelian (Fin 2 → ℚ) :=
    (CommJordan.Abelian.toLinearEquiv ℚ (Fin 2 → ℚ)).symm ![0, 1]
  have hM2 : M ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hD2 : D ^ 2 = 0 := by rw [← map_pow (endMatAlgEquiv ℚ 2), hM2, map_zero]
  have hD3 : D ^ 3 = 0 := by rw [pow_succ, hD2, zero_mul]
  have hDDa0 : D (D a0) = 0 := by
    have h := LinearMap.congr_fun hD2 a0; simpa [sq] using h
  have hCS : IsCrossedSystem ((preCrossedSystemEquivOneDim ℚ _ 0).symm (D, a0)) :=
    (isCrossedSystem_oneDim_of_mul_eq_zero_iff CommJordan.Abelian.mul_eq_zero 0 D a0).mpr
      ⟨by simp [hDDa0], by simp [hD3]⟩
  have hDa0_val : (D a0).val 0 = 1 := by
    simp only [D, a0, M, endMatAlgEquiv_apply, CommJordan.Abelian.toLinearEquiv_symm_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  have h1420 : (0 : ℚ) • D a0 ≠ D a0 := fun h ↦ by
    have h0 := congrArg (fun x ↦ x.val 0) h
    rw [zero_smul, CommJordan.Abelian.zero_val, Pi.zero_apply, hDa0_val] at h0
    norm_num at h0
  have h1421 :
      (2 : ℚ) • (a0 * D (D a0)) + a0 * D a0 + a0 * a0 + D a0 + D (D (a0 * a0)) +
          (2 : ℚ) • D (D (D a0)) ≠
        a0 * a0 * a0 + (2 : ℚ) • (D a0 * D a0) + (3 : ℚ) • (a0 * D a0) + D (a0 * a0) +
          (3 : ℚ) • D (D a0) := fun h ↦ by
    simp only [CommJordan.Abelian.mul_eq_zero, smul_zero, map_zero, add_zero, zero_add,
      hDDa0] at h
    have h0 := congrArg (fun x ↦ x.val 0) h
    rw [hDa0_val, CommJordan.Abelian.zero_val, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨D, a0, hCS, h1420, ⟨a0, h1421⟩, fun hs ↦ h1420 hs.2.2.2.1⟩

/-- Counterexample refuting `main.tex:1423–1424` at `ε = 0` on the `4`-dimensional commutative
associative nilpotent algebra `Nilp4`. -/
theorem paper_1423_1424_counterexample :
    ∃ D : Module.End ℚ Nilp4,
      IsCrossedSystem ((preCrossedSystemEquivOneDim ℚ Nilp4 0).symm (D, 0)) ∧
        ¬ SatisfiesPaperOneDimEqs 0 D 0 := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let e0 : Nilp4 := ⟨![1, 0, 0, 0]⟩
  let e1 : Nilp4 := ⟨![0, 1, 0, 0]⟩
  let e3 : Nilp4 := ⟨![0, 0, 0, 1]⟩
  let D : Module.End ℚ Nilp4 :=
    { toFun := fun x ↦ x.val 2 • e3
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  have hDmul : ∀ x y : Nilp4, D x * y = 0 := fun x y ↦ Nilp4.ext <| funext fun i ↦ by
    fin_cases i <;> simp [D, e3]
  have hDmul' : ∀ x y : Nilp4, x * D y = 0 := fun x y ↦ by rw [mul_comm, hDmul]
  have hD_D : ∀ x : Nilp4, D (D x) = 0 := fun x ↦ Nilp4.ext <| funext fun i ↦ by
    fin_cases i <;> simp [D, e3]
  have hCS : IsCrossedSystem ((preCrossedSystemEquivOneDim ℚ Nilp4 0).symm (D, 0)) := by
    rw [isCrossedSystem_oneDim_iff]
    refine ⟨fun a ↦ ?_, fun a ↦ by simp, by simp, fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_,
      fun a ↦ ?_⟩
    · rw [hDmul', hDmul']
    · simp [Nilp4.mul_mul_eq_zero, hDmul', hDmul]
    · simp [hDmul]
    · simp [hD_D, hDmul]
    · simp [hD_D]
  refine ⟨D, hCS, fun hs ↦ ?_⟩
  have h := hs.2.2.2.2.2 e0 e1
  simp only [Nilp4.mul_mul_eq_zero, zero_mul, add_zero, hDmul, hDmul', map_zero, smul_zero] at h
  have h3 := congrArg (fun x : Nilp4 ↦ x.val 3) h
  norm_num [D, e0, e1, e3] at h3

/-- Direct counterexamples refuting the claimed bijection
`H^2_nab(ℚ_0, ℚ_0^n) ≃ { D ∈ M_n(ℚ) | 2 D^3 - 3 D^2 + D = 0 }` (`main.tex:1452`, Abstract,
Introduction):
1. At `n = 1`, `D = 1` satisfies `2 D^3 - 3 D^2 + D = 0` yet `(1, 0)` is not a crossed system.
2. At `n = 2`, `D = ![![0, 1], [0, 0]]` with `a_0 = 0` is a crossed system yet
   `2 D^3 - 3 D^2 + D ≠ 0`.
3. At `n = 1`, `JordanH2Nab ℚ (OneDimJordan ℚ 0) (Abelian (Fin 1 → ℚ))` is infinite while
   `{ D ∈ M_1(ℚ) | 2 D^3 - 3 D^2 + D = 0 }` is finite, so no equivalence between them exists. -/
theorem paper_h2nab_zero_matrix_counterexamples :
    (∃ D : Matrix (Fin 1) (Fin 1) ℚ,
        (2 : ℚ) • D ^ 3 - (3 : ℚ) • D ^ 2 + D = 0 ∧
        ¬ IsCrossedSystem ((preCrossedSystemEquivOneDim ℚ _ 0).symm (endMatAlgEquiv ℚ 1 D, 0))) ∧
    (∃ D : Matrix (Fin 2) (Fin 2) ℚ,
        IsCrossedSystem ((preCrossedSystemEquivOneDim ℚ _ 0).symm (endMatAlgEquiv ℚ 2 D, 0)) ∧
        (2 : ℚ) • D ^ 3 - (3 : ℚ) • D ^ 2 + D ≠ 0) ∧
    IsEmpty (JordanH2Nab ℚ (OneDimJordan ℚ 0) (CommJordan.Abelian (Fin 1 → ℚ)) ≃
      { D : Matrix (Fin 1) (Fin 1) ℚ // (2 : ℚ) • D ^ 3 - (3 : ℚ) • D ^ 2 + D = 0 }) := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨⟨1, by simp [one_pow]; module, fun h ↦ ?_⟩, ?_, ?_⟩
  · have h3 := ((isCrossedSystem_oneDim_of_mul_eq_zero_iff CommJordan.Abelian.mul_eq_zero 0
      (endMatAlgEquiv ℚ 1 1) 0).mp h).2
    simp only [map_one, one_pow, mul_zero, zero_smul, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
      add_zero] at h3
    have h1 := LinearMap.congr_fun h3 ((CommJordan.Abelian.toLinearEquiv ℚ (Fin 1 → ℚ)).symm ![1])
    have h0 := congrArg (fun x ↦ x.val 0) h1
    change ((2 : ℚ) • ((CommJordan.Abelian.toLinearEquiv ℚ (Fin 1 → ℚ)).symm ![1])).val 0 = 0 at h0
    simp only [CommJordan.Abelian.smul_val, CommJordan.Abelian.toLinearEquiv_symm_apply,
      Pi.smul_apply, smul_eq_mul] at h0
    norm_num at h0
  · let D2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
    have hD2_sq : D2 ^ 2 = 0 := by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D2, Matrix.mul_apply, Fin.sum_univ_two]
    have hD2_cube : D2 ^ 3 = 0 := by rw [pow_succ, hD2_sq, zero_mul]
    have hCS : IsCrossedSystem
        ((preCrossedSystemEquivOneDim ℚ _ 0).symm (endMatAlgEquiv ℚ 2 D2, 0)) :=
      (isCrossedSystem_oneDim_of_mul_eq_zero_iff CommJordan.Abelian.mul_eq_zero 0 _ 0).mpr
        ⟨by simp, by rw [← map_pow (endMatAlgEquiv ℚ 2), hD2_cube, map_zero]; simp⟩
    refine ⟨D2, hCS, fun h ↦ ?_⟩
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h
    norm_num [hD2_cube, hD2_sq, D2] at h01
  · refine ⟨fun e ↦ ?_⟩
    let S : Type := { D : Matrix (Fin 1) (Fin 1) ℚ // (2 : ℚ) • D ^ 3 - (3 : ℚ) • D ^ 2 + D = 0 }
    let roots : Finset ℚ := {0, (1 / 2 : ℚ), 1}
    have hfinS : Finite S := by
      let f : S → (roots : Type) := fun D ↦ ⟨D.1 0 0, by
        have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℚ ↦ M 0 0) D.2
        have hp2 : (D.1 ^ 2) 0 0 = D.1 0 0 ^ 2 := by
          rw [sq, Matrix.mul_apply, Fin.sum_univ_one, sq]
        have hp3 : (D.1 ^ 3) 0 0 = D.1 0 0 ^ 3 := by
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, hp2]; ring
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul, hp2, hp3] at h0
        have hfac : (D.1 0 0) * (2 * D.1 0 0 - 1) * (D.1 0 0 - 1) = 0 := by
          linear_combination h0
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · simp [roots, h1]
          · have : D.1 0 0 = 1 / 2 := by linarith
            simp [roots, this]
        · have : D.1 0 0 = 1 := sub_eq_zero.mp h3
          simp [roots, this]⟩
      refine Finite.of_injective f fun D₁ D₂ h ↦ Subtype.ext <| by
        ext i j; fin_cases i; fin_cases j; exact congrArg Subtype.val h
    have hinjH : Function.Injective (fun c : ℚ ↦
        Quotient.mk (CrossedSystem.setoid ℚ _ (OneDimJordan ℚ 0))
          ⟨(preCrossedSystemEquivOneDim ℚ _ 0).symm (0,
            (CommJordan.Abelian.toLinearEquiv ℚ (Fin 1 → ℚ)).symm (fun _ ↦ c)),
            (isCrossedSystem_oneDim_of_mul_eq_zero_iff CommJordan.Abelian.mul_eq_zero 0 0 _).mpr
              ⟨by simp, by simp⟩⟩) := fun c₁ c₂ hc ↦ by
      have hcoh :=
        (CrossedSystem.cohomologous_iff_of_mul_eq_zero CommJordan.Abelian.mul_eq_zero _ _).mp
          (Quotient.exact hc)
      obtain ⟨-, r, hr⟩ := hcoh
      have h11 := hr ⟨1⟩ ⟨1⟩
      have hr0 : r ⟨0⟩ = 0 := map_zero r
      have h01 : (⟨1⟩ : OneDimJordan ℚ 0) * ⟨1⟩ = ⟨0⟩ := OneDimJordan.ext (by simp)
      simp only [preCrossedSystemEquivOneDim_symm_cocycle, preCrossedSystemEquivOneDim_symm_leftAct,
        one_mul, one_smul, LinearMap.zero_apply, sub_zero, h01, hr0, add_zero] at h11
      have hval := congrArg (fun x : CommJordan.Abelian (Fin 1 → ℚ) ↦ x.val 0) h11
      simpa using hval.symm
    have hinfH : Infinite (JordanH2Nab ℚ (OneDimJordan ℚ 0) (CommJordan.Abelian (Fin 1 → ℚ))) :=
      Infinite.of_injective _ hinjH
    have : Infinite S := e.infinite_iff.mp hinfH
    exact not_finite S

end Erratum3Disproofs

end Papers.arxiv_2107_04970
