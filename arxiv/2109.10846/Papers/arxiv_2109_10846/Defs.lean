module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shailesh Trivedi,
   "Bounded point evaluation for operators with the wandering subspace property",
   arXiv:2109.10846 (v2), https://arxiv.org/abs/2109.10846.
   Original paper copyright (c) 2021 Shailesh Trivedi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.InnerProductSpace.CowenDouglas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Operator-Theoretic Foundations: Circular, Analytic, Local-Spectrum, and Cauchy-Dual Operators

Standing operator-theoretic definitions and foundational lemmas formalized under standard Lean
axioms for Shailesh Trivedi, *Bounded point evaluation for operators with the wandering subspace
property* (`arXiv:2109.10846v2`):

1. Continuous linear restriction `restrictSubmodule` to an invariant submodule.
2. Circular operators (`IsCircular`), rotational invariance of their spectra, and circularity of
   restrictions to invariant subspaces.
3. Analytic operators (`IsAnalyticOperator`, defined via `ContinuousLinearMap.hyperrange = ⊥`),
   triviality of finite-dimensional invariant subspaces of injective analytic operators, and
   `0 ∈ spectrum ℂ T` on nontrivial spaces.
4. Local spectral radius (`localSpectralRadius`), local resolvent (`localResolvent`), local
   spectrum (`localSpectrum`), power-series summability inside `(localSpectralRadius T x)⁻¹`, and
   `0 ∈ localSpectrum T x` for nonzero vectors of analytic Banach-space operators.
5. Left-invertible operators (`IsLeftInvertible`), invertibility of `T^* T`, the Cauchy dual
   $T' = T (T^* T)^{-1}$ (`cauchyDual`), $\ker T'^* = \ker T^*$, and Shimorin biorthogonality on
   $\ker T^*$.

## Main declarations

* `Papers.arxiv_2109_10846.restrictSubmodule`
* `Papers.arxiv_2109_10846.IsCircular`,
  `Papers.arxiv_2109_10846.IsCircular.exp_mul_mem_spectrum`,
  `Papers.arxiv_2109_10846.isCircular_restrictSubmodule`,
  `Papers.arxiv_2109_10846.IsCircular.restrictSubmodule`
* `Papers.arxiv_2109_10846.IsAnalyticOperator`,
  `Papers.arxiv_2109_10846.IsAnalyticOperator.restrictSubmodule`,
  `Papers.arxiv_2109_10846.IsAnalyticOperator.eq_bot_of_injective_of_finiteDimensional`,
  `Papers.arxiv_2109_10846.IsAnalyticOperator.zero_mem_spectrum`
* `Papers.arxiv_2109_10846.localSpectralRadius`,
  `Papers.arxiv_2109_10846.localSpectralRadius_le_spectralRadius`,
  `Papers.arxiv_2109_10846.summable_pow_smul_of_nnnorm_lt_inv_localSpectralRadius`,
  `Papers.arxiv_2109_10846.localResolvent`, `Papers.arxiv_2109_10846.localSpectrum`,
  `Papers.arxiv_2109_10846.IsAnalyticOperator.zero_mem_localSpectrum`
* `Papers.arxiv_2109_10846.IsLeftInvertible`,
  `Papers.arxiv_2109_10846.isLeftInvertible_iff_isUnit_adjoint_comp_self`,
  `Papers.arxiv_2109_10846.cauchyDual`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.ker_cauchyDual_adjoint_eq`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.inner_cauchyDual_pow_pow_mem_ker`

## Source correspondence

* Section 1 standing definitions (`arXiv:2109.10846v2`, `main.tex`, line 412):
  `IsLeftInvertible`, `isLeftInvertible_iff_isUnit_adjoint_comp_self`, `cauchyDual`,
  `IsAnalyticOperator`.
* Section 2 circular operators (`arXiv:2109.10846v2`, `main.tex`, line 492) and restriction
  properties used in Proposition 2.7 (lines 621–624):
  `IsCircular`, `isCircular_restrictSubmodule`, `IsCircular.restrictSubmodule`,
  `IsAnalyticOperator.restrictSubmodule`,
  `IsAnalyticOperator.eq_bot_of_injective_of_finiteDimensional`.
* Section 2 local spectral radius $r_T(x)$ (`arXiv:2109.10846v2`, `main.tex`, lines 605–606),
  local resolvent $\rho_T(x)$ and local spectrum $\sigma_T(x)$ (line 673), and Theorem 2.9
  (lines 675–677):
  `localSpectralRadius`, `localSpectralRadius_le_spectralRadius`, `localResolvent`,
  `localSpectrum`, `IsAnalyticOperator.zero_mem_localSpectrum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Restriction to an invariant submodule -/

section RestrictSubmodule

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The continuous linear restriction of `T : X →L[𝕜] X` to a `T`-invariant submodule `K`. -/
def restrictSubmodule (T : X →L[𝕜] X) {K : Submodule 𝕜 X} (hTK : ∀ x ∈ K, T x ∈ K) :
    ↥K →L[𝕜] ↥K :=
  (T.comp K.subtypeL).codRestrict K fun x ↦ hTK x.1 x.2

theorem restrictSubmodule_def (T : X →L[𝕜] X) {K : Submodule 𝕜 X} (hTK : ∀ x ∈ K, T x ∈ K) :
    restrictSubmodule T hTK = (T.comp K.subtypeL).codRestrict K fun x ↦ hTK x.1 x.2 := by
  rfl

@[simp, grind =]
theorem coe_restrictSubmodule_apply (T : X →L[𝕜] X) {K : Submodule 𝕜 X}
    (hTK : ∀ x ∈ K, T x ∈ K) (x : ↥K) :
    (restrictSubmodule T hTK x : X) = T (x : X) := by
  rfl

/-- Iterates of `restrictSubmodule T hTK` act as iterates of `T` after coercion to `X`. -/
@[simp]
theorem coe_restrictSubmodule_pow_apply (T : X →L[𝕜] X) {K : Submodule 𝕜 X}
    (hTK : ∀ x ∈ K, T x ∈ K) (n : ℕ) (x : ↥K) :
    (((restrictSubmodule T hTK) ^ n) x : X) = (T ^ n) (x : X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      coe_restrictSubmodule_apply, ih]

end RestrictSubmodule

/-! ### 2. Circular operators -/

section Circular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded linear operator `T : H →L[ℂ] H` on a complex inner product space is *circular* if for
every `θ : ℝ` there exists a linear isometric equivalence `U : H ≃ₗᵢ[ℂ] H` intertwining `T` and
`exp(θ * I) • T`, i.e., `U (T x) = exp(θ * I) • T (U x)` for all `x : H`. -/
def IsCircular (T : H →L[ℂ] H) : Prop :=
  ∀ θ : ℝ, ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x)

theorem isCircular_def (T : H →L[ℂ] H) :
    IsCircular T =
      ∀ θ : ℝ, ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x) := by
  rfl

@[grind =]
theorem isCircular_iff {T : H →L[ℂ] H} :
    IsCircular T ↔
      ∀ θ : ℝ, ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x) := by
  rfl

/-- The zero operator on a complex inner product space is circular. -/
theorem isCircular_zero : IsCircular (0 : H →L[ℂ] H) :=
  fun _ ↦ ⟨LinearIsometryEquiv.refl ℂ H, fun _ ↦ by simp⟩

/-- On a nontrivial complex inner product space, the identity operator is not circular. -/
theorem not_isCircular_id [Nontrivial H] : ¬ IsCircular (ContinuousLinearMap.id ℂ H) := by
  intro h
  obtain ⟨U, hU⟩ := h Real.pi
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hUx : U x ≠ 0 := fun h0 ↦ hx (U.injective (by simpa using h0))
  have hpi := hU x
  simp only [id_apply, Complex.exp_pi_mul_I, neg_smul, one_smul] at hpi
  have h2 : (2 : ℂ) • U x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hpi
  exact hUx ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- If `U` intertwines `T` with `exp(θ * I) • T`, then `U.symm` intertwines `T` with
`exp((-θ) * I) • T`. -/
theorem symm_intertwine_of_intertwine {T : H →L[ℂ] H} {θ : ℝ} {U : H ≃ₗᵢ[ℂ] H}
    (hU : ∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x)) (y : H) :
    U.symm (T y) = Complex.exp ((-θ : ℝ) * Complex.I) • T (U.symm y) := by
  apply U.injective
  rw [U.apply_symm_apply, map_smul, hU (U.symm y), U.apply_symm_apply, smul_smul,
    ← Complex.exp_add, Complex.ofReal_neg]
  have hsum : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
  rw [hsum, Complex.exp_zero, one_smul]

/-- The spectrum of a circular operator is invariant under rotations `z ↦ exp(θ * I) * z`. -/
theorem IsCircular.exp_mul_mem_spectrum {T : H →L[ℂ] H} (hT : IsCircular T) (θ : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ T) :
    Complex.exp (θ * Complex.I) * z ∈ spectrum ℂ T := by
  set c : ℂ := Complex.exp (θ * Complex.I)
  obtain ⟨U, hU⟩ := hT θ
  rw [spectrum.mem_iff] at hz ⊢
  intro hunit
  apply hz
  let R : H →L[ℂ] H := ((hunit.unit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
  have hR_right : ∀ y : H, (c * z) • R y - T (R y) = y := fun y ↦ by
    have h := DFunLike.congr_fun hunit.mul_val_inv y
    rw [mul_apply_eq_comp, sub_apply, _root_.ContinuousLinearMap.algebraMap_apply,
      one_apply_eq_self] at h
    exact h
  have hR_left : ∀ y : H, R ((c * z) • y - T y) = y := fun y ↦ by
    have h := DFunLike.congr_fun hunit.val_inv_mul y
    rw [mul_apply_eq_comp, sub_apply, _root_.ContinuousLinearMap.algebraMap_apply,
      one_apply_eq_self] at h
    exact h
  let uL : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  let uSymmL : H →L[ℂ] H := U.symm.toLinearIsometry.toContinuousLinearMap
  let S : H →L[ℂ] H := c • (uL.comp (R.comp uSymmL))
  have hS_apply : ∀ y : H, S y = c • U (R (U.symm y)) := fun _ ↦ rfl
  have hright : (algebraMap ℂ (H →L[ℂ] H) z - T) * S = 1 := by
    ext y
    rw [mul_apply_eq_comp, sub_apply, _root_.ContinuousLinearMap.algebraMap_apply,
      one_apply_eq_self, hS_apply]
    rw [smul_comm z c, ← mul_smul, map_smul]
    have hTU : c • T (U (R (U.symm y))) = U (T (R (U.symm y))) := (hU (R (U.symm y))).symm
    rw [hTU, ← U.map_smul, ← U.map_sub, hR_right, U.apply_symm_apply]
  have hleft : S * (algebraMap ℂ (H →L[ℂ] H) z - T) = 1 := by
    ext y
    rw [mul_apply_eq_comp, sub_apply, _root_.ContinuousLinearMap.algebraMap_apply,
      one_apply_eq_self, hS_apply]
    rw [← U.map_smul, ← R.map_smul, ← U.symm.map_smul, smul_sub, smul_smul]
    have hTU : c • T y = U (T (U.symm y)) := by
      simpa [U.apply_symm_apply] using (hU (U.symm y)).symm
    rw [hTU, U.symm.map_sub, U.symm_apply_apply, U.symm.map_smul, hR_left, U.apply_symm_apply]
  exact spectrum.mem_resolventSet_of_left_right_inverse hright hleft

/-- If `K` is a `T`-invariant submodule and for every `θ : ℝ` there exists a unitary `U` on `H`
intertwining `T` with `exp(θ * I) • T` and stabilizing `K` (`∀ x, U x ∈ K ↔ x ∈ K`), then the
restriction `restrictSubmodule T hTK` is circular. -/
theorem isCircular_restrictSubmodule {T : H →L[ℂ] H} {K : Submodule ℂ H}
    (hTK : ∀ x ∈ K, T x ∈ K)
    (hU : ∀ θ : ℝ, ∃ U : H ≃ₗᵢ[ℂ] H,
      (∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x)) ∧
        (∀ x : H, U x ∈ K ↔ x ∈ K)) :
    IsCircular (restrictSubmodule T hTK) := by
  intro θ
  obtain ⟨U, hUT, hUK⟩ := hU θ
  have hsymm : ∀ y ∈ K, U.symm y ∈ K := fun y hy ↦ (hUK (U.symm y)).mp (by simpa using hy)
  let V : ↥K ≃ₗᵢ[ℂ] ↥K :=
    { toFun := fun x ↦ ⟨U x.1, (hUK x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨U.symm y.1, hsymm y.1 y.2⟩
      map_add' := fun x y ↦ Subtype.ext (U.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (U.map_smul c x.1)
      left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (U.apply_symm_apply y.1)
      norm_map' := fun x ↦ U.norm_map x.1 }
  refine ⟨V, fun x ↦ Subtype.ext ?_⟩
  change U (T x.1) = Complex.exp (θ * Complex.I) • T (U x.1)
  exact hUT x.1

/-- If `T` is circular, `K` is `T`-invariant, and every intertwining linear isometric equivalence
maps `K` into `K`, then `restrictSubmodule T hTK` is circular. -/
theorem IsCircular.restrictSubmodule {T : H →L[ℂ] H} (hT : IsCircular T) {K : Submodule ℂ H}
    (hTK : ∀ x ∈ K, T x ∈ K)
    (hUK : ∀ (θ : ℝ) (U : H ≃ₗᵢ[ℂ] H),
      (∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x)) → ∀ x ∈ K, U x ∈ K) :
    IsCircular (Papers.arxiv_2109_10846.restrictSubmodule T hTK) := by
  refine isCircular_restrictSubmodule hTK fun θ ↦ ?_
  obtain ⟨U, hUT⟩ := hT θ
  refine ⟨U, hUT, fun x ↦ ⟨fun hx ↦ ?_, hUK θ U hUT x⟩⟩
  have hsymm := hUK (-θ) U.symm (symm_intertwine_of_intertwine hUT) (U x) hx
  simpa using hsymm

end Circular

/-! ### 3. Analytic operators -/

section AnalyticOperator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded linear operator `T : X →L[ℂ] X` is *analytic* if its hyperrange
`⋂_{n ≥ 0} range(T^n)` is trivial (`⊥`). -/
def IsAnalyticOperator (T : X →L[ℂ] X) : Prop :=
  T.hyperrange = ⊥

theorem isAnalyticOperator_def (T : X →L[ℂ] X) :
    IsAnalyticOperator T = (T.hyperrange = ⊥) := by
  rfl

@[grind =]
theorem isAnalyticOperator_iff {T : X →L[ℂ] X} :
    IsAnalyticOperator T ↔ ∀ x : X, (∀ n : ℕ, ∃ y : X, (T ^ n) y = x) → x = 0 := by
  rw [isAnalyticOperator_def, eq_bot_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmem := h (mem_hyperrange_iff.mpr hx)
    simpa using hmem
  · have hzero := h x (mem_hyperrange_iff.mp hx)
    simpa using hzero

private lemma toLinearMap_pow_eq' (T : X →L[ℂ] X) (n : ℕ) :
    (T ^ n).toLinearMap = T.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, toLinearMap_mul, ih]

/-- Characterization of `IsAnalyticOperator` directly via the infimum of ranges of `T ^ n`. -/
theorem isAnalyticOperator_iff_iInf_range {T : X →L[ℂ] X} :
    IsAnalyticOperator T ↔ (⨅ n : ℕ, LinearMap.range (T ^ n).toLinearMap) = ⊥ := by
  rw [isAnalyticOperator_def, hyperrange_def]
  simp_rw [toLinearMap_pow_eq']

/-- The zero operator on a complex normed space is analytic. -/
theorem isAnalyticOperator_zero : IsAnalyticOperator (0 : X →L[ℂ] X) := by
  rw [isAnalyticOperator_iff]
  intro x hx
  obtain ⟨y, hy⟩ := hx 1
  simpa using hy.symm

/-- On a nontrivial complex normed space, the identity operator is not analytic. -/
theorem not_isAnalyticOperator_id [Nontrivial X] :
    ¬ IsAnalyticOperator (ContinuousLinearMap.id ℂ X) := by
  rw [isAnalyticOperator_iff]
  push Not
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine ⟨x, fun n ↦ ⟨x, ?_⟩, hx⟩
  change ((1 : X →L[ℂ] X) ^ n) x = x
  simp

/-- The restriction of an analytic operator to an invariant submodule is analytic. -/
theorem IsAnalyticOperator.restrictSubmodule {T : X →L[ℂ] X} (hT : IsAnalyticOperator T)
    {K : Submodule ℂ X} (hTK : ∀ x ∈ K, T x ∈ K) :
    IsAnalyticOperator (Papers.arxiv_2109_10846.restrictSubmodule T hTK) := by
  rw [isAnalyticOperator_iff] at hT ⊢
  intro x hx
  apply Subtype.ext
  refine hT x.1 fun n ↦ ?_
  obtain ⟨y, hy⟩ := hx n
  exact ⟨y.1, by rw [← coe_restrictSubmodule_pow_apply T hTK, hy]⟩

/-- Every finite-dimensional invariant submodule of an injective analytic operator is trivial. -/
theorem IsAnalyticOperator.eq_bot_of_injective_of_finiteDimensional {T : X →L[ℂ] X}
    (hT : IsAnalyticOperator T) (hinj : Function.Injective T) {K : Submodule ℂ X}
    (hTK : ∀ x ∈ K, T x ∈ K) [FiniteDimensional ℂ ↥K] :
    K = ⊥ := by
  let S : ↥K →L[ℂ] ↥K := Papers.arxiv_2109_10846.restrictSubmodule T hTK
  have hSinj : Function.Injective S.toLinearMap := fun x y hxy ↦
    Subtype.ext (hinj (congrArg Subtype.val hxy))
  have hSsurj : Function.Surjective S := LinearMap.surjective_of_injective hSinj
  have hpow_surj : ∀ n : ℕ, Function.Surjective (S ^ n) := fun n ↦ by
    induction n with
    | zero => exact Function.surjective_id
    | succ n ih =>
      intro x
      obtain ⟨z, hz⟩ := hSsurj x
      obtain ⟨y, hy⟩ := ih z
      exact ⟨y, by rw [pow_succ', mul_apply_eq_comp, hy, hz]⟩
  have hSana : IsAnalyticOperator S := hT.restrictSubmodule hTK
  rw [eq_bot_iff]
  intro x hx
  have h0 : (⟨x, hx⟩ : ↥K) = 0 :=
    isAnalyticOperator_iff.mp hSana ⟨x, hx⟩ fun n ↦ hpow_surj n ⟨x, hx⟩
  have hx0 : x = 0 := congrArg Subtype.val h0
  simpa using hx0

/-- On a nontrivial complex normed space, `0` lies in the spectrum of every analytic operator. -/
theorem IsAnalyticOperator.zero_mem_spectrum [Nontrivial X] {T : X →L[ℂ] X}
    (hT : IsAnalyticOperator T) :
    (0 : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, map_zero, zero_sub]
  intro hneg
  have hu : IsUnit T := by simpa using hneg.neg
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine hx (isAnalyticOperator_iff.mp hT x fun n ↦ ?_)
  let u : (X →L[ℂ] X)ˣ := hu.unit
  refine ⟨((((u ^ n)⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)) x, ?_⟩
  have hmul : (T ^ n) * ((((u ^ n)⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)) = 1 := by
    have hu_eq : (u : X →L[ℂ] X) = T := IsUnit.unit_spec hu
    rw [← hu_eq, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul x

end AnalyticOperator

/-! ### 4. Local spectral radius, local resolvent, and local spectrum -/

section LocalSpectralTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The *local spectral radius* $r_T(x) = \limsup_{n \to \infty} \|T^n x\|^{1/n}$ of a bounded
linear operator `T : X →L[ℂ] X` at `x : X`, valued in `ℝ≥0∞`. -/
noncomputable def localSpectralRadius (T : X →L[ℂ] X) (x : X) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ (‖(T ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop

theorem localSpectralRadius_def (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius T x =
      Filter.limsup (fun n : ℕ ↦ (‖(T ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
  rfl

/-- The local spectral radius at `0` vanishes. -/
@[simp]
theorem localSpectralRadius_zero (T : X →L[ℂ] X) : localSpectralRadius T 0 = 0 := by
  rw [localSpectralRadius_def]
  have hev : (fun n : ℕ ↦ (‖(T ^ n) (0 : X)‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) =ᶠ[atTop]
      fun _ : ℕ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have hpos : 0 < 1 / (n : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr hn0))
    rw [map_zero, nnNorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hpos]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- On a complex Banach space, the local spectral radius at any vector is bounded above by the
operator spectral radius: $r_T(x) \le r(T)$. -/
theorem localSpectralRadius_le_spectralRadius [CompleteSpace X] (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius T x ≤ spectralRadius ℂ T := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1_real : Tendsto (fun n : ℕ ↦ ‖x‖ ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, one_div] using
      ((Real.continuous_const_rpow hx_pos.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
        tendsto_inv_atTop_nhds_zero_nat
  have h1_enn : Tendsto (fun n : ℕ ↦ (‖x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h := (ENNReal.continuous_ofReal.tendsto 1).comp h1_real
    rw [ENNReal.ofReal_one] at h
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply, ← ENNReal.ofReal_rpow_of_pos hx_pos]
    congr 1
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  have hprod : Tendsto
      (fun n : ℕ ↦ (‖T ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) * (‖x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ T)) := by
    simpa only [mul_one] using
      ENNReal.Tendsto.mul (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius T)
        (Or.inr ENNReal.one_ne_top) h1_enn (Or.inl one_ne_zero)
  rw [localSpectralRadius_def, ← hprod.limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_ne_atTop 0] with n _
  have hnn : 0 ≤ 1 / (n : ℝ) := by positivity
  calc (‖(T ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))
      ≤ ((‖T ^ n‖₊ : ℝ≥0∞) * (‖x‖₊ : ℝ≥0∞)) ^ (1 / (n : ℝ)) := by
        gcongr
        exact_mod_cast (T ^ n).le_opNNNorm x
    _ = (‖T ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) * (‖x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ hnn

/-- If `(ρ : ℝ≥0∞) < (localSpectralRadius T x)⁻¹`, then `∑ ρ^n ‖T^n x‖` converges. -/
theorem summable_pow_mul_norm_of_lt_inv_localSpectralRadius {T : X →L[ℂ] X} {x : X} {ρ : ℝ≥0}
    (hρ : (ρ : ℝ≥0∞) < (localSpectralRadius T x)⁻¹) :
    Summable (fun n : ℕ ↦ (ρ : ℝ) ^ n * ‖(T ^ n) x‖) := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  have hρ_pos : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hρ0)
  have hlt_inv : localSpectralRadius T x < ((ρ⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv hρ0]
    exact ENNReal.lt_inv_iff_lt_inv.mp hρ
  obtain ⟨z, hz_gt, hz_lt⟩ := exists_between hlt_inv
  have hz_ne_top : z ≠ ⊤ := (hz_lt.trans ENNReal.coe_lt_top).ne
  set c : ℝ≥0 := z.toNNReal
  have hc_coe : (c : ℝ≥0∞) = z := ENNReal.coe_toNNReal hz_ne_top
  have hc_lt : c < ρ⁻¹ := ENNReal.coe_lt_coe.mp (hc_coe ▸ hz_lt)
  have hρc_lt_one : (ρ : ℝ) * (c : ℝ) < 1 := by
    calc (ρ : ℝ) * (c : ℝ) < (ρ : ℝ) * (ρ⁻¹ : ℝ≥0) := by gcongr
      _ = 1 := mul_inv_cancel₀ hρ_pos.ne'
  have hev : ∀ᶠ n : ℕ in atTop, n ≠ 0 ∧
      (‖(T ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) < (c : ℝ≥0∞) :=
    (eventually_ne_atTop 0).and (Filter.eventually_lt_of_limsup_lt (hc_coe ▸ hz_gt))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (((summable_nat_add_iff N).mpr
      (summable_geometric_of_lt_one (by positivity) hρc_lt_one)))
  obtain ⟨hk0, hk_lt⟩ := hN (k + N) (Nat.le_add_left N k)
  have hpow_le : (‖(T ^ (k + N)) x‖₊ : ℝ≥0∞) ≤ (c : ℝ≥0∞) ^ (k + N) := by
    have hrpow := ENNReal.rpow_le_rpow hk_lt.le (Nat.cast_nonneg (k + N))
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hk0), ENNReal.rpow_one,
      ENNReal.rpow_natCast] at hrpow
    exact hrpow
  have hnorm_le : ‖(T ^ (k + N)) x‖ ≤ (c : ℝ) ^ (k + N) := by
    rw [← ENNReal.coe_pow] at hpow_le
    have hnn : ‖(T ^ (k + N)) x‖₊ ≤ c ^ (k + N) := ENNReal.coe_le_coe.mp hpow_le
    exact_mod_cast hnn
  calc (ρ : ℝ) ^ (k + N) * ‖(T ^ (k + N)) x‖
      ≤ (ρ : ℝ) ^ (k + N) * (c : ℝ) ^ (k + N) := by gcongr
    _ = ((ρ : ℝ) * (c : ℝ)) ^ (k + N) := (mul_pow _ _ _).symm

/-- On a complex Banach space, the power series `∑ w^n • (T^n x)` converges whenever
`‖w‖₊ < (localSpectralRadius T x)⁻¹`. -/
theorem summable_pow_smul_of_nnnorm_lt_inv_localSpectralRadius [CompleteSpace X]
    {T : X →L[ℂ] X} {x : X} {w : ℂ} (hw : (‖w‖₊ : ℝ≥0∞) < (localSpectralRadius T x)⁻¹) :
    Summable (fun n : ℕ ↦ w ^ n • (T ^ n) x) := by
  refine Summable.of_norm ?_
  have h := summable_pow_mul_norm_of_lt_inv_localSpectralRadius hw
  refine h.congr fun n ↦ ?_
  rw [norm_smul, norm_pow, coe_nnNorm]

/-- The *local resolvent* $\rho_T(x)$ of `T : X →L[ℂ] X` at `x : X`: the union of all open subsets
`G ⊆ ℂ` admitting an analytic map `f : ℂ → X` on `G` with `(z • I - T) (f z) = x` on `G`. -/
def localResolvent (T : X →L[ℂ] X) (x : X) : Set ℂ :=
  ⋃₀ {G : Set ℂ | IsOpen G ∧ ∃ f : ℂ → X, AnalyticOnNhd ℂ f G ∧
    ∀ z ∈ G, (z • ContinuousLinearMap.id ℂ X - T) (f z) = x}

theorem localResolvent_def (T : X →L[ℂ] X) (x : X) :
    localResolvent T x =
      ⋃₀ {G : Set ℂ | IsOpen G ∧ ∃ f : ℂ → X, AnalyticOnNhd ℂ f G ∧
        ∀ z ∈ G, (z • ContinuousLinearMap.id ℂ X - T) (f z) = x} := by
  rfl

/-- The *local spectrum* $\sigma_T(x) = \mathbb{C} \setminus \rho_T(x)$ of `T` at `x`. -/
def localSpectrum (T : X →L[ℂ] X) (x : X) : Set ℂ :=
  (localResolvent T x)ᶜ

theorem localSpectrum_def (T : X →L[ℂ] X) (x : X) :
    localSpectrum T x = (localResolvent T x)ᶜ := by
  rfl

/-- The local resolvent `localResolvent T x` is an open subset of `ℂ`. -/
theorem isOpen_localResolvent (T : X →L[ℂ] X) (x : X) : IsOpen (localResolvent T x) :=
  isOpen_sUnion fun _ hG ↦ hG.1

/-- The local spectrum `localSpectrum T x` is a closed subset of `ℂ`. -/
theorem isClosed_localSpectrum (T : X →L[ℂ] X) (x : X) : IsClosed (localSpectrum T x) :=
  (isOpen_localResolvent T x).isClosed_compl

theorem mem_localResolvent_iff {T : X →L[ℂ] X} {x : X} {z : ℂ} :
    z ∈ localResolvent T x ↔
      ∃ G : Set ℂ, IsOpen G ∧ z ∈ G ∧ ∃ f : ℂ → X, AnalyticOnNhd ℂ f G ∧
        ∀ w ∈ G, (w • ContinuousLinearMap.id ℂ X - T) (f w) = x := by
  rw [localResolvent_def, mem_sUnion]
  exact ⟨fun ⟨G, ⟨hG, f, hf, hfx⟩, hzG⟩ ↦ ⟨G, hG, hzG, f, hf, hfx⟩,
    fun ⟨G, hG, hzG, f, hf, hfx⟩ ↦ ⟨G, ⟨hG, f, hf, hfx⟩, hzG⟩⟩

@[grind =]
theorem mem_localSpectrum_iff {T : X →L[ℂ] X} {x : X} {z : ℂ} :
    z ∈ localSpectrum T x ↔ z ∉ localResolvent T x := by
  rfl

/-- If `T` is an analytic bounded linear operator on a complex Banach space `X`, then `0` belongs
to the local spectrum `localSpectrum T x` for every nonzero `x : X`. -/
theorem IsAnalyticOperator.zero_mem_localSpectrum [CompleteSpace X] {T : X →L[ℂ] X}
    (hT : IsAnalyticOperator T) {x : X} (hx : x ≠ 0) :
    (0 : ℂ) ∈ localSpectrum T x := by
  rw [mem_localSpectrum_iff, mem_localResolvent_iff]
  rintro ⟨G, hG, h0G, f, hf, hfx⟩
  have hG_nhds : G ∈ 𝓝 (0 : ℂ) := hG.mem_nhds h0G
  have hTf0 : T (f 0) = -x := by
    have h0 := hfx 0 h0G
    simp only [zero_smul, zero_sub, neg_apply] at h0
    exact neg_eq_iff_eq_neg.mp h0
  let g : ℕ → ℂ → X := fun n ↦ Nat.rec f (fun _ gn ↦ dslope gn 0) n
  have hg_diff : ∀ n : ℕ, DifferentiableOn ℂ (g n) G := fun n ↦ by
    induction n with
    | zero => exact hf.differentiableOn
    | succ n ih => exact (Complex.differentiableOn_dslope hG_nhds).mpr ih
  have hg_step : ∀ n : ℕ, ∀ z ∈ G, T (g (n + 1) z) = g n z := by
    intro n
    induction n with
    | zero =>
      have hne : ∀ z ∈ G, z ≠ 0 → T (g 1 z) = g 0 z := fun z hz hzne ↦ by
        have h1 : z • T (g 1 z) = z • g 0 z := by
          change z • T (dslope f 0 z) = z • f z
          rw [← T.map_smul]
          have hd := sub_smul_dslope f 0 z
          rw [sub_zero] at hd
          rw [hd, T.map_sub, hTf0, sub_neg_eq_add]
          have hz_eq := hfx z hz
          simp only [sub_apply, smul_apply, id_apply] at hz_eq
          rw [← hz_eq]
          abel
        exact smul_right_injective X hzne h1
      intro z hz
      by_cases hzne : z = 0
      · subst hzne
        have ht1 : Tendsto (fun w ↦ T (g 1 w)) (𝓝[≠] 0) (𝓝 (T (g 1 0))) :=
          (T.continuous.continuousAt.comp ((hg_diff 1).continuousOn.continuousAt hG_nhds)).tendsto
            |>.mono_left nhdsWithin_le_nhds
        have ht0 : Tendsto (g 0) (𝓝[≠] 0) (𝓝 (g 0 0)) :=
          ((hg_diff 0).continuousOn.continuousAt hG_nhds).tendsto.mono_left nhdsWithin_le_nhds
        have heq : (fun w ↦ T (g 1 w)) =ᶠ[𝓝[≠] (0 : ℂ)] g 0 := by
          filter_upwards [nhdsWithin_le_nhds hG_nhds, self_mem_nhdsWithin] with w hwG hw0
          exact hne w hwG hw0
        exact tendsto_nhds_unique (ht1.congr' heq) ht0
      · exact hne z hz hzne
    | succ n ih =>
      have hne : ∀ z ∈ G, z ≠ 0 → T (g (n + 2) z) = g (n + 1) z := fun z hz hzne ↦ by
        have h1 : z • T (g (n + 2) z) = z • g (n + 1) z := by
          change z • T (dslope (g (n + 1)) 0 z) = z • g (n + 1) z
          rw [← T.map_smul]
          have hd1 := sub_smul_dslope (g (n + 1)) 0 z
          have hd0 := sub_smul_dslope (g n) 0 z
          rw [sub_zero] at hd1 hd0
          rw [hd1, T.map_sub, ih z hz, ih 0 h0G, ← hd0]
        exact smul_right_injective X hzne h1
      intro z hz
      by_cases hzne : z = 0
      · subst hzne
        have ht1 : Tendsto (fun w ↦ T (g (n + 2) w)) (𝓝[≠] 0) (𝓝 (T (g (n + 2) 0))) :=
          (T.continuous.continuousAt.comp
            ((hg_diff (n + 2)).continuousOn.continuousAt hG_nhds)).tendsto
            |>.mono_left nhdsWithin_le_nhds
        have ht0 : Tendsto (g (n + 1)) (𝓝[≠] 0) (𝓝 (g (n + 1) 0)) :=
          ((hg_diff (n + 1)).continuousOn.continuousAt hG_nhds).tendsto.mono_left
            nhdsWithin_le_nhds
        have heq : (fun w ↦ T (g (n + 2) w)) =ᶠ[𝓝[≠] (0 : ℂ)] g (n + 1) := by
          filter_upwards [nhdsWithin_le_nhds hG_nhds, self_mem_nhdsWithin] with w hwG hw0
          exact hne w hwG hw0
        exact tendsto_nhds_unique (ht1.congr' heq) ht0
      · exact hne z hz hzne
  have hpow : ∀ n : ℕ, (T ^ n) (g n 0) = f 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, hg_step n 0 h0G, ih]
  have hf0_zero : f 0 = 0 := isAnalyticOperator_iff.mp hT (f 0) fun n ↦ ⟨g n 0, hpow n⟩
  rw [hf0_zero, map_zero] at hTf0
  exact hx (neg_eq_zero.mp hTf0.symm)

end LocalSpectralTheory

/-! ### 5. Left-invertibility and the Cauchy dual $T' = T (T^* T)^{-1}$ -/

section LeftInvertibleNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded linear operator `T : X →L[ℂ] X` is *left-invertible* if there exists a bounded
linear operator `S : X →L[ℂ] X` such that `S ∘L T = id`. -/
def IsLeftInvertible (T : X →L[ℂ] X) : Prop :=
  ∃ S : X →L[ℂ] X, S.comp T = ContinuousLinearMap.id ℂ X

theorem isLeftInvertible_def (T : X →L[ℂ] X) :
    IsLeftInvertible T = ∃ S : X →L[ℂ] X, S.comp T = ContinuousLinearMap.id ℂ X := by
  rfl

@[grind =]
theorem isLeftInvertible_iff {T : X →L[ℂ] X} :
    IsLeftInvertible T ↔ ∃ S : X →L[ℂ] X, S.comp T = ContinuousLinearMap.id ℂ X := by
  rfl

/-- Every left-invertible continuous linear operator is injective. -/
theorem IsLeftInvertible.injective {T : X →L[ℂ] X} (hT : IsLeftInvertible T) :
    Function.Injective T := by
  obtain ⟨S, hS⟩ := hT
  intro x y hxy
  calc x = (S.comp T) x := by rw [hS]; rfl
    _ = S (T y) := by rw [comp_apply, hxy]
    _ = (S.comp T) y := rfl
    _ = y := by rw [hS]; rfl

end LeftInvertibleNormed

section CauchyDual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a complex Hilbert space, `T : H →L[ℂ] H` is left-invertible if and only if `T^* T` is
invertible (`IsUnit (T.adjoint.comp T)`). -/
theorem isLeftInvertible_iff_isUnit_adjoint_comp_self (T : H →L[ℂ] H) :
    IsLeftInvertible T ↔ IsUnit (T.adjoint.comp T) := by
  constructor
  · rintro ⟨S, hS⟩
    let A : H →L[ℂ] H := T.adjoint.comp T
    have hA_inj : Function.Injective A := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hTx : T x = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_left]
        change ⟪A x, x⟫_ℂ = 0
        rw [hx, inner_zero_left]
      simpa [comp_apply, hTx] using (DFunLike.congr_fun hS x).symm
    have hbound : ∀ x : H, ‖x‖ ≤ (max ‖S‖ 1) ^ 2 * ‖A x‖ := by
      intro x
      set C : ℝ := max ‖S‖ 1
      have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
      have hx1 : ‖x‖ ≤ C * ‖T x‖ := by
        calc ‖x‖ = ‖S (T x)‖ := by
              simpa [comp_apply] using congrArg norm (DFunLike.congr_fun hS x).symm
          _ ≤ ‖S‖ * ‖T x‖ := S.le_opNorm (T x)
          _ ≤ C * ‖T x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have hx2 : ‖T x‖ ^ 2 ≤ ‖A x‖ * ‖x‖ := by
        have hnorm : ‖⟪T x, T x⟫_ℂ‖ = ‖T x‖ ^ 2 := by simp [inner_self_eq_norm_sq_to_K]
        rw [← hnorm, ← adjoint_inner_left]
        exact norm_inner_le_norm (A x) x
      have hsq : ‖x‖ ^ 2 ≤ C ^ 2 * (‖A x‖ * ‖x‖) := by
        calc ‖x‖ ^ 2 ≤ (C * ‖T x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1 2
          _ = C ^ 2 * ‖T x‖ ^ 2 := mul_pow C ‖T x‖ 2
          _ ≤ C ^ 2 * (‖A x‖ * ‖x‖) := mul_le_mul_of_nonneg_left hx2 (sq_nonneg C)
      by_cases hx0 : ‖x‖ = 0
      · rw [hx0]; positivity
      · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        nlinarith
    have hanti : AntilipschitzWith ⟨(max ‖S‖ 1) ^ 2, sq_nonneg _⟩ A :=
      AddMonoidHomClass.antilipschitz_of_bound A hbound
    have hclosed : IsClosed (LinearMap.range A.toLinearMap : Set H) := by
      change IsClosed (Set.range A)
      exact (hanti.isClosedEmbedding A.uniformContinuous).isClosed_range
    have hA_sa : A.adjoint = A := by simp [A]
    have horth : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := by
      rw [A.orthogonal_range, hA_sa, LinearMap.ker_eq_bot.mpr hA_inj]
    have hrange : LinearMap.range A.toLinearMap = ⊤ := by
      rw [← hclosed.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
        horth, Submodule.bot_orthogonal_eq_top]
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hA_inj, LinearMap.range_eq_top.mp hrange⟩
  · intro hu
    refine ⟨(Ring.inverse (T.adjoint.comp T)).comp T.adjoint, ?_⟩
    rw [comp_assoc]
    exact Ring.inverse_mul_cancel (T.adjoint.comp T) hu

/-- The *Cauchy dual* $T' = T (T^* T)^{-1}$ of a bounded linear operator `T : H →L[ℂ] H` on a
complex Hilbert space. -/
noncomputable def cauchyDual (T : H →L[ℂ] H) : H →L[ℂ] H :=
  T.comp (Ring.inverse (T.adjoint.comp T))

theorem cauchyDual_def (T : H →L[ℂ] H) :
    cauchyDual T = T.comp (Ring.inverse (T.adjoint.comp T)) := by
  rfl

/-- For left-invertible `T`, `T^* T' = I`. -/
theorem IsLeftInvertible.adjoint_comp_cauchyDual {T : H →L[ℂ] H} (hT : IsLeftInvertible T) :
    T.adjoint.comp (cauchyDual T) = ContinuousLinearMap.id ℂ H := by
  rw [cauchyDual_def, ← comp_assoc]
  exact Ring.mul_inverse_cancel (T.adjoint.comp T)
    ((isLeftInvertible_iff_isUnit_adjoint_comp_self T).mp hT)

/-- For left-invertible `T`, `T'^* T = I`. -/
theorem IsLeftInvertible.cauchyDual_adjoint_comp {T : H →L[ℂ] H} (hT : IsLeftInvertible T) :
    (cauchyDual T).adjoint.comp T = ContinuousLinearMap.id ℂ H := by
  simpa only [adjoint_comp, adjoint_adjoint, adjoint_id] using
    congrArg ContinuousLinearMap.adjoint hT.adjoint_comp_cauchyDual

/-- The Cauchy dual of a left-invertible operator is itself left-invertible. -/
theorem IsLeftInvertible.isLeftInvertible_cauchyDual {T : H →L[ℂ] H} (hT : IsLeftInvertible T) :
    IsLeftInvertible (cauchyDual T) :=
  ⟨T.adjoint, hT.adjoint_comp_cauchyDual⟩

/-- For left-invertible `T`, `T'^* T' = (T^* T)⁻¹`. -/
theorem IsLeftInvertible.cauchyDual_adjoint_comp_cauchyDual {T : H →L[ℂ] H}
    (hT : IsLeftInvertible T) :
    (cauchyDual T).adjoint.comp (cauchyDual T) = Ring.inverse (T.adjoint.comp T) := by
  nth_rw 2 [cauchyDual_def]
  rw [← comp_assoc, hT.cauchyDual_adjoint_comp, id_comp]

/-- For left-invertible `T`, $\ker T'^* = \ker T^*$. -/
theorem IsLeftInvertible.ker_cauchyDual_adjoint_eq {T : H →L[ℂ] H} (hT : IsLeftInvertible T) :
    LinearMap.ker (cauchyDual T).adjoint.toLinearMap = LinearMap.ker T.adjoint.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe]
  constructor
  · intro hx
    have hmul : (T.adjoint.comp T) ((cauchyDual T).adjoint x) = T.adjoint x := by
      rw [cauchyDual_def, adjoint_comp]
      have hself : (Ring.inverse (T.adjoint.comp T)).adjoint = Ring.inverse (T.adjoint.comp T) := by
        have hsa : IsSelfAdjoint (T.adjoint.comp T) := by
          change (T.adjoint.comp T).adjoint = T.adjoint.comp T
          simp
        obtain ⟨u, hu⟩ := (isLeftInvertible_iff_isUnit_adjoint_comp_self T).mp hT
        rw [← hu, Ring.inverse_unit]
        have hu_sa : (u : H →L[ℂ] H).adjoint = (u : H →L[ℂ] H) := by rw [hu]; exact hsa
        have hadj_mul : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H).adjoint * (u : H →L[ℂ] H) = 1 := by
          have hmul : (u : H →L[ℂ] H).comp ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) =
              ContinuousLinearMap.id ℂ H := u.mul_inv
          have hadj := congrArg ContinuousLinearMap.adjoint hmul
          rw [adjoint_comp, hu_sa, adjoint_id] at hadj
          exact hadj
        calc ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H).adjoint
            = (((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H).adjoint * (u : H →L[ℂ] H)) *
                ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
              rw [mul_assoc, u.mul_inv, mul_one]
          _ = 1 * ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by rw [hadj_mul]
          _ = ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := one_mul _
      rw [hself]
      change ((T.adjoint.comp T) * Ring.inverse (T.adjoint.comp T)) (T.adjoint x) = T.adjoint x
      rw [Ring.mul_inverse_cancel _ ((isLeftInvertible_iff_isUnit_adjoint_comp_self T).mp hT),
        one_apply_eq_self]
    rw [← hmul, hx, map_zero]
  · intro hx
    rw [cauchyDual_def, adjoint_comp, comp_apply, hx, map_zero]

/-- **Shimorin biorthogonality** for `x, y ∈ ker T^*`:
`⟪(T' ^ k) x, (T ^ j) y⟫ = ⟪x, y⟫` when `k = j` and `0` otherwise. -/
theorem IsLeftInvertible.inner_cauchyDual_pow_pow_mem_ker {T : H →L[ℂ] H}
    (hT : IsLeftInvertible T) {x y : H}
    (hx : x ∈ LinearMap.ker T.adjoint.toLinearMap)
    (hy : y ∈ LinearMap.ker T.adjoint.toLinearMap) (k j : ℕ) :
    ⟪((cauchyDual T) ^ k) x, (T ^ j) y⟫_ℂ = if k = j then ⟪x, y⟫_ℂ else 0 := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [pow_zero, one_apply_eq_self, pow_succ', mul_apply_eq_comp,
        Nat.zero_ne_add_one, ↓reduceIte]
      rw [← adjoint_inner_left, show T.adjoint x = 0 from hx, inner_zero_left]
  | succ k ih =>
    cases j with
    | zero =>
      simp only [pow_succ', mul_apply_eq_comp, pow_zero, one_apply_eq_self,
        Nat.add_one_ne_zero, ↓reduceIte]
      have hy' : (cauchyDual T).adjoint y = 0 := by
        rw [cauchyDual_def, adjoint_comp, comp_apply, show T.adjoint y = 0 from hy, map_zero]
      rw [← adjoint_inner_right, hy', inner_zero_right]
    | succ j =>
      simp only [pow_succ', mul_apply_eq_comp, Nat.add_right_cancel_iff]
      rw [← adjoint_inner_left]
      have hleft : T.adjoint (cauchyDual T (((cauchyDual T) ^ k) x)) = ((cauchyDual T) ^ k) x := by
        simpa [comp_apply] using
          DFunLike.congr_fun hT.adjoint_comp_cauchyDual (((cauchyDual T) ^ k) x)
      rw [hleft, ih j]

end CauchyDual

end Papers.arxiv_2109_10846
