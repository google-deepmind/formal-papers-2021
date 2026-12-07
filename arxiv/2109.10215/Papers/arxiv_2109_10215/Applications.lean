module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Average-Case
   Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation",
   arXiv:2109.10215, https://arxiv.org/abs/2109.10215, DOI:
   https://doi.org/10.22331/q-2022-12-07-872. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2109_10215.PeriodFinding
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplitude Estimation and Non-Vacuity Witnesses

This module formalizes Section 4.2 of Noah Linden and Ronald de Wolf, *Average-Case Verification of
the Quantum Fourier Transform Enables Worst-Case Phase Estimation* (`arXiv:2109.10215`), together
with concrete non-degenerate joint-hypothesis witnesses for the main theorems (while re-exporting
Section 4.1 period-finding from `Papers.arxiv_2109_10215.PeriodFinding`).

## Main definitions

* `Papers.arxiv_2109_10215.reflectKet`, `pauliZOnSecond`, `groverUnitary`: the Brassard et al.
  amplitude-estimation iterate `U = A R_0 A⁻¹ (I ⊗ Z)` (`main.tex:472`).
* `Papers.arxiv_2109_10215.angleEstimate`: folding a phase estimate `k / 2^n ∈ [0, 1)` to
  `π · min(k / 2^n, 1 - k / 2^n) ∈ [0, π / 2]` (`main.tex:487`).
* `Papers.arxiv_2109_10215.noisyInvQft`: an explicit mixed (non-unitary for `p ∈ (0, 1)`) CPTP
  channel with exact average infidelity `p`.

## Main results

* `groverUnitary_eigenvector_pos`, `groverUnitary_eigenvector_neg`,
  `amplitudeInit_eq_sum_eigenvectors`: spectral decomposition of `U = A R_0 A⁻¹ (I ⊗ Z)` in the
  2D invariant subspace (`main.tex:475-486`).
* `amplitudeEstimation_bound`, `amplitudeEstimation_sin_bound`: worst-case error bound for
  amplitude estimation with an average-case-correct inverse QFT (`main.tex:490-491`).
* `noisyInvQft_avgInfidelity`, `witness_main_theorems_nonvacuous`,
  `witness_amplitudeEstimation_nonvacuous`: unconditional non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2109_10215

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder ComplexOrder Real

/-! ### Section 4.2: Amplitude estimation -/

section AmplitudeEstimation

/-- Reflection unitary `R_{x₀} = 2 |x₀⟩⟨x₀| - I` about a basis state `|x₀⟩` (`main.tex:474`). -/
noncomputable def reflectKet {κ : Type*} [Fintype κ] [DecidableEq κ] (x₀ : κ) :
    unitaryGroup κ ℂ :=
  ⟨(2 : ℂ) • pureState (ket x₀) - 1, by
    rw [mem_unitaryGroup_iff]
    have hP : (pureState (ket x₀)).IsHermitian := (posSemidef_pureState (ket x₀)).isHermitian
    have hP2 : pureState (ket x₀) * pureState (ket x₀) = pureState (ket x₀) := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, ket_apply]
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ x₀) h
    have hstar : star ((2 : ℂ) • pureState (ket x₀) - 1) = (2 : ℂ) • pureState (ket x₀) - 1 := by
      rw [star_sub, star_smul, star_one, star_ofNat, star_eq_conjTranspose, hP.eq]
    rw [hstar, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP2,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    have h4 : ((2 : ℂ) * 2) • pureState (ket x₀) =
        (2 : ℂ) • pureState (ket x₀) + (2 : ℂ) • pureState (ket x₀) := by
      rw [← add_smul]
      norm_num
    rw [h4]
    abel⟩

/-- Action of `reflectKet x₀` on any vector `v`: `R_{x₀} v = 2 ⟨x₀|v⟩ |x₀⟩ - v`. -/
theorem unitaryEquiv_reflectKet {κ : Type*} [Fintype κ] [DecidableEq κ] (x₀ : κ)
    (v : EuclideanSpace ℂ κ) :
    unitaryEquiv (reflectKet x₀) v = ((2 : ℂ) * inner ℂ (ket x₀) v) • ket x₀ - v := by
  ext y
  rw [unitaryEquiv_apply]
  change (((2 : ℂ) • pureState (ket x₀) - 1) *ᵥ v.ofLp) y = _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, smul_eq_mul, mulVec,
    dotProduct, pureState_apply, ket_apply, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single x₀, Finset.sum_eq_single x₀]
  · simp only [↓reduceIte, star_one, mul_one]
    split_ifs <;> ring
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ x₀) h
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ x₀) h

/-- The operator `I ⊗ Z` on `ι × Bool` with `Z |false⟩ = |false⟩` and `Z |true⟩ = -|true⟩`
(`main.tex:472, 480`). -/
noncomputable def pauliZOnSecond (ι : Type*) [Fintype ι] [DecidableEq ι] :
    unitaryGroup (ι × Bool) ℂ :=
  ⟨Matrix.diagonal (fun p : ι × Bool ↦ if p.2 then (-1 : ℂ) else 1), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun p : ι × Bool ↦
        (if p.2 then (-1 : ℂ) else 1) *
          star (fun q : ι × Bool ↦ if q.2 then (-1 : ℂ) else 1) p) = fun _ ↦ 1 := by
      funext ⟨_, b⟩
      cases b <;> simp
    rw [h1, Matrix.diagonal_one]⟩

/-- Action of `I ⊗ Z` on `|φ⟩ ⊗ |false⟩`: leaves it fixed. -/
theorem pauliZOnSecond_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι) :
    unitaryEquiv (pauliZOnSecond ι) (prodState φ (ket false)) = prodState φ (ket false) := by
  ext ⟨i, b⟩
  rw [unitaryEquiv_apply, pauliZOnSecond, Matrix.mulVec_diagonal]
  cases b <;> simp [prodState_apply, ket_apply]

/-- Action of `I ⊗ Z` on `|φ⟩ ⊗ |true⟩`: negates it. -/
theorem pauliZOnSecond_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ι) :
    unitaryEquiv (pauliZOnSecond ι) (prodState φ (ket true)) = -prodState φ (ket true) := by
  ext ⟨i, b⟩
  rw [unitaryEquiv_apply, pauliZOnSecond, Matrix.mulVec_diagonal]
  cases b <;> simp [prodState_apply, ket_apply]

/-- The Brassard et al. amplitude-estimation unitary `U = A R_{x₀} A⁻¹ (I ⊗ Z)`
(`main.tex:472`). -/
noncomputable def groverUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool) : unitaryGroup (ι × Bool) ℂ :=
  A * reflectKet x₀ * A⁻¹ * pauliZOnSecond ι

/-- Action of `A R_{x₀} A⁻¹` on any vector `v`: reflection `2 ⟨A x₀ | v⟩ (A x₀) - v`. -/
private theorem reflect_about_A {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool) (v : EuclideanSpace ℂ (ι × Bool)) :
    unitaryEquiv (A * reflectKet x₀ * A⁻¹) v =
      ((2 : ℂ) * inner ℂ (unitaryEquiv A (ket x₀)) v) • unitaryEquiv A (ket x₀) - v := by
  have hcomp : ∀ (U₁ U₂ : unitaryGroup (ι × Bool) ℂ) (w : EuclideanSpace ℂ (ι × Bool)),
      unitaryEquiv (U₁ * U₂) w = unitaryEquiv U₁ (unitaryEquiv U₂ w) := fun U₁ U₂ w ↦ by
    ext p
    simp [unitaryEquiv_apply, mulVec_mulVec]
  have hAinv : ∀ w, unitaryEquiv A (unitaryEquiv A⁻¹ w) = w := fun w ↦ by
    rw [← hcomp, mul_inv_cancel]
    ext p
    simp
  rw [hcomp, hcomp, unitaryEquiv_reflectKet, map_sub, map_smul, hAinv]
  congr 2
  have hinner :
      inner ℂ (ket x₀) (unitaryEquiv A⁻¹ v) = inner ℂ (unitaryEquiv A (ket x₀)) v := by
    rw [← LinearIsometryEquiv.inner_map_map (unitaryEquiv A), hAinv]
  rw [hinner]

/-- Positive-phase eigenvector `v_+ = (|φ₀⟩|0⟩ - i |φ₁⟩|1⟩) / √2` of `groverUnitary`
(`main.tex:482`). -/
noncomputable def groverEigenvectorPos {ι : Type*}
    (φ₀ φ₁ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Bool) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (prodState φ₀ (ket false) - Complex.I • prodState φ₁ (ket true))

/-- Negative-phase eigenvector `v_- = (|φ₀⟩|0⟩ + i |φ₁⟩|1⟩) / √2` of `groverUnitary`
(`main.tex:482`). -/
noncomputable def groverEigenvectorNeg {ι : Type*}
    (φ₀ φ₁ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Bool) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (prodState φ₀ (ket false) + Complex.I • prodState φ₁ (ket true))

private theorem inner_prodState_false_true {ι : Type*} [Fintype ι]
    (φ₀ φ₁ : EuclideanSpace ℂ ι) :
    inner ℂ (prodState φ₀ (ket false)) (prodState φ₁ (ket true)) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [prodState_apply, ket_apply]

/-- The two Grover eigenvectors `v_+` and `v_-` are orthonormal whenever `‖φ₀‖ = ‖φ₁‖ = 1`. -/
theorem orthonormal_groverEigenvectors {ι : Type*} [Fintype ι]
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    Orthonormal ℂ (fun b : Bool ↦
      bif b then groverEigenvectorNeg φ₀ φ₁ else groverEigenvectorPos φ₀ φ₁) := by
  have he₀ : inner ℂ (prodState φ₀ (ket false)) (prodState φ₀ (ket false)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₀, norm_ket]
    simp
  have he₁ : inner ℂ (prodState φ₁ (ket true)) (prodState φ₁ (ket true)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₁, norm_ket]
    simp
  have h01 : inner ℂ (prodState φ₀ (ket false)) (prodState φ₁ (ket true)) = 0 :=
    inner_prodState_false_true φ₀ φ₁
  have h10 : inner ℂ (prodState φ₁ (ket true)) (prodState φ₀ (ket false)) = 0 := by
    rw [← inner_conj_symm, h01, map_zero]
  have hsq2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have hconj2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [orthonormal_iff_ite]
  intro a b
  cases a <;> cases b <;>
    simp only [Bool.cond_false, Bool.cond_true, groverEigenvectorPos, groverEigenvectorNeg,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hconj2, Complex.conj_I, he₀, he₁, h01, h10, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
  · ring_nf
    rw [Complex.I_sq]
    linear_combination 2 * hsq2
  · ring_nf
    rw [Complex.I_sq]
    ring
  · ring_nf
    rw [Complex.I_sq]
    ring
  · ring_nf
    rw [Complex.I_sq]
    linear_combination 2 * hsq2

/-- **Positive eigenvalue of `groverUnitary` (`main.tex:482`)**:
`U v_+ = exp(2πi (μ / π)) • v_+`. -/
theorem groverUnitary_eigenvector_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool)
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (μ : ℝ)
    (hA : unitaryEquiv A (ket x₀) =
      (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false)) :
    unitaryEquiv (groverUnitary A x₀) (groverEigenvectorPos φ₀ φ₁) =
      Complex.exp (2 * π * Complex.I * (μ / π)) • groverEigenvectorPos φ₀ φ₁ := by
  let e₀ := prodState φ₀ (ket false)
  let e₁ := prodState φ₁ (ket true)
  have he₀ : inner ℂ e₀ e₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₀, norm_ket]; simp
  have he₁ : inner ℂ e₁ e₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₁, norm_ket]; simp
  have h01 : inner ℂ e₀ e₁ = 0 := inner_prodState_false_true φ₀ φ₁
  have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hcomp : ∀ (U₁ U₂ : unitaryGroup (ι × Bool) ℂ) (w : EuclideanSpace ℂ (ι × Bool)),
      unitaryEquiv (U₁ * U₂) w = unitaryEquiv U₁ (unitaryEquiv U₂ w) := fun U₁ U₂ w ↦ by
    ext p; simp [unitaryEquiv_apply, mulVec_mulVec]
  have hUe0 : unitaryEquiv (groverUnitary A x₀) e₀ =
      (Real.cos (2 * μ) : ℂ) • e₀ + (Real.sin (2 * μ) : ℂ) • e₁ := by
    rw [groverUnitary, hcomp, pauliZOnSecond_false, reflect_about_A, hA]
    have hin : inner ℂ ((Real.sin μ : ℂ) • e₁ + (Real.cos μ : ℂ) • e₀) e₀ = (Real.cos μ : ℂ) := by
      simp only [inner_add_left, inner_smul_left, h10, he₀, Complex.conj_ofReal, mul_zero, zero_add,
        mul_one]
    rw [hin]
    ext p
    dsimp only [e₀, e₁]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring
  have hUe1 : unitaryEquiv (groverUnitary A x₀) e₁ =
      (-(Real.sin (2 * μ) : ℂ)) • e₀ + (Real.cos (2 * μ) : ℂ) • e₁ := by
    rw [groverUnitary, hcomp, pauliZOnSecond_true, reflect_about_A, hA]
    have hin : inner ℂ ((Real.sin μ : ℂ) • e₁ + (Real.cos μ : ℂ) • e₀) (-e₁) =
        -(Real.sin μ : ℂ) := by
      simp only [inner_neg_right, inner_add_left, inner_smul_left, he₁, h01, Complex.conj_ofReal,
        mul_one, mul_zero, add_zero]
    rw [hin]
    ext p
    dsimp only [e₀, e₁]
    have hpyth : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq μ
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Real.cos_two_mul', Real.sin_two_mul]
    push_cast at hpyth ⊢
    linear_combination -(prodState φ₁ (ket true)).ofLp p * hpyth
  have hexp :
      Complex.exp (2 * π * Complex.I * ((μ : ℂ) / (π : ℂ))) =
        (Real.cos (2 * μ) : ℂ) + (Real.sin (2 * μ) : ℂ) * Complex.I := by
    have harg : 2 * ↑π * Complex.I * ((μ : ℂ) / (π : ℂ)) = ((2 * μ : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [groverEigenvectorPos, map_smul, map_sub, map_smul, hUe0, hUe1, hexp]
  ext p
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Negative eigenvalue of `groverUnitary` (`main.tex:482`)**:
`U v_- = exp(2πi (1 - μ / π)) • v_- = exp(-2i μ) • v_-`. -/
theorem groverUnitary_eigenvector_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool)
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (μ : ℝ)
    (hA : unitaryEquiv A (ket x₀) =
      (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false)) :
    unitaryEquiv (groverUnitary A x₀) (groverEigenvectorNeg φ₀ φ₁) =
      Complex.exp (2 * π * Complex.I * (1 - μ / π)) • groverEigenvectorNeg φ₀ φ₁ := by
  let e₀ := prodState φ₀ (ket false)
  let e₁ := prodState φ₁ (ket true)
  have he₀ : inner ℂ e₀ e₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₀, norm_ket]; simp
  have he₁ : inner ℂ e₁ e₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_prodState, hφ₁, norm_ket]; simp
  have h01 : inner ℂ e₀ e₁ = 0 := inner_prodState_false_true φ₀ φ₁
  have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hcomp : ∀ (U₁ U₂ : unitaryGroup (ι × Bool) ℂ) (w : EuclideanSpace ℂ (ι × Bool)),
      unitaryEquiv (U₁ * U₂) w = unitaryEquiv U₁ (unitaryEquiv U₂ w) := fun U₁ U₂ w ↦ by
    ext p; simp [unitaryEquiv_apply, mulVec_mulVec]
  have hUe0 : unitaryEquiv (groverUnitary A x₀) e₀ =
      (Real.cos (2 * μ) : ℂ) • e₀ + (Real.sin (2 * μ) : ℂ) • e₁ := by
    rw [groverUnitary, hcomp, pauliZOnSecond_false, reflect_about_A, hA]
    have hin : inner ℂ ((Real.sin μ : ℂ) • e₁ + (Real.cos μ : ℂ) • e₀) e₀ = (Real.cos μ : ℂ) := by
      simp only [inner_add_left, inner_smul_left, h10, he₀, Complex.conj_ofReal, mul_zero, zero_add,
        mul_one]
    rw [hin]
    ext p
    dsimp only [e₀, e₁]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring
  have hUe1 : unitaryEquiv (groverUnitary A x₀) e₁ =
      (-(Real.sin (2 * μ) : ℂ)) • e₀ + (Real.cos (2 * μ) : ℂ) • e₁ := by
    rw [groverUnitary, hcomp, pauliZOnSecond_true, reflect_about_A, hA]
    have hin : inner ℂ ((Real.sin μ : ℂ) • e₁ + (Real.cos μ : ℂ) • e₀) (-e₁) =
        -(Real.sin μ : ℂ) := by
      simp only [inner_neg_right, inner_add_left, inner_smul_left, he₁, h01, Complex.conj_ofReal,
        mul_one, mul_zero, add_zero]
    rw [hin]
    ext p
    dsimp only [e₀, e₁]
    have hpyth : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq μ
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Real.cos_two_mul', Real.sin_two_mul]
    push_cast at hpyth ⊢
    linear_combination -(prodState φ₁ (ket true)).ofLp p * hpyth
  have hexp :
      Complex.exp (2 * π * Complex.I * (1 - μ / π)) =
        (Real.cos (2 * μ) : ℂ) - (Real.sin (2 * μ) : ℂ) * Complex.I := by
    have hshift :
        Complex.exp (2 * π * Complex.I * (1 - μ / π)) =
          Complex.exp (((-(2 * μ) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [hshift, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [groverEigenvectorNeg, map_smul, map_add, map_smul, hUe0, hUe1, hexp]
  ext p
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Decomposition of `A |x₀⟩` into an equal-amplitude superposition of `v_+` and `v_-`
(`main.tex:485`). -/
theorem amplitudeInit_eq_sum_eigenvectors {ι : Type*}
    (φ₀ φ₁ : EuclideanSpace ℂ ι) (μ : ℝ) :
    (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false) =
      (Complex.exp ((μ : ℂ) * Complex.I) / Real.sqrt 2) • groverEigenvectorPos φ₀ φ₁ +
        (Complex.exp (-((μ : ℂ) * Complex.I)) / Real.sqrt 2) • groverEigenvectorNeg φ₀ φ₁ := by
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  ext p
  simp only [groverEigenvectorPos, groverEigenvectorNeg, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.exp_mul_I, show -((μ : ℂ) * Complex.I) = ((-μ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hdiv : ∀ z : ℂ, z / (Real.sqrt 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = z * (2 : ℂ)⁻¹ := fun z ↦ by
    rw [div_eq_mul_inv, mul_assoc]
    have : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
      simpa using hsq2
    rw [this]
  calc (Real.sin μ : ℂ) * (prodState φ₁ (ket true)).ofLp p +
          (Real.cos μ : ℂ) * (prodState φ₀ (ket false)).ofLp p
      = ((Real.cos μ : ℂ) + (Real.sin μ : ℂ) * Complex.I) * (2 : ℂ)⁻¹ *
            ((prodState φ₀ (ket false)).ofLp p - Complex.I * (prodState φ₁ (ket true)).ofLp p) +
          ((Real.cos μ : ℂ) + (-(Real.sin μ) : ℝ) * Complex.I) * (2 : ℂ)⁻¹ *
            ((prodState φ₀ (ket false)).ofLp p + Complex.I * (prodState φ₁ (ket true)).ofLp p) := by
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
    _ = _ := by
          rw [← hdiv, ← hdiv]
          ring

/-- Classical angle estimator folding `k / 2^n ∈ [0, 1)` into `[0, π / 2]` (`main.tex:487`):
`μ̂(k) = π · min(k / 2^n, 1 - k / 2^n)`. -/
noncomputable def angleEstimate (n : ℕ) (k : ZMod (2 ^ n)) : ℝ :=
  π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ))

/-- **Amplitude estimation with an average-case-correct inverse QFT (`main.tex:484-491`)**:
running randomized phase estimation with channel `C` (average infidelity `≤ η`) on
`U = A R_{x₀} A⁻¹ (I ⊗ Z)` and initial state `A |x₀⟩`, then mapping outcome `k` to
`angleEstimate n k`, fails to approximate `μ ∈ [0, π / 2]` within `π K / 2^n` with probability
at most `4 K η + (1 / 2 - K η) (1 / K + 1 / (K - 1))` for every `K ≥ 2`. -/
theorem amplitudeEstimation_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (n K : ℕ) (hK : 2 ≤ K)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η)
    (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool)
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ π / 2)
    (hA : unitaryEquiv A (ket x₀) =
      (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false)) :
    let hnorm : ‖unitaryEquiv A (ket x₀)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_ket]
    ((randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀) (unitaryEquiv A (ket x₀))
        hnorm).toOuterMeasure
      {k | π * (K : ℝ) / (2 ^ n : ℕ) < |angleEstimate n k - μ|}).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
  intro hnorm
  let v : Bool → EuclideanSpace ℂ (ι × Bool) :=
    fun b ↦ bif b then groverEigenvectorNeg φ₀ φ₁ else groverEigenvectorPos φ₀ φ₁
  let c : Bool → ℂ := fun b ↦
    bif b then Complex.exp (-((μ : ℂ) * Complex.I)) / Real.sqrt 2
    else Complex.exp ((μ : ℂ) * Complex.I) / Real.sqrt 2
  let θ_b : Bool → ℝ := fun b ↦ bif b then 1 - μ / π else μ / π
  have hφ_eq : unitaryEquiv A (ket x₀) = ∑ b : Bool, c b • v b := by
    rw [hA, amplitudeInit_eq_sum_eigenvectors, Fintype.sum_bool, add_comm]
    rfl
  have heig : ∀ b : Bool,
      unitaryEquiv (groverUnitary A x₀) (v b) =
        Complex.exp (2 * π * Complex.I * θ_b b) • v b := by
    intro b
    cases b
    · simpa [v, θ_b, Complex.ofReal_div] using
        groverUnitary_eigenvector_pos A x₀ hφ₀ hφ₁ μ hA
    · simpa [v, θ_b, Complex.ofReal_sub, Complex.ofReal_div] using
        groverUnitary_eigenvector_neg A x₀ hφ₀ hφ₁ μ hA
  have hcnorm : ∀ b : Bool, ‖c b‖ ^ 2 = (1 / 2 : ℝ) := by
    intro b
    have hexp_pos : ‖Complex.exp ((μ : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I μ
    have hexp_neg : ‖Complex.exp (-((μ : ℂ) * Complex.I))‖ = 1 := by
      rw [show -((μ : ℂ) * Complex.I) = ((-μ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-μ)
    cases b <;>
      simp only [c, Bool.cond_false, Bool.cond_true, norm_div, hexp_pos, hexp_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  -- Express the reduced state on the first register as an exact 1/2 - 1/2 mixture.
  have hred : ∀ l : ZMod (2 ^ n),
      partialTraceRight
          (pureState
            (unitaryEquiv (controlledPowUnitary n (groverUnitary A x₀))
              (prodState (phaseState n ((l.val : ℝ) / (2 ^ n : ℕ)))
                (unitaryEquiv A (ket x₀))))) =
        ((1 / 2 : ℝ) : ℂ) • pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))) +
          ((1 / 2 : ℝ) : ℂ) •
            pureState (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ))) := fun l ↦ by
    rw [hφ_eq, partialTraceRight_controlledPowUnitary_superposition n (groverUnitary A x₀) v
      (orthonormal_groverEigenvectors hφ₀ hφ₁) c θ_b heig ((l.val : ℝ) / (2 ^ n : ℕ)),
      Fintype.sum_bool, add_comm]
    simp only [θ_b, Bool.cond_false, Bool.cond_true, ← Complex.ofReal_pow, hcnorm]
  -- Show that the circuit PMF equals the 1/2 - 1/2 average of the two `randomizedPhaseEstPMF`s.
  have hpmf_pt : ∀ k : ZMod (2 ^ n),
      (randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀)
          (unitaryEquiv A (ket x₀)) hnorm k).toReal =
        (1 / 2 : ℝ) * (randomizedPhaseEstPMF n C (μ / π) k).toReal +
          (1 / 2 : ℝ) * (randomizedPhaseEstPMF n C (1 - μ / π) k).toReal := by
    intro k
    have hbind :
        randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀) (unitaryEquiv A (ket x₀)) hnorm k =
          ∑ l : ZMod (2 ^ n),
            ((2 ^ n : ℕ) : ENNReal)⁻¹ *
              ENNReal.ofReal
                (POVM.basis.densityProb
                  (C (((1 / 2 : ℝ) : ℂ) •
                        pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))) +
                      ((1 / 2 : ℝ) : ℂ) •
                        pureState (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ)))))
                  (k + l)) := by
      rw [randomizedPhaseEstCircuitPMF_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hred l]
    rw [hbind, ENNReal.toReal_sum]
    · rw [randomizedPhaseEstPMF_apply_toReal, randomizedPhaseEstPMF_apply_toReal]
      have hterm : ∀ l : ZMod (2 ^ n),
          (((2 ^ n : ℕ) : ENNReal)⁻¹ *
              ENNReal.ofReal
                (POVM.basis.densityProb
                  (C (((1 / 2 : ℝ) : ℂ) •
                        pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))) +
                      ((1 / 2 : ℝ) : ℂ) •
                        pureState (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ)))))
                  (k + l))).toReal =
            ((2 ^ n : ℕ) : ℝ)⁻¹ *
              ((1 / 2 : ℝ) *
                  POVM.basis.densityProb
                    (C (pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))))) (k + l) +
                (1 / 2 : ℝ) *
                  POVM.basis.densityProb
                    (C (pureState (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ)))))
                    (k + l)) := fun l ↦ by
        have hpsd :
            (C (((1 / 2 : ℝ) : ℂ) •
                  pureState (phaseState n (μ / π + (l.val : ℝ) / (2 ^ n : ℕ))) +
                ((1 / 2 : ℝ) : ℂ) •
                  pureState
                    (phaseState n ((1 - μ / π) + (l.val : ℝ) / (2 ^ n : ℕ))))).PosSemidef := by
          rw [← hred l]
          exact C.map_posSemidef (posSemidef_partialTraceRight (posSemidef_pureState _))
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal (POVM.densityProb_nonneg _ hpsd _)]
        congr 1
        simp only [map_add, map_smul, POVM.densityProb_basis, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    · intro l _
      exact ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')))
        ENNReal.ofReal_ne_top
  -- Event inclusion into both circular-distance bad events.
  let E : Set (ZMod (2 ^ n)) := {k | π * (K : ℝ) / (2 ^ n : ℕ) < |angleEstimate n k - μ|}
  have hprob_split :
      ((randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀) (unitaryEquiv A (ket x₀))
          hnorm).toOuterMeasure E).toReal =
        (1 / 2 : ℝ) * ((randomizedPhaseEstPMF n C (μ / π)).toOuterMeasure E).toReal +
          (1 / 2 : ℝ) * ((randomizedPhaseEstPMF n C (1 - μ / π)).toOuterMeasure E).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact hpmf_pt k
    · ring
  have hE_sub1 :
      E ⊆ {k : ZMod (2 ^ n) |
        (K : ℝ) / (2 ^ n : ℕ) < circleDist (μ / π) ((k.val : ℝ) / (2 ^ n : ℕ))} := by
    intro k hk
    simp only [E, Set.mem_ofPred_eq, angleEstimate] at hk ⊢
    have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.two_pow_pos n)
    have ha0 : 0 ≤ μ / π := div_nonneg hμ0 Real.pi_pos.le
    have ha1 : μ / π ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have hb0 : 0 ≤ (k.val : ℝ) / (2 ^ n : ℕ) := by positivity
    have hb1 : (k.val : ℝ) / (2 ^ n : ℕ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast k.val_lt.le
    have hle := (abs_min_sub_le_circleDist ha0 ha1 hb0 hb1).1
    have hpi_fac :
        |π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ| =
          π * |min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π| := by
      calc |π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ|
          = |π * (min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π)| := by
            congr 1; field_simp [Real.pi_ne_zero]
        _ = π * |min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [hpi_fac] at hk
    have hmul :
        π * ((K : ℝ) / (2 ^ n : ℕ)) < π * circleDist (μ / π) ((k.val : ℝ) / (2 ^ n : ℕ)) := by
      have h1 : π * ((K : ℝ) / (2 ^ n : ℕ)) = π * (K : ℝ) / (2 ^ n : ℕ) := by ring
      nlinarith [Real.pi_pos]
    exact lt_of_mul_lt_mul_left hmul Real.pi_pos.le
  have hE_sub2 :
      E ⊆ {k : ZMod (2 ^ n) |
        (K : ℝ) / (2 ^ n : ℕ) < circleDist (1 - μ / π) ((k.val : ℝ) / (2 ^ n : ℕ))} := by
    intro k hk
    simp only [E, Set.mem_ofPred_eq, angleEstimate] at hk ⊢
    have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.two_pow_pos n)
    have ha0 : 0 ≤ μ / π := div_nonneg hμ0 Real.pi_pos.le
    have ha1 : μ / π ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have hb0 : 0 ≤ (k.val : ℝ) / (2 ^ n : ℕ) := by positivity
    have hb1 : (k.val : ℝ) / (2 ^ n : ℕ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast k.val_lt.le
    have hle := (abs_min_sub_le_circleDist ha0 ha1 hb0 hb1).2
    have hpi_fac :
        |π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ| =
          π * |min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π| := by
      calc |π * min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ|
          = |π * (min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π)| := by
            congr 1; field_simp [Real.pi_ne_zero]
        _ = π * |min ((k.val : ℝ) / (2 ^ n : ℕ)) (1 - (k.val : ℝ) / (2 ^ n : ℕ)) - μ / π| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [hpi_fac] at hk
    have hmul :
        π * ((K : ℝ) / (2 ^ n : ℕ)) < π * circleDist (1 - μ / π) ((k.val : ℝ) / (2 ^ n : ℕ)) := by
      have h1 : π * ((K : ℝ) / (2 ^ n : ℕ)) = π * (K : ℝ) / (2 ^ n : ℕ) := by ring
      nlinarith [Real.pi_pos]
    exact lt_of_mul_lt_mul_left hmul Real.pi_pos.le
  have hθ1_0 : 0 ≤ μ / π := div_nonneg hμ0 Real.pi_pos.le
  have hθ1_1 : μ / π < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_pos]
  have hb1 :
      ((randomizedPhaseEstPMF n C (μ / π)).toOuterMeasure E).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) :=
    (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hE_sub1)).trans
      (bound_general n K hK C hη hθ1_0 hθ1_1)
  have hb2 :
      ((randomizedPhaseEstPMF n C (1 - μ / π)).toOuterMeasure E).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
    rcases eq_or_lt_of_le hμ0 with rfl | hμ_pos
    · have hpmf1 : randomizedPhaseEstPMF n C (1 - 0 / π) = randomizedPhaseEstPMF n C 0 := by
        refine randomizedPhaseEstPMF_congr_phaseState n C fun l ↦ ?_
        ext j
        rw [phaseState_apply, phaseState_apply]
        congr 1
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨(j.val : ℤ), ?_⟩
        push_cast
        ring
      rw [hpmf1]
      have h0sub :
          E ⊆ {k : ZMod (2 ^ n) |
            (K : ℝ) / (2 ^ n : ℕ) < circleDist 0 ((k.val : ℝ) / (2 ^ n : ℕ))} := by
        simpa using hE_sub1
      exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono h0sub)).trans (bound_general n K hK C hη le_rfl zero_lt_one)
    · have hθ2_0 : 0 ≤ 1 - μ / π := by linarith
      have hθ2_1 : 1 - μ / π < 1 := by
        have : 0 < μ / π := div_pos hμ_pos Real.pi_pos
        linarith
      exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hE_sub2)).trans (bound_general n K hK C hη hθ2_0 hθ2_1)
  rw [hprob_split]
  linarith

/-- Corollary for estimating the amplitude `sin μ` directly via `|sin μ̂ - sin μ| ≤ |μ̂ - μ|`. -/
theorem amplitudeEstimation_sin_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (n K : ℕ)
    (hK : 2 ≤ K) (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ}
    (hη : avgInfidelity n C ≤ η) (A : unitaryGroup (ι × Bool) ℂ) (x₀ : ι × Bool)
    {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ π / 2)
    (hA : unitaryEquiv A (ket x₀) =
      (Real.sin μ : ℂ) • prodState φ₁ (ket true) + (Real.cos μ : ℂ) • prodState φ₀ (ket false)) :
    let hnorm : ‖unitaryEquiv A (ket x₀)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_ket]
    ((randomizedPhaseEstCircuitPMF n C (groverUnitary A x₀) (unitaryEquiv A (ket x₀))
        hnorm).toOuterMeasure
      {k | π * (K : ℝ) / (2 ^ n : ℕ) < |Real.sin (angleEstimate n k) - Real.sin μ|}).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
  intro hnorm
  have hsub :
      {k : ZMod (2 ^ n) |
          π * (K : ℝ) / (2 ^ n : ℕ) < |Real.sin (angleEstimate n k) - Real.sin μ|} ⊆
        {k : ZMod (2 ^ n) | π * (K : ℝ) / (2 ^ n : ℕ) < |angleEstimate n k - μ|} := by
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    exact lt_of_lt_of_le hk (Real.abs_sin_sub_sin_le _ _)
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)).trans
    (amplitudeEstimation_bound n K hK C hη A x₀ hφ₀ hφ₁ hμ0 hμ1 hA)

end AmplitudeEstimation

/-! ### Non-degenerate joint-hypothesis witnesses -/

section Witnesses

/-- A noisy inverse-QFT channel `(1 - p) · F_N⁻¹ + p · (U_shift F_N⁻¹)` with `p ∈ [0, 1]`.
For `n ≥ 1` and `p ∈ (0, 1)`, this is a non-unitary CPTP channel with average infidelity `p`. -/
noncomputable def noisyInvQft (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n)) :=
  QuantumChannel.convexCombo p hp0 hp1
    (QuantumChannel.ofUnitary (qft (2 ^ n))⁻¹)
    (QuantumChannel.ofUnitary (shiftUnitary n * (qft (2 ^ n))⁻¹))

/-- For `n ≥ 1`, `noisyInvQft n p` has exact average infidelity `p`. -/
theorem noisyInvQft_avgInfidelity (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    avgInfidelity n (noisyInvQft n p hp0 hp1) = p := by
  have h1ne0 : (1 : ZMod (2 ^ n)) ≠ 0 := by
    intro h0
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have : Fact (1 < 2 ^ n) := ⟨by omega⟩
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at hval
    omega
  have hpt : ∀ k : ZMod (2 ^ n), pointwiseInfidelity n (noisyInvQft n p hp0 hp1) k = p := by
    intro k
    rw [pointwiseInfidelity_eq_one_sub_diag, noisyInvQft, QuantumChannel.convexCombo_apply,
      QuantumChannel.ofUnitary_pureState, QuantumChannel.ofUnitary_pureState, invQft_fourierBasis]
    have hshift :
        unitaryEquiv (shiftUnitary n * (qft (2 ^ n))⁻¹) (fourierBasis n k) = ket (k + 1) := by
      have hcomp :
          unitaryEquiv (shiftUnitary n * (qft (2 ^ n))⁻¹) (fourierBasis n k) =
            unitaryEquiv (shiftUnitary n) (unitaryEquiv (qft (2 ^ n))⁻¹ (fourierBasis n k)) := by
        ext j
        simp [unitaryEquiv_apply, mulVec_mulVec]
      rw [hcomp, invQft_fourierBasis, unitaryEquiv_shiftUnitary_ket]
    rw [hshift]
    have hkne : k ≠ k + 1 := by
      intro h
      exact h1ne0 (by linear_combination -h)
    simp [Matrix.add_apply, Matrix.smul_apply, pureState_apply, ket_apply, hkne]
  rw [avgInfidelity_eq_avg_pointwise]
  simp only [hpt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')), one_mul]

/-- Joint non-vacuity witness for Theorems 1, 3, 5 and Proposition 2 on a genuinely mixed
4-qubit channel (`n = 4`, `N = 16`, `K = 4`, `η = 0.015`, `θ = 1 / 3`). -/
theorem witness_main_theorems_nonvacuous :
    ∃ C : QuantumChannel (ZMod (2 ^ 4)) (ZMod (2 ^ 4)),
      avgInfidelity 4 C = 0.015 ∧
      ((randomizedPhaseEstPMF 4 C (1 / 3 : ℝ)).toOuterMeasure
        {k | (4 : ℝ) / (2 ^ 4 : ℕ) < circleDist (1 / 3 : ℝ) ((k.val : ℝ) / (2 ^ 4 : ℕ))}).toReal <
          0.497 := by
  let C := noisyInvQft 4 0.015 (by norm_num) (by norm_num)
  have havg : avgInfidelity 4 C = 0.015 :=
    noisyInvQft_avgInfidelity 4 (by norm_num) 0.015 (by norm_num) (by norm_num)
  refine ⟨C, havg, ?_⟩
  exact bound_general_K4_example 4 C havg.le le_rfl (by norm_num) (by norm_num)

/-- Concrete 2-qubit unitary `I ⊗ R_y(2 μ)` on `Fin 2 × Bool` preparing
`sin μ |0⟩|true⟩ + cos μ |0⟩|false⟩` from `|0⟩|false⟩`. -/
private noncomputable def demoAmpUnitary (μ : ℝ) : unitaryGroup (Fin 2 × Bool) ℂ :=
  ⟨Matrix.of fun p q ↦
    if p.1 = q.1 then
      match p.2, q.2 with
      | false, false => (Real.cos μ : ℂ)
      | false, true => -(Real.sin μ : ℂ)
      | true, false => (Real.sin μ : ℂ)
      | true, true => (Real.cos μ : ℂ)
    else 0, by
    rw [mem_unitaryGroup_iff]
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte, Fintype.sum_bool]
        cases b₁ <;> cases b₂ <;>
          simp only [Complex.star_def, map_neg, Complex.conj_ofReal, Bool.false_eq_true,
            Bool.true_eq_false, ↓reduceIte, true_and]
        · have h := Real.cos_sq_add_sin_sq μ
          have hC : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by exact_mod_cast h
          linear_combination hC
        · ring
        · ring
        · have h := Real.cos_sq_add_sin_sq μ
          have hC : (Real.cos μ : ℂ) ^ 2 + (Real.sin μ : ℂ) ^ 2 = 1 := by exact_mod_cast h
          linear_combination hC
      · intro x _ hxi
        simp [Ne.symm hxi]
      · intro h
        exact absurd (Finset.mem_univ i₁) h
    · rw [ite_eq_right (fun h ↦ hi h.1)]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hx : i₁ = x
      · subst hx; simp [Ne.symm hi]
      · simp [hx]⟩

/-- Joint non-vacuity witness for `amplitudeEstimation_bound` with `n = 4`, `K = 4`, `μ = π / 6`,
a non-singleton register `Fin 2 × Bool`, and a genuinely mixed channel `C` of average infidelity
`0.015`. -/
theorem witness_amplitudeEstimation_nonvacuous :
    ∃ (C : QuantumChannel (ZMod (2 ^ 4)) (ZMod (2 ^ 4))) (A : unitaryGroup (Fin 2 × Bool) ℂ),
      avgInfidelity 4 C = 0.015 ∧
      unitaryEquiv A (ket ((0 : Fin 2), false)) =
        (Real.sin (π / 6) : ℂ) • prodState (ket (0 : Fin 2)) (ket true) +
          (Real.cos (π / 6) : ℂ) • prodState (ket (0 : Fin 2)) (ket false) ∧
      ((randomizedPhaseEstCircuitPMF 4 C (groverUnitary A ((0 : Fin 2), false))
          (unitaryEquiv A (ket ((0 : Fin 2), false)))
          (by rw [LinearIsometryEquiv.norm_map, norm_ket])).toOuterMeasure
        {k | π * (4 : ℝ) / (2 ^ 4 : ℕ) < |angleEstimate 4 k - π / 6|}).toReal < 0.497 := by
  let C := noisyInvQft 4 0.015 (by norm_num) (by norm_num)
  let A := demoAmpUnitary (π / 6)
  have havg : avgInfidelity 4 C = 0.015 :=
    noisyInvQft_avgInfidelity 4 (by norm_num) 0.015 (by norm_num) (by norm_num)
  have hA :
      unitaryEquiv A (ket ((0 : Fin 2), false)) =
        (Real.sin (π / 6) : ℂ) • prodState (ket (0 : Fin 2)) (ket true) +
          (Real.cos (π / 6) : ℂ) • prodState (ket (0 : Fin 2)) (ket false) := by
    ext ⟨i, b⟩
    rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · simp only [Fintype.sum_bool, A, demoAmpUnitary, of_apply, ket_apply, WithLp.ofLp_add,
        WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, prodState_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi; cases b <;> simp
      · cases b <;> simp [hi]
    · intro j _ hj0
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [ket_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_eq_right_iff, and_imp]
      exact fun h _ ↦ absurd h hj0
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin 2)) h
  refine ⟨C, A, havg, hA, ?_⟩
  have hbound := amplitudeEstimation_bound 4 4 (by norm_num) C havg.le A ((0 : Fin 2), false)
    (norm_ket (0 : Fin 2)) (norm_ket (0 : Fin 2)) (by positivity) (by linarith [Real.pi_pos]) hA
  have hnum :
      4 * ((4 : ℕ) : ℝ) * 0.015 +
        (1 / 2 - ((4 : ℕ) : ℝ) * 0.015) * (1 / ((4 : ℕ) : ℝ) + 1 / (((4 : ℕ) : ℝ) - 1)) <
          0.497 := by
    push_cast
    linarith
  exact lt_of_le_of_lt hbound hnum

end Witnesses

end Papers.arxiv_2109_10215
