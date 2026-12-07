module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Q. Song, J. D. H. Smith, L. Luo, J.
   Wang, "Geometric pumping and dephasing at topological phase transition", arXiv:2107.05560,
   https://arxiv.org/abs/2107.05560, DOI: https://doi.org/10.1103/PhysRevB.105.035101. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2107_05560.PumpingAsymptotics
public import Papers.arxiv_2107_05560.StabilityDensityMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase-Space Geometry, Propagator Symmetries, Hausdorff Convergence, and Cardinality

This module formalizes 1D `Z₂` gap-closing and two-cycle return properties, time-reversal
invariance of the Schrödinger propagator, Liouville versus dissipative divergence, the binary
entropy ceiling, spin-rotation trajectory geometry, periodic cycle probabilities at stable points,
Euler-angle Haar density normalization, Hausdorff convergence of finite-degree Fibonacci root sets,
and 2D phase-space density and cardinality results in Lean under standard Lean axioms, following
Song, Smith, Luo, and Wang (`arXiv:2107.05560v3`).

## Main declarations

* **1D `Z₂` gap-closing and return**: `exists_magneticField1D_eq_zero_of_z2Index1D_ne`,
  `z2Index1D_flip_imp_exists_gap_zero`, `z2Index1D_const_of_one_lt_abs`, `evolOpMat_pi_mulVec_up`,
  `evolOpMat_pi_sq`, `evolOpMat_pi_two_cycles_return`,
  `normSq_evolOpMat_pow_one_zero_mem_of_theta_mem`, `pumpingRate_pi_theta_two_not_int`,
  `normSq_evolOpMat_pi_div_two_one_shot`.
* **Propagator symmetries and Appendix D witnesses**: `mem_SU2_of_unitary_of_timeReversalConj`,
  `schrodinger_propagator_unitary_and_timeReversal`, `evolOpMat_pow_zero_one_ne_source`,
  `not_isStablePointOfOrder_one_pi`.
* **Liouville divergence, entropy ceiling, trajectory geometry, periodicity, and Haar density**:
  `hamiltonian_divergence_eq_zero`, `damped_hamiltonian_divergence_eq_neg_one`,
  `binEntropy_pGeom_nonneg`, `binEntropy_pGeom_le_log_two`, `binEntropy_pGeom_pi`,
  `binEntropy_pGeom_eq_log_two_iff_of_mem_Icc`, `normSq_rotMat_mulVec_up_one`, `rotMat_blochZ_up`,
  `normSq_evolOpMat_pow_period_of_isStablePointOfOrder`,
  `normSq_evolOpMat_pow_mul_of_isStablePointOfOrder`, `continuous_pInf_right`,
  `haarDensity_source_neg_witness`, `eulerHaarDensity_nonneg`, `integral_eulerHaarDensity_eq_one`.
* **Hausdorff root convergence, 2D density, and cardinalities**: `fibRootsUpTo`,
  `finite_fibRootsUpTo`, `hausdorffDist_fibRootsUpTo_le`, `tendsto_hausdorffDist_fibRootsUpTo`,
  `dense_stable_phaseDomain2D`, `dense_unstable_phaseDomain2D`, `openRect_phaseDomain2D_robustness`,
  `cardinal_stableSlice_phi`, `cardinal_stableSlice_phi_eq_mk_rat`, `cardinal_unstableSlice_phi`,
  `cardinal_stableSet2D_inter_interior`, `cardinal_stableSet2D_inter_phaseDomain2D`,
  `cardinal_stableSet2D_inter_phaseDomain2D_ne_mk_rat`,
  `not_countable_stableSet2D_inter_phaseDomain2D`, `cardinal_unstableSet2D_inter_phaseDomain2D`,
  and `cardinal_cos_prod_stable_eq_mk_rat`.

## Source correspondence & errata

Corresponds to `Ad_Pump_8.tex` (`arXiv:2107.05560`), Section 2,
Table I, and Appendices A–D. Single-cycle 1D probabilities lie in `{0, 1}` while `p_2(π) = 1 / 2`
is non-integer (`pumpingRate_pi_theta_two_not_int`); `2 sin(2Θ)` changes sign on `[0, π]`
(`haarDensity_source_neg_witness`) whereas `(1 / (8 π^2)) sin Θ` is normalized; in Appendix C,
the planar stable set has continuum cardinality on both `(0, π) × (-π / 2, π / 2)` and
`phaseDomain2D` (`cardinal_stableSet2D_inter_phaseDomain2D_ne_mk_rat`) while the family of
rational-angle level-set values `cos(Θ / 2) cos Φ` has cardinality `#ℚ`
(`cardinal_cos_prod_stable_eq_mk_rat`); and in Appendix D, omitting `e^{-i Ω}` fails at
`(π / 2, π / 2, 0)` (`evolOpMat_pow_zero_one_ne_source`) while `Θ = π` is stable of order `2`
rather than `1` (`not_isStablePointOfOrder_one_pi`).
-/

public section

namespace Papers.arxiv_2107_05560

open Complex Filter Matrix MeasureTheory Set
open scoped Cardinal ComplexConjugate ENNReal Topology

/-! ### 1. 1D `Z₂` gap-closing, two-cycle return, and single-shot values -/

/-- Flipping `z2Index1D` between `t₁` and `t₂` forces `magneticField1D B0 a ω` to vanish on
`Set.uIcc t₁ t₂`. -/
theorem exists_magneticField1D_eq_zero_of_z2Index1D_ne {B0 a ω σz t₁ t₂ : ℝ}
    (hflip : z2Index1D (magneticField1D B0 a ω t₁ * σz) ≠
      z2Index1D (magneticField1D B0 a ω t₂ * σz)) :
    ∃ t ∈ Set.uIcc t₁ t₂, magneticField1D B0 a ω t = 0 := by
  set B₁ : ℝ := magneticField1D B0 a ω t₁; set B₂ : ℝ := magneticField1D B0 a ω t₂
  by_cases hB₁ : B₁ = 0; · exact ⟨t₁, Set.left_mem_uIcc, hB₁⟩
  by_cases hB₂ : B₂ = 0; · exact ⟨t₂, Set.right_mem_uIcc, hB₂⟩
  have hσ : σz ≠ 0 := fun h0 => hflip (by simp [h0])
  have hopp : B₁ * B₂ < 0 := by
    by_contra hge
    have hpos : 0 < B₁ * B₂ := lt_of_le_of_ne (not_lt.mp hge) (mul_ne_zero hB₁ hB₂).symm
    have hsame : 0 < (B₁ * σz) * (B₂ * σz) := by
      rw [show (B₁ * σz) * (B₂ * σz) = (B₁ * B₂) * σz ^ 2 by ring]
      exact mul_pos hpos (sq_pos_of_ne_zero hσ)
    rcases lt_or_gt_of_ne (mul_ne_zero hB₁ hσ) with h1neg | h1pos
    · exact hflip (by rw [z2Index1D_neg h1neg, z2Index1D_neg (by nlinarith)])
    · exact hflip (by rw [z2Index1D_pos h1pos, z2Index1D_pos (by nlinarith)])
  have hzero_mem : (0 : ℝ) ∈ Set.uIcc B₁ B₂ := by
    rw [Set.mem_uIcc]; rcases lt_or_gt_of_ne hB₁ with h1neg | h1pos
    · exact Or.inl ⟨h1neg.le, (by nlinarith : 0 < B₂).le⟩
    · exact Or.inr ⟨(by nlinarith : B₂ < 0).le, h1pos.le⟩
  exact intermediate_value_uIcc (continuous_magneticField1D B0 a ω).continuousOn hzero_mem

/-- Flipping `z2Index1D` between `t₁` and `t₂` forces the energy gap
`2 * μB * magneticField1D B0 a ω t` to close at some `t ∈ Set.uIcc t₁ t₂`. -/
theorem z2Index1D_flip_imp_exists_gap_zero (μB : ℝ) {B0 a ω σz t₁ t₂ : ℝ}
    (hflip : z2Index1D (magneticField1D B0 a ω t₁ * σz) ≠
      z2Index1D (magneticField1D B0 a ω t₂ * σz)) :
    ∃ t ∈ Set.uIcc t₁ t₂, 2 * μB * magneticField1D B0 a ω t = 0 := by
  obtain ⟨t, ht, hB0⟩ := exists_magneticField1D_eq_zero_of_z2Index1D_ne hflip
  exact ⟨t, ht, by rw [hB0, mul_zero]⟩

/-- When `1 < |a|`, `B0 ≠ 0`, and `σz ≠ 0`, the 1D magnetic field never vanishes and `z2Index1D`
stays constant in `{0, 1}` for all times `t`. -/
theorem z2Index1D_const_of_one_lt_abs {B0 a σz : ℝ} (ha : 1 < |a|) (hB : B0 ≠ 0)
    (hσ : σz ≠ 0) (ω t : ℝ) :
    magneticField1D B0 a ω t ≠ 0 ∧ z2Index1D (magneticField1D B0 a ω t * σz) ∈ ({0, 1} : Set ℝ) ∧
      z2Index1D (magneticField1D B0 a ω t * σz) = z2Index1D (magneticField1D B0 a ω 0 * σz) := by
  have hcos_t := abs_le.mp (Real.abs_cos_le_one (ω * t))
  have hprod_pos : 0 < (a + Real.cos (ω * t)) * (a + 1) := by
    rcases lt_abs.mp ha with ha1 | ha_neg1
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hBt_ne : magneticField1D B0 a ω t ≠ 0 := by
    rw [magneticField1D_def]
    exact mul_ne_zero hB fun h0 =>
      lt_irrefl (0 : ℝ) (by rw [h0, zero_mul] at hprod_pos; exact hprod_pos)
  have hsame : 0 < (magneticField1D B0 a ω t * σz) * (magneticField1D B0 a ω 0 * σz) := by
    rw [magneticField1D_def, magneticField1D_def, mul_zero, Real.cos_zero,
      show B0 * (a + Real.cos (ω * t)) * σz * (B0 * (a + 1) * σz) =
        ((a + Real.cos (ω * t)) * (a + 1)) * (B0 * σz) ^ 2 by ring]
    exact mul_pos hprod_pos (sq_pos_of_ne_zero (mul_ne_zero hB hσ))
  refine ⟨hBt_ne, z2Index1D_mem (mul_ne_zero hBt_ne hσ), ?_⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hBt_ne hσ) with hneg | hpos
  · rw [z2Index1D_neg hneg, z2Index1D_neg (by nlinarith)]
  · rw [z2Index1D_pos hpos, z2Index1D_pos (by nlinarith)]

/-- At `Θ = π`, one cycle flips `![1, 0]` into the excited state with phase `exp (i (Ω - Φ))`. -/
theorem evolOpMat_pi_mulVec_up (Ω Φ : ℝ) :
    (evolOpMat Real.pi Ω Φ).mulVec ![1, 0] = ![0, Complex.exp (Complex.I * (Ω - Φ))] := by
  rw [evolOpMat_apply]; ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- At `Θ = π`, the two-cycle evolution matrix equals `-1`. -/
theorem evolOpMat_pi_sq (Ω Φ : ℝ) : (evolOpMat Real.pi Ω Φ) ^ 2 = -1 := by
  rw [evolOpMat_sq, Real.cos_pi_div_two]; simp

/-- At `Θ = π`, two cycles return `![1, 0]` to itself up to phase `-1`. -/
theorem evolOpMat_pi_two_cycles_return (Ω Φ : ℝ) :
    ((evolOpMat Real.pi Ω Φ) ^ 2).mulVec ![1, 0] = (-1 : ℂ) • ![1, 0] := by
  rw [evolOpMat_pi_sq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- In 1D (`Θ ∈ {0, π}`), every single-cycle occupation probability lies in `{0, 1}`. -/
theorem normSq_evolOpMat_pow_one_zero_mem_of_theta_mem {Θ : ℝ}
    (hΘ : Θ ∈ ({0, Real.pi} : Set ℝ)) (Ω Φ : ℝ) (j : ℕ) :
    ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2 ∈ ({0, 1} : Set ℝ) := by
  rcases hΘ with rfl | rfl
  · rw [normSq_evolOpMat_pow_one_zero]; simp
  · rw [← Nat.div_add_mod j 2, pow_add, pow_mul, evolOpMat_pi_sq]
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h0 | h1
    · rw [h0, pow_zero, mul_one, ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), smul_pow]; simp
    · rw [h1, pow_one, ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), smul_pow, one_pow,
        smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul, evolOpMat_apply]
      have hexp : ‖Complex.exp (Complex.I * ((Ω : ℂ) - Φ))‖ = 1 := by
        rw [show Complex.I * ((Ω : ℂ) - Φ) = ((Ω - Φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      simp [Real.sin_pi_div_two, hexp]

/-- At `Θ = π`, `pumpingRate 2 Real.pi Ω Φ` is not an integer. -/
theorem pumpingRate_pi_theta_two_not_int (Ω Φ : ℝ) :
    ¬ ∃ k : ℤ, pumpingRate 2 Real.pi Ω Φ = (k : ℝ) := by
  rw [pumpingRate_pi_theta_two]; rintro ⟨k, hk⟩
  have hk_int : 2 * k = 1 :=
    Int.cast_injective (by push_cast; linarith : ((2 * k : ℤ) : ℝ) = ↑(1 : ℤ))
  omega

/-- At `Θ = π / 2`, a single loop excites `![1, 0]` with probability `1 / 2`. -/
theorem normSq_evolOpMat_pi_div_two_one_shot (Ω Φ : ℝ) :
    ‖(evolOpMat (Real.pi / 2) Ω Φ) 1 0‖ ^ 2 = 1 / 2 := by
  have h1 := normSq_evolOpMat_pow_one_zero (Real.pi / 2) Ω Φ 1
  rw [pow_one, Polynomial.fibonacciPoly_one, Polynomial.eval_one, norm_one, one_pow, one_mul,
    show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num)] at h1
  linarith

/-! ### 2. Propagator time-reversal invariance and Appendix D errata witnesses -/

private lemma hasDerivAt_matrix_iff {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' : Matrix (Fin 2) (Fin 2) ℂ} {τ : ℝ} :
    HasDerivAt A A' τ ↔ ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) τ := by
  change HasDerivAt (fun t (i : Fin 2) (j : Fin 2) => A t i j) (fun i j => A' i j) τ ↔ _
  simp only [hasDerivAt_pi]

private lemma hasDerivAt_matrix_mul {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℂ} {τ : ℝ}
    (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun t => A t * B t) (A' * B τ + A τ * B') τ := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢; intro i j
  have hfn : (fun t => (A t * B t) i j) = fun t => A t i 0 * B t 0 j + A t i 1 * B t 1 j := by
    ext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hval : (A' * B τ + A τ * B') i j =
      (A' i 0 * B τ 0 j + A τ i 0 * B' 0 j) + (A' i 1 * B τ 1 j + A τ i 1 * B' 1 j) := by
    simp [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hfn, hval]; exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

private lemma hasDerivAt_matrix_star {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U' : Matrix (Fin 2) (Fin 2) ℂ} {τ : ℝ} (hU : HasDerivAt U U' τ) :
    HasDerivAt (fun t => star (U t)) (star U') τ := by
  rw [hasDerivAt_matrix_iff] at hU ⊢; exact fun i j => (hU j i).star

private lemma hasDerivAt_timeReversalConj {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U' : Matrix (Fin 2) (Fin 2) ℂ} {τ : ℝ} (hU : HasDerivAt U U' τ) :
    HasDerivAt (fun t => timeReversalConj (U t)) (timeReversalConj U') τ := by
  rw [hasDerivAt_matrix_iff] at hU ⊢
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  have hf00 : (fun t => timeReversalConj (U t) 0 0) = fun t => star (U t 1 1) := by
    ext t; simp [timeReversalConj_apply]
  have hf01 : (fun t => timeReversalConj (U t) 0 1) = -fun t => star (U t 1 0) := by
    ext t; simp [timeReversalConj_apply]
  have hf10 : (fun t => timeReversalConj (U t) 1 0) = -fun t => star (U t 0 1) := by
    ext t; simp [timeReversalConj_apply]
  have hf11 : (fun t => timeReversalConj (U t) 1 1) = fun t => star (U t 0 0) := by
    ext t; simp [timeReversalConj_apply]
  have hv00 : timeReversalConj U' 0 0 = star (U' 1 1) := by simp [timeReversalConj_apply]
  have hv01 : timeReversalConj U' 0 1 = -star (U' 1 0) := by simp [timeReversalConj_apply]
  have hv10 : timeReversalConj U' 1 0 = -star (U' 0 1) := by simp [timeReversalConj_apply]
  have hv11 : timeReversalConj U' 1 1 = star (U' 0 0) := by simp [timeReversalConj_apply]
  exact ⟨⟨by rw [hf00, hv00]; exact (hU 1 1).star, by rw [hf01, hv01]; exact (hU 1 0).star.neg⟩,
    ⟨by rw [hf10, hv10]; exact (hU 0 1).star.neg, by rw [hf11, hv11]; exact (hU 0 0).star⟩⟩

private lemma matrix_const_of_hasDerivAt_zero {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : ∀ τ, HasDerivAt F 0 τ) (t : ℝ) : F t = F 0 := by
  ext i j; exact is_const_of_deriv_eq_zero
    (fun τ => ((hasDerivAt_matrix_iff.mp (hF τ)) i j).differentiableAt)
    (fun τ => ((hasDerivAt_matrix_iff.mp (hF τ)) i j).deriv) t 0

/-- Every `2 × 2` unitary matrix invariant under `timeReversalConj` belongs to `SU(2)`. -/
theorem mem_SU2_of_unitary_of_timeReversalConj {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hunit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (htr : timeReversalConj M = M) :
    M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hunit, ?_⟩
  have hmul : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp hunit
  have h00_unit : M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 0
  have h11 : M 1 1 = star (M 0 0) := by
    simpa [timeReversalConj_apply] using congrArg star (congrFun (congrFun htr 0) 0)
  have h10 : -star (M 0 1) = M 1 0 := by
    simpa [timeReversalConj_apply] using congrFun (congrFun htr 1) 0
  rw [Matrix.det_fin_two, h11, ← h10, mul_neg, sub_neg_eq_add]; exact h00_unit

/-- **Schrödinger propagator unitarity and time-reversal invariance**: if `U(0) = 1`, `H(τ)` is
Hermitian and odd under `timeReversalConj`, and `∂_τ U(τ) = -i H(τ) U(τ)`, then for all `t : ℝ`,
`U(t)` is unitary, satisfies `timeReversalConj (U t) = U t`, and lies in `SU(2)`. -/
theorem schrodinger_propagator_unitary_and_timeReversal {H U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU0 : U 0 = 1) (hHerm : ∀ τ, (H τ).IsHermitian) (hTR : ∀ τ, timeReversalConj (H τ) = -H τ)
    (hODE : ∀ τ, HasDerivAt U (-Complex.I • (H τ * U τ)) τ) (t : ℝ) :
    U t ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ timeReversalConj (U t) = U t ∧
      U t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hstar_deriv : ∀ τ, HasDerivAt (fun s => star (U s)) (Complex.I • (star (U τ) * H τ)) τ :=
    fun τ => by
      have hH_star : star (H τ) = H τ := (hHerm τ).eq
      have hval : star (-Complex.I • (H τ * U τ)) = Complex.I • (star (U τ) * H τ) := by
        rw [star_smul, star_mul, hH_star, RCLike.star_def, map_neg, Complex.conj_I, neg_neg]
      exact hval ▸ hasDerivAt_matrix_star (hODE τ)
  have hcancel : ∀ A B C : Matrix (Fin 2) (Fin 2) ℂ,
      (Complex.I • (A * B)) * C + A * (-Complex.I • (B * C)) = 0 := fun A B C => by
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_smul, add_neg_cancel]
  have hunit_all : ∀ s, U s ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun s => by
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    have hF : ∀ τ, HasDerivAt (fun r => star (U r) * U r) 0 τ := fun τ =>
      (hcancel (star (U τ)) (H τ) (U τ)) ▸ hasDerivAt_matrix_mul (hstar_deriv τ) (hODE τ)
    rw [matrix_const_of_hasDerivAt_zero hF s, hU0, star_one, one_mul]
  have htr_deriv : ∀ τ, HasDerivAt (fun s => timeReversalConj (U s))
      (-Complex.I • (H τ * timeReversalConj (U τ))) τ := fun τ => by
    have h1 : timeReversalConj (-Complex.I • (H τ * U τ)) =
        Complex.I • timeReversalConj (H τ * U τ) := by
      rw [timeReversalConj_apply, timeReversalConj_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [RCLike.star_def, Complex.conj_I]
    have hsmul : timeReversalConj (-Complex.I • (H τ * U τ)) =
        -Complex.I • (H τ * timeReversalConj (U τ)) := by
      rw [h1, timeReversalConj_mul, hTR τ, neg_mul, smul_neg, ← neg_smul]
    exact hsmul ▸ hasDerivAt_timeReversalConj (hODE τ)
  have hW_const : star (U t) * timeReversalConj (U t) = 1 := by
    have hW : ∀ τ, HasDerivAt (fun r => star (U r) * timeReversalConj (U r)) 0 τ := fun τ =>
      (hcancel (star (U τ)) (H τ) (timeReversalConj (U τ))) ▸
        hasDerivAt_matrix_mul (hstar_deriv τ) (htr_deriv τ)
    have htr1 : timeReversalConj 1 = 1 := by
      rw [timeReversalConj_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [matrix_const_of_hasDerivAt_zero hW t, hU0, star_one, htr1, one_mul]
  have htr_t : timeReversalConj (U t) = U t := by
    have hR : U t * star (U t) = 1 := Matrix.mem_unitaryGroup_iff.mp (hunit_all t)
    rw [← one_mul (timeReversalConj (U t)), ← hR, mul_assoc, hW_const, mul_one]
  exact ⟨hunit_all t, htr_t, mem_SU2_of_unitary_of_timeReversalConj (hunit_all t) htr_t⟩

/-- Intended-domain counterexample showing that omitting `exp (-i Ω)` from `((evolOpMat Θ Ω Φ) ^ n)`
disagrees at `(Θ, Ω, Φ) = (π / 2, π / 2, 0)` and `n = 1`. -/
theorem evolOpMat_pow_zero_one_ne_source :
    Real.pi / 2 ∈ Set.Icc 0 Real.pi ∧ Real.pi / 2 ∈ Set.Icc 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧
      ((evolOpMat (Real.pi / 2) (Real.pi / 2) 0) ^ (1 : ℕ)) 0 1 ≠
        Complex.I ^ (1 + 1) *
          (Polynomial.fibonacciPoly ℂ 1).eval (tildeLambda (Real.pi / 2) 0) *
          Complex.exp (Complex.I * (0 : ℝ)) * Real.sin ((Real.pi / 2) / 2) := by
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by positivity⟩, fun heq => ?_⟩
  rw [evolOpMat_pow_zero_one] at heq
  have hsin : (Real.sin ((Real.pi / 2) / 2) : ℂ) ≠ 0 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring]
    exact Complex.ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hexp : Complex.exp (-Complex.I * (((Real.pi / 2 : ℝ) : ℂ) - (0 : ℝ))) = -Complex.I := by
    rw [show -Complex.I * (((Real.pi / 2 : ℝ) : ℂ) - (0 : ℝ)) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hcancel := mul_right_cancel₀ hsin heq
  rw [hexp] at hcancel
  simp only [Polynomial.fibonacciPoly_one, Polynomial.eval_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] at hcancel
  have him := congrArg Complex.im hcancel; simp [pow_succ, Complex.I_mul_I] at him

/-- At `Θ = π`, `sin (π / 2) = 1 ≠ 0` and `(Θ, Ω, Φ)` is never stable of order `1`. -/
theorem not_isStablePointOfOrder_one_pi (Ω Φ : ℝ) :
    Real.sin (Real.pi / 2) ≠ 0 ∧ ¬ IsStablePointOfOrder 1 Real.pi Ω Φ := by
  refine ⟨by rw [Real.sin_pi_div_two]; exact one_ne_zero, ?_⟩
  rw [isStablePointOfOrder_iff]; rintro ⟨_, hF | hsin⟩
  · simp [Polynomial.fibonacciPoly_one] at hF
  · rw [Real.sin_pi_div_two] at hsin; exact one_ne_zero hsin

/-! ### 3. Liouville divergence, entropy ceiling, trajectory geometry, and Haar density -/

private lemma hasDerivAt_mixed_partials_of_contDiff {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ 2 H) (q₀ p₀ : ℝ) :
    HasDerivAt (fun q => deriv (fun p => H (q, p)) p₀)
        (fderiv ℝ (fderiv ℝ H) (q₀, p₀) (1, 0) (0, 1)) q₀ ∧
      HasDerivAt (fun p => deriv (fun q => H (q, p)) q₀)
        (fderiv ℝ (fderiv ℝ H) (q₀, p₀) (0, 1) (1, 0)) p₀ := by
  have hdiff : ∀ x, DifferentiableAt ℝ H x := fun x =>
    (((hH.of_le (by norm_num) : ContDiff ℝ 1 H).differentiable one_ne_zero)).differentiableAt
  have hp_in (q : ℝ) : HasDerivAt (fun p => (q, p)) (0, 1) p₀ :=
    HasDerivAt.prodMk (hasDerivAt_const p₀ q) (hasDerivAt_id' p₀)
  have hq_in (p : ℝ) : HasDerivAt (fun q => (q, p)) (1, 0) q₀ :=
    HasDerivAt.prodMk (hasDerivAt_id' q₀) (hasDerivAt_const q₀ p)
  have hp_eq : ∀ q, deriv (fun p => H (q, p)) p₀ = fderiv ℝ H (q, p₀) (0, 1) := fun q =>
    ((hdiff (q, p₀)).hasFDerivAt.comp_hasDerivAt p₀ (hp_in q)).deriv
  have hq_eq : ∀ p, deriv (fun q => H (q, p)) q₀ = fderiv ℝ H (q₀, p) (1, 0) := fun p =>
    ((hdiff (q₀, p)).hasFDerivAt.comp_hasDerivAt q₀ (hq_in p)).deriv
  have hf2 : DifferentiableAt ℝ (fderiv ℝ H) (q₀, p₀) :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hd1 := (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt q₀
    (hf2.hasFDerivAt.comp_hasDerivAt q₀ (hq_in p₀))
  have hd2 := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt p₀
    (hf2.hasFDerivAt.comp_hasDerivAt p₀ (hp_in q₀))
  simpa only [funext hp_eq, funext hq_eq] using ⟨hd1, hd2⟩

/-- **Liouville divergence vanishing**: for every `C²` classical Hamiltonian `H : ℝ × ℝ → ℝ`, the
phase-space divergence `∂_q (∂_p H) + ∂_p (-∂_q H)` vanishes identically. -/
theorem hamiltonian_divergence_eq_zero {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) (q₀ p₀ : ℝ) :
    deriv (fun q => deriv (fun p => H (q, p)) p₀) q₀ +
      deriv (fun p => -deriv (fun q => H (q, p)) q₀) p₀ = 0 := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_mixed_partials_of_contDiff hH q₀ p₀
  have hsymm : IsSymmSndFDerivAt ℝ H (q₀, p₀) :=
    hH.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd2_neg := (show HasDerivAt (fun p => -deriv (fun q => H (q, p)) q₀) _ p₀ from hd2.neg).deriv
  rw [hd1.deriv, hd2_neg, hsymm.eq (1, 0) (0, 1), add_neg_cancel]

/-- Adding linear momentum damping `-p` to Hamilton's momentum equation yields constant negative
phase-space divergence `-1 ≠ 0`. -/
theorem damped_hamiltonian_divergence_eq_neg_one {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    (q₀ p₀ : ℝ) :
    deriv (fun q => deriv (fun p => H (q, p)) p₀) q₀ +
        deriv (fun p => -deriv (fun q => H (q, p)) q₀ - p) p₀ = -1 ∧ (-1 : ℝ) ≠ 0 := by
  have hd2_neg : HasDerivAt (fun p => -deriv (fun q => H (q, p)) q₀) _ p₀ :=
    (hasDerivAt_mixed_partials_of_contDiff hH q₀ p₀).2.neg
  have hsub : HasDerivAt (fun p => -deriv (fun q => H (q, p)) q₀ - p) _ p₀ :=
    hd2_neg.sub (hasDerivAt_id' p₀)
  refine ⟨by rw [hsub.deriv, ← hd2_neg.deriv]; linarith [hamiltonian_divergence_eq_zero hH q₀ p₀],
    by norm_num⟩

/-- The two-level binary entropy `Real.binEntropy (pGeom Θ)` is nonnegative for all `Θ`. -/
theorem binEntropy_pGeom_nonneg (Θ : ℝ) : 0 ≤ Real.binEntropy (pGeom Θ) :=
  Real.binEntropy_nonneg (pGeom_nonneg Θ) ((pGeom_le_half Θ).trans (by norm_num))

/-- **Two-level entropy ceiling**: `Real.binEntropy (pGeom Θ) ≤ Real.log 2` for every `Θ : ℝ`. -/
theorem binEntropy_pGeom_le_log_two (Θ : ℝ) : Real.binEntropy (pGeom Θ) ≤ Real.log 2 :=
  Real.binEntropy_le_log_two

/-- At `Θ = π`, `pGeom π = 1 / 2` attains the maximum two-level entropy `Real.log 2`. -/
theorem binEntropy_pGeom_pi : Real.binEntropy (pGeom Real.pi) = Real.log 2 := by
  rw [pGeom_pi, one_div, Real.binEntropy_two_inv]

/-- On `Θ ∈ [0, π]`, `Real.binEntropy (pGeom Θ) = Real.log 2` holds if and only if `Θ = π`. -/
theorem binEntropy_pGeom_eq_log_two_iff_of_mem_Icc {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi) :
    Real.binEntropy (pGeom Θ) = Real.log 2 ↔ Θ = Real.pi := by
  rw [Real.binEntropy_eq_log_two, pGeom_eq_of_mem_Icc hΘ]
  refine ⟨fun h => ?_, fun h => by rw [h, Real.sin_pi_div_two]; norm_num⟩
  have hsin : Real.sin (Θ / 2) = 1 := by linarith
  by_contra hne
  have hlt : Θ < Real.pi := lt_of_le_of_ne hΘ.2 hne
  have hcos_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], by linarith⟩
  have hsq := Real.sin_sq_add_cos_sq (Θ / 2)
  rw [hsin] at hsq; nlinarith [sq_pos_of_pos hcos_pos]

/-- Excited-state projection probability of `![1, 0]` rotated by `rotMat α β η`. -/
theorem normSq_rotMat_mulVec_up_one (α β η : ℝ) :
    ‖((rotMat α β η).mulVec ![1, 0]) 1‖ ^ 2 = (Real.sin α * Real.sin (η / 2)) ^ 2 := by
  have hexp : ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I β
  have hsinη : Complex.sin ((η : ℂ) / 2) = (Real.sin (η / 2) : ℂ) := by
    rw [show (η : ℂ) / 2 = ((η / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
  rw [rotMat_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, hsinη, (Complex.ofReal_sin α).symm,
    norm_mul, norm_neg, Complex.norm_I, one_mul, hexp, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]; ring

/-- Bloch `z`-polarization of `![1, 0]` after rotation by `rotMat α β η`. -/
theorem rotMat_blochZ_up (α β η : ℝ) :
    ‖((rotMat α β η).mulVec ![1, 0]) 0‖ ^ 2 - ‖((rotMat α β η).mulVec ![1, 0]) 1‖ ^ 2 =
      1 - 2 * (Real.sin α * Real.sin (η / 2)) ^ 2 := by
  have hunit : star (rotMat α β η) * rotMat α β η = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup (rotMat_mem_SU2 α β η))
  have h00 := congrArg Complex.re (congrFun (congrFun hunit 0) 0)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
    Matrix.one_apply_eq, Complex.one_re] at h00
  have hn (z : ℂ) : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hn, hn, ← (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] :
      ((rotMat α β η).mulVec ![1, 0]) 0 = rotMat α β η 0 0),
    ← (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] :
      ((rotMat α β η).mulVec ![1, 0]) 1 = rotMat α β η 1 0)] at h00
  linarith [normSq_rotMat_mulVec_up_one α β η]

/-- At a stable point of order `N`, single-cycle pumping probabilities are `N`-periodic:
`‖(U ^ (m * N + l)) 1 0‖ ^ 2 = ‖(U ^ l) 1 0‖ ^ 2` for all `m, l : ℕ`. -/
theorem normSq_evolOpMat_pow_period_of_isStablePointOfOrder {N : ℕ} {Θ Ω Φ : ℝ}
    (h : IsStablePointOfOrder N Θ Ω Φ) (m l : ℕ) :
    ‖((evolOpMat Θ Ω Φ) ^ (m * N + l)) 1 0‖ ^ 2 = ‖((evolOpMat Θ Ω Φ) ^ l) 1 0‖ ^ 2 := by
  set D : Matrix (Fin 2) (Fin 2) ℂ := (evolOpMat Θ Ω Φ) ^ N
  have hD10 : D 1 0 = 0 := (((isStablePointOfOrder_def N Θ Ω Φ).mp h).2) (by decide)
  have hD_unit : star D * D = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup (Submonoid.pow_mem _ (evolOpMat_mem_SU2 Θ Ω Φ) N))
  have hD00_norm : ‖D 0 0‖ = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hD_unit 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hD10, map_zero, zero_mul,
      add_zero, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add, Matrix.one_apply_eq, Complex.one_re] at h00
    have hsq : ‖D 0 0‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply, h00]
    nlinarith [norm_nonneg (D 0 0)]
  have hDm : ∀ k : ℕ, (D ^ k) 0 0 = (D 0 0) ^ k ∧ (D ^ k) 1 0 = 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]; exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ih.1, hD10, pow_succ],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, ih.2, hD10]⟩
  rw [show m * N + l = l + N * m by ring, pow_add, pow_mul]
  change ‖((evolOpMat Θ Ω Φ) ^ l * D ^ m) 1 0‖ ^ 2 = ‖((evolOpMat Θ Ω Φ) ^ l) 1 0‖ ^ 2
  rw [Matrix.mul_apply, Fin.sum_univ_two, (hDm m).1, (hDm m).2, mul_zero, add_zero, norm_mul,
    norm_pow, hD00_norm, one_pow, mul_one]

/-- At a stable point of order `N`, every multiple cycle `m * N` returns the spin to the ground
state (`‖(U ^ (m * N)) 1 0‖ ^ 2 = 0`). -/
theorem normSq_evolOpMat_pow_mul_of_isStablePointOfOrder {N : ℕ} {Θ Ω Φ : ℝ}
    (h : IsStablePointOfOrder N Θ Ω Φ) (m : ℕ) :
    ‖((evolOpMat Θ Ω Φ) ^ (m * N)) 1 0‖ ^ 2 = 0 := by
  simpa using normSq_evolOpMat_pow_period_of_isStablePointOfOrder h m 0

/-- For every fixed `Θ ∈ (0, π)`, `pInf Θ` is continuous in `Φ` on all of `ℝ`. -/
theorem continuous_pInf_right {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) : Continuous (pInf Θ) := by
  have hsin_pos : 0 < Real.sin (Θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hΘ.1) (by linarith [hΘ.2, Real.pi_pos])
  have hden_ne : ∀ Φ : ℝ, 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 ≠ 0 := fun Φ =>
    (by nlinarith [Real.cos_sq_le_one Φ, Real.sin_sq_add_cos_sq (Θ / 2), sq_pos_of_pos hsin_pos,
      sq_nonneg (Real.cos (Θ / 2))] : 0 < 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2).ne'
  rw [funext (pInf_def Θ)]
  exact continuous_const.mul (continuous_const.div
    (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))) hden_ne)

/-- Witness showing that `2 * Real.sin (2 * Θ)` takes negative values on `[0, π]` and integrates to
`0` over `[0, π]`. -/
theorem haarDensity_source_neg_witness :
    3 * Real.pi / 4 ∈ Set.Icc 0 Real.pi ∧ 2 * Real.sin (2 * (3 * Real.pi / 4)) = -2 ∧
      ∫ Θ in (0 : ℝ)..Real.pi, 2 * Real.sin (2 * Θ) = 0 := by
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩,
    by rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]; ring, ?_⟩
  have hderiv : ∀ x ∈ Set.uIcc 0 Real.pi,
      HasDerivAt (fun Θ => -Real.cos (2 * Θ)) (2 * Real.sin (2 * x)) x := fun x _ =>
    (((hasDerivAt_id' x).const_mul (2 : ℝ)).cos.neg).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun Θ => 2 * Real.sin (2 * Θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun Θ => 2 * Real.sin (2 * Θ)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [Real.cos_two_pi]

/-- Nonnegativity of `(1 / (8 * π ^ 2)) * sin Θ` on `Θ ∈ [0, π]`. -/
theorem eulerHaarDensity_nonneg {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi) :
    0 ≤ (1 / (8 * Real.pi ^ 2)) * Real.sin Θ :=
  mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi hΘ.1 hΘ.2)

/-- Normalization of `(1 / (8 * π ^ 2)) * sin Θ` over `Θ ∈ [0, π]`, `Ω ∈ [0, 2π]`, `Φ ∈ [-π, π]`. -/
theorem integral_eulerHaarDensity_eq_one :
    (∫ Θ in (0 : ℝ)..Real.pi, ∫ _Ω in (0 : ℝ)..(2 * Real.pi),
      ∫ _Φ in (-Real.pi)..Real.pi, (1 / (8 * Real.pi ^ 2)) * Real.sin Θ) = 1 := by
  have hinner : ∀ Θ : ℝ, (∫ _Ω in (0 : ℝ)..(2 * Real.pi),
      ∫ _Φ in (-Real.pi)..Real.pi, (1 / (8 * Real.pi ^ 2)) * Real.sin Θ) =
      (1 / 2) * Real.sin Θ := fun Θ => by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    field_simp [Real.pi_ne_zero]; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]; norm_num

/-! ### 4. Hausdorff convergence of Fibonacci roots and 2D density / cardinality -/

/-- Complex roots of all nonzero Fibonacci polynomials of degree at most `n`. -/
def fibRootsUpTo (n : ℕ) : Set ℂ :=
  {z : ℂ | ∃ m ∈ Finset.Icc 1 (n + 1), (Polynomial.fibonacciPoly ℂ m).IsRoot z}

/-- Unfolding lemma for `fibRootsUpTo`. -/
theorem fibRootsUpTo_def (n : ℕ) : fibRootsUpTo n =
    {z : ℂ | ∃ m ∈ Finset.Icc 1 (n + 1), (Polynomial.fibonacciPoly ℂ m).IsRoot z} := by rfl

@[simp, grind =]
theorem mem_fibRootsUpTo_iff (n : ℕ) (z : ℂ) : z ∈ fibRootsUpTo n ↔
    ∃ m ∈ Finset.Icc 1 (n + 1), (Polynomial.fibonacciPoly ℂ m).IsRoot z := by rfl

/-- For every `n : ℕ`, `fibRootsUpTo n` is a finite subset of `ℂ`. -/
theorem finite_fibRootsUpTo (n : ℕ) : (fibRootsUpTo n).Finite := by
  have hsub : fibRootsUpTo n ⊆
      ⋃ m ∈ Finset.Icc 1 (n + 1), ((Polynomial.fibonacciPoly ℂ m).roots.toFinset : Set ℂ) := by
    intro z hz; obtain ⟨m, hm, hroot⟩ := (mem_fibRootsUpTo_iff n z).mp hz
    exact Set.mem_biUnion hm (by rwa [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.fibonacciPoly_ne_zero ℂ (Finset.mem_Icc.mp hm).1)])
  exact (Finset.finite_toSet _).biUnion'
    (fun m _ => (Polynomial.fibonacciPoly ℂ m).roots.toFinset.finite_toSet) |>.subset hsub

private lemma exists_Ico_div_approx {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ k ∈ Finset.Ico 1 (n + 1), |(k : ℝ) / ((n : ℝ) + 1) - t| ≤ 1 / ((n : ℝ) + 1) := by
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let j : ℕ := ⌊t * ((n : ℝ) + 1)⌋₊
  have hj_le_real : (j : ℝ) ≤ t * ((n : ℝ) + 1) := Nat.floor_le (mul_nonneg ht.1 hN_pos.le)
  have hj_lt_real : t * ((n : ℝ) + 1) < (j : ℝ) + 1 := Nat.lt_floor_add_one (t * ((n : ℝ) + 1))
  have hj_le : j ≤ n + 1 := by
    exact_mod_cast (show (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by
      push_cast; linarith [mul_le_of_le_one_left hN_pos.le ht.2])
  by_cases hj0 : j = 0
  · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    have ht_lt : t < 1 / ((n : ℝ) + 1) := (lt_div_iff₀ hN_pos).mpr (by simpa [hj0] using hj_lt_real)
    rw [Nat.cast_one, abs_of_nonneg (by linarith)]; linarith [ht.1]
  · by_cases hjN : j = n + 1
    · refine ⟨n, Finset.mem_Ico.mpr ⟨hn, by omega⟩, ?_⟩
      have hN_le : (n : ℝ) + 1 ≤ t * ((n : ℝ) + 1) := by
        simpa [hjN, Nat.cast_add, Nat.cast_one] using hj_le_real
      have ht1 : t = 1 :=
        le_antisymm ht.2 ((div_le_iff₀ hN_pos).mpr (by linarith) |>.trans_eq' (div_self hN_pos.ne'))
      rw [ht1, show (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) by field_simp; ring,
        abs_neg, abs_of_pos (by positivity)]
    · refine ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have hj_lo : (j : ℝ) / ((n : ℝ) + 1) ≤ t := (div_le_iff₀ hN_pos).mpr hj_le_real
      have hj_hi : t < ((j : ℝ) + 1) / ((n : ℝ) + 1) := (lt_div_iff₀ hN_pos).mpr hj_lt_real
      have hdiff : ((j : ℝ) + 1) / ((n : ℝ) + 1) - (j : ℝ) / ((n : ℝ) + 1) =
          1 / ((n : ℝ) + 1) := by ring
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- Quantitative Hausdorff distance bound: for every `n ≥ 1`, the Hausdorff distance between
`fibRootsUpTo n` and `2i[-1, 1]` is at most `2 * π / (n + 1)`. -/
theorem hausdorffDist_fibRootsUpTo_le {n : ℕ} (hn : 1 ≤ n) :
    Metric.hausdorffDist (fibRootsUpTo n)
      ((fun y : ℝ => 2 * Complex.I * (y : ℂ)) '' Set.Icc (-1) 1) ≤ 2 * Real.pi / ((n : ℝ) + 1) := by
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro z hz; obtain ⟨m, hm, hroot⟩ := (mem_fibRootsUpTo_iff n z).mp hz
    obtain ⟨y, hy, rfl⟩ := Polynomial.exists_mem_Icc_eq_two_mul_I_mul_of_isRoot_fibonacciPoly
      (Finset.mem_Icc.mp hm).1 hroot
    exact ⟨2 * Complex.I * (y : ℂ), ⟨y, hy, rfl⟩, by rw [dist_self]; positivity⟩
  · rintro _ ⟨y, hy, rfl⟩; set θ : ℝ := Real.arccos y
    obtain ⟨k, hk, happrox⟩ := exists_Ico_div_approx hn
      ⟨div_nonneg (Real.arccos_nonneg y) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi y)⟩
    let z : ℂ := 2 * Complex.I * (Real.cos (k * Real.pi / ((n : ℝ) + 1)) : ℂ)
    refine ⟨z, (mem_fibRootsUpTo_iff n z).mpr ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      (Polynomial.isRoot_fibonacciPoly_iff_Ico (by omega) z).mpr
        ⟨k, hk, by simp only [z, Nat.cast_add, Nat.cast_one]⟩⟩, ?_⟩
    have hdist : dist (2 * Complex.I * (y : ℂ)) z =
        2 * |Real.cos θ - Real.cos (k * Real.pi / ((n : ℝ) + 1))| := by
      rw [← Real.cos_arccos hy.1 hy.2, dist_eq_norm, show 2 * Complex.I * (Real.cos θ : ℂ) - z =
        (2 : ℂ) * Complex.I * ((Real.cos θ - Real.cos (k * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ) by
          dsimp [z]; push_cast; ring,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    calc
      dist (2 * Complex.I * (y : ℂ)) z ≤ 2 * |θ - k * Real.pi / ((n : ℝ) + 1)| :=
        hdist ▸ mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) two_pos.le
      _ = 2 * Real.pi * |(k : ℝ) / ((n : ℝ) + 1) - θ / Real.pi| := by
        rw [show θ - k * Real.pi / ((n : ℝ) + 1) =
          -(Real.pi * ((k : ℝ) / ((n : ℝ) + 1) - θ / Real.pi)) by
            field_simp [Real.pi_ne_zero]; ring,
          abs_neg, abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
      _ ≤ 2 * Real.pi * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left happrox (by positivity)
      _ = 2 * Real.pi / ((n : ℝ) + 1) := by ring

/-- **Hausdorff convergence of Fibonacci polynomial root sets**: as `n → ∞`, `fibRootsUpTo n`
converges to `2i[-1, 1]` in the Hausdorff metric on sets in `ℂ`. -/
theorem tendsto_hausdorffDist_fibRootsUpTo :
    Filter.Tendsto (fun n => Metric.hausdorffDist (fibRootsUpTo n)
      ((fun y : ℝ => 2 * Complex.I * (y : ℂ)) '' Set.Icc (-1) 1)) Filter.atTop (𝓝 0) := by
  have hupper : Filter.Tendsto (fun n : ℕ => 2 * Real.pi / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
    simpa [one_div, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * Real.pi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => Metric.hausdorffDist_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hausdorffDist_fibRootsUpTo_le hn

private lemma exists_interior_theta_near {Θ₀ ε : ℝ} (hΘ₀ : Θ₀ ∈ Set.Icc 0 Real.pi) (hε : 0 < ε) :
    ∃ Θ' ∈ Set.Ioo 0 Real.pi, |Θ' - Θ₀| < ε := by
  set δ : ℝ := min (1 / 2) (ε / (2 * Real.pi))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (2 * Real.pi) := min_le_right _ _
  refine ⟨(1 - δ) * Θ₀ + δ * (Real.pi / 2),
    ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - δ) hΘ₀.1, Real.pi_pos],
     by nlinarith [mul_le_mul_of_nonneg_left hΘ₀.2 (by linarith : 0 ≤ 1 - δ), Real.pi_pos]⟩, ?_⟩
  have habs : |Real.pi / 2 - Θ₀| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨by linarith [hΘ₀.2], by linarith [hΘ₀.1]⟩
  rw [show (1 - δ) * Θ₀ + δ * (Real.pi / 2) - Θ₀ = δ * (Real.pi / 2 - Θ₀) by ring, abs_mul,
    abs_of_pos hδ_pos]
  calc δ * |Real.pi / 2 - Θ₀| ≤ (ε / (2 * Real.pi)) * (Real.pi / 2) :=
        mul_le_mul hδ_le_eps habs (abs_nonneg _) (by positivity)
    _ = ε / 4 := by field_simp [Real.pi_ne_zero]; ring
    _ < ε := by linarith

private lemma dense_phaseDomain2D_of_slice {P : ℝ × ℝ → Prop}
    (hslice : ∀ {Θ : ℝ}, Θ ∈ Set.Ioo 0 Real.pi → Set.Icc (-Real.pi / 2) (Real.pi / 2) ⊆
      closure {Φ : ℝ | Φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧ P (Θ, Φ)}) :
    Dense {p : phaseDomain2D | P (p : ℝ × ℝ)} := by
  rw [Metric.dense_iff]; rintro ⟨⟨Θ₀, Φ₀⟩, hp₀⟩ ε hε; rw [phaseDomain2D_def] at hp₀
  obtain ⟨Θ', hΘ', hΘ_dist⟩ := exists_interior_theta_near hp₀.1 (half_pos hε)
  obtain ⟨Φ', ⟨hΦ'_Icc, hP⟩, hΦ_dist⟩ :=
    Metric.mem_closure_iff.mp (hslice hΘ' hp₀.2) (ε / 2) (half_pos hε)
  refine ⟨⟨(Θ', Φ'), by rw [phaseDomain2D_def]; exact ⟨⟨hΘ'.1.le, hΘ'.2.le⟩, hΦ'_Icc⟩⟩, ?_, hP⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
  exact max_lt (by rw [Real.dist_eq]; linarith) (by rw [dist_comm]; linarith)

/-- The stable points form a dense subset of the 2D phase space `phaseDomain2D`. -/
theorem dense_stable_phaseDomain2D : Dense {p : phaseDomain2D | (p : ℝ × ℝ) ∈ stableSet2D} :=
  dense_phaseDomain2D_of_slice fun hΘ => Icc_subset_closure_stableSlice_phi hΘ

/-- The unstable points form a dense subset of the 2D phase space `phaseDomain2D`. -/
theorem dense_unstable_phaseDomain2D : Dense {p : phaseDomain2D | (p : ℝ × ℝ) ∈ unstableSet2D} :=
  dense_phaseDomain2D_of_slice fun hΘ => Icc_subset_closure_unstableSlice_phi hΘ

/-- **2D open-rectangle pumping robustness**: every nonempty open rectangle
`R = Set.Ioo Θ₁ Θ₂ ×ˢ Set.Ioo Φ₁ Φ₂ ⊆ phaseDomain2D` contains both stable and unstable points,
has `phaseMeasure2D`-null intersection with `stableSet2D`, and concentrates its entire positive
`phaseMeasure2D` mass on `unstableSet2D`. -/
theorem openRect_phaseDomain2D_robustness {Θ₁ Θ₂ Φ₁ Φ₂ : ℝ} (hΘ : Θ₁ < Θ₂) (hΦ : Φ₁ < Φ₂)
    (hsub : Set.Ioo Θ₁ Θ₂ ×ˢ Set.Ioo Φ₁ Φ₂ ⊆ phaseDomain2D) :
    let R : Set (ℝ × ℝ) := Set.Ioo Θ₁ Θ₂ ×ˢ Set.Ioo Φ₁ Φ₂
    (R ∩ stableSet2D).Nonempty ∧ (R ∩ unstableSet2D).Nonempty ∧
      phaseMeasure2D (R ∩ stableSet2D) = 0 ∧
      phaseMeasure2D (R ∩ unstableSet2D) = phaseMeasure2D R ∧ 0 < phaseMeasure2D R := by
  intro R; set Θm : ℝ := (Θ₁ + Θ₂) / 2; set Φm : ℝ := (Φ₁ + Φ₂) / 2
  have hΘm_mem : Θm ∈ Set.Ioo Θ₁ Θ₂ := ⟨by dsimp [Θm]; linarith, by dsimp [Θm]; linarith⟩
  have hΦm_mem : Φm ∈ Set.Ioo Φ₁ Φ₂ := ⟨by dsimp [Φm]; linarith, by dsimp [Φm]; linarith⟩
  have hlo := hsub (show ((Θ₁ + Θm) / 2, Φm) ∈ R from
    ⟨⟨by linarith [hΘm_mem.1], by linarith [hΘm_mem.1, hΘm_mem.2]⟩, hΦm_mem⟩)
  have hhi := hsub (show ((Θm + Θ₂) / 2, Φm) ∈ R from
    ⟨⟨by linarith [hΘm_mem.1, hΘm_mem.2], by linarith [hΘm_mem.2]⟩, hΦm_mem⟩)
  rw [phaseDomain2D_def] at hlo hhi
  have hΘm_Ioo : Θm ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_lt hlo.1.1 (by linarith [hΘm_mem.1]),
      lt_of_lt_of_le (by linarith [hΘm_mem.2]) hhi.1.2⟩
  obtain ⟨Φs, ⟨_, hst⟩, hds⟩ := Metric.mem_closure_iff.mp
    (Icc_subset_closure_stableSlice_phi hΘm_Ioo hlo.2) ((Φ₂ - Φ₁) / 2) (by linarith)
  obtain ⟨Φu, ⟨_, hust⟩, hdu⟩ := Metric.mem_closure_iff.mp
    (Icc_subset_closure_unstableSlice_phi hΘm_Ioo hlo.2) ((Φ₂ - Φ₁) / 2) (by linarith)
  rw [Real.dist_eq, abs_lt] at hds hdu
  have hΦs_mem : Φs ∈ Set.Ioo Φ₁ Φ₂ :=
    ⟨by dsimp [Φm] at hds; linarith, by dsimp [Φm] at hds; linarith⟩
  have hΦu_mem : Φu ∈ Set.Ioo Φ₁ Φ₂ :=
    ⟨by dsimp [Φm] at hdu; linarith, by dsimp [Φm] at hdu; linarith⟩
  have hnull : phaseMeasure2D (R ∩ stableSet2D) = 0 :=
    measure_mono_null Set.inter_subset_right phaseMeasure2D_stableSet2D
  have hR_meas : MeasurableSet R := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hcompl : phaseMeasure2D (R ∩ unstableSet2D) = phaseMeasure2D R := by
    have hunion : R = (R ∩ unstableSet2D) ∪ (R ∩ stableSet2D) := by
      ext p; simp [unstableSet2D_eq_compl]; tauto
    have hdisj : Disjoint (R ∩ unstableSet2D) (R ∩ stableSet2D) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (by rw [unstableSet2D_eq_compl]; exact disjoint_compl_left)
    nth_rw 2 [hunion]
    rw [measure_union hdisj (hR_meas.inter measurableSet_stableSet2D), hnull, add_zero]
  have hpos : 0 < phaseMeasure2D R := by
    rw [phaseMeasure2D_def, smul_apply, smul_eq_mul, Measure.restrict_apply hR_meas,
      Set.inter_eq_self_of_subset_left hsub, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top).ne'
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hΘ)).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hΦ)).ne').ne'
  exact ⟨⟨(Θm, Φs), ⟨hΘm_mem, hΦs_mem⟩, hst⟩, ⟨(Θm, Φu), ⟨hΘm_mem, hΦu_mem⟩, hust⟩,
    hnull, hcompl, hpos⟩

private lemma infinite_of_dense_Icc {a b : ℝ} (hab : a < b)
    {D : Set (Set.Icc a b)} (hD : Dense D) : D.Infinite := by
  intro hfin
  have huniv : D = Set.univ := by rw [← hfin.isClosed.closure_eq, hD.closure_eq]
  have himg : Subtype.val '' D = Set.Icc a b := by rw [huniv, Subtype.coe_image_univ]
  exact (Cardinal.Real.Icc_countable_iff.not.mpr (not_le_of_gt hab))
    ((himg ▸ hfin.image Subtype.val : (Set.Icc a b).Finite).countable)

/-- For every `Θ ∈ (0, π)`, the stable `Φ`-slice in `[-π / 2, π / 2]` has cardinality `ℵ₀`. -/
theorem cardinal_stableSlice_phi {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    Cardinal.mk {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsStablePoint Θ Φ} =
      Cardinal.aleph0 := by
  let S : Set (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsStablePoint Θ Φ}
  have hcnt : S.Countable := by
    refine ((countable_stableSlice_phi hΘ).preimage Subtype.val_injective).mono ?_
    exact fun x (hx : IsStablePoint Θ x.1) => ⟨x.2, hx⟩
  exact le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hcnt)
    (Cardinal.aleph0_le_mk_set.mpr
      (infinite_of_dense_Icc (by linarith [Real.pi_pos]) (dense_stableSlice_phi hΘ)))

/-- For every `Θ ∈ (0, π)`, the stable `Φ`-slice in `[-π / 2, π / 2]` has cardinality `#ℚ`. -/
theorem cardinal_stableSlice_phi_eq_mk_rat {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    Cardinal.mk {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsStablePoint Θ Φ} =
      Cardinal.mk ℚ := by
  rw [cardinal_stableSlice_phi hΘ, Cardinal.mkRat]

/-- For every `Θ ∈ (0, π)`, the unstable `Φ`-slice in `[-π / 2, π / 2]` has cardinality `𝔠`. -/
theorem cardinal_unstableSlice_phi {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    Cardinal.mk {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsUnstablePoint Θ Φ} =
      Cardinal.continuum := by
  let S : Set (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsStablePoint Θ Φ}
  let U : Set (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsUnstablePoint Θ Φ}
  have hcompl : U = Sᶜ := by ext Φ; simp [S, U, isUnstablePoint_def]
  have hsum : Cardinal.mk S + Cardinal.mk U = Cardinal.continuum := by
    rw [hcompl, Cardinal.mk_sum_compl, Cardinal.mk_Icc_real (by linarith [Real.pi_pos])]
  have hU_inf : Cardinal.aleph0 ≤ Cardinal.mk U := Cardinal.aleph0_le_mk_set.mpr
    (infinite_of_dense_Icc (by linarith [Real.pi_pos]) (dense_unstableSlice_phi hΘ))
  rw [cardinal_stableSlice_phi hΘ] at hsum
  exact hsum ▸ (Cardinal.add_eq_right hU_inf hU_inf).symm

/-- On the open interior `(0, π) × (-π / 2, π / 2)` of the 2D phase space, the stable set `A`
already has continuum cardinality `𝔠` (via the continuous order-3 stable curve
`Θ ∈ (0, 2π / 3) ↦ (Θ, arccos (1 / (2 cos (Θ / 2))))`). -/
theorem cardinal_stableSet2D_inter_interior :
    Cardinal.mk
        ↥(stableSet2D ∩ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo (-Real.pi / 2) (Real.pi / 2))) =
      Cardinal.continuum := by
  let U : Set (ℝ × ℝ) :=
    stableSet2D ∩ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
  have hU_le : Cardinal.mk ↥U ≤ Cardinal.continuum := by
    calc
      Cardinal.mk ↥U ≤ Cardinal.mk (ℝ × ℝ) := Cardinal.mk_le_of_injective Subtype.val_injective
      _ = Cardinal.continuum := by
        rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_id,
          Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  let f : Set.Ioo (0 : ℝ) (2 * Real.pi / 3) → ↥U := fun ⟨Θ, hΘ⟩ =>
    ⟨(Θ, Real.arccos (1 / (2 * Real.cos (Θ / 2)))), by
      have hΘ_half_pos : 0 < Θ / 2 := by linarith [hΘ.1]
      have hΘ_half_lt : Θ / 2 < Real.pi / 3 := by linarith [hΘ.2]
      have hcos_gt_half : (1 / 2 : ℝ) < Real.cos (Θ / 2) := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi hΘ_half_pos.le
          (by linarith [Real.pi_pos]) hΘ_half_lt
      have hcos_lt_one : Real.cos (Θ / 2) < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          (by linarith [hΘ_half_lt, Real.pi_pos]) hΘ_half_pos
      have harg_pos : 0 < 1 / (2 * Real.cos (Θ / 2)) := by positivity
      have harg_lt_one : 1 / (2 * Real.cos (Θ / 2)) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      set Φ : ℝ := Real.arccos (1 / (2 * Real.cos (Θ / 2)))
      have hΦ_Ioo : Φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
        ⟨lt_trans (by linarith [Real.pi_pos]) (Real.arccos_pos.mpr harg_lt_one),
          Real.arccos_lt_pi_div_two.mpr harg_pos⟩
      have hcos_prod : Real.cos (Θ / 2) * Real.cos Φ = 1 / 2 := by
        rw [Real.cos_arccos (by linarith) harg_lt_one.le]
        field_simp [show Real.cos (Θ / 2) ≠ 0 by linarith]
      have hst : IsStablePoint Θ Φ := by
        refine (isStablePoint_iff Θ Φ).mpr (Or.inl ⟨3, by decide, ?_⟩)
        rw [Polynomial.isRoot_fibonacciPoly_iff_Ico (by decide : 1 ≤ 3)]
        refine ⟨2, Finset.mem_Ico.mpr ⟨by decide, by decide⟩, ?_⟩
        rw [tildeLambda_eq_two_mul_I_mul, hcos_prod]
        have hcos_two_third : Real.cos (((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ)) = -(1 / 2) := by
          rw [show (((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ)) = Real.pi - Real.pi / 3 by norm_num; ring,
            Real.cos_pi_sub, Real.cos_pi_div_three]
        rw [hcos_two_third]
      exact ⟨(mem_stableSet2D_iff _).mpr hst,
        ⟨⟨hΘ.1, lt_trans hΘ.2 (by linarith [Real.pi_pos])⟩, hΦ_Ioo⟩⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨Θ₁, h₁⟩ ⟨Θ₂, h₂⟩ hEq
    exact Subtype.ext (congrArg (fun x : ↥U => x.1.1) hEq)
  have hU_ge : Cardinal.continuum ≤ Cardinal.mk ↥U := by
    rw [← Cardinal.mk_Ioo_real (show (0 : ℝ) < 2 * Real.pi / 3 by positivity)]
    exact Cardinal.mk_le_of_injective hf_inj
  exact le_antisymm hU_le hU_ge

/-- On `phaseDomain2D = [0, π] × [-π / 2, π / 2]`, the planar stable set `A` has continuum
cardinality `𝔠` (even apart from boundary segments `Θ = 0, π` and `Φ = ±π / 2`). -/
theorem cardinal_stableSet2D_inter_phaseDomain2D :
    Cardinal.mk ↥(stableSet2D ∩ phaseDomain2D) = Cardinal.continuum := by
  have hsub1 :
      stableSet2D ∩ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ⊆
        stableSet2D ∩ phaseDomain2D :=
    Set.inter_subset_inter_right _ (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hge : Cardinal.continuum ≤ Cardinal.mk ↥(stableSet2D ∩ phaseDomain2D) := by
    rw [← cardinal_stableSet2D_inter_interior]
    exact Cardinal.mk_le_mk_of_subset hsub1
  have hle : Cardinal.mk ↥(stableSet2D ∩ phaseDomain2D) ≤ Cardinal.continuum := by
    calc
      Cardinal.mk ↥(stableSet2D ∩ phaseDomain2D) ≤ Cardinal.mk (ℝ × ℝ) :=
        Cardinal.mk_le_of_injective Subtype.val_injective
      _ = Cardinal.continuum := by
        rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_id,
          Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  exact le_antisymm hle hge

/-- Counterexample refuting the remark that the planar 2D stable set `A ⊆ [0, π] × [-π / 2, π / 2]`
has the same cardinality as `ℚ` (`Ad_Pump_8.tex`, lines 312, 449, 526): its cardinality is `𝔠 ≠ #ℚ`.
-/
theorem cardinal_stableSet2D_inter_phaseDomain2D_ne_mk_rat :
    Cardinal.mk ↥(stableSet2D ∩ phaseDomain2D) ≠ Cardinal.mk ℚ := by
  rw [cardinal_stableSet2D_inter_phaseDomain2D, Cardinal.mkRat]
  exact Cardinal.aleph0_lt_continuum.ne'

/-- The planar 2D stable set `A ∩ phaseDomain2D` is uncountable. -/
theorem not_countable_stableSet2D_inter_phaseDomain2D :
    ¬ (stableSet2D ∩ phaseDomain2D).Countable := by
  intro hcnt
  have hle : Cardinal.mk ↥(stableSet2D ∩ phaseDomain2D) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [cardinal_stableSet2D_inter_phaseDomain2D] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-- On `phaseDomain2D = [0, π] × [-π / 2, π / 2]`, the planar unstable set `Ā` has continuum
cardinality `𝔠`. -/
theorem cardinal_unstableSet2D_inter_phaseDomain2D :
    Cardinal.mk ↥(unstableSet2D ∩ phaseDomain2D) = Cardinal.continuum := by
  let S : Set (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsUnstablePoint (Real.pi / 2) Φ}
  let g : S → ↥(unstableSet2D ∩ phaseDomain2D) := fun ⟨Φ, hΦ⟩ =>
    ⟨(Real.pi / 2, Φ.1), ⟨(mem_unstableSet2D_iff _).mpr hΦ,
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Φ.2⟩⟩⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨Φ₁, h₁⟩ ⟨Φ₂, h₂⟩ hEq
    exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥(unstableSet2D ∩ phaseDomain2D) => x.1.2)
      hEq))
  have hge : Cardinal.continuum ≤ Cardinal.mk ↥(unstableSet2D ∩ phaseDomain2D) := by
    rw [← cardinal_unstableSlice_phi (⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩ : Real.pi / 2 ∈ Set.Ioo 0 Real.pi)]
    exact Cardinal.mk_le_of_injective hg_inj
  have hle : Cardinal.mk ↥(unstableSet2D ∩ phaseDomain2D) ≤ Cardinal.continuum := by
    calc
      Cardinal.mk ↥(unstableSet2D ∩ phaseDomain2D) ≤ Cardinal.mk (ℝ × ℝ) :=
        Cardinal.mk_le_of_injective Subtype.val_injective
      _ = Cardinal.continuum := by
        rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_id,
          Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  exact le_antisymm hle hge

/-- Repaired exact `#ℚ` cardinality (`= ℵ₀`) for the **family of rational-angle level-set curves**
`c = cos(Θ / 2) cos Φ` indexed by interior stable points `(Θ, Φ) ∈ phaseDomain2D` with
`Θ ∈ (0, π)`. -/
theorem cardinal_cos_prod_stable_eq_mk_rat :
    Cardinal.mk
        ((fun p : ℝ × ℝ => Real.cos (p.1 / 2) * Real.cos p.2) ''
          {p : ℝ × ℝ | p ∈ phaseDomain2D ∧ p.1 ∈ Set.Ioo 0 Real.pi ∧ IsStablePoint p.1 p.2}) =
      Cardinal.mk ℚ := by
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ phaseDomain2D ∧ p.1 ∈ Set.Ioo 0 Real.pi ∧ IsStablePoint p.1 p.2}
  let V : Set ℝ := (fun p : ℝ × ℝ => Real.cos (p.1 / 2) * Real.cos p.2) '' S
  have hV_cnt : V.Countable := countable_cos_prod_stable.mono (by
    rintro c ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp.2.1, hp.2.2⟩, rfl⟩)
  have hΘ_half : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let A : Set ℝ :=
    {Φ : ℝ | Φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧ IsStablePoint (Real.pi / 2) Φ}
  let f : A → ℝ := fun ⟨Φ, _⟩ => Real.cos ((Real.pi / 2) / 2) * Real.cos Φ
  have hA_inf : Infinite A := by
    have hmk : Cardinal.mk ↥A = Cardinal.aleph0 := by
      let B : Set (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
        {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsStablePoint (Real.pi / 2) Φ}
      let e : B ≃ A :=
        { toFun := fun ⟨⟨Φ, hIcc⟩, hst⟩ => ⟨Φ, ⟨hIcc, hst⟩⟩
          invFun := fun ⟨Φ, ⟨hIcc, hst⟩⟩ => ⟨⟨Φ, hIcc⟩, hst⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [← Cardinal.mk_congr e]
      exact cardinal_stableSlice_phi hΘ_half
    exact Cardinal.infinite_iff.mpr (by rw [hmk])
  have hf_two_to_one : ∀ y : ℝ, (f ⁻¹' {y}).Finite := by
    intro y
    have hcos_ne : Real.cos ((Real.pi / 2) / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have hsub : (f ⁻¹' {y}) ⊆
        {a : A | a.1 = Real.arccos (y / Real.cos ((Real.pi / 2) / 2)) ∨
          a.1 = -Real.arccos (y / Real.cos ((Real.pi / 2) / 2))} := by
      intro ⟨Φ, hΦ_Icc, hΦ_st⟩ hfy
      have hfy' : Real.cos ((Real.pi / 2) / 2) * Real.cos Φ = y := hfy
      have hcosΦ : Real.cos Φ = y / Real.cos ((Real.pi / 2) / 2) :=
        (eq_div_iff_mul_eq hcos_ne).mpr (by linarith)
      have harc : Real.arccos (Real.cos Φ) = Real.arccos (y / Real.cos ((Real.pi / 2) / 2)) :=
        congrArg Real.arccos hcosΦ
      by_cases hnonneg : 0 ≤ Φ
      · left
        have harc_eq : Real.arccos (Real.cos Φ) = Φ :=
          Real.arccos_cos hnonneg (by linarith [hΦ_Icc.2, Real.pi_pos])
        exact harc_eq.symm.trans harc
      · right
        have hneg_nonneg : 0 ≤ -Φ := by linarith
        have hneg_le : -Φ ≤ Real.pi := by linarith [hΦ_Icc.1, Real.pi_pos]
        have harc_eq : Real.arccos (Real.cos (-Φ)) = -Φ := Real.arccos_cos hneg_nonneg hneg_le
        rw [Real.cos_neg, harc] at harc_eq
        linarith
    refine Set.Finite.subset ?_ hsub
    change ((Subtype.val : A → ℝ) ⁻¹'
      ({Real.arccos (y / Real.cos ((Real.pi / 2) / 2))} ∪
        {-Real.arccos (y / Real.cos ((Real.pi / 2) / 2))})).Finite
    exact ((Set.finite_singleton _).union (Set.finite_singleton _)).preimage
      Subtype.val_injective.injOn
  have hrange_inf : (Set.range f).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hA_fin : (⋃ y ∈ Set.range f, f ⁻¹' {y}).Finite :=
      hfin.biUnion fun y _ => hf_two_to_one y
    have hEq_univ : (⋃ y ∈ Set.range f, f ⁻¹' {y}) = Set.univ := by
      ext a
      exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion₂.mpr ⟨f a, ⟨a, rfl⟩, rfl⟩⟩
    rw [hEq_univ] at hA_fin
    have : Finite A := Set.finite_univ_iff.mp hA_fin
    exact not_finite A
  have hrange_sub : Set.range f ⊆ V := by
    rintro y ⟨⟨Φ, hΦ_Icc, hΦ_st⟩, rfl⟩
    exact ⟨(Real.pi / 2, Φ), ⟨⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      hΦ_Icc⟩, hΘ_half, hΦ_st⟩, rfl⟩
  have hV_inf : V.Infinite := hrange_inf.mono hrange_sub
  rw [Cardinal.mkRat]
  exact le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hV_cnt)
    (Cardinal.aleph0_le_mk_set.mpr hV_inf)

end Papers.arxiv_2107_05560
