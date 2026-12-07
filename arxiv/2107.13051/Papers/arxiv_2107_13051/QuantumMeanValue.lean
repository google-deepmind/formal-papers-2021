module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Engelthaler, Isaac Hellerman, Tori
   Hudgins, "A combinatorial approach to counting primitive periodic and primitive pseudo orbits
   on circulant graphs", arXiv:2107.13051, https://arxiv.org/abs/2107.13051. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Quantum Circulant Graph Mean-Value, Scattering, and Minor-Determinant Lemmas

This module provides the matrix-analytic and time-average building blocks for Section 5
(`Quantum Circulant Graphs`) of Engelthaler, Hellerman, and Hudgins (`arXiv:2107.13051v2`):

1. **2×2 Discrete Fourier Transform vertex scattering matrix (`dft2`)**: defines the unitary
   `2 × 2` DFT matrix `dft2` (`\eqref{eq:DFTmatrix}`), proving `dft2ᴴ = dft2`,
   `dft2 * dft2ᴴ = 1`, `dft2ᴴ * dft2 = 1`, `dft2 ∈ Matrix.unitaryGroup (Fin 2) ℂ`,
   `dft2.det = -1`, and unit-modulus determinant under row/column permutations
   (`norm_det_submatrix_dft2`).
2. **Ergodic / Kronecker time-average for finite exponential sums**: proves that for any real
   frequency `ω`, the time average `(1 / T) * ∫ t in 0..T, exp (I * ω * t)` converges to `1`
   when `ω = 0` and to `0` when `ω ≠ 0`, and deduces that for pairwise distinct real frequencies
   `ω : ι → ℝ` on a `Finset ι`, the mean-square time average of
   `∑ j ∈ s, c j * exp (I * ω j * t)` converges to `∑ j ∈ s, ‖c j‖ ^ 2`.
3. **Minor determinant lemma for 4-regular DFT bond scattering matrices**: given a finite bond set
   `J` with origin/terminus maps `o, t : J → V` and a scattering matrix `S : Matrix J J ℂ`
   supported on transitions `t b = o b'`, proves `S.det = 0` whenever some vertex has unequal
   in-degree and out-degree in the subconfiguration, and proves
   `‖S.det‖ ^ 2 = (1 / 2) ^ (Fintype.card J - 2 * N)` when degrees are balanced, bounded by `2`,
   degree-1 transitions have amplitude `1 / √2`, and degree-2 blocks have unit-modulus determinant,
   where `N = (Finset.univ.filter fun v : V ↦ (Finset.univ.filter fun b ↦ o b = v).card = 2).card`
   counts 2-encounters.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.dft2`: the `2 × 2` DFT vertex scattering matrix.
- `Papers.arxiv_2107_13051.dft2_conjTranspose`,
  `Papers.arxiv_2107_13051.dft2_mul_conjTranspose`,
  `Papers.arxiv_2107_13051.dft2_conjTranspose_mul`,
  `Papers.arxiv_2107_13051.dft2_mem_unitaryGroup`,
  `Papers.arxiv_2107_13051.det_dft2`,
  `Papers.arxiv_2107_13051.norm_det_submatrix_dft2`: symmetry, unitarity, and determinant of
  `dft2`.
- `Papers.arxiv_2107_13051.tendsto_timeAvg_exp_zero`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_exp_of_ne_zero`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_exp`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_sum_exp_sq`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_sum_exp_sq_real`:
  time-average orthogonality for finite exponential sums with distinct frequencies.
- `Papers.arxiv_2107_13051.det_eq_zero_of_outCount_ne_inCount`,
  `Papers.arxiv_2107_13051.norm_det_sq_of_fourRegular_scattering`:
  determinant vanishing and minor-norm evaluation for 4-regular DFT bond scattering submatrices.

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 5, `\eqref{eq:DFTmatrix}`):
  `dft2`, `dft2_mul_conjTranspose`, `dft2_mem_unitaryGroup`, `det_dft2`.
- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 5, `\eqref{eq:varianceeq}`
  background): `tendsto_timeAvg_norm_sum_exp_sq`, `tendsto_timeAvg_norm_sum_exp_sq_real`,
  `det_eq_zero_of_outCount_ne_inCount`, `norm_det_sq_of_fourRegular_scattering`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

open Complex Filter Matrix MeasureTheory Topology
open scoped Matrix

/-! ### 1. The 2×2 Discrete Fourier Transform Vertex Scattering Matrix -/

/-- The `2 × 2` Discrete Fourier Transform (DFT) vertex scattering matrix
`(1 / √2) * [[1, 1], [1, -1]]` used at each vertex of a 4-regular directed quantum graph. -/
noncomputable def dft2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℂ)) • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

@[simp, grind =]
theorem dft2_apply (i j : Fin 2) :
    dft2 i j = ((1 / Real.sqrt 2 : ℂ)) * (if i = 1 ∧ j = 1 then -1 else 1) := by rfl

private lemma sqrt_two_sq_complex : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma inv_sqrt_two_mul_self_complex :
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
  calc
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))
        = 1 / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
    _ = 1 / 2 := by rw [sqrt_two_sq_complex]

private lemma inv_sqrt_two_sq_complex' :
    ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  simpa [one_div] using inv_sqrt_two_mul_self_complex

/-- The `2 × 2` DFT matrix is self-adjoint (`dft2ᴴ = dft2`). -/
theorem dft2_conjTranspose : dft2ᴴ = dft2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, dft2_apply]

/-- The `2 × 2` DFT matrix satisfies `dft2 * dft2ᴴ = 1`. -/
theorem dft2_mul_conjTranspose : dft2 * dft2ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dft2_apply, inv_sqrt_two_sq_complex']
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, dft2_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, dft2_apply]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dft2_apply, inv_sqrt_two_sq_complex']
    norm_num

/-- The `2 × 2` DFT matrix satisfies `dft2ᴴ * dft2 = 1`. -/
theorem dft2_conjTranspose_mul : dft2ᴴ * dft2 = 1 := by
  rw [dft2_conjTranspose]
  have h := dft2_mul_conjTranspose
  rw [dft2_conjTranspose] at h
  exact h

/-- The `2 × 2` DFT matrix belongs to the unitary group `U(2)`. -/
theorem dft2_mem_unitaryGroup : dft2 ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.mem_unitaryGroup_iff).2 <| by
    rw [Matrix.star_eq_conjTranspose, dft2_mul_conjTranspose]

/-- The determinant of the `2 × 2` DFT matrix is `-1`. -/
theorem det_dft2 : dft2.det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [dft2_apply]
  norm_num
  rw [show -((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) -
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ =
      -(((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) +
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)) by ring,
    inv_sqrt_two_sq_complex']
  norm_num

/-- Any row-and-column reindexing of `dft2` by equivalences `Fin 2 ≃ Fin 2` has determinant of
modulus `1`. -/
theorem norm_det_submatrix_dft2 (e₁ e₂ : Fin 2 ≃ Fin 2) :
    ‖(dft2.submatrix e₁ e₂).det‖ = 1 := by
  have he : e₂ = e₁.trans (e₁.symm.trans e₂) := by ext x; simp
  rw [he]
  change ‖((dft2.submatrix id (e₁.symm.trans e₂)).submatrix e₁ e₁).det‖ = 1
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute', det_dft2, norm_mul, norm_neg,
    norm_one, mul_one]
  cases Int.units_eq_one_or (Equiv.Perm.sign (e₁.symm.trans e₂)) with
  | inl h => simp [h]
  | inr h => simp [h]

/-! ### 2. Ergodic / Kronecker Time-Average Theorem for Finite Exponential Sums -/

/-- The time average `(1 / T) * ∫ t in 0..T, exp (I * ω * t)` tends to `1` as `T → +∞`
when `ω = 0`. -/
theorem tendsto_timeAvg_exp_zero :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (0 : ℂ) * t))
      Filter.atTop (nhds 1) := by
  have h_eq : ∀ᶠ T : ℝ in Filter.atTop,
      (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (0 : ℂ) * t) = 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    simp only [mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one, one_div]
    exact inv_mul_cancel₀ hT_ne
  exact Filter.Tendsto.congr' (EventuallyEq.symm h_eq) tendsto_const_nhds

/-- For any nonzero real frequency `ω ≠ 0`, the time average
`(1 / T) * ∫ t in 0..T, exp (I * ω * t)` tends to `0` as `T → +∞`. -/
theorem tendsto_timeAvg_exp_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t))
      Filter.atTop (nhds 0) := by
  have hc : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hnorm_tendsto : Filter.Tendsto (fun T : ℝ ↦ ‖(1 / T : ℂ) *
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)‖) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
    have hbound : Filter.Tendsto (fun T : ℝ ↦ (2 / ‖Complex.I * (ω : ℂ)‖) * T⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hbound
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hint : (∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)) =
        (Complex.exp (Complex.I * ω * T) - 1) / (Complex.I * ω) := by
      have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := T) hc
      simpa [mul_assoc] using h
    rw [hint, norm_mul, norm_div, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg hT.le, one_div]
    have hnum : ‖Complex.exp (Complex.I * ω * T) - 1‖ ≤ 2 := by
      calc
        ‖Complex.exp (Complex.I * ω * T) - 1‖
            ≤ ‖Complex.exp (Complex.I * ω * T)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by
          have hexp : ‖Complex.exp (Complex.I * (ω * T : ℝ))‖ = 1 :=
            Complex.norm_exp_I_mul_ofReal (ω * T)
          have heq : Complex.I * (ω : ℂ) * (T : ℂ) = Complex.I * ((ω * T : ℝ) : ℂ) := by
            push_cast; ring
          rw [heq, hexp, norm_one]
        _ = 2 := by norm_num
    have hdiv : ‖Complex.exp (Complex.I * ω * T) - 1‖ / ‖Complex.I * (ω : ℂ)‖ ≤
        2 / ‖Complex.I * (ω : ℂ)‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    calc
      T⁻¹ * (‖Complex.exp (Complex.I * ω * T) - 1‖ / ‖Complex.I * (ω : ℂ)‖)
          ≤ T⁻¹ * (2 / ‖Complex.I * (ω : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hT.le)
      _ = (2 / ‖Complex.I * (ω : ℂ)‖) * T⁻¹ := mul_comm _ _
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto

/-- Unified time-average limit for `exp (I * ω * t)`: equals `1` if `ω = 0` and `0` if `ω ≠ 0`. -/
theorem tendsto_timeAvg_exp (ω : ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t))
      Filter.atTop (nhds (if ω = 0 then 1 else 0)) := by
  by_cases hω : ω = 0
  · subst hω
    simpa using tendsto_timeAvg_exp_zero
  · simpa [hω] using tendsto_timeAvg_exp_of_ne_zero hω

private lemma continuous_exp_mul_I (ω : ℝ) :
    Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * t)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma exp_I_mul_norm_sq_expand {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ω : ι → ℝ)
    (t : ℝ) :
    (‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2 : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        c i * star (c j) * Complex.exp (Complex.I * ((ω i - ω j : ℝ) : ℂ) * t) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar_exp : (starRingEnd ℂ) (Complex.exp (Complex.I * (ω j : ℂ) * t)) =
      Complex.exp (-(Complex.I * (ω j : ℂ) * t)) := by
    rw [← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [map_mul, hstar_exp]
  change star (c j) * Complex.exp (-(Complex.I * (ω j : ℂ) * t)) *
      (c i * Complex.exp (Complex.I * (ω i : ℂ) * t)) = _
  have harg : Complex.I * (ω i : ℂ) * t + -(Complex.I * (ω j : ℂ) * t) =
      Complex.I * ((ω i - ω j : ℝ) : ℂ) * t := by
    push_cast; ring
  calc
    star (c j) * Complex.exp (-(Complex.I * (ω j : ℂ) * t)) *
        (c i * Complex.exp (Complex.I * (ω i : ℂ) * t))
        = (c i * star (c j)) *
            (Complex.exp (Complex.I * (ω i : ℂ) * t) *
              Complex.exp (-(Complex.I * (ω j : ℂ) * t))) := by ring
    _ = c i * star (c j) *
          Complex.exp (Complex.I * (ω i : ℂ) * t + -(Complex.I * (ω j : ℂ) * t)) := by
        rw [Complex.exp_add]
    _ = c i * star (c j) * Complex.exp (Complex.I * ((ω i - ω j : ℝ) : ℂ) * t) := by
        rw [harg]

/-- Ergodic / Kronecker time-average theorem for finite exponential sums (complex-valued):
if `ω : ι → ℝ` is injective on `s : Finset ι`, then the time average of
`‖∑ j ∈ s, c j * exp (I * ω j * t)‖ ^ 2` tends to `∑ j ∈ s, ‖c j‖ ^ 2`. -/
theorem tendsto_timeAvg_norm_sum_exp_sq {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ω : ι → ℝ)
    (hω : Set.InjOn ω s) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T : ℂ) * ∫ t in (0 : ℝ)..T,
        (‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2 : ℂ))
      Filter.atTop (nhds (∑ j ∈ s, ‖c j‖ ^ 2 : ℂ)) := by
  classical
  have h_rewrite : ∀ T : ℝ,
      (1 / T : ℂ) * ∫ t in (0 : ℝ)..T,
        (‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2 : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * star (c j)) *
        ((1 / T : ℂ) * ∫ t in (0 : ℝ)..T,
          Complex.exp (Complex.I * ((ω i - ω j : ℝ) : ℂ) * t)) := by
    intro T
    simp_rw [exp_I_mul_norm_sq_expand]
    have hint₁ : ∀ i ∈ s, IntervalIntegrable
        (fun t : ℝ ↦ ∑ j ∈ s, c i * star (c j) *
          Complex.exp (Complex.I * ((ω i - ω j : ℝ) : ℂ) * t))
        volume 0 T := by
      intro i _
      refine Continuous.intervalIntegrable ?_ 0 T
      exact continuous_finsetSum s fun j _ ↦
        continuous_const.mul (continuous_exp_mul_I (ω i - ω j))
    have hint₂ : ∀ i ∈ s, ∀ j ∈ s, IntervalIntegrable
        (fun t : ℝ ↦ c i * star (c j) *
          Complex.exp (Complex.I * ((ω i - ω j : ℝ) : ℂ) * t))
        volume 0 T := fun i _ j _ ↦
      (continuous_const.mul (continuous_exp_mul_I (ω i - ω j))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_finsetSum hint₁]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral.integral_finsetSum (hint₂ i hi)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [h_rewrite]
  have hsq_eq : ∀ i : ι, (‖c i‖ ^ 2 : ℂ) = c i * star (c i) := fun i ↦ by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      mul_comm]
    rfl
  have h_lim :
      (∑ j ∈ s, ‖c j‖ ^ 2 : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        (c i * star (c j)) * (if i = j then (1 : ℂ) else 0) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left hi, hsq_eq]
  rw [h_lim]
  refine tendsto_finsetSum s fun i hi ↦ tendsto_finsetSum s fun j hj ↦ ?_
  refine tendsto_const_nhds.mul ?_
  by_cases hij : i = j
  · subst hij
    simpa using tendsto_timeAvg_exp_zero
  · have hne : ω i - ω j ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hω hi hj h)
    simpa [hij] using tendsto_timeAvg_exp_of_ne_zero hne

/-- Real-valued version of `tendsto_timeAvg_norm_sum_exp_sq`: for pairwise distinct real
frequencies `ω : ι → ℝ` on `s`, the real time average
`(1 / T) * ∫ t in 0..T, ‖∑ j ∈ s, c j * exp (I * ω j * t)‖ ^ 2` converges to
`∑ j ∈ s, ‖c j‖ ^ 2` as `T → +∞`. -/
theorem tendsto_timeAvg_norm_sum_exp_sq_real {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (ω : ι → ℝ) (hω : Set.InjOn ω s) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
        ‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2)
      Filter.atTop (nhds (∑ j ∈ s, ‖c j‖ ^ 2)) := by
  have hC := tendsto_timeAvg_norm_sum_exp_sq s c ω hω
  have hre : Filter.Tendsto (fun T : ℝ ↦ Complex.re ((1 / T : ℂ) * ∫ t in (0 : ℝ)..T,
      (‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2 : ℂ)))
      Filter.atTop (nhds (Complex.re (∑ j ∈ s, ‖c j‖ ^ 2 : ℂ))) :=
    Complex.continuous_re.continuousAt.tendsto.comp hC
  have hre_lim : Complex.re (∑ j ∈ s, ‖c j‖ ^ 2 : ℂ) = ∑ j ∈ s, ‖c j‖ ^ 2 := by
    have hsum : (∑ j ∈ s, ‖c j‖ ^ 2 : ℂ) = ((∑ j ∈ s, ‖c j‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum, Complex.ofReal_re]
  rw [hre_lim] at hre
  refine hre.congr' (Filter.Eventually.of_forall fun T ↦ ?_)
  have hcast :
      (∫ t in (0 : ℝ)..T, (‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2 : ℂ)) =
      ((∫ t in (0 : ℝ)..T,
        ‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2 : ℝ) : ℂ) := by
    have hfun : (fun t : ℝ ↦
        (‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2 : ℂ)) =
        fun t : ℝ ↦ ((‖∑ j ∈ s, c j * Complex.exp (Complex.I * (ω j : ℂ) * t)‖ ^ 2 : ℝ) : ℂ) := by
      funext t
      push_cast
      rfl
    rw [hfun]
    exact intervalIntegral.integral_ofReal
  rw [hcast]
  have h1 : (1 / (T : ℂ)) = (((1 / T : ℝ) : ℂ)) := by push_cast; rfl
  rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### 3. Matrix Minor Determinant Lemma for 4-Regular DFT Scattering -/

section MinorDeterminant

/-- If a bond scattering matrix `S : Matrix J J ℂ` vanishes whenever `t b ≠ o b'` and there is a
vertex `v` whose out-count `(Finset.univ.filter fun b ↦ o b = v).card` differs from its in-count
`(Finset.univ.filter fun b ↦ t b = v).card`, then `S.det = 0`. -/
theorem det_eq_zero_of_outCount_ne_inCount {J V : Type*} [Fintype J] [DecidableEq J]
    [DecidableEq V] (o t : J → V) (S : Matrix J J ℂ)
    (hsupport : ∀ b' b, t b ≠ o b' → S b' b = 0)
    (hne : ∃ v : V,
      (Finset.univ.filter fun b : J ↦ o b = v).card ≠
      (Finset.univ.filter fun b : J ↦ t b = v).card) :
    S.det = 0 := by
  classical
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hmatch : ∀ b : J, t b = o (σ b)
  · exfalso
    obtain ⟨v, hv⟩ := hne
    apply hv
    refine Finset.card_bij (fun b _ ↦ σ.symm b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [hmatch (σ.symm b), σ.apply_symm_apply, hb]
    · intro b₁ _ b₂ _ h
      exact σ.symm.injective h
    · intro b' hb'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
      refine ⟨σ b', ?_, σ.symm_apply_apply b'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hmatch b', hb']
  · push Not at hmatch
    obtain ⟨b, hb⟩ := hmatch
    have hzero : S (σ b) b = 0 := hsupport (σ b) b hb
    have hprod : ∏ i : J, S (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) hzero
    rw [hprod, mul_zero]

/-- Block-diagonal permutation decomposition of `S` along `o` and `t`:
given fiber equivalences `e v : {b // o b = v} ≃ {b // t b = v}` for every `v : V`,
`‖S.det‖ = ∏ v, ‖(Matrix.of fun (x y : {b // o b = v}) ↦ S x.1 (e v y).1).det‖`. -/
private lemma norm_det_eq_prod_block {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] (o t : J → V) (S : Matrix J J ℂ)
    (hsupport : ∀ b' b, t b ≠ o b' → S b' b = 0)
    (e : ∀ v : V, {b : J // o b = v} ≃ {b : J // t b = v}) :
    ‖S.det‖ = ∏ v : V,
      ‖(Matrix.of fun (x y : {b : J // o b = v}) ↦ S x.1 (e v y).1).det‖ := by
  classical
  let eo : (Σ v : V, {b : J // o b = v}) ≃ J := Equiv.sigmaFiberEquiv o
  let et : (Σ v : V, {b : J // t b = v}) ≃ J := Equiv.sigmaFiberEquiv t
  let e_col : (Σ v : V, {b : J // o b = v}) ≃ J :=
    (Equiv.sigmaCongrRight e).trans et
  let M : Matrix (Σ v : V, {b : J // o b = v}) (Σ v : V, {b : J // o b = v}) ℂ :=
    S.submatrix eo e_col
  have hM_norm : ‖M.det‖ = ‖S.det‖ := by
    let σ : Equiv.Perm J := eo.symm.trans e_col
    have hσ_col : e_col = σ ∘ eo := by
      ext x
      simp [σ]
    have hM_eq : M = (S.submatrix id σ).submatrix eo eo := by
      ext x y
      simp [M, hσ_col]
    rw [hM_eq, Matrix.det_submatrix_equiv_self, Matrix.det_permute', norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hsign, one_mul]
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let b_ord : (Σ v : V, {b : J // o b = v}) → Fin (Fintype.card V) := fun x ↦ eV x.1
  have hBT : M.BlockTriangular b_ord := by
    intro x y hxy
    dsimp [M, eo, e_col, et, b_ord]
    apply hsupport
    change t (e y.1 y.2).1 ≠ o x.2.1
    rw [(e y.1 y.2).2, x.2.2]
    exact fun h ↦ absurd (congrArg eV h) (ne_of_lt hxy)
  have hdet_full : M.det = ∏ k : Fin (Fintype.card V), (M.toSquareBlock b_ord k).det :=
    hBT.det_fintype
  have hdet_V : M.det = ∏ v : V, (M.toSquareBlock b_ord (eV v)).det := by
    rw [hdet_full]
    exact (Fintype.prod_equiv eV _ _ fun _ ↦ rfl).symm
  rw [← hM_norm, hdet_V, norm_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let fv : {b : J // o b = v} ≃ {x : Σ w : V, {b : J // o b = w} // b_ord x = eV v} :=
    { toFun := fun x ↦ ⟨⟨v, x⟩, rfl⟩
      invFun := fun y ↦ (eV.injective y.2) ▸ y.1.2
      left_inv := fun x ↦ by simp
      right_inv := by
        rintro ⟨⟨w, x⟩, hwx⟩
        have hw : w = v := eV.injective hwx
        subst hw
        rfl }
  have hsub : (M.toSquareBlock b_ord (eV v)).submatrix fv fv =
      Matrix.of (fun (x y : {b : J // o b = v}) ↦ S x.1 (e v y).1) := by
    ext x y
    rfl
  rw [← Matrix.det_submatrix_equiv_self fv (M.toSquareBlock b_ord (eV v)), hsub]

/-- Minor determinant formula for a 4-regular DFT bond scattering matrix:
when every vertex has equal out-count and in-count at most `2`, degree-`1` vertices contribute
amplitude `1 / √2`, and degree-`2` vertices contribute a `2 × 2` block with `‖det‖ = 1`, we have
`‖S.det‖ ^ 2 = (1 / 2) ^ (Fintype.card J - 2 * N)`, where
`N = (Finset.univ.filter fun v : V ↦ (Finset.univ.filter fun b : J ↦ o b = v).card = 2).card`. -/
theorem norm_det_sq_of_fourRegular_scattering {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] (o t : J → V) (S : Matrix J J ℂ)
    (hsupport : ∀ b' b, t b ≠ o b' → S b' b = 0)
    (hbal : ∀ v : V,
      (Finset.univ.filter fun b : J ↦ o b = v).card =
      (Finset.univ.filter fun b : J ↦ t b = v).card)
    (hle : ∀ v : V, (Finset.univ.filter fun b : J ↦ o b = v).card ≤ 2)
    (hdeg1 : ∀ v : V, ∀ b_out b_in : J,
      (Finset.univ.filter fun b : J ↦ o b = v).card = 1 →
      o b_out = v → t b_in = v →
      ‖S b_out b_in‖ = 1 / Real.sqrt 2)
    (hdeg2 : ∀ v : V, ∀ b_out₁ b_out₂ b_in₁ b_in₂ : J,
      (Finset.univ.filter fun b : J ↦ o b = v).card = 2 →
      o b_out₁ = v → o b_out₂ = v → b_out₁ ≠ b_out₂ →
      t b_in₁ = v → t b_in₂ = v → b_in₁ ≠ b_in₂ →
      ‖(Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then S b_out₁ b_in₁ else S b_out₁ b_in₂)
        else (if j = 0 then S b_out₂ b_in₁ else S b_out₂ b_in₂)).det‖ = 1) :
    ‖S.det‖ ^ 2 = (1 / 2 : ℝ) ^ (Fintype.card J -
      2 * (Finset.univ.filter fun v : V ↦
        (Finset.univ.filter fun b : J ↦ o b = v).card = 2).card) := by
  classical
  have hfiber_card : ∀ v : V,
      Fintype.card {b : J // o b = v} = Fintype.card {b : J // t b = v} := fun v ↦ by
    simpa [Fintype.card_subtype] using hbal v
  let e : ∀ v : V, {b : J // o b = v} ≃ {b : J // t b = v} :=
    fun v ↦ Fintype.equivOfCardEq (hfiber_card v)
  have hnorm_det := norm_det_eq_prod_block o t S hsupport e
  have hsq : ‖S.det‖ ^ 2 = ∏ v : V,
      ‖(Matrix.of fun (x y : {b : J // o b = v}) ↦ S x.1 (e v y).1).det‖ ^ 2 := by
    rw [hnorm_det, Finset.prod_pow]
  rw [hsq]
  have hblock_sq : ∀ v : V,
      ‖(Matrix.of fun (x y : {b : J // o b = v}) ↦ S x.1 (e v y).1).det‖ ^ 2 =
        if (Finset.univ.filter fun b : J ↦ o b = v).card = 1 then (1 / 2 : ℝ) else 1 := by
    intro v
    have hcard_o : Fintype.card {b : J // o b = v} =
        (Finset.univ.filter fun b : J ↦ o b = v).card := by
      simp [Fintype.card_subtype]
    have hle_v : (Finset.univ.filter fun b : J ↦ o b = v).card ≤ 2 := hle v
    by_cases hc0 : (Finset.univ.filter fun b : J ↦ o b = v).card = 0
    · have : IsEmpty {b : J // o b = v} := by
        rw [← Fintype.card_eq_zero_iff, hcard_o, hc0]
      simp [hc0, Matrix.det_isEmpty]
    · by_cases hc1 : (Finset.univ.filter fun b : J ↦ o b = v).card = 1
      · have hcard1 : Fintype.card {b : J // o b = v} = 1 := by rw [hcard_o, hc1]
        obtain ⟨x0, hx0⟩ := Fintype.card_eq_one_iff.mp hcard1
        have huniq : Unique {b : J // o b = v} := ⟨⟨x0⟩, hx0⟩
        rw [Matrix.det_unique]
        simp only [Matrix.of_apply]
        have hdef : (default : {b : J // o b = v}) = x0 := hx0 default
        rw [hdef]
        have hnorm : ‖S x0.1 (e v x0).1‖ = 1 / Real.sqrt 2 :=
          hdeg1 v x0.1 (e v x0).1 hc1 x0.2 (e v x0).2
        rw [hnorm, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        simp [hc1]
      · have hc2 : (Finset.univ.filter fun b : J ↦ o b = v).card = 2 := by omega
        have hcard2 : Fintype.card {b : J // o b = v} = 2 := by rw [hcard_o, hc2]
        let eqv := Fintype.equivFinOfCardEq hcard2
        let b_out₁ : {b : J // o b = v} := eqv.symm 0
        let b_out₂ : {b : J // o b = v} := eqv.symm 1
        let b_in₁ : {b : J // t b = v} := e v b_out₁
        let b_in₂ : {b : J // t b = v} := e v b_out₂
        have hne_out : b_out₁.1 ≠ b_out₂.1 := by
          intro h
          have h' : b_out₁ = b_out₂ := Subtype.ext h
          have h01 : (0 : Fin 2) = 1 := eqv.symm.injective h'
          norm_num at h01
        have hne_in : b_in₁.1 ≠ b_in₂.1 := by
          intro h
          have h' : b_in₁ = b_in₂ := Subtype.ext h
          have h'' : b_out₁ = b_out₂ := (e v).injective h'
          exact hne_out (congrArg Subtype.val h'')
        let M₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then S b_out₁.1 b_in₁.1 else S b_out₁.1 b_in₂.1)
          else (if j = 0 then S b_out₂.1 b_in₁.1 else S b_out₂.1 b_in₂.1)
        have hsub : (Matrix.of fun (x y : {b : J // o b = v}) ↦ S x.1 (e v y).1).det = M₂.det := by
          rw [← Matrix.det_submatrix_equiv_self eqv.symm]
          congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hsub]
        have hnorm1 : ‖M₂.det‖ = 1 :=
          hdeg2 v b_out₁.1 b_out₂.1 b_in₁.1 b_in₂.1 hc2
            b_out₁.2 b_out₂.2 hne_out b_in₁.2 b_in₂.2 hne_in
        rw [hnorm1, one_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hc1]
  calc
    ∏ v : V, ‖(Matrix.of fun (x y : {b : J // o b = v}) ↦ S x.1 (e v y).1).det‖ ^ 2
        = ∏ v : V,
          if (Finset.univ.filter fun b : J ↦ o b = v).card = 1 then (1 / 2 : ℝ) else 1 := by
          refine Finset.prod_congr rfl fun v _ ↦ hblock_sq v
    _ = (1 / 2 : ℝ) ^
          (Finset.univ.filter fun v : V ↦
            (Finset.univ.filter fun b : J ↦ o b = v).card = 1).card := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    _ = (1 / 2 : ℝ) ^ (Fintype.card J -
          2 * (Finset.univ.filter fun v : V ↦
            (Finset.univ.filter fun b : J ↦ o b = v).card = 2).card) := by
          congr 1
          have hcardJ : Fintype.card J =
              ∑ v : V, (Finset.univ.filter fun b : J ↦ o b = v).card := by
            have h1 : Fintype.card J = (Finset.univ : Finset J).card := rfl
            rw [h1, Finset.card_eq_sum_card_fiberwise (f := o) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
          have hsum : (∑ v : V, (Finset.univ.filter fun b : J ↦ o b = v).card) =
              (Finset.univ.filter fun v : V ↦
                (Finset.univ.filter fun b : J ↦ o b = v).card = 1).card +
              2 * (Finset.univ.filter fun v : V ↦
                (Finset.univ.filter fun b : J ↦ o b = v).card = 2).card := by
            calc
              ∑ v : V, (Finset.univ.filter fun b : J ↦ o b = v).card
                  = ∑ v : V,
                      ((if (Finset.univ.filter fun b : J ↦ o b = v).card = 1 then 1 else 0) +
                       (if (Finset.univ.filter fun b : J ↦ o b = v).card = 2 then 2 else 0)) := by
                    refine Finset.sum_congr rfl fun v _ ↦ ?_
                    have hv := hle v
                    by_cases h1 : (Finset.univ.filter fun b : J ↦ o b = v).card = 1
                    · simp [h1]
                    · by_cases h2 : (Finset.univ.filter fun b : J ↦ o b = v).card = 2
                      · simp [h2]
                      · have h0 : (Finset.univ.filter fun b : J ↦ o b = v).card = 0 := by omega
                        simp [h0]
              _ = (∑ v : V,
                    if (Finset.univ.filter fun b : J ↦ o b = v).card = 1 then 1 else 0) +
                  (∑ v : V,
                    if (Finset.univ.filter fun b : J ↦ o b = v).card = 2 then 2 else 0) :=
                  Finset.sum_add_distrib
              _ = (Finset.univ.filter fun v : V ↦
                    (Finset.univ.filter fun b : J ↦ o b = v).card = 1).card +
                  2 * (Finset.univ.filter fun v : V ↦
                    (Finset.univ.filter fun b : J ↦ o b = v).card = 2).card := by
                  simp_rw [Finset.sum_boole, Nat.cast_id]
                  have hmul2 : (∑ v : V,
                      if (Finset.univ.filter fun b : J ↦ o b = v).card = 2 then 2 else 0) =
                      2 * (Finset.univ.filter fun v : V ↦
                        (Finset.univ.filter fun b : J ↦ o b = v).card = 2).card := by
                    calc
                      (∑ v : V,
                          if (Finset.univ.filter fun b : J ↦ o b = v).card = 2 then 2 else 0)
                          = ∑ v : V,
                              2 * (if (Finset.univ.filter fun b : J ↦ o b = v).card = 2
                                then 1 else 0) := by
                            refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> omega
                      _ = 2 * ∑ v : V,
                              (if (Finset.univ.filter fun b : J ↦ o b = v).card = 2
                                then 1 else 0) := (Finset.mul_sum _ _ _).symm
                      _ = 2 * (Finset.univ.filter fun v : V ↦
                            (Finset.univ.filter fun b : J ↦ o b = v).card = 2).card := by
                          rw [Finset.sum_boole, Nat.cast_id]
                  rw [hmul2]
          omega

end MinorDeterminant

end Papers.arxiv_2107_13051
