module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.ARMAFilter
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Filtered White-Noise Processes, FIR Design Matrices, and Standing Assumptions

This module formalizes the filtered white-noise input and measurement-noise foundations,
pre-windowed and stationary regression design matrices, finite-boundary Gram and cross-product
error bounds, standing FIR process assumptions, and exact autocovariance identities for
`arXiv:2112.10319v2`.

## Main declarations

- `FIRLeastSquares.inputAutocovariance`, `FIRLeastSquares.inputCovMatrix`,
  `FIRLeastSquares.isSymm_inputCovMatrix`, `FIRLeastSquares.posDef_inputCovMatrix_of_zero_ne_zero`,
  `FIRLeastSquares.summable_abs_inputAutocovariance`:
  theoretical lag autocovariance $R_u(\tau)$ and Toeplitz input covariance matrix $\Sigma$.
- `FIRLeastSquares.prewindowedInput`, `FIRLeastSquares.firDesignMatrix`,
  `FIRLeastSquares.stationaryDesignMatrix`, `FIRLeastSquares.firNoiseVec`,
  `FIRLeastSquares.firOutputVec`, `FIRLeastSquares.stationaryOutputVec`,
  `FIRLeastSquares.firGramBoundaryDiff`, `FIRLeastSquares.firCrossBoundaryDiff`,
  `FIRLeastSquares.eLpNorm_firGramBoundaryDiff_le`,
  `FIRLeastSquares.eLpNorm_firCrossBoundaryDiff_le`:
  pre-windowed ($u(t) = 0$ for $t < 0$) and stationary FIR regression design matrices, output
  vectors, and $N$-independent $L^p$ finite-boundary Gram and cross-product error bounds.
- `FIRLeastSquares.IsFIRInputProcess`, `FIRLeastSquares.IsFIRNoiseProcess`,
  `FIRLeastSquares.IsIndependentFIRInputNoise`, `FIRLeastSquares.HasBoundedEighthMoments`,
  `FIRLeastSquares.HasBoundedSixteenthMoments`,
  `FIRLeastSquares.hasBoundedSixteenthMoments_of_gaussian`,
  `FIRLeastSquares.hasBoundedEighthMoments_of_gaussian`:
  standing input, noise, mutual-independence, and moment-boundedness predicates with Gaussian
  witnesses.
- `FIRLeastSquares.integral_causalLinearProcess_mul_add_eq`,
  `FIRLeastSquares.IsFIRInputProcess.integral_input_mul_add_eq`,
  `FIRLeastSquares.IsFIRInputProcess.integral_input_fin_mul_eq`:
  exact second-moment and Toeplitz covariance identities for filtered white noise.

## Source correspondence

- Section II, eqs. (1)–(3) (`Tutorial_ls_estimator.tex`): `prewindowedInput`, `firDesignMatrix`,
  `stationaryDesignMatrix`, `firNoiseVec`, `firOutputVec`, `stationaryOutputVec`,
  `firOutputVec_eq_sum`, `stationaryOutputVec_eq_sum`,
  `firDesignMatrix_row_eq_stationaryDesignMatrix_of_le`, `firGramBoundaryDiff`,
  `firCrossBoundaryDiff`, `transpose_mul_firDesignMatrix_sub_stationary`,
  `transpose_firDesignMatrix_mulVec_sub_stationary`, `eLpNorm_firGramBoundaryDiff_le`,
  `eLpNorm_firCrossBoundaryDiff_le`.
- Section II, Assumptions 1–5 & eqs. (2a)–(2b): `inputAutocovariance`, `inputCovMatrix`,
  `IsFIRInputProcess`, `IsFIRNoiseProcess`, `IsIndependentFIRInputNoise`,
  `HasBoundedEighthMoments`, `HasBoundedSixteenthMoments`,
  `HasBoundedSixteenthMoments.hasBoundedEighthMoments`, `hasBoundedSixteenthMoments_of_gaussian`,
  `hasBoundedEighthMoments_of_gaussian`, `integral_causalLinearProcess_mul_add_eq`,
  `IsFIRInputProcess.integral_input_mul_add_eq`, `IsFIRInputProcess.integral_input_fin_mul_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Filtered white-noise autocovariance, Toeplitz covariance, and FIR design matrices -/

section AutocovarianceAndDesign

/-- Theoretical lag-$\tau$ autocovariance
$R_u(\tau) = \sigma_e^2 \sum_{k=0}^{\infty} h(k) h(k + |\tau|)$ of causal filtered white noise
with innovation variance $\sigma_e^2$ and impulse-response sequence
$h : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def inputAutocovariance (σ_e_sq : ℝ) (h : ℕ → ℝ) (τ : ℤ) : ℝ :=
  σ_e_sq * ∑' k : ℕ, h k * h (k + τ.natAbs)

lemma inputAutocovariance_def (σ_e_sq : ℝ) (h : ℕ → ℝ) :
    inputAutocovariance σ_e_sq h = fun τ ↦ σ_e_sq * ∑' k : ℕ, h k * h (k + τ.natAbs) := rfl

@[simp, grind =]
lemma inputAutocovariance_apply (σ_e_sq : ℝ) (h : ℕ → ℝ) (τ : ℤ) :
    inputAutocovariance σ_e_sq h τ = σ_e_sq * ∑' k : ℕ, h k * h (k + τ.natAbs) := rfl

lemma inputAutocovariance_neg (σ_e_sq : ℝ) (h : ℕ → ℝ) (τ : ℤ) :
    inputAutocovariance σ_e_sq h (-τ) = inputAutocovariance σ_e_sq h τ := by
  simp [inputAutocovariance_apply]

lemma inputAutocovariance_zero (σ_e_sq : ℝ) (h : ℕ → ℝ) :
    inputAutocovariance σ_e_sq h 0 = σ_e_sq * ∑' k : ℕ, (h k) ^ 2 := by
  simp [inputAutocovariance_apply, sq]

/-- Absolute summability of $\sum_{k=0}^{\infty} |h(k) h(k + m)|$ when
$\sum_{k=0}^{\infty} |h(k)| < \infty$. -/
theorem summable_abs_mul_shift {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|)) (m : ℕ) :
    Summable (fun k : ℕ ↦ |h k * h (k + m)|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (hh.mul_right (∑' j : ℕ, |h j|))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hh.le_tsum (k + m) fun _ _ ↦ abs_nonneg _) (abs_nonneg _)

/-- Summability of $\sum_{k=0}^{\infty} h(k) h(k + m)$ under $\ell^1$ filter summability. -/
theorem summable_mul_shift {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|)) (m : ℕ) :
    Summable (fun k : ℕ ↦ h k * h (k + m)) :=
  (summable_abs_mul_shift hh m).of_abs

/-- Absolute bound $|R_u(\tau)| \le |\sigma_e^2| (\sum_{k=0}^{\infty} |h(k)|)^2$ for causal
filtered white-noise autocovariances. -/
theorem abs_inputAutocovariance_le {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|))
    (σ_e_sq : ℝ) (τ : ℤ) :
    |inputAutocovariance σ_e_sq h τ| ≤ |σ_e_sq| * (∑' k : ℕ, |h k|) ^ 2 := by
  rw [inputAutocovariance_apply, abs_mul, sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |∑' k : ℕ, h k * h (k + τ.natAbs)| ≤ ∑' k : ℕ, |h k * h (k + τ.natAbs)| := by
    have hnorm : Summable (fun k : ℕ ↦ ‖h k * h (k + τ.natAbs)‖) := by
      simpa only [Real.norm_eq_abs] using summable_abs_mul_shift hh τ.natAbs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have h2 : (∑' k : ℕ, |h k * h (k + τ.natAbs)|) ≤ ∑' k : ℕ, |h k| * ∑' j : ℕ, |h j| := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_abs_mul_shift hh τ.natAbs) (hh.mul_right (∑' j : ℕ, |h j|))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hh.le_tsum (k + τ.natAbs) fun _ _ ↦ abs_nonneg _)
      (abs_nonneg _)
  exact h1.trans (h2.trans_eq (tsum_mul_right))

private def extFilter (h : ℕ → ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then h m.toNat else 0

private lemma extFilter_natCast (h : ℕ → ℝ) (k : ℕ) :
    extFilter h (k : ℤ) = h k := by
  simp [extFilter]

private lemma extFilter_of_neg (h : ℕ → ℝ) {m : ℤ} (hm : m < 0) :
    extFilter h m = 0 := by
  simp [extFilter, not_le.mpr hm]

private lemma summable_abs_extFilter {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|)) :
    Summable (fun m : ℤ ↦ |extFilter h m|) := by
  refine Summable.of_nat_of_neg_add_one (hh.congr fun k ↦ by simp [extFilter]) ?_
  exact summable_zero.congr fun k ↦ by rw [extFilter_of_neg h (by omega), abs_zero]

private lemma inputAutocovariance_eq_tsum_int {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|))
    (σ_e_sq : ℝ) (τ : ℤ) :
    inputAutocovariance σ_e_sq h τ = σ_e_sq * ∑' m : ℤ, extFilter h m * extFilter h (m + τ) := by
  have hnonneg : ∀ n : ℕ,
      (∑' m : ℤ, extFilter h m * extFilter h (m + (n : ℤ))) = ∑' k : ℕ, h k * h (k + n) := by
    intro n
    have hnat : (fun k : ℕ ↦ extFilter h k * extFilter h ((k : ℤ) + (n : ℤ))) =
        fun k : ℕ ↦ h k * h (k + n) := by
      ext k
      rw [extFilter_natCast, show (k : ℤ) + (n : ℤ) = ((k + n : ℕ) : ℤ) by push_cast; rfl,
        extFilter_natCast]
    have hneg : ∀ k : ℕ, extFilter h (-(k + 1 : ℤ)) *
        extFilter h (-(k + 1 : ℤ) + (n : ℤ)) = 0 := fun k ↦ by
      rw [extFilter_of_neg h (by omega), zero_mul]
    rw [tsum_of_nat_of_neg_add_one (hnat ▸ summable_mul_shift hh n)
      (summable_zero.congr fun k ↦ (hneg k).symm),
      hnat, tsum_congr hneg, tsum_zero, add_zero]
  rcases le_or_gt 0 τ with hτ | hτ
  · have heq : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg hτ).symm
    rw [inputAutocovariance_apply, ← hnonneg τ.natAbs, ← heq]
  · rw [inputAutocovariance_apply, ← hnonneg τ.natAbs]
    congr 1
    have h1 := Equiv.tsum_eq (Equiv.subRight τ) (fun m : ℤ ↦ extFilter h m * extFilter h (m + τ))
    rw [← h1]
    refine tsum_congr fun m ↦ ?_
    rw [Equiv.subRight_apply, sub_add_cancel, mul_comm]
    have h2 : m - τ = m + (τ.natAbs : ℤ) := by omega
    rw [h2]

/-- Summability over $\mathbb{Z}$ of $|\mathrm{inputAutocovariance}\;\sigma_e^2\;h\;\tau|$ when
$\sum_{k=0}^{\infty} |h(k)| < \infty$. -/
theorem summable_abs_inputAutocovariance {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|))
    (σ_e_sq : ℝ) :
    Summable (fun τ : ℤ ↦ |inputAutocovariance σ_e_sq h τ|) := by
  have hnat : Summable (fun n : ℕ ↦ |inputAutocovariance σ_e_sq h (n : ℤ)|) := by
    let F : ℕ → ℕ → ℝ≥0∞ := fun n k ↦ ENNReal.ofReal (|σ_e_sq| * (|h k| * |h (k + n)|))
    have hinner : ∀ k : ℕ, (∑' n : ℕ, F n k) ≤
        ENNReal.ofReal (|σ_e_sq| * |h k| * ∑' m : ℕ, |h m|) := by
      intro k
      have hshift : Summable (fun n : ℕ ↦ |h (k + n)|) :=
        ((summable_nat_add_iff k).mpr hh).congr fun n ↦ by rw [add_comm]
      have hle : (∑' n : ℕ, |h (k + n)|) ≤ ∑' m : ℕ, |h m| := by
        have heq : (fun n : ℕ ↦ |h (k + n)|) = fun n : ℕ ↦ |h (n + k)| := by
          ext n; rw [add_comm]
        rw [heq]
        have hsplit := hh.sum_add_tsum_nat_add k
        have hsum0 : 0 ≤ ∑ i ∈ Finset.range k, |h i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      have hF_eq : (fun n : ℕ ↦ F n k) =
          fun n : ℕ ↦ ENNReal.ofReal ((|σ_e_sq| * |h k|) * |h (k + n)|) := by
        ext n; dsimp only [F]; rw [mul_assoc]
      rw [hF_eq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        (hshift.mul_left _), tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    have htop : (∑' n : ℕ, ∑' k : ℕ, F n k) ≠ ⊤ := by
      rw [tsum_comm]
      have htot : Summable (fun k : ℕ ↦ (|σ_e_sq| * ∑' m : ℕ, |h m|) * |h k|) :=
        hh.mul_left _
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hinner)
      have heq_tot : (fun k : ℕ ↦ ENNReal.ofReal (|σ_e_sq| * |h k| * ∑' m : ℕ, |h m|)) =
          fun k : ℕ ↦ ENNReal.ofReal ((|σ_e_sq| * ∑' m : ℕ, |h m|) * |h k|) := by
        ext k; congr 1; ring
      rw [heq_tot, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _))
          (abs_nonneg _)) htot]
      exact ENNReal.ofReal_ne_top
    have hbound : ∀ n : ℕ, ENNReal.ofReal |inputAutocovariance σ_e_sq h (n : ℤ)| ≤
        ∑' k : ℕ, F n k := by
      intro n
      rw [inputAutocovariance_apply, Int.natAbs_natCast, abs_mul]
      have hnorm : Summable (fun k : ℕ ↦ ‖h k * h (k + n)‖) := by
        simpa only [Real.norm_eq_abs] using summable_abs_mul_shift hh n
      have h1 : |∑' k : ℕ, h k * h (k + n)| ≤ ∑' k : ℕ, |h k * h (k + n)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
      refine (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))).trans ?_
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ((summable_abs_mul_shift hh n).mul_left |σ_e_sq|)]
      exact le_of_eq (tsum_congr fun k ↦ by simp [F, abs_mul])
    have htop' : (∑' n : ℕ, ENNReal.ofReal |inputAutocovariance σ_e_sq h (n : ℤ)|) ≠ ⊤ :=
      ne_top_of_le_ne_top htop (tsum_le_tsum hbound)
    have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp htop'
    exact (funext fun n ↦ Real.coe_toNNReal _ (abs_nonneg _)) ▸ NNReal.summable_coe.mpr hnn
  refine Summable.of_nat_of_neg_add_one hnat ?_
  refine ((summable_nat_add_iff 1).mpr hnat).congr fun n ↦ ?_
  have heq : -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) := by push_cast; rfl
  rw [heq, inputAutocovariance_neg]

/-- Toeplitz input covariance matrix $\Sigma \in \mathbb{R}^{n \times n}$ with entries
$\Sigma_{i, j} = R_u(i - j) = R_u(|i - j|)$. -/
noncomputable def inputCovMatrix (n : ℕ) (σ_e_sq : ℝ) (h : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ inputAutocovariance σ_e_sq h ((i : ℤ) - (j : ℤ))

lemma inputCovMatrix_def (n : ℕ) (σ_e_sq : ℝ) (h : ℕ → ℝ) :
    inputCovMatrix n σ_e_sq h =
      Matrix.of fun (i j : Fin n) ↦ inputAutocovariance σ_e_sq h ((i : ℤ) - (j : ℤ)) := rfl

@[simp, grind =]
lemma inputCovMatrix_apply (n : ℕ) (σ_e_sq : ℝ) (h : ℕ → ℝ) (i j : Fin n) :
    inputCovMatrix n σ_e_sq h i j = inputAutocovariance σ_e_sq h ((i : ℤ) - (j : ℤ)) := rfl

/-- Symmetry of the Toeplitz input covariance matrix $\Sigma$. -/
theorem isSymm_inputCovMatrix (n : ℕ) (σ_e_sq : ℝ) (h : ℕ → ℝ) :
    (inputCovMatrix n σ_e_sq h).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, inputCovMatrix_apply, inputCovMatrix_apply,
    show ((j : ℤ) - (i : ℤ)) = -((i : ℤ) - (j : ℤ)) by ring, inputAutocovariance_neg]

private lemma summable_finset_sum_fun {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun a ↦ ∑ i ∈ s, f i a) :=
  ⟨∑ i ∈ s, ∑' a, f i a, hasSum_sum fun i hi ↦ (hf i hi).hasSum⟩

private lemma dotProduct_inputCovMatrix_mulVec_eq {n : ℕ} {h : ℕ → ℝ}
    (hh : Summable (fun k : ℕ ↦ |h k|)) (σ_e_sq : ℝ) (x : Fin n → ℝ) :
    dotProduct x ((inputCovMatrix n σ_e_sq h) *ᵥ x) =
      σ_e_sq * ∑' m : ℤ, (∑ i : Fin n, x i * extFilter h ((i : ℤ) - m)) ^ 2 := by
  have hext := summable_abs_extFilter hh
  have hsub_sum : ∀ i j : Fin n,
      Summable (fun m : ℤ ↦ extFilter h ((i : ℤ) - m) * extFilter h ((j : ℤ) - m)) := by
    intro i j
    have h1 : Summable (fun m : ℤ ↦ |extFilter h ((i : ℤ) - m)|) :=
      (Equiv.subLeft (i : ℤ)).summable_iff.mpr hext
    refine Summable.of_abs <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      (h1.mul_right (∑' r : ℤ, |extFilter h r|))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hext.le_tsum ((j : ℤ) - m) fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
  have hpair_sum : ∀ i j : Fin n,
      Summable (fun m : ℤ ↦ (x i * extFilter h ((i : ℤ) - m)) *
        (x j * extFilter h ((j : ℤ) - m))) := fun i j ↦ by
    refine ((hsub_sum i j).mul_left (x i * x j)).congr fun m ↦ by ring
  have hcov_pair : ∀ i j : Fin n,
      inputAutocovariance σ_e_sq h ((i : ℤ) - (j : ℤ)) =
        σ_e_sq * ∑' m : ℤ, extFilter h ((i : ℤ) - m) * extFilter h ((j : ℤ) - m) := by
    intro i j
    have hneg_ij : inputAutocovariance σ_e_sq h ((i : ℤ) - (j : ℤ)) =
        inputAutocovariance σ_e_sq h ((j : ℤ) - (i : ℤ)) := by
      rw [show (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) by ring, inputAutocovariance_neg]
    rw [hneg_ij, inputAutocovariance_eq_tsum_int hh σ_e_sq ((j : ℤ) - (i : ℤ))]
    congr 1
    have h1 := Equiv.tsum_eq (Equiv.subLeft (i : ℤ))
      (fun r : ℤ ↦ extFilter h r * extFilter h (r + ((j : ℤ) - (i : ℤ))))
    rw [← h1]
    refine tsum_congr fun m ↦ ?_
    rw [Equiv.subLeft_apply]
    congr 2
    ring
  calc
    dotProduct x ((inputCovMatrix n σ_e_sq h) *ᵥ x)
        = ∑ i : Fin n, ∑ j : Fin n,
            x i * (inputAutocovariance σ_e_sq h ((i : ℤ) - (j : ℤ)) * x j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = σ_e_sq * ∑ i : Fin n, ∑ j : Fin n,
          ∑' m : ℤ, (x i * extFilter h ((i : ℤ) - m)) * (x j * extFilter h ((j : ℤ) - m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcov_pair i j]
          have hpull : x i * ((σ_e_sq *
                ∑' m : ℤ, extFilter h ((i : ℤ) - m) * extFilter h ((j : ℤ) - m)) * x j) =
              σ_e_sq * ((x i * x j) *
                ∑' m : ℤ, extFilter h ((i : ℤ) - m) * extFilter h ((j : ℤ) - m)) := by ring
          rw [hpull, ← tsum_mul_left]
          congr 1
          exact tsum_congr fun m ↦ by ring
    _ = σ_e_sq * ∑' m : ℤ, ∑ i : Fin n, ∑ j : Fin n,
          (x i * extFilter h ((i : ℤ) - m)) * (x j * extFilter h ((j : ℤ) - m)) := by
          congr 1
          have hinner_eq : ∀ i : Fin n,
              (∑ j : Fin n, ∑' m : ℤ,
                (x i * extFilter h ((i : ℤ) - m)) * (x j * extFilter h ((j : ℤ) - m))) =
              ∑' m : ℤ, ∑ j : Fin n,
                (x i * extFilter h ((i : ℤ) - m)) * (x j * extFilter h ((j : ℤ) - m)) :=
            fun i ↦ (Summable.tsum_finsetSum fun j _ ↦ hpair_sum i j).symm
          simp_rw [hinner_eq]
          exact (Summable.tsum_finsetSum fun i _ ↦
            summable_finset_sum_fun fun j _ ↦ hpair_sum i j).symm
    _ = σ_e_sq * ∑' m : ℤ, (∑ i : Fin n, x i * extFilter h ((i : ℤ) - m)) ^ 2 := by
          congr 1
          refine tsum_congr fun m ↦ ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Every causal filtered white-noise Toeplitz matrix with $h(0) \neq 0$, $\sigma_e^2 > 0$, and
$\sum_{k=0}^{\infty} |h(k)| < \infty$ is strictly positive definite in every order $n$. -/
theorem posDef_inputCovMatrix_of_zero_ne_zero (n : ℕ) {σ_e_sq : ℝ} (hσ : 0 < σ_e_sq)
    {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|)) (hh0 : h 0 ≠ 0) :
    (inputCovMatrix n σ_e_sq h).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_inputCovMatrix n σ_e_sq h) fun x hx ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_inputCovMatrix_mulVec_eq hh σ_e_sq x]
  refine mul_pos hσ ?_
  classical
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin n := S.max' hSne
  have hi₀_mem : i₀ ∈ S := S.max'_mem hSne
  have hxi₀ : x i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hterm_eval : ∑ i : Fin n, x i * extFilter h ((i : ℤ) - (i₀ : ℤ)) = x i₀ * h 0 := by
    rw [Finset.sum_eq_single i₀]
    · rw [sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, extFilter_natCast]
    · intro i _ hi_ne
      by_cases hxi : x i = 0
      · rw [hxi, zero_mul]
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        have hle : i ≤ i₀ := S.le_max' i hiS
        have hlt : (i : ℤ) < (i₀ : ℤ) := by
          exact_mod_cast lt_of_le_of_ne hle hi_ne
        rw [extFilter_of_neg h (by omega), mul_zero]
    · intro habs
      exact absurd (Finset.mem_univ i₀) habs
  have hsum_sq : Summable (fun m : ℤ ↦ (∑ i : Fin n, x i * extFilter h ((i : ℤ) - m)) ^ 2) := by
    have hext := summable_abs_extFilter hh
    have hlin : ∀ i : Fin n, Summable (fun m : ℤ ↦ |x i * extFilter h ((i : ℤ) - m)|) := fun i ↦ by
      simp_rw [abs_mul]
      exact ((Equiv.subLeft (i : ℤ)).summable_iff.mpr hext).mul_left |x i|
    have htot : Summable (fun m : ℤ ↦ ∑ i : Fin n, |x i * extFilter h ((i : ℤ) - m)|) :=
      summable_finset_sum_fun fun i _ ↦ hlin i
    let B : ℝ := ∑' m : ℤ, ∑ i : Fin n, |x i * extFilter h ((i : ℤ) - m)|
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) (htot.mul_left B)
    have habs : |∑ i : Fin n, x i * extFilter h ((i : ℤ) - m)| ≤
        ∑ i : Fin n, |x i * extFilter h ((i : ℤ) - m)| := Finset.abs_sum_le_sum_abs _ _
    have hleB : ∑ i : Fin n, |x i * extFilter h ((i : ℤ) - m)| ≤ B :=
      htot.le_tsum m fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc
      (∑ i : Fin n, x i * extFilter h ((i : ℤ) - m)) ^ 2
          = |∑ i : Fin n, x i * extFilter h ((i : ℤ) - m)| *
              |∑ i : Fin n, x i * extFilter h ((i : ℤ) - m)| := by rw [← sq_abs, sq]
      _ ≤ B * ∑ i : Fin n, |x i * extFilter h ((i : ℤ) - m)| :=
            mul_le_mul (habs.trans hleB) habs (abs_nonneg _)
              (le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hleB)
  have hpos : 0 < (∑ i : Fin n, x i * extFilter h ((i : ℤ) - (i₀ : ℤ))) ^ 2 := by
    rw [hterm_eval]
    exact sq_pos_of_ne_zero (mul_ne_zero hxi₀ hh0)
  exact lt_of_lt_of_le hpos (hsum_sq.le_tsum (i₀ : ℤ) fun _ _ ↦ sq_nonneg _)

/-- Pre-windowed input sequence setting $u(t) = 0$ for negative time indices $t < 0$ and retaining
$u(t)$ for $t \ge 0$. -/
def prewindowedInput {Ω : Type*} (u : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  if t < 0 then 0 else u t ω

lemma prewindowedInput_def {Ω : Type*} (u : ℤ → Ω → ℝ) :
    prewindowedInput u = fun t ω ↦ if t < 0 then 0 else u t ω := rfl

@[simp, grind =]
lemma prewindowedInput_apply {Ω : Type*} (u : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    prewindowedInput u t ω = if t < 0 then 0 else u t ω := rfl

lemma prewindowedInput_of_neg {Ω : Type*} (u : ℤ → Ω → ℝ) {t : ℤ} (ht : t < 0) (ω : Ω) :
    prewindowedInput u t ω = 0 := by
  simp [prewindowedInput_apply, ht]

lemma prewindowedInput_of_nonneg {Ω : Type*} (u : ℤ → Ω → ℝ) {t : ℤ} (ht : 0 ≤ t) (ω : Ω) :
    prewindowedInput u t ω = u t ω := by
  simp [prewindowedInput_apply, not_lt.mpr ht]

lemma abs_prewindowedInput_le {Ω : Type*} (u : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    |prewindowedInput u t ω| ≤ |u t ω| := by
  rw [prewindowedInput_apply]
  split_ifs <;> simp

/-- Pre-windowed FIR regression design matrix $\Phi \in \mathbb{R}^{N \times n}$ whose row $t \in
\mathrm{Fin}\,N$ corresponds to sample time $t + 1 \in \{1, \dots, N\}$ and column $j \in
\mathrm{Fin}\,n$ to lag $j + 1 \in \{1, \dots, n\}$, with $u(s) = 0$ for $s < 0$. -/
def firDesignMatrix {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun (t : Fin N) (j : Fin n) ↦ prewindowedInput u ((t : ℤ) - (j : ℤ)) ω

lemma firDesignMatrix_def {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω) :
    firDesignMatrix n N u ω =
      Matrix.of fun (t : Fin N) (j : Fin n) ↦ prewindowedInput u ((t : ℤ) - (j : ℤ)) ω := rfl

@[simp, grind =]
lemma firDesignMatrix_apply {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω)
    (t : Fin N) (j : Fin n) :
    firDesignMatrix n N u ω t j = prewindowedInput u ((t : ℤ) - (j : ℤ)) ω := rfl

/-- Un-windowed stationary FIR regression design matrix $\Phi_{\mathrm{stat}} \in
\mathbb{R}^{N \times n}$ with entries $u(t - j)$ for $t \in \mathrm{Fin}\,N$ and
$j \in \mathrm{Fin}\,n$. -/
def stationaryDesignMatrix {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω) :
    Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun (t : Fin N) (j : Fin n) ↦ u ((t : ℤ) - (j : ℤ)) ω

lemma stationaryDesignMatrix_def {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω) :
    stationaryDesignMatrix n N u ω =
      Matrix.of fun (t : Fin N) (j : Fin n) ↦ u ((t : ℤ) - (j : ℤ)) ω := rfl

@[simp, grind =]
lemma stationaryDesignMatrix_apply {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω)
    (t : Fin N) (j : Fin n) :
    stationaryDesignMatrix n N u ω t j = u ((t : ℤ) - (j : ℤ)) ω := rfl

/-- Measurement-noise vector $V = [v(1), \dots, v(N)]^\top \in \mathbb{R}^N$. -/
def firNoiseVec {Ω : Type*} (N : ℕ) (v : ℤ → Ω → ℝ) (ω : Ω) : Fin N → ℝ :=
  fun (t : Fin N) ↦ v ((t : ℤ) + 1) ω

lemma firNoiseVec_def {Ω : Type*} (N : ℕ) (v : ℤ → Ω → ℝ) (ω : Ω) :
    firNoiseVec N v ω = fun (t : Fin N) ↦ v ((t : ℤ) + 1) ω := rfl

@[simp, grind =]
lemma firNoiseVec_apply {Ω : Type*} (N : ℕ) (v : ℤ → Ω → ℝ) (ω : Ω) (t : Fin N) :
    firNoiseVec N v ω t = v ((t : ℤ) + 1) ω := rfl

/-- Pre-windowed FIR output vector $Y = \Phi \theta_0 + V \in \mathbb{R}^N$. -/
def firOutputVec {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) (ω : Ω) :
    Fin N → ℝ :=
  (firDesignMatrix n N u ω) *ᵥ θ₀ + firNoiseVec N v ω

lemma firOutputVec_def {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) (ω : Ω) :
    firOutputVec n N u v θ₀ ω = (firDesignMatrix n N u ω) *ᵥ θ₀ + firNoiseVec N v ω := rfl

@[simp, grind =]
lemma firOutputVec_apply {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) (ω : Ω)
    (t : Fin N) :
    firOutputVec n N u v θ₀ ω t =
      ((firDesignMatrix n N u ω) *ᵥ θ₀) t + firNoiseVec N v ω t := rfl

/-- Entrywise scalar regression equation for the pre-windowed FIR output vector:
$Y_t = \sum_{j=0}^{n-1} \theta_{0, j} u_{\mathrm{pre}}(t - j) + v(t + 1)$. -/
theorem firOutputVec_eq_sum {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) (ω : Ω)
    (t : Fin N) :
    firOutputVec n N u v θ₀ ω t =
      ∑ j : Fin n, θ₀ j * prewindowedInput u ((t : ℤ) - (j : ℤ)) ω + v ((t : ℤ) + 1) ω := by
  simp only [firOutputVec_apply, Matrix.mulVec, dotProduct, firDesignMatrix_apply,
    firNoiseVec_apply, mul_comm]

/-- Stationary FIR output vector $Y_{\mathrm{stat}} = \Phi_{\mathrm{stat}} \theta_0 + V \in
\mathbb{R}^N$. -/
def stationaryOutputVec {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) (ω : Ω) :
    Fin N → ℝ :=
  (stationaryDesignMatrix n N u ω) *ᵥ θ₀ + firNoiseVec N v ω

lemma stationaryOutputVec_def {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) (ω : Ω) :
    stationaryOutputVec n N u v θ₀ ω =
      (stationaryDesignMatrix n N u ω) *ᵥ θ₀ + firNoiseVec N v ω := rfl

@[simp, grind =]
lemma stationaryOutputVec_apply {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    (ω : Ω) (t : Fin N) :
    stationaryOutputVec n N u v θ₀ ω t =
      ((stationaryDesignMatrix n N u ω) *ᵥ θ₀) t + firNoiseVec N v ω t := rfl

/-- Entrywise scalar regression equation for the stationary FIR output vector:
$Y_{\mathrm{stat}, t} = \sum_{j=0}^{n-1} \theta_{0, j} u(t - j) + v(t + 1)$. -/
theorem stationaryOutputVec_eq_sum {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    (ω : Ω) (t : Fin N) :
    stationaryOutputVec n N u v θ₀ ω t =
      ∑ j : Fin n, θ₀ j * u ((t : ℤ) - (j : ℤ)) ω + v ((t : ℤ) + 1) ω := by
  simp only [stationaryOutputVec_apply, Matrix.mulVec, dotProduct, stationaryDesignMatrix_apply,
    firNoiseVec_apply, mul_comm]

/-- For every sample index $t \in \mathrm{Fin}\,N$ with $n \le t + 1$ (equivalently $n - 1 \le t$),
row $t$ of `firDesignMatrix` coincides identically with row $t$ of `stationaryDesignMatrix`. -/
theorem firDesignMatrix_row_eq_stationaryDesignMatrix_of_le {Ω : Type*} {n N : ℕ}
    (u : ℤ → Ω → ℝ) (ω : Ω) {t : Fin N} (ht : n ≤ (t : ℕ) + 1) :
    firDesignMatrix n N u ω t = stationaryDesignMatrix n N u ω t := by
  ext j
  rw [firDesignMatrix_apply, stationaryDesignMatrix_apply, prewindowedInput_of_nonneg]
  have hj : (j : ℕ) < n := j.isLt
  omega

/-- Finite-boundary Gram difference matrix summing row differences over
$0 \le t < \min(N, n - 1)$. -/
def firGramBoundaryDiff {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    ∑ t ∈ Finset.range (min N (n - 1)),
      (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω * prewindowedInput u ((t : ℤ) - (j : ℤ)) ω -
        u ((t : ℤ) - (i : ℤ)) ω * u ((t : ℤ) - (j : ℤ)) ω)

lemma firGramBoundaryDiff_def {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω) :
    firGramBoundaryDiff n N u ω = Matrix.of fun (i j : Fin n) ↦
      ∑ t ∈ Finset.range (min N (n - 1)),
        (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω * prewindowedInput u ((t : ℤ) - (j : ℤ)) ω -
          u ((t : ℤ) - (i : ℤ)) ω * u ((t : ℤ) - (j : ℤ)) ω) := rfl

@[simp, grind =]
lemma firGramBoundaryDiff_apply {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (ω : Ω) (i j : Fin n) :
    firGramBoundaryDiff n N u ω i j =
      ∑ t ∈ Finset.range (min N (n - 1)),
        (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω * prewindowedInput u ((t : ℤ) - (j : ℤ)) ω -
          u ((t : ℤ) - (i : ℤ)) ω * u ((t : ℤ) - (j : ℤ)) ω) := rfl

/-- Finite-boundary cross-product difference vector summing over $0 \le t < \min(N, n - 1)$. -/
def firCrossBoundaryDiff {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (ω : Ω) : Fin n → ℝ :=
  fun (i : Fin n) ↦
    ∑ t ∈ Finset.range (min N (n - 1)),
      (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω) * v ((t : ℤ) + 1) ω

lemma firCrossBoundaryDiff_def {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (ω : Ω) :
    firCrossBoundaryDiff n N u v ω = fun (i : Fin n) ↦
      ∑ t ∈ Finset.range (min N (n - 1)),
        (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω) *
          v ((t : ℤ) + 1) ω := rfl

@[simp, grind =]
lemma firCrossBoundaryDiff_apply {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ) (ω : Ω) (i : Fin n) :
    firCrossBoundaryDiff n N u v ω i =
      ∑ t ∈ Finset.range (min N (n - 1)),
        (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω) *
          v ((t : ℤ) + 1) ω := rfl

/-- Exact Gram-matrix boundary decomposition: $\Phi^\top \Phi - \Phi_{\mathrm{stat}}^\top
\Phi_{\mathrm{stat}}$ equals `firGramBoundaryDiff n N u ω` (summing over at most $n - 1$ initial
rows). -/
theorem transpose_mul_firDesignMatrix_sub_stationary {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ)
    (ω : Ω) :
    (firDesignMatrix n N u ω)ᵀ * (firDesignMatrix n N u ω) -
        (stationaryDesignMatrix n N u ω)ᵀ * (stationaryDesignMatrix n N u ω) =
      firGramBoundaryDiff n N u ω := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
    firGramBoundaryDiff_apply]
  simp only [Matrix.transpose_apply, firDesignMatrix_apply, stationaryDesignMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun t : ℕ ↦ prewindowedInput u ((t : ℤ) - (i : ℤ)) ω *
        prewindowedInput u ((t : ℤ) - (j : ℤ)) ω -
      u ((t : ℤ) - (i : ℤ)) ω * u ((t : ℤ) - (j : ℤ)) ω)]
  have hsub : Finset.range (min N (n - 1)) ⊆ Finset.range N :=
    Finset.range_mono (min_le_left _ _)
  symm
  refine Finset.sum_subset hsub fun t htN hnot ↦ ?_
  have ht_ge : n ≤ t + 1 := by
    rw [Finset.mem_range] at hnot htN
    omega
  rw [prewindowedInput_of_nonneg u (by have := i.isLt; omega),
    prewindowedInput_of_nonneg u (by have := j.isLt; omega), sub_self]

/-- Once $N \ge n - 1$, `firGramBoundaryDiff n N u ω` is completely independent of $N$. -/
theorem firGramBoundaryDiff_eq_of_le {Ω : Type*} {n N : ℕ} (hN : n - 1 ≤ N) (u : ℤ → Ω → ℝ)
    (ω : Ω) :
    firGramBoundaryDiff n N u ω = firGramBoundaryDiff n (n - 1) u ω := by
  ext i j
  simp [firGramBoundaryDiff_apply, Nat.min_eq_right hN]

/-- Exact cross-product boundary decomposition: $\Phi^\top V - \Phi_{\mathrm{stat}}^\top V$ equals
`firCrossBoundaryDiff n N u v ω` (summing over at most $n - 1$ initial rows). -/
theorem transpose_firDesignMatrix_mulVec_sub_stationary {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ)
    (ω : Ω) :
    (firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω -
        (stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω =
      firCrossBoundaryDiff n N u v ω := by
  ext i
  rw [Pi.sub_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib,
    firCrossBoundaryDiff_apply]
  simp only [Matrix.transpose_apply, firDesignMatrix_apply, stationaryDesignMatrix_apply,
    firNoiseVec_apply, ← sub_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun t : ℕ ↦ (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω) *
      v ((t : ℤ) + 1) ω)]
  have hsub : Finset.range (min N (n - 1)) ⊆ Finset.range N :=
    Finset.range_mono (min_le_left _ _)
  symm
  refine Finset.sum_subset hsub fun t htN hnot ↦ ?_
  have ht_ge : n ≤ t + 1 := by
    rw [Finset.mem_range] at hnot htN
    omega
  rw [prewindowedInput_of_nonneg u (by have := i.isLt; omega), sub_self, zero_mul]

/-- Once $N \ge n - 1$, `firCrossBoundaryDiff n N u v ω` is completely independent of $N$. -/
theorem firCrossBoundaryDiff_eq_of_le {Ω : Type*} {n N : ℕ} (hN : n - 1 ≤ N) (u v : ℤ → Ω → ℝ)
    (ω : Ω) :
    firCrossBoundaryDiff n N u v ω = firCrossBoundaryDiff n (n - 1) u v ω := by
  ext i
  simp [firCrossBoundaryDiff_apply, Nat.min_eq_right hN]

private lemma holderTriple_two_mul_self {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.HolderTriple (2 * p) (2 * p) p := by
  refine ⟨?_⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp
  · have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Uniform in-$N$ $L^p$ bound ($1 \le p \le \infty$) on every entry of `firGramBoundaryDiff`: if
$\sup_t \|u(t)\|_{L^{2p}(P)} \le M$, then $\|(\mathrm{firGramBoundaryDiff})_{i, j}\|_{L^p(P)} \le
2 (n - 1) M^2$ for all $N \in \mathbb{N}$. -/
theorem eLpNorm_firGramBoundaryDiff_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p M : ℝ≥0∞} (hp : 1 ≤ p) (n N : ℕ) {u : ℤ → Ω → ℝ}
    (hmeas : ∀ t : ℤ, AEStronglyMeasurable (u t) P)
    (hbound : ∀ t : ℤ, eLpNorm (u t) (2 * p) P ≤ M) (i j : Fin n) :
    eLpNorm (fun ω ↦ firGramBoundaryDiff n N u ω i j) p P ≤
      2 * ((n - 1 : ℕ) : ℝ≥0∞) * M ^ 2 := by
  have htriple : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul_self hp
  have hpre_meas : ∀ t : ℤ, AEStronglyMeasurable (prewindowedInput u t) P := fun t ↦ by
    by_cases ht : t < 0
    · simp [prewindowedInput_def, ht, aestronglyMeasurable_const]
    · simp [prewindowedInput_def, ht, hmeas t]
  have hpre_bound : ∀ t : ℤ, eLpNorm (prewindowedInput u t) (2 * p) P ≤ M := fun t ↦
    le_trans (eLpNorm_mono (hpre_meas t) fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_prewindowedInput_le u t ω) (hbound t)
  have hp2 : ∀ a b : Ω → ℝ, AEStronglyMeasurable a P → AEStronglyMeasurable b P →
      eLpNorm a (2 * p) P ≤ M → eLpNorm b (2 * p) P ≤ M →
      eLpNorm (fun ω ↦ a ω * b ω) p P ≤ M ^ 2 := by
    intro a b ha hb haM hbM
    rw [sq]
    exact le_trans (eLpNorm_smul_le_mul_eLpNorm (r := p) ha hb) (mul_le_mul' haM hbM)
  have hterm : ∀ t : ℕ,
      eLpNorm (fun ω ↦ prewindowedInput u ((t : ℤ) - (i : ℤ)) ω *
          prewindowedInput u ((t : ℤ) - (j : ℤ)) ω -
        u ((t : ℤ) - (i : ℤ)) ω * u ((t : ℤ) - (j : ℤ)) ω) p P ≤ 2 * M ^ 2 := by
    intro t
    have h1 := hp2 (prewindowedInput u ((t : ℤ) - (i : ℤ)))
      (prewindowedInput u ((t : ℤ) - (j : ℤ)))
      (hpre_meas ((t : ℤ) - (i : ℤ))) (hpre_meas ((t : ℤ) - (j : ℤ)))
      (hpre_bound ((t : ℤ) - (i : ℤ))) (hpre_bound ((t : ℤ) - (j : ℤ)))
    have h2 := hp2 (u ((t : ℤ) - (i : ℤ))) (u ((t : ℤ) - (j : ℤ)))
      (hmeas ((t : ℤ) - (i : ℤ))) (hmeas ((t : ℤ) - (j : ℤ)))
      (hbound ((t : ℤ) - (i : ℤ))) (hbound ((t : ℤ) - (j : ℤ)))
    refine le_trans (eLpNorm_sub_le hp) ?_
    rw [two_mul]
    exact add_le_add h1 h2
  have hsum_eq : (fun ω ↦ firGramBoundaryDiff n N u ω i j) =
      ∑ t ∈ Finset.range (min N (n - 1)), fun ω ↦
        (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω * prewindowedInput u ((t : ℤ) - (j : ℤ)) ω -
          u ((t : ℤ) - (i : ℤ)) ω * u ((t : ℤ) - (j : ℤ)) ω) := by
    ext ω; simp [firGramBoundaryDiff_apply]
  rw [hsum_eq]
  refine le_trans (eLpNorm_sum_le hp) ?_
  calc
    (∑ t ∈ Finset.range (min N (n - 1)), eLpNorm _ p P)
        ≤ ∑ _t ∈ Finset.range (min N (n - 1)), (2 * M ^ 2) := Finset.sum_le_sum fun t _ ↦ hterm t
    _ = ((min N (n - 1) : ℕ) : ℝ≥0∞) * (2 * M ^ 2) := by simp
    _ ≤ ((n - 1 : ℕ) : ℝ≥0∞) * (2 * M ^ 2) := by
          gcongr
          exact min_le_right N (n - 1)
    _ = 2 * ((n - 1 : ℕ) : ℝ≥0∞) * M ^ 2 := by ring

/-- Uniform in-$N$ $L^p$ bound ($1 \le p \le \infty$) on every coordinate of
`firCrossBoundaryDiff`: if $\sup_t \|u(t)\|_{L^{2p}(P)} \le M_u$ and
$\sup_t \|v(t)\|_{L^{2p}(P)} \le M_v$, then
$\|(\mathrm{firCrossBoundaryDiff})_i\|_{L^p(P)} \le 2 (n - 1) M_u M_v$. -/
theorem eLpNorm_firCrossBoundaryDiff_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p Mu Mv : ℝ≥0∞} (hp : 1 ≤ p) (n N : ℕ) {u v : ℤ → Ω → ℝ}
    (hu_meas : ∀ t : ℤ, AEStronglyMeasurable (u t) P)
    (hv_meas : ∀ t : ℤ, AEStronglyMeasurable (v t) P)
    (hu_bound : ∀ t : ℤ, eLpNorm (u t) (2 * p) P ≤ Mu)
    (hv_bound : ∀ t : ℤ, eLpNorm (v t) (2 * p) P ≤ Mv) (i : Fin n) :
    eLpNorm (fun ω ↦ firCrossBoundaryDiff n N u v ω i) p P ≤
      2 * ((n - 1 : ℕ) : ℝ≥0∞) * Mu * Mv := by
  have htriple : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul_self hp
  have h2p : 1 ≤ 2 * p := le_trans hp (by rw [two_mul]; exact le_self_add)
  have hpre_meas : ∀ t : ℤ, AEStronglyMeasurable (prewindowedInput u t) P := fun t ↦ by
    by_cases ht : t < 0
    · simp [prewindowedInput_def, ht, aestronglyMeasurable_const]
    · simp [prewindowedInput_def, ht, hu_meas t]
  have hpre_bound : ∀ t : ℤ, eLpNorm (prewindowedInput u t) (2 * p) P ≤ Mu := fun t ↦
    le_trans (eLpNorm_mono (hpre_meas t) fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_prewindowedInput_le u t ω) (hu_bound t)
  have hterm : ∀ t : ℕ,
      eLpNorm (fun ω ↦ (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω) *
        v ((t : ℤ) + 1) ω) p P ≤ 2 * Mu * Mv := by
    intro t
    have hdiff_meas : AEStronglyMeasurable
        (fun ω ↦ prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω) P :=
      (hpre_meas _).sub (hu_meas _)
    have hdiff_bound : eLpNorm
        (fun ω ↦ prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω)
        (2 * p) P ≤ 2 * Mu := by
      refine le_trans (eLpNorm_sub_le (p := 2 * p) h2p) ?_
      have hadd := add_le_add (hpre_bound ((t : ℤ) - (i : ℤ))) (hu_bound ((t : ℤ) - (i : ℤ)))
      rwa [← two_mul] at hadd
    exact le_trans (eLpNorm_smul_le_mul_eLpNorm (p := 2 * p) (q := 2 * p) (r := p)
      hdiff_meas (hv_meas _)) (mul_le_mul' hdiff_bound (hv_bound _))
  have hsum_eq : (fun ω ↦ firCrossBoundaryDiff n N u v ω i) =
      ∑ t ∈ Finset.range (min N (n - 1)), fun ω ↦
        (prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω) *
          v ((t : ℤ) + 1) ω := by
    ext ω; simp [firCrossBoundaryDiff_apply]
  rw [hsum_eq]
  refine le_trans (eLpNorm_sum_le hp) ?_
  calc
    (∑ t ∈ Finset.range (min N (n - 1)), eLpNorm _ p P)
        ≤ ∑ _t ∈ Finset.range (min N (n - 1)), (2 * Mu * Mv) := Finset.sum_le_sum fun t _ ↦ hterm t
    _ = ((min N (n - 1) : ℕ) : ℝ≥0∞) * (2 * Mu * Mv) := by simp
    _ ≤ ((n - 1 : ℕ) : ℝ≥0∞) * (2 * Mu * Mv) := by
          gcongr
          exact min_le_right N (n - 1)
    _ = 2 * ((n - 1 : ℕ) : ℝ≥0∞) * Mu * Mv := by ring

end AutocovarianceAndDesign

/-! ### 2. FIR standing assumptions, covariance identities, coupling, and sharpness -/

section AssumptionsAndCoupling

private lemma eLpNorm_ofReal_le_of_integral_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} {q C : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal q) P)
    (hint : ∫ ω, |f ω| ^ q ∂P ≤ C) :
    eLpNorm f (ENNReal.ofReal q) P ≤ ENNReal.ofReal (C ^ (1 / q)) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hq)
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  have hpt : ∀ ω : Ω, ‖f ω‖ₑ ^ q = ENNReal.ofReal (|f ω| ^ q) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  simp_rw [hpt]
  have hint_abs : Integrable (fun ω ↦ |f ω| ^ q) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      hf.integrable_norm_rpow hq0 hqtop
  rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  have hint_nn : 0 ≤ ∫ ω, |f ω| ^ q ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrpow : ENNReal.ofReal (∫ ω, |f ω| ^ q ∂P) ^ (1 / q) =
      ENNReal.ofReal ((∫ ω, |f ω| ^ q ∂P) ^ (1 / q)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
  rw [hrpow]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hint_nn hint (by positivity))

/-- Standing filtered white-noise input condition: $u(t) = \sum_{k=0}^{\infty} h(k) e(t - k)$ with
$\sum_{k=0}^{\infty} |h(k)| < \infty$, i.i.d. zero-mean innovations $e(t)$ having variance
$\sigma_e^2 > 0$ and uniformly bounded $(4 + \delta)$-th absolute moments for some $\delta > 0$,
and strictly positive-definite $n \times n$ Toeplitz covariance matrix $\Sigma$. -/
structure IsFIRInputProcess {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (h : ℕ → ℝ)
    (e u : ℤ → Ω → ℝ) (σ_e_sq : ℝ) (P : Measure Ω) : Prop where
  /-- Absolute summability of the impulse-response filter $h$. -/
  summable_abs_filter : Summable (fun k : ℕ ↦ |h k|)
  /-- Causal linear filter representation $u(t) = \sum_{k=0}^{\infty} h(k) e(t - k)$. -/
  input_eq : ∀ t : ℤ, ∀ ω : Ω, u t ω = causalLinearProcess h e t ω
  /-- Mutual independence of the innovation sequence $e$. -/
  indep_innov : iIndepFun e P
  /-- Identical distribution of $e(t)$ and $e(0)$ across all $t \in \mathbb{Z}$. -/
  identDistrib_innov : ∀ t : ℤ, IdentDistrib (e t) (e 0) P P
  /-- Almost-everywhere measurability of each innovation $e(t)$. -/
  aemeasurable_innov : ∀ t : ℤ, AEMeasurable (e t) P
  /-- Zero mean of each innovation $e(t)$. -/
  mean_zero_innov : ∀ t : ℤ, ∫ ω, e t ω ∂P = 0
  /-- Strict positivity of the innovation variance $\sigma_e^2 > 0$. -/
  sigma_pos : 0 < σ_e_sq
  /-- Second moment $\mathbb{E}[e(t)^2] = \sigma_e^2$ for all $t \in \mathbb{Z}$. -/
  sq_integral_innov : ∀ t : ℤ, ∫ ω, (e t ω) ^ 2 ∂P = σ_e_sq
  /-- Uniformly bounded $(4 + \delta)$-th absolute moments of $e(t)$ for some $\delta > 0$. -/
  bounded_moment_four_add : ∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
    MemLp (e t) (ENNReal.ofReal (4 + δ)) P ∧ ∫ ω, |e t ω| ^ (4 + δ) ∂P ≤ C
  /-- Strict positive definiteness of the $n \times n$ Toeplitz input covariance matrix $\Sigma$. -/
  posDef_cov : (inputCovMatrix n σ_e_sq h).PosDef

lemma isFIRInputProcess_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {h : ℕ → ℝ}
    {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ} {P : Measure Ω} :
    IsFIRInputProcess n h e u σ_e_sq P ↔
      Summable (fun k : ℕ ↦ |h k|) ∧
      (∀ t : ℤ, ∀ ω : Ω, u t ω = causalLinearProcess h e t ω) ∧
      iIndepFun e P ∧
      (∀ t : ℤ, IdentDistrib (e t) (e 0) P P) ∧
      (∀ t : ℤ, AEMeasurable (e t) P) ∧
      (∀ t : ℤ, ∫ ω, e t ω ∂P = 0) ∧
      0 < σ_e_sq ∧
      (∀ t : ℤ, ∫ ω, (e t ω) ^ 2 ∂P = σ_e_sq) ∧
      (∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
        MemLp (e t) (ENNReal.ofReal (4 + δ)) P ∧ ∫ ω, |e t ω| ^ (4 + δ) ∂P ≤ C) ∧
      (inputCovMatrix n σ_e_sq h).PosDef :=
  ⟨fun H ↦ ⟨H.1, H.2, H.3, H.4, H.5, H.6, H.7, H.8, H.9, H.10⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

lemma isFIRInputProcess_def {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (h : ℕ → ℝ)
    (e u : ℤ → Ω → ℝ) (σ_e_sq : ℝ) (P : Measure Ω) :
    IsFIRInputProcess n h e u σ_e_sq P =
      (Summable (fun k : ℕ ↦ |h k|) ∧
      (∀ t : ℤ, ∀ ω : Ω, u t ω = causalLinearProcess h e t ω) ∧
      iIndepFun e P ∧
      (∀ t : ℤ, IdentDistrib (e t) (e 0) P P) ∧
      (∀ t : ℤ, AEMeasurable (e t) P) ∧
      (∀ t : ℤ, ∫ ω, e t ω ∂P = 0) ∧
      0 < σ_e_sq ∧
      (∀ t : ℤ, ∫ ω, (e t ω) ^ 2 ∂P = σ_e_sq) ∧
      (∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
        MemLp (e t) (ENNReal.ofReal (4 + δ)) P ∧ ∫ ω, |e t ω| ^ (4 + δ) ∂P ≤ C) ∧
      (inputCovMatrix n σ_e_sq h).PosDef) :=
  propext isFIRInputProcess_iff

/-- Standing measurement-noise condition: $v(t)$ is an i.i.d. zero-mean sequence with variance
$\sigma^2 > 0$ and uniformly bounded $(4 + \delta)$-th absolute moments for some $\delta > 0$. -/
structure IsFIRNoiseProcess {Ω : Type*} [MeasurableSpace Ω] (v : ℤ → Ω → ℝ)
    (σ_sq : ℝ) (P : Measure Ω) : Prop where
  /-- Mutual independence of the measurement-noise sequence $v$. -/
  indep_noise : iIndepFun v P
  /-- Identical distribution of $v(t)$ and $v(1)$ across all $t \in \mathbb{Z}$. -/
  identDistrib_noise : ∀ t : ℤ, IdentDistrib (v t) (v 1) P P
  /-- Almost-everywhere measurability of each noise variable $v(t)$. -/
  aemeasurable_noise : ∀ t : ℤ, AEMeasurable (v t) P
  /-- Zero mean of each noise variable $v(t)$. -/
  mean_zero_noise : ∀ t : ℤ, ∫ ω, v t ω ∂P = 0
  /-- Strict positivity of the noise variance $\sigma^2 > 0$. -/
  sigma_pos : 0 < σ_sq
  /-- Second moment $\mathbb{E}[v(t)^2] = \sigma^2$ for all $t \in \mathbb{Z}$. -/
  sq_integral_noise : ∀ t : ℤ, ∫ ω, (v t ω) ^ 2 ∂P = σ_sq
  /-- Uniformly bounded $(4 + \delta)$-th absolute moments of $v(t)$ for some $\delta > 0$. -/
  bounded_moment_four_add : ∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
    MemLp (v t) (ENNReal.ofReal (4 + δ)) P ∧ ∫ ω, |v t ω| ^ (4 + δ) ∂P ≤ C

lemma isFIRNoiseProcess_iff {Ω : Type*} [MeasurableSpace Ω] {v : ℤ → Ω → ℝ}
    {σ_sq : ℝ} {P : Measure Ω} :
    IsFIRNoiseProcess v σ_sq P ↔
      iIndepFun v P ∧
      (∀ t : ℤ, IdentDistrib (v t) (v 1) P P) ∧
      (∀ t : ℤ, AEMeasurable (v t) P) ∧
      (∀ t : ℤ, ∫ ω, v t ω ∂P = 0) ∧
      0 < σ_sq ∧
      (∀ t : ℤ, ∫ ω, (v t ω) ^ 2 ∂P = σ_sq) ∧
      (∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
        MemLp (v t) (ENNReal.ofReal (4 + δ)) P ∧ ∫ ω, |v t ω| ^ (4 + δ) ∂P ≤ C) :=
  ⟨fun H ↦ ⟨H.1, H.2, H.3, H.4, H.5, H.6, H.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

lemma isFIRNoiseProcess_def {Ω : Type*} [MeasurableSpace Ω] (v : ℤ → Ω → ℝ)
    (σ_sq : ℝ) (P : Measure Ω) :
    IsFIRNoiseProcess v σ_sq P =
      (iIndepFun v P ∧
      (∀ t : ℤ, IdentDistrib (v t) (v 1) P P) ∧
      (∀ t : ℤ, AEMeasurable (v t) P) ∧
      (∀ t : ℤ, ∫ ω, v t ω ∂P = 0) ∧
      0 < σ_sq ∧
      (∀ t : ℤ, ∫ ω, (v t ω) ^ 2 ∂P = σ_sq) ∧
      (∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
        MemLp (v t) (ENNReal.ofReal (4 + δ)) P ∧ ∫ ω, |v t ω| ^ (4 + δ) ∂P ≤ C)) :=
  propext isFIRNoiseProcess_iff

/-- Mutual independence between the finite-horizon input window $\{u(t)\}_{t=1-n}^{N-1}$ and the
measurement-noise window $\{v(t)\}_{t=1}^N$ for every sample horizon $N \in \mathbb{N}$. -/
def IsIndependentFIRInputNoise {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (u v : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ N : ℕ, IndepFun (fun ω (i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1)) ↦ u i ω)
    (fun ω (j : Set.Icc (1 : ℤ) (N : ℤ)) ↦ v j ω) P

lemma isIndependentFIRInputNoise_def {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (u v : ℤ → Ω → ℝ) (P : Measure Ω) :
    IsIndependentFIRInputNoise n u v P =
      ∀ N : ℕ, IndepFun (fun ω (i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1)) ↦ u i ω)
        (fun ω (j : Set.Icc (1 : ℤ) (N : ℤ)) ↦ v j ω) P := rfl

@[simp, grind =]
lemma isIndependentFIRInputNoise_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {u v : ℤ → Ω → ℝ} {P : Measure Ω} :
    IsIndependentFIRInputNoise n u v P ↔
      ∀ N : ℕ, IndepFun (fun ω (i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1)) ↦ u i ω)
        (fun ω (j : Set.Icc (1 : ℤ) (N : ℤ)) ↦ v j ω) P := Iff.rfl

/-- Pairwise independence corollary of `IsIndependentFIRInputNoise`: for every $i \ge 1 - n$ and
$j \ge 1$, $u(i)$ and $v(j)$ are independent random variables. -/
theorem IsIndependentFIRInputNoise.indepFun_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {u v : ℤ → Ω → ℝ} {P : Measure Ω} (hind : IsIndependentFIRInputNoise n u v P)
    {i j : ℤ} (hi : 1 - (n : ℤ) ≤ i) (hj : 1 ≤ j) :
    IndepFun (u i) (v j) P := by
  let N : ℕ := max (i + 1).toNat j.toNat
  have hiN : i ∈ Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) := by
    refine ⟨hi, ?_⟩
    have h1 : (i + 1).toNat ≤ N := le_max_left _ _
    omega
  have hjN : j ∈ Set.Icc (1 : ℤ) (N : ℤ) := by
    refine ⟨hj, ?_⟩
    have h2 : j.toNat ≤ N := le_max_right _ _
    omega
  exact (hind N).comp (measurable_pi_apply ⟨i, hiN⟩) (measurable_pi_apply ⟨j, hjN⟩)

/-- Boundedness of eighth moments of both innovation sequences $e(t)$ and $v(t)$ uniformly in
$t \in \mathbb{Z}$. -/
structure HasBoundedEighthMoments {Ω : Type*} [MeasurableSpace Ω]
    (e v : ℤ → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Uniform bound on eighth moments of $e(t)$. -/
  bounded_innov : ∃ C > 0, ∀ t : ℤ, MemLp (e t) 8 P ∧ ∫ ω, (e t ω) ^ 8 ∂P ≤ C
  /-- Uniform bound on eighth moments of $v(t)$. -/
  bounded_noise : ∃ C > 0, ∀ t : ℤ, MemLp (v t) 8 P ∧ ∫ ω, (v t ω) ^ 8 ∂P ≤ C

lemma hasBoundedEighthMoments_iff {Ω : Type*} [MeasurableSpace Ω]
    {e v : ℤ → Ω → ℝ} {P : Measure Ω} :
    HasBoundedEighthMoments e v P ↔
      (∃ C > 0, ∀ t : ℤ, MemLp (e t) 8 P ∧ ∫ ω, (e t ω) ^ 8 ∂P ≤ C) ∧
      (∃ C > 0, ∀ t : ℤ, MemLp (v t) 8 P ∧ ∫ ω, (v t ω) ^ 8 ∂P ≤ C) :=
  ⟨fun H ↦ ⟨H.1, H.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

lemma hasBoundedEighthMoments_def {Ω : Type*} [MeasurableSpace Ω]
    (e v : ℤ → Ω → ℝ) (P : Measure Ω) :
    HasBoundedEighthMoments e v P =
      ((∃ C > 0, ∀ t : ℤ, MemLp (e t) 8 P ∧ ∫ ω, (e t ω) ^ 8 ∂P ≤ C) ∧
      (∃ C > 0, ∀ t : ℤ, MemLp (v t) 8 P ∧ ∫ ω, (v t ω) ^ 8 ∂P ≤ C)) :=
  propext hasBoundedEighthMoments_iff

/-- Boundedness of sixteenth moments of both innovation sequences $e(t)$ and $v(t)$ uniformly in
$t \in \mathbb{Z}$. -/
structure HasBoundedSixteenthMoments {Ω : Type*} [MeasurableSpace Ω]
    (e v : ℤ → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Uniform bound on sixteenth moments of $e(t)$. -/
  bounded_innov : ∃ C > 0, ∀ t : ℤ, MemLp (e t) 16 P ∧ ∫ ω, (e t ω) ^ 16 ∂P ≤ C
  /-- Uniform bound on sixteenth moments of $v(t)$. -/
  bounded_noise : ∃ C > 0, ∀ t : ℤ, MemLp (v t) 16 P ∧ ∫ ω, (v t ω) ^ 16 ∂P ≤ C

lemma hasBoundedSixteenthMoments_iff {Ω : Type*} [MeasurableSpace Ω]
    {e v : ℤ → Ω → ℝ} {P : Measure Ω} :
    HasBoundedSixteenthMoments e v P ↔
      (∃ C > 0, ∀ t : ℤ, MemLp (e t) 16 P ∧ ∫ ω, (e t ω) ^ 16 ∂P ≤ C) ∧
      (∃ C > 0, ∀ t : ℤ, MemLp (v t) 16 P ∧ ∫ ω, (v t ω) ^ 16 ∂P ≤ C) :=
  ⟨fun H ↦ ⟨H.1, H.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

lemma hasBoundedSixteenthMoments_def {Ω : Type*} [MeasurableSpace Ω]
    (e v : ℤ → Ω → ℝ) (P : Measure Ω) :
    HasBoundedSixteenthMoments e v P =
      ((∃ C > 0, ∀ t : ℤ, MemLp (e t) 16 P ∧ ∫ ω, (e t ω) ^ 16 ∂P ≤ C) ∧
      (∃ C > 0, ∀ t : ℤ, MemLp (v t) 16 P ∧ ∫ ω, (v t ω) ^ 16 ∂P ≤ C)) :=
  propext hasBoundedSixteenthMoments_iff

/-- Boundedness of sixteenth moments on a probability space implies boundedness of eighth moments
via $x^8 \le 1 + x^{16}$ and $L^p$ monotonicity. -/
theorem HasBoundedSixteenthMoments.hasBoundedEighthMoments {Ω : Type*} [MeasurableSpace Ω]
    {e v : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h16 : HasBoundedSixteenthMoments e v P) :
    HasBoundedEighthMoments e v P := by
  have hstep : ∀ w : ℤ → Ω → ℝ,
      (∃ C > 0, ∀ t : ℤ, MemLp (w t) 16 P ∧ ∫ ω, (w t ω) ^ 16 ∂P ≤ C) →
      (∃ C > 0, ∀ t : ℤ, MemLp (w t) 8 P ∧ ∫ ω, (w t ω) ^ 8 ∂P ≤ C) := by
    rintro w ⟨C, hC, hw⟩
    refine ⟨C + 1, by positivity, fun t ↦ ?_⟩
    have hmem16 := (hw t).1
    have hmem8 : MemLp (w t) 8 P := hmem16.mono_exponent (by norm_num)
    refine ⟨hmem8, ?_⟩
    have hint8 : Integrable (fun ω ↦ (w t ω) ^ 8) P := by
      have h1 := hmem8.integrable_norm_pow (by norm_num)
      have hev : Even 8 := by decide
      simpa only [Real.norm_eq_abs, hev.pow_abs] using h1
    have hint16 : Integrable (fun ω ↦ (w t ω) ^ 16) P := by
      have h1 := hmem16.integrable_norm_pow (by norm_num)
      have hev : Even 16 := by decide
      simpa only [Real.norm_eq_abs, hev.pow_abs] using h1
    have hle : ∫ ω, (w t ω) ^ 8 ∂P ≤ ∫ ω, ((w t ω) ^ 16 + 1) ∂P := by
      refine integral_mono hint8 (hint16.add (integrable_const 1)) fun ω ↦ ?_
      nlinarith [sq_nonneg ((w t ω) ^ 8 - 1)]
    rw [integral_add hint16 (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      mul_one] at hle
    linarith [(hw t).2]
  exact ⟨hstep e h16.bounded_innov, hstep v h16.bounded_noise⟩

private lemma exists_moment_bound_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {w : ℤ → Ω → ℝ} (k : ℕ) (hk : Even k)
    (hgauss : ∃ B : ℝ≥0, ∀ t : ℤ, ∃ v : ℝ≥0, v ≤ B ∧ HasLaw (w t) (gaussianReal 0 v) P) :
    ∃ C > 0, ∀ t : ℤ, MemLp (w t) (k : ℝ≥0∞) P ∧ ∫ ω, (w t ω) ^ k ∂P ≤ C := by
  obtain ⟨B, hB⟩ := hgauss
  let M : ℝ := ∫ z : ℝ, z ^ k ∂gaussianReal 0 1
  have hM_nonneg : 0 ≤ M := integral_nonneg fun z ↦ hk.pow_nonneg z
  refine ⟨(B : ℝ) ^ (k / 2) * M + 1, by positivity, fun t ↦ ?_⟩
  obtain ⟨v, hvB, hlaw⟩ := hB t
  have hmem : MemLp (w t) (k : ℝ≥0∞) P := by
    have hid : MemLp (id : ℝ → ℝ) (k : ℝ≥0∞) (gaussianReal 0 v) :=
      memLp_id_gaussianReal' (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)
    have hident : IdentDistrib (w t) id P (gaussianReal 0 v) :=
      ⟨hlaw.aemeasurable, aemeasurable_id, by rw [hlaw.map_eq, Measure.map_id]⟩
    exact hident.symm.memLp_snd hid
  refine ⟨hmem, ?_⟩
  have hint_eq : ∫ ω, (w t ω) ^ k ∂P = ∫ x : ℝ, x ^ k ∂gaussianReal 0 v := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (continuous_pow k).aestronglyMeasurable]
  rw [hint_eq]
  have hscale : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) := by
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [hscale, integral_map (by fun_prop) (continuous_pow k).aestronglyMeasurable]
  obtain ⟨r, rfl⟩ := hk
  have hr2 : r + r = 2 * r := by ring
  rw [hr2]
  have hpow : ∀ z : ℝ, (Real.sqrt (v : ℝ) * z) ^ (2 * r) = (v : ℝ) ^ r * z ^ (2 * r) := fun z ↦ by
    rw [mul_pow, pow_mul, Real.sq_sqrt (NNReal.coe_nonneg v)]
  simp_rw [hpow]
  rw [integral_const_mul]
  have hdiv : (r + r) / 2 = r := by omega
  have hv_pow : (v : ℝ) ^ r ≤ (B : ℝ) ^ r :=
    pow_le_pow_left₀ (NNReal.coe_nonneg v) (NNReal.coe_le_coe.mpr hvB) r
  have hmul : (v : ℝ) ^ r * M ≤ (B : ℝ) ^ r * M :=
    mul_le_mul_of_nonneg_right hv_pow hM_nonneg
  have hM_eq : (∫ x : ℝ, x ^ (2 * r) ∂gaussianReal 0 1) = M := by
    simp [M, hr2]
  have hB_eq : (B : ℝ) ^ (2 * r / 2) = (B : ℝ) ^ r := by
    rw [Nat.mul_div_cancel_left r (by norm_num : 0 < 2)]
  rw [hM_eq, hB_eq]
  linarith

/-- Centered Gaussian sequences $e(t) \sim \mathcal{N}(0, v_e(t))$ and
$v(t) \sim \mathcal{N}(0, v_v(t))$ with uniformly bounded variances satisfy
`HasBoundedSixteenthMoments`. -/
theorem hasBoundedSixteenthMoments_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {e v : ℤ → Ω → ℝ} {P : Measure Ω}
    (he : ∃ Be : ℝ≥0, ∀ t : ℤ, ∃ ve : ℝ≥0, ve ≤ Be ∧ HasLaw (e t) (gaussianReal 0 ve) P)
    (hv : ∃ Bv : ℝ≥0, ∀ t : ℤ, ∃ vv : ℝ≥0, vv ≤ Bv ∧ HasLaw (v t) (gaussianReal 0 vv) P) :
    HasBoundedSixteenthMoments e v P :=
  ⟨exists_moment_bound_of_hasLaw_gaussian 16 (by decide) he,
    exists_moment_bound_of_hasLaw_gaussian 16 (by decide) hv⟩

/-- Centered Gaussian sequences $e(t) \sim \mathcal{N}(0, v_e(t))$ and
$v(t) \sim \mathcal{N}(0, v_v(t))$ with uniformly bounded variances satisfy
`HasBoundedEighthMoments`. -/
theorem hasBoundedEighthMoments_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {e v : ℤ → Ω → ℝ} {P : Measure Ω}
    (he : ∃ Be : ℝ≥0, ∀ t : ℤ, ∃ ve : ℝ≥0, ve ≤ Be ∧ HasLaw (e t) (gaussianReal 0 ve) P)
    (hv : ∃ Bv : ℝ≥0, ∀ t : ℤ, ∃ vv : ℝ≥0, vv ≤ Bv ∧ HasLaw (v t) (gaussianReal 0 vv) P) :
    HasBoundedEighthMoments e v P :=
  ⟨exists_moment_bound_of_hasLaw_gaussian 8 (by decide) he,
    exists_moment_bound_of_hasLaw_gaussian 8 (by decide) hv⟩

section InputProperties

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ}
  {σ_e_sq : ℝ} {P : Measure Ω}

/-- Every innovation sequence satisfying `IsFIRInputProcess` is weak white noise with variance
$\sigma_e^2$. -/
theorem IsFIRInputProcess.isWhiteNoise_innov [IsProbabilityMeasure P]
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    IsWhiteNoise e σ_e_sq P := by
  obtain ⟨δ, hδ, _, _, hmem⟩ := hu.bounded_moment_four_add
  have hL2 : ∀ t : ℤ, MemLp (e t) 2 P := fun t ↦ by
    refine (hmem t).1.mono_exponent ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hvar : ∀ t : ℤ, Var[e t; P] = σ_e_sq := fun t ↦ by
    rw [variance_eq_sub (hL2 t), hu.mean_zero_innov t]
    simp [Pi.pow_apply, hu.sq_integral_innov t]
  refine ⟨hL2, hu.mean_zero_innov, hvar, fun t s hts ↦ ?_⟩
  exact (hu.indep_innov.indepFun hts).covariance_eq_zero (hL2 t) (hL2 s)

/-- Under `IsFIRInputProcess`, there exist $\delta > 0$ and a finite $M < \infty$ such that
$\sup_t \|u(t)\|_{L^{4 + \delta}(P)} \le M$ and $u(t) \in L^{4 + \delta}(P)$ for all $t$. -/
theorem IsFIRInputProcess.exists_memLp_four_add (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    ∃ δ > 0, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t : ℤ,
      MemLp (u t) (ENNReal.ofReal (4 + δ)) P ∧
        eLpNorm (u t) (ENNReal.ofReal (4 + δ)) P ≤ M := by
  obtain ⟨δ, hδ, C, _, hmem⟩ := hu.bounded_moment_four_add
  let p : ℝ≥0∞ := ENNReal.ofReal (4 + δ)
  have hp1 : 1 ≤ p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let Me : ℝ≥0∞ := ENNReal.ofReal (C ^ (1 / (4 + δ)))
  have hMe_top : Me ≠ ⊤ := ENNReal.ofReal_ne_top
  have he_bound : ∀ t : ℤ, eLpNorm (e t) p P ≤ Me := fun t ↦
    eLpNorm_ofReal_le_of_integral_rpow_le (by linarith) (hmem t).1 (hmem t).2
  have he_meas : ∀ t : ℤ, AEStronglyMeasurable (e t) P := fun t ↦ (hmem t).1.aestronglyMeasurable
  let M : ℝ≥0∞ := (∑' k : ℕ, ENNReal.ofReal |h k|) * Me
  have hM_top : M ≠ ⊤ := ENNReal.mul_ne_top
    (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hu.summable_abs_filter]
        exact ENNReal.ofReal_ne_top) hMe_top
  refine ⟨δ, hδ, M, hM_top, fun t ↦ ?_⟩
  have hu_eq : u t = causalLinearProcess h e t := funext (hu.input_eq t)
  rw [hu_eq]
  exact ⟨memLp_causalLinearProcess_of_eLpNorm_le hp1 hMe_top hu.summable_abs_filter
    he_meas he_bound t,
    eLpNorm_causalLinearProcess_le hp1 hu.summable_abs_filter he_meas he_bound t⟩

/-- Under `IsFIRInputProcess`, $u(t) \in L^4(P)$ with a uniform $L^4$ norm bound across all
$t \in \mathbb{Z}$. -/
theorem IsFIRInputProcess.memLp_four [IsProbabilityMeasure P]
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (t : ℤ) :
    MemLp (u t) 4 P := by
  obtain ⟨δ, hδ, _, _, hmem⟩ := hu.exists_memLp_four_add
  refine (hmem t).1.mono_exponent ?_
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Under `IsFIRInputProcess`, $u(t) \in L^2(P)$ for all $t \in \mathbb{Z}$. -/
theorem IsFIRInputProcess.memLp_two [IsProbabilityMeasure P]
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (t : ℤ) :
    MemLp (u t) 2 P :=
  (hu.memLp_four t).mono_exponent (by norm_num)

/-- Zero-mean property $\mathbb{E}[u(t)] = 0$ of the filtered white-noise input process. -/
theorem IsFIRInputProcess.integral_input_eq_zero [IsProbabilityMeasure P]
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (t : ℤ) :
    ∫ ω, u t ω ∂P = 0 := by
  have hu_eq : u t = causalLinearProcess h e t := funext (hu.input_eq t)
  rw [hu_eq]
  exact hu.isWhiteNoise_innov.integral_causalLinearProcess_eq_zero hu.summable_abs_filter t

end InputProperties

/-- Exact lag-$\tau$ second-moment / autocovariance identity
$\mathbb{E}[X_t X_{t + \tau}] = \sigma_w^2 \sum_{k=0}^{\infty} h(k) h(k + |\tau|)$ for any causal
linear process $X_t = \sum_{k=0}^{\infty} h(k) w(t - k)$ driven by weak white noise $w$ with
$\sum_{k=0}^{\infty} |h(k)| < \infty$. -/
theorem integral_causalLinearProcess_mul_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℤ → Ω → ℝ} {σ_w_sq : ℝ}
    (hw : IsWhiteNoise w σ_w_sq P) {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|))
    (t τ : ℤ) :
    ∫ ω, causalLinearProcess h w t ω * causalLinearProcess h w (t + τ) ω ∂P =
      inputAutocovariance σ_w_sq h τ := by
  let S : ℤ → ℕ → Ω → ℝ := fun s M ω ↦ ∑ k ∈ Finset.range M, h k * w (s - (k : ℤ)) ω
  have hS_mem : ∀ s M, MemLp (S s M) 2 P := fun s M ↦ by
    have heq : S s M = ∑ k ∈ Finset.range M, fun ω ↦ h k * w (s - (k : ℤ)) ω := by
      ext ω; simp [S]
    rw [heq]
    exact memLp_finsetSum' _ fun k _ ↦ (hw.memLp (s - (k : ℤ))).const_mul (h k)
  have hX_mem : ∀ s, MemLp (causalLinearProcess h w s) 2 P :=
    fun s ↦ hw.memLp_causalLinearProcess hh s
  have heLp_lim : ∀ s : ℤ, Tendsto (fun M : ℕ ↦
      eLpNorm (S s M - causalLinearProcess h w s) 2 P) atTop (𝓝 0) := by
    intro s
    have hh2 : Summable (fun k : ℕ ↦ (h k) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (hh.mul_left (∑' j : ℕ, |h j|))
      have hle := hh.le_tsum k fun _ _ ↦ abs_nonneg _
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    have hbound : ∀ M : ℕ,
        eLpNorm (S s M - causalLinearProcess h w s) 2 P ≤
          (ENNReal.ofReal (σ_w_sq * ((∑' k : ℕ, (h k) ^ 2) -
            ∑ k ∈ Finset.range M, (h k) ^ 2))) ^ (1 / 2 : ℝ) := by
      intro M
      have hsub_mem : MemLp (S s M - causalLinearProcess h w s) 2 P :=
        (hS_mem s M).sub (hX_mem s)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hsub_mem.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
      have hpt : ∀ ω : Ω, ‖S s M ω - causalLinearProcess h w s ω‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal ((causalLinearProcess h w s ω - S s M ω) ^ 2) := fun ω ↦ by
        rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
        exact congrArg ENNReal.ofReal (by ring)
      simp_rw [hpt]
      let g : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal ((S s N ω - S s M ω) ^ 2)
      have hg_meas : ∀ N, AEMeasurable (g N) P := fun N ↦
        (((hS_mem s N).sub (hS_mem s M)).aemeasurable.pow_const 2).ennreal_ofReal
      have hae : (fun ω ↦ ENNReal.ofReal ((causalLinearProcess h w s ω - S s M ω) ^ 2)) =ᵐ[P]
          fun ω ↦ liminf (fun N ↦ g N ω) atTop := by
        filter_upwards [hw.ae_summable_mul_lag hh s] with ω hω
        have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal ((x - S s M ω) ^ 2)) :=
          ENNReal.continuous_ofReal.comp ((continuous_id.sub continuous_const).pow 2)
        exact ((hcont.tendsto _).comp hω.hasSum.tendsto_sum_nat).liminf_eq.symm
      have hev : ∀ᶠ N in atTop, ∫⁻ ω, g N ω ∂P ≤
          ENNReal.ofReal (σ_w_sq * ((∑' k : ℕ, (h k) ^ 2) -
            ∑ k ∈ Finset.range M, (h k) ^ 2)) := by
        filter_upwards [eventually_ge_atTop M] with N hMN
        let Δ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Ico M N, h k * w (s - (k : ℤ)) ω
        have hΔ_eq : (fun ω ↦ S s N ω - S s M ω) = Δ := by
          ext ω; exact (Finset.sum_Ico_eq_sub (fun k ↦ h k * w (s - (k : ℤ)) ω) hMN).symm
        have hΔ_mem : MemLp Δ 2 P := hΔ_eq ▸ ((hS_mem s N).sub (hS_mem s M))
        have hΔ_mean : ∫ ω, Δ ω ∂P = 0 := by
          simp only [Δ]
          rw [integral_finsetSum _ fun (k : ℕ) _ ↦
            ((hw.memLp (s - (k : ℤ))).const_mul (h k)).integrable one_le_two]
          exact Finset.sum_eq_zero fun k _ ↦ by
            rw [integral_const_mul, hw.integral_eq_zero, mul_zero]
        have hΔ_sq : ∫ ω, (Δ ω) ^ 2 ∂P = σ_w_sq * ∑ k ∈ Finset.Ico M N, (h k) ^ 2 := by
          have hv := variance_eq_sub hΔ_mem
          have hvar_sum : Var[fun ω ↦ ∑ j ∈ Finset.Ico M N, h j * w (s - (j : ℤ)) ω; P] =
              σ_w_sq * ∑ j ∈ Finset.Ico M N, (h j) ^ 2 :=
            IsWhiteNoise.variance_fun_sum_lag hw h (Finset.Ico M N) s
          change Var[Δ; P] = _ at hvar_sum
          rw [hΔ_mean, hvar_sum] at hv
          simpa [Pi.pow_apply] using hv.symm
        have htail : ∑ k ∈ Finset.Ico M N, (h k) ^ 2 ≤
            (∑' k : ℕ, (h k) ^ 2) - ∑ k ∈ Finset.range M, (h k) ^ 2 := by
          have hadd := Finset.sum_range_add_sum_Ico (fun k ↦ (h k) ^ 2) hMN
          have htot := hh2.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
          linarith
        have hg_int : ∫⁻ ω, g N ω ∂P = ENNReal.ofReal (∫ ω, (Δ ω) ^ 2 ∂P) := by
          have hgN : g N = fun ω ↦ ENNReal.ofReal ((Δ ω) ^ 2) := by
            ext ω; exact congrArg (fun x ↦ ENNReal.ofReal (x ^ 2)) (congrFun hΔ_eq ω)
          rw [hgN]
          exact (ofReal_integral_eq_lintegral_ofReal hΔ_mem.integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
        rw [hg_int, hΔ_sq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htail hw.sigmaSq_nonneg)
      have hlint : ∫⁻ ω, ENNReal.ofReal ((causalLinearProcess h w s ω - S s M ω) ^ 2) ∂P ≤
          ENNReal.ofReal (σ_w_sq * ((∑' k : ℕ, (h k) ^ 2) -
            ∑ k ∈ Finset.range M, (h k) ^ 2)) :=
        calc
          ∫⁻ ω, ENNReal.ofReal ((causalLinearProcess h w s ω - S s M ω) ^ 2) ∂P
              = ∫⁻ ω, liminf (fun N ↦ g N ω) atTop ∂P := lintegral_congr_ae hae
          _ ≤ liminf (fun N ↦ ∫⁻ ω, g N ω ∂P) atTop := lintegral_liminf_le' hg_meas
          _ ≤ liminf (fun _ ↦ ENNReal.ofReal (σ_w_sq * ((∑' k : ℕ, (h k) ^ 2) -
                ∑ k ∈ Finset.range M, (h k) ^ 2))) atTop := liminf_le_liminf hev
          _ = _ := liminf_const _
      exact ENNReal.rpow_le_rpow hlint (by positivity)
    have hrhs : Tendsto (fun M : ℕ ↦
        (ENNReal.ofReal (σ_w_sq * ((∑' k : ℕ, (h k) ^ 2) -
          ∑ k ∈ Finset.range M, (h k) ^ 2))) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun M : ℕ ↦ σ_w_sq * ((∑' k : ℕ, (h k) ^ 2) -
          ∑ k ∈ Finset.range M, (h k) ^ 2)) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = σ_w_sq * ((∑' k : ℕ, (h k) ^ 2) - ∑' k : ℕ, (h k) ^ 2) by ring]
        exact ((tendsto_const_nhds.sub hh2.hasSum.tendsto_sum_nat).const_mul σ_w_sq)
      have h0 : (ENNReal.ofReal 0) ^ (1 / 2 : ℝ) = 0 := by norm_num
      rw [← h0]
      exact ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto 0).comp hreal)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ zero_le) hbound
  have hnonneg_case : ∀ (s : ℤ) (d : ℕ),
      ∫ ω, causalLinearProcess h w s ω * causalLinearProcess h w (s + (d : ℤ)) ω ∂P =
        σ_w_sq * ∑' k : ℕ, h k * h (k + d) := by
    intro s d
    have hLp1 : Tendsto (fun M ↦ (hS_mem s M).toLp (S s M)) atTop
        (𝓝 ((hX_mem s).toLp (causalLinearProcess h w s))) := by
      rw [tendsto_iff_edist_tendsto_0]
      simpa only [Lp.edist_toLp_toLp] using heLp_lim s
    have hLp2 : Tendsto (fun M ↦ (hS_mem (s + (d : ℤ)) (M + d)).toLp (S (s + (d : ℤ)) (M + d)))
        atTop (𝓝 ((hX_mem (s + (d : ℤ))).toLp (causalLinearProcess h w (s + (d : ℤ))))) := by
      rw [tendsto_iff_edist_tendsto_0]
      simpa only [Lp.edist_toLp_toLp, Function.comp_def] using
        (heLp_lim (s + (d : ℤ))).comp (tendsto_add_atTop_nat d)
    have hinner_lim : Tendsto (fun M ↦ ∫ ω, S s M ω * S (s + (d : ℤ)) (M + d) ω ∂P) atTop
        (𝓝 (∫ ω, causalLinearProcess h w s ω * causalLinearProcess h w (s + (d : ℤ)) ω ∂P)) := by
      have heqM : ∀ M, inner ℝ ((hS_mem s M).toLp (S s M))
          ((hS_mem (s + (d : ℤ)) (M + d)).toLp (S (s + (d : ℤ)) (M + d))) =
          ∫ ω, S s M ω * S (s + (d : ℤ)) (M + d) ω ∂P := fun M ↦ by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(hS_mem s M).coeFn_toLp, (hS_mem (s + (d : ℤ)) (M + d)).coeFn_toLp]
          with ω h1 h2
        simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      have heqX : inner ℝ ((hX_mem s).toLp (causalLinearProcess h w s))
          ((hX_mem (s + (d : ℤ))).toLp (causalLinearProcess h w (s + (d : ℤ)))) =
          ∫ ω, causalLinearProcess h w s ω * causalLinearProcess h w (s + (d : ℤ)) ω ∂P := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(hX_mem s).coeFn_toLp, (hX_mem (s + (d : ℤ))).coeFn_toLp] with ω h1 h2
        simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      simpa only [heqM, heqX] using Filter.Tendsto.inner (𝕜 := ℝ) hLp1 hLp2
    have hM_eval : ∀ M : ℕ, ∫ ω, S s M ω * S (s + (d : ℤ)) (M + d) ω ∂P =
        σ_w_sq * ∑ k ∈ Finset.range M, h k * h (k + d) := by
      intro M
      have hprod_eq : (fun ω ↦ S s M ω * S (s + (d : ℤ)) (M + d) ω) =
          fun ω ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M + d),
            (h i * w (s - (i : ℤ)) ω) * (h j * w (s + (d : ℤ) - (j : ℤ)) ω) := by
        ext ω
        simp only [S, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hprod_eq]
      have hint_ij : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range (M + d),
          Integrable (fun ω ↦ (h i * w (s - (i : ℤ)) ω) * (h j * w (s + (d : ℤ) - (j : ℤ)) ω)) P :=
        fun i _ j _ ↦ ((hw.memLp _).const_mul _).integrable_mul ((hw.memLp _).const_mul _)
      rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint_ij i hi j hj,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_finsetSum _ fun j hj ↦ hint_ij i hi j hj, Finset.sum_eq_single (i + d)]
      · have heq_idx : s + (d : ℤ) - ((i + d : ℕ) : ℤ) = s - (i : ℤ) := by push_cast; ring
        rw [heq_idx, show (fun ω ↦ (h i * w (s - (i : ℤ)) ω) * (h (i + d) * w (s - (i : ℤ)) ω)) =
          fun ω ↦ (h i * h (i + d)) * (w (s - (i : ℤ)) ω) ^ 2 by ext ω; ring,
          integral_const_mul, hw.integral_sq_eq, mul_comm]
      · intro j _ hj_ne
        have hidx_ne : s - (i : ℤ) ≠ s + (d : ℤ) - (j : ℤ) := by omega
        rw [show (fun ω ↦ (h i * w (s - (i : ℤ)) ω) * (h j * w (s + (d : ℤ) - (j : ℤ)) ω)) =
          fun ω ↦ (h i * h j) * (w (s - (i : ℤ)) ω * w (s + (d : ℤ) - (j : ℤ)) ω) by ext ω; ring,
          integral_const_mul, hw.integral_mul_eq_zero hidx_ne, mul_zero]
      · intro hnot
        have hiM : i < M := Finset.mem_range.mp hi
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hrhs : Tendsto (fun M ↦ σ_w_sq * ∑ k ∈ Finset.range M, h k * h (k + d)) atTop
        (𝓝 (σ_w_sq * ∑' k : ℕ, h k * h (k + d))) :=
      (summable_mul_shift hh d).hasSum.tendsto_sum_nat.const_mul σ_w_sq
    simp_rw [hM_eval] at hinner_lim
    exact tendsto_nhds_unique hinner_lim hrhs
  rcases le_or_gt 0 τ with hτ | hτ
  · have heq : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg hτ).symm
    rw [heq, hnonneg_case t τ.natAbs, inputAutocovariance_apply, Int.natAbs_natCast]
  · have heq : t = (t + τ) + (τ.natAbs : ℤ) := by omega
    have hcomm : (fun ω ↦ causalLinearProcess h w t ω * causalLinearProcess h w (t + τ) ω) =
        fun ω ↦ causalLinearProcess h w (t + τ) ω *
          causalLinearProcess h w ((t + τ) + (τ.natAbs : ℤ)) ω := by
      ext ω; rw [← heq, mul_comm]
    rw [integral_congr_ae (ae_of_all _ fun ω ↦ congrFun hcomm ω),
      hnonneg_case (t + τ) τ.natAbs, inputAutocovariance_apply]

/-- Under `IsFIRInputProcess`, $\mathbb{E}[u(t) u(t + \tau)] = R_u(\tau)$ for all
$t, \tau \in \mathbb{Z}$. -/
theorem IsFIRInputProcess.integral_input_mul_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hu : IsFIRInputProcess n h e u σ_e_sq P) (t τ : ℤ) :
    ∫ ω, u t ω * u (t + τ) ω ∂P = inputAutocovariance σ_e_sq h τ := by
  simp_rw [hu.input_eq]
  exact integral_causalLinearProcess_mul_add_eq hu.isWhiteNoise_innov hu.summable_abs_filter t τ

/-- Under `IsFIRInputProcess`, for all $i, j \in \mathrm{Fin}\,n$,
$\mathbb{E}[u(i) u(j)] = \Sigma_{i, j}$, confirming $\Sigma = \mathrm{Cov}([u(0), \dots,
u(n - 1)]^\top)$. -/
theorem IsFIRInputProcess.integral_input_fin_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hu : IsFIRInputProcess n h e u σ_e_sq P) (i j : Fin n) :
    ∫ ω, u (i : ℤ) ω * u (j : ℤ) ω ∂P = inputCovMatrix n σ_e_sq h i j := by
  have heq : (j : ℤ) = (i : ℤ) + ((j : ℤ) - (i : ℤ)) := by ring
  rw [heq, hu.integral_input_mul_add_eq (i : ℤ) ((j : ℤ) - (i : ℤ)), inputCovMatrix_apply,
    show ((j : ℤ) - (i : ℤ)) = -((i : ℤ) - (j : ℤ)) by ring, inputAutocovariance_neg]

end AssumptionsAndCoupling

end Papers.arxiv_2112_10319.FIRLeastSquares
