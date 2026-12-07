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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Papers.arxiv_2112_10319.AsymptoticLemmas
public import Papers.arxiv_2112_10319.InputNoiseCoupling

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2112_10319.SampleAutocovariance
import Papers.arxiv_2112_10319.StochasticBounds

/-!
# Asymptotic Properties of FIR Least-Squares Building Blocks and Sample SNR

This module formalizes Section II Theorem 1 (eqs. (8a)–(14)) and Appendix B Lemma B.24 (sample
signal-to-noise ratio limit) of `arXiv:2112.10319v2` under standard Lean axioms, for both the
pre-windowed FIR design matrix $\Phi$ (`firDesignMatrix`) and the stationary FIR design matrix
$\Phi_{\mathrm{stat}}$ (`stationaryDesignMatrix`):

1. **Almost-sure building-block limits (eqs. (8a)–(8c), (12))**:
   $(\Phi^\top \Phi) / N \to \Sigma$, $(\Phi^\top V) / N \to 0$, and $(V^\top V) / N \to \sigma^2$
   almost surely, with $[\Sigma]_{i, j} = R_u(|i - j|)$.
2. **Sample noise-free output SNR limit (Lemma B.24)**:
   `firSampleSNR` and `stationarySampleSNR` converge almost surely to
   $(\theta_0^\top \Sigma \theta_0) / \sigma^2$.
3. **Explicit Bartlett matrix $C_\Gamma$ and joint Gaussian CLT (eqs. (9)–(14))**:
   explicit fourth-cumulant and Bartlett autocovariance matrix `gramAsymptoticCov` (on
   $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$ and flattened `gramAsymptoticCovFlat` on
   $\mathrm{Fin}\,(n^2)$ with floor/remainder lag formulas), joint convergence in distribution of
   $(\sqrt{N}(\Phi^\top \Phi / N - \Sigma), \sqrt{N}(\Phi^\top V / N), \sqrt{N}(V^\top V / N -
   \sigma^2))$ to $(\Gamma, \upsilon, \rho)$, Kronecker second-moment convergence
   $N \mathbb{E}[(\Phi^\top \Phi / N - \Sigma) \otimes (\Phi^\top \Phi / N - \Sigma)] \to C_\Gamma$,
   and all Gaussian covariance and uncorrelatedness identities (10a)–(10f).

## Source correspondence

- Section II, Theorem 1 (`\label{thm:as and d convergence for terms of ls estimator}`,
  lines 300–349; Appendix A.1, lines 594–898).
- Appendix B, Lemma B.24 (`\label{lemma:relationship between noise variance and snr for fir model}`,
  lines 1867–1889).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal Kronecker Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Almost-Sure Limits and Sample SNR (Theorem 1 Eqs. 8a–8c, 12; Lemma B.24) -/

section AlmostSureAndSNR

theorem inputCovMatrix_eq_abs (n : ℕ) (σ_e_sq : ℝ) (h : ℕ → ℝ) (i j : Fin n) :
    inputCovMatrix n σ_e_sq h i j = inputAutocovariance σ_e_sq h |(i : ℤ) - (j : ℤ)| := by
  rw [inputCovMatrix_apply, inputAutocovariance_apply, inputAutocovariance_apply, Int.natAbs_abs]

/-- The pointwise product of two `L^4` functions lies in `L^2`. -/
lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  hf.mul hg

private lemma memLp_four_of_four_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {w : ℤ → Ω → ℝ} (hw : ∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
      MemLp (w t) (ENNReal.ofReal (4 + δ)) P ∧ ∫ ω, |w t ω| ^ (4 + δ) ∂P ≤ C) :
    ∀ t : ℤ, MemLp (w t) 4 P := by
  obtain ⟨δ, hδ, _, _, hmom⟩ := hw; refine fun t ↦ (hmom t).1.mono_exponent ?_
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Innovation `L^4` membership and fourth-moment stationarity under `IsFIRInputProcess`. -/
lemma memLp_four_innov {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {h : ℕ → ℝ}
    {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    (∀ t : ℤ, MemLp (e t) 4 P) ∧ ∀ t : ℤ, ∫ ω, (e t ω) ^ 4 ∂P = ∫ ω, (e 0 ω) ^ 4 ∂P :=
  ⟨memLp_four_of_four_add hu.bounded_moment_four_add,
    fun t ↦ ((hu.identDistrib_innov t).comp (continuous_pow 4).measurable).integral_eq⟩

/-- Noise `L^4`/`L^2` membership and fourth-moment stationarity under `IsFIRNoiseProcess`. -/
lemma memLp_four_noise {Ω : Type*} [MeasurableSpace Ω] {v : ℤ → Ω → ℝ}
    {σ_sq : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hv : IsFIRNoiseProcess v σ_sq P) :
    (∀ t : ℤ, MemLp (v t) 4 P) ∧ (∀ t : ℤ, MemLp (v t) 2 P) ∧
      ∀ t : ℤ, ∫ ω, (v t ω) ^ 4 ∂P = ∫ ω, (v 1 ω) ^ 4 ∂P :=
  have h4 := memLp_four_of_four_add hv.bounded_moment_four_add
  ⟨h4, fun t ↦ (h4 t).mono_exponent (by norm_num),
    fun t ↦ ((hv.identDistrib_noise t).comp (continuous_pow 4).measurable).integral_eq⟩

/-- Reindex a sum over `Fin N` as a shifted integer `Finset.Icc 1 N` sum. -/
lemma fin_sum_eq_Icc_one {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℤ → α) :
    (∑ t : Fin N, f (t : ℤ)) = ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), f (k - 1) :=
  Finset.sum_bij (fun (t : Fin N) _ ↦ (t : ℤ) + 1)
    (fun t _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := t.isLt; omega⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨(k - 1).toNat, by have := Finset.mem_Icc.mp hk; omega⟩,
      Finset.mem_univ _, by have := Finset.mem_Icc.mp hk; simp only; omega⟩) (fun _ _ ↦ by simp)

/-- Reindex a sum over `Fin N` as a shifted natural `Finset.Icc 1 N` sum. -/
lemma fin_sum_eq_Icc_nat {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    (∑ t : Fin N, f (t : ℕ)) = ∑ k ∈ Finset.Icc 1 N, f (k - 1) :=
  Finset.sum_bij (fun (t : Fin N) _ ↦ (t : ℕ) + 1)
    (fun t _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := t.isLt; omega⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩,
      Finset.mem_univ _, by simp only; have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)

private lemma inv_sqrt_mul_nat (N : ℕ) : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have hs := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  conv_lhs => rhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private lemma sqrt_mul_inv_nat (N : ℕ) : Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ = (Real.sqrt (N : ℝ))⁻¹ := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have hs := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  conv_lhs => rhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg N), mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

private lemma mul_sqrt_mul_sqrt (a b : ℝ) (N : ℕ) :
    (Real.sqrt (N : ℝ) * a) * (Real.sqrt (N : ℝ) * b) = (N : ℝ) * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg N)]

private lemma inv_sqrt_mul_inv_sqrt (a b : ℝ) (N : ℕ) :
    ((Real.sqrt (N : ℝ))⁻¹ * a) * ((Real.sqrt (N : ℝ))⁻¹ * b) = (N : ℝ)⁻¹ * (a * b) := by
  rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- `(N : ℝ)⁻¹ → 0` as `N → ∞`. -/
lemma tendsto_inv_nat : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop

/-- `(Real.sqrt N)⁻¹ → 0` as `N → ∞`. -/
lemma tendsto_inv_sqrt_nat : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨Nat.ceil (max 0 b ^ 2), fun _ hN ↦ (le_max_right 0 b).trans
      ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le
        (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN))))⟩)

/-- An eventually constant process scaled by a sequence tending to `0` converges a.e. to `0`. -/
lemma tendstoAE_smul_const_after {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {N₀ : ℕ}
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {f : ℕ → Ω → E}
    (hf : ∀ N ≥ N₀, ∀ ω, f N ω = f N₀ ω) :
    TendstoAE (fun N ω ↦ a N • f N ω) (fun _ ↦ 0) P := by
  rw [tendstoAE_iff]; refine ae_of_all _ fun ω ↦ ?_
  have hlim := ha.smul_const (f N₀ ω); rw [zero_smul] at hlim
  exact hlim.congr' (by filter_upwards [eventually_ge_atTop N₀] with N hN; rw [hf N hN ω])

/-- **Almost-sure Gram matrix convergence (stationary design, Theorem 1 eq. (8a))**:
$(\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}}) / N \to \Sigma$ almost surely as
$N \to \infty$. -/
theorem tendstoAE_stationaryGram_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ •
      ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω))
      (fun _ ↦ inputCovMatrix n σ_e_sq h) P := by
  rw [tendstoAE_matrix_iff]; intro i j; obtain ⟨he_mem4, he_m4⟩ := memLp_four_innov hu
  let τ₁ : ℤ := (i : ℤ) + 1; let τ₂ : ℤ := (j : ℤ) + 1; let c_ij := inputCovMatrix n σ_e_sq h i j
  let s : ℤ → Ω → ℝ := fun t ω ↦ u (t - τ₁) ω * u (t - τ₂) ω - c_ij
  have hc_eq (t : ℤ) : ∫ ω', causalLinearProcess h e (t - τ₁) ω' *
      causalLinearProcess h e (t - τ₂) ω' ∂P = c_ij := by
    rw [show t - τ₂ = (t - τ₁) + ((i : ℤ) - (j : ℤ)) by dsimp [τ₁, τ₂]; ring,
      integral_causalLinearProcess_mul_add_eq hu.isWhiteNoise_innov hu.summable_abs_filter]; rfl
  have hs_bound (M : ℤ) (N : ℕ) (_ : 1 ≤ N) :
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)), s t ω) ^ 2 ∂P ≤
        (4 * (∑' k : ℕ, |h k|) ^ 4 * ∫ ω, (e 0 ω) ^ 4 ∂P) * (N : ℝ) := by
    simp_rw [show ∀ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)), s t ω) =
        ∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)), (causalLinearProcess h e (t - τ₁) ω *
          causalLinearProcess h e (t - τ₂) ω - ∫ ω', causalLinearProcess h e (t - τ₁) ω' *
          causalLinearProcess h e (t - τ₂) ω' ∂P) from fun ω ↦ Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [s]; rw [hu.input_eq, hu.input_eq, hc_eq t]]
    exact integral_sum_Icc_shift_linearProcess_mul_sub_sq_le hu.indep_innov hu.mean_zero_innov
      he_mem4 (fun t ↦ (he_m4 t).le) hu.summable_abs_filter M N τ₁ τ₂
  refine ((tendstoAE_avg_zero_of_shifted_sum_sq_le_int (fun _ ↦
    (memLp_two_mul_of_memLp_four (hu.memLp_four _) (hu.memLp_four _)).sub (memLp_const _))
    hs_bound).add (TendstoAE.const (fun _ ↦ c_ij) P)).congr_eventually
    (ae_of_all _ fun ω ↦ (eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    (Eventually.of_forall fun _ ↦ zero_add c_ij)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    stationaryDesignMatrix_apply, smul_eq_mul, Pi.sub_apply]
  rw [fin_sum_eq_Icc_one N (fun z ↦ u (z - (i : ℤ)) ω * u (z - (j : ℤ)) ω)]
  have hsum_s : ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), s k ω = (∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      u (k - 1 - (i : ℤ)) ω * u (k - 1 - (j : ℤ)) ω) - (N : ℝ) * c_ij := by
    simp_rw [show ∀ k : ℤ, s k ω = u (k - 1 - (i : ℤ)) ω * u (k - 1 - (j : ℤ)) ω - c_ij from
      fun k ↦ by dsimp [s, τ₁, τ₂]; ring_nf]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; simp
  change (N : ℝ)⁻¹ * (∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), s k ω) + c_ij = _; rw [hsum_s]
  field_simp [hN0]; ring

/-- **Almost-sure Gram matrix convergence (pre-windowed FIR design, Theorem 1 eq. (8a))**:
$(\Phi^\top \Phi) / N \to \Sigma$ almost surely as $N \to \infty$. -/
theorem tendstoAE_gram_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω))
      (fun _ ↦ inputCovMatrix n σ_e_sq h) P := by
  rw [tendstoAE_matrix_iff]; intro i j
  have hbd := tendstoAE_smul_const_after tendsto_inv_nat (P := P) (N₀ := n - 1)
    (f := fun N ω ↦ firGramBoundaryDiff n N u ω i j) fun N hN ω ↦ by
      rw [firGramBoundaryDiff_eq_of_le hN]
  refine (((tendstoAE_matrix_iff.mp (tendstoAE_stationaryGram_div_N hu)) i j).add
    hbd).congr_eventually (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_)
    (Eventually.of_forall fun _ ↦ add_zero _)
  have hd := congrArg (fun M ↦ M i j) (transpose_mul_firDesignMatrix_sub_stationary n N u ω)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hd ⊢; rw [← mul_add, ← hd]; ring

/-- **Almost-sure input-noise cross-product convergence (stationary design, Theorem 1 eq. (8b))**:
$(\Phi_{\mathrm{stat}}^\top V) / N \to 0$ almost surely as $N \to \infty$. -/
theorem tendstoAE_stationaryCross_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))
      (fun _ ↦ 0) P := by
  rw [tendstoAE_pi_iff]; intro j; obtain ⟨hv_mem4, hv_mem2, _⟩ := memLp_four_noise hv
  let s : ℕ → Ω → ℝ := fun k ω ↦ u ((k : ℤ) - 1 - (j : ℤ)) ω * v (k : ℤ) ω
  have hs_Lp : ∀ k ≥ 1, MemLp (s k) 2 P := fun _ _ ↦
    memLp_two_mul_of_memLp_four (hu.memLp_four _) (hv_mem4 _)
  have hs_bound (M N : ℕ) (_ : 1 ≤ N) :
      ∫ ω, (∑ k ∈ Finset.Icc (M + 1) (M + N), s k ω) ^ 2 ∂P ≤
        (inputAutocovariance σ_e_sq h 0 * σ_sq) * (N : ℝ) := by
    let T := Finset.Icc (M + 1) (M + N); have hj := j.isLt
    let Iu := Set.Icc (1 - (n : ℤ)) (((M + N : ℕ) : ℤ) - 1); let Iv := Set.Icc (1 : ℤ) (M + N : ℕ)
    have hint (a : ℕ) (ha : a ∈ T) (b : ℕ) (hb : b ∈ T) : Integrable (fun ω ↦
        (u ((a : ℤ) - 1 - (j : ℤ)) ω * u ((b : ℤ) - 1 - (j : ℤ)) ω) *
          (v (a : ℤ) ω * v (b : ℤ) ω)) P :=
      ((hs_Lp a (by have := (Finset.mem_Icc.mp ha).1; omega)).integrable_mul
        (hs_Lp b (by have := (Finset.mem_Icc.mp hb).1; omega))).congr
        (ae_of_all _ fun _ ↦ by dsimp [s]; ring)
    have hind_uv (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) :
        (fun ω ↦ u ((a : ℤ) - 1 - (j : ℤ)) ω * u ((b : ℤ) - 1 - (j : ℤ)) ω) ⟂ᵢ[P]
          (fun ω ↦ v (a : ℤ) ω * v (b : ℤ) ω) := by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hb
      exact (hind (M + N)).comp (by fun_prop : Measurable fun f : Iu → ℝ ↦
          f ⟨(a : ℤ) - 1 - (j : ℤ), by omega, by omega⟩ *
            f ⟨(b : ℤ) - 1 - (j : ℤ), by omega, by omega⟩)
        (by fun_prop : Measurable fun g : Iv → ℝ ↦
          g ⟨(a : ℤ), by omega, by omega⟩ * g ⟨(b : ℤ), by omega, by omega⟩)
    change ∫ ω, (∑ k ∈ T, s k ω) ^ 2 ∂P ≤ _
    rw [show (fun ω ↦ (∑ k ∈ T, s k ω) ^ 2) = fun ω ↦ ∑ a ∈ T, ∑ b ∈ T,
        (u ((a : ℤ) - 1 - (j : ℤ)) ω * u ((b : ℤ) - 1 - (j : ℤ)) ω) *
          (v (a : ℤ) ω * v (b : ℤ) ω) from funext fun ω ↦ by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by dsimp [s]; ring,
      integral_finsetSum T fun a ha ↦ integrable_finsetSum T (hint a ha)]
    have ha_eq (a : ℕ) (ha : a ∈ T) : (∫ ω, ∑ b ∈ T, (u ((a : ℤ) - 1 - (j : ℤ)) ω *
          u ((b : ℤ) - 1 - (j : ℤ)) ω) * (v (a : ℤ) ω * v (b : ℤ) ω) ∂P) =
        inputAutocovariance σ_e_sq h 0 * σ_sq := by
      rw [integral_finsetSum T (hint a ha), Finset.sum_eq_single a]
      · rw [(hind_uv a a ha ha).integral_fun_mul_eq_mul_integral
          ((hu.memLp_two _).aestronglyMeasurable.mul (hu.memLp_two _).aestronglyMeasurable)
          ((hv_mem2 _).aestronglyMeasurable.mul (hv_mem2 _).aestronglyMeasurable)]
        have hu0 := hu.integral_input_mul_add_eq ((a : ℤ) - 1 - (j : ℤ)) 0
        rw [add_zero] at hu0; rw [hu0, show (∫ ω, v (a : ℤ) ω * v (a : ℤ) ω ∂P) = σ_sq by
          simpa only [sq] using hv.sq_integral_noise (a : ℤ)]
      · intro b hb _
        rw [(hind_uv a b ha hb).integral_fun_mul_eq_mul_integral
            ((hu.memLp_two _).aestronglyMeasurable.mul (hu.memLp_two _).aestronglyMeasurable)
            ((hv_mem2 _).aestronglyMeasurable.mul (hv_mem2 _).aestronglyMeasurable),
          (hv.indep_noise.indepFun (by omega : (a : ℤ) ≠ (b : ℤ))).integral_fun_mul_eq_mul_integral
            (hv_mem2 _).aestronglyMeasurable (hv_mem2 _).aestronglyMeasurable,
          hv.mean_zero_noise (a : ℤ), zero_mul, mul_zero]
      · exact fun hnot ↦ absurd ha hnot
    rw [Finset.sum_congr rfl ha_eq, Finset.sum_const, nsmul_eq_mul,
      show (T.card : ℝ) = (N : ℝ) by simp only [T, Nat.card_Icc]; exact_mod_cast (by omega : _),
      mul_comm]
  refine (tendstoAE_avg_zero_of_shifted_sum_sq_le hs_Lp hs_bound).congr_eventually
    (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    stationaryDesignMatrix_apply, firNoiseVec_apply, smul_eq_mul]; congr 1
  rw [fin_sum_eq_Icc_nat N (fun r ↦ u ((r : ℤ) - (j : ℤ)) ω * v ((r : ℤ) + 1) ω)]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp [s]; rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega, sub_add_cancel]

/-- **Almost-sure input-noise cross-product convergence (pre-windowed design, Theorem 1 eq. (8b))**:
$(\Phi^\top V) / N \to 0$ almost surely as $N \to \infty$. -/
theorem tendstoAE_cross_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))
      (fun _ ↦ 0) P := by
  rw [tendstoAE_pi_iff]; intro j
  have hbd := tendstoAE_smul_const_after tendsto_inv_nat (P := P) (N₀ := n - 1)
    (f := fun N ω ↦ firCrossBoundaryDiff n N u v ω j) fun N hN ω ↦ by
      rw [firCrossBoundaryDiff_eq_of_le hN]
  refine (((tendstoAE_pi_iff.mp (tendstoAE_stationaryCross_div_N hu hv hind)) j).add
    hbd).congr_eventually (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_)
    (Eventually.of_forall fun _ ↦ add_zero _)
  have hd := congrFun (transpose_firDesignMatrix_mulVec_sub_stationary n N u v ω) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢; rw [← mul_add, ← hd]; ring

/-- **Almost-sure noise sample variance convergence (Theorem 1 eq. (8c))**:
$(V^\top V) / N \to \sigma^2$ almost surely as $N \to \infty$. -/
theorem tendstoAE_noise_sq_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℤ → Ω → ℝ} {σ_sq : ℝ} (hv : IsFIRNoiseProcess v σ_sq P) :
    TendstoAE (fun N ω ↦ dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ))
      (fun _ ↦ σ_sq) P := by
  obtain ⟨_, hv_mem2, _⟩ := memLp_four_noise hv
  refine (tendstoAE_avg_of_iid (X := fun k ω ↦ (v (k : ℤ) ω) ^ 2) (hv_mem2 1).integrable_sq
    (fun i j _ _ hij ↦ (hv.indep_noise.indepFun (by omega : (i : ℤ) ≠ (j : ℤ))).comp
      (continuous_pow 2).measurable (continuous_pow 2).measurable)
    (fun i _ ↦ (hv.identDistrib_noise (i : ℤ)).sq) (hv.sq_integral_noise 1)).congr_eventually
    (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
  congr 1; simp only [dotProduct, firNoiseVec_apply, ← sq]
  rw [fin_sum_eq_Icc_nat N (fun r ↦ (v ((r : ℤ) + 1) ω) ^ 2)]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; congr 2; omega

/-- Sample noise-free output signal-to-noise ratio (SNR) for the pre-windowed FIR model
(Appendix B, Lemma B.24):
$\mathrm{SNR}_N = \frac{\frac{1}{N - 1} \sum_{t=1}^N (X_t - \bar{X}_N)^2}{\sigma^2}$,
where $X = \Phi \theta_0$ and $\bar{X}_N = \frac{1}{N} \sum_{t=1}^N X_t$. -/
noncomputable def firSampleSNR {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    (σ_sq : ℝ) (ω : Ω) : ℝ :=
  (((N : ℝ) - 1)⁻¹ * ∑ t : Fin N, (((firDesignMatrix n N u ω) *ᵥ θ₀) t -
    (N : ℝ)⁻¹ * ∑ s : Fin N, ((firDesignMatrix n N u ω) *ᵥ θ₀) s) ^ 2) / σ_sq

lemma firSampleSNR_def {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) (σ_sq : ℝ) :
    firSampleSNR n N u θ₀ σ_sq = fun ω ↦ (((N : ℝ) - 1)⁻¹ * ∑ t : Fin N,
      (((firDesignMatrix n N u ω) *ᵥ θ₀) t -
        (N : ℝ)⁻¹ * ∑ s : Fin N, ((firDesignMatrix n N u ω) *ᵥ θ₀) s) ^ 2) / σ_sq := by rfl

@[simp, grind =] lemma firSampleSNR_apply {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    (σ_sq : ℝ) (ω : Ω) :
    firSampleSNR n N u θ₀ σ_sq ω = (((N : ℝ) - 1)⁻¹ * ∑ t : Fin N,
      (((firDesignMatrix n N u ω) *ᵥ θ₀) t -
        (N : ℝ)⁻¹ * ∑ s : Fin N, ((firDesignMatrix n N u ω) *ᵥ θ₀) s) ^ 2) / σ_sq := by rfl

/-- Sample noise-free output signal-to-noise ratio (SNR) for the stationary FIR design matrix
$\Phi_{\mathrm{stat}}$. -/
noncomputable def stationarySampleSNR {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    (σ_sq : ℝ) (ω : Ω) : ℝ :=
  (((N : ℝ) - 1)⁻¹ * ∑ t : Fin N, (((stationaryDesignMatrix n N u ω) *ᵥ θ₀) t -
    (N : ℝ)⁻¹ * ∑ s : Fin N, ((stationaryDesignMatrix n N u ω) *ᵥ θ₀) s) ^ 2) / σ_sq

lemma stationarySampleSNR_def {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    (σ_sq : ℝ) :
    stationarySampleSNR n N u θ₀ σ_sq = fun ω ↦ (((N : ℝ) - 1)⁻¹ * ∑ t : Fin N,
      (((stationaryDesignMatrix n N u ω) *ᵥ θ₀) t -
        (N : ℝ)⁻¹ * ∑ s : Fin N, ((stationaryDesignMatrix n N u ω) *ᵥ θ₀) s) ^ 2) / σ_sq := by rfl

@[simp, grind =] lemma stationarySampleSNR_apply {Ω : Type*} (n N : ℕ) (u : ℤ → Ω → ℝ)
    (θ₀ : Fin n → ℝ) (σ_sq : ℝ) (ω : Ω) :
    stationarySampleSNR n N u θ₀ σ_sq ω = (((N : ℝ) - 1)⁻¹ * ∑ t : Fin N,
      (((stationaryDesignMatrix n N u ω) *ᵥ θ₀) t -
        (N : ℝ)⁻¹ * ∑ s : Fin N, ((stationaryDesignMatrix n N u ω) *ᵥ θ₀) s) ^ 2) / σ_sq := by rfl

private lemma tendstoAE_shifted_input_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (d : ℤ) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ * ∑ t : Fin N, u ((t : ℤ) - d) ω) (fun _ ↦ 0) P := by
  let s : ℤ → Ω → ℝ := fun k ω ↦ u (k - 1 - d) ω
  let CR : ℝ := ∑' τ : ℤ, |inputAutocovariance σ_e_sq h τ|
  have hs_bound (M : ℤ) (N : ℕ) (_ : 1 ≤ N) :
      ∫ ω, (∑ k ∈ Finset.Icc (M + 1) (M + (N : ℤ)), s k ω) ^ 2 ∂P ≤ CR * (N : ℝ) := by
    let T := Finset.Icc (M + 1) (M + (N : ℤ))
    have hint : ∀ a ∈ T, ∀ b ∈ T, Integrable (fun ω ↦ s a ω * s b ω) P :=
      fun _ _ _ _ ↦ (hu.memLp_two _).integrable_mul (hu.memLp_two _)
    change ∫ ω, (∑ k ∈ T, s k ω) ^ 2 ∂P ≤ _
    have hsq_eq : (fun ω ↦ (∑ k ∈ T, s k ω) ^ 2) =
        fun ω ↦ ∑ a ∈ T, ∑ b ∈ T, s a ω * s b ω := by
      ext ω; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum T (fun b ↦ s b ω) (s a ω)
    rw [hsq_eq, integral_finsetSum T fun a ha ↦ integrable_finsetSum T (hint a ha)]
    have ha_le : ∀ a ∈ T, (∫ ω, ∑ b ∈ T, s a ω * s b ω ∂P) ≤ CR := fun a ha ↦ by
      rw [integral_finsetSum T (hint a ha)]
      refine (Finset.sum_le_sum fun b _ ↦ show ∫ ω, s a ω * s b ω ∂P ≤
          |inputAutocovariance σ_e_sq h (b - a)| from by
        dsimp [s]; rw [show b - 1 - d = (a - 1 - d) + (b - a) by ring,
          hu.integral_input_mul_add_eq]; exact le_abs_self _).trans ?_
      exact (((Equiv.subRight a).summable_iff.mpr
        (summable_abs_inputAutocovariance hu.summable_abs_filter σ_e_sq)).sum_le_tsum T
          fun _ _ ↦ abs_nonneg _).trans_eq
        (Equiv.tsum_eq (Equiv.subRight a) (fun τ ↦ |inputAutocovariance σ_e_sq h τ|))
    exact (Finset.sum_le_sum ha_le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, show (T.card : ℝ) = (N : ℝ) by simp [T], mul_comm])
  refine (tendstoAE_avg_zero_of_shifted_sum_sq_le_int (fun _ ↦ hu.memLp_two _)
    hs_bound).congr_eventually (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_)
    EventuallyEq.rfl
  congr 1; exact (fin_sum_eq_Icc_one N (fun z ↦ u (z - d) ω)).symm

private lemma tendstoAE_sampleSNR_of_gram_and_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (θ₀ : Fin n → ℝ) {σ_sq : ℝ} (hσ : σ_sq ≠ 0)
    (hgram : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω)) (fun _ ↦ S₀) P)
    (hmean : ∀ j : Fin n,
      TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ * ∑ t : Fin N, M N ω t j) (fun _ ↦ 0) P) :
    TendstoAE (fun N ω ↦ (((N : ℝ) - 1)⁻¹ * ∑ t : Fin N, (((M N ω) *ᵥ θ₀) t -
      (N : ℝ)⁻¹ * ∑ s : Fin N, ((M N ω) *ᵥ θ₀) s) ^ 2) / σ_sq)
      (fun _ ↦ dotProduct θ₀ (S₀ *ᵥ θ₀) / σ_sq) P := by
  have hN_ratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (1 - (N : ℝ)⁻¹)) atTop (𝓝 ((1 : ℝ) / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_inv_nat) (by norm_num)
    norm_num at h1; refine h1.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hN0]
  have hquad_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ dotProduct θ₀ (A *ᵥ θ₀)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hquad0 := tendstoAE_comp_of_continuousOn_ae (D := Set.univ)
    (fun _ _ ↦ hquad_cont.continuousAt) (by simp) hgram
  have hquad : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ * ∑ t : Fin N, ((M N ω) *ᵥ θ₀) t ^ 2)
      (fun _ ↦ dotProduct θ₀ (S₀ *ᵥ θ₀)) P := by
    refine hquad0.congr_eventually (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_)
      EventuallyEq.rfl
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
    calc ∑ i : Fin n, θ₀ i * ∑ j : Fin n, (∑ t : Fin N, M N ω t i * M N ω t j) * θ₀ j
        = ∑ t : Fin N, ∑ i : Fin n, ∑ j : Fin n, θ₀ i * ((M N ω t i * M N ω t j) * θ₀ j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ t : Fin N, (∑ i : Fin n, M N ω t i * θ₀ i) * (∑ j : Fin n, M N ω t j * θ₀ j) :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [tendstoAE_iff] at hquad ⊢
  filter_upwards [hquad, eventually_all.mpr fun j ↦ tendstoAE_iff.mp (hmean j)]
    with ω hω_quad hω_mean
  have hXbar : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, ((M N ω) *ᵥ θ₀) s)
      atTop (𝓝 0) := by
    have heq (N : ℕ) : (N : ℝ)⁻¹ * ∑ s : Fin N, ((M N ω) *ᵥ θ₀) s =
        ∑ j : Fin n, θ₀ j * ((N : ℝ)⁻¹ * ∑ s : Fin N, M N ω s j) := by
      simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]; ring
    simp_rw [heq]; simpa using tendsto_finsetSum Finset.univ fun j _ ↦ (hω_mean j).const_mul _
  have hnum := hN_ratio.mul (hω_quad.sub (hXbar.pow 2))
  rw [zero_pow two_ne_zero, sub_zero, one_mul] at hnum
  refine (hnum.div tendsto_const_nhds hσ).congr' ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  set X := (M N ω) *ᵥ θ₀; let m := (N : ℝ)⁻¹ * ∑ s : Fin N, X s
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by have : (2 : ℝ) ≤ N := mod_cast hN; linarith)
  have hsum_sq : (∑ t : Fin N, (X t - m) ^ 2) = (∑ t : Fin N, (X t) ^ 2) - (N : ℝ) * m ^ 2 := by
    simp_rw [show ∀ t : Fin N, (X t - m) ^ 2 = ((X t) ^ 2 - 2 * m * X t) + m ^ 2 from
      fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      show (∑ s : Fin N, X s) = (N : ℝ) * m by dsimp [m]; field_simp [hN0],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  change (((N : ℝ) / ((N : ℝ) - 1)) * ((N : ℝ)⁻¹ * (∑ t : Fin N, (X t) ^ 2) - m ^ 2)) / σ_sq =
    (((N : ℝ) - 1)⁻¹ * ∑ t : Fin N, (X t - m) ^ 2) / σ_sq
  rw [hsum_sq]; field_simp [hN0, hN1]

/-- **Almost-sure sample SNR limit (stationary design, Appendix B Lemma B.24)**:
under `IsFIRInputProcess n h e u σ_e_sq P` and $\sigma^2 \neq 0$,
`stationarySampleSNR n N u θ₀ σ_sq` converges almost surely to
$(\theta_0^\top \Sigma \theta_0) / \sigma^2$. -/
theorem tendstoAE_stationarySampleSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (θ₀ : Fin n → ℝ) (hσ : σ_sq ≠ 0) :
    TendstoAE (fun N ↦ stationarySampleSNR n N u θ₀ σ_sq)
      (fun _ ↦ dotProduct θ₀ (inputCovMatrix n σ_e_sq h *ᵥ θ₀) / σ_sq) P :=
  tendstoAE_sampleSNR_of_gram_and_mean θ₀ hσ (tendstoAE_stationaryGram_div_N hu) fun j ↦ by
    simpa only [stationaryDesignMatrix_apply] using tendstoAE_shifted_input_mean hu (j : ℤ)

/-- **Almost-sure sample SNR limit (pre-windowed FIR design, Appendix B Lemma B.24)**:
under `IsFIRInputProcess n h e u σ_e_sq P` and $\sigma^2 \neq 0$,
`firSampleSNR n N u θ₀ σ_sq` converges almost surely to
$(\theta_0^\top \Sigma \theta_0) / \sigma^2$. -/
theorem tendstoAE_firSampleSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (θ₀ : Fin n → ℝ) (hσ : σ_sq ≠ 0) :
    TendstoAE (fun N ↦ firSampleSNR n N u θ₀ σ_sq)
      (fun _ ↦ dotProduct θ₀ (inputCovMatrix n σ_e_sq h *ᵥ θ₀) / σ_sq) P := by
  refine tendstoAE_sampleSNR_of_gram_and_mean θ₀ hσ (tendstoAE_gram_div_N hu) fun j ↦ ?_
  let bd : ℕ → Ω → ℝ := fun N ω ↦ ∑ t ∈ Finset.range (min N (n - 1)),
    (prewindowedInput u ((t : ℤ) - (j : ℤ)) ω - u ((t : ℤ) - (j : ℤ)) ω)
  have hbd := tendstoAE_smul_const_after tendsto_inv_nat (P := P) (N₀ := n - 1) (f := bd)
    fun N hN ω ↦ by simp [bd, Nat.min_eq_right hN]
  refine ((tendstoAE_shifted_input_mean hu (j : ℤ)).add hbd).congr_eventually
    (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun _ ↦ add_zero _)
  simp only [smul_eq_mul, firDesignMatrix_apply]; rw [← mul_add]; congr 1
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ u ((t : ℤ) - (j : ℤ)) ω),
    Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ prewindowedInput u ((t : ℤ) - (j : ℤ)) ω)]
  have hdiff : (∑ t ∈ Finset.range N,
      (prewindowedInput u ((t : ℤ) - (j : ℤ)) ω - u ((t : ℤ) - (j : ℤ)) ω)) = bd N ω := by
    symm; refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun t htN hnot ↦ ?_
    rw [Finset.mem_range] at htN hnot
    rw [prewindowedInput_of_nonneg u (by have := j.isLt; omega), sub_self]
  linarith [Finset.sum_sub_distrib (s := Finset.range N)
    (f := fun t : ℕ ↦ prewindowedInput u ((t : ℤ) - (j : ℤ)) ω)
    (g := fun t : ℕ ↦ u ((t : ℤ) - (j : ℤ)) ω)]

end AlmostSureAndSNR

/-! ### 2. Explicit Bartlett Matrix $C_\Gamma$, Block Covariance $Q_s$, and Vectorization -/

section BartlettAndCarriers

/-- Sign-invariance of the two-sided Bartlett autocovariance series: because
$R_u(-\tau) = R_u(\tau)$, the Bartlett series at signed lags $(\tau, \tau')$ coincides
identically with the Bartlett series at $(|\tau|, |\tau'|)$. -/
theorem bartlett_sum_abs_eq (σ_e_sq : ℝ) (h : ℕ → ℝ) (τ τ' : ℤ) :
    let γ := inputAutocovariance σ_e_sq h
    (∑' m : ℤ, (γ m * γ (m + τ - τ') + γ (m + τ) * γ (m - τ'))) =
      ∑' m : ℤ, (γ m * γ (m + |τ| - |τ'|) + γ (m + |τ|) * γ (m - |τ'|)) := by
  intro γ
  have hnegL (a b : ℤ) : (∑' m : ℤ, (γ m * γ (m + -a - b) + γ (m + -a) * γ (m - b))) =
      ∑' m : ℤ, (γ m * γ (m + a - b) + γ (m + a) * γ (m - b)) := by
    rw [← Equiv.tsum_eq (Equiv.addLeft a) _]; refine tsum_congr fun r ↦ ?_
    change γ (a + r) * γ (a + r + -a - b) + γ (a + r + -a) * γ (a + r - b) = _
    rw [show a + r + -a - b = r - b by ring, show a + r + -a = r by ring,
      show a + r - b = r + a - b by ring, show a + r = r + a by ring]; ring
  have hnegR (a b : ℤ) : (∑' m : ℤ, (γ m * γ (m + a - -b) + γ (m + a) * γ (m - -b))) =
      ∑' m : ℤ, (γ m * γ (m + a - b) + γ (m + a) * γ (m - b)) := by
    rw [← Equiv.tsum_eq (Equiv.subLeft (-a)) _]; refine tsum_congr fun r ↦ ?_
    change γ (-a - r) * γ (-a - r + a - -b) + γ (-a - r + a) * γ (-a - r - -b) =
      γ r * γ (r + a - b) + γ (r + a) * γ (r - b)
    have hneg : ∀ τ : ℤ, γ (-τ) = γ τ := inputAutocovariance_neg σ_e_sq h
    rw [show -a - r + a - -b = -(r - b) by ring, show -a - r + a = -r by ring,
      show -a - r - -b = -(r + a - b) by ring, show -a - r = -(r + a) by ring]
    simp_rw [hneg]; ring
  have h1 : (∑' m : ℤ, (γ m * γ (m + τ - τ') + γ (m + τ) * γ (m - τ'))) =
      ∑' m : ℤ, (γ m * γ (m + |τ| - τ') + γ (m + |τ|) * γ (m - τ')) := by
    rcases le_or_gt 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ]
    · rw [abs_of_neg hτ, ← hnegL (-τ) τ', neg_neg]
  rw [h1]; rcases le_or_gt 0 τ' with hτ' | hτ'
  · rw [abs_of_nonneg hτ']
  · rw [abs_of_neg hτ', ← hnegR |τ| (-τ'), neg_neg]

/-- Explicit Kronecker asymptotic covariance matrix
$C_\Gamma = \mathbb{E}[\Gamma \otimes \Gamma] \in \mathbb{R}^{(n \times n) \times (n \times n)}$
of the scaled Gram fluctuation $\Gamma = \lim_{N \to \infty} \sqrt{N}(\Phi^\top \Phi / N - \Sigma)$
(Theorem 1, eqs. (10a), (13)–(14)), where `ε_e` is the fourth-moment ratio
$\mathbb{E}[e(t)^4] / \sigma_e^4$. -/
noncomputable def gramAsymptoticCov (n : ℕ) (σ_e_sq ε_e : ℝ) (h : ℕ → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun (p q : Fin n × Fin n) ↦
    let γ := inputAutocovariance σ_e_sq h
    let k : ℤ := |(p.1 : ℤ) - (q.1 : ℤ)|; let l : ℤ := |(p.2 : ℤ) - (q.2 : ℤ)|
    (ε_e - 3) * γ k * γ l + ∑' τ : ℤ, (γ τ * γ (τ + k - l) + γ (τ + k) * γ (τ - l))

lemma gramAsymptoticCov_def (n : ℕ) (σ_e_sq ε_e : ℝ) (h : ℕ → ℝ) :
    gramAsymptoticCov n σ_e_sq ε_e h = Matrix.of fun (p q : Fin n × Fin n) ↦
      let γ := inputAutocovariance σ_e_sq h
      let k : ℤ := |(p.1 : ℤ) - (q.1 : ℤ)|; let l : ℤ := |(p.2 : ℤ) - (q.2 : ℤ)|
      (ε_e - 3) * γ k * γ l + ∑' τ : ℤ, (γ τ * γ (τ + k - l) + γ (τ + k) * γ (τ - l)) := by rfl

@[simp, grind =] lemma gramAsymptoticCov_apply (n : ℕ) (σ_e_sq ε_e : ℝ) (h : ℕ → ℝ)
    (p q : Fin n × Fin n) :
    gramAsymptoticCov n σ_e_sq ε_e h p q =
      (ε_e - 3) * inputAutocovariance σ_e_sq h |(p.1 : ℤ) - (q.1 : ℤ)| *
          inputAutocovariance σ_e_sq h |(p.2 : ℤ) - (q.2 : ℤ)| +
        ∑' τ : ℤ, (inputAutocovariance σ_e_sq h τ * inputAutocovariance σ_e_sq h
            (τ + |(p.1 : ℤ) - (q.1 : ℤ)| - |(p.2 : ℤ) - (q.2 : ℤ)|) +
          inputAutocovariance σ_e_sq h (τ + |(p.1 : ℤ) - (q.1 : ℤ)|) *
            inputAutocovariance σ_e_sq h (τ - |(p.2 : ℤ) - (q.2 : ℤ)|)) := by rfl

/-- Signed-lag representation of `gramAsymptoticCov` matching Lemma B.18 at lags
$\tau_1 = p_1 - q_1$ and $\tau_2 = p_2 - q_2$. -/
theorem gramAsymptoticCov_eq_signed (n : ℕ) (σ_e_sq ε_e : ℝ) (h : ℕ → ℝ) (p q : Fin n × Fin n) :
    let γ := inputAutocovariance σ_e_sq h
    let τ₁ : ℤ := (p.1 : ℤ) - (q.1 : ℤ); let τ₂ : ℤ := (p.2 : ℤ) - (q.2 : ℤ)
    gramAsymptoticCov n σ_e_sq ε_e h p q =
      (ε_e - 3) * γ τ₁ * γ τ₂ + ∑' τ : ℤ, (γ τ * γ (τ + τ₁ - τ₂) + γ (τ + τ₁) * γ (τ - τ₂)) := by
  intro γ τ₁ τ₂
  have habs (d : ℤ) : γ |d| = γ d := by
    change inputAutocovariance σ_e_sq h |d| = inputAutocovariance σ_e_sq h d
    rw [inputAutocovariance_apply, inputAutocovariance_apply, Int.natAbs_abs]
  rw [gramAsymptoticCov_apply]
  change (ε_e - 3) * γ |τ₁| * γ |τ₂| +
      (∑' τ : ℤ, (γ τ * γ (τ + |τ₁| - |τ₂|) + γ (τ + |τ₁|) * γ (τ - |τ₂|))) = _
  rw [habs τ₁, habs τ₂, ← bartlett_sum_abs_eq σ_e_sq h τ₁ τ₂]

/-- Flattened $n^2 \times n^2$ matrix representation of $C_\Gamma$ indexed by
`Fin (n * n)` via `finProdFinEquiv` (row-major Kronecker ordering $r = p_1 n + p_2$). -/
noncomputable def gramAsymptoticCovFlat (n : ℕ) (σ_e_sq ε_e : ℝ) (h : ℕ → ℝ) :
    Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (gramAsymptoticCov n σ_e_sq ε_e h)

lemma gramAsymptoticCovFlat_def (n : ℕ) (σ_e_sq ε_e : ℝ) (h : ℕ → ℝ) :
    gramAsymptoticCovFlat n σ_e_sq ε_e h =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (gramAsymptoticCov n σ_e_sq ε_e h) := by rfl

@[simp, grind =] lemma gramAsymptoticCovFlat_apply (n : ℕ) (σ_e_sq ε_e : ℝ) (h : ℕ → ℝ)
    (r c : Fin (n * n)) :
    gramAsymptoticCovFlat n σ_e_sq ε_e h r c =
      gramAsymptoticCov n σ_e_sq ε_e h (finProdFinEquiv.symm r) (finProdFinEquiv.symm c) := by rfl

private lemma int_floor_nat_div {n : ℕ} (hn : 0 < n) (a : ℕ) :
    Int.floor ((a : ℝ) / (n : ℝ)) = ((a / n : ℕ) : ℤ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨(le_div_iff₀ hn_pos).mpr (by exact_mod_cast Nat.div_mul_le_self a n),
    (div_lt_iff₀ hn_pos).mpr ?_⟩
  have h1 := Nat.div_add_mod a n; have h2 := Nat.mod_lt a hn
  exact_mod_cast (by nlinarith : a < (a / n + 1) * n)

/-- **Explicit 1-indexed floor/remainder entry representation of $C_\Gamma$
(Theorem 1, eqs. (13)–(14))**: for 0-indexed `r, c : Fin (n * n)` corresponding to 1-indexed
$i = r + 1$ and $j = c + 1$ in $\{1, \dots, n^2\}$, $[C_\Gamma]_{i, j}$ is given verbatim by
$k = |\lfloor (i - 1) / n \rfloor - \lfloor (j - 1) / n \rfloor|$ and
$l = |i - j - \lfloor (i - 1) / n \rfloor n + \lfloor (j - 1) / n \rfloor n|$. -/
theorem gramAsymptoticCovFlat_eq_floor (n : ℕ) (σ_e_sq ε_e : ℝ) (h : ℕ → ℝ)
    (r c : Fin (n * n)) :
    let γ := inputAutocovariance σ_e_sq h
    let i : ℤ := (r : ℤ) + 1; let j : ℤ := (c : ℤ) + 1
    let k : ℤ := |Int.floor (((i - 1 : ℤ) : ℝ) / (n : ℝ)) -
      Int.floor (((j - 1 : ℤ) : ℝ) / (n : ℝ))|
    let l : ℤ := |i - j - Int.floor (((i - 1 : ℤ) : ℝ) / (n : ℝ)) * (n : ℤ) +
      Int.floor (((j - 1 : ℤ) : ℝ) / (n : ℝ)) * (n : ℤ)|
    gramAsymptoticCovFlat n σ_e_sq ε_e h r c =
      (ε_e - 3) * γ k * γ l + ∑' τ : ℤ, (γ τ * γ (τ + k - l) + γ (τ + k) * γ (τ - l)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Fin.elim0 (Nat.zero_mul 0 ▸ r)
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0; intro γ i j k l
    have hfl (x : Fin (n * n)) : Int.floor (((((x : ℤ) + 1 - 1 : ℤ) : ℝ)) / (n : ℝ)) =
        (((x : ℕ) / n : ℕ) : ℤ) := by
      rw [show ((((x : ℤ) + 1 - 1 : ℤ) : ℝ)) = ((x : ℕ) : ℝ) by push_cast; ring]
      exact int_floor_nat_div hn _
    have hmod (a : ℕ) : (((a % n : ℕ) : ℤ)) = (a : ℤ) - (((a / n : ℕ) : ℤ) * (n : ℤ)) := by
      have h1 : ((a / n : ℕ) : ℤ) * (n : ℤ) + ((a % n : ℕ) : ℤ) = (a : ℤ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod a n)
      linarith
    have hk_eq : |(finProdFinEquiv.symm r).1 - ((finProdFinEquiv.symm c).1 : ℤ)| = k := by
      dsimp only [k, i, j]; rw [hfl r, hfl c]; rfl
    have hl_eq : |(finProdFinEquiv.symm r).2 - ((finProdFinEquiv.symm c).2 : ℤ)| = l := by
      dsimp only [l, i, j]; rw [hfl r, hfl c]
      change |(((r : ℕ) % n : ℕ) : ℤ) - (((c : ℕ) % n : ℕ) : ℤ)| = _
      rw [hmod (r : ℕ), hmod (c : ℕ)]; congr 1; linarith
    rw [gramAsymptoticCovFlat_apply, gramAsymptoticCov_apply, hk_eq, hl_eq]

/-- Flattened coordinate index type `(Fin n × Fin n) ⊕ Fin n ⊕ Unit` of dimension $n^2 + n + 1$
for the vectorized building-block triple $(\mathrm{vec}(\Gamma), \upsilon, \rho)$. -/
abbrev BuildingBlockIdx (n : ℕ) : Type := (Fin n × Fin n) ⊕ Fin n ⊕ Unit

/-- Vectorization map sending a building-block triple
$(A, b, c) \in \mathbb{R}^{n \times n} \times \mathbb{R}^n \times \mathbb{R}$ into
`EuclideanSpace ℝ (BuildingBlockIdx n)`. -/
noncomputable def buildingBlockVec {n : ℕ}
    (x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    EuclideanSpace ℝ (BuildingBlockIdx n) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl (i, j) => x.1 i j
    | Sum.inr (Sum.inl i) => x.2.1 i
    | Sum.inr (Sum.inr ()) => x.2.2

lemma buildingBlockVec_def {n : ℕ} :
    buildingBlockVec (n := n) = fun x ↦ WithLp.toLp 2 fun idx ↦ match idx with
      | Sum.inl (i, j) => x.1 i j | Sum.inr (Sum.inl i) => x.2.1 i
      | Sum.inr (Sum.inr ()) => x.2.2 := by rfl

@[simp, grind =] lemma buildingBlockVec_apply_inl {n : ℕ}
    (x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ) (i j : Fin n) :
    buildingBlockVec x (Sum.inl (i, j)) = x.1 i j := by rfl

@[simp, grind =] lemma buildingBlockVec_apply_inr_inl {n : ℕ}
    (x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ) (i : Fin n) :
    buildingBlockVec x (Sum.inr (Sum.inl i)) = x.2.1 i := by rfl

@[simp, grind =] lemma buildingBlockVec_apply_inr_inr {n : ℕ}
    (x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    buildingBlockVec x (Sum.inr (Sum.inr ())) = x.2.2 := by rfl

/-- Un-vectorization map reconstructing the triple
$(\Gamma, \upsilon, \rho) \in \mathbb{R}^{n \times n} \times \mathbb{R}^n \times \mathbb{R}$
from `EuclideanSpace ℝ (BuildingBlockIdx n)`. -/
def buildingBlockTuple {n : ℕ} (z : EuclideanSpace ℝ (BuildingBlockIdx n)) :
    Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ :=
  (Matrix.of (fun i j ↦ z (Sum.inl (i, j))), (fun i ↦ z (Sum.inr (Sum.inl i))),
    z (Sum.inr (Sum.inr ())))

lemma buildingBlockTuple_def {n : ℕ} : buildingBlockTuple (n := n) = fun z ↦
    (Matrix.of (fun i j ↦ z (Sum.inl (i, j))), (fun i ↦ z (Sum.inr (Sum.inl i))),
      z (Sum.inr (Sum.inr ()))) := by rfl

@[grind =] lemma buildingBlockTuple_apply {n : ℕ}
    (z : EuclideanSpace ℝ (BuildingBlockIdx n)) :
    buildingBlockTuple z = (Matrix.of (fun i j ↦ z (Sum.inl (i, j))),
      (fun i ↦ z (Sum.inr (Sum.inl i))), z (Sum.inr (Sum.inr ()))) := by rfl

@[simp] lemma buildingBlockTuple_buildingBlockVec {n : ℕ}
    (x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    buildingBlockTuple (buildingBlockVec x) = x := by rcases x with ⟨A, b, c⟩; ext i j <;> rfl

@[simp] lemma buildingBlockVec_buildingBlockTuple {n : ℕ}
    (z : EuclideanSpace ℝ (BuildingBlockIdx n)) :
    buildingBlockVec (buildingBlockTuple z) = z := by
  ext idx; rcases idx with ⟨i, j⟩ | i | ⟨⟩ <;> rfl

/-- Continuous linear equivalence between
`Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ` and `EuclideanSpace ℝ (BuildingBlockIdx n)`. -/
noncomputable def buildingBlockEquiv (n : ℕ) :
    (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (BuildingBlockIdx n) :=
  { toFun := buildingBlockVec
    map_add' := fun _ _ ↦ by ext idx; rcases idx with ⟨i, j⟩ | i | ⟨⟩ <;> rfl
    map_smul' := fun _ _ ↦ by ext idx; rcases idx with ⟨i, j⟩ | i | ⟨⟩ <;> rfl
    invFun := buildingBlockTuple
    left_inv := buildingBlockTuple_buildingBlockVec
    right_inv := buildingBlockVec_buildingBlockTuple
    continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ by
      rcases idx with ⟨i, j⟩ | i | ⟨⟩ <;> fun_prop)
    continuous_invFun := Continuous.prodMk
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j))).continuous)
      (Continuous.prodMk
        (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i))).continuous)
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr ()))).continuous) }

@[simp, grind =] lemma buildingBlockEquiv_apply (n : ℕ)
    (x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    buildingBlockEquiv n x = buildingBlockVec x := by rfl

@[simp, grind =] lemma buildingBlockEquiv_symm_apply (n : ℕ)
    (z : EuclideanSpace ℝ (BuildingBlockIdx n)) :
    (buildingBlockEquiv n).symm z = buildingBlockTuple z := by rfl

/-- Pre-windowed scaled building-block triple
$\left(\sqrt{N}(\Phi^\top \Phi / N - \Sigma), \sqrt{N}(\Phi^\top V / N),
\sqrt{N}(V^\top V / N - \sigma^2)\right)$ (Theorem 1, eq. (9)). -/
noncomputable def firBuildingBlockSample {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ)
    (σ_e_sq σ_sq : ℝ) (h : ℕ → ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ :=
  (Real.sqrt (N : ℝ) •
      ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h),
    Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)),
    Real.sqrt (N : ℝ) * (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq))

lemma firBuildingBlockSample_def {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ)
    (σ_e_sq σ_sq : ℝ) (h : ℕ → ℝ) :
    firBuildingBlockSample n N u v σ_e_sq σ_sq h = fun ω ↦
      (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h),
        Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)),
        Real.sqrt (N : ℝ) *
          (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)) := by rfl

@[simp, grind =] lemma firBuildingBlockSample_apply {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ)
    (σ_e_sq σ_sq : ℝ) (h : ℕ → ℝ) (ω : Ω) :
    firBuildingBlockSample n N u v σ_e_sq σ_sq h ω =
      (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h),
        Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)),
        Real.sqrt (N : ℝ) *
          (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)) := by rfl

/-- Stationary scaled building-block triple
$\left(\sqrt{N}(\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}} / N - \Sigma),
\sqrt{N}(\Phi_{\mathrm{stat}}^\top V / N), \sqrt{N}(V^\top V / N - \sigma^2)\right)$. -/
noncomputable def stationaryBuildingBlockSample {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ)
    (σ_e_sq σ_sq : ℝ) (h : ℕ → ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ :=
  (Real.sqrt (N : ℝ) •
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h),
    Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)),
    Real.sqrt (N : ℝ) * (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq))

lemma stationaryBuildingBlockSample_def {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ)
    (σ_e_sq σ_sq : ℝ) (h : ℕ → ℝ) :
    stationaryBuildingBlockSample n N u v σ_e_sq σ_sq h = fun ω ↦
      (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ •
          ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h),
        Real.sqrt (N : ℝ) •
          ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)),
        Real.sqrt (N : ℝ) *
          (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)) := by rfl

@[simp, grind =] lemma stationaryBuildingBlockSample_apply {Ω : Type*} (n N : ℕ) (u v : ℤ → Ω → ℝ)
    (σ_e_sq σ_sq : ℝ) (h : ℕ → ℝ) (ω : Ω) :
    stationaryBuildingBlockSample n N u v σ_e_sq σ_sq h ω =
      (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ •
          ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h),
        Real.sqrt (N : ℝ) •
          ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)),
        Real.sqrt (N : ℝ) *
          (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)) := by rfl

/-- Joint block-diagonal covariance matrix $Q_s \in \mathbb{R}^{(n^2 + n + 1) \times (n^2 + n + 1)}$
of the Gaussian limit $(\mathrm{vec}(\Gamma), \upsilon, \rho)$ (Theorem 1, eqs. (10a)–(10f)). -/
noncomputable def buildingBlockCovMatrix (n : ℕ) (σ_e_sq ε_e σ_sq m4_v : ℝ) (h : ℕ → ℝ) :
    Matrix (BuildingBlockIdx n) (BuildingBlockIdx n) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl (i₁, i₂), Sum.inl (j₁, j₂) => gramAsymptoticCov n σ_e_sq ε_e h (i₁, j₁) (i₂, j₂)
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => σ_sq * inputCovMatrix n σ_e_sq h i j
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => m4_v - σ_sq ^ 2
    | _, _ => 0

lemma buildingBlockCovMatrix_def (n : ℕ) (σ_e_sq ε_e σ_sq m4_v : ℝ) (h : ℕ → ℝ) :
    buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h = Matrix.of fun a b ↦ match a, b with
      | Sum.inl (i₁, i₂), Sum.inl (j₁, j₂) => gramAsymptoticCov n σ_e_sq ε_e h (i₁, j₁) (i₂, j₂)
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => σ_sq * inputCovMatrix n σ_e_sq h i j
      | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => m4_v - σ_sq ^ 2
      | _, _ => 0 := by rfl

@[simp, grind =] lemma buildingBlockCovMatrix_apply_inl_inl (n : ℕ) (σ_e_sq ε_e σ_sq m4_v : ℝ)
    (h : ℕ → ℝ) (i₁ i₂ j₁ j₂ : Fin n) :
    buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h (Sum.inl (i₁, i₂)) (Sum.inl (j₁, j₂)) =
      gramAsymptoticCov n σ_e_sq ε_e h (i₁, j₁) (i₂, j₂) := by rfl

@[simp, grind =] lemma buildingBlockCovMatrix_apply_inr_inl_inr_inl (n : ℕ)
    (σ_e_sq ε_e σ_sq m4_v : ℝ) (h : ℕ → ℝ) (i j : Fin n) :
    buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) =
      σ_sq * inputCovMatrix n σ_e_sq h i j := by rfl

@[simp, grind =] lemma buildingBlockCovMatrix_apply_inr_inr_inr_inr (n : ℕ)
    (σ_e_sq ε_e σ_sq m4_v : ℝ) (h : ℕ → ℝ) :
    buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) =
      m4_v - σ_sq ^ 2 := by rfl

@[simp, grind =] lemma buildingBlockCovMatrix_apply_inl_inr (n : ℕ) (σ_e_sq ε_e σ_sq m4_v : ℝ)
    (h : ℕ → ℝ) (p : Fin n × Fin n) (r : Fin n ⊕ Unit) :
    buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h (Sum.inl p) (Sum.inr r) = 0 := by rfl

@[simp, grind =] lemma buildingBlockCovMatrix_apply_inr_inl (n : ℕ) (σ_e_sq ε_e σ_sq m4_v : ℝ)
    (h : ℕ → ℝ) (r : Fin n ⊕ Unit) (p : Fin n × Fin n) :
    buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h (Sum.inr r) (Sum.inl p) = 0 := by
  rcases r with i | ⟨⟩ <;> rfl

@[simp, grind =] lemma buildingBlockCovMatrix_apply_inr_inl_inr_inr (n : ℕ)
    (σ_e_sq ε_e σ_sq m4_v : ℝ) (h : ℕ → ℝ) (i : Fin n) :
    buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) =
      0 := by rfl

@[simp, grind =] lemma buildingBlockCovMatrix_apply_inr_inr_inr_inl (n : ℕ)
    (σ_e_sq ε_e σ_sq m4_v : ℝ) (h : ℕ → ℝ) (i : Fin n) :
    buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl i)) =
      0 := by rfl

end BartlettAndCarriers

/-! ### 3. Joint Gaussian CLT and Covariance Structure (Theorem 1 Eqs. 9, 10a–10f) -/

section JointGaussianCLT

private lemma sum_Icc_shift_sub {N : ℕ} (hN : 1 ≤ N) (d : ℕ) (f : ℤ → ℝ) :
    (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), f (t - (d : ℤ))) -
        ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), f t =
      ∑ r ∈ Finset.range d, (f (-(r : ℤ)) - f ((N : ℤ) - (r : ℤ))) := by
  have hstep1 (g : ℤ → ℝ) : (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), g (t - 1)) -
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), g t = g 0 - g (N : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction m with
    | zero => simp
    | succ k ih =>
      have htop : (1 : ℤ) ≤ ((1 + k : ℕ) : ℤ) + 1 := by omega
      have hnot : (((1 + k : ℕ) : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) ((1 + k : ℕ) : ℤ) := by simp
      rw [show ((1 + (k + 1) : ℕ) : ℤ) = ((1 + k : ℕ) : ℤ) + 1 by push_cast; ring,
        ← Finset.insert_Icc_right_eq_Icc_add_one htop, Finset.sum_insert hnot,
        Finset.sum_insert hnot, add_sub_cancel_right]; linarith [ih (by omega)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]; have h1 := hstep1 (fun z ↦ f (z - (d : ℤ)))
    simp only [zero_sub] at h1
    simp_rw [show ∀ t : ℤ, f (t - ((d + 1 : ℕ) : ℤ)) = f (t - 1 - (d : ℤ)) from
      fun _ ↦ by congr 1; push_cast; ring]; linarith

/-- Even-moment `MemLp` and integral bound from an `eLpNorm` bound. -/
lemma integral_pow_even_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : 1 ≤ k) (heven : Even k) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hle : eLpNorm f (k : ℝ≥0∞) P ≤ B) :
    MemLp f (k : ℝ≥0∞) P ∧ ∫ ω, (f ω) ^ k ∂P ≤ B.toReal ^ k := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem : MemLp f (k : ℝ≥0∞) P := memLp_iff.mpr (hle.trans_lt (lt_top_iff_ne_top.mpr hB))
  refine ⟨hmem, ?_⟩
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (k : ℝ) ∂P ≤ B ^ (k : ℝ) := by
    have h1 := ENNReal.rpow_le_rpow hle (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 (ENNReal.natCast_ne_top k)
      hmem.aestronglyMeasurable, ENNReal.toReal_natCast, ← ENNReal.rpow_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), ENNReal.rpow_one] at h1
  have heq : ∫ ω, (f ω) ^ k ∂P = (∫⁻ ω, ‖f ω‖ₑ ^ (k : ℝ) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ heven.pow_nonneg _)
      (hmem.aestronglyMeasurable.pow k)]
    exact congrArg ENNReal.toReal (lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        (Nat.cast_nonneg k), Real.rpow_natCast, heven.pow_abs])
  rw [heq, ← ENNReal.toReal_pow B k]; refine ENNReal.toReal_mono (ENNReal.pow_ne_top hB) ?_
  simpa only [ENNReal.rpow_natCast] using hlint

/-- Transfer `∫ A N * B N → L` from `∫ A' N * B' N → L` when `A N - A' N` and `B N - B' N`
vanish in `L^2` and `A' N, B' N` have uniformly bounded second moments. -/
lemma tendsto_integral_mul_of_l2_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A A' B B' : ℕ → Ω → ℝ} {L : ℝ} (hA : ∀ N ≥ 1, MemLp (A N) 2 P)
    (hA' : ∀ N ≥ 1, MemLp (A' N) 2 P) (hB : ∀ N ≥ 1, MemLp (B N) 2 P)
    (hB' : ∀ N ≥ 1, MemLp (B' N) 2 P)
    (hdA : Tendsto (fun N ↦ ∫ ω, (A N ω - A' N ω) ^ 2 ∂P) atTop (𝓝 0))
    (hdB : Tendsto (fun N ↦ ∫ ω, (B N ω - B' N ω) ^ 2 ∂P) atTop (𝓝 0))
    (hA'_sq : ∃ C, ∀ᶠ N in atTop, ∫ ω, (A' N ω) ^ 2 ∂P ≤ C)
    (hB'_sq : ∃ C, ∀ᶠ N in atTop, ∫ ω, (B' N ω) ^ 2 ∂P ≤ C)
    (hlim : Tendsto (fun N ↦ ∫ ω, A' N ω * B' N ω ∂P) atTop (𝓝 L)) :
    Tendsto (fun N ↦ ∫ ω, A N ω * B N ω ∂P) atTop (𝓝 L) := by
  obtain ⟨CA, hCA⟩ := hA'_sq; obtain ⟨CB, hCB⟩ := hB'_sq
  have hsqA := Real.sqrt_zero ▸ Filter.Tendsto.comp (Real.continuous_sqrt.tendsto 0) hdA
  have hsqB := Real.sqrt_zero ▸ Filter.Tendsto.comp (Real.continuous_sqrt.tendsto 0) hdB
  have hdiff0 : Tendsto (fun N ↦ (∫ ω, A N ω * B N ω ∂P) - ∫ ω, A' N ω * B' N ω ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (((hsqA.mul_const (Real.sqrt (max 0 CB))).add
      (hsqB.const_mul (Real.sqrt (max 0 CA)))).add (hsqA.mul hsqB)))
    filter_upwards [eventually_ge_atTop 1, hCA, hCB] with N hN1 hCA_N hCB_N
    have hdAm := (hA N hN1).sub (hA' N hN1); have hdBm := (hB N hN1).sub (hB' N hN1)
    have hi1 : Integrable (fun ω ↦ (A N ω - A' N ω) * B' N ω) P := hdAm.integrable_mul (hB' N hN1)
    have hi2 : Integrable (fun ω ↦ A' N ω * (B N ω - B' N ω)) P := (hA' N hN1).integrable_mul hdBm
    have hi3 : Integrable (fun ω ↦ (A N ω - A' N ω) * (B N ω - B' N ω)) P :=
      hdAm.integrable_mul hdBm
    have hsp : (∫ ω, A N ω * B N ω ∂P) - ∫ ω, A' N ω * B' N ω ∂P =
        (∫ ω, (A N ω - A' N ω) * B' N ω ∂P) + (∫ ω, A' N ω * (B N ω - B' N ω) ∂P) +
          ∫ ω, (A N ω - A' N ω) * (B N ω - B' N ω) ∂P := by
      rw [← integral_sub (f := fun ω ↦ A N ω * B N ω) (g := fun ω ↦ A' N ω * B' N ω)
        ((hA N hN1).integrable_mul (hB N hN1)) ((hA' N hN1).integrable_mul (hB' N hN1)),
        show (fun ω ↦ A N ω * B N ω - A' N ω * B' N ω) = fun ω ↦ ((A N ω - A' N ω) * B' N ω +
          A' N ω * (B N ω - B' N ω)) + (A N ω - A' N ω) * (B N ω - B' N ω) from funext fun _ ↦
        by ring, integral_add (hi1.fun_add hi2) hi3, integral_add hi1 hi2]
    have hcs {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {C : ℝ}
        (hB : ∫ ω, (g ω) ^ 2 ∂P ≤ C) :
        |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (max 0 C) := by
      have h := (abs_integral_mul_le_sqrt_integral_sq hf hg).1.trans
        (abs_integral_mul_le_sqrt_integral_sq hf hg).2
      rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB.trans (le_max_right 0 C)))
        (Real.sqrt_nonneg _))
    have h1 := hcs hdAm (hB' N hN1) hCB_N
    have h2 := hcs hdBm (hA' N hN1) hCA_N
    have h3 := hcs hdAm hdBm le_rfl
    dsimp only [Pi.sub_apply] at h1 h2 h3
    rw [max_eq_right (integral_nonneg fun _ ↦ sq_nonneg _)] at h3
    rw [integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)] at h2
    rw [hsp, Real.norm_eq_abs]; linarith [abs_add_le (∫ ω, (A N ω - A' N ω) * B' N ω ∂P +
      ∫ ω, A' N ω * (B N ω - B' N ω) ∂P) (∫ ω, (A N ω - A' N ω) * (B N ω - B' N ω) ∂P),
      abs_add_le (∫ ω, (A N ω - A' N ω) * B' N ω ∂P) (∫ ω, A' N ω * (B N ω - B' N ω) ∂P)]
  simpa using hdiff0.add hlim

/-- Uniform `L^4` norm bound for any `ℓ¹` causal linear filter of the innovation process. -/
lemma eLpNorm_causalLinearProcess_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h α : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hα : Summable (fun k ↦ |α k|)) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ z : ℤ,
      eLpNorm (causalLinearProcess α e z) 4 P ≤ M ∧ MemLp (causalLinearProcess α e z) 4 P := by
  obtain ⟨he_mem4, _⟩ := memLp_four_innov hu
  let M : ℝ≥0∞ := (∑' k : ℕ, ENNReal.ofReal |α k|) * eLpNorm (e 0) 4 P
  have hM_ne : M ≠ ⊤ := ENNReal.mul_ne_top (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hα]; exact ENNReal.ofReal_ne_top)
    (he_mem4 0).eLpNorm_lt_top.ne
  refine ⟨M, hM_ne, fun z ↦ ?_⟩
  have hle := eLpNorm_causalLinearProcess_le (by norm_num) hα
    (fun t ↦ (he_mem4 t).aestronglyMeasurable)
    (fun t ↦ ((hu.identDistrib_innov t).eLpNorm_eq 4).le) z
  exact ⟨hle, memLp_iff.mpr (hle.trans_lt (lt_top_iff_ne_top.mpr hM_ne))⟩

/-- `L^2` bound for the product of two `L^4` functions via AM–GM (`(f g)^2 ≤ (f^4 + g^4)/2`). -/
lemma memLp_two_mul_causal_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) {B : ℝ}
    (hBf : ∫ ω, (f ω) ^ 4 ∂P ≤ B) (hBg : ∫ ω, (g ω) ^ 4 ∂P ≤ B) :
    MemLp (fun ω ↦ f ω * g ω) 2 P ∧ ∫ ω, (f ω * g ω) ^ 2 ∂P ≤ B := by
  have hm := memLp_two_mul_of_memLp_four hf hg; refine ⟨hm, ?_⟩
  have h4f : Integrable (fun ω ↦ (f ω) ^ 4) P := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      hf.integrable_norm_pow (by norm_num)
  have h4g : Integrable (fun ω ↦ (g ω) ^ 4) P := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      hg.integrable_norm_pow (by norm_num)
  have hmono := integral_mono hm.integrable_sq ((h4f.div_const 2).fun_add (h4g.div_const 2))
    fun ω ↦ by
      change (f ω * g ω) ^ 2 ≤ (f ω) ^ 4 / 2 + (g ω) ^ 4 / 2
      rw [mul_pow, show (f ω) ^ 4 = ((f ω) ^ 2) ^ 2 by ring,
        show (g ω) ^ 4 = ((g ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((f ω) ^ 2 - (g ω) ^ 2)]
  rw [integral_add (h4f.div_const 2) (h4g.div_const 2), integral_div, integral_div] at hmono
  linarith

/-- Entrywise second-moment limit of centered stationary Gram sums for any `ℓ¹` causal filter `α`
to `gramAsymptoticCov n σ_e_sq ε_e α (i₁, j₁) (i₂, j₂)`. -/
theorem tendsto_stationaryGram_entry_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h α : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hα : Summable (fun k ↦ |α k|))
    (i₁ i₂ j₁ j₂ : Fin n) :
    let x := causalLinearProcess α e; let c := inputCovMatrix n σ_e_sq α
    let ε_e := (∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2
    Tendsto (fun N : ℕ ↦ ∫ ω,
      ((Real.sqrt (N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (x (t - 1 - (i₁ : ℤ)) ω * x (t - 1 - (i₂ : ℤ)) ω - c i₁ i₂)) *
      ((Real.sqrt (N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (x (t - 1 - (j₁ : ℤ)) ω * x (t - 1 - (j₂ : ℤ)) ω - c j₁ j₂)) ∂P)
      atTop (𝓝 (gramAsymptoticCov n σ_e_sq ε_e α (i₁, j₁) (i₂, j₂))) := by
  intro x c ε_e; obtain ⟨he_mem4, he_m4⟩ := memLp_four_innov hu
  have he_m4_ε (t : ℤ) : ∫ ω, (e t ω) ^ 4 ∂P = ε_e * σ_e_sq ^ 2 := by
    rw [he_m4 t]; dsimp only [ε_e]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hu.sigma_pos.ne')).symm
  obtain ⟨Mx, hMx_ne, hx_b⟩ := eLpNorm_causalLinearProcess_four_le hu hα
  have hx4 (z : ℤ) :=
    integral_pow_even_le_of_eLpNorm_le (k := 4) (by omega) (by decide) hMx_ne (hx_b z).1
  have hx_prod2 (z₁ z₂ : ℤ) :=
    memLp_two_mul_causal_bound (hx4 z₁).1 (hx4 z₂).1 (hx4 z₁).2 (hx4 z₂).2
  let γ := inputAutocovariance σ_e_sq α
  let A_fn (a b : Fin n) (N : ℕ) (ω : Ω) := (Real.sqrt (N : ℝ))⁻¹ *
    ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), (x (t - 1 - (a : ℤ)) ω * x (t - 1 - (b : ℤ)) ω - c a b)
  let A'_fn (a b : Fin n) (N : ℕ) (ω : Ω) := Real.sqrt (N : ℝ) *
    (sampleAutocovariance x N ((a : ℤ) - (b : ℤ)) ω - γ ((a : ℤ) - (b : ℤ)))
  have hA_mem (a b : Fin n) (N : ℕ) (_ : 1 ≤ N) : MemLp (A_fn a b N) 2 P :=
    (memLp_finsetSum _ fun _ _ ↦ (hx_prod2 _ _).1.sub (memLp_const _)).const_mul _
  have hA'_mem (a b : Fin n) (N : ℕ) (_ : 1 ≤ N) : MemLp (A'_fn a b N) 2 P :=
    (((memLp_finsetSum _ fun _ _ ↦ (hx_prod2 _ _).1).const_mul (N : ℝ)⁻¹).ae_eq
      (ae_of_all _ fun ω ↦ (sampleAutocovariance_apply x N ((a : ℤ) - (b : ℤ)) ω).symm)).sub
      (memLp_const _) |>.const_mul _
  have hd_zero (a b : Fin n) :
      Tendsto (fun N ↦ ∫ ω, (A_fn a b N ω - A'_fn a b N ω) ^ 2 ∂P) atTop (𝓝 0) := by
    let d : ℕ := (a : ℕ) + 1; let τ : ℤ := (a : ℤ) - (b : ℤ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (by simpa using tendsto_inv_nat.mul_const ((d : ℝ) * (d : ℝ) * (4 * Mx.toReal ^ 4)))
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    let g (r : ℕ) (ω : Ω) := x (-(r : ℤ)) ω * x (-(r : ℤ) + τ) ω -
      x ((N : ℤ) - (r : ℤ)) ω * x ((N : ℤ) - (r : ℤ) + τ) ω
    have hpt (ω : Ω) : A_fn a b N ω - A'_fn a b N ω =
        (Real.sqrt (N : ℝ))⁻¹ * ∑ r ∈ Finset.range d, g r ω := by
      have hterm (t : ℤ) : x (t - 1 - (a : ℤ)) ω * x (t - 1 - (b : ℤ)) ω - c a b =
          x (t - (d : ℤ)) ω * x ((t - (d : ℤ)) + τ) ω - γ τ := by
        rw [show t - 1 - (a : ℤ) = t - (d : ℤ) by dsimp [d]; omega,
          show t - 1 - (b : ℤ) = (t - (d : ℤ)) + τ by dsimp [d, τ]; omega]; rfl
      dsimp only [A_fn, A'_fn]; rw [sampleAutocovariance_apply]; simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        show ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) by simp,
        ← sum_Icc_shift_sub hN1 d (fun z ↦ x z ω * x (z + τ) ω)]
      set S₁ := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), x (t - (d : ℤ)) ω * x (t - (d : ℤ) + τ) ω
      set S₂ := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), x t ω * x (t + τ) ω
      calc (Real.sqrt (N : ℝ))⁻¹ * (S₁ - (N : ℝ) * γ τ) - Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * S₂ - γ τ)
          = (Real.sqrt (N : ℝ))⁻¹ * S₁ - ((Real.sqrt (N : ℝ))⁻¹ * (N : ℝ)) * γ τ -
              (Real.sqrt (N : ℝ) * (N : ℝ)⁻¹) * S₂ + Real.sqrt (N : ℝ) * γ τ := by ring
        _ = (Real.sqrt (N : ℝ))⁻¹ * (S₁ - S₂) := by
          rw [inv_sqrt_mul_nat N, sqrt_mul_inv_nat N]; ring
    simp_rw [hpt, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]; rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
    have hint_r (r : ℕ) (_ : r ∈ Finset.range d) : Integrable (fun ω ↦
        2 * (x (-(r : ℤ)) ω * x (-(r : ℤ) + τ) ω) ^ 2 +
          2 * (x ((N : ℤ) - (r : ℤ)) ω * x ((N : ℤ) - (r : ℤ) + τ) ω) ^ 2) P :=
      ((hx_prod2 _ _).1.integrable_sq.const_mul 2).add ((hx_prod2 _ _).1.integrable_sq.const_mul 2)
    have hcs (ω : Ω) : (∑ r ∈ Finset.range d, g r ω) ^ 2 ≤ (d : ℝ) * ∑ r ∈ Finset.range d,
        (2 * (x (-(r : ℤ)) ω * x (-(r : ℤ) + τ) ω) ^ 2 +
          2 * (x ((N : ℤ) - (r : ℤ)) ω * x ((N : ℤ) - (r : ℤ) + τ) ω) ^ 2) := by
      have h1 := finset_sum_rpow_le (Finset.range d) (fun r ↦ g r ω) (by norm_num : (1 : ℝ) ≤ 2)
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Finset.card_range, Real.rpow_two,
        sq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ by
        rw [Real.rpow_two, sq_abs]; dsimp [g]; nlinarith [sq_nonneg (x (-(r : ℤ)) ω *
          x (-(r : ℤ) + τ) ω + x ((N : ℤ) - (r : ℤ)) ω * x ((N : ℤ) - (r : ℤ) + τ) ω)])
        (Nat.cast_nonneg d))
    refine (integral_mono (memLp_finsetSum (Finset.range d) fun r _ ↦
      (hx_prod2 _ _).1.sub (hx_prod2 _ _).1).integrable_sq
      ((integrable_finsetSum _ hint_r).const_mul _) hcs).trans ?_
    rw [integral_const_mul, integral_finsetSum _ hint_r]
    have hr_le (r : ℕ) (_ : r ∈ Finset.range d) : ∫ ω, (2 * (x (-(r : ℤ)) ω *
        x (-(r : ℤ) + τ) ω) ^ 2 + 2 * (x ((N : ℤ) - (r : ℤ)) ω *
        x ((N : ℤ) - (r : ℤ) + τ) ω) ^ 2) ∂P ≤ 4 * Mx.toReal ^ 4 := by
      rw [integral_add ((hx_prod2 _ _).1.integrable_sq.const_mul 2)
        ((hx_prod2 _ _).1.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      linarith [(hx_prod2 (-(r : ℤ)) (-(r : ℤ) + τ)).2,
        (hx_prod2 ((N : ℤ) - (r : ℤ)) ((N : ℤ) - (r : ℤ) + τ)).2]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr_le) (Nat.cast_nonneg d)).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith)
  have hbart (a b c' d' : Fin n) : Tendsto (fun N ↦ ∫ ω, A'_fn a b N ω * A'_fn c' d' N ω ∂P)
      atTop (𝓝 (gramAsymptoticCov n σ_e_sq ε_e α (a, c') (b, d'))) := by
    have h0 := tendsto_mul_integral_sampleAutocovariance_sub hα hu.indep_innov hu.mean_zero_innov
      hu.sq_integral_innov he_mem4 he_m4_ε ((a : ℤ) - (b : ℤ)) ((c' : ℤ) - (d' : ℤ))
    dsimp only at h0; rw [← gramAsymptoticCov_eq_signed n σ_e_sq ε_e α (a, c') (b, d')] at h0
    refine h0.congr' ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [A'_fn, x, γ]; rw [mul_sqrt_mul_sqrt])
  have hsq_bdd (a b : Fin n) : ∃ C, ∀ᶠ N in atTop, ∫ ω, (A'_fn a b N ω) ^ 2 ∂P ≤ C :=
    ⟨gramAsymptoticCov n σ_e_sq ε_e α (a, a) (b, b) + 1,
      ((tendsto_order.mp (by simpa only [← sq] using hbart a b a b)).2 _ (lt_add_one _)).mono
        fun _ h ↦ h.le⟩
  exact tendsto_integral_mul_of_l2_diff (hA_mem i₁ i₂) (hA'_mem i₁ i₂) (hA_mem j₁ j₂)
    (hA'_mem j₁ j₂) (hd_zero i₁ i₂) (hd_zero j₁ j₂) (hsq_bdd i₁ i₂) (hsq_bdd j₁ j₂)
    (hbart i₁ i₂ j₁ j₂)

/-- **Kronecker second-moment convergence of the scaled Gram matrix (stationary design,
Theorem 1 eq. (10a))**:
$N \mathbb{E}[(\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}} / N - \Sigma) \otimes
(\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}} / N - \Sigma)] \to C_\Gamma$. -/
theorem tendsto_mul_integral_stationaryGram_kronecker {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) • Matrix.of fun p q ↦ ∫ ω,
      (((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h) ⊗ₖ
        ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h)) p q ∂P)
      atTop (𝓝 (gramAsymptoticCov n σ_e_sq ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) h)) := by
  apply tendsto_pi_nhds.mpr; intro ⟨i₁, j₁⟩; apply tendsto_pi_nhds.mpr; intro ⟨i₂, j₂⟩
  refine (tendsto_stationaryGram_entry_cov hu hu.summable_abs_filter i₁ i₂ j₁ j₂).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, stationaryDesignMatrix_apply, smul_eq_mul]
  have hsum_eq (a b : Fin n) : (N : ℝ)⁻¹ * (∑ t : Fin N, u ((t : ℤ) - (a : ℤ)) ω *
      u ((t : ℤ) - (b : ℤ)) ω) - inputCovMatrix n σ_e_sq h a b = (N : ℝ)⁻¹ *
      ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), (causalLinearProcess h e (k - 1 - (a : ℤ)) ω *
        causalLinearProcess h e (k - 1 - (b : ℤ)) ω - inputCovMatrix n σ_e_sq h a b) := by
    rw [fin_sum_eq_Icc_one N (fun z ↦ u (z - (a : ℤ)) ω * u (z - (b : ℤ)) ω)]
    simp_rw [show ∀ k : ℤ, u (k - 1 - (a : ℤ)) ω * u (k - 1 - (b : ℤ)) ω =
        causalLinearProcess h e (k - 1 - (a : ℤ)) ω * causalLinearProcess h e (k - 1 - (b : ℤ)) ω
        from fun _ ↦ by rw [hu.input_eq, hu.input_eq]]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      show ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) by simp]; field_simp [hN0]
  rw [hsum_eq i₁ i₂, hsum_eq j₁ j₂, inv_sqrt_mul_inv_sqrt]; field_simp [hN0]

/-- **Kronecker second-moment convergence of the scaled Gram matrix (pre-windowed FIR design,
Theorem 1 eq. (10a))**:
$N \mathbb{E}[(\Phi^\top \Phi / N - \Sigma) \otimes (\Phi^\top \Phi / N - \Sigma)] \to C_\Gamma$. -/
theorem tendsto_mul_integral_gram_kronecker {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) • Matrix.of fun p q ↦ ∫ ω,
      (((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h) ⊗ₖ
        ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h)) p q ∂P)
      atTop (𝓝 (gramAsymptoticCov n σ_e_sq ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) h)) := by
  apply tendsto_pi_nhds.mpr; intro ⟨i₁, j₁⟩; apply tendsto_pi_nhds.mpr; intro ⟨i₂, j₂⟩
  obtain ⟨Mu, hMu_ne, hu_b⟩ := eLpNorm_causalLinearProcess_four_le hu hu.summable_abs_filter
  have hu4_bdd (t : ℤ) : eLpNorm (u t) ((2 : ℝ≥0∞) * 2) P ≤ Mu := by
    rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
      show u t = causalLinearProcess h e t from funext (hu.input_eq t)]; exact (hu_b t).1
  let Bbd : ℝ≥0∞ := 2 * (n - 1 : ℕ) * Mu ^ 2
  have hBbd_ne : Bbd ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) (ENNReal.pow_ne_top hMu_ne)
  have hpw_Lp4 (z : ℤ) : MemLp (prewindowedInput u z) 4 P := by
    by_cases hz : 0 ≤ z
    · rw [show prewindowedInput u z = u z from funext (prewindowedInput_of_nonneg u hz)]
      exact hu.memLp_four z
    · rw [show prewindowedInput u z = fun _ ↦ 0 from
        funext (prewindowedInput_of_neg u (lt_of_not_ge hz))]; exact memLp_const 0
  have hfir_m (a b : Fin n) (N : ℕ) :
      MemLp (fun ω ↦ ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) a b) 2 P := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, firDesignMatrix_apply]
    exact memLp_finsetSum Finset.univ fun t _ ↦
      memLp_two_mul_of_memLp_four (hpw_Lp4 ((t : ℤ) - (a : ℤ))) (hpw_Lp4 ((t : ℤ) - (b : ℤ)))
  have hst_m (a b : Fin n) (N : ℕ) : MemLp (fun ω ↦
      ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) a b) 2 P := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, stationaryDesignMatrix_apply]
    exact memLp_finsetSum Finset.univ fun t _ ↦
      memLp_two_mul_of_memLp_four (hu.memLp_four _) (hu.memLp_four _)
  let Afir (a b : Fin n) (N : ℕ) (ω : Ω) := Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ *
    ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) a b - inputCovMatrix n σ_e_sq h a b)
  let Astat (a b : Fin n) (N : ℕ) (ω : Ω) := Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ *
    ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) a b -
    inputCovMatrix n σ_e_sq h a b)
  have hd_zero (a b : Fin n) :
      Tendsto (fun N ↦ ∫ ω, (Afir a b N ω - Astat a b N ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (by simpa using tendsto_inv_nat.mul_const (Bbd.toReal ^ 2))
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hpt (ω : Ω) : (Afir a b N ω - Astat a b N ω) ^ 2 =
        (N : ℝ)⁻¹ * (firGramBoundaryDiff n N u ω a b) ^ 2 := by
      have hd := congrArg (fun M ↦ M a b) (transpose_mul_firDesignMatrix_sub_stationary n N u ω)
      simp only [Matrix.sub_apply] at hd; dsimp only [Afir, Astat]
      rw [show Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ *
            ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) a b -
            inputCovMatrix n σ_e_sq h a b) - Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ *
            ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) a b -
            inputCovMatrix n σ_e_sq h a b) =
          (Real.sqrt (N : ℝ) * (N : ℝ)⁻¹) * firGramBoundaryDiff n N u ω a b by rw [← hd]; ring,
        sqrt_mul_inv_nat N, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
    simp_rw [hpt]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_pow_even_le_of_eLpNorm_le (k := 2) (by omega)
      (by decide) hBbd_ne (eLpNorm_firGramBoundaryDiff_le (by norm_num) n N
        (fun t ↦ (hu.memLp_four t).aestronglyMeasurable) hu4_bdd a b)).2 (inv_nonneg.mpr hN_pos.le)
  have hstat_lim (a b c' d' : Fin n) :
      Tendsto (fun N ↦ ∫ ω, Astat a b N ω * Astat c' d' N ω ∂P) atTop
        (𝓝 (gramAsymptoticCov n σ_e_sq
          ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) h (a, c') (b, d'))) := by
    refine ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
      (tendsto_mul_integral_stationaryGram_kronecker hu)) (a, c'))) (b, d')).congr'
      ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [Astat]
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_sqrt_mul_sqrt]
  have hsq_bdd (a b : Fin n) : ∃ C, ∀ᶠ N in atTop, ∫ ω, (Astat a b N ω) ^ 2 ∂P ≤ C :=
    ⟨gramAsymptoticCov n σ_e_sq ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) h (a, a) (b, b) + 1,
      ((tendsto_order.mp (by simpa only [← sq] using hstat_lim a b a b)).2 _ (lt_add_one _)).mono
        fun _ h ↦ h.le⟩
  refine (tendsto_integral_mul_of_l2_diff
    (fun N _ ↦ ((hfir_m i₁ i₂ N).const_mul _ |>.sub (memLp_const _)).const_mul _)
    (fun N _ ↦ ((hst_m i₁ i₂ N).const_mul _ |>.sub (memLp_const _)).const_mul _)
    (fun N _ ↦ ((hfir_m j₁ j₂ N).const_mul _ |>.sub (memLp_const _)).const_mul _)
    (fun N _ ↦ ((hst_m j₁ j₂ N).const_mul _ |>.sub (memLp_const _)).const_mul _)
    (hd_zero i₁ i₂) (hd_zero j₁ j₂) (hsq_bdd i₁ i₂) (hsq_bdd j₁ j₂)
    (hstat_lim i₁ i₂ j₁ j₂)).congr' ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [Afir]
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply,
    smul_eq_mul, mul_sqrt_mul_sqrt]

end JointGaussianCLT

end Papers.arxiv_2112_10319.FIRLeastSquares
