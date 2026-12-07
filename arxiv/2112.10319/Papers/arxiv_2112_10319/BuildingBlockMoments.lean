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

public import Papers.arxiv_2112_10319.BuildingBlockAsymptotics

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2112_10319.FilteredNoiseMoments
import Papers.arxiv_2112_10319.StochasticBounds

/-!
# Building-Block Second Moments, Uncorrelatedness, and Product $M$-Dependence

This module establishes the finite-$N$ building-block moment and uncorrelatedness identities
(Section II Theorem 1 eqs. (10b)–(10f)) together with the mixed-filter $L^2$ tail bound and
product-space $M$-dependence tools used to prove the joint Gaussian CLT in `BuildingBlockCLT`.

1. **Finite-$N$ second-moment convergence & uncorrelatedness (eqs. (10b)–(10f))**:
   exact finite-$N$ identities and limits for
   $N \mathbb{E}[(\Phi^\top V / N)(\Phi^\top V / N)^\top]$,
   $N \mathbb{E}[(V^\top V / N - \sigma^2)^2]$, and cross-covariances between
   $(\Phi^\top \Phi / N - \Sigma)$, $(\Phi^\top V / N)$, and $(V^\top V / N - \sigma^2)$.
2. **Mixed-filter quadratic $L^2$ tail bound and product-space $M$-dependence**:
   `integral_sum_Icc_linearProcess_mul_linearProcess_sub_sq_le`, `iIndepFun_sum_elim_prod`, and
   `isMDependentArray_prod_block`.

## Source correspondence

- Section II, Theorem 1 (`\label{thm:as and d convergence for terms of ls estimator}`,
  eqs. (10b)–(10f), lines 318–329; Appendix A.1, lines 664–860).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal Kronecker Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Finite-$N$ Building-Block Second Moments and Uncorrelatedness (Eqs. 10b–10f) -/

section FiniteNMoments

private lemma sqrt_mul_inv_nat_eq (N : ℕ) :
    Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ = (Real.sqrt (N : ℝ))⁻¹ := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have hs := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  conv_lhs => rhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg N), mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

private lemma inv_sqrt_mul_nat_eq (N : ℕ) :
    (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have hs := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  conv_lhs => rhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private lemma mul_sqrt_mul_sqrt_eq (a b : ℝ) (N : ℕ) :
    (Real.sqrt (N : ℝ) * a) * (Real.sqrt (N : ℝ) * b) = (N : ℝ) * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg N)]

/-- Preservation of uniform `L^4` membership under pre-windowing at negative times. -/
lemma memLp_four_prewindowed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℤ → Ω → ℝ} (hu : ∀ t : ℤ, MemLp (u t) 4 P) (z : ℤ) :
    MemLp (prewindowedInput u z) 4 P := by
  by_cases hz : 0 ≤ z
  · exact (show prewindowedInput u z = u z from funext (prewindowedInput_of_nonneg u hz)) ▸ hu z
  · exact (show prewindowedInput u z = fun _ ↦ 0 from
      funext (prewindowedInput_of_neg u (by omega))) ▸ MemLp.zero

private lemma integral_prewindowed_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℤ → Ω → ℝ} (hu0 : ∀ t : ℤ, ∫ ω, u t ω ∂P = 0) (z : ℤ) :
    ∫ ω, prewindowedInput u z ω ∂P = 0 := by
  by_cases hz : 0 ≤ z
  · simp_rw [prewindowedInput_of_nonneg u hz]; exact hu0 z
  · have hz' : z < 0 := lt_of_not_ge hz
    simp_rw [fun ω ↦ prewindowedInput_of_neg u hz' ω]; simp

/-- Centered empirical product average `N⁻¹ * ∑ t, a(f t) * b(g t) - c` lies in `L²` when `a, b`
lie in `L⁴`. -/
lemma memLp_avg_mul_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {N : ℕ} {a b : ℤ → Ω → ℝ}
    (ha : ∀ z : ℤ, MemLp (a z) 4 P) (hb : ∀ z : ℤ, MemLp (b z) 4 P) (f g : Fin N → ℤ) (c : ℝ) :
    MemLp (fun ω ↦ (N : ℝ)⁻¹ * (∑ t : Fin N, a (f t) ω * b (g t) ω) - c) 2 P :=
  ((memLp_finsetSum Finset.univ fun t _ ↦
    memLp_two_mul_of_memLp_four (ha (f t)) (hb (g t))).const_mul _).sub (memLp_const _)

/-- Finite-`N` covariance identity for `√N (Φ_statᵀ V / N)` under input-noise independence. -/
lemma cross_mul_transpose_stationary_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} (hN : 1 ≤ N) {x v : ℤ → Ω → ℝ}
    {σ_sq : ℝ} (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (hx4 : ∀ t : ℤ, MemLp (x t) 4 P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n x v P)
    (hxcov : ∀ (t : ℤ) (i j : Fin n), ∫ ω, x (t - (i : ℤ)) ω * x (t - (j : ℤ)) ω ∂P = S₀ i j)
    (i j : Fin n) :
    (N : ℝ) * ∫ ω,
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *ᵥ firNoiseVec N v ω)) i *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *ᵥ firNoiseVec N v ω)) j ∂P =
      σ_sq * S₀ i j := by
  obtain ⟨hv4, hv2, _⟩ := memLp_four_noise hv
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi := i.isLt; have hj := j.isLt
  let Iu := Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1); let Iv := Set.Icc (1 : ℤ) (N : ℤ)
  have hind_uv (t s : Fin N) :
      (fun ω ↦ x ((t : ℤ) - (i : ℤ)) ω * x ((s : ℤ) - (j : ℤ)) ω) ⟂ᵢ[P]
        (fun ω ↦ v ((t : ℤ) + 1) ω * v ((s : ℤ) + 1) ω) :=
    (hind N).comp (by fun_prop : Measurable fun f : Iu → ℝ ↦
      f ⟨_, by omega, by have := t.isLt; omega⟩ * f ⟨_, by omega, by have := s.isLt; omega⟩)
      (by fun_prop : Measurable fun g : Iv → ℝ ↦
        g ⟨_, by omega, by have := t.isLt; omega⟩ * g ⟨_, by omega, by have := s.isLt; omega⟩)
  have hxx (t s : Fin N) := memLp_two_mul_of_memLp_four (hx4 ((t : ℤ) - (i : ℤ)))
    (hx4 ((s : ℤ) - (j : ℤ)))
  have hvv (t s : Fin N) := memLp_two_mul_of_memLp_four (hv4 ((t : ℤ) + 1)) (hv4 ((s : ℤ) + 1))
  have hint (t s : Fin N) : Integrable (fun ω ↦ (x ((t : ℤ) - (i : ℤ)) ω *
      x ((s : ℤ) - (j : ℤ)) ω) * (v ((t : ℤ) + 1) ω * v ((s : ℤ) + 1) ω)) P :=
    (hxx t s).integrable_mul (hvv t s)
  have hexp (ω : Ω) : ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *ᵥ firNoiseVec N v ω)) i *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *ᵥ firNoiseVec N v ω)) j =
      ((N : ℝ) ^ 2)⁻¹ * ∑ t : Fin N, ∑ s : Fin N, (x ((t : ℤ) - (i : ℤ)) ω *
        x ((s : ℤ) - (j : ℤ)) ω) * (v ((t : ℤ) + 1) ω * v ((s : ℤ) + 1) ω) := by
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      stationaryDesignMatrix_apply, firNoiseVec_apply, smul_eq_mul]
    rw [show ((N : ℝ)⁻¹ * ∑ t : Fin N, x ((t : ℤ) - (i : ℤ)) ω * v ((t : ℤ) + 1) ω) *
        ((N : ℝ)⁻¹ * ∑ s : Fin N, x ((s : ℤ) - (j : ℤ)) ω * v ((s : ℤ) + 1) ω) =
        ((N : ℝ) ^ 2)⁻¹ * ((∑ t : Fin N, x ((t : ℤ) - (i : ℤ)) ω * v ((t : ℤ) + 1) ω) *
          ∑ s : Fin N, x ((s : ℤ) - (j : ℤ)) ω * v ((s : ℤ) + 1) ω) by ring, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [integral_congr_ae (ae_of_all _ hexp), integral_const_mul,
    integral_finsetSum Finset.univ fun t _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hint t s]
  have hterm (t : Fin N) : (∫ ω, ∑ s : Fin N, (x ((t : ℤ) - (i : ℤ)) ω *
      x ((s : ℤ) - (j : ℤ)) ω) * (v ((t : ℤ) + 1) ω * v ((s : ℤ) + 1) ω) ∂P) = σ_sq * S₀ i j := by
    rw [integral_finsetSum Finset.univ fun s _ ↦ hint t s, Finset.sum_eq_single t]
    · rw [(hind_uv t t).integral_fun_mul_eq_mul_integral (hxx t t).aestronglyMeasurable
        (hvv t t).aestronglyMeasurable, hxcov (t : ℤ) i j,
        show (∫ ω, v ((t : ℤ) + 1) ω * v ((t : ℤ) + 1) ω ∂P) = σ_sq by
          simpa only [sq] using hv.sq_integral_noise ((t : ℤ) + 1), mul_comm]
    · intro s _ hst
      rw [(hind_uv t s).integral_fun_mul_eq_mul_integral (hxx t s).aestronglyMeasurable
          (hvv t s).aestronglyMeasurable,
        (hv.indep_noise.indepFun
          (fun h ↦ hst (Fin.ext (by omega)).symm)).integral_fun_mul_eq_mul_integral
          (hv2 _).aestronglyMeasurable (hv2 _).aestronglyMeasurable,
        hv.mean_zero_noise, zero_mul, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ t) h
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]

/-- **Finite-$N$ input-noise cross-product covariance (stationary design, Theorem 1 eq. (10b))**:
for all $N \ge 1$, $N \mathbb{E}[(\Phi_{\mathrm{stat}}^\top V / N)(\Phi_{\mathrm{stat}}^\top V /
N)^\top] = \sigma^2 \Sigma$. -/
theorem mul_integral_stationaryCross_mul_transpose {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} (hN : 1 ≤ N) {h : ℕ → ℝ}
    {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    (N : ℝ) • Matrix.of (fun i j : Fin n ↦ ∫ ω,
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) i *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) j ∂P) =
      σ_sq • inputCovMatrix n σ_e_sq h := by
  ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine cross_mul_transpose_stationary_of_indep hN (inputCovMatrix n σ_e_sq h)
    hu.memLp_four hv hind (fun t i j ↦ ?_) i j
  rw [show t - (j : ℤ) = (t - (i : ℤ)) + ((i : ℤ) - (j : ℤ)) by ring,
    hu.integral_input_mul_add_eq]; rfl

/-- **Asymptotic input-noise cross-product covariance (stationary design, Theorem 1 eq. (10b))**:
$N \mathbb{E}[(\Phi_{\mathrm{stat}}^\top V / N)(\Phi_{\mathrm{stat}}^\top V / N)^\top] \to
\sigma^2 \Sigma$ as $N \to \infty$. -/
theorem tendsto_mul_integral_stationaryCross_mul_transpose {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) • Matrix.of fun i j : Fin n ↦ ∫ ω,
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) i *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) j ∂P)
      atTop (𝓝 (σ_sq • inputCovMatrix n σ_e_sq h)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hN ↦
    (mul_integral_stationaryCross_mul_transpose hN hu hv hind).symm)

/-- **Asymptotic input-noise cross-product covariance (pre-windowed FIR design, Theorem 1 eq.
(10b))**: $N \mathbb{E}[(\Phi^\top V / N)(\Phi^\top V / N)^\top] \to \sigma^2 \Sigma$ as
$N \to \infty$. -/
theorem tendsto_mul_integral_cross_mul_transpose {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) • Matrix.of fun i j : Fin n ↦ ∫ ω,
      ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) i *
      ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) j ∂P)
      atTop (𝓝 (σ_sq • inputCovMatrix n σ_e_sq h)) := by
  apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
  obtain ⟨hv4, _, _⟩ := memLp_four_noise hv
  obtain ⟨Mu, hMu_ne, hu_b⟩ := eLpNorm_causalLinearProcess_four_le hu hu.summable_abs_filter
  have hu4_bdd (t : ℤ) : eLpNorm (u t) (2 * 2) P ≤ Mu := by
    rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
      show u t = causalLinearProcess h e t from funext (hu.input_eq t)]; exact (hu_b t).1
  let Mv := eLpNorm (v 1) 4 P
  have hv4_bdd (t : ℤ) : eLpNorm (v t) (2 * 2) P ≤ Mv := by
    rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num]; exact (hv.identDistrib_noise t).eLpNorm_eq 4 |>.le
  let Bbd : ℝ≥0∞ := 2 * ((n - 1 : ℕ) : ℝ≥0∞) * Mu * Mv
  have hBbd_ne : Bbd ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (by norm_num) (ENNReal.natCast_ne_top _)) hMu_ne) (hv4 1).eLpNorm_lt_top.ne
  let Bfir (a : Fin n) (N : ℕ) (ω : Ω) := Real.sqrt (N : ℝ) *
    ((N : ℝ)⁻¹ * ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω) a)
  let Bstat (a : Fin n) (N : ℕ) (ω : Ω) := Real.sqrt (N : ℝ) *
    ((N : ℝ)⁻¹ * ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω) a)
  have hd_zero (a : Fin n) : Tendsto (fun N ↦ ∫ ω, (Bfir a N ω - Bstat a N ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (by simpa using tendsto_inv_nat.mul_const (Bbd.toReal ^ 2))
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hpt (ω : Ω) : (Bfir a N ω - Bstat a N ω) ^ 2 =
        (N : ℝ)⁻¹ * (firCrossBoundaryDiff n N u v ω a) ^ 2 := by
      have hd := congrFun (transpose_firDesignMatrix_mulVec_sub_stationary n N u v ω) a
      simp only [Pi.sub_apply] at hd; dsimp only [Bfir, Bstat]
      rw [show _ - _ = (Real.sqrt (N : ℝ) * (N : ℝ)⁻¹) * firCrossBoundaryDiff n N u v ω a by
            rw [← hd]; ring,
        sqrt_mul_inv_nat_eq N, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
    simp_rw [hpt, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_pow_even_le_of_eLpNorm_le (k := 2) (by omega)
      (by decide) hBbd_ne (eLpNorm_firCrossBoundaryDiff_le (by norm_num) n N
        (fun t ↦ (hu.memLp_four t).aestronglyMeasurable)
        (fun t ↦ (hv4 t).aestronglyMeasurable) hu4_bdd hv4_bdd a)).2 (inv_nonneg.mpr hN_pos.le)
  have hstat_lim (a b : Fin n) : Tendsto (fun N ↦ ∫ ω, Bstat a N ω * Bstat b N ω ∂P) atTop
      (𝓝 (σ_sq * inputCovMatrix n σ_e_sq h a b)) := by
    refine ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
      (tendsto_mul_integral_stationaryCross_mul_transpose hu hv hind)) a)) b).congr'
      ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Bstat, Pi.smul_apply, smul_eq_mul,
      mul_sqrt_mul_sqrt_eq])
  have hsq_bdd (a : Fin n) : ∃ C, ∀ᶠ N in atTop, ∫ ω, (Bstat a N ω) ^ 2 ∂P ≤ C :=
    ⟨σ_sq * inputCovMatrix n σ_e_sq h a a + 1,
      ((tendsto_order.mp (by simpa only [← sq] using hstat_lim a a)).2 _ (lt_add_one _)).mono
        fun _ h ↦ h.le⟩
  have h_mem (w : ℤ → Ω → ℝ) (hw : ∀ t, MemLp (w t) 4 P) (a : Fin n) (N : ℕ) :
      MemLp (fun ω ↦ Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ *
        ∑ t : Fin N, w ((t : ℤ) - (a : ℤ)) ω * v ((t : ℤ) + 1) ω)) 2 P :=
    ((memLp_finsetSum (Finset.univ : Finset (Fin N)) fun t _ ↦
      memLp_two_mul_of_memLp_four (hw ((t : ℤ) - (a : ℤ)))
        (hv4 ((t : ℤ) + 1))).const_mul _).const_mul _
  have hBfir_mem (a : Fin n) (N : ℕ) : MemLp (Bfir a N) 2 P := by
    have heq : Bfir a N = fun ω ↦ Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ *
        ∑ t : Fin N, prewindowedInput u ((t : ℤ) - (a : ℤ)) ω * v ((t : ℤ) + 1) ω) := by
      ext ω
      simp only [Bfir, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        firDesignMatrix_apply, firNoiseVec_apply]
    rw [heq]; exact h_mem (prewindowedInput u) (memLp_four_prewindowed hu.memLp_four) a N
  have hBstat_mem (a : Fin n) (N : ℕ) : MemLp (Bstat a N) 2 P := by
    have heq : Bstat a N = fun ω ↦ Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ *
        ∑ t : Fin N, u ((t : ℤ) - (a : ℤ)) ω * v ((t : ℤ) + 1) ω) := by
      ext ω
      simp only [Bstat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        stationaryDesignMatrix_apply, firNoiseVec_apply]
    rw [heq]; exact h_mem u hu.memLp_four a N
  refine (tendsto_integral_mul_of_l2_diff (A := Bfir i) (A' := Bstat i) (B := Bfir j)
    (B' := Bstat j) (fun N _ ↦ hBfir_mem i N) (fun N _ ↦ hBstat_mem i N)
    (fun N _ ↦ hBfir_mem j N) (fun N _ ↦ hBstat_mem j N)
    (hd_zero i) (hd_zero j) (hsq_bdd i) (hsq_bdd j) (hstat_lim i j)).congr'
    ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only [Bfir]; rw [mul_sqrt_mul_sqrt_eq]; simp only [Pi.smul_apply, smul_eq_mul])

/-- **Finite-$N$ noise sample variance second moment (Theorem 1 eq. (10c))**: for all $N \ge 1$,
$N \mathbb{E}[(V^\top V / N - \sigma^2)^2] = \mathbb{E}[v(1)^4] - \sigma^4$. -/
theorem mul_integral_noise_sq_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) {v : ℤ → Ω → ℝ} {σ_sq : ℝ}
    (hv : IsFIRNoiseProcess v σ_sq P) :
    (N : ℝ) * ∫ ω,
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) ^ 2 ∂P =
      (∫ ω, (v 1 ω) ^ 4 ∂P) - σ_sq ^ 2 := by
  obtain ⟨hv4, hv2, hv_m4⟩ := memLp_four_noise hv
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Y (t : Fin N) (ω : Ω) := (v ((t : ℤ) + 1) ω) ^ 2 - σ_sq
  have hY2 (t : Fin N) : MemLp (Y t) 2 P :=
    ((memLp_two_mul_of_memLp_four (hv4 ((t : ℤ) + 1)) (hv4 ((t : ℤ) + 1))).ae_eq
      (ae_of_all _ fun _ ↦ by simp [sq])).sub (memLp_const _)
  have hY_mean (t : Fin N) : ∫ ω, Y t ω ∂P = 0 := by
    rw [integral_sub ((hv2 _).integrable_sq) (integrable_const _), hv.sq_integral_noise,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hY_sq (t : Fin N) : ∫ ω, (Y t ω) ^ 2 ∂P = (∫ ω, (v 1 ω) ^ 4 ∂P) - σ_sq ^ 2 := by
    have h4 : Integrable (fun ω ↦ (v ((t : ℤ) + 1) ω) ^ 4) P := by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (hv4 ((t : ℤ) + 1)).integrable_norm_pow (by norm_num)
    have h2 : Integrable (fun ω ↦ 2 * σ_sq * (v ((t : ℤ) + 1) ω) ^ 2) P :=
      (hv2 ((t : ℤ) + 1)).integrable_sq.const_mul (2 * σ_sq)
    have h42 : Integrable (fun ω ↦ (v ((t : ℤ) + 1) ω) ^ 4 -
        2 * σ_sq * (v ((t : ℤ) + 1) ω) ^ 2) P := h4.sub h2
    simp_rw [show ∀ ω, (Y t ω) ^ 2 = ((v ((t : ℤ) + 1) ω) ^ 4 -
      2 * σ_sq * (v ((t : ℤ) + 1) ω) ^ 2) + σ_sq ^ 2 from fun _ ↦ by dsimp [Y]; ring]
    rw [integral_add h42 (integrable_const _), integral_sub h4 h2, integral_const_mul,
      hv_m4, hv.sq_integral_noise, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have hpt_sq (ω : Ω) : (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ t : Fin N, ∑ s : Fin N, Y t ω * Y s ω := by
    have havg : dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq =
        (N : ℝ)⁻¹ * ∑ t : Fin N, Y t ω := by
      simp only [dotProduct, firNoiseVec_apply, ← sq, Y, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN0]
    rw [havg, mul_pow, inv_pow, sq (∑ t : Fin N, Y t ω), Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hint (t s : Fin N) : Integrable (fun ω ↦ Y t ω * Y s ω) P :=
    (hY2 t).integrable_mul (hY2 s)
  rw [integral_congr_ae (ae_of_all _ hpt_sq), integral_const_mul,
    integral_finsetSum Finset.univ fun t _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hint t s]
  have hrow (t : Fin N) : (∫ ω, ∑ s : Fin N, Y t ω * Y s ω ∂P) =
      (∫ ω, (v 1 ω) ^ 4 ∂P) - σ_sq ^ 2 := by
    rw [integral_finsetSum Finset.univ fun s _ ↦ hint t s, Finset.sum_eq_single t]
    · simpa only [sq] using hY_sq t
    · intro s _ hst
      have hind_Y : IndepFun (Y t) (Y s) P :=
        (hv.indep_noise.indepFun (fun h ↦ hst (Fin.ext (by omega)).symm)).comp
          (by fun_prop : Measurable fun z : ℝ ↦ z ^ 2 - σ_sq)
          (by fun_prop : Measurable fun z : ℝ ↦ z ^ 2 - σ_sq)
      rw [hind_Y.integral_fun_mul_eq_mul_integral
        (hY2 t).aestronglyMeasurable (hY2 s).aestronglyMeasurable, hY_mean t, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ t) h
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]

/-- **Asymptotic noise sample variance second moment (Theorem 1 eq. (10c))**:
$N \mathbb{E}[(V^\top V / N - \sigma^2)^2] \to \mathbb{E}[v(1)^4] - \sigma^4$ as $N \to \infty$. -/
theorem tendsto_mul_integral_noise_sq_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℤ → Ω → ℝ} {σ_sq : ℝ} (hv : IsFIRNoiseProcess v σ_sq P) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * ∫ ω,
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) ^ 2 ∂P)
      atTop (𝓝 ((∫ ω, (v 1 ω) ^ 4 ∂P) - σ_sq ^ 2)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hN ↦
    (mul_integral_noise_sq_sub_sq hN hv).symm)

private lemma isIndependent_prewindowed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {x v : ℤ → Ω → ℝ} (hind : IsIndependentFIRInputNoise n x v P) :
    IsIndependentFIRInputNoise n (prewindowedInput x) v P := fun N ↦
  ((hind N).comp (Measurable.of_eval fun i ↦ by split_ifs <;> fun_prop :
    Measurable fun (f : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) → ℝ) i ↦
      if (i.1 : ℤ) < 0 then 0 else f i) measurable_id).congr
    (.of_forall fun ω ↦ funext fun i ↦ by simp [prewindowedInput_apply]) (.of_forall fun _ ↦ rfl)

/-- Finite-`N` orthogonality of `Φ_statᵀ V / N` and `Φ_statᵀ Φ_stat / N - S₀`. -/
lemma stationaryCross_mul_gram_sub_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {x v : ℤ → Ω → ℝ} {σ_sq : ℝ}
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (hx4 : ∀ t : ℤ, MemLp (x t) 4 P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n x v P)
    (k₁ k₂ l₂ : Fin n) :
    (N : ℝ) * ∫ ω,
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *ᵥ firNoiseVec N v ω)) k₁ *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ * stationaryDesignMatrix n N x ω) -
        S₀) k₂ l₂ ∂P = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | _; · simp
  obtain ⟨_, hv2, _⟩ := memLp_four_noise hv
  let B (ω : Ω) := (N : ℝ)⁻¹ * (∑ t : Fin N, x ((t : ℤ) - (k₂ : ℤ)) ω *
    x ((t : ℤ) - (l₂ : ℤ)) ω) - S₀ k₂ l₂
  have hB2 : MemLp B 2 P := memLp_avg_mul_sub hx4 hx4 _ _ _
  let Iu := Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1); let Iv := Set.Icc (1 : ℤ) (N : ℤ)
  have hiu (t : Fin N) (j : Fin n) : (t : ℤ) - (j : ℤ) ∈ Iu :=
    ⟨by have := j.isLt; omega, by have := t.isLt; omega⟩
  have hind_t (t : Fin N) :
      (fun ω ↦ x ((t : ℤ) - (k₁ : ℤ)) ω * B ω) ⟂ᵢ[P] (fun ω ↦ v ((t : ℤ) + 1) ω) :=
    (hind N).comp (by fun_prop : Measurable fun f : Iu → ℝ ↦ f ⟨_, hiu t k₁⟩ *
        ((N : ℝ)⁻¹ * (∑ s : Fin N, f ⟨_, hiu s k₂⟩ * f ⟨_, hiu s l₂⟩) - S₀ k₂ l₂))
      (by fun_prop : Measurable fun g : Iv → ℝ ↦
        g ⟨(t : ℤ) + 1, by omega, by have := t.isLt; omega⟩)
  have hxB1 (t : Fin N) :=
    ((hx4 ((t : ℤ) - (k₁ : ℤ))).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul hB2
  have hint_t (t : Fin N) :
      Integrable (fun ω ↦ (x ((t : ℤ) - (k₁ : ℤ)) ω * B ω) * v ((t : ℤ) + 1) ω) P :=
    (hind_t t).integrable_mul (hxB1 t) ((hv2 ((t : ℤ) + 1)).integrable one_le_two)
  have hexp (ω : Ω) : ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *ᵥ firNoiseVec N v ω)) k₁ *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *
        stationaryDesignMatrix n N x ω) - S₀) k₂ l₂ =
      (N : ℝ)⁻¹ * ∑ t : Fin N, (x ((t : ℤ) - (k₁ : ℤ)) ω * B ω) * v ((t : ℤ) + 1) ω := by
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, stationaryDesignMatrix_apply, firNoiseVec_apply,
      smul_eq_mul]
    change (N : ℝ)⁻¹ * (∑ t : Fin N, x ((t : ℤ) - (k₁ : ℤ)) ω * v ((t : ℤ) + 1) ω) * B ω = _
    rw [mul_assoc, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [integral_congr_ae (ae_of_all _ hexp), integral_const_mul,
    integral_finsetSum Finset.univ fun t _ ↦ hint_t t,
    Finset.sum_eq_zero fun t _ ↦ by rw [(hind_t t).integral_fun_mul_eq_mul_integral
      (hxB1 t).aestronglyMeasurable (hv2 ((t : ℤ) + 1)).aestronglyMeasurable,
      hv.mean_zero_noise ((t : ℤ) + 1), mul_zero],
    mul_zero, mul_zero]

/-- Finite-`N` orthogonality of `Vᵀ V / N - σ²` and `Φ_statᵀ V / N`. -/
lemma noise_sub_mul_stationaryCross_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {x v : ℤ → Ω → ℝ} {σ_sq : ℝ}
    (hx4 : ∀ t : ℤ, MemLp (x t) 4 P) (hx0 : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n x v P) (k : Fin n) :
    (N : ℝ) * ∫ ω,
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *ᵥ firNoiseVec N v ω)) k ∂P = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | _; · simp
  obtain ⟨hv4, hv2, _⟩ := memLp_four_noise hv
  let A (ω : Ω) := (N : ℝ)⁻¹ * (∑ t : Fin N, v ((t : ℤ) + 1) ω * v ((t : ℤ) + 1) ω) - σ_sq
  have hA2 : MemLp A 2 P := memLp_avg_mul_sub hv4 hv4 _ _ _
  let Iu := Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1); let Iv := Set.Icc (1 : ℤ) (N : ℤ)
  have hiv (t : Fin N) : (t : ℤ) + 1 ∈ Iv := ⟨by omega, by have := t.isLt; omega⟩
  have hind_t (t : Fin N) : x ((t : ℤ) - (k : ℤ)) ⟂ᵢ[P] (fun ω ↦ A ω * v ((t : ℤ) + 1) ω) :=
    (hind N).comp (by fun_prop : Measurable fun f : Iu → ℝ ↦
        f ⟨(t : ℤ) - (k : ℤ), by have := k.isLt; omega, by have := t.isLt; omega⟩)
      (by fun_prop : Measurable fun g : Iv → ℝ ↦
        ((N : ℝ)⁻¹ * (∑ s : Fin N, g ⟨_, hiv s⟩ * g ⟨_, hiv s⟩) - σ_sq) * g ⟨_, hiv t⟩)
  have hAv1 (t : Fin N) := hA2.integrable_mul (hv2 ((t : ℤ) + 1))
  have hint_t (t : Fin N) :
      Integrable (fun ω ↦ x ((t : ℤ) - (k : ℤ)) ω * (A ω * v ((t : ℤ) + 1) ω)) P :=
    (hind_t t).integrable_mul (((hx4 ((t : ℤ) - (k : ℤ))).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable one_le_two) (hAv1 t)
  have hexp (ω : Ω) : (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *ᵥ firNoiseVec N v ω)) k =
      (N : ℝ)⁻¹ * ∑ t : Fin N, x ((t : ℤ) - (k : ℤ)) ω * (A ω * v ((t : ℤ) + 1) ω) := by
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      stationaryDesignMatrix_apply, firNoiseVec_apply, smul_eq_mul, div_eq_inv_mul]
    change A ω * ((N : ℝ)⁻¹ * ∑ t : Fin N, x ((t : ℤ) - (k : ℤ)) ω * v ((t : ℤ) + 1) ω) = _
    rw [mul_left_comm, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [integral_congr_ae (ae_of_all _ hexp), integral_const_mul,
    integral_finsetSum Finset.univ fun t _ ↦ hint_t t,
    Finset.sum_eq_zero fun t _ ↦ by rw [(hind_t t).integral_fun_mul_eq_mul_integral
      ((hx4 ((t : ℤ) - (k : ℤ))).mono_exponent
        (by norm_num : (2 : ℝ≥0∞) ≤ 4)).aestronglyMeasurable
      (hAv1 t).aestronglyMeasurable, hx0 ((t : ℤ) - (k : ℤ)), zero_mul], mul_zero, mul_zero]

/-- Finite-`N` orthogonality of `Vᵀ V / N - σ²` and `Φ_statᵀ Φ_stat / N - S₀`. -/
lemma noise_sub_mul_stationaryGram_sub_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {x v : ℤ → Ω → ℝ} {σ_sq : ℝ}
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (hx4 : ∀ t : ℤ, MemLp (x t) 4 P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n x v P) (i j : Fin n) :
    (N : ℝ) * ∫ ω,
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ * stationaryDesignMatrix n N x ω) -
        S₀) i j ∂P = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | _; · simp
  obtain ⟨hv4, _, _⟩ := memLp_four_noise hv
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A (ω : Ω) := (N : ℝ)⁻¹ * (∑ t : Fin N, v ((t : ℤ) + 1) ω * v ((t : ℤ) + 1) ω) - σ_sq
  let B (ω : Ω) := (N : ℝ)⁻¹ * (∑ t : Fin N, x ((t : ℤ) - (i : ℤ)) ω *
    x ((t : ℤ) - (j : ℤ)) ω) - S₀ i j
  have hA2 : MemLp A 2 P := memLp_avg_mul_sub hv4 hv4 _ _ _
  have hB2 : MemLp B 2 P := memLp_avg_mul_sub hx4 hx4 _ _ _
  let Iu := Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1); let Iv := Set.Icc (1 : ℤ) (N : ℤ)
  have hB_meas : Measurable (fun f : Iu → ℝ ↦ (N : ℝ)⁻¹ * (∑ t : Fin N,
      f ⟨(t : ℤ) - (i : ℤ), by have := i.isLt; omega, by have := t.isLt; omega⟩ *
      f ⟨(t : ℤ) - (j : ℤ), by have := j.isLt; omega, by have := t.isLt; omega⟩) - S₀ i j) := by
    fun_prop
  have hA_meas : Measurable (fun g : Iv → ℝ ↦ (N : ℝ)⁻¹ * (∑ t : Fin N,
      g ⟨(t : ℤ) + 1, by omega, by have := t.isLt; omega⟩ *
      g ⟨(t : ℤ) + 1, by omega, by have := t.isLt; omega⟩) - σ_sq) := by
    fun_prop
  have hind_BA : B ⟂ᵢ[P] A := (hind N).comp hB_meas hA_meas
  have hA_mean : ∫ ω, A ω ∂P = 0 := by
    have hv_sq (t : Fin N) : Integrable (fun ω ↦ v ((t : ℤ) + 1) ω * v ((t : ℤ) + 1) ω) P :=
      (memLp_two_mul_of_memLp_four (hv4 ((t : ℤ) + 1)) (hv4 ((t : ℤ) + 1))).integrable one_le_two
    have hi_t : Integrable (fun ω ↦ ∑ t : Fin N, v ((t : ℤ) + 1) ω * v ((t : ℤ) + 1) ω) P :=
      integrable_finsetSum Finset.univ fun t _ ↦ hv_sq t
    simp only [A]
    rw [integral_sub (hi_t.const_mul _) (integrable_const _), integral_const_mul,
      integral_finsetSum Finset.univ fun t _ ↦ hv_sq t]
    simp_rw [show ∀ t : Fin N, ∫ ω, v ((t : ℤ) + 1) ω * v ((t : ℤ) + 1) ω ∂P = σ_sq from
      fun t ↦ by simpa only [sq] using hv.sq_integral_noise ((t : ℤ) + 1), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ, smul_eq_mul,
      one_mul]; field_simp [hN0]; ring
  have hexp_BA (ω : Ω) :
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) *
        ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ * stationaryDesignMatrix n N x ω) -
          S₀) i j = B ω * A ω := by
    have hA_eq : dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq = A ω := by
      dsimp only [A]; simp only [dotProduct, firNoiseVec_apply, div_eq_inv_mul]
    have hB_eq : ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N x ω)ᵀ *
        stationaryDesignMatrix n N x ω) - S₀) i j = B ω := by
      dsimp only [B]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, stationaryDesignMatrix_apply, smul_eq_mul]
    rw [hA_eq, hB_eq, mul_comm]
  rw [integral_congr_ae (ae_of_all _ hexp_BA),
    hind_BA.integral_fun_mul_eq_mul_integral hB2.aestronglyMeasurable hA2.aestronglyMeasurable,
    hA_mean, mul_zero, mul_zero]

/-- **Finite-$N$ uncorrelatedness between $\Phi^\top V / N$ and $\Phi^\top \Phi / N - \Sigma$
(pre-windowed FIR design, Theorem 1 eq. (10d))**. -/
theorem mul_integral_cross_mul_gram_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    (k₁ k₂ l₂ : Fin n) :
    (N : ℝ) * ∫ ω,
      ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) k₁ *
      ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h) k₂ l₂ ∂P = 0 :=
  stationaryCross_mul_gram_sub_eq_zero_of_indep (inputCovMatrix n σ_e_sq h)
    (memLp_four_prewindowed hu.memLp_four) hv (isIndependent_prewindowed hind) k₁ k₂ l₂

/-- **Finite-$N$ uncorrelatedness between $\Phi_{\mathrm{stat}}^\top V / N$ and
$\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}} / N - \Sigma$ (stationary design,
Theorem 1 eq. (10d))**. -/
theorem mul_integral_stationaryCross_mul_gram_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    (k₁ k₂ l₂ : Fin n) :
    (N : ℝ) * ∫ ω,
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) k₁ *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h) k₂ l₂ ∂P = 0 :=
  stationaryCross_mul_gram_sub_eq_zero_of_indep (inputCovMatrix n σ_e_sq h) hu.memLp_four hv hind
    k₁ k₂ l₂

/-- **Finite-$N$ uncorrelatedness between $V^\top V / N - \sigma^2$ and $\Phi^\top V / N$
(pre-windowed FIR design, Theorem 1 eq. (10e))**. -/
theorem mul_integral_noise_sub_mul_cross_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    (k : Fin n) :
    (N : ℝ) * ∫ ω,
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) *
      ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) k ∂P = 0 :=
  noise_sub_mul_stationaryCross_eq_zero_of_indep (memLp_four_prewindowed hu.memLp_four)
    (integral_prewindowed_eq_zero hu.integral_input_eq_zero) hv (isIndependent_prewindowed hind) k

/-- **Finite-$N$ uncorrelatedness between $V^\top V / N - \sigma^2$ and
$\Phi_{\mathrm{stat}}^\top V / N$ (stationary design, Theorem 1 eq. (10e))**. -/
theorem mul_integral_noise_sub_mul_stationaryCross_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    (k : Fin n) :
    (N : ℝ) * ∫ ω,
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) k ∂P = 0 :=
  noise_sub_mul_stationaryCross_eq_zero_of_indep hu.memLp_four hu.integral_input_eq_zero hv hind k

/-- **Finite-$N$ uncorrelatedness between $V^\top V / N - \sigma^2$ and
$\Phi^\top \Phi / N - \Sigma$ (pre-windowed FIR design, Theorem 1 eq. (10f))**. -/
theorem mul_integral_noise_sub_mul_gram_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    (i j : Fin n) :
    (N : ℝ) * ∫ ω,
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) *
      ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h) i j ∂P = 0 :=
  noise_sub_mul_stationaryGram_sub_eq_zero_of_indep (inputCovMatrix n σ_e_sq h)
    (memLp_four_prewindowed hu.memLp_four) hv (isIndependent_prewindowed hind) i j

/-- **Finite-$N$ uncorrelatedness between $V^\top V / N - \sigma^2$ and
$\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}} / N - \Sigma$ (stationary design,
Theorem 1 eq. (10f))**. -/
theorem mul_integral_noise_sub_mul_stationaryGram_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n N : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    (i j : Fin n) :
    (N : ℝ) * ∫ ω,
      (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq) *
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h) i j ∂P = 0 :=
  noise_sub_mul_stationaryGram_sub_eq_zero_of_indep (inputCovMatrix n σ_e_sq h)
    hu.memLp_four hv hind i j

end FiniteNMoments

/-! ### 2. Mixed-Filter Quadratic $L^2$ Tail Bound and Product-Space $M$-Dependence -/

section MixedFilterAndMDependence

private lemma rpow_le_one_add_rpow {y r p : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (hrp : r ≤ p) :
    y ^ r ≤ 1 + y ^ p := by
  by_cases hy1 : y ≤ 1
  · linarith [Real.rpow_le_one hy hy1 hr, Real.rpow_nonneg hy p]
  · linarith [Real.rpow_le_rpow_of_exponent_le (not_le.mp hy1).le hrp]

/-- Monotonicity of `L^r` membership and `1 + C` moment bound for `r ≤ p`. -/
lemma memLp_mono_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {r p C : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) P) (hC : ∫ ω, |f ω| ^ p ∂P ≤ C) :
    MemLp f (ENNReal.ofReal r) P ∧ ∫ ω, |f ω| ^ r ∂P ≤ 1 + C := by
  have hm := hf.mono_exponent (ENNReal.ofReal_le_ofReal hrp)
  have hi : Integrable (fun ω ↦ |f ω| ^ r) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  have hip : Integrable (fun ω ↦ |f ω| ^ p) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (hr.le.trans hrp)] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (hr.trans_le hrp)).ne' ENNReal.ofReal_ne_top
  refine ⟨hm, (integral_mono hi ((integrable_const 1).fun_add hip) fun _ ↦
    rpow_le_one_add_rpow (abs_nonneg _) hr.le hrp).trans ?_⟩
  rw [integral_add (integrable_const 1) hip, integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith

/-- `eLpNorm` bound from an integral `|f|^q ≤ C` bound. -/
lemma eLpNorm_rpow_le_of_integral_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {q C : ℝ} (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) P)
    (hC : ∫ ω, |f ω| ^ q ∂P ≤ C) :
    eLpNorm f (ENNReal.ofReal q) P ≤ ENNReal.ofReal (C ^ (1 / q)) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  simp_rw [fun ω ↦ show ‖f ω‖ₑ ^ q = ENNReal.ofReal (|f ω| ^ q) by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]]
  have hi : Integrable (fun ω ↦ |f ω| ^ q) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      hf.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hC
    (by positivity))

/-- Integral `|f|^q` bound from an `eLpNorm` bound. -/
lemma integral_abs_rpow_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hf : MemLp f (ENNReal.ofReal q) P) (hle : eLpNorm f (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) :
    ∫ ω, |f ω| ^ q ∂P ≤ B ^ q := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le] at hle
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (B ^ q) := by
    have h1 := ENNReal.rpow_le_rpow hle hq.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hB hq.le] at h1
  simp_rw [fun ω ↦ show ‖f ω‖ₑ ^ q = ENNReal.ofReal (|f ω| ^ q) by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]] at hlint
  have hint : Integrable (fun ω ↦ |f ω| ^ q) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      hf.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rwa [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hB _)] at hlint

private lemma eLpNorm_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {C : ℝ} (hf : MemLp f 4 P) (hC : ∫ ω, (f ω) ^ 4 ∂P ≤ C) :
    eLpNorm f 4 P ≤ ENNReal.ofReal (C ^ (1 / 4 : ℝ)) := by
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  simpa only [← h4] using eLpNorm_rpow_le_of_integral_abs_rpow (by norm_num : (0 : ℝ) < 4)
    (h4 ▸ hf) (by simpa only [Real.rpow_ofNat, (by decide : Even 4).pow_abs] using hC)

/-- Delay-shifted impulse response filter `(shiftFilter d α)(k) = α(k - d)` for `d ≤ k`. -/
def shiftFilter (d : ℕ) (α : ℕ → ℝ) (k : ℕ) : ℝ := if d ≤ k then α (k - d) else 0

/-- `ℓ¹` invariance of `shiftFilter d α`. -/
lemma summable_abs_shiftFilter {d : ℕ} {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) :
    Summable (fun k : ℕ ↦ |shiftFilter d α k|) ∧
      ∑' k : ℕ, |shiftFilter d α k| = ∑' k : ℕ, |α k| := by
  have hhas : HasSum (fun k : ℕ ↦ |shiftFilter d α k|) (∑' k : ℕ, |α k|) := by
    rw [← hasSum_nat_add_iff' d, Finset.sum_eq_zero fun i hi ↦ by
        simp [shiftFilter, not_le.mpr (Finset.mem_range.mp hi)], sub_zero,
      show (fun k : ℕ ↦ |shiftFilter d α (k + d)|) = fun k ↦ |α k| by ext k; simp [shiftFilter]]
    exact hα.hasSum
  exact ⟨hhas.summable, hhas.tsum_eq⟩

/-- Equivalence between filtering with `shiftFilter d α` and delaying by `d`. -/
lemma causalLinearProcess_shiftFilter_eq {Ω : Type*} (d : ℕ) (α : ℕ → ℝ)
    (x : ℤ → Ω → ℝ) (s : ℤ) (ω : Ω) :
    causalLinearProcess (shiftFilter d α) x s ω = causalLinearProcess α x (s - (d : ℤ)) ω := by
  simp only [causalLinearProcess_apply]
  have hshift : (fun k : ℕ ↦ shiftFilter d α (k + d) * x (s - ((k + d : ℕ) : ℤ)) ω) =
      fun k ↦ α k * x (s - (d : ℤ) - (k : ℤ)) ω := by
    ext k; simp only [shiftFilter, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    congr 2; push_cast; ring
  by_cases hS : Summable (fun k : ℕ ↦ α k * x (s - (d : ℤ) - (k : ℤ)) ω)
  · have hhas : HasSum (fun k : ℕ ↦ shiftFilter d α k * x (s - (k : ℤ)) ω)
        (∑' k : ℕ, α k * x (s - (d : ℤ) - (k : ℤ)) ω) := by
      rw [← hasSum_nat_add_iff' d, Finset.sum_eq_zero fun i hi ↦ by
          simp [shiftFilter, not_le.mpr (Finset.mem_range.mp hi)], sub_zero, hshift]
      exact hS.hasSum
    exact hhas.tsum_eq
  · rw [tsum_eq_zero_of_not_summable fun hs ↦ hS (by rwa [← summable_nat_add_iff d, hshift] at hs),
      tsum_eq_zero_of_not_summable hS]

/-- Almost-everywhere linearity of `causalLinearProcess` in the filter coefficients. -/
lemma causalLinearProcess_linear_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ℤ → Ω → ℝ} (hx_mem4 : ∀ t : ℤ, MemLp (x t) 4 P)
    {Cx4 : ℝ} (hCx4 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 4 ∂P ≤ Cx4) (c d : ℝ)
    {φ ψ : ℕ → ℝ} (hφ : Summable (fun k : ℕ ↦ |φ k|)) (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (s : ℤ) :
    ∀ᵐ ω ∂P, causalLinearProcess (fun k ↦ c * φ k + d * ψ k) x s ω =
      c * causalLinearProcess φ x s ω + d * causalLinearProcess ψ x s ω := by
  have hx_bdd (t : ℤ) := eLpNorm_four_le (hx_mem4 t) (hCx4 t)
  filter_upwards
    [ae_summable_abs_mul_lag_of_eLpNorm_le (p := 4) (by norm_num) ENNReal.ofReal_ne_top hφ
      (fun t ↦ (hx_mem4 t).aestronglyMeasurable) hx_bdd s,
     ae_summable_abs_mul_lag_of_eLpNorm_le (p := 4) (by norm_num) ENNReal.ofReal_ne_top hψ
      (fun t ↦ (hx_mem4 t).aestronglyMeasurable) hx_bdd s] with ω hω1 hω2
  simp only [causalLinearProcess_apply]
  rw [show (fun k : ℕ ↦ (c * φ k + d * ψ k) * x (s - (k : ℤ)) ω) =
      fun k ↦ c * (φ k * x (s - (k : ℤ)) ω) + d * (ψ k * x (s - (k : ℤ)) ω) from
    funext fun _ ↦ by ring, (hω1.of_abs.mul_left c).tsum_add (hω2.of_abs.mul_left d),
    tsum_mul_left, tsum_mul_left]

/-- **Mixed-filter centered quadratic $L^2$ tail bound**: for any independent zero-mean
sequence $(x_t)$ with uniformly bounded fourth moments $\mathbb{E}[x_t^4] \le C_{x4}$, any two
absolutely summable causal filters $\varphi, \psi : \mathbb{N} \to \mathbb{R}$, and any shifts
$\tau_1, \tau_2 \in \mathbb{Z}$,
$\mathbb{E}\big[(\sum_{t=1}^N (w_\varphi(t - \tau_1) w_\psi(t - \tau_2) -
\mathbb{E}[w_\varphi(t - \tau_1) w_\psi(t - \tau_2)]))^2\big]
\le 16 \|\varphi\|_1^2 \|\psi\|_1^2 C_{x4} N$. -/
theorem integral_sum_Icc_linearProcess_mul_linearProcess_sub_sq_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem4 : ∀ t : ℤ, MemLp (x t) 4 P) {Cx4 : ℝ} (hCx4 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 4 ∂P ≤ Cx4)
    {φ ψ : ℕ → ℝ} (hφ : Summable (fun k : ℕ ↦ |φ k|)) (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (N : ℕ) (τ₁ τ₂ : ℤ) :
    ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      (causalLinearProcess φ x (t - τ₁) ω * causalLinearProcess ψ x (t - τ₂) ω -
        ∫ ω', causalLinearProcess φ x (t - τ₁) ω' *
          causalLinearProcess ψ x (t - τ₂) ω' ∂P)) ^ 2 ∂P ≤
      16 * (∑' k : ℕ, |φ k|) ^ 2 * (∑' k : ℕ, |ψ k|) ^ 2 * Cx4 * (N : ℝ) := by
  have hCx4_nn : 0 ≤ Cx4 := (integral_nonneg fun _ ↦ by positivity).trans (hCx4 0)
  let Sφ := ∑' k : ℕ, |φ k|; let Sψ := ∑' k : ℕ, |ψ k|
  have hSφ_nn : 0 ≤ Sφ := tsum_nonneg fun _ ↦ abs_nonneg _
  have hSψ_nn : 0 ≤ Sψ := tsum_nonneg fun _ ↦ abs_nonneg _
  by_cases hzero : Sφ = 0 ∨ Sψ = 0
  · have hzero_proc {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
        (hα0 : ∑' k : ℕ, |α k| = 0) (s : ℤ) (ω' : Ω) :
        ∑' k : ℕ, α k * x (s - (k : ℤ)) ω' = 0 := by
      have hk (k : ℕ) : α k = 0 := abs_eq_zero.mp <| le_antisymm
        ((hα.le_tsum k fun _ _ ↦ abs_nonneg _).trans_eq hα0) (abs_nonneg _)
      simp [hk]
    have h0 (ω : Ω) : (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (causalLinearProcess φ x (t - τ₁) ω * causalLinearProcess ψ x (t - τ₂) ω -
          ∫ ω', causalLinearProcess φ x (t - τ₁) ω' * causalLinearProcess ψ x (t - τ₂) ω' ∂P)) =
        0 := by
      simp only [causalLinearProcess_apply]
      rcases hzero with hφ0 | hψ0 <;> [simp [hzero_proc hφ hφ0]; simp [hzero_proc hψ hψ0]]
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  push Not at hzero
  have hSφ_pos : 0 < Sφ := lt_of_le_of_ne hSφ_nn hzero.1.symm
  have hSψ_pos : 0 < Sψ := lt_of_le_of_ne hSψ_nn hzero.2.symm
  let m₀ : ℤ := min τ₁ τ₂
  let d₁ : ℕ := (τ₁ - m₀).toNat; let d₂ : ℕ := (τ₂ - m₀).toNat
  let φ' := shiftFilter d₁ φ; let ψ' := shiftFilter d₂ ψ
  obtain ⟨hφ'_sum, hφ'_tsum⟩ := summable_abs_shiftFilter hφ
  obtain ⟨hψ'_sum, hψ'_tsum⟩ := summable_abs_shiftFilter hψ
  let c : ℝ := Real.sqrt (Sψ / Sφ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hSψ_pos hSφ_pos)
  have hc_sum_eq : c * Sφ + c⁻¹ * Sψ = 2 * Real.sqrt (Sφ * Sψ) := by
    have hc_eq : c = Real.sqrt Sψ / Real.sqrt Sφ := Real.sqrt_div hSψ_nn Sφ
    have hs1 : Real.sqrt Sφ ≠ 0 := (Real.sqrt_pos.mpr hSφ_pos).ne'
    have hs2 : Real.sqrt Sψ ≠ 0 := (Real.sqrt_pos.mpr hSψ_pos).ne'
    rw [hc_eq, inv_div, Real.sqrt_mul hSφ_nn, div_mul_eq_mul_div, div_mul_eq_mul_div]
    field_simp [hs1, hs2]
    rw [Real.sq_sqrt hSφ_nn, Real.sq_sqrt hSψ_nn]; ring
  let αS (s : ℝ) : ℕ → ℝ := fun k ↦ c * φ' k + (s * c⁻¹) * ψ' k
  have hα_sum (s : ℝ) (hs : |s| = 1) : Summable (fun k ↦ |αS s k|) ∧
      ∑' k, |αS s k| ≤ 2 * Real.sqrt (Sφ * Sψ) := by
    have hbd (k : ℕ) : |αS s k| ≤ c * |φ' k| + c⁻¹ * |ψ' k| := (abs_add_le _ _).trans_eq <| by
      rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_mul, hs, one_mul,
        abs_of_pos (inv_pos.mpr hc_pos)]
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbd
      ((hφ'_sum.mul_left c).add (hψ'_sum.mul_left c⁻¹))
    refine ⟨hsum, (Summable.tsum_le_tsum hbd hsum
      ((hφ'_sum.mul_left c).add (hψ'_sum.mul_left c⁻¹))).trans ?_⟩
    rw [(hφ'_sum.mul_left c).tsum_add (hψ'_sum.mul_left c⁻¹), tsum_mul_left, tsum_mul_left,
      hφ'_tsum, hψ'_tsum, hc_sum_eq]
  have hmem4 {α : ℕ → ℝ} (hα : Summable (fun k ↦ |α k|)) (s : ℤ) :
      MemLp (causalLinearProcess α x s) 4 P :=
    memLp_causalLinearProcess_of_eLpNorm_le (by norm_num) ENNReal.ofReal_ne_top hα
      (fun t ↦ (hx_mem4 t).aestronglyMeasurable) (fun t ↦ eLpNorm_four_le (hx_mem4 t) (hCx4 t)) s
  let S_AB (ω : Ω) := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    (causalLinearProcess φ x (t - τ₁) ω * causalLinearProcess ψ x (t - τ₂) ω -
      ∫ ω', causalLinearProcess φ x (t - τ₁) ω' * causalLinearProcess ψ x (t - τ₂) ω' ∂P)
  let S_sign (s : ℝ) (ω : Ω) := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    (causalLinearProcess (αS s) x (t - m₀) ω * causalLinearProcess (αS s) x (t - m₀) ω -
      ∫ ω', causalLinearProcess (αS s) x (t - m₀) ω' *
        causalLinearProcess (αS s) x (t - m₀) ω' ∂P)
  have hshift_φ (t : ℤ) (ω : Ω) :
      causalLinearProcess φ x (t - τ₁) ω = causalLinearProcess φ' x (t - m₀) ω := by
    rw [show t - τ₁ = (t - m₀) - (d₁ : ℤ) by have := min_le_left τ₁ τ₂; dsimp [d₁]; omega,
      causalLinearProcess_shiftFilter_eq]
  have hshift_ψ (t : ℤ) (ω : Ω) :
      causalLinearProcess ψ x (t - τ₂) ω = causalLinearProcess ψ' x (t - m₀) ω := by
    rw [show t - τ₂ = (t - m₀) - (d₂ : ℤ) by have := min_le_right τ₁ τ₂; dsimp [d₂]; omega,
      causalLinearProcess_shiftFilter_eq]
  have hsign_stat (s : ℝ) (hs : |s| = 1) : MemLp (S_sign s) 2 P ∧
      ∫ ω, (S_sign s ω) ^ 2 ∂P ≤ 64 * Sφ ^ 2 * Sψ ^ 2 * Cx4 * (N : ℝ) := by
    obtain ⟨hsum_s, htsum_s⟩ := hα_sum s hs
    refine ⟨memLp_finsetSum _ fun t _ ↦
      (memLp_two_mul_of_memLp_four (hmem4 hsum_s _) (hmem4 hsum_s _)).sub (memLp_const _), ?_⟩
    have hpow4 : (∑' k, |αS s k|) ^ 4 ≤ 16 * Sφ ^ 2 * Sψ ^ 2 :=
      (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) htsum_s 4).trans_eq <| by
        rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
          show (Real.sqrt (Sφ * Sψ)) ^ 4 = ((Real.sqrt (Sφ * Sψ)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (mul_nonneg hSφ_nn hSψ_nn)]; ring
    exact (integral_sum_Icc_linearProcess_mul_sub_sq_le hx_ind hx_mean hx_mem4 hCx4
      hsum_s N m₀ m₀).trans (by nlinarith [mul_nonneg hCx4_nn (Nat.cast_nonneg N)])
  have hpt_exp (t : ℤ) : 4 * (∫ ω', causalLinearProcess φ x (t - τ₁) ω' *
        causalLinearProcess ψ x (t - τ₂) ω' ∂P) =
      (∫ ω', causalLinearProcess (αS 1) x (t - m₀) ω' *
        causalLinearProcess (αS 1) x (t - m₀) ω' ∂P) -
      (∫ ω', causalLinearProcess (αS (-1)) x (t - m₀) ω' *
        causalLinearProcess (αS (-1)) x (t - m₀) ω' ∂P) := by
    have hsumP := (hα_sum 1 abs_one).1; have hsumM := (hα_sum (-1) (by norm_num)).1
    rw [← integral_const_mul, ← integral_sub
      ((memLp_two_mul_of_memLp_four (hmem4 hsumP _) (hmem4 hsumP _)).integrable one_le_two)
      ((memLp_two_mul_of_memLp_four (hmem4 hsumM _) (hmem4 hsumM _)).integrable one_le_two)]
    refine integral_congr_ae ?_
    filter_upwards [causalLinearProcess_linear_ae hx_mem4 hCx4 c (1 * c⁻¹) hφ'_sum hψ'_sum _,
      causalLinearProcess_linear_ae hx_mem4 hCx4 c ((-1) * c⁻¹) hφ'_sum hψ'_sum _]
      with ω' hPω hMω
    rw [hshift_φ, hshift_ψ, hPω, hMω]; have hc0 := hc_pos.ne'; field_simp [hc0]; ring
  have hS_rel : ∀ᵐ ω ∂P, 4 * S_AB ω = S_sign 1 ω - S_sign (-1) ω := by
    filter_upwards [(eventually_all_finset _).mpr fun t _ ↦
        causalLinearProcess_linear_ae hx_mem4 hCx4 c (1 * c⁻¹) hφ'_sum hψ'_sum (t - m₀),
      (eventually_all_finset _).mpr fun t _ ↦
        causalLinearProcess_linear_ae hx_mem4 hCx4 c ((-1) * c⁻¹) hφ'_sum hψ'_sum (t - m₀)]
      with ω hPω hMω
    dsimp only [S_AB, S_sign]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [mul_sub, hpt_exp t, hshift_φ, hshift_ψ, hPω t ht, hMω t ht]
    have hc0 := hc_pos.ne'; field_simp [hc0]; ring
  have h16_eq : 16 * ∫ ω, (S_AB ω) ^ 2 ∂P = ∫ ω, (S_sign 1 ω - S_sign (-1) ω) ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hS_rel.mono fun ω hω ↦ ?_)
    dsimp only; rw [← hω]; ring
  obtain ⟨hP_mem2, hP_bound⟩ := hsign_stat 1 abs_one
  obtain ⟨hM_mem2, hM_bound⟩ := hsign_stat (-1) (by norm_num)
  have hPM_le : ∫ ω, (S_sign 1 ω - S_sign (-1) ω) ^ 2 ∂P ≤
      2 * ∫ ω, (S_sign 1 ω) ^ 2 ∂P + 2 * ∫ ω, (S_sign (-1) ω) ^ 2 ∂P := by
    have hi := integral_mono (hP_mem2.sub hM_mem2).integrable_sq
      ((hP_mem2.integrable_sq.const_mul 2).fun_add (hM_mem2.integrable_sq.const_mul 2)) fun ω ↦
      show (S_sign 1 ω - S_sign (-1) ω) ^ 2 ≤ 2 * (S_sign 1 ω) ^ 2 + 2 * (S_sign (-1) ω) ^ 2 by
        nlinarith [sq_nonneg (S_sign 1 ω + S_sign (-1) ω)]
    change _ ≤ ∫ ω, 2 * (S_sign 1 ω) ^ 2 + 2 * (S_sign (-1) ω) ^ 2 ∂P at hi
    rwa [integral_add (hP_mem2.integrable_sq.const_mul 2) (hM_mem2.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hi
  change ∫ ω, (S_AB ω) ^ 2 ∂P ≤ _; linarith

/-- Mutually independent sequences $e'$ and $v'$ lifted to the two factors of
$(\Omega \times \Omega, P \otimes P)$ form a single jointly independent family over
$\mathbb{Z} \oplus \mathbb{Z}$. -/
theorem iIndepFun_sum_elim_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e' v' : ℤ → Ω → ℝ}
    (he_ind : iIndepFun e' P) (hv_ind : iIndepFun v' P) :
    iIndepFun (Sum.elim (fun z (p : Ω × Ω) ↦ e' z p.1) (fun z (p : Ω × Ω) ↦ v' z p.2))
      (P.prod P) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let S₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hS_eq : S = S₁.image Sum.inl ∪ S₂.image Sum.inr := by
    ext x; rcases x with z | w <;> simp [S₁, S₂]
  have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hinter : (⋂ s ∈ S, (Sum.elim (fun z (p : Ω × Ω) ↦ e' z p.1)
      (fun w (p : Ω × Ω) ↦ v' w p.2) s) ⁻¹' sets s) =
      (⋂ z ∈ S₁, e' z ⁻¹' sets (Sum.inl z)) ×ˢ (⋂ w ∈ S₂, v' w ⁻¹' sets (Sum.inr w)) := by
    ext ⟨ω₁, ω₂⟩; simp only [mem_iInter, mem_preimage, mem_prod, S₁, S₂, Finset.mem_preimage]
    exact ⟨fun h ↦ ⟨fun z hz ↦ h (Sum.inl z) hz, fun w hw ↦ h (Sum.inr w) hw⟩,
      fun ⟨hA, hB⟩ s hs ↦ by rcases s with z | w <;> [exact hA z hs; exact hB w hs]⟩
  rw [hinter, Measure.prod_prod,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp he_ind) S₁ fun z hz ↦
      hsets (Sum.inl z) (Finset.mem_preimage.mp hz),
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hv_ind) S₂ fun w hw ↦
      hsets (Sum.inr w) (Finset.mem_preimage.mp hw),
    hS_eq, Finset.prod_union hdisj, Finset.prod_image fun _ _ _ _ h ↦ Sum.inl.inj h,
    Finset.prod_image fun _ _ _ _ h ↦ Sum.inr.inj h]
  congr 1 <;> refine Finset.prod_congr rfl fun z _ ↦ ?_
  · rw [show (Sum.elim (fun z (p : Ω × Ω) ↦ e' z p.1) (fun z (p : Ω × Ω) ↦ v' z p.2)
      (Sum.inl z)) ⁻¹' sets (Sum.inl z) = (e' z ⁻¹' sets (Sum.inl z)) ×ˢ univ by ext; simp,
      Measure.prod_prod, measure_univ, mul_one]
  · rw [show (Sum.elim (fun z (p : Ω × Ω) ↦ e' z p.1) (fun z (p : Ω × Ω) ↦ v' z p.2)
      (Sum.inr z)) ⁻¹' sets (Sum.inr z) = univ ×ˢ (v' z ⁻¹' sets (Sum.inr z)) by ext; simp,
      Measure.prod_prod, measure_univ, one_mul]

/-- Any array $x_{N, t}(p) = f_{N, t}((e'(t + d_0 - k, p_1))_{k < L}, v'(t, p_2))$ measurable
in a sliding innovation block of length $L$ and current noise $v'(t)$ on $(\Omega \times \Omega,
P \otimes P)$ is $L$-dependent (`IsMDependentArray L x (P.prod P)`). -/
theorem isMDependentArray_prod_block {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} (d₀ : ℤ)
    {e' v' : ℤ → Ω → ℝ} {f : ℕ → ℕ → (Fin L → ℝ) × ℝ → E} {x : ℕ → ℕ → Ω × Ω → E}
    (he_meas : ∀ z : ℤ, Measurable (e' z)) (hv_meas : ∀ z : ℤ, Measurable (v' z))
    (he_ind : iIndepFun e' P) (hv_ind : iIndepFun v' P) (hf_meas : ∀ N t, Measurable (f N t))
    (hx : ∀ N t, t ∈ Finset.Icc 1 N → ∀ p : Ω × Ω,
      x N t p = f N t (fun k : Fin L ↦ e' ((t : ℤ) + d₀ - (k : ℤ)) p.1, v' (t : ℤ) p.2)) :
    IsMDependentArray L x (P.prod P) := by
  classical
  let w : ℤ ⊕ ℤ → Ω × Ω → ℝ :=
    Sum.elim (fun z (p : Ω × Ω) ↦ e' z p.1) (fun z (p : Ω × Ω) ↦ v' z p.2)
  have hw_meas : ∀ idx : ℤ ⊕ ℤ, Measurable (w idx) := fun idx ↦ by
    rcases idx with z | z <;> [exact (he_meas z).comp measurable_fst;
      exact (hv_meas z).comp measurable_snd]
  rw [isMDependentArray_iff]; intro N s t hs hst ht hgap
  let blk (a b : ℕ) : Finset (ℤ ⊕ ℤ) :=
    (Finset.Icc ((a : ℤ) + d₀ - (L : ℤ)) ((b : ℤ) + d₀)).image Sum.inl ∪
      (Finset.Icc (a : ℤ) (b : ℤ)).image Sum.inr
  have hdisj : Disjoint (blk 1 s) (blk t N) := Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
    simp only [blk, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases idx with z | z <;> [rcases h1 with ⟨a, ha, hae⟩ | ⟨_, _, h⟩;
      rcases h1 with ⟨_, _, h⟩ | ⟨a, ha, hae⟩] <;> try cases h
    · rcases h2 with ⟨b, hb, hbe⟩ | ⟨_, _, h⟩
      · have := Sum.inl.inj hae; have := Sum.inl.inj hbe; omega
      · cases h
    · rcases h2 with ⟨_, _, h⟩ | ⟨b, hb, hbe⟩
      · cases h
      · have := Sum.inr.inj hae; have := Sum.inr.inj hbe; omega
  let mkG (a b : ℕ) : (blk a b → ℝ) → (Icc a b → E) := fun u i ↦
    f N i.1 (fun k ↦ u ⟨Sum.inl ((i.1 : ℤ) + d₀ - (k : ℤ)), Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by have := i.2.1; have := k.isLt; omega,
          by have := i.2.2; omega⟩))⟩,
      u ⟨Sum.inr (i.1 : ℤ), Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by have := i.2.1; omega,
          by have := i.2.2; omega⟩))⟩)
  have hmkG (a b : ℕ) : Measurable (mkG a b) := Measurable.of_eval fun i ↦
    (hf_meas N i.1).comp ((Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_apply _))
  refine (((iIndepFun_sum_elim_prod he_ind hv_ind).indepFun_finset (blk 1 s) (blk t N) hdisj
      hw_meas).comp (hmkG 1 s) (hmkG t N)).congr
    (.of_forall fun p ↦ funext fun i ↦
      (hx N i.1 (Finset.mem_Icc.mpr ⟨i.2.1, i.2.2.trans (hst.le.trans ht)⟩) p).symm)
    (.of_forall fun p ↦ funext fun j ↦
      (hx N j.1 (Finset.mem_Icc.mpr ⟨(hs.trans hst.le).trans j.2.1, j.2.2⟩) p).symm)

end MixedFilterAndMDependence


end Papers.arxiv_2112_10319.FIRLeastSquares
