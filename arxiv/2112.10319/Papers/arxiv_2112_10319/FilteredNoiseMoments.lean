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

public import Papers.arxiv_2112_10319.TruncatedNoiseMoments

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration

/-!
# Moment Bounds for Causal Filtered Linear Processes

This module formalizes the infinite-horizon causal linear-filter second-, fourth-, and
eighth-moment bounds (Lemmas B.25 and B.26) of `arXiv:2112.10319v2`, uniformly over arbitrary
starting shifts `M : ℤ` as well as specialized to `M = 0` (`t ∈ {1, ..., N}`):

1. **Exact Lemma B.25 second-moment bounds** (`4 C_α^4 C_{x4} N` and `C_α^2 C_{x2} C_w N`):
   `integral_sum_Icc_shift_linearProcess_mul_sub_sq_le`,
   `integral_sum_Icc_linearProcess_mul_sub_sq_le`,
   `integral_sum_Icc_shift_linearProcess_mul_noise_sq_le`,
   `integral_sum_Icc_linearProcess_mul_noise_sq_le`.
2. **General `2m`-th moment bounds and Lemma B.26 `m ∈ {4, 8}` moment bounds** (`O(N^{m / 2})`):
   `integral_sum_Icc_filtered_cross_even_pow_le`,
   `integral_sum_Icc_filtered_quad_centered_even_pow_le`,
   `fourthMoment_filtered_cross_sum_le`,
   `eighthMoment_filtered_cross_sum_le`,
   `fourthMoment_filtered_quad_centered_sum_le`,
   `eighthMoment_filtered_quad_centered_sum_le`,
   `integral_sum_Icc_shift_linearProcess_mul_sub_pow_le`,
   `integral_sum_Icc_linearProcess_mul_sub_pow_le`,
   `integral_sum_Icc_shift_linearProcess_mul_noise_pow_le`,
   `integral_sum_Icc_linearProcess_mul_noise_pow_le`.

## Main declarations

- `FIRLeastSquares.integral_sum_Icc_shift_linearProcess_mul_sub_sq_le`,
  `FIRLeastSquares.integral_sum_Icc_linearProcess_mul_sub_sq_le`:
  centered quadratic causal-filter second-moment bound `≤ 4 * C_α ^ 4 * C_x4 * N`.
- `FIRLeastSquares.integral_sum_Icc_shift_linearProcess_mul_noise_sq_le`,
  `FIRLeastSquares.integral_sum_Icc_linearProcess_mul_noise_sq_le`:
  causal-filter cross-noise second-moment bound `≤ C_α ^ 2 * C_x2 * C_w * N`.
- `FIRLeastSquares.integral_sum_Icc_filtered_cross_even_pow_le`,
  `FIRLeastSquares.integral_sum_Icc_filtered_quad_centered_even_pow_le`:
  general `2m`-th moment `O(N^m)` bounds for causal filtered cross-sums and centered quadratic sums.
- `FIRLeastSquares.integral_sum_Icc_shift_linearProcess_mul_sub_pow_le`,
  `FIRLeastSquares.integral_sum_Icc_linearProcess_mul_sub_pow_le`,
  `FIRLeastSquares.integral_sum_Icc_shift_linearProcess_mul_noise_pow_le`,
  `FIRLeastSquares.integral_sum_Icc_linearProcess_mul_noise_pow_le`:
  `m ∈ {4, 8}` moment bounds `≤ C̃ * N ^ (m / 2)` uniformly in `M : ℤ` and specialized to `M = 0`.

## Source correspondence

- Appendix B, Lemma B.25 (`\label{lem:Boundedness of Expectation}`, lines 1893–1939):
  `integral_sum_Icc_shift_linearProcess_mul_sub_sq_le`,
  `integral_sum_Icc_linearProcess_mul_sub_sq_le`,
  `integral_sum_Icc_shift_linearProcess_mul_noise_sq_le`,
  `integral_sum_Icc_linearProcess_mul_noise_sq_le`.
- Appendix B, Lemma B.26 (`\label{lemma:strengthed boundedness of moments}`, lines 1990–2063):
  `integral_sum_Icc_filtered_cross_even_pow_le`,
  `integral_sum_Icc_filtered_quad_centered_even_pow_le`,
  `fourthMoment_filtered_cross_sum_le`, `eighthMoment_filtered_cross_sum_le`,
  `fourthMoment_filtered_quad_centered_sum_le`, `eighthMoment_filtered_quad_centered_sum_le`,
  `integral_sum_Icc_shift_linearProcess_mul_sub_pow_le`,
  `integral_sum_Icc_linearProcess_mul_sub_pow_le`,
  `integral_sum_Icc_shift_linearProcess_mul_noise_pow_le`,
  `integral_sum_Icc_linearProcess_mul_noise_pow_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

section InternalMomentHelpers

private lemma ae_summable_filter_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ℤ → Ω → ℝ}
    (hx_mem1 : ∀ t : ℤ, Integrable (x t) P)
    {C1 : ℝ} (hC1 : ∀ t : ℤ, ∫ ω, ‖x t ω‖ ∂P ≤ C1)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) (t : ℤ) :
    (∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ |α k * x (t - (k : ℤ)) ω|)) ∧
      AEStronglyMeasurable (fun ω ↦ ∑' k : ℕ, α k * x (t - (k : ℤ)) ω) P := by
  have hC1_nn : 0 ≤ C1 := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hC1 0)
  have hint_k : ∀ k : ℕ, Integrable (fun ω ↦ α k * x (t - (k : ℤ)) ω) P :=
    fun k ↦ (hx_mem1 (t - (k : ℤ))).const_mul (α k)
  have hsum_int : Summable (fun k : ℕ ↦ ∫ ω, ‖α k * x (t - (k : ℤ)) ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hα.mul_right C1)
    simp_rw [norm_mul, Real.norm_eq_abs]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC1 (t - (k : ℤ)))
      (abs_nonneg _)
  have htsum_ne_top : ∑' k : ℕ, ∫⁻ ω, ‖α k * x (t - (k : ℤ)) ω‖ₑ ∂P ≠ ∞ := by
    have heq : ∀ k : ℕ, ∫⁻ ω, ‖α k * x (t - (k : ℤ)) ω‖ₑ ∂P =
        ENNReal.ofReal (∫ ω, ‖α k * x (t - (k : ℤ)) ω‖ ∂P) := fun k ↦ by
      rw [ofReal_integral_norm_eq_lintegral_eNorm (hint_k k)]
    simp_rw [heq]
    have hnn : ∀ k : ℕ, 0 ≤ ∫ ω, ‖α k * x (t - (k : ℤ)) ω‖ ∂P :=
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_int]
    exact ENNReal.ofReal_ne_top
  have hm_enorm : ∀ k : ℕ, AEMeasurable (fun ω ↦ ‖α k * x (t - (k : ℤ)) ω‖ₑ) P :=
    fun k ↦ (hint_k k).aestronglyMeasurable.eNorm
  rw [← lintegral_tsum hm_enorm] at htsum_ne_top
  have hae_lt := ae_lt_top' (AEMeasurable.tsum hm_enorm) htsum_ne_top
  refine ⟨?_, aestronglyMeasurable_iff_aemeasurable.mpr <|
    AEMeasurable.tsum fun k ↦ (hint_k k).aestronglyMeasurable.aemeasurable⟩
  filter_upwards [hae_lt] with ω hω
  have h1 : ∑' k : ℕ, (‖α k * x (t - (k : ℤ)) ω‖₊ : ℝ≥0∞) ≠ ∞ := by
    simpa only [eNorm_eq_nnNorm] using hω.ne
  have h2 : Summable (fun k : ℕ ↦ (‖α k * x (t - (k : ℤ)) ω‖₊ : ℝ)) := by
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h1)
  simpa only [coe_nnNorm, Real.norm_eq_abs] using h2

private lemma l2_cauchy_schwarz_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖∫ ω, f ω * g ω ∂P‖ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have h1 := norm_integral_le_integral_norm (μ := P) (fun ω ↦ f ω * g ω)
  simp_rw [norm_mul] at h1
  have h2 := integral_mul_norm_le_Lp_mul_Lq (μ := P) (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun ω ↦ ‖f ω‖) (g := fun ω ↦ ‖g ω‖)
    (by simpa using hf.norm) (by simpa using hg.norm)
  have hp_f : (∫ ω, ‖‖f ω‖‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp
  have hp_g : (∫ ω, ‖‖g ω‖‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp
  have hl : ∫ ω, ‖‖f ω‖‖ * ‖‖g ω‖‖ ∂P = ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp
  rw [hl, hp_f, hp_g] at h2
  exact h1.trans h2

private lemma memLp_two_filtered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P)
    {C2 : ℝ} (hC2 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ C2)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) (t : ℤ) :
    MemLp (fun ω ↦ ∑' k : ℕ, α k * x (t - (k : ℤ)) ω) 2 P ∧
      Filter.Tendsto (fun L : ℕ ↦ ∫ ω,
        ((∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) -
          (∑' k : ℕ, α k * x (t - (k : ℤ)) ω)) ^ 2 ∂P) Filter.atTop (nhds 0) := by
  have hC2_nn : 0 ≤ C2 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hC2 0)
  have hx_int1 : ∀ s : ℤ, Integrable (x s) P := fun s ↦ (hx_mem2 s).integrable (by norm_num)
  have hC1 : ∀ s : ℤ, ∫ ω, ‖x s ω‖ ∂P ≤ Real.sqrt C2 := fun s ↦ by
    have hcs := l2_cauchy_schwarz_pair (hx_mem2 s).norm (memLp_const (1 : ℝ))
    have hl : ‖∫ ω, ‖x s ω‖ * (1 : ℝ) ∂P‖ = ∫ ω, ‖x s ω‖ ∂P := by
      simp only [mul_one, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hr1 : Real.sqrt (∫ ω, (‖x s ω‖) ^ 2 ∂P) = Real.sqrt (∫ ω, (x s ω) ^ 2 ∂P) := by
      congr 1; simp_rw [Real.norm_eq_abs, sq_abs]
    have hr2 : Real.sqrt (∫ _ω, (1 : ℝ) ^ 2 ∂P) = 1 := by simp [probReal_univ]
    rw [hl, hr1, hr2, mul_one] at hcs
    exact hcs.trans (Real.sqrt_le_sqrt (hC2 s))
  obtain ⟨hae_sum, haesm_inf⟩ := ae_summable_filter_at hx_int1 hC1 hα t
  let tail : ℕ → Ω → ℝ := fun L ω ↦
    (∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) - (∑' k : ℕ, α k * x (t - (k : ℤ)) ω)
  have htail_bound : ∀ L : ℕ,
      Integrable (fun ω ↦ (tail L ω) ^ 2) P ∧
        ∫ ω, (tail L ω) ^ 2 ∂P ≤ (∑' k : ℕ, |α (k + L)|) ^ 2 * C2 := by
    intro L
    let S_rem : ℕ → Ω → ℝ := fun M ω ↦
      ∑ j ∈ Finset.range M, α (j + L) * x (t - ((j + L : ℕ) : ℤ)) ω
    have hrem_tend : ∀ᵐ ω ∂P,
        Filter.Tendsto (fun M ↦ - S_rem M ω) Filter.atTop (nhds (tail L ω)) := by
      filter_upwards [hae_sum] with ω hω
      have hω' : Summable (fun k : ℕ ↦ α k * x (t - (k : ℤ)) ω) := hω.of_abs
      have hsplit := hω'.sum_add_tsum_nat_add L
      have htail_eq : tail L ω = - ∑' j : ℕ, α (j + L) * x (t - ((j + L : ℕ) : ℤ)) ω := by
        dsimp only [tail]; linarith
      rw [htail_eq]
      exact Filter.Tendsto.neg ((hω'.comp_injective (add_left_injective L)).hasSum.tendsto_sum_nat)
    have hrem_meas : ∀ M : ℕ, AEStronglyMeasurable (fun ω ↦ - S_rem M ω) P := fun M ↦
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        ((hx_mem2 _).aestronglyMeasurable.const_mul _)).neg
    have htail_meas : AEStronglyMeasurable (tail L) P :=
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        ((hx_mem2 _).aestronglyMeasurable.const_mul _)).sub haesm_inf
    have hrem_sq_bdd : ∀ M : ℕ, Integrable (fun ω ↦ (- S_rem M ω) ^ 2) P ∧
        ∫ ω, (- S_rem M ω) ^ 2 ∂P ≤ (∑ j ∈ Finset.range M, |α (j + L)|) ^ 2 * C2 := by
      intro M
      have hmemM : MemLp (S_rem M) 2 P := by
        dsimp only [S_rem]
        induction M with
        | zero => simp
        | succ M ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hx_mem2 _).const_mul _)
      refine ⟨by simpa only [neg_sq] using hmemM.integrable_sq, ?_⟩
      simp_rw [neg_sq]
      have hexp : ∀ ω : Ω, (S_rem M ω) ^ 2 = ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          (α (p.1 + L) * α (p.2 + L)) *
            (x (t - ((p.1 + L : ℕ) : ℤ)) ω * x (t - ((p.2 + L : ℕ) : ℤ)) ω) := fun ω ↦ by
        dsimp only [S_rem]
        rw [sq, Finset.sum_mul, Finset.sum_product' (Finset.range M) (Finset.range M)
          (fun i j ↦ (α (i + L) * α (j + L)) *
            (x (t - ((i + L : ℕ) : ℤ)) ω * x (t - ((j + L : ℕ) : ℤ)) ω))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp]
      have hint_pair : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
          Integrable (fun ω ↦ (α (p.1 + L) * α (p.2 + L)) *
            (x (t - ((p.1 + L : ℕ) : ℤ)) ω * x (t - ((p.2 + L : ℕ) : ℤ)) ω)) P :=
        fun p _ ↦ (((hx_mem2 _).integrable_mul (hx_mem2 _)).const_mul _)
      rw [integral_finsetSum (Finset.range M ×ˢ Finset.range M) hint_pair]
      have hp_le : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
          ∫ ω, (α (p.1 + L) * α (p.2 + L)) *
              (x (t - ((p.1 + L : ℕ) : ℤ)) ω * x (t - ((p.2 + L : ℕ) : ℤ)) ω) ∂P ≤
            (|α (p.1 + L)| * |α (p.2 + L)|) * C2 := fun p _ ↦ by
        rw [integral_const_mul]
        have hcs := l2_cauchy_schwarz_pair
          (hx_mem2 (t - ((p.1 + L : ℕ) : ℤ))) (hx_mem2 (t - ((p.2 + L : ℕ) : ℤ)))
        rw [Real.norm_eq_abs] at hcs
        have h1 : Real.sqrt (∫ ω, (x (t - ((p.1 + L : ℕ) : ℤ)) ω) ^ 2 ∂P) *
            Real.sqrt (∫ ω, (x (t - ((p.2 + L : ℕ) : ℤ)) ω) ^ 2 ∂P) ≤ C2 := by
          calc
            Real.sqrt (∫ ω, (x (t - ((p.1 + L : ℕ) : ℤ)) ω) ^ 2 ∂P) *
                Real.sqrt (∫ ω, (x (t - ((p.2 + L : ℕ) : ℤ)) ω) ^ 2 ∂P)
                ≤ Real.sqrt C2 * Real.sqrt C2 :=
                  mul_le_mul (Real.sqrt_le_sqrt (hC2 _)) (Real.sqrt_le_sqrt (hC2 _))
                    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = C2 := Real.mul_self_sqrt hC2_nn
        calc
          (α (p.1 + L) * α (p.2 + L)) *
              ∫ ω, x (t - ((p.1 + L : ℕ) : ℤ)) ω * x (t - ((p.2 + L : ℕ) : ℤ)) ω ∂P
              ≤ |(α (p.1 + L) * α (p.2 + L)) *
                  ∫ ω, x (t - ((p.1 + L : ℕ) : ℤ)) ω * x (t - ((p.2 + L : ℕ) : ℤ)) ω ∂P| :=
                le_abs_self _
          _ = (|α (p.1 + L)| * |α (p.2 + L)|) *
                |∫ ω, x (t - ((p.1 + L : ℕ) : ℤ)) ω * x (t - ((p.2 + L : ℕ) : ℤ)) ω ∂P| := by
                rw [abs_mul, abs_mul]
          _ ≤ (|α (p.1 + L)| * |α (p.2 + L)|) * C2 :=
                mul_le_mul_of_nonneg_left (hcs.trans h1) (by positivity)
      refine (Finset.sum_le_sum hp_le).trans_eq ?_
      rw [← Finset.sum_mul, Finset.sum_product' (Finset.range M) (Finset.range M)
        (fun i j ↦ |α (i + L)| * |α (j + L)|), sq]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hα_shift : Summable (fun j : ℕ ↦ |α (j + L)|) := hα.comp_injective (add_left_injective L)
    have hB_tend : Filter.Tendsto (fun M : ℕ ↦ (∑ j ∈ Finset.range M, |α (j + L)|) ^ 2 * C2)
        Filter.atTop (nhds ((∑' j : ℕ, |α (j + L)|) ^ 2 * C2)) :=
      ((continuous_pow 2).continuousAt.tendsto.comp hα_shift.hasSum.tendsto_sum_nat).mul_const C2
    exact integral_even_pow_le_of_ae_tendsto (m := 1) (by omega)
      hrem_meas htail_meas hrem_tend (by positivity) hB_tend hrem_sq_bdd
  have hmem_tail0 : MemLp (tail 0) 2 P :=
    (memLp_two_iff_integrable_sq ((Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((hx_mem2 _).aestronglyMeasurable.const_mul _)).sub haesm_inf)).mpr (htail_bound 0).1
  have hmem_inf : MemLp (fun ω ↦ ∑' k : ℕ, α k * x (t - (k : ℤ)) ω) 2 P := by
    have heq : (fun ω ↦ ∑' k : ℕ, α k * x (t - (k : ℤ)) ω) = - tail 0 := by ext ω; simp [tail]
    rw [heq]; exact hmem_tail0.neg
  refine ⟨hmem_inf, squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun L ↦ (htail_bound L).2) ?_⟩
  simpa using (((continuous_pow 2).continuousAt.tendsto.comp
    (tendsto_sum_nat_add (fun k : ℕ ↦ |α k|))).mul_const C2)

end InternalMomentHelpers

private lemma cross_limit_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {x w : ℤ → Ω → ℝ}
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((2 * m : ℕ) : ℝ≥0∞) P)
    (hw_mem : ∀ t : ℤ, MemLp (w t) ((2 * m : ℕ) : ℝ≥0∞) P)
    {Cx2 : ℝ} (hCx2 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx2)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) (M : ℤ) (N : ℕ)
    {B : ℕ → ℝ} {B_inf : ℝ} (hB_nn : 0 ≤ B_inf)
    (hB_tend : Filter.Tendsto B Filter.atTop (nhds B_inf))
    (hB_trunc : ∀ L : ℕ, ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) * w t ω) ^ (2 * m) ∂P ≤ B L) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (∑' k : ℕ, α k * x (t - (k : ℤ)) ω) * w t ω) ^ (2 * m) ∂P ≤ B_inf := by
  classical
  have h2m_pos : 0 < 2 * m := by omega
  have hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P := fun t ↦
    (hx_mem t).mono_exponent (by exact_mod_cast (by omega : 2 ≤ 2 * m))
  have hx_int1 : ∀ t : ℤ, Integrable (x t) P := fun t ↦ (hx_mem2 t).integrable (by norm_num)
  have hC1 : ∀ t : ℤ, ∫ ω, ‖x t ω‖ ∂P ≤ Real.sqrt Cx2 := fun t ↦ by
    have hcs := l2_cauchy_schwarz_pair (hx_mem2 t).norm (memLp_const (1 : ℝ))
    have hl : ‖∫ ω, ‖x t ω‖ * (1 : ℝ) ∂P‖ = ∫ ω, ‖x t ω‖ ∂P := by
      simp only [mul_one, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hr1 : Real.sqrt (∫ ω, (‖x t ω‖) ^ 2 ∂P) = Real.sqrt (∫ ω, (x t ω) ^ 2 ∂P) := by
      congr 1; simp_rw [Real.norm_eq_abs, sq_abs]
    have hr2 : Real.sqrt (∫ _ω, (1 : ℝ) ^ 2 ∂P) = 1 := by simp [probReal_univ]
    rw [hl, hr1, hr2, mul_one] at hcs
    exact hcs.trans (Real.sqrt_le_sqrt (hCx2 t))
  let T : Finset ℤ := Finset.Icc (M + 1) (M + (N : ℤ))
  let S_trunc : ℕ → Ω → ℝ := fun L ω ↦
    ∑ t ∈ T, (∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) * w t ω
  let S_inf : Ω → ℝ := fun ω ↦ ∑ t ∈ T, (∑' k : ℕ, α k * x (t - (k : ℤ)) ω) * w t ω
  have hae_all : ∀ᵐ ω ∂P, ∀ t ∈ T,
      Filter.Tendsto (fun L ↦ ∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω)
        Filter.atTop (nhds (∑' k : ℕ, α k * x (t - (k : ℤ)) ω)) := by
    refine (Filter.eventually_all_finset T).mpr fun t _ ↦ ?_
    obtain ⟨hae, _⟩ := ae_summable_filter_at hx_int1 hC1 hα t
    filter_upwards [hae] with ω hω using hω.of_abs.hasSum.tendsto_sum_nat
  have htend_S : ∀ᵐ ω ∂P, Filter.Tendsto (fun L ↦ S_trunc L ω) Filter.atTop (nhds (S_inf ω)) := by
    filter_upwards [hae_all] with ω hω
    exact tendsto_finsetSum T fun t ht ↦ (hω t ht).mul_const (w t ω)
  have hmeas_trunc : ∀ L : ℕ, AEStronglyMeasurable (S_trunc L) P := fun L ↦
    Finset.aestronglyMeasurable_fun_sum T fun t _ ↦
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (hx_mem _).aestronglyMeasurable.const_mul _).mul (hw_mem t).aestronglyMeasurable
  have hmeas_inf : AEStronglyMeasurable S_inf P :=
    Finset.aestronglyMeasurable_fun_sum T fun t _ ↦
      (ae_summable_filter_at hx_int1 hC1 hα t).2.mul (hw_mem t).aestronglyMeasurable
  have htrunc_bdd : ∀ L : ℕ, Integrable (fun ω ↦ (S_trunc L ω) ^ (2 * m)) P ∧
      ∫ ω, (S_trunc L ω) ^ (2 * m) ∂P ≤ B L := fun L ↦ by
    have hterm_mem : ∀ t ∈ T, ∀ k ∈ Finset.range L,
        MemLp (fun ω ↦ (α k * x (t - (k : ℤ)) ω) * w t ω) ((2 * m : ℕ) : ℝ≥0∞) P := by
      intro t _ k _
      have h1 : Integrable (fun ω ↦ ‖x (t - (k : ℤ)) ω‖ ^ (2 * m)) P :=
        (hx_mem _).integrable_norm_pow (Nat.cast_ne_zero.mpr h2m_pos.ne')
      have h2 : Integrable (fun ω ↦ ‖w t ω‖ ^ (2 * m)) P :=
        (hw_mem t).integrable_norm_pow (Nat.cast_ne_zero.mpr h2m_pos.ne')
      have hind_tk : IndepFun (x (t - (k : ℤ))) (w t) P :=
        hind_xw.comp (measurable_pi_apply _) (measurable_pi_apply _)
      have hind_pow : IndepFun (fun ω ↦ ‖x (t - (k : ℤ)) ω‖ ^ (2 * m))
          (fun ω ↦ ‖w t ω‖ ^ (2 * m)) P :=
        hind_tk.comp (continuous_norm.measurable.pow_const _)
          (continuous_norm.measurable.pow_const _)
      have hint_mul : Integrable
          (fun ω ↦ ‖x (t - (k : ℤ)) ω‖ ^ (2 * m) * ‖w t ω‖ ^ (2 * m)) P :=
        hind_pow.integrable_mul h1 h2
      have haesm_prod : AEStronglyMeasurable (fun ω ↦ x (t - (k : ℤ)) ω * w t ω) P :=
        (hx_mem _).aestronglyMeasurable.mul (hw_mem t).aestronglyMeasurable
      have hmem_xw : MemLp (fun ω ↦ x (t - (k : ℤ)) ω * w t ω) ((2 * m : ℕ) : ℝ≥0∞) P := by
        rw [← memLp_norm_rpow_iff haesm_prod (Nat.cast_ne_zero.mpr h2m_pos.ne')
          (ENNReal.natCast_ne_top (2 * m)),
          ENNReal.div_self (Nat.cast_ne_zero.mpr h2m_pos.ne') (ENNReal.natCast_ne_top (2 * m)),
          ENNReal.toReal_natCast, memLp_one_iff_integrable]
        simpa only [Real.rpow_natCast, norm_mul, mul_pow] using hint_mul
      have heq_fn : (fun ω ↦ (α k * x (t - (k : ℤ)) ω) * w t ω) =
          fun ω ↦ α k * (x (t - (k : ℤ)) ω * w t ω) := by ext ω; ring
      rw [heq_fn]
      exact hmem_xw.const_mul (α k)
    have hsum_mem : ∀ s : Finset ℤ, s ⊆ T →
        MemLp (fun ω ↦ ∑ t ∈ s, (∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) * w t ω)
          ((2 * m : ℕ) : ℝ≥0∞) P := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp
      | insert t s hts ih =>
        simp_rw [Finset.sum_insert hts]
        refine MemLp.add ?_ (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))
        simp_rw [Finset.sum_mul]
        have htT : t ∈ T := hs (Finset.mem_insert_self t s)
        have hinner : ∀ u : Finset ℕ, u ⊆ Finset.range L →
            MemLp (fun ω ↦ ∑ k ∈ u, (α k * x (t - (k : ℤ)) ω) * w t ω)
              ((2 * m : ℕ) : ℝ≥0∞) P := by
          intro u hu
          induction u using Finset.induction with
          | empty => simp
          | insert k u hku ihu =>
            simp_rw [Finset.sum_insert hku]
            exact (hterm_mem t htT k (hu (Finset.mem_insert_self k u))).add
              (ihu (Finset.Subset.trans (Finset.subset_insert _ _) hu))
        exact hinner (Finset.range L) Finset.Subset.rfl
    have h1 := (hsum_mem T Finset.Subset.rfl).integrable_norm_pow (Nat.cast_ne_zero.mpr h2m_pos.ne')
    exact ⟨by simpa only [Real.norm_eq_abs, (even_two_mul m).pow_abs] using h1, hB_trunc L⟩
  exact (integral_even_pow_le_of_ae_tendsto hm hmeas_trunc hmeas_inf htend_S hB_nn hB_tend
    htrunc_bdd).2

private lemma quad_centered_limit_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {x : ℤ → Ω → ℝ}
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((4 * m : ℕ) : ℝ≥0∞) P)
    {Cx2 : ℝ} (hCx2 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx2)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
    (M : ℤ) (N : ℕ) (τ₁ τ₂ : ℤ)
    {B : ℕ → ℝ} {B_inf : ℝ} (hB_nn : 0 ≤ B_inf)
    (hB_tend : Filter.Tendsto B Filter.atTop (nhds B_inf))
    (hB_trunc : ∀ L : ℕ, ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ (2 * m) ∂P ≤ B L) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω) * (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ (2 * m) ∂P ≤ B_inf := by
  classical
  have h4m_pos : 0 < 4 * m := by omega
  have h2m_pos : 0 < 2 * m := by omega
  have hev4 : Even (4 * m) := ⟨2 * m, by ring⟩
  have hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P := fun t ↦
    (hx_mem t).mono_exponent (by exact_mod_cast (by omega : 2 ≤ 4 * m))
  have hx_int1 : ∀ t : ℤ, Integrable (x t) P := fun t ↦ (hx_mem2 t).integrable (by norm_num)
  have hC1 : ∀ t : ℤ, ∫ ω, ‖x t ω‖ ∂P ≤ Real.sqrt Cx2 := fun t ↦ by
    have hcs := l2_cauchy_schwarz_pair (hx_mem2 t).norm (memLp_const (1 : ℝ))
    have hl : ‖∫ ω, ‖x t ω‖ * (1 : ℝ) ∂P‖ = ∫ ω, ‖x t ω‖ ∂P := by
      simp only [mul_one, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hr1 : Real.sqrt (∫ ω, (‖x t ω‖) ^ 2 ∂P) = Real.sqrt (∫ ω, (x t ω) ^ 2 ∂P) := by
      congr 1; simp_rw [Real.norm_eq_abs, sq_abs]
    have hr2 : Real.sqrt (∫ _ω, (1 : ℝ) ^ 2 ∂P) = 1 := by simp [probReal_univ]
    rw [hl, hr1, hr2, mul_one] at hcs
    exact hcs.trans (Real.sqrt_le_sqrt (hCx2 t))
  let T : Finset ℤ := Finset.Icc (M + 1) (M + (N : ℤ))
  let z_trunc : ℤ → ℕ → Ω → ℝ := fun s L ω ↦ ∑ k ∈ Finset.range L, α k * x (s - (k : ℤ)) ω
  let z_inf : ℤ → Ω → ℝ := fun s ω ↦ ∑' k : ℕ, α k * x (s - (k : ℤ)) ω
  let S_trunc : ℕ → Ω → ℝ := fun L ω ↦
    ∑ t ∈ T, (z_trunc (t - τ₁) L ω * z_trunc (t - τ₂) L ω -
      ∫ ω', z_trunc (t - τ₁) L ω' * z_trunc (t - τ₂) L ω' ∂P)
  let S_inf : Ω → ℝ := fun ω ↦
    ∑ t ∈ T, (z_inf (t - τ₁) ω * z_inf (t - τ₂) ω -
      ∫ ω', z_inf (t - τ₁) ω' * z_inf (t - τ₂) ω' ∂P)
  have hmean_tend : ∀ t ∈ T, Filter.Tendsto
      (fun L : ℕ ↦ ∫ ω', z_trunc (t - τ₁) L ω' * z_trunc (t - τ₂) L ω' ∂P)
      Filter.atTop (nhds (∫ ω', z_inf (t - τ₁) ω' * z_inf (t - τ₂) ω' ∂P)) := by
    intro t _
    obtain ⟨hm1_inf, ht1⟩ := memLp_two_filtered hx_mem2 hCx2 hα (t - τ₁)
    obtain ⟨hm2_inf, ht2⟩ := memLp_two_filtered hx_mem2 hCx2 hα (t - τ₂)
    change MemLp (z_inf (t - τ₁)) 2 P at hm1_inf
    change MemLp (z_inf (t - τ₂)) 2 P at hm2_inf
    change Filter.Tendsto (fun L ↦ ∫ ω, (z_trunc (t - τ₁) L ω - z_inf (t - τ₁) ω) ^ 2 ∂P)
      Filter.atTop (nhds 0) at ht1
    change Filter.Tendsto (fun L ↦ ∫ ω, (z_trunc (t - τ₂) L ω - z_inf (t - τ₂) ω) ^ 2 ∂P)
      Filter.atTop (nhds 0) at ht2
    have hm1_tr : ∀ L : ℕ, MemLp (z_trunc (t - τ₁) L) 2 P := fun L ↦ by
      dsimp only [z_trunc]
      induction L with
      | zero => simp
      | succ L ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hx_mem2 _).const_mul _)
    have hm2_tr : ∀ L : ℕ, MemLp (z_trunc (t - τ₂) L) 2 P := fun L ↦ by
      dsimp only [z_trunc]
      induction L with
      | zero => simp
      | succ L ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hx_mem2 _).const_mul _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_le : ∀ L : ℕ,
        ‖(∫ ω', z_trunc (t - τ₁) L ω' * z_trunc (t - τ₂) L ω' ∂P) -
            (∫ ω', z_inf (t - τ₁) ω' * z_inf (t - τ₂) ω' ∂P)‖ ≤
          Real.sqrt (∫ ω', (z_trunc (t - τ₁) L ω' - z_inf (t - τ₁) ω') ^ 2 ∂P) *
            Real.sqrt (∫ ω', (z_trunc (t - τ₂) L ω') ^ 2 ∂P) +
          Real.sqrt (∫ ω', (z_inf (t - τ₁) ω') ^ 2 ∂P) *
            Real.sqrt (∫ ω', (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2 ∂P) := by
      intro L
      have hint_mul1 : Integrable (fun ω' ↦ z_trunc (t - τ₁) L ω' * z_trunc (t - τ₂) L ω') P :=
        (hm1_tr L).integrable_mul (hm2_tr L)
      have hint_mul2 : Integrable (fun ω' ↦ z_inf (t - τ₁) ω' * z_inf (t - τ₂) ω') P :=
        hm1_inf.integrable_mul hm2_inf
      rw [← integral_sub hint_mul1 hint_mul2]
      have hsplit : (fun ω' ↦ z_trunc (t - τ₁) L ω' * z_trunc (t - τ₂) L ω' -
          z_inf (t - τ₁) ω' * z_inf (t - τ₂) ω') =
          fun ω' ↦ (z_trunc (t - τ₁) L ω' - z_inf (t - τ₁) ω') * z_trunc (t - τ₂) L ω' +
            z_inf (t - τ₁) ω' * (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') := by
        ext ω'; ring
      have hint_p1 : Integrable
          (fun ω' ↦ (z_trunc (t - τ₁) L ω' - z_inf (t - τ₁) ω') * z_trunc (t - τ₂) L ω') P :=
        ((hm1_tr L).sub hm1_inf).integrable_mul (hm2_tr L)
      have hint_p2 : Integrable
          (fun ω' ↦ z_inf (t - τ₁) ω' * (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω')) P :=
        hm1_inf.integrable_mul ((hm2_tr L).sub hm2_inf)
      rw [hsplit, integral_add hint_p1 hint_p2]
      exact (norm_add_le _ _).trans (add_le_add
        (l2_cauchy_schwarz_pair ((hm1_tr L).sub hm1_inf) (hm2_tr L))
        (l2_cauchy_schwarz_pair hm1_inf ((hm2_tr L).sub hm2_inf)))
    have hm2_unif : ∀ L : ℕ, ∫ ω', (z_trunc (t - τ₂) L ω') ^ 2 ∂P ≤
        2 * (∫ ω', (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2 ∂P +
          ∫ ω', (z_inf (t - τ₂) ω') ^ 2 ∂P) := by
      intro L
      have hint_d : Integrable (fun ω' ↦ (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2) P :=
        ((hm2_tr L).sub hm2_inf).integrable_sq
      have hint_i : Integrable (fun ω' ↦ (z_inf (t - τ₂) ω') ^ 2) P := hm2_inf.integrable_sq
      have hint_t : Integrable (fun ω' ↦ (z_trunc (t - τ₂) L ω') ^ 2) P := (hm2_tr L).integrable_sq
      have hint_rhs : Integrable (fun ω' ↦
          2 * ((z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2 + (z_inf (t - τ₂) ω') ^ 2)) P :=
        (hint_d.add hint_i).const_mul 2
      have hle : ∫ ω', (z_trunc (t - τ₂) L ω') ^ 2 ∂P ≤
          ∫ ω', 2 * ((z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2 +
            (z_inf (t - τ₂) ω') ^ 2) ∂P := by
        refine integral_mono hint_t hint_rhs fun ω' ↦ ?_
        nlinarith [sq_nonneg ((z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') - z_inf (t - τ₂) ω')]
      rwa [integral_const_mul, integral_add hint_d hint_i] at hle
    have hsqrt2_tend : Filter.Tendsto
        (fun L : ℕ ↦ Real.sqrt (2 * (∫ ω', (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2 ∂P +
          ∫ ω', (z_inf (t - τ₂) ω') ^ 2 ∂P)))
        Filter.atTop (nhds (Real.sqrt (2 * (0 + ∫ ω', (z_inf (t - τ₂) ω') ^ 2 ∂P)))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp ((ht2.add_const _).const_mul 2)
    have hrhs_tend : Filter.Tendsto
        (fun L : ℕ ↦
          Real.sqrt (∫ ω', (z_trunc (t - τ₁) L ω' - z_inf (t - τ₁) ω') ^ 2 ∂P) *
            Real.sqrt (2 * (∫ ω', (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2 ∂P +
              ∫ ω', (z_inf (t - τ₂) ω') ^ 2 ∂P)) +
          Real.sqrt (∫ ω', (z_inf (t - τ₁) ω') ^ 2 ∂P) *
            Real.sqrt (∫ ω', (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2 ∂P))
        Filter.atTop (nhds 0) := by
      have hs1 : Filter.Tendsto
          (fun L : ℕ ↦ Real.sqrt (∫ ω', (z_trunc (t - τ₁) L ω' - z_inf (t - τ₁) ω') ^ 2 ∂P))
          Filter.atTop (nhds 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp ht1
        rwa [Real.sqrt_zero] at h
      have hs2 : Filter.Tendsto
          (fun L : ℕ ↦ Real.sqrt (∫ ω', (z_trunc (t - τ₂) L ω' - z_inf (t - τ₂) ω') ^ 2 ∂P))
          Filter.atTop (nhds 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp ht2
        rwa [Real.sqrt_zero] at h
      have hp := (hs1.mul hsqrt2_tend).add
        (hs2.const_mul (Real.sqrt (∫ ω', (z_inf (t - τ₁) ω') ^ 2 ∂P)))
      simpa using hp
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun L ↦ (hdiff_le L).trans ?_) hrhs_tend
    exact add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hm2_unif L))
      (Real.sqrt_nonneg _)) _
  have hae_z1 : ∀ᵐ ω ∂P, ∀ t ∈ T,
      Filter.Tendsto (fun L ↦ z_trunc (t - τ₁) L ω) Filter.atTop (nhds (z_inf (t - τ₁) ω)) := by
    refine (Filter.eventually_all_finset T).mpr fun t _ ↦ ?_
    obtain ⟨hae, _⟩ := ae_summable_filter_at hx_int1 hC1 hα (t - τ₁)
    filter_upwards [hae] with ω hω using hω.of_abs.hasSum.tendsto_sum_nat
  have hae_z2 : ∀ᵐ ω ∂P, ∀ t ∈ T,
      Filter.Tendsto (fun L ↦ z_trunc (t - τ₂) L ω) Filter.atTop (nhds (z_inf (t - τ₂) ω)) := by
    refine (Filter.eventually_all_finset T).mpr fun t _ ↦ ?_
    obtain ⟨hae, _⟩ := ae_summable_filter_at hx_int1 hC1 hα (t - τ₂)
    filter_upwards [hae] with ω hω using hω.of_abs.hasSum.tendsto_sum_nat
  have htend_S : ∀ᵐ ω ∂P, Filter.Tendsto (fun L ↦ S_trunc L ω) Filter.atTop (nhds (S_inf ω)) := by
    filter_upwards [hae_z1, hae_z2] with ω hz1 hz2
    exact tendsto_finsetSum T fun t ht ↦ ((hz1 t ht).mul (hz2 t ht)).sub (hmean_tend t ht)
  have hmeas_trunc : ∀ L : ℕ, AEStronglyMeasurable (S_trunc L) P := fun L ↦
    Finset.aestronglyMeasurable_fun_sum T fun t _ ↦
      ((Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          (hx_mem _).aestronglyMeasurable.const_mul _).mul
        (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
          (hx_mem _).aestronglyMeasurable.const_mul _)).sub aestronglyMeasurable_const
  have hmeas_inf : AEStronglyMeasurable S_inf P :=
    Finset.aestronglyMeasurable_fun_sum T fun t _ ↦
      ((ae_summable_filter_at hx_int1 hC1 hα (t - τ₁)).2.mul
        (ae_summable_filter_at hx_int1 hC1 hα (t - τ₂)).2).sub aestronglyMeasurable_const
  have htrunc_bdd : ∀ L : ℕ, Integrable (fun ω ↦ (S_trunc L ω) ^ (2 * m)) P ∧
      ∫ ω, (S_trunc L ω) ^ (2 * m) ∂P ≤ B L := by
    intro L
    have hmem_z : ∀ s : ℤ, MemLp (z_trunc s L) ((4 * m : ℕ) : ℝ≥0∞) P := fun s ↦ by
      dsimp only [z_trunc]
      induction L with
      | zero => simp
      | succ L ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hx_mem _).const_mul _)
    have hmem_prod : ∀ t : ℤ,
        MemLp (fun ω ↦ z_trunc (t - τ₁) L ω * z_trunc (t - τ₂) L ω)
          ((2 * m : ℕ) : ℝ≥0∞) P := fun t ↦ by
      have h4_1 := (hmem_z (t - τ₁)).integrable_norm_pow (Nat.cast_ne_zero.mpr h4m_pos.ne')
      have h4_2 := (hmem_z (t - τ₂)).integrable_norm_pow (Nat.cast_ne_zero.mpr h4m_pos.ne')
      have haesm : AEStronglyMeasurable
          (fun ω ↦ z_trunc (t - τ₁) L ω * z_trunc (t - τ₂) L ω) P :=
        (hmem_z (t - τ₁)).aestronglyMeasurable.mul (hmem_z (t - τ₂)).aestronglyMeasurable
      have hdom : Integrable (fun ω ↦
          (z_trunc (t - τ₁) L ω) ^ (4 * m) + (z_trunc (t - τ₂) L ω) ^ (4 * m)) P := by
        refine Integrable.add ?_ ?_
        · simpa only [Real.norm_eq_abs, hev4.pow_abs] using h4_1
        · simpa only [Real.norm_eq_abs, hev4.pow_abs] using h4_2
      have hint_2m : Integrable (fun ω ↦
          ‖z_trunc (t - τ₁) L ω * z_trunc (t - τ₂) L ω‖ ^ (2 * m)) P := by
        refine hdom.mono' (haesm.norm.pow (2 * m)) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
          (even_two_mul m).pow_abs, mul_pow,
          show (z_trunc (t - τ₁) L ω) ^ (4 * m) = ((z_trunc (t - τ₁) L ω) ^ (2 * m)) ^ 2 by
            rw [← pow_mul, show 2 * m * 2 = 4 * m by ring],
          show (z_trunc (t - τ₂) L ω) ^ (4 * m) = ((z_trunc (t - τ₂) L ω) ^ (2 * m)) ^ 2 by
            rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]]
        nlinarith [sq_nonneg ((z_trunc (t - τ₁) L ω) ^ (2 * m) -
          (z_trunc (t - τ₂) L ω) ^ (2 * m))]
      rw [← memLp_norm_rpow_iff haesm (Nat.cast_ne_zero.mpr h2m_pos.ne')
        (ENNReal.natCast_ne_top (2 * m)),
        ENNReal.div_self (Nat.cast_ne_zero.mpr h2m_pos.ne') (ENNReal.natCast_ne_top (2 * m)),
        ENNReal.toReal_natCast, memLp_one_iff_integrable]
      simpa only [Real.rpow_natCast] using hint_2m
    have hmem_S : MemLp (S_trunc L) ((2 * m : ℕ) : ℝ≥0∞) P := by
      have hsub : ∀ s : Finset ℤ,
          MemLp (fun ω ↦ ∑ t ∈ s, (z_trunc (t - τ₁) L ω * z_trunc (t - τ₂) L ω -
            ∫ ω', z_trunc (t - τ₁) L ω' * z_trunc (t - τ₂) L ω' ∂P))
            ((2 * m : ℕ) : ℝ≥0∞) P := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert t s hts ih =>
          simp_rw [Finset.sum_insert hts]
          exact ((hmem_prod t).sub (memLp_const _)).add ih
      exact hsub T
    have hint_S : Integrable (fun ω ↦ (S_trunc L ω) ^ (2 * m)) P := by
      have h1 := hmem_S.integrable_norm_pow (Nat.cast_ne_zero.mpr h2m_pos.ne')
      simpa only [Real.norm_eq_abs, (even_two_mul m).pow_abs] using h1
    exact ⟨hint_S, hB_trunc L⟩
  exact (integral_even_pow_le_of_ae_tendsto hm hmeas_trunc hmeas_inf htend_S hB_nn hB_tend
    htrunc_bdd).2

/-- General even-moment bound for causal linear-filter cross-sums: if `(x_t)` and `(w_t)` are
independent sequences of zero-mean random variables with uniformly bounded `2m`-th moments, and
`α : ℕ → ℝ` is absolutely summable, then
`𝔼[(∑_{t = M+1}^{M+N} (∑_{k ≥ 0} α_k x_{t - k}) w_t)^{2m}]` is bounded by an explicit constant
independent of `N` and `M` times `N^m`. -/
theorem integral_sum_Icc_filtered_cross_even_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((2 * m : ℕ) : ℝ≥0∞) P)
    (hw_mem : ∀ t : ℤ, MemLp (w t) ((2 * m : ℕ) : ℝ≥0∞) P)
    {Cx Cw : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ (2 * m) ∂P ≤ Cx)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ (2 * m) ∂P ≤ Cw)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) (M : ℤ) (N : ℕ) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (∑' k : ℕ, α k * x (t - (k : ℤ)) ω) * w t ω) ^ (2 * m) ∂P ≤
      ((2 * m) ^ (2 * m) * (∑' k : ℕ, |α k|) ^ (2 * m) * Cx * Cw) * (N : ℝ) ^ m := by
  have hCx_nn : 0 ≤ Cx := (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _).trans (hCx 0)
  have hCw_nn : 0 ≤ Cw := (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _).trans (hCw 0)
  have hx2_bdd : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx ^ ((2 : ℝ) / (2 * m : ℕ)) := fun t ↦
    (integral_even_pow_mono_bound (by norm_num) (by omega) (by decide)
      (even_two_mul m) hCx_nn (hx_mem t) (hCx t)).2
  have hα_nn : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  refine cross_limit_bound hm hx_mem hw_mem hx2_bdd hind_xw hα M N
    (B := fun L ↦ ((2 * m) ^ (2 * m) * (∑ k ∈ Finset.range L, |α k|) ^ (2 * m) * Cx * Cw) *
      (N : ℝ) ^ m)
    (by positivity)
    ((((((continuous_pow (2 * m)).continuousAt.tendsto.comp
      hα.hasSum.tendsto_sum_nat).const_mul ((2 * m : ℝ) ^ (2 * m))).mul_const Cx).mul_const
      Cw).mul_const _)
    fun L ↦ ?_
  let fX : (ℤ → ℝ) → (Set.Icc (M + 1 - (L : ℤ)) (M + (N : ℤ)) → ℝ) := fun g i ↦ g i.1
  let fW : (ℤ → ℝ) → (Set.Icc (M + 1) (M + (N : ℤ)) → ℝ) := fun g j ↦ g j.1
  exact integral_sum_Icc_cross_trunc_pow_le hm hw_ind hw_mean hx_mem hw_mem hCx hCw M N L
    (hind_xw.comp (Measurable.of_eval (f := fX) fun i ↦ measurable_pi_apply i.1)
      (Measurable.of_eval (f := fW) fun j ↦ measurable_pi_apply j.1)) α

/-- General even-moment bound for centered causal linear-filter quadratic sums: if `(x_t)` is a
sequence of independent zero-mean random variables with uniformly bounded `4m`-th moments, and
`α : ℕ → ℝ` is absolutely summable, then
`𝔼[(∑_{t = M+1}^{M+N} (z^{(1)}_t z^{(2)}_t - 𝔼[z^{(1)}_t z^{(2)}_t]))^{2m}]` is bounded by an
explicit constant independent of `N`, `M`, `τ₁`, and `τ₂` times `N^m`, where
`z^{(j)}_t = ∑_{k ≥ 0} α_k x_{t - τ_j - k}`. -/
theorem integral_sum_Icc_filtered_quad_centered_even_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((4 * m : ℕ) : ℝ≥0∞) P)
    {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ (4 * m) ∂P ≤ Cx)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
    (M : ℤ) (N : ℕ) (τ₁ τ₂ : ℤ) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω) * (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ (2 * m) ∂P ≤
      ((8 * m) ^ (4 * m) * (∑' k : ℕ, |α k|) ^ (4 * m) * Cx) * (N : ℝ) ^ m := by
  have hev4 : Even (4 * m) := ⟨2 * m, by ring⟩
  have hCx_nn : 0 ≤ Cx := (integral_nonneg fun _ ↦ hev4.pow_nonneg _).trans (hCx 0)
  have hx2_bdd : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx ^ ((2 : ℝ) / (4 * m : ℕ)) := fun t ↦
    (integral_even_pow_mono_bound (k := 2) (m := 4 * m) (by norm_num) (by omega) (by decide)
      hev4 hCx_nn (hx_mem t) (hCx t)).2
  have hα_nn : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  exact quad_centered_limit_bound hm hx_mem hx2_bdd hα M N τ₁ τ₂
    (B := fun L ↦ ((8 * m) ^ (4 * m) * (∑ k ∈ Finset.range L, |α k|) ^ (4 * m) * Cx) *
      (N : ℝ) ^ m)
    (by positivity)
    (((((continuous_pow (4 * m)).continuousAt.tendsto.comp
      hα.hasSum.tendsto_sum_nat).const_mul ((8 * m : ℝ) ^ (4 * m))).mul_const Cx).mul_const _)
    fun L ↦ integral_sum_Icc_quad_trunc_pow_le hm hx_ind hx_mean hx_mem hCx M N L τ₁ τ₂ α

/-- Fourth-moment bound for causal linear-filter cross-sums under geometric filter decay. -/
theorem fourthMoment_filtered_cross_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) 4 P) (hw_mem : ∀ t : ℤ, MemLp (w t) 4 P)
    {Cx Cw : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ 4 ∂P ≤ Cx)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ 4 ∂P ≤ Cw)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    {α : ℕ → ℝ} {Cα ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hα_bdd : ∀ k : ℕ, |α k| ≤ Cα * ρ ^ k) :
    ∃ C > 0, ∀ (M : ℤ) (N : ℕ),
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        (∑' k : ℕ, α k * x (t - (k : ℤ)) ω) * w t ω) ^ 4 ∂P ≤ C * (N : ℝ) ^ 2 := by
  have hα_sum : Summable (fun k : ℕ ↦ |α k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hα_bdd
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left Cα)
  have hCx_nn := (integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _).trans (hCx 0)
  have hCw_nn := (integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _).trans (hCw 0)
  have hts : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  let C₀ : ℝ := (2 * (2 : ℕ)) ^ (2 * 2) * (∑' k : ℕ, |α k|) ^ (2 * 2) * Cx * Cw
  refine ⟨C₀ + 1, by dsimp [C₀]; positivity, fun M N ↦ ?_⟩
  have hle : ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (∑' k : ℕ, α k * x (t - (k : ℤ)) ω) * w t ω) ^ 4 ∂P ≤ C₀ * (N : ℝ) ^ 2 := by
    simpa [C₀] using integral_sum_Icc_filtered_cross_even_pow_le (m := 2) (by omega) hw_ind hw_mean
      (by simpa using hx_mem) (by simpa using hw_mem) hCx hCw hind_xw hα_sum M N
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Eighth-moment bound for causal linear-filter cross-sums under geometric filter decay. -/
theorem eighthMoment_filtered_cross_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) 8 P) (hw_mem : ∀ t : ℤ, MemLp (w t) 8 P)
    {Cx Cw : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ 8 ∂P ≤ Cx)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ 8 ∂P ≤ Cw)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    {α : ℕ → ℝ} {Cα ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hα_bdd : ∀ k : ℕ, |α k| ≤ Cα * ρ ^ k) :
    ∃ C > 0, ∀ (M : ℤ) (N : ℕ),
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        (∑' k : ℕ, α k * x (t - (k : ℤ)) ω) * w t ω) ^ 8 ∂P ≤ C * (N : ℝ) ^ 4 := by
  have hα_sum : Summable (fun k : ℕ ↦ |α k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hα_bdd
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left Cα)
  have hCx_nn := (integral_nonneg fun _ ↦ (by decide : Even 8).pow_nonneg _).trans (hCx 0)
  have hCw_nn := (integral_nonneg fun _ ↦ (by decide : Even 8).pow_nonneg _).trans (hCw 0)
  have hts : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  let C₀ : ℝ := (2 * (4 : ℕ)) ^ (2 * 4) * (∑' k : ℕ, |α k|) ^ (2 * 4) * Cx * Cw
  refine ⟨C₀ + 1, by dsimp [C₀]; positivity, fun M N ↦ ?_⟩
  have hle : ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (∑' k : ℕ, α k * x (t - (k : ℤ)) ω) * w t ω) ^ 8 ∂P ≤ C₀ * (N : ℝ) ^ 4 := by
    simpa [C₀] using integral_sum_Icc_filtered_cross_even_pow_le (m := 4) (by omega) hw_ind hw_mean
      (by simpa using hx_mem) (by simpa using hw_mem) hCx hCw hind_xw hα_sum M N
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg N) 4))

/-- Fourth-moment bound for centered causal linear-filter quadratic sums under geometric decay. -/
theorem fourthMoment_filtered_quad_centered_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) 8 P)
    {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ 8 ∂P ≤ Cx)
    {α : ℕ → ℝ} {Cα ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hα_bdd : ∀ k : ℕ, |α k| ≤ Cα * ρ ^ k) :
    ∃ C > 0, ∀ (M : ℤ) (N : ℕ) (τ₁ τ₂ : ℤ),
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        ((∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω) * (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω) -
          ∫ ω', (∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω') *
            (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ 4 ∂P ≤ C * (N : ℝ) ^ 2 := by
  have hα_sum : Summable (fun k : ℕ ↦ |α k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hα_bdd
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left Cα)
  have hCx_nn := (integral_nonneg fun _ ↦ (by decide : Even 8).pow_nonneg _).trans (hCx 0)
  have hts : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  let C₀ : ℝ := (8 * (2 : ℕ)) ^ (4 * 2) * (∑' k : ℕ, |α k|) ^ (4 * 2) * Cx
  refine ⟨C₀ + 1, by dsimp [C₀]; positivity, fun M N τ₁ τ₂ ↦ ?_⟩
  have hle : ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω) * (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ 4 ∂P ≤ C₀ * (N : ℝ) ^ 2 := by
    simpa [C₀] using integral_sum_Icc_filtered_quad_centered_even_pow_le (m := 2) (by omega)
      hx_ind hx_mean (by simpa using hx_mem) hCx hα_sum M N τ₁ τ₂
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Eighth-moment bound for centered causal linear-filter quadratic sums under geometric decay. -/
theorem eighthMoment_filtered_quad_centered_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) 16 P)
    {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ 16 ∂P ≤ Cx)
    {α : ℕ → ℝ} {Cα ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hα_bdd : ∀ k : ℕ, |α k| ≤ Cα * ρ ^ k) :
    ∃ C > 0, ∀ (M : ℤ) (N : ℕ) (τ₁ τ₂ : ℤ),
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        ((∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω) * (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω) -
          ∫ ω', (∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω') *
            (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ 8 ∂P ≤ C * (N : ℝ) ^ 4 := by
  have hα_sum : Summable (fun k : ℕ ↦ |α k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hα_bdd
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left Cα)
  have hCx_nn := (integral_nonneg fun _ ↦ (by decide : Even 16).pow_nonneg _).trans (hCx 0)
  have hts : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  let C₀ : ℝ := (8 * (4 : ℕ)) ^ (4 * 4) * (∑' k : ℕ, |α k|) ^ (4 * 4) * Cx
  refine ⟨C₀ + 1, by dsimp [C₀]; positivity, fun M N τ₁ τ₂ ↦ ?_⟩
  have hle : ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω) * (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑' k : ℕ, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑' l : ℕ, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ 8 ∂P ≤ C₀ * (N : ℝ) ^ 4 := by
    simpa [C₀] using integral_sum_Icc_filtered_quad_centered_even_pow_le (m := 4) (by omega)
      hx_ind hx_mean (by simpa using hx_mem) hCx hα_sum M N τ₁ τ₂
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg N) 4))

private lemma integral_sum_Icc_cross_trunc_sq_exact_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P) (hw_mem2 : ∀ t : ℤ, MemLp (w t) 2 P)
    {Cx2 Cw : ℝ} (hCx2 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx2)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ 2 ∂P ≤ Cw)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    (M : ℤ) (N L : ℕ) (α : ℕ → ℝ) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) * w t ω) ^ 2 ∂P ≤
      ((∑ k ∈ Finset.range L, |α k|) ^ 2 * Cx2 * Cw) * (N : ℝ) := by
  classical
  let T : Finset ℤ := Finset.Icc (M + 1) (M + (N : ℤ))
  let K : Finset ℕ := Finset.range L
  have hCx2_nn : 0 ≤ Cx2 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hCx2 0)
  have hCw_nn : 0 ≤ Cw := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hCw 0)
  have hTcard : T.card = N := by simp only [T, Int.card_Icc]; omega
  let z : ℤ → Ω → ℝ := fun t ω ↦ ∑ k ∈ K, α k * x (t - (k : ℤ)) ω
  have hz_mem : ∀ t : ℤ, MemLp (z t) 2 P := fun t ↦ by
    dsimp only [z, K]
    induction L with
    | zero => simp
    | succ L ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add ((hx_mem2 _).const_mul _)
  have hz_sq : ∀ t : ℤ, ∫ ω, (z t ω) ^ 2 ∂P ≤ (∑ k ∈ K, |α k|) ^ 2 * Cx2 := fun t ↦ by
    have hexp : ∀ ω : Ω, (z t ω) ^ 2 = ∑ p ∈ K ×ˢ K,
        (α p.1 * α p.2) * (x (t - (p.1 : ℤ)) ω * x (t - (p.2 : ℤ)) ω) := fun ω ↦ by
      dsimp only [z]
      rw [sq, Finset.sum_mul,
        Finset.sum_product' K K (fun i j ↦ (α i * α j) * (x (t - (i : ℤ)) ω * x (t - (j : ℤ)) ω))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    have hint_p : ∀ p ∈ K ×ˢ K, Integrable
        (fun ω ↦ (α p.1 * α p.2) * (x (t - (p.1 : ℤ)) ω * x (t - (p.2 : ℤ)) ω)) P :=
      fun p _ ↦ (((hx_mem2 _).integrable_mul (hx_mem2 _)).const_mul _)
    rw [integral_finsetSum (K ×ˢ K) hint_p]
    have hp_le : ∀ p ∈ K ×ˢ K,
        ∫ ω, (α p.1 * α p.2) * (x (t - (p.1 : ℤ)) ω * x (t - (p.2 : ℤ)) ω) ∂P ≤
          (|α p.1| * |α p.2|) * Cx2 := fun p _ ↦ by
      rw [integral_const_mul]
      have hcs := l2_cauchy_schwarz_pair (hx_mem2 (t - (p.1 : ℤ))) (hx_mem2 (t - (p.2 : ℤ)))
      rw [Real.norm_eq_abs] at hcs
      have h1 : Real.sqrt (∫ ω, (x (t - (p.1 : ℤ)) ω) ^ 2 ∂P) *
          Real.sqrt (∫ ω, (x (t - (p.2 : ℤ)) ω) ^ 2 ∂P) ≤ Cx2 := by
        calc
          Real.sqrt (∫ ω, (x (t - (p.1 : ℤ)) ω) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (x (t - (p.2 : ℤ)) ω) ^ 2 ∂P)
              ≤ Real.sqrt Cx2 * Real.sqrt Cx2 :=
                mul_le_mul (Real.sqrt_le_sqrt (hCx2 _)) (Real.sqrt_le_sqrt (hCx2 _))
                  (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Cx2 := Real.mul_self_sqrt hCx2_nn
      calc
        (α p.1 * α p.2) * ∫ ω, x (t - (p.1 : ℤ)) ω * x (t - (p.2 : ℤ)) ω ∂P
            ≤ |(α p.1 * α p.2) * ∫ ω, x (t - (p.1 : ℤ)) ω * x (t - (p.2 : ℤ)) ω ∂P| :=
              le_abs_self _
        _ = (|α p.1| * |α p.2|) * |∫ ω, x (t - (p.1 : ℤ)) ω * x (t - (p.2 : ℤ)) ω ∂P| := by
              rw [abs_mul, abs_mul]
        _ ≤ (|α p.1| * |α p.2|) * Cx2 :=
              mul_le_mul_of_nonneg_left (hcs.trans h1) (by positivity)
    refine (Finset.sum_le_sum hp_le).trans_eq ?_
    rw [← Finset.sum_mul, Finset.sum_product' K K (fun i j ↦ |α i| * |α j|), sq]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hind_zw_pair : ∀ p : ℤ × ℤ,
      IndepFun (fun ω ↦ z p.1 ω * z p.2 ω) (fun ω ↦ w p.1 ω * w p.2 ω) P := fun p ↦ by
    let φz : (ℤ → ℝ) → ℝ := fun f ↦
      (∑ k ∈ K, α k * f (p.1 - (k : ℤ))) * (∑ k ∈ K, α k * f (p.2 - (k : ℤ)))
    let φw : (ℤ → ℝ) → ℝ := fun g ↦ g p.1 * g p.2
    have hφz : Measurable φz := by dsimp only [φz]; fun_prop
    have hφw : Measurable φw := by dsimp only [φw]; fun_prop
    exact hind_xw.comp hφz hφw
  have hpair_int : ∀ p ∈ T ×ˢ T, Integrable
      (fun ω ↦ (z p.1 ω * z p.2 ω) * (w p.1 ω * w p.2 ω)) P := fun p _ ↦
    (hind_zw_pair p).integrable_mul ((hz_mem p.1).integrable_mul (hz_mem p.2))
      ((hw_mem2 p.1).integrable_mul (hw_mem2 p.2))
  have hexp_T : ∀ ω : Ω, (∑ t ∈ T, z t ω * w t ω) ^ 2 =
      ∑ p ∈ T ×ˢ T, (z p.1 ω * z p.2 ω) * (w p.1 ω * w p.2 ω) := fun ω ↦ by
    rw [sq, Finset.sum_mul,
      Finset.sum_product' T T (fun s t ↦ (z s ω * z t ω) * (w s ω * w t ω))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [show ∀ t ω, (∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) = z t ω from fun _ _ ↦ rfl]
  change ∫ ω, (∑ t ∈ T, z t ω * w t ω) ^ 2 ∂P ≤ _
  simp_rw [hexp_T]
  rw [integral_finsetSum (T ×ˢ T) hpair_int]
  have hp_le : ∀ p ∈ T ×ˢ T,
      ∫ ω, (z p.1 ω * z p.2 ω) * (w p.1 ω * w p.2 ω) ∂P ≤
        if p.1 = p.2 then (∑ k ∈ K, |α k|) ^ 2 * Cx2 * Cw else 0 := fun p _ ↦ by
    rw [(hind_zw_pair p).integral_fun_mul_eq_mul_integral
      (((hz_mem p.1).aestronglyMeasurable).mul ((hz_mem p.2).aestronglyMeasurable))
      (((hw_mem2 p.1).aestronglyMeasurable).mul ((hw_mem2 p.2).aestronglyMeasurable))]
    by_cases heq : p.1 = p.2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, heq]
      simp_rw [← sq]
      exact mul_le_mul (hz_sq p.2) (hCw p.2) (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) hCx2_nn)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      rw [(hw_ind.indepFun heq).integral_fun_mul_eq_mul_integral
        (hw_mem2 p.1).aestronglyMeasurable (hw_mem2 p.2).aestronglyMeasurable,
        hw_mean p.1, zero_mul, mul_zero]
  refine (Finset.sum_le_sum hp_le).trans ?_
  rw [Finset.sum_product' T T (fun s t ↦ if s = t then (∑ k ∈ K, |α k|) ^ 2 * Cx2 * Cw else 0)]
  have hdiag : ∀ s ∈ T, (∑ t ∈ T, if s = t then (∑ k ∈ K, |α k|) ^ 2 * Cx2 * Cw else 0) =
      (∑ k ∈ K, |α k|) ^ 2 * Cx2 * Cw := fun s hs ↦ by
    rw [Finset.sum_ite_eq T s]
    simp [hs]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, hTcard, nsmul_eq_mul, mul_comm]

private lemma integral_sum_Icc_quad_trunc_sq_exact_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem4 : ∀ t : ℤ, MemLp (x t) 4 P)
    {Cx4 : ℝ} (hCx4 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 4 ∂P ≤ Cx4)
    (M : ℤ) (N L : ℕ) (τ₁ τ₂ : ℤ) (α : ℕ → ℝ) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ 2 ∂P ≤
      (3 * (∑ k ∈ Finset.range L, |α k|) ^ 4 * Cx4) * (N : ℝ) := by
  classical
  let T : Finset ℤ := Finset.Icc (M + 1) (M + (N : ℤ))
  let K : Finset ℕ := Finset.range L
  have hCx4_nn : 0 ≤ Cx4 :=
    (integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _).trans (hCx4 0)
  have hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P := fun t ↦
    (hx_mem4 t).mono_exponent (by norm_num)
  have hTcard : T.card = N := by simp only [T, Int.card_Icc]; omega
  let β : ℤ → ℕ → ℕ → Ω → ℝ := fun t k l ω ↦
    x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω -
      if t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ) then
        ∫ ω', (x (t - τ₁ - (k : ℤ)) ω') ^ 2 ∂P else 0
  have hmean_prod : ∀ (t : ℤ) (k l : ℕ),
      ∫ ω', x (t - τ₁ - (k : ℤ)) ω' * x (t - τ₂ - (l : ℤ)) ω' ∂P =
        if t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ) then
          ∫ ω', (x (t - τ₁ - (k : ℤ)) ω') ^ 2 ∂P else 0 := fun t k l ↦ by
    by_cases heq : t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, heq]
      congr 1; ext ω'; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      rw [(hx_ind.indepFun heq).integral_fun_mul_eq_mul_integral
        (hx_mem2 _).aestronglyMeasurable (hx_mem2 _).aestronglyMeasurable, hx_mean _, zero_mul]
  have hS_term : ∀ t ∈ T, ∀ ω : Ω,
      ((∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P) =
        ∑ k ∈ K, ∑ l ∈ K, (α k * α l) * β t k l ω := by
    intro t _ ω
    have hprod_sum : ∀ ω' : Ω,
        (∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω') * (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω') =
          ∑ k ∈ K, ∑ l ∈ K, (α k * α l) * (x (t - τ₁ - (k : ℤ)) ω' * x (t - τ₂ - (l : ℤ)) ω') :=
      fun ω' ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_kl : ∀ k ∈ K, ∀ l ∈ K, Integrable (fun ω' ↦
        (α k * α l) * (x (t - τ₁ - (k : ℤ)) ω' * x (t - τ₂ - (l : ℤ)) ω')) P :=
      fun k _ l _ ↦ (((hx_mem2 _).integrable_mul (hx_mem2 _)).const_mul _)
    have hint_exp :
        ∫ ω', (∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P =
          ∑ k ∈ K, ∑ l ∈ K, (α k * α l) *
            (if t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ) then
              ∫ ω', (x (t - τ₁ - (k : ℤ)) ω') ^ 2 ∂P else 0) := by
      simp_rw [hprod_sum]
      rw [integral_finsetSum K fun k hk ↦ integrable_finsetSum K fun l hl ↦ hint_kl k hk l hl]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_finsetSum K fun l hl ↦ hint_kl k hk l hl]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, hmean_prod]
    rw [hprod_sum ω, hint_exp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [β]; ring
  have hβ_mem2 : ∀ t k l, MemLp (β t k l) 2 P := fun t k l ↦ by
    have h4_1 : Integrable (fun ω ↦ (x (t - τ₁ - (k : ℤ)) ω) ^ 4) P := by
      have h1 := (hx_mem4 (t - τ₁ - (k : ℤ))).integrable_norm_pow (by norm_num)
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h1
    have h4_2 : Integrable (fun ω ↦ (x (t - τ₂ - (l : ℤ)) ω) ^ 4) P := by
      have h1 := (hx_mem4 (t - τ₂ - (l : ℤ))).integrable_norm_pow (by norm_num)
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h1
    have haesm : AEStronglyMeasurable
        (fun ω ↦ x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) P :=
      (hx_mem4 _).aestronglyMeasurable.mul (hx_mem4 _).aestronglyMeasurable
    have h4_sum : Integrable (fun ω ↦
        (x (t - τ₁ - (k : ℤ)) ω) ^ 4 + (x (t - τ₂ - (l : ℤ)) ω) ^ 4) P := h4_1.add h4_2
    have hint_sq : Integrable
        (fun ω ↦ (x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) ^ 2) P := by
      refine h4_sum.mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow,
        show (x (t - τ₁ - (k : ℤ)) ω) ^ 4 = ((x (t - τ₁ - (k : ℤ)) ω) ^ 2) ^ 2 by ring,
        show (x (t - τ₂ - (l : ℤ)) ω) ^ 4 = ((x (t - τ₂ - (l : ℤ)) ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((x (t - τ₁ - (k : ℤ)) ω) ^ 2 - (x (t - τ₂ - (l : ℤ)) ω) ^ 2)]
    have hmul : MemLp (fun ω ↦ x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) 2 P :=
      (memLp_two_iff_integrable_sq haesm).mpr hint_sq
    exact hmul.sub (memLp_const _)
  have hβ_sq_le : ∀ t k l, ∫ ω, (β t k l ω) ^ 2 ∂P ≤ Cx4 := fun t k l ↦ by
    let u : Ω → ℝ := fun ω ↦ x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω
    let c : ℝ := if t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ) then
      ∫ ω', (x (t - τ₁ - (k : ℤ)) ω') ^ 2 ∂P else 0
    have hu_int : Integrable u P := (hx_mem2 _).integrable_mul (hx_mem2 _)
    have hu_mean : ∫ ω, u ω ∂P = c := hmean_prod t k l
    have h4_1 : Integrable (fun ω ↦ (x (t - τ₁ - (k : ℤ)) ω) ^ 4) P := by
      have h1 := (hx_mem4 (t - τ₁ - (k : ℤ))).integrable_norm_pow (by norm_num)
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h1
    have h4_2 : Integrable (fun ω ↦ (x (t - τ₂ - (l : ℤ)) ω) ^ 4) P := by
      have h1 := (hx_mem4 (t - τ₂ - (l : ℤ))).integrable_norm_pow (by norm_num)
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h1
    have h4_sum : Integrable (fun ω ↦
        (x (t - τ₁ - (k : ℤ)) ω) ^ 4 + (x (t - τ₂ - (l : ℤ)) ω) ^ 4) P := h4_1.add h4_2
    have hu_sq_int : Integrable (fun ω ↦ (u ω) ^ 2) P := by
      refine h4_sum.mono' ((hu_int.aestronglyMeasurable).pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow,
        show (x (t - τ₁ - (k : ℤ)) ω) ^ 4 = ((x (t - τ₁ - (k : ℤ)) ω) ^ 2) ^ 2 by ring,
        show (x (t - τ₂ - (l : ℤ)) ω) ^ 4 = ((x (t - τ₂ - (l : ℤ)) ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((x (t - τ₁ - (k : ℤ)) ω) ^ 2 - (x (t - τ₂ - (l : ℤ)) ω) ^ 2)]
    have hexp_sq : (fun ω ↦ (β t k l ω) ^ 2) =
        fun ω ↦ ((u ω) ^ 2 - 2 * c * u ω) + c ^ 2 := by
      ext ω; dsimp only [β, u, c]; ring
    have hint_diff : Integrable (fun ω ↦ (u ω) ^ 2 - 2 * c * u ω) P :=
      hu_sq_int.sub (hu_int.const_mul (2 * c))
    have hint_2cu : Integrable (fun ω ↦ 2 * c * u ω) P := hu_int.const_mul (2 * c)
    rw [hexp_sq, integral_add hint_diff (integrable_const (c ^ 2)),
      integral_sub hu_sq_int hint_2cu, integral_const_mul, hu_mean,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsub : ∫ ω, (u ω) ^ 2 ∂P - 2 * c * c + c ^ 2 ≤ ∫ ω, (u ω) ^ 2 ∂P := by
      nlinarith [sq_nonneg c]
    refine hsub.trans ?_
    have hhalf : ∫ ω, (u ω) ^ 2 ∂P ≤
        ∫ ω, ((x (t - τ₁ - (k : ℤ)) ω) ^ 4 + (x (t - τ₂ - (l : ℤ)) ω) ^ 4) / 2 ∂P := by
      refine integral_mono hu_sq_int (h4_sum.div_const 2) fun ω ↦ ?_
      dsimp only [u]
      rw [mul_pow,
        show (x (t - τ₁ - (k : ℤ)) ω) ^ 4 = ((x (t - τ₁ - (k : ℤ)) ω) ^ 2) ^ 2 by ring,
        show (x (t - τ₂ - (l : ℤ)) ω) ^ 4 = ((x (t - τ₂ - (l : ℤ)) ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((x (t - τ₁ - (k : ℤ)) ω) ^ 2 - (x (t - τ₂ - (l : ℤ)) ω) ^ 2)]
    refine hhalf.trans ?_
    rw [integral_div, integral_add h4_1 h4_2]
    linarith [hCx4 (t - τ₁ - (k : ℤ)), hCx4 (t - τ₂ - (l : ℤ))]
  let I : Finset (ℤ × (ℕ × ℕ)) := T ×ˢ (K ×ˢ K)
  let S : Ω → ℝ := fun ω ↦ ∑ p ∈ I, (α p.2.1 * α p.2.2) * β p.1 p.2.1 p.2.2 ω
  have hS_eq : ∀ ω : Ω, (∑ t ∈ T,
      ((∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) = S ω := fun ω ↦ by
    rw [Finset.sum_congr rfl fun t ht ↦ hS_term t ht ω]
    dsimp only [S, I]
    rw [Finset.sum_product' T (K ×ˢ K) (fun t kl ↦ (α kl.1 * α kl.2) * β t kl.1 kl.2 ω)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (Finset.sum_product' K K (fun k l ↦ (α k * α l) * β t k l ω)).symm
  have hexp_S : ∀ ω : Ω, (S ω) ^ 2 = ∑ q ∈ I ×ˢ I,
      ((α q.1.2.1 * α q.1.2.2) * (α q.2.2.1 * α q.2.2.2)) *
        (β q.1.1 q.1.2.1 q.1.2.2 ω * β q.2.1 q.2.2.1 q.2.2.2 ω) := fun ω ↦ by
    dsimp only [S]
    rw [sq, Finset.sum_mul, Finset.sum_product' I I
      (fun p₁ p₂ ↦ ((α p₁.2.1 * α p₁.2.2) * (α p₂.2.1 * α p₂.2.2)) *
        (β p₁.1 p₁.2.1 p₁.2.2 ω * β p₂.1 p₂.2.1 p₂.2.2 ω))]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
  have hvanish_pair : ∀ (t₁ t₂ : ℤ) (k₁ l₁ k₂ l₂ : ℕ),
      t₂ ≠ (t₁ - τ₁ - (k₁ : ℤ)) + τ₁ + (k₂ : ℤ) →
      t₂ ≠ (t₁ - τ₂ - (l₁ : ℤ)) + τ₁ + (k₂ : ℤ) →
      ∫ ω, β t₁ k₁ l₁ ω * β t₂ k₂ l₂ ω ∂P = 0 := by
    intro t₁ t₂ k₁ l₁ k₂ l₂ hne1 hne2
    let a := t₁ - τ₁ - (k₁ : ℤ)
    let b := t₁ - τ₂ - (l₁ : ℤ)
    let c := t₂ - τ₁ - (k₂ : ℤ)
    let d := t₂ - τ₂ - (l₂ : ℤ)
    have hca : c ≠ a := by dsimp [c, a]; omega
    have hcb : c ≠ b := by dsimp [c, b]; omega
    -- If c ≠ d, then c is a singleton among (a, b, c, d)! Since E[x c] = 0 and c ∉ {a, b, d},
    -- β t₂ k₂ l₂ = x c * x d (because c ≠ d => if c = d then ... = 0), so
    -- β t₁ k₁ l₁ * β t₂ k₂ l₂ = x c * (β t₁ k₁ l₁ * x d), and c ∉ {a, b, d} gives E = 0!
    -- If c = d, then {c, d} = {c} is disjoint from {a, b}! So β t₂ k₂ l₂ is independent of
    -- β t₁ k₁ l₁ and has mean 0, giving E = 0!
    by_cases hcd : c = d
    · let S₁ : Finset ℤ := {a, b}
      let S₂ : Finset ℤ := {c}
      have hdisj : Disjoint S₁ S₂ := by
        simp [S₁, S₂, hca, hcb]
      have hblock := hx_ind.indepFun_finset₀ S₁ S₂ hdisj (fun s ↦ (hx_mem2 s).aemeasurable)
      let φ₁ : (S₁ → ℝ) → ℝ := fun g ↦
        g ⟨a, by simp [S₁]⟩ * g ⟨b, by simp [S₁]⟩ -
          if a = b then ∫ ω', (x a ω') ^ 2 ∂P else 0
      let φ₂ : (S₂ → ℝ) → ℝ := fun g ↦
        g ⟨c, by simp [S₂]⟩ * g ⟨c, by simp [S₂]⟩ - ∫ ω', (x c ω') ^ 2 ∂P
      have hφ₁ : Measurable φ₁ := by dsimp only [φ₁]; fun_prop
      have hφ₂ : Measurable φ₂ := by dsimp only [φ₂]; fun_prop
      have hind := hblock.comp hφ₁ hφ₂
      have hl1 : φ₁ ∘ (fun ω (i : S₁) ↦ x i ω) = β t₁ k₁ l₁ := rfl
      have hl2 : φ₂ ∘ (fun ω (i : S₂) ↦ x i ω) = β t₂ k₂ l₂ := by
        ext ω
        dsimp only [Function.comp_apply, φ₂, β]
        change x c ω * x c ω - ∫ ω', (x c ω') ^ 2 ∂P =
          x c ω * x d ω - if c = d then ∫ ω', (x c ω') ^ 2 ∂P else 0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcd h, hcd]
      rw [hl1, hl2] at hind
      have hmean2 : ∫ ω, β t₂ k₂ l₂ ω ∂P = 0 := by
        dsimp only [β]
        have hint_prod2 :
            Integrable (fun ω ↦ x (t₂ - τ₁ - (k₂ : ℤ)) ω * x (t₂ - τ₂ - (l₂ : ℤ)) ω) P :=
          (hx_mem2 _).integrable_mul (hx_mem2 _)
        rw [integral_sub hint_prod2 (integrable_const _),
          hmean_prod, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      rw [hind.integral_fun_mul_eq_mul_integral
        (hβ_mem2 t₁ k₁ l₁).aestronglyMeasurable (hβ_mem2 t₂ k₂ l₂).aestronglyMeasurable,
        hmean2, mul_zero]
    · let S₁ : Finset ℤ := {c}
      let S₂ : Finset ℤ := {a, b, d}
      have hdisj : Disjoint S₁ S₂ := by
        simp [S₁, S₂, hca, hcb, hcd]
      have hblock := hx_ind.indepFun_finset₀ S₁ S₂ hdisj (fun s ↦ (hx_mem2 s).aemeasurable)
      let φ₁ : (S₁ → ℝ) → ℝ := fun g ↦ g ⟨c, by simp [S₁]⟩
      let φ₂ : (S₂ → ℝ) → ℝ := fun g ↦
        (g ⟨a, by simp [S₂]⟩ * g ⟨b, by simp [S₂]⟩ -
          if a = b then ∫ ω', (x a ω') ^ 2 ∂P else 0) * g ⟨d, by simp [S₂]⟩
      have hφ₁ : Measurable φ₁ := by dsimp only [φ₁]; fun_prop
      have hφ₂ : Measurable φ₂ := by dsimp only [φ₂]; fun_prop
      have hind := hblock.comp hφ₁ hφ₂
      have hl1 : φ₁ ∘ (fun ω (i : S₁) ↦ x i ω) = x c := rfl
      have hl2 : φ₂ ∘ (fun ω (i : S₂) ↦ x i ω) = fun ω ↦ β t₁ k₁ l₁ ω * x d ω := rfl
      rw [hl1, hl2] at hind
      have hβ2_eq : ∀ ω : Ω, β t₂ k₂ l₂ ω = x c ω * x d ω := fun ω ↦ by
        dsimp only [β]
        change x c ω * x d ω - (if c = d then ∫ ω', (x c ω') ^ 2 ∂P else 0) = x c ω * x d ω
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcd, sub_zero]
      have hprod_eq : (fun ω ↦ β t₁ k₁ l₁ ω * β t₂ k₂ l₂ ω) =
          fun ω ↦ x c ω * (β t₁ k₁ l₁ ω * x d ω) := by
        ext ω; rw [hβ2_eq ω]; ring
      rw [hprod_eq, hind.integral_fun_mul_eq_mul_integral
        (hx_mem2 c).aestronglyMeasurable
        ((hβ_mem2 t₁ k₁ l₁).aestronglyMeasurable.mul (hx_mem2 d).aestronglyMeasurable),
        hx_mean c, zero_mul]
  have hS_eq' : (fun ω ↦ (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ 2) =
      fun ω ↦ (S ω) ^ 2 := funext fun ω ↦ congrArg (· ^ 2) (hS_eq ω)
  rw [hS_eq']
  simp_rw [hexp_S]
  have hint_q : ∀ q ∈ I ×ˢ I, Integrable
      (fun ω ↦ ((α q.1.2.1 * α q.1.2.2) * (α q.2.2.1 * α q.2.2.2)) *
        (β q.1.1 q.1.2.1 q.1.2.2 ω * β q.2.1 q.2.2.1 q.2.2.2 ω)) P :=
    fun q _ ↦ (((hβ_mem2 _ _ _).integrable_mul (hβ_mem2 _ _ _)).const_mul _)
  rw [integral_finsetSum (I ×ˢ I) hint_q]
  have hq_le : ∀ q ∈ I ×ˢ I,
      ∫ ω, ((α q.1.2.1 * α q.1.2.2) * (α q.2.2.1 * α q.2.2.2)) *
          (β q.1.1 q.1.2.1 q.1.2.2 ω * β q.2.1 q.2.2.1 q.2.2.2 ω) ∂P ≤
        if q.2.1 = (q.1.1 - τ₁ - (q.1.2.1 : ℤ)) + τ₁ + (q.2.2.1 : ℤ) ∨
            q.2.1 = (q.1.1 - τ₂ - (q.1.2.2 : ℤ)) + τ₁ + (q.2.2.1 : ℤ) then
          (|α q.1.2.1| * |α q.1.2.2| * |α q.2.2.1| * |α q.2.2.2|) * Cx4
        else 0 := fun q _ ↦ by
    rw [integral_const_mul]
    by_cases hhit : q.2.1 = (q.1.1 - τ₁ - (q.1.2.1 : ℤ)) + τ₁ + (q.2.2.1 : ℤ) ∨
        q.2.1 = (q.1.1 - τ₂ - (q.1.2.2 : ℤ)) + τ₁ + (q.2.2.1 : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hhit h]
      have hcs := l2_cauchy_schwarz_pair (hβ_mem2 q.1.1 q.1.2.1 q.1.2.2)
        (hβ_mem2 q.2.1 q.2.2.1 q.2.2.2)
      rw [Real.norm_eq_abs] at hcs
      have h1 : Real.sqrt (∫ ω, (β q.1.1 q.1.2.1 q.1.2.2 ω) ^ 2 ∂P) *
          Real.sqrt (∫ ω, (β q.2.1 q.2.2.1 q.2.2.2 ω) ^ 2 ∂P) ≤ Cx4 := by
        calc
          Real.sqrt (∫ ω, (β q.1.1 q.1.2.1 q.1.2.2 ω) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (β q.2.1 q.2.2.1 q.2.2.2 ω) ^ 2 ∂P)
              ≤ Real.sqrt Cx4 * Real.sqrt Cx4 :=
                mul_le_mul (Real.sqrt_le_sqrt (hβ_sq_le _ _ _))
                  (Real.sqrt_le_sqrt (hβ_sq_le _ _ _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Cx4 := Real.mul_self_sqrt hCx4_nn
      calc
        ((α q.1.2.1 * α q.1.2.2) * (α q.2.2.1 * α q.2.2.2)) *
            ∫ ω, β q.1.1 q.1.2.1 q.1.2.2 ω * β q.2.1 q.2.2.1 q.2.2.2 ω ∂P
            ≤ |((α q.1.2.1 * α q.1.2.2) * (α q.2.2.1 * α q.2.2.2)) *
                ∫ ω, β q.1.1 q.1.2.1 q.1.2.2 ω * β q.2.1 q.2.2.1 q.2.2.2 ω ∂P| := le_abs_self _
        _ = (|α q.1.2.1| * |α q.1.2.2| * |α q.2.2.1| * |α q.2.2.2|) *
              |∫ ω, β q.1.1 q.1.2.1 q.1.2.2 ω * β q.2.1 q.2.2.1 q.2.2.2 ω ∂P| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
        _ ≤ (|α q.1.2.1| * |α q.1.2.2| * |α q.2.2.1| * |α q.2.2.2|) * Cx4 :=
              mul_le_mul_of_nonneg_left (hcs.trans h1) (by positivity)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hhit]
      push Not at hhit
      rw [hvanish_pair q.1.1 q.2.1 q.1.2.1 q.1.2.2 q.2.2.1 q.2.2.2 hhit.1 hhit.2, mul_zero]
  refine (Finset.sum_le_sum hq_le).trans ?_
  rw [Finset.sum_product' I I (fun p₁ p₂ ↦
    if p₂.1 = (p₁.1 - τ₁ - (p₁.2.1 : ℤ)) + τ₁ + (p₂.2.1 : ℤ) ∨
        p₂.1 = (p₁.1 - τ₂ - (p₁.2.2 : ℤ)) + τ₁ + (p₂.2.1 : ℤ) then
      (|α p₁.2.1| * |α p₁.2.2| * |α p₂.2.1| * |α p₂.2.2|) * Cx4
    else 0)]
  have hinner_le : ∀ p₁ ∈ I,
      (∑ p₂ ∈ I,
        if p₂.1 = (p₁.1 - τ₁ - (p₁.2.1 : ℤ)) + τ₁ + (p₂.2.1 : ℤ) ∨
            p₂.1 = (p₁.1 - τ₂ - (p₁.2.2 : ℤ)) + τ₁ + (p₂.2.1 : ℤ) then
          (|α p₁.2.1| * |α p₁.2.2| * |α p₂.2.1| * |α p₂.2.2|) * Cx4
        else 0) ≤
      2 * (|α p₁.2.1| * |α p₁.2.2|) * (∑ k ∈ K, |α k|) ^ 2 * Cx4 := fun p₁ _ ↦ by
    dsimp only [I]
    rw [Finset.sum_product' T (K ×ˢ K) (fun t₂ kl₂ ↦
      if t₂ = (p₁.1 - τ₁ - (p₁.2.1 : ℤ)) + τ₁ + (kl₂.1 : ℤ) ∨
          t₂ = (p₁.1 - τ₂ - (p₁.2.2 : ℤ)) + τ₁ + (kl₂.1 : ℤ) then
        (|α p₁.2.1| * |α p₁.2.2| * |α kl₂.1| * |α kl₂.2|) * Cx4
      else 0), Finset.sum_comm]
    have hkl_le : ∀ kl₂ ∈ K ×ˢ K,
        (∑ t₂ ∈ T,
          if t₂ = (p₁.1 - τ₁ - (p₁.2.1 : ℤ)) + τ₁ + (kl₂.1 : ℤ) ∨
              t₂ = (p₁.1 - τ₂ - (p₁.2.2 : ℤ)) + τ₁ + (kl₂.1 : ℤ) then
            (|α p₁.2.1| * |α p₁.2.2| * |α kl₂.1| * |α kl₂.2|) * Cx4
          else 0) ≤
        2 * ((|α p₁.2.1| * |α p₁.2.2| * |α kl₂.1| * |α kl₂.2|) * Cx4) := fun kl₂ _ ↦ by
      let v₁ := (p₁.1 - τ₁ - (p₁.2.1 : ℤ)) + τ₁ + (kl₂.1 : ℤ)
      let v₂ := (p₁.1 - τ₂ - (p₁.2.2 : ℤ)) + τ₁ + (kl₂.1 : ℤ)
      let W := (|α p₁.2.1| * |α p₁.2.2| * |α kl₂.1| * |α kl₂.2|) * Cx4
      have hW_nn : 0 ≤ W := by dsimp [W]; positivity
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : (T.filter fun t₂ ↦ t₂ = v₁ ∨ t₂ = v₂) ⊆ ({v₁, v₂} : Finset ℤ) := by
        intro t₂ ht₂
        simp only [Finset.mem_filter] at ht₂
        simp [ht₂.2]
      have hcard : ((T.filter fun t₂ ↦ t₂ = v₁ ∨ t₂ = v₂).card : ℝ) ≤ 2 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_le_two)
      exact mul_le_mul_of_nonneg_right hcard hW_nn
    refine (Finset.sum_le_sum hkl_le).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_product' K K
      (fun k₂ l₂ ↦ (|α p₁.2.1| * |α p₁.2.2| * |α k₂| * |α l₂|) * Cx4)]
    have hsum_k2 : (∑ k₂ ∈ K, ∑ l₂ ∈ K, (|α p₁.2.1| * |α p₁.2.2| * |α k₂| * |α l₂|) * Cx4) =
        (|α p₁.2.1| * |α p₁.2.2|) * (∑ k ∈ K, |α k|) ^ 2 * Cx4 := by
      rw [sq]
      calc
        ∑ k₂ ∈ K, ∑ l₂ ∈ K, (|α p₁.2.1| * |α p₁.2.2| * |α k₂| * |α l₂|) * Cx4
            = ∑ k₂ ∈ K, (|α p₁.2.1| * |α p₁.2.2| * |α k₂| * Cx4) * (∑ l₂ ∈ K, |α l₂|) := by
              refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l₂ _ ↦ by ring
        _ = (∑ k₂ ∈ K, |α p₁.2.1| * |α p₁.2.2| * |α k₂| * Cx4) * (∑ l₂ ∈ K, |α l₂|) := by
              rw [← Finset.sum_mul]
        _ = ((|α p₁.2.1| * |α p₁.2.2| * Cx4) * (∑ k₂ ∈ K, |α k₂|)) * (∑ l₂ ∈ K, |α l₂|) := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
        _ = (|α p₁.2.1| * |α p₁.2.2|) * ((∑ k ∈ K, |α k|) * (∑ k ∈ K, |α k|)) * Cx4 := by ring
    rw [hsum_k2]
    ring
  refine (Finset.sum_le_sum hinner_le).trans ?_
  dsimp only [I]
  rw [Finset.sum_product' T (K ×ˢ K)
    (fun _ kl₁ ↦ 2 * (|α kl₁.1| * |α kl₁.2|) * (∑ k ∈ K, |α k|) ^ 2 * Cx4)]
  have houter_eq : ∀ t₁ ∈ T,
      (∑ kl₁ ∈ K ×ˢ K, 2 * (|α kl₁.1| * |α kl₁.2|) * (∑ k ∈ K, |α k|) ^ 2 * Cx4) =
        2 * (∑ k ∈ K, |α k|) ^ 4 * Cx4 := fun _ _ ↦ by
    rw [Finset.sum_product' K K
      (fun k₁ l₁ ↦ 2 * (|α k₁| * |α l₁|) * (∑ k ∈ K, |α k|) ^ 2 * Cx4)]
    calc
      ∑ k₁ ∈ K, ∑ l₁ ∈ K, 2 * (|α k₁| * |α l₁|) * (∑ k ∈ K, |α k|) ^ 2 * Cx4
          = ∑ k₁ ∈ K, (2 * |α k₁| * (∑ k ∈ K, |α k|) ^ 2 * Cx4) * (∑ l₁ ∈ K, |α l₁|) := by
            refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l₁ _ ↦ by ring
      _ = (∑ k₁ ∈ K, 2 * |α k₁| * (∑ k ∈ K, |α k|) ^ 2 * Cx4) * (∑ l₁ ∈ K, |α l₁|) := by
            rw [← Finset.sum_mul]
      _ = ((2 * (∑ k ∈ K, |α k|) ^ 2 * Cx4) * (∑ k₁ ∈ K, |α k₁|)) * (∑ l₁ ∈ K, |α l₁|) := by
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k₁ _ ↦ by ring
      _ = 2 * (∑ k ∈ K, |α k|) ^ 4 * Cx4 := by ring
  rw [Finset.sum_congr rfl houter_eq, Finset.sum_const, hTcard, nsmul_eq_mul]
  have hα_nn : 0 ≤ (∑ k ∈ K, |α k|) ^ 4 := pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) 4
  nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_nonneg hα_nn hCx4_nn,
    mul_nonneg (mul_nonneg hα_nn hCx4_nn) (Nat.cast_nonneg (α := ℝ) N)]

/-- Shifted centered quadratic causal-filter second-moment bound: for any independent zero-mean
sequence `(x_t)` with fourth moments bounded by `Cx4`, any absolutely summable filter `α : ℕ → ℝ`,
any shifts `M, τ₁, τ₂ : ℤ`, and any `N : ℕ`,
`𝔼[(∑_{t=M+1}^{M+N} (w₁(t-τ₁) w₁(t-τ₂) - 𝔼[w₁(t-τ₁) w₁(t-τ₂)]))^2] ≤ 4 (∑ |α_k|)^4 Cx4 N`,
where `w₁ = causalLinearProcess α x`. -/
theorem integral_sum_Icc_shift_linearProcess_mul_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem4 : ∀ t : ℤ, MemLp (x t) 4 P)
    {Cx4 : ℝ} (hCx4 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 4 ∂P ≤ Cx4)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
    (M : ℤ) (N : ℕ) (τ₁ τ₂ : ℤ) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (causalLinearProcess α x (t - τ₁) ω * causalLinearProcess α x (t - τ₂) ω -
        ∫ ω', causalLinearProcess α x (t - τ₁) ω' *
          causalLinearProcess α x (t - τ₂) ω' ∂P)) ^ 2 ∂P ≤
      4 * (∑' k : ℕ, |α k|) ^ 4 * Cx4 * (N : ℝ) := by
  have hCx4_nn : 0 ≤ Cx4 :=
    (integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _).trans (hCx4 0)
  have hx2_bdd : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx4 ^ ((2 : ℝ) / (4 : ℕ)) := fun t ↦
    (integral_even_pow_mono_bound (k := 2) (m := 4) (by norm_num) (by omega) (by decide)
      (by decide) hCx4_nn (hx_mem4 t) (hCx4 t)).2
  have hα_nn : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hle := quad_centered_limit_bound (m := 1) (by omega) (by simpa using hx_mem4) hx2_bdd hα
    M N τ₁ τ₂
    (B := fun L ↦ 4 * (∑ k ∈ Finset.range L, |α k|) ^ 4 * Cx4 * (N : ℝ))
    (by positivity)
    (((((continuous_pow 4).continuousAt.tendsto.comp
      hα.hasSum.tendsto_sum_nat).const_mul 4).mul_const Cx4).mul_const _)
    fun L ↦ by
      have hb := integral_sum_Icc_quad_trunc_sq_exact_le hx_ind hx_mean hx_mem4 hCx4 M N L τ₁ τ₂ α
      have hα_sum_nn : 0 ≤ (∑ k ∈ Finset.range L, |α k|) ^ 4 :=
        pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) 4
      have h34 : (3 * (∑ k ∈ Finset.range L, |α k|) ^ 4 * Cx4) * (N : ℝ) ≤
          4 * (∑ k ∈ Finset.range L, |α k|) ^ 4 * Cx4 * (N : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_nonneg (mul_nonneg hα_sum_nn hCx4_nn)
          (Nat.cast_nonneg (α := ℝ) N)]
      simpa using hb.trans h34
  simpa [causalLinearProcess_apply] using hle

/-- Centered quadratic causal-filter second-moment bound over `t ∈ {1, ..., N}`:
`𝔼[(∑_{t=1}^N (w₁(t-τ₁) w₁(t-τ₂) - 𝔼[w₁(t-τ₁) w₁(t-τ₂)]))^2] ≤ 4 (∑ |α_k|)^4 Cx4 N`. -/
theorem integral_sum_Icc_linearProcess_mul_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem4 : ∀ t : ℤ, MemLp (x t) 4 P)
    {Cx4 : ℝ} (hCx4 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 4 ∂P ≤ Cx4)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
    (N : ℕ) (τ₁ τ₂ : ℤ) :
    ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      (causalLinearProcess α x (t - τ₁) ω * causalLinearProcess α x (t - τ₂) ω -
        ∫ ω', causalLinearProcess α x (t - τ₁) ω' *
          causalLinearProcess α x (t - τ₂) ω' ∂P)) ^ 2 ∂P ≤
      4 * (∑' k : ℕ, |α k|) ^ 4 * Cx4 * (N : ℝ) := by
  simpa using integral_sum_Icc_shift_linearProcess_mul_sub_sq_le hx_ind hx_mean hx_mem4 hCx4 hα
    0 N τ₁ τ₂

/-- Shifted causal-filter cross-noise second-moment bound: for independent `(x_t)` and `(w_t)`
where `(w_t)` is independent with zero mean, `𝔼[x_t^2] ≤ Cx2`, `𝔼[w_t^2] ≤ Cw`, and `α` is
absolutely summable,
`𝔼[(∑_{t=M+1}^{M+N} w₁(t) w(t))^2] ≤ (∑ |α_k|)^2 Cx2 Cw N` where `w₁ = causalLinearProcess α x`. -/
theorem integral_sum_Icc_shift_linearProcess_mul_noise_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P) (hw_mem2 : ∀ t : ℤ, MemLp (w t) 2 P)
    {Cx2 Cw : ℝ} (hCx2 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx2)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ 2 ∂P ≤ Cw)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) (M : ℤ) (N : ℕ) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      causalLinearProcess α x t ω * w t ω) ^ 2 ∂P ≤
      (∑' k : ℕ, |α k|) ^ 2 * Cx2 * Cw * (N : ℝ) := by
  have hCx2_nn : 0 ≤ Cx2 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hCx2 0)
  have hCw_nn : 0 ≤ Cw := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hCw 0)
  have hα_nn : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hle := cross_limit_bound (m := 1) (by omega) (by simpa using hx_mem2)
    (by simpa using hw_mem2) hCx2 hind_xw hα M N
    (B := fun L ↦ ((∑ k ∈ Finset.range L, |α k|) ^ 2 * Cx2 * Cw) * (N : ℝ))
    (by positivity)
    (((((continuous_pow 2).continuousAt.tendsto.comp
      hα.hasSum.tendsto_sum_nat).mul_const Cx2).mul_const Cw).mul_const _)
    fun L ↦ by
      simpa using integral_sum_Icc_cross_trunc_sq_exact_le hw_ind hw_mean hx_mem2 hw_mem2 hCx2 hCw
        hind_xw M N L α
  simpa [causalLinearProcess_apply] using hle

/-- Causal-filter cross-noise second-moment bound over `t ∈ {1, ..., N}`:
`𝔼[(∑_{t=1}^N w₁(t) w(t))^2] ≤ (∑ |α_k|)^2 Cx2 Cw N`. -/
theorem integral_sum_Icc_linearProcess_mul_noise_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P) (hw_mem2 : ∀ t : ℤ, MemLp (w t) 2 P)
    {Cx2 Cw : ℝ} (hCx2 : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx2)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ 2 ∂P ≤ Cw)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) (N : ℕ) :
    ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      causalLinearProcess α x t ω * w t ω) ^ 2 ∂P ≤
      (∑' k : ℕ, |α k|) ^ 2 * Cx2 * Cw * (N : ℝ) := by
  simpa using integral_sum_Icc_shift_linearProcess_mul_noise_sq_le hw_ind hw_mean hx_mem2 hw_mem2
    hCx2 hCw hind_xw hα 0 N

/-- Shifted `m ∈ {4, 8}` moment bound for centered quadratic sums of `causalLinearProcess α x`:
if `(x_t)` is independent with zero mean and bounded `2m`-th moments and `α` is absolutely
summable, there exists `C₁ > 0` independent of `N`, `M`, `τ₁`, and `τ₂` such that
`𝔼[(∑_{t=M+1}^{M+N} (w₁(t-τ₁) w₁(t-τ₂) - 𝔼[w₁(t-τ₁) w₁(t-τ₂)]))^m] ≤ C₁ N^(m / 2)`. -/
theorem integral_sum_Icc_shift_linearProcess_mul_sub_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : m = 4 ∨ m = 8)
    {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((2 * m : ℕ) : ℝ≥0∞) P)
    {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ (2 * m) ∂P ≤ Cx)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) :
    ∃ C₁ > 0, ∀ (M : ℤ) (N : ℕ) (τ₁ τ₂ : ℤ),
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        (causalLinearProcess α x (t - τ₁) ω * causalLinearProcess α x (t - τ₂) ω -
          ∫ ω', causalLinearProcess α x (t - τ₁) ω' *
            causalLinearProcess α x (t - τ₂) ω' ∂P)) ^ m ∂P ≤
        C₁ * (N : ℝ) ^ (m / 2) := by
  have hts : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  rcases hm with rfl | rfl
  · have hCx_nn := (integral_nonneg fun _ ↦ (by decide : Even (2 * 4)).pow_nonneg _).trans (hCx 0)
    let C₀ : ℝ := (8 * (2 : ℕ)) ^ (4 * 2) * (∑' k : ℕ, |α k|) ^ (4 * 2) * Cx
    refine ⟨C₀ + 1, by dsimp [C₀]; positivity, fun M N τ₁ τ₂ ↦ ?_⟩
    have hle : ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        (causalLinearProcess α x (t - τ₁) ω * causalLinearProcess α x (t - τ₂) ω -
          ∫ ω', causalLinearProcess α x (t - τ₁) ω' *
            causalLinearProcess α x (t - τ₂) ω' ∂P)) ^ 4 ∂P ≤ C₀ * (N : ℝ) ^ (4 / 2) := by
      simpa [C₀, causalLinearProcess_apply] using
        integral_sum_Icc_filtered_quad_centered_even_pow_le (m := 2) (by omega)
          hx_ind hx_mean (by simpa using hx_mem) (by simpa using hCx) hα M N τ₁ τ₂
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hCx_nn := (integral_nonneg fun _ ↦ (by decide : Even (2 * 8)).pow_nonneg _).trans (hCx 0)
    let C₀ : ℝ := (8 * (4 : ℕ)) ^ (4 * 4) * (∑' k : ℕ, |α k|) ^ (4 * 4) * Cx
    refine ⟨C₀ + 1, by dsimp [C₀]; positivity, fun M N τ₁ τ₂ ↦ ?_⟩
    have hle : ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        (causalLinearProcess α x (t - τ₁) ω * causalLinearProcess α x (t - τ₂) ω -
          ∫ ω', causalLinearProcess α x (t - τ₁) ω' *
            causalLinearProcess α x (t - τ₂) ω' ∂P)) ^ 8 ∂P ≤ C₀ * (N : ℝ) ^ (8 / 2) := by
      simpa [C₀, causalLinearProcess_apply] using
        integral_sum_Icc_filtered_quad_centered_even_pow_le (m := 4) (by omega)
          hx_ind hx_mean (by simpa using hx_mem) (by simpa using hCx) hα M N τ₁ τ₂
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- `m ∈ {4, 8}` moment bound over `t ∈ {1, ..., N}` for centered quadratic sums of
`causalLinearProcess α x`. -/
theorem integral_sum_Icc_linearProcess_mul_sub_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : m = 4 ∨ m = 8)
    {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((2 * m : ℕ) : ℝ≥0∞) P)
    {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ (2 * m) ∂P ≤ Cx)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) :
    ∃ C₁ > 0, ∀ (N : ℕ) (τ₁ τ₂ : ℤ),
      ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (causalLinearProcess α x (t - τ₁) ω * causalLinearProcess α x (t - τ₂) ω -
          ∫ ω', causalLinearProcess α x (t - τ₁) ω' *
            causalLinearProcess α x (t - τ₂) ω' ∂P)) ^ m ∂P ≤
        C₁ * (N : ℝ) ^ (m / 2) := by
  obtain ⟨C₁, hC₁, h⟩ := integral_sum_Icc_shift_linearProcess_mul_sub_pow_le hm hx_ind hx_mean
    hx_mem hCx hα
  exact ⟨C₁, hC₁, fun N τ₁ τ₂ ↦ by simpa using h 0 N τ₁ τ₂⟩

/-- Shifted `m ∈ {4, 8}` moment bound for causal-filter cross-noise sums: if `(x_t)` and `(w_t)`
are independent with `(w_t)` independent zero-mean, bounded `m`-th moments, and absolutely summable
filter `α`, there exists `C₂ > 0` independent of `N` and `M` such that
`𝔼[(∑_{t=M+1}^{M+N} w₁(t) w(t))^m] ≤ C₂ N^(m / 2)`. -/
theorem integral_sum_Icc_shift_linearProcess_mul_noise_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : m = 4 ∨ m = 8)
    {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) (m : ℝ≥0∞) P)
    (hw_mem : ∀ t : ℤ, MemLp (w t) (m : ℝ≥0∞) P)
    {Cx Cw : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ m ∂P ≤ Cx)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ m ∂P ≤ Cw)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) :
    ∃ C₂ > 0, ∀ (M : ℤ) (N : ℕ),
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        causalLinearProcess α x t ω * w t ω) ^ m ∂P ≤
        C₂ * (N : ℝ) ^ (m / 2) := by
  have hts : 0 ≤ ∑' k : ℕ, |α k| := tsum_nonneg fun _ ↦ abs_nonneg _
  rcases hm with rfl | rfl
  · have hCx_nn := (integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _).trans (hCx 0)
    have hCw_nn := (integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _).trans (hCw 0)
    let C₀ : ℝ := (2 * (2 : ℕ)) ^ (2 * 2) * (∑' k : ℕ, |α k|) ^ (2 * 2) * Cx * Cw
    refine ⟨C₀ + 1, by dsimp [C₀]; positivity, fun M N ↦ ?_⟩
    have hle : ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        causalLinearProcess α x t ω * w t ω) ^ 4 ∂P ≤ C₀ * (N : ℝ) ^ (4 / 2) := by
      simpa [C₀, causalLinearProcess_apply] using
        integral_sum_Icc_filtered_cross_even_pow_le (m := 2) (by omega) hw_ind hw_mean
          (by simpa using hx_mem) (by simpa using hw_mem) hCx hCw hind_xw hα M N
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hCx_nn := (integral_nonneg fun _ ↦ (by decide : Even 8).pow_nonneg _).trans (hCx 0)
    have hCw_nn := (integral_nonneg fun _ ↦ (by decide : Even 8).pow_nonneg _).trans (hCw 0)
    let C₀ : ℝ := (2 * (4 : ℕ)) ^ (2 * 4) * (∑' k : ℕ, |α k|) ^ (2 * 4) * Cx * Cw
    refine ⟨C₀ + 1, by dsimp [C₀]; positivity, fun M N ↦ ?_⟩
    have hle : ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
        causalLinearProcess α x t ω * w t ω) ^ 8 ∂P ≤ C₀ * (N : ℝ) ^ (8 / 2) := by
      simpa [C₀, causalLinearProcess_apply] using
        integral_sum_Icc_filtered_cross_even_pow_le (m := 4) (by omega) hw_ind hw_mean
          (by simpa using hx_mem) (by simpa using hw_mem) hCx hCw hind_xw hα M N
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- `m ∈ {4, 8}` moment bound over `t ∈ {1, ..., N}` for causal-filter cross-noise sums. -/
theorem integral_sum_Icc_linearProcess_mul_noise_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : m = 4 ∨ m = 8)
    {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) (m : ℝ≥0∞) P)
    (hw_mem : ∀ t : ℤ, MemLp (w t) (m : ℝ≥0∞) P)
    {Cx Cw : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ m ∂P ≤ Cx)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ m ∂P ≤ Cw)
    (hind_xw : IndepFun (fun ω (t : ℤ) ↦ x t ω) (fun ω (t : ℤ) ↦ w t ω) P)
    {α : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) :
    ∃ C₂ > 0, ∀ (N : ℕ),
      ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        causalLinearProcess α x t ω * w t ω) ^ m ∂P ≤
        C₂ * (N : ℝ) ^ (m / 2) := by
  obtain ⟨C₂, hC₂, h⟩ := integral_sum_Icc_shift_linearProcess_mul_noise_pow_le hm hw_ind hw_mean
    hx_mem hw_mem hCx hCw hind_xw hα
  exact ⟨C₂, hC₂, fun N ↦ by simpa using h 0 N⟩

end Papers.arxiv_2112_10319.FIRLeastSquares
