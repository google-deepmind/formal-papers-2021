/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajil Jalal, Marius Arvinte, Giannis Daras,
   Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir, "Robust Compressed Sensing MRI with
   Deep Generative Priors", arXiv:2108.01368 (v2), https://arxiv.org/abs/2108.01368. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01368.RepairedRobustness

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Counterexamples to Literal Hypotheses and Bounds in Theorem 3.3

This module establishes two sharp counterexamples refuting the literal uncalibrated covering
hypothesis and failure bound stated in Theorem 3.3 (`\label{thm: main}`, Section 3,
`main.tex:631-650`) of Jalal et al. (`arXiv:2108.01368v2`):

* `main_covNu_literal_counterexample`: when `α ≥ 1 - δ` (here `δ = 1 / 4`, `α = 3 / 4`), the
  uncalibrated covering number `Cov_{σ, δ}(ν)` can equal `1` (so `log Cov_{σ, δ}(ν) = 0`), while
  the true failure probability under `ν` exceeds `δ + exp(-m / 16)` with high probability for
  arbitrarily large sample complexity constants `C_M` and radius constants `c_rad`.
* `main_covMu_literal_counterexample`: even when `α = 0` (`δ = 1 / 4`), replacing the inlier
  covering assumption `Cov_{σ, 0}(μ')` by `Cov_{σ, δ}(μ)` allows an additional `δ` fraction of
  un-covered `μ'`-mass, driving the true failure probability above `δ + exp(-m / 16)` (up to
  `≈ 2 δ`) while `Cov_{σ, δ}(μ) ≤ 2` and `(δ, 0)-W_∞(μ, ν) = 0`.
* `main_covNu_literal_asymptotic_counterexample` and
  `main_covMu_literal_asymptotic_counterexample`: corollaries refuting the literal statements for
  arbitrary universal constants `C_M, c_rad, C₁, c₁, C₂, c₂ > 0` in the `O(·)` and `exp(-Ω(M))`
  terms.
* `main_theorem_repaired_nonvacuous`: intended-domain non-vacuity witness for
  `main_theorem_repaired` on a non-degenerate three-atom distribution in `ℝ^2`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2108_01368

/-! ### Disjoint Basis Atoms and Uniform Basis Measure -/

private lemma finsetSum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Scaled standard basis vector `Δ • e_j` in `EuclideanSpace ℝ (Fin N)`. -/
def basisVec {N : ℕ} (j : Fin N) (Δ : ℝ) : EuclideanSpace ℝ (Fin N) :=
  Δ • EuclideanSpace.single j (1 : ℝ)

/-- Uniform mixture of `K` distinct scaled standard basis atoms `Δ • e_{ι i}` in `ℝ^N`. -/
def uniformBasisMeasure {K N : ℕ} (ι : Fin K ↪ Fin N) (Δ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  ∑ i : Fin K, ENNReal.ofReal (1 / (K : ℝ)) • Measure.dirac (basisVec (ι i) Δ)

lemma norm_basisVec {N : ℕ} (j : Fin N) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖basisVec j Δ‖ = Δ := by
  rw [basisVec, norm_smul, Real.norm_of_nonneg hΔ, PiLp.norm_single, norm_one, mul_one]

lemma basisVec_le_dist {N : ℕ} {j₁ j₂ : Fin N} (hj : j₁ ≠ j₂) {Δ : ℝ} :
    Δ ≤ dist (basisVec j₁ Δ) (basisVec j₂ Δ) := by
  rw [dist_eq_norm]
  have hcoord : (basisVec j₁ Δ - basisVec j₂ Δ) j₁ = Δ := by
    simp [basisVec, PiLp.sub_apply, EuclideanSpace.single, hj.symm]
  have hsq : Δ ^ 2 ≤ ‖basisVec j₁ Δ - basisVec j₂ Δ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun k : Fin N =>
      ((basisVec j₁ Δ - basisVec j₂ Δ) k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j₁)
    rwa [hcoord] at hle
  nlinarith [norm_nonneg (basisVec j₁ Δ - basisVec j₂ Δ)]

lemma isProbabilityMeasure_uniformBasisMeasure {K N : ℕ} (hK : 1 ≤ K)
    (ι : Fin K ↪ Fin N) (Δ : ℝ) :
    IsProbabilityMeasure (uniformBasisMeasure ι Δ) := by
  refine ⟨?_⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [uniformBasisMeasure, finsetSum_measure_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_one_div_cancel hK_pos.ne', ENNReal.ofReal_one]

/-! ### Volume-Packing Upper Bound on Expected Success -/

private lemma tail_100_lt_one_div_64 (m : ℕ) (hm : 1 ≤ m) :
    (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) < 1 / 64 := by
  have hexp_ge2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp19 : (2 : ℝ) ^ 19 < Real.exp 19 := by
    have h1 := pow_lt_pow_left₀ hexp_ge2 zero_le_two (by norm_num : 19 ≠ 0)
    have h2 : (Real.exp 1) ^ (19 : ℕ) = Real.exp 19 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp99 : (100 : ℝ) * 4096 < Real.exp 99 := by
    have h1 : (100 : ℝ) * 4096 < (2 : ℝ) ^ 19 := by norm_num
    have h2 : Real.exp 19 ≤ Real.exp 99 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hbase_lt : 100 * Real.exp (-99) < (1 / 64 : ℝ) ^ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 99)]
    have : (1 / 64 : ℝ) ^ 2 = 1 / 4096 := by norm_num
    rw [this]
    linarith
  have hm_ge : (1 / 2 : ℝ) ≤ (m : ℝ) / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hbase_pos : 0 < 100 * Real.exp (-99) := by positivity
  have hbase_le1 : 100 * Real.exp (-99) ≤ 1 := by linarith
  have hpow_mono : (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) ≤ (100 * Real.exp (-99)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hm_ge
  have hrpow_lt : (100 * Real.exp (-99)) ^ (1 / 2 : ℝ) < ((1 / 64 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow hbase_pos.le hbase_lt (by norm_num)
  have h64 : ((1 / 64 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = 1 / 64 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

private lemma gaussianMatrix_mulVec_tail_10_le {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = Δ) :
    (gaussianMatrixMeasure m n).real {A | 10 * Δ < ‖Matrix.toEuclideanLin A v‖} ≤
      (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_law : (gaussianMatrixMeasure m n).map (fun A => Matrix.toEuclideanLin A v) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun g => (Δ / Real.sqrt m) • g) := by
    rw [gaussianMatrixMeasure_mulVec_law hm v, hv]
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one 0 (Δ / Real.sqrt m)
    have hsq : (Δ / Real.sqrt m) ^ 2 = Δ ^ 2 / (m : ℝ) := by
      rw [div_pow, Real.sq_sqrt hm_pos.le]
    simpa only [smul_zero, zero_add, hsq, multivariateGaussian_zero_one] using hmap.symm
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | 10 * Δ < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmeas_lin : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ => Matrix.toEuclideanLin A v) :=
    measurable_toEuclideanLin_apply v
  rw [show {A : Matrix (Fin m) (Fin n) ℝ | 10 * Δ < ‖Matrix.toEuclideanLin A v‖} =
      (fun A => Matrix.toEuclideanLin A v) ⁻¹' {z | 10 * Δ < ‖z‖} from rfl,
    Measure.real, ← Measure.map_apply hmeas_lin hs, h_law,
    Measure.map_apply (measurable_const_smul _) hs, ← Measure.real]
  have hsub : (fun g : EuclideanSpace ℝ (Fin m) => (Δ / Real.sqrt m) • g) ⁻¹'
      {z | 10 * Δ < ‖z‖} ⊆ {g : EuclideanSpace ℝ (Fin m) | 100 * (m : ℝ) ≤ ‖g‖ ^ 2} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul,
      Real.norm_of_nonneg (div_nonneg hΔ.le (Real.sqrt_nonneg _))] at hg ⊢
    have hsq : (10 * Δ) ^ 2 < ((Δ / Real.sqrt m) * ‖g‖) ^ 2 := sq_lt_sq' (by linarith) hg
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hm_pos.le] at hsq
    have hmul : 100 * (m : ℝ) * Δ ^ 2 < ‖g‖ ^ 2 * Δ ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right hsq hm_pos
      have hrew1 : (10 * Δ) ^ 2 * (m : ℝ) = 100 * (m : ℝ) * Δ ^ 2 := by ring
      have hrew2 : (Δ ^ 2 / (m : ℝ) * ‖g‖ ^ 2) * (m : ℝ) = ‖g‖ ^ 2 * Δ ^ 2 := by
        field_simp [hm_pos.ne']
      linarith
    exact (lt_of_mul_lt_mul_right hmul (sq_nonneg Δ)).le
  have htail := stdGaussian_norm_sq_upper_tail m (t := 100) (by norm_num)
  norm_num at htail
  exact (measureReal_mono hsub).trans htail

private lemma gaussianNoise_tail_10_le {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianNoiseMeasure m σ).real {w | 10 * σ < ‖w‖} ≤
      (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_law : gaussianNoiseMeasure m σ =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun g => (σ / Real.sqrt m) • g) := by
    rw [gaussianNoiseMeasure_def]
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one 0 (σ / Real.sqrt m)
    have hsq : (σ / Real.sqrt m) ^ 2 = σ ^ 2 / (m : ℝ) := by
      rw [div_pow, Real.sq_sqrt hm_pos.le]
    simpa only [smul_zero, zero_add, hsq, multivariateGaussian_zero_one] using hmap.symm
  have hs : MeasurableSet {w : EuclideanSpace ℝ (Fin m) | 10 * σ < ‖w‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [h_law, Measure.real, Measure.map_apply (measurable_const_smul _) hs, ← Measure.real]
  have hsub : (fun g : EuclideanSpace ℝ (Fin m) => (σ / Real.sqrt m) • g) ⁻¹'
      {w | 10 * σ < ‖w‖} ⊆ {g : EuclideanSpace ℝ (Fin m) | 100 * (m : ℝ) ≤ ‖g‖ ^ 2} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul,
      Real.norm_of_nonneg (div_nonneg hσ.le (Real.sqrt_nonneg _))] at hg ⊢
    have hsq : (10 * σ) ^ 2 < ((σ / Real.sqrt m) * ‖g‖) ^ 2 := sq_lt_sq' (by linarith) hg
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hm_pos.le] at hsq
    have hmul : 100 * (m : ℝ) * σ ^ 2 < ‖g‖ ^ 2 * σ ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right hsq hm_pos
      have hrew1 : (10 * σ) ^ 2 * (m : ℝ) = 100 * (m : ℝ) * σ ^ 2 := by ring
      have hrew2 : (σ ^ 2 / (m : ℝ) * ‖g‖ ^ 2) * (m : ℝ) = ‖g‖ ^ 2 * σ ^ 2 := by
        field_simp [hm_pos.ne']
      linarith
    exact (lt_of_mul_lt_mul_right hmul (sq_nonneg σ)).le
  have htail := stdGaussian_norm_sq_upper_tail m (t := 100) (by norm_num)
  norm_num at htail
  exact (measureReal_mono hsub).trans htail

/-- Volume-packing upper bound on the expected posterior success probability over
`uniformBasisMeasure ι Δ`: for any Markov recovery kernel `K` and `Δ ≥ 2 r + 1` (`r > 0`),
`E_{A, w}[1 - posteriorFailureProbAt (uniformBasisMeasure ι Δ) K A w r]` is at most
`2 * (100 * exp(-99))^(m/2) + P_max * volume.real (closedBall 0 (10 * (Δ + σ))) / K`. -/
lemma expected_success_uniformBasisMeasure_le {m n K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    {σ Δ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hΔ : 2 * r + 1 ≤ Δ)
    (ι : Fin K ↪ Fin n)
    (K_post : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel K_post] :
    let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
    let P_max : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    let R : ℝ := 10 * (Δ + σ)
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        (1 - posteriorFailureProbAt (uniformBasisMeasure ι Δ) K_post p.1 p.2 r)
        ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) ≤
      2 * (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) +
        P_max * (volume : Measure (EuclideanSpace ℝ (Fin m))).real (Metric.closedBall 0 R) / K := by
  intro S P_max R
  let μA := gaussianMatrixMeasure m n
  let μW := gaussianNoiseMeasure m σ
  let μAW := μA.prod μW
  have : IsProbabilityMeasure (uniformBasisMeasure ι Δ) :=
    isProbabilityMeasure_uniformBasisMeasure hK ι Δ
  have hΔ_pos : 0 < Δ := by linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let x : Fin K → EuclideanSpace ℝ (Fin n) := fun i => basisVec (ι i) Δ
  have hx_norm : ∀ i, ‖x i‖ = Δ := fun i => norm_basisVec (ι i) hΔ_pos.le
  have hB_disj : Pairwise fun i j => Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hdist : Δ ≤ dist (x i) (x j) := basisVec_le_dist (ι.injective.ne hij)
    have htri : dist (x i) (x j) ≤ dist (x i) z + dist z (x j) := dist_triangle _ _ _
    rw [dist_comm (x i) z] at htri
    linarith [Metric.mem_ball.mp hzi, Metric.mem_ball.mp hzj]
  have h_succ_eq : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin m)),
      1 - posteriorFailureProbAt (uniformBasisMeasure ι Δ) K_post A w r =
        (1 / (K : ℝ)) * ∑ i : Fin K,
          (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real (Metric.ball (x i) r) := by
    intro A w
    have hm_f : Measurable (fun z : EuclideanSpace ℝ (Fin n) =>
        (K_post (A, Matrix.toEuclideanLin A z + w)).real {xHat | r ≤ ‖z - xHat‖}) := by
      have hmap : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
          ((A, Matrix.toEuclideanLin A z + w), z)) :=
        (continuous_const.prodMk
          ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.add
            continuous_const)).prodMk continuous_id
      exact (measurable_kernel_tail_eval K_post r).comp hmap.measurable
    have hint_all : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
          (K_post (A, Matrix.toEuclideanLin A z + w)).real {xHat | r ≤ ‖z - xHat‖})
          (ENNReal.ofReal (1 / (K : ℝ)) • Measure.dirac (x i)) := by
      intro i _
      have : IsFiniteMeasure (ENNReal.ofReal (1 / (K : ℝ)) • Measure.dirac (x i)) :=
        isFiniteMeasure_ofReal_smul _ _
      exact Integrable.of_bound hm_f.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have h_comp : ∀ i : Fin K,
        1 - (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real {xHat | r ≤ ‖x i - xHat‖} =
          (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real (Metric.ball (x i) r) := by
      intro i
      have heq_compl : {xHat : EuclideanSpace ℝ (Fin n) | r ≤ ‖x i - xHat‖}ᶜ =
          Metric.ball (x i) r := by
        ext z
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Metric.mem_ball, dist_eq_norm,
          norm_sub_rev z (x i)]
      have hm_ball : MeasurableSet (Metric.ball (x i) r) := measurableSet_ball
      have hadd := measureReal_add_measureReal_compl
        (μ := K_post (A, Matrix.toEuclideanLin A (x i) + w))
        (measurableSet_ball (x := x i) (ε := r))
      have hcompl2 : (Metric.ball (x i) r)ᶜ =
          {xHat : EuclideanSpace ℝ (Fin n) | r ≤ ‖x i - xHat‖} := by
        ext z
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev z (x i),
          Set.mem_ofPred_eq, not_lt]
      rw [hcompl2, probReal_univ] at hadd
      linarith
    rw [posteriorFailureProbAt_def, uniformBasisMeasure, integral_finsetSum_measure hint_all]
    simp_rw [integral_smul_measure, integral_dirac _ (x _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (K : ℝ)), smul_eq_mul, ← Finset.mul_sum]
    have hsum1 : (1 : ℝ) = (1 / (K : ℝ)) * ∑ _i : Fin K, (1 : ℝ) := by
      simp [Finset.card_univ, Fintype.card_fin]
      field_simp [hK_pos.ne']
    nth_rw 1 [hsum1]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => h_comp i
  have h_atom_meas : ∀ i : Fin K, Measurable (fun p : Matrix (Fin m) (Fin n) ℝ ×
      EuclideanSpace ℝ (Fin m) =>
      (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real (Metric.ball (x i) r)) := by
    intro i
    let S_i : Set (((Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n))) :=
      Set.univ ×ˢ Metric.ball (x i) r
    let K' : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin n)) := K_post
    have hmeas_ball_eval : Measurable
        (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
          (K' q).real (Metric.ball (x i) r)) :=
      (K'.measurable_coe measurableSet_ball).ennreal_toReal
    have hmap : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)) :=
      continuous_fst.prodMk
        (((continuous_toEuclideanLin_uncurry m n).comp
          (continuous_fst.prodMk continuous_const)).add continuous_snd)
    exact hmeas_ball_eval.comp hmap.measurable
  have h_atom_int : ∀ i : Fin K, Integrable (fun p : Matrix (Fin m) (Fin n) ℝ ×
      EuclideanSpace ℝ (Fin m) =>
      (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real (Metric.ball (x i) r)) μAW :=
    fun i => Integrable.of_bound (h_atom_meas i).aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_split_sum :
      ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          (1 - posteriorFailureProbAt (uniformBasisMeasure ι Δ) K_post p.1 p.2 r) ∂μAW =
        (1 / (K : ℝ)) * ∑ i : Fin K, ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real
            (Metric.ball (x i) r) ∂μAW := by
    simp_rw [h_succ_eq]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => h_atom_int i]
  let B_A : Fin K → Set (Matrix (Fin m) (Fin n) ℝ) := fun i =>
    {A | 10 * Δ < ‖Matrix.toEuclideanLin A (x i)‖}
  let B_W : Set (EuclideanSpace ℝ (Fin m)) := {w | 10 * σ < ‖w‖}
  have hBA_meas : ∀ i, MeasurableSet (B_A i) := fun i =>
    measurableSet_lt measurable_const (measurable_toEuclideanLin_apply (x i)).norm
  have hBW_meas : MeasurableSet B_W :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  let C_R : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 R
  have hCR_meas : MeasurableSet C_R := measurableSet_closedBall
  have hCR_fin : (volume : Measure (EuclideanSpace ℝ (Fin m))) C_R < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).measure_lt_top
  let goodTerm : Fin K → Matrix (Fin m) (Fin n) ℝ → ℝ := fun i A =>
    ∫ w, C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin A (x i) + w) *
      (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real (Metric.ball (x i) r) ∂μW
  have h_good_atom : ∀ (i : Fin K) (A : Matrix (Fin m) (Fin n) ℝ),
      goodTerm i A ≤ P_max * ∫ y in C_R, (K_post (A, y)).real (Metric.ball (x i) r) ∂volume := by
    intro i A
    let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun y =>
      C_R.indicator (fun _ => (1 : ℝ)) y * (K_post (A, y)).real (Metric.ball (x i) r)
    have hK_meas_y : Measurable (fun y : EuclideanSpace ℝ (Fin m) =>
        (K_post (A, y)).real (Metric.ball (x i) r)) := by
      let KA : Kernel (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) :=
        K_post.comap (Prod.mk A) measurable_prodMk_left
      exact (KA.measurable_coe measurableSet_ball).ennreal_toReal
    have hφ_meas : Measurable φ :=
      ((measurable_const.indicator hCR_meas).mul hK_meas_y)
    have hmap_law : gaussianMeasKernel A σ (x i) =
        μW.map (fun w => w + Matrix.toEuclideanLin A (x i)) := by
      have hmap := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin m))
        (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ σ ^ 2 / m))
        (1 : Matrix (Fin m) (Fin m) ℝ) (Matrix.toEuclideanLin A (x i))
      have h1 : ∀ u : EuclideanSpace ℝ (Fin m),
          Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) u = u := fun u => by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      simp only [h1, one_mul, Matrix.transpose_one, mul_one, zero_add] at hmap
      rw [gaussianMeasKernel_apply, show μW = gaussianNoiseMeasure m σ from rfl,
        gaussianNoiseMeasure_def]
      exact hmap.symm
    have hcomm : (fun w => C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin A (x i) + w) *
          (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real (Metric.ball (x i) r)) =
        fun w => φ (w + Matrix.toEuclideanLin A (x i)) := by
      ext w; dsimp only [φ]; rw [add_comm]
    have h_eq_vol : goodTerm i A =
        ∫ y, φ y * TauCeti.Probability.multivariateGaussianPDFReal
          (Matrix.toEuclideanLin A (x i)) S y ∂volume := by
      dsimp only [goodTerm]
      rw [hcomm, ← integral_map (by fun_prop) hφ_meas.aestronglyMeasurable, ← hmap_law,
        gaussianMeasKernel_eq_withDensity hm hσ A (x i),
        integral_withDensity_eq_integral_toReal_smul
          (TauCeti.Probability.measurable_multivariateGaussianPDF
            (Matrix.toEuclideanLin A (x i)) S)
          (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
    have hint_L : Integrable (fun y => φ y *
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A (x i)) S y)
        volume := by
      refine (integrable_scalar_gaussianPDF hm hσ A (x i)).mono
        (hφ_meas.mul (by fun_prop : Measurable fun y =>
          TauCeti.Probability.multivariateGaussianPDFReal
            (Matrix.toEuclideanLin A (x i)) S y)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have hφ_nn : 0 ≤ φ y := by
        dsimp only [φ]
        by_cases hy : y ∈ C_R
        · simp [hy, measureReal_nonneg]
        · simp [hy]
      have hφ_le1 : φ y ≤ 1 := by
        dsimp only [φ]
        by_cases hy : y ∈ C_R
        · simp [hy, measureReal_le_one]
        · simp [hy]
      rw [norm_mul, Real.norm_of_nonneg hφ_nn,
        Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
      exact mul_le_of_le_one_left (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
        hφ_le1
    have hint_K_on : IntegrableOn (fun y => (K_post (A, y)).real (Metric.ball (x i) r)) C_R
        volume := by
      refine IntegrableOn.of_bound hCR_fin hK_meas_y.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hint_R : Integrable (fun y => P_max * C_R.indicator (fun y =>
        (K_post (A, y)).real (Metric.ball (x i) r)) y) volume :=
      (hint_K_on.integrable_indicator hCR_meas).const_mul P_max
    rw [h_eq_vol, ← integral_indicator hCR_meas, ← integral_const_mul]
    refine integral_mono hint_L hint_R fun y => ?_
    by_cases hy : y ∈ C_R
    · simp only [φ, Set.indicator_of_mem hy, one_mul]
      rw [mul_comm P_max]
      exact mul_le_mul_of_nonneg_left (multivariateGaussianPDFReal_scalar_le hm hσ _ _)
        measureReal_nonneg
    · simp only [φ, Set.indicator_of_notMem hy, zero_mul, mul_zero, le_refl]
  have h_sum_good : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      ∑ i : Fin K, goodTerm i A ≤
        P_max * (volume : Measure (EuclideanSpace ℝ (Fin m))).real C_R := by
    intro A
    have hK_int : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        IntegrableOn (fun y => (K_post (A, y)).real (Metric.ball (x i) r)) C_R volume := by
      intro i _
      let KA : Kernel (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) :=
        K_post.comap (Prod.mk A) measurable_prodMk_left
      have hm_i : Measurable (fun y => (K_post (A, y)).real (Metric.ball (x i) r)) :=
        (KA.measurable_coe measurableSet_ball).ennreal_toReal
      exact IntegrableOn.of_bound hCR_fin hm_i.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have h1 : ∑ i : Fin K, goodTerm i A ≤
        P_max * ∑ i : Fin K, ∫ y in C_R, (K_post (A, y)).real (Metric.ball (x i) r) ∂volume := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => h_good_atom i A
    have h2 : ∑ i : Fin K, ∫ y in C_R, (K_post (A, y)).real (Metric.ball (x i) r) ∂volume =
        ∫ y in C_R, ∑ i : Fin K, (K_post (A, y)).real (Metric.ball (x i) r) ∂volume :=
      (integral_finsetSum _ hK_int).symm
    have h3 : ∫ y in C_R, ∑ i : Fin K, (K_post (A, y)).real (Metric.ball (x i) r) ∂volume ≤
        ∫ _y in C_R, (1 : ℝ) ∂volume := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ =>
        measureReal_nonneg) (integrableOn_const hCR_fin.ne) (ae_of_all _ fun y => ?_)
      have hsum_eq : ∑ i : Fin K, (K_post (A, y)).real (Metric.ball (x i) r) =
          (K_post (A, y)).real (⋃ i : Fin K, Metric.ball (x i) r) := by
        rw [Measure.real]
        have hbi : (K_post (A, y)) (⋃ i : Fin K, Metric.ball (x i) r) =
            ∑ i : Fin K, (K_post (A, y)) (Metric.ball (x i) r) := by
          have h1' : (⋃ i : Fin K, Metric.ball (x i) r) =
              ⋃ i ∈ (Finset.univ : Finset (Fin K)), Metric.ball (x i) r := by simp
          rw [h1', measure_biUnion_finset (fun i _ j _ hij => hB_disj hij)
            (fun _ _ => measurableSet_ball)]
        rw [hbi, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        rfl
      dsimp only
      rw [hsum_eq]
      exact measureReal_le_one
    have hP_nn : 0 ≤ P_max := by
      have hdet : 0 < S.det := (scalar_cov_posDef hm (by positivity)).det_pos
      dsimp only [P_max]; positivity
    have hvol_eq : ∫ _y in C_R, (1 : ℝ) ∂volume =
        (volume : Measure (EuclideanSpace ℝ (Fin m))).real C_R := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_le (h3.trans_eq hvol_eq)) hP_nn)
  have h_good_meas : ∀ i : Fin K, Measurable (goodTerm i) := by
    intro i
    have hm_joint : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin p.1 (x i) + p.2) *
          (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real (Metric.ball (x i) r)) := by
      have hmap : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
          Matrix.toEuclideanLin p.1 (x i) + p.2) :=
        ((continuous_toEuclideanLin_uncurry m n).comp
          (continuous_fst.prodMk continuous_const)).add continuous_snd
      exact ((measurable_const.indicator hCR_meas).comp hmap.measurable).mul (h_atom_meas i)
    exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
  have h_good_int : ∀ i : Fin K, Integrable (goodTerm i) μA := fun i =>
    Integrable.of_bound (h_good_meas i).aestronglyMeasurable 1 (ae_of_all _ fun A => by
      have hnn : 0 ≤ goodTerm i A := integral_nonneg fun w => by
        by_cases hw : Matrix.toEuclideanLin A (x i) + w ∈ C_R
        · simp [hw, measureReal_nonneg]
        · simp [hw]
      have hle1 : goodTerm i A ≤ ∫ _w, (1 : ℝ) ∂μW := by
        refine integral_mono_of_nonneg (ae_of_all _ fun w => by
          by_cases hw : Matrix.toEuclideanLin A (x i) + w ∈ C_R
          · simp [hw, measureReal_nonneg]
          · simp [hw]) (integrable_const 1) (ae_of_all _ fun w => ?_)
        by_cases hw : Matrix.toEuclideanLin A (x i) + w ∈ C_R
        · simp [hw, measureReal_le_one]
        · simp [hw]
      rw [Real.norm_of_nonneg hnn]
      simpa [μW, probReal_univ] using hle1)
  have h_atom_bound : ∀ i : Fin K,
      ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real (Metric.ball (x i) r) ∂μAW ≤
        2 * (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) + ∫ A, goodTerm i A ∂μA := by
    intro i
    have hpt : ∀ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real (Metric.ball (x i) r) ≤
          (B_A i).indicator (fun _ => (1 : ℝ)) p.1 + B_W.indicator (fun _ => (1 : ℝ)) p.2 +
            C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin p.1 (x i) + p.2) *
              (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real
                (Metric.ball (x i) r) := by
      intro ⟨A, w⟩
      by_cases hA : A ∈ B_A i
      · have h1 : (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real
            (Metric.ball (x i) r) ≤ 1 := measureReal_le_one
        have h2 : 0 ≤ B_W.indicator (fun _ => (1 : ℝ)) w := by
          by_cases hw : w ∈ B_W <;> simp [hw]
        have h3 : 0 ≤ C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin A (x i) + w) *
            (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real (Metric.ball (x i) r) := by
          by_cases hc : Matrix.toEuclideanLin A (x i) + w ∈ C_R
          · simp [hc, measureReal_nonneg]
          · simp [hc]
        simp only [Set.indicator_of_mem hA]
        linarith
      · by_cases hw : w ∈ B_W
        · have h1 : (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real
              (Metric.ball (x i) r) ≤ 1 := measureReal_le_one
          have h2 : 0 ≤ (B_A i).indicator (fun _ => (1 : ℝ)) A := by
            by_cases hA' : A ∈ B_A i <;> simp [hA']
          have h3 : 0 ≤ C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin A (x i) + w) *
              (K_post (A, Matrix.toEuclideanLin A (x i) + w)).real (Metric.ball (x i) r) := by
            by_cases hc : Matrix.toEuclideanLin A (x i) + w ∈ C_R
            · simp [hc, measureReal_nonneg]
            · simp [hc]
          simp only [Set.indicator_of_mem hw]
          linarith
        · have hA_le : ‖Matrix.toEuclideanLin A (x i)‖ ≤ 10 * Δ := not_lt.mp hA
          have hw_le : ‖w‖ ≤ 10 * σ := not_lt.mp hw
          have hCR_mem : Matrix.toEuclideanLin A (x i) + w ∈ C_R := by
            change dist (Matrix.toEuclideanLin A (x i) + w) 0 ≤ R
            rw [dist_zero_right]
            exact (norm_add_le _ _).trans (by dsimp only [R]; linarith)
          simp only [Set.indicator_of_notMem hA, Set.indicator_of_notMem hw,
            Set.indicator_of_mem hCR_mem, zero_add, one_mul, le_refl]
    have hint1 : Integrable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        (B_A i).indicator (fun _ => (1 : ℝ)) p.1) μAW :=
      ((integrable_const (1 : ℝ)).indicator (hBA_meas i)).comp_measurable measurable_fst
    have hint2 : Integrable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        B_W.indicator (fun _ => (1 : ℝ)) p.2) μAW :=
      ((integrable_const (1 : ℝ)).indicator hBW_meas).comp_measurable measurable_snd
    have hint3 : Integrable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin p.1 (x i) + p.2) *
          (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real
            (Metric.ball (x i) r)) μAW := by
      have hm3 : Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
          C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin p.1 (x i) + p.2) *
            (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real
              (Metric.ball (x i) r)) := by
        have hmap : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
            Matrix.toEuclideanLin p.1 (x i) + p.2) :=
          ((continuous_toEuclideanLin_uncurry m n).comp
            (continuous_fst.prodMk continuous_const)).add continuous_snd
        exact ((measurable_const.indicator hCR_meas).comp hmap.measurable).mul (h_atom_meas i)
      refine Integrable.of_bound hm3.aestronglyMeasurable 1 (ae_of_all _ fun ⟨A, w⟩ => ?_)
      by_cases hc : Matrix.toEuclideanLin A (x i) + w ∈ C_R
      · simp [hc, Real.norm_of_nonneg measureReal_nonneg, measureReal_le_one]
      · simp [hc]
    have hint12 : Integrable (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        (B_A i).indicator (fun _ => (1 : ℝ)) p.1 + B_W.indicator (fun _ => (1 : ℝ)) p.2) μAW :=
      hint1.add hint2
    have h_mono :
        ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
            (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real (Metric.ball (x i) r) ∂μAW ≤
          ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
            (B_A i).indicator (fun _ => (1 : ℝ)) p.1 + B_W.indicator (fun _ => (1 : ℝ)) p.2 +
              C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin p.1 (x i) + p.2) *
                (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real
                  (Metric.ball (x i) r) ∂μAW :=
      integral_mono (h_atom_int i) (hint12.add hint3) hpt
    have heq1 : ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          (B_A i).indicator (fun _ => (1 : ℝ)) p.1 ∂μAW = μA.real (B_A i) := by
      have hf : (μA.prod μW).fst = μA := by rw [Measure.fst_prod]
      rw [← integral_map measurable_fst.aemeasurable
        ((measurable_const.indicator (hBA_meas i)).aestronglyMeasurable)]
      change ∫ A, (B_A i).indicator (fun _ => (1 : ℝ)) A ∂(μA.prod μW).fst = _
      rw [hf, integral_indicator (hBA_meas i), setIntegral_const, smul_eq_mul, mul_one]
    have heq2 : ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          B_W.indicator (fun _ => (1 : ℝ)) p.2 ∂μAW = μW.real B_W := by
      have hs : (μA.prod μW).snd = μW := by rw [Measure.snd_prod]
      rw [← integral_map measurable_snd.aemeasurable
        ((measurable_const.indicator hBW_meas).aestronglyMeasurable)]
      change ∫ w, B_W.indicator (fun _ => (1 : ℝ)) w ∂(μA.prod μW).snd = _
      rw [hs, integral_indicator hBW_meas, setIntegral_const, smul_eq_mul, mul_one]
    have heq3 : ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin p.1 (x i) + p.2) *
            (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real
              (Metric.ball (x i) r) ∂μAW =
          ∫ A, goodTerm i A ∂μA := integral_prod _ hint3
    have heq12 : ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          (B_A i).indicator (fun _ => (1 : ℝ)) p.1 + B_W.indicator (fun _ => (1 : ℝ)) p.2 ∂μAW =
        μA.real (B_A i) + μW.real B_W := by
      rw [integral_add hint1 hint2, heq1, heq2]
    have heq_rhs : ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          (B_A i).indicator (fun _ => (1 : ℝ)) p.1 + B_W.indicator (fun _ => (1 : ℝ)) p.2 +
            C_R.indicator (fun _ => (1 : ℝ)) (Matrix.toEuclideanLin p.1 (x i) + p.2) *
              (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real
                (Metric.ball (x i) r) ∂μAW =
        μA.real (B_A i) + μW.real B_W + ∫ A, goodTerm i A ∂μA := by
      rw [integral_add hint12 hint3, heq12, heq3]
    rw [heq_rhs] at h_mono
    have htA := gaussianMatrix_mulVec_tail_10_le hm hΔ_pos (hx_norm i)
    have htW := gaussianNoise_tail_10_le hm hσ
    linarith
  calc
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        (1 - posteriorFailureProbAt (uniformBasisMeasure ι Δ) K_post p.1 p.2 r) ∂μAW
        = (1 / (K : ℝ)) * ∑ i : Fin K,
            ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
              (K_post (p.1, Matrix.toEuclideanLin p.1 (x i) + p.2)).real
                (Metric.ball (x i) r) ∂μAW := h_split_sum
    _ ≤ (1 / (K : ℝ)) * ∑ i : Fin K,
          (2 * (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) + ∫ A, goodTerm i A ∂μA) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h_atom_bound i)
          (by positivity)
    _ = 2 * (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) +
          (1 / (K : ℝ)) * ∫ A, ∑ i : Fin K, goodTerm i A ∂μA := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ hK_pos.ne', one_mul,
          ← integral_finsetSum _ fun i _ => h_good_int i]
    _ ≤ 2 * (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) +
          (1 / (K : ℝ)) * ∫ _A, P_max * (volume : Measure (EuclideanSpace ℝ (Fin m))).real C_R
            ∂μA :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (integral_mono (integrable_finsetSum _ fun i _ => h_good_int i)
            (integrable_const _) h_sum_good) (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ)))
    _ = 2 * (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) +
          P_max * (volume : Measure (EuclideanSpace ℝ (Fin m))).real C_R / K := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, one_div_mul_eq_div]

/-! ### Counterexamples to Literal Theorem 3.3 -/

/-- Counterexample 1 (`\label{thm: main}`, `Cov_{σ, δ}(ν)` hypothesis when `α ≥ 1 - δ`):
for any `m ≥ 1`, `σ > 0`, `ε ≥ 0`, radius `r > 0` (e.g. `c_rad * (ε + σ)`), and any
`(δ = 1 / 4, α = 3 / 4)`, there exists `N` and probability measures `μ, ν` on `ℝ^N` with
`(1/4, 3/4)-W_∞(μ, ν) = 0 ≤ ε` and `Cov_{σ, 1/4}(ν) ≤ 1` (hence `log Cov_{σ, 1/4}(ν) = 0`, so any
claimed measurement bound `M ≥ C_M (log(1/(1-α)) + min(log Cov_{σ, δ}(μ), log Cov_{σ, δ}(ν)))`
reduces to `M ≥ C_M log 4` independently of `N`), yet for *every* Markov reconstruction kernel
`K_post` (in particular posterior sampling w.r.t. `ν`),
`E_{A, w}[Pr[‖x^* - x̂‖ ≥ r]] > 61 / 64`, and when `m ≥ 16`,
`Pr_{A, w}[Pr[‖x^* - x̂‖ ≥ r] ≤ 1 / 4 + exp(-m / 16)] < 1 - exp(-m / 16)`. -/
theorem main_covNu_literal_counterexample {m : ℕ} (hm : 1 ≤ m) {σ ε r : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hr : 0 < r) :
    ∃ (N : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin N))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      deltaAlphaWassersteinInf (1 / 4) (3 / 4) μ ν ≤ ENNReal.ofReal ε ∧
      approxCoveringNumber σ (1 / 4) ν ≤ 1 ∧
      (∀ (K_post : Kernel (Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m))
          (EuclideanSpace ℝ (Fin N))) [IsMarkovKernel K_post],
        (61 / 64 : ℝ) <
          ∫ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
            posteriorFailureProbAt μ K_post p.1 p.2 r
            ∂((gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)) ∧
        (16 ≤ m →
          ((gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)).real
            {p | posteriorFailureProbAt μ K_post p.1 p.2 r ≤
              1 / 4 + Real.exp (-(m : ℝ) / 16)} <
            1 - Real.exp (-(m : ℝ) / 16))) := by
  let Δ : ℝ := 2 * r + 1
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  let P_max : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let V : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin m))).real
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (10 * (Δ + σ)))
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (64 * (P_max * V))
  let N : ℕ := max K 1
  have hN1 : 1 ≤ N := le_max_right K 1
  have hK1 : 1 ≤ N := hN1
  let ι : Fin N ↪ Fin N := Function.Embedding.refl (Fin N)
  let μ_unif := uniformBasisMeasure ι Δ
  have : IsProbabilityMeasure μ_unif := isProbabilityMeasure_uniformBasisMeasure hK1 ι Δ
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := μ_unif
  let ν : Measure (EuclideanSpace ℝ (Fin N)) :=
    ENNReal.ofReal (1 / 4 : ℝ) • μ_unif + ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac 0
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have hW : deltaAlphaWassersteinInf (1 / 4) (3 / 4) μ ν ≤ ENNReal.ofReal ε := by
    have hμ_dec : μ =
        ENNReal.ofReal (1 - 1 / 4 : ℝ) • μ_unif + ENNReal.ofReal (1 / 4 : ℝ) • μ_unif := by
      rw [← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num), sub_add_cancel,
        ENNReal.ofReal_one, one_smul]
    have hν_dec : ν = ENNReal.ofReal (1 - 3 / 4 : ℝ) • μ_unif +
        ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac 0 := by
      norm_num [ν]
    have hW0 : TauCeti.wassersteinEDist ⊤ μ_unif μ_unif ≤ ENNReal.ofReal ε := by
      rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable,
        ← ENNReal.ofReal_zero]
      exact ENNReal.ofReal_le_ofReal hε
    exact deltaAlphaWassersteinInf_le_of_decomp hμ_dec hν_dec hW0
  have hcov : approxCoveringNumber σ (1 / 4) ν ≤ 1 := by
    refine approxCoveringNumber_le_one_of_ball (0 : EuclideanSpace ℝ (Fin N)) ?_
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Metric.mem_closedBall_self hσ.le), mul_one]
    have hle : ENNReal.ofReal (1 - 1 / 4 : ℝ) ≤ ENNReal.ofReal (3 / 4 : ℝ) := by norm_num
    exact hle.trans le_add_self
  refine ⟨N, μ, ν, inferInstance, hν_prob, hW, hcov, fun K_post _ => ?_⟩
  have hpack := expected_success_uniformBasisMeasure_le hm hK1 hσ hr (le_refl Δ) ι K_post
  have htail : (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) < 1 / 64 := tail_100_lt_one_div_64 m hm
  have hvol_term : P_max * V / N < 1 / 64 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hK_le_N : (K : ℝ) ≤ N := by exact_mod_cast le_max_left K 1
    have hPV_nn : 0 ≤ P_max * V := mul_nonneg (by
      have hdet : 0 < S.det := (scalar_cov_posDef hm (by positivity)).det_pos
      dsimp only [P_max]; positivity) measureReal_nonneg
    have h64 : 64 * (P_max * V) < N := lt_of_lt_of_le hK_gt hK_le_N
    rw [div_lt_iff₀ hN_pos]
    linarith
  have hsucc_lt :
      ∫ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
          (1 - posteriorFailureProbAt μ K_post p.1 p.2 r)
          ∂((gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)) < 3 / 64 := by
    dsimp only [S, P_max, V] at hpack hvol_term
    linarith
  have hint_fail := integrable_posteriorFailureProbAt (m := m) (n := N) σ μ K_post r
  have hE_gt : (61 / 64 : ℝ) <
      ∫ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt μ K_post p.1 p.2 r
        ∂((gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)) := by
    rw [integral_sub (integrable_const 1) hint_fail, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hsucc_lt
    linarith
  refine ⟨hE_gt, fun hm16 => ?_⟩
  let μAW := (gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)
  let t : ℝ := Real.exp (-(m : ℝ) / 16)
  let Good := {p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) |
    posteriorFailureProbAt μ K_post p.1 p.2 r ≤ 1 / 4 + t}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le (measurable_posteriorFailureProbAt_uncurry μ K_post r) measurable_const
  by_contra hnot
  push Not at hnot
  have ht_le : t ≤ Real.exp (-1) := by
    dsimp only [t]
    refine Real.exp_le_exp.mpr ?_
    have : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    linarith
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; exact he_gt2
  have ht_lt_half : t < 1 / 2 := lt_of_le_of_lt ht_le hexp_neg1
  have h_bound_succ :
      (1 - (1 / 4 + t)) * μAW.real Good ≤
        ∫ p, (1 - posteriorFailureProbAt μ K_post p.1 p.2 r) ∂μAW := by
    have hsub : Good ⊆ {p | 1 - (1 / 4 + t) ≤ 1 - posteriorFailureProbAt μ K_post p.1 p.2 r} := by
      intro p hp
      change posteriorFailureProbAt μ K_post p.1 p.2 r ≤ 1 / 4 + t at hp
      change 1 - (1 / 4 + t) ≤ 1 - posteriorFailureProbAt μ K_post p.1 p.2 r
      linarith
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => by
        simp only [Pi.zero_apply, Pi.sub_apply]
        linarith [posteriorFailureProbAt_le_one μ K_post p.1 p.2 r])
      ((integrable_const 1).sub hint_fail) (1 - (1 / 4 + t))
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by linarith)).trans hmk
  change 1 - t ≤ μAW.real Good at hnot
  have hprod_ge : (1 - t) * (1 - (1 / 4 + t)) ≤ (1 - (1 / 4 + t)) * μAW.real Good := by
    nlinarith [show 0 ≤ 1 - (1 / 4 + t) by linarith]
  have h_quad : (1 / 8 : ℝ) < (1 - t) * (1 - (1 / 4 + t)) := by
    have ht_nn : 0 ≤ t := Real.exp_nonneg _
    nlinarith [show t ≤ 1 / 2 from ht_lt_half.le]
  linarith

/-- Counterexample 2 (`\label{thm: main}`, `δ + exp(-Ω(M))` bound under `Cov_{σ, δ}(μ)` when
`α = 0`): for `δ = 1 / 4`, `α = 0`, any `m ≥ 1`, `σ > 0`, `ε ≥ 0`, and `r > 0`, there exist `N` and
probability measures `μ, ν` on `ℝ^N` satisfying `(1/4, 0)-W_∞(μ, ν) = 0 ≤ ε` and
`Cov_{σ, 1/4}(μ) ≤ 2` (hence `log Cov_{σ, 1/4}(μ) ≤ log 2` independently of `N`), yet for the
Bayesian posterior kernel `gaussianPosteriorKernel hm hσ ν`,
`E_{A, w}[Pr[‖x^* - x̂‖ ≥ r]] > 125 / 256` (hence `> 61 / 128`), and when `m ≥ 64`,
`Pr_{A, w}[Pr[‖x^* - x̂‖ ≥ r] ≤ 1 / 4 + exp(-m / 16)] < 1 - exp(-m / 16)`. -/
theorem main_covMu_literal_counterexample {m : ℕ} (hm : 1 ≤ m) {σ ε r : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hr : 0 < r) :
    ∃ (N : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin N)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      deltaAlphaWassersteinInf (1 / 4) 0 μ ν ≤ ENNReal.ofReal ε ∧
      approxCoveringNumber σ (1 / 4) μ ≤ 2 ∧
      (125 / 256 : ℝ) <
        ∫ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
          posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 r
          ∂((gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)) ∧
      (64 ≤ m →
        ((gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)).real
          {p | posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 r ≤
            1 / 4 + Real.exp (-(m : ℝ) / 16)} <
          1 - Real.exp (-(m : ℝ) / 16)) := by
  let Δ : ℝ := 2 * r + 1
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  let P_max : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let V : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin m))).real
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (10 * (Δ + σ)))
  obtain ⟨K₀, hK_gt⟩ := exists_nat_gt (64 * (P_max * V))
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  let N : ℕ := K + 1
  let ι : Fin K ↪ Fin N := Fin.castSuccEmb
  let k_out : Fin N := Fin.last K
  let x_out : EuclideanSpace ℝ (Fin N) := basisVec k_out Δ
  let μ_unif := uniformBasisMeasure ι Δ
  have : IsProbabilityMeasure μ_unif := isProbabilityMeasure_uniformBasisMeasure hK1 ι Δ
  let μ' : Measure (EuclideanSpace ℝ (Fin N)) :=
    ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 3 : ℝ) • μ_unif
  have hμ'_prob : IsProbabilityMeasure μ' := by
    refine ⟨?_⟩
    simp only [μ', add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  let μ : Measure (EuclideanSpace ℝ (Fin N)) :=
    ENNReal.ofReal (3 / 4 : ℝ) • μ' + ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac x_out
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  let ν : Measure (EuclideanSpace ℝ (Fin N)) := μ'
  have hW : deltaAlphaWassersteinInf (1 / 4) 0 μ ν ≤ ENNReal.ofReal ε := by
    have hμ_dec : μ = ENNReal.ofReal (1 - 1 / 4 : ℝ) • μ' +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac x_out := by norm_num [μ]
    have hν_dec : ν = ENNReal.ofReal (1 - 0 : ℝ) • μ' + ENNReal.ofReal 0 • μ' := by
      simp [ν]
    have hW0 : TauCeti.wassersteinEDist ⊤ μ' μ' ≤ ENNReal.ofReal ε := by
      rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable,
        ← ENNReal.ofReal_zero]
      exact ENNReal.ofReal_le_ofReal hε
    exact deltaAlphaWassersteinInf_le_of_decomp hμ_dec hν_dec hW0
  have hcov : approxCoveringNumber σ (1 / 4) μ ≤ 2 := by
    let centers : Fin 2 → EuclideanSpace ℝ (Fin N) := ![0, x_out]
    refine approxCoveringNumber_le_of_exists centers ?_
    let U : Set (EuclideanSpace ℝ (Fin N)) := ⋃ i : Fin 2, Metric.closedBall (centers i) σ
    have h0U : (0 : EuclideanSpace ℝ (Fin N)) ∈ U :=
      Set.mem_iUnion.mpr ⟨0, Metric.mem_closedBall_self hσ.le⟩
    have hxU : x_out ∈ U := Set.mem_iUnion.mpr ⟨1, Metric.mem_closedBall_self hσ.le⟩
    have hμU_ge : ENNReal.ofReal (1 - 1 / 4 : ℝ) ≤ μ U := by
      have h1 : ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal (3 / 4 : ℝ) * μ' U := by
        have hμ'_ge : ENNReal.ofReal (2 / 3 : ℝ) ≤ μ' U := by
          have hd0 : (Measure.dirac (0 : EuclideanSpace ℝ (Fin N))) U = 1 :=
            Measure.dirac_apply_of_mem h0U
          simpa only [μ', add_apply, smul_apply, smul_eq_mul, hd0, mul_one] using
            (le_self_add (a := ENNReal.ofReal (2 / 3 : ℝ))
              (b := ENNReal.ofReal (1 / 3 : ℝ) * μ_unif U))
        calc
          ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (3 / 4 : ℝ) * ENNReal.ofReal (2 / 3 : ℝ) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
          _ ≤ ENNReal.ofReal (3 / 4 : ℝ) * μ' U := mul_le_mul' le_rfl hμ'_ge
      have h2 : ENNReal.ofReal (1 / 4 : ℝ) =
          ENNReal.ofReal (1 / 4 : ℝ) * (Measure.dirac x_out) U := by
        rw [Measure.dirac_apply_of_mem hxU, mul_one]
      have hsum : ENNReal.ofReal (1 - 1 / 4 : ℝ) =
          ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [hsum]
      calc
        ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ)
            ≤ ENNReal.ofReal (3 / 4 : ℝ) * μ' U +
                ENNReal.ofReal (1 / 4 : ℝ) * (Measure.dirac x_out) U := add_le_add h1 h2.le
        _ = μ U := by simp only [μ, add_apply, smul_apply, smul_eq_mul]
    exact hμU_ge
  let K_post := gaussianPosteriorKernel hm hσ ν
  have h_dirac_fail : ∀ (A : Matrix (Fin m) (Fin N) ℝ) (w : EuclideanSpace ℝ (Fin m)),
      posteriorFailureProbAt (Measure.dirac x_out) K_post A w r = 1 := by
    intro A w
    have hΔ_pos : 0 < Δ := by linarith
    have h0_not : (0 : EuclideanSpace ℝ (Fin N)) ∉ Metric.ball x_out r := by
      simp only [Metric.mem_ball, dist_zero_left, not_lt, x_out, norm_basisVec k_out hΔ_pos.le]
      linarith
    have hi_not : ∀ i : Fin K, basisVec (ι i) Δ ∉ Metric.ball x_out r := by
      intro i
      simp only [Metric.mem_ball, not_lt, x_out]
      have hne : ι i ≠ k_out := by
        dsimp only [ι, k_out]
        exact Fin.castSucc_ne_last i
      exact (by linarith : r < Δ).le.trans (basisVec_le_dist hne)
    have hν_ball0 : ν (Metric.ball x_out r) = 0 := by
      have h0 : (Measure.dirac (0 : EuclideanSpace ℝ (Fin N))) (Metric.ball x_out r) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_ball, Set.indicator_of_notMem h0_not]
      have hi : μ_unif (Metric.ball x_out r) = 0 := by
        rw [show μ_unif = uniformBasisMeasure ι Δ from rfl, uniformBasisMeasure,
          finsetSum_measure_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_ball,
          Set.indicator_of_notMem (hi_not i), mul_zero]
      simp [ν, μ', add_apply, smul_apply, smul_eq_mul, h0, hi]
    have h_post_ball0 :
        (K_post (A, Matrix.toEuclideanLin A x_out + w)) (Metric.ball x_out r) = 0 := by
      have h_ac : K_post (A, Matrix.toEuclideanLin A x_out + w) ≪ ν := by
        dsimp only [K_post]
        rw [gaussianPosteriorKernel_apply]
        exact withDensity_absolutelyContinuous _ _
      exact h_ac hν_ball0
    have h_compl_eq : {xHat : EuclideanSpace ℝ (Fin N) | r ≤ ‖x_out - xHat‖} =
        (Metric.ball x_out r)ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm,
        norm_sub_rev z x_out, not_lt]
    rw [posteriorFailureProbAt_def, integral_dirac _ x_out, h_compl_eq]
    have hadd := measureReal_add_measureReal_compl
      (μ := K_post (A, Matrix.toEuclideanLin A x_out + w))
      (measurableSet_ball (x := x_out) (ε := r))
    have hzero :
        (K_post (A, Matrix.toEuclideanLin A x_out + w)).real (Metric.ball x_out r) = 0 := by
      simp [Measure.real, h_post_ball0]
    rw [hzero, zero_add, probReal_univ] at hadd
    exact hadd
  have h_mu_eq : ∀ (A : Matrix (Fin m) (Fin N) ℝ) (w : EuclideanSpace ℝ (Fin m)),
      1 / 4 + (1 / 4 : ℝ) * posteriorFailureProbAt μ_unif K_post A w r ≤
        posteriorFailureProbAt μ K_post A w r := by
    intro A w
    have h1 : posteriorFailureProbAt μ K_post A w r =
        (3 / 4 : ℝ) * posteriorFailureProbAt μ' K_post A w r +
          (1 / 4 : ℝ) * posteriorFailureProbAt (Measure.dirac x_out) K_post A w r := by
      have h := posteriorFailureProbAt_add_smul μ μ' (Measure.dirac x_out) K_post A w r
        (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num [μ])
      norm_num at h
      exact h
    have h2 : posteriorFailureProbAt μ' K_post A w r =
        (2 / 3 : ℝ) * posteriorFailureProbAt (Measure.dirac 0) K_post A w r +
          (1 / 3 : ℝ) * posteriorFailureProbAt μ_unif K_post A w r := by
      have h := posteriorFailureProbAt_add_smul μ' (Measure.dirac 0) μ_unif K_post A w r
        (δ := 1 / 3) (by norm_num) (by norm_num) (by norm_num [μ'])
      norm_num at h
      exact h
    rw [h1, h2, h_dirac_fail A w]
    have h0_nn : 0 ≤ posteriorFailureProbAt (Measure.dirac 0) K_post A w r :=
      posteriorFailureProbAt_nonneg _ _ _ _ _
    linarith
  have hpack := expected_success_uniformBasisMeasure_le hm hK1 hσ hr (le_refl Δ) ι K_post
  have htail : (100 * Real.exp (-99)) ^ ((m : ℝ) / 2) < 1 / 64 := tail_100_lt_one_div_64 m hm
  have hvol_term : P_max * V / K < 1 / 64 := by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
    have hK0_le : (K₀ : ℝ) ≤ K := by exact_mod_cast le_max_left K₀ 1
    have h64 : 64 * (P_max * V) < K := lt_of_lt_of_le hK_gt hK0_le
    rw [div_lt_iff₀ hK_pos]
    linarith
  let μAW := (gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)
  have hsucc_lt :
      ∫ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
          (1 - posteriorFailureProbAt μ_unif K_post p.1 p.2 r) ∂μAW < 3 / 64 := by
    dsimp only [S, P_max, V] at hpack hvol_term
    linarith
  have hint_unif := integrable_posteriorFailureProbAt (m := m) (n := N) σ μ_unif K_post r
  have hint_μ := integrable_posteriorFailureProbAt (m := m) (n := N) σ μ K_post r
  have h_unif_gt : (61 / 64 : ℝ) <
      ∫ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt μ_unif K_post p.1 p.2 r ∂μAW := by
    rw [integral_sub (integrable_const 1) hint_unif, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hsucc_lt
    linarith
  have h_mu_E_gt : (125 / 256 : ℝ) <
      ∫ p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt μ K_post p.1 p.2 r ∂μAW := by
    have h_mono : ∫ p, (1 / 4 + (1 / 4 : ℝ) * posteriorFailureProbAt μ_unif K_post p.1 p.2 r)
          ∂μAW ≤
        ∫ p, posteriorFailureProbAt μ K_post p.1 p.2 r ∂μAW :=
      integral_mono ((integrable_const _).add (hint_unif.const_mul _)) hint_μ
        (fun p => h_mu_eq p.1 p.2)
    rw [integral_add (integrable_const _) (hint_unif.const_mul _), integral_const,
      integral_const_mul, probReal_univ, smul_eq_mul, one_mul] at h_mono
    linarith
  refine ⟨N, μ, ν, hμ_prob, hμ'_prob, hW, hcov, h_mu_E_gt, fun hm64 => ?_⟩
  let t : ℝ := Real.exp (-(m : ℝ) / 16)
  let Good := {p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) |
    posteriorFailureProbAt μ K_post p.1 p.2 r ≤ 1 / 4 + t}
  by_contra hnot
  push Not at hnot
  have ht_lt : t < 1 / 16 := by
    have ht_le : t ≤ Real.exp (-4) := by
      dsimp only [t]
      refine Real.exp_le_exp.mpr ?_
      have : (64 : ℝ) ≤ m := by exact_mod_cast hm64
      linarith
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp4 : (16 : ℝ) < Real.exp 4 := by
      have h1 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he_gt2 zero_le_two (by norm_num)
      have h2 : (Real.exp 1) ^ (4 : ℕ) = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hexp_neg4 : Real.exp (-4) < 1 / 16 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
      norm_num; exact hexp4
    exact lt_of_le_of_lt ht_le hexp_neg4
  have hsub : Good ⊆ {p | 3 / 4 ≤ 1 - posteriorFailureProbAt μ_unif K_post p.1 p.2 r} := by
    intro p hp
    change posteriorFailureProbAt μ K_post p.1 p.2 r ≤ 1 / 4 + t at hp
    change 3 / 4 ≤ 1 - posteriorFailureProbAt μ_unif K_post p.1 p.2 r
    have hmu := h_mu_eq p.1 p.2
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => by
      simp only [Pi.zero_apply, Pi.sub_apply]
      linarith [posteriorFailureProbAt_le_one μ_unif K_post p.1 p.2 r])
    ((integrable_const 1).sub hint_unif) (3 / 4 : ℝ)
  have hGood_le : (3 / 4 : ℝ) * μAW.real Good < 3 / 64 :=
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)).trans hmk).trans_lt hsucc_lt
  change 1 - t ≤ μAW.real Good at hnot
  linarith

/-! ### Arbitrary-Constant Asymptotic Counterexamples and Non-Vacuity Witness -/

private lemma exists_nat_mul_exp_neg_le {C c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → C * Real.exp (-c * (m : ℝ)) ≤ η := by
  by_cases hC : C ≤ 0
  · refine ⟨0, fun m _ => ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_nonneg _)).trans hη.le
  · push Not at hC
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge (Real.log (C / η) / c)
    refine ⟨m₀, fun m hm => ?_⟩
    have hm_real : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    have hlog : Real.log (C / η) ≤ c * (m : ℝ) := by
      have h1 := (div_le_iff₀ hc).mp (hm₀.trans hm_real)
      linarith
    have hexp : Real.exp (-c * (m : ℝ)) ≤ η / C := by
      have harg : -c * (m : ℝ) ≤ Real.log (η / C) := by
        rw [← inv_div C η, Real.log_inv]
        linarith
      calc
        Real.exp (-c * (m : ℝ)) ≤ Real.exp (Real.log (η / C)) := Real.exp_le_exp.mpr harg
        _ = η / C := Real.exp_log (div_pos hη hC)
    calc
      C * Real.exp (-c * (m : ℝ)) ≤ C * (η / C) := mul_le_mul_of_nonneg_left hexp hC.le
      _ = η := mul_div_cancel₀ _ hC.ne'

/-- Asymptotic-constants corollary of `main_covNu_literal_counterexample` (`\label{thm: main}`):
for *any* sample-complexity multiplier `C_M`, radius constant `c_rad > 0`, and exponential tail
parameters `C₁, C₂` and `c₁, c₂ > 0`, there exist `(m, N)` and `(μ, ν)` satisfying
`(1/4, 3/4)-W_∞(μ, ν) ≤ ε`, `Cov_{σ, 1/4}(ν) ≤ 1`, and
`m ≥ C_M * (log (1 / (1 - 3/4)) + log 1)`, yet for every Markov reconstruction kernel `K_post`
the literal `(δ + C₂ exp(-c₂ m), 1 - C₁ exp(-c₁ m))` guarantee fails at radius
`c_rad * (ε + σ)`. -/
theorem main_covNu_literal_asymptotic_counterexample
    {C_M C₁ c₁ C₂ c₂ c_rad σ ε : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcr : 0 < c_rad) (hσ : 0 < σ) (hε : 0 ≤ ε) :
    ∃ (m N : ℕ) (_ : 1 ≤ m) (μ ν : Measure (EuclideanSpace ℝ (Fin N)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      deltaAlphaWassersteinInf (1 / 4) (3 / 4) μ ν ≤ ENNReal.ofReal ε ∧
      approxCoveringNumber σ (1 / 4) ν ≤ 1 ∧
      C_M * (Real.log (1 / (1 - (3 / 4 : ℝ))) + Real.log 1) ≤ (m : ℝ) ∧
      ∀ (K_post : Kernel (Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m))
          (EuclideanSpace ℝ (Fin N))) [IsMarkovKernel K_post],
        ((gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)).real
          {p | posteriorFailureProbAt μ K_post p.1 p.2 (c_rad * (ε + σ)) ≤
            1 / 4 + C₂ * Real.exp (-c₂ * (m : ℝ))} <
          1 - C₁ * Real.exp (-c₁ * (m : ℝ)) := by
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (C_M * Real.log (1 / (1 - (3 / 4 : ℝ))))
  obtain ⟨m₂, hm₂⟩ := exists_nat_mul_exp_neg_le (C := C₁) hc₁ (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨m₃, hm₃⟩ := exists_nat_mul_exp_neg_le (C := C₂) hc₂ (by norm_num : (0 : ℝ) < 1 / 4)
  let m : ℕ := max 1 (max m₁ (max m₂ m₃))
  have hm : 1 ≤ m := le_max_left _ _
  have hm_m₁ : m₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_m₂ : m₂ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hm_m₃ : m₃ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hlog_m : C_M * (Real.log (1 / (1 - (3 / 4 : ℝ))) + Real.log 1) ≤ (m : ℝ) := by
    rw [Real.log_one, add_zero]
    exact hm₁.trans (by exact_mod_cast hm_m₁)
  have ht₁ : C₁ * Real.exp (-c₁ * (m : ℝ)) ≤ 1 / 2 := hm₂ m hm_m₂
  have ht₂ : C₂ * Real.exp (-c₂ * (m : ℝ)) ≤ 1 / 4 := hm₃ m hm_m₃
  let r : ℝ := c_rad * (ε + σ)
  have hr : 0 < r := mul_pos hcr (by linarith)
  obtain ⟨N, μ, ν, hμ_prob, hν_prob, hW, hcov, hfail⟩ :=
    main_covNu_literal_counterexample hm hσ hε hr
  refine ⟨m, N, hm, μ, ν, hμ_prob, hν_prob, hW, hcov, hlog_m, fun K_post _ => ?_⟩
  have hE_gt := (hfail K_post).1
  let μAW := (gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)
  let Good := {p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) |
    posteriorFailureProbAt μ K_post p.1 p.2 r ≤ 1 / 4 + C₂ * Real.exp (-c₂ * (m : ℝ))}
  have hint_fail := integrable_posteriorFailureProbAt (m := m) (n := N) σ μ K_post r
  have hsucc_lt : ∫ p, (1 - posteriorFailureProbAt μ K_post p.1 p.2 r) ∂μAW < 3 / 64 := by
    rw [integral_sub (integrable_const 1) hint_fail, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    linarith
  have hsub : Good ⊆ {p | (1 / 2 : ℝ) ≤ 1 - posteriorFailureProbAt μ K_post p.1 p.2 r} := by
    intro p hp
    change posteriorFailureProbAt μ K_post p.1 p.2 r ≤ 1 / 4 + C₂ * Real.exp (-c₂ * (m : ℝ)) at hp
    change (1 / 2 : ℝ) ≤ 1 - posteriorFailureProbAt μ K_post p.1 p.2 r
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => by
      simp only [Pi.zero_apply, Pi.sub_apply]
      linarith [posteriorFailureProbAt_le_one μ K_post p.1 p.2 r])
    ((integrable_const 1).sub hint_fail) (1 / 2 : ℝ)
  have hGood_lt : (1 / 2 : ℝ) * μAW.real Good < 3 / 64 :=
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)).trans hmk).trans_lt hsucc_lt
  change μAW.real Good < 1 - C₁ * Real.exp (-c₁ * (m : ℝ))
  linarith

/-- Asymptotic-constants corollary of `main_covMu_literal_counterexample` (`\label{thm: main}`):
for *any* sample-complexity multiplier `C_M`, radius constant `c_rad > 0`, and exponential tail
parameters `C₁, C₂` and `c₁, c₂ > 0`, there exist `(m, N)` and `(μ, ν)` satisfying
`(1/4, 0)-W_∞(μ, ν) ≤ ε`, `Cov_{σ, 1/4}(μ) ≤ 2`, and `m ≥ C_M * (log (1 / (1 - 0)) + log 2)`,
yet for the Bayesian posterior kernel `gaussianPosteriorKernel hm hσ ν`, the literal
`(δ + C₂ exp(-c₂ m), 1 - C₁ exp(-c₁ m))` guarantee fails at radius `c_rad * (ε + σ)`. -/
theorem main_covMu_literal_asymptotic_counterexample
    {C_M C₁ c₁ C₂ c₂ c_rad σ ε : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcr : 0 < c_rad) (hσ : 0 < σ) (hε : 0 ≤ ε) :
    ∃ (m N : ℕ) (hm : 1 ≤ m) (μ ν : Measure (EuclideanSpace ℝ (Fin N)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      deltaAlphaWassersteinInf (1 / 4) 0 μ ν ≤ ENNReal.ofReal ε ∧
      approxCoveringNumber σ (1 / 4) μ ≤ 2 ∧
      C_M * (Real.log (1 / (1 - (0 : ℝ))) + Real.log 2) ≤ (m : ℝ) ∧
      ((gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)).real
        {p | posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          (c_rad * (ε + σ)) ≤ 1 / 4 + C₂ * Real.exp (-c₂ * (m : ℝ))} <
        1 - C₁ * Real.exp (-c₁ * (m : ℝ)) := by
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (C_M * Real.log 2)
  obtain ⟨m₂, hm₂⟩ := exists_nat_mul_exp_neg_le (C := C₁) hc₁ (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨m₃, hm₃⟩ := exists_nat_mul_exp_neg_le (C := C₂) hc₂ (by norm_num : (0 : ℝ) < 1 / 8)
  let m : ℕ := max 1 (max m₁ (max m₂ m₃))
  have hm : 1 ≤ m := le_max_left _ _
  have hm_m₁ : m₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_m₂ : m₂ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hm_m₃ : m₃ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hlog_m : C_M * (Real.log (1 / (1 - (0 : ℝ))) + Real.log 2) ≤ (m : ℝ) := by
    rw [sub_zero, div_one, Real.log_one, zero_add]
    exact hm₁.trans (by exact_mod_cast hm_m₁)
  have ht₁ : C₁ * Real.exp (-c₁ * (m : ℝ)) ≤ 1 / 8 := hm₂ m hm_m₂
  have ht₂ : C₂ * Real.exp (-c₂ * (m : ℝ)) ≤ 1 / 8 := hm₃ m hm_m₃
  let r : ℝ := c_rad * (ε + σ)
  have hr : 0 < r := mul_pos hcr (by linarith)
  obtain ⟨N, μ, ν, hμ_prob, hν_prob, hW, hcov, hE_gt, _⟩ :=
    main_covMu_literal_counterexample hm hσ hε hr
  refine ⟨m, N, hm, μ, ν, hμ_prob, hν_prob, hW, hcov, hlog_m, ?_⟩
  let μAW := (gaussianMatrixMeasure m N).prod (gaussianNoiseMeasure m σ)
  let K_post := gaussianPosteriorKernel hm hσ ν
  let Good := {p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m) |
    posteriorFailureProbAt μ K_post p.1 p.2 r ≤ 1 / 4 + C₂ * Real.exp (-c₂ * (m : ℝ))}
  have hint_fail := integrable_posteriorFailureProbAt (m := m) (n := N) σ μ K_post r
  have hsucc_lt : ∫ p, (1 - posteriorFailureProbAt μ K_post p.1 p.2 r) ∂μAW < 131 / 256 := by
    rw [integral_sub (integrable_const 1) hint_fail, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    linarith
  have hsub : Good ⊆ {p | (5 / 8 : ℝ) ≤ 1 - posteriorFailureProbAt μ K_post p.1 p.2 r} := by
    intro p hp
    change posteriorFailureProbAt μ K_post p.1 p.2 r ≤ 1 / 4 + C₂ * Real.exp (-c₂ * (m : ℝ)) at hp
    change (5 / 8 : ℝ) ≤ 1 - posteriorFailureProbAt μ K_post p.1 p.2 r
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => by
      simp only [Pi.zero_apply, Pi.sub_apply]
      linarith [posteriorFailureProbAt_le_one μ K_post p.1 p.2 r])
    ((integrable_const 1).sub hint_fail) (5 / 8 : ℝ)
  have hGood_lt : (5 / 8 : ℝ) * μAW.real Good < 131 / 256 :=
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)).trans hmk).trans_lt hsucc_lt
  change μAW.real Good < 1 - C₁ * Real.exp (-c₁ * (m : ℝ))
  linarith

/-- Intended-domain non-vacuity check for `main_theorem_repaired`: on `ℝ^2` with `m = 64`,
`δ = 1 / 4`, `δ' = 1 / 4`, `α = 1 / 2`, `σ = 1`, `ε = 1 / 2`, `κ = 1 / 2`, `k = 2`, there exist
distinct non-degenerate three-atom probability distributions `μ, ν` satisfying every hypothesis of
`main_theorem_repaired` and yielding its nontrivial failure bound. -/
theorem main_theorem_repaired_nonvacuous :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      let c_rep : ℝ := 2 * (8 * Real.exp (3 + 8 * ((1 / 2 : ℝ) + 1) * ((1 / 2 : ℝ) + 3)) + 2)
      deltaAlphaWassersteinInf (1 / 4) (1 / 2) μ ν ≤ ENNReal.ofReal (1 / 2) ∧
      approxCoveringNumber 1 (1 / 4) μ ≤ 2 ∧
      1 - Real.exp (-(64 : ℝ) / 16) ≤
        ((gaussianMatrixMeasure 64 2).prod (gaussianNoiseMeasure 64 1)).real
          {p | posteriorFailureProbAt μ
              (gaussianPosteriorKernel (m := 64) (n := 2) (by norm_num) one_pos ν) p.1 p.2
              (c_rep * (1 / 2 + 1)) ≤ 1 / 4 + 1 / 4 + Real.exp (-(64 : ℝ) / 16)} := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := basisVec (0 : Fin 2) 2
  let x₁ : EuclideanSpace ℝ (Fin 2) := basisVec (1 : Fin 2) 2
  let μ' : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₀ +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₁
  have hμ'_prob : IsProbabilityMeasure μ' := by
    refine ⟨?_⟩
    simp only [μ', add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (3 / 4 : ℝ) • μ' +
      ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (1 / 2 : ℝ) • μ' +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hW : deltaAlphaWassersteinInf (1 / 4) (1 / 2) μ ν ≤ ENNReal.ofReal (1 / 2) := by
    have hμ_dec : μ = ENNReal.ofReal (1 - 1 / 4 : ℝ) • μ' +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) := by
      norm_num [μ]
    have hν_dec : ν = ENNReal.ofReal (1 - 1 / 2 : ℝ) • μ' +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) := by
      norm_num [ν]
    have hW0 : TauCeti.wassersteinEDist ⊤ μ' μ' ≤ ENNReal.ofReal (1 / 2) := by
      rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable,
        ← ENNReal.ofReal_zero]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact deltaAlphaWassersteinInf_le_of_decomp hμ_dec hν_dec hW0
  have hcov : approxCoveringNumber 1 (1 / 4) μ ≤ 2 := by
    let centers : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
    refine approxCoveringNumber_le_of_exists centers ?_
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i : Fin 2, Metric.closedBall (centers i) 1
    have hx₀ : x₀ ∈ U := Set.mem_iUnion.mpr ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hx₁ : x₁ ∈ U := Set.mem_iUnion.mpr ⟨1, Metric.mem_closedBall_self zero_le_one⟩
    have hμ'_eq : μ' U = 1 := by
      simp only [μ', add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem hx₀, Measure.dirac_apply_of_mem hx₁, mul_one,
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    change ENNReal.ofReal (1 - 1 / 4 : ℝ) ≤ μ U
    have hμ_ge : ENNReal.ofReal (3 / 4 : ℝ) ≤ μ U := by
      simp only [μ, add_apply, smul_apply, smul_eq_mul, hμ'_eq, mul_one]
      exact le_self_add
    exact (by norm_num : ENNReal.ofReal (1 - 1 / 4 : ℝ) ≤ ENNReal.ofReal (3 / 4 : ℝ)).trans hμ_ge
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa [Real.log_exp] using Real.log_le_log zero_lt_two h2_le_e
  have hlog32 : Real.log ((1 - 1 / 4 : ℝ) / (1 - 1 / 4 - 1 / 4)) ≤ 1 := by
    have heq : (1 - 1 / 4 : ℝ) / (1 - 1 / 4 - 1 / 4) = 3 / 2 := by norm_num
    rw [heq]
    exact (Real.log_le_log (by norm_num) (by norm_num)).trans hlog2
  have hm_meas : 16 * (1 + Real.log (1 / (1 - (1 / 2 : ℝ))) +
      Real.log ((1 - 1 / 4 : ℝ) / (1 - 1 / 4 - 1 / 4)) + Real.log ((2 : ℕ) : ℝ)) ≤ (64 : ℝ) := by
    norm_num [show (1 / (1 - (1 / 2 : ℝ))) = 2 by norm_num] at *
    linarith
  exact ⟨μ, ν, hμ_prob, hν_prob, hW, hcov, main_theorem_repaired (m := 64) (n := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    μ ν hW (min_le_of_left_le hcov) hm_meas⟩

end Papers.arxiv_2108_01368
