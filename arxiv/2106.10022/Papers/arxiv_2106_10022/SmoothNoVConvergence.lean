module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10022.SequenceBounds
public import Papers.arxiv_2106_10022.SaddleProblem
public import Papers.arxiv_2106_10022.Algorithm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2106_10022.Convergence
import Papers.arxiv_2106_10022.StepBounds
import Papers.arxiv_2106_10022.StochasticRepairedNoise
import Papers.arxiv_2106_10022.DoublingNoiseBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative-Norm-Free Smooth Convergence Bounds for LocalAdaSEG (Theorem 5)

This module proves the cumulative-gradient-norm-free smooth expected duality-gap bounds (Theorem 5
and Remark `\label{thm:smooth_noV}`) for `LocalAdaSEG` from Luofeng Liao, Li Shen, Jia Duan,
Mladen Kolar, and Dacheng Tao, *"Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
Optimization"* (`arXiv:2106.10022v2`), under standard Lean axioms:

1. **General bounded-domain rate (`theorem_smooth_noV`)**: expected duality gap rate with
   `α = T^ε / √M` for every `ε > 0`, `L ≥ 0`, and horizon `(4 M)^(1/(2ε)) ≤ T`.
2. **Diameter-bound variant (`theorem_smooth_noV_of_diam`)**: recovers the original threshold
   `M^(1/(2ε)) ≤ T` under the explicit diameter condition `‖z - w‖² / 2 ≤ D²` on `P.domZ`.
3. **Relaxed paper-rate corollary (`theorem_smooth_noV_paper_rates`)**: deduces the coarser
   `M`-dependence displayed in Remark `\label{thm:smooth_noV}`.

## Main declarations

- `theorem_smooth_noV`, `theorem_smooth_noV_of_diam`, `theorem_smooth_noV_paper_rates`

## Source correspondence

Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):

- Section 3.3, Remark 1 and Appendix C.3, Remark.

## Formalization Notes

Addresses the `4 D²` Step-3 telescoping radius in Assumption 1 (`(4 M)^(1/(2ε)) ≤ T` in
`theorem_smooth_noV` vs. `M^(1/(2ε)) ≤ T` under `hdiam` in `theorem_smooth_noV_of_diam`), the
`η_t^m` exponent in `\eqref{eq:defcA}`, and the doubling split eliminating polynomial `γ` on `σ`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2106_10022

section PathwiseHelpers

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α : ℝ} {K R T M : ℕ}

private lemma dualGap_localAdaSEGHorizon_smooth_noV_pathwise_nonneg
    {L G : ℝ} (hG₀ : 0 < G₀) (hα : 2 ≤ α) (hG : 0 < G) (hT : 0 < T) (hM : 0 < M)
    (hsm : P.IsSmooth L) {ξ : ℕ × Fin M × Bool → Ξ}
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    (T * M : ℝ) * P.dualGap (localAdaSEGHorizon P O G₀ α K R T ξ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ +
        25 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        24 * L * P.domRadius ^ 2 * (M : ℝ) +
        (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
          (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ := by
  have hL_nn : 0 ≤ L := ((ConvexConcaveProblem.isSmooth_iff P L).mp hsm).1
  rcases eq_or_lt_of_le hL_nn with rfl | hL_pos
  · have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα
    have h1γ := one_le_guessRatio hG hG₀
    have hG₀_le : G₀ ≤ guessRatio G G₀ * G :=
      (le_guessRatio_mul (G := G₀) (G₀ := G) hG).trans_eq (by rw [guessRatio_symm])
    have hD_nn := P.domRadius_pos.le
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    refine (dualGap_localAdaSEGHorizon_le_of_step1 (P := P) (O := O) (G₀ := G₀) (α := α)
      (K := K) (R := R) (T := T) (M := M) (ξ := ξ) hG₀ hα_pos hT hM
      (25 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ) ?_).trans_eq (by simp; ring)
    intro z hz
    have hII := termII_le_termA (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
      (T := T) (M := M) (ξ := ξ) hG₀ hα_pos hM hT hz
    have hIV := termIV_smooth_le (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
      (L := 0) (T := T) (M := M) (ξ := ξ) hG₀ hα_pos hsm
    simp only [termCHead_def, termCTail_def, mul_zero, zero_div, zero_mul,
      Finset.sum_const_zero, add_zero] at hIV
    have hA_III : 4 * termA P O G₀ α K R T ξ + termIII P O G₀ α K R T ξ ≤ 0 := by
      rw [termA_def, termIII_eq hG₀ hα_pos, Finset.mul_sum, ← sub_eq_add_neg,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun t _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun m _ ↦ ?_
      have hsq : (4 : ℝ) / α ^ 2 ≤ 5 / 2 := by
        have h4 : 4 ≤ α ^ 2 := by nlinarith
        exact ((div_le_one (by positivity)).mpr h4).trans (by norm_num)
      have hcoeff : 4 * (1 / α ^ 2) - 5 / 2 ≤ 0 := by
        rw [show 4 * (1 / α ^ 2) = 4 / α ^ 2 by ring]; linarith
      exact (mul_nonpos_of_nonpos_of_nonneg hcoeff (mul_nonneg
        (stepSize_pos P O hG₀ hα_pos K R ξ t m).le
        (gradProxySq_nonneg P O G₀ α K R ξ t m))).trans_eq' (by ring)
    have h5 : 5 * (M : ℝ) * P.domRadius * G₀ / α ≤
        25 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by
      have h5_le : 5 * (M : ℝ) * P.domRadius * G₀ / α ≤
          5 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by
        rw [show 5 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α =
          5 * (M : ℝ) * P.domRadius * (guessRatio G G₀ * G) / α by ring]; gcongr
      have h20 : 0 ≤ 20 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by positivity
      have hsplit : 5 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
          20 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α =
          25 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by ring
      linarith
    linarith
  · exact dualGap_localAdaSEGHorizon_smooth_noV_pathwise hG₀ hα hG hL_pos hT hM hsm hGrad

private lemma dualGap_localAdaSEGHorizon_smooth_noV_pathwise_of_diam_nonneg
    {L G : ℝ} (hG₀ : 0 < G₀) (hα : 1 ≤ α) (hG : 0 < G) (hT : 0 < T) (hM : 0 < M)
    (hsm : P.IsSmooth L)
    (hdiam : ∀ z ∈ P.domZ, ∀ w ∈ P.domZ, (1 / 2 : ℝ) * ‖z - w‖ ^ 2 ≤ P.domRadius ^ 2)
    {ξ : ℕ × Fin M × Bool → Ξ}
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    (T * M : ℝ) * P.dualGap (localAdaSEGHorizon P O G₀ α K R T ξ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ +
        7 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        6 * L * P.domRadius ^ 2 * (M : ℝ) +
        (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
          (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ := by
  have hL_nn : 0 ≤ L := ((ConvexConcaveProblem.isSmooth_iff P L).mp hsm).1
  rcases eq_or_lt_of_le hL_nn with rfl | hL_pos
  · have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα
    have h1γ := one_le_guessRatio hG hG₀
    have hG₀_le : G₀ ≤ guessRatio G G₀ * G :=
      (le_guessRatio_mul (G := G₀) (G₀ := G) hG).trans_eq (by rw [guessRatio_symm])
    have hD_nn := P.domRadius_pos.le
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    refine (dualGap_localAdaSEGHorizon_le_of_step1 (P := P) (O := O) (G₀ := G₀) (α := α)
      (K := K) (R := R) (T := T) (M := M) (ξ := ξ) hG₀ hα_pos hT hM
      (7 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ) ?_).trans_eq (by simp; ring)
    intro z hz
    have hII := termII_le_termA_of_diam (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
      (T := T) (M := M) (ξ := ξ) hG₀ hα_pos hM hT hdiam hz
    have hIV := termIV_smooth_le (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
      (L := 0) (T := T) (M := M) (ξ := ξ) hG₀ hα_pos hsm
    simp only [termCHead_def, termCTail_def, mul_zero, zero_div, zero_mul,
      Finset.sum_const_zero, add_zero] at hIV
    have hA_III : termA P O G₀ α K R T ξ + termIII P O G₀ α K R T ξ ≤ 0 := by
      rw [termA_def, termIII_eq hG₀ hα_pos, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun t _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun m _ ↦ ?_
      have hsq : (1 : ℝ) / α ^ 2 ≤ 5 / 2 := by
        have h1 : 1 ≤ α ^ 2 := by nlinarith
        exact ((div_le_one (by positivity)).mpr h1).trans (by norm_num)
      have hcoeff : 1 / α ^ 2 - 5 / 2 ≤ 0 := by linarith
      exact (mul_nonpos_of_nonpos_of_nonneg hcoeff (mul_nonneg
        (stepSize_pos P O hG₀ hα_pos K R ξ t m).le
        (gradProxySq_nonneg P O G₀ α K R ξ t m))).trans_eq' (by ring)
    have h2 : 2 * (M : ℝ) * P.domRadius * G₀ / α ≤
        7 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by
      have h2_le : 2 * (M : ℝ) * P.domRadius * G₀ / α ≤
          2 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by
        rw [show 2 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α =
          2 * (M : ℝ) * P.domRadius * (guessRatio G G₀ * G) / α by ring]; gcongr
      have h5 : 0 ≤ 5 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by positivity
      have hsplit : 2 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
          5 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α =
          7 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by ring
      linarith
    linarith
  · exact dualGap_localAdaSEGHorizon_smooth_noV_pathwise_of_diam hG₀ hα hG hL_pos hT hM hsm
      hdiam hGrad

end PathwiseHelpers

section Theorem5SmoothNoV

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ G σ L ε : ℝ} {K R M : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}

private lemma rpow_div_sqrt_ge_of_mul_le {c : ℝ} {M T : ℕ} {ε : ℝ}
    (hc : 0 ≤ c) (hM : 0 < M) (hT : 0 < T) (hε : 0 < ε)
    (h : (c * (M : ℝ)) ^ (1 / (2 * ε)) ≤ (T : ℝ)) :
    Real.sqrt c ≤ (T : ℝ) ^ ε / Real.sqrt M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h (by positivity : 0 ≤ 2 * ε)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * ε ≠ 0),
    Real.rpow_one] at hpow
  have hsq : (Real.sqrt c) ^ 2 ≤ ((T : ℝ) ^ ε / Real.sqrt M) ^ 2 := by
    rw [Real.sq_sqrt hc, div_pow, ← Real.rpow_natCast ((T : ℝ) ^ ε) 2,
      ← Real.rpow_mul hT_pos.le, show ε * (2 : ℕ) = 2 * ε by ring, Real.sq_sqrt hM_pos.le,
      le_div_iff₀ hM_pos]
    exact hpow
  have hα_nn : 0 ≤ (T : ℝ) ^ ε / Real.sqrt M := by positivity
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg c) hα_nn (by norm_num : 2 ≠ 0)).mp hsq

private lemma integral_smooth_noV_core {c₁ c₂ : ℝ}
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M) (hε : 0 < ε)
    (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L)
    (hLargeT : (M : ℝ) ^ (1 / (2 * ε)) ≤ ((K * R : ℕ) : ℝ))
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    (hPath : ∀ ξp : ℕ × Fin M × Bool → Ξ,
      (∀ t < K * R, ∀ m : Fin M,
        ‖midGrad P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R ξp t m‖ ≤ G ∧
          ‖extGrad P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R ξp t m‖ ≤ G) →
      ((K * R : ℕ) * M : ℝ) *
          P.dualGap (localAdaSEG P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R ξp) ≤
        (∑ t ∈ Finset.range (K * R), ∑ m : Fin M,
          inner ℝ (midIter P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R ξp t m)
            (gradNoise P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R ξp t m)) +
          Real.sqrt 2 * P.domRadius *
            ‖∑ t ∈ Finset.range (K * R), ∑ m : Fin M,
              gradNoise P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R ξp t m‖ +
          c₁ * (M : ℝ) * guessRatio G G₀ * G * P.domRadius /
              (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) +
          c₂ * L * P.domRadius ^ 2 * (M : ℝ) +
          (5 * (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
            (6 * guessRatio G G₀ ^ 2 +
              4 * Real.log (max 1 (2 * (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) *
                P.domRadius * L / G₀))) +
          repairedSmoothNoiseTerm P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R (K * R) ξp) :
    ∫ ω, P.dualGap
        (localAdaSEG P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 +
          2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + guessRatio G G₀ ^ 2 * (K * R : ℕ))) +
          4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log (guessRatio G G₀))) *
        σ * P.domRadius / Real.sqrt ((M : ℝ) * ((K * R : ℕ) : ℝ) ^ (1 - 2 * ε)) +
        (5 * L * P.domRadius ^ 2 / (2 * ((M : ℝ) * ((K * R : ℕ) : ℝ) ^ (1 - 2 * ε)))) *
          (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * ((K * R : ℕ) : ℝ) ^ ε *
            P.domRadius * L / (Real.sqrt M * G₀)))) +
        c₂ * L * P.domRadius ^ 2 / (K * R : ℕ) +
        c₁ * guessRatio G G₀ * G * P.domRadius * Real.sqrt M / ((K * R : ℕ) : ℝ) ^ (1 + ε) := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
  have hT : 0 < K * R := Nat.mul_pos hK hR
  set T : ℕ := K * R
  set γ : ℝ := guessRatio G G₀
  set D : ℝ := P.domRadius
  set α : ℝ := (T : ℝ) ^ ε / Real.sqrt M
  obtain ⟨hG_pos, _⟩ := (O.isBounded_iff G).mp hG
  obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
  have hL_nn : 0 ≤ L := ((ConvexConcaveProblem.isSmooth_iff P L).mp hsm).1
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by linarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hTM_pos : (0 : ℝ) < (T * M : ℝ) := mul_pos hT_pos hM_pos
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hTe_pos : 0 < (T : ℝ) ^ ε := Real.rpow_pos_of_pos hT_pos ε
  have hα_pos : 0 < α := div_pos hTe_pos hsqrtM_pos
  have hM_le_T2e : (M : ℝ) ≤ (T : ℝ) ^ (2 * ε) := by
    have hpow :=
      Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hLargeT (by positivity : 0 ≤ 2 * ε)
    rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel (by positivity : 2 * ε ≠ 0),
      Real.rpow_one] at hpow
    exact hpow
  have hT1m2e_pos : 0 < (T : ℝ) ^ (1 - 2 * ε) := Real.rpow_pos_of_pos hT_pos (1 - 2 * ε)
  have hMT1m2e_le_T : (M : ℝ) * (T : ℝ) ^ (1 - 2 * ε) ≤ T := by
    calc (M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)
        ≤ (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ (1 - 2 * ε) :=
          mul_le_mul_of_nonneg_right hM_le_T2e hT1m2e_pos.le
      _ = (T : ℝ) ^ (2 * ε + (1 - 2 * ε)) := (Real.rpow_add hT_pos _ _).symm
      _ = T := by rw [show 2 * ε + (1 - 2 * ε) = 1 by ring, Real.rpow_one]
  have hMT1m2e_le_MT : (M : ℝ) * (T : ℝ) ^ (1 - 2 * ε) ≤ (M : ℝ) * T := by
    have hpow : (T : ℝ) ^ (1 - 2 * ε) ≤ (T : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
    rw [Real.rpow_one] at hpow
    exact mul_le_mul_of_nonneg_left hpow hM_pos.le
  let S₁ : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
    inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)
  let S₂ : Ω → ℝ := fun ω ↦ Real.sqrt 2 * D *
    ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖
  let Cterm : ℝ := c₁ * (M : ℝ) * γ * G * D / α + c₂ * L * D ^ 2 * (M : ℝ) +
    (5 * α ^ 2 * D ^ 2 * L * (M : ℝ) / 2) *
      (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * α * D * L / G₀)))
  obtain ⟨hS_int, hS_bd⟩ := setIntegral_step1_noise_le (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) (M := M) (δ := 0) T hσ hMeas hIndep hLaw MeasurableSet.univ (by simp)
  rw [setIntegral_univ, Real.sqrt_zero, add_zero, one_mul] at hS_bd
  have hV_int : Integrable (fun ω ↦ repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) μ :=
    integrable_repairedSmoothNoiseTerm hG₀ hα_pos hσ T hMeas hIndep hLaw
  have hgap_int : Integrable (fun ω ↦ (T * M : ℝ) *
      P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω))) μ := by
    simpa only [localAdaSEG_def] using
      (integrable_dualGap_localAdaSEGHorizon T hT hM hMeas).const_mul _
  have hC_V_int : Integrable
      (fun ω ↦ Cterm + repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) μ :=
    (integrable_const Cterm).add hV_int
  have hrhs_int : Integrable (fun ω ↦
      (S₁ ω + S₂ ω) + (Cterm + repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω))) μ :=
    hS_int.add hC_V_int
  have hae : ∀ᵐ ω ∂μ, (T * M : ℝ) * P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ≤
      (S₁ ω + S₂ ω) + (Cterm + repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) := by
    filter_upwards [ae_midGrad_extGrad_norm_le hG₀ hα_pos hLaw hG T] with ω hω
    exact (hPath (fun q ↦ ξ q ω) hω).trans_eq (by dsimp only [S₁, S₂, Cterm, γ, D]; ring)
  have hmono := integral_mono_ae hgap_int hrhs_int hae
  rw [integral_const_mul, integral_add hS_int hC_V_int,
    integral_add (integrable_const Cterm) hV_int, integral_const, probReal_univ, one_smul] at hmono
  have hV_bd := integral_repairedSmoothNoiseTerm_le_var (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) hG₀ hα_pos hG hσ T hMeas hIndep hLaw
  have htot : (T * M : ℝ) * ∫ ω, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      Real.sqrt 2 * σ * D * Real.sqrt (T * M) + Cterm +
      (2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) +
        4 * Real.sqrt 2 * σ * D * (M : ℝ) * Real.sqrt T * Real.sqrt (1 + 3 * Real.log γ)) :=
    hmono.trans (by linarith)
  have hdiv : ∫ ω, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 * σ * D * Real.sqrt (T * M) + Cterm +
        (2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) +
          4 * Real.sqrt 2 * σ * D * (M : ℝ) * Real.sqrt T * Real.sqrt (1 + 3 * Real.log γ))) /
        (T * M : ℝ) :=
    (le_div_iff₀ hTM_pos).mpr (by linarith)
  have hα_sq : α ^ 2 = (T : ℝ) ^ (2 * ε) / M := by
    dsimp only [α]
    rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ ε) 2, ← Real.rpow_mul hT_pos.le,
      show ε * (2 : ℕ) = 2 * ε by ring, Real.sq_sqrt hM_pos.le]
  have hTe_div : (T : ℝ) ^ ε / (Real.sqrt M * Real.sqrt T) =
      1 / Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) := by
    have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hpow_T : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ (1 - 2 * ε) = (T : ℝ) := by
      rw [← Real.rpow_add hT_pos, add_sub_cancel, Real.rpow_one]
    have hsq : ((T : ℝ) ^ ε / (Real.sqrt M * Real.sqrt T)) ^ 2 =
        (1 / Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε))) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, one_pow,
        ← Real.rpow_natCast ((T : ℝ) ^ ε) 2, ← Real.rpow_mul hT_pos.le,
        show ε * (2 : ℕ) = 2 * ε by ring,
        Real.sq_sqrt hM_pos.le, Real.sq_sqrt hT_pos.le, Real.sq_sqrt (by positivity)]
      have hM_ne := hM_pos.ne'; have hT_ne := hT_pos.ne'
      have hT1m2e_ne := hT1m2e_pos.ne'
      field_simp
      exact hpow_T
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  have hTM_ne : (T * M : ℝ) ≠ 0 := hTM_pos.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hsqrtM_ne : Real.sqrt M ≠ 0 := hsqrtM_pos.ne'
  have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqrt_M1m2e_pos : 0 < Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdiv_TM : Real.sqrt (T * M) / (T * M : ℝ) = 1 / Real.sqrt ((M : ℝ) * T) := by
    rw [div_eq_div_iff hTM_ne (Real.sqrt_pos.mpr (by positivity)).ne', one_mul,
      mul_comm (T : ℝ) (M : ℝ), Real.mul_self_sqrt (by positivity)]
  have hdiv_T : Real.sqrt T / (T : ℝ) = 1 / Real.sqrt T := by
    rw [div_eq_div_iff hT_ne hsqrtT_ne, one_mul, Real.mul_self_sqrt hT_pos.le]
  have hterm1 : Real.sqrt 2 * σ * D * Real.sqrt (T * M) / (T * M : ℝ) ≤
      Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) := by
    have heq : Real.sqrt 2 * σ * D * Real.sqrt (T * M) / (T * M : ℝ) =
        Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * T) := by
      rw [mul_div_assoc, hdiv_TM, mul_one_div]
    rw [heq]
    have hD_nn := P.domRadius_pos.le
    exact div_le_div_of_nonneg_left (by positivity) hsqrt_M1m2e_pos
      (Real.sqrt_le_sqrt hMT1m2e_le_MT)
  have hterm2 : 2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) /
        (T * M : ℝ) =
      2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) * σ * D /
        Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) := by
    set Lterm : ℝ := Real.sqrt (Real.log (1 + γ ^ 2 * T))
    rw [Real.sqrt_mul hT_pos.le]
    dsimp only [α]
    have hpow_T_div : (T : ℝ) ^ ε * Real.sqrt T / (T : ℝ) = (T : ℝ) ^ ε / Real.sqrt T := by
      calc (T : ℝ) ^ ε * Real.sqrt T / (T : ℝ)
          = (T : ℝ) ^ ε * (Real.sqrt T / (T : ℝ)) := by ring
        _ = (T : ℝ) ^ ε / Real.sqrt T := by rw [hdiv_T, mul_one_div]
    calc 2 * Real.sqrt 10 * σ * D * ((T : ℝ) ^ ε / Real.sqrt M) * (M : ℝ) *
          (Real.sqrt T * Lterm) / (T * M : ℝ)
        = 2 * Real.sqrt 10 * Lterm * σ * D *
            (((T : ℝ) ^ ε * Real.sqrt T / (T : ℝ)) / Real.sqrt M) := by field_simp
      _ = 2 * Real.sqrt 10 * Lterm * σ * D * ((T : ℝ) ^ ε / (Real.sqrt M * Real.sqrt T)) := by
          rw [hpow_T_div, div_div, mul_comm (Real.sqrt T) (Real.sqrt M)]
      _ = _ := by rw [hTe_div]; ring
  have hterm3 : 4 * Real.sqrt 2 * σ * D * (M : ℝ) * Real.sqrt T * Real.sqrt (1 + 3 * Real.log γ) /
        (T * M : ℝ) ≤
      4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ) * σ * D /
        Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) := by
    have heq : 4 * Real.sqrt 2 * σ * D * (M : ℝ) * Real.sqrt T * Real.sqrt (1 + 3 * Real.log γ) /
          (T * M : ℝ) =
        4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ) * σ * D / Real.sqrt T := by
      calc 4 * Real.sqrt 2 * σ * D * (M : ℝ) * Real.sqrt T * Real.sqrt (1 + 3 * Real.log γ) /
            (T * M : ℝ)
          = 4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ) * σ * D * (Real.sqrt T / T) := by
            field_simp
        _ = 4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ) * σ * D / Real.sqrt T := by
            rw [hdiv_T, mul_one_div]
    rw [heq]
    have h1γ := one_le_guessRatio hG_pos hG₀
    have hlog_nn : 0 ≤ 1 + 3 * Real.log γ := by linarith [Real.log_nonneg h1γ]
    have hD_nn := P.domRadius_pos.le
    exact div_le_div_of_nonneg_left (by positivity) hsqrt_M1m2e_pos
      (Real.sqrt_le_sqrt hMT1m2e_le_T)
  have hCterm_eq : Cterm / (T * M : ℝ) =
      c₁ * γ * G * D * Real.sqrt M / (T : ℝ) ^ (1 + ε) + c₂ * L * D ^ 2 / T +
        (5 * L * D ^ 2 / (2 * ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * (T : ℝ) ^ ε * D * L / (Real.sqrt M * G₀)))) := by
    have hpow_T1e : (T : ℝ) * (T : ℝ) ^ ε = (T : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add hT_pos, Real.rpow_one]
    have hpow_T2e : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ (1 - 2 * ε) = (T : ℝ) := by
      rw [← Real.rpow_add hT_pos, add_sub_cancel, Real.rpow_one]
    have hp1 : (c₁ * (M : ℝ) * γ * G * D / α) / (T * M : ℝ) =
        c₁ * γ * G * D * Real.sqrt M / (T : ℝ) ^ (1 + ε) := by
      dsimp only [α]; rw [← hpow_T1e]; field_simp
    have hp2 : (c₂ * L * D ^ 2 * (M : ℝ)) / (T * M : ℝ) = c₂ * L * D ^ 2 / T := by field_simp
    have hp3 : ((5 * α ^ 2 * D ^ 2 * L * (M : ℝ) / 2) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * α * D * L / G₀)))) / (T * M : ℝ) =
        (5 * L * D ^ 2 / (2 * ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * (T : ℝ) ^ ε * D * L / (Real.sqrt M * G₀)))) := by
      rw [hα_sq]
      have harg : 2 * α * D * L / G₀ = 2 * (T : ℝ) ^ ε * D * L / (Real.sqrt M * G₀) := by
        dsimp only [α]; field_simp
      rw [harg]
      set Lfac : ℝ := 6 * γ ^ 2 +
        4 * Real.log (max 1 (2 * (T : ℝ) ^ ε * D * L / (Real.sqrt M * G₀)))
      have hT1m2e_ne := hT1m2e_pos.ne'
      calc (5 * ((T : ℝ) ^ (2 * ε) / M) * D ^ 2 * L * (M : ℝ) / 2 * Lfac) / (T * M : ℝ)
          = (5 * L * D ^ 2 * Lfac / (2 * M * T)) * ((T : ℝ) ^ (2 * ε)) := by field_simp
        _ = 5 * L * D ^ 2 * Lfac * (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ (1 - 2 * ε) /
              (2 * (M : ℝ) * (T : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) := by field_simp
        _ = 5 * L * D ^ 2 * Lfac * ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ (1 - 2 * ε)) /
              (2 * (M : ℝ) * (T : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) := by ring
        _ = 5 * L * D ^ 2 * Lfac * (T : ℝ) / (2 * (M : ℝ) * (T : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) := by
              rw [hpow_T2e]
        _ = (5 * L * D ^ 2 / (2 * ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)))) * Lfac := by field_simp
    dsimp only [Cterm]
    rw [add_div, add_div, hp1, hp2, hp3]
  have hsigma_comb :
      Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) +
        2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) * σ * D /
          Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) +
        4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ) * σ * D /
          Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) =
      (Real.sqrt 2 + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) +
          4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ)) *
        σ * D / Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) := by
    ring
  refine hdiv.trans ?_
  calc (Real.sqrt 2 * σ * D * Real.sqrt (T * M) + Cterm +
          (2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) +
            4 * Real.sqrt 2 * σ * D * (M : ℝ) * Real.sqrt T * Real.sqrt (1 + 3 * Real.log γ))) /
        (T * M : ℝ)
      = Real.sqrt 2 * σ * D * Real.sqrt (T * M) / (T * M : ℝ) +
        2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) /
          (T * M : ℝ) +
        4 * Real.sqrt 2 * σ * D * (M : ℝ) * Real.sqrt T * Real.sqrt (1 + 3 * Real.log γ) /
          (T * M : ℝ) + Cterm / (T * M : ℝ) := by ring
    _ ≤ _ := by rw [hCterm_eq, ← hsigma_comb]; linarith

/-- **Theorem 5 (Smooth Case, Free of Cumulative Gradient Norm `𝒱₁(T)`)**: for `ε > 0` and
`T ≥ (4 M)^(1 / (2 ε))` (repaired from `M^(1 / (2 ε))` due to `‖z - w‖² / 2 ≤ 4 D²`), running
`LocalAdaSEG` with `α = T^ε / √M` yields a `𝒱₁(T)`-free bound for every `L ≥ 0`. -/
theorem theorem_smooth_noV
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M) (hε : 0 < ε)
    (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L)
    (hLargeT : (4 * (M : ℝ)) ^ (1 / (2 * ε)) ≤ ((K * R : ℕ) : ℝ))
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    let T : ℕ := K * R
    let γ : ℝ := guessRatio G G₀
    let D : ℝ := P.domRadius
    let α : ℝ := (T : ℝ) ^ ε / Real.sqrt M
    ∫ ω, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) +
          4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ)) *
        σ * D / Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) +
        (5 * L * D ^ 2 / (2 * ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * (T : ℝ) ^ ε * D * L / (Real.sqrt M * G₀)))) +
        24 * L * D ^ 2 / T +
        25 * γ * G * D * Real.sqrt M / (T : ℝ) ^ (1 + ε) := by
  have hT : 0 < K * R := Nat.mul_pos hK hR
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h4M_le : (M : ℝ) ^ (1 / (2 * ε)) ≤ ((K * R : ℕ) : ℝ) :=
    (Real.rpow_le_rpow hM_pos.le (by linarith) (by positivity)).trans hLargeT
  have hα_ge2 : 2 ≤ ((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M := by
    have h4 := rpow_div_sqrt_ge_of_mul_le (c := 4) (by norm_num) hM hT hε hLargeT
    rwa [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)] at h4
  exact integral_smooth_noV_core (P := P) (O := O) (G₀ := G₀) (G := G) (σ := σ) (L := L)
    (ε := ε) (K := K) (R := R) (M := M) (μ := μ) (ξ := ξ) (c₁ := 25) (c₂ := 24)
    hG₀ hK hR hM hε hG hσ hsm h4M_le hMeas hIndep hLaw
    fun ξp hGrad ↦ by
      rw [localAdaSEG_def]
      exact dualGap_localAdaSEGHorizon_smooth_noV_pathwise_nonneg hG₀ hα_ge2
        ((O.isBounded_iff G).mp hG).1 hT hM hsm hGrad

/-- **Theorem 5 (Diameter-Bound Variant)**: when the half-squared diameter of `P.domZ` is bounded
by `P.domRadius ^ 2`, the threshold simplifies to `M^(1 / (2 ε)) ≤ T`. -/
theorem theorem_smooth_noV_of_diam
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M) (hε : 0 < ε)
    (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L)
    (hdiam : ∀ z ∈ P.domZ, ∀ w ∈ P.domZ, (1 / 2 : ℝ) * ‖z - w‖ ^ 2 ≤ P.domRadius ^ 2)
    (hLargeT : (M : ℝ) ^ (1 / (2 * ε)) ≤ ((K * R : ℕ) : ℝ))
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    let T : ℕ := K * R
    let γ : ℝ := guessRatio G G₀
    let D : ℝ := P.domRadius
    let α : ℝ := (T : ℝ) ^ ε / Real.sqrt M
    ∫ ω, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) +
          4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ)) *
        σ * D / Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) +
        (5 * L * D ^ 2 / (2 * ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * (T : ℝ) ^ ε * D * L / (Real.sqrt M * G₀)))) +
        6 * L * D ^ 2 / T +
        7 * γ * G * D * Real.sqrt M / (T : ℝ) ^ (1 + ε) := by
  have hT : 0 < K * R := Nat.mul_pos hK hR
  have hα_ge1 : 1 ≤ ((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M := by
    have h1 := rpow_div_sqrt_ge_of_mul_le (c := 1) zero_le_one hM hT hε (by simpa using hLargeT)
    rwa [Real.sqrt_one] at h1
  exact integral_smooth_noV_core (P := P) (O := O) (G₀ := G₀) (G := G) (σ := σ) (L := L)
    (ε := ε) (K := K) (R := R) (M := M) (μ := μ) (ξ := ξ) (c₁ := 7) (c₂ := 6)
    hG₀ hK hR hM hε hG hσ hsm hLargeT hMeas hIndep hLaw
    fun ξp hGrad ↦ by
      rw [localAdaSEG_def]
      exact dualGap_localAdaSEGHorizon_smooth_noV_pathwise_of_diam_nonneg hG₀ hα_ge1
        ((O.isBounded_iff G).mp hG).1 hT hM hsm hdiam hGrad

/-- Relaxed paper-rate corollary of `theorem_smooth_noV`, replacing the sharper `M`-factors with
`M ^ (3 / 2) / T ^ (1 + ε)`, `L * D² * M / T`, and `L * D² / T ^ (1 - 2 ε)`. -/
theorem theorem_smooth_noV_paper_rates
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M) (hε : 0 < ε)
    (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L)
    (hLargeT : (4 * (M : ℝ)) ^ (1 / (2 * ε)) ≤ ((K * R : ℕ) : ℝ))
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    ∫ ω, P.dualGap
        (localAdaSEG P O G₀ (((K * R : ℕ) : ℝ) ^ ε / Real.sqrt M) K R (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 +
          2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + guessRatio G G₀ ^ 2 * (K * R : ℕ))) +
          4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log (guessRatio G G₀))) *
        σ * P.domRadius / Real.sqrt ((M : ℝ) * ((K * R : ℕ) : ℝ) ^ (1 - 2 * ε)) +
        (5 * L * P.domRadius ^ 2 / (2 * ((K * R : ℕ) : ℝ) ^ (1 - 2 * ε))) *
          (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * ((K * R : ℕ) : ℝ) ^ ε *
            P.domRadius * L / (Real.sqrt M * G₀)))) +
        24 * L * P.domRadius ^ 2 * (M : ℝ) / (K * R : ℕ) +
        25 * guessRatio G G₀ * G * P.domRadius * (M : ℝ) ^ (3 / 2 : ℝ) /
          ((K * R : ℕ) : ℝ) ^ (1 + ε) := by
  have hbase := theorem_smooth_noV hG₀ hK hR hM hε hG hσ hsm hLargeT hMeas hIndep hLaw
  dsimp only at hbase ⊢
  set T : ℕ := K * R
  set γ : ℝ := guessRatio G G₀
  set D : ℝ := P.domRadius
  have hG_pos : 0 < G := ((O.isBounded_iff G).mp hG).1
  have hL_nn : 0 ≤ L := ((ConvexConcaveProblem.isSmooth_iff P L).mp hsm).1
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.mul_pos hK hR)
  have hT1m2e_pos : 0 < (T : ℝ) ^ (1 - 2 * ε) := Real.rpow_pos_of_pos hT_pos (1 - 2 * ε)
  have h1γ := one_le_guessRatio hG_pos hG₀
  have hD_nn := P.domRadius_pos.le
  have hlog_nn : 0 ≤ Real.log (max 1 (2 * (T : ℝ) ^ ε * D * L / (Real.sqrt M * G₀))) :=
    Real.log_nonneg (le_max_left _ _)
  have hc_le : 5 * L * D ^ 2 / (2 * ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε))) ≤
      5 * L * D ^ 2 / (2 * (T : ℝ) ^ (1 - 2 * ε)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith [hT1m2e_pos]
  have hlog_coef_nn : 0 ≤ 6 * γ ^ 2 +
      4 * Real.log (max 1 (2 * (T : ℝ) ^ ε * D * L / (Real.sqrt M * G₀))) := by positivity
  have hL_le : 24 * L * D ^ 2 / T ≤ 24 * L * D ^ 2 * (M : ℝ) / T := by
    have : 24 * L * D ^ 2 ≤ 24 * L * D ^ 2 * (M : ℝ) :=
      le_mul_of_one_le_right (by positivity) hM_ge1
    exact div_le_div_of_nonneg_right this hT_pos.le
  have hM_sqrt_le : Real.sqrt M ≤ (M : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)
  have hG_le : 25 * γ * G * D * Real.sqrt M / (T : ℝ) ^ (1 + ε) ≤
      25 * γ * G * D * (M : ℝ) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 + ε) := by
    gcongr
  have hhead_le := mul_le_mul_of_nonneg_right hc_le hlog_coef_nn
  linarith

end Theorem5SmoothNoV

end Papers.arxiv_2106_10022
