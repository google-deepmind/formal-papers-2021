module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04370.LyapunovStep

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conditional Step Inequalities for Lyapunov Rows 0 and 1 (Lemma 9, `\label{mainl}`)

Formalizes the first two row-wise conditional expectation bounds in Appendix A (`\label{ap1}`,
`(39)`–`(41)`) of Chen, Huang, He, Dey, and Shi (`arXiv:2107.04370v2`):

* `Papers.«arxiv-2107.04370».sdLyap_row0_cond`: first inequality (`(39)`, `\label{c1}`) bounding
  `𝔼[‖x̄_{k+1} - x*‖₂² | ℱ_k]`.
* `Papers.«arxiv-2107.04370».sdLyap_row1_cond`: second inequality (`(40)`–`(41)`, `\label{bary}`,
  `\label{c2}`) bounding `𝔼[‖x_{k+1} - 1_n x̄_{k+1}‖_{R'}² | ℱ_k]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2107_04370
private lemma integrable_finsetSum {α β E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {s : Finset β} {f : β → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {α β E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α}
    {s : Finset β} {f : β → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma euclidean_add_sq_le {p : ℕ} (U V : EuclideanSpace ℝ (Fin p))
    {τ : ℝ} (hτ : 1 < τ) :
    ‖U + V‖ ^ 2 ≤ τ * ‖U‖ ^ 2 + (τ / (τ - 1)) * ‖V‖ ^ 2 := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  have h1 : ‖U + V‖ ^ 2 ≤ (‖U‖ + ‖V‖) ^ 2 := by
    nlinarith [norm_add_le U V, norm_nonneg (U + V), norm_nonneg U, norm_nonneg V]
  have hdiv1 := (le_div_iff₀ hτ1).mpr (by nlinarith [sq_nonneg ((τ - 1) * ‖U‖ - ‖V‖)] :
    (2 * ‖U‖ * ‖V‖) * (τ - 1) ≤ ((τ - 1) * ‖U‖ ^ 2) * (τ - 1) + ‖V‖ ^ 2)
  rw [add_div, mul_div_cancel_right₀ _ hτ1.ne'] at hdiv1
  have hdiv2 : (τ / (τ - 1)) * ‖V‖ ^ 2 = ‖V‖ ^ 2 + ‖V‖ ^ 2 / (τ - 1) := by
    rw [div_mul_eq_mul_div, show τ * ‖V‖ ^ 2 = (τ - 1) * ‖V‖ ^ 2 + ‖V‖ ^ 2 by ring,
      add_div, mul_div_cancel_left₀ _ hτ1.ne', add_comm]
  linarith

private lemma euclidean_add₃_sq_le {p : ℕ} (U₁ U₂ U₃ : EuclideanSpace ℝ (Fin p))
    {τ : ℝ} (hτ : 1 < τ) :
    ‖U₁ + U₂ + U₃‖ ^ 2 ≤ τ * ‖U₁‖ ^ 2 + (2 * τ / (τ - 1)) * (‖U₂‖ ^ 2 + ‖U₃‖ ^ 2) := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  rw [add_assoc]
  have h2 := euclidean_add_sq_le U₂ U₃ (by norm_num : (1 : ℝ) < 2)
  norm_num at h2
  have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith : 0 ≤ τ) hτ1.le)
  have hcoef : (τ / (τ - 1)) * (2 * (‖U₂‖ ^ 2 + ‖U₃‖ ^ 2)) =
      (2 * τ / (τ - 1)) * (‖U₂‖ ^ 2 + ‖U₃‖ ^ 2) := by field_simp
  linarith [euclidean_add_sq_le U₁ (U₂ + U₃) hτ]

/-! ### 1. Row 0 Conditional Step Inequality (`(39)`, `\label{c1}`) -/

section Row0

private lemma sdLyap_row0_pointwise {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    {u : Fin n → ℝ} {v : Fin n ⊕ Fin n → ℝ} (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    {η : ℝ} (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hR'_low : ∀ x, l2VecNorm x ≤ normR' x)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hC'_low : ∀ y, l2VecNorm y ≤ normC' y)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) (w : StepVec n p) :
    let η' := effStepSize η u v
    let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
    let xbar := weightedAvgX u xk
    let xstar := optimalPoint hCost
    let gk := (1 / (n : ℝ)) • ∑ i : Fin n, g i xbar
    let hk := (1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)
    let A₀ : EuclideanSpace ℝ (Fin p) := (xbar - η' • gk - xstar) - η' • (hk - gk)
    let ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k
    let B_y : EuclideanSpace ℝ (Fin p) :=
      -((η / (n : ℝ)) • ∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk))
    ‖A₀ + B_y‖ ^ 2 ≤
      (1 - η' * μ) * sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 +
      sdConst1 μ L u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
      sdConst2 μ u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) k 2 := by
  dsimp only
  set η' := effStepSize η u v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hη'_pos : 0 < η' := mul_pos (div_pos hη0 hn_pos) huTv
  have hη'_lt : η' < 2 / (μ + L) := lt_trans hη' (by
    have : 0 < μ + L := add_pos hCost.1 hCost.2.1
    exact div_lt_div_of_pos_right one_lt_two this)
  have hη'μ_lt1 : η' * μ < 1 := by
    have hsum_pos : 0 < μ + L := add_pos hCost.1 hCost.2.1
    have h1 := (lt_div_iff₀ hsum_pos).mp hη'
    nlinarith [hCost.1, hCost.2.1]
  have hτ1 : 1 < 1 / (1 - η' * μ) := by
    rw [one_lt_div (sub_pos.mpr hη'μ_lt1)]; linarith [mul_pos hη'_pos hCost.1]
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
  set xbar := weightedAvgX u xk
  set xstar := optimalPoint hCost
  set gk := (1 / (n : ℝ)) • ∑ i : Fin n, g i xbar
  set hk := (1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)
  set A₀ : EuclideanSpace ℝ (Fin p) := (xbar - η' • gk - xstar) - η' • (hk - gk)
  set ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k
  set B_y : EuclideanSpace ℝ (Fin p) :=
    -((η / (n : ℝ)) • ∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk))
  let U₁ := xbar - η' • gk - xstar
  let U₂ := -(η' • (hk - gk))
  let U₃ := B_y
  have hsplit3 : A₀ + B_y = U₁ + U₂ + U₃ := by dsimp [A₀, U₁, U₂, U₃]; abel
  rw [hsplit3]
  have htri3 := euclidean_add₃_sq_le U₁ U₂ U₃ hτ1
  have hcoef1 : (1 / (1 - η' * μ)) * ‖U₁‖ ^ 2 ≤
      (1 - η' * μ) * ‖xbar - xstar‖ ^ 2 := by
    have hcontr := gradient_descent_contraction hCost hη'_pos hη'_lt.le xbar
    have hsq : ‖U₁‖ ^ 2 ≤ ((1 - η' * μ) * ‖xbar - xstar‖) ^ 2 := by
      nlinarith [norm_nonneg U₁, sub_pos.mpr hη'μ_lt1, norm_nonneg (xbar - xstar)]
    calc
      (1 / (1 - η' * μ)) * ‖U₁‖ ^ 2 ≤
          (1 / (1 - η' * μ)) * ((1 - η' * μ) * ‖xbar - xstar‖) ^ 2 := by gcongr
      _ = (1 - η' * μ) * ‖xbar - xstar‖ ^ 2 := by
          field_simp [(sub_pos.mpr hη'μ_lt1).ne']
  have hratio : 2 * (1 / (1 - η' * μ)) / (1 / (1 - η' * μ) - 1) = 2 / (η' * μ) := by
    have h1 : (1 - η' * μ) ≠ 0 := (sub_pos.mpr hη'μ_lt1).ne'
    field_simp [h1, hη'_pos.ne', hCost.1.ne']
    ring
  have hpos_div : 0 ≤ 2 / (η' * μ) := div_nonneg zero_le_two (mul_pos hη'_pos hCost.1).le
  have hcoef2 : (2 / (η' * μ)) * ‖U₂‖ ^ 2 ≤
      sdConst1 μ L u v * η * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
    have h2 := norm_avgGrad_sub_le hCost xk xbar
    change ‖hk - gk‖ ≤ (L / Real.sqrt n) * inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar) at h2
    have hU2 : ‖U₂‖ = η' * ‖hk - gk‖ := by
      dsimp [U₂]; rw [norm_neg, norm_smul, Real.norm_of_nonneg hη'_pos.le]
    have hR_le := norm_l2Vec_le_of_eqv hR'_low (fun i ↦ xk i - xbar)
    have h2' : ‖hk - gk‖ ≤ (L / Real.sqrt n) *
        inducedMatNorm normR' (fun i ↦ xk i - xbar) :=
      h2.trans (mul_le_mul_of_nonneg_left hR_le
        (div_nonneg hCost.2.1.le (Real.sqrt_nonneg n)))
    have hbd_u2 : ‖U₂‖ ≤ η' * (L / Real.sqrt n) *
        inducedMatNorm normR' (fun i ↦ xk i - xbar) := by
      rw [hU2, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2' hη'_pos.le
    have hsq : ‖U₂‖ ^ 2 ≤ (η' * (L / Real.sqrt n) *
        inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg U₂) hbd_u2 2
    calc
      (2 / (η' * μ)) * ‖U₂‖ ^ 2 ≤ (2 / (η' * μ)) *
          (η' * (L / Real.sqrt n) * inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hpos_div
      _ = (2 * η' * L ^ 2 / (μ * (Real.sqrt n) ^ 2)) *
            (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
        field_simp [hη'_pos.ne', hCost.1.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      _ = sdConst1 μ L u v * η * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]
        dsimp only [η']; rw [sdConst1_def, effStepSize_def]
        field_simp [hn_pos.ne', hCost.1.ne']
  have hcoef3 : (2 / (η' * μ)) * ‖U₃‖ ^ 2 ≤
      sdConst2 μ u v * η *
        (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2 := by
    have hsum_bd :
        ‖∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk)‖ ^ 2 ≤
        (∑ i : Fin n, (u i) ^ 2) *
          (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2 := by
      have htri1 :
          ‖∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk)‖ ≤
          ∑ i : Fin n, |u i| * ‖ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun i ↦ |u i|) (fun i ↦ ‖ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk‖)
      have hsq_u : (∑ i : Fin n, |u i| ^ 2) = ∑ i : Fin n, (u i) ^ 2 := by
        simp [sq_abs]
      have hsum_y_le :
          (∑ i : Fin n, ‖ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk‖ ^ 2) ≤
          (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2 := by
        rw [inducedMatNorm_sq]
        have h1 : (∑ i : Fin n, ‖ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk‖ ^ 2) ≤
            ∑ a : Fin n ⊕ Fin n, ‖ytk a - v a • avgGradTrack ytk‖ ^ 2 := by
          rw [Fintype.sum_sum_type]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have h2 : (∑ a : Fin n ⊕ Fin n, ‖ytk a - v a • avgGradTrack ytk‖ ^ 2) =
            ∑ r : Fin p, (l2VecNorm (fun a ↦ (ytk a - v a • avgGradTrack ytk) r)) ^ 2 := by
          simp_rw [l2VecNorm_sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
          rw [Finset.sum_comm]
        rw [h2] at h1
        exact h1.trans (Finset.sum_le_sum fun r _ ↦ by
          have := hC'_low (fun a ↦ (ytk a - v a • avgGradTrack ytk) r)
          nlinarith [l2VecNorm_nonneg (fun a ↦ (ytk a - v a • avgGradTrack ytk) r)])
      rw [hsq_u] at hcs
      have hsq2 :
          (∑ i : Fin n, |u i| * ‖ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk‖) ^ 2 ≤
          (∑ i : Fin n, (u i) ^ 2) *
            (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2 := by
        have hraw :
            (∑ i : Fin n, |u i| * ‖ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk‖) ^ 2 ≤
            (Real.sqrt (∑ i : Fin n, (u i) ^ 2) *
              Real.sqrt (∑ i : Fin n,
                ‖ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk‖ ^ 2)) ^ 2 := by
          nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦
              mul_nonneg (abs_nonneg (u i))
                (norm_nonneg (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk))),
            Real.sqrt_nonneg (∑ i : Fin n, (u i) ^ 2),
            Real.sqrt_nonneg (∑ i : Fin n,
              ‖ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk‖ ^ 2)]
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hraw
        exact hraw.trans (mul_le_mul_of_nonneg_left hsum_y_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      nlinarith [norm_nonneg
        (∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk)),
        Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦
          mul_nonneg (abs_nonneg (u i))
            (norm_nonneg (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk)))]
    have hU3_sq : ‖U₃‖ ^ 2 = (η / (n : ℝ)) ^ 2 *
        ‖∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk)‖ ^ 2 := by
      dsimp [U₃, B_y, ytk]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    calc
      (2 / (η' * μ)) * ‖U₃‖ ^ 2 ≤ (2 / (η' * μ)) * ((η / (n : ℝ)) ^ 2 *
          ((∑ i : Fin n, (u i) ^ 2) *
            (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hU3_sq ▸ mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _))
          hpos_div
      _ = sdConst2 μ u v * η *
          (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2 := by
        dsimp only [η']; rw [sdConst2_def, effStepSize_def]
        field_simp [hn_pos.ne', hCost.1.ne', huTv.ne']
  rw [sdLyapVec_def]
  change ‖U₁ + U₂ + U₃‖ ^ 2 ≤ (1 - η' * μ) * ‖xbar - xstar‖ ^ 2 +
    sdConst1 μ L u v * η * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 +
    sdConst2 μ u v * η * (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2
  rw [hratio] at htri3
  linarith only [htri3, hcoef1, hcoef2, hcoef3]

private lemma sdLyap_row0_affine {n p : ℕ}
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (A₀ : EuclideanSpace ℝ (Fin p)) (ξ_past : ℕ → StepVec n p) (k : ℕ) (w : StepVec n p) :
    let η' := effStepSize η u v
    let ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k
    let ytk0 := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k 0) k
    let B_y : EuclideanSpace ℝ (Fin p) :=
      -((η / (n : ℝ)) • ∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk))
    let U₀ : EuclideanSpace ℝ (Fin p) :=
      A₀ - (η / (n : ℝ)) •
        ∑ i : Fin n, u i • (ytk0 (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk0)
    A₀ + B_y = U₀ + ∑ i : Fin n, ((η' - η * u i) / (n : ℝ)) • w i := by
  dsimp only
  set η' := effStepSize η u v
  set ytk0 := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k 0) k
  have hyt_diff (i : Fin n) :
      gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k (Sum.inl i) =
        ytk0 (Sum.inl i) + w i := by
    have hxk_eq :
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k).1 =
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k 0) k).1 :=
      congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
        fun t ht ↦ by simp [Function.update_of_ne ht.ne])
    have hyk_eq :
        stackedY R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k =
        stackedY R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k 0) k := by
      simp only [stackedY_def]
      rw [sdPushPullTraj_congr_prefix (ξ₂ := Function.update ξ_past k 0) R Ctilde α β g η
        x₀ y₀α y₀β fun t ht ↦ by simp [Function.update_of_ne ht.ne]]
    simp only [ytk0, gradDiffTraj_def, stackedY_succ, Pi.add_apply, Pi.sub_apply, hxk_eq, hyk_eq,
      stackedPerturbedGrad_def, Sum.elim_inl, Function.update_self, Pi.zero_apply, add_zero]
    abel
  have hybar_diff :
      avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k) =
        avgGradTrack ytk0 + (1 / (n : ℝ)) • ∑ j : Fin n, w j := by
    have hxk_eq :
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k).1 =
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k 0) k).1 :=
      congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
        fun t ht ↦ by simp [Function.update_of_ne ht.ne])
    have h1 := avgGradTrack_eq (R := R) hC g η x₀ y₀α y₀β (Function.update ξ_past k w) k
    have h0 := avgGradTrack_eq (R := R) hC g η x₀ y₀α y₀β (Function.update ξ_past k 0) k
    simp only [ytk0, avgGradTrack_def] at h1 h0 ⊢
    rw [h1, h0, hxk_eq]
    simp
  simp_rw [hyt_diff, hybar_diff]
  ext r
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Fintype.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_v : ∑ i : Fin n, (η / (n : ℝ)) * (u i * (v (Sum.inl i) *
      ((1 / (n : ℝ)) * ∑ j : Fin n, w j r))) =
      ∑ i : Fin n, (η' / (n : ℝ)) * w i r := by
    dsimp only [η']; rw [effStepSize_def]
    calc
      ∑ i : Fin n, (η / (n : ℝ)) * (u i * (v (Sum.inl i) *
          ((1 / (n : ℝ)) * ∑ j : Fin n, w j r))) =
        ((η / (n : ℝ)) * ∑ i : Fin n, u i * v (Sum.inl i)) *
          ((1 / (n : ℝ)) * ∑ j : Fin n, w j r) := by
        rw [Finset.mul_sum (a := η / (n : ℝ)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, ((η / (n : ℝ)) * ∑ j : Fin n, u j * v (Sum.inl j)) / (n : ℝ) *
            w i r := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsub_u : (∑ i : Fin n, (η / (n : ℝ)) * (u i * (ytk0 (Sum.inl i) r + w i r -
      v (Sum.inl i) * (avgGradTrack ytk0 r + (1 / (n : ℝ)) * ∑ j : Fin n, w j r)))) -
      (∑ i : Fin n, (η / (n : ℝ)) * (u i * (ytk0 (Sum.inl i) r -
        v (Sum.inl i) * avgGradTrack ytk0 r))) =
      (∑ i : Fin n, (η / (n : ℝ)) * (u i * w i r)) -
        ∑ i : Fin n, (η / (n : ℝ)) * (u i * (v (Sum.inl i) *
          ((1 / (n : ℝ)) * ∑ j : Fin n, w j r))) := by
    simp only [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin_comb : (∑ i : Fin n, (η' - η * u i) / (n : ℝ) * w i r) =
      (∑ i : Fin n, (η' / (n : ℝ)) * w i r) -
        ∑ i : Fin n, (η / (n : ℝ)) * (u i * w i r) := by
    simp only [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hexp_lhs : (η / (n : ℝ)) * ∑ i : Fin n, u i * (ytk0 (Sum.inl i) r + w i r -
      v (Sum.inl i) * (avgGradTrack ytk0 r + (1 / (n : ℝ)) * ∑ j : Fin n, w j r)) =
      ∑ i : Fin n, (η / (n : ℝ)) * (u i * (ytk0 (Sum.inl i) r + w i r -
        v (Sum.inl i) * (avgGradTrack ytk0 r + (1 / (n : ℝ)) * ∑ j : Fin n, w j r))) :=
    Finset.mul_sum _ _ _
  have hexp_rhs : (η / (n : ℝ)) * ∑ i : Fin n, u i * (ytk0 (Sum.inl i) r -
      v (Sum.inl i) * avgGradTrack ytk0 r) =
      ∑ i : Fin n, (η / (n : ℝ)) * (u i * (ytk0 (Sum.inl i) r -
        v (Sum.inl i) * avgGradTrack ytk0 r)) :=
    Finset.mul_sum _ _ _
  linarith

/-- Conditional step bound for row 0 (`𝔼[‖x̄_{k+1} - x*‖₂² | ℱ_k]`) in Lemma 9 (`\label{mainl}`,
Appendix A `(39)`, `\label{c1}`). -/
lemma sdLyap_row0_cond {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    {u : Fin n → ℝ} (hunn : ∀ i, 0 ≤ u i) (huR : ∀ j, ∑ i, u i * R i j = u j)
    (huSum : ∑ i, u i = n) {v : Fin n ⊕ Fin n → ℝ}
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    {η : ℝ} (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    (hR'_low : ∀ x, l2VecNorm x ≤ normR' x)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (hC'_low : ∀ y, l2VecNorm y ≤ normC' y)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) :
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    let S := noiseStepMeasure (p := p) θ
    let η' := effStepSize η u v
    ∫ w : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) (k + 1) 0 ∂S ≤
      (1 - η' * μ) * sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 +
      sdConst1 μ L u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
      sdConst2 μ u v * η * ∫ w : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) k 2 ∂S +
      sdConst3Rep n p u v * η ^ 2 * θbar ^ 2 := by
  dsimp only
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  set S := noiseStepMeasure (p := p) θ
  set η' := effStepSize η u v
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hη'_pos : 0 < η' := mul_pos (div_pos hη0 hn_pos) huTv
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
  set xbar := weightedAvgX u xk
  set xstar := optimalPoint hCost
  set gk := (1 / (n : ℝ)) • ∑ i : Fin n, g i xbar
  set hk := (1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)
  let A₀ : EuclideanSpace ℝ (Fin p) := (xbar - η' • gk - xstar) - η' • (hk - gk)
  let B_y (w : StepVec n p) : EuclideanSpace ℝ (Fin p) :=
    let ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k;
    -((η / (n : ℝ)) • ∑ i : Fin n, u i • (ytk (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk))
  let C_w (w : StepVec n p) : EuclideanSpace ℝ (Fin p) := -((η' / (n : ℝ)) • ∑ i : Fin n, w i)
  have hdecomp (w : StepVec n p) :
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) (k + 1) 0 =
        ‖A₀ + B_y w + C_w w‖ ^ 2 := by
    have hxk_eq :
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k).1 = xk :=
      congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
        fun t ht ↦ Function.update_of_ne ht.ne w ξ_past)
    have h1 := weightedAvgX_step_decomp hC huR v g η x₀ y₀α y₀β (Function.update ξ_past k w) k
    dsimp only at h1
    simp only [sdLyapVec_def, Matrix.cons_val_zero]
    rw [h1, hxk_eq]
    congr 1
    dsimp only [A₀, B_y, C_w, xbar, xstar, gk, hk, η']
    rw [Function.update_self]
    abel
  have hAB_bd (w : StepVec n p) :
      ‖A₀ + B_y w‖ ^ 2 ≤
        (1 - η' * μ) * sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 +
        sdConst1 μ L u v * η *
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
        sdConst2 μ u v * η *
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
            (Function.update ξ_past k w) k 2 :=
    sdLyap_row0_pointwise hCost R Ctilde α β huTv hη0 hη' x₀ y₀α y₀β hR'_low
      hC'_low ξ_past k w
  have hexp_all (w : StepVec n p) : ‖A₀ + B_y w + C_w w‖ ^ 2 =
      ‖A₀ + B_y w‖ ^ 2 + 2 * ⟪A₀ + B_y w, C_w w⟫_ℝ + ‖C_w w‖ ^ 2 := norm_add_sq_real _ _
  let ytk0 := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k 0) k
  let U₀ : EuclideanSpace ℝ (Fin p) :=
    A₀ - (η / (n : ℝ)) • ∑ i : Fin n, u i • (ytk0 (Sum.inl i) - v (Sum.inl i) • avgGradTrack ytk0)
  have hAB_aff (w : StepVec n p) :
      A₀ + B_y w = U₀ + ∑ i : Fin n, ((η' - η * u i) / (n : ℝ)) • w i :=
    sdLyap_row0_affine hC g u v η x₀ y₀α y₀β A₀ ξ_past k w
  have hint_w (i : Fin n) : Integrable (fun w : StepVec n p ↦ w i) S := by
    let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun m ↦
      InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ m)
    have _ : ∀ m, IsProbabilityMeasure (μ m) :=
      fun m ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ m) 0
    exact integrable_eval (InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ i))
  have hmean_w (i : Fin n) : ∫ w : StepVec n p, w i ∂S = 0 := by
    let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun m ↦
      InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ m)
    have _ : ∀ m, IsProbabilityMeasure (μ m) :=
      fun m ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ m) 0
    change ∫ w : StepVec n p, w i ∂(Measure.pi μ) = 0
    rw [integral_eval, InformationTheory.integral_id_laplaceEuclideanMeasure (hθ i) 0]
  have hint_Cw : Integrable C_w S := by
    have hsum : Integrable (fun w : StepVec n p ↦ ∑ i : Fin n, w i) S :=
      integrable_finsetSum (s := Finset.univ) (f := fun i (w : StepVec n p) ↦ w i)
        fun i _ ↦ hint_w i
    exact (hsum.smul (η' / (n : ℝ))).neg
  have hint_pair_in (i j : Fin n) : Integrable (fun w : StepVec n p ↦ ⟪w i, w j⟫_ℝ) S := by
    refine (((integrable_noiseStep_norm_sq hθ i).add (integrable_noiseStep_norm_sq hθ j)).mono'
      (((continuous_apply i).inner (continuous_apply j)).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (w i) (w j)
    nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
  have hcross_rew (w : StepVec n p) : ⟪A₀ + B_y w, C_w w⟫_ℝ =
      ⟪U₀, C_w w⟫_ℝ + ∑ i : Fin n, ∑ j : Fin n,
        (((η' - η * u i) / (n : ℝ)) * (-(η' / (n : ℝ)))) * ⟪w i, w j⟫_ℝ := by
    rw [hAB_aff, inner_add_left]
    congr 1
    dsimp [C_w]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_neg_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hU0_in : Integrable (fun w : StepVec n p ↦ ⟪U₀, C_w w⟫_ℝ) S :=
    (hint_Cw.norm.const_mul ‖U₀‖).mono'
      (((innerSL ℝ U₀).continuous.measurable.comp
        (((Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_pi_apply i).const_smul (η' / (n : ℝ))).neg)).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm U₀ (C_w w))
  have hint_cross : Integrable (fun w : StepVec n p ↦ ⟪A₀ + B_y w, C_w w⟫_ℝ) S := by
    simp_rw [hcross_rew]
    exact hU0_in.add (integrable_finsetSum fun i _ ↦ integrable_finsetSum fun j _ ↦
      (hint_pair_in i j).const_mul _)
  have hint_Cw_sq : Integrable (fun w : StepVec n p ↦ ‖C_w w‖ ^ 2) S := by
    have hrew (w : StepVec n p) : ‖C_w w‖ ^ 2 =
        (η' / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ⟪w i, w j⟫_ℝ := by
      dsimp [C_w]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        ← real_inner_self_eq_norm_sq, sum_inner]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    simp_rw [hrew]
    exact (integrable_finsetSum fun i _ ↦ integrable_finsetSum fun j _ ↦
      hint_pair_in i j).const_mul _
  have hint_tot : Integrable (fun w : StepVec n p ↦ ‖A₀ + B_y w + C_w w‖ ^ 2) S := by
    simp_rw [← hdecomp]
    exact integrable_sdLyapVec_upd1 hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
      u v hθ ξ_past k (k + 1) 0
  have hint_AB_sq : Integrable (fun w : StepVec n p ↦ ‖A₀ + B_y w‖ ^ 2) S := by
    have hrew (w : StepVec n p) : ‖A₀ + B_y w‖ ^ 2 =
        ‖A₀ + B_y w + C_w w‖ ^ 2 - 2 * ⟪A₀ + B_y w, C_w w⟫_ℝ - ‖C_w w‖ ^ 2 := by
      linarith [hexp_all w]
    simp_rw [hrew]
    exact (hint_tot.sub (hint_cross.const_mul 2)).sub hint_Cw_sq
  have hint_y2 : Integrable (fun w : StepVec n p ↦
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update ξ_past k w) k 2) S :=
    integrable_sdLyapVec_upd1 hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
      u v hθ ξ_past k k 2
  have hint_rhs_c0 : Integrable (fun _ : StepVec n p ↦
      (1 - η' * μ) * sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0) S :=
    integrable_const _
  have hint_rhs_c1 : Integrable (fun _ : StepVec n p ↦
      sdConst1 μ L u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1) S :=
    integrable_const _
  have hint_rhs_y2 : Integrable (fun w : StepVec n p ↦
      sdConst2 μ u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) k 2) S :=
    hint_y2.const_mul _
  have hint_rhs : Integrable (fun w : StepVec n p ↦
      (1 - η' * μ) * sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 +
      sdConst1 μ L u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
      sdConst2 μ u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) k 2) S :=
    (hint_rhs_c0.add hint_rhs_c1).add hint_rhs_y2
  have hint_AB_le : ∫ w : StepVec n p, ‖A₀ + B_y w‖ ^ 2 ∂S ≤
      (1 - η' * μ) * sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 +
      sdConst1 μ L u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
      sdConst2 μ u v * η * ∫ w : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) k 2 ∂S := by
    have ha1 := integral_add (hint_rhs_c0.add hint_rhs_c1) hint_rhs_y2
    have ha2 := integral_add hint_rhs_c0 hint_rhs_c1
    simp only [Pi.add_apply] at ha1 ha2
    refine (integral_mono hint_AB_sq hint_rhs hAB_bd).trans_eq ?_
    rw [ha1, ha2, integral_const, integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul]
  have hint_cross_le : 2 * ∫ w : StepVec n p, ⟪A₀ + B_y w, C_w w⟫_ℝ ∂S ≤
      (4 * (p : ℝ) * (∑ i : Fin n, u i * v (Sum.inl i)) / (n : ℝ) ^ 2) * η ^ 2 * θbar ^ 2 := by
    simp_rw [hcross_rew]
    have hint_dbl : Integrable (fun w : StepVec n p ↦ ∑ i : Fin n, ∑ j : Fin n,
        (((η' - η * u i) / (n : ℝ)) * (-(η' / (n : ℝ)))) * ⟪w i, w j⟫_ℝ) S :=
      integrable_finsetSum fun i _ ↦ integrable_finsetSum fun j _ ↦
        (hint_pair_in i j).const_mul _
    have hint_ca := integral_add hU0_in hint_dbl
    rw [hint_ca, integral_finsetSum fun i _ ↦ integrable_finsetSum fun j _ ↦
      (hint_pair_in i j).const_mul _]
    have hU0_zero : ∫ w : StepVec n p, ⟪U₀, C_w w⟫_ℝ ∂S = 0 := by
      change ∫ w : StepVec n p, (innerSL ℝ U₀) (C_w w) ∂S = 0
      rw [(innerSL ℝ U₀).integral_comp_comm hint_Cw]
      have hCw0 : ∫ w : StepVec n p, C_w w ∂S = 0 := by
        dsimp [C_w]
        rw [integral_neg, integral_smul,
          integral_finsetSum (s := Finset.univ) (f := fun i (w : StepVec n p) ↦ w i)
            fun i _ ↦ hint_w i]
        simp [hmean_w]
      rw [hCw0, map_zero]
    rw [hU0_zero, zero_add]
    simp_rw [integral_finsetSum
      (f := fun j (w : StepVec n p) ↦
        (((η' - η * u _) / (n : ℝ)) * (-(η' / (n : ℝ)))) * ⟪w _, w j⟫_ℝ)
      fun j _ ↦ (hint_pair_in _ j).const_mul _, integral_const_mul]
    have hdiag : ∑ i : Fin n, ∑ j : Fin n,
        ((η' - η * u i) / (n : ℝ) * -(η' / (n : ℝ))) * ∫ w : StepVec n p, ⟪w i, w j⟫_ℝ ∂S =
        ∑ i : Fin n, ((η' - η * u i) / (n : ℝ) * -(η' / (n : ℝ))) *
          ∫ w : StepVec n p, ‖w i‖ ^ 2 ∂S := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp_rw [real_inner_self_eq_norm_sq]
      · intro j _ hji
        rw [integral_noiseStep_inner_eq_zero hθ hji.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiag]
    have hterm_le (i : Fin n) :
        ((η' - η * u i) / (n : ℝ) * -(η' / (n : ℝ))) * ∫ w : StepVec n p, ‖w i‖ ^ 2 ∂S ≤
          (η * η' / (n : ℝ) ^ 2) * u i * (2 * (p : ℝ) * θbar ^ 2) := by
      have hcoef : (η' - η * u i) / (n : ℝ) * -(η' / (n : ℝ)) =
          (η * η' / (n : ℝ) ^ 2) * u i - (η' / (n : ℝ)) ^ 2 := by ring
      rw [hcoef, sub_mul]
      have hsq_nn : 0 ≤ (η' / (n : ℝ)) ^ 2 * ∫ w : StepVec n p, ‖w i‖ ^ 2 ∂S :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      have h1 := integral_noiseStep_norm_sq_le (p := p) hθ i
      have h2 : 0 ≤ (η * η' / (n : ℝ) ^ 2) * u i := mul_nonneg (by positivity) (hunn i)
      nlinarith
    have hsum_le : ∑ i : Fin n, ((η' - η * u i) / (n : ℝ) * -(η' / (n : ℝ))) *
        ∫ w : StepVec n p, ‖w i‖ ^ 2 ∂S ≤
        (η * η' / (n : ℝ)) * (2 * (p : ℝ) * θbar ^ 2) := by
      calc
        ∑ i : Fin n, ((η' - η * u i) / (n : ℝ) * -(η' / (n : ℝ))) *
            ∫ w : StepVec n p, ‖w i‖ ^ 2 ∂S ≤
          ∑ i : Fin n, (η * η' / (n : ℝ) ^ 2) * u i * (2 * (p : ℝ) * θbar ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (η * η' / (n : ℝ) ^ 2) * (∑ i : Fin n, u i) * (2 * (p : ℝ) * θbar ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (η * η' / (n : ℝ)) * (2 * (p : ℝ) * θbar ^ 2) := by
          rw [huSum]; field_simp [hn_pos.ne']
    have heq_alg : 2 * ((η * η' / (n : ℝ)) * (2 * (p : ℝ) * θbar ^ 2)) =
        (4 * (p : ℝ) * (∑ i : Fin n, u i * v (Sum.inl i)) / (n : ℝ) ^ 2) * η ^ 2 * θbar ^ 2 := by
      dsimp only [η']; rw [effStepSize_def]; ring
    exact (mul_le_mul_of_nonneg_left hsum_le zero_le_two).trans_eq heq_alg
  have hint_Cw_le : ∫ w : StepVec n p, ‖C_w w‖ ^ 2 ∂S ≤
      sdConst3 n p u v * η ^ 2 * θbar ^ 2 := by
    have hrew (w : StepVec n p) : ‖C_w w‖ ^ 2 =
        η' ^ 2 * ‖(1 / (n : ℝ)) • ∑ i : Fin n, w i‖ ^ 2 := by
      dsimp [C_w]
      have h1 : (η' / (n : ℝ)) • ∑ i : Fin n, w i =
          η' • ((1 / (n : ℝ)) • ∑ i : Fin n, w i) := by
        rw [smul_smul]; congr 1; ring
      rw [norm_neg, h1, norm_smul, Real.norm_of_nonneg hη'_pos.le, mul_pow]
    simp_rw [hrew]
    rw [integral_const_mul]
    have h3 := expected_gradTrack_sub_avgGrad_sq_le (p := p) hθ
    have hmul := mul_le_mul_of_nonneg_left h3 (sq_nonneg η')
    have heq_alg : η' ^ 2 * (2 * (p : ℝ) * θbar ^ 2 / (n : ℝ)) =
        sdConst3 n p u v * η ^ 2 * θbar ^ 2 := by
      dsimp only [η']; rw [sdConst3_def, effStepSize_def]; ring
    exact hmul.trans_eq heq_alg
  have hint_12 : Integrable (fun w : StepVec n p ↦
      ‖A₀ + B_y w‖ ^ 2 + 2 * ⟪A₀ + B_y w, C_w w⟫_ℝ) S :=
    hint_AB_sq.add (hint_cross.const_mul 2)
  simp_rw [hdecomp, hexp_all]
  have hint_f1 := integral_add hint_12 hint_Cw_sq
  have hint_f2 := integral_add hint_AB_sq (hint_cross.const_mul 2)
  rw [hint_f1, hint_f2, integral_const_mul 2, sdConst3Rep_def]
  linarith only [hint_AB_le, hint_cross_le, hint_Cw_le]

end Row0

/-! ### 2. Row 1 Conditional Step Inequality (`(40)`–`(41)`, `\label{bary}`, `\label{c2}`) -/

section Row1

private lemma sdLyap_row1_alg_helper
    {σ_R δ_R2 δ_RC η L n normTv opT c₄ c₅ c₆ X0 R1 C2 L2 YB LHS RHS : ℝ}
    (h1mR : 0 < 1 - σ_R ^ 2) (hn_pos : 0 < n) (hδR2 : 1 ≤ δ_R2)
    (hR_sq : L2 ≤ R1) (hYB_nn : 0 ≤ YB)
    (hc4 : c₄ = 8 * σ_R ^ 2 * L ^ 2 * δ_R2 * normTv ^ 2 / (1 - σ_R ^ 2))
    (hc5 : c₅ = 8 * σ_R ^ 2 * L ^ 2 * δ_R2 * normTv ^ 2 / ((1 - σ_R ^ 2) * n))
    (hc6 : c₆ = 4 * σ_R ^ 2 * δ_RC * opT ^ 2 / (1 - σ_R ^ 2))
    (hRHS : RHS = c₄ * η ^ 2 * X0 + ((1 + σ_R ^ 2) / 2 + c₅ * η ^ 2) * R1 +
      c₆ * η ^ 2 * C2 +
      (4 * σ_R ^ 2 * δ_R2 * normTv ^ 2 / (1 - σ_R ^ 2)) * η ^ 2 * YB -
      (4 * σ_R ^ 2 * δ_R2 * normTv ^ 2 / (1 - σ_R ^ 2)) * η ^ 2 *
        (2 * L ^ 2 * X0 + (2 * L ^ 2 / n) * L2))
    (hLHS : LHS ≤ ((1 + σ_R ^ 2) / 2) * R1 +
      (2 / (1 - σ_R ^ 2)) * (σ_R ^ 2 * η ^ 2 *
        (2 * normTv ^ 2 * YB + 2 * δ_RC * opT ^ 2 * C2))) :
    LHS ≤ RHS := by
  set B := (4 * σ_R ^ 2 * δ_R2 * normTv ^ 2 / (1 - σ_R ^ 2)) * η ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hC6 : (2 / (1 - σ_R ^ 2)) * (σ_R ^ 2 * η ^ 2 * (2 * δ_RC * opT ^ 2)) =
      c₆ * η ^ 2 := by rw [hc6]; ring
  have hB_ge : (2 / (1 - σ_R ^ 2)) * (σ_R ^ 2 * η ^ 2 * (2 * normTv ^ 2)) ≤ B := by
    have h1 : (2 / (1 - σ_R ^ 2)) * (σ_R ^ 2 * η ^ 2 * (2 * normTv ^ 2)) =
        (4 * σ_R ^ 2 * 1 * normTv ^ 2 / (1 - σ_R ^ 2)) * η ^ 2 := by ring
    rw [h1]; dsimp only [B]; gcongr
  have hsub_le : B * (2 * L ^ 2 * X0 + (2 * L ^ 2 / n) * L2) ≤
      c₄ * η ^ 2 * X0 + c₅ * η ^ 2 * R1 := by
    have h1 : B * (2 * L ^ 2 * X0) = c₄ * η ^ 2 * X0 := by
      dsimp only [B]; rw [hc4]; ring
    have h2 : B * ((2 * L ^ 2 / n) * L2) ≤ c₅ * η ^ 2 * R1 := by
      have hc : B * (2 * L ^ 2 / n) = c₅ * η ^ 2 := by
        dsimp only [B]; rw [hc5]; field_simp [hn_pos.ne', h1mR.ne']; ring
      rw [← mul_assoc, hc]
      exact mul_le_mul_of_nonneg_left hR_sq (by rw [hc5]; positivity)
    rw [mul_add, h1]; exact add_le_add le_rfl h2
  have hcomb : (2 / (1 - σ_R ^ 2)) * (σ_R ^ 2 * η ^ 2 *
        (2 * normTv ^ 2 * YB + 2 * δ_RC * opT ^ 2 * C2)) =
      ((2 / (1 - σ_R ^ 2)) * (σ_R ^ 2 * η ^ 2 * (2 * normTv ^ 2))) * YB +
        (c₆ * η ^ 2) * C2 := by
    rw [← hC6]; ring
  have hterm_b := mul_le_mul_of_nonneg_right hB_ge hYB_nn
  rw [hRHS]
  linarith only [hLHS, hcomb, hterm_b, hsub_le]

private lemma sdLyap_row1_pointwise {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hR : R ∈ Matrix.rowStochastic ℝ (Fin n))
    {u : Fin n → ℝ} (huR : ∀ j, ∑ i, u i * R i j = u j) (huSum : ∑ i, u i = n)
    {v : Fin n ⊕ Fin n → ℝ} {η : ℝ} (hη0 : 0 < η)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    (hR'_low : ∀ x, l2VecNorm x ≤ normR' x)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    {σ_R δ_R2 δ_RC : ℝ} (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC)
    (hcontrR : ∀ x : Fin n → ℝ,
      normR' ((R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤ σ_R * normR' x)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) (w : StepVec n p) :
    let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
    let xbar := weightedAvgX u xk
    sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update ξ_past k w) (k + 1) 1 ≤
      sdConst4 L σ_R δ_R2 normR' v * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 +
      ((1 + σ_R ^ 2) / 2 + sdConst5 L σ_R δ_R2 normR' v * η ^ 2) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
      sdConst6 σ_R δ_RC normR' normC' * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) k 2 +
      (4 * σ_R ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 / (1 - σ_R ^ 2)) * η ^ 2 *
        ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
          (Function.update ξ_past k w) k)‖ ^ 2 -
      (4 * σ_R ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 / (1 - σ_R ^ 2)) * η ^ 2 *
        (2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2 +
          (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2) := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let P_R := R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) u
  have hop_PR : inducedOpNorm normR' P_R ≤ σ_R :=
    inducedOpNorm₂_le hnormR' hnormR' P_R fun x hx ↦
      (hcontrR x).trans (mul_le_of_le_one_right hσR0 hx)
  have hop_T_le : inducedOpNorm₂ normR' normC' (stateProjMatrix n) ≤
      sdOpNormT normR' normC' := by
    rw [sdOpNormT_def]
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
  set xbar := weightedAvgX u xk
  have hxk_eq :
      (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k).1 = xk :=
    congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
      fun t ht ↦ Function.update_of_ne ht.ne w ξ_past)
  set ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k
  have hrec := consensusErrorX_step_eq (R := R) (Ctilde := Ctilde) (α := α) (β := β)
    hR huR huSum g η x₀ y₀α y₀β (Function.update ξ_past k w) k
  simp only [sdLyapVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [hrec, hxk_eq]
  have hneg : inducedMatNorm normR' (-(matAct P_R (η • matAct (stateProjMatrix n) ytk))) =
      inducedMatNorm normR' (matAct P_R (η • matAct (stateProjMatrix n) ytk)) := by
    rw [inducedMatNorm_def, inducedMatNorm_def]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hvec : (fun i ↦ ((-(matAct P_R (η • matAct (stateProjMatrix n) ytk))) i).ofLp r) =
        -(fun i ↦ ((matAct P_R (η • matAct (stateProjMatrix n) ytk)) i).ofLp r) := by
      ext i; simp
    rw [hvec, hnormR'.neg]
  by_cases hσ0 : σ_R = 0
  · have hle1 := inducedMatNorm_matAct_le hnormR' P_R (fun i ↦ xk i - xbar)
    have hle2 := inducedMatNorm_matAct_le hnormR' P_R (η • matAct (stateProjMatrix n) ytk)
    have hop0 : inducedOpNorm normR' P_R = 0 :=
      le_antisymm (hσ0 ▸ hop_PR) (inducedOpNorm₂_nonneg hnormR' hnormR' P_R)
    rw [hop0, zero_mul] at hle1 hle2
    have hzero : inducedMatNorm normR' (matAct P_R (fun i ↦ xk i - xbar) -
        matAct P_R (η • matAct (stateProjMatrix n) ytk)) = 0 := by
      rw [sub_eq_add_neg]
      have h := inducedMatNorm_add_sq_le hnormR' (matAct P_R (fun i ↦ xk i - xbar))
        (-(matAct P_R (η • matAct (stateProjMatrix n) ytk))) (by norm_num : (1 : ℝ) < 2)
      rw [hneg] at h
      have hsq0 : (inducedMatNorm normR' (matAct P_R (fun i ↦ xk i - xbar) +
          -(matAct P_R (η • matAct (stateProjMatrix n) ytk)))) ^ 2 ≤ 0 := by
        nlinarith [inducedMatNorm_nonneg normR' (matAct P_R (fun i ↦ xk i - xbar)),
          inducedMatNorm_nonneg normR' (matAct P_R (η • matAct (stateProjMatrix n) ytk))]
      nlinarith [inducedMatNorm_nonneg normR' (matAct P_R (fun i ↦ xk i - xbar) +
        -(matAct P_R (η • matAct (stateProjMatrix n) ytk)))]
    rw [hzero, zero_pow two_ne_zero]
    simp only [hσ0, sdConst4_def, sdConst5_def, sdConst6_def, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, mul_zero, zero_div, add_zero, zero_add, sub_zero]
    positivity
  · have hσR_pos : 0 < σ_R := lt_of_le_of_ne hσR0 (Ne.symm hσ0)
    have hσR_sq_lt1 : σ_R ^ 2 < 1 := by nlinarith
    have hτ2 : 1 < (1 + σ_R ^ 2) / (2 * σ_R ^ 2) := by
      rw [one_lt_div (by positivity)]; linarith
    rw [sub_eq_add_neg]
    have htri := inducedMatNorm_add_sq_le hnormR' (matAct P_R (fun i ↦ xk i - xbar))
      (-(matAct P_R (η • matAct (stateProjMatrix n) ytk))) hτ2
    rw [hneg] at htri
    have hterm1 : ((1 + σ_R ^ 2) / (2 * σ_R ^ 2)) *
        (inducedMatNorm normR' (matAct P_R (fun i ↦ xk i - xbar))) ^ 2 ≤
        ((1 + σ_R ^ 2) / 2) * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
      have h1 := (inducedMatNorm_matAct_le hnormR' P_R (fun i ↦ xk i - xbar)).trans
        (mul_le_mul_of_nonneg_right hop_PR (inducedMatNorm_nonneg _ _))
      have hsq : (inducedMatNorm normR' (matAct P_R (fun i ↦ xk i - xbar))) ^ 2 ≤
          σ_R ^ 2 * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
        nlinarith [inducedMatNorm_nonneg normR' (matAct P_R (fun i ↦ xk i - xbar)),
          inducedMatNorm_nonneg normR' (fun i ↦ xk i - xbar)]
      calc
        ((1 + σ_R ^ 2) / (2 * σ_R ^ 2)) *
            (inducedMatNorm normR' (matAct P_R (fun i ↦ xk i - xbar))) ^ 2 ≤
          ((1 + σ_R ^ 2) / (2 * σ_R ^ 2)) *
            (σ_R ^ 2 * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2) := by gcongr
        _ = ((1 + σ_R ^ 2) / 2) * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
            field_simp [hσR_pos.ne']
    have hratio : ((1 + σ_R ^ 2) / (2 * σ_R ^ 2)) / ((1 + σ_R ^ 2) / (2 * σ_R ^ 2) - 1) =
        (1 + σ_R ^ 2) / (1 - σ_R ^ 2) := by
      have hden : (1 + σ_R ^ 2) / (2 * σ_R ^ 2) - 1 = (1 - σ_R ^ 2) / (2 * σ_R ^ 2) := by
        field_simp [hσR_pos.ne']; ring
      rw [hden, div_div_div_cancel_right₀ (by positivity)]
    have hratio_le : (1 + σ_R ^ 2) / (1 - σ_R ^ 2) ≤ 2 / (1 - σ_R ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hσR_sq_lt1).le
    have hterm2_base : (inducedMatNorm normR'
        (matAct P_R (η • matAct (stateProjMatrix n) ytk))) ^ 2 ≤
        σ_R ^ 2 * η ^ 2 * (inducedMatNorm normR' (matAct (stateProjMatrix n) ytk)) ^ 2 := by
      have h1 := (inducedMatNorm_matAct_le hnormR' P_R (η • matAct (stateProjMatrix n) ytk)).trans
        (mul_le_mul_of_nonneg_right hop_PR (inducedMatNorm_nonneg _ _))
      have hsm : inducedMatNorm normR' (η • matAct (stateProjMatrix n) ytk) =
          η * inducedMatNorm normR' (matAct (stateProjMatrix n) ytk) := by
        rw [inducedMatNorm_def, inducedMatNorm_def]
        have hcol (r : Fin p) :
            normR' (fun i ↦ ((η • matAct (stateProjMatrix n) ytk) i).ofLp r) =
            η * normR' (fun i ↦ (matAct (stateProjMatrix n) ytk i).ofLp r) := by
          have hvec : (fun i ↦ ((η • matAct (stateProjMatrix n) ytk) i).ofLp r) =
              η • (fun i ↦ (matAct (stateProjMatrix n) ytk i).ofLp r) := by
            ext i; simp
          rw [hvec, hnormR'.smul, abs_of_pos hη0]
        simp_rw [hcol, mul_pow, ← Finset.mul_sum]
        rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη0.le]
      rw [hsm] at h1
      nlinarith [inducedMatNorm_nonneg normR' (matAct P_R (η • matAct (stateProjMatrix n) ytk)),
        inducedMatNorm_nonneg normR' (matAct (stateProjMatrix n) ytk)]
    have hTy_split : (inducedMatNorm normR' (matAct (stateProjMatrix n) ytk)) ^ 2 ≤
        2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 * ‖avgGradTrack ytk‖ ^ 2 +
        2 * δ_RC * (sdOpNormT normR' normC') ^ 2 *
          (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2 := by
      have heq_split : matAct (stateProjMatrix n) ytk =
          (fun i : Fin n ↦ v (Sum.inl i) • avgGradTrack ytk) +
          matAct (stateProjMatrix n) (fun a ↦ ytk a - v a • avgGradTrack ytk) := by
        funext i; rw [Pi.add_apply, matAct_stateProjMatrix, matAct_stateProjMatrix]; abel
      rw [heq_split]
      have h2 := inducedMatNorm_add_sq_le hnormR'
        (fun i : Fin n ↦ v (Sum.inl i) • avgGradTrack ytk)
        (matAct (stateProjMatrix n) (fun a ↦ ytk a - v a • avgGradTrack ytk))
        (by norm_num : (1 : ℝ) < 2)
      norm_num at h2
      rw [inducedMatNorm_rankOne_eq hnormR', mul_pow] at h2
      have hT_le := (inducedMatNorm_matAct_le₂ hnormR' hnormC' (stateProjMatrix n)
        (fun a ↦ ytk a - v a • avgGradTrack ytk)).trans
        (mul_le_mul_of_nonneg_right hop_T_le (inducedMatNorm_nonneg _ _))
      have hT_sq : (inducedMatNorm normR'
          (matAct (stateProjMatrix n) (fun a ↦ ytk a - v a • avgGradTrack ytk))) ^ 2 ≤
          δ_RC * (sdOpNormT normR' normC') ^ 2 *
            (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2 := by
        have h1 : (inducedMatNorm normR'
            (matAct (stateProjMatrix n) (fun a ↦ ytk a - v a • avgGradTrack ytk))) ^ 2 ≤
            (sdOpNormT normR' normC') ^ 2 *
              (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2 := by
          have hT_nn : 0 ≤ sdOpNormT normR' normC' := by
            rw [sdOpNormT_def]; exact inducedOpNorm₂_nonneg hnormR' hnormC' _
          nlinarith [inducedMatNorm_nonneg normR'
            (matAct (stateProjMatrix n) (fun a ↦ ytk a - v a • avgGradTrack ytk)),
            inducedMatNorm_nonneg normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)]
        have hδ_le : (sdOpNormT normR' normC') ^ 2 ≤ δ_RC * (sdOpNormT normR' normC') ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) hδRC
        exact h1.trans (mul_le_mul_of_nonneg_right hδ_le (sq_nonneg _))
      linarith
    have hR_le := norm_l2Vec_le_of_eqv hR'_low (fun i ↦ xk i - xbar)
    have hR_sq : (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 ≤
        (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
      nlinarith [inducedMatNorm_nonneg l2VecNorm (fun i ↦ xk i - xbar)]
    rw [hratio] at htri
    have hterm2_bd : (inducedMatNorm normR'
        (matAct P_R (η • matAct (stateProjMatrix n) ytk))) ^ 2 ≤
        σ_R ^ 2 * η ^ 2 *
          (2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 * ‖avgGradTrack ytk‖ ^ 2 +
            2 * δ_RC * (sdOpNormT normR' normC') ^ 2 *
              (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2) :=
      hterm2_base.trans (mul_le_mul_of_nonneg_left hTy_split (by positivity))
    have hcomb : (inducedMatNorm normR' (matAct P_R (fun i ↦ xk i - xbar) +
        -(matAct P_R (η • matAct (stateProjMatrix n) ytk)))) ^ 2 ≤
        ((1 + σ_R ^ 2) / 2) * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 +
        (2 / (1 - σ_R ^ 2)) * (σ_R ^ 2 * η ^ 2 *
          (2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 * ‖avgGradTrack ytk‖ ^ 2 +
            2 * δ_RC * (sdOpNormT normR' normC') ^ 2 *
              (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2)) := by
      have hstep1 : (2 / (1 - σ_R ^ 2)) *
          (inducedMatNorm normR' (matAct P_R (η • matAct (stateProjMatrix n) ytk))) ^ 2 ≤
          (2 / (1 - σ_R ^ 2)) * (σ_R ^ 2 * η ^ 2 *
            (2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 * ‖avgGradTrack ytk‖ ^ 2 +
              2 * δ_RC * (sdOpNormT normR' normC') ^ 2 *
                (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hterm2_bd (by positivity)
      have hstep2 : ((1 + σ_R ^ 2) / (1 - σ_R ^ 2)) *
          (inducedMatNorm normR' (matAct P_R (η • matAct (stateProjMatrix n) ytk))) ^ 2 ≤
          (2 / (1 - σ_R ^ 2)) *
          (inducedMatNorm normR' (matAct P_R (η • matAct (stateProjMatrix n) ytk))) ^ 2 :=
        mul_le_mul_of_nonneg_right hratio_le (sq_nonneg _)
      linarith
    dsimp only [xbar] at hcomb hR_sq
    exact sdLyap_row1_alg_helper
      (sub_pos.mpr hσR_sq_lt1) hn_pos hδR2 hR_sq (sq_nonneg _)
      (sdConst4_def L σ_R δ_R2 normR' v)
      (sdConst5_def L σ_R δ_R2 normR' v)
      (sdConst6_def σ_R δ_RC normR' normC')
      rfl hcomb

/-- Conditional step bound for row 1 (`𝔼[‖x_{k+1} - 1_n x̄_{k+1}‖_{R'}² | ℱ_k]`) in Lemma 9
(`\label{mainl}`, Appendix A `(40)`–`(41)`, `\label{bary}`, `\label{c2}`). -/
lemma sdLyap_row1_cond {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hR : R ∈ Matrix.rowStochastic ℝ (Fin n))
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    {u : Fin n → ℝ} (huR : ∀ j, ∑ i, u i * R i j = u j) (huSum : ∑ i, u i = n)
    {v : Fin n ⊕ Fin n → ℝ} {η : ℝ} (hη0 : 0 < η)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    (hR'_low : ∀ x, l2VecNorm x ≤ normR' x)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    {σ_R δ_R2 δ_RC : ℝ} (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC)
    (hcontrR : ∀ x : Fin n → ℝ,
      normR' ((R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤ σ_R * normR' x)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) :
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    let S := noiseStepMeasure (p := p) θ
    ∫ w : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) (k + 1) 1 ∂S ≤
      sdConst4 L σ_R δ_R2 normR' v * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 +
      ((1 + σ_R ^ 2) / 2 + sdConst5 L σ_R δ_R2 normR' v * η ^ 2) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
      sdConst6 σ_R δ_RC normR' normC' * η ^ 2 * ∫ w : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) k 2 ∂S +
      sdConst7 n p σ_R δ_R2 normR' v * η ^ 2 * θbar ^ 2 := by
  dsimp only
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  set S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
  set xbar := weightedAvgX u xk
  have hpoint (w : StepVec n p) :=
    sdLyap_row1_pointwise (Ctilde := Ctilde) (α := α) (β := β) (v := v)
      hCost hR huR huSum hη0 x₀ y₀α y₀β hnormR' hR'_low
      hnormC' hσR0 hσR1 hδR2 hδRC hcontrR ξ_past k w
  have hint_lhs := integrable_sdLyapVec_upd1 hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
    u v hθ ξ_past k (k + 1) 1
  have hint_y2 := integrable_sdLyapVec_upd1 hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
    u v hθ ξ_past k k 2
  have hint_ybar : Integrable (fun w : StepVec n p ↦
      ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
        (Function.update ξ_past k w) k)‖ ^ 2) S := by
    have hdom : Integrable (fun w : StepVec n p ↦
        2 * ‖(1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)‖ ^ 2 +
        2 * (1 / (n : ℝ)) ^ 2 * (n : ℝ) * ∑ i : Fin n, ‖w i‖ ^ 2) S :=
      (integrable_const _).add ((integrable_finsetSum fun i _ ↦
        integrable_noiseStep_norm_sq hθ i).const_mul _)
    refine hdom.mono' (by
      have hm1 := measurable_sdPushPullTraj_aux R Ctilde α β hCost.measurable_grad η x₀ y₀α y₀β
        (k + 1)
      have hm0 := measurable_sdPushPullTraj_aux R Ctilde α β hCost.measurable_grad η x₀ y₀α y₀β k
      have hmyt : Measurable (fun w : StepVec n p ↦
          gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k) := by
        have hmyt0 : Measurable (fun ξ : ℕ → StepVec n p ↦
            gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k) :=
          Measurable.of_eval fun a ↦ match a with
            | Sum.inl j =>
              ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hm1))).sub
                ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hm0)))
            | Sum.inr j =>
              ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp hm1))).sub
                ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp hm0)))
        exact hmyt0.comp (measurable_update ξ_past)
      exact (((Finset.measurable_sum Finset.univ fun a _ ↦
        (measurable_pi_apply a).comp hmyt).const_smul
        (1 / (n : ℝ))).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hxk_eq : (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β
        (Function.update ξ_past k w) k).1 = xk :=
      congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
        fun t ht ↦ Function.update_of_ne ht.ne w ξ_past)
    rw [avgGradTrack_def,
      avgGradTrack_eq (R := R) hC g η x₀ y₀α y₀β (Function.update ξ_past k w) k,
      hxk_eq, Function.update_self]
    have htri := norm_add_le ((1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i))
      ((1 / (n : ℝ)) • ∑ i : Fin n, w i)
    have hsum : ‖(1 / (n : ℝ)) • ∑ i : Fin n, w i‖ ^ 2 ≤
        (1 / (n : ℝ)) ^ 2 * (n : ℝ) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hraw := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖w i‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hraw
      have hsq2 : (∑ i : Fin n, ‖w i‖) ^ 2 ≤
          (Real.sqrt n * Real.sqrt (∑ i : Fin n, ‖w i‖ ^ 2)) ^ 2 := by
        nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ norm_nonneg (w i)),
          Real.sqrt_nonneg n, Real.sqrt_nonneg (∑ i : Fin n, ‖w i‖ ^ 2)]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hsq2
      nlinarith [norm_sum_le (Finset.univ : Finset (Fin n)) w,
        norm_nonneg (∑ i : Fin n, w i)]
    have hsq : ‖(1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i) + (1 / (n : ℝ)) • ∑ i : Fin n, w i‖ ^ 2 ≤
        (‖(1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)‖ + ‖(1 / (n : ℝ)) • ∑ i : Fin n, w i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hsq, sq_nonneg (‖(1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)‖ -
      ‖(1 / (n : ℝ)) • ∑ i : Fin n, w i‖)]
  set B_coef := (4 * σ_R ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 /
    (1 - σ_R ^ 2)) * η ^ 2
  have hint_c0 : Integrable (fun _ : StepVec n p ↦
      sdConst4 L σ_R δ_R2 normR' v * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0) S :=
    integrable_const _
  have hint_c1 : Integrable (fun _ : StepVec n p ↦
      ((1 + σ_R ^ 2) / 2 + sdConst5 L σ_R δ_R2 normR' v * η ^ 2) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1) S :=
    integrable_const _
  have hint_c2 : Integrable (fun w : StepVec n p ↦
      sdConst6 σ_R δ_RC normR' normC' * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w) k 2) S :=
    hint_y2.const_mul _
  have hint_cb : Integrable (fun w : StepVec n p ↦
      B_coef * ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
        (Function.update ξ_past k w) k)‖ ^ 2) S :=
    hint_ybar.const_mul _
  have hint_subc : Integrable (fun _ : StepVec n p ↦
      B_coef * (2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2 +
        (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2)) S :=
    integrable_const _
  have hint_rhs1 := ((hint_c0.add hint_c1).add hint_c2).add hint_cb
  have hint_sub := integral_sub hint_rhs1 hint_subc
  have hint_a1 := integral_add ((hint_c0.add hint_c1).add hint_c2) hint_cb
  have hint_a2 := integral_add (hint_c0.add hint_c1) hint_c2
  have hint_a3 := integral_add hint_c0 hint_c1
  simp only [Pi.add_apply] at hint_sub hint_a1 hint_a2 hint_a3
  refine (integral_mono hint_lhs (hint_rhs1.sub hint_subc) (fun w ↦ hpoint w)).trans ?_
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [hint_sub, hint_a1, hint_a2, hint_a3]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, integral_const_mul]
  have hybar_le := integral_avgGradTrack_sq_le hCost (R := R) hC u η x₀ y₀α y₀β hθ ξ_past k
  have hcoef_nn : 0 ≤ B_coef := by
    have : 0 < 1 - σ_R ^ 2 := by nlinarith
    have := hnormR'.nonneg (fun i ↦ v (Sum.inl i))
    dsimp only [B_coef]; positivity
  have hmul := mul_le_mul_of_nonneg_left hybar_le hcoef_nn
  have hc7_eq : B_coef * (2 * (p : ℝ) * θbar ^ 2 / (n : ℝ)) =
      sdConst7 n p σ_R δ_R2 normR' v * η ^ 2 * θbar ^ 2 := by
    dsimp only [B_coef]; rw [sdConst7_def]; field_simp [hn_pos.ne']; ring
  have hmul' : B_coef * (∫ w : StepVec n p,
        ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
          (Function.update ξ_past k w) k)‖ ^ 2 ∂S) -
      B_coef * (2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2 +
        (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2) ≤
      sdConst7 n p σ_R δ_R2 normR' v * η ^ 2 * θbar ^ 2 := by
    calc
      B_coef * (∫ w : StepVec n p,
          ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
            (Function.update ξ_past k w) k)‖ ^ 2 ∂S) -
          B_coef * (2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2 +
            (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2) ≤
        B_coef * (2 * (p : ℝ) * θbar ^ 2 / (n : ℝ) +
            (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 +
            2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2) -
          B_coef * (2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2 +
            (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2) :=
          sub_le_sub_right hmul _
      _ = B_coef * (2 * (p : ℝ) * θbar ^ 2 / (n : ℝ)) := by ring
      _ = sdConst7 n p σ_R δ_R2 normR' v * η ^ 2 * θbar ^ 2 := hc7_eq
  linarith only [hmul']

end Row1


end Papers.arxiv_2107_04370
