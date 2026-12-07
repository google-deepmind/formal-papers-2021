module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshang Hu, Xiaojuan Li, Xinpeng Li, "A
   note on the convergence rate of Peng's law of large numbers under sublinear expectations",
   arXiv:2107.02465, https://arxiv.org/abs/2107.02465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02465.ConvergenceRate

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Upper-Variance Specialization and Quadratic Distance Bounds

This module formalizes Eq. (9), Corollary 3.1, and Remark 3.1 of Hu, Li, and Li
(`arXiv:2107.02465`).

## Main declarations

* `Papers.«arxiv-2107.02465».integral_sub_condExp_sq_le`: conditional variance and credal upper
  variance comparison (Eq. (9)).
* `Papers.«arxiv-2107.02465».integral_sub_condExp_sq_le_walley`: conditional variance and
  Walley's upper variance comparison (Eq. (9)).
* `Papers.«arxiv-2107.02465».credalUpperVariance_le_walleyUpperVariance`: comparison between
  credal and Walley upper variances.
* `Papers.«arxiv-2107.02465».convergence_rate_sublinear_lln_sq` and
  `Papers.«arxiv-2107.02465».sup_convergence_rate_sublinear_lln_sq`: `L^2` upper-variance
  convergence rate corollary (Corollary 3.1).
* `Papers.«arxiv-2107.02465».remark_r1_credal_bound`: credal quadratic interval-distance bound
  (first display of Remark 3.1).
* `Papers.«arxiv-2107.02465».remark_r1_sublinear_bound_of_ui`: repaired sublinear quadratic
  interval-distance bound under Peng's quadratic uniform integrability condition (second display
  of Remark 3.1).

## Source correspondence

* Eq. (9): `integral_sub_condExp_sq_le`, `integral_sub_condExp_sq_le_walley`.
* Corollary 3.1: `convergence_rate_sublinear_lln_sq`,
  `sup_convergence_rate_sublinear_lln_sq`.
* Remark 3.1: `remark_r1_credal_bound`, `remark_r1_sublinear_bound_of_ui`.

## Formalization notes

* Remark 3.1 (second display): the inequality
  `𝔼̂[d_{[μ_lo, μ_hi]}^2(S_n / n)] ≤ σ̄^2 / n` does not hold under the stated hypotheses of
  Corollary 3.1 alone without quadratic uniform integrability (see
  `Papers.«arxiv-2107.02465».Counterexample` and `README.md#formalization-notes`). It is
  proved in `remark_r1_sublinear_bound_of_ui` under Peng's quadratic uniform integrability
  assumption.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2107_02465

/-! ### 1. Positive-part membership and quadratic moment helpers -/

section QuadraticHelpers

/-- Membership of `ω ↦ max (Z ω) 0` in `S.carrier` via `max u 0 = (1/2) * (u + |u|)`. -/
theorem max_zero_mem {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {Z : Ω → ℝ} (hZ : Z ∈ S.carrier) :
    (fun ω ↦ max (Z ω) 0) ∈ S.carrier := by
  have heq : (fun ω ↦ max (Z ω) 0) =
      (1 / 2 : ℝ) • (Z + fun ω ↦ |Z ω|) := by
    ext ω
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rcases le_total (Z ω) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [heq]
  exact S.carrier.smul_mem (1 / 2) (S.carrier.add_mem hZ (hS.abs_mem hZ))

private lemma abs_clampR_le_abs {N : ℝ} (hN : 0 ≤ N) (x : ℝ) : |clampR N x| ≤ |x| := by
  rcases le_or_gt |x| N with hx | hx
  · rw [clampR_eq_self hx]
  · exact (abs_clampR_le hN x).trans hx.le

private lemma isBoundedLipschitz_clampSq (N : ℕ) (μ : ℝ) :
    IsBoundedLipschitz (fun x : Fin 1 → ℝ ↦ (clampR N (x 0 - μ)) ^ 2) := by
  refine ⟨⟨(N : ℝ) ^ 2, fun x ↦ ?_⟩,
      ⟨2 * (N : ℝ), by positivity, fun x y ↦ ?_⟩⟩
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((abs_clampR_le (Nat.cast_nonneg N) (x 0 - μ)).trans (le_abs_self _))
  · have hlip := abs_clampR_sub_clampR_le (N : ℝ) (x 0 - μ) (y 0 - μ)
    have ha := abs_clampR_le (Nat.cast_nonneg N) (x 0 - μ)
    have hb := abs_clampR_le (Nat.cast_nonneg N) (y 0 - μ)
    have hdiff : (clampR N (x 0 - μ)) ^ 2 - (clampR N (y 0 - μ)) ^ 2 =
        (clampR N (x 0 - μ) + clampR N (y 0 - μ)) *
          (clampR N (x 0 - μ) - clampR N (y 0 - μ)) := by ring
    dsimp only
    rw [hdiff, abs_mul]
    have hsum : |clampR N (x 0 - μ) + clampR N (y 0 - μ)| ≤ 2 * (N : ℝ) :=
      (abs_add_le _ _).trans (by linarith)
    have hxy : |(x 0 - μ) - (y 0 - μ)| ≤ dist x y := by
      have heq : (x 0 - μ) - (y 0 - μ) = x 0 - y 0 := by ring
      rw [heq, ← Real.dist_eq]
      exact dist_le_pi_dist x y 0
    calc |clampR N (x 0 - μ) + clampR N (y 0 - μ)| *
            |clampR N (x 0 - μ) - clampR N (y 0 - μ)|
        ≤ (2 * (N : ℝ)) * |(x 0 - μ) - (y 0 - μ)| :=
          mul_le_mul hsum hlip (abs_nonneg _) (by positivity)
      _ ≤ (2 * (N : ℝ)) * dist x y :=
          mul_le_mul_of_nonneg_left hxy (by positivity)

private lemma integral_sq_sub_const_le {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {X : Ω → ℝ} (hX : X ∈ S.carrier)
    (hX2 : (fun ω ↦ |X ω| ^ (2 : ℝ)) ∈ S.carrier)
    {P : ProbabilityMeasure (Fin 1 → ℝ)}
    (hP : P ∈ credalSet S (fun _ : Fin 1 ↦ X)) (μ : ℝ) :
    ∫ x : Fin 1 → ℝ, (x 0 - μ) ^ 2 ∂(P : Measure (Fin 1 → ℝ)) ≤
      S.expect ⟨fun ω ↦ |X ω - μ| ^ (2 : ℝ), sq_sub_const_mem hS hX hX2 μ⟩ := by
  let ν : Measure (Fin 1 → ℝ) := (P : Measure (Fin 1 → ℝ))
  have hP_rpow : Integrable (fun x : Fin 1 → ℝ ↦ |x 0| ^ (2 : ℝ)) ν :=
    (integrable_abs_coordRV_rpow_of_mem_credalSet hS (X := fun _ : Fin 1 ↦ X)
      (fun _ ↦ hX) hP 0 (by norm_num) hX2).1
  have hP_int : Integrable (fun x : Fin 1 → ℝ ↦ x 0) ν :=
    (integrable_and_integral_le_of_isLipschitz hS (X := fun _ : Fin 1 ↦ X)
      (fun _ ↦ hX) hP (by norm_num : (1 : ℝ) < 2) (fun _ ↦ hX2)
      ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩ hX).1
  have hbound_int : Integrable (fun x : Fin 1 → ℝ ↦ (x 0 - μ) ^ 2) ν := by
    have heq : (fun x : Fin 1 → ℝ ↦ (x 0 - μ) ^ 2) =
        fun x : Fin 1 → ℝ ↦ (|x 0| ^ (2 : ℝ) - 2 * μ * x 0) + μ ^ 2 := by
      ext x; rw [Real.rpow_two, sq_abs]; ring
    have hint : Integrable (fun x : Fin 1 → ℝ ↦ |x 0| ^ (2 : ℝ) - 2 * μ * x 0) ν :=
      hP_rpow.sub (hP_int.const_mul (2 * μ))
    rw [heq]
    exact hint.add (integrable_const (μ ^ 2))
  let F : ℕ → (Fin 1 → ℝ) → ℝ := fun N x ↦ (clampR N (x 0 - μ)) ^ 2
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) ν :=
    fun N ↦ (isBoundedLipschitz_clampSq N μ).continuous.aestronglyMeasurable
  have hF_bound : ∀ N, ∀ᵐ x ∂ν, ‖F N x‖ ≤ (x 0 - μ) ^ 2 := fun N ↦
    ae_of_all ν fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (abs_clampR_le_abs (Nat.cast_nonneg N) (x 0 - μ))
  have hF_lim : ∀ᵐ x ∂ν, Tendsto (fun N ↦ F N x) atTop (𝓝 ((x 0 - μ) ^ 2)) :=
    ae_of_all ν fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge |x 0 - μ|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hk' : |x 0 - μ| ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
      dsimp only [F]
      rw [clampR_eq_self hk']
  have htend := tendsto_integral_of_dominated_convergence (fun x : Fin 1 → ℝ ↦ (x 0 - μ) ^ 2)
    hF_meas hbound_int hF_bound hF_lim
  have hN_le : ∀ N : ℕ, ∫ x : Fin 1 → ℝ, F N x ∂ν ≤
      S.expect ⟨fun ω ↦ |X ω - μ| ^ (2 : ℝ), sq_sub_const_mem hS hX hX2 μ⟩ := fun N ↦ by
    have hbl := isBoundedLipschitz_clampSq N μ
    have hmem : (fun ω ↦ F N (fun _ : Fin 1 ↦ X ω)) ∈ S.carrier :=
      hS.comp_mem hbl (fun _ ↦ hX)
    have hcred := integral_le_of_mem_credalSet hS (X := fun _ : Fin 1 ↦ X) (fun _ ↦ hX) hP hbl
    refine hcred.trans (hS.mono fun ω ↦ ?_)
    change (clampR N (X ω - μ)) ^ 2 ≤ |X ω - μ| ^ (2 : ℝ)
    rw [Real.rpow_two, sq_abs]
    exact sq_le_sq.mpr (abs_clampR_le_abs (Nat.cast_nonneg N) (X ω - μ))
  exact le_of_tendsto htend (Eventually.of_forall hN_le)

private lemma credalSet_unit_congr {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {X Y : Ω → ℝ} (hX : X ∈ S.carrier) (hY : Y ∈ S.carrier)
    (hXY : IdenticallyDistributed S X Y) :
    credalSet S (fun _ : Fin 1 ↦ X) = credalSet S (fun _ : Fin 1 ↦ Y) := by
  ext P
  constructor <;> intro hP φ hφ hmem
  · let g : ℝ → ℝ := fun t ↦ φ (fun _ : Fin 1 ↦ t)
    have hg : IsBoundedLipschitz g := by
      obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
      refine ⟨⟨B, fun t ↦ hB _⟩, ⟨L, hL0, fun s t ↦ ?_⟩⟩
      refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [dist_pi_le_iff dist_nonneg]
      intro _; rfl
    have hmemX : (fun ω ↦ g (X ω)) ∈ S.carrier := hS.comp_one_mem hg hX
    have hmemY : (fun ω ↦ g (Y ω)) ∈ S.carrier := hmem
    exact (hP φ hφ hmemX).trans_eq (hXY g hg hmemX hmemY)
  · let g : ℝ → ℝ := fun t ↦ φ (fun _ : Fin 1 ↦ t)
    have hg : IsBoundedLipschitz g := by
      obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
      refine ⟨⟨B, fun t ↦ hB _⟩, ⟨L, hL0, fun s t ↦ ?_⟩⟩
      refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [dist_pi_le_iff dist_nonneg]
      intro _; rfl
    have hmemX : (fun ω ↦ g (X ω)) ∈ S.carrier := hmem
    have hmemY : (fun ω ↦ g (Y ω)) ∈ S.carrier := hS.comp_one_mem hg hY
    exact (hP φ hφ hmemY).trans_eq (hXY g hg hmemX hmemY).symm

private lemma ident_mean_hi {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    {μHi : ℝ} (hmean_hi : S.expect ⟨X 0, hX 0⟩ = μHi)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier) (i : ℕ) :
    S.expect ⟨X i, hX i⟩ = μHi := by
  obtain ⟨P₁, hP₁_mem, hP₁_eq⟩ := expect_eq_max_integral_of_isLipschitz hS hcomp
    (X := fun _ : Fin 1 ↦ X i) (fun _ ↦ hX i) (by norm_num : (1 : ℝ) < 2) (fun _ ↦ hX2 i)
    ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
  have hP₁_mem' : P₁ ∈ credalSet S (fun _ : Fin 1 ↦ X 0) :=
    credalSet_unit_congr hS (hX i) (hX 0) (hX_id i) ▸ hP₁_mem
  obtain ⟨_, h1_le⟩ := integrable_and_integral_le_of_isLipschitz hS
    (X := fun _ : Fin 1 ↦ X 0) (fun _ ↦ hX 0) hP₁_mem' (by norm_num : (1 : ℝ) < 2)
    (fun _ ↦ hX2 0) ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
    (hX 0)
  have hle1 : S.expect ⟨X i, hX i⟩ ≤ μHi := hmean_hi ▸ (hP₁_eq.trans_le h1_le)
  obtain ⟨P₀, hP₀_mem, hP₀_eq⟩ := expect_eq_max_integral_of_isLipschitz hS hcomp
    (X := fun _ : Fin 1 ↦ X 0) (fun _ ↦ hX 0) (by norm_num : (1 : ℝ) < 2) (fun _ ↦ hX2 0)
    ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
  have hP₀_mem' : P₀ ∈ credalSet S (fun _ : Fin 1 ↦ X i) :=
    credalSet_unit_congr hS (hX i) (hX 0) (hX_id i) ▸ hP₀_mem
  obtain ⟨_, h0_le⟩ := integrable_and_integral_le_of_isLipschitz hS
    (X := fun _ : Fin 1 ↦ X i) (fun _ ↦ hX i) hP₀_mem' (by norm_num : (1 : ℝ) < 2)
    (fun _ ↦ hX2 i) ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
    (hX i)
  have hle0 : μHi ≤ S.expect ⟨X i, hX i⟩ := hmean_hi ▸ (hP₀_eq.trans_le h0_le)
  exact le_antisymm hle1 hle0

private lemma ident_mean_lo {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    {μLo : ℝ} (hmean_lo : -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ = μLo)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier) (i : ℕ) :
    -S.expect ⟨fun ω ↦ -X i ω, S.carrier.neg_mem (hX i)⟩ = μLo := by
  have hneg_id : IdenticallyDistributed S (fun ω ↦ -X i ω) (fun ω ↦ -X 0 ω) := by
    intro φ₁ hφ₁ hXi hX0
    obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ₁
    exact hX_id i (fun t ↦ φ₁ (-t))
      ⟨⟨B, fun t ↦ hB (-t)⟩,
       ⟨L, hL0, fun s t ↦ by simpa [Real.dist_eq, abs_neg] using hL (-s) (-t)⟩⟩ hXi hX0
  obtain ⟨P₁, hP₁_mem, hP₁_eq⟩ := expect_eq_max_integral_of_isLipschitz hS hcomp
    (X := fun (_ : Fin 1) ω ↦ -X i ω) (fun _ ↦ S.carrier.neg_mem (hX i))
    (by norm_num : (1 : ℝ) < 2)
    (fun _ ↦ by simpa only [abs_neg] using hX2 i)
    ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
  have hP₁_mem' : P₁ ∈ credalSet S (fun (_ : Fin 1) ω ↦ -X 0 ω) :=
    credalSet_unit_congr hS (S.carrier.neg_mem (hX i)) (S.carrier.neg_mem (hX 0)) hneg_id ▸ hP₁_mem
  obtain ⟨_, h1_le⟩ := integrable_and_integral_le_of_isLipschitz hS
    (X := fun (_ : Fin 1) ω ↦ -X 0 ω) (fun _ ↦ S.carrier.neg_mem (hX 0))
    hP₁_mem' (by norm_num : (1 : ℝ) < 2)
    (fun _ ↦ by simpa only [abs_neg] using hX2 0)
    ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
    (S.carrier.neg_mem (hX 0))
  obtain ⟨P₀, hP₀_mem, hP₀_eq⟩ := expect_eq_max_integral_of_isLipschitz hS hcomp
    (X := fun (_ : Fin 1) ω ↦ -X 0 ω) (fun _ ↦ S.carrier.neg_mem (hX 0))
    (by norm_num : (1 : ℝ) < 2)
    (fun _ ↦ by simpa only [abs_neg] using hX2 0)
    ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
  have hP₀_mem' : P₀ ∈ credalSet S (fun (_ : Fin 1) ω ↦ -X i ω) :=
    credalSet_unit_congr hS (S.carrier.neg_mem (hX i)) (S.carrier.neg_mem (hX 0)) hneg_id ▸ hP₀_mem
  obtain ⟨_, h0_le⟩ := integrable_and_integral_le_of_isLipschitz hS
    (X := fun (_ : Fin 1) ω ↦ -X i ω) (fun _ ↦ S.carrier.neg_mem (hX i))
    hP₀_mem' (by norm_num : (1 : ℝ) < 2)
    (fun _ ↦ by simpa only [abs_neg] using hX2 i)
    ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
    (S.carrier.neg_mem (hX i))
  have heq_pos : S.expect ⟨fun ω ↦ -X i ω, S.carrier.neg_mem (hX i)⟩ =
      S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ :=
    le_antisymm (hP₁_eq.trans_le h1_le) (hP₀_eq.trans_le h0_le)
  rw [heq_pos, hmean_lo]

private lemma integrable_abs_sum_sub_sq {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Fin n → ℝ)}
    {f g : Fin n → (Fin n → ℝ) → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) (hg_meas : ∀ i, StronglyMeasurable (g i))
    (hf_sq : ∀ i, Integrable (fun x ↦ |f i x| ^ (2 : ℝ)) μ)
    (hg_sq : ∀ i, Integrable (fun x ↦ |g i x| ^ (2 : ℝ)) μ) :
    Integrable (fun x ↦ |∑ i : Fin n, (f i x - g i x)| ^ (2 : ℝ)) μ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcont : Continuous (fun y : ℝ ↦ |y| ^ (2 : ℝ)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hterm_sq : ∀ i : Fin n, Integrable (fun x ↦ |f i x - g i x| ^ (2 : ℝ)) μ := fun i ↦ by
    refine (((hf_sq i).add (hg_sq i)).const_mul (2 : ℝ)).mono'
      (hcont.measurable.comp ((hf_meas i).sub (hg_meas i).measurable)).aestronglyMeasurable
      (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have h := abs_sub_rpow_le_two_rpow_mul (f i x) (g i x) 2 (by norm_num)
    rwa [show (2 - 1 : ℝ) = 1 by ring, Real.rpow_one] at h
  have hsum_meas : Measurable (fun x ↦ ∑ i : Fin n, (f i x - g i x)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (hf_meas i).sub (hg_meas i).measurable
  refine (((integrable_finsetSum Finset.univ fun i _ ↦ hterm_sq i).const_mul
      (n : ℝ)).mono' (hcont.measurable.comp hsum_meas).aestronglyMeasurable
      (ae_of_all μ fun x ↦ ?_))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hpow_mean := Real.rpow_arith_mean_le_arith_mean_rpow
    (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ) / (n : ℝ))
    (fun i ↦ |f i x - g i x|) (fun _ _ ↦ by positivity)
    (by simp [hn_pos.ne']) (fun _ _ ↦ abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)
  have h1 : (∑ i : Fin n, (1 : ℝ) / (n : ℝ) * |f i x - g i x|) ^ (2 : ℝ) =
      (∑ i : Fin n, |f i x - g i x|) ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
    rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_one_div,
      Real.div_rpow (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) hn_pos.le]
  have h2 : (∑ i : Fin n, (1 : ℝ) / (n : ℝ) * |f i x - g i x| ^ (2 : ℝ)) =
      (∑ i : Fin n, |f i x - g i x| ^ (2 : ℝ)) / (n : ℝ) := by
    rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_one_div]
  rw [h1, h2] at hpow_mean
  have h3 : (∑ i : Fin n, |f i x - g i x|) ^ (2 : ℝ) ≤
      (n : ℝ) * ∑ i : Fin n, |f i x - g i x| ^ (2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hpow_mean (Real.rpow_nonneg hn_pos.le 2)
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos 2).ne'] at hmul
    have hpow_div : (n : ℝ) ^ (2 : ℝ) / (n : ℝ) = (n : ℝ) := by
      rw [Real.rpow_two, sq, mul_div_cancel_right₀ _ hn_pos.ne']
    calc (∑ i : Fin n, |f i x - g i x|) ^ (2 : ℝ)
        ≤ (∑ i : Fin n, |f i x - g i x| ^ (2 : ℝ)) / (n : ℝ) * (n : ℝ) ^ (2 : ℝ) := hmul
      _ = ((n : ℝ) ^ (2 : ℝ) / (n : ℝ)) * ∑ i : Fin n, |f i x - g i x| ^ (2 : ℝ) := by ring
      _ = (n : ℝ) * ∑ i : Fin n, |f i x - g i x| ^ (2 : ℝ) := by rw [hpow_div]
  exact (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _)
    (by norm_num)).trans h3

private lemma condAvg_mem_Icc_ae {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    {μLo μHi : ℝ}
    (hmean_lo : -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ = μLo)
    (hmean_hi : S.expect ⟨X 0, hX 0⟩ = μHi)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier)
    {n : ℕ} (hn : 1 ≤ n) {P : ProbabilityMeasure (Fin n → ℝ)}
    (hP : P ∈ credalSet S (fun (i : Fin n) ω ↦ X i.1 ω)) :
    ∀ᵐ x ∂(P : Measure (Fin n → ℝ)),
      (∑ i : Fin n, (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] x) /
        (n : ℝ) ∈ Set.Icc μLo μHi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmean_hi_i : ∀ i, S.expect ⟨X i, hX i⟩ = μHi :=
    ident_mean_hi hS hcomp hX hX_id hmean_hi hX2
  have hmean_lo_i : ∀ i, -S.expect ⟨fun ω ↦ -X i ω, S.carrier.neg_mem (hX i)⟩ = μLo :=
    ident_mean_lo hS hcomp hX hX_id hmean_lo hX2
  have hcondMean_Icc : ∀ i : Fin n, ∀ᵐ x ∂(P : Measure (Fin n → ℝ)),
      (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] x ∈ Set.Icc μLo μHi := by
    intro i
    obtain ⟨hlo, hhi⟩ := condExp_coordRV_mem_Icc_of_seq hS hX hX_ind
      (by norm_num : (1 : ℝ) < 2) hX2 n hP i
    filter_upwards [hlo, hhi] with x hxlo hxhi
    rw [hmean_lo_i i.1] at hxlo
    rw [hmean_hi_i i.1] at hxhi
    exact ⟨hxlo, hxhi⟩
  filter_upwards [ae_all_iff.mpr hcondMean_Icc] with x hx
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hn_pos]
    calc μLo * (n : ℝ) = ∑ _i : Fin n, μLo := by simp [mul_comm]
      _ ≤ ∑ i : Fin n, (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] x :=
          Finset.sum_le_sum fun i _ ↦ (hx i).1
  · rw [div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] x
        ≤ ∑ _i : Fin n, μHi := Finset.sum_le_sum fun i _ ↦ (hx i).2
      _ = μHi * (n : ℝ) := by simp [mul_comm]

end QuadraticHelpers

/-! ### 2. Conditional variance bounds (Eq. (9)) and upper-variance comparison -/

section ConditionalVarianceAndComparison

private lemma integral_sub_condExp_sq_le_const {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω}
    (hm : m₀ ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ |Y ω| ^ (2 : ℝ)) μ)
    (c : ℝ) :
    ∫ ω, (Y ω - μ[Y | m₀] ω) ^ 2 ∂μ ≤ ∫ ω, (Y ω - c) ^ 2 ∂μ := by
  let Z : Ω → ℝ := μ[Y | m₀]
  have hZ_int : Integrable Z μ := integrable_condExp
  have hZ2_int : Integrable (fun ω ↦ |Z ω| ^ (2 : ℝ)) μ :=
    (integral_abs_condExp_rpow_le hm hY (by norm_num : (1 : ℝ) ≤ 2) hY2).1
  have hYZ_int : Integrable (fun ω ↦ Z ω * Y ω) μ := by
    refine ((hZ2_int.add hY2).const_mul (1 / 2 : ℝ)).mono'
      (hZ_int.aestronglyMeasurable.mul hY.aestronglyMeasurable)
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply, Real.rpow_two]
    nlinarith [sq_nonneg (|Z ω| - |Y ω|), sq_abs (Z ω), sq_abs (Y ω)]
  have hZZ_int : Integrable (fun ω ↦ Z ω * Z ω) μ := by
    simpa only [Real.rpow_two, sq_abs, ← sq] using hZ2_int
  have hZ_sm : StronglyMeasurable[m₀] (fun ω ↦ Z ω - c) :=
    (stronglyMeasurable_condExp (m := m₀) (μ := μ) (f := Y)).sub stronglyMeasurable_const
  have hZmY_int : Integrable (fun ω ↦ (Z ω - c) * Y ω) μ := by
    have heq : (fun ω ↦ (Z ω - c) * Y ω) = (fun ω ↦ Z ω * Y ω) - c • Y := by
      ext ω; simp [sub_mul]
    rw [heq]
    exact hYZ_int.sub (hY.smul c)
  have hZmZ_int : Integrable (fun ω ↦ (Z ω - c) * Z ω) μ := by
    have heq : (fun ω ↦ (Z ω - c) * Z ω) = (fun ω ↦ Z ω * Z ω) - c • Z := by
      ext ω; simp [sub_mul]
    rw [heq]
    exact hZZ_int.sub (hZ_int.smul c)
  have hpullY : μ[fun ω ↦ (Z ω - c) * Y ω | m₀] =ᵐ[μ] fun ω ↦ (Z ω - c) * Z ω :=
    condExp_mul_of_stronglyMeasurable_left hZ_sm hZmY_int hY
  have hpullZ : μ[fun ω ↦ (Z ω - c) * Z ω | m₀] =ᵐ[μ] fun ω ↦ (Z ω - c) * Z ω :=
    (condExp_of_stronglyMeasurable hm
      (hZ_sm.mul (stronglyMeasurable_condExp (m := m₀) (μ := μ) (f := Y))) hZmZ_int).eventuallyEq
  have horth : ∫ ω, (Z ω - c) * (Y ω - Z ω) ∂μ = 0 := by
    have heq : (fun ω ↦ (Z ω - c) * (Y ω - Z ω)) =
        fun ω ↦ (Z ω - c) * Y ω - (Z ω - c) * Z ω := by
      ext ω; ring
    rw [heq, MeasureTheory.integral_sub hZmY_int hZmZ_int,
      ← integral_condExp hm (f := fun ω ↦ (Z ω - c) * Y ω),
      ← integral_condExp hm (f := fun ω ↦ (Z ω - c) * Z ω),
      integral_congr_ae hpullY, integral_congr_ae hpullZ, sub_self]
  have hsq1 : Integrable (fun ω ↦ (Y ω - Z ω) ^ 2) μ := by
    have heq : (fun ω ↦ (Y ω - Z ω) ^ 2) =
        fun ω ↦ (|Y ω| ^ (2 : ℝ) - 2 * (Z ω * Y ω)) + Z ω * Z ω := by
      ext ω; rw [Real.rpow_two, sq_abs]; ring
    have hsub : Integrable (fun ω ↦ |Y ω| ^ (2 : ℝ) - 2 * (Z ω * Y ω)) μ :=
      hY2.sub (hYZ_int.const_mul 2)
    rw [heq]
    exact hsub.add hZZ_int
  have hsq2 : Integrable (fun ω ↦ (Z ω - c) ^ 2) μ := by
    have heq : (fun ω ↦ (Z ω - c) ^ 2) =
        fun ω ↦ (Z ω * Z ω - 2 * c * Z ω) + c ^ 2 := by
      ext ω; ring
    have hsub : Integrable (fun ω ↦ Z ω * Z ω - 2 * c * Z ω) μ :=
      hZZ_int.sub (hZ_int.const_mul (2 * c))
    rw [heq]
    exact hsub.add (integrable_const (c ^ 2))
  have hcross : Integrable (fun ω ↦ 2 * ((Z ω - c) * (Y ω - Z ω))) μ := by
    have heq : (fun ω ↦ 2 * ((Z ω - c) * (Y ω - Z ω))) =
        fun ω ↦ 2 * ((Z ω - c) * Y ω - (Z ω - c) * Z ω) := by
      ext ω; ring
    rw [heq]
    exact (hZmY_int.sub hZmZ_int).const_mul 2
  have h12 : Integrable (fun ω ↦ (Y ω - Z ω) ^ 2 + 2 * ((Z ω - c) * (Y ω - Z ω))) μ :=
    hsq1.add hcross
  have hpyth : (fun ω ↦ (Y ω - c) ^ 2) =
      fun ω ↦ ((Y ω - Z ω) ^ 2 + 2 * ((Z ω - c) * (Y ω - Z ω))) + (Z ω - c) ^ 2 := by
    ext ω; ring
  change ∫ ω, (Y ω - Z ω) ^ 2 ∂μ ≤ _
  rw [hpyth, MeasureTheory.integral_add h12 hsq2,
    MeasureTheory.integral_add hsq1 hcross, integral_const_mul, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right
    (integral_nonneg (f := fun ω ↦ (Z ω - c) ^ 2) fun ω ↦ sq_nonneg (Z ω - c))

private lemma marginal_mem_credalSet {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ k, X k ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X) (i : Fin n) :
    (P.map (fun x : Fin n → ℝ ↦ fun _ : Fin 1 ↦ x i)) ∈
      credalSet S (fun _ : Fin 1 ↦ X i) := by
  let proj : (Fin n → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ x i
  have hproj_cont : Continuous proj := continuous_pi fun _ ↦ continuous_apply i
  intro φ hφ hmem
  let ψ1 : ℝ → ℝ := fun y ↦ φ (fun _ ↦ y)
  have hψ1 : IsBoundedLipschitz ψ1 := by
    obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
    refine ⟨⟨B, fun y ↦ hB _⟩, ⟨L, hL0, fun y₁ y₂ ↦ ?_⟩⟩
    refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    rw [dist_pi_le_iff dist_nonneg]
    intro _; rfl
  let ψn : (Fin n → ℝ) → ℝ := fun x ↦ ψ1 (x i)
  have hψn : IsBoundedLipschitz ψn := by
    obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hψ1
    refine ⟨⟨B, fun x ↦ hB (x i)⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
    exact (hL (x i) (y i)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) hL0)
  have hint_Q : ∫ z : Fin 1 → ℝ, φ z
      ∂((P.map proj : ProbabilityMeasure (Fin 1 → ℝ)) : Measure (Fin 1 → ℝ)) =
      ∫ x : Fin n → ℝ, ψn x ∂(P : Measure (Fin n → ℝ)) := by
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      integral_map hproj_cont.aemeasurable hφ.continuous.aestronglyMeasurable]
  rw [hint_Q]
  exact (integral_le_of_mem_credalSet hS hX hP hψn).trans_eq (congrArg S.expect rfl)

/-- **Eq. (9) (credal version)**: Conditional variance bound and upper variance
comparison: for every `P ∈ credalSet S X`,
`E_P[(X̃_i - E_P[X̃_i | ℱ_i])^2] ≤ E_P[(X̃_i - E_P[X̃_i])^2] ≤ σ̄^2`. -/
theorem integral_sub_condExp_sq_le {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier)
    (n : ℕ) {P : ProbabilityMeasure (Fin n → ℝ)}
    (hP : P ∈ credalSet S (fun (i : Fin n) ω ↦ X i.1 ω)) (i : Fin n) :
    ∫ x : Fin n → ℝ, (coordRV n i x -
        (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] x) ^ 2
        ∂(P : Measure (Fin n → ℝ)) ≤
      credalUpperVariance S (X 0) := by
  let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  let Xn : Fin n → Ω → ℝ := fun k ω ↦ X k.1 ω
  have hXn : ∀ k, Xn k ∈ S.carrier := fun k ↦ hX k.1
  have hXn2 : ∀ k, (fun ω ↦ |Xn k ω| ^ (2 : ℝ)) ∈ S.carrier := fun k ↦ hX2 k.1
  have hcoord_rpow : Integrable (fun x : Fin n → ℝ ↦ |coordRV n i x| ^ (2 : ℝ)) μ :=
    (integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP i (by norm_num) (hXn2 i)).1
  have hcoord_int : Integrable (coordRV n i) μ :=
    (integrable_and_integral_le_of_isLipschitz hS hXn hP (by norm_num : (1 : ℝ) < 2) hXn2
      ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩ (hXn i)).1
  let c : ℝ := ∫ x : Fin n → ℝ, coordRV n i x ∂μ
  have hpyth := integral_sub_condExp_sq_le_const ((coordFiltration n).le i.1)
    hcoord_int hcoord_rpow c
  let proj : (Fin n → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ x i
  have hproj_cont : Continuous proj := continuous_pi fun _ ↦ continuous_apply i
  let Q : ProbabilityMeasure (Fin 1 → ℝ) := P.map proj
  have hQ_mem : Q ∈ credalSet S (fun _ : Fin 1 ↦ X 0) := by
    rw [← credalSet_unit_congr hS (hX i.1) (hX 0) (hX_id i.1)]
    exact marginal_mem_credalSet hS hXn hP i
  have hQ_mean : ∫ z : Fin 1 → ℝ, z 0 ∂(Q : Measure (Fin 1 → ℝ)) = c := by
    dsimp only [Q]
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      integral_map hproj_cont.aemeasurable
        (continuous_apply 0 : Continuous fun z : Fin 1 → ℝ ↦ z 0).aestronglyMeasurable]
    rfl
  have hQ_var : ∫ z : Fin 1 → ℝ, (z 0 - ∫ w : Fin 1 → ℝ, w 0 ∂(Q : Measure (Fin 1 → ℝ))) ^ 2
      ∂(Q : Measure (Fin 1 → ℝ)) = ∫ x : Fin n → ℝ, (coordRV n i x - c) ^ 2 ∂μ := by
    rw [hQ_mean]
    have hf_cont : Continuous (fun z : Fin 1 → ℝ ↦ (z 0 - c) ^ 2) :=
      ((continuous_apply 0 : Continuous fun z : Fin 1 → ℝ ↦ z 0).sub continuous_const).pow 2
    dsimp only [Q]
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      integral_map hproj_cont.aemeasurable hf_cont.aestronglyMeasurable]
    rfl
  have hcred_bdd : BddAbove ((fun R : ProbabilityMeasure (Fin 1 → ℝ) ↦
      ∫ z : Fin 1 → ℝ, (z 0 - ∫ w : Fin 1 → ℝ, w 0 ∂(R : Measure (Fin 1 → ℝ))) ^ 2
        ∂(R : Measure (Fin 1 → ℝ))) '' credalSet S (fun _ : Fin 1 ↦ X 0)) := by
    refine ⟨S.expect ⟨fun ω ↦ |X 0 ω| ^ (2 : ℝ), hX2 0⟩, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    have hR_rpow : Integrable (fun z : Fin 1 → ℝ ↦ |z 0| ^ (2 : ℝ))
        (R : Measure (Fin 1 → ℝ)) :=
      (integrable_abs_coordRV_rpow_of_mem_credalSet hS (X := fun _ : Fin 1 ↦ X 0)
        (fun _ ↦ hX 0) hR 0 (by norm_num) (hX2 0)).1
    have hR_int : Integrable (fun z : Fin 1 → ℝ ↦ z 0) (R : Measure (Fin 1 → ℝ)) := by
      refine ((integrable_const (1 : ℝ)).add hR_rpow).mono'
        (continuous_apply 0 : Continuous fun z : Fin 1 → ℝ ↦ z 0).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply, Real.rpow_two]
      nlinarith [sq_nonneg (|z 0| - 1), sq_abs (z 0)]
    set mR : ℝ := ∫ w : Fin 1 → ℝ, w 0 ∂(R : Measure (Fin 1 → ℝ))
    have hvar_le : ∫ z : Fin 1 → ℝ, (z 0 - mR) ^ 2 ∂(R : Measure (Fin 1 → ℝ)) ≤
        ∫ z : Fin 1 → ℝ, |z 0| ^ (2 : ℝ) ∂(R : Measure (Fin 1 → ℝ)) := by
      have exp_eq : (fun z : Fin 1 → ℝ ↦ (z 0 - mR) ^ 2) =
          fun z : Fin 1 → ℝ ↦ (|z 0| ^ (2 : ℝ) - 2 * mR * z 0) + mR ^ 2 := by
        ext z; rw [Real.rpow_two, sq_abs]; ring
      have hint : Integrable (fun z : Fin 1 → ℝ ↦ |z 0| ^ (2 : ℝ) - 2 * mR * z 0)
          (R : Measure (Fin 1 → ℝ)) :=
        hR_rpow.sub (hR_int.const_mul (2 * mR))
      rw [exp_eq, MeasureTheory.integral_add hint (integrable_const (mR ^ 2)),
        MeasureTheory.integral_sub hR_rpow (hR_int.const_mul (2 * mR)),
        integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul]
      have hmR : ∫ z : Fin 1 → ℝ, z 0 ∂(R : Measure (Fin 1 → ℝ)) = mR := rfl
      rw [hmR]
      linarith [sq_nonneg mR]
    exact hvar_le.trans (integrable_abs_coordRV_rpow_of_mem_credalSet hS
      (X := fun _ : Fin 1 ↦ X 0) (fun _ ↦ hX 0) hR 0 (by norm_num) (hX2 0)).2
  calc ∫ x : Fin n → ℝ, (coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x) ^ 2 ∂μ
      ≤ ∫ x : Fin n → ℝ, (coordRV n i x - c) ^ 2 ∂μ := hpyth
    _ = ∫ z : Fin 1 → ℝ, (z 0 - ∫ w : Fin 1 → ℝ, w 0 ∂(Q : Measure (Fin 1 → ℝ))) ^ 2
          ∂(Q : Measure (Fin 1 → ℝ)) := hQ_var.symm
    _ ≤ credalUpperVariance S (X 0) := le_csSup hcred_bdd ⟨Q, hQ_mem, rfl⟩

/-- **Eq. (9) (Walley version)**: For every `P ∈ credalSet S X` and every
`μ ∈ [μ_lo, μ_hi]`, `E_P[(X̃_i - E_P[X̃_i | ℱ_i])^2] ≤ E_P[(X̃_i - μ)^2] ≤ 𝔼̂[|X_i - μ|^2]`. -/
theorem integral_sub_condExp_sq_le_walley {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier)
    (n : ℕ) {P : ProbabilityMeasure (Fin n → ℝ)}
    (hP : P ∈ credalSet S (fun (i : Fin n) ω ↦ X i.1 ω)) (i : Fin n) :
    ∫ x : Fin n → ℝ, (coordRV n i x -
        (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] x) ^ 2
        ∂(P : Measure (Fin n → ℝ)) ≤
      walleyUpperVariance hS (hX i.1) (hX2 i.1) := by
  let μMeas : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  let Xn : Fin n → Ω → ℝ := fun k ω ↦ X k.1 ω
  have hXn : ∀ k, Xn k ∈ S.carrier := fun k ↦ hX k.1
  have hXn2 : ∀ k, (fun ω ↦ |Xn k ω| ^ (2 : ℝ)) ∈ S.carrier := fun k ↦ hX2 k.1
  have hcoord_rpow : Integrable (fun x : Fin n → ℝ ↦ |coordRV n i x| ^ (2 : ℝ)) μMeas :=
    (integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP i (by norm_num) (hXn2 i)).1
  have hcoord_int : Integrable (coordRV n i) μMeas :=
    (integrable_and_integral_le_of_isLipschitz hS hXn hP (by norm_num : (1 : ℝ) < 2) hXn2
      ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩ (hXn i)).1
  let μLo : ℝ := -S.expect ⟨fun ω ↦ -X i.1 ω, S.carrier.neg_mem (hX i.1)⟩
  let μHi : ℝ := S.expect ⟨X i.1, hX i.1⟩
  have hμ_le : μLo ≤ μHi := hS.neg_expect_neg_le ⟨X i.1, hX i.1⟩
  refine le_csInf ⟨_, ⟨μLo, ⟨le_rfl, hμ_le⟩, rfl⟩⟩ ?_
  rintro _ ⟨μ, _, rfl⟩
  have hpyth := integral_sub_condExp_sq_le_const ((coordFiltration n).le i.1)
    hcoord_int hcoord_rpow μ
  let proj : (Fin n → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ x i
  have hproj_cont : Continuous proj := continuous_pi fun _ ↦ continuous_apply i
  let Q : ProbabilityMeasure (Fin 1 → ℝ) := P.map proj
  have hQ_mem : Q ∈ credalSet S (fun _ : Fin 1 ↦ X i.1) :=
    marginal_mem_credalSet hS hXn hP i
  have hQ_sq : ∫ x : Fin n → ℝ, (coordRV n i x - μ) ^ 2 ∂μMeas =
      ∫ z : Fin 1 → ℝ, (z 0 - μ) ^ 2 ∂(Q : Measure (Fin 1 → ℝ)) := by
    have hf_cont : Continuous (fun z : Fin 1 → ℝ ↦ (z 0 - μ) ^ 2) :=
      ((continuous_apply 0 : Continuous fun z : Fin 1 → ℝ ↦ z 0).sub continuous_const).pow 2
    dsimp only [Q]
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      integral_map hproj_cont.aemeasurable hf_cont.aestronglyMeasurable]
    rfl
  exact hpyth.trans (hQ_sq ▸ integral_sq_sub_const_le hS (hX i.1) (hX2 i.1) hQ_mem μ)

/-- Credal upper variance is at most Walley's upper variance. -/
theorem credalUpperVariance_le_walleyUpperVariance {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {X : Ω → ℝ} (hX : X ∈ S.carrier)
    (hX2 : (fun ω ↦ |X ω| ^ (2 : ℝ)) ∈ S.carrier) :
    credalUpperVariance S X ≤ walleyUpperVariance hS hX hX2 := by
  let μLo : ℝ := -S.expect ⟨fun ω ↦ -X ω, S.carrier.neg_mem hX⟩
  let μHi : ℝ := S.expect ⟨X, hX⟩
  have hμ_le : μLo ≤ μHi := hS.neg_expect_neg_le ⟨X, hX⟩
  obtain ⟨P₀, hP₀_mem, _⟩ := expect_eq_max_integral_of_isBoundedLipschitz hS
    (X := fun _ : Fin 1 ↦ X) (fun _ ↦ hX) (isBoundedLipschitz_const (0 : ℝ))
  have hne : ((fun P : ProbabilityMeasure (Fin 1 → ℝ) ↦
      ∫ x : Fin 1 → ℝ, (x 0 - ∫ y : Fin 1 → ℝ, y 0 ∂(P : Measure (Fin 1 → ℝ))) ^ 2
        ∂(P : Measure (Fin 1 → ℝ))) '' credalSet S (fun _ : Fin 1 ↦ X)).Nonempty :=
    ⟨_, ⟨P₀, hP₀_mem, rfl⟩⟩
  refine le_csInf ⟨_, ⟨μLo, ⟨le_rfl, hμ_le⟩, rfl⟩⟩ ?_
  rintro _ ⟨μ, _, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨P, hP, rfl⟩
  have hP_rpow : Integrable (fun x : Fin 1 → ℝ ↦ |x 0| ^ (2 : ℝ))
      (P : Measure (Fin 1 → ℝ)) :=
    (integrable_abs_coordRV_rpow_of_mem_credalSet hS (X := fun _ : Fin 1 ↦ X)
      (fun _ ↦ hX) hP 0 (by norm_num) hX2).1
  have hP_int : Integrable (fun x : Fin 1 → ℝ ↦ x 0) (P : Measure (Fin 1 → ℝ)) :=
    (integrable_and_integral_le_of_isLipschitz hS (X := fun _ : Fin 1 ↦ X)
      (fun _ ↦ hX) hP (by norm_num : (1 : ℝ) < 2) (fun _ ↦ hX2)
      ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩ hX).1
  set mP : ℝ := ∫ y : Fin 1 → ℝ, y 0 ∂(P : Measure (Fin 1 → ℝ))
  have h_le_mP : ∫ x : Fin 1 → ℝ, (x 0 - mP) ^ 2 ∂(P : Measure (Fin 1 → ℝ)) ≤
      ∫ x : Fin 1 → ℝ, (x 0 - μ) ^ 2 ∂(P : Measure (Fin 1 → ℝ)) := by
    have exp1 : (fun x : Fin 1 → ℝ ↦ (x 0 - mP) ^ 2) =
        fun x : Fin 1 → ℝ ↦ (|x 0| ^ (2 : ℝ) - 2 * mP * x 0) + mP ^ 2 := by
      ext x; rw [Real.rpow_two, sq_abs]; ring
    have exp2 : (fun x : Fin 1 → ℝ ↦ (x 0 - μ) ^ 2) =
        fun x : Fin 1 → ℝ ↦ (|x 0| ^ (2 : ℝ) - 2 * μ * x 0) + μ ^ 2 := by
      ext x; rw [Real.rpow_two, sq_abs]; ring
    have hint1 : Integrable (fun x : Fin 1 → ℝ ↦ |x 0| ^ (2 : ℝ) - 2 * mP * x 0)
        (P : Measure (Fin 1 → ℝ)) :=
      hP_rpow.sub (hP_int.const_mul (2 * mP))
    have hint2 : Integrable (fun x : Fin 1 → ℝ ↦ |x 0| ^ (2 : ℝ) - 2 * μ * x 0)
        (P : Measure (Fin 1 → ℝ)) :=
      hP_rpow.sub (hP_int.const_mul (2 * μ))
    rw [exp1, MeasureTheory.integral_add hint1 (integrable_const (mP ^ 2)),
      MeasureTheory.integral_sub hP_rpow (hP_int.const_mul (2 * mP)),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
    rw [exp2, MeasureTheory.integral_add hint2 (integrable_const (μ ^ 2)),
      MeasureTheory.integral_sub hP_rpow (hP_int.const_mul (2 * μ)),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
    have hmP : ∫ x : Fin 1 → ℝ, x 0 ∂(P : Measure (Fin 1 → ℝ)) = mP := rfl
    rw [hmP]
    linarith [sq_nonneg (mP - μ)]
  exact h_le_mP.trans (integral_sq_sub_const_le hS hX hX2 hP μ)

end ConditionalVarianceAndComparison

/-! ### 3. Corollary 3.1: `L^2` upper-variance convergence rate -/

section CorollaryUpperVariance

private lemma iIndepFun_integral_abs_sum_sq_le {n : ℕ}
    {μ : Measure (Fin n → ℝ)}
    {Y : Fin n → (Fin n → ℝ) → ℝ} (hY_ind : ProbabilityTheory.iIndepFun Y μ)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y i) μ)
    (hY_sq : ∀ i : Fin n, Integrable (fun x ↦ |Y i x| ^ (2 : ℝ)) μ)
    (hY_mean : ∀ i : Fin n, ∫ x, Y i x ∂μ = 0) :
    ∫ x : Fin n → ℝ, |∑ i : Fin n, Y i x| ^ (2 : ℝ) ∂μ ≤
      ∑ i : Fin n, ∫ x : Fin n → ℝ, |Y i x| ^ (2 : ℝ) ∂μ := by
  have h := @ProbabilityTheory.iIndepFun.integral_abs_sum_rpow_le
    (Fin n → ℝ) (Fin n) MeasurableSpace.pi μ Y hY_ind Finset.univ 2
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 2)
    (fun i _ ↦ hY_meas i) (fun i _ ↦ hY_sq i) (fun i _ ↦ hY_mean i)
  simpa using h

/-- **Corollary 3.1**: For an independent and identically distributed sequence
`{X_i}` on a complete sublinear expectation space `(Ω, ℋ, 𝔼̂)` with `μ_hi = 𝔼̂[X_0]`,
`μ_lo = -𝔼̂[-X_0]`, and `𝔼̂[|X_0|^2] < ∞`, every `L_φ`-Lipschitz function `φ` satisfies
`|𝔼̂[φ(S_n / n)] - max_{r ∈ [μ_lo, μ_hi]} φ(r)| ≤ L_φ * sqrt(σ̄^2(X_0) / n)`. -/
theorem convergence_rate_sublinear_lln_sq {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    {μLo μHi : ℝ}
    (hmean_lo : -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ = μLo)
    (hmean_hi : S.expect ⟨X 0, hX 0⟩ = μHi)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier)
    {n : ℕ} (hn : 1 ≤ n) {Lφ : ℝ} {φ : ℝ → ℝ} (hφ : IsLipschitzWith Lφ φ) :
    |S.expect ⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)),
          comp_avg_mem hS hcomp hX (by norm_num : (1 : ℝ) < 2) hX2 hφ n⟩ -
        sSup (φ '' Set.Icc μLo μHi)| ≤
      Lφ * Real.sqrt (walleyUpperVariance hS (hX 0) (hX2 0) / (n : ℝ)) := by
  have hL0 : 0 ≤ Lφ := hφ.1
  have hmean_hi_i : ∀ i, S.expect ⟨X i, hX i⟩ = μHi :=
    ident_mean_hi hS hcomp hX hX_id hmean_hi hX2
  have hmean_lo_i : ∀ i, -S.expect ⟨fun ω ↦ -X i ω, S.carrier.neg_mem (hX i)⟩ = μLo :=
    ident_mean_lo hS hcomp hX hX_id hmean_lo hX2
  have hμ_le : μLo ≤ μHi := by
    rw [← hmean_lo, ← hmean_hi]
    exact hS.neg_expect_neg_le ⟨X 0, hX 0⟩
  obtain ⟨μStar, hμStar_mem, hμStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hμ_le) hφ.continuous.continuousOn
  have hsSup_eq : sSup (φ '' Set.Icc μLo μHi) = φ μStar :=
    le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hμ_le).image φ)
        (by rintro _ ⟨r, hr, rfl⟩; exact hμStar_max hr))
      (le_csSup ⟨φ μStar, by rintro _ ⟨r, hr, rfl⟩; exact hμStar_max hr⟩
        ⟨μStar, hμStar_mem, rfl⟩)
  let σ2 : ℝ := walleyUpperVariance hS (hX 0) (hX2 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hscale : Real.sqrt ((n : ℝ) * σ2) / (n : ℝ) = Real.sqrt (σ2 / (n : ℝ)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n) σ2, Real.sqrt_div' σ2 (Nat.cast_nonneg n),
      eq_comm, div_eq_iff (Real.sqrt_ne_zero'.mpr hn_pos)]
    calc Real.sqrt σ2 = ((n : ℝ) / (n : ℝ)) * Real.sqrt σ2 := by
          rw [div_self hn_pos.ne', one_mul]
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ) * Real.sqrt σ2 := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ = Real.sqrt (n : ℝ) * Real.sqrt σ2 / (n : ℝ) * Real.sqrt (n : ℝ) := by ring
  let Xn : Fin n → Ω → ℝ := fun i ω ↦ X i.1 ω
  have hXn : ∀ i, Xn i ∈ S.carrier := fun i ↦ hX i.1
  have hXn2 : ∀ i, (fun ω ↦ |Xn i ω| ^ (2 : ℝ)) ∈ S.carrier := fun i ↦ hX2 i.1
  let ψAvg : (Fin n → ℝ) → ℝ := fun x ↦ φ ((∑ i : Fin n, x i) / (n : ℝ))
  have hψAvg : IsLipschitz ψAvg := by
    refine ⟨Lφ, hL0, fun x y ↦ (hφ.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)⟩
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    calc |∑ i : Fin n, x i - ∑ i : Fin n, y i|
        = |∑ i : Fin n, (x i - y i)| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin n, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, dist x y := Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x y i
      _ = dist x y * (n : ℝ) := by simp [mul_comm]
  have hAvg_S_eq : (⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)),
        comp_avg_mem hS hcomp hX (by norm_num : (1 : ℝ) < 2) hX2 hφ n⟩ : S.carrier) =
      ⟨fun ω ↦ ψAvg (fun i : Fin n ↦ Xn i ω),
        hcomp.comp_lipschitz_mem hS hXn (by norm_num : (1 : ℝ) < 2) hXn2 hψAvg⟩ := by
    ext ω; dsimp only [ψAvg, Xn]; rw [← Fin.sum_univ_eq_sum_range]
  have hcred_le_σ2 : credalUpperVariance S (X 0) ≤ σ2 :=
    credalUpperVariance_le_walleyUpperVariance hS (hX 0) (hX2 0)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · -- Lower bound via product credal measure `PStar`
    obtain ⟨PStar, hPStar_mem, hPStar_pi, hPStar_mean, hPStar_rpow⟩ :=
      exists_product_credal_measure hS hcomp hX hX_ind hmean_lo_i hmean_hi_i
        (by norm_num : (1 : ℝ) < 2) hX2 n hμStar_mem
    let μStarMeas : Measure (Fin n → ℝ) := (PStar : Measure (Fin n → ℝ))
    obtain ⟨hψ_int, hψ_le⟩ := integrable_and_integral_le_of_isLipschitz hS hXn hPStar_mem
      (by norm_num : (1 : ℝ) < 2) hXn2 hψAvg
      (hcomp.comp_lipschitz_mem hS hXn (by norm_num : (1 : ℝ) < 2) hXn2 hψAvg)
    have hS_ge : ∫ x, ψAvg x ∂μStarMeas ≤
        S.expect ⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)),
          comp_avg_mem hS hcomp hX (by norm_num : (1 : ℝ) < 2) hX2 hφ n⟩ := by
      rw [hAvg_S_eq]; exact hψ_le
    let Y : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i - μStar
    have hY_indep : ProbabilityTheory.iIndepFun Y μStarMeas := by
      have hi0 : ProbabilityTheory.iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
          (Measure.pi fun i : Fin n ↦
            ((PStar : Measure (Fin n → ℝ)).map (Function.eval i))) :=
        ProbabilityTheory.iIndepFun_pi fun i ↦ measurable_id.aemeasurable
      rw [hPStar_pi] at hi0
      exact hi0.comp (fun _ y ↦ y - μStar) fun _ ↦ measurable_id.sub_const μStar
    have hY_meas : ∀ i : Fin n, AEMeasurable (Y i) μStarMeas :=
      fun i ↦ ((continuous_apply i).sub continuous_const).aemeasurable
    have hint_xi : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ x i) μStarMeas := fun i ↦
      (integrable_and_integral_le_of_isLipschitz hS hXn hPStar_mem (by norm_num : (1 : ℝ) < 2)
        hXn2 ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩
        (hXn i)).1
    have hY_mean : ∀ i : Fin n, ∫ x, Y i x ∂μStarMeas = 0 := fun i ↦ by
      rw [MeasureTheory.integral_sub (hint_xi i) (integrable_const μStar),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul, hPStar_mean i, sub_self]
    have hY_sq_int : ∀ i : Fin n, Integrable (fun x ↦ |Y i x| ^ (2 : ℝ)) μStarMeas := fun i ↦ by
      have heq : (fun x : Fin n → ℝ ↦ |Y i x| ^ (2 : ℝ)) =
          fun x : Fin n → ℝ ↦ (|x i| ^ (2 : ℝ) - 2 * μStar * x i) + μStar ^ 2 := by
        ext x; simp only [Y, Real.rpow_two, sq_abs]; ring
      have hint : Integrable (fun x : Fin n → ℝ ↦ |x i| ^ (2 : ℝ) - 2 * μStar * x i)
          μStarMeas :=
        (hPStar_rpow i).1.sub ((hint_xi i).const_mul (2 * μStar))
      rw [heq]
      exact hint.add (integrable_const (μStar ^ 2))
    have hterm_sq_le : ∀ i : Fin n,
        ∫ x : Fin n → ℝ, |Y i x| ^ (2 : ℝ) ∂μStarMeas ≤ σ2 := fun i ↦ by
      refine le_csInf ⟨_, ⟨μLo, ⟨by rw [hmean_lo], by rw [hmean_hi]; exact hμ_le⟩, rfl⟩⟩ ?_
      rintro _ ⟨μ, _, rfl⟩
      have h_le_star : ∫ x : Fin n → ℝ, |Y i x| ^ (2 : ℝ) ∂μStarMeas ≤
          ∫ x : Fin n → ℝ, (x i - μ) ^ 2 ∂μStarMeas := by
        have exp1 : (fun x : Fin n → ℝ ↦ |Y i x| ^ (2 : ℝ)) =
            fun x : Fin n → ℝ ↦ (|x i| ^ (2 : ℝ) - 2 * μStar * x i) + μStar ^ 2 := by
          ext x; simp only [Y, Real.rpow_two, sq_abs]; ring
        have exp2 : (fun x : Fin n → ℝ ↦ (x i - μ) ^ 2) =
            fun x : Fin n → ℝ ↦ (|x i| ^ (2 : ℝ) - 2 * μ * x i) + μ ^ 2 := by
          ext x; simp only [Real.rpow_two, sq_abs]; ring
        have hint1 : Integrable (fun x : Fin n → ℝ ↦ |x i| ^ (2 : ℝ) - 2 * μStar * x i)
            μStarMeas :=
          (hPStar_rpow i).1.sub ((hint_xi i).const_mul (2 * μStar))
        have hint2 : Integrable (fun x : Fin n → ℝ ↦ |x i| ^ (2 : ℝ) - 2 * μ * x i)
            μStarMeas :=
          (hPStar_rpow i).1.sub ((hint_xi i).const_mul (2 * μ))
        rw [exp1, MeasureTheory.integral_add hint1 (integrable_const (μStar ^ 2)),
          MeasureTheory.integral_sub (hPStar_rpow i).1 ((hint_xi i).const_mul (2 * μStar)),
          integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_mul, hPStar_mean i]
        rw [exp2, MeasureTheory.integral_add hint2 (integrable_const (μ ^ 2)),
          MeasureTheory.integral_sub (hPStar_rpow i).1 ((hint_xi i).const_mul (2 * μ)),
          integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_mul, hPStar_mean i]
        linarith [sq_nonneg (μStar - μ)]
      let proj : (Fin n → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ x i
      have hproj_cont : Continuous proj := continuous_pi fun _ ↦ continuous_apply i
      let Q : ProbabilityMeasure (Fin 1 → ℝ) := PStar.map proj
      have hQ_mem : Q ∈ credalSet S (fun _ : Fin 1 ↦ X 0) := by
        rw [← credalSet_unit_congr hS (hX i.1) (hX 0) (hX_id i.1)]
        exact marginal_mem_credalSet hS hXn hPStar_mem i
      have hQ_sq : ∫ x : Fin n → ℝ, (x i - μ) ^ 2 ∂μStarMeas =
          ∫ z : Fin 1 → ℝ, (z 0 - μ) ^ 2 ∂(Q : Measure (Fin 1 → ℝ)) := by
        have hf_cont : Continuous (fun z : Fin 1 → ℝ ↦ (z 0 - μ) ^ 2) :=
          ((continuous_apply 0 : Continuous fun z : Fin 1 → ℝ ↦ z 0).sub continuous_const).pow 2
        dsimp only [Q, μStarMeas]
        rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
          integral_map hproj_cont.aemeasurable hf_cont.aestronglyMeasurable]
      exact h_le_star.trans (hQ_sq ▸ integral_sq_sub_const_le hS (hX 0) (hX2 0) hQ_mem μ)
    have hsum_sq_le : ∫ x : Fin n → ℝ, |∑ i : Fin n, Y i x| ^ (2 : ℝ) ∂μStarMeas ≤
        (n : ℝ) * σ2 := by
      have hind_sq := iIndepFun_integral_abs_sum_sq_le hY_indep hY_meas hY_sq_int hY_mean
      calc ∫ x : Fin n → ℝ, |∑ i : Fin n, Y i x| ^ (2 : ℝ) ∂μStarMeas
          ≤ ∑ i : Fin n, ∫ x : Fin n → ℝ, |Y i x| ^ (2 : ℝ) ∂μStarMeas := hind_sq
        _ ≤ ∑ _i : Fin n, σ2 := Finset.sum_le_sum fun i _ ↦ hterm_sq_le i
        _ = (n : ℝ) * σ2 := by simp
    have hsumY_int : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, Y i x) μStarMeas :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hint_xi i).sub (integrable_const μStar)
    have hsumY_sq_int :
        Integrable (fun x : Fin n → ℝ ↦ |∑ i : Fin n, Y i x| ^ (2 : ℝ)) μStarMeas :=
      integrable_abs_sum_sub_sq hn (fun i ↦ measurable_coordRV n i)
        (fun _ ↦ stronglyMeasurable_const) (fun i ↦ (hPStar_rpow i).1)
        (fun _ ↦ integrable_const _)
    have hholder := integral_abs_le_rpow_inv hsumY_int (by norm_num : (1 : ℝ) < 2) hsumY_sq_int
    have hint_sub : ∫ x, (φ μStar - ψAvg x) ∂μStarMeas =
        φ μStar - ∫ x, ψAvg x ∂μStarMeas := by
      rw [MeasureTheory.integral_sub (integrable_const (φ μStar)) hψ_int,
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    have hpt_le : ∀ x : Fin n → ℝ, φ μStar - ψAvg x ≤
        (Lφ / (n : ℝ)) * |∑ i : Fin n, Y i x| := fun x ↦ by
      have havg_eq : μStar - (∑ i : Fin n, x i) / (n : ℝ) =
          -(∑ i : Fin n, Y i x) / (n : ℝ) := by
        simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
        ring
      calc φ μStar - ψAvg x
          ≤ |φ μStar - ψAvg x| := le_abs_self _
        _ ≤ Lφ * |μStar - (∑ i : Fin n, x i) / (n : ℝ)| := hφ.2 _ _
        _ = Lφ * (|∑ i : Fin n, Y i x| / (n : ℝ)) := by
            rw [havg_eq, abs_div, abs_neg, abs_of_pos hn_pos]
        _ = (Lφ / (n : ℝ)) * |∑ i : Fin n, Y i x| := by ring
    have hmono : ∫ x, (φ μStar - ψAvg x) ∂μStarMeas ≤
        ∫ x, (Lφ / (n : ℝ)) * |∑ i : Fin n, Y i x| ∂μStarMeas :=
      integral_mono ((integrable_const (φ μStar)).sub hψ_int)
        (hsumY_int.abs.const_mul (Lφ / (n : ℝ))) hpt_le
    rw [hint_sub, integral_const_mul] at hmono
    have h_lb : φ μStar - ∫ x, ψAvg x ∂μStarMeas ≤ Lφ * Real.sqrt (σ2 / (n : ℝ)) := by
      calc φ μStar - ∫ x, ψAvg x ∂μStarMeas
          ≤ (Lφ / (n : ℝ)) * ∫ x, |∑ i : Fin n, Y i x| ∂μStarMeas := hmono
        _ ≤ (Lφ / (n : ℝ)) * (∫ x, |∑ i : Fin n, Y i x| ^ (2 : ℝ) ∂μStarMeas) ^
              (1 / (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hholder (by positivity)
        _ ≤ (Lφ / (n : ℝ)) * ((n : ℝ) * σ2) ^ (1 / (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                hsum_sq_le (by positivity))
              (by positivity)
        _ = (Lφ / (n : ℝ)) * Real.sqrt ((n : ℝ) * σ2) := by rw [Real.sqrt_eq_rpow]
        _ = Lφ * (Real.sqrt ((n : ℝ) * σ2) / (n : ℝ)) := by ring
        _ = Lφ * Real.sqrt (σ2 / (n : ℝ)) := by rw [hscale]
    rw [hsSup_eq]
    linarith
  · -- Upper bound via `expect_eq_max_integral_of_isLipschitz` and Eq. (9)
    obtain ⟨P, hP_mem, hP_eq⟩ := expect_eq_max_integral_of_isLipschitz hS hcomp hXn
      (by norm_num : (1 : ℝ) < 2) hXn2 hψAvg
    let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
    have hP_S_eq : ∫ x, ψAvg x ∂μ =
        S.expect ⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)),
          comp_avg_mem hS hcomp hX (by norm_num : (1 : ℝ) < 2) hX2 hφ n⟩ := by
      rw [hAvg_S_eq, hP_eq]
    have hψ_int : Integrable ψAvg μ :=
      (integrable_and_integral_le_of_isLipschitz hS hXn hP_mem (by norm_num : (1 : ℝ) < 2) hXn2
        hψAvg (hcomp.comp_lipschitz_mem hS hXn (by norm_num : (1 : ℝ) < 2) hXn2 hψAvg)).1
    let condMean : Fin n → (Fin n → ℝ) → ℝ :=
      fun i ↦ μ[coordRV n i | coordFiltration n i.1]
    have hcondAvg_Icc := condAvg_mem_Icc_ae hS hcomp hX hX_ind hX_id hmean_lo hmean_hi hX2 hn hP_mem
    let diffSum : (Fin n → ℝ) → ℝ :=
      fun x ↦ ∑ i : Fin n, (coordRV n i x - condMean i x)
    have hcoord_int : ∀ i : Fin n, Integrable (coordRV n i) μ := fun i ↦
      (integrable_and_integral_le_of_isLipschitz hS hXn hP_mem (by norm_num : (1 : ℝ) < 2) hXn2
        ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩
        (hXn i)).1
    have hcoord_rpow : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |coordRV n i x| ^ (2 : ℝ)) μ :=
      fun i ↦ (integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP_mem i
        (by norm_num : (1 : ℝ) ≤ 2) (hXn2 i)).1
    have hdiffSum_int : Integrable diffSum μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hcoord_int i).sub integrable_condExp
    have hdiffSum_sq_int : Integrable (fun x ↦ |diffSum x| ^ (2 : ℝ)) μ :=
      integrable_abs_sum_sub_sq hn (fun i ↦ measurable_coordRV n i)
        (fun i ↦ (stronglyMeasurable_condExp (m := coordFiltration n i.1) (μ := μ)
          (f := coordRV n i)).mono ((coordFiltration n).le i.1))
        hcoord_rpow (fun i ↦ (integral_abs_condExp_rpow_le ((coordFiltration n).le i.1)
          (hcoord_int i) (by norm_num : (1 : ℝ) ≤ 2) (hcoord_rpow i)).1)
    have hae_le : (fun x ↦ ψAvg x - φ μStar) ≤ᵐ[μ]
        fun x ↦ (Lφ / (n : ℝ)) * |diffSum x| := by
      filter_upwards [hcondAvg_Icc] with x hx
      have hmax : φ ((∑ i : Fin n, condMean i x) / (n : ℝ)) ≤ φ μStar := hμStar_max hx
      have hsub : (∑ i : Fin n, x i) / (n : ℝ) - (∑ i : Fin n, condMean i x) / (n : ℝ) =
          diffSum x / (n : ℝ) := by
        simp only [diffSum, coordRV_apply, Finset.sum_sub_distrib, sub_div]
      calc ψAvg x - φ μStar
          ≤ ψAvg x - φ ((∑ i : Fin n, condMean i x) / (n : ℝ)) := by linarith
        _ ≤ |ψAvg x - φ ((∑ i : Fin n, condMean i x) / (n : ℝ))| := le_abs_self _
        _ ≤ Lφ * |(∑ i : Fin n, x i) / (n : ℝ) - (∑ i : Fin n, condMean i x) / (n : ℝ)| :=
            hφ.2 _ _
        _ = (Lφ / (n : ℝ)) * |diffSum x| := by
            rw [hsub, abs_div, abs_of_pos hn_pos]; ring
    have hint_le : ∫ x, (ψAvg x - φ μStar) ∂μ ≤
        ∫ x, (Lφ / (n : ℝ)) * |diffSum x| ∂μ :=
      integral_mono_ae (hψ_int.sub (integrable_const (φ μStar)))
        (hdiffSum_int.abs.const_mul (Lφ / (n : ℝ))) hae_le
    have hint_sub : ∫ x, (ψAvg x - φ μStar) ∂μ = ∫ x, ψAvg x ∂μ - φ μStar := by
      rw [MeasureTheory.integral_sub hψ_int (integrable_const (φ μStar)),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    rw [hint_sub, integral_const_mul] at hint_le
    have hholder := integral_abs_le_rpow_inv hdiffSum_int (by norm_num : (1 : ℝ) < 2)
      hdiffSum_sq_int
    have hee3_sq : ∫ x : Fin n → ℝ, |diffSum x| ^ (2 : ℝ) ∂μ ≤ (n : ℝ) * σ2 := by
      have hvbe := integral_abs_sum_sub_condExp_rpow_le_sum (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≤ 2) hcoord_int hcoord_rpow
      have hterm_le : ∀ i : Fin n,
          ∫ x : Fin n → ℝ, |coordRV n i x - condMean i x| ^ (2 : ℝ) ∂μ ≤ σ2 := fun i ↦ by
        have hsq := integral_sub_condExp_sq_le hS hX hX_id hX2 n hP_mem i
        have hconv : (fun x : Fin n → ℝ ↦ |coordRV n i x - condMean i x| ^ (2 : ℝ)) =
            fun x : Fin n → ℝ ↦ (coordRV n i x - condMean i x) ^ 2 := by
          ext x; rw [Real.rpow_two, sq_abs]
        rw [hconv]
        exact hsq.trans hcred_le_σ2
      calc ∫ x : Fin n → ℝ, |diffSum x| ^ (2 : ℝ) ∂μ
          ≤ (2 : ℝ) ^ (2 - (2 : ℝ)) * ∑ i : Fin n,
              ∫ x : Fin n → ℝ, |coordRV n i x - condMean i x| ^ (2 : ℝ) ∂μ := hvbe
        _ = ∑ i : Fin n,
              ∫ x : Fin n → ℝ, |coordRV n i x - condMean i x| ^ (2 : ℝ) ∂μ := by simp
        _ ≤ ∑ _i : Fin n, σ2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (n : ℝ) * σ2 := by simp
    have h_ub : ∫ x, ψAvg x ∂μ - φ μStar ≤ Lφ * Real.sqrt (σ2 / (n : ℝ)) := by
      calc ∫ x, ψAvg x ∂μ - φ μStar
          ≤ (Lφ / (n : ℝ)) * ∫ x, |diffSum x| ∂μ := hint_le
        _ ≤ (Lφ / (n : ℝ)) * (∫ x, |diffSum x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hholder (by positivity)
        _ ≤ (Lφ / (n : ℝ)) * ((n : ℝ) * σ2) ^ (1 / (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                hee3_sq (by positivity))
              (by positivity)
        _ = (Lφ / (n : ℝ)) * Real.sqrt ((n : ℝ) * σ2) := by rw [Real.sqrt_eq_rpow]
        _ = Lφ * (Real.sqrt ((n : ℝ) * σ2) / (n : ℝ)) := by ring
        _ = Lφ * Real.sqrt (σ2 / (n : ℝ)) := by rw [hscale]
    rw [hP_S_eq] at h_ub
    rw [hsSup_eq]
    exact h_ub

/-- Uniform `1`-Lipschitz supremum form of **Corollary 3.1**:
`sup_{|φ|_{Lip} ≤ 1} |𝔼̂[φ(S_n / n)] - max_{r ∈ [μ_lo, μ_hi]} φ(r)| ≤ sqrt(σ̄^2(X_0) / n)`. -/
theorem sup_convergence_rate_sublinear_lln_sq {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    {μLo μHi : ℝ}
    (hmean_lo : -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ = μLo)
    (hmean_hi : S.expect ⟨X 0, hX 0⟩ = μHi)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier)
    {n : ℕ} (hn : 1 ≤ n) :
    sSup { d : ℝ | ∃ φ : ℝ → ℝ, IsLipschitzWith 1 φ ∧ ∃ hmem,
      d = |S.expect ⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)), hmem⟩ -
        sSup (φ '' Set.Icc μLo μHi)| } ≤
      Real.sqrt (walleyUpperVariance hS (hX 0) (hX2 0) / (n : ℝ)) := by
  have hconst1 : IsLipschitzWith 1 (fun _ : ℝ ↦ (0 : ℝ)) :=
    ⟨zero_le_one, fun _ _ ↦ by simp⟩
  refine csSup_le ?_ ?_
  · refine ⟨_, ⟨fun _ ↦ 0, hconst1,
      comp_avg_mem hS hcomp hX (by norm_num : (1 : ℝ) < 2) hX2 hconst1 n, rfl⟩⟩
  · rintro d ⟨φ, hφ, hmem, rfl⟩
    simpa only [one_mul] using
      convergence_rate_sublinear_lln_sq hS hcomp hX hX_ind hX_id hmean_lo hmean_hi hX2 hn hφ

end CorollaryUpperVariance

/-! ### 4. Remark 3.1: Credal and uniform-integrable quadratic interval bounds -/

section RemarkQuadraticIntervalRate

private lemma integrable_intervalDist_sq {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    {μLo μHi : ℝ}
    (hmean_lo : -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ = μLo)
    (hmean_hi : S.expect ⟨X 0, hX 0⟩ = μHi)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier)
    {n : ℕ} (hn : 1 ≤ n) {P : ProbabilityMeasure (Fin n → ℝ)}
    (hP : P ∈ credalSet S (fun (i : Fin n) ω ↦ X i.1 ω)) :
    Integrable (fun x : Fin n → ℝ ↦
        (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2)
      (P : Measure (Fin n → ℝ)) ∧
      ∫ x : Fin n → ℝ, (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2
          ∂(P : Measure (Fin n → ℝ)) ≤
        credalUpperVariance S (X 0) / (n : ℝ) := by
  let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  let Xn : Fin n → Ω → ℝ := fun i ω ↦ X i.1 ω
  have hXn : ∀ i, Xn i ∈ S.carrier := fun i ↦ hX i.1
  have hXn2 : ∀ i, (fun ω ↦ |Xn i ω| ^ (2 : ℝ)) ∈ S.carrier := fun i ↦ hX2 i.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let condMean : Fin n → (Fin n → ℝ) → ℝ :=
    fun i ↦ μ[coordRV n i | coordFiltration n i.1]
  have hcondAvg_Icc := condAvg_mem_Icc_ae hS hcomp hX hX_ind hX_id hmean_lo hmean_hi hX2 hn hP
  let diffSum : (Fin n → ℝ) → ℝ :=
    fun x ↦ ∑ i : Fin n, (coordRV n i x - condMean i x)
  have hcoord_int : ∀ i : Fin n, Integrable (coordRV n i) μ := fun i ↦
    (integrable_and_integral_le_of_isLipschitz hS hXn hP (by norm_num : (1 : ℝ) < 2) hXn2
      ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩
      (hXn i)).1
  have hcoord_rpow : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |coordRV n i x| ^ (2 : ℝ)) μ :=
    fun i ↦ (integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP i
      (by norm_num : (1 : ℝ) ≤ 2) (hXn2 i)).1
  have hdiffSum_sq_int : Integrable (fun x ↦ |diffSum x| ^ (2 : ℝ)) μ :=
    integrable_abs_sum_sub_sq hn (fun i ↦ measurable_coordRV n i)
      (fun i ↦ (stronglyMeasurable_condExp (m := coordFiltration n i.1) (μ := μ)
        (f := coordRV n i)).mono ((coordFiltration n).le i.1))
      hcoord_rpow (fun i ↦ (integral_abs_condExp_rpow_le ((coordFiltration n).le i.1)
        (hcoord_int i) (by norm_num : (1 : ℝ) ≤ 2) (hcoord_rpow i)).1)
  have hae_sq_le : (fun x : Fin n → ℝ ↦
      (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2) ≤ᵐ[μ]
      fun x : Fin n → ℝ ↦ (1 / (n : ℝ) ^ 2) * |diffSum x| ^ (2 : ℝ) := by
    filter_upwards [hcondAvg_Icc] with x hx
    have hd_zero : intervalDist μLo μHi ((∑ i : Fin n, condMean i x) / (n : ℝ)) = 0 :=
      intervalDist_eq_zero_of_mem hx
    have hsub : (∑ i : Fin n, x i) / (n : ℝ) - (∑ i : Fin n, condMean i x) / (n : ℝ) =
        diffSum x / (n : ℝ) := by
      simp only [diffSum, coordRV_apply, Finset.sum_sub_distrib, sub_div]
    have hd_le : intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ)) ≤
        |diffSum x| / (n : ℝ) := by
      have h1 := (le_abs_self _).trans (abs_intervalDist_sub_le μLo μHi
        ((∑ i : Fin n, x i) / (n : ℝ)) ((∑ i : Fin n, condMean i x) / (n : ℝ)))
      rw [hd_zero, sub_zero, hsub, abs_div, abs_of_pos hn_pos] at h1
      exact h1
    have h0 : 0 ≤ intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ)) :=
      intervalDist_nonneg _ _ _
    have hsq : (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2 ≤
        (|diffSum x| / (n : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (|diffSum x| / (n : ℝ) -
        intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ)))]
    calc (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2
        ≤ (|diffSum x| / (n : ℝ)) ^ 2 := hsq
      _ = (1 / (n : ℝ) ^ 2) * |diffSum x| ^ (2 : ℝ) := by
          rw [Real.rpow_two]; ring
  have hdist_cont : Continuous (fun x : Fin n → ℝ ↦
      (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2) := by
    have hsum_cont : Continuous (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ihs =>
        simp only [Finset.sum_insert ha]
        exact (continuous_apply a : Continuous fun x : Fin n → ℝ ↦ x a).add ihs
    have havg_cont : Continuous (fun x : Fin n → ℝ ↦ (∑ i : Fin n, x i) / (n : ℝ)) :=
      hsum_cont.div_const _
    have hd_cont : Continuous (intervalDist μLo μHi) :=
      Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
        rw [Real.dist_eq] at hy ⊢
        exact (abs_intervalDist_sub_le μLo μHi y x).trans_lt hy⟩
    exact (hd_cont.comp havg_cont).pow 2
  have hdist_int : Integrable (fun x : Fin n → ℝ ↦
      (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2) μ := by
    refine (hdiffSum_sq_int.const_mul (1 / (n : ℝ) ^ 2)).mono'
      hdist_cont.aestronglyMeasurable ?_
    filter_upwards [hae_sq_le] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hdist_int, ?_⟩
  have hint_mono := integral_mono_ae hdist_int (hdiffSum_sq_int.const_mul (1 / (n : ℝ) ^ 2))
    hae_sq_le
  rw [integral_const_mul] at hint_mono
  have hee3_sq : ∫ x : Fin n → ℝ, |diffSum x| ^ (2 : ℝ) ∂μ ≤
      (n : ℝ) * credalUpperVariance S (X 0) := by
    have hvbe := integral_abs_sum_sub_condExp_rpow_le_sum (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≤ 2) hcoord_int hcoord_rpow
    have hterm_le : ∀ i : Fin n,
        ∫ x : Fin n → ℝ, |coordRV n i x - condMean i x| ^ (2 : ℝ) ∂μ ≤
          credalUpperVariance S (X 0) := fun i ↦ by
      have hsq := integral_sub_condExp_sq_le hS hX hX_id hX2 n hP i
      have hconv : (fun x : Fin n → ℝ ↦ |coordRV n i x - condMean i x| ^ (2 : ℝ)) =
          fun x : Fin n → ℝ ↦ (coordRV n i x - condMean i x) ^ 2 := by
        ext x; rw [Real.rpow_two, sq_abs]
      rwa [hconv]
    calc ∫ x : Fin n → ℝ, |diffSum x| ^ (2 : ℝ) ∂μ
        ≤ (2 : ℝ) ^ (2 - (2 : ℝ)) * ∑ i : Fin n,
            ∫ x : Fin n → ℝ, |coordRV n i x - condMean i x| ^ (2 : ℝ) ∂μ := hvbe
      _ = ∑ i : Fin n,
            ∫ x : Fin n → ℝ, |coordRV n i x - condMean i x| ^ (2 : ℝ) ∂μ := by simp
      _ ≤ ∑ _i : Fin n, credalUpperVariance S (X 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (n : ℝ) * credalUpperVariance S (X 0) := by simp
  calc ∫ x : Fin n → ℝ, (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2 ∂μ
      ≤ (1 / (n : ℝ) ^ 2) * ∫ x : Fin n → ℝ, |diffSum x| ^ (2 : ℝ) ∂μ := hint_mono
    _ ≤ (1 / (n : ℝ) ^ 2) * ((n : ℝ) * credalUpperVariance S (X 0)) :=
        mul_le_mul_of_nonneg_left hee3_sq (by positivity)
    _ = credalUpperVariance S (X 0) / (n : ℝ) := by
        field_simp [hn_pos.ne']

/-- **Remark 3.1 (first display)**: For every credal probability measure
`P ∈ credalSet S X`, the mean squared distance to `[μ_lo, μ_hi]` satisfies
`E_P[d_{[μ_lo, μ_hi]}^2(S̃_n / n)] ≤ σ̄^2 / n`. -/
theorem remark_r1_credal_bound {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    {μLo μHi : ℝ}
    (hmean_lo : -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ = μLo)
    (hmean_hi : S.expect ⟨X 0, hX 0⟩ = μHi)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier)
    {n : ℕ} (hn : 1 ≤ n) {P : ProbabilityMeasure (Fin n → ℝ)}
    (hP : P ∈ credalSet S (fun (i : Fin n) ω ↦ X i.1 ω)) :
    ∫ x : Fin n → ℝ, (intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2
        ∂(P : Measure (Fin n → ℝ)) ≤
      credalUpperVariance S (X 0) / (n : ℝ) :=
  (integrable_intervalDist_sq hS hcomp hX hX_ind hX_id hmean_lo hmean_hi hX2 hn hP).2

private lemma isBoundedLipschitz_min_intervalDist_sq (μLo μHi : ℝ) (N : ℕ) :
    IsBoundedLipschitz (fun t : ℝ ↦ min ((intervalDist μLo μHi t) ^ 2) ((N : ℝ) ^ 2)) := by
  let g : ℝ → ℝ := fun t ↦ min (intervalDist μLo μHi t) (N : ℝ)
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ le_min (intervalDist_nonneg μLo μHi t) (Nat.cast_nonneg N)
  have hg_le : ∀ t, g t ≤ N := fun t ↦ min_le_right _ _
  have hg_lip : ∀ s t, |g s - g t| ≤ |s - t| := fun s t ↦ by
    have hsub1 : intervalDist μLo μHi s - intervalDist μLo μHi t ≤ |s - t| :=
      (le_abs_self _).trans (abs_intervalDist_sub_le μLo μHi s t)
    have hsub2 : intervalDist μLo μHi t - intervalDist μLo μHi s ≤ |s - t| :=
      (le_abs_self _).trans ((abs_intervalDist_sub_le μLo μHi t s).trans_eq (abs_sub_comm t s))
    have h1 : g s ≤ g t + |s - t| := by
      dsimp only [g]
      rcases le_total (intervalDist μLo μHi t) (N : ℝ) with ht | ht
      · rw [min_eq_left ht]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right ht]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    have h2 : g t ≤ g s + |s - t| := by
      dsimp only [g]
      rcases le_total (intervalDist μLo μHi s) (N : ℝ) with hs | hs
      · rw [min_eq_left hs]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right hs]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have heq : (fun t : ℝ ↦ min ((intervalDist μLo μHi t) ^ 2) ((N : ℝ) ^ 2)) =
      fun t : ℝ ↦ (g t) ^ 2 := by
    ext t
    dsimp only [g]
    rcases le_total (intervalDist μLo μHi t) (N : ℝ) with ht | ht
    · rw [min_eq_left ht, min_eq_left]
      have h0 : 0 ≤ intervalDist μLo μHi t := intervalDist_nonneg _ _ _
      nlinarith
    · rw [min_eq_right ht, min_eq_right]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
  rw [heq]
  refine ⟨⟨(N : ℝ) ^ 2, fun t ↦ ?_⟩,
      ⟨2 * (N : ℝ), by positivity, fun s t ↦ ?_⟩⟩
  · rw [abs_of_nonneg (sq_nonneg _)]
    have h0 := hg_nn t
    have h1 := hg_le t
    nlinarith
  · rw [Real.dist_eq]
    have hdiff : (g s) ^ 2 - (g t) ^ 2 = (g s + g t) * (g s - g t) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (hg_nn s) (hg_nn t))]
    exact (mul_le_mul (add_le_add (hg_le s) (hg_le t)) (hg_lip s t)
      (abs_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- **Remark 3.1 (repaired second display under quadratic uniform integrability)**:
Under the quadratic uniform integrability condition
`∀ i, Tendsto (fun lam : ℝ ↦ 𝔼̂[(|X_i|^2 - lam)^+]) atTop (𝓝 0)`,
the squared interval distance `d_{[μ_lo, μ_hi]}^2(S_n / n)` belongs to `S.carrier` and
`𝔼̂[d_{[μ_lo, μ_hi]}^2(S_n / n)] ≤ σ̄^2 / n`. -/
theorem remark_r1_sublinear_bound_of_ui {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X)
    (hX_id : ∀ i, IdenticallyDistributed S (X i) (X 0))
    {μLo μHi : ℝ}
    (hmean_lo : -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ = μLo)
    (hmean_hi : S.expect ⟨X 0, hX 0⟩ = μHi)
    (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier)
    (hUI : ∀ i, Tendsto (fun lam : ℝ ↦
      S.expect ⟨fun ω ↦ max (|X i ω| ^ (2 : ℝ) - lam) 0,
        max_zero_mem hS (S.carrier.sub_mem (hX2 i) (hS.const_mem lam))⟩) atTop (𝓝 0))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ hmem : (fun ω ↦ (intervalDist μLo μHi
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ^ 2) ∈ S.carrier,
      S.expect ⟨fun ω ↦ (intervalDist μLo μHi
          ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ^ 2, hmem⟩ ≤
        credalUpperVariance S (X 0) / (n : ℝ) := by
  have hμ_le : μLo ≤ μHi := by
    rw [← hmean_lo, ← hmean_hi]
    exact hS.neg_expect_neg_le ⟨X 0, hX 0⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y : Ω → ℝ := fun ω ↦
    (intervalDist μLo μHi ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ^ 2
  let ψN : ℕ → (Fin n → ℝ) → ℝ := fun N x ↦
    min ((intervalDist μLo μHi ((∑ i : Fin n, x i) / (n : ℝ))) ^ 2) ((N : ℝ) ^ 2)
  have hψN_bl : ∀ N : ℕ, IsBoundedLipschitz (ψN N) := by
    intro N
    obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := isBoundedLipschitz_min_intervalDist_sq μLo μHi N
    refine ⟨⟨B, fun x ↦ hB _⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
    refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    calc |∑ i : Fin n, x i - ∑ i : Fin n, y i|
        = |∑ i : Fin n, (x i - y i)| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin n, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, dist x y := Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x y i
      _ = dist x y * (n : ℝ) := by simp [mul_comm]
  let Xn : Fin n → Ω → ℝ := fun i ω ↦ X i.1 ω
  have hXn : ∀ i, Xn i ∈ S.carrier := fun i ↦ hX i.1
  let UN : ℕ → Ω → ℝ := fun N ω ↦ ψN N (fun i : Fin n ↦ Xn i ω)
  have hUN_mem : ∀ N : ℕ, UN N ∈ S.carrier := fun N ↦ hS.comp_mem (hψN_bl N) hXn
  have hUN_eq : ∀ N ω, UN N ω = min (Y ω) ((N : ℝ) ^ 2) := fun N ω ↦ by
    dsimp only [UN, ψN, Y, Xn]
    rw [← Fin.sum_univ_eq_sum_range]
  have hY_le_avg : ∀ ω, Y ω ≤
      (2 / (n : ℝ)) * ∑ i ∈ Finset.range n, (|X i ω| ^ (2 : ℝ) + μLo ^ 2) := fun ω ↦ by
    have hd : intervalDist μLo μHi ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ≤
        |(∑ i ∈ Finset.range n, (X i ω - μLo)) / (n : ℝ)| := by
      have havg_eq : (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μLo =
          (∑ i ∈ Finset.range n, (X i ω - μLo)) / (n : ℝ) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [← havg_eq]
      exact intervalDist_le_abs_sub _ ⟨le_rfl, hμ_le⟩
    have h0 : 0 ≤ intervalDist μLo μHi ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) :=
      intervalDist_nonneg _ _ _
    have hsq1 : Y ω ≤ ((∑ i ∈ Finset.range n, |X i ω - μLo|) / (n : ℝ)) ^ 2 := by
      have h1 : intervalDist μLo μHi ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ≤
          (∑ i ∈ Finset.range n, |X i ω - μLo|) / (n : ℝ) :=
        hd.trans (by
          rw [abs_div, abs_of_pos hn_pos]
          exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn_pos.le)
      dsimp only [Y]
      nlinarith [sq_nonneg ((∑ i ∈ Finset.range n, |X i ω - μLo|) / (n : ℝ) -
        intervalDist μLo μHi ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)))]
    have hcs : (∑ i ∈ Finset.range n, |X i ω - μLo|) ^ 2 ≤
        (n : ℝ) * ∑ i ∈ Finset.range n, |X i ω - μLo| ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |X i ω - μLo|)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] using h
    have hsq2 : ((∑ i ∈ Finset.range n, |X i ω - μLo|) / (n : ℝ)) ^ 2 ≤
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (2 * (|X i ω| ^ (2 : ℝ) + μLo ^ 2)) := by
      calc ((∑ i ∈ Finset.range n, |X i ω - μLo|) / (n : ℝ)) ^ 2
          = (∑ i ∈ Finset.range n, |X i ω - μLo|) ^ 2 / (n : ℝ) ^ 2 := by ring
        _ ≤ ((n : ℝ) * ∑ i ∈ Finset.range n, |X i ω - μLo| ^ 2) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hcs (sq_nonneg _)
        _ = (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, |X i ω - μLo| ^ 2 := by
            field_simp [hn_pos.ne']
        _ ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (2 * (|X i ω| ^ (2 : ℝ) + μLo ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            rw [Real.rpow_two, sq_abs, sq_abs]
            nlinarith [sq_nonneg (X i ω + μLo)]
    have heq2 : (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (2 * (|X i ω| ^ (2 : ℝ) + μLo ^ 2)) =
        (2 / (n : ℝ)) * ∑ i ∈ Finset.range n, (|X i ω| ^ (2 : ℝ) + μLo ^ 2) := by
      rw [← Finset.mul_sum]; ring
    exact hsq1.trans (hsq2.trans_eq heq2)
  let ZTail : ℕ → Ω → ℝ := fun N ω ↦
    (4 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0
  have hZTail_mem : ∀ N : ℕ, ZTail N ∈ S.carrier := fun N ↦ by
    have hsum : (fun ω ↦ ∑ i ∈ Finset.range n,
        max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0) ∈ S.carrier := by
      have heq : (fun ω ↦ ∑ i ∈ Finset.range n,
          max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0) =
          ∑ i ∈ Finset.range n, fun ω ↦
            max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0 := by
        ext ω; simp
      rw [heq]
      exact S.carrier.sum_mem fun i _ ↦
        max_zero_mem hS (S.carrier.sub_mem (hX2 i) (hS.const_mem ((N : ℝ) ^ 2 / 4 - μLo ^ 2)))
    exact S.carrier.smul_mem (4 / (n : ℝ)) hsum
  have hDiff_le_ZTail : ∀ N ω, |UN N ω - Y ω| ≤ ZTail N ω := fun N ω ↦ by
    rw [hUN_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _)), neg_sub]
    rcases le_total (Y ω) ((N : ℝ) ^ 2) with hle | hgt
    · rw [min_eq_left hle, sub_self]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    · rw [min_eq_right hgt]
      have hY0 : 0 ≤ Y ω := sq_nonneg _
      have h1 : Y ω - (N : ℝ) ^ 2 ≤ 2 * (Y ω - (N : ℝ) ^ 2 / 2) := by linarith
      have h2 : Y ω - (N : ℝ) ^ 2 / 2 ≤
          (2 / (n : ℝ)) * ∑ i ∈ Finset.range n,
            max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0 := by
        have havgN : (2 / (n : ℝ)) * ∑ _i ∈ Finset.range n, ((N : ℝ) ^ 2 / 4) =
            (N : ℝ) ^ 2 / 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hn_pos.ne']
          ring
        calc Y ω - (N : ℝ) ^ 2 / 2
            ≤ ((2 / (n : ℝ)) * ∑ i ∈ Finset.range n, (|X i ω| ^ (2 : ℝ) + μLo ^ 2)) -
                ((2 / (n : ℝ)) * ∑ _i ∈ Finset.range n, ((N : ℝ) ^ 2 / 4)) :=
              sub_le_sub (hY_le_avg ω) havgN.le
          _ = (2 / (n : ℝ)) * ∑ i ∈ Finset.range n,
                (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
          _ ≤ (2 / (n : ℝ)) * ∑ i ∈ Finset.range n,
                max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦ le_max_left _ _) (by positivity)
      have h3 : 2 * ((2 / (n : ℝ)) * ∑ i ∈ Finset.range n,
            max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0) =
          ZTail N ω := by
        dsimp only [ZTail]; ring
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq h3)
  have hZTail_tendsto : Tendsto (fun N : ℕ ↦
      S.expect ⟨ZTail N, hZTail_mem N⟩) atTop (𝓝 0) := by
    have hlam_tendsto : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) atTop atTop :=
      tendsto_atTop_add_const_right atTop _
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (by norm_num))
    have hsum0 : ∀ m : ℕ, Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range m,
        S.expect ⟨fun ω ↦ max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0,
          max_zero_mem hS (S.carrier.sub_mem (hX2 i)
            (hS.const_mem ((N : ℝ) ^ 2 / 4 - μLo ^ 2)))⟩) atTop (𝓝 0) := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        simp only [Finset.sum_range_succ]
        simpa only [add_zero, Function.comp_def] using ihk.add ((hUI k).comp hlam_tendsto)
    have hsum_tendsto : Tendsto (fun N : ℕ ↦ (4 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        S.expect ⟨fun ω ↦ max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0,
          max_zero_mem hS (S.carrier.sub_mem (hX2 i)
            (hS.const_mem ((N : ℝ) ^ 2 / 4 - μLo ^ 2)))⟩) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hsum0 n).const_mul (4 / (n : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto ?_ ?_
    · intro N
      have h0 : (0 : S.carrier) ≤ ⟨ZTail N, hZTail_mem N⟩ :=
        fun ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      simpa only [hS.expect_zero] using hS.mono h0
    · intro N
      dsimp only
      let g : ℕ → S.carrier := fun i ↦
        ⟨fun ω ↦ max (|X i ω| ^ (2 : ℝ) - ((N : ℝ) ^ 2 / 4 - μLo ^ 2)) 0,
          max_zero_mem hS (S.carrier.sub_mem (hX2 i)
            (hS.const_mem ((N : ℝ) ^ 2 / 4 - μLo ^ 2)))⟩
      have hsub : (⟨ZTail N, hZTail_mem N⟩ : S.carrier) =
          (4 / (n : ℝ)) • ∑ i ∈ Finset.range n, g i := by
        ext ω
        simp only [ZTail, g, Submodule.coe_smul_of_tower, Submodule.coe_sum, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
      have hsum_le : ∀ s : Finset ℕ, S.expect (∑ i ∈ s, g i) ≤ ∑ i ∈ s, S.expect (g i) := by
        intro s
        induction s using Finset.induction with
        | empty => simp [hS.expect_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (hS.add_le _ _).trans (add_le_add le_rfl ih)
      rw [hsub, hS.smul_eq (4 / (n : ℝ)) (by positivity)]
      exact mul_le_mul_of_nonneg_left (hsum_le (Finset.range n)) (by positivity)
  have hY_mem : Y ∈ S.carrier := by
    refine hcomp.2 Y fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hZTail_tendsto) ε hε
    have hN' := hN N le_rfl
    have h0 : 0 ≤ S.expect ⟨ZTail N, hZTail_mem N⟩ := by
      have h0le : (0 : S.carrier) ≤ ⟨ZTail N, hZTail_mem N⟩ :=
        fun ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      simpa only [hS.expect_zero] using hS.mono h0le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hN'
    exact ⟨UN N, hUN_mem N, ZTail N, hZTail_mem N, hDiff_le_ZTail N, hN'⟩
  refine ⟨hY_mem, ?_⟩
  have hUN_cred : ∀ N : ℕ, S.expect ⟨UN N, hUN_mem N⟩ ≤
      credalUpperVariance S (X 0) / (n : ℝ) := fun N ↦ by
    obtain ⟨P, hP_mem, hP_eq⟩ :=
      expect_eq_max_integral_of_isBoundedLipschitz hS hXn (hψN_bl N)
    obtain ⟨hdist_int, hdist_le⟩ :=
      integrable_intervalDist_sq hS hcomp hX hX_ind hX_id hmean_lo hmean_hi hX2 hn hP_mem
    obtain ⟨B, hB⟩ := (hψN_bl N).1
    have hψN_int : Integrable (ψN N) (P : Measure (Fin n → ℝ)) :=
      Integrable.of_bound (hψN_bl N).continuous.aestronglyMeasurable B
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB x)
    have hP_le : ∫ x : Fin n → ℝ, ψN N x ∂(P : Measure (Fin n → ℝ)) ≤
        credalUpperVariance S (X 0) / (n : ℝ) :=
      (integral_mono hψN_int hdist_int fun _ ↦ min_le_left _ _).trans hdist_le
    change S.expect ⟨fun ω ↦ ψN N (fun i : Fin n ↦ Xn i ω), hUN_mem N⟩ ≤ _
    rw [hP_eq]
    exact hP_le
  have hY_tendsto : Tendsto (fun N : ℕ ↦ S.expect ⟨UN N, hUN_mem N⟩) atTop
      (𝓝 (S.expect ⟨Y, hY_mem⟩)) := by
    have hdiff : ∀ N : ℕ, |S.expect ⟨UN N, hUN_mem N⟩ - S.expect ⟨Y, hY_mem⟩| ≤
        S.expect ⟨ZTail N, hZTail_mem N⟩ := fun N ↦
      (hS.abs_expect_sub_le _ _).trans (hS.mono fun ω ↦ hDiff_le_ZTail N ω)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hZTail_tendsto) ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk' := hN k hk
    have h0 : 0 ≤ S.expect ⟨ZTail k, hZTail_mem k⟩ := by
      have h0le : (0 : S.carrier) ≤ ⟨ZTail k, hZTail_mem k⟩ :=
        fun ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      simpa only [hS.expect_zero] using hS.mono h0le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hk'
    rw [Real.dist_eq]
    exact (hdiff k).trans_lt hk'
  exact le_of_tendsto hY_tendsto (Eventually.of_forall hUN_cred)

end RemarkQuadraticIntervalRate

end Papers.arxiv_2107_02465
