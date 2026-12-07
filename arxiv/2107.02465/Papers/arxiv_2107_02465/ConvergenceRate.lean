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

public import Papers.arxiv_2107_02465.ConditionalExpectation
public import PaperLib.Probability.Martingale.VonBahrEsseen
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Independence.Basic

/-!
# Convergence Rate of Peng's Law of Large Numbers Under Sublinear Expectations

This module formalizes Section 3 of Hu, Li, and Li (`arXiv:2107.02465`), establishing the
`L^{1+α}` (`α ∈ (0, 1]`) convergence rate for Peng's law of large numbers under independent and
identically distributed sublinear expectations (`convergence_rate_sublinear_lln`). The `L^2`
upper-variance specializations (Eq. (9), Corollary 3.1, Remark 3.1) are formalized in
`Papers.«arxiv-2107.02465».UpperVarianceRate`.

## Main declarations

* `Papers.«arxiv-2107.02465».intervalDist`: Euclidean distance `d_{[a, b]}(x)` from `x : ℝ` to
  the closed interval `[a, b]`.
* `Papers.«arxiv-2107.02465».walleyUpperVariance`: Walley's upper variance
  `σ̄^2(X) = inf_{μ ∈ [μ_lo, μ_hi]} 𝔼̂[|X - μ|^2]`.
* `Papers.«arxiv-2107.02465».credalUpperVariance`: credal upper variance
  `σ̄^2 = sup_{P ∈ 𝒫} E_P[(X̃_1 - E_P[X̃_1])^2]`.
* `Papers.«arxiv-2107.02465».integral_abs_sum_sub_condExp_rpow_le`: martingale-difference
  von Bahr–Esseen and conditional Jensen estimate (Eq. (8)).
* `Papers.«arxiv-2107.02465».convergence_rate_sublinear_lln`: main `L^{1+α}` convergence rate
  theorem (Theorem 3.1).

## Source correspondence

* Eq. (8): `integral_abs_sum_sub_condExp_rpow_le`.
* Theorem 3.1: `convergence_rate_sublinear_lln`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2107_02465

/-! ### 1. Interval distance and upper variances -/

section IntervalDistAndVariance

/-- Distance `d_{[a, b]}(x) = inf_{y ∈ [a, b]} |x - y|` from `x : ℝ` to `[a, b]`. -/
@[expose] def intervalDist (a b x : ℝ) : ℝ := Metric.infDist x (Set.Icc a b)

/-- Definitional unfolding of `intervalDist`. -/
theorem intervalDist_def (a b x : ℝ) :
    intervalDist a b x = Metric.infDist x (Set.Icc a b) := rfl

/-- `intervalDist a b x` is nonnegative. -/
theorem intervalDist_nonneg (a b x : ℝ) : 0 ≤ intervalDist a b x :=
  Metric.infDist_nonneg

/-- `intervalDist a b` is `1`-Lipschitz on `ℝ`. -/
theorem abs_intervalDist_sub_le (a b x y : ℝ) :
    |intervalDist a b x - intervalDist a b y| ≤ |x - y| := by
  rw [intervalDist_def, intervalDist_def]
  have h1 : Metric.infDist x (Set.Icc a b) ≤ Metric.infDist y (Set.Icc a b) + |x - y| := by
    rw [← Real.dist_eq]
    exact Metric.infDist_le_infDist_add_dist
  have h2 : Metric.infDist y (Set.Icc a b) ≤ Metric.infDist x (Set.Icc a b) + |x - y| := by
    rw [← Real.dist_eq, dist_comm]
    exact Metric.infDist_le_infDist_add_dist
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- For any `y ∈ [a, b]`, `intervalDist a b x ≤ |x - y|`. -/
theorem intervalDist_le_abs_sub {a b : ℝ} (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    intervalDist a b x ≤ |x - y| := by
  rw [intervalDist_def, ← Real.dist_eq]
  exact Metric.infDist_le_dist_of_mem hy

/-- For `a ≤ b`, `intervalDist a b x = 0` whenever `x ∈ [a, b]`. -/
theorem intervalDist_eq_zero_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    intervalDist a b x = 0 :=
  Metric.infDist_zero_of_mem hx

/-- Membership in `S.carrier` of `ω ↦ |X ω - μ| ^ (2 : ℝ)` whenever `X ∈ S.carrier` and
`ω ↦ |X ω| ^ (2 : ℝ)` belongs to `S.carrier`. -/
theorem sq_sub_const_mem {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {X : Ω → ℝ} (hX : X ∈ S.carrier)
    (hX2 : (fun ω ↦ |X ω| ^ (2 : ℝ)) ∈ S.carrier) (μ : ℝ) :
    (fun ω ↦ |X ω - μ| ^ (2 : ℝ)) ∈ S.carrier := by
  have heq : (fun ω ↦ |X ω - μ| ^ (2 : ℝ)) =
      (fun ω ↦ |X ω| ^ (2 : ℝ)) - (2 * μ) • X + (fun _ ↦ μ ^ 2) := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.rpow_two, sq_abs]
    ring
  rw [heq]
  exact S.carrier.add_mem (S.carrier.sub_mem hX2 (S.carrier.smul_mem (2 * μ) hX))
    (hS.const_mem (μ ^ 2))

/-- Walley's upper variance `σ̄^2(X) = inf_{μ ∈ [μ_lo, μ_hi]} 𝔼̂[|X - μ|^2]` (Corollary 3.1). -/
@[expose] def walleyUpperVariance {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {X : Ω → ℝ} (hX : X ∈ S.carrier)
    (hX2 : (fun ω ↦ |X ω| ^ (2 : ℝ)) ∈ S.carrier) : ℝ :=
  let μLo : ℝ := -S.expect ⟨fun ω ↦ -X ω, S.carrier.neg_mem hX⟩
  let μHi : ℝ := S.expect ⟨X, hX⟩
  sInf ((fun μ : ℝ ↦ S.expect ⟨fun ω ↦ |X ω - μ| ^ (2 : ℝ),
    sq_sub_const_mem hS hX hX2 μ⟩) '' Set.Icc μLo μHi)

/-- Definitional unfolding of `walleyUpperVariance`. -/
theorem walleyUpperVariance_def {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {X : Ω → ℝ} (hX : X ∈ S.carrier)
    (hX2 : (fun ω ↦ |X ω| ^ (2 : ℝ)) ∈ S.carrier) :
    walleyUpperVariance hS hX hX2 =
      sInf ((fun μ : ℝ ↦ S.expect ⟨fun ω ↦ |X ω - μ| ^ (2 : ℝ),
        sq_sub_const_mem hS hX hX2 μ⟩) ''
        Set.Icc (-S.expect ⟨fun ω ↦ -X ω, S.carrier.neg_mem hX⟩)
          (S.expect ⟨X, hX⟩)) := rfl

/-- Walley's upper variance is nonnegative. -/
theorem walleyUpperVariance_nonneg {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {X : Ω → ℝ} (hX : X ∈ S.carrier)
    (hX2 : (fun ω ↦ |X ω| ^ (2 : ℝ)) ∈ S.carrier) :
    0 ≤ walleyUpperVariance hS hX hX2 := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨μ, _, rfl⟩
  have h0 : (0 : S.carrier) ≤ ⟨fun ω ↦ |X ω - μ| ^ (2 : ℝ), sq_sub_const_mem hS hX hX2 μ⟩ :=
    fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω - μ)) 2
  simpa only [hS.expect_zero] using hS.mono h0

/-- Walley's upper variance is bounded above by `𝔼̂[|X - μ|^2]` for every `μ ∈ [μ_lo, μ_hi]`. -/
theorem walleyUpperVariance_le {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {X : Ω → ℝ} (hX : X ∈ S.carrier)
    (hX2 : (fun ω ↦ |X ω| ^ (2 : ℝ)) ∈ S.carrier) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (-S.expect ⟨fun ω ↦ -X ω, S.carrier.neg_mem hX⟩)
      (S.expect ⟨X, hX⟩)) :
    walleyUpperVariance hS hX hX2 ≤
      S.expect ⟨fun ω ↦ |X ω - μ| ^ (2 : ℝ), sq_sub_const_mem hS hX hX2 μ⟩ := by
  refine csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩
  rintro _ ⟨ν, _, rfl⟩
  have h0 : (0 : S.carrier) ≤ ⟨fun ω ↦ |X ω - ν| ^ (2 : ℝ), sq_sub_const_mem hS hX hX2 ν⟩ :=
    fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω - ν)) 2
  simpa only [hS.expect_zero] using hS.mono h0

/-- Credal upper variance `σ̄^2 = sup_{P ∈ 𝒫} E_P[(X̃_1 - E_P[X̃_1])^2]` (Remark 3.1). -/
@[expose] def credalUpperVariance {Ω : Type*} (S : SublinearExpectationSpace Ω) (X : Ω → ℝ) : ℝ :=
  sSup ((fun P : ProbabilityMeasure (Fin 1 → ℝ) ↦
    ∫ x : Fin 1 → ℝ, (x 0 - ∫ y : Fin 1 → ℝ, y 0 ∂(P : Measure (Fin 1 → ℝ))) ^ 2
      ∂(P : Measure (Fin 1 → ℝ))) '' credalSet S (fun _ : Fin 1 ↦ X))

/-- Definitional unfolding of `credalUpperVariance`. -/
theorem credalUpperVariance_def {Ω : Type*} (S : SublinearExpectationSpace Ω) (X : Ω → ℝ) :
    credalUpperVariance S X =
      sSup ((fun P : ProbabilityMeasure (Fin 1 → ℝ) ↦
        ∫ x : Fin 1 → ℝ, (x 0 - ∫ y : Fin 1 → ℝ, y 0 ∂(P : Measure (Fin 1 → ℝ))) ^ 2
          ∂(P : Measure (Fin 1 → ℝ))) '' credalSet S (fun _ : Fin 1 ↦ X)) := rfl

end IntervalDistAndVariance

/-! ### 2. Conditional Jensen, martingale-difference bound (Eq. (8)), and `L^p` Hölder -/

section MomentAndMartingaleBounds

private lemma convexOn_abs_rpow {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : |a * x + b * y| ^ r ≤ (a * |x| + b * |y|) ^ r := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
      _ = a * |x| + b * |y| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  exact h1.trans ((convexOn_rpow hr).2 (Set.mem_Ici.mpr (abs_nonneg x))
    (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab)

lemma integral_abs_condExp_rpow_le {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω}
    (hm : m₀ ≤ mΩ) {μ : Measure Ω} [SigmaFinite (μ.trim hm)]
    {f : Ω → ℝ} (hf : Integrable f μ) {r : ℝ} (hr : 1 ≤ r)
    (hfr : Integrable (fun ω ↦ |f ω| ^ r) μ) :
    Integrable (fun ω ↦ |μ[f | m₀] ω| ^ r) μ ∧
      ∫ ω, |μ[f | m₀] ω| ^ r ∂μ ≤ ∫ ω, |f ω| ^ r ∂μ := by
  have hcont : Continuous (fun x : ℝ ↦ |x| ^ r) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have h_ae := (convexOn_abs_rpow hr).map_condExp_le_univ hm hcont.lowerSemicontinuous hf hfr
  have hint : Integrable (fun ω ↦ |μ[f | m₀] ω| ^ r) μ := by
    refine (integrable_condExp (m := m₀) (μ := μ) (f := (fun x : ℝ ↦ |x| ^ r) ∘ f)).mono'
      (hcont.measurable.comp
        ((stronglyMeasurable_condExp (m := m₀) (μ := μ) (f := f)).mono hm).measurable
        ).aestronglyMeasurable ?_
    filter_upwards [h_ae] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    exact hω
  refine ⟨hint, ?_⟩
  calc ∫ ω, |μ[f | m₀] ω| ^ r ∂μ
      ≤ ∫ ω, μ[fun ω' ↦ |f ω'| ^ r | m₀] ω ∂μ :=
        integral_mono_ae hint integrable_condExp h_ae
    _ = ∫ ω, |f ω| ^ r ∂μ := integral_condExp hm

lemma integral_abs_le_rpow_inv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) {p : ℝ} (hp : 1 < p)
    (hfp : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    ∫ ω, |f ω| ∂μ ≤ (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) := by
  set B : ℝ := ∫ ω, |f ω| ^ p ∂μ
  have hB_nn : 0 ≤ B := integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (f ω)) p
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hae0 : (fun ω ↦ |f ω| ^ p) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all μ fun ω ↦ Real.rpow_nonneg (abs_nonneg (f ω)) p) hfp).mp hB0.symm
    have hae_abs0 : (fun ω ↦ |f ω|) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae0] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      exact (Real.rpow_eq_zero (abs_nonneg (f ω)) (by linarith)).mp hω
    rw [integral_congr_ae hae_abs0, integral_zero, ← hB0,
      Real.zero_rpow (one_div_ne_zero (by linarith))]
  · set c : ℝ := B ^ (1 / p)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hB_pos (1 / p)
    set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    have hpt : ∀ ω, |f ω| / c ≤ (|f ω| ^ p / B) / p + 1 / q := fun ω ↦ by
      have hy := Real.young_inequality_of_nonneg
        (div_nonneg (abs_nonneg (f ω)) hc_pos.le) zero_le_one hpq
      have hcp : (|f ω| / c) ^ p = |f ω| ^ p / B := by
        rw [Real.div_rpow (abs_nonneg (f ω)) hc_pos.le]
        dsimp only [c]
        rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
      simpa only [mul_one, Real.one_rpow, hcp] using hy
    have hint1 : Integrable (fun ω ↦ |f ω| / c) μ := hf.abs.div_const c
    have hint2 : Integrable (fun ω ↦ (|f ω| ^ p / B) / p + 1 / q) μ :=
      ((hfp.div_const B).div_const p).add (integrable_const (1 / q))
    have hint_le := integral_mono hint1 hint2 hpt
    rw [integral_div, integral_add ((hfp.div_const B).div_const p) (integrable_const (1 / q)),
      integral_div, integral_div, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul] at hint_le
    have h1 : (B / B) / p + 1 / q = 1 := by
      rw [div_self hB_pos.ne']
      simpa only [one_div] using hpq.inv_add_inv_eq_one
    rw [h1, div_le_one hc_pos] at hint_le
    exact hint_le

private def coordDiff (n : ℕ) (μ : Measure (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hk : k < n then
    coordRV n ⟨k, hk⟩ x - μ[coordRV n ⟨k, hk⟩ | coordFiltration n k] x
  else 0

private lemma isMartingaleDifference_coordDiff (n : ℕ) (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] (hcoord_int : ∀ i : Fin n, Integrable (coordRV n i) μ) :
    IsMartingaleDifference (coordDiff n μ) (coordFiltration n) μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases hk : k < n
    · have heq : coordDiff n μ k =
          fun x ↦ coordRV n ⟨k, hk⟩ x - μ[coordRV n ⟨k, hk⟩ | coordFiltration n k] x := by
        ext x; simp [coordDiff, hk]
      rw [heq]
      have hcoord_sm : StronglyMeasurable[coordFiltration n (k + 1)] (coordRV n ⟨k, hk⟩) := by
        let k' : Fin (min (k + 1) n) := ⟨k, lt_min (Nat.lt_succ_self k) hk⟩
        have hcomp : coordRV n ⟨k, hk⟩ =
            (fun y : Fin (min (k + 1) n) → ℝ ↦ y k') ∘ coordProj n (k + 1) := rfl
        rw [hcomp]
        exact (((continuous_apply k' :
          Continuous fun y : Fin (min (k + 1) n) → ℝ ↦ y k').measurable.comp
          (measurable_iff_comap_le.mpr le_rfl))).stronglyMeasurable
      exact hcoord_sm.sub
        ((stronglyMeasurable_condExp (m := coordFiltration n k) (μ := μ)
          (f := coordRV n ⟨k, hk⟩)).mono ((coordFiltration n).mono (Nat.le_succ k)))
    · have heq : coordDiff n μ k = 0 := by ext x; simp [coordDiff, hk]
      rw [heq]
      exact stronglyMeasurable_zero
  · by_cases hk : k < n
    · have heq : coordDiff n μ k =
          coordRV n ⟨k, hk⟩ - μ[coordRV n ⟨k, hk⟩ | coordFiltration n k] := by
        ext x; simp [coordDiff, hk]
      rw [heq]
      exact (hcoord_int ⟨k, hk⟩).sub integrable_condExp
    · have heq : coordDiff n μ k = 0 := by ext x; simp [coordDiff, hk]
      rw [heq]
      exact integrable_zero _ _ _
  · by_cases hk : k < n
    · have heq : coordDiff n μ k =
          coordRV n ⟨k, hk⟩ - μ[coordRV n ⟨k, hk⟩ | coordFiltration n k] := by
        ext x; simp [coordDiff, hk]
      rw [heq]
      have hsub := condExp_sub (hcoord_int ⟨k, hk⟩)
        (integrable_condExp (m := coordFiltration n k) (μ := μ) (f := coordRV n ⟨k, hk⟩))
        (coordFiltration n k)
      have hid := condExp_condExp_of_le (le_refl (coordFiltration n k))
        ((coordFiltration n).le k) (μ := μ) (f := coordRV n ⟨k, hk⟩)
      filter_upwards [hsub, hid] with x hx1 hx2
      simp only [Pi.sub_apply, Pi.zero_apply] at hx1 hx2 ⊢
      rw [hx1, hx2, sub_self]
    · have heq : coordDiff n μ k = 0 := by ext x; simp [coordDiff, hk]
      rw [heq, condExp_zero]

lemma integral_abs_sum_sub_condExp_rpow_le_sum {n : ℕ}
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hcoord_int : ∀ i : Fin n, Integrable (coordRV n i) μ)
    (hcoord_rpow : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |coordRV n i x| ^ r) μ) :
    ∫ x : Fin n → ℝ,
        |∑ i : Fin n, (coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x)| ^ r ∂μ ≤
      (2 : ℝ) ^ (2 - r) * ∑ i : Fin n,
        ∫ x : Fin n → ℝ, |coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x| ^ r ∂μ := by
  have hmd := isMartingaleDifference_coordDiff n μ hcoord_int
  have hint_diff : ∀ k < n, Integrable (fun x : Fin n → ℝ ↦ |coordDiff n μ k x| ^ r) μ := by
    intro k hk
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ r) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have haesm : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ |coordDiff n μ k x| ^ r) μ :=
      (hcont.measurable.aemeasurable.comp_aemeasurable
        (hmd.integrable k).aemeasurable).aestronglyMeasurable
    have hce := (integral_abs_condExp_rpow_le ((coordFiltration n).le k)
      (hcoord_int ⟨k, hk⟩) hr1.le (hcoord_rpow ⟨k, hk⟩)).1
    refine (((hcoord_rpow ⟨k, hk⟩).add hce).const_mul ((2 : ℝ) ^ (r - 1))).mono' haesm
      (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    simp only [coordDiff, hk, ↓reduceDIte, Pi.add_apply]
    exact abs_sub_rpow_le_two_rpow_mul _ _ r hr1.le
  have hvbe := hmd.integral_abs_martingaleSum_rpow_le hr1 hr2 hint_diff
  have hsum_eq : (fun x : Fin n → ℝ ↦ |martingaleSum (coordDiff n μ) n x| ^ r) =
      fun x : Fin n → ℝ ↦
        |∑ i : Fin n, (coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x)| ^ r := by
    ext x
    congr 2
    rw [martingaleSum_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [coordDiff, i.2]
  have hrhs_eq : (∑ k ∈ Finset.range n, ∫ x : Fin n → ℝ, |coordDiff n μ k x| ^ r ∂μ) =
      ∑ i : Fin n, ∫ x : Fin n → ℝ,
        |coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x| ^ r ∂μ := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [coordDiff, i.2]
  rwa [hsum_eq, hrhs_eq] at hvbe

/-- **Eq. (8)**: For `α ∈ (0, 1]` and `P ∈ credalSet S X`,
`E_P[|∑_i (X̃_i - E_P[X̃_i | ℱ_i])|^{1+α}] ≤ 4 * n * C_α`. -/
theorem integral_abs_sum_sub_condExp_rpow_le {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hX_mom : ∀ i, (fun ω ↦ |X i ω| ^ (1 + α)) ∈ S.carrier)
    (hC_bdd : BddAbove (Set.range fun i ↦
      S.expect ⟨fun ω ↦ |X i ω| ^ (1 + α), hX_mom i⟩))
    (n : ℕ) {P : ProbabilityMeasure (Fin n → ℝ)}
    (hP : P ∈ credalSet S (fun i : Fin n ↦ X i.1)) :
    ∫ x : Fin n → ℝ,
        |∑ i : Fin n, (coordRV n i x -
          (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] x)| ^ (1 + α)
        ∂(P : Measure (Fin n → ℝ)) ≤
      4 * (n : ℝ) * (⨆ i, S.expect ⟨fun ω ↦ |X i ω| ^ (1 + α), hX_mom i⟩) := by
  let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  let Xn : Fin n → Ω → ℝ := fun i ω ↦ X i.1 ω
  have hXn : ∀ i, Xn i ∈ S.carrier := fun i ↦ hX i.1
  have hXn_mom : ∀ i, (fun ω ↦ |Xn i ω| ^ (1 + α)) ∈ S.carrier := fun i ↦ hX_mom i.1
  have hcoord_rpow : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |coordRV n i x| ^ (1 + α)) μ :=
    fun i ↦ (integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP i (by linarith) (hXn_mom i)).1
  have hcoord_int : ∀ i : Fin n, Integrable (coordRV n i) μ := fun i ↦ by
    refine ((integrable_const (1 : ℝ)).add (hcoord_rpow i)).mono'
      (measurable_coordRV n i).aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    change |x i| ≤ 1 + |x i| ^ (1 + α)
    rcases le_or_gt |x i| 1 with h1 | h1
    · linarith [Real.rpow_nonneg (abs_nonneg (x i)) (1 + α)]
    · have hp1 : |x i| ^ (1 : ℝ) ≤ |x i| ^ (1 + α) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      rw [Real.rpow_one] at hp1
      linarith
  have hvbe := integral_abs_sum_sub_condExp_rpow_le_sum (by linarith : 1 < 1 + α)
    (by linarith : 1 + α ≤ 2) hcoord_int hcoord_rpow
  let Cα : ℝ := ⨆ i, S.expect ⟨fun ω ↦ |X i ω| ^ (1 + α), hX_mom i⟩
  have hterm : ∀ i : Fin n,
      ∫ x : Fin n → ℝ, |coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x| ^ (1 + α) ∂μ ≤
        (2 : ℝ) ^ (1 + α) * Cα := fun i ↦ by
    have hce_le := integral_abs_condExp_rpow_le ((coordFiltration n).le i.1)
      (hcoord_int i) (by linarith : 1 ≤ 1 + α) (hcoord_rpow i)
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (1 + α)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hint_sub : Integrable (fun x : Fin n → ℝ ↦
        |coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x| ^ (1 + α)) μ := by
      refine (((hcoord_rpow i).add hce_le.1).const_mul ((2 : ℝ) ^ α)).mono'
        (hcont.measurable.comp ((measurable_coordRV n i).sub
          ((stronglyMeasurable_condExp (m := coordFiltration n i.1) (μ := μ)
            (f := coordRV n i)).mono ((coordFiltration n).le i.1)).measurable)
          ).aestronglyMeasurable
        (ae_of_all μ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have h := abs_sub_rpow_le_two_rpow_mul (coordRV n i x)
        (μ[coordRV n i | coordFiltration n i.1] x) (1 + α) (by linarith)
      rwa [show (1 + α - 1 : ℝ) = α by ring] at h
    have hint_rhs : Integrable (fun x : Fin n → ℝ ↦
        (2 : ℝ) ^ α * (|coordRV n i x| ^ (1 + α) +
          |μ[coordRV n i | coordFiltration n i.1] x| ^ (1 + α))) μ :=
      ((hcoord_rpow i).add hce_le.1).const_mul ((2 : ℝ) ^ α)
    have hmono := integral_mono hint_sub hint_rhs fun x ↦ by
      have h := abs_sub_rpow_le_two_rpow_mul (coordRV n i x)
        (μ[coordRV n i | coordFiltration n i.1] x) (1 + α) (by linarith)
      rwa [show (1 + α - 1 : ℝ) = α by ring] at h
    rw [integral_const_mul, integral_add (hcoord_rpow i) hce_le.1] at hmono
    have hmom_le : ∫ x : Fin n → ℝ, |coordRV n i x| ^ (1 + α) ∂μ ≤ Cα :=
      (integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP i
        (by linarith) (hXn_mom i)).2.trans (le_ciSup hC_bdd i.1)
    calc ∫ x : Fin n → ℝ,
          |coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x| ^ (1 + α) ∂μ
        ≤ (2 : ℝ) ^ α * (∫ x, |coordRV n i x| ^ (1 + α) ∂μ +
            ∫ x, |μ[coordRV n i | coordFiltration n i.1] x| ^ (1 + α) ∂μ) := hmono
      _ ≤ (2 : ℝ) ^ α * (Cα + Cα) := by
          gcongr
          exact hce_le.2.trans hmom_le
      _ = (2 : ℝ) ^ (1 + α) * Cα := by
          rw [← two_mul, ← mul_assoc, Real.rpow_add zero_lt_two, Real.rpow_one]
          ring
  have hsum_le : (∑ i : Fin n, ∫ x : Fin n → ℝ,
      |coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x| ^ (1 + α) ∂μ) ≤
      (n : ℝ) * ((2 : ℝ) ^ (1 + α) * Cα) := by
    calc (∑ i : Fin n, ∫ x : Fin n → ℝ,
            |coordRV n i x - μ[coordRV n i | coordFiltration n i.1] x| ^ (1 + α) ∂μ)
        ≤ ∑ _i : Fin n, (2 : ℝ) ^ (1 + α) * Cα :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * ((2 : ℝ) ^ (1 + α) * Cα) := by simp
  have h2eq : (2 : ℝ) ^ (2 - (1 + α)) * ((n : ℝ) * ((2 : ℝ) ^ (1 + α) * Cα)) =
      4 * (n : ℝ) * Cα := by
    have hpow : (2 : ℝ) ^ (2 - (1 + α)) * (2 : ℝ) ^ (1 + α) = 4 := by
      rw [← Real.rpow_add zero_lt_two, show (2 - (1 + α)) + (1 + α) = (2 : ℝ) by ring]
      norm_num
    calc (2 : ℝ) ^ (2 - (1 + α)) * ((n : ℝ) * ((2 : ℝ) ^ (1 + α) * Cα))
        = ((2 : ℝ) ^ (2 - (1 + α)) * (2 : ℝ) ^ (1 + α)) * (n : ℝ) * Cα := by ring
      _ = 4 * (n : ℝ) * Cα := by rw [hpow]
  exact hvbe.trans ((mul_le_mul_of_nonneg_left hsum_le
    (Real.rpow_nonneg zero_le_two _)).trans_eq h2eq)

end MomentAndMartingaleBounds

/-! ### 3. Main `L^{1+α}` convergence rate theorem (Theorem 3.1) -/

section MainConvergenceRate

/-- Composition `ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / n)` lies in `S.carrier` when `S` is
complete, `𝔼̂[|X_i|^r] < ∞` (`r > 1`), and `φ ∈ C_{Lip}(ℝ)`. -/
theorem comp_avg_mem {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (hcomp : IsComplete S)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {Lφ : ℝ} {φ : ℝ → ℝ} (hφ : IsLipschitzWith Lφ φ) (n : ℕ) :
    (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ∈ S.carrier := by
  let ψ : (Fin n → ℝ) → ℝ := fun x ↦ φ ((∑ i : Fin n, x i) / (n : ℝ))
  have hψ : IsLipschitz ψ := by
    refine ⟨Lφ, hφ.1, fun x y ↦ ?_⟩
    refine (hφ.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hφ.1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Subsingleton.elim x y]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      calc |∑ i : Fin n, x i - ∑ i : Fin n, y i|
          = |∑ i : Fin n, (x i - y i)| := by rw [Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin n, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, dist x y :=
            Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x y i
        _ = dist x y * (n : ℝ) := by simp [mul_comm]
  have heq : (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) =
      fun ω ↦ ψ (fun i : Fin n ↦ X i.1 ω) := by
    ext ω; dsimp only [ψ]; rw [← Fin.sum_univ_eq_sum_range]
  exact heq ▸ hcomp.comp_lipschitz_mem hS (X := fun (i : Fin n) ω ↦ X i.1 ω)
    (fun i ↦ hX i.1) hr (fun i ↦ hXr i.1) hψ

lemma credalSet_convex {Ω : Type*} (S : SublinearExpectationSpace Ω)
    {n : ℕ} (X : Fin n → Ω → ℝ) {P₁ P₂ : ProbabilityMeasure (Fin n → ℝ)}
    (hP₁ : P₁ ∈ credalSet S X) (hP₂ : P₂ ∈ credalSet S X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (⟨ENNReal.ofReal t • (P₁ : Measure (Fin n → ℝ)) +
        ENNReal.ofReal (1 - t) • (P₂ : Measure (Fin n → ℝ)),
      ⟨by
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          measure_univ, mul_one, ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1),
          add_sub_cancel, ENNReal.ofReal_one]⟩⟩ : ProbabilityMeasure (Fin n → ℝ)) ∈
      credalSet S X := by
  intro φ hφ hmem
  let μ₁ : Measure (Fin n → ℝ) := (P₁ : Measure (Fin n → ℝ))
  let μ₂ : Measure (Fin n → ℝ) := (P₂ : Measure (Fin n → ℝ))
  obtain ⟨B, hB⟩ := hφ.1
  have hint₁ : Integrable φ (ENNReal.ofReal t • μ₁) :=
    (Integrable.of_bound hφ.continuous.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB x)).smul_measure
      ENNReal.ofReal_ne_top
  have hint₂ : Integrable φ (ENNReal.ofReal (1 - t) • μ₂) :=
    (Integrable.of_bound hφ.continuous.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB x)).smul_measure
      ENNReal.ofReal_ne_top
  change ∫ x, φ x ∂(ENNReal.ofReal t • μ₁ + ENNReal.ofReal (1 - t) • μ₂) ≤ _
  rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), smul_eq_mul,
    smul_eq_mul]
  have h1 := hP₁ φ hφ hmem
  have h2 := hP₂ φ hφ hmem
  calc t * ∫ x, φ x ∂μ₁ + (1 - t) * ∫ x, φ x ∂μ₂
      ≤ t * S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩ +
          (1 - t) * S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ht0)
          (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1))
    _ = S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩ := by ring

lemma integral_pi_le_of_isSeqIndependent {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier) (hX_ind : IsSeqIndependent S X)
    (n : ℕ) (Q : Fin n → ProbabilityMeasure ℝ)
    (hQ : ∀ (i : Fin n) (g : ℝ → ℝ), IsBoundedLipschitz g →
      ∀ hmem : (fun ω ↦ g (X i.1 ω)) ∈ S.carrier,
        ∫ y, g y ∂(Q i : Measure ℝ) ≤ S.expect ⟨fun ω ↦ g (X i.1 ω), hmem⟩) :
    MeasureTheory.ProbabilityMeasure.pi Q ∈ credalSet S (fun (i : Fin n) ω ↦ X i.1 ω) := by
  induction n generalizing X with
  | zero =>
    intro φ _ hmem
    have hconst : (fun x : Fin 0 → ℝ ↦ φ x) = fun _ ↦ φ Fin.elim0 := by
      ext x; rw [Subsingleton.elim x Fin.elim0]
    have hconstS : (⟨fun ω ↦ φ (fun i : Fin 0 ↦ X i.1 ω), hmem⟩ : S.carrier) =
        ⟨fun _ ↦ φ Fin.elim0, hS.const_mem (φ Fin.elim0)⟩ := by
      ext ω; simp [Subsingleton.elim (fun i : Fin 0 ↦ X i.1 ω) Fin.elim0]
    rw [hconst, integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul, hconstS, hS.expect_const]
  | succ m ih =>
    intro ψ hψ hmem
    let last : Fin (m + 1) := Fin.last m
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) last
    have hmp : MeasurePreserving e
        (Measure.pi fun i : Fin (m + 1) ↦ (Q i : Measure ℝ))
        ((Q last : Measure ℝ).prod
          (Measure.pi fun j : Fin m ↦ (Q (last.succAbove j) : Measure ℝ))) :=
      measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) ↦ (Q i : Measure ℝ)) last
    let φprod : (Fin m → ℝ) × ℝ → ℝ := fun p ↦ ψ (e.symm (p.2, p.1))
    have he_last : ∀ (y : ℝ) (u : Fin m → ℝ), e.symm (y, u) last = y :=
      fun y u ↦ congrArg Prod.fst (e.apply_symm_apply (y, u))
    have he_succ : ∀ (y : ℝ) (u : Fin m → ℝ) (j : Fin m),
        e.symm (y, u) (last.succAbove j) = u j :=
      fun y u j ↦ congrFun (congrArg Prod.snd (e.apply_symm_apply (y, u))) j
    have hφprod : IsBoundedLipschitz φprod := by
      obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hψ
      refine ⟨⟨B, fun p ↦ hB _⟩, ⟨L, hL0, fun p q ↦ ?_⟩⟩
      refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [dist_pi_le_iff dist_nonneg]
      intro i
      rcases eq_or_ne i last with rfl | hi
      · rw [he_last, he_last, Prod.dist_eq]
        exact le_max_right _ _
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [he_succ, he_succ, Prod.dist_eq]
        exact (dist_le_pi_dist p.1 q.1 j).trans (le_max_left _ _)
    let g : (Fin m → ℝ) → ℝ := fun u ↦
      S.expect ⟨fun ω' ↦ φprod (u, X m ω'),
        hS.comp_one_mem (hφprod.slice_right u) (hX m)⟩
    have hg_bl : IsBoundedLipschitz g :=
      hS.isBoundedLipschitz_iteratedSlice φprod hφprod (hX m)
    let μProd : Measure (Fin m → ℝ) :=
      Measure.pi fun j : Fin m ↦ (Q (last.succAbove j) : Measure ℝ)
    have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ φprod (p.2, p.1))
        ((Q last : Measure ℝ).prod μProd) := by
      obtain ⟨B, hB⟩ := hφprod.1
      exact Integrable.of_bound
        (hφprod.continuous.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable B
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hB (p.2, p.1))
    have hpi_eq : ∫ x, ψ x
        ∂(MeasureTheory.ProbabilityMeasure.pi Q : Measure (Fin (m + 1) → ℝ)) =
        ∫ u, (∫ y, φprod (u, y) ∂(Q last : Measure ℝ)) ∂μProd := by
      change ∫ x, ψ x ∂(Measure.pi fun i : Fin (m + 1) ↦ (Q i : Measure ℝ)) = _
      have h1 : ∫ x, ψ x ∂(Measure.pi fun i : Fin (m + 1) ↦ (Q i : Measure ℝ)) =
          ∫ p : ℝ × (Fin m → ℝ), φprod (p.2, p.1) ∂((Q last : Measure ℝ).prod μProd) := by
        rw [← hmp.integral_comp']
        congr 1; ext x; simp [φprod]
      rw [h1, MeasureTheory.integral_prod_symm _ hint_prod]
    have hinner_le : ∀ u : Fin m → ℝ,
        ∫ y, φprod (u, y) ∂(Q last : Measure ℝ) ≤ g u := fun u ↦
      hQ last (fun y ↦ φprod (u, y)) (hφprod.slice_right u)
        (hS.comp_one_mem (hφprod.slice_right u) (hX m))
    have hint_u : Integrable (fun u : Fin m → ℝ ↦ ∫ y, φprod (u, y) ∂(Q last : Measure ℝ))
        μProd := by
      obtain ⟨B, hB⟩ := hφprod.1
      exact (Integrable.of_bound hφprod.continuous.aestronglyMeasurable B
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hB p)).integral_prod_left
    have hint_g : Integrable g μProd := by
      obtain ⟨B, hB⟩ := hg_bl.1
      exact Integrable.of_bound hg_bl.continuous.aestronglyMeasurable B
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hB u)
    have houter_le : ∫ u, (∫ y, φprod (u, y) ∂(Q last : Measure ℝ)) ∂μProd ≤
        ∫ u, g u ∂μProd := integral_mono hint_u hint_g hinner_le
    have hsucc_eq : ∀ j : Fin m, (last.succAbove j).1 = j.1 := fun j ↦ by
      simp [last]
    have hih := ih hX hX_ind (fun j ↦ Q (last.succAbove j)) (fun j g' hg' hmem' ↦ by
      have hmem'' : (fun ω ↦ g' (X (last.succAbove j).1 ω)) ∈ S.carrier := by
        simpa only [hsucc_eq j] using hmem'
      simpa only [hsucc_eq j] using hQ (last.succAbove j) g' hg' hmem'')
      g hg_bl (hS.comp_mem hg_bl fun j ↦ hX j.1)
    have hih' : ∫ u, g u ∂μProd ≤
        S.expect ⟨fun ω ↦ g (fun j : Fin m ↦ X j.1 ω), hS.comp_mem hg_bl fun j ↦ hX j.1⟩ :=
      hih
    obtain ⟨hSlice, hJoint, hIter, hind_eq⟩ :=
      (hX_ind.isIndependentOf hS hX m) φprod hφprod
    have hIter_eq : (⟨fun ω ↦ g (fun j : Fin m ↦ X j.1 ω),
          hS.comp_mem hg_bl fun j ↦ hX j.1⟩ : S.carrier) =
        ⟨fun ω ↦ S.expect ⟨fun ω' ↦ φprod (fun j : Fin m ↦ X j.1 ω, X m ω'),
          hSlice _⟩, hIter⟩ := by
      ext ω; rfl
    have hJoint_eq : (⟨fun ω ↦ φprod (fun j : Fin m ↦ X j.1 ω, X m ω), hJoint⟩ : S.carrier) =
        ⟨fun ω ↦ ψ (fun i : Fin (m + 1) ↦ X i.1 ω), hmem⟩ := by
      ext ω
      simp only [φprod]
      congr 1
      ext i
      rcases eq_or_ne i last with rfl | hi
      · rw [he_last]; rfl
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [he_succ, hsucc_eq j]
    calc ∫ x, ψ x ∂(MeasureTheory.ProbabilityMeasure.pi Q : Measure (Fin (m + 1) → ℝ))
        = ∫ u, (∫ y, φprod (u, y) ∂(Q last : Measure ℝ)) ∂μProd := hpi_eq
      _ ≤ ∫ u, g u ∂μProd := houter_le
      _ ≤ S.expect ⟨fun ω ↦ g (fun j : Fin m ↦ X j.1 ω),
            hS.comp_mem hg_bl fun j ↦ hX j.1⟩ := hih'
      _ = S.expect ⟨fun ω ↦ φprod (fun j : Fin m ↦ X j.1 ω, X m ω), hJoint⟩ := by
          rw [hIter_eq, ← hind_eq]
      _ = S.expect ⟨fun ω ↦ ψ (fun i : Fin (m + 1) ↦ X i.1 ω), hmem⟩ := by
          rw [hJoint_eq]

lemma exists_product_credal_measure {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X) {μLo μHi : ℝ}
    (hmean_lo : ∀ i, -S.expect ⟨fun ω ↦ -X i ω, S.carrier.neg_mem (hX i)⟩ = μLo)
    (hmean_hi : ∀ i, S.expect ⟨X i, hX i⟩ = μHi)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    (n : ℕ) {μStar : ℝ} (hμStar : μStar ∈ Set.Icc μLo μHi) :
    ∃ PStar : ProbabilityMeasure (Fin n → ℝ),
      PStar ∈ credalSet S (fun (i : Fin n) ω ↦ X i.1 ω) ∧
      Measure.pi (fun i : Fin n ↦
        (PStar : Measure (Fin n → ℝ)).map (Function.eval i)) =
        (PStar : Measure (Fin n → ℝ)) ∧
      (∀ i : Fin n, ∫ x : Fin n → ℝ, x i ∂(PStar : Measure (Fin n → ℝ)) = μStar) ∧
      (∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |x i| ^ r)
          (PStar : Measure (Fin n → ℝ)) ∧
        ∫ x : Fin n → ℝ, |x i| ^ r ∂(PStar : Measure (Fin n → ℝ)) ≤
          S.expect ⟨fun ω ↦ |X i.1 ω| ^ r, hXr i.1⟩) := by
  let Xn : Fin n → Ω → ℝ := fun i ω ↦ X i.1 ω
  have hXn : ∀ i, Xn i ∈ S.carrier := fun i ↦ hX i.1
  have hXnr : ∀ i, (fun ω ↦ |Xn i ω| ^ r) ∈ S.carrier := fun i ↦ hXr i.1
  have h_pair : ∀ i : Fin n, ∃ P : ProbabilityMeasure (Fin n → ℝ),
      P ∈ credalSet S Xn ∧
      ∫ x : Fin n → ℝ, x i ∂(P : Measure (Fin n → ℝ)) = μStar ∧
      ∫ x : Fin n → ℝ, |x i| ^ r ∂(P : Measure (Fin n → ℝ)) ≤
        S.expect ⟨fun ω ↦ |X i.1 ω| ^ r, hXr i.1⟩ := by
    intro i
    have hφ1 : IsLipschitz (fun x : Fin n → ℝ ↦ x i) :=
      ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩
    have hφ2 : IsLipschitz (fun x : Fin n → ℝ ↦ -x i) := by
      simpa only [neg_one_mul] using hφ1.const_mul (-1)
    obtain ⟨P₁, hP₁_mem, hP₁_eq⟩ :=
      expect_eq_max_integral_of_isLipschitz hS hcomp hXn hr hXnr hφ1
    obtain ⟨P₂, hP₂_mem, hP₂_eq⟩ :=
      expect_eq_max_integral_of_isLipschitz hS hcomp hXn hr hXnr hφ2
    have hP₁_mean : ∫ x : Fin n → ℝ, x i ∂(P₁ : Measure (Fin n → ℝ)) = μHi := by
      have h1 : (⟨fun ω ↦ Xn i ω, hcomp.comp_lipschitz_mem hS hXn hr hXnr hφ1⟩ : S.carrier) =
          ⟨X i.1, hX i.1⟩ := by ext ω; rfl
      rw [← hP₁_eq, h1, hmean_hi i.1]
    have hP₂_mean : ∫ x : Fin n → ℝ, x i ∂(P₂ : Measure (Fin n → ℝ)) = μLo := by
      have h2 : (⟨fun ω ↦ -Xn i ω, hcomp.comp_lipschitz_mem hS hXn hr hXnr hφ2⟩ : S.carrier) =
          ⟨fun ω ↦ -X i.1 ω, S.carrier.neg_mem (hX i.1)⟩ := by ext ω; rfl
      have hneg : ∫ x : Fin n → ℝ, (-x i) ∂(P₂ : Measure (Fin n → ℝ)) =
          -∫ x : Fin n → ℝ, x i ∂(P₂ : Measure (Fin n → ℝ)) := integral_neg _
      rw [hneg, h2] at hP₂_eq
      linarith [hmean_lo i.1, hP₂_eq]
    let t : ℝ := if μLo = μHi then 1 else (μStar - μLo) / (μHi - μLo)
    have ht0 : 0 ≤ t := by
      dsimp only [t]; split_ifs with h
      · exact zero_le_one
      · have hlt : 0 < μHi - μLo := sub_pos.mpr (lt_of_le_of_ne (hμStar.1.trans hμStar.2) h)
        exact div_nonneg (sub_nonneg.mpr hμStar.1) hlt.le
    have ht1 : t ≤ 1 := by
      dsimp only [t]; split_ifs with h
      · exact le_rfl
      · have hlt : 0 < μHi - μLo := sub_pos.mpr (lt_of_le_of_ne (hμStar.1.trans hμStar.2) h)
        exact (div_le_one hlt).mpr (sub_le_sub_right hμStar.2 μLo)
    have ht_comb : t * μHi + (1 - t) * μLo = μStar := by
      dsimp only [t]; split_ifs with h
      · have hStar : μStar = μLo := le_antisymm (h ▸ hμStar.2) hμStar.1
        rw [one_mul, sub_self, zero_mul, add_zero, hStar, h]
      · have hne : μHi - μLo ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        field_simp [hne]
        ring
    let Pi : ProbabilityMeasure (Fin n → ℝ) :=
      ⟨ENNReal.ofReal t • (P₁ : Measure (Fin n → ℝ)) +
          ENNReal.ofReal (1 - t) • (P₂ : Measure (Fin n → ℝ)),
        ⟨by
          simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            measure_univ, mul_one, ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1),
            add_sub_cancel, ENNReal.ofReal_one]⟩⟩
    have hPi_mem : Pi ∈ credalSet S Xn := credalSet_convex S Xn hP₁_mem hP₂_mem ht0 ht1
    have hint₁ : Integrable (fun x : Fin n → ℝ ↦ x i) (P₁ : Measure (Fin n → ℝ)) :=
      (integrable_and_integral_le_of_isLipschitz hS hXn hP₁_mem hr hXnr hφ1
        (hXn i)).1
    have hint₂ : Integrable (fun x : Fin n → ℝ ↦ x i) (P₂ : Measure (Fin n → ℝ)) :=
      (integrable_and_integral_le_of_isLipschitz hS hXn hP₂_mem hr hXnr hφ1
        (hXn i)).1
    have hPi_mean : ∫ x : Fin n → ℝ, x i ∂(Pi : Measure (Fin n → ℝ)) = μStar := by
      change ∫ x, x i ∂(ENNReal.ofReal t • (P₁ : Measure (Fin n → ℝ)) +
          ENNReal.ofReal (1 - t) • (P₂ : Measure (Fin n → ℝ))) = μStar
      rw [integral_add_measure (hint₁.smul_measure ENNReal.ofReal_ne_top)
          (hint₂.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht0,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), smul_eq_mul, smul_eq_mul,
        hP₁_mean, hP₂_mean, ht_comb]
    obtain ⟨hr1_int, hr1_le⟩ :=
      integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP₁_mem i hr.le (hXnr i)
    obtain ⟨hr2_int, hr2_le⟩ :=
      integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP₂_mem i hr.le (hXnr i)
    have hPi_rpow : ∫ x : Fin n → ℝ, |x i| ^ r ∂(Pi : Measure (Fin n → ℝ)) ≤
        S.expect ⟨fun ω ↦ |X i.1 ω| ^ r, hXr i.1⟩ := by
      change ∫ x, |x i| ^ r ∂(ENNReal.ofReal t • (P₁ : Measure (Fin n → ℝ)) +
          ENNReal.ofReal (1 - t) • (P₂ : Measure (Fin n → ℝ))) ≤ _
      rw [integral_add_measure (hr1_int.smul_measure ENNReal.ofReal_ne_top)
          (hr2_int.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht0,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), smul_eq_mul, smul_eq_mul]
      calc t * ∫ x, |x i| ^ r ∂(P₁ : Measure (Fin n → ℝ)) +
              (1 - t) * ∫ x, |x i| ^ r ∂(P₂ : Measure (Fin n → ℝ))
          ≤ t * S.expect ⟨fun ω ↦ |X i.1 ω| ^ r, hXr i.1⟩ +
              (1 - t) * S.expect ⟨fun ω ↦ |X i.1 ω| ^ r, hXr i.1⟩ :=
            add_le_add (mul_le_mul_of_nonneg_left hr1_le ht0)
              (mul_le_mul_of_nonneg_left hr2_le (sub_nonneg.mpr ht1))
        _ = S.expect ⟨fun ω ↦ |X i.1 ω| ^ r, hXr i.1⟩ := by ring
    exact ⟨Pi, hPi_mem, hPi_mean, hPi_rpow⟩
  choose P hP_mem hP_mean hP_rpow using h_pair
  have heval_cont : ∀ i : Fin n, Continuous (fun x : Fin n → ℝ ↦ x i) :=
    fun i ↦ continuous_apply i
  let Q : Fin n → ProbabilityMeasure ℝ :=
    fun i ↦ (P i).map (fun x : Fin n → ℝ ↦ x i)
  let PStar : ProbabilityMeasure (Fin n → ℝ) := MeasureTheory.ProbabilityMeasure.pi Q
  have hQ_dom : ∀ (i : Fin n) (g : ℝ → ℝ), IsBoundedLipschitz g →
      ∀ hmem : (fun ω ↦ g (X i.1 ω)) ∈ S.carrier,
        ∫ y, g y ∂(Q i : Measure ℝ) ≤ S.expect ⟨fun ω ↦ g (X i.1 ω), hmem⟩ := by
    intro i g hg hmem
    let ψ : (Fin n → ℝ) → ℝ := fun x ↦ g (x i)
    have hψ : IsBoundedLipschitz ψ := by
      obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hg
      refine ⟨⟨B, fun x ↦ hB (x i)⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
      exact (hL (x i) (y i)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) hL0)
    have hint_map : ∫ y, g y ∂(Q i : Measure ℝ) =
        ∫ x, ψ x ∂(P i : Measure (Fin n → ℝ)) := by
      dsimp only [Q]
      rw [MeasureTheory.ProbabilityMeasure.toMeasure_map]
      exact integral_map (heval_cont i).aemeasurable hg.continuous.aestronglyMeasurable
    rw [hint_map]
    exact (integral_le_of_mem_credalSet hS hXn (hP_mem i) hψ).trans_eq
      (congrArg S.expect rfl)
  have hPStar_mem : PStar ∈ credalSet S Xn :=
    integral_pi_le_of_isSeqIndependent hS hX hX_ind n Q hQ_dom
  have hPStar_eval : ∀ i : Fin n,
      (PStar : Measure (Fin n → ℝ)).map (Function.eval i) = (Q i : Measure ℝ) := by
    intro i
    change (Measure.pi fun j : Fin n ↦ (Q j : Measure ℝ)).map (Function.eval i) = _
    exact (measurePreserving_eval (fun j : Fin n ↦ (Q j : Measure ℝ)) i).map_eq
  have hPStar_pi : Measure.pi (fun i : Fin n ↦
      (PStar : Measure (Fin n → ℝ)).map (Function.eval i)) =
      (PStar : Measure (Fin n → ℝ)) := by
    simp_rw [hPStar_eval]
    exact (MeasureTheory.ProbabilityMeasure.toMeasure_pi Q).symm
  have hPStar_mean : ∀ i : Fin n,
      ∫ x : Fin n → ℝ, x i ∂(PStar : Measure (Fin n → ℝ)) = μStar := by
    intro i
    have h1 : ∫ x : Fin n → ℝ, x i ∂(PStar : Measure (Fin n → ℝ)) =
        ∫ y : ℝ, y ∂(Q i : Measure ℝ) := by
      rw [← hPStar_eval i]
      exact (integral_map (heval_cont i).aemeasurable
        continuous_id.aestronglyMeasurable).symm
    have h2 : ∫ y : ℝ, y ∂(Q i : Measure ℝ) =
        ∫ x : Fin n → ℝ, x i ∂(P i : Measure (Fin n → ℝ)) := by
      dsimp only [Q]
      rw [MeasureTheory.ProbabilityMeasure.toMeasure_map]
      exact integral_map (heval_cont i).aemeasurable continuous_id.aestronglyMeasurable
    rw [h1, h2, hP_mean i]
  have hPStar_rpow : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ |x i| ^ r) (PStar : Measure (Fin n → ℝ)) ∧
        ∫ x : Fin n → ℝ, |x i| ^ r ∂(PStar : Measure (Fin n → ℝ)) ≤
          S.expect ⟨fun ω ↦ |X i.1 ω| ^ r, hXr i.1⟩ := by
    intro i
    obtain ⟨hr_int, _⟩ :=
      integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hPStar_mem i hr.le (hXnr i)
    refine ⟨hr_int, ?_⟩
    have hcont : Continuous (fun y : ℝ ↦ |y| ^ r) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have h1 : ∫ x : Fin n → ℝ, |x i| ^ r ∂(PStar : Measure (Fin n → ℝ)) =
        ∫ y : ℝ, |y| ^ r ∂(Q i : Measure ℝ) := by
      rw [← hPStar_eval i]
      exact (integral_map (heval_cont i).aemeasurable
        hcont.aestronglyMeasurable).symm
    have h2 : ∫ y : ℝ, |y| ^ r ∂(Q i : Measure ℝ) =
        ∫ x : Fin n → ℝ, |x i| ^ r ∂(P i : Measure (Fin n → ℝ)) := by
      dsimp only [Q]
      rw [MeasureTheory.ProbabilityMeasure.toMeasure_map]
      exact integral_map (heval_cont i).aemeasurable hcont.aestronglyMeasurable
    rw [h1, h2]
    exact hP_rpow i
  exact ⟨PStar, hPStar_mem, hPStar_pi, hPStar_mean, hPStar_rpow⟩

/-- **Theorem 3.1**: Let `{X_i}_{i=0}^∞` be independent random variables on a
complete sublinear expectation space `(Ω, ℋ, 𝔼̂)` with `𝔼̂[X_i] = μ_hi` and `-𝔼̂[-X_i] = μ_lo`.
Assume `α ∈ (0, 1]` and `C_α = sup_i 𝔼̂[|X_i|^{1+α}] < ∞`. Then for every `n ≥ 1` and every
`L_φ`-Lipschitz function `φ : ℝ → ℝ`,
`|𝔼̂[φ(S_n / n)] - max_{r ∈ [μ_lo, μ_hi]} φ(r)| ≤ L_φ * (4 * C_α / n^α)^{1/(1+α)}`. -/
theorem convergence_rate_sublinear_lln {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X) {μLo μHi : ℝ}
    (hmean_lo : ∀ i, -S.expect ⟨fun ω ↦ -X i ω, S.carrier.neg_mem (hX i)⟩ = μLo)
    (hmean_hi : ∀ i, S.expect ⟨X i, hX i⟩ = μHi)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hX_mom : ∀ i, (fun ω ↦ |X i ω| ^ (1 + α)) ∈ S.carrier)
    (hC_bdd : BddAbove (Set.range fun i ↦
      S.expect ⟨fun ω ↦ |X i ω| ^ (1 + α), hX_mom i⟩))
    {n : ℕ} (hn : 1 ≤ n) {Lφ : ℝ} {φ : ℝ → ℝ} (hφ : IsLipschitzWith Lφ φ) :
    |S.expect ⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)),
          comp_avg_mem hS hcomp hX (by linarith) hX_mom hφ n⟩ -
        sSup (φ '' Set.Icc μLo μHi)| ≤
      Lφ * (4 * (⨆ i, S.expect ⟨fun ω ↦ |X i ω| ^ (1 + α), hX_mom i⟩) /
        (n : ℝ) ^ α) ^ (1 / (1 + α)) := by
  have hL0 : 0 ≤ Lφ := hφ.1
  have hμ_le : μLo ≤ μHi := by
    rw [← hmean_lo 0, ← hmean_hi 0]
    exact hS.neg_expect_neg_le ⟨X 0, hX 0⟩
  obtain ⟨μStar, hμStar_mem, hμStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hμ_le) hφ.continuous.continuousOn
  have hsSup_eq : sSup (φ '' Set.Icc μLo μHi) = φ μStar :=
    le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hμ_le).image φ)
        (by rintro _ ⟨r, hr, rfl⟩; exact hμStar_max hr))
      (le_csSup ⟨φ μStar, by rintro _ ⟨r, hr, rfl⟩; exact hμStar_max hr⟩
        ⟨μStar, hμStar_mem, rfl⟩)
  let Cα : ℝ := ⨆ i, S.expect ⟨fun ω ↦ |X i ω| ^ (1 + α), hX_mom i⟩
  have hCα_nn : 0 ≤ Cα := by
    have h0 : (0 : S.carrier) ≤ ⟨fun ω ↦ |X 0 ω| ^ (1 + α), hX_mom 0⟩ :=
      fun ω ↦ Real.rpow_nonneg (abs_nonneg (X 0 ω)) (1 + α)
    have h0_le : 0 ≤ S.expect ⟨fun ω ↦ |X 0 ω| ^ (1 + α), hX_mom 0⟩ := by
      simpa only [hS.expect_zero] using hS.mono h0
    exact h0_le.trans (le_ciSup hC_bdd 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1α_pos : 0 < 1 + α := by linarith
  have hscale : (4 * (n : ℝ) * Cα) ^ (1 / (1 + α)) / (n : ℝ) =
      (4 * Cα / (n : ℝ) ^ α) ^ (1 / (1 + α)) := by
    have hn_pow : (n : ℝ) ^ (1 + α) = (n : ℝ) * (n : ℝ) ^ α := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hn_rpow_inv : ((n : ℝ) ^ (1 + α)) ^ (1 / (1 + α)) = (n : ℝ) := by
      rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel h1α_pos.ne', Real.rpow_one]
    calc (4 * (n : ℝ) * Cα) ^ (1 / (1 + α)) / (n : ℝ)
        = (4 * (n : ℝ) * Cα) ^ (1 / (1 + α)) / ((n : ℝ) ^ (1 + α)) ^ (1 / (1 + α)) := by
          rw [hn_rpow_inv]
      _ = ((4 * (n : ℝ) * Cα) / (n : ℝ) ^ (1 + α)) ^ (1 / (1 + α)) := by
          rw [← Real.div_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _)]
      _ = (4 * Cα / (n : ℝ) ^ α) ^ (1 / (1 + α)) := by
          rw [hn_pow]
          congr 1
          field_simp [hn_pos.ne']
  let Xn : Fin n → Ω → ℝ := fun i ω ↦ X i.1 ω
  have hXn : ∀ i, Xn i ∈ S.carrier := fun i ↦ hX i.1
  have hXnr : ∀ i, (fun ω ↦ |Xn i ω| ^ (1 + α)) ∈ S.carrier := fun i ↦ hX_mom i.1
  let ψAvg : (Fin n → ℝ) → ℝ := fun x ↦ φ ((∑ i : Fin n, x i) / (n : ℝ))
  have hψAvg : IsLipschitz ψAvg := by
    refine ⟨Lφ, hφ.1, fun x y ↦ (hφ.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hφ.1)⟩
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    calc |∑ i : Fin n, x i - ∑ i : Fin n, y i|
        = |∑ i : Fin n, (x i - y i)| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin n, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, dist x y := Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x y i
      _ = dist x y * (n : ℝ) := by simp [mul_comm]
  have hAvg_S_eq : (⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)),
        comp_avg_mem hS hcomp hX (by linarith) hX_mom hφ n⟩ : S.carrier) =
      ⟨fun ω ↦ ψAvg (fun i : Fin n ↦ Xn i ω),
        hcomp.comp_lipschitz_mem hS hXn (by linarith) hXnr hψAvg⟩ := by
    ext ω; dsimp only [ψAvg, Xn]; rw [← Fin.sum_univ_eq_sum_range]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · -- Lower bound via product credal measure `PStar`
    obtain ⟨PStar, hPStar_mem, hPStar_pi, hPStar_mean, hPStar_rpow⟩ :=
      exists_product_credal_measure hS hcomp hX hX_ind hmean_lo hmean_hi
        (by linarith) hX_mom n hμStar_mem
    let μStarMeas : Measure (Fin n → ℝ) := (PStar : Measure (Fin n → ℝ))
    obtain ⟨hψ_int, hψ_le⟩ := integrable_and_integral_le_of_isLipschitz hS hXn hPStar_mem
      (by linarith) hXnr hψAvg (hcomp.comp_lipschitz_mem hS hXn (by linarith) hXnr hψAvg)
    have hS_ge : ∫ x, ψAvg x ∂μStarMeas ≤
        S.expect ⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)),
          comp_avg_mem hS hcomp hX (by linarith) hX_mom hφ n⟩ := by
      rw [hAvg_S_eq]; exact hψ_le
    let Y : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i - μStar
    have hY_indep : ProbabilityTheory.iIndepFun Y μStarMeas := by
      have hi0 : ProbabilityTheory.iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
          (Measure.pi fun i : Fin n ↦
            ((PStar : Measure (Fin n → ℝ)).map (Function.eval i))) :=
        ProbabilityTheory.iIndepFun_pi fun i ↦ measurable_id.aemeasurable
      rw [hPStar_pi] at hi0
      exact hi0.comp (fun _ y ↦ y - μStar) fun _ ↦ measurable_id.sub_const μStar
    have hY_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y i) μStarMeas :=
      fun i _ ↦ ((continuous_apply i).sub continuous_const).aemeasurable
    have hY_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ x, Y i x ∂μStarMeas = 0 := by
      intro i _
      have hint_xi : Integrable (fun x : Fin n → ℝ ↦ x i) μStarMeas :=
        (integrable_and_integral_le_of_isLipschitz hS hXn hPStar_mem (by linarith) hXnr
          ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩
          (hXn i)).1
      rw [MeasureTheory.integral_sub hint_xi (integrable_const μStar),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul, hPStar_mean i, sub_self]
    have hY_rpow_int : ∀ i : Fin n, Integrable (fun x ↦ |Y i x| ^ (1 + α)) μStarMeas := by
      intro i
      have hcont : Continuous (fun y : ℝ ↦ |y| ^ (1 + α)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      refine (((hPStar_rpow i).1.add (integrable_const (|μStar| ^ (1 + α)))).const_mul
          ((2 : ℝ) ^ α)).mono'
        (hcont.measurable.comp ((continuous_apply i).sub continuous_const).measurable
          ).aestronglyMeasurable
        (ae_of_all μStarMeas fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have h := abs_sub_rpow_le_two_rpow_mul (x i) μStar (1 + α) (by linarith)
      rwa [show (1 + α - 1 : ℝ) = α by ring] at h
    have hvbe_star := hY_indep.integral_abs_sum_rpow_le (by linarith : 1 < 1 + α)
      (by linarith : 1 + α ≤ 2) hY_meas (fun i _ ↦ hY_rpow_int i) hY_mean
    have hμStar_pow : |μStar| ^ (1 + α) ≤ Cα := by
      have h_lp := integral_abs_le_rpow_inv (μ := μStarMeas)
        (f := fun x : Fin n → ℝ ↦ x ⟨0, hn⟩)
        ((integrable_and_integral_le_of_isLipschitz hS hXn hPStar_mem (by linarith) hXnr
          ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y ⟨0, hn⟩⟩
          (hXn ⟨0, hn⟩)).1)
        (by linarith : 1 < 1 + α) (hPStar_rpow ⟨0, hn⟩).1
      have h_abs_star : |μStar| ≤ (∫ x : Fin n → ℝ, |x ⟨0, hn⟩| ^ (1 + α) ∂μStarMeas) ^
          (1 / (1 + α)) := by
        calc |μStar| = |∫ x : Fin n → ℝ, x ⟨0, hn⟩ ∂μStarMeas| := by rw [hPStar_mean ⟨0, hn⟩]
          _ ≤ ∫ x : Fin n → ℝ, |x ⟨0, hn⟩| ∂μStarMeas :=
              MeasureTheory.norm_integral_le_integral_norm fun x : Fin n → ℝ ↦ x ⟨0, hn⟩
          _ ≤ (∫ x : Fin n → ℝ, |x ⟨0, hn⟩| ^ (1 + α) ∂μStarMeas) ^ (1 / (1 + α)) := h_lp
      calc |μStar| ^ (1 + α)
          ≤ ((∫ x : Fin n → ℝ, |x ⟨0, hn⟩| ^ (1 + α) ∂μStarMeas) ^
              (1 / (1 + α))) ^ (1 + α) :=
            Real.rpow_le_rpow (abs_nonneg _) h_abs_star (by linarith)
        _ = ∫ x : Fin n → ℝ, |x ⟨0, hn⟩| ^ (1 + α) ∂μStarMeas := by
            rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
              one_div_mul_cancel h1α_pos.ne', Real.rpow_one]
        _ ≤ S.expect ⟨fun ω ↦ |X 0 ω| ^ (1 + α), hX_mom 0⟩ := (hPStar_rpow ⟨0, hn⟩).2
        _ ≤ Cα := le_ciSup hC_bdd 0
    have hvbe_bound : ∫ x : Fin n → ℝ, |∑ i : Fin n, Y i x| ^ (1 + α) ∂μStarMeas ≤
        4 * (n : ℝ) * Cα := by
      have hterm_le : ∀ i : Fin n, ∫ x, |Y i x| ^ (1 + α) ∂μStarMeas ≤
          (2 : ℝ) ^ (1 + α) * Cα := fun i ↦ by
        have hmono : ∫ x, |Y i x| ^ (1 + α) ∂μStarMeas ≤
            ∫ x, (2 : ℝ) ^ α * (|x i| ^ (1 + α) + |μStar| ^ (1 + α)) ∂μStarMeas :=
          integral_mono (hY_rpow_int i)
            (((hPStar_rpow i).1.add (integrable_const (|μStar| ^ (1 + α)))).const_mul
              ((2 : ℝ) ^ α)) fun x ↦ by
            have h := abs_sub_rpow_le_two_rpow_mul (x i) μStar (1 + α) (by linarith)
            rwa [show (1 + α - 1 : ℝ) = α by ring] at h
        have hint_add : ∫ x : Fin n → ℝ, (|x i| ^ (1 + α) + |μStar| ^ (1 + α)) ∂μStarMeas =
            ∫ x : Fin n → ℝ, |x i| ^ (1 + α) ∂μStarMeas + |μStar| ^ (1 + α) :=
          (MeasureTheory.integral_add (hPStar_rpow i).1 (integrable_const _)).trans (by
            rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
              one_mul])
        rw [integral_const_mul, hint_add] at hmono
        have hxi_le : ∫ x : Fin n → ℝ, |x i| ^ (1 + α) ∂μStarMeas ≤ Cα :=
          (hPStar_rpow i).2.trans (le_ciSup hC_bdd i.1)
        calc ∫ x, |Y i x| ^ (1 + α) ∂μStarMeas
            ≤ (2 : ℝ) ^ α * (∫ x, |x i| ^ (1 + α) ∂μStarMeas + |μStar| ^ (1 + α)) := hmono
          _ ≤ (2 : ℝ) ^ α * (Cα + Cα) := by gcongr
          _ = (2 : ℝ) ^ (1 + α) * Cα := by
              rw [← two_mul, ← mul_assoc, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      have h2eq : (2 : ℝ) ^ (2 - (1 + α)) * ((n : ℝ) * ((2 : ℝ) ^ (1 + α) * Cα)) =
          4 * (n : ℝ) * Cα := by
        have hpow : (2 : ℝ) ^ (2 - (1 + α)) * (2 : ℝ) ^ (1 + α) = 4 := by
          rw [← Real.rpow_add zero_lt_two, show (2 - (1 + α)) + (1 + α) = (2 : ℝ) by ring]
          norm_num
        calc (2 : ℝ) ^ (2 - (1 + α)) * ((n : ℝ) * ((2 : ℝ) ^ (1 + α) * Cα))
            = ((2 : ℝ) ^ (2 - (1 + α)) * (2 : ℝ) ^ (1 + α)) * (n : ℝ) * Cα := by ring
          _ = 4 * (n : ℝ) * Cα := by rw [hpow]
      calc ∫ x, |∑ i : Fin n, Y i x| ^ (1 + α) ∂μStarMeas
          ≤ (2 : ℝ) ^ (2 - (1 + α)) * ∑ i : Fin n, ∫ x, |Y i x| ^ (1 + α) ∂μStarMeas :=
            hvbe_star
        _ ≤ (2 : ℝ) ^ (2 - (1 + α)) * ∑ _i : Fin n, (2 : ℝ) ^ (1 + α) * Cα := by
            gcongr with i _; exact hterm_le i
        _ = (2 : ℝ) ^ (2 - (1 + α)) * ((n : ℝ) * ((2 : ℝ) ^ (1 + α) * Cα)) := by simp
        _ = 4 * (n : ℝ) * Cα := h2eq
    have hsumY_int : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, Y i x) μStarMeas := by
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hint_xi : Integrable (fun x : Fin n → ℝ ↦ x i) μStarMeas :=
        (integrable_and_integral_le_of_isLipschitz hS hXn hPStar_mem (by linarith) hXnr
          ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩
          (hXn i)).1
      exact hint_xi.sub (integrable_const μStar)
    have hsumY_rpow_int :
        Integrable (fun x : Fin n → ℝ ↦ |∑ i : Fin n, Y i x| ^ (1 + α)) μStarMeas := by
      have hcont : Continuous (fun y : ℝ ↦ |y| ^ (1 + α)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      refine (((integrable_finsetSum Finset.univ fun i _ ↦ hY_rpow_int i).const_mul
          ((n : ℝ) ^ α)).mono'
        (hcont.measurable.aemeasurable.comp_aemeasurable
          hsumY_int.aemeasurable).aestronglyMeasurable
        (ae_of_all μStarMeas fun x ↦ ?_))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hpow_mean := Real.rpow_arith_mean_le_arith_mean_rpow
        (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ) / (n : ℝ))
        (fun i ↦ |Y i x|) (fun _ _ ↦ by positivity)
        (by simp [hn_pos.ne']) (fun _ _ ↦ abs_nonneg _) (by linarith : 1 ≤ 1 + α)
      have h1 : (∑ i : Fin n, (1 : ℝ) / (n : ℝ) * |Y i x|) ^ (1 + α) =
          (∑ i : Fin n, |Y i x|) ^ (1 + α) / (n : ℝ) ^ (1 + α) := by
        rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_one_div,
          Real.div_rpow (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) hn_pos.le]
      have h2 : (∑ i : Fin n, (1 : ℝ) / (n : ℝ) * |Y i x| ^ (1 + α)) =
          (∑ i : Fin n, |Y i x| ^ (1 + α)) / (n : ℝ) := by
        rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_one_div]
      rw [h1, h2] at hpow_mean
      have h3 : (∑ i : Fin n, |Y i x|) ^ (1 + α) ≤
          (n : ℝ) ^ α * ∑ i : Fin n, |Y i x| ^ (1 + α) := by
        have hmul := mul_le_mul_of_nonneg_right hpow_mean (Real.rpow_nonneg hn_pos.le (1 + α))
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos (1 + α)).ne'] at hmul
        have hpow_div : (n : ℝ) ^ (1 + α) / (n : ℝ) = (n : ℝ) ^ α := by
          rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm, mul_div_cancel_right₀ _ hn_pos.ne']
        calc (∑ i : Fin n, |Y i x|) ^ (1 + α)
            ≤ (∑ i : Fin n, |Y i x| ^ (1 + α)) / (n : ℝ) * (n : ℝ) ^ (1 + α) := hmul
          _ = ((n : ℝ) ^ (1 + α) / (n : ℝ)) * ∑ i : Fin n, |Y i x| ^ (1 + α) := by ring
          _ = (n : ℝ) ^ α * ∑ i : Fin n, |Y i x| ^ (1 + α) := by rw [hpow_div]
      exact (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _)
        (by linarith)).trans h3
    have hholder := integral_abs_le_rpow_inv hsumY_int (by linarith : 1 < 1 + α) hsumY_rpow_int
    have hdiff_star : φ μStar - ∫ x, ψAvg x ∂μStarMeas ≤
        Lφ * (4 * Cα / (n : ℝ) ^ α) ^ (1 / (1 + α)) := by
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
      calc φ μStar - ∫ x, ψAvg x ∂μStarMeas
          ≤ (Lφ / (n : ℝ)) * ∫ x, |∑ i : Fin n, Y i x| ∂μStarMeas := hmono
        _ ≤ (Lφ / (n : ℝ)) * (∫ x, |∑ i : Fin n, Y i x| ^ (1 + α) ∂μStarMeas) ^
              (1 / (1 + α)) :=
            mul_le_mul_of_nonneg_left hholder (by positivity)
        _ ≤ (Lφ / (n : ℝ)) * (4 * (n : ℝ) * Cα) ^ (1 / (1 + α)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                hvbe_bound (by positivity))
              (by positivity)
        _ = Lφ * ((4 * (n : ℝ) * Cα) ^ (1 / (1 + α)) / (n : ℝ)) := by ring
        _ = Lφ * (4 * Cα / (n : ℝ) ^ α) ^ (1 / (1 + α)) := by rw [hscale]
    rw [hsSup_eq]
    linarith
  · -- Upper bound via `expect_eq_max_integral_of_isLipschitz` and Proposition 2.1
    obtain ⟨P, hP_mem, hP_eq⟩ := expect_eq_max_integral_of_isLipschitz hS hcomp hXn
      (by linarith) hXnr hψAvg
    let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
    have hP_S_eq : ∫ x, ψAvg x ∂μ =
        S.expect ⟨fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)),
          comp_avg_mem hS hcomp hX (by linarith) hX_mom hφ n⟩ := by
      rw [hAvg_S_eq, hP_eq]
    have hψ_int : Integrable ψAvg μ :=
      (integrable_and_integral_le_of_isLipschitz hS hXn hP_mem (by linarith) hXnr hψAvg
        (hcomp.comp_lipschitz_mem hS hXn (by linarith) hXnr hψAvg)).1
    let condMean : Fin n → (Fin n → ℝ) → ℝ :=
      fun i ↦ μ[coordRV n i | coordFiltration n i.1]
    have hcondMean_int : ∀ i : Fin n, Integrable (condMean i) μ :=
      fun i ↦ integrable_condExp
    have hcondMean_Icc : ∀ i : Fin n, ∀ᵐ x ∂μ, condMean i x ∈ Set.Icc μLo μHi := by
      intro i
      obtain ⟨hlo, hhi⟩ := condExp_coordRV_mem_Icc_of_seq hS hX hX_ind
        (by linarith : 1 < 1 + α) hX_mom n hP_mem i
      filter_upwards [hlo, hhi] with x hxlo hxhi
      rw [hmean_lo i.1] at hxlo
      rw [hmean_hi i.1] at hxhi
      exact ⟨hxlo, hxhi⟩
    have hcondAvg_Icc : ∀ᵐ x ∂μ,
        (∑ i : Fin n, condMean i x) / (n : ℝ) ∈ Set.Icc μLo μHi := by
      have hall : ∀ᵐ x ∂μ, ∀ i : Fin n, condMean i x ∈ Set.Icc μLo μHi :=
        ae_all_iff.mpr hcondMean_Icc
      filter_upwards [hall] with x hx
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hn_pos]
        calc μLo * (n : ℝ) = ∑ _i : Fin n, μLo := by simp [mul_comm]
          _ ≤ ∑ i : Fin n, condMean i x := Finset.sum_le_sum fun i _ ↦ (hx i).1
      · rw [div_le_iff₀ hn_pos]
        calc ∑ i : Fin n, condMean i x ≤ ∑ _i : Fin n, μHi :=
            Finset.sum_le_sum fun i _ ↦ (hx i).2
          _ = μHi * (n : ℝ) := by simp [mul_comm]
    let diffSum : (Fin n → ℝ) → ℝ :=
      fun x ↦ ∑ i : Fin n, (coordRV n i x - condMean i x)
    have hcoord_int : ∀ i : Fin n, Integrable (coordRV n i) μ := fun i ↦
      (integrable_and_integral_le_of_isLipschitz hS hXn hP_mem (by linarith) hXnr
        ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y i⟩
        (hXn i)).1
    have hdiffSum_int : Integrable diffSum μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hcoord_int i).sub (hcondMean_int i)
    have hdiffSum_rpow_int : Integrable (fun x ↦ |diffSum x| ^ (1 + α)) μ := by
      have hcont : Continuous (fun y : ℝ ↦ |y| ^ (1 + α)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have hterm_rpow : ∀ i : Fin n,
          Integrable (fun x ↦ |coordRV n i x - condMean i x| ^ (1 + α)) μ := fun i ↦ by
        have hr_i := (integrable_abs_coordRV_rpow_of_mem_credalSet hS hXn hP_mem i
          (by linarith) (hXnr i)).1
        have hce_i := (integral_abs_condExp_rpow_le ((coordFiltration n).le i.1)
          (hcoord_int i) (by linarith : 1 ≤ 1 + α) hr_i).1
        refine ((hr_i.add hce_i).const_mul ((2 : ℝ) ^ α)).mono'
          (hcont.measurable.comp ((measurable_coordRV n i).sub
            ((stronglyMeasurable_condExp (m := coordFiltration n i.1) (μ := μ)
              (f := coordRV n i)).mono ((coordFiltration n).le i.1)).measurable)
            ).aestronglyMeasurable
          (ae_of_all μ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have h := abs_sub_rpow_le_two_rpow_mul (coordRV n i x) (condMean i x)
          (1 + α) (by linarith)
        rwa [show (1 + α - 1 : ℝ) = α by ring] at h
      refine (((integrable_finsetSum Finset.univ fun i _ ↦ hterm_rpow i).const_mul
          ((n : ℝ) ^ α)).mono'
        (hcont.measurable.aemeasurable.comp_aemeasurable
          hdiffSum_int.aemeasurable).aestronglyMeasurable
        (ae_of_all μ fun x ↦ ?_))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hpow_mean := Real.rpow_arith_mean_le_arith_mean_rpow
        (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ) / (n : ℝ))
        (fun i ↦ |coordRV n i x - condMean i x|) (fun _ _ ↦ by positivity)
        (by simp [hn_pos.ne']) (fun _ _ ↦ abs_nonneg _) (by linarith : 1 ≤ 1 + α)
      have h1 : (∑ i : Fin n, (1 : ℝ) / (n : ℝ) * |coordRV n i x - condMean i x|) ^ (1 + α) =
          (∑ i : Fin n, |coordRV n i x - condMean i x|) ^ (1 + α) / (n : ℝ) ^ (1 + α) := by
        rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_one_div,
          Real.div_rpow (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) hn_pos.le]
      have h2 : (∑ i : Fin n, (1 : ℝ) / (n : ℝ) *
            |coordRV n i x - condMean i x| ^ (1 + α)) =
          (∑ i : Fin n, |coordRV n i x - condMean i x| ^ (1 + α)) / (n : ℝ) := by
        rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_one_div]
      rw [h1, h2] at hpow_mean
      have h3 : (∑ i : Fin n, |coordRV n i x - condMean i x|) ^ (1 + α) ≤
          (n : ℝ) ^ α * ∑ i : Fin n, |coordRV n i x - condMean i x| ^ (1 + α) := by
        have hmul := mul_le_mul_of_nonneg_right hpow_mean (Real.rpow_nonneg hn_pos.le (1 + α))
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos (1 + α)).ne'] at hmul
        have hpow_div : (n : ℝ) ^ (1 + α) / (n : ℝ) = (n : ℝ) ^ α := by
          rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm, mul_div_cancel_right₀ _ hn_pos.ne']
        calc (∑ i : Fin n, |coordRV n i x - condMean i x|) ^ (1 + α)
            ≤ (∑ i : Fin n, |coordRV n i x - condMean i x| ^ (1 + α)) / (n : ℝ) *
                (n : ℝ) ^ (1 + α) := hmul
          _ = ((n : ℝ) ^ (1 + α) / (n : ℝ)) *
                ∑ i : Fin n, |coordRV n i x - condMean i x| ^ (1 + α) := by ring
          _ = (n : ℝ) ^ α * ∑ i : Fin n, |coordRV n i x - condMean i x| ^ (1 + α) := by
              rw [hpow_div]
      exact (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _)
        (by linarith)).trans h3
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
    have hholder := integral_abs_le_rpow_inv hdiffSum_int (by linarith : 1 < 1 + α)
      hdiffSum_rpow_int
    have hee3 := integral_abs_sum_sub_condExp_rpow_le hS hX hα0 hα1 hX_mom hC_bdd n hP_mem
    have h_ub : ∫ x, ψAvg x ∂μ - φ μStar ≤
        Lφ * (4 * Cα / (n : ℝ) ^ α) ^ (1 / (1 + α)) := by
      calc ∫ x, ψAvg x ∂μ - φ μStar
          ≤ (Lφ / (n : ℝ)) * ∫ x, |diffSum x| ∂μ := hint_le
        _ ≤ (Lφ / (n : ℝ)) * (∫ x, |diffSum x| ^ (1 + α) ∂μ) ^ (1 / (1 + α)) :=
            mul_le_mul_of_nonneg_left hholder (by positivity)
        _ ≤ (Lφ / (n : ℝ)) * (4 * (n : ℝ) * Cα) ^ (1 / (1 + α)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                hee3 (by positivity))
              (by positivity)
        _ = Lφ * ((4 * (n : ℝ) * Cα) ^ (1 / (1 + α)) / (n : ℝ)) := by ring
        _ = Lφ * (4 * Cα / (n : ℝ) ^ α) ^ (1 / (1 + α)) := by rw [hscale]
    rw [hP_S_eq] at h_ub
    rw [hsSup_eq]
    exact h_ub

end MainConvergenceRate

end Papers.arxiv_2107_02465
