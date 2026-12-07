module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieao Zhu, Zijian Zhang, Zhongzhichao Wan,
   Linglong Dai, "Finite-Time Capacity: Making Exceed-Shannon Possible?", arXiv:2111.00444 (v3),
   https://arxiv.org/abs/2111.00444. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_00444.OrnsteinUhlenbeckEigenpairs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2111_00444.MercerCapacity

/-!
# Section IV-A, Appendix C, and Appendix D: Exceed-Shannon Theorems 2 and 3

Formalizes Section IV-A (`Theorem 2`, `Theorem 3`, `Remark 3`, `Remark 4`, Eq. (20)),
Appendix C (`L453–499`), and Appendix D (`L501–526`) of Jieao Zhu, Zijian Zhang, Zhongzhichao Wan,
and Linglong Dai, *"Finite-Time Capacity: Making Exceed-Shannon Possible?"* (`arXiv:2111.00444v3`,
`journal.tex`), plus Eq. (7) spectral duality, end-to-end Theorem 1
-> Theorems 2–3 AWGN sample-limit Exceed-Shannon theorems, and a joint channel witness.

## Main declarations
- `ouPsi`, `ouSmallPowerThreshold`, `summable_log_ouEigenvalue`: ratio `ψ(x)`, threshold `δ`, and
  OU Mercer series convergence (Remark 1).
- `integral_expAutocorr_sq_inner`, `integral_integral_expAutocorr_sq`, `ouEigenvalue_sq_tsum_eq`,
  `inv_add_weighted_le_tsum_div_ouEigenvalue`, `inv_sqrt_lt_inv_add_ouPsi`: Appendix C `tr(M²)`,
  weighted Cauchy–Schwarz / Jensen bound, and small-power threshold inequality.
- `theorem_2_exceed_shannon_of_lt_threshold`, `theorem_2_exceed_shannon_small_power`: Theorem 2.
- `ouEigenvalueDeriv`, `hasDerivAt_ouResonantFreq`, `hasDerivAt_ouEigenvalue`,
  `ouEigenvalueDeriv_tsum`, `hasDerivAt_mercerSeriesMutualInfo_ou_time`,
  `tendsto_mercerSeriesRate_ou_nhdsWithin_zero`, `theorem_3_instant_rate_at_origin`: Appendix D
  implicit differentiation, dominated series derivative, and Theorem 3 (`C(0⁺) = P / n₀`).
- `shannonAngularCapacity_expAngularPSD_lt_div`, `exceed_shannon_small_time`,
  `exceed_shannon_both_regimes`, `expNoiseAutocorr_eq_expAutocorr`,
  `tendsto_awgnSampleMutualInfo_ou`, `exceed_shannon_finite_sample_small_power`,
  `exceed_shannon_finite_sample_small_time`, `exceed_shannon_intended_domain_witness`:
  Eq. (20), Remark 3, Eq. (7) noise duality, finite-sample Exceed-Shannon limits, and concrete
  `P = 1, α = 1, n₀ = 1, T = 1` stationary channel witness.

## Source correspondence
`journal.tex` (`arXiv:2111.00444v3`),
Remarks 3–4 (`L356–367`), Appendix C (`L453–499`), and Appendix D (`L501–526`).

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Finset Function MeasureTheory ProbabilityTheory Real Topology
namespace Papers.arxiv_2111_00444

/-! ### 1. Auxiliary function `ψ(x)`, threshold `δ`, and OU eigenvalue bounds -/

/-- Dimensionless ratio `ψ(x) := (1 - exp(-x)) / x` (`journal.tex`, Appendix C, `L492`). -/
def ouPsi (x : ℝ) : ℝ := (1 - Real.exp (-x)) / x
@[simp] theorem ouPsi_apply (x : ℝ) : ouPsi x = (1 - Real.exp (-x)) / x := by rfl
theorem ouPsi_def : ouPsi = fun x ↦ (1 - Real.exp (-x)) / x := by rfl
/-- Strict positivity `0 < ψ(x)` for `0 < x` (`journal.tex`, `L492`). -/
theorem ouPsi_pos {x : ℝ} (hx : 0 < x) : 0 < ouPsi x :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) hx
/-- Strict upper bound `ψ(x) < 1` for `0 < x` (`journal.tex`, `L492`). -/
theorem ouPsi_lt_one {x : ℝ} (hx : 0 < x) : ouPsi x < 1 := by
  rw [ouPsi_apply, div_lt_one hx]; linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
/-- Explicit small-power Exceed-Shannon threshold `δ := n₀ α ψ(2 α T) / (1 - ψ(2 α T))²`
(`journal.tex`, Appendix C, `L496`). -/
def ouSmallPowerThreshold (n₀ α T : ℝ) : ℝ :=
  n₀ * α * ouPsi (2 * α * T) / (1 - ouPsi (2 * α * T)) ^ 2
@[simp] theorem ouSmallPowerThreshold_apply (n₀ α T : ℝ) : ouSmallPowerThreshold n₀ α T =
    n₀ * α * ouPsi (2 * α * T) / (1 - ouPsi (2 * α * T)) ^ 2 := by rfl
theorem ouSmallPowerThreshold_def : ouSmallPowerThreshold =
    fun n₀ α T ↦ n₀ * α * ouPsi (2 * α * T) / (1 - ouPsi (2 * α * T)) ^ 2 := by rfl
/-- Positivity of `ouSmallPowerThreshold n₀ α T` when `0 < n₀, α, T` (`L496`). -/
theorem ouSmallPowerThreshold_pos {n₀ α T : ℝ} (hn₀ : 0 < n₀) (hα : 0 < α) (hT : 0 < T) :
    0 < ouSmallPowerThreshold n₀ α T := by
  have := ouPsi_pos (by positivity : 0 < 2 * α * T)
  have := sub_pos.mpr (ouPsi_lt_one (by positivity : 0 < 2 * α * T))
  rw [ouSmallPowerThreshold_apply]; positivity
/-- Scaling homogeneity `ouEigenvalue P α T k = P * ouEigenvalue 1 α T k`. -/
theorem ouEigenvalue_eq_mul_one (P α T : ℝ) (k : ℕ) :
    ouEigenvalue P α T k = P * ouEigenvalue 1 α T k := by simp only [ouEigenvalue_apply]; ring
private lemma ouEigenvalue_nonneg {P α T : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (k : ℕ) :
    0 ≤ ouEigenvalue P α T k := by rw [ouEigenvalue_apply]; positivity
/-- Summability of `ouEigenvalue P α T` for `0 ≤ P` and `0 < α, T`. -/
theorem ouEigenvalue_summable {P α T : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hT : 0 < T) :
    Summable (ouEigenvalue P α T) := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos; · simp [ouEigenvalue_def]
  exact (isMercerExpansionOnWindow_ou hP_pos hα hT).lam_summable
/-- Termwise trace bound `ouEigenvalue P α T k ≤ P * T` for `0 ≤ P` and `0 < α, T`. -/
theorem ouEigenvalue_le_mul {P α T : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    ouEigenvalue P α T k ≤ P * T := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos; · simp [ouEigenvalue_apply]
  exact (ouEigenvalue_tsum hP_pos hα hT) ▸ (ouEigenvalue_summable hP hα hT).le_tsum k
    (fun j _ ↦ (ouEigenvalue_pos hP_pos hα T j).le)
/-- Convergence of the finite-time Mercer mutual-information series (`Remark 1`, `L232–234`). -/
theorem summable_log_ouEigenvalue {P α T n₀ : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hT : 0 < T)
    (hn₀ : 0 < n₀) : Summable fun k : ℕ ↦ Real.log (1 + ouEigenvalue P α T k / (n₀ / 2)) :=
  ((ouEigenvalue_summable hP hα hT).mul_left (2 / n₀)).of_nonneg_of_le
    (fun k ↦ Real.log_nonneg (le_add_of_nonneg_right
      (div_nonneg (ouEigenvalue_nonneg hP hα (T := T) k) (half_pos hn₀).le))) fun k ↦ by
    have hlam := ouEigenvalue_nonneg hP hα (T := T) k
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ouEigenvalue P α T k / (n₀ / 2)),
      show ouEigenvalue P α T k / (n₀ / 2) = 2 / n₀ * ouEigenvalue P α T k by ring]
private lemma hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c
private lemma hasDerivAt_const_mul_sub (c s r : ℝ) :
    HasDerivAt (fun t ↦ c * (s - t)) (-c) r := by
  simpa using ((hasDerivAt_const r s).sub (hasDerivAt_id r)).const_mul c
private lemma hasDerivAt_const_mul_sub_const (c s r : ℝ) :
    HasDerivAt (fun t ↦ c * (t - s)) c r := by
  simpa using ((hasDerivAt_id r).sub (hasDerivAt_const r s)).const_mul c

/-! ### 2. Appendix C: Hilbert–Schmidt trace `tr(M²)`, Cauchy–Schwarz, and Theorem 2 -/

/-- **Eq. (29)** (`\label{eq_exceed_shannon_special_2_1}`, `L477`): diagonal kernel of `M²` on
`[0, T]` equals `(P² / (2 α)) (2 - exp(-2 α t₁) - exp(-2 α (T - t₁)))`. -/
theorem integral_expAutocorr_sq_inner (P α : ℝ) {T t₁ : ℝ} (hα : 0 < α)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) T) :
    (∫ t₂ in (0 : ℝ)..T, expAutocorr P α t₁ t₂ ^ 2) =
      (P ^ 2 / (2 * α)) * (2 - Real.exp (-2 * α * t₁) - Real.exp (-2 * α * (T - t₁))) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t₂ ↦ expAutocorr P α t₁ t₂ ^ 2) volume a b :=
    fun a b ↦ (by simp only [expAutocorr_apply]; fun_prop : Continuous _).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t₁) (hint t₁ T)]
  let F₁ : ℝ → ℝ := fun t₂ ↦ (P ^ 2 / (2 * α)) * Real.exp (-2 * α * (t₁ - t₂))
  let F₂ : ℝ → ℝ := fun t₂ ↦ -(P ^ 2 / (2 * α)) * Real.exp (-2 * α * (t₂ - t₁))
  have h1 : (∫ t₂ in (0 : ℝ)..t₁, expAutocorr P α t₁ t₂ ^ 2) =
      ∫ t₂ in (0 : ℝ)..t₁, P ^ 2 * Real.exp (-2 * α * (t₁ - t₂)) :=
    intervalIntegral.integral_congr fun t₂ ht₂ ↦ by
      rw [Set.uIcc_of_le ht₁.1] at ht₂; rw [expAutocorr_apply, abs_of_nonneg
        (sub_nonneg.mpr ht₂.2), mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h2 : (∫ t₂ in t₁..T, expAutocorr P α t₁ t₂ ^ 2) =
      ∫ t₂ in t₁..T, P ^ 2 * Real.exp (-2 * α * (t₂ - t₁)) :=
    intervalIntegral.integral_congr fun t₂ ht₂ ↦ by
      rw [Set.uIcc_of_le ht₁.2] at ht₂; rw [expAutocorr_apply, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ht₂.1), mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hF₁ : ∀ t₂ ∈ Set.uIcc (0 : ℝ) t₁, HasDerivAt F₁ (P ^ 2 * Real.exp (-2 * α * (t₁ - t₂))) t₂ :=
    fun t₂ _ ↦ ((hasDerivAt_const_mul_sub (-2 * α) t₁ t₂).exp.const_mul (P ^ 2 / (2 * α))
      ).congr_deriv (by field_simp [hα.ne'])
  have hF₂ : ∀ t₂ ∈ Set.uIcc t₁ T, HasDerivAt F₂ (P ^ 2 * Real.exp (-2 * α * (t₂ - t₁))) t₂ :=
    fun t₂ _ ↦ ((hasDerivAt_const_mul_sub_const (-2 * α) t₁ t₂).exp.const_mul
      (-(P ^ 2 / (2 * α)))).congr_deriv (by field_simp [hα.ne'])
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁ ((by fun_prop : Continuous _
    ).intervalIntegrable 0 t₁), h2, intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂
    ((by fun_prop : Continuous _).intervalIntegrable t₁ T)]
  dsimp only [F₁, F₂]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]; ring
/-- **Eq. (30)** (`\label{eq_exceed_shannon_special_3}`, `L481–486`): Hilbert–Schmidt trace
`∫_0^T ∫_0^T expAutocorr P α t₁ t₂ ^ 2 dt₂ dt₁ = (P² / α) (T - (1 - exp(-2 α T)) / (2 α))`. -/
theorem integral_integral_expAutocorr_sq (P α : ℝ) {T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    (∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..T, expAutocorr P α t₁ t₂ ^ 2) =
      (P ^ 2 / α) * (T - (1 - Real.exp (-2 * α * T)) / (2 * α)) := by
  rw [intervalIntegral.integral_congr fun t₁ ht₁ ↦
    integral_expAutocorr_sq_inner P α hα (Set.uIcc_of_le hT ▸ ht₁)]
  let G : ℝ → ℝ := fun t₁ ↦ (P ^ 2 / (2 * α)) *
    (2 * t₁ + (2 * α)⁻¹ * Real.exp (-2 * α * t₁) - (2 * α)⁻¹ * Real.exp (-2 * α * (T - t₁)))
  have hG : ∀ t₁ ∈ Set.uIcc (0 : ℝ) T, HasDerivAt G ((P ^ 2 / (2 * α)) *
      (2 - Real.exp (-2 * α * t₁) - Real.exp (-2 * α * (T - t₁)))) t₁ := fun t₁ _ ↦
    (((((hasDerivAt_const_mul_id 2 t₁).fun_add
      ((hasDerivAt_const_mul_id (-2 * α) t₁).exp.const_mul (2 * α)⁻¹)).fun_sub
      ((hasDerivAt_const_mul_sub (-2 * α) T t₁).exp.const_mul (2 * α)⁻¹)).const_mul
      (P ^ 2 / (2 * α))).congr_deriv (by field_simp [hα.ne']; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  dsimp only [G]; simp only [mul_zero, sub_self, Real.exp_zero, mul_one, sub_zero, zero_add]
  field_simp [hα.ne']; ring
/-- Closed form for `∑' k, ouEigenvalue P α T k ^ 2`. -/
theorem ouEigenvalue_sq_tsum_eq {P α T : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hT : 0 < T) :
    (∑' k : ℕ, ouEigenvalue P α T k ^ 2) = P ^ 2 * T * (1 - ouPsi (2 * α * T)) / α := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · simp [ouEigenvalue_apply]
  · rw [ouEigenvalue_sq_tsum hP_pos hα hT, integral_integral_expAutocorr_sq P α hα hT.le,
      ouPsi_apply]; field_simp [hα.ne', hT.ne']
private lemma weighted_cauchy_schwarz_inv_add {μ lam : ℕ → ℝ} {n₀ : ℝ}
    (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_sum : HasSum μ 1) (hlam_nn : ∀ k, 0 ≤ lam k)
    (hlam_sum : Summable fun k ↦ lam k * μ k) (hn₀ : 0 < n₀) :
    1 / (1 + (2 / n₀) * ∑' k, lam k * μ k) ≤ ∑' k, μ k / (1 + 2 * lam k / n₀) := by
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (μ k / (1 + 2 * lam k / n₀))
  let b : ℕ → ℝ := fun k ↦ Real.sqrt (μ k * (1 + 2 * lam k / n₀))
  have h1_ge : ∀ k, 1 ≤ 1 + 2 * lam k / n₀ :=
    fun k ↦ le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two (hlam_nn k)) hn₀.le)
  have h1_pos : ∀ k, 0 < 1 + 2 * lam k / n₀ := fun k ↦ lt_of_lt_of_le zero_lt_one (h1_ge k)
  have ha_sq : ∀ k, a k ^ 2 = μ k / (1 + 2 * lam k / n₀) :=
    fun k ↦ Real.sq_sqrt (div_nonneg (hμ_nn k) (h1_pos k).le)
  have hb_sq : ∀ k, b k ^ 2 = μ k + (2 / n₀) * (lam k * μ k) :=
    fun k ↦ by rw [Real.sq_sqrt (mul_nonneg (hμ_nn k) (h1_pos k).le)]; ring
  have hab : ∀ k, a k * b k = μ k := fun k ↦ by
    rw [← Real.sqrt_mul (div_nonneg (hμ_nn k) (h1_pos k).le), mul_left_comm, div_mul_eq_mul_div,
      mul_div_cancel_right₀ _ (h1_pos k).ne', ← sq, Real.sqrt_sq (hμ_nn k)]
  have ha_sum : Summable (fun k ↦ a k ^ 2) := hμ_sum.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    fun k ↦ (ha_sq k).symm ▸ div_le_self (hμ_nn k) (h1_ge k)
  have hb_sum : Summable (fun k ↦ b k ^ 2) := by
    simpa only [hb_sq] using hμ_sum.summable.add (hlam_sum.mul_left (2 / n₀))
  have hb_val : (∑' k, b k ^ 2) = 1 + (2 / n₀) * ∑' k, lam k * μ k := by
    simp_rw [hb_sq]
    rw [hμ_sum.summable.tsum_add (hlam_sum.mul_left (2 / n₀)), hμ_sum.tsum_eq, tsum_mul_left]
  have hle_prod : 1 ≤ (∑' k, a k ^ 2) * (∑' k, b k ^ 2) := by
    simpa only [one_pow] using le_of_tendsto (hμ_sum.pow 2) (Eventually.of_forall fun s ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b; simp_rw [hab] at hcs
      exact hcs.trans (mul_le_mul (ha_sum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _))
        (hb_sum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)))
  have hb_pos : 0 < 1 + (2 / n₀) * ∑' k, lam k * μ k := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by positivity) (tsum_nonneg fun k ↦ mul_nonneg (hlam_nn k) (hμ_nn k)))
  rw [hb_val] at hle_prod; simpa only [ha_sq] using (div_le_iff₀ hb_pos).mpr hle_prod
/-- **Eq. (27)** (`\label{eq_exceed_shannon_special_2}`, `L459–467`):
weighted harmonic-mean / Jensen bound on `(1 + 2 λ_k / n₀)⁻¹`. -/
theorem inv_add_weighted_le_tsum_div_ouEigenvalue {P α T n₀ : ℝ} (hP : 0 < P) (hα : 0 < α)
    (hT : 0 < T) (hn₀ : 0 < n₀) :
    1 / (1 + (2 * P / (n₀ * α)) * (1 - ouPsi (2 * α * T))) ≤
      ∑' k : ℕ, (ouEigenvalue 1 α T k / T) / (1 + 2 * ouEigenvalue P α T k / n₀) := by
  let μ : ℕ → ℝ := fun k ↦ ouEigenvalue 1 α T k / T
  have hμ_sum : HasSum μ 1 := by
    have hs := ((ouEigenvalue_summable zero_le_one hα hT).div_const T).hasSum
    rwa [tsum_div_const, ouEigenvalue_tsum zero_lt_one hα hT, one_mul, div_self hT.ne'] at hs
  have hsq_sum : Summable fun k ↦ ouEigenvalue P α T k ^ 2 :=
    ((ouEigenvalue_summable hP.le hα hT).mul_left (P * T)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      fun k ↦ (sq (ouEigenvalue P α T k)).symm ▸ mul_le_mul_of_nonneg_right
        (ouEigenvalue_le_mul hP.le hα hT k) (ouEigenvalue_pos hP hα T k).le
  have heq : (fun k ↦ ouEigenvalue P α T k * μ k) = fun k ↦ ouEigenvalue P α T k ^ 2 / (P * T) :=
    funext fun k ↦ by
      dsimp only [μ]; rw [ouEigenvalue_eq_mul_one P α T k]; field_simp [hP.ne', hT.ne']
  have htsum_val : (2 / n₀) * ∑' k, ouEigenvalue P α T k * μ k =
      (2 * P / (n₀ * α)) * (1 - ouPsi (2 * α * T)) := by
    rw [heq, tsum_div_const, ouEigenvalue_sq_tsum_eq hP.le hα hT]
    field_simp [hP.ne', hT.ne', hα.ne', hn₀.ne']
  have hcs := weighted_cauchy_schwarz_inv_add
    (fun k ↦ div_nonneg (ouEigenvalue_pos zero_lt_one hα T k).le hT.le) hμ_sum
    (fun k ↦ (ouEigenvalue_pos hP hα T k).le) (heq ▸ hsq_sum.div_const (P * T)) hn₀
  rwa [htsum_val] at hcs
/-- **Eq. (31)** (`\label{eq_exceed_shannon_special_4}`, `L491–496`): strict square-root comparison
for `0 < p < ouSmallPowerThreshold n₀ α T`. -/
theorem inv_sqrt_lt_inv_add_ouPsi {p n₀ α T : ℝ} (hp : 0 < p) (hn₀ : 0 < n₀) (hα : 0 < α)
    (hT : 0 < T) (hpδ : p < ouSmallPowerThreshold n₀ α T) :
    1 / Real.sqrt (1 + 4 * p / (n₀ * α)) <
      1 / (1 + (2 * p / (n₀ * α)) * (1 - ouPsi (2 * α * T))) := by
  let q : ℝ := 1 - ouPsi (2 * α * T); let x : ℝ := 2 * p / (n₀ * α)
  have hq_pos : 0 < q := sub_pos.mpr (ouPsi_lt_one (by positivity))
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hp_rew : p < n₀ * α * (1 - q) / q ^ 2 := by
    simpa only [q, sub_sub_cancel, ouSmallPowerThreshold_apply] using hpδ
  have hx_lt : x < 2 * (1 - q) / q ^ 2 := by
    have : 2 * (n₀ * α * (1 - q) / q ^ 2) / (n₀ * α) = 2 * (1 - q) / q ^ 2 := by
      field_simp [hn₀.ne', hα.ne']
    exact this ▸ div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hp_rew zero_lt_two) (by positivity)
  have hqx_lt : q ^ 2 * x < 2 * (1 - q) := by
    linarith [(lt_div_iff₀ (sq_pos_of_pos hq_pos)).mp hx_lt]
  have hsq_lt : (1 + q * x) ^ 2 < 1 + 2 * x := by nlinarith [mul_lt_mul_of_pos_right hqx_lt hx_pos]
  rw [← show 1 + 2 * x = 1 + 4 * p / (n₀ * α) by dsimp only [x]; ring]
  exact one_div_lt_one_div_of_lt (by positivity) (mul_comm x q ▸ Real.lt_sqrt_of_sq_lt hsq_lt)
/-- Parametric derivative of `p ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue p α T)` for `p > 0`
(`journal.tex`, Appendix C, `L454–457`). -/
theorem hasDerivAt_mercerSeriesMutualInfo_ou_power {α T n₀ p : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hn₀ : 0 < n₀) (hp : 0 < p) :
    HasDerivAt (fun r ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue r α T))
      ((1 / 2 : ℝ) * ∑' k : ℕ,
        (2 * ouEigenvalue 1 α T k / n₀) / (1 + 2 * p * ouEigenvalue 1 α T k / n₀)) p := by
  let g : ℕ → ℝ → ℝ := fun k r ↦ Real.log (1 + 2 * r * ouEigenvalue 1 α T k / n₀)
  let g' : ℕ → ℝ → ℝ :=
    fun k r ↦ (2 * ouEigenvalue 1 α T k / n₀) / (1 + 2 * r * ouEigenvalue 1 α T k / n₀)
  have hu : Summable (fun k ↦ 2 * ouEigenvalue 1 α T k / n₀) :=
    ((ouEigenvalue_summable zero_le_one hα hT).mul_left 2).div_const n₀
  have hg : ∀ k r, r ∈ Set.Ioo (p / 2) (p + 1) → HasDerivAt (g k) (g' k r) r := fun k r hr ↦ by
    have hr0 : 0 < r := lt_trans (half_pos hp) hr.1
    have hlam := ouEigenvalue_pos zero_lt_one hα T k
    exact (((hasDerivAt_const_mul_id (2 * ouEigenvalue 1 α T k / n₀) r).const_add 1
      |>.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)).log
      (by positivity : 0 < 1 + 2 * r * ouEigenvalue 1 α T k / n₀).ne').congr_deriv (by rfl)
  have hg' : ∀ k r, r ∈ Set.Ioo (p / 2) (p + 1) → ‖g' k r‖ ≤ 2 * ouEigenvalue 1 α T k / n₀ :=
    fun k r hr ↦ by
      have hr0 : 0 < r := lt_trans (half_pos hp) hr.1
      have hlam := (ouEigenvalue_pos zero_lt_one hα T k).le
      dsimp only [g']; rw [Real.norm_of_nonneg (div_nonneg (by positivity) (by positivity))]
      exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have hg0 : Summable fun k ↦ g k p := by
    refine (summable_log_ouEigenvalue hp.le hα hT hn₀).congr fun k ↦ ?_
    dsimp only [g]; rw [ouEigenvalue_eq_mul_one p α T k]; ring_nf
  have hp_mem : p ∈ Set.Ioo (p / 2) (p + 1) := ⟨half_lt_self hp, lt_add_one p⟩
  have hd := (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hp_mem hg0
    hp_mem).const_mul (1 / 2 : ℝ)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |> fun h ↦ by
    simpa only [g'] using h
  rw [mercerSeriesMutualInfo_apply]; congr 1
  exact tsum_congr fun k ↦ by dsimp only [g]; rw [ouEigenvalue_eq_mul_one r α T k]; ring_nf
private lemma continuousOn_mercerSeriesMutualInfo_ou_power {α T n₀ P : ℝ} (hα : 0 < α)
    (hT : 0 < T) (hn₀ : 0 < n₀) :
    ContinuousOn (fun r ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue r α T)) (Set.Icc 0 P) := by
  have heq : (fun r ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue r α T)) =
      fun r ↦ (1 / 2 : ℝ) * ∑' k : ℕ, Real.log (1 + 2 * r * ouEigenvalue 1 α T k / n₀) := by
    ext r; rw [mercerSeriesMutualInfo_apply]; congr 1
    exact tsum_congr fun k ↦ by rw [ouEigenvalue_eq_mul_one r α T k]; ring_nf
  rw [heq]
  refine ContinuousOn.const_smul (continuousOn_tsum
    (u := fun k ↦ (2 * P / n₀) * ouEigenvalue 1 α T k)
    (f := fun k r ↦ Real.log (1 + 2 * r * ouEigenvalue 1 α T k / n₀))
    (fun k ↦ ContinuousOn.log (s := Set.Icc 0 P)
      ((by fun_prop : Continuous fun r : ℝ ↦ 1 + 2 * r * ouEigenvalue 1 α T k / n₀).continuousOn)
      fun r hr ↦ (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg
        (mul_nonneg zero_le_two hr.1) (ouEigenvalue_pos zero_lt_one hα T k).le) hn₀.le)).ne')
    ((ouEigenvalue_summable zero_le_one hα hT).mul_left (2 * P / n₀)) fun k r hr ↦ ?_) (1 / 2 : ℝ)
  have hlam := (ouEigenvalue_pos zero_lt_one hα T k).le
  have h1 : 1 ≤ 1 + 2 * r * ouEigenvalue 1 α T k / n₀ :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.1) hlam) hn₀.le)
  rw [Real.norm_of_nonneg (Real.log_nonneg h1)]
  refine (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)] :
    Real.log _ ≤ 2 * r * ouEigenvalue 1 α T k / n₀).trans ?_
  rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 zero_le_two) hn₀.le) hlam
private lemma hasDerivAt_window_shannonAngularCapacity_exp_power {α T n₀ p : ℝ} (hα : 0 < α)
    (hn₀ : 0 < n₀) (hp : 0 < p) :
    HasDerivAt (fun r ↦ T * shannonAngularCapacity (expAngularPSD r α) n₀)
      (T / (n₀ * Real.sqrt (1 + 4 * p / (n₀ * α)))) p := by
  have hev : (fun r ↦ T * shannonAngularCapacity (expAngularPSD r α) n₀) =ᶠ[𝓝 p]
      fun r ↦ (T / 2) * (Real.sqrt (α ^ 2 + 4 * r * α / n₀) - α) := by
    filter_upwards [Ioi_mem_nhds hp] with r hr
    rw [shannonAngularCapacity_expAngularPSD hr.le hα hn₀]; ring
  have hlin : HasDerivAt (fun r : ℝ ↦ α ^ 2 + 4 * r * α / n₀) (4 * α / n₀) p :=
    ((hasDerivAt_const_mul_id (4 * α / n₀) p).const_add (α ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by ring)
  refine ((((hlin.sqrt (by positivity)).sub_const α).const_mul (T / 2)).congr_deriv ?_
    ).congr_of_eventuallyEq hev
  rw [show α ^ 2 + 4 * p * α / n₀ = α ^ 2 * (1 + 4 * p / (n₀ * α)) by field_simp [hn₀.ne'],
    Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  field_simp [hα.ne', hn₀.ne', (by positivity : 0 < 1 + 4 * p / (n₀ * α)).ne']; ring
/-- **Theorem 2** (explicit threshold form, `L314–321`): for `0 < T, n₀, α` and
`0 < P < ouSmallPowerThreshold n₀ α T`, `C_sh < mercerSeriesRate T n₀ (ouEigenvalue P α T)`. -/
theorem theorem_2_exceed_shannon_of_lt_threshold {T n₀ α P : ℝ} (hT : 0 < T) (hn₀ : 0 < n₀)
    (hα : 0 < α) (hP : 0 < P) (hPδ : P < ouSmallPowerThreshold n₀ α T) :
    shannonAngularCapacity (expAngularPSD P α) n₀ <
      mercerSeriesRate T n₀ (ouEigenvalue P α T) := by
  let f₁ : ℝ → ℝ := fun r ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue r α T)
  let f₂ : ℝ → ℝ := fun r ↦ T * shannonAngularCapacity (expAngularPSD r α) n₀
  let g : ℝ → ℝ := fun r ↦ f₁ r - f₂ r
  have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 P) :=
    ((by fun_prop : Continuous fun r : ℝ ↦
        (T / 2) * (Real.sqrt (α ^ 2 + 4 * r * α / n₀) - α)).continuousOn).congr
      fun r hr ↦ by dsimp only [f₂]; rw [shannonAngularCapacity_expAngularPSD hr.1 hα hn₀]; ring
  let g' : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * (∑' k : ℕ,
      (2 * ouEigenvalue 1 α T k / n₀) / (1 + 2 * r * ouEigenvalue 1 α T k / n₀)) -
    T / (n₀ * Real.sqrt (1 + 4 * r / (n₀ * α)))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hP
    ((continuousOn_mercerSeriesMutualInfo_ou_power hα hT hn₀).sub hf₂_cont) fun r hr ↦
      (hasDerivAt_mercerSeriesMutualInfo_ou_power hα hT hn₀ hr.1).fun_sub
        (hasDerivAt_window_shannonAngularCapacity_exp_power hα hn₀ hr.1)
  have hderiv_pos : 0 < g' ξ := by
    have hchain := lt_of_lt_of_le (inv_sqrt_lt_inv_add_ouPsi hξ.1 hn₀ hα hT (hξ.2.trans hPδ))
      (inv_add_weighted_le_tsum_div_ouEigenvalue hξ.1 hα hT hn₀)
    have heq : (fun k ↦ (2 * ouEigenvalue 1 α T k / n₀) /
        (1 + 2 * ξ * ouEigenvalue 1 α T k / n₀)) = fun k ↦ (2 * T / n₀) *
          ((ouEigenvalue 1 α T k / T) / (1 + 2 * ouEigenvalue ξ α T k / n₀)) :=
      funext fun k ↦ by rw [ouEigenvalue_eq_mul_one ξ α T k]; field_simp [hT.ne', hn₀.ne']
    dsimp only [g']; rw [heq, tsum_mul_left]
    linarith [mul_lt_mul_of_pos_left hchain (div_pos hT hn₀),
      show (1 / 2 : ℝ) * ((2 * T / n₀) * ∑' k, (ouEigenvalue 1 α T k / T) /
          (1 + 2 * ouEigenvalue ξ α T k / n₀)) = (T / n₀) *
          ∑' k, (ouEigenvalue 1 α T k / T) / (1 + 2 * ouEigenvalue ξ α T k / n₀) by ring,
      show (T / n₀) * (1 / Real.sqrt (1 + 4 * ξ / (n₀ * α))) =
        T / (n₀ * Real.sqrt (1 + 4 * ξ / (n₀ * α))) by ring]
  have hf₂_zero : f₂ 0 = 0 := by
    dsimp only [f₂]; rw [shannonAngularCapacity_expAngularPSD le_rfl hα hn₀]
    simp [Real.sqrt_sq hα.le]
  rw [show g 0 = 0 by dsimp [g, f₁]; simp [mercerSeriesMutualInfo_apply, ouEigenvalue_apply,
    hf₂_zero], sub_zero, sub_zero] at hslope
  have hg_pos : 0 < g P := (div_pos_iff_of_pos_right hP).mp (hslope.symm ▸ hderiv_pos)
  rw [mercerSeriesRate_eq_div, finiteTimeRate_apply, lt_div_iff₀ hT]; linarith [sub_pos.mp hg_pos]
/-- **Theorem 2** (`\label{th_2}`, `L314–321`): for any fixed `T, n₀, α > 0`, there exists `δ > 0`
such that `shannonAngularCapacity (expAngularPSD P α) n₀ < mercerSeriesRate T n₀ ...` for
`0 < P < δ`. -/
theorem theorem_2_exceed_shannon_small_power {T n₀ α : ℝ} (hT : 0 < T) (hn₀ : 0 < n₀)
    (hα : 0 < α) :
    ∃ δ > 0, ∀ P : ℝ, 0 < P → P < δ →
      shannonAngularCapacity (expAngularPSD P α) n₀ <
        mercerSeriesRate T n₀ (ouEigenvalue P α T) :=
  ⟨ouSmallPowerThreshold n₀ α T, ouSmallPowerThreshold_pos hn₀ hα hT,
    fun _ hP hPδ ↦ theorem_2_exceed_shannon_of_lt_threshold hT hn₀ hα hP hPδ⟩

/-! ### 3. Appendix D: `T`-derivatives, `C(0⁺) = P / n₀`, Theorem 3, and Eq. (20) -/

/-- Exact window-length derivative
`∂λ_k / ∂T = 4 α P ω_k² / ((α² + ω_k²)(T (α² + ω_k²) + 2 α))` (`journal.tex`, App. D). -/
def ouEigenvalueDeriv (P α T : ℝ) (k : ℕ) : ℝ :=
  4 * α * P * ouResonantFreq α T k ^ 2 /
    ((α ^ 2 + ouResonantFreq α T k ^ 2) * (T * (α ^ 2 + ouResonantFreq α T k ^ 2) + 2 * α))
@[simp] theorem ouEigenvalueDeriv_apply (P α T : ℝ) (k : ℕ) : ouEigenvalueDeriv P α T k =
    4 * α * P * ouResonantFreq α T k ^ 2 / ((α ^ 2 + ouResonantFreq α T k ^ 2) *
      (T * (α ^ 2 + ouResonantFreq α T k ^ 2) + 2 * α)) := by rfl
theorem ouEigenvalueDeriv_def (P α T : ℝ) : ouEigenvalueDeriv P α T = fun k ↦
    4 * α * P * ouResonantFreq α T k ^ 2 / ((α ^ 2 + ouResonantFreq α T k ^ 2) *
      (T * (α ^ 2 + ouResonantFreq α T k ^ 2) + 2 * α)) := by rfl
/-- Strict positivity `0 < ouEigenvalueDeriv P α T k` for `0 < P, α, T`. -/
theorem ouEigenvalueDeriv_pos {P α T : ℝ} (hP : 0 < P) (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    0 < ouEigenvalueDeriv P α T k := by
  rw [ouEigenvalueDeriv_apply]; have := ouResonantFreq_pos hα hT k; positivity
private lemma ouEigenvalueDeriv_nonneg {P α T : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hT : 0 < T)
    (k : ℕ) : 0 ≤ ouEigenvalueDeriv P α T k := by
  rw [ouEigenvalueDeriv_apply]; have := ouResonantFreq_pos hα hT k; positivity
/-- Uniform upper bound `ouEigenvalueDeriv P α T k ≤ 2 * P` for `0 ≤ P` and `0 < α, T`. -/
theorem ouEigenvalueDeriv_le_const {P α T : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    ouEigenvalueDeriv P α T k ≤ 2 * P := by
  rw [ouEigenvalueDeriv_apply]; set ω := ouResonantFreq α T k
  have hω := ouResonantFreq_pos hα hT k; rw [div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ 2 * P * T * (α ^ 2 + ω ^ 2) ^ 2 + 4 * α ^ 3 * P by positivity]
/-- Quadratic decay bound `ouEigenvalueDeriv P α T k ≤ (4 α P T / π²) / k²` for `1 ≤ k`
(`journal.tex`, Appendix D, `L515–516`). -/
theorem ouEigenvalueDeriv_le_div_sq {P α T : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hT : 0 < T)
    {k : ℕ} (hk : 1 ≤ k) :
    ouEigenvalueDeriv P α T k ≤ (4 * α * P * T / Real.pi ^ 2) / (k : ℝ) ^ 2 := by
  rw [ouEigenvalueDeriv_apply]; set ω := ouResonantFreq α T k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hω_lb := ouResonantFreq_gt hα hT k; have hω_pos := ouResonantFreq_pos hα hT k
  have hstep1 : 4 * α * P * ω ^ 2 /
      ((α ^ 2 + ω ^ 2) * (T * (α ^ 2 + ω ^ 2) + 2 * α)) ≤ 4 * α * P / (T * ω ^ 2) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith [show 0 ≤ 4 * α * P *
      (α ^ 2 * (T * (α ^ 2 + ω ^ 2) + 2 * α) + ω ^ 2 * (T * α ^ 2 + 2 * α)) by positivity])
  have hsq_lb : ((k : ℝ) * Real.pi / T) ^ 2 ≤ ω ^ 2 :=
    sq_le_sq' (by linarith [show (0 : ℝ) < (k : ℝ) * Real.pi / T by positivity]) hω_lb.le
  have hmul : (k : ℝ) ^ 2 ≤ T ^ 2 * ω ^ 2 / Real.pi ^ 2 := by
    have h' := mul_le_mul_of_nonneg_right hsq_lb (sq_nonneg T)
    rw [div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hT).ne', mul_pow, mul_comm (ω ^ 2)] at h'
    exact (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr h'
  refine hstep1.trans ((div_le_div_iff₀ (by positivity) (sq_pos_of_pos hk_pos)).mpr ?_)
  rw [show (4 * α * P * T / Real.pi ^ 2) * (T * ω ^ 2) =
    (4 * α * P) * (T ^ 2 * ω ^ 2 / Real.pi ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left hmul (by positivity)
private def ouTimeOfFreq (α : ℝ) (k : ℕ) (ω : ℝ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) * Real.pi - 2 * Real.arctan (ω / α)) / ω
private lemma k_succ_pi_sub_two_arctan_pos (α : ℝ) (k : ℕ) (ω : ℝ) :
    0 < ((k + 1 : ℕ) : ℝ) * Real.pi - 2 * Real.arctan (ω / α) := by
  linarith [Real.arctan_lt_pi_div_two (ω / α),
    le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast k.succ_pos : (1 : ℝ) ≤ (k + 1 : ℕ))]
private lemma ouTimeOfFreq_pos (α : ℝ) (k : ℕ) {ω : ℝ} (hω : 0 < ω) : 0 < ouTimeOfFreq α k ω :=
  div_pos (k_succ_pi_sub_two_arctan_pos α k ω) hω
private lemma strictAntiOn_ouTimeOfFreq {α : ℝ} (hα : 0 < α) (k : ℕ) :
    StrictAntiOn (ouTimeOfFreq α k) (Set.Ioi 0) := fun ω₁ hω₁ ω₂ hω₂ hlt ↦ by
  dsimp only [ouTimeOfFreq]
  exact (div_lt_div_iff₀ (Set.mem_Ioi.mp hω₂) (Set.mem_Ioi.mp hω₁)).mpr (by
    nlinarith [Set.mem_Ioi.mp hω₁, Set.mem_Ioi.mp hω₂, k_succ_pi_sub_two_arctan_pos α k ω₂,
      Real.arctan_strictMono (div_lt_div_of_pos_right hlt hα)])
private lemma ouTimeOfFreq_ouResonantFreq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    ouTimeOfFreq α k (ouResonantFreq α T k) = T := by
  dsimp only [ouTimeOfFreq]; rw [div_eq_iff (ouResonantFreq_pos hα hT k).ne']
  linarith [ouResonantFreq_secular hα hT k]
private lemma continuousAt_ouResonantFreq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    ContinuousAt (fun T' ↦ ouResonantFreq α T' k) T := by
  rw [Metric.continuousAt_iff]; intro ε hε
  set ω := ouResonantFreq α T k; have hω_pos := ouResonantFreq_pos hα hT k
  set δ₁ := min (ε / 2) (ω / 2); have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hε) (half_pos hω_pos)
  have hω_sub_pos : 0 < ω - δ₁ := sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hω_pos))
  have hanti := strictAntiOn_ouTimeOfFreq hα k
  set T₁ := ouTimeOfFreq α k (ω + δ₁); set T₂ := ouTimeOfFreq α k (ω - δ₁)
  have hT₁_lt : T₁ < T := by
    simpa [ouTimeOfFreq_ouResonantFreq hα hT k] using
      hanti (Set.mem_Ioi.mpr hω_pos) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hT_lt₂ : T < T₂ := by
    simpa [ouTimeOfFreq_ouResonantFreq hα hT k] using
      hanti (Set.mem_Ioi.mpr hω_sub_pos) (Set.mem_Ioi.mpr hω_pos) (by linarith)
  refine ⟨min (T - T₁) (T₂ - T), lt_min (sub_pos.mpr hT₁_lt) (sub_pos.mpr hT_lt₂),
    fun {T'} hT' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hT'
  have hT₁' : T₁ < T' := by linarith [min_le_left (T - T₁) (T₂ - T)]
  have hT'₂ : T' < T₂ := by linarith [min_le_right (T - T₁) (T₂ - T)]
  have hT'_pos := (ouTimeOfFreq_pos α k (by linarith : 0 < ω + δ₁)).trans hT₁'
  have hω'_pos := ouResonantFreq_pos hα hT'_pos k
  have hle_right : ouResonantFreq α T' k < ω + δ₁ := by
    by_contra! hge
    have := hanti.antitoneOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr hω'_pos) hge
    rw [ouTimeOfFreq_ouResonantFreq hα hT'_pos k] at this; linarith
  have hle_left : ω - δ₁ < ouResonantFreq α T' k := by
    by_contra! hle
    have := hanti.antitoneOn (Set.mem_Ioi.mpr hω'_pos) (Set.mem_Ioi.mpr hω_sub_pos) hle
    rw [ouTimeOfFreq_ouResonantFreq hα hT'_pos k] at this; linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (ω / 2)], by linarith [min_le_left (ε / 2) (ω / 2)]⟩
/-- Implicit derivative of resonant frequency `ω_k(T)` (`journal.tex`, Appendix D):
`∂ω_k / ∂T = -ω_k (α² + ω_k²) / (T (α² + ω_k²) + 2 α)`. -/
theorem hasDerivAt_ouResonantFreq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    HasDerivAt (fun T' ↦ ouResonantFreq α T' k)
      (-(ouResonantFreq α T k * (α ^ 2 + ouResonantFreq α T k ^ 2)) /
        (T * (α ^ 2 + ouResonantFreq α T k ^ 2) + 2 * α)) T := by
  set ω := ouResonantFreq α T k; have hω_pos := ouResonantFreq_pos hα hT k
  have hden : α ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun w : ℝ ↦ ((k + 1 : ℕ) : ℝ) * Real.pi - 2 * Real.arctan (w / α))
      (-(2 * α / (α ^ 2 + ω ^ 2))) ω :=
    ((((hasDerivAt_const_mul_id α⁻¹ ω).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by ring)).arctan.const_mul 2).const_sub
      (((k + 1 : ℕ) : ℝ) * Real.pi)).congr_deriv (by field_simp [hα.ne', hden])
  have hTime : HasDerivAt (ouTimeOfFreq α k)
      (-(T * (α ^ 2 + ω ^ 2) + 2 * α) / (ω * (α ^ 2 + ω ^ 2))) ω := by
    refine (hnum.div (hasDerivAt_id ω) hω_pos.ne').congr_deriv ?_
    rw [id_eq, show ((k + 1 : ℕ) : ℝ) * Real.pi - 2 * Real.arctan (ω / α) = ω * T by
      linarith [ouResonantFreq_secular hα hT k]]; field_simp [hω_pos.ne', hden]; ring
  have hf'_ne : -(T * (α ^ 2 + ω ^ 2) + 2 * α) / (ω * (α ^ 2 + ω ^ 2)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (by positivity : 0 < T * (α ^ 2 + ω ^ 2) + 2 * α).ne')
      (by positivity : 0 < ω * (α ^ 2 + ω ^ 2)).ne'
  have hinv : ∀ᶠ T' in 𝓝 T, ouTimeOfFreq α k (ouResonantFreq α T' k) = T' := by
    filter_upwards [Ioi_mem_nhds hT] with T' hT'; exact ouTimeOfFreq_ouResonantFreq hα hT' k
  refine (hTime.of_local_left_inverse (continuousAt_ouResonantFreq hα hT k) hf'_ne hinv
    ).congr_deriv ?_
  rw [inv_div]; field_simp [(by positivity : T * (α ^ 2 + ω ^ 2) + 2 * α ≠ 0)]
/-- Derivative of OU eigenvalue `∂λ_k / ∂T = ouEigenvalueDeriv P α T k` (`journal.tex`, App. D). -/
theorem hasDerivAt_ouEigenvalue {P α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    HasDerivAt (fun T' ↦ ouEigenvalue P α T' k) (ouEigenvalueDeriv P α T k) T := by
  rw [show (fun T' ↦ ouEigenvalue P α T' k) =
    fun T' ↦ 2 * α * P / (α ^ 2 + ouResonantFreq α T' k ^ 2) from
      funext fun _ ↦ ouEigenvalue_apply ..]
  set ω := ouResonantFreq α T k; have hω_pos := ouResonantFreq_pos hα hT k
  have hden : α ^ 2 + ω ^ 2 ≠ 0 := by positivity
  refine ((((hasDerivAt_ouResonantFreq hα hT k).pow 2).const_add (α ^ 2)).inv hden
    |>.const_mul (2 * α * P)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.congr_deriv ?_
  rw [ouEigenvalueDeriv_apply]; norm_num
  field_simp [hden, (by positivity : T * (α ^ 2 + ω ^ 2) + 2 * α ≠ 0)]; ring
private lemma summable_ouEigenvalueDeriv_bound (P α T₀ : ℝ) :
    Summable fun k : ℕ ↦
      if k = 0 then 2 * P else (4 * α * P * T₀ / Real.pi ^ 2) / (k : ℝ) ^ 2 := by
  have hpow : Summable fun k : ℕ ↦ (4 * α * P * T₀ / Real.pi ^ 2) / (k : ℝ) ^ 2 := by
    simpa only [div_eq_mul_inv] using ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
      (4 * α * P * T₀ / Real.pi ^ 2)).congr fun k ↦ by ring
  rw [← summable_nat_add_iff 1] at hpow ⊢; simpa using hpow
private lemma ouEigenvalueDeriv_le_bound {P α y T₀ : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hy : 0 < y)
    (hyT : y ≤ T₀) (k : ℕ) :
    ouEigenvalueDeriv P α y k ≤
      if k = 0 then 2 * P else (4 * α * P * T₀ / Real.pi ^ 2) / (k : ℝ) ^ 2 := by
  cases k with
  | zero => exact ouEigenvalueDeriv_le_const hP hα hy 0
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact (ouEigenvalueDeriv_le_div_sq hP hα hy m.succ_pos).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hα.le hP]) (sq_nonneg _)) (sq_nonneg _))
/-- **Eq. (33)** (`\label{eq_proof_th3_2}`, `L506–512`): `∑' k, ∂λ_k / ∂T = P` for all `T > 0`. -/
theorem ouEigenvalueDeriv_tsum {P α T : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hT : 0 < T) :
    (∑' k : ℕ, ouEigenvalueDeriv P α T k) = P := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos; · simp [ouEigenvalueDeriv_apply]
  have hd := hasDerivAt_tsum_of_isPreconnected (summable_ouEigenvalueDeriv_bound P α (T + 1))
    isOpen_Ioo isPreconnected_Ioo (fun k y hy ↦ hasDerivAt_ouEigenvalue hα hy.1 k)
    (fun k y hy ↦ (Real.norm_of_nonneg (ouEigenvalueDeriv_nonneg hP hα hy.1 k)).symm ▸
      ouEigenvalueDeriv_le_bound hP hα hy.1 hy.2.le k) ⟨hT, lt_add_one T⟩
    (ouEigenvalue_summable hP hα hT) ⟨hT, lt_add_one T⟩
  have hev : (fun T' ↦ ∑' k, ouEigenvalue P α T' k) =ᶠ[𝓝 T] (fun T' ↦ P * T') := by
    filter_upwards [Ioi_mem_nhds hT] with T' hT'; exact ouEigenvalue_tsum hP_pos hα hT'
  exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const_mul_id P T)
/-- **Eq. (32)** (`\label{eq_proof_th3_1}`, `L501–504`): derivative of `I(T)` w.r.t. `T > 0`. -/
theorem hasDerivAt_mercerSeriesMutualInfo_ou_time {P α T n₀ : ℝ} (hP : 0 ≤ P) (hα : 0 < α)
    (hT : 0 < T) (hn₀ : 0 < n₀) :
    HasDerivAt (fun T' ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue P α T'))
      ((1 / n₀) * ∑' k : ℕ, ouEigenvalueDeriv P α T k / (1 + 2 * ouEigenvalue P α T k / n₀))
      T := by
  let g' : ℕ → ℝ → ℝ :=
    fun k T' ↦ (2 / n₀) * (ouEigenvalueDeriv P α T' k / (1 + 2 * ouEigenvalue P α T' k / n₀))
  have hg : ∀ k y, y ∈ Set.Ioo (0 : ℝ) (T + 1) →
      HasDerivAt (fun T' ↦ Real.log (1 + ouEigenvalue P α T' k / (n₀ / 2))) (g' k y) y := by
    intro k y hy; have hlam := ouEigenvalue_nonneg hP hα (T := y) k
    have hpos : 0 < 1 + ouEigenvalue P α y k / (n₀ / 2) := by positivity
    refine ((((hasDerivAt_ouEigenvalue (P := P) hα hy.1 k).div_const (n₀ / 2)).const_add 1).log
      hpos.ne').congr_deriv ?_
    dsimp only [g']; rw [show 1 + ouEigenvalue P α y k / (n₀ / 2) = 1 + 2 * _ / n₀ by ring]; ring
  have hg' : ∀ k y, y ∈ Set.Ioo (0 : ℝ) (T + 1) → ‖g' k y‖ ≤ (2 / n₀) *
      if k = 0 then 2 * P else (4 * α * P * (T + 1) / Real.pi ^ 2) / (k : ℝ) ^ 2 := by
    intro k y hy; have hlam := ouEigenvalue_nonneg hP hα (T := y) k
    have hd_nn := ouEigenvalueDeriv_nonneg hP hα hy.1 k
    dsimp only [g']
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (div_nonneg hd_nn (by positivity)))]
    exact mul_le_mul_of_nonneg_left ((div_le_self hd_nn (le_add_of_nonneg_right (by positivity))
      ).trans (ouEigenvalueDeriv_le_bound hP hα hy.1 hy.2.le k)) (by positivity)
  have hd := (hasDerivAt_tsum_of_isPreconnected
    ((summable_ouEigenvalueDeriv_bound P α (T + 1)).mul_left (2 / n₀)) isOpen_Ioo
    isPreconnected_Ioo hg hg' ⟨hT, lt_add_one T⟩ (summable_log_ouEigenvalue hP hα hT hn₀)
    ⟨hT, lt_add_one T⟩).const_mul (1 / 2 : ℝ)
  have hcongr : (1 / 2 : ℝ) * ∑' k, g' k T =
      (1 / n₀) * ∑' k, ouEigenvalueDeriv P α T k / (1 + 2 * ouEigenvalue P α T k / n₀) := by
    dsimp only [g']; rw [tsum_mul_left]; ring
  simpa only [mercerSeriesMutualInfo_apply, hcongr] using hd
private lemma tendsto_div_one_add_nhdsWithin_zero (P n₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ (P / n₀) / (1 + 2 * P * T / n₀)) (𝓝[>] 0) (𝓝 (P / n₀)) := by
  have ht : ContinuousAt (fun T : ℝ ↦ (P / n₀) / (1 + 2 * P * T / n₀)) 0 := by
    fun_prop (disch := simp)
  simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
/-- Finite-time transmission rate limit `C(T) → P / n₀` as `T → 0⁺` (`journal.tex`, `L341`,
`L368`). -/
theorem tendsto_mercerSeriesRate_ou_nhdsWithin_zero {P α n₀ : ℝ} (hP : 0 ≤ P) (hα : 0 < α)
    (hn₀ : 0 < n₀) :
    Tendsto (fun T ↦ mercerSeriesRate T n₀ (ouEigenvalue P α T)) (𝓝[>] 0) (𝓝 (P / n₀)) := by
  have hbound : ∀ T ∈ Set.Ioi (0 : ℝ),
      (P / n₀) / (1 + 2 * P * T / n₀) ≤ mercerSeriesRate T n₀ (ouEigenvalue P α T) ∧
        mercerSeriesRate T n₀ (ouEigenvalue P α T) ≤ P / n₀ := fun T hT ↦ by
    have hT_pos : 0 < T := Set.mem_Ioi.mp hT
    have hlog_sum := summable_log_ouEigenvalue hP hα hT_pos hn₀
    have htsum : (∑' k : ℕ, ouEigenvalue P α T k) = P * T := by
      rcases eq_or_lt_of_le hP with rfl | hP_pos
      · simp [ouEigenvalue_apply]
      · exact ouEigenvalue_tsum hP_pos hα hT_pos
    have hle_pt : ∀ k, (2 * ouEigenvalue P α T k / n₀) / (1 + 2 * P * T / n₀) ≤
        Real.log (1 + ouEigenvalue P α T k / (n₀ / 2)) ∧
        Real.log (1 + ouEigenvalue P α T k / (n₀ / 2)) ≤ 2 * ouEigenvalue P α T k / n₀ := fun k ↦ by
      have hlam_nn := ouEigenvalue_nonneg hP hα (T := T) k
      set x := 2 * ouEigenvalue P α T k / n₀; have hx_nn : 0 ≤ x := by positivity
      rw [show ouEigenvalue P α T k / (n₀ / 2) = x by dsimp only [x]; ring]
      have h1' : x / (1 + x) ≤ Real.log (1 + x) :=
        (show x / (1 + x) = 1 - (1 + x)⁻¹ by field_simp [(by positivity : 1 + x ≠ 0)]; ring) ▸
          Real.one_sub_inv_le_log_of_pos (by positivity)
      refine ⟨(div_le_div_of_nonneg_left hx_nn (by positivity) (add_le_add le_rfl ?_)).trans h1',
        by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)]⟩
      rw [show 2 * P * T / n₀ = 2 * (P * T) / n₀ by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ouEigenvalue_le_mul hP hα hT_pos k) zero_le_two) hn₀.le
    have hs_ub := ((ouEigenvalue_summable hP hα hT_pos).mul_left 2).div_const n₀
    have ht_lb := (hs_ub.div_const _).tsum_le_tsum (fun k ↦ (hle_pt k).1) hlog_sum
    have ht_ub := hlog_sum.tsum_le_tsum (fun k ↦ (hle_pt k).2) hs_ub
    rw [tsum_div_const] at ht_lb; rw [tsum_div_const, tsum_mul_left, htsum] at ht_lb ht_ub
    rw [mercerSeriesRate_apply]
    exact ⟨(by field_simp [hT_pos.ne', hn₀.ne'] : (P / n₀) / (1 + 2 * P * T / n₀) =
          (1 / (2 * T)) * ((2 * (P * T) / n₀) / (1 + 2 * P * T / n₀))) ▸
        mul_le_mul_of_nonneg_left ht_lb (by positivity),
      (by field_simp [hT_pos.ne', hn₀.ne'] : P / n₀ = (1 / (2 * T)) * (2 * (P * T) / n₀)) ▸
        mul_le_mul_of_nonneg_left ht_ub (by positivity)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_div_one_add_nhdsWithin_zero P n₀)
    tendsto_const_nhds (eventually_mem_nhdsWithin.mono fun T hT ↦ (hbound T hT).1)
    (eventually_mem_nhdsWithin.mono fun T hT ↦ (hbound T hT).2)
/-- **Theorem 3** (`\label{th_3}`, `L338–344`, App. D):
the instantaneous mutual-information derivative `∂I(T)/∂T` converges to `P / n₀` as `T → 0⁺`. -/
theorem theorem_3_instant_rate_at_origin {P α n₀ : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hn₀ : 0 < n₀) :
    Tendsto (deriv fun T ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue P α T))
      (𝓝[>] 0) (𝓝 (P / n₀)) := by
  have hbound : ∀ T ∈ Set.Ioi (0 : ℝ),
      (P / n₀) / (1 + 2 * P * T / n₀) ≤
        deriv (fun T' ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue P α T')) T ∧
        deriv (fun T' ↦ mercerSeriesMutualInfo n₀ (ouEigenvalue P α T')) T ≤ P / n₀ := fun T hT ↦ by
    have hT_pos : 0 < T := Set.mem_Ioi.mp hT
    rw [(hasDerivAt_mercerSeriesMutualInfo_ou_time hP hα hT_pos hn₀).deriv]
    have hsum_d : Summable (ouEigenvalueDeriv P α T) :=
      (summable_ouEigenvalueDeriv_bound P α T).of_nonneg_of_le
        (ouEigenvalueDeriv_nonneg hP hα hT_pos) (ouEigenvalueDeriv_le_bound hP hα hT_pos le_rfl)
    have hsum_q : Summable fun k ↦
        ouEigenvalueDeriv P α T k / (1 + 2 * ouEigenvalue P α T k / n₀) :=
      hsum_d.of_nonneg_of_le
        (fun k ↦ div_nonneg (ouEigenvalueDeriv_nonneg hP hα hT_pos k)
          (by have := ouEigenvalue_nonneg hP hα (T := T) k; positivity))
        (fun k ↦ div_le_self (ouEigenvalueDeriv_nonneg hP hα hT_pos k)
          (le_add_of_nonneg_right (by have := ouEigenvalue_nonneg hP hα (T := T) k; positivity)))
    have hle_pt : ∀ k, ouEigenvalueDeriv P α T k / (1 + 2 * P * T / n₀) ≤
        ouEigenvalueDeriv P α T k / (1 + 2 * ouEigenvalue P α T k / n₀) ∧
        ouEigenvalueDeriv P α T k / (1 + 2 * ouEigenvalue P α T k / n₀) ≤
          ouEigenvalueDeriv P α T k := fun k ↦ by
      have hd := ouEigenvalueDeriv_nonneg hP hα hT_pos k
      have hl := ouEigenvalue_nonneg hP hα (T := T) k
      refine ⟨div_le_div_of_nonneg_left hd (by positivity) (add_le_add le_rfl ?_),
        div_le_self hd (le_add_of_nonneg_right (by positivity))⟩
      rw [show 2 * P * T / n₀ = 2 * (P * T) / n₀ by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ouEigenvalue_le_mul hP hα hT_pos k) zero_le_two) hn₀.le
    have ht_lb := (hsum_d.div_const _).tsum_le_tsum (fun k ↦ (hle_pt k).1) hsum_q
    have ht_ub := hsum_q.tsum_le_tsum (fun k ↦ (hle_pt k).2) hsum_d
    rw [tsum_div_const] at ht_lb; rw [ouEigenvalueDeriv_tsum hP hα hT_pos] at ht_lb ht_ub
    exact ⟨(show (P / n₀) / (1 + 2 * P * T / n₀) = (1 / n₀) * (P / (1 + 2 * P * T / n₀)) by ring)
        ▸ mul_le_mul_of_nonneg_left ht_lb (by positivity),
      (show P / n₀ = (1 / n₀) * P by ring) ▸ mul_le_mul_of_nonneg_left ht_ub (by positivity)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_div_one_add_nhdsWithin_zero P n₀)
    tendsto_const_nhds (eventually_mem_nhdsWithin.mono fun T hT ↦ (hbound T hT).1)
    (eventually_mem_nhdsWithin.mono fun T hT ↦ (hbound T hT).2)
/-- **Eq. (20)** (`\label{eq_exceed_shannon_ineq_at_origin}`, `L351–354`): for all `0 < P, α, n₀`,
`C_sh < P / n₀`. -/
theorem shannonAngularCapacity_expAngularPSD_lt_div {P α n₀ : ℝ} (hP : 0 < P) (hα : 0 < α)
    (hn₀ : 0 < n₀) : shannonAngularCapacity (expAngularPSD P α) n₀ < P / n₀ := by
  rw [shannonAngularCapacity_expAngularPSD hP.le hα hn₀]
  have hsq : α ^ 2 + 4 * P * α / n₀ < (α + 2 * P / n₀) ^ 2 := by
    linarith [sq_pos_of_pos (by positivity : 0 < 2 * P / n₀),
      show (α + 2 * P / n₀) ^ 2 = α ^ 2 + 4 * P * α / n₀ + (2 * P / n₀) ^ 2 by ring]
  linarith [show (1 / 2 : ℝ) * (α + 2 * P / n₀ - α) = P / n₀ by ring,
    (Real.sqrt_lt' (by positivity)).mpr hsq]
/-- Small-window Exceed-Shannon consequence of Theorem 3 and Eq. (20) (`L354–361`): for arbitrary
positive `P, α, n₀`, there exists `T₀ > 0` such that `C_sh < C(T)` for all `0 < T < T₀`. -/
theorem exceed_shannon_small_time {P α n₀ : ℝ} (hP : 0 < P) (hα : 0 < α) (hn₀ : 0 < n₀) :
    ∃ T₀ > 0, ∀ T : ℝ, 0 < T → T < T₀ →
      shannonAngularCapacity (expAngularPSD P α) n₀ <
        mercerSeriesRate T n₀ (ouEigenvalue P α T) := by
  have hev := (tendsto_mercerSeriesRate_ou_nhdsWithin_zero hP.le hα hn₀).eventually
    (Ioi_mem_nhds (shannonAngularCapacity_expAngularPSD_lt_div hP hα hn₀))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := hev
  exact ⟨T₀, hT₀_pos, fun T hT hTT₀ ↦ hT₀ (by simpa [Real.dist_eq, abs_of_pos hT] using hTT₀) hT⟩
/-- **Remark 3** (`L356–362`): simultaneous small-power arbitrary-time (Theorem 2) and small-time
arbitrary-power (Theorem 3 + Eq. (20)) Exceed-Shannon regimes for any `α, n₀ > 0`. -/
theorem exceed_shannon_both_regimes {α n₀ : ℝ} (hα : 0 < α) (hn₀ : 0 < n₀) :
    (∀ T > 0, ∃ δ > 0, ∀ P : ℝ, 0 < P → P < δ →
      shannonAngularCapacity (expAngularPSD P α) n₀ < mercerSeriesRate T n₀ (ouEigenvalue P α T)) ∧
      (∀ P > 0, ∃ T₀ > 0, ∀ T : ℝ, 0 < T → T < T₀ →
        shannonAngularCapacity (expAngularPSD P α) n₀ <
          mercerSeriesRate T n₀ (ouEigenvalue P α T)) :=
  ⟨fun _ hT ↦ theorem_2_exceed_shannon_small_power hT hn₀ hα,
    fun _ hP ↦ exceed_shannon_small_time hP hα hn₀⟩

/-! ### 4. Eq. (7) duality and end-to-end AWGN finite-sample Exceed-Shannon theorems -/

/-- **Eq. (7)** (`\label{eq_correlation_examples_1}`, `L156`, `L158`): Section II-C exponential
noise `(expNoiseAutocorr, expNoisePSD)` matches `(expAutocorr 1 1, expAngularPSD 1 1 (2 π ·))`. -/
theorem expNoiseAutocorr_eq_expAutocorr : expNoiseAutocorr = expAutocorr 1 1 ∧
    (∀ f : ℝ, expNoisePSD f = expAngularPSD 1 1 (2 * Real.pi * f)) ∧
    Matrix.IsStrictlyPosDef expNoiseAutocorr := by
  have hexp : expNoiseAutocorr = expAutocorr 1 1 := funext fun _ ↦ funext fun _ ↦ by
    simp [expNoiseAutocorr_apply, expAutocorr_apply]
  exact ⟨hexp, fun _ ↦ by simp [expNoisePSD_apply, expAngularPSD_apply],
    hexp ▸ isStrictlyPosDef_expAutocorr zero_lt_one zero_lt_one⟩
/-- End-to-end **Theorem 1** specialized to `expAutocorr P α`. -/
theorem tendsto_awgnSampleMutualInfo_ou {P α T n₀ : ℝ} (hP : 0 < P) (hα : 0 < α) (hT : 0 < T)
    (hn₀ : 0 < n₀) : Tendsto (awgnSampleMutualInfo (expAutocorr P α) T n₀) atTop
      (𝓝 (mercerSeriesMutualInfo n₀ (ouEigenvalue P α T))) ∧
      Tendsto (fun n : ℕ ↦ awgnSampleMutualInfo (expAutocorr P α) T n₀ n / T) atTop
        (𝓝 (mercerSeriesRate T n₀ (ouEigenvalue P α T))) :=
  have h1 := tendsto_awgnSampleMutualInfo_eq_mercerSeries_nat hT hn₀
    (isMercerExpansionOnWindow_ou hP hα hT)
  ⟨h1, by simpa only [mercerSeriesRate_eq_div, finiteTimeRate_apply] using h1.div_const T⟩
/-- End-to-end small-power Exceed-Shannon (**Theorems 1 + 2**) on discretized AWGN samples. -/
theorem exceed_shannon_finite_sample_small_power {T n₀ α P : ℝ} (hT : 0 < T) (hn₀ : 0 < n₀)
    (hα : 0 < α) (hP : 0 < P) (hPδ : P < ouSmallPowerThreshold n₀ α T) :
    ∀ᶠ n in atTop, shannonAngularCapacity (expAngularPSD P α) n₀ <
      awgnSampleMutualInfo (expAutocorr P α) T n₀ n / T :=
  (tendsto_awgnSampleMutualInfo_ou hP hα hT hn₀).2.eventually
    (Ioi_mem_nhds (theorem_2_exceed_shannon_of_lt_threshold hT hn₀ hα hP hPδ))
/-- End-to-end small-time Exceed-Shannon (**Theorems 1 + 3 + Eq. (20)**) on AWGN samples. -/
theorem exceed_shannon_finite_sample_small_time {P α n₀ : ℝ} (hP : 0 < P) (hα : 0 < α)
    (hn₀ : 0 < n₀) : ∃ T₀ > 0, ∀ T : ℝ, 0 < T → T < T₀ → ∀ᶠ n in atTop,
      shannonAngularCapacity (expAngularPSD P α) n₀ <
        awgnSampleMutualInfo (expAutocorr P α) T n₀ n / T :=
  let ⟨T₀, hT₀, hT_lt⟩ := exceed_shannon_small_time hP hα hn₀
  ⟨T₀, hT₀, fun T hT hTT₀ ↦ (tendsto_awgnSampleMutualInfo_ou hP hα hT hn₀).2.eventually
    (Ioi_mem_nhds (hT_lt T hT hTT₀))⟩

/-! ### 5. Intended-domain joint witness (`P = 1, α = 1, n₀ = 1, T = 1`) -/

/-- Benchmark parameters `P = 1, α = 1, n₀ = 1, T = 1` (`L330`, `L373`) satisfy `1 < δ`. -/
theorem one_lt_ouSmallPowerThreshold_one : (1 : ℝ) < ouSmallPowerThreshold 1 1 1 := by
  rw [ouSmallPowerThreshold_apply, ouPsi_apply]
  have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; exact hsum
  have hexp_neg2_lt : Real.exp (-2 : ℝ) < 1 / 5 := Real.exp_neg 2 ▸ inv_lt_of_inv_lt₀ (by norm_num)
    (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)
  set u := (1 - Real.exp (-(2 * 1 * 1))) / (2 * 1 * 1)
  have : (2 / 5 : ℝ) < u := by dsimp only [u]; norm_num at hexp_neg2_lt ⊢; linarith
  have hlt : u < 1 := by simpa [u] using ouPsi_lt_one (show (0 : ℝ) < 2 * 1 * 1 by norm_num)
  rw [lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hlt))]; nlinarith
/-- Intended-domain joint witness (`journal.tex`, Figs. 3–4, `P = 1, α = 1, n₀ = 1, T = 1`):
exhibits a stationary additive Gaussian channel `(Ω, P_meas, X, N)` satisfying Mercer expansion,
Theorem 1 sample convergence, Theorem 2 small-power Exceed-Shannon, Eq. (20), and Theorem 3. -/
theorem exceed_shannon_intended_domain_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P_meas : Measure Ω) (_ : IsProbabilityMeasure P_meas)
      (X N : ℝ → Ω → ℝ), IsStationaryGaussianProcess X P_meas (expAutocorrLag 1 1) ∧
      IsAdditiveGaussianChannel X N P_meas ∧ IsMercerExpansionOnWindow (processAutocorr X P_meas) 1
        (ouEigenvalue 1 1 1) (ouEigenfunction 1 1) ∧
      Tendsto (awgnSampleMutualInfo (processAutocorr X P_meas) 1 1) atTop
        (𝓝 (mercerSeriesMutualInfo 1 (ouEigenvalue 1 1 1))) ∧
      (1 : ℝ) < ouSmallPowerThreshold 1 1 1 ∧
      shannonAngularCapacity (expAngularPSD 1 1) 1 < mercerSeriesRate 1 1 (ouEigenvalue 1 1 1) ∧
      (∀ᶠ n in atTop, shannonAngularCapacity (expAngularPSD 1 1) 1 <
        awgnSampleMutualInfo (processAutocorr X P_meas) 1 1 n / 1) ∧
      shannonAngularCapacity (expAngularPSD 1 1) 1 < 1 ∧
      Tendsto (deriv fun T ↦ mercerSeriesMutualInfo 1 (ouEigenvalue 1 1 T)) (𝓝[>] 0) (𝓝 1) := by
  have hK : IsCovarianceKernel fun t₁ t₂ ↦ expAutocorrLag 1 1 (t₁ - t₂) := by
    simpa only [expAutocorr_def, expAutocorrLag_apply] using
      isCovarianceKernel_expAutocorr zero_le_one zero_lt_one
  obtain ⟨Ω, mΩ, P_meas, hprob, X, N, hX, _, hch⟩ := exists_stationary_additiveGaussianChannel hK hK
  have hR : processAutocorr X P_meas = expAutocorr 1 1 := by
    ext t₁ t₂; rw [hX.autocorr_eq, expAutocorrLag_apply, expAutocorr_apply]
  refine ⟨Ω, mΩ, P_meas, hprob, X, N, hX, hch,
    hR ▸ isMercerExpansionOnWindow_ou zero_lt_one zero_lt_one zero_lt_one,
    hR ▸ (tendsto_awgnSampleMutualInfo_ou zero_lt_one zero_lt_one zero_lt_one zero_lt_one).1,
    one_lt_ouSmallPowerThreshold_one, theorem_2_exceed_shannon_of_lt_threshold zero_lt_one
      zero_lt_one zero_lt_one zero_lt_one one_lt_ouSmallPowerThreshold_one, ?_, ?_, ?_⟩
  · simpa only [hR] using exceed_shannon_finite_sample_small_power zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one one_lt_ouSmallPowerThreshold_one
  · simpa using shannonAngularCapacity_expAngularPSD_lt_div zero_lt_one zero_lt_one zero_lt_one
  · simpa using theorem_3_instant_rate_at_origin zero_le_one zero_lt_one zero_lt_one

end Papers.arxiv_2111_00444
end
