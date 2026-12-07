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

public import Papers.arxiv_2112_10319.BartlettCovariance

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration

/-!
# Bartlett Asymptotic Covariance Limit for Sample Autocovariances

This module proves the Bartlett asymptotic covariance limit
`tendsto_mul_integral_sampleAutocovariance_sub` (Lemma B.18) for sample autocovariances of causal
filtered fourth-moment white noise in `arXiv:2112.10319v2`.

## Main declarations

- `FIRLeastSquares.tendsto_mul_integral_sampleAutocovariance_sub`:
  Bartlett asymptotic covariance formula for filtered i.i.d. fourth-moment white noise.

## Source correspondence

- Appendix B, Lemma B.18 (`\label{lemma:properties of covariance function of filtered white noise}`,
  lines 1647–1671): `tendsto_mul_integral_sampleAutocovariance_sub`.

## Formalization Notes

1. **Appendix B, Lemma B.18
   (`\label{lemma:properties of covariance function of filtered white noise}`, line 1668)**:
   Equation (1668) omits the expectation operator $\mathbb{E}[\cdot]$ on the left-hand side of
   $\lim_{N \to \infty} N [\widehat{\gamma}(\tau) - \gamma(\tau)] [\widehat{\gamma}(\tau') -
   \gamma(\tau')]$ (compare Shumway & Stoffer (2000), eqs. (A.48)–(A.52)). While the expectation
   converges to the deterministic Bartlett limit (`tendsto_mul_integral_sampleAutocovariance_sub`),
   the unaveraged random product fails to converge in probability to that limit (proved in
   `Papers.arxiv_2112_10319.FIRWitnesses`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-- **Bartlett asymptotic covariance limit for sample autocovariance** (Lemma B.18):
if `x(t) = ∑_{k=0}^∞ h(k) w(t - k)` where `(w_t)` is i.i.d. with mean `0`, variance `σ_w^2`, and
fourth moment `ε * σ_w^4`, and `∑ |h(k)| < ∞`, then for any lags `τ, τ' ∈ ℤ`,
`N * 𝔼[(γ̂(τ) - γ(τ)) (γ̂(τ') - γ(τ'))]` converges as `N → ∞` to
`(ε - 3) * γ(τ) * γ(τ') + ∑'_{i : ℤ} (γ(i) * γ(i + τ - τ') + γ(i + τ) * γ(i - τ'))`,
where `γ = inputAutocovariance σ_w_sq h` and `γ̂ = sampleAutocovariance x`. -/
theorem tendsto_mul_integral_sampleAutocovariance_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : ℕ → ℝ} {w : ℤ → Ω → ℝ} {σ_w_sq ε : ℝ}
    (hh : Summable (fun k : ℕ ↦ |h k|))
    (hw_ind : iIndepFun w P)
    (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hw_sq : ∀ t : ℤ, ∫ ω, (w t ω) ^ 2 ∂P = σ_w_sq)
    (hw_mem4 : ∀ t : ℤ, MemLp (w t) 4 P)
    (hw_fourth : ∀ t : ℤ, ∫ ω, (w t ω) ^ 4 ∂P = ε * σ_w_sq ^ 2)
    (τ τ' : ℤ) :
    let x := causalLinearProcess h w
    let γ := inputAutocovariance σ_w_sq h
    Tendsto (fun N : ℕ ↦
      (N : ℝ) * ∫ ω, (sampleAutocovariance x N τ ω - γ τ) *
        (sampleAutocovariance x N τ' ω - γ τ') ∂P) atTop
      (𝓝 ((ε - 3) * γ τ * γ τ' +
        ∑' i : ℤ, (γ i * γ (i + τ - τ') + γ (i + τ) * γ (i - τ')))) := by
  classical
  intro x γ
  have hCw4_nn : 0 ≤ ε * σ_w_sq ^ 2 :=
    (integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _).trans_eq (hw_fourth 0)
  have hw_norm4 : ∀ u : ℤ,
      eLpNorm (w u) 4 P ≤ ENNReal.ofReal ((ε * σ_w_sq ^ 2) ^ (1 / (4 : ℝ))) := fun u ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hw_mem4 u).aestronglyMeasurable]
    have hpt : ∀ ω : Ω, ‖w u ω‖ₑ ^ ((4 : ℝ≥0∞).toReal) = ENNReal.ofReal ((w u ω) ^ 4) := fun ω ↦ by
      rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_ofNat,
        ← ENNReal.ofReal_pow (abs_nonneg _), (by decide : Even 4).pow_abs]
    simp_rw [hpt]
    have hint4 : Integrable (fun ω ↦ (w u ω) ^ 4) P := by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (hw_mem4 u).integrable_norm_pow (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hint4
      (ae_of_all _ fun _ ↦ (by decide : Even 4).pow_nonneg _), hw_fourth u,
      ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hCw4_nn (by positivity)]
  have hx_mem4 : ∀ u : ℤ, MemLp (x u) 4 P := fun u ↦
    memLp_causalLinearProcess_of_eLpNorm_le (by norm_num) ENNReal.ofReal_ne_top hh
      (fun v ↦ (hw_mem4 v).aestronglyMeasurable) hw_norm4 u
  have hx_prod_mem2 : ∀ u d : ℤ, MemLp (fun ω ↦ x u ω * x (u + d) ω - γ d) 2 P := fun u d ↦ by
    have haesm : AEStronglyMeasurable (fun ω ↦ x u ω * x (u + d) ω) P :=
      (hx_mem4 u).aestronglyMeasurable.mul (hx_mem4 (u + d)).aestronglyMeasurable
    have h4a : Integrable (fun ω ↦ (x u ω) ^ 4) P := by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (hx_mem4 u).integrable_norm_pow (by norm_num)
    have h4b : Integrable (fun ω ↦ (x (u + d) ω) ^ 4) P := by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (hx_mem4 (u + d)).integrable_norm_pow (by norm_num)
    refine ((memLp_two_iff_integrable_sq haesm).mpr ?_).sub (memLp_const _)
    refine (h4a.add h4b).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    dsimp only [Pi.add_apply]
    rw [show (x u ω) ^ 4 = ((x u ω) ^ 2) ^ 2 by ring,
      show (x (u + d) ω) ^ 4 = ((x (u + d) ω) ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg ((x u ω) ^ 2 - (x (u + d) ω) ^ 2)]
  let cov : ℤ → ℝ := fun i ↦
    (ε - 3) * σ_w_sq ^ 2 *
        (∑' k : ℤ, filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')) +
      (γ i * γ (i + τ - τ') + γ (i + τ) * γ (i - τ'))
  have hcov_eq : ∀ t s : ℤ,
      ∫ ω, (x t ω * x (t + τ) ω - γ τ) * (x s ω * x (s + τ') ω - γ τ') ∂P = cov (t - s) :=
    fun t s ↦ cov_causalLinearProcess_pair_eq hw_ind hw_mean hw_sq hw_mem4 hw_fourth hh t s τ τ'
  have hN_eval : ∀ N : ℕ, 0 < N →
      (N : ℝ) * ∫ ω, (sampleAutocovariance x N τ ω - γ τ) *
          (sampleAutocovariance x N τ' ω - γ τ') ∂P =
        ∑' i : ℤ, if i.natAbs < N then (1 - (i.natAbs : ℝ) / (N : ℝ)) * cov i else 0 := by
    intro N hNpos
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    let T : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
    have hTcard : (T.card : ℝ) = (N : ℝ) := by simp [T]
    have hdiff_eq : ∀ (d : ℤ) (ω : Ω),
        sampleAutocovariance x N d ω - γ d =
          (N : ℝ)⁻¹ * ∑ t ∈ T, (x t ω * x (t + d) ω - γ d) := fun d ω ↦ by
      rw [sampleAutocovariance_apply, ← hTcard]
      calc
        ((T.card : ℝ)⁻¹ * ∑ t ∈ T, x t ω * x (t + d) ω) - γ d
            = (T.card : ℝ)⁻¹ * ((∑ t ∈ T, x t ω * x (t + d) ω) - (T.card : ℝ) * γ d) := by
                field_simp [show (T.card : ℝ) ≠ 0 by rw [hTcard]; exact hN0]
        _ = (T.card : ℝ)⁻¹ * ∑ t ∈ T, (x t ω * x (t + d) ω - γ d) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hprod_eq : ∀ ω : Ω,
        (sampleAutocovariance x N τ ω - γ τ) * (sampleAutocovariance x N τ' ω - γ τ') =
          ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ T ×ˢ T,
            (x p.1 ω * x (p.1 + τ) ω - γ τ) * (x p.2 ω * x (p.2 + τ') ω - γ τ') := fun ω ↦ by
      rw [hdiff_eq τ ω, hdiff_eq τ' ω,
        show ((N : ℝ)⁻¹ * ∑ t ∈ T, (x t ω * x (t + τ) ω - γ τ)) *
          ((N : ℝ)⁻¹ * ∑ s ∈ T, (x s ω * x (s + τ') ω - γ τ')) =
          ((N : ℝ) ^ 2)⁻¹ * ((∑ t ∈ T, (x t ω * x (t + τ) ω - γ τ)) *
            ∑ s ∈ T, (x s ω * x (s + τ') ω - γ τ')) by ring,
        Finset.sum_mul, Finset.sum_product' T T
          (fun t s ↦ (x t ω * x (t + τ) ω - γ τ) * (x s ω * x (s + τ') ω - γ τ'))]
      congr 1
      exact Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _
    simp_rw [hprod_eq]
    have hint_p : ∀ p ∈ T ×ˢ T, Integrable
        (fun ω ↦ (x p.1 ω * x (p.1 + τ) ω - γ τ) * (x p.2 ω * x (p.2 + τ') ω - γ τ')) P :=
      fun p _ ↦ (hx_prod_mem2 p.1 τ).integrable_mul (hx_prod_mem2 p.2 τ')
    rw [integral_const_mul, integral_finsetSum (T ×ˢ T) hint_p]
    simp_rw [hcov_eq]
    have hmulN : (N : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ T ×ˢ T, cov (p.1 - p.2)) =
        (N : ℝ)⁻¹ * ∑ p ∈ T ×ˢ T, cov (p.1 - p.2) := by
      field_simp [hN0]
    rw [hmulN]
    let S_Z : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
    rw [tsum_eq_sum (s := S_Z) fun i hi ↦ by
      have hnot : ¬ i.natAbs < N := by
        intro hlt; apply hi; simp only [S_Z, Finset.mem_Ioo]; omega
      simp [hnot]]
    have hfib : (∑ p ∈ T ×ˢ T, cov (p.1 - p.2)) =
        ∑ i ∈ S_Z, (((T ×ˢ T).filter fun p ↦ p.1 - p.2 = i).card : ℝ) * cov i := by
      have hmap : ∀ p ∈ T ×ˢ T, p.1 - p.2 ∈ S_Z := fun p hp ↦ by
        simp only [T, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [S_Z, Finset.mem_Ioo]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmap (fun p ↦ cov (p.1 - p.2))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i.natAbs < N := by simp only [S_Z, Finset.mem_Ioo] at hi; omega
    have hcard_i : ((T ×ˢ T).filter fun p ↦ p.1 - p.2 = i).card = N - i.natAbs := by
      by_cases hi0 : 0 ≤ i
      · have hbij : ((T ×ˢ T).filter fun p ↦ p.1 - p.2 = i) =
            (Finset.Icc (1 : ℤ) ((N : ℤ) - i)).image fun s ↦ (s + i, s) := by
          ext ⟨t, s⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image, T]
          constructor
          · rintro ⟨⟨⟨ht1, htN⟩, ⟨hs1, hsN⟩⟩, hts⟩
            exact ⟨s, ⟨hs1, by omega⟩, by ext <;> simp; omega⟩
          · rintro ⟨s', ⟨hs1, hsN⟩, hpair⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            exact ⟨⟨⟨by omega, by omega⟩, ⟨hs1, by omega⟩⟩, by ring⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).2),
          Int.card_Icc]
        omega
      · have hbij : ((T ×ˢ T).filter fun p ↦ p.1 - p.2 = i) =
            (Finset.Icc (1 : ℤ) ((N : ℤ) + i)).image fun t ↦ (t, t - i) := by
          ext ⟨t, s⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image, T]
          constructor
          · rintro ⟨⟨⟨ht1, htN⟩, ⟨hs1, hsN⟩⟩, hts⟩
            exact ⟨t, ⟨ht1, by omega⟩, by ext <;> simp; omega⟩
          · rintro ⟨t', ⟨ht1, htN⟩, hpair⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            exact ⟨⟨⟨ht1, by omega⟩, ⟨by omega, by omega⟩⟩, by ring⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).1),
          Int.card_Icc]
        omega
    rw [hcard_i, ite_eq_left_iff.mpr fun h ↦ absurd hi_lt h, Nat.cast_sub hi_lt.le]
    field_simp [hN0]
  have hhZ_sum : Summable (fun k : ℤ ↦ |filterZ h k|) := summable_abs_filterZ hh
  let Mh : ℝ := ∑' k : ℤ, |filterZ h k|
  have hMh_nn : 0 ≤ Mh := tsum_nonneg fun _ ↦ abs_nonneg _
  have h4sum : Summable (fun i : ℤ ↦
      |∑' k : ℤ,
        filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')|) := by
    let F : ℤ → ℤ → ℝ≥0∞ := fun i k ↦
      ENNReal.ofReal (|filterZ h k| * |filterZ h (k + τ)| * |filterZ h (k - i)| * Mh)
    have hinner : ∀ k : ℤ, (∑' i : ℤ, F i k) ≤ ENNReal.ofReal (|filterZ h k| * Mh ^ 3) := fun k ↦ by
      have hi_sum : Summable (fun i : ℤ ↦ |filterZ h (k - i)|) :=
        (Equiv.summable_iff (Equiv.subLeft k)).mpr hhZ_sum
      have hF_eq : (fun i : ℤ ↦ F i k) =
          fun i : ℤ ↦ ENNReal.ofReal
            ((|filterZ h k| * |filterZ h (k + τ)| * Mh) * |filterZ h (k - i)|) := by
        ext i; dsimp only [F]; congr 1; ring
      rw [hF_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hi_sum.mul_left _),
        tsum_mul_left,
        show (∑' i : ℤ, |filterZ h (k - i)|) = ∑' i : ℤ, |filterZ h i| from
          Equiv.tsum_eq (Equiv.subLeft k) (fun i ↦ |filterZ h i|)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hkτ : |filterZ h (k + τ)| ≤ Mh := hhZ_sum.le_tsum (k + τ) fun _ _ ↦ abs_nonneg _
      have heq : (|filterZ h k| * |filterZ h (k + τ)| * Mh) * Mh =
          |filterZ h k| * (|filterZ h (k + τ)| * Mh ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hMh_nn 2]) (abs_nonneg _)
    have htot : (∑' i : ℤ, ∑' k : ℤ, F i k) ≠ ⊤ := by
      rw [tsum_comm]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hinner)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hhZ_sum.mul_right (Mh ^ 3))]
      exact ENNReal.ofReal_ne_top
    have hbound : ∀ i : ℤ,
        ENNReal.ofReal
            |∑' k : ℤ,
              filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')| ≤
          ∑' k : ℤ, F i k := fun i ↦ by
      have hk_sum : Summable (fun k : ℤ ↦
          |filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')|) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
          (hhZ_sum.mul_right (Mh ^ 3))
        rw [abs_mul, abs_mul, abs_mul]
        have h1 : |filterZ h (k + τ)| ≤ Mh := hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _
        have h2 : |filterZ h (k - i)| ≤ Mh := hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _
        have h3 : |filterZ h (k - i + τ')| ≤ Mh := hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _
        have p1 : |filterZ h k| * |filterZ h (k + τ)| ≤ |filterZ h k| * Mh :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        have p2 : |filterZ h k| * |filterZ h (k + τ)| * |filterZ h (k - i)| ≤
            |filterZ h k| * Mh * Mh :=
          mul_le_mul p1 h2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMh_nn)
        exact (mul_le_mul p2 h3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hnorm : Summable (fun k : ℤ ↦
          ‖filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')‖) := by
        simpa only [Real.norm_eq_abs] using hk_sum
      have hdom_k : Summable
          (fun k : ℤ ↦ |filterZ h k| * |filterZ h (k + τ)| * |filterZ h (k - i)| * Mh) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (hhZ_sum.mul_right (Mh ^ 3))
        have h1 : |filterZ h (k + τ)| ≤ Mh := hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _
        have h2 : |filterZ h (k - i)| ≤ Mh := hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _
        have p1 : |filterZ h k| * |filterZ h (k + τ)| ≤ |filterZ h k| * Mh :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        have p2 : |filterZ h k| * |filterZ h (k + τ)| * |filterZ h (k - i)| ≤
            |filterZ h k| * Mh * Mh :=
          mul_le_mul p1 h2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMh_nn)
        exact (mul_le_mul_of_nonneg_right p2 hMh_nn).trans_eq (by ring)
      have hts_le :
          |∑' k : ℤ, filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')| ≤
          ∑' k : ℤ, |filterZ h k| * |filterZ h (k + τ)| * |filterZ h (k - i)| * Mh := by
        have hnt :
            |∑' k : ℤ,
              filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')| ≤
            ∑' k : ℤ,
              |filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
        refine hnt.trans (Summable.tsum_le_tsum (fun k ↦ ?_) hk_sum hdom_k)
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _) (by positivity)
      refine (ENNReal.ofReal_le_ofReal hts_le).trans_eq ?_
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hdom_k
    have hle_top : ∑' i : ℤ,
        ENNReal.ofReal
          |∑' k : ℤ,
            filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')| ≠ ⊤ :=
      ne_top_of_le_ne_top htot (tsum_le_tsum hbound)
    have hnn_sum := ENNReal.tsum_coe_ne_top_iff_summable.mp (by
      simpa only [ENNReal.ofReal, Real.toNNReal] using hle_top)
    have hcoe : (fun i : ℤ ↦ ((Real.toNNReal
        |∑' k : ℤ,
          filterZ h k * filterZ h (k + τ) *
            filterZ h (k - i) * filterZ h (k - i + τ')| : ℝ≥0) : ℝ)) =
        fun i : ℤ ↦ |∑' k : ℤ,
          filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')| :=
      funext fun i ↦ Real.coe_toNNReal _ (abs_nonneg _)
    exact hcoe ▸ NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hle_top)
  have hcov_abs_sum : Summable (fun i : ℤ ↦ |cov i|) := by
    have h4_s := h4sum.mul_left |(ε - 3) * σ_w_sq ^ 2|
    have hb_s := summable_bartlett_autocovariance_series hh σ_w_sq τ τ'
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) (h4_s.add hb_s)
    dsimp only [cov]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
  have hcov_sum_eq : ∑' i : ℤ, cov i =
      (ε - 3) * γ τ * γ τ' +
        ∑' i : ℤ, (γ i * γ (i + τ - τ') + γ (i + τ) * γ (i - τ')) := by
    have hs1 : Summable (fun i : ℤ ↦
        (ε - 3) * σ_w_sq ^ 2 *
          (∑' k : ℤ,
            filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ'))) :=
      (h4sum.mul_left |(ε - 3) * σ_w_sq ^ 2|).of_norm_bounded
        (fun i ↦ by rw [Real.norm_eq_abs, abs_mul])
    have hs2 : Summable (fun i : ℤ ↦ γ i * γ (i + τ - τ') + γ (i + τ) * γ (i - τ')) :=
      (summable_bartlett_autocovariance_series hh σ_w_sq τ τ').of_abs
    dsimp only [cov]
    rw [Summable.tsum_add hs1 hs2]
    congr 1
    rw [tsum_mul_left]
    have h2d : Summable (fun p : ℤ × ℤ ↦
        filterZ h p.1 * filterZ h (p.1 + τ) *
          filterZ h (p.1 - p.2) * filterZ h (p.1 - p.2 + τ')) := by
      let e : ℤ × ℤ ≃ ℤ × ℤ :=
        { toFun := fun p ↦ (p.1, p.1 - p.2)
          invFun := fun q ↦ (q.1, q.1 - q.2)
          left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
          right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp }
      have hsA : Summable (fun k : ℤ ↦ |filterZ h k * filterZ h (k + τ)|) :=
        Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
          (fun k ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _)
              (abs_nonneg _))
          (hhZ_sum.mul_right Mh)
      have hsB : Summable (fun m : ℤ ↦ |filterZ h m * filterZ h (m + τ')|) :=
        Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
          (fun m ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _)
              (abs_nonneg _))
          (hhZ_sum.mul_right Mh)
      have hmul_abs : Summable (fun q : ℤ × ℤ ↦
          |filterZ h q.1 * filterZ h (q.1 + τ)| * |filterZ h q.2 * filterZ h (q.2 + τ')|) :=
        hsA.mul_of_nonneg hsB (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
      have habs : Summable (fun p : ℤ × ℤ ↦
          |filterZ h p.1 * filterZ h (p.1 + τ) *
            filterZ h (p.1 - p.2) * filterZ h (p.1 - p.2 + τ')|) := by
        have heq_f : (fun q : ℤ × ℤ ↦
            |filterZ h q.1 * filterZ h (q.1 + τ)| * |filterZ h q.2 * filterZ h (q.2 + τ')|) ∘
            e = fun p : ℤ × ℤ ↦
              |filterZ h p.1 * filterZ h (p.1 + τ) *
                filterZ h (p.1 - p.2) * filterZ h (p.1 - p.2 + τ')| := by
          ext p
          dsimp only [Function.comp_apply, e]
          rw [← abs_mul]; congr 1
          exact (mul_assoc (filterZ h p.1 * filterZ h (p.1 + τ))
            (filterZ h (p.1 - p.2)) (filterZ h (p.1 - p.2 + τ'))).symm
        exact heq_f ▸ (Equiv.summable_iff e).mpr hmul_abs
      exact habs.of_abs
    let g2d : ℤ → ℤ → ℝ := fun a b ↦
      filterZ h a * filterZ h (a + τ) * filterZ h (a - b) * filterZ h (a - b + τ')
    have hg2d : Summable (Function.uncurry g2d) := h2d
    have hcomm : (∑' (i : ℤ) (k : ℤ), g2d k i) = ∑' (k : ℤ) (i : ℤ), g2d k i :=
      hg2d.tsum_comm' (fun _ ↦ hg2d.prod_factor _) (fun _ ↦ hg2d.prod_symm.prod_factor _)
    change (ε - 3) * σ_w_sq ^ 2 * ∑' (i : ℤ) (k : ℤ), g2d k i = _
    rw [hcomm, ← h2d.tsum_prod]
    have hprod_eq : (∑' p : ℤ × ℤ,
        filterZ h p.1 * filterZ h (p.1 + τ) *
          filterZ h (p.1 - p.2) * filterZ h (p.1 - p.2 + τ')) =
        (∑' k : ℤ, filterZ h k * filterZ h (k + τ)) *
          (∑' m : ℤ, filterZ h m * filterZ h (m + τ')) := by
      let e : ℤ × ℤ ≃ ℤ × ℤ :=
        { toFun := fun p ↦ (p.1, p.1 - p.2)
          invFun := fun q ↦ (q.1, q.1 - q.2)
          left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
          right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp }
      have hts_e := Equiv.tsum_eq e (fun q : ℤ × ℤ ↦
        (filterZ h q.1 * filterZ h (q.1 + τ)) * (filterZ h q.2 * filterZ h (q.2 + τ')))
      have hs1' : Summable (fun k : ℤ ↦ filterZ h k * filterZ h (k + τ)) :=
        (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
          (fun k ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _)
              (abs_nonneg _))
          (hhZ_sum.mul_right Mh)).of_abs
      have hs2' : Summable (fun m : ℤ ↦ filterZ h m * filterZ h (m + τ')) :=
        (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
          (fun m ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _)
              (abs_nonneg _))
          (hhZ_sum.mul_right Mh)).of_abs
      have hmul := hs1'.tsum_mul_tsum hs2'
        (by
          refine Summable.of_abs ?_
          have hsA : Summable (fun k : ℤ ↦ |filterZ h k * filterZ h (k + τ)|) :=
            Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
              (fun k ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _)
                  (abs_nonneg _))
              (hhZ_sum.mul_right Mh)
          have hsB : Summable (fun m : ℤ ↦ |filterZ h m * filterZ h (m + τ')|) :=
            Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
              (fun m ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hhZ_sum.le_tsum _ fun _ _ ↦ abs_nonneg _)
                  (abs_nonneg _))
              (hhZ_sum.mul_right Mh)
          simpa only [abs_mul] using
            hsA.mul_of_nonneg hsB (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _))
      have hts_e' : (∑' p : ℤ × ℤ, filterZ h p.1 * filterZ h (p.1 + τ) *
            filterZ h (p.1 - p.2) * filterZ h (p.1 - p.2 + τ')) =
          ∑' p : ℤ × ℤ, filterZ h (e p).1 * filterZ h ((e p).1 + τ) *
            (filterZ h (e p).2 * filterZ h ((e p).2 + τ')) :=
        tsum_congr fun p ↦ by dsimp [e]; ring
      rw [hts_e', hts_e, ← hmul]
    rw [hprod_eq]
    dsimp only [γ]
    rw [inputAutocovariance_eq_tsum_filterZ hh σ_w_sq τ,
      inputAutocovariance_eq_tsum_filterZ hh σ_w_sq τ']
    ring
  let f : ℕ → ℤ → ℝ := fun N i ↦
    if i.natAbs < N then (1 - (i.natAbs : ℝ) / (N : ℝ)) * cov i else 0
  have htannery : Tendsto (fun N : ℕ ↦ ∑' i : ℤ, f N i) atTop (𝓝 (∑' i : ℤ, cov i)) := by
    refine tendsto_tsum_of_dominated_convergence hcov_abs_sum (fun i ↦ ?_) ?_
    · have hev : ∀ᶠ N : ℕ in atTop, f N i = (1 - (i.natAbs : ℝ) / (N : ℝ)) * cov i := by
        filter_upwards [Filter.eventually_gt_atTop i.natAbs] with N hN
        simp [f, hN]
      have hdiv : Tendsto (fun N : ℕ ↦ (1 - (i.natAbs : ℝ) / (N : ℝ)) * cov i) atTop
          (𝓝 ((1 - 0) * cov i)) :=
        (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const
          (cov i)
      rw [sub_zero, one_mul] at hdiv
      exact hdiv.congr' (hev.mono fun _ h ↦ h.symm)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN i
      rw [Real.norm_eq_abs]
      dsimp only [f]
      by_cases hi : i.natAbs < N
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, abs_mul]
        have h1 : 0 ≤ 1 - (i.natAbs : ℝ) / (N : ℝ) := by
          have : (i.natAbs : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.le
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          linarith [div_le_one_of_le₀ this hNpos.le]
        have h2 : 1 - (i.natAbs : ℝ) / (N : ℝ) ≤ 1 := by
          have : 0 ≤ (i.natAbs : ℝ) / (N : ℝ) := by positivity
          linarith
        rw [abs_of_nonneg h1]
        exact mul_le_of_le_one_left (abs_nonneg _) h2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, abs_zero]
        exact abs_nonneg _
  rw [hcov_sum_eq] at htannery
  refine htannery.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (hN_eval N hN).symm


end Papers.arxiv_2112_10319.FIRLeastSquares
