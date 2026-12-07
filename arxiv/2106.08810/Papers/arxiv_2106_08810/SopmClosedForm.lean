module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. S. Shahriyer, A. S. M. Badrudduza, S.
   Shabab, M. K. Kundu, H. Yu, "Opportunistic Relay in Multicast Channels with Generalized
   Shadowed Fading Effects: A Physical Layer Security Perspective", arXiv:2106.08810 (v2),
   https://arxiv.org/abs/2106.08810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08810.SeriesIntegrals

import Mathlib.Data.Finsupp.Encodable

/-!
# Closed-Form Series Evaluation of Secure Outage Probability for Multicasting (SOPM)

This module evaluates the double integral `sopmSeriesIntegral` for the secure outage probability
for multicasting (SOPM) in closed form as `sopmClosedForm` (Eqs. (42)–(44) of
`arXiv:2106.08810v2`), and deduces the closed-form PNSMC identity at target secrecy rate
$\xi_s = 0$ (Eq. (46)).

## Main declarations

* `sopmSeriesIntegral_eq_sopmClosedForm`, `sopmIntegral_eq_sopmClosedForm`: closed-form series
  evaluation of SOPM (Eqs. (42)–(44)).
* `pnsmcSeriesIntegral_eq_pnsmcClosedForm`, `pnsmcIntegral_eq_pnsmcClosedForm`: closed-form series
  evaluation of PNSMC $\Pr(\mathcal{C}_{s,m} > 0) = 1 - P_{\mathrm{out}}(0)$ (Eq. (46)).

## Source correspondence

* `main.tex` (`arXiv:2106.08810v2`, Section III):
  - Eqs. (42)–(44): `sopmSeriesIntegral_eq_sopmClosedForm`, `sopmIntegral_eq_sopmClosedForm`.
  - Eq. (46): `pnsmcSeriesIntegral_eq_pnsmcClosedForm`, `pnsmcIntegral_eq_pnsmcClosedForm`.

## Formalization notes

* Eq. (44) (line 588 of `main.tex`) prints a minus sign before the second inner
  series ($\mathcal{J}_2 / \omega_6$ branch) inside $1 - [\cdots]$;
  `sopmSeriesIntegral_eq_sopmClosedForm` and `sopmIntegral_eq_sopmClosedForm` prove the repaired
  `+` sign (`sopmClosedForm`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_08810

/-! ### SOPM Closed-Form Evaluation (Eqs. (42)–(44)) -/

private lemma sopmTermPair_mul_left (a J_1 J_6 : ℝ) (J_3 J_8 : ℕ) (J_5 J_10 ξ_s : ℝ) :
    sopmTermPair (a * J_1) J_6 J_3 J_8 J_5 J_10 ξ_s =
      a * sopmTermPair J_1 J_6 J_3 J_8 J_5 J_10 ξ_s := by
  rw [sopmTermPair_apply, sopmTermPair_apply]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f_2 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f_4 _ ↦ ?_
  ring

private lemma sopmTermPair_mul_right (b J_1 J_6 : ℝ) (J_3 J_8 : ℕ) (J_5 J_10 ξ_s : ℝ) :
    sopmTermPair J_1 (b * J_6) J_3 J_8 J_5 J_10 ξ_s =
      b * sopmTermPair J_1 J_6 J_3 J_8 J_5 J_10 ξ_s := by
  rw [sopmTermPair_apply, sopmTermPair_apply]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f_2 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f_4 _ ↦ ?_
  ring

private lemma sopmTermPair_mul_split (a b J_1 J_6 : ℝ) (J_3 J_8 : ℕ) (J_5 J_10 ξ_s : ℝ) :
    (a * b) * sopmTermPair J_1 J_6 J_3 J_8 J_5 J_10 ξ_s =
      sopmTermPair (a * J_1) (b * J_6) J_3 J_8 J_5 J_10 ξ_s := by
  rw [mul_assoc, ← sopmTermPair_mul_right, ← sopmTermPair_mul_left]

private lemma sopmTermPair_integral_eq {J_1 J_6 J_5 J_10 ξ_s : ℝ} (J_3 J_8 : ℕ)
    (hJ5 : 0 < J_5) (hJ10 : 0 < J_10) (hξ : 0 ≤ ξ_s) :
    ∫ lam_c in Ioi (0 : ℝ), (J_6 * lam_c ^ J_8 * Real.exp (-(J_10 * lam_c))) *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), J_1 * lam_b ^ J_3 * Real.exp (-(J_5 * lam_b)) =
      sopmTermPair J_1 J_6 J_3 J_8 J_5 J_10 ξ_s := by
  set p : ℝ := (2 : ℝ) ^ ξ_s - 1
  set q : ℝ := (2 : ℝ) ^ ξ_s
  have hq1 : 1 ≤ q := Real.one_le_rpow (by norm_num) hξ
  have hq0 : 0 < q := by linarith
  have hp0 : 0 ≤ p := by dsimp [p, q]; linarith
  have hinner : ∀ lam_c : ℝ, 0 < lam_c →
      ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
          J_1 * lam_b ^ J_3 * Real.exp (-(J_5 * lam_b)) =
        ∑ f_2 ∈ Finset.range (J_3 + 1), ∑ f_4 ∈ Finset.range (f_2 + 1),
          (J_1 * (J_3.factorial : ℝ) * (f_2.choose f_4 : ℝ) * p ^ (f_2 - f_4) /
            ((f_2.factorial : ℝ) * J_5 ^ (J_3 - f_2 + 1) * q ^ (-(f_4 : ℤ)) *
              Real.exp (J_5 * p))) *
            lam_c ^ f_4 * Real.exp (-(J_5 * q * lam_c)) := by
    intro lam_c hlam_c
    have hth_eq : sopmThreshold ξ_s lam_c = p + q * lam_c := by
      rw [sopmThreshold_apply]; dsimp [p, q]; ring
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by rw [hth_eq]; positivity
    have h1 : ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
          J_1 * lam_b ^ J_3 * Real.exp (-(J_5 * lam_b)) =
        J_1 * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
          lam_b ^ (((J_3 + 1 : ℕ) : ℝ) - 1) * Real.exp (-(J_5 * lam_b)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun lam_b _ ↦ ?_
      rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
      ring
    rw [h1, Real.integral_Ioi_rpow_mul_exp_neg_mul ((J_3 + 1 : ℕ) : ℝ) hJ5 hth_nn,
      Real.upperIncompleteGamma_nat_add_one J_3 (mul_nonneg hJ5.le hth_nn), hth_eq]
    have hexp_split : Real.exp (-(J_5 * (p + q * lam_c))) =
        (1 / Real.exp (J_5 * p)) * Real.exp (-(J_5 * q * lam_c)) := by
      rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hexp_split, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f_2 hf_2 ↦ ?_
    have hf2_le : f_2 ≤ J_3 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hf_2)
    have hpow_pq : (J_5 * (p + q * lam_c)) ^ f_2 =
        ∑ f_4 ∈ Finset.range (f_2 + 1),
          (f_2.choose f_4 : ℝ) * p ^ (f_2 - f_4) * q ^ f_4 * J_5 ^ f_2 * lam_c ^ f_4 := by
      rw [mul_pow, add_comm p (q * lam_c), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f_4 _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hpow_pq, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f_4 _ ↦ ?_
    have hJ5_split : J_5 ^ (-((J_3 + 1 : ℕ) : ℝ)) * J_5 ^ f_2 = 1 / J_5 ^ (J_3 - f_2 + 1) := by
      rw [← Real.rpow_natCast J_5 f_2, ← Real.rpow_add hJ5,
        ← Real.rpow_natCast J_5 (J_3 - f_2 + 1), one_div, ← Real.rpow_neg hJ5.le]
      congr 1
      have : (f_2 : ℝ) + ((J_3 - f_2 + 1 : ℕ) : ℝ) = ((J_3 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : f_2 + (J_3 - f_2 + 1) = J_3 + 1)
      linarith
    have hq_inv : q ^ f_4 = (q ^ (-(f_4 : ℤ)))⁻¹ := by
      rw [zpow_neg, inv_inv, zpow_natCast]
    have hJ5p : J_5 ^ (J_3 - f_2 + 1) ≠ 0 := (pow_pos hJ5 _).ne'
    have hqp : q ^ (-(f_4 : ℤ)) ≠ 0 := (zpow_pos hq0 _).ne'
    have hf2p : (f_2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero f_2)
    have hexpp : Real.exp (J_5 * p) ≠ 0 := (Real.exp_pos _).ne'
    calc _
      _ = J_1 * (J_3.factorial : ℝ) * (f_2.choose f_4 : ℝ) * p ^ (f_2 - f_4) * q ^ f_4 *
            (J_5 ^ (-((J_3 + 1 : ℕ) : ℝ)) * J_5 ^ f_2) /
            ((f_2.factorial : ℝ) * Real.exp (J_5 * p)) *
            lam_c ^ f_4 * Real.exp (-(J_5 * q * lam_c)) := by ring
      _ = _ := by
          rw [hJ5_split, hq_inv]
          field_simp [hJ5p, hqp, hf2p, hexpp]
  have hcongr : ∀ lam_c ∈ Ioi (0 : ℝ),
      (J_6 * lam_c ^ J_8 * Real.exp (-(J_10 * lam_c))) *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), J_1 * lam_b ^ J_3 * Real.exp (-(J_5 * lam_b)) =
        ∑ f_2 ∈ Finset.range (J_3 + 1), ∑ f_4 ∈ Finset.range (f_2 + 1),
          (J_6 * (J_1 * (J_3.factorial : ℝ) * (f_2.choose f_4 : ℝ) * p ^ (f_2 - f_4) /
            ((f_2.factorial : ℝ) * J_5 ^ (J_3 - f_2 + 1) * q ^ (-(f_4 : ℤ)) *
              Real.exp (J_5 * p)))) *
            (lam_c ^ (((J_8 + f_4 + 1 : ℕ) : ℝ) - 1) *
              Real.exp (-((J_10 + J_5 * q) * lam_c))) := by
    intro lam_c (hlam_c : 0 < lam_c)
    rw [hinner lam_c hlam_c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f_2 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f_4 _ ↦ ?_
    have hexp2 : Real.exp (-(J_10 * lam_c)) * Real.exp (-(J_5 * q * lam_c)) =
        Real.exp (-((J_10 + J_5 * q) * lam_c)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow2 : lam_c ^ J_8 * lam_c ^ f_4 = lam_c ^ (((J_8 + f_4 + 1 : ℕ) : ℝ) - 1) := by
      rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast, pow_add]
    rw [← hexp2, ← hpow2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hrate : 0 < J_10 + J_5 * q := by positivity
  have hint_term : ∀ (f_2 f_4 : ℕ), IntegrableOn (fun lam_c : ℝ ↦
      (J_6 * (J_1 * (J_3.factorial : ℝ) * (f_2.choose f_4 : ℝ) * p ^ (f_2 - f_4) /
        ((f_2.factorial : ℝ) * J_5 ^ (J_3 - f_2 + 1) * q ^ (-(f_4 : ℤ)) * Real.exp (J_5 * p)))) *
        (lam_c ^ (((J_8 + f_4 + 1 : ℕ) : ℝ) - 1) * Real.exp (-((J_10 + J_5 * q) * lam_c))))
      (Ioi 0) := fun f_2 f_4 ↦
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by positivity) hrate le_rfl).const_mul _
  rw [integral_finsetSum _ fun f_2 _ ↦ integrable_finsetSum _ fun f_4 _ ↦ hint_term f_2 f_4]
  rw [sopmTermPair_apply]
  dsimp only [p, q]
  refine Finset.sum_congr rfl fun f_2 _ ↦ ?_
  rw [integral_finsetSum _ fun f_4 _ ↦ hint_term f_2 f_4]
  refine Finset.sum_congr rfl fun f_4 _ ↦ ?_
  rw [integral_const_mul,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (s := ((J_8 + f_4 + 1 : ℕ) : ℝ))
      (by positivity) hrate,
    Real.rpow_neg hrate.le, Real.rpow_natCast, Nat.cast_succ, Real.Gamma_nat_eq_factorial,
    div_eq_mul_inv]
  ring

private lemma sopmFinSumPair_integral_eq {ι₁ ι₂ : Type*} (u₁ : Finset ι₁) (u₂ : Finset ι₂)
    {c₁ : ι₁ → ℝ} {d₁ : ι₁ → ℕ} {c₂ : ι₂ → ℝ} {d₂ : ι₂ → ℕ}
    {J_5 J_10 ξ_s : ℝ} (hJ5 : 0 < J_5) (hJ10 : 0 < J_10) (hξ : 0 ≤ ξ_s) :
    ∫ lam_c in Ioi (0 : ℝ),
        (∑ j ∈ u₂, c₂ j * lam_c ^ d₂ j * Real.exp (-(J_10 * lam_c))) *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            ∑ i ∈ u₁, c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b)) =
      ∑ i ∈ u₁, ∑ j ∈ u₂, sopmTermPair (c₁ i) (c₂ j) (d₁ i) (d₂ j) J_5 J_10 ξ_s := by
  have hint_b : ∀ (i : ι₁) (lam_c : ℝ), 0 < lam_c →
      IntegrableOn (fun lam_b : ℝ ↦ c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b)))
        (Ioi (sopmThreshold ξ_s lam_c)) := by
    intro i lam_c hlam_c
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
      rw [sopmThreshold_apply]
      have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
      nlinarith
    have hi := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by positivity : 0 < ((d₁ i + 1 : ℕ) : ℝ)) hJ5 le_rfl).mono_set (Ioi_subset_Ioi hth_nn)
    refine IntegrableOn.congr_fun (hi.const_mul (c₁ i)) (fun lam_b _ ↦ ?_) measurableSet_Ioi
    rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
    ring
  have hbound_b : ∀ i : ι₁, ∃ B : ℝ, 0 ≤ B ∧ ∀ lam_c : ℝ, 0 < lam_c →
      |∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b))| ≤
        B := by
    intro i
    refine ⟨|c₁ i| * ∫ lam_b in Ioi (0 : ℝ), lam_b ^ (((d₁ i + 1 : ℕ) : ℝ) - 1) *
        Real.exp (-(J_5 * lam_b)),
      mul_nonneg (abs_nonneg _)
        (setIntegral_nonneg measurableSet_Ioi fun lam_b (hl : 0 < lam_b) ↦ by positivity),
      fun lam_c hlam_c ↦ ?_⟩
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
      rw [sopmThreshold_apply]
      have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
      nlinarith
    have h1 : (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
        c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b))) =
        c₁ i * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
          lam_b ^ (((d₁ i + 1 : ℕ) : ℝ) - 1) * Real.exp (-(J_5 * lam_b)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun lam_b _ ↦ ?_
      rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]; ring
    have hi0 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by positivity : 0 < ((d₁ i + 1 : ℕ) : ℝ)) hJ5 le_rfl
    have hnn0 : ∀ lam_b ∈ Ioi (0 : ℝ),
        0 ≤ lam_b ^ (((d₁ i + 1 : ℕ) : ℝ) - 1) * Real.exp (-(J_5 * lam_b)) :=
      fun lam_b (hl : 0 < lam_b) ↦ by positivity
    rw [h1, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun lam_b hl ↦
      hnn0 lam_b (Ioi_subset_Ioi hth_nn hl))]
    exact setIntegral_mono_set hi0
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam_b hl using hnn0 lam_b hl)
      (Ioi_subset_Ioi hth_nn).eventuallySubset
  choose B hB_nn hB_le using hbound_b
  have hint_pair : ∀ i j, IntegrableOn (fun lam_c : ℝ ↦
      (c₂ j * lam_c ^ d₂ j * Real.exp (-(J_10 * lam_c))) *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b)))
      (Ioi 0) := by
    intro i j
    have hc_int := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by positivity : 0 < ((d₂ j + 1 : ℕ) : ℝ)) hJ10 le_rfl).const_mul (|c₂ j| * B i)
    have hcont_tail : Continuous fun lam_c : ℝ ↦
        c₁ i * J_5 ^ (-(((d₁ i + 1 : ℕ) : ℝ))) *
          Real.upperIncompleteGamma ((d₁ i + 1 : ℕ) : ℝ) (J_5 * sopmThreshold ξ_s lam_c) := by
      have hth_c : Continuous fun lam_c : ℝ ↦ J_5 * sopmThreshold ξ_s lam_c := by
        simp_rw [sopmThreshold_apply]; fun_prop
      exact continuous_const.mul ((Real.continuous_upperIncompleteGamma (by positivity)).comp hth_c)
    have hmeas_dom : Measurable fun lam_c : ℝ ↦
        (c₂ j * lam_c ^ d₂ j * Real.exp (-(J_10 * lam_c))) *
          (c₁ i * J_5 ^ (-(((d₁ i + 1 : ℕ) : ℝ))) *
            Real.upperIncompleteGamma ((d₁ i + 1 : ℕ) : ℝ) (J_5 * sopmThreshold ξ_s lam_c)) := by
      have hc2_m : Measurable fun lam_c : ℝ ↦ c₂ j * lam_c ^ d₂ j * Real.exp (-(J_10 * lam_c)) := by
        fun_prop
      exact hc2_m.mul hcont_tail.measurable
    have hae_eq : (fun lam_c : ℝ ↦
        (c₂ j * lam_c ^ d₂ j * Real.exp (-(J_10 * lam_c))) *
          (c₁ i * J_5 ^ (-(((d₁ i + 1 : ℕ) : ℝ))) *
            Real.upperIncompleteGamma ((d₁ i + 1 : ℕ) : ℝ) (J_5 * sopmThreshold ξ_s lam_c)))
        =ᵐ[volume.restrict (Ioi 0)]
        fun lam_c : ℝ ↦
          (c₂ j * lam_c ^ d₂ j * Real.exp (-(J_10 * lam_c))) *
            ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
              c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam_c (hlam_c : 0 < lam_c)
      have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
        rw [sopmThreshold_apply]
        have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
        nlinarith
      have h1 : (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
          c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b))) =
          c₁ i * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            lam_b ^ (((d₁ i + 1 : ℕ) : ℝ) - 1) * Real.exp (-(J_5 * lam_b)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun lam_b _ ↦ ?_
        rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]; ring
      rw [h1, Real.integral_Ioi_rpow_mul_exp_neg_mul ((d₁ i + 1 : ℕ) : ℝ) hJ5 hth_nn]
      ring
    refine hc_int.mono' (hmeas_dom.aestronglyMeasurable.congr hae_eq) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam_c (hlam_c : 0 < lam_c)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (pow_pos hlam_c _), abs_of_pos (Real.exp_pos _),
      ← Real.rpow_natCast lam_c (d₂ j),
      show ((d₂ j : ℕ) : ℝ) = (((d₂ j + 1 : ℕ) : ℝ) - 1) by
        rw [Nat.cast_succ, add_sub_cancel_right]]
    calc |c₂ j| * lam_c ^ (((d₂ j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(J_10 * lam_c)) *
          |∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b))|
      _ ≤ |c₂ j| * lam_c ^ (((d₂ j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(J_10 * lam_c)) * B i :=
        mul_le_mul_of_nonneg_left (hB_le i lam_c hlam_c) (by positivity)
      _ = |c₂ j| * B i *
            (lam_c ^ (((d₂ j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(J_10 * lam_c))) := by ring
  have hcongr : ∀ lam_c ∈ Ioi (0 : ℝ),
      (∑ j ∈ u₂, c₂ j * lam_c ^ d₂ j * Real.exp (-(J_10 * lam_c))) *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            ∑ i ∈ u₁, c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b)) =
        ∑ i ∈ u₁, ∑ j ∈ u₂,
          (c₂ j * lam_c ^ d₂ j * Real.exp (-(J_10 * lam_c))) *
            ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
              c₁ i * lam_b ^ d₁ i * Real.exp (-(J_5 * lam_b)) := by
    intro lam_c (hlam_c : 0 < lam_c)
    rw [integral_finsetSum u₁ (fun i _ ↦ hint_b i lam_c hlam_c), Finset.mul_sum]
    simp_rw [Finset.sum_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finsetSum u₁ fun i _ ↦ integrable_finsetSum u₂ fun j _ ↦ hint_pair i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum u₂ fun j _ ↦ hint_pair i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sopmTermPair_integral_eq (d₁ i) (d₂ j) hJ5 hJ10 hξ

private lemma sopmTermPair_nonneg {J_1 J_6 J_5 J_10 ξ_s : ℝ} (J_3 J_8 : ℕ)
    (hJ1 : 0 ≤ J_1) (hJ6 : 0 ≤ J_6) (hJ5 : 0 < J_5) (hJ10 : 0 < J_10) (hξ : 0 ≤ ξ_s) :
    0 ≤ sopmTermPair J_1 J_6 J_3 J_8 J_5 J_10 ξ_s := by
  rw [sopmTermPair_apply]
  have hp : 0 ≤ (2 : ℝ) ^ ξ_s - 1 := by
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hξ; linarith
  have hq : 0 < (2 : ℝ) ^ ξ_s := Real.rpow_pos_of_pos zero_lt_two _
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  positivity

private lemma summable_nested_6 {G H : Type*} (T : G → H → ℕ → ℕ → ℕ → ℕ → ℝ)
    (hT : Summable fun p : (G × ℕ × ℕ) × (H × ℕ × ℕ) ↦
      T p.1.1 p.2.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2) :
    (∀ g h s_b e_b, Summable fun q : ℕ × ℕ ↦ T g h s_b e_b q.1 q.2) ∧
    (∀ g h, Summable fun p : ℕ × ℕ ↦ ∑' s_c : ℕ, ∑' e_c : ℕ, T g h p.1 p.2 s_c e_c) ∧
    (∀ g, Summable fun h : H ↦ ∑' s_b : ℕ, ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ,
      T g h s_b e_b s_c e_c) ∧
    (Summable fun g : G ↦ ∑' h : H, ∑' s_b : ℕ, ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ,
      T g h s_b e_b s_c e_c) ∧
    ((∑' p : (G × ℕ × ℕ) × (H × ℕ × ℕ),
        T p.1.1 p.2.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2) =
      ∑' g : G, ∑' h : H, ∑' s_b : ℕ, ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ,
        T g h s_b e_b s_c e_c) := by
  let e6 : G × H × (ℕ × ℕ) × (ℕ × ℕ) ≃ (G × ℕ × ℕ) × (H × ℕ × ℕ) :=
    { toFun := fun q ↦ ((q.1, q.2.2.1), (q.2.1, q.2.2.2))
      invFun := fun p ↦ (p.1.1, p.2.1, p.1.2, p.2.2)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hT6 : Summable fun q : G × H × (ℕ × ℕ) × (ℕ × ℕ) ↦
      T q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2.1 q.2.2.2.2 :=
    hT.comp_injective e6.injective
  have hg : ∀ g : G, Summable fun r : H × (ℕ × ℕ) × (ℕ × ℕ) ↦
      T g r.1 r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2 := fun g ↦
    hT6.comp_injective (i := fun r ↦ (g, r)) (fun _ _ h ↦ (Prod.ext_iff.1 h).2)
  have hgh : ∀ g h, Summable fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦
      T g h r.1.1 r.1.2 r.2.1 r.2.2 := fun g h ↦
    (hg g).comp_injective (i := fun r ↦ (h, r)) (fun _ _ e ↦ (Prod.ext_iff.1 e).2)
  have h4 : ∀ g h s_b e_b, Summable fun q : ℕ × ℕ ↦ T g h s_b e_b q.1 q.2 := fun g h s_b e_b ↦
    (hgh g h).comp_injective (i := fun q ↦ ((s_b, e_b), q)) (fun _ _ e ↦ (Prod.ext_iff.1 e).2)
  have h4_eq : ∀ g h s_b e_b, (∑' q : ℕ × ℕ, T g h s_b e_b q.1 q.2) =
      ∑' s_c : ℕ, ∑' e_c : ℕ, T g h s_b e_b s_c e_c := fun g h s_b e_b ↦
    (h4 g h s_b e_b).tsum_prod
  have h3 : ∀ g h, Summable fun p : ℕ × ℕ ↦ ∑' s_c : ℕ, ∑' e_c : ℕ, T g h p.1 p.2 s_c e_c := by
    intro g h
    have hs := ((hgh g h).comp_injective
      (i := fun r : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ (r.1, r.2))
      (fun a b e ↦ by cases a; cases b; cases e; rfl)).sigma
    exact hs.congr fun p ↦ h4_eq g h p.1 p.2
  have h3_eq : ∀ g h, (∑' r : (ℕ × ℕ) × (ℕ × ℕ), T g h r.1.1 r.1.2 r.2.1 r.2.2) =
      ∑' s_b : ℕ, ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ, T g h s_b e_b s_c e_c := by
    intro g h
    rw [(hgh g h).tsum_prod]
    simp_rw [h4_eq]
    exact (h3 g h).tsum_prod
  have h2 : ∀ g, Summable fun h : H ↦
      ∑' s_b : ℕ, ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ, T g h s_b e_b s_c e_c := by
    intro g
    have hs := ((hg g).comp_injective
      (i := fun r : Σ _ : H, (ℕ × ℕ) × (ℕ × ℕ) ↦ (r.1, r.2))
      (fun a b e ↦ by cases a; cases b; cases e; rfl)).sigma
    exact hs.congr fun h ↦ h3_eq g h
  have h1 : Summable fun g : G ↦
      ∑' h : H, ∑' s_b : ℕ, ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ, T g h s_b e_b s_c e_c := by
    have hs := (hT6.comp_injective
      (i := fun r : Σ _ : G, H × (ℕ × ℕ) × (ℕ × ℕ) ↦ (r.1, r.2))
      (fun a b e ↦ by cases a; cases b; cases e; rfl)).sigma
    refine hs.congr fun g ↦ ?_
    dsimp only [Function.comp_def]
    rw [(hg g).tsum_prod]
    exact tsum_congr fun h ↦ h3_eq g h
  refine ⟨h4, h3, h2, h1, ?_⟩
  have he6 : (∑' p : (G × ℕ × ℕ) × (H × ℕ × ℕ),
      T p.1.1 p.2.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2) =
      ∑' q : G × H × (ℕ × ℕ) × (ℕ × ℕ),
        T q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2.1 q.2.2.2.2 :=
    (e6.tsum_eq fun p : (G × ℕ × ℕ) × (H × ℕ × ℕ) ↦
      T p.1.1 p.2.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2).symm
  rw [he6, hT6.tsum_prod]
  refine tsum_congr fun g ↦ ?_
  rw [(hg g).tsum_prod]
  exact tsum_congr fun h ↦ h3_eq g h

private lemma tsum_tsum_finsetSum_comm {α : Type*} (u : Finset α) (F : ℕ → ℕ → α → ℝ)
    (hF_nn : ∀ s e, ∀ x ∈ u, 0 ≤ F s e x)
    (hF_sum : Summable fun p : ℕ × ℕ ↦ ∑ x ∈ u, F p.1 p.2 x) :
    (∑' s : ℕ, ∑' e : ℕ, ∑ x ∈ u, F s e x) =
      ∑ x ∈ u, ∑' s : ℕ, ∑' e : ℕ, F s e x := by
  have hx_sum : ∀ x ∈ u, Summable fun p : ℕ × ℕ ↦ F p.1 p.2 x := fun x hx ↦
    hF_sum.of_nonneg_of_le (fun p ↦ hF_nn p.1 p.2 x hx) fun p ↦
      Finset.single_le_sum (fun y hy ↦ hF_nn p.1 p.2 y hy) hx
  have hx_s : ∀ x ∈ u, Summable fun s : ℕ ↦ ∑' e : ℕ, F s e x := fun x hx ↦
    ((hx_sum x hx).comp_injective (i := fun q : Σ _ : ℕ, ℕ ↦ (q.1, q.2))
      (fun a b e ↦ by cases a; cases b; cases e; rfl)).sigma
  have hx_e : ∀ (s : ℕ) (x : α), x ∈ u → Summable fun e : ℕ ↦ F s e x := fun s x hx ↦
    (hx_sum x hx).comp_injective (Prod.mk_right_injective s)
  have h1 : (∑' s : ℕ, ∑' e : ℕ, ∑ x ∈ u, F s e x) =
      ∑' s : ℕ, ∑ x ∈ u, ∑' e : ℕ, F s e x :=
    tsum_congr fun s ↦ Summable.tsum_finsetSum fun x hx ↦ hx_e s x hx
  rw [h1]
  exact Summable.tsum_finsetSum fun x hx ↦ hx_s x hx

private lemma sopm_branch_pair_tsum_eq {u_b : Finset ℕ} {cb : ℕ → ℝ} {db : ℕ → ℕ}
    {uc1 uc2 : ℕ → ℕ → Finset ℕ} {cc1 cc2 : ℕ → ℕ → ℕ → ℝ} {dc1 dc2 : ℕ → ℕ → ℕ → ℕ}
    {J_5 J_10 ξ_s : ℝ}
    (hcb : ∀ x ∈ u_b, 0 ≤ cb x)
    (hcc1 : ∀ s e y, y ∈ uc1 s e → 0 ≤ cc1 s e y)
    (hcc2 : ∀ s e y, y ∈ uc2 s e → 0 ≤ cc2 s e y)
    (hJ5 : 0 < J_5) (hJ10 : 0 < J_10) (hξ : 0 ≤ ξ_s)
    {F1 F2 : ℕ → ℕ → ℝ}
    (hF1 : ∀ s e, F1 s e = ∑ x ∈ u_b, ∑ y ∈ uc1 s e,
      sopmTermPair (cb x) (cc1 s e y) (db x) (dc1 s e y) J_5 J_10 ξ_s)
    (hF2 : ∀ s e, F2 s e = ∑ x ∈ u_b, ∑ y ∈ uc2 s e,
      sopmTermPair (cb x) (cc2 s e y) (db x) (dc2 s e y) J_5 J_10 ξ_s)
    (hs1 : Summable fun p : ℕ × ℕ ↦ F1 p.1 p.2)
    (hs2 : Summable fun p : ℕ × ℕ ↦ F2 p.1 p.2) :
    (∑' s : ℕ, ∑' e : ℕ, F1 s e) + (∑' s : ℕ, ∑' e : ℕ, F2 s e) =
      ∑ x ∈ u_b,
        ((∑' s : ℕ, ∑' e : ℕ, ∑ y ∈ uc1 s e,
          sopmTermPair (cb x) (cc1 s e y) (db x) (dc1 s e y) J_5 J_10 ξ_s) +
        (∑' s : ℕ, ∑' e : ℕ, ∑ y ∈ uc2 s e,
          sopmTermPair (cb x) (cc2 s e y) (db x) (dc2 s e y) J_5 J_10 ξ_s)) := by
  have h1 : (∑' s : ℕ, ∑' e : ℕ, F1 s e) =
      ∑ x ∈ u_b, ∑' s : ℕ, ∑' e : ℕ, ∑ y ∈ uc1 s e,
        sopmTermPair (cb x) (cc1 s e y) (db x) (dc1 s e y) J_5 J_10 ξ_s := by
    simp_rw [hF1]
    exact tsum_tsum_finsetSum_comm u_b _
      (fun s e x hx ↦ Finset.sum_nonneg fun y hy ↦
        sopmTermPair_nonneg _ _ (hcb x hx) (hcc1 s e y hy) hJ5 hJ10 hξ)
      (hs1.congr fun p ↦ hF1 p.1 p.2)
  have h2 : (∑' s : ℕ, ∑' e : ℕ, F2 s e) =
      ∑ x ∈ u_b, ∑' s : ℕ, ∑' e : ℕ, ∑ y ∈ uc2 s e,
        sopmTermPair (cb x) (cc2 s e y) (db x) (dc2 s e y) J_5 J_10 ξ_s := by
    simp_rw [hF2]
    exact tsum_tsum_finsetSum_comm u_b _
      (fun s e x hx ↦ Finset.sum_nonneg fun y hy ↦
        sopmTermPair_nonneg _ _ (hcb x hx) (hcc2 s e y hy) hJ5 hJ10 hξ)
      (hs2.congr fun p ↦ hF2 p.1 p.2)
  rw [h1, h2, Finset.sum_add_distrib]

private lemma sopm_part_tsum_eq
    {T1 T2 : ℕ → ℕ → ℕ → ℕ → ℝ}
    {ub : ℕ → ℕ → Finset ℕ} {cb : ℕ → ℕ → ℕ → ℝ} {db : ℕ → ℕ → ℕ → ℕ}
    {uc1 uc2 : ℕ → ℕ → Finset ℕ} {cc1 cc2 : ℕ → ℕ → ℕ → ℝ} {dc1 dc2 : ℕ → ℕ → ℕ → ℕ}
    {J_5 J_10 ξ_s : ℝ}
    (hcb : ∀ s_b e_b r, r ∈ ub s_b e_b → 0 ≤ cb s_b e_b r)
    (hcc1 : ∀ s_c e_c y, y ∈ uc1 s_c e_c → 0 ≤ cc1 s_c e_c y)
    (hcc2 : ∀ s_c e_c y, y ∈ uc2 s_c e_c → 0 ≤ cc2 s_c e_c y)
    (hJ5 : 0 < J_5) (hJ10 : 0 < J_10) (hξ : 0 ≤ ξ_s)
    (hT1 : ∀ s_b e_b s_c e_c, T1 s_b e_b s_c e_c =
      ∑ r ∈ ub s_b e_b, ∑ y ∈ uc1 s_c e_c,
        sopmTermPair (cb s_b e_b r) (cc1 s_c e_c y) (db s_b e_b r) (dc1 s_c e_c y)
          J_5 J_10 ξ_s)
    (hT2 : ∀ s_b e_b s_c e_c, T2 s_b e_b s_c e_c =
      ∑ r ∈ ub s_b e_b, ∑ y ∈ uc2 s_c e_c,
        sopmTermPair (cb s_b e_b r) (cc2 s_c e_c y) (db s_b e_b r) (dc2 s_c e_c y)
          J_5 J_10 ξ_s)
    (hm1 : Summable fun p : ℕ × ℕ ↦ ∑' s_c : ℕ, ∑' e_c : ℕ, T1 p.1 p.2 s_c e_c)
    (hm2 : Summable fun p : ℕ × ℕ ↦ ∑' s_c : ℕ, ∑' e_c : ℕ, T2 p.1 p.2 s_c e_c)
    (h1 : ∀ s_b e_b, Summable fun p : ℕ × ℕ ↦ T1 s_b e_b p.1 p.2)
    (h2 : ∀ s_b e_b, Summable fun p : ℕ × ℕ ↦ T2 s_b e_b p.1 p.2) :
    (∑' s_b : ℕ, ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ, T1 s_b e_b s_c e_c) +
      (∑' s_b : ℕ, ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ, T2 s_b e_b s_c e_c) =
      ∑' s_b : ℕ, ∑' e_b : ℕ, ∑ r ∈ ub s_b e_b,
        ((∑' s_c : ℕ, ∑' e_c : ℕ, ∑ y ∈ uc1 s_c e_c,
          sopmTermPair (cb s_b e_b r) (cc1 s_c e_c y) (db s_b e_b r) (dc1 s_c e_c y)
            J_5 J_10 ξ_s) +
        (∑' s_c : ℕ, ∑' e_c : ℕ, ∑ y ∈ uc2 s_c e_c,
          sopmTermPair (cb s_b e_b r) (cc2 s_c e_c y) (db s_b e_b r) (dc2 s_c e_c y)
            J_5 J_10 ξ_s)) := by
  have hsb1 : Summable fun s_b : ℕ ↦ ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ,
      T1 s_b e_b s_c e_c :=
    (hm1.comp_injective (i := fun p : Σ _ : ℕ, ℕ ↦ (p.1, p.2))
      (fun a b e ↦ by cases a; cases b; cases e; rfl)).sigma
  have hsb2 : Summable fun s_b : ℕ ↦ ∑' e_b : ℕ, ∑' s_c : ℕ, ∑' e_c : ℕ,
      T2 s_b e_b s_c e_c :=
    (hm2.comp_injective (i := fun p : Σ _ : ℕ, ℕ ↦ (p.1, p.2))
      (fun a b e ↦ by cases a; cases b; cases e; rfl)).sigma
  rw [← hsb1.tsum_add hsb2]
  refine tsum_congr fun s_b ↦ ?_
  have he1 : Summable fun e_b : ℕ ↦ ∑' s_c : ℕ, ∑' e_c : ℕ, T1 s_b e_b s_c e_c :=
    hm1.comp_injective (Prod.mk_right_injective s_b)
  have he2 : Summable fun e_b : ℕ ↦ ∑' s_c : ℕ, ∑' e_c : ℕ, T2 s_b e_b s_c e_c :=
    hm2.comp_injective (Prod.mk_right_injective s_b)
  rw [← he1.tsum_add he2]
  refine tsum_congr fun e_b ↦ ?_
  exact sopm_branch_pair_tsum_eq (hcb s_b e_b) hcc1 hcc2 hJ5 hJ10 hξ
    (hT1 s_b e_b) (hT2 s_b e_b) (h1 s_b e_b) (h2 s_b e_b)

private lemma sopm_hbranch_eval {Xb Xc : Type*} [Countable Xb] [Countable Xc]
    {B_fn : Xb → ℝ → ℝ} {C_fn : Xc → ℝ → ℝ} {GB GC : ℝ → ℝ} {ξ_s : ℝ}
    (hξ : 0 ≤ ξ_s)
    (hBm : ∀ x, Measurable (B_fn x)) (hCm : ∀ y, Measurable (C_fn y))
    (hBnn : ∀ x lam, 0 < lam → 0 ≤ B_fn x lam) (hCnn : ∀ y lam, 0 < lam → 0 ≤ C_fn y lam)
    (hGB_int : IntegrableOn GB (Ioi 0)) (hGB_one : ∫ lam in Ioi (0 : ℝ), GB lam = 1)
    (hGC_int : IntegrableOn GC (Ioi 0))
    (hBle : ∀ (u : Finset Xb) lam, 0 < lam → ∑ x ∈ u, B_fn x lam ≤ GB lam)
    (hCle : ∀ (v : Finset Xc) lam, 0 < lam → ∑ y ∈ v, C_fn y lam ≤ GC lam) :
    IntegrableOn (fun lam_c ↦ (∑' y, C_fn y lam_c) *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, B_fn x lam_b) (Ioi 0) ∧
      (∫ lam_c in Ioi (0 : ℝ), (∑' y, C_fn y lam_c) *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, B_fn x lam_b =
        ∑' p : Xb × Xc, ∫ lam_c in Ioi (0 : ℝ), C_fn p.2 lam_c *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn p.1 lam_b) ∧
      Summable fun p : Xb × Xc ↦ ∫ lam_c in Ioi (0 : ℝ), C_fn p.2 lam_c *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn p.1 lam_b := by
  have hinner_eq : ∀ lam_c : ℝ, 0 < lam_c →
      ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, B_fn x lam_b =
        ∑' x, ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn x lam_b := by
    intro lam_c hlam_c
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
      rw [sopmThreshold_apply]
      have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
      nlinarith
    have hsub : Ioi (sopmThreshold ξ_s lam_c) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hth_nn
    exact (integrableOn_tsum_of_fin_sum_le (s := Ioi (sopmThreshold ξ_s lam_c))
      measurableSet_Ioi hBm
      (fun x lam hlam ↦ hBnn x lam (hsub hlam)) (hGB_int.mono_set hsub)
      (fun u lam hlam ↦ hBle u lam (hsub hlam))).2.2.2.2
  have hB_int_single : ∀ x : Xb, IntegrableOn (B_fn x) (Ioi 0) := by
    intro x
    refine hGB_int.mono' (hBm x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    rw [Real.norm_of_nonneg (hBnn x lam hlam)]
    simpa only [Finset.sum_singleton] using hBle {x} lam hlam
  let tail : Xb → ℝ → ℝ := fun x t ↦ ∫ lam_b in Ioi t, (Ioi (0 : ℝ)).indicator (B_fn x) lam_b
  have htail_meas : ∀ x : Xb, Measurable (tail x) := by
    intro x
    have hint_pos : Integrable ((Ioi (0 : ℝ)).indicator (B_fn x)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).2 (hB_int_single x)
    have hnn_pos : ∀ lam_b : ℝ, 0 ≤ (Ioi (0 : ℝ)).indicator (B_fn x) lam_b :=
      Set.indicator_nonneg fun lam_b hlam_b ↦ hBnn x lam_b hlam_b
    have hanti : Antitone (tail x) := fun t₁ t₂ ht12 ↦
      setIntegral_mono_set hint_pos.integrableOn (ae_of_all _ hnn_pos)
        (Ioi_subset_Ioi ht12).eventuallySubset
    exact hanti.measurable
  have htail_eq : ∀ (x : Xb) (lam_c : ℝ), 0 < lam_c →
      tail x (sopmThreshold ξ_s lam_c) =
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn x lam_b := by
    intro x lam_c hlam_c
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
      rw [sopmThreshold_apply]
      have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
      nlinarith
    have hsub : Ioi (sopmThreshold ξ_s lam_c) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hth_nn
    refine setIntegral_congr_fun measurableSet_Ioi fun lam_b hlam_b ↦ ?_
    exact Set.indicator_of_mem (hsub hlam_b) _
  let F : Xb × Xc → ℝ → ℝ := fun p lam_c ↦
    if 0 < lam_c then C_fn p.2 lam_c * tail p.1 (sopmThreshold ξ_s lam_c) else 0
  have hF_meas : ∀ p : Xb × Xc, Measurable (F p) := fun p ↦ by
    dsimp only [F]
    have hth_eq : sopmThreshold ξ_s = fun lam_c : ℝ ↦ (2 : ℝ) ^ ξ_s * (1 + lam_c) - 1 :=
      funext fun lam_c ↦ sopmThreshold_apply ξ_s lam_c
    refine Measurable.ite measurableSet_Ioi
      ((hCm p.2).mul ((htail_meas p.1).comp ?_)) measurable_const
    rw [hth_eq]; fun_prop
  have hF_eq : ∀ (p : Xb × Xc) (lam_c : ℝ), 0 < lam_c →
      F p lam_c = C_fn p.2 lam_c * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn p.1 lam_b := by
    intro p lam_c hlam_c
    dsimp only [F]; rw [ite_eq_left hlam_c, htail_eq p.1 lam_c hlam_c]
  have hF_nn : ∀ (p : Xb × Xc) (lam_c : ℝ), lam_c ∈ Ioi (0 : ℝ) → 0 ≤ F p lam_c := by
    intro p lam_c (hlam_c : 0 < lam_c)
    rw [hF_eq p lam_c hlam_c]
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
      rw [sopmThreshold_apply]
      have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
      nlinarith
    have hsub : Ioi (sopmThreshold ξ_s lam_c) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hth_nn
    exact mul_nonneg (hCnn p.2 lam_c hlam_c)
      (setIntegral_nonneg measurableSet_Ioi fun lam_b hlam_b ↦ hBnn p.1 lam_b (hsub hlam_b))
  have hF_le : ∀ (w : Finset (Xb × Xc)) (lam_c : ℝ), lam_c ∈ Ioi (0 : ℝ) →
      ∑ p ∈ w, F p lam_c ≤ GC lam_c := by
    classical
    intro w lam_c (hlam_c : 0 < lam_c)
    let ux := w.image Prod.fst
    let uy := w.image Prod.snd
    have hw_sub : w ⊆ ux ×ˢ uy := fun p hp ↦
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hsum_F : ∑ p ∈ ux ×ˢ uy, F p lam_c =
        ∑ p ∈ ux ×ˢ uy,
          C_fn p.2 lam_c * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn p.1 lam_b :=
      Finset.sum_congr rfl fun p _ ↦ hF_eq p lam_c hlam_c
    have hsum_le : ∑ p ∈ w, F p lam_c ≤
        (∑ y ∈ uy, C_fn y lam_c) *
          ∑ x ∈ ux, ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn x lam_b := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hw_sub
        fun p _ _ ↦ hF_nn p lam_c hlam_c).trans_eq ?_
      rw [hsum_F, Finset.sum_product]
      dsimp only
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum]
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
      rw [sopmThreshold_apply]
      have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
      nlinarith
    have hsub : Ioi (sopmThreshold ξ_s lam_c) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hth_nn
    have hB_ux_le : ∑ x ∈ ux, ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn x lam_b ≤ 1 := by
      rw [← integral_finsetSum ux fun x _ ↦ (hB_int_single x).mono_set hsub, ← hGB_one]
      have h1 : ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑ x ∈ ux, B_fn x lam_b ≤
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), GB lam_b :=
        setIntegral_mono_on (integrable_finsetSum ux fun x _ ↦ (hB_int_single x).mono_set hsub)
          (hGB_int.mono_set hsub) measurableSet_Ioi
          fun lam_b hlam_b ↦ hBle ux lam_b (hsub hlam_b)
      refine h1.trans ?_
      exact setIntegral_mono_set hGB_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
            exact (Finset.sum_nonneg fun x _ ↦ hBnn x lam hlam).trans (hBle ux lam hlam))
        hsub.eventuallySubset
    have hB_ux_nn : 0 ≤ ∑ x ∈ ux, ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn x lam_b :=
      Finset.sum_nonneg fun x _ ↦
        setIntegral_nonneg measurableSet_Ioi fun lam_b hlam_b ↦ hBnn x lam_b (hsub hlam_b)
    have hGC_nn : 0 ≤ GC lam_c := by simpa using hCle ∅ lam_c hlam_c
    calc ∑ p ∈ w, F p lam_c
      _ ≤ (∑ y ∈ uy, C_fn y lam_c) *
            ∑ x ∈ ux, ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn x lam_b := hsum_le
      _ ≤ GC lam_c * 1 := mul_le_mul (hCle uy lam_c hlam_c) hB_ux_le hB_ux_nn hGC_nn
      _ = GC lam_c := mul_one _
  have hF_tsum := integrableOn_tsum_of_fin_sum_le measurableSet_Ioi hF_meas hF_nn hGC_int hF_le
  have hcongr_outer : ∀ lam_c ∈ Ioi (0 : ℝ),
      (∑' y, C_fn y lam_c) * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, B_fn x lam_b =
        ∑' p : Xb × Xc, F p lam_c := by
    intro lam_c (hlam_c : 0 < lam_c)
    have hF_prod : ∀ x : Xb, Summable fun y : Xc ↦ F (x, y) lam_c := fun x ↦
      (hF_tsum.1 lam_c hlam_c).comp_injective (fun _ _ h ↦ (Prod.ext_iff.1 h).2)
    rw [(hF_tsum.1 lam_c hlam_c).tsum_prod' hF_prod]
    have hinner_prod : ∀ x : Xb,
        (∑' y : Xc, F (x, y) lam_c) =
          (∑' y : Xc, C_fn y lam_c) * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn x lam_b := by
      intro x
      have hF_xy : ∀ y : Xc, F (x, y) lam_c =
          C_fn y lam_c * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn x lam_b := fun y ↦
        hF_eq (x, y) lam_c hlam_c
      simp_rw [hF_xy, tsum_mul_right]
    simp_rw [hinner_prod, tsum_mul_left, hinner_eq lam_c hlam_c]
  have hcongr_term : ∀ p : Xb × Xc,
      ∫ lam_c in Ioi (0 : ℝ), F p lam_c =
        ∫ lam_c in Ioi (0 : ℝ),
          C_fn p.2 lam_c * ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), B_fn p.1 lam_b :=
    fun p ↦ setIntegral_congr_fun measurableSet_Ioi fun lam_c hlam_c ↦ hF_eq p lam_c hlam_c
  refine ⟨IntegrableOn.congr_fun hF_tsum.2.2.1 (fun lam_c hlam_c ↦ (hcongr_outer lam_c hlam_c).symm)
    measurableSet_Ioi, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hcongr_outer, hF_tsum.2.2.2.2]
    exact tsum_congr hcongr_term
  · exact hF_tsum.2.2.2.1.congr hcongr_term

private def sopmPartitionTerm (μ_a μ_b_tot μ_c_tot k_b k_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ)
    (g : multinomialPartitionSet μ_a μ_b_tot k_b)
    (h : multinomialPartitionSet μ_a μ_c_tot k_c) : ℝ :=
  let wb := multinomialTupleWeight μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab g.1
  let wc := multinomialTupleWeight μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac h.1
  let J_5 := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa +
    kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab +
    multinomialRateSum (kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa)
      (kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab) g.1
  let J_10 := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa +
    kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac +
    multinomialRateSum (kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa)
      (kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac) h.1
  let part1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_b_tot + e_4),
    let J_1 := wb *
      receiverBranch1Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab s_2 e_4 e_10
    let J_3 := μ_a + multinomialPowerSum g.1 + s_2 + e_10 - 1
    (∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
      sopmTermPair J_1
        (wc * receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac
          s_4 e_6 e_15)
        J_3 (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1) J_5 J_10 ξ_s) +
    (∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
      sopmTermPair J_1
        (wc * receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac
          s_5 e_7 e_16)
        J_3 (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1) J_5 J_10 ξ_s)
  let part2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_a + s_3),
    let J_2 := wb *
      receiverBranch2Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab s_3 e_5 e_11
    let J_4 := μ_b_tot + multinomialPowerSum g.1 + e_5 + e_11 - 1
    (∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
      sopmTermPair J_2
        (wc * receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac
          s_4 e_6 e_15)
        J_4 (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1) J_5 J_10 ξ_s) +
    (∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
      sopmTermPair J_2
        (wc * receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac
          s_5 e_7 e_16)
        J_4 (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1) J_5 J_10 ξ_s)
  part1 + part2

private lemma sopmPairPartition_eq {μ_a μ_b_tot μ_c_tot k_b k_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ}
    (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b_tot) (hμ_c : 1 ≤ μ_c_tot)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac)
    (hξ : 0 ≤ ξ_s) :
    Summable (fun g : multinomialPartitionSet μ_a μ_b_tot k_b ↦
      ∑' h : multinomialPartitionSet μ_a μ_c_tot k_c,
        sopmPartitionTerm μ_a μ_b_tot μ_c_tot k_b k_c
          κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s g h) ∧
    (∫ lam_c in Ioi (0 : ℝ),
        dualHopPartitionSeries μ_a μ_c_tot k_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            dualHopPartitionSeries μ_a μ_b_tot k_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b =
      ∑' g : multinomialPartitionSet μ_a μ_b_tot k_b,
        ∑' h : multinomialPartitionSet μ_a μ_c_tot k_c,
          sopmPartitionTerm μ_a μ_b_tot μ_c_tot k_b k_c
            κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s g h) := by
  let Xb := multinomialPartitionSet μ_a μ_b_tot k_b × ℕ × ℕ
  let Xc := multinomialPartitionSet μ_a μ_c_tot k_c × ℕ × ℕ
  have : Countable Xb :=
    inferInstanceAs (Countable (multinomialPartitionSet μ_a μ_b_tot k_b × ℕ × ℕ))
  have : Countable Xc :=
    inferInstanceAs (Countable (multinomialPartitionSet μ_a μ_c_tot k_c × ℕ × ℕ))
  let b1 : Xb → ℝ → ℝ := fun x lam ↦
    dualHopBranch1Term μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab k_b x.1 x.2.1 x.2.2 lam
  let b2 : Xb → ℝ → ℝ := fun x lam ↦
    dualHopBranch2Term μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab k_b x.1 x.2.1 x.2.2 lam
  let c1 : Xc → ℝ → ℝ := fun y lam ↦
    dualHopBranch1Term μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac k_c y.1 y.2.1 y.2.2 lam
  let c2 : Xc → ℝ → ℝ := fun y lam ↦
    dualHopBranch2Term μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac k_c y.1 y.2.1 y.2.2 lam
  have ha_int := integrableOn_and_integral_kappaMuShadowedPDF hκ_a (Nat.cast_pos.2 hμ_a) hm_a
    hsnr_sa
  have hb_int := integrableOn_and_integral_kappaMuShadowedPDF hκ_b (Nat.cast_pos.2 hμ_b) hm_b
    hsnr_ab
  have hc_int := integrableOn_and_integral_kappaMuShadowedPDF hκ_c (Nat.cast_pos.2 hμ_c) hm_c
    hsnr_ac
  have h11 := sopm_hbranch_eval hξ
    (fun x : Xb ↦ measurable_dualHopBranch1Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2)
    (fun y : Xc ↦ measurable_dualHopBranch1Term _ _ _ _ _ _ _ _ _ y.1 y.2.1 y.2.2)
    (fun x _ hlam ↦ dualHopBranch1Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab hlam.le
      k_b x.1 x.2.1 x.2.2)
    (fun y _ hlam ↦ dualHopBranch1Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac hlam.le
      k_c y.1 y.2.1 y.2.2)
    ha_int.1 ha_int.2 ha_int.1
    (fun u _ hlam ↦ branch1_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab hlam k_b u)
    (fun v _ hlam ↦ branch1_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac hlam k_c v)
  have h12 := sopm_hbranch_eval hξ
    (fun x : Xb ↦ measurable_dualHopBranch1Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2)
    (fun y : Xc ↦ measurable_dualHopBranch2Term _ _ _ _ _ _ _ _ _ y.1 y.2.1 y.2.2)
    (fun x _ hlam ↦ dualHopBranch1Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab hlam.le
      k_b x.1 x.2.1 x.2.2)
    (fun y _ hlam ↦ dualHopBranch2Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac hlam.le
      k_c y.1 y.2.1 y.2.2)
    ha_int.1 ha_int.2 hc_int.1
    (fun u _ hlam ↦ branch1_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab hlam k_b u)
    (fun v _ hlam ↦ branch2_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac hlam k_c v)
  have h21 := sopm_hbranch_eval hξ
    (fun x : Xb ↦ measurable_dualHopBranch2Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2)
    (fun y : Xc ↦ measurable_dualHopBranch1Term _ _ _ _ _ _ _ _ _ y.1 y.2.1 y.2.2)
    (fun x _ hlam ↦ dualHopBranch2Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab hlam.le
      k_b x.1 x.2.1 x.2.2)
    (fun y _ hlam ↦ dualHopBranch1Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac hlam.le
      k_c y.1 y.2.1 y.2.2)
    hb_int.1 hb_int.2 ha_int.1
    (fun u _ hlam ↦ branch2_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab hlam k_b u)
    (fun v _ hlam ↦ branch1_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac hlam k_c v)
  have h22 := sopm_hbranch_eval hξ
    (fun x : Xb ↦ measurable_dualHopBranch2Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2)
    (fun y : Xc ↦ measurable_dualHopBranch2Term _ _ _ _ _ _ _ _ _ y.1 y.2.1 y.2.2)
    (fun x _ hlam ↦ dualHopBranch2Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab hlam.le
      k_b x.1 x.2.1 x.2.2)
    (fun y _ hlam ↦ dualHopBranch2Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac hlam.le
      k_c y.1 y.2.1 y.2.2)
    hb_int.1 hb_int.2 hc_int.1
    (fun u _ hlam ↦ branch2_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab hlam k_b u)
    (fun v _ hlam ↦ branch2_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac hlam k_c v)
  have houter_split :
      ∫ lam_c in Ioi (0 : ℝ),
        dualHopPartitionSeries μ_a μ_c_tot k_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            dualHopPartitionSeries μ_a μ_b_tot k_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b =
      (∫ lam_c in Ioi (0 : ℝ), (∑' y, c1 y lam_c) *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b) +
        (∫ lam_c in Ioi (0 : ℝ), (∑' y, c2 y lam_c) *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b) +
        ((∫ lam_c in Ioi (0 : ℝ), (∑' y, c1 y lam_c) *
            ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b) +
          (∫ lam_c in Ioi (0 : ℝ), (∑' y, c2 y lam_c) *
            ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b)) := by
    have hcongr : ∀ lam_c ∈ Ioi (0 : ℝ),
        dualHopPartitionSeries μ_a μ_c_tot k_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
            (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
              dualHopPartitionSeries μ_a μ_b_tot k_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b) =
          ((∑' y, c1 y lam_c) * (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b) +
            (∑' y, c2 y lam_c) *
              (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b)) +
          ((∑' y, c1 y lam_c) * (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b) +
            (∑' y, c2 y lam_c) *
              (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b)) := by
      intro lam_c (hlam_c : 0 < lam_c)
      have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
        rw [sopmThreshold_apply]
        have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
        nlinarith
      have hsub : Ioi (sopmThreshold ξ_s lam_c) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hth_nn
      have hb1_int : IntegrableOn (fun lam_b ↦ ∑' x, b1 x lam_b) (Ioi (sopmThreshold ξ_s lam_c)) :=
        (integrableOn_tsum_of_fin_sum_le (s := Ioi (sopmThreshold ξ_s lam_c)) measurableSet_Ioi
          (fun x : Xb ↦
            measurable_dualHopBranch1Term μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab k_b
              x.1 x.2.1 x.2.2)
          (fun x _ hlam ↦ dualHopBranch1Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab
            (hsub hlam).le k_b x.1 x.2.1 x.2.2)
          (ha_int.1.mono_set hsub)
          (fun u _ hlam ↦ branch1_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab
            (hsub hlam) k_b u)).2.2.1
      have hb2_int : IntegrableOn (fun lam_b ↦ ∑' x, b2 x lam_b) (Ioi (sopmThreshold ξ_s lam_c)) :=
        (integrableOn_tsum_of_fin_sum_le (s := Ioi (sopmThreshold ξ_s lam_c)) measurableSet_Ioi
          (fun x : Xb ↦
            measurable_dualHopBranch2Term μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab k_b
              x.1 x.2.1 x.2.2)
          (fun x _ hlam ↦ dualHopBranch2Term_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab
            (hsub hlam).le k_b x.1 x.2.1 x.2.2)
          (hb_int.1.mono_set hsub)
          (fun u _ hlam ↦ branch2_fin_sum_le hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab
            (hsub hlam) k_b u)).2.2.1
      have hadd_b :
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ((∑' x, b1 x lam_b) + (∑' x, b2 x lam_b)) =
            (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b) +
            (∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b) :=
        integral_add hb1_int hb2_int
      simp_rw [dualHopPartitionSeries_apply]
      dsimp only [b1, b2, c1, c2] at hadd_b ⊢
      rw [hadd_b]
      ring
    have h11' : IntegrableOn (fun lam_c ↦ (∑' y, c1 y lam_c) *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b) (Ioi 0) := h11.1
    have h12' : IntegrableOn (fun lam_c ↦ (∑' y, c2 y lam_c) *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b) (Ioi 0) := h12.1
    have h21' : IntegrableOn (fun lam_c ↦ (∑' y, c1 y lam_c) *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b) (Ioi 0) := h21.1
    have h22' : IntegrableOn (fun lam_c ↦ (∑' y, c2 y lam_c) *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b) (Ioi 0) := h22.1
    have hadd1 := integral_add h11' h12'
    have hadd2 := integral_add h21' h22'
    have hadd12 := integral_add (h11'.add h12') (h21'.add h22')
    have hgoal := hadd12.trans (congrArg₂ (· + ·) hadd1 hadd2)
    have hcongr' :
        ∫ lam_c in Ioi (0 : ℝ),
            dualHopPartitionSeries μ_a μ_c_tot k_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
              ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
                dualHopPartitionSeries μ_a μ_b_tot k_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b =
          ∫ lam_c in Ioi (0 : ℝ),
            ((fun lam_c ↦ (∑' y, c1 y lam_c) *
                ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b) +
              (fun lam_c ↦ (∑' y, c2 y lam_c) *
                ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b1 x lam_b) +
              ((fun lam_c ↦ (∑' y, c1 y lam_c) *
                  ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b) +
                (fun lam_c ↦ (∑' y, c2 y lam_c) *
                  ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), ∑' x, b2 x lam_b))) lam_c :=
      setIntegral_congr_fun measurableSet_Ioi fun lam_c hlam_c ↦ by
        simpa only [Pi.add_apply] using hcongr lam_c hlam_c
    exact hcongr'.trans hgoal
  have hrA : 0 < kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa :=
    kappaMuRate_pos (Nat.cast_pos.2 hμ_a) hsnr_sa hκ_a
  have hrB : 0 < kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab :=
    kappaMuRate_pos (Nat.cast_pos.2 hμ_b) hsnr_ab hκ_b
  have hrC : 0 < kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac :=
    kappaMuRate_pos (Nat.cast_pos.2 hμ_c) hsnr_ac hκ_c
  have hJ5_pos : ∀ g : multinomialPartitionSet μ_a μ_b_tot k_b,
      0 < kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa + kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab +
        multinomialRateSum (kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa)
          (kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab) g.1 := fun g ↦ by
    have : 0 ≤ multinomialRateSum (kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa)
        (kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab) g.1 := by
      rw [multinomialRateSum_apply]
      exact Finsupp.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have hJ10_pos : ∀ h : multinomialPartitionSet μ_a μ_c_tot k_c,
      0 < kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa + kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac +
        multinomialRateSum (kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa)
          (kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac) h.1 := fun h ↦ by
    have : 0 ≤ multinomialRateSum (kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa)
        (kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac) h.1 := by
      rw [multinomialRateSum_apply]
      exact Finsupp.sum_nonneg fun _ _ ↦ by positivity
    positivity
  let T11 : multinomialPartitionSet μ_a μ_b_tot k_b →
      multinomialPartitionSet μ_a μ_c_tot k_c → ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun g h s_2 e_4 s_4 e_6 ↦
      ∫ lam_c in Ioi (0 : ℝ), c1 (h, s_4, e_6) lam_c *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), b1 (g, s_2, e_4) lam_b
  let T12 : multinomialPartitionSet μ_a μ_b_tot k_b →
      multinomialPartitionSet μ_a μ_c_tot k_c → ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun g h s_2 e_4 s_5 e_7 ↦
      ∫ lam_c in Ioi (0 : ℝ), c2 (h, s_5, e_7) lam_c *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), b1 (g, s_2, e_4) lam_b
  let T21 : multinomialPartitionSet μ_a μ_b_tot k_b →
      multinomialPartitionSet μ_a μ_c_tot k_c → ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun g h s_3 e_5 s_4 e_6 ↦
      ∫ lam_c in Ioi (0 : ℝ), c1 (h, s_4, e_6) lam_c *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), b2 (g, s_3, e_5) lam_b
  let T22 : multinomialPartitionSet μ_a μ_b_tot k_b →
      multinomialPartitionSet μ_a μ_c_tot k_c → ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun g h s_3 e_5 s_5 e_7 ↦
      ∫ lam_c in Ioi (0 : ℝ), c2 (h, s_5, e_7) lam_c *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c), b2 (g, s_3, e_5) lam_b
  have sn11 := summable_nested_6 T11 h11.2.2
  have sn12 := summable_nested_6 T12 h12.2.2
  have sn21 := summable_nested_6 T21 h21.2.2
  have sn22 := summable_nested_6 T22 h22.2.2
  have hs_11 := sn11.2.2.2.1
  have hs_12 := sn12.2.2.2.1
  have hs_21 := sn21.2.2.2.1
  have hs_22 := sn22.2.2.2.1
  have hterm_g : ∀ g : multinomialPartitionSet μ_a μ_b_tot k_b,
      ((∑' h : multinomialPartitionSet μ_a μ_c_tot k_c,
          ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑' s_4 : ℕ, ∑' e_6 : ℕ, T11 g h s_2 e_4 s_4 e_6) +
        (∑' h : multinomialPartitionSet μ_a μ_c_tot k_c,
          ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑' s_5 : ℕ, ∑' e_7 : ℕ, T12 g h s_2 e_4 s_5 e_7)) +
      ((∑' h : multinomialPartitionSet μ_a μ_c_tot k_c,
          ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑' s_4 : ℕ, ∑' e_6 : ℕ, T21 g h s_3 e_5 s_4 e_6) +
        (∑' h : multinomialPartitionSet μ_a μ_c_tot k_c,
          ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑' s_5 : ℕ, ∑' e_7 : ℕ, T22 g h s_3 e_5 s_5 e_7)) =
      ∑' h : multinomialPartitionSet μ_a μ_c_tot k_c,
        sopmPartitionTerm μ_a μ_b_tot μ_c_tot k_b k_c
          κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s g h := by
    intro g
    have hwb : 0 ≤ multinomialTupleWeight μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab g.1 :=
      multinomialTupleWeight_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab g.1
    have hg11 := sn11.2.2.1 g
    have hg12 := sn12.2.2.1 g
    have hg21 := sn21.2.2.1 g
    have hg22 := sn22.2.2.1 g
    rw [← (hg11.tsum_add hg12), ← (hg21.tsum_add hg22),
      ← ((hg11.add hg12).tsum_add (hg21.add hg22))]
    refine tsum_congr fun h ↦ ?_
    have hwc : 0 ≤ multinomialTupleWeight μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac h.1 :=
      multinomialTupleWeight_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac h.1
    rw [sopmPartitionTerm]
    dsimp only
    congr 1
    · exact sopm_part_tsum_eq
        (fun s_2 e_4 e_10 _ ↦ mul_nonneg hwb
          (receiverBranch1Coeff_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab s_2 e_4 e_10))
        (fun s_4 e_6 e_15 _ ↦ mul_nonneg hwc
          (receiverBranch1Coeff_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac s_4 e_6 e_15))
        (fun s_5 e_7 e_16 _ ↦ mul_nonneg hwc
          (receiverBranch2Coeff_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac s_5 e_7 e_16))
        (hJ5_pos g) (hJ10_pos h) hξ
        (fun s_2 e_4 s_4 e_6 ↦ by
          dsimp only [T11, b1, c1]
          simp_rw [dualHopBranch1Term_apply]
          exact sopmFinSumPair_integral_eq _ _ (hJ5_pos g) (hJ10_pos h) hξ)
        (fun s_2 e_4 s_5 e_7 ↦ by
          dsimp only [T12, b1, c2]
          simp_rw [dualHopBranch1Term_apply, dualHopBranch2Term_apply]
          exact sopmFinSumPair_integral_eq _ _ (hJ5_pos g) (hJ10_pos h) hξ)
        (sn11.2.1 g h) (sn12.2.1 g h) (sn11.1 g h) (sn12.1 g h)
    · exact sopm_part_tsum_eq
        (fun s_3 e_5 e_11 _ ↦ mul_nonneg hwb
          (receiverBranch2Coeff_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_b hκ_b hm_b hsnr_ab s_3 e_5 e_11))
        (fun s_4 e_6 e_15 _ ↦ mul_nonneg hwc
          (receiverBranch1Coeff_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac s_4 e_6 e_15))
        (fun s_5 e_7 e_16 _ ↦ mul_nonneg hwc
          (receiverBranch2Coeff_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_c hκ_c hm_c hsnr_ac s_5 e_7 e_16))
        (hJ5_pos g) (hJ10_pos h) hξ
        (fun s_3 e_5 s_4 e_6 ↦ by
          dsimp only [T21, b2, c1]
          simp_rw [dualHopBranch1Term_apply, dualHopBranch2Term_apply]
          exact sopmFinSumPair_integral_eq _ _ (hJ5_pos g) (hJ10_pos h) hξ)
        (fun s_3 e_5 s_5 e_7 ↦ by
          dsimp only [T22, b2, c2]
          simp_rw [dualHopBranch2Term_apply]
          exact sopmFinSumPair_integral_eq _ _ (hJ5_pos g) (hJ10_pos h) hξ)
        (sn21.2.1 g h) (sn22.2.1 g h) (sn21.1 g h) (sn22.1 g h)
  refine ⟨((hs_11.add hs_12).add (hs_21.add hs_22)).congr hterm_g, ?_⟩
  rw [houter_split, h11.2.1, h12.2.1, h21.2.1, h22.2.1,
    sn11.2.2.2.2, sn12.2.2.2.2, sn21.2.2.2.2, sn22.2.2.2.2,
    ← (hs_11.tsum_add hs_12), ← (hs_21.tsum_add hs_22),
    ← ((hs_11.add hs_12).tsum_add (hs_21.add hs_22))]
  exact tsum_congr hterm_g

/-- Closed-form series evaluation of the secure outage probability for multicasting (Eqs. (42)–(44),
valid for all `P, Q, W : ℕ`, generalizing `1 ≤ P, Q, W`). -/
theorem sopmSeriesIntegral_eq_sopmClosedForm {P Q W G_Q G_W μ_a μ_b μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ}
    (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W) (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac)
    (hξ : 0 ≤ ξ_s) :
    sopmSeriesIntegral P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s =
      sopmClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s := by
  have hμ_btot : 1 ≤ G_Q * μ_b := Nat.mul_pos hGQ hμ_b
  have hμ_ctot : 1 ≤ G_W * μ_c := Nat.mul_pos hGW hμ_c
  have hm_btot : 0 < (G_Q : ℝ) * m_b := mul_pos (Nat.cast_pos.2 hGQ) hm_b
  have hm_ctot : 0 < (G_W : ℝ) * m_c := mul_pos (Nat.cast_pos.2 hGW) hm_c
  have ha_int := integrableOn_and_integral_kappaMuShadowedPDF hκ_a (Nat.cast_pos.2 hμ_a) hm_a
    hsnr_sa
  have hb_int := integrableOn_and_integral_kappaMuShadowedPDF hκ_b (Nat.cast_pos.2 hμ_btot) hm_btot
    hsnr_ab
  have hc_int := integrableOn_and_integral_kappaMuShadowedPDF hκ_c (Nat.cast_pos.2 hμ_ctot) hm_ctot
    hsnr_ac
  have hint_dh : ∀ (k_b k_c : ℕ), IntegrableOn (fun lam_c : ℝ ↦
      dualHopPartitionSeries μ_a (G_W * μ_c) k_c κ_a m_a avgSnr_sa
        κ_c ((G_W : ℝ) * m_c) avgSnr_ac lam_c *
        ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
          dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
            κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b) (Ioi 0) := by
    intro k_b k_c
    have hmeas_b : Measurable (dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
        κ_b ((G_Q : ℝ) * m_b) avgSnr_ab) := by
      have heq : dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
          κ_b ((G_Q : ℝ) * m_b) avgSnr_ab = fun lam ↦
          (∑' x : multinomialPartitionSet μ_a (G_Q * μ_b) k_b × ℕ × ℕ,
            dualHopBranch1Term μ_a (G_Q * μ_b) κ_a m_a avgSnr_sa κ_b ((G_Q : ℝ) * m_b) avgSnr_ab
              k_b x.1 x.2.1 x.2.2 lam) +
          (∑' x : multinomialPartitionSet μ_a (G_Q * μ_b) k_b × ℕ × ℕ,
            dualHopBranch2Term μ_a (G_Q * μ_b) κ_a m_a avgSnr_sa κ_b ((G_Q : ℝ) * m_b) avgSnr_ab
              k_b x.1 x.2.1 x.2.2 lam) :=
        funext fun lam ↦ dualHopPartitionSeries_apply _ _ _ _ _ _ _ _ _ lam
      rw [heq]
      exact (Measurable.tsum fun x : multinomialPartitionSet μ_a (G_Q * μ_b) k_b × ℕ × ℕ ↦
          measurable_dualHopBranch1Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2).add
        (Measurable.tsum fun x : multinomialPartitionSet μ_a (G_Q * μ_b) k_b × ℕ × ℕ ↦
          measurable_dualHopBranch2Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2)
    have hmeas_c : Measurable (dualHopPartitionSeries μ_a (G_W * μ_c) k_c κ_a m_a avgSnr_sa
        κ_c ((G_W : ℝ) * m_c) avgSnr_ac) := by
      have heq : dualHopPartitionSeries μ_a (G_W * μ_c) k_c κ_a m_a avgSnr_sa
          κ_c ((G_W : ℝ) * m_c) avgSnr_ac = fun lam ↦
          (∑' x : multinomialPartitionSet μ_a (G_W * μ_c) k_c × ℕ × ℕ,
            dualHopBranch1Term μ_a (G_W * μ_c) κ_a m_a avgSnr_sa κ_c ((G_W : ℝ) * m_c) avgSnr_ac
              k_c x.1 x.2.1 x.2.2 lam) +
          (∑' x : multinomialPartitionSet μ_a (G_W * μ_c) k_c × ℕ × ℕ,
            dualHopBranch2Term μ_a (G_W * μ_c) κ_a m_a avgSnr_sa κ_c ((G_W : ℝ) * m_c) avgSnr_ac
              k_c x.1 x.2.1 x.2.2 lam) :=
        funext fun lam ↦ dualHopPartitionSeries_apply _ _ _ _ _ _ _ _ _ lam
      rw [heq]
      exact (Measurable.tsum fun x : multinomialPartitionSet μ_a (G_W * μ_c) k_c × ℕ × ℕ ↦
          measurable_dualHopBranch1Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2).add
        (Measurable.tsum fun x : multinomialPartitionSet μ_a (G_W * μ_c) k_c × ℕ × ℕ ↦
          measurable_dualHopBranch2Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2)
    have hint_b0 : IntegrableOn (dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
        κ_b ((G_Q : ℝ) * m_b) avgSnr_ab) (Ioi 0) := by
      refine (ha_int.1.add hb_int.1).mono' hmeas_b.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      rw [Real.norm_of_nonneg (dualHopPartitionSeries_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b
        hm_btot hsnr_ab hlam.le k_b)]
      exact dualHopPartitionSeries_le hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot hsnr_ab hlam k_b
    let tail_b : ℝ → ℝ := fun t ↦ ∫ lam_b in Ioi t, (Ioi (0 : ℝ)).indicator
      (dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
        κ_b ((G_Q : ℝ) * m_b) avgSnr_ab) lam_b
    have htail_m : Measurable fun lam_c : ℝ ↦ tail_b (sopmThreshold ξ_s lam_c) := by
      have hint_pos := (integrable_indicator_iff measurableSet_Ioi).2 hint_b0
      have hnn_pos : ∀ lam_b : ℝ, 0 ≤ (Ioi (0 : ℝ)).indicator
          (dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
            κ_b ((G_Q : ℝ) * m_b) avgSnr_ab) lam_b :=
        Set.indicator_nonneg fun lam_b (hlam_b : 0 < lam_b) ↦
          dualHopPartitionSeries_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot hsnr_ab
            hlam_b.le k_b
      have hanti : Antitone tail_b := fun t₁ t₂ ht12 ↦
        setIntegral_mono_set hint_pos.integrableOn (ae_of_all _ hnn_pos)
          (Ioi_subset_Ioi ht12).eventuallySubset
      have hth_eq : sopmThreshold ξ_s = fun lam_c : ℝ ↦ (2 : ℝ) ^ ξ_s * (1 + lam_c) - 1 :=
        funext fun lam_c ↦ sopmThreshold_apply ξ_s lam_c
      refine hanti.measurable.comp ?_
      rw [hth_eq]; fun_prop
    have hae_eq : (fun lam_c : ℝ ↦
        dualHopPartitionSeries μ_a (G_W * μ_c) k_c κ_a m_a avgSnr_sa
          κ_c ((G_W : ℝ) * m_c) avgSnr_ac lam_c * tail_b (sopmThreshold ξ_s lam_c))
        =ᵐ[volume.restrict (Ioi 0)]
        fun lam_c : ℝ ↦
          dualHopPartitionSeries μ_a (G_W * μ_c) k_c κ_a m_a avgSnr_sa
            κ_c ((G_W : ℝ) * m_c) avgSnr_ac lam_c *
            ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
              dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
                κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam_c (hlam_c : 0 < lam_c)
      have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
        rw [sopmThreshold_apply]
        have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
        nlinarith
      have hsub : Ioi (sopmThreshold ξ_s lam_c) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hth_nn
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun lam_b hlam_b ↦ ?_
      exact Set.indicator_of_mem (hsub hlam_b) _
    refine ((ha_int.1.add hc_int.1).const_mul 2).mono'
      ((hmeas_c.mul htail_m).aestronglyMeasurable.congr hae_eq) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam_c (hlam_c : 0 < lam_c)
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
      rw [sopmThreshold_apply]
      have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
      nlinarith
    have hsub : Ioi (sopmThreshold ξ_s lam_c) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hth_nn
    have hc_nn := dualHopPartitionSeries_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_ctot hκ_c hm_ctot hsnr_ac
      hlam_c.le k_c
    have hc_le := dualHopPartitionSeries_le hμ_a hκ_a hm_a hsnr_sa hμ_ctot hκ_c hm_ctot hsnr_ac
      hlam_c k_c
    have hb_int_nn : 0 ≤ ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
        dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
          κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b :=
      setIntegral_nonneg measurableSet_Ioi fun lam_b hlam_b ↦
        dualHopPartitionSeries_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot hsnr_ab
          (hsub hlam_b).le k_b
    have hb_int_le : ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
        dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
          κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b ≤ 2 := by
      have h1 : ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
          dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
            κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b ≤
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            (kappaMuShadowedPDF κ_a (μ_a : ℝ) m_a avgSnr_sa lam_b +
              kappaMuShadowedPDF κ_b ((G_Q * μ_b : ℕ) : ℝ) ((G_Q : ℝ) * m_b) avgSnr_ab lam_b) :=
        setIntegral_mono_on (hint_b0.mono_set hsub) ((ha_int.1.add hb_int.1).mono_set hsub)
          measurableSet_Ioi fun lam_b hlam_b ↦
            dualHopPartitionSeries_le hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot hsnr_ab
              (hsub hlam_b) k_b
      have h2 : ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
          (kappaMuShadowedPDF κ_a (μ_a : ℝ) m_a avgSnr_sa lam_b +
            kappaMuShadowedPDF κ_b ((G_Q * μ_b : ℕ) : ℝ) ((G_Q : ℝ) * m_b) avgSnr_ab lam_b) ≤
          ∫ lam_b in Ioi (0 : ℝ),
            (kappaMuShadowedPDF κ_a (μ_a : ℝ) m_a avgSnr_sa lam_b +
              kappaMuShadowedPDF κ_b ((G_Q * μ_b : ℕ) : ℝ) ((G_Q : ℝ) * m_b) avgSnr_ab lam_b) :=
        setIntegral_mono_set (ha_int.1.add hb_int.1)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
              have hμb_pos : (0 : ℝ) < ((G_Q * μ_b : ℕ) : ℝ) := Nat.cast_pos.2 hμ_btot
              exact add_nonneg
                (kappaMuShadowedPDF_nonneg (Nat.cast_pos.2 hμ_a) hm_a hsnr_sa hκ_a lam)
                (kappaMuShadowedPDF_nonneg hμb_pos hm_btot hsnr_ab hκ_b lam))
          hsub.eventuallySubset
      have h3 : ∫ lam_b in Ioi (0 : ℝ),
          (kappaMuShadowedPDF κ_a (μ_a : ℝ) m_a avgSnr_sa lam_b +
            kappaMuShadowedPDF κ_b ((G_Q * μ_b : ℕ) : ℝ)
              ((G_Q : ℝ) * m_b) avgSnr_ab lam_b) = 2 := by
        rw [integral_add ha_int.1 hb_int.1, ha_int.2, hb_int.2]; norm_num
      linarith
    have hμc_pos : (0 : ℝ) < ((G_W * μ_c : ℕ) : ℝ) := Nat.cast_pos.2 hμ_ctot
    have hsum_c_nn : 0 ≤ kappaMuShadowedPDF κ_a (μ_a : ℝ) m_a avgSnr_sa lam_c +
        kappaMuShadowedPDF κ_c ((G_W * μ_c : ℕ) : ℝ) ((G_W : ℝ) * m_c) avgSnr_ac lam_c :=
      add_nonneg (kappaMuShadowedPDF_nonneg (Nat.cast_pos.2 hμ_a) hm_a hsnr_sa hκ_a lam_c)
        (kappaMuShadowedPDF_nonneg hμc_pos hm_ctot hsnr_ac hκ_c lam_c)
    rw [Real.norm_of_nonneg (mul_nonneg hc_nn hb_int_nn)]
    calc dualHopPartitionSeries μ_a (G_W * μ_c) k_c κ_a m_a avgSnr_sa
          κ_c ((G_W : ℝ) * m_c) avgSnr_ac lam_c *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
              κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b
      _ ≤ (kappaMuShadowedPDF κ_a (μ_a : ℝ) m_a avgSnr_sa lam_c +
            kappaMuShadowedPDF κ_c ((G_W * μ_c : ℕ) : ℝ) ((G_W : ℝ) * m_c) avgSnr_ac lam_c) * 2 :=
        mul_le_mul hc_le hb_int_le hb_int_nn hsum_c_nn
      _ = 2 * (kappaMuShadowedPDF κ_a (μ_a : ℝ) m_a avgSnr_sa lam_c +
            kappaMuShadowedPDF κ_c ((G_W * μ_c : ℕ) : ℝ) ((G_W : ℝ) * m_c) avgSnr_ac lam_c) := by
        ring
  have hcongr_outer : ∀ lam_c ∈ Ioi (0 : ℝ),
      maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam_c *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam_b =
        ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
          ∑ e_14 ∈ Finset.range (P * W),
            (((P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9) *
              ((P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14)) *
              (dualHopPartitionSeries μ_a (G_W * μ_c) e_14 κ_a m_a avgSnr_sa
                  κ_c ((G_W : ℝ) * m_c) avgSnr_ac lam_c *
                ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
                  dualHopPartitionSeries μ_a (G_Q * μ_b) e_9 κ_a m_a avgSnr_sa
                    κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam_b) := by
    intro lam_c (hlam_c : 0 < lam_c)
    have hth_nn : 0 ≤ sopmThreshold ξ_s lam_c := by
      rw [sopmThreshold_apply]
      have hq : 1 ≤ (2 : ℝ) ^ ξ_s := Real.one_le_rpow (by norm_num) hξ
      nlinarith
    have hsub : Ioi (sopmThreshold ξ_s lam_c) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hth_nn
    have hint_dh_b : ∀ k_b : ℕ, IntegrableOn (dualHopPartitionSeries μ_a (G_Q * μ_b) k_b
        κ_a m_a avgSnr_sa κ_b ((G_Q : ℝ) * m_b) avgSnr_ab) (Ioi (sopmThreshold ξ_s lam_c)) := by
      intro k_b
      have hmeas_b : Measurable (dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
          κ_b ((G_Q : ℝ) * m_b) avgSnr_ab) := by
        have heq : dualHopPartitionSeries μ_a (G_Q * μ_b) k_b κ_a m_a avgSnr_sa
            κ_b ((G_Q : ℝ) * m_b) avgSnr_ab = fun lam ↦
            (∑' x : multinomialPartitionSet μ_a (G_Q * μ_b) k_b × ℕ × ℕ,
              dualHopBranch1Term μ_a (G_Q * μ_b) κ_a m_a avgSnr_sa κ_b ((G_Q : ℝ) * m_b) avgSnr_ab
                k_b x.1 x.2.1 x.2.2 lam) +
            (∑' x : multinomialPartitionSet μ_a (G_Q * μ_b) k_b × ℕ × ℕ,
              dualHopBranch2Term μ_a (G_Q * μ_b) κ_a m_a avgSnr_sa κ_b ((G_Q : ℝ) * m_b) avgSnr_ab
                k_b x.1 x.2.1 x.2.2 lam) :=
          funext fun lam ↦ dualHopPartitionSeries_apply _ _ _ _ _ _ _ _ _ lam
        rw [heq]
        exact (Measurable.tsum fun x : multinomialPartitionSet μ_a (G_Q * μ_b) k_b × ℕ × ℕ ↦
            measurable_dualHopBranch1Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2).add
          (Measurable.tsum fun x : multinomialPartitionSet μ_a (G_Q * μ_b) k_b × ℕ × ℕ ↦
            measurable_dualHopBranch2Term _ _ _ _ _ _ _ _ _ x.1 x.2.1 x.2.2)
      refine ((ha_int.1.add hb_int.1).mono_set hsub).mono' hmeas_b.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      rw [Real.norm_of_nonneg (dualHopPartitionSeries_nonneg hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b
        hm_btot hsnr_ab (hsub hlam).le k_b)]
      exact dualHopPartitionSeries_le hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot hsnr_ab
        (hsub hlam) k_b
    rw [maxEavesdropperPDFSeries_eq_sum hGW hμ_a hμ_c hκ_a hκ_c hm_a hm_c hsnr_sa hsnr_ac hlam_c,
      setIntegral_congr_fun measurableSet_Ioi fun lam_b hlam_b ↦
        minReceiverPDFSeries_eq_sum hGQ hμ_a hμ_b hκ_a hκ_b hm_a hm_b hsnr_sa hsnr_ab
          (hsub hlam_b),
      integral_finsetSum _ fun e_8 _ ↦ integrable_finsetSum _ fun e_9 _ ↦
        (hint_dh_b e_9).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_8 _ ↦ ?_
    rw [integral_finsetSum _ fun e_9 _ ↦ (hint_dh_b e_9).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_9 _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e_14 _ ↦ ?_
    rw [integral_const_mul]
    ring
  rw [sopmSeriesIntegral_apply, sopmClosedForm_apply, sopmClosedFormSigned_def,
    setIntegral_congr_fun measurableSet_Ioi hcongr_outer,
    integral_finsetSum (Finset.range Q) fun e_8 _ ↦
      integrable_finsetSum (Finset.range (P + P * e_8)) fun e_9 _ ↦
        integrable_finsetSum (Finset.range (P * W)) fun e_14 _ ↦ (hint_dh e_9 e_14).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun e_8 _ ↦ ?_
  rw [integral_finsetSum (Finset.range (P + P * e_8)) fun e_9 _ ↦
    integrable_finsetSum (Finset.range (P * W)) fun e_14 _ ↦ (hint_dh e_9 e_14).const_mul _]
  refine Finset.sum_congr rfl fun e_9 _ ↦ ?_
  have hpair := fun e_14 : ℕ ↦ sopmPairPartition_eq hμ_a hμ_btot hμ_ctot hκ_a hκ_b hκ_c hm_a
    hm_btot hm_ctot hsnr_sa hsnr_ab hsnr_ac hξ (k_b := e_9) (k_c := e_14)
  rw [integral_finsetSum (Finset.range (P * W)) fun e_14 _ ↦ (hint_dh e_9 e_14).const_mul _]
  simp_rw [integral_const_mul, fun e_14 ↦ (hpair e_14).2]
  rw [Finset.sum_congr rfl fun e_14 _ ↦ tsum_mul_left.symm,
    ← Summable.tsum_finsetSum (s := Finset.range (P * W))
      fun e_14 _ ↦ (hpair e_14).1.mul_left _]
  simp only [one_mul]
  refine tsum_congr fun g ↦ ?_
  refine Finset.sum_congr rfl fun e_14 _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun h ↦ ?_
  dsimp only [sopmPartitionTerm]
  rw [mul_add, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun s_2 ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun e_4 ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_10 _ ↦ ?_
    rw [mul_add, ← tsum_mul_left, ← tsum_mul_left]
    congr 1
    · refine tsum_congr fun s_4 ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e_6 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_15 _ ↦ ?_
      rw [sopmTermPair_mul_split]
      congr 1 <;> ring
    · refine tsum_congr fun s_5 ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e_7 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_16 _ ↦ ?_
      rw [sopmTermPair_mul_split]
      congr 1 <;> ring
  · refine tsum_congr fun s_3 ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun e_5 ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_11 _ ↦ ?_
    rw [mul_add, ← tsum_mul_left, ← tsum_mul_left]
    congr 1
    · refine tsum_congr fun s_4 ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e_6 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_15 _ ↦ ?_
      rw [sopmTermPair_mul_split]
      congr 1 <;> ring
    · refine tsum_congr fun s_5 ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e_7 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_16 _ ↦ ?_
      rw [sopmTermPair_mul_split]
      congr 1 <;> ring


/-- Closed-form series evaluation of PNSMC $\Pr(\mathcal{C}_{s,m} > 0) = 1 - P_{\mathrm{out}}(0)$
(Eq. (46)). -/
theorem pnsmcSeriesIntegral_eq_pnsmcClosedForm {P Q W G_Q G_W μ_a μ_b μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ}
    (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W) (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac) :
    1 - sopmSeriesIntegral P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac 0 =
      pnsmcClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac := by
  rw [pnsmcClosedForm_apply,
    sopmSeriesIntegral_eq_sopmClosedForm hGQ hGW hμ_a hμ_b hμ_c hκ_a hκ_b hκ_c hm_a hm_b hm_c
      hsnr_sa hsnr_ab hsnr_ac le_rfl]

/-- End-to-end closed-form series evaluation of the SOPM order-statistic double integral
`sopmIntegral` (Eqs. (42)–(44)). -/
theorem sopmIntegral_eq_sopmClosedForm {P Q W G_Q G_W μ_a μ_b μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W)
    (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac)
    (hξ : 0 ≤ ξ_s) :
    sopmIntegral P Q W G_Q G_W κ_a (μ_a : ℝ) m_a avgSnr_sa κ_b (μ_b : ℝ) m_b avgSnr_ab
        κ_c (μ_c : ℝ) m_c avgSnr_ac ξ_s =
      sopmClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s := by
  rw [sopmIntegral_eq_sopmSeriesIntegral hP hQ hW hGQ hGW hμ_a hμ_b hμ_c hκ_a hκ_b hκ_c
    hm_a hm_b hm_c hsnr_sa hsnr_ab hsnr_ac ξ_s,
    sopmSeriesIntegral_eq_sopmClosedForm hGQ hGW hμ_a hμ_b hμ_c hκ_a hκ_b hκ_c
      hm_a hm_b hm_c hsnr_sa hsnr_ab hsnr_ac hξ]

/-- End-to-end closed-form series evaluation of the PNSMC order-statistic double integral
`pnsmcIntegral` (Eqs. (45), (46)). -/
theorem pnsmcIntegral_eq_pnsmcClosedForm {P Q W G_Q G_W μ_a μ_b μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hGQ : 1 ≤ G_Q) (hGW : 1 ≤ G_W)
    (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hκ_c : 0 ≤ κ_c)
    (hm_a : 0 < m_a) (hm_b : 0 < m_b) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hsnr_ac : 0 < avgSnr_ac) :
    pnsmcIntegral P Q W G_Q G_W κ_a (μ_a : ℝ) m_a avgSnr_sa κ_b (μ_b : ℝ) m_b avgSnr_ab
        κ_c (μ_c : ℝ) m_c avgSnr_ac =
      pnsmcClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac := by
  rw [pnsmcIntegral_eq_one_sub_sopmIntegral_zero hGQ hGW (Nat.cast_pos.2 hμ_a)
      (Nat.cast_pos.2 hμ_b) (Nat.cast_pos.2 hμ_c) hκ_a hκ_b hκ_c hm_a hm_b hm_c
      hsnr_sa hsnr_ab hsnr_ac,
    sopmIntegral_eq_sopmClosedForm hP hQ hW hGQ hGW hμ_a hμ_b hμ_c hκ_a hκ_b hκ_c
      hm_a hm_b hm_c hsnr_sa hsnr_ab hsnr_ac le_rfl,
    pnsmcClosedForm_apply]

end Papers.arxiv_2106_08810

end
