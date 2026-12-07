module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Analytic Properties of Integer-Weight Polylogarithms on the Slit Plane

Analytic continuation, closed-disk series representations, Euler derivative recursions,
reflection symmetry, and evaluations at `z = -1` for the canonical integer-weight polylogarithm
`TauCeti.Polylog.polylog` on the slit domain `ℂ \ [1, ∞)`. All declarations in this module are
proved under standard Lean axioms.

## Main declarations

- **Slit domain**: `Papers.arxiv_2109_10136.polylogDomain`,
  `Papers.arxiv_2109_10136.polylogDomain_def`,
  `Papers.arxiv_2109_10136.mem_polylogDomain_slitPlane`,
  `Papers.arxiv_2109_10136.isOpen_polylogDomain`,
  `Papers.arxiv_2109_10136.mem_polylogDomain_iff`,
  `Papers.arxiv_2109_10136.mem_polylogDomain_of_norm_le_one`,
  `Papers.arxiv_2109_10136.inv_mem_polylogDomain_of_one_le_norm`,
  `Papers.arxiv_2109_10136.neg_one_mem_polylogDomain`,
  `Papers.arxiv_2109_10136.zero_mem_polylogDomain`,
  `Papers.arxiv_2109_10136.ne_one_of_mem_polylogDomain`.
- **Series representations**: `Papers.arxiv_2109_10136.hasSum_polylog_nat_of_two_le`,
  `Papers.arxiv_2109_10136.hasSum_polylog_nat_of_norm_lt_one`,
  `Papers.arxiv_2109_10136.tendsto_sum_polylog_one`.
- **Holomorphy and Euler recursion**: `Papers.arxiv_2109_10136.hasDerivAt_polylog_one`,
  `Papers.arxiv_2109_10136.hasDerivAt_polylog_nat_succ`,
  `Papers.arxiv_2109_10136.analyticAt_polylog_nat`,
  `Papers.arxiv_2109_10136.analyticAt_polylog_inv`,
  `Papers.arxiv_2109_10136.hasDerivAt_polylog_inv_one`,
  `Papers.arxiv_2109_10136.hasDerivAt_polylog_inv_succ`,
  `Papers.arxiv_2109_10136.polylogSym`,
  `Papers.arxiv_2109_10136.polylogSym_def`,
  `Papers.arxiv_2109_10136.analyticAt_polylogSym`,
  `Papers.arxiv_2109_10136.hasDerivAt_polylogSym_one`,
  `Papers.arxiv_2109_10136.hasDerivAt_polylogSym_succ`.
- **Special values at `z = -1` and realness of zeta**:
  `Papers.arxiv_2109_10136.polylog_one_neg_one`,
  `Papers.arxiv_2109_10136.polylog_nat_neg_one`,
  `Papers.arxiv_2109_10136.polylogSym_neg_one_even`,
  `Papers.arxiv_2109_10136.polylogSym_neg_one_one`,
  `Papers.arxiv_2109_10136.polylogSym_neg_one_odd`,
  `Papers.arxiv_2109_10136.riemannZeta_nat_im_eq_zero`.

## Source correspondence

Corresponds to the polylogarithm analytic background in `siegel_arxiv_v3.tex`
(`arXiv:2109.10136v3`, Sections 1 and 4, including Lemma 4 and Section 4.7).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Slit Domain `ℂ \ [1, ∞)` -/

section SlitDomain

/-- The slit domain `{z : ℂ | 1 - z ∈ Complex.slitPlane}`, equal to `ℂ \ [1, ∞)`. -/
def polylogDomain : Set ℂ := {z : ℂ | 1 - z ∈ Complex.slitPlane}

/-- Unfolding identity for `Papers.arxiv_2109_10136.polylogDomain`. -/
theorem polylogDomain_def : polylogDomain = {z : ℂ | 1 - z ∈ Complex.slitPlane} := by
  rfl

/-- Membership in `Papers.arxiv_2109_10136.polylogDomain` in terms of `Complex.slitPlane`. -/
theorem mem_polylogDomain_slitPlane {z : ℂ} :
    z ∈ polylogDomain ↔ 1 - z ∈ Complex.slitPlane := by
  rfl

/-- `Papers.arxiv_2109_10136.polylogDomain` is open in `ℂ`. -/
theorem isOpen_polylogDomain : IsOpen polylogDomain :=
  Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

/-- Characterization of membership in `Papers.arxiv_2109_10136.polylogDomain` in coordinates. -/
theorem mem_polylogDomain_iff (z : ℂ) : z ∈ polylogDomain ↔ z.im ≠ 0 ∨ z.re < 1 := by
  rw [mem_polylogDomain_slitPlane, Complex.mem_slitPlane_iff]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    neg_ne_zero, sub_pos]
  exact or_comm

/-- Every point of the closed unit disk distinct from `1` lies in
`Papers.arxiv_2109_10136.polylogDomain`. -/
theorem mem_polylogDomain_of_norm_le_one {z : ℂ} (h1 : ‖z‖ ≤ 1) (h2 : z ≠ 1) :
    z ∈ polylogDomain := by
  rw [mem_polylogDomain_iff]
  by_cases him : z.im ≠ 0
  · exact Or.inl him
  · rw [not_ne_iff] at him
    refine Or.inr ?_
    have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans h1
    refine lt_of_le_of_ne hre fun hre1 ↦ h2 ?_
    exact Complex.ext hre1 him

/-- For `1 ≤ ‖z‖` and `z ≠ 1`, the reciprocal `z⁻¹` lies in
`Papers.arxiv_2109_10136.polylogDomain`. -/
theorem inv_mem_polylogDomain_of_one_le_norm {z : ℂ} (h1 : 1 ≤ ‖z‖) (h2 : z ≠ 1) :
    z⁻¹ ∈ polylogDomain := by
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le h1
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  refine mem_polylogDomain_of_norm_le_one ?_ ?_
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ h1
  · intro hinv
    apply h2
    simpa only [inv_inv, inv_one] using congr_arg Inv.inv hinv

/-- The point `-1` lies in `Papers.arxiv_2109_10136.polylogDomain`. -/
theorem neg_one_mem_polylogDomain : (-1 : ℂ) ∈ polylogDomain :=
  (mem_polylogDomain_iff (-1)).mpr (Or.inr (by norm_num))

/-- The origin `0` lies in `Papers.arxiv_2109_10136.polylogDomain`. -/
theorem zero_mem_polylogDomain : (0 : ℂ) ∈ polylogDomain :=
  (mem_polylogDomain_iff 0).mpr (Or.inr zero_lt_one)

/-- Any element of `Papers.arxiv_2109_10136.polylogDomain` is distinct from `1`. -/
theorem ne_one_of_mem_polylogDomain {z : ℂ} (hz : z ∈ polylogDomain) : z ≠ 1 := by
  intro h
  subst h
  have := (mem_polylogDomain_iff 1).mp hz
  simp at this

private lemma one_sub_ofReal_mul_mem_slitPlane {z : ℂ} (hz : z ∈ polylogDomain) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (t : ℂ) * z ∈ Complex.slitPlane := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [Complex.one_mem_slitPlane]
  · rw [mem_polylogDomain_iff] at hz
    rw [Complex.mem_slitPlane_iff]
    rcases hz with him | hre
    · right
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero ht_pos.ne' him
    · left
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, sub_pos]
      nlinarith

private lemma starConvex_polylogDomain : StarConvex ℝ (0 : ℂ) polylogDomain := by
  intro z hz a b ha hb hab
  rw [smul_zero, zero_add, mem_polylogDomain_slitPlane, Complex.real_smul]
  have hb1 : b ≤ 1 := by linarith
  exact one_sub_ofReal_mul_mem_slitPlane hz hb hb1

private lemma isPreconnected_polylogDomain : IsPreconnected polylogDomain :=
  (starConvex_polylogDomain.isPathConnected zero_mem_polylogDomain).isConnected.isPreconnected

end SlitDomain

/-! ### Series Representations on the Closed Unit Disk Away from `1` -/

section SeriesRepresentations

private lemma norm_nat_add_one_complex (n : ℕ) : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
  rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma summable_one_div_add_one_sq :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
  have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using
    h.comp_injective (add_left_injective 1)

private lemma image_exp_neg_Ioi : (fun u : ℝ ↦ Real.exp (-u)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, ?_⟩
  rintro ⟨h0, h1⟩
  exact ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1), by rw [neg_neg, Real.exp_log h0]⟩

private lemma hasDerivWithinAt_exp_neg_Ioi :
    ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Set.Ioi 0) u :=
  fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt

private lemma integrableOn_exp_neg_mul_pow (k : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ k) (Set.Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)

private lemma integral_Ioi_pow_mul_exp_neg_mul_real (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-(b * u))) =
      (Nat.factorial k : ℝ) / b ^ (k + 1) := by
  have hcongr :
      EqOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u)))
        (fun u : ℝ ↦ (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k)) (Set.Ioi 0) := by
    intro u _
    dsimp only
    rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹), mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb,
    mul_zero, smul_eq_mul,
    show (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k.factorial : ℝ) by
      simpa only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using
        (Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)).symm,
    pow_succ, div_eq_mul_inv, mul_inv]
  ring

/-- For `m ≥ 2` and `‖z‖ ≤ 1`, the polylogarithm `TauCeti.Polylog.polylog (m : ℤ) z` equals
the convergent series `∑_{k=0}^∞ z ^ (k + 1) / (k + 1) ^ m`. -/
theorem hasSum_polylog_nat_of_two_le {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℂ) ^ m))
      (TauCeti.Polylog.polylog (m : ℤ) z) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsum : Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ (k + 2))) := by
    refine Summable.of_norm_bounded summable_one_div_add_one_sq fun n ↦ ?_
    rw [norm_div, norm_pow, norm_pow, norm_nat_add_one_complex]
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg z) hz) (by positivity)
      (pow_le_pow_right₀ hn1 (by omega : 2 ≤ k + 2))
  suffices htsum :
      TauCeti.Polylog.polylog ((k + 2 : ℕ) : ℤ) z =
        ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ (k + 2)) by
    rw [htsum]
    exact hsum.hasSum
  rw [TauCeti.Polylog.polylog_nat_add_two, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← image_exp_neg_Ioi,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  let G : ℕ → ℝ → ℂ := fun n u ↦
    (z ^ (n + 1) / (n + 1 : ℂ)) * (((u ^ k * Real.exp (-((n + 1 : ℝ) * u)) : ℝ) : ℂ))
  have hcongr : EqOn
      (fun u : ℝ ↦ |-Real.exp (-u)| • (((-Real.log (Real.exp (-u)) : ℝ) : ℂ) ^ k *
        (-Complex.log (1 - (Real.exp (-u) : ℂ) * z)) / (Real.exp (-u) : ℂ)))
      (fun u : ℝ ↦ ∑' n : ℕ, G n u) (Set.Ioi 0) := by
    intro u hu
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hnorm_lt : ‖(Real.exp (-u) : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
      exact (mul_le_of_le_one_right hexp_pos.le hz).trans_lt
        (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu]))
    have hlog := (TauCeti.Polylog.hasSum_polylog_one hnorm_lt).tsum_eq
    rw [TauCeti.Polylog.polylog_one] at hlog
    dsimp only [G]
    rw [abs_neg, abs_of_pos hexp_pos, Real.log_exp, neg_neg, Complex.real_smul,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hexp_pos.ne'), ← hlog, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [mul_pow, show (Real.exp (-u) : ℂ) ^ (n + 1) = (Real.exp (-((n + 1 : ℝ) * u)) : ℂ) by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring]
    push_cast
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hG_int : ∀ n : ℕ, MeasureTheory.IntegrableOn (G n) (Set.Ioi 0) := by
    intro n
    have hb : (0 : ℝ) < n + 1 := by positivity
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb).mpr
      (by simpa only [mul_zero] using integrableOn_exp_neg_mul_pow k)
    refine ((MeasureTheory.IntegrableOn.congr_fun (hcomp.const_mul ((n + 1 : ℝ) ^ k)⁻¹)
      (fun u _ ↦ ?_) measurableSet_Ioi).ofReal).const_mul _
    change ((n + 1 : ℝ) ^ k)⁻¹ * (Real.exp (-((n + 1 : ℝ) * u)) * ((n + 1 : ℝ) * u) ^ k) =
      u ^ k * Real.exp (-((n + 1 : ℝ) * u))
    rw [mul_pow, ← mul_assoc, mul_comm (((n + 1 : ℝ) ^ k)⁻¹), mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm]
  have hG_sum : Summable fun n : ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), ‖G n u‖ := by
    have hnorm_eq : ∀ n : ℕ, (∫ u in Set.Ioi (0 : ℝ), ‖G n u‖) =
        (Nat.factorial k : ℝ) * (‖z‖ ^ (n + 1) / ((n + 1 : ℝ) ^ (k + 2))) := by
      intro n
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hcongr_norm :
          EqOn (fun u ↦ ‖G n u‖)
            (fun u ↦ (‖z‖ ^ (n + 1) / (n + 1 : ℝ)) * (u ^ k * Real.exp (-((n + 1 : ℝ) * u))))
            (Set.Ioi 0) := by
        intro u hu
        dsimp only [G]
        rw [norm_mul, norm_div, norm_pow, norm_nat_add_one_complex, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le k)
            (Real.exp_pos _).le)]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr_norm,
        MeasureTheory.integral_const_mul, integral_Ioi_pow_mul_exp_neg_mul_real k hn_pos,
        pow_succ' (n + 1 : ℝ) (k + 1)]
      field_simp [hn_pos.ne']
    simp_rw [hnorm_eq]
    refine (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      summable_one_div_add_one_sq).mul_left (Nat.factorial k : ℝ)
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg z) hz) (by positivity)
      (pow_le_pow_right₀ hn1 (by omega : 2 ≤ k + 2))
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [G]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
    integral_Ioi_pow_mul_exp_neg_mul_real k (by positivity : (0 : ℝ) < n + 1)]
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  rw [pow_succ' (n + 1 : ℂ) (k + 1)]
  field_simp [hfac, hn]

/-- For `m ≥ 1` and `‖z‖ < 1`, the polylogarithm `TauCeti.Polylog.polylog (m : ℤ) z` equals
the convergent series `∑_{k=0}^∞ z ^ (k + 1) / (k + 1) ^ m`. -/
theorem hasSum_polylog_nat_of_norm_lt_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℂ) ^ m))
      (TauCeti.Polylog.polylog (m : ℤ) z) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simpa only [Nat.cast_one, pow_one] using TauCeti.Polylog.hasSum_polylog_one hz
  · exact hasSum_polylog_nat_of_two_le hm2 hz.le

private lemma hasDerivAt_inv_one_sub_mul {z : ℂ} (hz : z ∈ polylogDomain) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - (x : ℂ) * z)⁻¹) (z / (1 - (t : ℂ) * z) ^ 2) t := by
  have hne : 1 - (t : ℂ) * z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_ofReal_mul_mem_slitPlane hz ht.1 ht.2)
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - (x : ℂ) * z) (-z) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).const_sub (1 : ℂ)
    exact h.congr_deriv (by simp)
  refine (hlin.inv hne).congr_deriv ?_
  ring

private lemma hasDerivAt_ofReal_pow_div (N : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (N + 1) / (N + 1 : ℂ)) ((t : ℂ) ^ N) t := by
  have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (N + 1))
      (((N + 1 : ℕ) : ℂ) * (t : ℂ) ^ N) t := by
    refine ((hasDerivAt_pow (N + 1) (t : ℂ)).comp t
      (Complex.ofRealCLM.hasDerivAt (x := t))).congr_deriv ?_
    simp
  refine (hpow.div_const (N + 1 : ℂ)).congr_deriv ?_
  have hN : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  push_cast
  field_simp [hN]

private lemma intervalIntegral_one_sub_mul_inv_sub_geom {z : ℂ} (hz : z ∈ polylogDomain)
    (N : ℕ) :
    TauCeti.Polylog.polylog 1 z - ∑ k ∈ Finset.range N, z ^ (k + 1) / (k + 1 : ℂ) =
      z ^ (N + 1) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ N / (1 - (t : ℂ) * z) := by
  have hlog_int : TauCeti.Polylog.polylog 1 z = z * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ := by
    rw [TauCeti.Polylog.polylog_one]
    have h1z : 1 - z ∈ Complex.slitPlane := (mem_polylogDomain_slitPlane).mp hz
    have hinv := Complex.log_inv_eq_integral h1z
    rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi h1z), neg_eq_iff_eq_neg] at hinv
    rw [hinv, neg_neg]
    simp only [Complex.real_smul]
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹) (Set.Icc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop)
      fun t ht ↦ Complex.slitPlane_ne_zero (one_sub_ofReal_mul_mem_slitPlane hz ht.1 ht.2)
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹) volume 0 1 :=
    hcont_inv.intervalIntegrable_of_Icc zero_le_one
  have hpow_int : ∀ k : ℕ, (∫ t in (0 : ℝ)..1, (t : ℂ) ^ k) = 1 / (k + 1 : ℂ) := by
    intro k
    have hc : (fun t : ℝ ↦ (t : ℂ) ^ k) = fun t : ℝ ↦ Complex.ofRealCLM (t ^ k) := by
      ext t; simp
    rw [hc, Complex.ofRealCLM.intervalIntegral_comp_comm
      ((continuous_pow k).intervalIntegrable 0 1)]
    simp only [Complex.ofRealCLM_apply, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, one_div, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one]
  have hsum_int :
      ∑ k ∈ Finset.range N, z ^ (k + 1) / (k + 1 : ℂ) =
        z * ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N, ((t : ℂ) * z) ^ k := by
    rw [intervalIntegral.integral_finsetSum (f := fun k (t : ℝ) ↦ ((t : ℂ) * z) ^ k)
      (fun k _ ↦ ((Complex.continuous_ofReal.mul continuous_const).pow k).intervalIntegrable 0 1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_mul_const, hpow_int k]
    rw [pow_succ']
    ring
  rw [hlog_int, hsum_int, ← mul_sub, ← intervalIntegral.integral_sub hint_inv]
  · have hcongr : EqOn (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹ - ∑ k ∈ Finset.range N, ((t : ℂ) * z) ^ k)
        (fun t : ℝ ↦ z ^ N * ((t : ℂ) ^ N / (1 - (t : ℂ) * z))) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hne : 1 - (t : ℂ) * z ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_ofReal_mul_mem_slitPlane hz ht.1 ht.2)
      have hgeom :
          (1 - (t : ℂ) * z) * ∑ k ∈ Finset.range N, ((t : ℂ) * z) ^ k =
            1 - ((t : ℂ) * z) ^ N := by
        have hgs := mul_geom_sum ((t : ℂ) * z) N
        linear_combination -hgs
      dsimp only
      rw [← mul_div_assoc]
      apply mul_left_cancel₀ hne
      rw [mul_sub, mul_inv_cancel₀ hne, hgeom, mul_div_cancel₀ _ hne, mul_pow]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    rw [pow_succ']
    ring
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ ∑ k ∈ Finset.range N, ((t : ℂ) * z) ^ k)
      : Continuous fun t : ℝ ↦ ∑ k ∈ Finset.range N, ((t : ℂ) * z) ^ k).intervalIntegrable
      0 1

/-- Convergence of the Taylor series of `TauCeti.Polylog.polylog 1` on the closed unit disk away
from `z = 1`. -/
theorem tendsto_sum_polylog_one {z : ℂ} (h1 : ‖z‖ ≤ 1) (h2 : z ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, z ^ (k + 1) / (k + 1 : ℂ))
      atTop (nhds (TauCeti.Polylog.polylog 1 z)) := by
  have hz : z ∈ polylogDomain := mem_polylogDomain_of_norm_le_one h1 h2
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr h2.symm
  have hcont_inv2 : ContinuousOn (fun t : ℝ ↦ ‖(1 - (t : ℂ) * z)⁻¹‖) (Set.Icc 0 1) :=
    (ContinuousOn.inv₀ (s := Set.Icc (0 : ℝ) 1) (by fun_prop)
      fun t ht ↦ Complex.slitPlane_ne_zero (one_sub_ofReal_mul_mem_slitPlane hz ht.1 ht.2)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_inv2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hrem_bound : ∀ N : ℕ,
      ‖TauCeti.Polylog.polylog 1 z - ∑ k ∈ Finset.range N, z ^ (k + 1) / (k + 1 : ℂ)‖ ≤
        (‖1 - z‖⁻¹ + ‖z‖ * M ^ 2) / (N + 1 : ℝ) := by
    intro N
    rw [intervalIntegral_one_sub_mul_inv_sub_geom hz N]
    let u : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) * z)⁻¹
    let u' : ℝ → ℂ := fun t ↦ z / (1 - (t : ℂ) * z) ^ 2
    let v : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (N + 1) / (N + 1 : ℂ)
    let v' : ℝ → ℂ := fun t ↦ (t : ℂ) ^ N
    have hu : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hasDerivAt_inv_one_sub_mul hz ht
    have hv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt v (v' t) t := fun t _ ↦
      hasDerivAt_ofReal_pow_div N t
    have hu'_cont : ContinuousOn u' (Set.Icc 0 1) :=
      continuousOn_const.div
        ((ContinuousOn.pow (by fun_prop) 2))
        fun t ht ↦ pow_ne_zero 2
          (Complex.slitPlane_ne_zero (one_sub_ofReal_mul_mem_slitPlane hz ht.1 ht.2))
    have hu'_int : IntervalIntegrable u' volume 0 1 :=
      hu'_cont.intervalIntegrable_of_Icc zero_le_one
    have hv'_int : IntervalIntegrable v' volume 0 1 :=
      (Complex.continuous_ofReal.pow N).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hcongr_lhs : (∫ t in (0 : ℝ)..1, u t * v' t) =
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ N / (1 - (t : ℂ) * z) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [u, v']
      ring
    have hcongr_rhs : (∫ t in (0 : ℝ)..1, u' t * v t) =
        (z / (N + 1 : ℂ)) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (N + 1) / (1 - (t : ℂ) * z) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [u', v]
      ring
    have hbdry : u 1 * v 1 - u 0 * v 0 = ((N + 1 : ℂ) * (1 - z))⁻¹ := by
      dsimp only [u, v]
      rw [Complex.ofReal_one, one_pow, one_mul, Complex.ofReal_zero,
        zero_pow (Nat.succ_ne_zero N), zero_div, mul_zero, sub_zero, one_div, ← mul_inv]
      congr 1
      ring
    rw [hcongr_lhs, hcongr_rhs, hbdry] at hibp
    have hint2_bound :
        ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (N + 1) / (1 - (t : ℂ) * z) ^ 2‖ ≤ M ^ 2 := by
      have hle :
          ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (N + 1) / (1 - (t : ℂ) * z) ^ 2‖ ≤
            M ^ 2 * |(1 : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg ht.1.le]
        have ht1 : (‖(t : ℝ)‖ : ℝ) ^ (N + 1) ≤ 1 := by
          rw [Real.norm_of_nonneg ht.1.le]
          exact pow_le_one₀ ht.1.le ht.2
        have hinv_t : ‖1 - (t : ℂ) * z‖⁻¹ ≤ M := by
          have := hM t ⟨ht.1.le, ht.2⟩
          simpa only [Real.norm_eq_abs, abs_norm, norm_inv] using this
        rw [div_eq_mul_inv, ← inv_pow]
        calc
          (t : ℝ) ^ (N + 1) * (‖1 - (t : ℂ) * z‖⁻¹) ^ 2
              ≤ 1 * M ^ 2 :=
            mul_le_mul (by simpa [Real.norm_of_nonneg ht.1.le] using ht1)
              (pow_le_pow_left₀ (by positivity) hinv_t 2) (by positivity) zero_le_one
          _ = M ^ 2 := one_mul _
      simpa only [sub_zero, abs_one, mul_one] using hle
    rw [norm_mul, hibp]
    have hpow_le : ‖z ^ (N + 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) h1
    have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hsub_norm :
        ‖((N + 1 : ℂ) * (1 - z))⁻¹ - (z / (N + 1 : ℂ)) *
            ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (N + 1) / (1 - (t : ℂ) * z) ^ 2‖ ≤
          (‖1 - z‖⁻¹ + ‖z‖ * M ^ 2) / (N + 1 : ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      have h1_eq : ‖((N + 1 : ℂ) * (1 - z))⁻¹‖ = ‖1 - z‖⁻¹ / (N + 1 : ℝ) := by
        rw [norm_inv, norm_mul, norm_nat_add_one_complex, mul_inv, div_eq_mul_inv, mul_comm]
      have h2_le :
          ‖(z / (N + 1 : ℂ)) *
              ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (N + 1) / (1 - (t : ℂ) * z) ^ 2‖ ≤
            (‖z‖ * M ^ 2) / (N + 1 : ℝ) := by
        rw [norm_mul, norm_div, norm_nat_add_one_complex, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint2_bound (norm_nonneg z))
          hN_pos.le
      rw [h1_eq, add_div]
      gcongr
    calc
      ‖z ^ (N + 1)‖ * ‖((N + 1 : ℂ) * (1 - z))⁻¹ - (z / (N + 1 : ℂ)) *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (N + 1) / (1 - (t : ℂ) * z) ^ 2‖
          ≤ 1 * ((‖1 - z‖⁻¹ + ‖z‖ * M ^ 2) / (N + 1 : ℝ)) :=
        mul_le_mul hpow_le hsub_norm (norm_nonneg _) zero_le_one
      _ = (‖1 - z‖⁻¹ + ‖z‖ * M ^ 2) / (N + 1 : ℝ) := one_mul _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N : ℕ ↦ (‖1 - z‖⁻¹ + ‖z‖ * M ^ 2) / (N + 1 : ℝ))
    (fun _ ↦ norm_nonneg _) (fun N ↦ by rw [norm_sub_rev]; exact hrem_bound N) ?_
  have hcast : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv_tend : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  simpa only [mul_zero, div_eq_mul_inv] using
    (tendsto_const_nhds (x := ‖1 - z‖⁻¹ + ‖z‖ * M ^ 2)).mul hinv_tend

end SeriesRepresentations

/-! ### Holomorphy and Euler Derivative Recursion on `polylogDomain` -/

section HolomorphyAndDerivatives

/-- On `Papers.arxiv_2109_10136.polylogDomain`, `TauCeti.Polylog.polylog 1` has derivative
`1 / (1 - z)`. -/
theorem hasDerivAt_polylog_one {z : ℂ} (hz : z ∈ polylogDomain) :
    HasDerivAt (TauCeti.Polylog.polylog 1) (1 / (1 - z)) z := by
  have h1z : 1 - z ∈ Complex.slitPlane := (mem_polylogDomain_slitPlane).mp hz
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hlog : HasDerivAt (fun w : ℂ ↦ -Complex.log (1 - w)) (1 / (1 - z)) z := by
    refine ((Complex.hasDerivAt_log h1z).comp z hsub).neg.congr_deriv ?_
    ring
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards with w
  exact TauCeti.Polylog.polylog_one w

private lemma integrableOn_neg_log_pow_Ioo (k : ℕ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ k) (Set.Ioo 0 1) := by
  rw [← image_exp_neg_Ioi,
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  refine (integrableOn_exp_neg_mul_pow k).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u)), Real.log_exp, neg_neg]

private lemma intervalIntegrable_neg_log_pow (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (-Real.log t) ^ k) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrableOn_neg_log_pow_Ioo k)

private lemma intervalIntegrable_polylog_integrand (k : ℕ) {z : ℂ} (hz : z ∈ polylogDomain) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      volume 0 1 := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      (Set.Ioc 0 1) := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hlog_r : ContinuousAt Real.log t := Real.continuousAt_log ht0
    have hlog_c : ContinuousAt (fun x : ℝ ↦ Complex.log (1 - (x : ℂ) * z)) t :=
      (Complex.hasDerivAt_log
        (one_sub_ofReal_mul_mem_slitPlane hz ht.1.le ht.2)).continuousAt.comp'
        (f := fun x : ℝ ↦ 1 - (x : ℂ) * z) (by fun_prop)
    have hdiv : ContinuousAt (fun x : ℝ ↦ ((-Real.log x : ℝ) : ℂ) ^ k *
        (-Complex.log (1 - (x : ℂ) * z)) / (x : ℂ)) t :=
      (((Complex.continuous_ofReal.continuousAt.comp hlog_r.neg).pow k).mul hlog_c.neg).div
        Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr ht0)
    exact hdiv.continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      (volume.restrict (Ι 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  let a : ℝ := min (1 : ℝ) (1 / (2 * (‖z‖ + 1)))
  have ha0 : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hcont_log_div : ContinuousOn
      (fun t : ℝ ↦ ‖(-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)‖) (Set.Icc a 1) := by
    intro t ht
    have ht0 : t ≠ 0 := (ha0.trans_le ht.1).ne'
    have hlog_c : ContinuousAt (fun x : ℝ ↦ Complex.log (1 - (x : ℂ) * z)) t :=
      (Complex.hasDerivAt_log
        (one_sub_ofReal_mul_mem_slitPlane hz (ha0.le.trans ht.1) ht.2)).continuousAt.comp'
        (f := fun x : ℝ ↦ 1 - (x : ℂ) * z) (by fun_prop)
    exact ((hlog_c.neg.div Complex.continuous_ofReal.continuousAt
      (Complex.ofReal_ne_zero.mpr ht0)).norm).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_log_div
  let C : ℝ := max ((3 / 2) * ‖z‖) M
  have hint_bound : IntervalIntegrable (fun t : ℝ ↦ C * (-Real.log t) ^ k) volume 0 1 :=
    (intervalIntegrable_neg_log_pow k).const_mul C
  refine hint_bound.mono_fun' hmeas ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
  have hlog_norm : ‖((-Real.log t : ℝ) : ℂ) ^ k‖ = (-Real.log t) ^ k := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
  have hratio : ‖(-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)‖ ≤ C := by
    by_cases hta : t < a
    · have htz : ‖-(t : ℂ) * z‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        have ht_le : t ≤ 1 / (2 * (‖z‖ + 1)) := hta.le.trans (min_le_right _ _)
        calc
          t * ‖z‖ ≤ (1 / (2 * (‖z‖ + 1))) * (‖z‖ + 1) :=
            mul_le_mul ht_le (by linarith) (norm_nonneg z) (by positivity)
          _ = 1 / 2 := by
            have hpos : ‖z‖ + 1 ≠ 0 := by positivity
            field_simp [hpos]
      have hlog_bd := Complex.norm_log_one_add_half_le_self htz
      rw [show 1 + (-(t : ℂ) * z) = 1 - (t : ℂ) * z by ring, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg ht.1.le] at hlog_bd
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        div_le_iff₀ ht.1]
      exact (hlog_bd.trans (by ring_nf; rfl)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le)
    · rw [not_lt] at hta
      have hMt := hM t ⟨hta, ht.2⟩
      rw [Real.norm_eq_abs, abs_norm] at hMt
      exact hMt.trans (le_max_right _ _)
  dsimp only
  rw [mul_div_assoc, norm_mul, hlog_norm, mul_comm C]
  exact mul_le_mul_of_nonneg_left hratio (pow_nonneg hlog_nn k)

private lemma differentiableAt_polylog_nat_add_two (k : ℕ) {z₀ : ℂ} (hz₀ : z₀ ∈ polylogDomain) :
    DifferentiableAt ℂ (TauCeti.Polylog.polylog ((k + 2 : ℕ) : ℤ)) z₀ := by
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp isOpen_polylogDomain z₀ hz₀
  let δ : ℝ := r / 2
  have hδ0 : 0 < δ := half_pos hr0
  let s : Set ℂ := Metric.closedBall z₀ δ
  have hs_sub : s ⊆ polylogDomain := fun w hw ↦
    hr (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hr0)))
  have hs_nhds : s ∈ 𝓝 z₀ := Metric.closedBall_mem_nhds z₀ hδ0
  have hcompact : IsCompact (s ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ δ).prod isCompact_Icc
  have hcont_inv : ContinuousOn (fun p : ℂ × ℝ ↦ (1 - (p.2 : ℂ) * p.1)⁻¹)
      (s ×ˢ Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun p hp ↦
      Complex.slitPlane_ne_zero (one_sub_ofReal_mul_mem_slitPlane (hs_sub hp.1) hp.2.1 hp.2.2)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hcont_inv
  let F : ℂ → ℝ → ℂ := fun w t ↦
    ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * w)) / (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ ((-Real.log t : ℝ) : ℂ) ^ k / (1 - (t : ℂ) * w)
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) (volume.restrict (Ι 0 1)) := by
    filter_upwards [hs_nhds] with w hw
    have hw_dom : w ∈ polylogDomain := hs_sub hw
    rw [Set.uIoc_of_le zero_le_one]
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
    have ht0 : t ≠ 0 := ht.1.ne'
    have hlog_r : ContinuousAt Real.log t := Real.continuousAt_log ht0
    have hlog_c : ContinuousAt (fun x : ℝ ↦ Complex.log (1 - (x : ℂ) * w)) t :=
      (Complex.hasDerivAt_log
        (one_sub_ofReal_mul_mem_slitPlane hw_dom ht.1.le ht.2)).continuousAt.comp'
        (f := fun x : ℝ ↦ 1 - (x : ℂ) * w) (by fun_prop)
    exact ((((Complex.continuous_ofReal.continuousAt.comp hlog_r.neg).pow k).mul hlog_c.neg).div
      Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr ht0)).continuousWithinAt
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
    have ht0 : t ≠ 0 := ht.1.ne'
    have hlog_r : ContinuousAt Real.log t := Real.continuousAt_log ht0
    have hne : 1 - (t : ℂ) * z₀ ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_ofReal_mul_mem_slitPlane hz₀ ht.1.le ht.2)
    exact (((Complex.continuous_ofReal.continuousAt.comp hlog_r.neg).pow k).div
      (by fun_prop) hne).continuousWithinAt
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s, ‖F' w t‖ ≤ B * (-Real.log t) ^ k := by
    refine ae_of_all _ fun t ht w hw ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    have hlog_norm : ‖((-Real.log t : ℝ) : ℂ) ^ k‖ = (-Real.log t) ^ k := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    have hBw : ‖(1 - (t : ℂ) * w)⁻¹‖ ≤ B := hB (w, t) ⟨hw, ⟨ht.1.le, ht.2⟩⟩
    dsimp only [F']
    rw [div_eq_mul_inv, norm_mul, hlog_norm, mul_comm B]
    exact mul_le_mul_of_nonneg_left hBw (pow_nonneg hlog_nn k)
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s,
      HasDerivAt (fun x ↦ F x t) (F' w t) w := by
    refine ae_of_all _ fun t ht w hw ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hslit : 1 - (t : ℂ) * w ∈ Complex.slitPlane :=
      one_sub_ofReal_mul_mem_slitPlane (hs_sub hw) ht.1.le ht.2
    have hlin : HasDerivAt (fun x : ℂ ↦ 1 - (t : ℂ) * x) (-(t : ℂ)) w := by
      have h := ((hasDerivAt_id w).const_mul (t : ℂ)).const_sub (1 : ℂ)
      exact h.congr_deriv (by simp)
    have hlog : HasDerivAt (fun x : ℂ ↦ -Complex.log (1 - (t : ℂ) * x))
        ((t : ℂ) / (1 - (t : ℂ) * w)) w := by
      refine ((Complex.hasDerivAt_log hslit).comp w hlin).neg.congr_deriv ?_
      ring
    refine ((hlog.const_mul (((-Real.log t : ℝ) : ℂ) ^ k)).div_const (t : ℂ)).congr_deriv ?_
    dsimp only [F']
    field_simp [htC]
  have hint_der := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas (intervalIntegrable_polylog_integrand k hz₀) hF'_meas h_bound
    ((intervalIntegrable_neg_log_pow k).const_mul B) h_diff).2
  have heq : TauCeti.Polylog.polylog ((k + 2 : ℕ) : ℤ) =
      fun w ↦ (Nat.factorial k : ℂ)⁻¹ * ∫ t in (0 : ℝ)..1, F w t :=
    funext fun w ↦ TauCeti.Polylog.polylog_nat_add_two k w
  rw [heq]
  exact (hint_der.const_mul (Nat.factorial k : ℂ)⁻¹).differentiableAt

/-- For every `m ≥ 1`, `TauCeti.Polylog.polylog (m : ℤ)` is complex-analytic on
`Papers.arxiv_2109_10136.polylogDomain`. -/
theorem analyticAt_polylog_nat {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ polylogDomain) :
    AnalyticAt ℂ (TauCeti.Polylog.polylog (m : ℤ)) z := by
  have hdiff : DifferentiableOn ℂ (TauCeti.Polylog.polylog (m : ℤ)) polylogDomain := by
    intro w hw
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact (hasDerivAt_polylog_one hw).differentiableAt.differentiableWithinAt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
      exact (differentiableAt_polylog_nat_add_two k hw).differentiableWithinAt
  exact (hdiff.analyticOnNhd isOpen_polylogDomain) z hz

private lemma hasDerivAt_polylog_nat_succ_of_norm_lt_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasDerivAt (TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ))
      (∑' n : ℕ, z ^ n / ((n + 1 : ℂ) ^ m)) z := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R)
    (g := fun (n : ℕ) (w : ℂ) ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ (m + 1)))
    (g' := fun (n : ℕ) (w : ℂ) ↦ w ^ n / ((n + 1 : ℂ) ^ m))
    (u := fun n : ℕ ↦ R ^ n)
    (summable_geometric_of_lt_one hR0.le hR1)
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n w _ ↦ by
      refine ((hasDerivAt_pow (n + 1) w).div_const ((n + 1 : ℂ) ^ (m + 1))).congr_deriv ?_
      have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [Nat.add_sub_cancel, pow_succ' (n + 1 : ℂ) m]
      push_cast
      field_simp [hn])
    (fun n w hw ↦ by
      have hwR : ‖w‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_div, norm_pow, norm_pow, norm_nat_add_one_complex]
      have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) ^ m :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (div_le_self (pow_nonneg (norm_nonneg w) n) h1n).trans
        (pow_le_pow_left₀ (norm_nonneg w) hwR.le n))
    (Metric.mem_ball_self hR0)
    (by simp only [zero_pow (Nat.succ_ne_zero _), zero_div]; exact summable_zero)
    hzR
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  exact (hasSum_polylog_nat_of_norm_lt_one (by omega : 1 ≤ m + 1)
    (mem_ball_zero_iff.mp hw)).tsum_eq.symm

/-- Euler derivative recursion on `Papers.arxiv_2109_10136.polylogDomain`: for `m ≥ 1`,
`z ∈ polylogDomain`, and `z ≠ 0`, `TauCeti.Polylog.polylog (m + 1)` has derivative
`polylog m z / z` at `z`. -/
theorem hasDerivAt_polylog_nat_succ {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ polylogDomain)
    (hz0 : z ≠ 0) :
    HasDerivAt (TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ))
      (TauCeti.Polylog.polylog (m : ℤ) z / z) z := by
  have ha_succ : AnalyticOnNhd ℂ (TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ)) polylogDomain :=
    fun w hw ↦ analyticAt_polylog_nat (by omega : 1 ≤ m + 1) hw
  have ha_lhs :
      AnalyticOnNhd ℂ (fun w ↦ w * deriv (TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ)) w)
        polylogDomain :=
    fun w hw ↦ analyticAt_id.mul (ha_succ.deriv w hw)
  have ha_rhs : AnalyticOnNhd ℂ (TauCeti.Polylog.polylog (m : ℤ)) polylogDomain :=
    fun w hw ↦ analyticAt_polylog_nat hm hw
  have hev :
      (fun w ↦ w * deriv (TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ)) w) =ᶠ[𝓝 (0 : ℂ)]
        TauCeti.Polylog.polylog (m : ℤ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [(hasDerivAt_polylog_nat_succ_of_norm_lt_one hm hw_lt).deriv, ← tsum_mul_left,
      ← (hasSum_polylog_nat_of_norm_lt_one hm hw_lt).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ', mul_div_assoc']
  have heq :
      ∀ w ∈ polylogDomain,
        w * deriv (TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ)) w =
          TauCeti.Polylog.polylog (m : ℤ) w :=
    ha_lhs.eqOn_of_preconnected_of_eventuallyEq ha_rhs isPreconnected_polylogDomain
      zero_mem_polylogDomain hev
  have hdiff : DifferentiableAt ℂ (TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ)) z :=
    (ha_succ z hz).differentiableAt
  refine hdiff.hasDerivAt.congr_deriv ?_
  exact (eq_div_iff hz0).mpr (by rw [mul_comm]; exact heq z hz)

/-- Derivative of `w ↦ TauCeti.Polylog.polylog 1 w⁻¹` when `z ≠ 0` and
`z⁻¹ ∈ Papers.arxiv_2109_10136.polylogDomain`. -/
theorem hasDerivAt_polylog_inv_one {z : ℂ} (hz0 : z ≠ 0) (hz : z⁻¹ ∈ polylogDomain) :
    HasDerivAt (fun w ↦ TauCeti.Polylog.polylog 1 w⁻¹) (1 / (z * (1 - z))) z := by
  have h1zinv : 1 - z⁻¹ ≠ 0 :=
    Complex.slitPlane_ne_zero ((mem_polylogDomain_slitPlane).mp hz)
  have h1z : z - 1 ≠ 0 := by
    intro h
    apply h1zinv
    have hz1 : z = 1 := sub_eq_zero.mp h
    simp [hz1]
  have h1z' : 1 - z ≠ 0 := fun h ↦ h1z (by linear_combination -h)
  refine ((hasDerivAt_polylog_one hz).comp z (hasDerivAt_inv hz0)).congr_deriv ?_
  rw [show 1 - z⁻¹ = (z - 1) / z by field_simp [hz0] ]
  field_simp [hz0, h1z, h1z']
  ring

/-- Derivative of `w ↦ TauCeti.Polylog.polylog (m + 1) w⁻¹` for `m ≥ 1`, `z ≠ 0`, and
`z⁻¹ ∈ Papers.arxiv_2109_10136.polylogDomain`. -/
theorem hasDerivAt_polylog_inv_succ {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz0 : z ≠ 0)
    (hz : z⁻¹ ∈ polylogDomain) :
    HasDerivAt (fun w ↦ TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ) w⁻¹)
      (-(1 / z) * TauCeti.Polylog.polylog (m : ℤ) z⁻¹) z := by
  refine ((hasDerivAt_polylog_nat_succ hm hz (inv_ne_zero hz0)).comp z
    (hasDerivAt_inv hz0)).congr_deriv ?_
  field_simp [hz0]

/-- Symmetrized polylogarithm combination `Li_m(z⁻¹) - (-1)^m Li_m(z)`. -/
noncomputable def polylogSym (m : ℕ) (z : ℂ) : ℂ :=
  TauCeti.Polylog.polylog (m : ℤ) z⁻¹ - (-1 : ℂ) ^ m * TauCeti.Polylog.polylog (m : ℤ) z

/-- Unfolding identity for `Papers.arxiv_2109_10136.polylogSym`. -/
theorem polylogSym_def (m : ℕ) (z : ℂ) :
    polylogSym m z =
      TauCeti.Polylog.polylog (m : ℤ) z⁻¹ - (-1 : ℂ) ^ m * TauCeti.Polylog.polylog (m : ℤ) z := by
  rfl

/-- Derivative of `Papers.arxiv_2109_10136.polylogSym 1` on
`polylogDomain ∩ polylogDomain⁻¹ \ {0}`. -/
theorem hasDerivAt_polylogSym_one {z : ℂ} (hz0 : z ≠ 0) (hz : z ∈ polylogDomain)
    (hzinv : z⁻¹ ∈ polylogDomain) :
    HasDerivAt (polylogSym 1) ((z + 1) / (z * (1 - z))) z := by
  have h1z : 1 - z ≠ 0 :=
    Complex.slitPlane_ne_zero ((mem_polylogDomain_slitPlane).mp hz)
  have hfun : polylogSym 1 =
      fun w ↦ TauCeti.Polylog.polylog 1 w⁻¹ - (-1 : ℂ) ^ 1 * TauCeti.Polylog.polylog 1 w :=
    funext (polylogSym_def 1)
  rw [hfun]
  refine ((hasDerivAt_polylog_inv_one hz0 hzinv).sub
    ((hasDerivAt_polylog_one hz).const_mul ((-1 : ℂ) ^ 1))).congr_deriv ?_
  field_simp [hz0, h1z]
  ring

/-- Derivative recursion for `Papers.arxiv_2109_10136.polylogSym (m + 1)` with `m ≥ 1`. -/
theorem hasDerivAt_polylogSym_succ {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz0 : z ≠ 0)
    (hz : z ∈ polylogDomain) (hzinv : z⁻¹ ∈ polylogDomain) :
    HasDerivAt (polylogSym (m + 1)) (-(1 / z) * polylogSym m z) z := by
  have hfun : polylogSym (m + 1) =
      fun w ↦ TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ) w⁻¹ -
        (-1 : ℂ) ^ (m + 1) * TauCeti.Polylog.polylog ((m + 1 : ℕ) : ℤ) w :=
    funext (polylogSym_def (m + 1))
  rw [hfun]
  refine ((hasDerivAt_polylog_inv_succ hm hz0 hzinv).sub
    ((hasDerivAt_polylog_nat_succ hm hz hz0).const_mul ((-1 : ℂ) ^ (m + 1)))).congr_deriv ?_
  rw [polylogSym_def, pow_succ]
  field_simp [hz0]
  ring

/-- For `m ≥ 1`, `z ≠ 0`, and `z⁻¹ ∈ Papers.arxiv_2109_10136.polylogDomain`, the map
`w ↦ TauCeti.Polylog.polylog (m : ℤ) w⁻¹` is complex-analytic at `z`. -/
theorem analyticAt_polylog_inv {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz0 : z ≠ 0)
    (hz : z⁻¹ ∈ polylogDomain) :
    AnalyticAt ℂ (fun w ↦ TauCeti.Polylog.polylog (m : ℤ) w⁻¹) z :=
  (analyticAt_polylog_nat hm hz).comp (analyticAt_inv hz0)

/-- For `m ≥ 1`, `z ≠ 0`, `z ∈ Papers.arxiv_2109_10136.polylogDomain`, and
`z⁻¹ ∈ Papers.arxiv_2109_10136.polylogDomain`, `Papers.arxiv_2109_10136.polylogSym m` is
complex-analytic at `z`. -/
theorem analyticAt_polylogSym {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz0 : z ≠ 0)
    (hz : z ∈ polylogDomain) (hzinv : z⁻¹ ∈ polylogDomain) :
    AnalyticAt ℂ (polylogSym m) z := by
  have hfun : polylogSym m =
      fun w ↦ TauCeti.Polylog.polylog (m : ℤ) w⁻¹ -
        (-1 : ℂ) ^ m * TauCeti.Polylog.polylog (m : ℤ) w :=
    funext (polylogSym_def m)
  rw [hfun]
  exact (analyticAt_polylog_inv hm hz0 hzinv).sub
    (analyticAt_const.mul (analyticAt_polylog_nat hm hz))

end HolomorphyAndDerivatives

/-! ### Values at `z = -1` and Realness of Zeta Values -/

section ValuesAtNegOne

/-- Value of `TauCeti.Polylog.polylog 1` at `z = -1`: `Li_1(-1) = -log 2`. -/
theorem polylog_one_neg_one : TauCeti.Polylog.polylog 1 (-1) = -(Real.log 2 : ℂ) := by
  rw [TauCeti.Polylog.polylog_one, show (1 - (-1 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]

/-- Alternating zeta relation for `m ≥ 2`:
`Li_m(-1) = -(1 - 2 ^ (1 - m)) * ζ(m)`. -/
theorem polylog_nat_neg_one {m : ℕ} (hm : 2 ≤ m) :
    TauCeti.Polylog.polylog (m : ℤ) (-1) =
      -((1 - (2 : ℂ) ^ (1 - (m : ℂ))) * riemannZeta (m : ℂ)) := by
  have hm_re : 1 < (m : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < m)
  have hzeta : riemannZeta (m : ℂ) = ∑' k : ℕ, 1 / ((k + 1 : ℂ) ^ m) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hm_re]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.cpow_natCast]
  let g : ℕ → ℂ := fun k ↦ 1 / ((k + 1 : ℂ) ^ m)
  have hg : Summable g := by
    have hs := (hasSum_polylog_nat_of_two_le hm (by norm_num : ‖(1 : ℂ)‖ ≤ 1)).summable
    simpa only [g, one_pow] using hs
  have he : Summable (fun k : ℕ ↦ g (2 * k)) :=
    hg.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun k : ℕ ↦ g (2 * k + 1)) :=
    hg.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hsplit_g : (∑' k : ℕ, g (2 * k)) + (∑' k : ℕ, g (2 * k + 1)) = riemannZeta (m : ℂ) := by
    rw [tsum_even_add_odd he ho, hzeta]
  have hodd_g : (∑' k : ℕ, g (2 * k + 1)) = ((2 : ℂ) ^ m)⁻¹ * riemannZeta (m : ℂ) := by
    have hterm : (fun k : ℕ ↦ g (2 * k + 1)) = fun k : ℕ ↦ ((2 : ℂ) ^ m)⁻¹ * g k := by
      ext k
      dsimp only [g]
      have h2k : ((2 * k + 1 : ℕ) + 1 : ℂ) = 2 * (k + 1 : ℂ) := by push_cast; ring
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [show (2 * (k : ℂ) + 1 + 1 : ℂ) = 2 * (k + 1 : ℂ) by ring, mul_pow, div_eq_mul_inv,
        mul_inv, one_mul]
      ring
    rw [hterm, tsum_mul_left, hzeta]
  have hli : TauCeti.Polylog.polylog (m : ℤ) (-1) =
      -(∑' k : ℕ, g (2 * k)) + (∑' k : ℕ, g (2 * k + 1)) := by
    rw [← (hasSum_polylog_nat_of_two_le hm (by norm_num : ‖(-1 : ℂ)‖ ≤ 1)).tsum_eq]
    let f : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ (k + 1) / ((k + 1 : ℂ) ^ m)
    have hfe : (fun k : ℕ ↦ f (2 * k)) = fun k : ℕ ↦ -g (2 * k) := by
      ext k
      dsimp only [f, g]
      rw [pow_succ, show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num]
      ring
    have hfo : (fun k : ℕ ↦ f (2 * k + 1)) = fun k : ℕ ↦ g (2 * k + 1) := by
      ext k
      dsimp only [f, g]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
      norm_num
    have hfe_sum : Summable (fun k : ℕ ↦ f (2 * k)) := by rw [hfe]; exact he.neg
    have hfo_sum : Summable (fun k : ℕ ↦ f (2 * k + 1)) := by rw [hfo]; exact ho
    rw [← tsum_even_add_odd hfe_sum hfo_sum, hfe, hfo, tsum_neg]
  have hcpow : (2 : ℂ) ^ (1 - (m : ℂ)) = 2 * ((2 : ℂ) ^ m)⁻¹ := by
    rw [Complex.cpow_sub _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, Complex.cpow_natCast,
      div_eq_mul_inv]
  rw [hli, hcpow]
  linear_combination -hsplit_g + 2 * hodd_g

/-- At `z = -1`, `Papers.arxiv_2109_10136.polylogSym m (-1)` vanishes whenever `m` is even. -/
theorem polylogSym_neg_one_even {m : ℕ} (hm : Even m) : polylogSym m (-1) = 0 := by
  rw [polylogSym_def, inv_neg, inv_one, hm.neg_one_pow, one_mul, sub_self]

/-- At `z = -1` and `m = 1`, `Papers.arxiv_2109_10136.polylogSym 1 (-1) = -2 * log 2`. -/
theorem polylogSym_neg_one_one : polylogSym 1 (-1) = -(2 : ℂ) * (Real.log 2 : ℂ) := by
  rw [polylogSym_def, inv_neg, inv_one, pow_one, Nat.cast_one, polylog_one_neg_one]
  ring

/-- At `z = -1` and odd `m ≥ 3`,
`Papers.arxiv_2109_10136.polylogSym m (-1) = -2 * (1 - 2 ^ (1 - m)) * ζ(m)`. -/
theorem polylogSym_neg_one_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    polylogSym m (-1) = -2 * (1 - (2 : ℂ) ^ (1 - (m : ℂ))) * riemannZeta (m : ℂ) := by
  rw [polylogSym_def, inv_neg, inv_one, hodd.neg_one_pow, neg_one_mul, sub_neg_eq_add,
    polylog_nat_neg_one (by omega : 2 ≤ m)]
  ring

/-- For every integer `m ≥ 2`, `riemannZeta (m : ℂ)` has imaginary part zero. -/
theorem riemannZeta_nat_im_eq_zero {m : ℕ} (hm : 2 ≤ m) : (riemannZeta (m : ℂ)).im = 0 := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < m)]
  have hreal : (∑' n : ℕ, 1 / (n : ℂ) ^ m) = ((∑' n : ℕ, 1 / (n : ℝ) ^ m : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    push_cast
    rfl
  rw [hreal, Complex.ofReal_im]

end ValuesAtNegOne

end Papers.arxiv_2109_10136
