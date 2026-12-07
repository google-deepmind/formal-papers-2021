module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ScaledWrightMoments
public import Papers.arxiv_2102_10105.DiscreteMittagLeffler
public import Papers.arxiv_2102_10105.DiscreteScaledWright
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discrete Scaled Wright Series, Moments, and Subordination Identities

This module formalizes Proposition 4.3(iii), (iv), (ix), Remark 4.4 (Eq. (4.3)),
and geometric decay bounds for the discrete scaled Wright kernel of
Abadias, Alvarez, and Díaz (`arXiv:2102.10105v2`, `main.tex`,
lines 697–873), proved under standard Lean axioms.

## Main Declarations

* `Papers.«arxiv-2102.10105».hasSum_discreteScaledWright_subordination_exp` and
  `Papers.«arxiv-2102.10105».integral_exp_div_mul_pow_scaledWright_eq_tsum`:
  Proposition 4.3(iii), linking the Gamma-Laplace transform of `Real.scaledWright` to the
  exponential-Taylor discrete scaled Wright series.
* `Papers.«arxiv-2102.10105».exists_abs_discreteScaledWright_le_geom` and
  `Papers.«arxiv-2102.10105».summable_abs_discreteScaledWright_right`: geometric decay and
  absolute summability in `j` for `0 < h < 2 ^ ((1 - α)⁻¹)`.
* `Papers.«arxiv-2102.10105».hasSum_discreteScaledWright_mul_cesaroNumber` and
  `Papers.«arxiv-2102.10105».hasSum_discreteScaledWright_mul_cesaroNumberReal`:
  Proposition 4.3(ix) Cesàro moments in `j`.
* `Papers.«arxiv-2102.10105».hasSum_discreteScaledWright_one_sub` and
  `Papers.«arxiv-2102.10105».tsum_discreteScaledWright_one_sub`: Remark 4.4 unit-sum identity.
* `Papers.«arxiv-2102.10105».hasSum_discreteScaledWright_mul_inv_sub_pow` and
  `Papers.«arxiv-2102.10105».hasSum_discreteScaledWright_mul_inv_sub_pow_of_le_one`:
  Proposition 4.3(iv) resolvent-series relation to `discreteMittagLeffler`.

## Formalization Notes

* Proposition 4.3(iv), (ix) and Remark 4.4 (`main.tex:715, 735, 859–864`) require
  `|1 - h^{1-α}| < |1 - h λ|` (automatic for `0 < h ≤ 1`) and `0 < h < 2 ^ ((1 - α)⁻¹)`
  (`erratum_prop4_3_iv_large_step`, `erratum_prop4_3_ix_and_remark4_4_large_step`).
-/

public section

namespace Papers.arxiv_2102_10105

open Filter Topology MeasureTheory Set Metric
open scoped Real NNReal ENNReal

/-! ### Proposition 4.3(iii): Gamma-Laplace Subordination Series in `j` -/

private lemma cauchy_prod_discreteScaledWright {h α β : ℝ} (hh : 0 < h) (n : ℕ) (t : ℝ) (j : ℕ) :
    h ^ (β - 1) * ∑ i ∈ Finset.range (j + 1),
      (h ^ (-α * (i : ℝ)) * Ring.multichoose (β - α * (i : ℝ)) (n - 1) *
        ((-t) ^ i / (i.factorial : ℝ))) * ((t / h) ^ (j - i) / ((j - i).factorial : ℝ)) =
      discreteScaledWright h α β (n - 1) j * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ))) := by
  have hcoeff : ∀ i ∈ Finset.range (j + 1),
      (h ^ (-α * (i : ℝ)) * Ring.multichoose (β - α * (i : ℝ)) (n - 1) *
        ((-t) ^ i / (i.factorial : ℝ))) * ((t / h) ^ (j - i) / ((j - i).factorial : ℝ)) =
      (t ^ j / (h ^ j * (j.factorial : ℝ))) *
        ((j.choose i : ℝ) * (-1 : ℝ) ^ i * h ^ ((i : ℝ) - α * (i : ℝ)) *
          cesaroNumberReal (β - α * (i : ℝ)) (n - 1)) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac_i : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hfac_ji : ((j - i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (j - i).factorial_ne_zero
    have hfac_j : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hch : (j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ) =
        (j.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
    have hch_ne : (j.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hij).ne'
    have ht_pow : (-t) ^ i * t ^ (j - i) = (-1 : ℝ) ^ i * t ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hij]
    have hhj : h ^ j ≠ 0 := pow_ne_zero j hh.ne'
    have hhji : h ^ (j - i) ≠ 0 := pow_ne_zero (j - i) hh.ne'
    have hhi : h ^ i ≠ 0 := pow_ne_zero i hh.ne'
    have h1 : h ^ ((i : ℝ) - α * (i : ℝ)) = h ^ i * h ^ (-α * (i : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hh]; congr 1; ring
    have h2 : h ^ i * h ^ (j - i) = h ^ j := by rw [← pow_add, Nat.add_sub_of_le hij]
    rw [← cesaroNumberReal_def, div_pow]
    calc h ^ (-α * (i : ℝ)) * cesaroNumberReal (β - α * (i : ℝ)) (n - 1) *
          ((-t) ^ i / (i.factorial : ℝ)) * (t ^ (j - i) / h ^ (j - i) / ((j - i).factorial : ℝ))
        = (h ^ (-α * (i : ℝ)) * cesaroNumberReal (β - α * (i : ℝ)) (n - 1) *
            ((-t) ^ i * t ^ (j - i))) /
            ((i.factorial : ℝ) * ((j - i).factorial : ℝ) * h ^ (j - i)) := by ring
      _ = (h ^ (-α * (i : ℝ)) * cesaroNumberReal (β - α * (i : ℝ)) (n - 1) *
            ((-1 : ℝ) ^ i * t ^ j)) /
            ((i.factorial : ℝ) * ((j - i).factorial : ℝ) * h ^ (j - i)) := by rw [ht_pow]
      _ = t ^ j / (h ^ j * (j.factorial : ℝ)) *
            ((j.choose i : ℝ) * (-1 : ℝ) ^ i * h ^ ((i : ℝ) - α * (i : ℝ)) *
              cesaroNumberReal (β - α * (i : ℝ)) (n - 1)) := by
          rw [h1, ← h2, ← hch]; field_simp [hfac_i, hfac_ji, hhi, hhji, hch_ne]
  have hS : discreteScaledWright h α β (n - 1) j = h ^ β * ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * (-1 : ℝ) ^ i * h ^ ((i : ℝ) - α * (i : ℝ)) *
        cesaroNumberReal (β - α * (i : ℝ)) (n - 1) :=
    discreteScaledWright_eq_sum hh α β (n - 1) j
  have hβ_pow : h ^ (β - 1) = h ^ β * h⁻¹ := by
    rw [show β - 1 = β + (-1 : ℝ) by ring, Real.rpow_add hh, Real.rpow_neg_one]
  have hh0 : h ≠ 0 := hh.ne'
  have hhj : h ^ j ≠ 0 := pow_ne_zero j hh0
  have hfac_j : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hpre : h ^ (β - 1) * (t ^ j / (h ^ j * (j.factorial : ℝ))) =
      h ^ β * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ))) := by
    rw [hβ_pow, pow_succ h j]; field_simp [hh0, hhj, hfac_j]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum, hS, ← mul_assoc, hpre]
  ring

/-- Absolute summability of the subordination exponential series in Proposition 4.3(iii) for all
`0 < h`, `α β : ℝ`, `1 ≤ n`, and `t : ℝ`. -/
theorem summable_norm_discreteScaledWright_subordination_exp {h α β : ℝ} (hh : 0 < h)
    (n : ℕ) (t : ℝ) :
    Summable fun j : ℕ =>
      ‖Real.exp (-t / h) * (discreteScaledWright h α β (n - 1) j *
        (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ))))‖ := by
  let a : ℕ → ℝ := fun i =>
    h ^ (-α * (i : ℝ)) * Ring.multichoose (β - α * (i : ℝ)) (n - 1) *
      ((-t) ^ i / (i.factorial : ℝ))
  let b : ℕ → ℝ := fun k => (t / h) ^ k / (k.factorial : ℝ)
  have ha_norm : Summable fun i : ℕ => ‖a i‖ :=
    Real.summable_norm_multichoose_scaledWright_series hh β t (n - 1)
  have hb_norm : Summable fun k : ℕ => ‖b k‖ :=
    (Real.summable_pow_div_factorial |t / h|).congr fun k => by
      conv_rhs => dsimp only [b]; rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hs := ((summable_norm_sum_mul_range_of_summable_norm ha_norm hb_norm).mul_left
    (‖Real.exp (-t / h) * h ^ (β - 1)‖))
  refine hs.congr fun j => ?_
  dsimp only [a, b]
  rw [← norm_mul, mul_assoc (Real.exp (-t / h)), cauchy_prod_discreteScaledWright hh n t j]

/-- **Proposition 4.3(iii)** (`main.tex:710, 766–783`): for `0 < α < 1`,
`0 ≤ β`, `0 < h`, `1 ≤ n`, and `0 < t`,
`(h^n Γ(n))⁻¹ ∫_0^∞ e^{-s/h} s^{n-1} ψ_{α,β}(s, t) ds` is the `HasSum` of
`e^{-t/h} ∑_{j=0}^∞ φ^h_{α,β}(n - 1, j) t^j / (h^{j+1} j!)`. -/
theorem hasSum_discreteScaledWright_subordination_exp {h α β : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => Real.exp (-t / h) *
        (discreteScaledWright h α β (n - 1) j * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ)))))
      ((h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α β s t) := by
  let a : ℕ → ℝ := fun i =>
    h ^ (-α * (i : ℝ)) * Ring.multichoose (β - α * (i : ℝ)) (n - 1) *
      ((-t) ^ i / (i.factorial : ℝ))
  let b : ℕ → ℝ := fun k => (t / h) ^ k / (k.factorial : ℝ)
  have ha_norm : Summable fun i : ℕ => ‖a i‖ :=
    Real.summable_norm_multichoose_scaledWright_series hh β t (n - 1)
  have hb_norm : Summable fun k : ℕ => ‖b k‖ :=
    (Real.summable_pow_div_factorial |t / h|).congr fun k => by
      conv_rhs => dsimp only [b]; rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hb_sum : HasSum b (Real.exp (t / h)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (t / h)).hasSum
  have hprod := (hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm).mul_left
    (Real.exp (-t / h) * h ^ (β - 1))
  rw [hb_sum.tsum_eq] at hprod
  have hlhs : (fun j : ℕ => (Real.exp (-t / h) * h ^ (β - 1)) * ∑ i ∈ Finset.range (j + 1),
      a i * b (j - i)) = fun j : ℕ => Real.exp (-t / h) *
      (discreteScaledWright h α β (n - 1) j * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ)))) := by
    ext j; dsimp only [a, b]; rw [mul_assoc, cauchy_prod_discreteScaledWright hh n t j]
  have hrhs : (Real.exp (-t / h) * h ^ (β - 1)) * ((∑' i : ℕ, a i) * Real.exp (t / h)) =
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α β s t := by
    rw [Real.integral_exp_div_mul_pow_scaledWright hα0 hα1 hβ hh hn ht]
    have hexp : Real.exp (-t / h) * Real.exp (t / h) = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have hGn : Real.Gamma (n : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).ne'
    have hhpow : (h ^ n)⁻¹ * h ^ ((n : ℝ) + β - 1) = h ^ (β - 1) := by
      rw [← Real.rpow_natCast h n, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
      congr 1; ring
    calc (Real.exp (-t / h) * h ^ (β - 1)) * ((∑' i : ℕ, a i) * Real.exp (t / h))
        = (Real.exp (-t / h) * Real.exp (t / h)) * (h ^ (β - 1) * ∑' i : ℕ, a i) := by ring
      _ = h ^ (β - 1) * ∑' i : ℕ, a i := by rw [hexp, one_mul]
      _ = (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
            (h ^ ((n : ℝ) + β - 1) * Real.Gamma (n : ℝ) * ∑' i : ℕ, a i) := by
          rw [mul_inv, ← hhpow]; field_simp [hGn]
  exact hrhs ▸ hprod.congr_fun fun j => (congrFun hlhs j).symm

/-- `tsum` form of Proposition 4.3(iii):
`(h^n Γ(n))⁻¹ ∫_0^∞ e^{-s/h} s^{n-1} ψ_{α,β}(s, t) ds =
e^{-t/h} ∑' j, φ^h_{α,β}(n - 1, j) t^j / (h^{j+1} j!)`. -/
theorem integral_exp_div_mul_pow_scaledWright_eq_tsum {h α β : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α β s t =
      Real.exp (-t / h) * ∑' j : ℕ,
        discreteScaledWright h α β (n - 1) j * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ))) := by
  rw [← tsum_mul_left]
  exact (hasSum_discreteScaledWright_subordination_exp hh hα0 hα1 hβ hn ht).tsum_eq.symm

/-! ### Geometric Bound in `j`, Prop 4.3(ix), Remark 4.4, Prop 4.3(iv), and Errata -/

private lemma div_ofReal_cpow_of_ne_zero {u : ℂ} (hu : u ≠ 0) {h : ℝ} (hh : 0 < h) (s : ℂ) :
    (u / (h : ℂ)) ^ s = u ^ s / (h : ℂ) ^ s := by
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hne : ((h⁻¹ : ℝ) : ℂ) * u ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hh).ne') hu
  rw [show u / (h : ℂ) = ((h⁻¹ : ℝ) : ℂ) * u by push_cast; ring, Complex.cpow_def_of_ne_zero hne,
    Complex.log_ofReal_mul (inv_pos.mpr hh) hu, Real.log_inv, Complex.ofReal_neg, add_mul,
    neg_mul, Complex.exp_add, Complex.exp_neg, ← Complex.cpow_def_of_ne_zero hu,
    Complex.cpow_def_of_ne_zero hh_ne, Complex.ofReal_log hh.le, mul_comm, div_eq_mul_inv]

private lemma one_sub_mem_slitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre := Complex.re_le_norm z; rw [Complex.sub_re, Complex.one_re]; linarith

private lemma one_sub_div_mem_slitPlane_of_norm_lt_one {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) / (h : ℂ) ∈ Complex.slitPlane := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mem_slitPlane_iff]
  rcases Complex.mem_slitPlane_iff.mp (one_sub_mem_slitPlane_of_norm_lt_one hz) with hre | him
  · left; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hre (inv_pos.mpr hh)
  · right; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact mul_ne_zero him (inv_pos.mpr hh).ne'

private lemma abs_one_sub_rpow_lt_one_iff {h α : ℝ} (hh : 0 < h) (hα1 : α < 1) :
    |1 - h ^ (1 - α)| < 1 ↔ h < (2 : ℝ) ^ ((1 - α)⁻¹) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [abs_sub_lt_iff]; constructor
  · rintro ⟨_, h2⟩
    calc h = (h ^ (1 - α)) ^ (1 - α)⁻¹ := by
          rw [← Real.rpow_mul hh.le, mul_inv_cancel₀ h1α.ne', Real.rpow_one]
      _ < (2 : ℝ) ^ (1 - α)⁻¹ :=
          Real.rpow_lt_rpow (Real.rpow_pos_of_pos hh (1 - α)).le (by linarith) (inv_pos.mpr h1α)
  · intro hh2
    refine ⟨by linarith [Real.rpow_pos_of_pos hh (1 - α)], ?_⟩
    have hlt : h ^ (1 - α) < ((2 : ℝ) ^ (1 - α)⁻¹) ^ (1 - α) := Real.rpow_lt_rpow hh.le hh2 h1α
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ h1α.ne', Real.rpow_one] at hlt; linarith

private lemma continuousOn_cpow_div_ball {h : ℝ} (hh : 0 < h) (s : ℂ) :
    ContinuousOn (fun z : ℂ => ((1 - z) / (h : ℂ)) ^ s) (ball (0 : ℂ) 1) :=
  (ContinuousOn.div (continuousOn_const.sub continuousOn_id) continuousOn_const
    fun _ _ => Complex.ofReal_ne_zero.mpr hh.ne').cpow_const fun z hz =>
    one_sub_div_mem_slitPlane_of_norm_lt_one hh (by simpa [mem_ball, dist_zero_right] using hz)

private lemma continuousAt_cpow_div_zero {h : ℝ} (hh : 0 < h) (s : ℂ) :
    ContinuousAt (fun z : ℂ => ((1 - z) / (h : ℂ)) ^ s) 0 :=
  (continuousOn_cpow_div_ball hh s).continuousAt (ball_mem_nhds 0 zero_lt_one)

private lemma eventually_le_of_continuousAt_zero (f : ℂ → ℝ) (hf : ContinuousAt f 0) (q : ℝ)
    (hq : f 0 < q) : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → f z ≤ q := by
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hf (q - f 0) (sub_pos.mpr hq)
  refine ⟨δ, hδ0, fun z hz => ?_⟩
  have hd := hδ (by simpa [dist_zero_right] using hz)
  rw [Real.dist_eq] at hd; linarith [le_abs_self (f z - f 0)]

private lemma exists_max_norm_inv_cpow_div_sphere {h : ℝ} (hh : 0 < h) (s : ℂ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ sphere (0 : ℂ) r, ‖(((1 - z) / (h : ℂ)) ^ s)⁻¹‖ ≤ M := by
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hcont : ContinuousOn (fun z : ℂ => ((1 - z) / (h : ℂ)) ^ s) (sphere 0 r) :=
    (continuousOn_cpow_div_ball hh s).mono hsub
  have hne : ∀ z ∈ sphere (0 : ℂ) r, ((1 - z) / (h : ℂ)) ^ s ≠ 0 := fun z hz =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_norm_lt_one hh
        (by simpa [mem_ball, dist_zero_right] using hsub hz))))
  obtain ⟨z0, _, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
    ⟨(r : ℂ), by simp [Complex.norm_real, abs_of_pos hr0]⟩ (hcont.inv₀ hne).norm
  exact ⟨‖(((1 - z0) / (h : ℂ)) ^ s)⁻¹‖ + 1, by positivity,
    fun z hz => (hmax hz).trans (le_add_of_nonneg_right zero_le_one)⟩

private lemma exists_ball_norm_one_sub_mul_le {h α : ℝ} (hh : 0 < h) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) :
    ∃ r q : ℝ, 0 < r ∧ r < 1 / 2 ∧ 0 < q ∧ q < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) r, ‖1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)‖ ≤ q := by
  have habs : |1 - h ^ (1 - α)| < 1 := (abs_one_sub_rpow_lt_one_iff hh hα1).mpr hh2
  let q : ℝ := (|1 - h ^ (1 - α)| + 1) / 2
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt : q < 1 := by dsimp [q]; linarith
  let F : ℂ → ℝ := fun z => ‖1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)‖
  have hF0 : F 0 = |1 - h ^ (1 - α)| := by
    dsimp [F]
    rw [sub_zero, one_div, ← Complex.ofReal_inv, ← Complex.ofReal_cpow (inv_pos.mpr hh).le α,
      ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.inv_rpow hh.le,
      show h * (h ^ α)⁻¹ = h ^ (1 - α) by rw [Real.rpow_sub hh, Real.rpow_one, div_eq_mul_inv]]
  have hcF : ContinuousAt F 0 :=
    (continuousAt_const.sub (continuousAt_const.mul (continuousAt_cpow_div_zero hh _))).norm
  obtain ⟨δ, hδ0, hδ⟩ :=
    eventually_le_of_continuousAt_zero F hcF q (by rw [hF0]; dsimp [q]; linarith)
  exact ⟨min (δ / 2) (1 / 4), q, lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), hq_pos, hq_lt, fun z hz => hδ z
      ((dist_zero_right z ▸ mem_closedBall.mp hz).trans_lt
        ((min_le_left _ _).trans_lt (by linarith)))⟩

private lemma hasSum_two_pi_i_inv_circleIntegral_of_norm_le {r : ℝ} (hr : 0 < r)
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hF_cont : ∀ j : ℕ, ContinuousOn (F j) (sphere 0 r))
    (hF_le : ∀ j : ℕ, ∀ z ∈ sphere (0 : ℂ) r, ‖F j z‖ ≤ u j)
    (hsum : ∀ z ∈ sphere (0 : ℂ) r, HasSum (fun j : ℕ => F j z) (G z)) :
    HasSum (fun j : ℕ => (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), F j z))
      ((2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), G z)) := by
  have hunif : TendstoUniformlyOn (fun N z => ∑ j ∈ Finset.range N, F j z) G atTop (sphere 0 r) :=
    (tendstoUniformlyOn_tsum_nat (f := F) hu hF_le).congr_right fun z hz => (hsum z hz).tsum_eq
  have hpart_cont : ∀ᶠ N in atTop,
      ContinuousOn (fun z => ∑ j ∈ Finset.range N, F j z) (sphere 0 r) :=
    Eventually.of_forall fun N => by
      induction N with
      | zero => simp [continuousOn_const]
      | succ N ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hF_cont N)
  have heq :
      (fun N : ℕ => ∑ j ∈ Finset.range N, (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), F j z) =
      fun N => (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), ∑ j ∈ Finset.range N, F j z := by
    ext N; rw [← Finset.mul_sum, circleIntegral.integral_fun_sum fun j _ =>
      (hF_cont j).circleIntegrable hr.le]
  have hs_norm : Summable (fun j : ℕ => ‖(2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), F j z‖) := by
    refine (hu.mul_left r).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    simpa only [smul_eq_mul] using
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le (hF_le j)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs_norm, heq]
  exact tendsto_const_nhds.mul (hunif.tendsto_circleIntegral_of_continuousOn hr.le hpart_cont)

/-- Geometric bound in `j` for `discreteScaledWright h α β n j` (`0 < α < 1`,
`0 < h < 2^((1-α)⁻¹)`). -/
theorem exists_abs_discreteScaledWright_le_geom {h α : ℝ} (hh : 0 < h) (_hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (β : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ q ∈ Ioo (0 : ℝ) 1,
      ∀ j : ℕ, |discreteScaledWright h α β n j| ≤ C * q ^ j := by
  obtain ⟨r, q, hr0, hr_half, hq0, hq1, hball⟩ := exists_ball_norm_one_sub_mul_le hh hα1 hh2
  obtain ⟨M, hM, hM_le⟩ := exists_max_norm_inv_cpow_div_sphere hh (β : ℂ) hr0 (by linarith)
  refine ⟨r * (r⁻¹ ^ (n + 1) * M), by positivity, q, ⟨hq0, hq1⟩, fun j => ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    ← circleIntegral_discreteScaledWrightIntegrand hh α β n j ⟨hr0, by linarith⟩]
  have hbd : ∀ z ∈ sphere (0 : ℂ) r,
      ‖z⁻¹ ^ (n + 1) * discreteScaledWrightIntegrand h α β j z‖ ≤ (r⁻¹ ^ (n + 1) * M) * q ^ j :=
    fun z hz => by
      have hz_norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      rw [discreteScaledWrightIntegrand_apply, norm_mul, norm_pow, norm_inv, hz_norm,
        div_eq_mul_inv, norm_mul, norm_pow]
      calc (r⁻¹) ^ (n + 1) * (‖1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)‖ ^ j *
            ‖(((1 - z) / (h : ℂ)) ^ (β : ℂ))⁻¹‖)
          ≤ (r⁻¹) ^ (n + 1) * (q ^ j * M) := by
            gcongr; exacts [hball z (by rw [mem_closedBall, dist_zero_right, hz_norm]), hM_le z hz]
        _ = (r⁻¹ ^ (n + 1) * M) * q ^ j := by ring
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr0.le hbd
  simpa only [smul_eq_mul] using hci.trans_eq (by ring)

/-- Absolute summability of `j ↦ φ^h_{α,β}(n, j)` for `0 < α < 1` and `0 < h < 2^((1-α)⁻¹)`. -/
theorem summable_abs_discreteScaledWright_right {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (β : ℝ) (n : ℕ) :
    Summable (fun j : ℕ => |discreteScaledWright h α β n j|) := by
  obtain ⟨C, _, q, ⟨hq0, hq1⟩, hbd⟩ := exists_abs_discreteScaledWright_le_geom hh hα0 hα1 hh2 β n
  exact ((summable_geometric_of_lt_one hq0.le hq1).mul_left C).of_nonneg_of_le
    (fun _ => abs_nonneg _) hbd

private lemma summable_norm_cesaroNumber_mul_geom (γ : ℂ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun j : ℕ => ‖cesaroNumber γ j‖ * q ^ j) := by
  set p : ℝ := (q + 1) / 2
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hdiv : Tendsto (fun j : ℕ => ‖γ + (j : ℂ)‖ / ((j : ℝ) + 1)) atTop (𝓝 1) := by
    have hsub : ∀ᶠ j : ℕ in atTop,
        |‖γ + (j : ℂ)‖ / ((j : ℝ) + 1) - 1| ≤ (‖γ‖ + 1) / ((j : ℝ) + 1) := by
      filter_upwards with j
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hu : ‖γ + (j : ℂ)‖ ≤ (j : ℝ) + ‖γ‖ :=
        (norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast, add_comm])
      have hl : (j : ℝ) - ‖γ‖ ≤ ‖γ + (j : ℂ)‖ := by
        have h := norm_sub_norm_le (j : ℂ) (-γ)
        simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at h; rwa [add_comm] at h
      rw [abs_le]; constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hj1]
        calc (-((‖γ‖ + 1) / ((j : ℝ) + 1)) + 1) * ((j : ℝ) + 1)
            = (j : ℝ) - ‖γ‖ := by field_simp; ring
          _ ≤ ‖γ + (j : ℂ)‖ := hl
      · rw [sub_le_iff_le_add, div_le_iff₀ hj1]
        calc ‖γ + (j : ℂ)‖ ≤ (j : ℝ) + ‖γ‖ := hu
          _ ≤ ((‖γ‖ + 1) / ((j : ℝ) + 1) + 1) * ((j : ℝ) + 1) := by
              field_simp; linarith [norm_nonneg γ]
    have hto0 : Tendsto (fun j : ℕ => (‖γ‖ + 1) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (squeeze_zero_norm' hsub hto0).add_const (1 : ℝ)
  have hlim : Tendsto (fun j : ℕ => ‖γ + (j : ℂ)‖ / ((j : ℝ) + 1) * q) atTop (𝓝 q) := by
    simpa using hdiv.mul_const q
  refine summable_of_ratio_norm_eventually_le hp1 ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by dsimp [p]; linarith : q < p))] with j hj
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), cesaroNumber_succ,
    norm_mul, norm_div, show ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ], pow_succ q j]
  calc ‖γ + (j : ℂ)‖ / ((j : ℝ) + 1) * ‖cesaroNumber γ j‖ * (q ^ j * q)
      = (‖γ + (j : ℂ)‖ / ((j : ℝ) + 1) * q) * (‖cesaroNumber γ j‖ * q ^ j) := by ring
    _ ≤ p * (‖cesaroNumber γ j‖ * q ^ j) := mul_le_mul_of_nonneg_right hj.le (by positivity)

private lemma cpow_ofReal_mul_of_re_pos {w : ℂ} (hw : 0 < w.re) {α : ℝ} (_hα0 : 0 < α)
    (_hα1 : α < 1) (γ : ℂ) : (w ^ (α : ℂ)) ^ γ = w ^ ((α : ℂ) * γ) := by
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have him : (Complex.log w * (α : ℂ)).im = w.arg * α := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.log_im]; ring
  exact (Complex.cpow_mul γ (him ▸ by nlinarith [Real.pi_pos, (abs_lt.mp harg).1])
    (him ▸ by nlinarith [Real.pi_pos, (abs_lt.mp harg).2])).symm

/-- **Proposition 4.3(ix)** (complex version, `main.tex:735, 843–848`, with `0 < h < 2^((1-α)⁻¹)`):
`∑_{j=0}^∞ φ^h_{α,β}(n, j) k^γ(j) = h^{β + γ(α - 1)} k^{β + γ α}(n)`. -/
theorem hasSum_discreteScaledWright_mul_cesaroNumber {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (β : ℝ) (γ : ℂ) (n : ℕ) :
    HasSum (fun j : ℕ => (discreteScaledWright h α β n j : ℂ) * cesaroNumber γ j)
      (((h ^ (β : ℂ)) * (h : ℂ) ^ (γ * ((α - 1 : ℝ) : ℂ))) *
        cesaroNumber ((β : ℂ) + γ * (α : ℂ)) n) := by
  obtain ⟨r, q, hr0, hr_half, hq0, hq1, hball⟩ := exists_ball_norm_one_sub_mul_le hh hα1 hh2
  have hr1 : r < 1 := by linarith
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hz0 : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 =>
    hr0.ne (by rw [← mem_sphere_zero_iff_norm.mp hz, h0, norm_zero])
  have hcont_den := (continuousOn_cpow_div_ball hh (β : ℂ)).mono hsub
  have hne_den : ∀ z ∈ sphere (0 : ℂ) r, ((1 - z) / (h : ℂ)) ^ (β : ℂ) ≠ 0 := fun z hz =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_norm_lt_one hh
        (by simpa [mem_ball, dist_zero_right] using hsub hz))))
  obtain ⟨M, hM, hM_le⟩ := exists_max_norm_inv_cpow_div_sphere hh (β : ℂ) hr0 hr1
  let C0 : ℂ := (h : ℂ) ^ (β : ℂ) * (h : ℂ) ^ (γ * ((α - 1 : ℝ) : ℂ))
  let w : ℂ → ℂ := fun z => 1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)
  let F : ℕ → ℂ → ℂ := fun j z =>
    cesaroNumber γ j * (z⁻¹ ^ (n + 1) * discreteScaledWrightIntegrand h α β j z)
  let G : ℂ → ℂ := fun z => C0 * (z⁻¹ ^ (n + 1) * (1 / (1 - z) ^ ((β : ℂ) + γ * (α : ℂ))))
  have hu : Summable (fun j : ℕ => ‖cesaroNumber γ j‖ * (r⁻¹ ^ (n + 1) * M) * q ^ j) := by
    simpa [mul_assoc, mul_left_comm] using
      (summable_norm_cesaroNumber_mul_geom γ hq0.le hq1).mul_left (r⁻¹ ^ (n + 1) * M)
  have hF_cont : ∀ j : ℕ, ContinuousOn (F j) (sphere 0 r) := fun j => by
    simp only [F, discreteScaledWrightIntegrand_def]
    exact continuousOn_const.mul (((continuousOn_id.inv₀ hz0).pow (n + 1)).mul
      (((continuousOn_const.sub (continuousOn_const.mul
        ((continuousOn_cpow_div_ball hh (α : ℂ)).mono hsub))).pow j).div hcont_den hne_den))
  have hF_le : ∀ j : ℕ, ∀ z ∈ sphere (0 : ℂ) r,
      ‖F j z‖ ≤ ‖cesaroNumber γ j‖ * (r⁻¹ ^ (n + 1) * M) * q ^ j := fun j z hz => by
    have hz_norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    dsimp [F]
    rw [discreteScaledWrightIntegrand_apply, norm_mul, norm_mul, norm_pow, norm_inv, hz_norm,
      div_eq_mul_inv, norm_mul, norm_pow]
    calc ‖cesaroNumber γ j‖ * ((r⁻¹) ^ (n + 1) *
          (‖1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)‖ ^ j *
            ‖(((1 - z) / (h : ℂ)) ^ (β : ℂ))⁻¹‖))
        ≤ ‖cesaroNumber γ j‖ * ((r⁻¹) ^ (n + 1) * (q ^ j * M)) := by
          gcongr; exacts [hball z (by rw [mem_closedBall, dist_zero_right, hz_norm]), hM_le z hz]
      _ = ‖cesaroNumber γ j‖ * (r⁻¹ ^ (n + 1) * M) * q ^ j := by ring
  have hsum : ∀ z ∈ sphere (0 : ℂ) r, HasSum (fun j : ℕ => F j z) (G z) := fun z hz => by
    have hz_norm : ‖z‖ < 1 := by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr1
    have hw_lt : ‖w z‖ < 1 := (hball z (by rw [mem_closedBall, dist_zero_right,
      mem_sphere_zero_iff_norm.mp hz])).trans_lt hq1
    have hs_ces := (hasSum_cesaroNumber_mul_pow (α := γ) hw_lt).mul_left
      (z⁻¹ ^ (n + 1) / ((1 - z) / (h : ℂ)) ^ (β : ℂ))
    have hterm : (fun j : ℕ => (z⁻¹ ^ (n + 1) / ((1 - z) / (h : ℂ)) ^ (β : ℂ)) *
        (cesaroNumber γ j * w z ^ j)) = fun j => F j z := by
      ext j; dsimp [F, w]; simp only [discreteScaledWrightIntegrand_apply]; ring
    have hre1 : 0 < (1 - z).re := by
      have := Complex.re_le_norm z; rw [Complex.sub_re, Complex.one_re]; linarith
    have hu1 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz_norm)
    have hlim : (z⁻¹ ^ (n + 1) / ((1 - z) / (h : ℂ)) ^ (β : ℂ)) * (1 / (1 - w z) ^ γ) = G z := by
      rw [show 1 - w z = (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ) by dsimp [w]; ring,
        div_ofReal_cpow_of_ne_zero hu1 hh (α : ℂ), div_ofReal_cpow_of_ne_zero hu1 hh (β : ℂ)]
      have hu_α : (1 - z) ^ (α : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hu1)
      have hh_pos : 0 < h ^ (1 - α) := Real.rpow_pos_of_pos hh (1 - α)
      have ha_ne : ((h ^ (1 - α) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
      have hmul_c : (h : ℂ) * ((1 - z) ^ (α : ℂ) / (h : ℂ) ^ (α : ℂ)) =
          ((h ^ (1 - α) : ℝ) : ℂ) * (1 - z) ^ (α : ℂ) := by
        rw [← Complex.ofReal_cpow hh.le α, ← show h * (h ^ α)⁻¹ = h ^ (1 - α) by
          rw [Real.rpow_sub hh, Real.rpow_one, div_eq_mul_inv]]; push_cast; ring
      have hpow_mul : (((h ^ (1 - α) : ℝ) : ℂ) * (1 - z) ^ (α : ℂ)) ^ γ =
          (h : ℂ) ^ (((1 - α : ℝ) : ℂ) * γ) * (1 - z) ^ ((α : ℂ) * γ) := by
        rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hu_α),
          Complex.log_ofReal_mul hh_pos hu_α, add_mul, Complex.exp_add,
          ← Complex.cpow_def_of_ne_zero hu_α, Real.log_rpow hh, Complex.ofReal_mul,
          Complex.ofReal_log hh.le, mul_comm ((1 - α : ℝ) : ℂ), mul_assoc,
          ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne'),
          cpow_ofReal_mul_of_re_pos hre1 hα0 hα1 γ]
      have h_neg1 : ((h : ℂ) ^ (((1 - α : ℝ) : ℂ) * γ))⁻¹ =
          (h : ℂ) ^ (γ * ((α - 1 : ℝ) : ℂ)) := by
        rw [← Complex.cpow_neg]; congr 1; push_cast; ring
      have h_prod : (1 - z) ^ (β : ℂ) * (1 - z) ^ ((α : ℂ) * γ) =
          (1 - z) ^ ((β : ℂ) + γ * (α : ℂ)) := by
        rw [← Complex.cpow_add _ _ hu1]; congr 1; ring
      rw [hmul_c, hpow_mul, mul_comm (α : ℂ) γ]; dsimp [G, C0]
      have hhβ_ne : (h : ℂ) ^ (β : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hh.ne'))
      have hhγ_ne : (h : ℂ) ^ (((1 - α : ℝ) : ℂ) * γ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hh.ne'))
      have huzβ : (1 - z) ^ (β : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hu1)
      have huzγ : (1 - z) ^ (γ * (α : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hu1)
      have huzs : (1 - z) ^ ((β : ℂ) + γ * (α : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hu1)
      rw [← h_neg1, ← h_prod]; field_simp [hhβ_ne, hhγ_ne, huzβ, huzγ, huzs]
    rw [hterm, hlim] at hs_ces; exact hs_ces
  have hs_int := hasSum_two_pi_i_inv_circleIntegral_of_norm_le hr0 hu hF_cont hF_le hsum
  have hLHS : (fun j : ℕ => (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), F j z)) =
      fun j => (discreteScaledWright h α β n j : ℂ) * cesaroNumber γ j := by
    ext j; dsimp [F]
    rw [circleIntegral.integral_const_mul, mul_left_comm (2 * Real.pi * Complex.I)⁻¹,
      circleIntegral_discreteScaledWrightIntegrand hh α β n j ⟨hr0, hr1⟩, mul_comm]
  have hRHS : (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), G z) =
      C0 * cesaroNumber ((β : ℂ) + γ * (α : ℂ)) n := by
    dsimp [G]; rw [circleIntegral.integral_const_mul, mul_left_comm (2 * Real.pi * Complex.I)⁻¹,
      circleIntegral_inv_pow_one_div_one_sub_cpow ((β : ℂ) + γ * (α : ℂ)) n ⟨hr0, hr1⟩]
  rw [hLHS, hRHS] at hs_int; simpa [C0, ← Complex.ofReal_cpow hh.le β] using hs_int

/-- **Proposition 4.3(ix)** (real version, `main.tex:735`): for `0 < α < 1`, `0 < h < 2^((1-α)⁻¹)`,
and `β γ : ℝ`, `∑_{j=0}^∞ φ^h_{α,β}(n, j) k^γ(j) = h^{β + γ(α - 1)} k^{β + γ α}(n)`. -/
theorem hasSum_discreteScaledWright_mul_cesaroNumberReal {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (β γ : ℝ) (n : ℕ) :
    HasSum (fun j : ℕ => discreteScaledWright h α β n j * cesaroNumberReal γ j)
      (h ^ (β + γ * (α - 1)) * cesaroNumberReal (β + γ * α) n) := by
  have hc := hasSum_discreteScaledWright_mul_cesaroNumber hh hα0 hα1 hh2 β (γ : ℂ) n
  have hcast_l : (fun j : ℕ => (discreteScaledWright h α β n j : ℂ) * cesaroNumber (γ : ℂ) j) =
      fun j => ((discreteScaledWright h α β n j * cesaroNumberReal γ j : ℝ) : ℂ) := by
    ext j; rw [← ofReal_cesaroNumber, ← Complex.ofReal_mul]
  have hcast_r : (((h ^ (β : ℂ)) * (h : ℂ) ^ ((γ : ℂ) * ((α - 1 : ℝ) : ℂ))) *
        cesaroNumber ((β : ℂ) + (γ : ℂ) * (α : ℂ)) n) =
      ((h ^ (β + γ * (α - 1)) * cesaroNumberReal (β + γ * α) n : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hh.ne'),
      show (β : ℂ) + (γ : ℂ) * ((α - 1 : ℝ) : ℂ) = ((β + γ * (α - 1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hh.le,
      show ((β : ℂ) + (γ : ℂ) * (α : ℂ)) = ((β + γ * α : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cesaroNumber, ← Complex.ofReal_mul]
  rw [hcast_l, hcast_r] at hc; exact Complex.hasSum_ofReal.mp hc

/-- **Remark 4.4** (Eq. (4.3), `main.tex:859–864`): for `0 < α < 1`,
`0 < h < 2 ^ ((1 - α)⁻¹)`, and `1 ≤ n`, `∑_{j=0}^∞ φ^h_{α,1-α}(n - 1, j) = 1`. -/
theorem hasSum_discreteScaledWright_one_sub {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    HasSum (fun j : ℕ => discreteScaledWright h α (1 - α) (n - 1) j) 1 := by
  simpa [cesaroNumberReal_one_left] using
    hasSum_discreteScaledWright_mul_cesaroNumberReal hh hα0 hα1 hh2 (1 - α) 1 (n - 1)

/-- `tsum` form of Remark 4.4 (Eq. (4.3)): `∑' j : ℕ, φ^h_{α,1-α}(n - 1, j) = 1`. -/
theorem tsum_discreteScaledWright_one_sub {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    ∑' j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j = 1 :=
  (hasSum_discreteScaledWright_one_sub hh hα0 hα1 hh2 n).tsum_eq

/-- **Proposition 4.3(iv)** (`main.tex:715`, repaired with
`|1 - h^{1-α}| < ‖1 - h λ‖`): for `0 < α < 1`, `0 < h`, `1 ≤ n`, `‖lam‖ < h ^ (-α)`, and
`|1 - h^{1-α}| < ‖1 - h λ‖`,
`∑_{j=1}^∞ φ^h_{α,β}(n - 1, j - 1) h^{-j} (h⁻¹ - λ)^{-j} = h⁻¹ \mathcal{E}^h_{α,α+β}(λ, n)`. -/
theorem hasSum_discreteScaledWright_mul_inv_sub_pow {h α : ℝ} (hh : 0 < h) (_hα0 : 0 < α)
    (_hα1 : α < 1) (β : ℝ) {n : ℕ} (_hn : 1 ≤ n) {lam : ℂ} (hlam : ‖lam‖ < h ^ (-α))
    (hdom : |1 - h ^ (1 - α)| < ‖1 - (h : ℂ) * lam‖) :
    HasSum (fun j : ℕ => (discreteScaledWright h α β (n - 1) j : ℂ) *
      ((h : ℂ) ^ (j + 1))⁻¹ * (((h : ℂ)⁻¹ - lam) ^ (j + 1))⁻¹)
      ((h : ℂ)⁻¹ * discreteMittagLeffler h α (α + β) lam n) := by
  have h1lam_pos : 0 < ‖1 - (h : ℂ) * lam‖ := (abs_nonneg _).trans_lt hdom
  have h1lam_ne : 1 - (h : ℂ) * lam ≠ 0 := norm_ne_zero_iff.mp h1lam_pos.ne'
  let q1 : ℝ := (|1 - h ^ (1 - α)| / ‖1 - (h : ℂ) * lam‖ + 1) / 2
  have hq1_lt : q1 < 1 := by dsimp [q1]; linarith [(div_lt_one h1lam_pos).mpr hdom]
  have hq1_pos : 0 < q1 := by dsimp [q1]; positivity
  let q2 : ℝ := (‖lam‖ * h ^ α + 1) / 2
  have hlam_r : ‖lam‖ * h ^ α < 1 := by
    have hαp : 0 < h ^ α := Real.rpow_pos_of_pos hh α
    calc ‖lam‖ * h ^ α < h ^ (-α) * h ^ α := by gcongr
      _ = 1 := by rw [← Real.rpow_add hh]; simp
  have hq2_lt : q2 < 1 := by dsimp [q2]; linarith
  have hq2_pos : 0 < q2 := by dsimp [q2]; positivity
  let f1 : ℂ → ℝ := fun z => ‖(1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)) / (1 - (h : ℂ) * lam)‖
  let f2 : ℂ → ℝ := fun z => ‖lam / ((1 - z) / (h : ℂ)) ^ (α : ℂ)‖
  have hf1_0 : f1 0 = |1 - h ^ (1 - α)| / ‖1 - (h : ℂ) * lam‖ := by
    dsimp [f1]; rw [norm_div, sub_zero, one_div, ← Complex.ofReal_inv,
      ← Complex.ofReal_cpow (inv_pos.mpr hh).le α, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.inv_rpow hh.le,
      show h * (h ^ α)⁻¹ = h ^ (1 - α) by rw [Real.rpow_sub hh, Real.rpow_one, div_eq_mul_inv]]
  have hf2_0 : f2 0 = ‖lam‖ * h ^ α := by
    dsimp [f2]; rw [norm_div, sub_zero, one_div, ← Complex.ofReal_inv,
      ← Complex.ofReal_cpow (inv_pos.mpr hh).le α, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (inv_pos.mpr hh).le _), Real.inv_rpow hh.le,
      div_inv_eq_mul]
  have hdiv0_ne : ((1 - (0 : ℂ)) / (h : ℂ)) ^ (α : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_norm_lt_one hh (by simp))))
  have hc1 : ContinuousAt f1 0 :=
    ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_cpow_div_zero hh _))).div_const
      _).norm
  have hc2 : ContinuousAt f2 0 :=
    (continuousAt_const.div (continuousAt_cpow_div_zero hh _) hdiv0_ne).norm
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := eventually_le_of_continuousAt_zero f1 hc1 q1
    (by rw [hf1_0]; dsimp [q1]; have := (div_lt_one h1lam_pos).mpr hdom; linarith)
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := eventually_le_of_continuousAt_zero f2 hc2 q2
    (by rw [hf2_0]; dsimp [q2]; linarith)
  set r : ℝ := min (min (δ1 / 2) (δ2 / 2)) (1 / 4)
  have hr0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hz0 : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 =>
    hr0.ne (by rw [← mem_sphere_zero_iff_norm.mp hz, h0, norm_zero])
  have hbd1 : ∀ z ∈ sphere (0 : ℂ) r, f1 z ≤ q1 := fun z hz => hδ1 z (by
    rw [mem_sphere_zero_iff_norm.mp hz]
    exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have hbd2 : ∀ z ∈ sphere (0 : ℂ) r, f2 z ≤ q2 := fun z hz => hδ2 z (by
    rw [mem_sphere_zero_iff_norm.mp hz]
    exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have hcont_den := (continuousOn_cpow_div_ball hh (β : ℂ)).mono hsub
  have hcont_α := (continuousOn_cpow_div_ball hh (α : ℂ)).mono hsub
  have hcont_αβ := (continuousOn_cpow_div_ball hh ((α + β : ℝ) : ℂ)).mono hsub
  have hne_c : ∀ s : ℂ, ∀ z ∈ sphere (0 : ℂ) r, ((1 - z) / (h : ℂ)) ^ s ≠ 0 := fun s z hz =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_norm_lt_one hh
        (by simpa [mem_ball, dist_zero_right] using hsub hz))))
  obtain ⟨M1, _, hM1_le⟩ := exists_max_norm_inv_cpow_div_sphere hh (β : ℂ) hr0 hr1
  obtain ⟨M2, _, hM2_le⟩ := exists_max_norm_inv_cpow_div_sphere hh ((α + β : ℝ) : ℂ) hr0 hr1
  have hinv_h : ∀ j : ℕ, ((h : ℂ) ^ (j + 1))⁻¹ * (((h : ℂ)⁻¹ - lam) ^ (j + 1))⁻¹ =
      (1 - (h : ℂ) * lam)⁻¹ ^ (j + 1) := fun j => by
    rw [← mul_inv, ← mul_pow, mul_sub, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'), inv_pow]
  let w : ℂ → ℂ := fun z => (1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)) / (1 - (h : ℂ) * lam)
  let F : ℕ → ℂ → ℂ := fun j z => (z⁻¹ ^ ((n - 1) + 1) * discreteScaledWrightIntegrand h α β j z) *
      (1 - (h : ℂ) * lam)⁻¹ ^ (j + 1)
  let G : ℂ → ℂ := fun z => z⁻¹ ^ ((n - 1) + 1) * ((h : ℂ)⁻¹ /
    (((1 - z) / (h : ℂ)) ^ ((α + β : ℝ) : ℂ) * (1 - lam / ((1 - z) / (h : ℂ)) ^ (α : ℂ))))
  have hF_cont : ∀ j : ℕ, ContinuousOn (F j) (sphere 0 r) := fun j => by
    simp only [F, discreteScaledWrightIntegrand_def]
    exact (((continuousOn_id.inv₀ hz0).pow ((n - 1) + 1)).mul
      (((continuousOn_const.sub (continuousOn_const.mul hcont_α)).pow j).div
        hcont_den (hne_c (β : ℂ)))).mul continuousOn_const
  have hF_le : ∀ j : ℕ, ∀ z ∈ sphere (0 : ℂ) r,
      ‖F j z‖ ≤ (r⁻¹ ^ ((n - 1) + 1) * M1 * ‖1 - (h : ℂ) * lam‖⁻¹) * q1 ^ j := fun j z hz => by
    have hz_norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hq1_bd : ‖1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)‖ * ‖1 - (h : ℂ) * lam‖⁻¹ ≤ q1 := by
      simpa [f1, norm_div, div_eq_mul_inv] using hbd1 z hz
    dsimp [F]; rw [discreteScaledWrightIntegrand_apply, norm_mul, norm_mul, norm_pow, norm_inv,
      hz_norm, div_eq_mul_inv, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv]
    calc r⁻¹ ^ ((n - 1) + 1) * (‖1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)‖ ^ j *
          ‖((1 - z) / (h : ℂ)) ^ (β : ℂ)‖⁻¹) * ‖1 - (h : ℂ) * lam‖⁻¹ ^ (j + 1)
        = (r⁻¹ ^ ((n - 1) + 1) * ‖(((1 - z) / (h : ℂ)) ^ (β : ℂ))⁻¹‖ * ‖1 - (h : ℂ) * lam‖⁻¹) *
            (‖1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)‖ * ‖1 - (h : ℂ) * lam‖⁻¹) ^ j := by
          rw [norm_inv, pow_succ, mul_pow]; ring
      _ ≤ (r⁻¹ ^ ((n - 1) + 1) * M1 * ‖1 - (h : ℂ) * lam‖⁻¹) * q1 ^ j := by
          gcongr; exact hM1_le z hz
  have hsum_j : ∀ z ∈ sphere (0 : ℂ) r, HasSum (fun j : ℕ => F j z) (G z) := fun z hz => by
    have hs_geom := (hasSum_geometric_of_norm_lt_one ((hbd1 z hz).trans_lt hq1_lt)).mul_left
      (z⁻¹ ^ ((n - 1) + 1) * (1 - (h : ℂ) * lam)⁻¹ / ((1 - z) / (h : ℂ)) ^ (β : ℂ))
    have hterm : (fun j : ℕ => (z⁻¹ ^ ((n - 1) + 1) * (1 - (h : ℂ) * lam)⁻¹ /
        ((1 - z) / (h : ℂ)) ^ (β : ℂ)) * w z ^ j) = fun j => F j z := by
      ext j; dsimp [F, w]
      simp only [discreteScaledWrightIntegrand_apply]; rw [div_pow, pow_succ]; ring
    have hne_a := hne_c (α : ℂ) z hz; have hne_b := hne_c (β : ℂ) z hz
    have hne_ab := hne_c ((α + β : ℝ) : ℂ) z hz
    have hsp : (1 - z) / (h : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_div_mem_slitPlane_of_norm_lt_one hh
        (by simpa [mem_ball, dist_zero_right] using hsub hz))
    have hcp : ((1 - z) / (h : ℂ)) ^ (α : ℂ) * ((1 - z) / (h : ℂ)) ^ (β : ℂ) =
        ((1 - z) / (h : ℂ)) ^ ((α + β : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hsp, Complex.ofReal_add]
    have h1w : 1 - w z = ((h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ) *
        (1 - lam / ((1 - z) / (h : ℂ)) ^ (α : ℂ))) / (1 - (h : ℂ) * lam) := by
      dsimp [w]; field_simp [h1lam_ne, hne_a]; ring
    have h1lam_div : 1 - lam / ((1 - z) / (h : ℂ)) ^ (α : ℂ) ≠ 0 := fun h0 => by
      have : f2 z = 1 := by
        dsimp [f2]; rw [show lam / ((1 - z) / (h : ℂ)) ^ (α : ℂ) = 1 from
          (sub_eq_zero.mp h0).symm, norm_one]
      linarith [hbd2 z hz]
    have hlim : (z⁻¹ ^ ((n - 1) + 1) * (1 - (h : ℂ) * lam)⁻¹ / ((1 - z) / (h : ℂ)) ^ (β : ℂ)) *
        (1 - w z)⁻¹ = G z := by
      rw [h1w, inv_div]; dsimp [G]
      field_simp [h1lam_ne, hne_a, hne_b, hne_ab, h1lam_div, Complex.ofReal_ne_zero.mpr hh.ne']
      rw [← hcp]; ring
    rw [hterm, hlim] at hs_geom; exact hs_geom
  have hs_int1 := hasSum_two_pi_i_inv_circleIntegral_of_norm_le hr0
    ((summable_geometric_of_lt_one hq1_pos.le hq1_lt).mul_left _) hF_cont hF_le hsum_j
  let H : ℕ → ℂ → ℂ := fun k z => (h : ℂ)⁻¹ * (z⁻¹ ^ ((n - 1) + 1) *
    (1 / ((1 - z) / (h : ℂ)) ^ ((α + β : ℝ) : ℂ)) * (lam / ((1 - z) / (h : ℂ)) ^ (α : ℂ)) ^ k)
  have hH_cont : ∀ k : ℕ, ContinuousOn (H k) (sphere 0 r) := fun k =>
    continuousOn_const.mul ((((continuousOn_id.inv₀ hz0).pow ((n - 1) + 1)).mul
      (continuousOn_const.div hcont_αβ (hne_c ((α + β : ℝ) : ℂ)))).mul
      ((continuousOn_const.div hcont_α (hne_c (α : ℂ))).pow k))
  have hH_le : ∀ k : ℕ, ∀ z ∈ sphere (0 : ℂ) r,
      ‖H k z‖ ≤ (h⁻¹ * r⁻¹ ^ ((n - 1) + 1) * M2) * q2 ^ k := fun k z hz => by
    have hz_norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    dsimp [H]; rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hh.le, norm_pow, norm_inv, hz_norm, norm_pow, one_div]
    calc h⁻¹ * (r⁻¹ ^ ((n - 1) + 1) * ‖(((1 - z) / (h : ℂ)) ^ ((α + β : ℝ) : ℂ))⁻¹‖ * f2 z ^ k)
        ≤ h⁻¹ * (r⁻¹ ^ ((n - 1) + 1) * M2 * q2 ^ k) := by gcongr; exacts [hM2_le z hz, hbd2 z hz]
      _ = (h⁻¹ * r⁻¹ ^ ((n - 1) + 1) * M2) * q2 ^ k := by ring
  have hsum_k : ∀ z ∈ sphere (0 : ℂ) r, HasSum (fun k : ℕ => H k z) (G z) := fun z hz => by
    have hs_geom := (hasSum_geometric_of_norm_lt_one ((hbd2 z hz).trans_lt hq2_lt)).mul_left
      ((h : ℂ)⁻¹ * (z⁻¹ ^ ((n - 1) + 1) * (1 / ((1 - z) / (h : ℂ)) ^ ((α + β : ℝ) : ℂ))))
    have hterm : (fun k : ℕ => ((h : ℂ)⁻¹ * (z⁻¹ ^ ((n - 1) + 1) *
        (1 / ((1 - z) / (h : ℂ)) ^ ((α + β : ℝ) : ℂ)))) *
        (lam / ((1 - z) / (h : ℂ)) ^ (α : ℂ)) ^ k) = fun k => H k z := by
      ext k; dsimp [H]; ring
    have hlim : (h : ℂ)⁻¹ * (z⁻¹ ^ ((n - 1) + 1) *
        (1 / ((1 - z) / (h : ℂ)) ^ ((α + β : ℝ) : ℂ))) *
        (1 - lam / ((1 - z) / (h : ℂ)) ^ (α : ℂ))⁻¹ = G z := by
      dsimp [G]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hterm, hlim] at hs_geom; exact hs_geom
  have hs_int2 := hasSum_two_pi_i_inv_circleIntegral_of_norm_le hr0
    ((summable_geometric_of_lt_one hq2_pos.le hq2_lt).mul_left _) hH_cont hH_le hsum_k
  have hLHS : (fun j : ℕ => (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), F j z)) =
      fun j => (discreteScaledWright h α β (n - 1) j : ℂ) *
        ((h : ℂ) ^ (j + 1))⁻¹ * (((h : ℂ)⁻¹ - lam) ^ (j + 1))⁻¹ := by
    ext j; dsimp [F]
    rw [show (∮ z in C(0, r), z⁻¹ ^ ((n - 1) + 1) * discreteScaledWrightIntegrand h α β j z *
        (1 - (h : ℂ) * lam)⁻¹ ^ (j + 1)) = (1 - (h : ℂ) * lam)⁻¹ ^ (j + 1) *
        ∮ z in C(0, r), z⁻¹ ^ ((n - 1) + 1) * discreteScaledWrightIntegrand h α β j z from by
          rw [← circleIntegral.integral_const_mul]
          exact circleIntegral.integral_congr hr0.le fun z _ => mul_comm _ _,
      mul_left_comm (2 * Real.pi * Complex.I)⁻¹,
      circleIntegral_discreteScaledWrightIntegrand hh α β (n - 1) j ⟨hr0, hr1⟩, ← hinv_h j]
    ring
  have hRHS_k : (fun k : ℕ => (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), H k z)) =
      fun k : ℕ => (h : ℂ)⁻¹ * (((h ^ (α * (k : ℝ) + (α + β)) : ℝ) : ℂ) *
        cesaroNumber (((α * (k : ℝ) + (α + β) : ℝ) : ℂ)) (n - 1) * lam ^ k) := by
    ext k
    have hcongr : (∮ z in C(0, r), H k z) = ∮ z in C(0, r),
        ((h : ℂ)⁻¹ * (((h ^ (α * (k : ℝ) + (α + β)) : ℝ) : ℂ) * lam ^ k)) *
          (z⁻¹ ^ ((n - 1) + 1) * (1 / (1 - z) ^ (((α * (k : ℝ) + (α + β) : ℝ) : ℂ)))) := by
      refine circleIntegral.integral_congr hr0.le fun z hz => ?_
      have hz_norm : ‖z‖ < 1 := by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr1
      have hsp : (1 - z) / (h : ℂ) ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_div_mem_slitPlane_of_norm_lt_one hh hz_norm)
      have hu1 : 1 - z ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz_norm)
      dsimp [H]; rw [div_pow, ← Complex.cpow_mul_nat ((1 - z) / (h : ℂ)) (α : ℂ) k]
      have hpow_z : ((1 - z) / (h : ℂ)) ^ ((α + β : ℝ) : ℂ) *
          ((1 - z) / (h : ℂ)) ^ ((α : ℂ) * (k : ℂ)) =
          (1 - z) ^ (((α * (k : ℝ) + (α + β) : ℝ) : ℂ)) /
            ((h ^ (α * (k : ℝ) + (α + β)) : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hsp, show ((α + β : ℝ) : ℂ) + (α : ℂ) * (k : ℂ) =
          (((α * (k : ℝ) + (α + β) : ℝ) : ℂ)) by push_cast; ring,
          div_ofReal_cpow_of_ne_zero hu1 hh, ← Complex.ofReal_cpow hh.le]
      have hne_s : (1 - z) ^ (((α * (k : ℝ) + (α + β) : ℝ) : ℂ)) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl hu1)
      have hne_h : ((h ^ (α * (k : ℝ) + (α + β)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hh _).ne'
      rw [mul_assoc (z⁻¹ ^ ((n - 1) + 1)), div_mul_div_comm, one_mul, hpow_z,
        div_div_eq_mul_div, one_div]
      field_simp [Complex.ofReal_ne_zero.mpr hh.ne', hne_s, hne_h]
    rw [hcongr, circleIntegral.integral_const_mul, mul_left_comm (2 * Real.pi * Complex.I)⁻¹,
      circleIntegral_inv_pow_one_div_one_sub_cpow (((α * (k : ℝ) + (α + β) : ℝ) : ℂ)) (n - 1)
        ⟨hr0, hr1⟩]
    ring
  have hs_ml := (hasSum_discreteMittagLeffler hh α (α + β) hlam n).mul_left (h : ℂ)⁻¹
  rw [hRHS_k] at hs_int2; rw [hLHS, hs_int2.unique hs_ml] at hs_int1; exact hs_int1

/-- Corollary of Proposition 4.3(iv) for `0 < h ≤ 1`: `|1 - h^{1-α}| < ‖1 - h λ‖` holds
automatically whenever `0 < h ≤ 1` and `‖lam‖ < h ^ (-α)`. -/
theorem hasSum_discreteScaledWright_mul_inv_sub_pow_of_le_one {h α : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {lam : ℂ} (hlam : ‖lam‖ < h ^ (-α)) :
    HasSum (fun j : ℕ => (discreteScaledWright h α β (n - 1) j : ℂ) *
      ((h : ℂ) ^ (j + 1))⁻¹ * (((h : ℂ)⁻¹ - lam) ^ (j + 1))⁻¹)
      ((h : ℂ)⁻¹ * discreteMittagLeffler h α (α + β) lam n) := by
  refine hasSum_discreteScaledWright_mul_inv_sub_pow hh0 hα0 hα1 β hn hlam ?_
  have hrp1 : h ^ (1 - α) ≤ 1 := Real.rpow_le_one hh0.le hh1 (by linarith)
  have h1 : |1 - h ^ (1 - α)| = 1 - h ^ (1 - α) := abs_of_nonneg (by linarith)
  have h2 : ‖(h : ℂ) * lam‖ < h ^ (1 - α) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
    calc h * ‖lam‖ < h * h ^ (-α) := by gcongr
      _ = h ^ (1 - α) := by
        conv_lhs => left; rw [← Real.rpow_one h]
        rw [← Real.rpow_add hh0, show (1 : ℝ) + -α = 1 - α by ring]
  have h3 := norm_sub_norm_le (1 : ℂ) ((h : ℂ) * lam)
  rw [norm_one] at h3; linarith

/-! ### Erratum 3 Counterexamples (`h ≥ 2 ^ ((1 - α)⁻¹)`) -/

private lemma nine_rpow_half : (9 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 3 := by
  rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma not_summable_three_mul_neg_two_pow_real :
    ¬ Summable (fun j : ℕ => (3 : ℝ) * (-2 : ℝ) ^ j) := by
  intro hs
  have hge : ∀ j : ℕ, (3 : ℝ) ≤ ‖(3 : ℝ) * (-2 : ℝ) ^ j‖ := fun j => by
    rw [norm_mul, norm_pow]; norm_num
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2); linarith
  have h3 : (3 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (hs.tendsto_atTop_zero.norm.trans_eq (by simp : 𝓝 ‖(0 : ℝ)‖ = 𝓝 0)) hge
  norm_num at h3

/-- Counterexample to unconditioned Proposition 4.3(iv) (`main.tex:715`) for large step `h`:
at `h = 9, α = 1 / 2, β = 1 / 2, λ = 0, n = 1` (`|λ| = 0 < 9 ^ (-1/2)`), the series diverges and
its `tsum` is `0 ≠ 9⁻¹ \mathcal{E}^9_{1/2, 1}(0, 1) = 1`. -/
theorem erratum_prop4_3_iv_large_step :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 9 ∧ ‖(0 : ℂ)‖ < (9 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ¬ Summable (fun j : ℕ => (discreteScaledWright 9 (1 / 2) (1 / 2) 0 j : ℂ) *
        ((9 : ℂ) ^ (j + 1))⁻¹ * (((9 : ℂ)⁻¹ - 0) ^ (j + 1))⁻¹) ∧
      (∑' j : ℕ, (discreteScaledWright 9 (1 / 2) (1 / 2) 0 j : ℂ) *
        ((9 : ℂ) ^ (j + 1))⁻¹ * (((9 : ℂ)⁻¹ - 0) ^ (j + 1))⁻¹) ≠
        (9 : ℂ)⁻¹ * discreteMittagLeffler 9 (1 / 2) (1 / 2 + 1 / 2) 0 1 := by
  have hterm : (fun j : ℕ => (discreteScaledWright 9 (1 / 2) (1 / 2) 0 j : ℂ) *
      ((9 : ℂ) ^ (j + 1))⁻¹ * (((9 : ℂ)⁻¹ - 0) ^ (j + 1))⁻¹) =
      fun j : ℕ => (((3 : ℝ) * (-2 : ℝ) ^ j : ℝ) : ℂ) := by
    ext j; rw [discreteScaledWright_zero_left (by norm_num) (1 / 2) (1 / 2) j, nine_rpow_half]
    have h9 : ((9 : ℂ) ^ (j + 1))⁻¹ * (((9 : ℂ)⁻¹ - 0) ^ (j + 1))⁻¹ = 1 := by
      rw [sub_zero, inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    rw [mul_assoc, h9, mul_one]; push_cast; norm_num
  have hnot : ¬ Summable (fun j : ℕ => (((3 : ℝ) * (-2 : ℝ) ^ j : ℝ) : ℂ)) := fun hs =>
    not_summable_three_mul_neg_two_pow_real (Complex.summable_ofReal.mp hs)
  refine ⟨by norm_num, by norm_num, by norm_num,
    by rw [norm_zero]; exact Real.rpow_pos_of_pos (by norm_num) _, by rwa [hterm], ?_⟩
  rw [hterm, tsum_eq_zero_of_not_summable hnot, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    discreteMittagLeffler_one_zero_lam]
  norm_num

/-- Counterexample to unconditioned Proposition 4.3(ix) and Remark 4.4 (`main.tex:735, 859–864`)
when `h ≥ 2 ^ ((1 - α)⁻¹)`: at `h = 9, α = 1 / 2, n = 1`, `φ^9_{1/2, 1/2}(0, j) = 3 (-2)^j` is not
summable, so its `tsum` is `0 ≠ 1`. -/
theorem erratum_prop4_3_ix_and_remark4_4_large_step :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 9 ∧
      ¬ Summable (fun j : ℕ => discreteScaledWright 9 (1 / 2) (1 / 2) 0 j) ∧
      (∑' j : ℕ, discreteScaledWright 9 (1 / 2) (1 / 2) 0 j) ≠ 1 := by
  have hterm : (fun j : ℕ => discreteScaledWright 9 (1 / 2) (1 / 2) 0 j) =
      fun j : ℕ => (3 : ℝ) * (-2 : ℝ) ^ j := by
    ext j; rw [discreteScaledWright_zero_left (by norm_num) (1 / 2) (1 / 2) j, nine_rpow_half]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by
    rw [hterm]; exact not_summable_three_mul_neg_two_pow_real, ?_⟩
  rw [hterm, tsum_eq_zero_of_not_summable not_summable_three_mul_neg_two_pow_real]; norm_num

end Papers.arxiv_2102_10105

end
