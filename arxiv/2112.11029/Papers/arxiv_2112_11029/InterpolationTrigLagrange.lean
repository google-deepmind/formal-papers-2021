module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2112_11029.InterpolationLagrange
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric Lagrange Interpolation

This module formalizes Subsection 9.2 of Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész,
*A homeomorphism theorem for sums of translates* (`arXiv:2112.11029v3`) under standard Lean axioms,
applying Theorems 9.2 and 9.6 (`abstract_logConcave_interpolation` and
`abstract_logConcave_interpolation_periodic` in `InterpolationLagrange.lean`) to the
trigonometric factors `L_k(t) = |sin(a_k * π * t)| ^ ν_k`.

## Main declarations

* `Papers.arxiv_2112_11029.trigonometric_lagrange_interpolation`: generalized trigonometric
  interpolation for real exponents `ν_k > 0` and frequencies `0 < a_k ≤ 1` under
  `η (Fin.last n) - η 0 < 1`.
* `Papers.arxiv_2112_11029.trigonometric_lagrange_interpolation_nat`: signed polynomial-like
  trigonometric interpolation `T(η_j) = (-1) ^ (∑_{k ≥ j} ν_k) * α_j` for integer exponents
  `ν_k : ℕ` (`0 < ν_k`).
* `Papers.arxiv_2112_11029.trigonometric_lagrange_interpolation_lt_one`,
  `Papers.arxiv_2112_11029.trigonometric_lagrange_interpolation_nat_lt_one`: removal of the
  endpoint-gap condition `η (Fin.last n) - η 0 < 1` when `a_k < 1` for every `k`.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, Subsection 9.2
  (*Trigonometric Lagrange interpolation*).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology MeasureTheory

/-! ### Trigonometric log-concave factors and `(PM_c)` estimates -/

private lemma sin_mul_pi_pos_of_mem_Ioo {a t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.sin (a * Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos ha Real.pi_pos) ht.1)
    ((mul_lt_of_lt_one_right (mul_pos ha Real.pi_pos) ht.2).trans_le
      (mul_le_of_le_one_left Real.pi_pos.le ha1))

private lemma sin_mul_pi_pos_at_one {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < Real.sin (a * Real.pi) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos ha Real.pi_pos) (by nlinarith [Real.pi_pos])

private lemma abs_sin_mul_rpow_abs (a ν s : ℝ) :
    |Real.sin (a * Real.pi * |s|)| ^ ν = |Real.sin (a * Real.pi * s)| ^ ν := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, mul_neg, Real.sin_neg, abs_neg]

private lemma continuous_abs_sin_mul_rpow {a ν : ℝ} (hν : 0 < ν) :
    Continuous fun t : ℝ ↦ |Real.sin (a * Real.pi * t)| ^ ν := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have h1 : ContinuousAt (fun s : ℝ ↦ |Real.sin (a * Real.pi * s)|) t :=
    continuous_abs.continuousAt.comp
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id))
  exact (Real.continuousAt_rpow_const (|Real.sin (a * Real.pi * t)|) ν (Or.inr hν.le)).comp
    (f := fun s : ℝ ↦ |Real.sin (a * Real.pi * s)|) h1

private lemma log_abs_sin_mul_rpow_eq {a ν t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (|Real.sin (a * Real.pi * t)| ^ ν) = ν * Real.log (Real.sin (a * Real.pi * t)) := by
  have hpos := sin_mul_pi_pos_of_mem_Ioo ha ha1 ht
  rw [abs_of_pos hpos, Real.log_rpow hpos]

private lemma strictConcaveOn_log_abs_sin_rpow {a ν : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hν : 0 < ν) :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1)
      fun t : ℝ ↦ Real.log (|Real.sin (a * Real.pi * t)| ^ ν) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (|Real.sin (a * Real.pi * t)| ^ ν)
  have hf_cont : ContinuousOn f (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.congr (f := fun t ↦ ν * Real.log (Real.sin (a * Real.pi * t)))
      (fun t ht ↦ ?_) (fun t ht ↦ log_abs_sin_mul_rpow_eq ha ha1 ht)
    have hsin : ContinuousAt (fun s : ℝ ↦ Real.sin (a * Real.pi * s)) t :=
      Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    have hlog := (Real.continuousAt_log (sin_mul_pi_pos_of_mem_Ioo ha ha1 ht).ne').comp
      (f := fun s : ℝ ↦ Real.sin (a * Real.pi * s)) hsin
    exact (hlog.const_mul ν).continuousWithinAt
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv f t = ν * a * Real.pi * (Real.cos (a * Real.pi * t) / Real.sin (a * Real.pi * t)) :=
    fun t ht ↦ by
      have hev : f =ᶠ[𝓝 t] fun s ↦ ν * Real.log (Real.sin (a * Real.pi * s)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact log_abs_sin_mul_rpow_eq ha ha1 hs
      have hd_sin := (Real.hasDerivAt_sin (a * Real.pi * t)).comp t
        ((hasDerivAt_id' t).const_mul (a * Real.pi))
      have hd_log := ((Real.hasDerivAt_log (sin_mul_pi_pos_of_mem_Ioo ha ha1 ht).ne').comp t
        hd_sin).const_mul ν
      rw [(hd_log.congr_of_eventuallyEq hev).deriv]
      ring
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1) hf_cont ?_
  rw [interior_Ioo]
  intro x hx y hy hxy
  rw [hf_deriv x hx, hf_deriv y hy]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (mul_pos hν ha) Real.pi_pos)
  have hx_pos := sin_mul_pi_pos_of_mem_Ioo ha ha1 hx
  have hy_pos := sin_mul_pi_pos_of_mem_Ioo ha ha1 hy
  rw [← sub_pos, div_sub_div _ _ hx_pos.ne' hy_pos.ne']
  have hnum : Real.cos (a * Real.pi * x) * Real.sin (a * Real.pi * y) -
      Real.sin (a * Real.pi * x) * Real.cos (a * Real.pi * y) =
      Real.sin (a * Real.pi * (y - x)) := by
    rw [mul_sub, Real.sin_sub]; ring
  rw [hnum]
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos ha Real.pi_pos) (sub_pos.mpr hxy))
    ((mul_lt_of_lt_one_right (mul_pos ha Real.pi_pos) (by linarith [hx.1, hy.2])).trans_le
      (mul_le_of_le_one_left Real.pi_pos.le ha1))) (mul_pos hx_pos hy_pos)

private lemma isStrictlyLogConcaveFactor_abs_sin_rpow {a ν : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hν : 0 < ν) :
    IsStrictlyLogConcaveFactor (fun t ↦ |Real.sin (a * Real.pi * t)| ^ ν) := by
  let L : ℝ → ℝ := fun t ↦ |Real.sin (a * Real.pi * t)| ^ ν
  have hstrict := strictConcaveOn_log_abs_sin_rpow ha ha1 hν
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L t := fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L t := fun t ht ↦
    Real.rpow_pos_of_pos (abs_pos.mpr (sin_mul_pi_pos_of_mem_Ioo ha ha1 ht).ne') _
  have hL0 : L 0 = 0 := by dsimp [L]; simp [Real.zero_rpow hν.ne']
  have hL_cont : Continuous L := continuous_abs_sin_mul_rpow hν
  have hlc : IsLogConcaveFactor L := by
    refine isLogConcaveFactor_of_concaveOn_log hnn hpos hstrict.concaveOn
      (fun y hy p _ hp _ _ ↦ ?_) (fun x hx p q hp hq hpq ↦ ?_) (fun p _ hp _ _ ↦ ?_)
    · rw [hL0, Real.zero_rpow hp.ne', zero_mul]
      exact hnn _ ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    · have hle_ev : ∀ᶠ y in 𝓝[<] (1 : ℝ), (L x) ^ p * (L y) ^ q ≤ L (p * x + q * y) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
        have hcomb : p * x + q * y ∈ Set.Ioo (0 : ℝ) 1 :=
          convex_Ioo 0 1 hx hy hp.le hq.le hpq
        have hLog := hstrict.concaveOn.2 hx hy hp.le hq.le hpq
        simp only [smul_eq_mul] at hLog
        have hLx := hpos x hx; have hLy := hpos y hy; have hLc := hpos _ hcomb
        rw [← Real.log_rpow hLx, ← Real.log_rpow hLy,
          ← Real.log_mul (Real.rpow_pos_of_pos hLx p).ne' (Real.rpow_pos_of_pos hLy q).ne'] at hLog
        exact (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hLx p)
          (Real.rpow_pos_of_pos hLy q)) hLc).mp hLog
      have hlhs : Filter.Tendsto (fun y : ℝ ↦ (L x) ^ p * (L y) ^ q) (𝓝[<] 1)
          (𝓝 ((L x) ^ p * (L 1) ^ q)) := by
        have hc : ContinuousAt (fun y : ℝ ↦ (L x) ^ p * (L y) ^ q) 1 :=
          continuousAt_const.mul ((Real.continuousAt_rpow_const (L 1) q (Or.inr hq.le)).comp
            hL_cont.continuousAt)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hrhs : Filter.Tendsto (fun y : ℝ ↦ L (p * x + q * y)) (𝓝[<] 1)
          (𝓝 (L (p * x + q * 1))) := by
        have hc : ContinuousAt (fun y : ℝ ↦ L (p * x + q * y)) 1 :=
          hL_cont.continuousAt.comp
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hlhs hrhs hle_ev
    · rw [hL0, Real.zero_rpow hp.ne', zero_mul]
      exact hnn _ ⟨by nlinarith, by nlinarith⟩
  exact (isStrictlyLogConcaveFactor_iff L).mpr ⟨hlc, hstrict⟩

private lemma tendsto_abs_sin_rpow_zero {a ν : ℝ} (hν : 0 < ν) :
    Filter.Tendsto (fun t ↦ |Real.sin (a * Real.pi * t)| ^ ν) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ |Real.sin (a * Real.pi * t)| ^ ν) 0 :=
    (continuous_abs_sin_mul_rpow hν).continuousAt
  simpa [Real.zero_rpow hν.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds

private noncomputable def trigDerivLower (a ν : ℝ) : ℝ :=
  2 * ν * a * Real.pi * Real.cos (a * Real.pi / 2) / Real.sin (a * Real.pi / 2)

private lemma trigDerivLower_nonneg {a ν : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hν : 0 < ν) :
    0 ≤ trigDerivLower a ν := by
  have hsin : 0 < Real.sin (a * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos (a * Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  dsimp [trigDerivLower]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hν.le) ha.le)
    Real.pi_pos.le) hcos) hsin.le

private lemma trigDerivLower_pos {a ν : ℝ} (ha : 0 < a) (ha1 : a < 1) (hν : 0 < ν) :
    0 < trigDerivLower a ν := by
  have hsin : 0 < Real.sin (a * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcos : 0 < Real.cos (a * Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  dsimp [trigDerivLower]
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hν) ha) Real.pi_pos) hcos) hsin

private lemma trig_deriv_ge {a ν : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hν : 0 < ν)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    trigDerivLower a ν ≤
      deriv (fun s ↦ Real.log ((|Real.sin (a * Real.pi * s)| ^ ν) /
        (|Real.sin (a * Real.pi * (1 - s))| ^ ν))) t := by
  let L : ℝ → ℝ := fun s ↦ |Real.sin (a * Real.pi * s)| ^ ν
  have hev : (fun s ↦ Real.log (L s / L (1 - s))) =ᶠ[𝓝 t]
      fun s ↦ ν * (Real.log (Real.sin (a * Real.pi * s)) -
        Real.log (Real.sin (a * Real.pi * (1 - s)))) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have h1s : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hp1 := sin_mul_pi_pos_of_mem_Ioo ha ha1 hs
    have hp2 := sin_mul_pi_pos_of_mem_Ioo ha ha1 h1s
    dsimp [L]
    rw [Real.log_div (Real.rpow_pos_of_pos (abs_pos.mpr hp1.ne') _).ne'
        (Real.rpow_pos_of_pos (abs_pos.mpr hp2.ne') _).ne',
      log_abs_sin_mul_rpow_eq ha ha1 hs, log_abs_sin_mul_rpow_eq ha ha1 h1s]; ring
  have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hp1 := sin_mul_pi_pos_of_mem_Ioo ha ha1 ht
  have hp2 := sin_mul_pi_pos_of_mem_Ioo ha ha1 h1t
  have hs1 := (Real.hasDerivAt_sin (a * Real.pi * t)).comp t
    ((hasDerivAt_id' t).const_mul (a * Real.pi))
  have hs2 := (Real.hasDerivAt_sin (a * Real.pi * (1 - t))).comp t
    (((hasDerivAt_id' t).const_sub (1 : ℝ)).const_mul (a * Real.pi))
  have hd := (((Real.hasDerivAt_log hp1.ne').comp t hs1).sub
    ((Real.hasDerivAt_log hp2.ne').comp t hs2)).const_mul ν
  have hder_eq : deriv (fun s ↦ Real.log (L s / L (1 - s))) t =
      ν * a * Real.pi * (Real.cos (a * Real.pi * t) / Real.sin (a * Real.pi * t) +
        Real.cos (a * Real.pi * (1 - t)) / Real.sin (a * Real.pi * (1 - t))) := by
    rw [(hd.congr_of_eventuallyEq hev).deriv]; ring
  rw [hder_eq]
  let u := a * Real.pi * t; let v := a * Real.pi * (1 - t)
  have huv_add : u + v = a * Real.pi := by dsimp [u, v]; ring
  have hsum : Real.cos u / Real.sin u + Real.cos v / Real.sin v =
      Real.sin (a * Real.pi) / (Real.sin u * Real.sin v) := by
    rw [div_add_div _ _ hp1.ne' hp2.ne',
      show Real.sin (a * Real.pi) = Real.sin (u + v) from congrArg Real.sin huv_add.symm,
      Real.sin_add]; ring
  have hprod_id : 2 * (Real.sin u * Real.sin v) = Real.cos (u - v) - Real.cos (a * Real.pi) := by
    rw [show Real.cos (a * Real.pi) = Real.cos (u + v) from congrArg Real.cos huv_add.symm,
      Real.cos_sub, Real.cos_add]; ring
  have hhalf_sin : 0 < Real.sin (a * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hhalf_cos : 0 ≤ Real.cos (a * Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_sq : 1 - Real.cos (a * Real.pi) = 2 * Real.sin (a * Real.pi / 2) ^ 2 := by
    have hc2 := Real.cos_two_mul (a * Real.pi / 2)
    have hsq := Real.sin_sq_add_cos_sq (a * Real.pi / 2)
    rw [show 2 * (a * Real.pi / 2) = a * Real.pi by ring] at hc2
    linarith
  have hprod_le : Real.sin u * Real.sin v ≤ Real.sin (a * Real.pi / 2) ^ 2 := by
    have h1 := Real.cos_le_one (u - v)
    linarith
  have hsin_double : Real.sin (a * Real.pi) =
      2 * Real.sin (a * Real.pi / 2) * Real.cos (a * Real.pi / 2) := by
    conv_lhs => rw [show a * Real.pi = 2 * (a * Real.pi / 2) by ring, Real.sin_two_mul]
  have hsin_nn : 0 ≤ Real.sin (a * Real.pi) := by
    rw [hsin_double]; exact mul_nonneg (mul_nonneg (by norm_num) hhalf_sin.le) hhalf_cos
  have hdiv_le : 2 * Real.cos (a * Real.pi / 2) / Real.sin (a * Real.pi / 2) ≤
      Real.sin (a * Real.pi) / (Real.sin u * Real.sin v) := by
    calc 2 * Real.cos (a * Real.pi / 2) / Real.sin (a * Real.pi / 2)
        = Real.sin (a * Real.pi) / (Real.sin (a * Real.pi / 2) ^ 2) := by
          rw [hsin_double]; field_simp [hhalf_sin.ne']
      _ ≤ Real.sin (a * Real.pi) / (Real.sin u * Real.sin v) :=
          div_le_div_of_nonneg_left hsin_nn (mul_pos hp1 hp2) hprod_le
  rw [hsum]
  calc trigDerivLower a ν
      = (ν * a * Real.pi) * (2 * Real.cos (a * Real.pi / 2) / Real.sin (a * Real.pi / 2)) := by
        dsimp [trigDerivLower]; ring
    _ ≤ (ν * a * Real.pi) * (Real.sin (a * Real.pi) / (Real.sin u * Real.sin v)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)

private lemma trig_nat_of_real {n : ℕ} {ν : Fin n → ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i ∧ a i ≤ 1) {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η)
    (hηn : η (Fin.last n) ≤ 1) {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j)
    (hreal : ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1),
        cy.1 * (∏ k : Fin n, |Real.sin (a k * Real.pi * (η j - cy.2 k))| ^ (ν k : ℝ)) = α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1),
        cy.1 * (∏ k : Fin n, (Real.sin (a k * Real.pi * (η j - cy.2 k))) ^ ν k) =
          (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) * α j := by
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_int, hy_eq⟩, hy_uniq⟩ := hreal
  have hsign : ∀ {y' : Fin n → ℝ}, (∀ i : Fin n, η i.castSucc < y' i ∧ y' i < η i.succ) →
      ∀ j : Fin (n + 1), ∏ k : Fin n, (Real.sin (a k * Real.pi * (η j - y' k))) ^ ν k =
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) *
          ∏ k : Fin n, |Real.sin (a k * Real.pi * (η j - y' k))| ^ (ν k : ℝ) := fun {y'} hy' j ↦ by
    have hη_mem : η j ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hη0.trans (hη.monotone (Fin.zero_le j)), (hη.monotone (Fin.le_last j)).trans hηn⟩
    have hterm : ∀ k : Fin n, (Real.sin (a k * Real.pi * (η j - y' k))) ^ ν k =
        (if j.1 ≤ k.1 then (-1 : ℝ) ^ ν k else 1) *
          |Real.sin (a k * Real.pi * (η j - y' k))| ^ (ν k : ℝ) := fun k ↦ by
      rw [Real.rpow_natCast]
      have hy'_Ioo : y' k ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨(hη0.trans (hη.monotone (Fin.zero_le k.castSucc))).trans_lt (hy' k).1,
          (hy' k).2.trans_le ((hη.monotone (Fin.le_last k.succ)).trans hηn)⟩
      by_cases hjk : j.1 ≤ k.1
      · have hlt : η j < y' k :=
          (hη.monotone (Fin.le_iff_val_le_val.mpr hjk)).trans_lt (hy' k).1
        have hmem : y' k - η j ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨sub_pos.mpr hlt, by linarith [hy'_Ioo.2, hη_mem.1]⟩
        have hsin_pos := sin_mul_pi_pos_of_mem_Ioo (ha k).1 (ha k).2 hmem
        have hsin_neg : Real.sin (a k * Real.pi * (η j - y' k)) < 0 := by
          rw [show a k * Real.pi * (η j - y' k) = -(a k * Real.pi * (y' k - η j)) by ring,
            Real.sin_neg]
          exact neg_lt_zero.mpr hsin_pos
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h, abs_of_neg hsin_neg]
        conv_lhs =>
          rw [show Real.sin (a k * Real.pi * (η j - y' k)) =
            (-1) * -(Real.sin (a k * Real.pi * (η j - y' k))) by ring, mul_pow]
      · have hlt : y' k < η j := (hy' k).2.trans_le
          (hη.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega) : k.succ ≤ j))
        have hmem : η j - y' k ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨sub_pos.mpr hlt, by linarith [hy'_Ioo.1, hη_mem.2]⟩
        have hsin_pos := sin_mul_pi_pos_of_mem_Ioo (ha k).1 (ha k).2 hmem
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, one_mul, abs_of_pos hsin_pos]
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
  refine ⟨(C, y), ⟨hC_pos, hy_int, fun j ↦ ?_⟩, ?_⟩
  · rw [hsign hy_int j, mul_left_comm, hy_eq j]
  · rintro ⟨C', y'⟩ ⟨hC'_pos, hy'_int, heq'⟩
    refine hy_uniq (C', y') ⟨hC'_pos, hy'_int, fun j ↦ ?_⟩
    have h_abs := congrArg abs (heq' j)
    rw [abs_mul, abs_of_pos hC'_pos, abs_mul, abs_of_pos (hα j),
      show |(-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k)| = 1 by simp,
      one_mul] at h_abs
    simpa only [Finset.abs_prod, abs_pow, Real.rpow_natCast] using h_abs

/-! ### Subsection 9.2: Trigonometric Lagrange interpolation theorems -/

/-- Subsection 9.2 (part (a)): for nodes `0 ≤ η_0 < ... < η_n ≤ 1` with `η_n - η_0 < 1`,
real exponents `ν_k > 0`, frequencies `0 < a_k ≤ 1`, and target values `α_j > 0`, there exist a
unique `C > 0` and unique interlacing `y` with
`C * ∏ k, |sin(a_k * π * (η_j - y_k))| ^ ν_k = α_j`. -/
theorem trigonometric_lagrange_interpolation {n : ℕ} {ν a : Fin n → ℝ}
    (hν : ∀ i, 0 < ν i) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    (hgap : η (Fin.last n) - η 0 < 1) {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1),
        cy.1 * (∏ k : Fin n, |Real.sin (a k * Real.pi * (η j - cy.2 k))| ^ ν k) = α j := by
  let L : Fin n → ℝ → ℝ := fun k t ↦ |Real.sin (a k * Real.pi * t)| ^ ν k
  have hL : ∀ k, IsStrictlyLogConcaveFactor (L k) :=
    fun k ↦ isStrictlyLogConcaveFactor_abs_sin_rpow (ha k).1 (ha k).2 (hν k)
  have hlim0 : ∀ k, Filter.Tendsto (L k) (𝓝[>] 0) (𝓝 0) :=
    fun k ↦ tendsto_abs_sin_rpow_zero (hν k)
  have hderiv : ∀ k, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ deriv (fun s ↦ Real.log (L k s / L k (1 - s))) t := fun k ↦
    Filter.Eventually.of_forall fun t ht ↦
      (trigDerivLower_nonneg (ha k).1 (ha k).2 (hν k)).trans
        (trig_deriv_ge (ha k).1 (ha k).2 (hν k) ht)
  simpa only [L, abs_sin_mul_rpow_abs] using
    abstract_logConcave_interpolation_periodic hL hlim0 hderiv hη0 hη hηn hgap hα

/-- Subsection 9.2 (part (b)): when `ν_k : ℕ` (`0 < ν_k`), the generalized trigonometric
polynomial `T(t) = C * ∏ k, sin(a_k * π * (t - y_k)) ^ ν_k` satisfies
`T(η_j) = (-1) ^ (∑ k ≥ j, ν_k) * α_j`. -/
theorem trigonometric_lagrange_interpolation_nat {n : ℕ} {ν : Fin n → ℕ} (hν : ∀ i, 0 < ν i)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    (hgap : η (Fin.last n) - η 0 < 1) {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1),
        cy.1 * (∏ k : Fin n, (Real.sin (a k * Real.pi * (η j - cy.2 k))) ^ ν k) =
          (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) * α j :=
  trig_nat_of_real ha hη0 hη hηn hα
    (trigonometric_lagrange_interpolation (fun i ↦ Nat.cast_pos.mpr (hν i)) ha hη0 hη hηn hgap hα)

/-- Subsection 9.2 (part (c), real exponents): when `0 < a_k < 1` for every `k`, the endpoint
gap restriction `η (Fin.last n) - η 0 < 1` is unnecessary. -/
theorem trigonometric_lagrange_interpolation_lt_one {n : ℕ} {ν a : Fin n → ℝ}
    (hν : ∀ i, 0 < ν i) (ha : ∀ i, 0 < a i ∧ a i < 1)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1),
        cy.1 * (∏ k : Fin n, |Real.sin (a k * Real.pi * (η j - cy.2 k))| ^ ν k) = α j := by
  let L : Fin n → ℝ → ℝ := fun k t ↦ |Real.sin (a k * Real.pi * t)| ^ ν k
  have hL : ∀ k, IsLogConcaveFactor (L k) :=
    fun k ↦ (isStrictlyLogConcaveFactor_abs_sin_rpow (ha k).1 (ha k).2.le (hν k)).isLogConcaveFactor
  have hlim0 : ∀ k, Filter.Tendsto (L k) (𝓝[>] 0) (𝓝 0) :=
    fun k ↦ tendsto_abs_sin_rpow_zero (hν k)
  let c : ℝ := if hn : 0 < n then
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k ↦ trigDerivLower (a k) (ν k)) else 1
  have hc : 0 < c := by
    dsimp [c]; split_ifs
    · exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ trigDerivLower_pos (ha k).1 (ha k).2 (hν k)
    · exact one_pos
  have hderiv : ∀ k, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      c ≤ deriv (fun s ↦ Real.log (L k s / L k (1 - s))) t := fun k ↦
    Filter.Eventually.of_forall fun t ht ↦ by
      have hc_le : c ≤ trigDerivLower (a k) (ν k) := by
        have hn : 0 < n := Fin.pos k
        dsimp [c]; split_ifs
        exact Finset.inf'_le (fun j ↦ trigDerivLower (a j) (ν j)) (Finset.mem_univ k)
      exact hc_le.trans (trig_deriv_ge (ha k).1 (ha k).2.le (hν k) ht)
  have hL1 : ∀ k, 0 < L k 1 := fun k ↦ by
    dsimp [L]; rw [mul_one]
    exact Real.rpow_pos_of_pos (abs_pos.mpr (sin_mul_pi_pos_at_one (ha k).1 (ha k).2).ne') _
  simpa only [L, abs_sin_mul_rpow_abs] using
    abstract_logConcave_interpolation hc hL hlim0 hderiv hη0 hη hηn (Or.inr hL1) hα

/-- Subsection 9.2 (part (c), integer exponents): when `0 < a_k < 1` and `ν_k : ℕ` (`0 < ν_k`),
the sign-tracking trigonometric interpolation holds without `η (Fin.last n) - η 0 < 1`. -/
theorem trigonometric_lagrange_interpolation_nat_lt_one {n : ℕ} {ν : Fin n → ℕ}
    (hν : ∀ i, 0 < ν i) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1),
        cy.1 * (∏ k : Fin n, (Real.sin (a k * Real.pi * (η j - cy.2 k))) ^ ν k) =
          (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) * α j :=
  trig_nat_of_real (fun i ↦ ⟨(ha i).1, (ha i).2.le⟩) hη0 hη hηn hα
    (trigonometric_lagrange_interpolation_lt_one (fun i ↦ Nat.cast_pos.mpr (hν i)) ha
      hη0 hη hηn hα)

end Papers.arxiv_2112_11029
