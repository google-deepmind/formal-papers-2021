module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Sharp lower bounds for moments
   of $\zeta'(\rho)$", arXiv:2106.03057, https://arxiv.org/abs/2106.03057. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03057.Prop6TruncExp

/-!
# Bad-Block Steinhaus Fourth-Moment Bounds for Proposition 3.6

This module proves the bad-block fourth-moment Steinhaus bounds `bad_U_four_integral_le` and
`bad_T_four_integral_le`, together with the block-subset product bound `prod_one_add_bad_block_le`
used in Proposition 3.6 of Peng Gao's paper *Sharp lower bounds for moments of $\zeta'(\rho)$*
(`arXiv:2106.03057v1`, Subsection 3.10).
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology
open RiemannZeta.DerivativeMoments SteinhausMultiplicative

/-- Exponential decay `exp (-12 * r / exp 2) ≤ (1 / 2) ^ r` for `r : ℕ`. -/
theorem exp_neg_twelve_div_exp_two_le_half (r : ℕ) :
    Real.exp (-12 * ((r : ℝ) / Real.exp 2)) ≤ (1 / 2 : ℝ) ^ r := by
  have he2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog2 : Real.log 2 ≤ 12 / Real.exp 2 := (le_div_iff₀ (Real.exp_pos 2)).mpr
    (by nlinarith only [he2, Real.log_two_lt_d9, (Real.exp_pos 2).le])
  have hexp1 : Real.exp (-(12 / Real.exp 2)) ≤ 1 / 2 := (Real.exp_le_exp.mpr
    (neg_le_neg hlog2)).trans_eq (by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div])
  rw [show (-12 : ℝ) * ((r : ℝ) / Real.exp 2) = (r : ℝ) * (-(12 / Real.exp 2)) by ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 r

/-- Decay bound `2 * exp 1040 * (1 / 2) ^ (d / 4) ≤ (1 / 2) ^ m` when `7 ≤ m` and `5 ^ m ≤ d`. -/
theorem two_mul_exp_1040_mul_half_pow_le {d m : ℕ} (hm : 7 ≤ m) (hd : (5 : ℝ) ^ m ≤ d) :
    2 * Real.exp 1040 * (1 / 2 : ℝ) ^ (d / 4) ≤ (1 / 2 : ℝ) ^ m := by
  have hpow5 : ∀ t : ℕ, 78000 + 4 * (t + 7) ≤ 5 ^ (t + 7) := fun t ↦ by
    induction t with
    | zero => norm_num
    | succ t ih => rw [Nat.add_right_comm, pow_succ']; omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hd_nat : 5 ^ (t + 7) ≤ d := by exact_mod_cast hd
  have hdiv4 : 19500 + (t + 7) ≤ d / 4 := by have := hpow5 t; omega
  set p19500 : ℝ := (1 / 2 : ℝ) ^ 19500
  have hpow_le : (1 / 2 : ℝ) ^ (d / 4) ≤ p19500 * (1 / 2 : ℝ) ^ (t + 7) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv4).trans_eq (pow_add _ _ _)
  have he2_lt8 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h18_le : (1 / 2 : ℝ) ^ 3 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div, inv_pow, inv_le_inv₀ (by norm_num) (Real.exp_pos 2)]
    linarith only [he2_lt8]
  have h19500 : p19500 ≤ Real.exp (-13000) := by
    have hp_eq : p19500 = ((1 / 2 : ℝ) ^ 3) ^ 6500 := by
      dsimp only [p19500]
      rw [show (19500 : ℕ) = 3 * 6500 by decide, pow_mul]
    calc p19500 = ((1 / 2 : ℝ) ^ 3) ^ 6500 := hp_eq
      _ ≤ (Real.exp (-2)) ^ 6500 := pow_le_pow_left₀ (by positivity) h18_le 6500
      _ = Real.exp (-13000) := by rw [← Real.exp_nat_mul]; norm_num
  have h2e : 2 * Real.exp 1040 * p19500 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left h19500 (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1040)
    have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 1) zero_lt_two]
      linarith only [Real.exp_one_gt_d9]
    refine hmul.trans ?_; rw [mul_assoc, ← Real.exp_add]
    have he1 : Real.exp (1040 + -13000) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    linarith only [he1, hexp_neg1]
  calc 2 * Real.exp 1040 * (1 / 2 : ℝ) ^ (d / 4)
      ≤ 2 * Real.exp 1040 * (p19500 * (1 / 2 : ℝ) ^ (t + 7)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (2 * Real.exp 1040 * p19500) * (1 / 2 : ℝ) ^ (t + 7) := (mul_assoc _ _ _).symm
    _ ≤ 1 * (1 / 2 : ℝ) ^ (t + 7) := mul_le_mul_of_nonneg_right h2e (by positivity)
    _ = (1 / 2 : ℝ) ^ (t + 7) := one_mul _

/-- Finite-product bound `∏_{l=1}^j (1 + b l) ≤ (1 + C_one) * (1 + 2 * exp 1040)^7 * exp 2`. -/
theorem prod_one_add_bad_block_le {J j : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ J)
    {b : ℕ → ℝ} (hb_nn : ∀ l, 0 ≤ b l) {C_one : ℝ} (hC_one : 0 ≤ C_one) (hb1 : b 1 ≤ C_one)
    (hb_hi : ∀ l ∈ Finset.Icc 2 j, J - l < 7 → b l ≤ 2 * Real.exp 1040)
    (hb_lo : ∀ l ∈ Finset.Icc 2 j, 7 ≤ J - l → b l ≤ (1 / 2 : ℝ) ^ (J - l)) :
    ∏ l ∈ Finset.Icc 1 j, (1 + b l) ≤
      (1 + C_one) * (1 + 2 * Real.exp 1040) ^ 7 * Real.exp 2 := by
  have h1_mem : 1 ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩
  have herase : (Finset.Icc 1 j).erase 1 = Finset.Icc 2 j := by
    ext l; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.mul_prod_erase (Finset.Icc 1 j) (fun l ↦ 1 + b l) h1_mem, herase,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 j) (fun l ↦ J - l < 7),
    ← mul_assoc]
  set I_hi := (Finset.Icc 2 j).filter (fun l ↦ J - l < 7)
  set I_lo := (Finset.Icc 2 j).filter (fun l ↦ ¬ (J - l < 7))
  have h1_le : 1 + b 1 ≤ 1 + C_one := by linarith only [hb1]
  have hhi_le : ∏ l ∈ I_hi, (1 + b l) ≤ (1 + 2 * Real.exp 1040) ^ 7 := by
    have hcard : I_hi.card ≤ 7 := by
      have hsub : I_hi ⊆ Finset.Icc (J - 6) J := fun l hl ↦ by
        obtain ⟨hlI, hlt⟩ := Finset.mem_filter.mp hl
        have := (Finset.mem_Icc.mp hlI).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    calc ∏ l ∈ I_hi, (1 + b l)
        ≤ ∏ _ ∈ I_hi, (1 + 2 * Real.exp 1040) := Finset.prod_le_prod₀
            (fun l _ ↦ by linarith only [hb_nn l])
            (fun l hl ↦ by
              obtain ⟨hlI, hlt⟩ := Finset.mem_filter.mp hl
              linarith only [hb_hi l hlI hlt])
      _ = (1 + 2 * Real.exp 1040) ^ I_hi.card := Finset.prod_const _
      _ ≤ (1 + 2 * Real.exp 1040) ^ 7 :=
          pow_le_pow_right₀ (by linarith only [Real.exp_pos 1040]) hcard
  have hlo_le : ∏ l ∈ I_lo, (1 + b l) ≤ Real.exp 2 := by
    have hpt : ∀ l ∈ I_lo, 1 + b l ≤ Real.exp ((1 / 2 : ℝ) ^ (J - l)) := fun l hl ↦ by
      obtain ⟨hlI, hnot⟩ := Finset.mem_filter.mp hl
      exact (by linarith only [hb_lo l hlI (not_lt.mp hnot)] :
        1 + b l ≤ 1 + (1 / 2 : ℝ) ^ (J - l)).trans
        (by simpa [add_comm] using Real.add_one_le_exp ((1 / 2 : ℝ) ^ (J - l)))
    have hsum_le : ∑ l ∈ I_lo, (1 / 2 : ℝ) ^ (J - l) ≤ 2 := by
      have hsub : I_lo ⊆ Finset.Icc 1 J := fun l hl ↦ by
        obtain ⟨hlI, _⟩ := Finset.mem_filter.mp hl
        have := (Finset.mem_Icc.mp hlI).1; have := (Finset.mem_Icc.mp hlI).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hgeom : ∑ l ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ (J - l) =
          ∑ m ∈ Finset.range J, (1 / 2 : ℝ) ^ m := Finset.sum_bij (fun l _ ↦ J - l)
        (fun l hl ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₂; omega)
        (fun m hm ↦ ⟨J - m, Finset.mem_Icc.mpr
          ⟨by have := Finset.mem_range.mp hm; omega, by omega⟩,
          by have := Finset.mem_range.mp hm; omega⟩) (fun _ _ ↦ rfl)
      have hgeom_bd : ∑ m ∈ Finset.range J, (1 / 2 : ℝ) ^ m ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        linarith only [(by positivity : 0 ≤ (1 / 2 : ℝ) ^ J),
          show ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J by ring]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (hgeom ▸ hgeom_bd)
    exact ((Finset.prod_le_prod₀ (fun l _ ↦ by linarith only [hb_nn l]) hpt).trans_eq
      (Real.exp_sum _ _).symm).trans (Real.exp_le_exp.mpr hsum_le)
  have hprod_hi_nn : 0 ≤ ∏ l ∈ I_hi, (1 + b l) :=
    Finset.prod_nonneg fun l _ ↦ by linarith only [hb_nn l]
  have hprod_lo_nn : 0 ≤ ∏ l ∈ I_lo, (1 + b l) :=
    Finset.prod_nonneg fun l _ ↦ by linarith only [hb_nn l]
  exact mul_le_mul
    (mul_le_mul h1_le hhi_le hprod_hi_nn (by linarith only [hC_one]))
    hlo_le hprod_lo_nn
    (mul_nonneg (by linarith only [hC_one]) (pow_nonneg (by positivity) 7))

/-- Elementary cubic-quadratic bound `a * u ^ 2 - c * u ^ 3 ≤ a ^ 3 / c ^ 2` for `u ≥ 0`. -/
theorem cubic_quad_diff_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    a * u ^ 2 - c * u ^ 3 ≤ a ^ 3 / c ^ 2 := by
  rcases le_or_gt a (c * u) with h | h
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by linarith : a - c * u ≤ 0),
      show a * u ^ 2 - c * u ^ 3 = u ^ 2 * (a - c * u) by ring,
      (by positivity : (0 : ℝ) ≤ a ^ 3 / c ^ 2)]
  · have h1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu ((lt_div_iff₀' hc).mpr h).le 2) ha
    linarith only [h1, show a * (a / c) ^ 2 = a ^ 3 / c ^ 2 by ring,
      (by positivity : 0 ≤ c * u ^ 3)]

private lemma half_pow_mul_exp_4000_le (d : ℕ) :
    (1 / 2 : ℝ) ^ d * (2 * Real.exp 4000) ≤ (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (d / 4)) ^ 4 := by
  have hpow_div : (1 / 2 : ℝ) ^ d ≤ ((1 / 2 : ℝ) ^ (d / 4)) ^ 4 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  calc (1 / 2 : ℝ) ^ d * (2 * Real.exp 4000)
      ≤ ((1 / 2 : ℝ) ^ (d / 4)) ^ 4 * (16 * Real.exp 4000) :=
        mul_le_mul hpow_div (by linarith only [Real.exp_pos 4000]) (by positivity) (by positivity)
    _ = (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (d / 4)) ^ 4 := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; norm_num; ring

/-- Fourth-moment bound for bad `U`-blocks `l ∈ Finset.Icc 1 j`. -/
theorem bad_U_four_integral_le {Y U CM : ℝ} (hY : Y ≤ Real.log U)
    (hU25 : Real.exp (Real.exp 25) ≤ U)
    (hCM_U : ∑ p ∈ primeBlock 1 U, (1 / (p : ℝ)) ≤ Real.log (Real.log U) + CM)
    {j l : ℕ} (hl1 : 1 ≤ l) (hlj : l ≤ j) :
    (∫ x : ℕ → Circle,
        (Real.exp (-3 * ((randBlockDegG l U : ℝ) / Real.exp 2)) *
          Real.exp (5 * |randKirilaSum Y l j U x|)) ^ 4 ∂μH) ≤
      if l = 1 then
        (2 * Real.exp (-3 * (Real.sqrt (Real.log (Real.log U))) ^ 3 +
          103 * (Real.log (Real.log U) + CM))) ^ 4
      else
        (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4)) ^ 4 := by
  obtain ⟨hU10, hU1, hUe, hllU⟩ := T_bounds_25 hU25
  have hL_nn : 0 ≤ Real.log (Real.log U) := by linarith only [hllU]
  have hCM_nn : 0 ≤ Real.log (Real.log U) + CM :=
    (Finset.sum_nonneg fun _ _ ↦ by positivity).trans hCM_U
  rw [show (fun x ↦ (Real.exp (-3 * ((randBlockDegG l U : ℝ) / Real.exp 2)) *
      Real.exp (5 * |randKirilaSum Y l j U x|)) ^ 4) =
      fun x ↦ Real.exp (-12 * ((randBlockDegG l U : ℝ) / Real.exp 2)) *
        Real.exp (20 * |randKirilaSum Y l j U x|) from funext fun x ↦ by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2 <;> push_cast <;> ring,
    integral_const_mul]
  rcases eq_or_lt_of_le hl1 with rfl | hl2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    set L := Real.log (Real.log U); set u := Real.sqrt L
    have hu0 : 0 ≤ u := Real.sqrt_nonneg L
    have hu2 : u ^ 2 = L := Real.sq_sqrt hL_nn
    have ha1 : kirilaAlpha 1 U ^ (-(3 / 4 : ℝ)) = u ^ 3 := by
      rw [kirilaAlpha_of_pos le_rfl U, Nat.sub_self, pow_zero]
      change (1 / L ^ 2) ^ (-(3 / 4 : ℝ)) = u ^ 3
      rw [← hu2, ← pow_mul, one_div, ← Real.rpow_natCast u 4, ← Real.rpow_neg hu0,
        ← Real.rpow_mul hu0]; norm_num
    have hR1 := ha1 ▸ kirilaAlpha_rpow_neg_le_randBlockDegG_div 1 U
    have hexp_pre : Real.exp (-12 * ((randBlockDegG 1 U : ℝ) / Real.exp 2)) ≤
        Real.exp (-12 * u ^ 3) := Real.exp_le_exp.mpr (by linarith only [hR1])
    let cP : ℕ → ℂ := fun p ↦ ((kirilaWeight Y j U p / Real.sqrt p : ℝ) : ℂ)
    have hcP_sq : ∑ p ∈ primeBlock 1 U, ‖cP p‖ ^ 2 ≤ L + CM := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans hCM_U
      have hw := kirilaWeight_mem_Icc_of_mem_biUnion (Y := Y)
        (le_trans (by decide) hlj) hU25
        (Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hlj⟩, hp⟩)
      dsimp only [cP]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg p)]
      exact div_le_div_of_nonneg_right (by nlinarith only [hw.1, hw.2]) (Nat.cast_nonneg p)
    have hG1_le : ∀ x : ℕ → Circle,
        Real.exp (20 * |randKirilaSum Y 1 j U x|) ≤
          Real.exp (10 * (L + CM)) *
            Real.exp (20 * ‖∑ p ∈ primeBlock 1 U, cP p * (steinhausChar p x : ℂ)‖) := fun x ↦ by
      let PG := (∑ p ∈ primeBlock 1 U, cP p * (steinhausChar p x : ℂ)).re
      let QG := ∑ p ∈ primeBlock 1 U,
        if ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U then
          (kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
        else 0
      have hsplit : randKirilaSum Y 1 j U x = PG + QG := by
        rw [randKirilaSum_one_eq_sum_primeBlock Y j hU1 x, Finset.sum_add_distrib]
        congr 1
        dsimp only [PG, cP]; rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (Complex.re_ofReal_mul _ _).symm
      have hPG : |PG| ≤ ‖∑ p ∈ primeBlock 1 U, cP p * (steinhausChar p x : ℂ)‖ :=
        Complex.abs_re_le_norm _
      have hQG : |QG| ≤ (1 / 2 : ℝ) * (L + CM) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
          ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hCM_U (by norm_num)))
        have hpp := prime_of_mem_primeBlock hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
        split_ifs with hc
        · have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha j U :=
            hc.2.trans (Real.rpow_le_rpow_of_exponent_le hU1.le (kirilaAlpha_mono hlj U))
          have hw0 := kirilaWeight_nonneg (Y := Y) hU1 hp2_le
          have hw_h := kirilaWeight_prime_sq_le_half (Y := Y) hlj hUe hpp
          have hre2 : |((steinhausChar p x : ℂ) ^ 2).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, Circle.norm_coe, one_pow])
          rw [abs_mul, abs_of_nonneg (div_nonneg hw0 hp_pos.le)]
          calc (kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * |((steinhausChar p x : ℂ) ^ 2).re|
              ≤ ((1 / 2 : ℝ) / (p : ℝ)) * 1 :=
                mul_le_mul (div_le_div_of_nonneg_right hw_h hp_pos.le) hre2 (abs_nonneg _)
                  (by positivity)
            _ = (1 / 2 : ℝ) * (1 / (p : ℝ)) := by ring
        · rw [abs_zero]; positivity
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hsplit ▸ abs_add_le PG QG, hPG, hQG])
    have hi_norm := integral_exp_mul_norm_primeSum_le (P := primeBlock 1 U)
      (fun _ hp ↦ prime_of_mem_primeBlock hp) cP (by norm_num : (0 : ℝ) ≤ 20)
    have hcont_cP : Continuous (fun x : ℕ → Circle ↦
        Real.exp (20 * ‖∑ p ∈ primeBlock 1 U, cP p * (steinhausChar p x : ℂ)‖)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        continuous_const.mul (cont_steinhaus _)).norm)
    have hG1_int : (∫ x, Real.exp (20 * |randKirilaSum Y 1 j U x|) ∂μH) ≤
        2 * Real.exp (410 * (L + CM)) := by
      have hcont_lhs : Continuous (fun x : ℕ → Circle ↦
          Real.exp (20 * |randKirilaSum Y 1 j U x|)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_randKirilaSum Y 1 j U).abs)
      have hcont_rhs : Continuous (fun x : ℕ → Circle ↦
          Real.exp (10 * (L + CM)) *
            Real.exp (20 * ‖∑ p ∈ primeBlock 1 U, cP p * (steinhausChar p x : ℂ)‖)) :=
        continuous_const.mul hcont_cP
      have hm := integral_mono (haarInt hcont_lhs) (haarInt hcont_rhs) hG1_le
      rw [integral_const_mul] at hm
      calc (∫ x, Real.exp (20 * |randKirilaSum Y 1 j U x|) ∂μH)
          ≤ Real.exp (10 * (L + CM)) *
              (2 * Real.exp (20 ^ 2 * ∑ p ∈ primeBlock 1 U, ‖cP p‖ ^ 2)) :=
            hm.trans (mul_le_mul_of_nonneg_left hi_norm (Real.exp_nonneg _))
        _ ≤ Real.exp (10 * (L + CM)) * (2 * Real.exp (400 * (L + CM))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith only [hcP_sq])) zero_le_two) (Real.exp_nonneg _)
        _ = 2 * Real.exp (410 * (L + CM)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hexp4 : Real.exp (-12 * u ^ 3) * (2 * Real.exp (410 * (L + CM))) ≤
        (2 * Real.exp (-3 * u ^ 3 + 103 * (L + CM))) ^ 4 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have h16 : (2 : ℝ) ≤ 2 ^ 4 := by norm_num
      have h412 : Real.exp (-12 * u ^ 3) * Real.exp (410 * (L + CM)) ≤
          Real.exp ((4 : ℕ) * (-3 * u ^ 3 + 103 * (L + CM))) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        push_cast; linarith only [hCM_nn]
      exact (mul_le_mul h16 h412 (by positivity) (by positivity)).trans_eq' (by ring)
    exact (mul_le_mul hexp_pre hG1_int (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_nonneg _)).trans hexp4
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hexp_pre : Real.exp (-12 * ((randBlockDegG l U : ℝ) / Real.exp 2)) ≤
        (1 / 2 : ℝ) ^ randBlockDegG l U := exp_neg_twelve_div_exp_two_le_half _
    let cP : ℕ → ℂ := fun p ↦ ((kirilaWeight Y j U p / Real.sqrt p : ℝ) : ℂ)
    have hcP_sq : ∑ p ∈ primeBlock l U, ‖cP p‖ ^ 2 ≤ 10 := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans (sum_primeBlock_one_div_le_ten hl2 hU10)
      have hw := kirilaWeight_mem_Icc_of_mem_biUnion (Y := Y) (by omega : 1 ≤ j) hU25
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlj⟩, hp⟩)
      dsimp only [cP]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg p)]
      exact div_le_div_of_nonneg_right (by nlinarith only [hw.1, hw.2]) (Nat.cast_nonneg p)
    have hGl_eq : ∀ x : ℕ → Circle, |randKirilaSum Y l j U x| ≤
        ‖∑ p ∈ primeBlock l U, cP p * (steinhausChar p x : ℂ)‖ := fun x ↦ by
      rw [randKirilaSum_eq_sum_primeBlock hY hl2 hU25 x]
      have hre : ∑ p ∈ primeBlock l U, (kirilaWeight Y j U p / Real.sqrt p) *
          (steinhausChar p x : ℂ).re =
          (∑ p ∈ primeBlock l U, cP p * (steinhausChar p x : ℂ)).re := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (Complex.re_ofReal_mul _ _).symm
      rw [hre]; exact Complex.abs_re_le_norm _
    have hcont_cP : Continuous (fun x : ℕ → Circle ↦
        Real.exp (20 * ‖∑ p ∈ primeBlock l U, cP p * (steinhausChar p x : ℂ)‖)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        continuous_const.mul (cont_steinhaus _)).norm)
    have hGl_int : (∫ x, Real.exp (20 * |randKirilaSum Y l j U x|) ∂μH) ≤
        2 * Real.exp 4000 := by
      have hm := integral_mono (haarInt (Real.continuous_exp.comp
        (continuous_const.mul (continuous_randKirilaSum Y l j U).abs))) (haarInt hcont_cP)
        fun x ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hGl_eq x) (by norm_num))
      refine hm.trans ((integral_exp_mul_norm_primeSum_le (fun _ hp ↦ prime_of_mem_primeBlock hp)
        cP (by norm_num : (0 : ℝ) ≤ 20)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hcP_sq])) zero_le_two))
    exact (mul_le_mul hexp_pre hGl_int (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ randBlockDegG l U)).trans
      (half_pow_mul_exp_4000_le _)

/-- Fourth-moment bound for bad `T`-blocks `l' ≥ 1`. -/
theorem bad_T_four_integral_le {k T CM : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2)
    (hT25 : Real.exp (Real.exp 25) ≤ T)
    (hCM_T : ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ)) ≤ Real.log (Real.log T) + CM) {l' : ℕ}
    (hl1 : 1 ≤ l') :
    (∫ x : ℕ → Circle,
        (Real.exp (-3 * ((blockDeg k l' T : ℝ) / Real.exp 2)) *
          Real.exp (5 * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l' T x‖)) ^ 4 ∂μH) ≤
      if l' = 1 then
        (2 * Real.exp (-3 * k * (Real.sqrt (Real.log (Real.log T))) ^ 3 +
          100 * (Real.log (Real.log T) + CM))) ^ 4
      else
        (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4)) ^ 4 := by
  obtain ⟨hT10, _, _, hllT⟩ := T_bounds_25 hT25
  have hL_nn : 0 ≤ Real.log (Real.log T) := by linarith only [hllT]
  rw [show (fun x ↦ (Real.exp (-3 * ((blockDeg k l' T : ℝ) / Real.exp 2)) *
      Real.exp (5 * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l' T x‖)) ^ 4) =
      fun x ↦ Real.exp (-12 * ((blockDeg k l' T : ℝ) / Real.exp 2)) *
        Real.exp (20 * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l' T x‖) from funext fun x ↦ by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2 <;> push_cast <;> ring,
    integral_const_mul]
  let cP : ℕ → ℂ := fun p ↦ (((k - 1) / Real.sqrt p : ℝ) : ℂ)
  have hZ_eq : ∀ x : ℕ → Circle, ((k - 1 : ℝ) : ℂ) * randPrimePoly l' T x =
      ∑ p ∈ primeBlock l' T, cP p * (steinhausChar p x : ℂ) := fun x ↦ by
    rw [randPrimePoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only [cP]; push_cast; ring
  have hcP_term : ∀ p ∈ primeBlock l' T, ‖cP p‖ ^ 2 ≤ 1 / (p : ℝ) := fun p _ ↦ by
    dsimp only [cP]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg p)]
    exact div_le_div_of_nonneg_right (by nlinarith only [hk0, hk2]) (Nat.cast_nonneg p)
  have hi_norm := integral_exp_mul_norm_primeSum_le (P := primeBlock l' T)
    (fun _ hp ↦ prime_of_mem_primeBlock hp) cP (by norm_num : (0 : ℝ) ≤ 20)
  simp_rw [hZ_eq]
  rcases eq_or_lt_of_le hl1 with rfl | hl2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    set L := Real.log (Real.log T); set u := Real.sqrt L
    have hu0 : 0 ≤ u := Real.sqrt_nonneg L
    have hu2 : u ^ 2 = L := Real.sq_sqrt hL_nn
    have ha1 : kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) = u ^ 3 := by
      rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero]
      change (1 / L ^ 2) ^ (-(3 / 4 : ℝ)) = u ^ 3
      rw [← hu2, ← pow_mul, one_div, ← Real.rpow_natCast u 4, ← Real.rpow_neg hu0,
        ← Real.rpow_mul hu0]; norm_num
    have hK1 : k * u ^ 3 ≤ (blockDeg k 1 T : ℝ) / Real.exp 2 := by
      rw [le_div_iff₀ (Real.exp_pos 2), blockDeg_def, ha1]
      exact (le_of_eq (by ring)).trans (Nat.le_ceil _)
    have hexp_pre : Real.exp (-12 * ((blockDeg k 1 T : ℝ) / Real.exp 2)) ≤
        Real.exp (-12 * k * u ^ 3) := Real.exp_le_exp.mpr (by linarith only [hK1])
    have hcP_sq : ∑ p ∈ primeBlock 1 T, ‖cP p‖ ^ 2 ≤ L + CM :=
      (Finset.sum_le_sum hcP_term).trans hCM_T
    have h_int : (∫ x, Real.exp (20 * ‖∑ p ∈ primeBlock 1 T, cP p * (steinhausChar p x : ℂ)‖)
        ∂μH) ≤ 2 * Real.exp (400 * (L + CM)) :=
      hi_norm.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hcP_sq])) zero_le_two)
    have hpow4 : Real.exp (-12 * k * u ^ 3) * (2 * Real.exp (400 * (L + CM))) ≤
        (2 * Real.exp (-3 * k * u ^ 3 + 100 * (L + CM))) ^ 4 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have h16 : (2 : ℝ) ≤ 2 ^ 4 := by norm_num
      have heq : Real.exp (-12 * k * u ^ 3) * Real.exp (400 * (L + CM)) =
          Real.exp ((4 : ℕ) * (-3 * k * u ^ 3 + 100 * (L + CM))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      exact (mul_le_mul h16 heq.le (by positivity) (by positivity)).trans_eq' (by ring)
    exact (mul_le_mul hexp_pre h_int (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_nonneg _)).trans hpow4
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hexp_pre : Real.exp (-12 * ((blockDeg k l' T : ℝ) / Real.exp 2)) ≤
        (1 / 2 : ℝ) ^ blockDeg k l' T := exp_neg_twelve_div_exp_two_le_half _
    have hcP_sq : ∑ p ∈ primeBlock l' T, ‖cP p‖ ^ 2 ≤ 10 :=
      (Finset.sum_le_sum hcP_term).trans (sum_primeBlock_one_div_le_ten hl2 hT10)
    have h_int : (∫ x, Real.exp (20 * ‖∑ p ∈ primeBlock l' T, cP p * (steinhausChar p x : ℂ)‖)
        ∂μH) ≤ 2 * Real.exp 4000 :=
      hi_norm.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hcP_sq])) zero_le_two)
    exact (mul_le_mul hexp_pre h_int (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ blockDeg k l' T)).trans
      (half_pow_mul_exp_4000_le _)

end Papers.arxiv_2106_03057
