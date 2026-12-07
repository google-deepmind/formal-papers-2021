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

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Cross-Product Steinhaus Integral Bounds for Proposition 3.6

This module establishes the good-prime cross-product integral bound `integral_good_C_S_le`,
four-way Cauchy–Schwarz helper `integral_four_mul_le`, and fourth-moment cross-prime integral
bound `integral_E_cross_four_le` used in Proposition 3.6 of Peng Gao's paper *Sharp lower bounds
for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`, Subsection 3.10).
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology
open RiemannZeta.DerivativeMoments SteinhausMultiplicative

private lemma crossProdLinCoeff_sq_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) {M j : ℕ}
    (hj1 : 1 ≤ j) {T U Y : ℝ} (hU25 : Real.exp (Real.exp 25) ≤ U) {S_U S_T : Finset ℕ}
    {p : ℕ} (hpp : p.Prime) :
    crossProdLinCoeff k M j T U Y S_U S_T p ^ 2 ≤ 4 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
  have hw_bd : (if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
      kirilaWeight Y j U p else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    split_ifs with hc
    · obtain ⟨l, hl, hpl⟩ := Finset.mem_biUnion.mp hc
      exact kirilaWeight_mem_Icc_of_mem_biUnion hj1 hU25
        (Finset.mem_biUnion.mpr ⟨l, (Finset.mem_sdiff.mp hl).1, hpl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
  have hind_bd : (if p ∈ (Finset.Icc 1 (kirilaJ M T) \ S_T).biUnion (primeBlock · T) then
      (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by split_ifs <;> norm_num
  have hnum : (if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
        kirilaWeight Y j U p else 0) + (k - 1) *
      (if p ∈ (Finset.Icc 1 (kirilaJ M T) \ S_T).biUnion (primeBlock · T) then (1 : ℝ) else 0) ∈
      Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith only [hw_bd.1, hw_bd.2, hind_bd.1, hind_bd.2, hk0, hk2],
     by nlinarith only [hw_bd.1, hw_bd.2, hind_bd.1, hind_bd.2, hk0, hk2]⟩
  have ha_eq : crossProdLinCoeff k M j T U Y S_U S_T p =
      2 * ((if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
        kirilaWeight Y j U p else 0) + (k - 1) *
      (if p ∈ (Finset.Icc 1 (kirilaJ M T) \ S_T).biUnion (primeBlock · T) then (1 : ℝ) else 0)) /
      Real.sqrt p := by
    rw [crossProdLinCoeff_def]; split_ifs <;> ring
  rw [ha_eq, div_pow, mul_pow, Real.sq_sqrt hp_pos.le]
  exact div_le_div_of_nonneg_right (by nlinarith only [hnum.1, hnum.2]) hp_pos.le

private lemma crossProdQuadCoeff_bounds {j : ℕ} (hj1 : 1 ≤ j) {U Y : ℝ} (hU1 : 1 < U)
    (hUe : Real.exp 1 < U) {S_U : Finset ℕ} {p : ℕ} (hpp : p.Prime) :
    0 ≤ crossProdQuadCoeff j U Y S_U p ∧
      crossProdQuadCoeff j U Y S_U p ≤ 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
  rw [crossProdQuadCoeff_def]; split_ifs with hc
  · have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha j U :=
      hc.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hU1.le (kirilaAlpha_mono hj1 U))
    have hw0 := kirilaWeight_nonneg (Y := Y) hU1 hp2_le
    have hw_h := kirilaWeight_prime_sq_le_half (Y := Y) hj1 hUe hpp
    exact ⟨div_nonneg (by linarith) hp_pos.le,
      div_le_div_of_nonneg_right (by linarith) hp_pos.le⟩
  · exact ⟨le_rfl, by positivity⟩

/-- Steinhaus expectation bound over good cross-primes `C_S`. -/
theorem integral_good_C_S_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) {M j : ℕ}
    (hM : 2 ≤ M) {T U Y : ℝ} (hU25 : Real.exp (Real.exp 25) ≤ U)
    (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U)
    (hTU : T ^ (3 / 4 : ℝ) ≤ U) (hUT : U ≤ T)
    (hj1 : 1 ≤ j) (hjJ : j ≤ kirilaJ M U) (S_U S_T A_S : Finset ℕ)
    (hA_U : ∀ l ∈ S_U, primeBlock l U ⊆ A_S) (hA_T : ∀ l' ∈ S_T, primeBlock l' T ⊆ A_S) :
    let J_U := kirilaJ M U; let J_T := kirilaJ M T
    let P_all := (Finset.Icc 1 J_U).biUnion (primeBlock · U) ∪
      (Finset.Icc 1 J_T).biUnion (primeBlock · T)
    let C_S := P_all \ A_S
    (∫ x : ℕ → Circle, crossProdExpr k M j T U Y S_U S_T C_S x ∂μH) ≤
      Real.exp (4 + 3 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
        (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
        (Real.log T) ^ (k ^ 2) := by
  intro J_U J_T P_all C_S
  have hT25 : Real.exp (Real.exp 25) ≤ T := hU25.trans hUT
  have hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := hUM.trans hUT
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  obtain ⟨_, hT1, _, _⟩ := T_bounds_25 hT25
  have hC_prime : ∀ p ∈ C_S, p.Prime := fun p hp ↦ by
    obtain h1 | h2 := Finset.mem_union.mp (Finset.mem_sdiff.mp hp).1
    · obtain ⟨_, _, hpU⟩ := Finset.mem_biUnion.mp h1; exact prime_of_mem_primeBlock hpU
    · obtain ⟨_, _, hpT⟩ := Finset.mem_biUnion.mp h2; exact prime_of_mem_primeBlock hpT
  let a_pt := crossProdLinCoeff k M j T U Y S_U S_T
  let b_pt := crossProdQuadCoeff j U Y S_U
  rw [show crossProdExpr k M j T U Y S_U S_T C_S =
      fun x ↦ ∏ p ∈ C_S, Real.exp (a_pt p * (x (Nat.primeCounting p - 1) : ℂ).re +
        b_pt p * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re) from
      funext (crossProdExpr_eq_prod k M j hU1 hT1 Y S_U S_T C_S hC_prime),
    integral_prod_primes_haarProb hC_prime
      (fun p w ↦ Real.exp (a_pt p * (w : ℂ).re + b_pt p * ((w : ℂ) ^ 2).re))
      fun _ _ ↦ Real.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_re.comp cont_circle_coe)).add
          (continuous_const.mul (Complex.continuous_re.comp (cont_circle_coe.pow 2))))]
  have hU_mem_iff : ∀ p ∈ C_S,
      p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) ↔
        (p : ℝ) ≤ U ^ kirilaAlpha j U := fun p hpC ↦ by
    have hpp := hC_prime p hpC
    have hpA : p ∉ A_S := (Finset.mem_sdiff.mp hpC).2
    rw [← mem_biUnion_primeBlock_le_iff hU1 hpp]
    refine ⟨fun h ↦ let ⟨l, hl, hpl⟩ := Finset.mem_biUnion.mp h
        Finset.mem_biUnion.mpr ⟨l, (Finset.mem_sdiff.mp hl).1, hpl⟩,
      fun h ↦ ?_⟩
    obtain ⟨l, hl, hpl⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_sdiff.mpr
      ⟨hl, fun hS ↦ hpA (hA_U l hS hpl)⟩, hpl⟩
  have hT_mem_iff : ∀ p ∈ C_S,
      p ∈ (Finset.Icc 1 J_T \ S_T).biUnion (primeBlock · T) ↔
        (p : ℝ) ≤ T ^ kirilaAlpha J_T T := fun p hpC ↦ by
    have hpp := hC_prime p hpC
    have hpA : p ∉ A_S := (Finset.mem_sdiff.mp hpC).2
    rw [← mem_biUnion_primeBlock_le_iff hT1 hpp]
    refine ⟨fun h ↦ let ⟨l', hl', hpl'⟩ := Finset.mem_biUnion.mp h
        Finset.mem_biUnion.mpr ⟨l', (Finset.mem_sdiff.mp hl').1, hpl'⟩,
      fun h ↦ ?_⟩
    obtain ⟨l', hl', hpl'⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨l', Finset.mem_sdiff.mpr
      ⟨hl', fun hS ↦ hpA (hA_T l' hS hpl')⟩, hpl'⟩
  have hprod_pt : ∀ p ∈ C_S,
      (∫ w : Circle, Real.exp (a_pt p * (w : ℂ).re + b_pt p * ((w : ℂ) ^ 2).re)
          ∂TauCeti.haarProb Circle) ≤
        Real.exp (3 / (p : ℝ) ^ 2 + a_pt p ^ 2 / 4) := fun p hpC ↦ by
    have hpp := hC_prime p hpC
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hpp.two_le
    have hb_bd := crossProdQuadCoeff_bounds (Y := Y) (S_U := S_U) hj1 hU1 hUe hpp
    have hb_abs : |b_pt p| ≤ 1 := by
      rw [abs_of_nonneg hb_bd.1]
      exact hb_bd.2.trans ((div_le_one hp_pos).mpr (by linarith))
    have ha_sq := crossProdLinCoeff_sq_le (k := k) hk0 hk2 (M := M) (T := T) (Y := Y)
      (S_U := S_U) (S_T := S_T) hj1 hU25 hpp
    have hbr : 1 + |b_pt p| * (a_pt p ^ 2 / 8) + 2 * b_pt p ^ 2 ≤
        Real.exp (3 / (p : ℝ) ^ 2) := by
      have hb2 : b_pt p ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
        simpa [div_pow] using pow_le_pow_left₀ hb_bd.1 hb_bd.2 2
      have hba := mul_le_mul hb_bd.2
        (div_le_div_of_nonneg_right ha_sq (by norm_num : (0 : ℝ) ≤ 8))
        (by positivity) (by positivity)
      rw [abs_of_nonneg hb_bd.1]
      linarith only [Real.add_one_le_exp (3 / (p : ℝ) ^ 2), hb2, hba,
        show (1 / (p : ℝ)) * ((4 / (p : ℝ)) / 8) = 1 / 2 * (1 / (p : ℝ) ^ 2) by ring,
        (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2),
        show 3 / (p : ℝ) ^ 2 = 3 * (1 / (p : ℝ) ^ 2) by ring]
    rw [Real.exp_add]
    exact (circle_integral_exp_cos_add_cos_two_le hb_abs).trans
      (mul_le_mul hbr (besselI_zero_le_exp_sq_div_four (a_pt p))
        (besselI_zero_left_pos _).le (by positivity))
  refine (Finset.prod_le_prod₀
    (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) hprod_pt).trans ?_
  rw [Finset.prod_congr rfl (fun (p : ℕ) _ ↦ Real.exp_add (3 / (p : ℝ) ^ 2) (a_pt p ^ 2 / 4)),
    Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum]
  have hsq_sum : ∑ p ∈ C_S, 3 / (p : ℝ) ^ 2 ≤ 3 := by
    rw [show ∑ p ∈ C_S, 3 / (p : ℝ) ^ 2 = 3 * ∑ p ∈ C_S, 1 / (p : ℝ) ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
    linarith only [sum_inv_sq_le_one (S := C_S) fun p hp ↦ (hC_prime p hp).two_le]
  set U_cut : ℝ := U ^ kirilaAlpha j U
  set T_cut : ℝ := T ^ kirilaAlpha J_T T
  have hU_cut_nn : 0 ≤ U_cut := Real.rpow_nonneg (zero_le_one.trans hU1.le) _
  have hT_cut_nn : 0 ≤ T_cut := Real.rpow_nonneg (zero_le_one.trans hT1.le) _
  let t1 : ℕ → ℝ := fun p ↦ if (p : ℝ) ≤ U_cut ∧ (p : ℝ) ≤ T_cut then k ^ 2 / (p : ℝ) else 0
  let t1w : ℕ → ℝ :=
    fun p ↦ if (p : ℝ) ≤ U_cut ∧ (p : ℝ) ≤ T_cut then (1 - kirilaWeight Y j U p) / (p : ℝ) else 0
  let t2 : ℕ → ℝ := fun p ↦ if U_cut < (p : ℝ) ∧ (p : ℝ) ≤ T_cut then 1 / (p : ℝ) else 0
  let t3 : ℕ → ℝ := fun p ↦ if T_cut < (p : ℝ) ∧ (p : ℝ) ≤ U_cut then 1 / (p : ℝ) else 0
  have ha_region : ∀ p ∈ C_S, a_pt p ^ 2 / 4 ≤ t1 p + t1w p + t2 p + t3 p := fun p hpC ↦ by
    have hpp := hC_prime p hpC
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have ht_eq : a_pt p ^ 2 / 4 =
        ((if (p : ℝ) ≤ U_cut then kirilaWeight Y j U p else 0) +
          (k - 1) * (if (p : ℝ) ≤ T_cut then (1 : ℝ) else 0)) ^ 2 / (p : ℝ) := by
      have ha_eq : a_pt p = 2 * ((if (p : ℝ) ≤ U_cut then kirilaWeight Y j U p else 0) +
          (k - 1) * (if (p : ℝ) ≤ T_cut then (1 : ℝ) else 0)) / Real.sqrt p := by
        dsimp only [a_pt]; rw [crossProdLinCoeff_def]
        have hU_ite : (if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
            2 * kirilaWeight Y j U p / Real.sqrt p else 0) =
            if (p : ℝ) ≤ U_cut then 2 * kirilaWeight Y j U p / Real.sqrt p else 0 := by
          by_cases h : (p : ℝ) ≤ U_cut
          · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ((hU_mem_iff p hpC).mpr h) hc),
              ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]
          · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd ((hU_mem_iff p hpC).mp hc) h),
              ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
        have hT_ite : (if p ∈ (Finset.Icc 1 J_T \ S_T).biUnion (primeBlock · T) then
            2 * (k - 1) / Real.sqrt p else 0) =
            if (p : ℝ) ≤ T_cut then 2 * (k - 1) / Real.sqrt p else 0 := by
          by_cases h : (p : ℝ) ≤ T_cut
          · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ((hT_mem_iff p hpC).mpr h) hc),
              ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]
          · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd ((hT_mem_iff p hpC).mp hc) h),
              ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
        change _ + _ = _
        rw [hU_ite, hT_ite]
        split_ifs <;> ring
      rw [ha_eq, div_pow, mul_pow, Real.sq_sqrt hp_pos.le]; ring
    rw [ht_eq]
    dsimp only [t1, t1w, t2, t3]
    by_cases hpU : (p : ℝ) ≤ U_cut <;> by_cases hpT : (p : ℝ) ≤ T_cut
    · have hw := kirilaWeight_mem_Icc_of_mem_biUnion (Y := Y) hj1 hU25
        ((mem_biUnion_primeBlock_le_iff hU1 hpp).mpr hpU)
      have hdiff : (kirilaWeight Y j U p + (k - 1)) ^ 2 ≤ k ^ 2 + (1 - kirilaWeight Y j U p) := by
        nlinarith only [hw.1, hw.2, hk0]
      have hnotU : ¬ U_cut < (p : ℝ) := not_lt.mpr hpU
      have hnotT : ¬ T_cut < (p : ℝ) := not_lt.mpr hpT
      simp only [hpU, hpT, hnotU, hnotT, and_self, false_and, ↓reduceIte, mul_one, add_zero]
      calc (kirilaWeight Y j U p + (k - 1)) ^ 2 / (p : ℝ)
          ≤ (k ^ 2 + (1 - kirilaWeight Y j U p)) / (p : ℝ) :=
            div_le_div_of_nonneg_right hdiff hp_pos.le
        _ = k ^ 2 / (p : ℝ) + (1 - kirilaWeight Y j U p) / (p : ℝ) := by ring
    · have hw := kirilaWeight_mem_Icc_of_mem_biUnion (Y := Y) hj1 hU25
        ((mem_biUnion_primeBlock_le_iff hU1 hpp).mpr hpU)
      have hT_lt : T_cut < (p : ℝ) := lt_of_not_ge hpT
      simp only [hpU, hpT, hT_lt, and_false, and_self, ↓reduceIte,
        mul_zero, add_zero, zero_add]
      exact div_le_div_of_nonneg_right (by nlinarith only [hw.1, hw.2]) hp_pos.le
    · have hU_lt : U_cut < (p : ℝ) := lt_of_not_ge hpU
      simp only [hpU, hpT, hU_lt, and_false, and_self, and_true, ↓reduceIte,
        zero_add, mul_one, add_zero]
      exact div_le_div_of_nonneg_right (by nlinarith only [hk0, hk2]) hp_pos.le
    · simp only [hpU, hpT, and_false, ↓reduceIte, mul_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), zero_div, le_refl]
  have hsum_split : ∑ p ∈ C_S, a_pt p ^ 2 / 4 ≤
      (∑ p ∈ C_S, t1 p) + (∑ p ∈ C_S, t1w p) + (∑ p ∈ C_S, t2 p) + (∑ p ∈ C_S, t3 p) := by
    refine (Finset.sum_le_sum ha_region).trans_eq ?_
    simp only [Finset.sum_add_distrib]
  have h1_bd : ∑ p ∈ C_S, t1 p ≤
      k ^ 2 * (Real.log (Real.log T) + (|EulerProduct.meisselMertensConstant| + 16)) := by
    dsimp only [t1]; rw [← Finset.sum_filter]
    have hsub : C_S.filter (fun p : ℕ ↦ (p : ℝ) ≤ U_cut ∧ (p : ℝ) ≤ T_cut) ⊆
        (Finset.Iic ⌊T_cut⌋₊).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hpC, _, hpT⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor hpT), hC_prime p hpC⟩
    calc ∑ p ∈ C_S.filter (fun p : ℕ ↦ (p : ℝ) ≤ U_cut ∧ (p : ℝ) ≤ T_cut), k ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Iic ⌊T_cut⌋₊).filter Nat.Prime, k ^ 2 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = k ^ 2 * ∑ p ∈ (Finset.Iic ⌊T_cut⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ k ^ 2 * (Real.log (Real.log T) + (|EulerProduct.meisselMertensConstant| + 16)) :=
          mul_le_mul_of_nonneg_left (sum_primesLE_one_div_le_log_log_add hT25 hM hTM)
            (sq_nonneg _)
  have h1w_bd : ∑ p ∈ C_S, t1w p ≤ 4 := by
    dsimp only [t1w]; rw [← Finset.sum_filter]
    have hsub : C_S.filter (fun p : ℕ ↦ (p : ℝ) ≤ U_cut ∧ (p : ℝ) ≤ T_cut) ⊆
        (Finset.Iic ⌊U_cut⌋₊).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hpC, hpU, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor hpU), hC_prime p hpC⟩
    have hnn : ∀ p ∈ (Finset.Iic ⌊U_cut⌋₊).filter Nat.Prime,
        0 ≤ (1 - kirilaWeight Y j U p) / (p : ℝ) := fun p hp ↦ by
      have hpp := (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith only [kirilaWeight_prime_le_one (Y := Y) hj1 hUe hpp])
        (Nat.cast_nonneg _)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hnn p hp).trans
      (sum_prime_one_sub_kirilaWeight_div_le hj1 hU25)
  have h2_bd : Real.exp (∑ p ∈ C_S, t2 p) ≤
      Real.exp 2 * (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) := by
    dsimp only [t2]; rw [← Finset.sum_filter]
    have hsub : C_S.filter (fun p : ℕ ↦ U_cut < (p : ℝ) ∧ (p : ℝ) ≤ T_cut) ⊆
        (Finset.Ioc ⌊U_cut⌋₊ ⌊T_cut⌋₊).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hpC, hpU, hpT⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Nat.floor_lt hU_cut_nn).mpr hpU, Nat.le_floor hpT⟩, hC_prime p hpC⟩
    refine (Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ by positivity)).trans ?_
    dsimp only [J_U]; rw [mul_ite]
    simpa only [U_cut, T_cut, mul_assoc] using
      sum_region2_one_div_le hM hU25 hUM hTU hUT hj1 hjJ
  have h3_bd : ∑ p ∈ C_S, t3 p ≤ 10 := by
    dsimp only [t3]; rw [← Finset.sum_filter]
    have hsub : C_S.filter (fun p : ℕ ↦ T_cut < (p : ℝ) ∧ (p : ℝ) ≤ U_cut) ⊆
        (Finset.Ioc ⌊T_cut⌋₊ ⌊U_cut⌋₊).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hpC, hpT, hpU⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Nat.floor_lt hT_cut_nn).mpr hpT, Nat.le_floor hpU⟩, hC_prime p hpC⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_region3_one_div_le_ten hU25 hUM hUT hjJ)
  have hexp_a : Real.exp (∑ p ∈ C_S, a_pt p ^ 2 / 4) ≤
      Real.exp (4 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
        (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
        (Real.log T) ^ (k ^ 2) := by
    have hlogT_pos : 0 < Real.log T := Real.log_pos hT1
    have hrpow : Real.exp (k ^ 2 * Real.log (Real.log T)) = (Real.log T) ^ (k ^ 2) := by
      rw [Real.rpow_def_of_pos hlogT_pos, mul_comm]
    have hexp1 : Real.exp (4 + 10 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
        Real.exp 2 =
        Real.exp (4 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (∑ p ∈ C_S, a_pt p ^ 2 / 4)
        ≤ Real.exp (4 + k ^ 2 * (Real.log (Real.log T) +
              (|EulerProduct.meisselMertensConstant| + 16)) + 10 + ∑ p ∈ C_S, t2 p) :=
            Real.exp_le_exp.mpr (by linarith only [hsum_split, h1_bd, h1w_bd, h3_bd])
      _ = Real.exp (4 + 10 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
            Real.exp (k ^ 2 * Real.log (Real.log T)) * Real.exp (∑ p ∈ C_S, t2 p) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (4 + 10 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
            (Real.log T) ^ (k ^ 2) *
            (Real.exp 2 * (if j = J_U then 80 / 3
              else (16 / 3) * (1 / kirilaAlpha (j + 1) U))) := by
            rw [hrpow]; exact mul_le_mul_of_nonneg_left h2_bd (by positivity)
      _ = (Real.exp (4 + 10 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
              Real.exp 2) *
            (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
            (Real.log T) ^ (k ^ 2) := by ring
      _ = Real.exp (4 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
            (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
            (Real.log T) ^ (k ^ 2) := by rw [hexp1]
  have hexp2 : Real.exp 3 *
      Real.exp (4 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) =
      Real.exp (4 + 3 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (∑ p ∈ C_S, 3 / (p : ℝ) ^ 2) * Real.exp (∑ p ∈ C_S, a_pt p ^ 2 / 4)
      ≤ Real.exp 3 * (Real.exp (4 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
          (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
          (Real.log T) ^ (k ^ 2)) :=
        mul_le_mul (Real.exp_le_exp.mpr hsq_sum) hexp_a (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = (Real.exp 3 *
            Real.exp (4 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16))) *
          (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
          (Real.log T) ^ (k ^ 2) := by ring
    _ = Real.exp (4 + 3 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16)) *
          (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
          (Real.log T) ^ (k ^ 2) := by rw [hexp2]

/-- Four-fold Cauchy–Schwarz inequality on `μH` for nonnegative continuous functions. -/
theorem integral_four_mul_le {f₁ f₂ f₃ f₄ : (ℕ → Circle) → ℝ}
    (h1 : Continuous f₁) (h2 : Continuous f₂) (h3 : Continuous f₃) (h4 : Continuous f₄)
    (hn1 : ∀ x, 0 ≤ f₁ x) (hn2 : ∀ x, 0 ≤ f₂ x) (hn3 : ∀ x, 0 ≤ f₃ x) (hn4 : ∀ x, 0 ≤ f₄ x)
    {B₁ B₂ B₃ B₄ : ℝ} (hb1 : 0 ≤ B₁) (hb2 : 0 ≤ B₂) (hb3 : 0 ≤ B₃) (hb4 : 0 ≤ B₄)
    (hi1 : (∫ x, f₁ x ^ 4 ∂μH) ≤ B₁ ^ 4) (hi2 : (∫ x, f₂ x ^ 4 ∂μH) ≤ B₂ ^ 4)
    (hi3 : (∫ x, f₃ x ^ 4 ∂μH) ≤ B₃ ^ 4) (hi4 : (∫ x, f₄ x ^ 4 ∂μH) ≤ B₄ ^ 4) :
    (∫ x, f₁ x * f₂ x * f₃ x * f₄ x ∂μH) ≤ B₁ * B₂ * B₃ * B₄ := by
  have hm12 := (h1.mul h2).memLp_of_hasCompactSupport (μ := μH) (.of_compactSpace _) (p := 2)
  have hm34 := (h3.mul h4).memLp_of_hasCompactSupport (μ := μH) (.of_compactSpace _) (p := 2)
  have hsq12 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := μH) hm12 hm34
  have hm1 := (h1.pow 2).memLp_of_hasCompactSupport (μ := μH) (.of_compactSpace _) (p := 2)
  have hm2 := (h2.pow 2).memLp_of_hasCompactSupport (μ := μH) (.of_compactSpace _) (p := 2)
  have hm3 := (h3.pow 2).memLp_of_hasCompactSupport (μ := μH) (.of_compactSpace _) (p := 2)
  have hm4 := (h4.pow 2).memLp_of_hasCompactSupport (μ := μH) (.of_compactSpace _) (p := 2)
  have h12 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := μH) hm1 hm2
  have h34 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := μH) hm3 hm4
  have heq : (∫ x, (f₁ * f₂) x * (f₃ * f₄) x ∂μH) = ∫ x, f₁ x * f₂ x * f₃ x * f₄ x ∂μH :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; ring)
  rw [heq] at hsq12
  simp_rw [Pi.mul_apply, Pi.pow_apply, mul_pow, ← pow_mul,
    show (2 : ℕ) * 2 = 4 by norm_num] at hsq12 h12 h34
  have hpow4 : (∫ x, f₁ x * f₂ x * f₃ x * f₄ x ∂μH) ^ 4 ≤ (B₁ * B₂ * B₃ * B₄) ^ 4 := by
    have hnn12 : 0 ≤ ∫ x, f₁ x ^ 2 * f₂ x ^ 2 ∂μH :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn34 : 0 ≤ ∫ x, f₃ x ^ 2 * f₄ x ^ 2 ∂μH :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (∫ x, f₁ x * f₂ x * f₃ x * f₄ x ∂μH) ^ 4
        = ((∫ x, f₁ x * f₂ x * f₃ x * f₄ x ∂μH) ^ 2) ^ 2 := by ring
      _ ≤ ((∫ x, f₁ x ^ 2 * f₂ x ^ 2 ∂μH) * (∫ x, f₃ x ^ 2 * f₄ x ^ 2 ∂μH)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq12 2
      _ = (∫ x, f₁ x ^ 2 * f₂ x ^ 2 ∂μH) ^ 2 * (∫ x, f₃ x ^ 2 * f₄ x ^ 2 ∂μH) ^ 2 := mul_pow _ _ _
      _ ≤ ((∫ x, f₁ x ^ 4 ∂μH) * (∫ x, f₂ x ^ 4 ∂μH)) *
            ((∫ x, f₃ x ^ 4 ∂μH) * (∫ x, f₄ x ^ 4 ∂μH)) :=
          mul_le_mul h12 h34 (sq_nonneg _)
            (mul_nonneg (integral_nonneg fun _ ↦ pow_nonneg (hn1 _) 4)
              (integral_nonneg fun _ ↦ pow_nonneg (hn2 _) 4))
      _ ≤ (B₁ ^ 4 * B₂ ^ 4) * (B₃ ^ 4 * B₄ ^ 4) :=
          mul_le_mul
            (mul_le_mul hi1 hi2 (integral_nonneg fun _ ↦ pow_nonneg (hn2 _) 4) (pow_nonneg hb1 4))
            (mul_le_mul hi3 hi4 (integral_nonneg fun _ ↦ pow_nonneg (hn4 _) 4) (pow_nonneg hb3 4))
            (mul_nonneg (integral_nonneg fun _ ↦ pow_nonneg (hn3 _) 4)
              (integral_nonneg fun _ ↦ pow_nonneg (hn4 _) 4))
            (mul_nonneg (pow_nonneg hb1 4) (pow_nonneg hb2 4))
      _ = (B₁ * B₂ * B₃ * B₄) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow4

/-- Fourth-moment Steinhaus expectation bound over bad/cross primes `A_S`. -/
theorem integral_E_cross_four_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) {M j : ℕ}
    {T U Y : ℝ} (hU25 : Real.exp (Real.exp 25) ≤ U) (hUT : U ≤ T) (hj1 : 1 ≤ j)
    (S_U S_T A_S : Finset ℕ) (hA_prime : ∀ p ∈ A_S, p.Prime) :
    (∫ x : ℕ → Circle, (crossProdExpr k M j T U Y S_U S_T A_S x) ^ 4 ∂μH) ≤
      (Real.exp 21 * Real.exp (4 * ∑ p ∈ A_S, (1 / (p : ℝ)))) ^ 4 := by
  have hT25 : Real.exp (Real.exp 25) ≤ T := hU25.trans hUT
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  obtain ⟨_, hT1, _, _⟩ := T_bounds_25 hT25
  let a_A := crossProdLinCoeff k M j T U Y S_U S_T
  let b_A := crossProdQuadCoeff j U Y S_U
  have hE_pow : ∀ x : ℕ → Circle, (crossProdExpr k M j T U Y S_U S_T A_S x) ^ 4 =
      ∏ p ∈ A_S, Real.exp ((4 * a_A p) * (x (Nat.primeCounting p - 1) : ℂ).re +
        (4 * b_A p) * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re) := fun x ↦ by
    rw [crossProdExpr_eq_prod k M j hU1 hT1 Y S_U S_T A_S hA_prime x, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [show (fun x ↦ (crossProdExpr k M j T U Y S_U S_T A_S x) ^ 4) =
      fun x ↦ ∏ p ∈ A_S, Real.exp ((4 * a_A p) * (x (Nat.primeCounting p - 1) : ℂ).re +
        (4 * b_A p) * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re) from funext hE_pow,
    integral_prod_primes_haarProb hA_prime
      (fun p w ↦ Real.exp ((4 * a_A p) * (w : ℂ).re + (4 * b_A p) * ((w : ℂ) ^ 2).re))
      fun _ _ ↦ Real.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_re.comp cont_circle_coe)).add
          (continuous_const.mul (Complex.continuous_re.comp (cont_circle_coe.pow 2))))]
  have ha_sq_bd : ∀ p ∈ A_S, a_A p ^ 2 ≤ 4 / (p : ℝ) := fun p hpA ↦
    crossProdLinCoeff_sq_le (k := k) hk0 hk2 (M := M) (T := T) (Y := Y)
      (S_U := S_U) (S_T := S_T) hj1 hU25 (hA_prime p hpA)
  have hb_bd : ∀ p ∈ A_S, 0 ≤ b_A p ∧ b_A p ≤ 1 / (p : ℝ) := fun p hpA ↦
    crossProdQuadCoeff_bounds (Y := Y) (S_U := S_U) hj1 hU1 hUe (hA_prime p hpA)
  rw [← Finset.prod_filter_mul_prod_filter_not A_S (fun p ↦ p < 5)]
  have hsmall_pt : ∀ p ∈ A_S.filter (· < 5),
      (∫ w : Circle, Real.exp ((4 * a_A p) * (w : ℂ).re + (4 * b_A p) * ((w : ℂ) ^ 2).re)
          ∂TauCeti.haarProb Circle) ≤ Real.exp 10 := fun p hp ↦ by
    have hpA := (Finset.mem_filter.mp hp).1
    have hpp := hA_prime p hpA
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hpp.two_le
    have ha_abs : |a_A p| ≤ 2 := by
      have ha4 : a_A p ^ 2 ≤ 4 := (ha_sq_bd p hpA).trans
        (div_le_self (by norm_num) (by linarith))
      rw [← sq_abs] at ha4
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num) (by linarith)
    have hpt : ∀ w : Circle,
        Real.exp ((4 * a_A p) * (w : ℂ).re + (4 * b_A p) * ((w : ℂ) ^ 2).re) ≤
          Real.exp 10 := fun w ↦ by
      have hw1 : |(w : ℂ).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe w)
      have hw2 : |((w : ℂ) ^ 2).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, Circle.norm_coe, one_pow])
      have ht1 : (4 * a_A p) * (w : ℂ).re ≤ 8 := by
        calc (4 * a_A p) * (w : ℂ).re ≤ |(4 * a_A p) * (w : ℂ).re| := le_abs_self _
          _ = 4 * |a_A p| * |(w : ℂ).re| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 4 * 2 * 1 := by gcongr
          _ = 8 := by norm_num
      have ht2 : (4 * b_A p) * ((w : ℂ) ^ 2).re ≤ 2 := by
        have hb := hb_bd p hpA
        have hb2 : 4 * b_A p ≤ 2 := by
          have : 4 * (1 / (p : ℝ)) ≤ 2 := by
            rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
          linarith only [hb.2, this]
        calc (4 * b_A p) * ((w : ℂ) ^ 2).re ≤ |(4 * b_A p) * ((w : ℂ) ^ 2).re| := le_abs_self _
          _ = (4 * b_A p) * |((w : ℂ) ^ 2).re| := by
              rw [abs_mul, abs_of_nonneg (by linarith only [hb.1])]
          _ ≤ 2 * 1 := mul_le_mul hb2 hw2 (abs_nonneg _) (by norm_num)
          _ = 2 := by norm_num
      exact Real.exp_le_exp.mpr (by linarith only [ht1, ht2])
    have hcont : Continuous (fun w : Circle ↦
        Real.exp ((4 * a_A p) * (w : ℂ).re + (4 * b_A p) * ((w : ℂ) ^ 2).re)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_re.comp cont_circle_coe)).add
          (continuous_const.mul (Complex.continuous_re.comp (cont_circle_coe.pow 2))))
    refine (integral_mono (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _) hpt).trans_eq ?_
    simp only [integral_const, probReal_univ, one_smul]
  have hsmall_prod : ∏ p ∈ A_S.filter (· < 5),
      (∫ w : Circle, Real.exp ((4 * a_A p) * (w : ℂ).re + (4 * b_A p) * ((w : ℂ) ^ 2).re)
          ∂TauCeti.haarProb Circle) ≤ Real.exp 20 := by
    have hcard : (A_S.filter (· < 5)).card ≤ 2 := by
      have hsub : A_S.filter (· < 5) ⊆ ({2, 3} : Finset ℕ) := fun p hp ↦ by
        obtain ⟨hpA, hlt⟩ := Finset.mem_filter.mp hp
        have hpp := hA_prime p hpA
        have h2 := hpp.two_le
        have hne4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hpp (by decide)
        have : p = 2 ∨ p = 3 := by omega
        rcases this with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (by decide)
    calc ∏ p ∈ A_S.filter (· < 5),
          (∫ w : Circle, Real.exp ((4 * a_A p) * (w : ℂ).re + (4 * b_A p) * ((w : ℂ) ^ 2).re)
              ∂TauCeti.haarProb Circle)
        ≤ ∏ _ ∈ A_S.filter (· < 5), Real.exp 10 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) hsmall_pt
      _ = Real.exp ((A_S.filter (· < 5)).card * 10) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 20 := Real.exp_le_exp.mpr (by
          have : ((A_S.filter (· < 5)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
          linarith only [this])
  have hbig_pt : ∀ p ∈ A_S.filter (fun p ↦ ¬ p < 5),
      (∫ w : Circle, Real.exp ((4 * a_A p) * (w : ℂ).re + (4 * b_A p) * ((w : ℂ) ^ 2).re)
          ∂TauCeti.haarProb Circle) ≤ Real.exp (64 / (p : ℝ) ^ 2 + 16 / (p : ℝ)) :=
    fun p hp ↦ by
      obtain ⟨hpA, hnot⟩ := Finset.mem_filter.mp hp
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (not_lt.mp hnot)
      have hp_pos : (0 : ℝ) < p := by linarith
      have hb := hb_bd p hpA
      have hb_abs : |4 * b_A p| ≤ 1 := by
        rw [abs_of_nonneg (by linarith only [hb.1])]
        have h4p : 4 * (1 / (p : ℝ)) ≤ 1 := by rw [mul_one_div, div_le_one hp_pos]; linarith
        linarith only [hb.2, h4p]
      have ha4_sq : (4 * a_A p) ^ 2 ≤ 64 / (p : ℝ) := by
        calc (4 * a_A p) ^ 2 = 16 * a_A p ^ 2 := by ring
          _ ≤ 16 * (4 / (p : ℝ)) := mul_le_mul_of_nonneg_left (ha_sq_bd p hpA) (by norm_num)
          _ = 64 / (p : ℝ) := by ring
      have hbr : 1 + |4 * b_A p| * ((4 * a_A p) ^ 2 / 8) + 2 * (4 * b_A p) ^ 2 ≤
          Real.exp (64 / (p : ℝ) ^ 2) := by
        have h4b_le : 4 * b_A p ≤ 4 / (p : ℝ) :=
          (mul_le_mul_of_nonneg_left hb.2 (by norm_num)).trans_eq (by ring)
        have h4b_sq : (4 * b_A p) ^ 2 ≤ 16 / (p : ℝ) ^ 2 :=
          (pow_le_pow_left₀ (by linarith only [hb.1]) h4b_le 2).trans_eq (by ring)
        have hba := mul_le_mul h4b_le
          (div_le_div_of_nonneg_right ha4_sq (by norm_num : (0 : ℝ) ≤ 8))
          (by positivity) (by positivity)
        rw [abs_of_nonneg (by linarith only [hb.1])]
        linarith only [Real.add_one_le_exp (64 / (p : ℝ) ^ 2), h4b_sq, hba,
          show (4 / (p : ℝ)) * ((64 / (p : ℝ)) / 8) = 32 / (p : ℝ) ^ 2 by ring,
          show 32 / (p : ℝ) ^ 2 + 2 * (16 / (p : ℝ) ^ 2) = 64 / (p : ℝ) ^ 2 by ring]
      have hbes : Real.besselI 0 (4 * a_A p) ≤ Real.exp (16 / (p : ℝ)) :=
        (besselI_zero_le_exp_sq_div_four _).trans (Real.exp_le_exp.mpr
          (by linarith only [ha4_sq, show (64 / (p : ℝ)) / 4 = 16 / (p : ℝ) by ring]))
      rw [Real.exp_add]
      exact (circle_integral_exp_cos_add_cos_two_le hb_abs).trans
        (mul_le_mul hbr hbes (besselI_zero_left_pos _).le (by positivity))
  have hbig_prod : ∏ p ∈ A_S.filter (fun p ↦ ¬ p < 5),
      (∫ w : Circle, Real.exp ((4 * a_A p) * (w : ℂ).re + (4 * b_A p) * ((w : ℂ) ^ 2).re)
          ∂TauCeti.haarProb Circle) ≤ Real.exp (64 + 16 * ∑ p ∈ A_S, (1 / (p : ℝ))) := by
    have hsub : A_S.filter (fun p ↦ ¬ p < 5) ⊆ A_S := Finset.filter_subset _ _
    have hsq_bd : ∑ p ∈ A_S.filter (fun p ↦ ¬ p < 5), 64 / (p : ℝ) ^ 2 ≤ 64 := by
      rw [show ∑ p ∈ A_S.filter (fun p ↦ ¬ p < 5), 64 / (p : ℝ) ^ 2 =
        64 * ∑ p ∈ A_S.filter (fun p ↦ ¬ p < 5), 1 / (p : ℝ) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
      linarith only [sum_inv_sq_le_one (S := A_S.filter (fun p ↦ ¬ p < 5))
        fun p hp ↦ (hA_prime p (hsub hp)).two_le]
    have hrec_bd : ∑ p ∈ A_S.filter (fun p ↦ ¬ p < 5), 16 / (p : ℝ) ≤
        16 * ∑ p ∈ A_S, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      hbig_pt).trans ?_
    rw [← Real.exp_sum, Finset.sum_add_distrib]
    exact Real.exp_le_exp.mpr (add_le_add hsq_bd hrec_bd)
  calc (∏ p ∈ A_S.filter (· < 5), _) * (∏ p ∈ A_S.filter (fun p ↦ ¬ p < 5), _)
      ≤ Real.exp 20 * Real.exp (64 + 16 * ∑ p ∈ A_S, (1 / (p : ℝ))) :=
        mul_le_mul hsmall_prod hbig_prod
          (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (Real.exp_nonneg _)
    _ = (Real.exp 21 * Real.exp (4 * ∑ p ∈ A_S, (1 / (p : ℝ)))) ^ 4 := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring

end Papers.arxiv_2106_03057
