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

public import Papers.arxiv_2106_03057.Defs
public import Papers.arxiv_2106_03057.Prop4OffDiag

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Global Region A and Region B Bounds for Proposition 3.4

This module establishes the global product bounds `prod_blockOffDiag_caseA_le` (Region A,
`K₁ < 2 Ω(L₁)`) and `prod_blockOffDiag_caseB_le` (Region B, `2 Ω(L₁) ≤ K₁`) for the factored
off-diagonal sum in `Prop4.lean`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction
open RiemannZeta.DerivativeMoments

private lemma blockFactor_dvd'' {j : ℕ} {T : ℝ} {n : ℕ} (hn : n ≠ 0) :
    blockFactor j T n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (blockFactor_pos j T n).ne' hn]
  intro q; rw [blockFactor_factorization]; split_ifs <;> simp

private lemma prod_primeBlock_one_add_le {M : ℕ} (k : ℝ) {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hT_x : 2 ≤ T ^ kirilaAlpha (kirilaJ M T) T)
    (hT_mert : 15 / Real.log (T ^ kirilaAlpha (kirilaJ M T) T) ≤ 1) :
    ∏ j ∈ Finset.Icc 1 (kirilaJ M T), ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) ≤
      Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
        (kirilaAlpha (kirilaJ M T) T * Real.log T) ^ (k ^ 2) := by
  set J := kirilaJ M T
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [Real.exp_pos (10 ^ ((M : ℝ) / 2))])).trans_le hT
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) (fun j ↦ primeBlock j T) :=
    fun j₁ hj₁ j₂ hj₂ hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact primeBlock_disjoint (Finset.mem_Icc.mp hj₁).1 hlt hT1
      · exact (primeBlock_disjoint (Finset.mem_Icc.mp hj₂).1 hlt hT1).symm
  set P_J := (Finset.Icc 1 ⌊T ^ kirilaAlpha J T⌋₊).filter Nat.Prime
  have hP_J_eq : (Finset.Icc 1 J).biUnion (primeBlock · T) = P_J := by
    rw [biUnion_primeBlock_eq J hT1]
    ext p; simp only [P_J, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
    exact ⟨fun ⟨h2, hp⟩ ↦ ⟨⟨hp.one_lt.le, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨h2, hp⟩⟩
  have hmert :=
    (abs_le.mp (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hT_x)).2
  have hlog_alpha : 0 < kirilaAlpha J T * Real.log T := by
    rw [← Real.log_rpow hT_pos]; exact Real.log_pos (by linarith)
  have hsum_le : ∑ p ∈ P_J, (1 / (p : ℝ)) ≤
      Real.log (kirilaAlpha J T * Real.log T) + EulerProduct.meisselMertensConstant + 1 := by
    rw [← Real.log_rpow hT_pos]; linarith
  calc ∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))
      = ∏ p ∈ P_J, (1 + k ^ 2 / (p : ℝ)) := by rw [← Finset.prod_biUnion hdisj, hP_J_eq]
    _ ≤ ∏ p ∈ P_J, Real.exp (k ^ 2 / (p : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦
          (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
    _ = Real.exp (k ^ 2 * ∑ p ∈ P_J, (1 / (p : ℝ))) := by
        rw [← Real.exp_sum, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp (k ^ 2 * (Real.log (kirilaAlpha J T * Real.log T) +
          EulerProduct.meisselMertensConstant + 1)) := Real.exp_le_exp.mpr (by gcongr)
    _ = Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by
        rw [Real.rpow_def_of_pos hlog_alpha, ← Real.exp_add]; congr 1; ring

private lemma prod_primeBlock_one_add_sq_le {M : ℕ} (k : ℝ) {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
        ∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2) ≤
      Real.exp (2 * primePairConst k) := by
  set J := kirilaJ M T
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [Real.exp_pos (10 ^ ((M : ℝ) / 2))])).trans_le hT
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) (fun j ↦ primeBlock j T) :=
    fun j₁ hj₁ j₂ hj₂ hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact primeBlock_disjoint (Finset.mem_Icc.mp hj₁).1 hlt hT1
      · exact (primeBlock_disjoint (Finset.mem_Icc.mp hj₂).1 hlt hT1).symm
  set P_J := (Finset.Icc 1 ⌊T ^ kirilaAlpha J T⌋₊).filter Nat.Prime
  have hP_J_eq : (Finset.Icc 1 J).biUnion (primeBlock · T) = P_J := by
    rw [biUnion_primeBlock_eq J hT1]
    ext p; simp only [P_J, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
    exact ⟨fun ⟨h2, hp⟩ ↦ ⟨⟨hp.one_lt.le, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨h2, hp⟩⟩
  have hP_J_pr : ∀ p ∈ P_J, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsum2 := sum_prime_one_div_sq_le_two hP_J_pr
  calc ∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2)
      = ∏ p ∈ P_J, (1 + primePairConst k / (p : ℝ) ^ 2) := by
        rw [← Finset.prod_biUnion hdisj, hP_J_eq]
    _ ≤ ∏ p ∈ P_J, Real.exp (primePairConst k / (p : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ add_nonneg zero_le_one
          (div_nonneg (primePairConst_nonneg k) (sq_nonneg _))) fun p _ ↦
          (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
    _ = Real.exp (primePairConst k * ∑ p ∈ P_J, (1 / (p : ℝ) ^ 2)) := by
        rw [← Real.exp_sum, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp (2 * primePairConst k) :=
        Real.exp_le_exp.mpr (by nlinarith [primePairConst_nonneg k])

private lemma kirilaJ_sub_one_le {M : ℕ} {T : ℝ}
    (hT : Real.exp (Real.exp (max 10 (10 ^ ((M : ℝ) / 2)))) ≤ T) :
    ((kirilaJ M T - 1 : ℕ) : ℝ) ≤ (Real.log 20 + 2 * Real.log (Real.log T)) / Real.log 2 := by
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_right _ _))).trans hT
  have hT_10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT
  have hlogT : Real.exp 10 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_10
  have hu : 10 ≤ Real.log (Real.log T) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT
  set u := Real.log (Real.log T)
  set J := kirilaJ M T
  have hJ2 : 2 ≤ J := two_le_kirilaJ hT_M
  have ha_le : kirilaAlpha J T ≤ 20 := by
    have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact (kirilaAlpha_le_twenty_mul hT_M le_rfl).trans (by linarith)
  have hpow : (2 : ℝ) ^ (J - 1) ≤ 20 * u ^ 2 := calc
    (2 : ℝ) ^ (J - 1) ≤ (20 : ℝ) ^ (J - 1) := pow_le_pow_left₀ zero_le_two (by norm_num) _
    _ = kirilaAlpha J T * u ^ 2 := by
        rw [kirilaAlpha_of_pos (by omega : 1 ≤ J) T]; dsimp only [u]
        field_simp [(by linarith : Real.log (Real.log T) ≠ 0)]
    _ ≤ 20 * u ^ 2 := mul_le_mul_of_nonneg_right ha_le (sq_nonneg _)
  have hlog_pow := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) (sq_pos_of_pos (by linarith)).ne',
    Real.log_pow, Nat.cast_ofNat] at hlog_pow
  have hlogu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith)

/-- Global Region A (`K₁ < 2 Ω(L₁)`) product bound for `offDiagErr`. -/
theorem prod_blockOffDiag_caseA_le {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hT : Real.exp (Real.exp (max 10 (10 ^ ((M : ℝ) / 2)))) ≤ T)
    (hT_x : 2 ≤ T ^ kirilaAlpha (kirilaJ M T) T)
    (hT_mert : 15 / Real.log (T ^ kirilaAlpha (kirilaJ M T) T) ≤ 1)
    {Cmm : ℝ} (hmm : ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ)) ≤ Real.log (Real.log T) + Cmm)
    {L : ℕ} (hL0 : L ≠ 0) (hL_card : L.primeFactors.card ≤ 2)
    (hLP : ∀ p ∈ L.primeFactors, p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T))
    (hcaseA : blockDeg k 1 T < 2 * ArithmeticFunction.cardFactors (blockFactor 1 T L)) :
    ∏ j ∈ Finset.Icc 1 (kirilaJ M T), blockOffDiag k j T (blockFactor j T L) ≤
      Real.exp (8 * |k - 1| + (|k - 1| * k + k) * Cmm +
          10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
          k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
        Real.exp (((|k - 1| * k + k) + 20 * (|k - 1| * k + k) / Real.log 2) *
          Real.log (Real.log T)) *
        (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
        (kirilaAlpha (kirilaJ M T) T * Real.log T) ^ (k ^ 2) := by
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_right _ _))).trans hT
  have hT_10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [Real.exp_pos (10 : ℝ)])).trans_le hT_10
  set J := kirilaJ M T
  have hJ2 : 2 ≤ J := two_le_kirilaJ hT_M
  have hsplit : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : 1 ∉ Finset.Icc 2 J := by simp
  have h1_bd : blockOffDiag k 1 T (blockFactor 1 T L) ≤
      (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
        Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
        ∏ p ∈ primeBlock 1 T, (1 + k ^ 2 / (p : ℝ)) := by
    have hcard1 : (blockFactor 1 T L).primeFactors.card ≤ 2 :=
      (Finset.card_le_card (Nat.primeFactors_mono (blockFactor_dvd'' hL0) hL0)).trans hL_card
    have hbd := blockOffDiag_le_caseA hk le_rfl hT1 (blockFactor_pos 1 T L).ne' hcaseA
    have hexp_le : Real.exp (2 * |k - 1| * ((blockFactor 1 T L).primeFactors.card : ℝ) +
          (|k - 1| * k + k) * ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ))) ≤
        Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) := by
      refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
      · nlinarith [show ((blockFactor 1 T L).primeFactors.card : ℝ) ≤ 2 by exact_mod_cast hcard1,
          abs_nonneg (k - 1)]
      · exact mul_le_mul_of_nonneg_left hmm (by positivity)
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ by positivity))
  have hj_bd : ∀ j ∈ Finset.Icc 2 J,
      blockOffDiag k j T (blockFactor j T L) ≤
        |freeCoeff (k - 1) (blockFactor j T L)| * Real.exp (10 * (|k - 1| * k + k)) *
          ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := fun j hj ↦
    blockOffDiag_two_le_le hk (Finset.mem_Icc.mp hj).1 hT_10 (blockFactor_pos j T L).ne'
  have hfc_tail : ∏ j ∈ Finset.Icc 2 J, |freeCoeff (k - 1) (blockFactor j T L)| ≤
      Real.exp (4 * |k - 1|) := by
    set L_tail := ∏ j ∈ Finset.Icc 2 J, blockFactor j T L
    have hcop_all := blockFactor_pairwiseCoprime J hT1 L
    have hcop_tail : (Finset.Icc 2 J : Set ℕ).Pairwise
        (fun j₁ j₂ ↦ Nat.Coprime (blockFactor j₁ T L) (blockFactor j₂ T L)) :=
      hcop_all.mono (Finset.Icc_subset_Icc_left (by decide))
    have hL_tail_ne : L_tail ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (blockFactor_pos j T L).ne'
    have hL_tail_dvd : L_tail ∣ L := by
      rw [← prod_blockFactor_eq_self' J hT1 hL0 hLP, hsplit, Finset.prod_insert hnot]
      exact dvd_mul_left L_tail _
    have hcard_tail : L_tail.primeFactors.card ≤ 2 :=
      (Finset.card_le_card (Nat.primeFactors_mono hL_tail_dvd hL0)).trans hL_card
    have hprod_eq : ∏ j ∈ Finset.Icc 2 J, |freeCoeff (k - 1) (blockFactor j T L)| =
        |freeCoeff (k - 1) L_tail| := by
      rw [← Finset.abs_prod, ← freeCoeff_prod_of_pairwiseCoprime (k - 1) _ _ hcop_tail]
    rw [hprod_eq]
    refine (abs_freeCoeff_le_two_neg_exp hL_tail_ne).trans ?_
    have h2le : (2 : ℝ) ^ (-(ArithmeticFunction.cardFactors L_tail : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hexp_le : Real.exp (2 * |k - 1| * (L_tail.primeFactors.card : ℝ)) ≤
        Real.exp (4 * |k - 1|) := Real.exp_le_exp.mpr
      (by nlinarith [show (L_tail.primeFactors.card : ℝ) ≤ 2 by exact_mod_cast hcard_tail,
        abs_nonneg (k - 1)])
    calc (2 : ℝ) ^ (-(ArithmeticFunction.cardFactors L_tail : ℝ)) *
          Real.exp (2 * |k - 1| * (L_tail.primeFactors.card : ℝ))
        ≤ 1 * Real.exp (4 * |k - 1|) := mul_le_mul h2le hexp_le (Real.exp_pos _).le zero_le_one
      _ = Real.exp (4 * |k - 1|) := one_mul _
  have hprod_2J : ∏ j ∈ Finset.Icc 2 J, blockOffDiag k j T (blockFactor j T L) ≤
      Real.exp (4 * |k - 1|) * Real.exp (((J - 1 : ℕ) : ℝ) * (10 * (|k - 1| * k + k))) *
        ∏ j ∈ Finset.Icc 2 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := by
    calc ∏ j ∈ Finset.Icc 2 J, blockOffDiag k j T (blockFactor j T L)
        ≤ ∏ j ∈ Finset.Icc 2 J,
            (|freeCoeff (k - 1) (blockFactor j T L)| * Real.exp (10 * (|k - 1| * k + k)) *
              ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) :=
          Finset.prod_le_prod₀ (fun j _ ↦ blockOffDiag_nonneg k j T _) hj_bd
      _ = (∏ j ∈ Finset.Icc 2 J, |freeCoeff (k - 1) (blockFactor j T L)|) *
            (∏ _ ∈ Finset.Icc 2 J, Real.exp (10 * (|k - 1| * k + k))) *
            ∏ j ∈ Finset.Icc 2 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (∏ j ∈ Finset.Icc 2 J, |freeCoeff (k - 1) (blockFactor j T L)|) *
            Real.exp (((J - 1 : ℕ) : ℝ) * (10 * (|k - 1| * k + k))) *
            ∏ j ∈ Finset.Icc 2 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := by
          rw [Finset.prod_const, Nat.card_Icc, show J + 1 - 2 = J - 1 by omega, ← Real.exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfc_tail (Real.exp_pos _).le)
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hJ_exp : Real.exp (((J - 1 : ℕ) : ℝ) * (10 * (|k - 1| * k + k))) ≤
      Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
        (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T)) := by
    refine Real.exp_le_exp.mpr ?_
    have hJle := kirilaJ_sub_one_le hT
    have h1 : ((J - 1 : ℕ) : ℝ) * (10 * (|k - 1| * k + k)) ≤
        ((Real.log 20 + 2 * Real.log (Real.log T)) / Real.log 2) * (10 * (|k - 1| * k + k)) :=
      mul_le_mul_of_nonneg_right hJle (by positivity)
    exact h1.trans_eq (by ring)
  have heuler := prod_primeBlock_one_add_le k hT_M hT_x hT_mert
  have hprod_split : (∏ p ∈ primeBlock 1 T, (1 + k ^ 2 / (p : ℝ))) *
        (∏ j ∈ Finset.Icc 2 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) =
      ∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := by
    rw [hsplit, Finset.prod_insert hnot]
  have h1_nn : 0 ≤ (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
      Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
      ∏ p ∈ primeBlock 1 T, (1 + k ^ 2 / (p : ℝ)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.exp_pos _).le)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hexp_eq :
      Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
        Real.exp (4 * |k - 1|) *
        Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
          (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T)) *
        Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) =
      Real.exp (8 * |k - 1| + (|k - 1| * k + k) * Cmm +
          10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
          k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
        Real.exp (((|k - 1| * k + k) + 20 * (|k - 1| * k + k) / Real.log 2) *
          Real.log (Real.log T)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hstep1 : ∏ j ∈ Finset.Icc 1 J, blockOffDiag k j T (blockFactor j T L) ≤
      ((2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
          Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
          ∏ p ∈ primeBlock 1 T, (1 + k ^ 2 / (p : ℝ))) *
        (Real.exp (4 * |k - 1|) *
          Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
            (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T)) *
          ∏ j ∈ Finset.Icc 2 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) := by
    rw [hsplit, Finset.prod_insert hnot]
    refine (mul_le_mul h1_bd hprod_2J
      (Finset.prod_nonneg fun _ _ ↦ blockOffDiag_nonneg k _ T _) h1_nn).trans ?_
    gcongr
  have hstep2 :
      ((2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
          Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
          ∏ p ∈ primeBlock 1 T, (1 + k ^ 2 / (p : ℝ))) *
        (Real.exp (4 * |k - 1|) *
          Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
            (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T)) *
          ∏ j ∈ Finset.Icc 2 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) ≤
      (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
        (Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
          Real.exp (4 * |k - 1|) *
          Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
            (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T))) *
        (Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) := by
    have hrearr :
        ((2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
            Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
            ∏ p ∈ primeBlock 1 T, (1 + k ^ 2 / (p : ℝ))) *
          (Real.exp (4 * |k - 1|) *
            Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
              (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T)) *
            ∏ j ∈ Finset.Icc 2 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) =
          (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
            (Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
              Real.exp (4 * |k - 1|) *
              Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
                (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T))) *
            (∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) := by
      rw [← hprod_split]; ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_left heuler (by positivity)
  refine (hstep1.trans hstep2).trans_eq ?_
  rw [show (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
      (Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
        Real.exp (4 * |k - 1|) *
        Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
          (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T))) *
      (Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) =
    (Real.exp (4 * |k - 1| + (|k - 1| * k + k) * (Real.log (Real.log T) + Cmm)) *
        Real.exp (4 * |k - 1|) *
        Real.exp (10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
          (20 * (|k - 1| * k + k) / Real.log 2) * Real.log (Real.log T)) *
        Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1))) *
      (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
      (kirilaAlpha J T * Real.log T) ^ (k ^ 2) by ring, hexp_eq]

/-- Global Region B (`2 Ω(L₁) ≤ K₁`) product bound for `offDiagErr`. -/
theorem prod_blockOffDiag_caseB_le {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hT : Real.exp (Real.exp (max 10 (10 ^ ((M : ℝ) / 2)))) ≤ T)
    (hT_x : 2 ≤ T ^ kirilaAlpha (kirilaJ M T) T)
    (hT_mert : 15 / Real.log (T ^ kirilaAlpha (kirilaJ M T) T) ≤ 1)
    (h1_tail : (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ)) *
        Real.exp ((2 * (2 * |k - 1| * k + 2 * k)) * ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ))) ≤ 1 / 2)
    (hj_tail : ∀ j ∈ Finset.Icc 2 (kirilaJ M T),
      (2 : ℝ) ^ (-(blockDeg k j T : ℝ)) *
        Real.exp ((2 * (2 * |k - 1| * k + 2 * k)) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) ≤
        (1 / 2 : ℝ) ^ (kirilaJ M T - j + 1))
    {L : ℕ} (hL0 : L ≠ 0) (hL_card : L.primeFactors.card ≤ 2)
    (hLP : ∀ p ∈ L.primeFactors, p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T))
    (hcaseB : 2 * ArithmeticFunction.cardFactors (blockFactor 1 T L) ≤ blockDeg k 1 T) :
    ∏ j ∈ Finset.Icc 1 (kirilaJ M T), blockOffDiag k j T (blockFactor j T L) ≤
      |freeCoeff (k - 1) L| *
        (3 * Real.exp (6 + |k * (k - 1)| + 20 * (|k - 1| * k + k) + 2 * primePairConst k +
          k ^ 2 * (EulerProduct.meisselMertensConstant + 1))) *
        (kirilaAlpha (kirilaJ M T) T * Real.log T) ^ (k ^ 2) := by
  classical
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_right _ _))).trans hT
  have hT_10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [Real.exp_pos (10 : ℝ)])).trans_le hT_10
  set J := kirilaJ M T
  have hJ2 : 2 ≤ J := two_le_kirilaJ hT_M
  let tailAmt : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(blockDeg k j T : ℝ) / 2) *
    Real.exp ((2 * |k - 1| * k + 2 * k) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ)))
  have htail_sq : ∀ j, tailAmt j ^ 2 = (2 : ℝ) ^ (-(blockDeg k j T : ℝ)) *
      Real.exp ((2 * (2 * |k - 1| * k + 2 * k)) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) := fun j ↦ by
    dsimp only [tailAmt]
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
      ← Real.exp_nat_mul]
    push_cast; ring_nf
  have htail1 : tailAmt 1 ≤ 1 := by
    have hsq : tailAmt 1 ^ 2 ≤ 1 ^ 2 := by rw [htail_sq 1]; linarith [h1_tail]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
  have htailj : ∀ j ∈ Finset.Icc 2 J, tailAmt j ≤ (3 / 4 : ℝ) ^ (J - j + 1) := fun j hj ↦ by
    have hsq : tailAmt j ^ 2 ≤ ((3 / 4 : ℝ) ^ (J - j + 1)) ^ 2 := by
      rw [htail_sq j, ← pow_mul, mul_comm (J - j + 1) 2, pow_mul]
      exact (hj_tail j hj).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hL_p_sub : ∀ j, ∀ p ∈ (blockFactor j T L).primeFactors, p ∈ primeBlock j T :=
    fun j p hp ↦ by
      have hf := Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp)
      rw [blockFactor_factorization] at hf; by_contra hnot; simp [hnot] at hf
  let Good : ℕ → Prop := fun j ↦
    2 * ArithmeticFunction.cardFactors (blockFactor j T L) ≤ blockDeg k j T
  have hterm_j : ∀ j ∈ Finset.Icc 1 J, blockOffDiag k j T (blockFactor j T L) ≤
      |freeCoeff (k - 1) (blockFactor j T L)| *
        (if j = 1 then 3 else if Good j then 1 + 2 * tailAmt j else
          Real.exp (10 * (|k - 1| * k + k))) *
        (if Good j then
          Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ)) else 1) *
        (∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) *
        (∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2)) := fun j hj ↦ by
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hsq_ge1 : (1 : ℝ) ≤ ∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2) :=
      Finset.one_le_prod₀ fun _ _ ↦
        le_add_of_nonneg_right (div_nonneg (primePairConst_nonneg k) (sq_nonneg _))
    by_cases hg : Good j
    · have hB := blockOffDiag_le_caseB hk hj1 hT1 (blockFactor_pos j T L).ne' (hL_p_sub j) hg
      set a := Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ))
      have ha1 : 1 ≤ a := Real.one_le_exp (by positivity)
      have ht_nn : 0 ≤ tailAmt j := by dsimp only [tailAmt]; positivity
      have ha_add : a + 2 * tailAmt j ≤ (1 + 2 * tailAmt j) * a := by nlinarith
      rw [ite_eq_left_iff.mpr (absurd hg), ite_eq_left_iff.mpr (absurd hg)]
      by_cases hj_eq : j = 1
      · subst hj_eq; simp only [↓reduceIte]
        have h3 : (1 + 2 * tailAmt 1) * a ≤ 3 * a :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc blockOffDiag k 1 T (blockFactor 1 T L)
            ≤ |freeCoeff (k - 1) (blockFactor 1 T L)| * (a + 2 * tailAmt 1) *
                (∏ p ∈ primeBlock 1 T, (1 + k ^ 2 / (p : ℝ))) *
                (∏ p ∈ primeBlock 1 T, (1 + primePairConst k / (p : ℝ) ^ 2)) := hB
          _ ≤ |freeCoeff (k - 1) (blockFactor 1 T L)| * (3 * a) *
                (∏ p ∈ primeBlock 1 T, (1 + k ^ 2 / (p : ℝ))) *
                (∏ p ∈ primeBlock 1 T, (1 + primePairConst k / (p : ℝ) ^ 2)) := by
              gcongr; exact ha_add.trans h3
          _ = _ := by ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_eq)]
        calc blockOffDiag k j T (blockFactor j T L)
            ≤ |freeCoeff (k - 1) (blockFactor j T L)| * (a + 2 * tailAmt j) *
                (∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) *
                (∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2)) := hB
          _ ≤ |freeCoeff (k - 1) (blockFactor j T L)| * ((1 + 2 * tailAmt j) * a) *
                (∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) *
                (∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2)) := by gcongr
          _ = _ := by ring
    · have hj_ne1 : j ≠ 1 := fun h1 ↦ hg (h1 ▸ hcaseB)
      have hj2 : 2 ≤ j := by omega
      have h2 := blockOffDiag_two_le_le hk hj2 hT_10 (blockFactor_pos j T L).ne'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hg),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
      calc blockOffDiag k j T (blockFactor j T L)
          ≤ |freeCoeff (k - 1) (blockFactor j T L)| * Real.exp (10 * (|k - 1| * k + k)) *
              (∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) * 1 := by rw [mul_one]; exact h2
        _ ≤ |freeCoeff (k - 1) (blockFactor j T L)| * Real.exp (10 * (|k - 1| * k + k)) *
              (∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) *
              (∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2)) := by gcongr
        _ = _ := by ring
  have hfc_eq : ∏ j ∈ Finset.Icc 1 J, |freeCoeff (k - 1) (blockFactor j T L)| =
      |freeCoeff (k - 1) L| := by
    rw [← Finset.abs_prod, ← freeCoeff_prod_of_pairwiseCoprime (k - 1) _ _
      (blockFactor_pairwiseCoprime J hT1 L), prod_blockFactor_eq_self' J hT1 hL0 hLP]
  have hsplit : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : 1 ∉ Finset.Icc 2 J := by simp
  have hbad_card : ((Finset.Icc 1 J).filter (fun j ↦ ¬ Good j)).card ≤ 2 := by
    let S_bad := (Finset.Icc 1 J).filter (fun j ↦ ¬ Good j)
    have hdisj_bad : Set.PairwiseDisjoint (S_bad : Set ℕ)
        (fun j ↦ (blockFactor j T L).primeFactors) := fun j₁ hj₁ j₂ hj₂ hne ↦
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Finset.disjoint_left.mp (primeBlock_disjoint
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).1 hlt hT1)
            (hL_p_sub j₁ p hp1) (hL_p_sub j₂ p hp2)
        · exact Finset.disjoint_left.mp (primeBlock_disjoint
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).1 hlt hT1)
            (hL_p_sub j₂ p hp2) (hL_p_sub j₁ p hp1)
    have hnonempty : ∀ j ∈ S_bad, 1 ≤ (blockFactor j T L).primeFactors.card := fun j hj ↦ by
      have hng := (Finset.mem_filter.mp hj).2
      have hOm : 0 < ArithmeticFunction.cardFactors (blockFactor j T L) := by
        dsimp only [Good] at hng; omega
      have hne1 : blockFactor j T L ≠ 1 := fun h1 ↦ by simp [h1] at hOm
      exact Finset.card_pos.mpr ((Nat.nonempty_primeFactors).mpr
        (by have := (blockFactor_pos j T L).ne'; omega))
    have hsub_L : S_bad.biUnion (fun j ↦ (blockFactor j T L).primeFactors) ⊆ L.primeFactors := by
      intro p hp; obtain ⟨j, _, hpf⟩ := Finset.mem_biUnion.mp hp
      exact Nat.primeFactors_mono (blockFactor_dvd'' hL0) hL0 hpf
    calc S_bad.card = ∑ _ ∈ S_bad, 1 := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ j ∈ S_bad, (blockFactor j T L).primeFactors.card := Finset.sum_le_sum hnonempty
      _ = (S_bad.biUnion (fun j ↦ (blockFactor j T L).primeFactors)).card :=
          (Finset.card_biUnion hdisj_bad).symm
      _ ≤ L.primeFactors.card := Finset.card_le_card hsub_L
      _ ≤ 2 := hL_card
  have hmid1 : ∏ j ∈ Finset.Icc 1 J, (if j = 1 then 3 else if Good j then 1 + 2 * tailAmt j else
        Real.exp (10 * (|k - 1| * k + k))) ≤
      3 * Real.exp (6 + 20 * (|k - 1| * k + k)) := by
    rw [hsplit, Finset.prod_insert hnot, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hsub : ∀ j ∈ Finset.Icc 2 J,
        (if j = 1 then 3 else if Good j then 1 + 2 * tailAmt j else
          Real.exp (10 * (|k - 1| * k + k))) ≤
        (if Good j then 1 + 2 * (3 / 4 : ℝ) ^ (J - j + 1) else 1) *
          (if ¬ Good j then Real.exp (10 * (|k - 1| * k + k)) else 1) := fun j hj ↦ by
      have hj1 : j ≠ 1 := by have := (Finset.mem_Icc.mp hj).1; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]
      by_cases hg : Good j
      · simp [hg]; linarith [htailj j hj]
      · simp [hg]
    have hgood_prod : (∏ j ∈ Finset.Icc 2 J,
          if Good j then 1 + 2 * (3 / 4 : ℝ) ^ (J - j + 1) else 1) ≤ Real.exp 6 := by
      have hgeom : ∑ j ∈ Finset.Icc 2 J, (3 / 4 : ℝ) ^ (J - j + 1) ≤ 3 := by
        have hbij : ∑ j ∈ Finset.Icc 2 J, (3 / 4 : ℝ) ^ (J - j + 1) =
            ∑ m ∈ Finset.range (J - 1), (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ m :=
          Finset.sum_bij (fun j _ ↦ J - j)
            (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
            (fun m hm ↦ ⟨J - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega,
              by omega⟩, by have := Finset.mem_range.mp hm; omega⟩)
            (fun _ _ ↦ by rw [pow_succ'])
        rw [hbij, ← Finset.mul_sum, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
        linarith [show 0 ≤ (3 / 4 : ℝ) ^ (J - 1) by positivity,
          show ((3 / 4 : ℝ) ^ (J - 1) - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ (J - 1) by ring]
      calc ∏ j ∈ Finset.Icc 2 J, (if Good j then 1 + 2 * (3 / 4 : ℝ) ^ (J - j + 1) else 1)
          ≤ ∏ j ∈ Finset.Icc 2 J, (1 + 2 * (3 / 4 : ℝ) ^ (J - j + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> positivity) fun j _ ↦ by
              split_ifs
              · exact le_rfl
              · linarith [show (0 : ℝ) ≤ 2 * (3 / 4 : ℝ) ^ (J - j + 1) by positivity]
        _ ≤ ∏ j ∈ Finset.Icc 2 J, Real.exp (2 * (3 / 4 : ℝ) ^ (J - j + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦
              (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
        _ = Real.exp (2 * ∑ j ∈ Finset.Icc 2 J, (3 / 4 : ℝ) ^ (J - j + 1)) := by
            rw [← Real.exp_sum, Finset.mul_sum]
        _ ≤ Real.exp 6 := Real.exp_le_exp.mpr (by linarith)
    have hbad_prod : (∏ j ∈ Finset.Icc 2 J,
          if ¬ Good j then Real.exp (10 * (|k - 1| * k + k)) else 1) ≤
        Real.exp (20 * (|k - 1| * k + k)) := by
      have hcard2 : ((Finset.Icc 2 J).filter (fun j ↦ ¬ Good j)).card ≤ 2 :=
        (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.Icc_subset_Icc_left (by decide)))).trans hbad_card
      have hcard2_r : (((Finset.Icc 2 J).filter (fun j ↦ ¬ Good j)).card : ℝ) ≤ 2 := by
        exact_mod_cast hcard2
      rw [← Finset.prod_filter (p := fun j ↦ ¬ Good j), Finset.prod_const, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ |k - 1| * k + k by positivity])
    calc 3 * ∏ j ∈ Finset.Icc 2 J, (if j = 1 then 3 else if Good j then 1 + 2 * tailAmt j else
            Real.exp (10 * (|k - 1| * k + k)))
        ≤ 3 * ((∏ j ∈ Finset.Icc 2 J, if Good j then 1 + 2 * (3 / 4 : ℝ) ^ (J - j + 1) else 1) *
            ∏ j ∈ Finset.Icc 2 J, if ¬ Good j then Real.exp (10 * (|k - 1| * k + k)) else 1) := by
          rw [← Finset.prod_mul_distrib]
          exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
            (fun _ _ ↦ by split_ifs <;> positivity) hsub) (by norm_num)
      _ ≤ 3 * (Real.exp 6 * Real.exp (20 * (|k - 1| * k + k))) := by gcongr
      _ = 3 * Real.exp (6 + 20 * (|k - 1| * k + k)) := by rw [← Real.exp_add]
  have hmid2 : ∏ j ∈ Finset.Icc 1 J, (if Good j then
        Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ)) else 1) ≤
      Real.exp |k * (k - 1)| := by
    have hdisj_all : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ)
        (fun j ↦ (blockFactor j T L).primeFactors) := fun j₁ hj₁ j₂ hj₂ hne ↦
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj₁).1 hlt hT1)
            (hL_p_sub j₁ p hp1) (hL_p_sub j₂ p hp2)
        · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj₂).1 hlt hT1)
            (hL_p_sub j₂ p hp2) (hL_p_sub j₁ p hp1)
    have hsub_L : (Finset.Icc 1 J).biUnion (fun j ↦ (blockFactor j T L).primeFactors) ⊆
        L.primeFactors := fun p hp ↦ by
      obtain ⟨j, _, hpf⟩ := Finset.mem_biUnion.mp hp
      exact Nat.primeFactors_mono (blockFactor_dvd'' hL0) hL0 hpf
    have hsum_card : ∑ j ∈ Finset.Icc 1 J, (blockFactor j T L).primeFactors.card ≤ 2 := by
      rw [← Finset.card_biUnion hdisj_all]; exact (Finset.card_le_card hsub_L).trans hL_card
    have hsum_card_r : ((∑ j ∈ Finset.Icc 1 J,
        (blockFactor j T L).primeFactors.card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hsum_card
    calc ∏ j ∈ Finset.Icc 1 J, (if Good j then
            Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ)) else 1)
        ≤ ∏ j ∈ Finset.Icc 1 J,
            Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> positivity) fun _ _ ↦ by
            split_ifs
            · exact le_rfl
            · exact Real.one_le_exp (by positivity)
      _ = Real.exp (|k * (k - 1)| / 2 *
            ((∑ j ∈ Finset.Icc 1 J, (blockFactor j T L).primeFactors.card : ℕ) : ℝ)) := by
          rw [← Real.exp_sum, Nat.cast_sum, Finset.mul_sum]
      _ ≤ Real.exp |k * (k - 1)| :=
          Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (k * (k - 1))])
  have heuler1 := prod_primeBlock_one_add_le k hT_M hT_x hT_mert
  have heuler2 := prod_primeBlock_one_add_sq_le k hT_M
  have he1 : Real.exp (6 + 20 * (|k - 1| * k + k)) * Real.exp |k * (k - 1)| *
      Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
      Real.exp (2 * primePairConst k) =
    Real.exp (6 + |k * (k - 1)| + 20 * (|k - 1| * k + k) + 2 * primePairConst k +
      k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hprod_step1 : ∏ j ∈ Finset.Icc 1 J, blockOffDiag k j T (blockFactor j T L) ≤
      (∏ j ∈ Finset.Icc 1 J, |freeCoeff (k - 1) (blockFactor j T L)|) *
        (∏ j ∈ Finset.Icc 1 J, (if j = 1 then 3 else if Good j then 1 + 2 * tailAmt j else
          Real.exp (10 * (|k - 1| * k + k)))) *
        (∏ j ∈ Finset.Icc 1 J, (if Good j then
          Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ)) else 1)) *
        (∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) *
        (∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2)) := by
    refine (Finset.prod_le_prod₀ (fun j _ ↦ blockOffDiag_nonneg k j T _) hterm_j).trans_eq ?_
    simp_rw [Finset.prod_mul_distrib]
  have hprod_step2 :
      (∏ j ∈ Finset.Icc 1 J, |freeCoeff (k - 1) (blockFactor j T L)|) *
        (∏ j ∈ Finset.Icc 1 J, (if j = 1 then 3 else if Good j then 1 + 2 * tailAmt j else
          Real.exp (10 * (|k - 1| * k + k)))) *
        (∏ j ∈ Finset.Icc 1 J, (if Good j then
          Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ)) else 1)) *
        (∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) *
        (∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2)) ≤
      |freeCoeff (k - 1) L| * (3 * Real.exp (6 + 20 * (|k - 1| * k + k))) *
        Real.exp |k * (k - 1)| *
        (Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) *
        Real.exp (2 * primePairConst k) := by
    rw [hfc_eq]
    have h4nn : 0 ≤ ∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) :=
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    have h5nn : 0 ≤ ∏ j ∈ Finset.Icc 1 J,
        ∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2) :=
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        add_nonneg zero_le_one (div_nonneg (primePairConst_nonneg k) (sq_nonneg _))
    have h3nn : 0 ≤ ∏ j ∈ Finset.Icc 1 J, (if Good j then
        Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ)) else 1) :=
      Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have h2nn : 0 ≤ ∏ j ∈ Finset.Icc 1 J, (if j = 1 then 3 else if Good j then 1 + 2 * tailAmt j
        else Real.exp (10 * (|k - 1| * k + k))) :=
      Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have h123 : |freeCoeff (k - 1) L| *
          (∏ j ∈ Finset.Icc 1 J, (if j = 1 then 3 else if Good j then 1 + 2 * tailAmt j else
            Real.exp (10 * (|k - 1| * k + k)))) *
          (∏ j ∈ Finset.Icc 1 J, (if Good j then
            Real.exp (|k * (k - 1)| / 2 * ((blockFactor j T L).primeFactors.card : ℝ)) else 1)) ≤
        |freeCoeff (k - 1) L| * (3 * Real.exp (6 + 20 * (|k - 1| * k + k))) *
          Real.exp |k * (k - 1)| :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmid1 (abs_nonneg _)) hmid2 h3nn (by positivity)
    have hrp_nn : 0 ≤ Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
      mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (mul_nonneg (kirilaAlpha_nonneg J T) (Real.log_pos hT1).le) _)
    exact mul_le_mul (mul_le_mul h123 heuler1 h4nn (by positivity)) heuler2 h5nn
      (mul_nonneg (by positivity) hrp_nn)
  refine (hprod_step1.trans hprod_step2).trans_eq ?_
  calc |freeCoeff (k - 1) L| * (3 * Real.exp (6 + 20 * (|k - 1| * k + k))) *
        Real.exp |k * (k - 1)| *
        (Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) *
        Real.exp (2 * primePairConst k)
      = |freeCoeff (k - 1) L| * (3 * (Real.exp (6 + 20 * (|k - 1| * k + k)) *
          Real.exp |k * (k - 1)| * Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
          Real.exp (2 * primePairConst k))) *
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by ring
    _ = _ := by rw [he1]

end Papers.arxiv_2106_03057
