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

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.MilinovichNgPillar
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2106_03057.Prop4LogSums
import Papers.arxiv_2106_03057.Prop4MainTerm
import Papers.arxiv_2106_03057.Prop4NonPrinc
import Papers.arxiv_2106_03057.Prop4OffDiagBounds
import Papers.arxiv_2106_03057.Prop4OffDiagCases
import Papers.arxiv_2106_03057.Prop4SinglePrime

/-!
# Twisted First Moment Lower Bound (`prop_four_of_rh`, Proposition 3.4)

This module formalizes Proposition 3.4 (Eq. (3.17)) from Peng Gao's
paper *Sharp lower bounds for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`,
`BoundsDerZetafcn.tex`, Subsection 3.7) as explicit-`RiemannHypothesis` companion theorems (`0`
conjecture axioms, using standard Lean axioms plus `MilinovichNgPillar`), proving
`prop_four_of_rh` and `prop_four_norm_of_rh` by combining
`milinovich_ng_off_diagonal_zero_moment` with `mainDiff_re_ge`, `sigmaZero_ge`, the
block-factored off-diagonal bounds from `Prop4OffDiagBounds.lean` and `Prop4OffDiagCases.lean`,
and the non-principal character remainder bound `nonPrincipalErr_le` from `Prop4NonPrinc.lean`.

## Main declarations

* `prop_four_of_rh`: explicit-`RiemannHypothesis` real-part lower bound
  `∑_{0 < Im ρ ≤ T} m_ρ ζ'(ρ) N(ρ, k - 1) N(1 - ρ, k) ≫ T (log T)^{k^2 + 2}`.
* `prop_four_norm_of_rh`: explicit-`RiemannHypothesis` norm lower bound deduced immediately from
  `prop_four_of_rh`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction
open PaperLib
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation

private lemma two_mul_add_le_sq_div_eight {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : 32 * a + 16 * b + 16 ≤ L) :
    2 * a * L + b ≤ L ^ 2 / 8 := by
  have h1 : 2 * a * L ≤ L ^ 2 / 16 := by nlinarith only [hL, ha, hb]
  have h2 : b ≤ L ^ 2 / 16 := by nlinarith only [hL, ha, hb]
  linarith only [h1, h2]

private lemma err_small_le_sq_div_four {Ck E a LT logT : ℝ}
    (ha : 0 ≤ a) (hLT_big : 32 * a + 16 ≤ LT) (hlogT_2LT : logT ≤ 2 * LT)
    (hlogT_nn : 0 ≤ logT) (hE_nn : 0 ≤ E) (_hCk_nn : 0 ≤ Ck)
    (hE_small_const : 24 * Ck ^ 2 * E + 48 * Ck ^ 2 * E ^ 2 ≤ 1 / 4) :
    4 * Ck ^ 2 * E * (2 * LT + 2 * a) * logT + 12 * Ck ^ 2 * E ^ 2 * logT ^ 2 ≤ LT ^ 2 / 4 := by
  have hLT_nn : 0 ≤ LT := by linarith only [ha, hLT_big]
  have h2g : 2 * LT + 2 * a ≤ 3 * LT := by linarith only [ha, hLT_big]
  have hterm1 : 4 * Ck ^ 2 * E * (2 * LT + 2 * a) * logT ≤ 24 * Ck ^ 2 * E * LT ^ 2 := by
    calc 4 * Ck ^ 2 * E * (2 * LT + 2 * a) * logT
        ≤ 4 * Ck ^ 2 * E * (3 * LT) * (2 * LT) := by gcongr
      _ = 24 * Ck ^ 2 * E * LT ^ 2 := by ring
  have hterm2 : 12 * Ck ^ 2 * E ^ 2 * logT ^ 2 ≤ 48 * Ck ^ 2 * E ^ 2 * LT ^ 2 := by
    have hsq : logT ^ 2 ≤ 4 * LT ^ 2 := by nlinarith only [hlogT_2LT, hlogT_nn, hLT_nn]
    have h12 : 0 ≤ 12 * Ck ^ 2 * E ^ 2 := by positivity
    nlinarith only [hsq, h12]
  have hcomb : (24 * Ck ^ 2 * E + 48 * Ck ^ 2 * E ^ 2) * LT ^ 2 ≤ (1 / 4 : ℝ) * LT ^ 2 :=
    mul_le_mul_of_nonneg_right hE_small_const (sq_nonneg _)
  linarith only [hterm1, hterm2, hcomb]

private noncomputable def offDiagLTerm (M : ℕ) (k T : ℝ) (N_len L : ℕ) : ℝ :=
  ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
    ((vonMangoldtTwo L + Λ L * Real.log T) / ((L : ℝ) * (N₀ : ℝ))) *
      ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
        (shortCoeff M k T (k - 1) (d * L) : ℂ) *
          (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖

private lemma offDiagLTerm_rew (M : ℕ) (k T : ℝ) (N_len L : ℕ) :
    offDiagLTerm M k T N_len L = ((vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) *
      ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L), (1 / (N₀ : ℝ)) *
        ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
          (shortCoeff M k T (k - 1) (d * L) : ℂ) *
            (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ := by
  dsimp only [offDiagLTerm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma prop_four_regA_bd {k C_MN Cmm c_main T : ℝ} {M N_len : ℕ}
    (hk : 0 < k) (hC_MN : 0 < C_MN) (hc_main : 0 < c_main)
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT_max : Real.exp (Real.exp (max 10 (10 ^ ((M : ℝ) / 2)))) ≤ T)
    (hT_x : 2 ≤ T ^ kirilaAlpha (kirilaJ M T) T)
    (hT_mert : 15 / Real.log (T ^ kirilaAlpha (kirilaJ M T) T) ≤ 1)
    (hmm : ∑ p ∈ primeBlock 1 T, (1 : ℝ) / p ≤ Real.log (Real.log T) + Cmm)
    (hN_pos : 1 ≤ N_len) (hN_le_T : (N_len : ℝ) ≤ T)
    (hN_eq : N_len = ⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊)
    (hlogT_ge1 : 1 ≤ Real.log T)
    (hregA_u :
      (((|k - 1| * k + k) + 20 * (|k - 1| * k + k) / Real.log 2 + 2 +
          |Real.log (4 * (C_MN * Real.exp (8 * |k - 1| + (|k - 1| * k + k) * Cmm +
            10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
            k ^ 2 * (EulerProduct.meisselMertensConstant + 1)) *
            ((2 * (Real.log 4 + 4) * (1 / Real.log 2 + 1)) ^ 2 +
            2 * (2 * (Real.log 4 + 4) * (1 / Real.log 2 + 1))) + 1) / c_main + 2)|) /
        ((Real.log 2 / 2) * Real.exp 2 * k)) ^ 2 ≤ Real.log (Real.log T)) :
    C_MN * T * ∑ L ∈ (Finset.Icc 2 N_len).filter (fun L ↦
        (∀ p ∈ L.primeFactors, p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T)) ∧
        L.primeFactors.card ≤ 2 ∧
        blockDeg k 1 T < 2 * ArithmeticFunction.cardFactors (blockFactor 1 T L)),
      ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        ((vonMangoldtTwo L + Λ L * Real.log T) / ((L : ℝ) * (N₀ : ℝ))) *
          ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) *
              (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ ≤
      (1 / 4) * c_main * T * (Real.log T) ^ 2 *
        (kirilaAlpha (kirilaJ M T) T * Real.log T) ^ (k ^ 2) := by
  have hT_10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT_max
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_right _ _))).trans hT_max
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith only [Real.exp_pos (10 : ℝ)])).trans_le hT_10
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hlogT_nn : 0 ≤ Real.log T := by linarith only [hlogT_ge1]
  set J := kirilaJ M T
  have halpha_nn : 0 ≤ (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
    Real.rpow_nonneg (mul_nonneg (kirilaAlpha_nonneg J T) hlogT_nn) _
  set u := Real.log (Real.log T)
  have hu_ge1 : 1 ≤ u := by
    have h1 : Real.exp 10 ≤ Real.log T := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_10
    have h2 : Real.exp 1 ≤ Real.exp 10 := Real.exp_le_exp.mpr (by norm_num)
    simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (h2.trans h1)
  let C_A0 : ℝ := Real.exp (8 * |k - 1| + (|k - 1| * k + k) * Cmm +
    10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
    k ^ 2 * (EulerProduct.meisselMertensConstant + 1))
  let b_A : ℝ := (|k - 1| * k + k) + 20 * (|k - 1| * k + k) / Real.log 2
  let c_u : ℝ := 2 * (Real.log 4 + 4) * (1 / Real.log 2 + 1)
  let C_tot_A : ℝ := C_MN * C_A0 * (c_u ^ 2 + 2 * c_u) + 1
  let a_A : ℝ := (Real.log 2 / 2) * Real.exp 2 * k
  let D_A : ℝ := Real.log (4 * C_tot_A / c_main + 2)
  have ha_A_pos : 0 < a_A := by positivity
  have hC_tot_A_pos : 0 < C_tot_A := by positivity
  set P_J := (Finset.Icc 1 J).biUnion (primeBlock · T)
  let smoothL : ℕ → Prop := fun L ↦ ∀ p ∈ L.primeFactors, p ∈ P_J
  let regA : ℕ → Prop := fun L ↦ smoothL L ∧ L.primeFactors.card ≤ 2 ∧
    blockDeg k 1 T < 2 * ArithmeticFunction.cardFactors (blockFactor 1 T L)
  let Lterm : ℕ → ℝ := offDiagLTerm M k T N_len
  have hL_rew : ∀ L, Lterm L = ((vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) *
      ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L), (1 / (N₀ : ℝ)) *
        ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
          (shortCoeff M k T (k - 1) (d * L) : ℂ) *
            (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ := offDiagLTerm_rew M k T N_len
  have hK1_ge : Real.exp 2 * k * u ^ (3 / 2 : ℝ) ≤ (blockDeg k 1 T : ℝ) := by
    have hu_pos : 0 < u := by linarith only [hu_ge1]
    have ha1 : (kirilaAlpha 1 T) ^ (-(3 / 4 : ℝ)) = u ^ (3 / 2 : ℝ) := by
      have hu2 : kirilaAlpha 1 T = u ^ (-2 : ℝ) := by
        rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero, one_div,
          ← Real.rpow_natCast u 2, ← Real.rpow_neg hu_pos.le]; norm_cast
      rw [hu2, ← Real.rpow_mul hu_pos.le]; norm_num
    rw [blockDeg_def, ha1]; exact Nat.le_ceil _
  have h2pow_K1 : (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) ≤
      Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; refine Real.exp_le_exp.mpr ?_
    have hmul : a_A * u ^ (3 / 2 : ℝ) ≤ (Real.log 2 / 2) * (blockDeg k 1 T : ℝ) := by
      dsimp only [a_A]; nlinarith only [hK1_ge, Real.log_pos one_lt_two]
    linarith only [hmul]
  have hperL : ∀ L ∈ (Finset.Icc 2 N_len).filter regA,
      Lterm L ≤ ((vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) *
        (C_A0 * Real.exp (b_A * u) * Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) := fun L hL ↦ by
    obtain ⟨hLI, hLA⟩ := Finset.mem_filter.mp hL
    have hL0 : L ≠ 0 := by have := (Finset.mem_Icc.mp hLI).1; omega
    have hsum_le :
        ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L), (1 / (N₀ : ℝ)) *
          ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) *
              (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ ≤
          ∏ j ∈ Finset.Icc 1 J, blockOffDiag k j T (blockFactor j T L) := by
      rw [hN_eq]; exact offDiag_L_sum_le_prod_blockOffDiag hk hM_deg hT_M hL0 hLA.1
    have hcase_le := prod_blockOffDiag_caseA_le hk hT_max hT_x hT_mert hmm hL0
      hLA.2.1 hLA.1 hLA.2.2
    have hL_nn : 0 ≤ (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) :=
      div_nonneg (add_nonneg (vonMangoldtTwo_nonneg L)
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogT_nn)) (Nat.cast_nonneg _)
    have hmul_le : C_A0 * Real.exp (b_A * u) * (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ) / 2) *
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2) ≤
        C_A0 * Real.exp (b_A * u) * Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2pow_K1 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        halpha_nn
    rw [hL_rew]
    exact mul_le_mul_of_nonneg_left ((hsum_le.trans hcase_le).trans hmul_le) hL_nn
  have hSunw : ∑ d ∈ Finset.Icc 1 N_len, Λ d / (d : ℝ) ≤ c_u * Real.log T := by
    have hlogN : Real.log (N_len : ℝ) ≤ Real.log T :=
      Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_le_T
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Real.log (N_len : ℝ) / Real.log 2 ≤ Real.log T / Real.log 2 :=
      div_le_div_of_nonneg_right hlogN hlog2.le
    have hrew : (1 / Real.log 2 + 1) * Real.log T = Real.log T / Real.log 2 + Real.log T := by ring
    have hdiv : Real.log (N_len : ℝ) / Real.log 2 + 1 ≤ (1 / Real.log 2 + 1) * Real.log T := by
      linarith only [h1, hlogT_ge1, hrew]
    calc ∑ d ∈ Finset.Icc 1 N_len, Λ d / (d : ℝ)
        ≤ 2 * (Real.log 4 + 4) * (Real.log (N_len : ℝ) / Real.log 2 + 1) :=
          sum_Icc_vonMangoldt_div_le N_len hN_pos
      _ ≤ 2 * (Real.log 4 + 4) * ((1 / Real.log 2 + 1) * Real.log T) := by gcongr
      _ = c_u * Real.log T := by dsimp only [c_u]; ring
  have hLsum_unw : ∑ L ∈ (Finset.Icc 2 N_len).filter regA,
        (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) ≤
      (c_u ^ 2 + 2 * c_u) * Real.exp (2 * u) := by
    have hsub : (∑ L ∈ (Finset.Icc 2 N_len).filter regA,
          (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) ≤
        ∑ L ∈ Finset.Icc 2 N_len, (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset regA (Finset.Icc 2 N_len))
        fun L _ _ ↦ div_nonneg (add_nonneg (vonMangoldtTwo_nonneg L)
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogT_nn)) (Nat.cast_nonneg _)
    have hadd := sum_Icc_vonMangoldtTwo_add_le hN_le_T hT1.le (fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ by norm_num)
    simp only [one_mul] at hadd
    have hS_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N_len, Λ d / (d : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Nat.cast_nonneg _)
    have hsq_le : (∑ d ∈ Finset.Icc 1 N_len, Λ d / (d : ℝ)) ^ 2 +
        2 * Real.log T * (∑ d ∈ Finset.Icc 1 N_len, Λ d / (d : ℝ)) ≤
        (c_u ^ 2 + 2 * c_u) * (Real.log T) ^ 2 := by
      have h1 : (∑ d ∈ Finset.Icc 1 N_len, Λ d / (d : ℝ)) ^ 2 ≤ (c_u * Real.log T) ^ 2 :=
        pow_le_pow_left₀ hS_nn hSunw 2
      have h2 : 2 * Real.log T * (∑ d ∈ Finset.Icc 1 N_len, Λ d / (d : ℝ)) ≤
          2 * Real.log T * (c_u * Real.log T) :=
        mul_le_mul_of_nonneg_left hSunw (by positivity)
      linarith only [h1, h2, show (c_u * Real.log T) ^ 2 + 2 * Real.log T * (c_u * Real.log T) =
        (c_u ^ 2 + 2 * c_u) * (Real.log T) ^ 2 by ring]
    have hexp2u : (Real.log T) ^ 2 = Real.exp (2 * u) := by
      rw [show (2 : ℝ) * u = Real.log ((Real.log T) ^ 2) by rw [Real.log_pow, Nat.cast_ofNat],
        Real.exp_log (sq_pos_of_pos (by linarith only [hlogT_ge1]))]
    calc ∑ L ∈ (Finset.Icc 2 N_len).filter regA,
          (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)
        ≤ ∑ L ∈ Finset.Icc 2 N_len, (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) := hsub
      _ ≤ _ := hadd
      _ ≤ (c_u ^ 2 + 2 * c_u) * (Real.log T) ^ 2 := hsq_le
      _ = (c_u ^ 2 + 2 * c_u) * Real.exp (2 * u) := by rw [hexp2u]
  have hexp_crush : C_tot_A * Real.exp ((b_A + 2) * u - a_A * u ^ (3 / 2 : ℝ)) ≤
      (1 / 4) * c_main := by
    have hsqrt_ge : (b_A + 2 + |D_A|) / a_A ≤ Real.sqrt u := Real.le_sqrt_of_sq_le hregA_u
    have ha_sqrt : b_A + 2 + |D_A| ≤ a_A * Real.sqrt u :=
      ((div_le_iff₀ ha_A_pos).mp hsqrt_ge).trans_eq (mul_comm _ _)
    have h32 : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith only [hu_ge1]),
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hD_le : (b_A + 2) * u - a_A * u ^ (3 / 2 : ℝ) ≤ -D_A := by
      have hmul : (b_A + 2 + |D_A|) * u ≤ (a_A * Real.sqrt u) * u :=
        mul_le_mul_of_nonneg_right ha_sqrt (by linarith only [hu_ge1])
      have hDu : |D_A| ≤ |D_A| * u := le_mul_of_one_le_right (abs_nonneg _) hu_ge1
      have hneg : D_A ≤ |D_A| := le_abs_self D_A
      have hrew1 : (b_A + 2 + |D_A|) * u = (b_A + 2) * u + |D_A| * u := by ring
      have hrew2 : (a_A * Real.sqrt u) * u = a_A * (u * Real.sqrt u) := by ring
      rw [h32, ← hrew2]; linarith only [hmul, hDu, hneg, hrew1]
    have hden_pos : 0 < 4 * C_tot_A / c_main := div_pos (mul_pos (by norm_num) hC_tot_A_pos) hc_main
    have hexpD : Real.exp (-D_A) = (4 * C_tot_A / c_main + 2)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by linarith only [hden_pos])]
    calc C_tot_A * Real.exp ((b_A + 2) * u - a_A * u ^ (3 / 2 : ℝ))
        ≤ C_tot_A * Real.exp (-D_A) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD_le) hC_tot_A_pos.le
      _ = C_tot_A / (4 * C_tot_A / c_main + 2) := by rw [hexpD, ← div_eq_mul_inv]
      _ ≤ C_tot_A / (4 * C_tot_A / c_main) :=
          div_le_div_of_nonneg_left hC_tot_A_pos.le hden_pos (by linarith only)
      _ = (1 / 4) * c_main := by field_simp [hC_tot_A_pos.ne', hc_main.ne']
  have hlog2_ge1 : 1 ≤ (Real.log T) ^ 2 := by nlinarith only [hlogT_ge1]
  have hexp_eqA : Real.exp (b_A * u) * Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) * Real.exp (2 * u) =
      Real.exp ((b_A + 2) * u - a_A * u ^ (3 / 2 : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hCA_le : C_MN * C_A0 * (c_u ^ 2 + 2 * c_u) ≤ C_tot_A := by
    dsimp only [C_tot_A]; linarith only
  have hmidA : C_MN * T * (C_A0 * Real.exp (b_A * u) * Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) *
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) *
        ((c_u ^ 2 + 2 * c_u) * Real.exp (2 * u)) ≤
      C_tot_A * Real.exp ((b_A + 2) * u - a_A * u ^ (3 / 2 : ℝ)) *
        T * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by
    have heq1 : C_MN * T * (C_A0 * Real.exp (b_A * u) * Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) *
          ((c_u ^ 2 + 2 * c_u) * Real.exp (2 * u)) =
        (C_MN * C_A0 * (c_u ^ 2 + 2 * c_u)) *
          Real.exp ((b_A + 2) * u - a_A * u ^ (3 / 2 : ℝ)) *
          T * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by
      rw [← hexp_eqA]; ring
    rw [heq1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCA_le (Real.exp_pos _).le) hT_pos.le) halpha_nn
  have hpre_nn : 0 ≤ C_MN * T * (C_A0 * Real.exp (b_A * u) *
      Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) * (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) :=
    mul_nonneg (mul_nonneg hC_MN.le hT_pos.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.exp_pos _).le) halpha_nn)
  calc C_MN * T * ∑ L ∈ (Finset.Icc 2 N_len).filter regA, Lterm L
      ≤ C_MN * T * ∑ L ∈ (Finset.Icc 2 N_len).filter regA,
          ((vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) *
            (C_A0 * Real.exp (b_A * u) * Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) *
              (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hperL) (by positivity)
    _ = C_MN * T * (C_A0 * Real.exp (b_A * u) * Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) *
          ∑ L ∈ (Finset.Icc 2 N_len).filter regA,
            (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ C_MN * T * (C_A0 * Real.exp (b_A * u) * Real.exp (-(a_A * u ^ (3 / 2 : ℝ))) *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) *
          ((c_u ^ 2 + 2 * c_u) * Real.exp (2 * u)) :=
        mul_le_mul_of_nonneg_left hLsum_unw hpre_nn
    _ ≤ (C_tot_A * Real.exp ((b_A + 2) * u - a_A * u ^ (3 / 2 : ℝ))) *
          T * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := hmidA
    _ ≤ ((1 / 4) * c_main) * T * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_crush hT_pos.le) halpha_nn
    _ = ((1 / 4) * c_main) * T * 1 * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by ring
    _ ≤ (1 / 4) * c_main * T * (Real.log T) ^ 2 *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ halpha_nn
        calc ((1 / 4) * c_main) * T * 1
            = ((1 / 4) * c_main * T) * 1 := by ring
          _ ≤ (1 / 4) * c_main * T * (Real.log T) ^ 2 :=
              mul_le_mul_of_nonneg_left hlog2_ge1 (mul_nonneg (by positivity) hT_pos.le)

private lemma prop_four_regB_bd {k C_MN c_main T : ℝ} {M N_len : ℕ}
    (hk : 0 < k) (hC_MN : 0 < C_MN) (_hc_main : 0 < c_main)
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT_max : Real.exp (Real.exp (max 10 (10 ^ ((M : ℝ) / 2)))) ≤ T)
    (hT_x : 2 ≤ T ^ kirilaAlpha (kirilaJ M T) T)
    (hT_mert : 15 / Real.log (T ^ kirilaAlpha (kirilaJ M T) T) ≤ 1)
    (h1_off : (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ)) *
      Real.exp (2 * (2 * |k - 1| * k + 2 * k) * ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ))) ≤ 1 / 2)
    (hj_off : ∀ j ∈ Finset.Icc 2 (kirilaJ M T),
      (2 : ℝ) ^ (-(blockDeg k j T : ℝ)) *
        Real.exp (2 * (2 * |k - 1| * k + 2 * k) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) ≤
      (1 / 2 : ℝ) ^ (kirilaJ M T - j + 1))
    (hN_pos : 1 ≤ N_len)
    (hN_le_TE : (N_len : ℝ) ≤ T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)))
    (hN_le_T : (N_len : ℝ) ≤ T)
    (hN_eq : N_len = ⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊)
    (hlogT_ge1 : 1 ≤ Real.log T)
    (hconst_le : 7 * |k - 1| + 4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|) ≤
      (10 : ℝ) ^ (-(M : ℝ) / 4) * Real.log T)
    (hB_eps : C_MN *
      (3 * Real.exp (6 + |k * (k - 1)| + 20 * (|k - 1| * k + k) +
        2 * primePairConst k + k ^ 2 * (EulerProduct.meisselMertensConstant + 1))) *
      ((40 * Real.exp 2 * k * |k - 1| + 1) ^ 2 + 2 * (40 * Real.exp 2 * k * |k - 1| + 1)) *
      (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ (1 / 4) * c_main) :
    C_MN * T * ∑ L ∈ (Finset.Icc 2 N_len).filter (fun L ↦
        (∀ p ∈ L.primeFactors, p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T)) ∧
        L.primeFactors.card ≤ 2 ∧
        2 * ArithmeticFunction.cardFactors (blockFactor 1 T L) ≤ blockDeg k 1 T),
      ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        ((vonMangoldtTwo L + Λ L * Real.log T) / ((L : ℝ) * (N₀ : ℝ))) *
          ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) *
              (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ ≤
      (1 / 4) * c_main * T * (Real.log T) ^ 2 *
        (kirilaAlpha (kirilaJ M T) T * Real.log T) ^ (k ^ 2) := by
  have hT_10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT_max
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_right _ _))).trans hT_max
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith only [Real.exp_pos (10 : ℝ)])).trans_le hT_10
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hlogT_nn : 0 ≤ Real.log T := by linarith only [hlogT_ge1]
  set J := kirilaJ M T
  have halpha_nn : 0 ≤ (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
    Real.rpow_nonneg (mul_nonneg (kirilaAlpha_nonneg J T) hlogT_nn) _
  set E : ℝ := 40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)
  let C_B_pre : ℝ := 3 * Real.exp (6 + |k * (k - 1)| + 20 * (|k - 1| * k + k) +
    2 * primePairConst k + k ^ 2 * (EulerProduct.meisselMertensConstant + 1))
  let C_B_L : ℝ := (40 * Real.exp 2 * k * |k - 1| + 1) ^ 2 +
    2 * (40 * Real.exp 2 * k * |k - 1| + 1)
  have hC_B_pre_nn : 0 ≤ C_B_pre := by positivity
  set P_J := (Finset.Icc 1 J).biUnion (primeBlock · T)
  let smoothL : ℕ → Prop := fun L ↦ ∀ p ∈ L.primeFactors, p ∈ P_J
  let regB : ℕ → Prop := fun L ↦ smoothL L ∧ L.primeFactors.card ≤ 2 ∧
    2 * ArithmeticFunction.cardFactors (blockFactor 1 T L) ≤ blockDeg k 1 T
  let Lterm : ℕ → ℝ := offDiagLTerm M k T N_len
  have hL_rew : ∀ L, Lterm L = ((vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) *
      ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L), (1 / (N₀ : ℝ)) *
        ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
          (shortCoeff M k T (k - 1) (d * L) : ℂ) *
            (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ := offDiagLTerm_rew M k T N_len
  have hperL : ∀ L ∈ (Finset.Icc 2 N_len).filter regB,
      Lterm L ≤ (|freeCoeff (k - 1) L| * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) *
        (C_B_pre * (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) := fun L hL ↦ by
    obtain ⟨hLI, hLB⟩ := Finset.mem_filter.mp hL
    have hL0 : L ≠ 0 := by have := (Finset.mem_Icc.mp hLI).1; omega
    have hsum_le :
        ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L), (1 / (N₀ : ℝ)) *
          ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) *
              (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ ≤
          ∏ j ∈ Finset.Icc 1 J, blockOffDiag k j T (blockFactor j T L) := by
      rw [hN_eq]; exact offDiag_L_sum_le_prod_blockOffDiag hk hM_deg hT_M hL0 hLB.1
    have hcase_le := prod_blockOffDiag_caseB_le hk hT_max hT_x hT_mert h1_off hj_off hL0
      hLB.2.1 hLB.1 hLB.2.2
    have hL_nn : 0 ≤ (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) :=
      div_nonneg (add_nonneg (vonMangoldtTwo_nonneg L)
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogT_nn)) (Nat.cast_nonneg _)
    rw [hL_rew]
    exact (mul_le_mul_of_nonneg_left (hsum_le.trans hcase_le) hL_nn).trans_eq (by ring)
  have hlogN_le : Real.log (N_len : ℝ) ≤ E * Real.log T := calc
    Real.log (N_len : ℝ) ≤ Real.log (T ^ E) :=
      Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_le_TE
    _ = E * Real.log T := Real.log_rpow hT_pos E
  have hS1_le : ∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * Λ d / (d : ℝ) ≤
      (40 * Real.exp 2 * k * |k - 1| + 1) * (10 : ℝ) ^ (-(M : ℝ) / 4) * Real.log T := by
    have hsub_s1 := sum_Icc_vonMangoldt_freeCoeff_div_le N_len hN_pos (k - 1)
    have hrew : |k - 1| * (Real.log (N_len : ℝ) + 7) +
          4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|) =
        |k - 1| * Real.log (N_len : ℝ) +
          (7 * |k - 1| + 4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|)) := by ring
    calc ∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * Λ d / (d : ℝ)
        ≤ |k - 1| * (Real.log (N_len : ℝ) + 7) +
            4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|) := hsub_s1
      _ = |k - 1| * Real.log (N_len : ℝ) +
            (7 * |k - 1| + 4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|)) := hrew
      _ ≤ |k - 1| * (E * Real.log T) + (10 : ℝ) ^ (-(M : ℝ) / 4) * Real.log T := by gcongr
      _ = _ := by dsimp only [E]; ring
  have hLsum_B : ∑ L ∈ (Finset.Icc 2 N_len).filter regB,
        |freeCoeff (k - 1) L| * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) ≤
      C_B_L * (10 : ℝ) ^ (-(M : ℝ) / 4) * (Real.log T) ^ 2 := by
    have hsub : (∑ L ∈ (Finset.Icc 2 N_len).filter regB,
          |freeCoeff (k - 1) L| * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) ≤
        ∑ L ∈ Finset.Icc 2 N_len,
          |freeCoeff (k - 1) L| * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset regB (Finset.Icc 2 N_len))
        fun L _ _ ↦ div_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg (vonMangoldtTwo_nonneg L)
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogT_nn))) (Nat.cast_nonneg _)
    have hadd := sum_Icc_vonMangoldtTwo_add_le hN_le_T hT1.le (fun n ↦ |freeCoeff (k - 1) n|)
      (fun _ ↦ abs_nonneg _) (fun a b ha hb ↦ abs_freeCoeff_mul_le (k - 1) ha hb)
    have hS_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * Λ d / (d : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (abs_nonneg _)
        ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg _)
    set aB := (40 * Real.exp 2 * k * |k - 1| + 1)
    have h10_sq : ((10 : ℝ) ^ (-(M : ℝ) / 4)) ^ 2 ≤ (10 : ℝ) ^ (-(M : ℝ) / 4) := by
      have h10_neg : (10 : ℝ) ^ (-(M : ℝ) / 4) = ((10 : ℝ) ^ ((M : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num), show -((M : ℝ) / 4) = -(M : ℝ) / 4 by ring]
      have h1 : (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 := by
        rw [h10_neg]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
      nlinarith only [h1, show (0 : ℝ) ≤ (10 : ℝ) ^ (-(M : ℝ) / 4) by positivity]
    have hsq_le : (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * Λ d / (d : ℝ)) ^ 2 ≤
        aB ^ 2 * (10 : ℝ) ^ (-(M : ℝ) / 4) * (Real.log T) ^ 2 := by
      calc (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * Λ d / (d : ℝ)) ^ 2
          ≤ (aB * (10 : ℝ) ^ (-(M : ℝ) / 4) * Real.log T) ^ 2 := pow_le_pow_left₀ hS_nn hS1_le 2
        _ = aB ^ 2 * ((10 : ℝ) ^ (-(M : ℝ) / 4)) ^ 2 * (Real.log T) ^ 2 := by ring
        _ ≤ aB ^ 2 * (10 : ℝ) ^ (-(M : ℝ) / 4) * (Real.log T) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h10_sq (sq_nonneg aB)) (sq_nonneg _)
    have hlin_le : 2 * Real.log T *
          (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * Λ d / (d : ℝ)) ≤
        2 * aB * (10 : ℝ) ^ (-(M : ℝ) / 4) * (Real.log T) ^ 2 := by
      calc 2 * Real.log T * (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * Λ d / (d : ℝ))
          ≤ 2 * Real.log T * (aB * (10 : ℝ) ^ (-(M : ℝ) / 4) * Real.log T) :=
            mul_le_mul_of_nonneg_left hS1_le (by positivity)
        _ = 2 * aB * (10 : ℝ) ^ (-(M : ℝ) / 4) * (Real.log T) ^ 2 := by ring
    calc ∑ L ∈ (Finset.Icc 2 N_len).filter regB,
          |freeCoeff (k - 1) L| * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)
        ≤ ∑ L ∈ Finset.Icc 2 N_len,
            |freeCoeff (k - 1) L| * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) := hsub
      _ ≤ _ := hadd
      _ ≤ _ := by dsimp only [C_B_L, aB]; linarith only [hsq_le, hlin_le]
  have hpre_nn : 0 ≤ C_MN * T * (C_B_pre * (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) :=
    mul_nonneg (mul_nonneg hC_MN.le hT_pos.le) (mul_nonneg hC_B_pre_nn halpha_nn)
  calc C_MN * T * ∑ L ∈ (Finset.Icc 2 N_len).filter regB, Lterm L
      ≤ C_MN * T * ∑ L ∈ (Finset.Icc 2 N_len).filter regB,
          (|freeCoeff (k - 1) L| * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ)) *
            (C_B_pre * (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hperL) (by positivity)
    _ = C_MN * T * (C_B_pre * (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) *
          ∑ L ∈ (Finset.Icc 2 N_len).filter regB,
            |freeCoeff (k - 1) L| * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ C_MN * T * (C_B_pre * (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) *
          (C_B_L * (10 : ℝ) ^ (-(M : ℝ) / 4) * (Real.log T) ^ 2) :=
        mul_le_mul_of_nonneg_left hLsum_B hpre_nn
    _ = (C_MN * C_B_pre * C_B_L * (10 : ℝ) ^ (-(M : ℝ) / 4)) *
          T * (Real.log T) ^ 2 * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by ring
    _ ≤ ((1 / 4) * c_main) * T * (Real.log T) ^ 2 *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hB_eps hT_pos.le) (sq_nonneg _))
          halpha_nn

/-- Explicit-`RiemannHypothesis` companion (`0` conjecture axioms, standard Lean axioms plus
`MilinovichNgPillar`) for the twisted first moment lower bound (Proposition 3.4, Eq. (3.17)):
assuming `RiemannHypothesis`, for any `k > 0`, there exists `M₀` such that for all `M ≥ M₀`, there
exist `c > 0` and `T₀ ≥ 2` such that for all `T ≥ T₀`,
`c * T * (log T)^{k^2 + 2} ≤ Re (∑_{0 < Im ρ ≤ T} m_ρ ζ'(ρ) N(ρ, k - 1) N(1 - ρ, k))`. -/
theorem prop_four_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ c > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        c * T * (Real.log T) ^ (k ^ 2 + 2) ≤
          (∑ ρ ∈ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℂ) *
              deriv riemannZeta ρ * shortPoly M k T ρ (k - 1) * shortPoly M k T (1 - ρ) k).re := by
  obtain ⟨C_MN, hC_MN_pos, hMN⟩ := milinovich_ng_off_diagonal_zero_moment hRH
    (δ := 1 / 4) (ε := 1 / 32) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M_deg, hM_deg⟩ := exists_cutoffM_blockDeg hk
  obtain ⟨M_main, hM_main⟩ := blockDeg_tail_exp_le (c := 2 * k ^ 2) (by positivity) hk
  obtain ⟨M_off, hM_off⟩ := blockDeg_tail_exp_le
    (c := 2 * (2 * |k - 1| * k + 2 * k)) (by positivity) hk
  obtain ⟨Cmm, _, hmm⟩ := sum_primeBlock_one_one_div_le
  obtain ⟨T₁, hT₁_ge, hT₁⟩ := exists_T₀_omega_mul_le k hk
  let Ck : ℝ := Real.exp |k - 1| / min 1 k
  let c_main : ℝ := (1 / (32 * Real.pi)) *
    ((1 / 2 : ℝ) * Real.exp (-2 + k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4))
  have hc_main_pos : 0 < c_main := by positivity
  let C_B_pre : ℝ := 3 * Real.exp (6 + |k * (k - 1)| + 20 * (|k - 1| * k + k) +
    2 * primePairConst k + k ^ 2 * (EulerProduct.meisselMertensConstant + 1))
  let C_B_L : ℝ := (40 * Real.exp 2 * k * |k - 1| + 1) ^ 2 +
    2 * (40 * Real.exp 2 * k * |k - 1| + 1)
  have hC_B_pre_pos : 0 < C_B_pre := by positivity
  have hC_B_L_pos : 0 < C_B_L := by positivity
  let thr : ℝ := max (640 * Real.exp 2 * k)
    (max (5760 * Real.exp 2 * k * Ck ^ 2)
      (4 * C_MN * C_B_pre * C_B_L / c_main + 1))
  obtain ⟨M_small, hM_small⟩ := pow_unbounded_of_one_lt thr (by norm_num : (1 : ℝ) < 10)
  refine ⟨max (max M_deg M_main) (max M_off (4 * M_small)), fun {M} hM ↦ ?_⟩
  have hM_d : M_deg ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
  have hM_m : M_main ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
  have hM_o : M_off ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have hM_sm : 4 * M_small ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
  obtain ⟨R_main, hR_main_M, hR_main⟩ := hM_main hM_m
  obtain ⟨R_off, _hR_off_M, hR_off⟩ := hM_off hM_o
  let E : ℝ := 40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)
  have hE_pos : 0 < E := by positivity
  have hpow10_ge : thr ≤ (10 : ℝ) ^ ((M : ℝ) / 4) := by
    have h1 : (M_small : ℝ) ≤ (M : ℝ) / 4 := by
      have : (4 * M_small : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_sm
      linarith only [this]
    exact le_of_lt <| calc thr < (10 : ℝ) ^ M_small := hM_small
      _ = (10 : ℝ) ^ (M_small : ℝ) := (Real.rpow_natCast 10 M_small).symm
      _ ≤ (10 : ℝ) ^ ((M : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have h10_neg : (10 : ℝ) ^ (-(M : ℝ) / 4) = ((10 : ℝ) ^ ((M : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num), show -((M : ℝ) / 4) = -(M : ℝ) / 4 by ring]
  have hE_sixteenth : E ≤ 1 / 16 := by
    have h1 : 640 * Real.exp 2 * k ≤ (10 : ℝ) ^ ((M : ℝ) / 4) :=
      (le_max_left _ _).trans hpow10_ge
    dsimp only [E]; rw [h10_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [h1]
  have hE_quarter : E ≤ 1 / 4 := hE_sixteenth.trans (by norm_num)
  have hE_small_const : 24 * Ck ^ 2 * E + 48 * Ck ^ 2 * E ^ 2 ≤ 1 / 4 := by
    have h2 : 5760 * Real.exp 2 * k * Ck ^ 2 ≤ (10 : ℝ) ^ ((M : ℝ) / 4) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hpow10_ge
    have hE36 : 36 * Ck ^ 2 * E ≤ 1 / 4 := by
      dsimp only [E]; rw [h10_neg, ← div_eq_mul_inv,
        show 36 * Ck ^ 2 * (40 * Real.exp 2 * k / (10 : ℝ) ^ ((M : ℝ) / 4)) =
          (1440 * Real.exp 2 * k * Ck ^ 2) / (10 : ℝ) ^ ((M : ℝ) / 4) by ring,
        div_le_iff₀ (by positivity)]
      linarith only [h2]
    have hEsq : E ^ 2 ≤ (1 / 4 : ℝ) * E := by nlinarith only [hE_pos, hE_quarter]
    nlinarith only [hE36, hEsq, sq_nonneg Ck]
  have hB_eps : C_MN * C_B_pre * C_B_L * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ (1 / 4) * c_main := by
    have h3 : 4 * C_MN * C_B_pre * C_B_L / c_main + 1 ≤ (10 : ℝ) ^ ((M : ℝ) / 4) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hpow10_ge
    rw [h10_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hc_main_pos).mp
      (by linarith only [h3] : 4 * C_MN * C_B_pre * C_B_L / c_main ≤ (10 : ℝ) ^ ((M : ℝ) / 4))
    linarith only [hmul]
  let γ₀ : ℝ := Real.eulerMascheroniConstant
  let γ₁ : ℝ := -(deriv _root_.riemannZeta₀ 1).re
  let c₂ : ℝ := 2 * (1 + γ₀ + γ₀ ^ 2 + 3 * γ₁)
  let C_A0 : ℝ := Real.exp (8 * |k - 1| + (|k - 1| * k + k) * Cmm +
    10 * (|k - 1| * k + k) * (Real.log 20 / Real.log 2) +
    k ^ 2 * (EulerProduct.meisselMertensConstant + 1))
  let b_A : ℝ := (|k - 1| * k + k) + 20 * (|k - 1| * k + k) / Real.log 2
  let c_u : ℝ := 2 * (Real.log 4 + 4) * (1 / Real.log 2 + 1)
  let C_tot_A : ℝ := C_MN * C_A0 * (c_u ^ 2 + 2 * c_u) + 1
  let a_A : ℝ := (Real.log 2 / 2) * Real.exp 2 * k
  let D_A : ℝ := Real.log (4 * C_tot_A / c_main + 2)
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have hpoly_arg_pos :
      0 < 2 * Real.log (2 * Real.pi) + 64 * |1 - γ₀| + 32 * |4 - c₂| + 32 := by
    linarith only [hlog2pi_nn, abs_nonneg (1 - γ₀), abs_nonneg (4 - c₂)]
  let U_M : ℝ := max (max 10 (max R_main R_off))
    (max (Real.log (15 * (10 : ℝ) ^ M + 2))
      (max (Real.log (2 * Real.log (2 * Real.pi) + 64 * |1 - γ₀| + 32 * |4 - c₂| + 32))
        (max (Real.log (16 * Real.log (8 * C_MN / c_main + 2) + 1))
          (max (Real.log ((7 * |k - 1| + 4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|)) *
              (10 : ℝ) ^ ((M : ℝ) / 4) + 1))
            (max 1 (((b_A + 2 + |D_A|) / a_A) ^ 2))))))
  obtain ⟨T_np, _, h_np⟩ := nonPrincipalErr_le hk hC_MN_pos hc_main_pos
  refine ⟨(1 / 8 : ℝ) * c_main * (10 : ℝ) ^ (-(M : ℝ) * k ^ 2), by positivity,
    max (max T₁ T_np) (Real.exp (Real.exp U_M)),
    le_trans hT₁_ge (le_trans (le_max_left _ _) (le_max_left _ _)), fun T hT ↦ ?_⟩
  have hT_T1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT_np : T_np ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT_exp : Real.exp (Real.exp U_M) ≤ T := (le_max_right _ _).trans hT
  have hU_10 : 10 ≤ U_M := (le_max_left _ _).trans (le_max_left _ _)
  have hU_Rm : R_main ≤ U_M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hU_Ro : R_off ≤ U_M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hT_Rm : Real.exp (Real.exp R_main) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hU_Rm)).trans hT_exp
  have hT_Ro : Real.exp (Real.exp R_off) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hU_Ro)).trans hT_exp
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hR_main_M)).trans hT_Rm
  have hT_10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hU_10)).trans hT_exp
  have hT_max : Real.exp (Real.exp (max 10 (10 ^ ((M : ℝ) / 2)))) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
      (max_le hU_10 (hR_main_M.trans hU_Rm)))).trans hT_exp
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith only [Real.exp_pos (10 : ℝ)])).trans_le hT_10
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hlogT : Real.exp U_M ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_exp
  have hu : U_M ≤ Real.log (Real.log T) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT
  have hlogT_ge_exp10 : Real.exp 10 ≤ Real.log T :=
    (Real.exp_le_exp.mpr hU_10).trans hlogT
  have hlogT_ge1 : 1 ≤ Real.log T :=
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10)).trans hlogT_ge_exp10
  have hM_deg' : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) :=
    hM_deg M hM_d
  set J := kirilaJ M T
  have haJ_gt : (10 : ℝ) ^ (-(M : ℤ)) < kirilaAlpha J T := lt_kirilaAlpha_kirilaJ hT_M
  have hlogT_mert : 15 * (10 : ℝ) ^ M + 2 ≤ Real.log T := by
    have hU : Real.log (15 * (10 : ℝ) ^ M + 2) ≤ U_M :=
      (le_max_left _ _).trans (le_max_right _ _)
    calc 15 * (10 : ℝ) ^ M + 2 = Real.exp (Real.log (15 * (10 : ℝ) ^ M + 2)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp U_M := Real.exp_le_exp.mpr hU
      _ ≤ Real.log T := hlogT
  have hT_alpha_log : 15 ≤ Real.log (T ^ kirilaAlpha J T) := by
    rw [Real.log_rpow hT_pos]
    have h1 : (10 : ℝ) ^ (-(M : ℤ)) * (15 * (10 : ℝ) ^ M + 2) ≤
        kirilaAlpha J T * Real.log T :=
      mul_le_mul haJ_gt.le hlogT_mert (by positivity) (kirilaAlpha_nonneg J T)
    have h2 : (10 : ℝ) ^ (-(M : ℤ)) * (10 : ℝ) ^ M = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    nlinarith only [h1, h2, show (0 : ℝ) ≤ 2 * (10 : ℝ) ^ (-(M : ℤ)) by positivity]
  have hT_x : 2 ≤ T ^ kirilaAlpha J T := by
    have h1 : Real.exp 15 ≤ T ^ kirilaAlpha J T :=
      (Real.exp_le_exp.mpr hT_alpha_log).trans_eq (Real.exp_log (Real.rpow_pos_of_pos hT_pos _))
    exact (by linarith only [Real.add_one_le_exp (15 : ℝ)] : (2 : ℝ) ≤ Real.exp 15).trans h1
  have hT_mert : 15 / Real.log (T ^ kirilaAlpha J T) ≤ 1 := by
    rw [div_le_one (by linarith only [hT_alpha_log])]; exact hT_alpha_log
  have hlogT_poly : 2 * Real.log (2 * Real.pi) + 64 * |1 - γ₀| + 32 * |4 - c₂| + 32 ≤
      Real.log T := by
    have hU : Real.log (2 * Real.log (2 * Real.pi) + 64 * |1 - γ₀| + 32 * |4 - c₂| + 32) ≤ U_M :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    calc 2 * Real.log (2 * Real.pi) + 64 * |1 - γ₀| + 32 * |4 - c₂| + 32
        = Real.exp (Real.log (2 * Real.log (2 * Real.pi) + 64 * |1 - γ₀| +
            32 * |4 - c₂| + 32)) :=
          (Real.exp_log hpoly_arg_pos).symm
      _ ≤ Real.exp U_M := Real.exp_le_exp.mpr hU
      _ ≤ Real.log T := hlogT
  have hlog_div : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hT_pos.ne' (by positivity)
  have hLT : Real.log T / 2 ≤ Real.log (T / (2 * Real.pi)) := by
    linarith only [hlog_div, hlogT_poly, hlog2pi_nn, abs_nonneg (1 - γ₀), abs_nonneg (4 - c₂)]
  have hT_2pi : 2 * Real.pi ≤ T := by
    have hlog2pi : Real.log (2 * Real.pi) ≤ Real.log T := by
      linarith only [hlogT_poly, hlog2pi_nn, abs_nonneg (1 - γ₀), abs_nonneg (4 - c₂)]
    exact (Real.log_le_log_iff (by positivity) hT_pos).mp hlog2pi
  have hLT_big : 32 * |1 - γ₀| + 16 * |4 - c₂| + 16 ≤ Real.log (T / (2 * Real.pi)) := by
    linarith only [hlog_div, hlogT_poly, hlog2pi_nn, abs_nonneg (1 - γ₀), abs_nonneg (4 - c₂)]
  have hT_poly : 2 * |1 - γ₀| * Real.log (T / (2 * Real.pi)) + |4 - c₂| ≤
      Real.log (T / (2 * Real.pi)) ^ 2 / 8 :=
    two_mul_add_le_sq_div_eight (abs_nonneg _) (abs_nonneg _) hLT_big
  have hE_small : (4 * Ck ^ 2 * E * (2 * Real.log (T / (2 * Real.pi)) + 2 * |1 - γ₀|) *
        Real.log T + 12 * Ck ^ 2 * E ^ 2 * (Real.log T) ^ 2) ≤
      Real.log (T / (2 * Real.pi)) ^ 2 / 4 :=
    err_small_le_sq_div_four (abs_nonneg (1 - γ₀))
      (by linarith only [hLT_big, abs_nonneg (4 - c₂)]) (by linarith only [hLT])
      (by linarith only [hlogT_ge1]) hE_pos.le (by positivity) hE_small_const
  set N_len := ⌊T ^ E⌋₊
  have hN_pos : 1 ≤ N_len := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT1.le hE_pos.le)
  have hN_le_TE : (N_len : ℝ) ≤ T ^ E := Nat.floor_le (Real.rpow_nonneg hT_pos.le _)
  have hN_le_T : (N_len : ℝ) ≤ T := calc
    (N_len : ℝ) ≤ T ^ E := hN_le_TE
    _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith only [hE_quarter])
    _ = T := Real.rpow_one T
  have hN_le_quarter : (N_len : ℝ) ≤ T ^ (1 / 2 - 1 / 4 : ℝ) := calc
    (N_len : ℝ) ≤ T ^ E := hN_le_TE
    _ ≤ T ^ (1 / 2 - 1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith only [hE_quarter])
  have hcoeff_bd : ∀ (α : ℝ), α = k - 1 ∨ α = k → ∀ n ∈ Finset.Icc 1 N_len,
      ‖(shortCoeff M k T α n : ℂ)‖ ≤ 1 * T ^ (1 / 32 : ℝ) := fun α hα n hn ↦ by
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnT : (n : ℝ) ≤ T := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hN_le_T
    have hα_le : |α| ≤ max |k - 1| k := by
      rcases hα with rfl | rfl
      · exact le_max_left _ _
      · rw [abs_of_pos hk]; exact le_max_right _ _
    have hcard_le : |α| * (n.primeFactors.card : ℝ) ≤ (1 / 32 : ℝ) * Real.log T :=
      (mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg _)).trans (hT₁ hT_T1 hn1 hnT)
    rw [Complex.norm_real, Real.norm_eq_abs, one_mul, Real.rpow_def_of_pos hT_pos, mul_comm]
    refine (abs_shortCoeff_le_exp_omega hT1 α n).trans (Real.exp_le_exp.mpr ?_)
    rwa [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have hMN_bd := hMN (T := T) (A := 1) (M := N_len) (N := N_len)
    (fun m ↦ (shortCoeff M k T (k - 1) m : ℂ)) (fun n ↦ (shortCoeff M k T k n : ℂ))
    hT_2pi zero_le_one hN_le_quarter hN_le_quarter
    (hcoeff_bd (k - 1) (Or.inl rfl)) (hcoeff_bd k (Or.inr rfl))
  dsimp only at hMN_bd
  have hpoly1 : ∀ s : ℂ, shortPoly M k T s (k - 1) =
      ∑ m ∈ Finset.Icc 1 N_len, (shortCoeff M k T (k - 1) m : ℂ) * (m : ℂ) ^ (-s) :=
    fun s ↦ shortPoly_eq_sum_shortCoeff hk hM_deg' hT_M s (k - 1)
  have hpoly2 : ∀ s : ℂ, shortPoly M k T s k =
      ∑ n ∈ Finset.Icc 1 N_len, (shortCoeff M k T k n : ℂ) * (n : ℂ) ^ (-s) :=
    fun s ↦ shortPoly_eq_sum_shortCoeff hk hM_deg' hT_M s k
  have hsum_eq :
      (∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
          shortPoly M k T ρ (k - 1) * shortPoly M k T (1 - ρ) k) =
      ∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
          (∑ m ∈ Finset.Icc 1 N_len, (shortCoeff M k T (k - 1) m : ℂ) * (m : ℂ) ^ (-ρ)) *
          (∑ n ∈ Finset.Icc 1 N_len, (shortCoeff M k T k n : ℂ) * (n : ℂ) ^ (-(1 - ρ))) :=
    Finset.sum_congr rfl fun ρ _ ↦ by rw [hpoly1 ρ, hpoly2 (1 - ρ)]
  rw [hsum_eq]
  obtain ⟨h1_main, hj_main⟩ := hR_main hT_Rm
  obtain ⟨h1_off, hj_off⟩ := hR_off hT_Ro
  have hmain_ge := mainDiff_re_ge hk hT_2pi hLT hT_poly hE_small
  have hsig_ge := sigmaZero_ge hk hM_deg' hT_M hT_x hT_mert h1_main hj_main
  dsimp only at hmain_ge hsig_ge
  let D : ℂ :=
    ((T / (2 * Real.pi) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 N_len, ∑ r ∈ Finset.Icc 1 (N_len / m),
          ((shortCoeff M k T (k - 1) m : ℂ) * (shortCoeff M k T k (m * r) : ℂ) /
              ((m * r : ℕ) : ℂ)) *
            ((((Real.log (T / (2 * Real.pi)) ^ 2 - 2 * Real.log (T / (2 * Real.pi)) + 2) -
              2 * (Real.log (T / (2 * Real.pi)) - 1) * Real.log r +
              ∑ d ∈ r.divisors, Λ d * Real.log ((r / d : ℕ) : ℝ)) : ℝ) : ℂ) -
      ((T / (4 * Real.pi) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 N_len, ∑ r ∈ Finset.Icc 1 (N_len / m),
          ((shortCoeff M k T (k - 1) m : ℂ) * (shortCoeff M k T k (m * r) : ℂ) /
              ((m * r : ℕ) : ℂ)) *
            ((((Real.log (T / (2 * Real.pi)) - Real.log r) ^ 2 -
              2 * (1 + γ₀) * (Real.log (T / (2 * Real.pi)) - Real.log r) + c₂ : ℝ) : ℂ))
  have hdiff_ge : c_main * T * (Real.log T) ^ 2 *
      (kirilaAlpha J T * Real.log T) ^ (k ^ 2) ≤ D.re := by
    have hmul := mul_le_mul_of_nonneg_left hsig_ge (by positivity : 0 ≤ (T / (32 * Real.pi)) *
      (Real.log T) ^ 2)
    refine le_trans ?_ (hmul.trans hmain_ge)
    dsimp only [c_main]; exact le_of_eq (by ring)
  have halpha_log_ge1 : (1 : ℝ) ≤ kirilaAlpha J T * Real.log T := by
    rw [← Real.log_rpow hT_pos]; linarith only [hT_alpha_log]
  have halpha_k_ge1 : (1 : ℝ) ≤ (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
    Real.one_le_rpow halpha_log_ge1 (by positivity)
  have herr_first : C_MN * ((1 + (1 : ℝ) ^ 2) * T ^ (1 - (1 / 4 : ℝ) / 2 + 2 * (1 / 32 : ℝ))) ≤
      (1 / 4) * c_main * T * (Real.log T) ^ 2 * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by
    have hexp_eq : 1 - (1 / 4 : ℝ) / 2 + 2 * (1 / 32 : ℝ) = 15 / 16 := by norm_num
    have hcm_pos : 0 < 8 * C_MN / c_main := div_pos (mul_pos (by norm_num) hC_MN_pos) hc_main_pos
    have hT16_ge : 8 * C_MN / c_main ≤ T ^ (1 / 16 : ℝ) := by
      have hU : Real.log (16 * Real.log (8 * C_MN / c_main + 2) + 1) ≤ U_M :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      have hlog_ge : 16 * Real.log (8 * C_MN / c_main + 2) ≤ Real.log T := by
        have hlog_cm_nn : 0 ≤ Real.log (8 * C_MN / c_main + 2) :=
          Real.log_nonneg (by linarith only [hcm_pos])
        have h1 : 16 * Real.log (8 * C_MN / c_main + 2) + 1 =
            Real.exp (Real.log (16 * Real.log (8 * C_MN / c_main + 2) + 1)) :=
          (Real.exp_log (by linarith only [hlog_cm_nn])).symm
        have h2 := h1.trans_le ((Real.exp_le_exp.mpr hU).trans hlogT)
        linarith only [h2]
      have hdiv_ge : Real.log (8 * C_MN / c_main + 2) ≤ Real.log T / 16 := by
        linarith only [hlog_ge]
      rw [Real.rpow_def_of_pos hT_pos, show Real.log T * (1 / 16 : ℝ) = Real.log T / 16 by ring]
      have h3 := Real.exp_le_exp.mpr hdiv_ge
      rw [Real.exp_log (by linarith only [hcm_pos])] at h3
      linarith only [h3]
    have hmul1 : C_MN * 2 * T ^ (15 / 16 : ℝ) ≤ (1 / 4 : ℝ) * c_main * T := by
      have hprod : (8 * C_MN / c_main) * T ^ (15 / 16 : ℝ) ≤
          T ^ (1 / 16 : ℝ) * T ^ (15 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right hT16_ge (Real.rpow_nonneg hT_pos.le _)
      rw [← Real.rpow_add hT_pos, show (1 / 16 : ℝ) + 15 / 16 = 1 by norm_num,
        Real.rpow_one] at hprod
      have hc := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (1 / 4 : ℝ) * c_main)
      have hsimp : (1 / 4 : ℝ) * c_main * ((8 * C_MN / c_main) * T ^ (15 / 16 : ℝ)) =
          C_MN * 2 * T ^ (15 / 16 : ℝ) := by field_simp [hc_main_pos.ne']; norm_num
      linarith only [hc, hsimp]
    have hlog2_ge1 : 1 ≤ (Real.log T) ^ 2 := by nlinarith only [hlogT_ge1]
    have hlog2_mul : (1 / 4) * c_main * T ≤ (1 / 4) * c_main * T * (Real.log T) ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) hc_main_pos.le) hT_pos.le)
        hlog2_ge1
    calc C_MN * ((1 + (1 : ℝ) ^ 2) * T ^ (1 - (1 / 4 : ℝ) / 2 + 2 * (1 / 32 : ℝ)))
        = C_MN * 2 * T ^ (15 / 16 : ℝ) := by rw [hexp_eq]; ring
      _ ≤ (1 / 4) * c_main * T := hmul1
      _ ≤ (1 / 4) * c_main * T * (Real.log T) ^ 2 := hlog2_mul
      _ ≤ (1 / 4) * c_main * T * (Real.log T) ^ 2 *
            (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
          le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
            hc_main_pos.le) hT_pos.le) (sq_nonneg _)) halpha_k_ge1
  set P_J := (Finset.Icc 1 J).biUnion (primeBlock · T)
  let smoothL : ℕ → Prop := fun L ↦ ∀ p ∈ L.primeFactors, p ∈ P_J
  let regA : ℕ → Prop := fun L ↦ smoothL L ∧ L.primeFactors.card ≤ 2 ∧
    blockDeg k 1 T < 2 * ArithmeticFunction.cardFactors (blockFactor 1 T L)
  let regB : ℕ → Prop := fun L ↦ smoothL L ∧ L.primeFactors.card ≤ 2 ∧
    2 * ArithmeticFunction.cardFactors (blockFactor 1 T L) ≤ blockDeg k 1 T
  classical
  let Lterm : ℕ → ℝ := offDiagLTerm M k T N_len
  have hL_split : ∑ L ∈ Finset.Icc 2 N_len, Lterm L =
      (∑ L ∈ (Finset.Icc 2 N_len).filter regA, Lterm L) +
      (∑ L ∈ (Finset.Icc 2 N_len).filter regB, Lterm L) := by
    have hsub : ∀ L ∈ Finset.Icc 2 N_len, Lterm L =
        (if regA L then Lterm L else 0) + (if regB L then Lterm L else 0) := fun L _ ↦ by
      by_cases hs : smoothL L
      · by_cases hc : L.primeFactors.card ≤ 2
        · by_cases hA : blockDeg k 1 T < 2 * ArithmeticFunction.cardFactors (blockFactor 1 T L)
          · have h1 : regA L := ⟨hs, hc, hA⟩
            have h2 : ¬ regB L := fun hb ↦ by have := hb.2.2; omega
            rw [ite_eq_left_iff.mpr (absurd h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              add_zero]
          · have h1 : ¬ regA L := fun ha ↦ hA ha.2.2
            have h2 : regB L := ⟨hs, hc, not_lt.mp hA⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (absurd h2),
              zero_add]
        · have hcard : 2 < L.primeFactors.card := not_le.mp hc
          have hz1 : vonMangoldtTwo L = 0 := vonMangoldtTwo_eq_zero_of_two_lt_card hcard
          have hz2 : Λ L = 0 := vonMangoldt_eq_zero_of_two_lt_card hcard
          have h0 : Lterm L = 0 := by
            dsimp only [Lterm, offDiagLTerm]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hz1, hz2]
          have h1 : ¬ regA L := fun ha ↦ hc ha.2.1
          have h2 : ¬ regB L := fun hb ↦ hc hb.2.1
          rw [h0, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]
      · have h0 : Lterm L = 0 := offDiag_L_sum_eq_zero_of_not_smooth hs
        have h1 : ¬ regA L := fun ha ↦ hs ha.1
        have h2 : ¬ regB L := fun hb ↦ hs hb.1
        rw [h0, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]
    rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
  have hregA_u : ((b_A + 2 + |D_A|) / a_A) ^ 2 ≤ Real.log (Real.log T) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hu
  have hconst_le : 7 * |k - 1| + 4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|) ≤
      (10 : ℝ) ^ (-(M : ℝ) / 4) * Real.log T := by
    have hU : Real.log ((7 * |k - 1| + 4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|)) *
        (10 : ℝ) ^ ((M : ℝ) / 4) + 1) ≤ U_M :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hlog_ge : (7 * |k - 1| + 4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|)) *
        (10 : ℝ) ^ ((M : ℝ) / 4) ≤ Real.log T := by
      have h1 : (7 * |k - 1| + 4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|)) *
          (10 : ℝ) ^ ((M : ℝ) / 4) + 1 = Real.exp (Real.log ((7 * |k - 1| +
            4 * (Real.log 4 + 4) * Real.exp (2 * |k - 1|)) * (10 : ℝ) ^ ((M : ℝ) / 4) + 1)) :=
        (Real.exp_log (by positivity)).symm
      have h2 := h1.trans_le ((Real.exp_le_exp.mpr hU).trans hlogT)
      linarith only [h2]
    rw [h10_neg, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hlog_ge
  have hregA_bd : C_MN * T * ∑ L ∈ (Finset.Icc 2 N_len).filter regA, Lterm L ≤
      (1 / 4) * c_main * T * (Real.log T) ^ 2 * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
    prop_four_regA_bd hk hC_MN_pos hc_main_pos hM_deg' hT_max hT_x hT_mert (hmm hT_10)
      hN_pos hN_le_T rfl hlogT_ge1 hregA_u
  have hregB_bd : C_MN * T * ∑ L ∈ (Finset.Icc 2 N_len).filter regB, Lterm L ≤
      (1 / 4) * c_main * T * (Real.log T) ^ 2 * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
    prop_four_regB_bd hk hC_MN_pos hc_main_pos hM_deg' hT_max hT_x hT_mert h1_off hj_off
      hN_pos hN_le_TE hN_le_T rfl hlogT_ge1 hconst_le hB_eps
  have hnp_bd : C_MN * nonPrincipalErrSum M k T N_len ≤
      (1 / 8) * c_main * T * (Real.log T) ^ 2 * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
    (h_np M N_len hT_np hN_pos
      (hN_le_TE.trans (Real.rpow_le_rpow_of_exponent_le hT1.le hE_sixteenth))).trans
      (le_mul_of_one_le_right (by positivity) halpha_k_ge1)
  have herr_total : C_MN * ((1 + (1 : ℝ) ^ 2) * T ^ (1 - (1 / 4 : ℝ) / 2 + 2 * (1 / 32 : ℝ)) +
        T * ∑ L ∈ Finset.Icc 2 N_len, Lterm L + nonPrincipalErrSum M k T N_len) ≤
      (7 / 8 : ℝ) * c_main * T * (Real.log T) ^ 2 * (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by
    rw [hL_split]; simp only [mul_add, ← mul_assoc]
    linarith only [herr_first, hregA_bd, hregB_bd, hnp_bd]
  have hre_ge : (1 / 8 : ℝ) * c_main * T * (Real.log T) ^ 2 *
      (kirilaAlpha J T * Real.log T) ^ (k ^ 2) ≤
      (∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
          (∑ m ∈ Finset.Icc 1 N_len, (shortCoeff M k T (k - 1) m : ℂ) * (m : ℂ) ^ (-ρ)) *
          (∑ n ∈ Finset.Icc 1 N_len, (shortCoeff M k T k n : ℂ) * (n : ℂ) ^ (-(1 - ρ)))).re := by
    set S := ∑ ρ ∈ zetaZerosIoc T,
      (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
        (∑ m ∈ Finset.Icc 1 N_len, (shortCoeff M k T (k - 1) m : ℂ) * (m : ℂ) ^ (-ρ)) *
        (∑ n ∈ Finset.Icc 1 N_len, (shortCoeff M k T k n : ℂ) * (n : ℂ) ^ (-(1 - ρ)))
    have hnorm_sub : D.re - S.re ≤ ‖S - D‖ := by
      have h1 : (D - S).re ≤ ‖D - S‖ := Complex.re_le_norm (D - S)
      rwa [Complex.sub_re, norm_sub_rev] at h1
    have hbound : ‖S - D‖ ≤ (7 / 8 : ℝ) * c_main * T * (Real.log T) ^ 2 *
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by
      refine hMN_bd.trans ?_
      rw [nonPrincipalErrSum_eq_expKernel] at herr_total
      simp_rw [convLamLog_def] at herr_total
      simpa only [Lterm, offDiagLTerm, E, N_len] using herr_total
    linarith only [hdiff_ge, hnorm_sub, hbound]
  have halpha_pow : (10 : ℝ) ^ (-(M : ℝ) * k ^ 2) * (Real.log T) ^ (k ^ 2) ≤
      (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by
    have h1 : (10 : ℝ) ^ (-(M : ℝ)) * Real.log T ≤ kirilaAlpha J T * Real.log T := by
      have h10z : (10 : ℝ) ^ (-(M : ℝ)) = (10 : ℝ) ^ (-(M : ℤ)) := by
        rw [← Real.rpow_intCast]; congr 1; push_cast; rfl
      rw [h10z]; exact mul_le_mul_of_nonneg_right haJ_gt.le (by positivity)
    have h2 : ((10 : ℝ) ^ (-(M : ℝ)) * Real.log T) ^ (k ^ 2) ≤
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)] at h2
    exact h2
  have hlog_add : (Real.log T) ^ (k ^ 2 + 2) = (Real.log T) ^ 2 * (Real.log T) ^ (k ^ 2) := by
    rw [Real.rpow_add (by linarith only [hlogT_ge1]),
      show (Real.log T) ^ (2 : ℝ) = (Real.log T) ^ 2 by norm_cast]
    ring
  calc (1 / 8 : ℝ) * c_main * (10 : ℝ) ^ (-(M : ℝ) * k ^ 2) * T * (Real.log T) ^ (k ^ 2 + 2)
      = (1 / 8 : ℝ) * c_main * T * (Real.log T) ^ 2 *
          ((10 : ℝ) ^ (-(M : ℝ) * k ^ 2) * (Real.log T) ^ (k ^ 2)) := by rw [hlog_add]; ring
    _ ≤ (1 / 8 : ℝ) * c_main * T * (Real.log T) ^ 2 *
          (kirilaAlpha J T * Real.log T) ^ (k ^ 2) := by gcongr
    _ ≤ _ := hre_ge

/-- Explicit-`RiemannHypothesis` companion (`0` conjecture axioms, standard Lean axioms plus
`MilinovichNgPillar`) for the norm lower bound corresponding to `prop_four_of_rh`. -/
theorem prop_four_norm_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ c > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        c * T * (Real.log T) ^ (k ^ 2 + 2) ≤
          ‖∑ ρ ∈ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℂ) *
              deriv riemannZeta ρ * shortPoly M k T ρ (k - 1) * shortPoly M k T (1 - ρ) k‖ := by
  obtain ⟨M₀, hM⟩ := prop_four_of_rh hRH hk
  refine ⟨M₀, fun hMM ↦ ?_⟩
  obtain ⟨c, hc, T₀, hT₀, hbd⟩ := hM hMM
  exact ⟨c, hc, T₀, hT₀, fun T hT ↦ (hbd T hT).trans (Complex.re_le_norm _)⟩

end Papers.arxiv_2106_03057
