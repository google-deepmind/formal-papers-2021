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

public import Papers.arxiv_2106_03057.Prop4NonPrincDecomp

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2106_03057.Defs
import Papers.arxiv_2106_03057.Prop4LogSums
import Papers.arxiv_2106_03057.Prop4NonPrincVaughan

/-!
# Analytic Bound for the Non-Principal Character Remainder (`nonPrincipalErr_le`)

This module proves `nonPrincipalErr_le` for Proposition 3.4 (Eq. (3.29)) from Peng Gao's paper
*Sharp lower bounds for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`,
Subsection 3.7), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction DirichletCharacter
open RiemannZeta.DerivativeMoments

private lemma poly_term_nonPrinc_le {k C_MN c_main C_rs : ℝ} (hk : 0 < k) (hC_MN : 0 < C_MN)
    (hc_main : 0 < c_main)
    (hrs : ∀ {T : ℝ}, Real.exp (Real.exp 1) ≤ T → ∀ {N : ℕ}, (N : ℝ) ≤ T →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤ Real.log (Real.log T) + C_rs) :
    ∃ T_poly ≥ Real.exp 20, ∀ {T : ℝ} {N_len : ℕ}, T_poly ≤ T → 1 ≤ N_len →
      (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ) →
      C_MN * (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)) *
        (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
          (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
            (2 * (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
              2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) *
                (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
              4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 *
                Real.sqrt (XRatio L N₀ T))) ≤
        (1 / 24) * c_main * T * (Real.log T) ^ 2 := by
  obtain ⟨X₀, hX₀, hlog_bd⟩ := Real.exists_threshold_rpow_log_le
    (|k - 1| * k + |k - 1| + k + 3) (1 / 16 : ℝ) (by norm_num)
  let C_tot : ℝ := 64 * C_MN * Real.exp ((|k - 1| * k + |k - 1| + k) * C_rs)
  refine ⟨max X₀ ((24 * C_tot / c_main) ^ 4 + 1), hX₀.trans (le_max_left _ _),
    fun {T N_len} hT hN1 hN_rpow ↦ ?_⟩
  have hT_20 : Real.exp 20 ≤ T := hX₀.trans ((le_max_left _ _).trans hT)
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT_20
  have hT1 : 1 ≤ T := by linarith [Real.exp_pos 20, Real.add_one_le_exp (20 : ℝ)]
  have hlogT_ge20 : 20 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hT_20
  have hlogT_pos : 0 < Real.log T := by linarith
  have hN_le_T : (N_len : ℝ) ≤ T := hN_rpow.trans
    ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 16 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one T))
  obtain ⟨hD_bd, hL_bd, _, hN0_bd⟩ := euler_sum_bounds hk hT_20 hN1 hN_le_T hrs
  have hpt : ∀ L ∈ Finset.Icc 2 N_len, ∀ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
      (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
        (2 * (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
          2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) *
            (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
          4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 *
            Real.sqrt (XRatio L N₀ T)) ≤
        (|freeCoeff (k - 1) L| / (L : ℝ)) * (|freeCoeff k N₀| / (N₀ : ℝ)) *
          (64 * T ^ (11 / 16 : ℝ) * (Real.log T) ^ 3) := fun L hL N₀ hN₀ ↦ by
    obtain ⟨hL2, hLN⟩ := Finset.mem_Icc.mp hL
    have hN0I := Finset.mem_Icc.mp (Finset.mem_filter.mp hN₀).1
    obtain ⟨hX4, _, hX17, _, hlogX, hnat_log⟩ :=
      X_bounds hT_20 hN_rpow hL2 hLN hN0I.1 hN0I.2
    have hsqrt_X : Real.sqrt (XRatio L N₀ T) ≤ T ^ (17 / 32 : ℝ) :=
      (Real.sqrt_le_sqrt hX17).trans_eq (by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num)
    have hL_le : (L : ℝ) ≤ T ^ (1 / 16 : ℝ) := (Nat.cast_le.mpr hLN).trans hN_rpow
    have hL_32 : (L : ℝ) ^ (3 / 2 : ℝ) ≤ T ^ (3 / 32 : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le (by norm_num)).trans_eq (by
        rw [← Real.rpow_mul hT_pos.le]; norm_num)
    have hL_le_32 : (L : ℝ) ≤ T ^ (3 / 32 : ℝ) :=
      hL_le.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
    have homega_le : (L.primeFactors.card : ℝ) ≤ T ^ (3 / 32 : ℝ) := by
      have hsub : L.primeFactors ⊆ Finset.Icc 1 L := fun p hp ↦
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          Nat.le_of_dvd (by omega : 0 < L) (Nat.dvd_of_mem_primeFactors hp)⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans hL_le_32
    have hlogL_le : Real.log (L : ℝ) ≤ Real.log T :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) ((Nat.cast_le.mpr hLN).trans hN_le_T)
    have hlogX_nn : 0 ≤ Real.log (XRatio L N₀ T) := Real.log_nonneg (by linarith)
    have hlogX_sq : (Real.log (XRatio L N₀ T)) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
      nlinarith [hlogX, hlogX_nn, hlogT_ge20]
    have h58 : T ^ (3 / 32 : ℝ) * T ^ (17 / 32 : ℝ) = T ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add hT_pos]; norm_num
    have ht1 : 2 * (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) ≤
        8 * T ^ (5 / 8 : ℝ) * (Real.log T) ^ 3 := by
      have h1 : (Real.log T) ^ 2 ≤ (Real.log T) ^ 3 := by
        nlinarith [sq_nonneg (Real.log T), hlogT_ge20]
      calc 2 * (L : ℝ) * _ * _ ≤ 2 * T ^ (3 / 32 : ℝ) * (4 * (Real.log T) ^ 2) *
              T ^ (17 / 32 : ℝ) := by gcongr
        _ = 8 * (T ^ (3 / 32 : ℝ) * T ^ (17 / 32 : ℝ)) * (Real.log T) ^ 2 := by ring
        _ ≤ 8 * T ^ (5 / 8 : ℝ) * (Real.log T) ^ 3 := by rw [h58]; gcongr
    have ht2 : 2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) *
          (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) ≤
        40 * T ^ (5 / 8 : ℝ) * (Real.log T) ^ 3 := by
      calc 2 * (L.primeFactors.card : ℝ) * _ * _ * _
          ≤ 2 * T ^ (3 / 32 : ℝ) * (5 * Real.log T) * (4 * (Real.log T) ^ 2) *
              T ^ (17 / 32 : ℝ) := by gcongr
        _ = 40 * (T ^ (3 / 32 : ℝ) * T ^ (17 / 32 : ℝ)) * (Real.log T) ^ 3 := by ring
        _ = 40 * T ^ (5 / 8 : ℝ) * (Real.log T) ^ 3 := by rw [h58]
    have ht3 : 4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 *
          Real.sqrt (XRatio L N₀ T) ≤ 16 * T ^ (5 / 8 : ℝ) * (Real.log T) ^ 3 := by
      calc 4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * _ * _
          ≤ 4 * T ^ (3 / 32 : ℝ) * Real.log T * (4 * (Real.log T) ^ 2) * T ^ (17 / 32 : ℝ) := by
            gcongr
        _ = 16 * (T ^ (3 / 32 : ℝ) * T ^ (17 / 32 : ℝ)) * (Real.log T) ^ 3 := by ring
        _ = 16 * T ^ (5 / 8 : ℝ) * (Real.log T) ^ 3 := by rw [h58]
    have hN0_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN0I.1
    have hN0_le : (N₀ : ℝ) ≤ T ^ (1 / 16 : ℝ) := (Nat.cast_le.mpr hN0I.2).trans hN_rpow
    have hN0_fc : |freeCoeff k N₀| ≤ (|freeCoeff k N₀| / (N₀ : ℝ)) * T ^ (1 / 16 : ℝ) := by
      have hfc_eq : |freeCoeff k N₀| = (|freeCoeff k N₀| / (N₀ : ℝ)) * (N₀ : ℝ) := by
        field_simp [hN0_pos.ne']
      nth_rw 1 [hfc_eq]; exact mul_le_mul_of_nonneg_left hN0_le (by positivity)
    have hsum3 : 2 * (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
          2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) *
            (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
          4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 *
            Real.sqrt (XRatio L N₀ T) ≤ 64 * T ^ (5 / 8 : ℝ) * (Real.log T) ^ 3 :=
      (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)
    have h11 : T ^ (1 / 16 : ℝ) * T ^ (5 / 8 : ℝ) = T ^ (11 / 16 : ℝ) := by
      rw [← Real.rpow_add hT_pos]; norm_num
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hN0_fc (by positivity)) hsum3
      (by positivity) (by positivity)).trans_eq ?_
    calc (|freeCoeff (k - 1) L| / (L : ℝ)) * ((|freeCoeff k N₀| / (N₀ : ℝ)) * T ^ (1 / 16 : ℝ)) *
          (64 * T ^ (5 / 8 : ℝ) * (Real.log T) ^ 3)
        = (|freeCoeff (k - 1) L| / (L : ℝ)) * (|freeCoeff k N₀| / (N₀ : ℝ)) *
            (64 * (T ^ (1 / 16 : ℝ) * T ^ (5 / 8 : ℝ)) * (Real.log T) ^ 3) := by ring
      _ = _ := by rw [h11]
  have hsum_LN : (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
          (2 * (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
            2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) *
              (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
            4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 *
              Real.sqrt (XRatio L N₀ T))) ≤
      (∑ L ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) L| / (L : ℝ)) *
        (∑ N₀ ∈ Finset.Icc 1 N_len, |freeCoeff k N₀| / (N₀ : ℝ)) *
        (64 * T ^ (11 / 16 : ℝ) * (Real.log T) ^ 3) := by
    calc _ ≤ ∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
          (|freeCoeff (k - 1) L| / (L : ℝ)) * (|freeCoeff k N₀| / (N₀ : ℝ)) *
            (64 * T ^ (11 / 16 : ℝ) * (Real.log T) ^ 3) :=
          Finset.sum_le_sum fun L hL ↦ Finset.sum_le_sum fun N₀ hN₀ ↦ hpt L hL N₀ hN₀
      _ ≤ ∑ L ∈ Finset.Icc 1 N_len, ∑ N₀ ∈ Finset.Icc 1 N_len,
          (|freeCoeff (k - 1) L| / (L : ℝ)) * (|freeCoeff k N₀| / (N₀ : ℝ)) *
            (64 * T ^ (11 / 16 : ℝ) * (Real.log T) ^ 3) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
            (fun L _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
      _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun L _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hlog_pow_eq : (Real.log T) ^ (|k - 1| * k) *
      ((Real.log T) ^ |k - 1| * (Real.log T) ^ k * (Real.log T) ^ 3) =
      (Real.log T) ^ (|k - 1| * k + |k - 1| + k + 3) := by
    rw [← Real.rpow_natCast (Real.log T) 3, ← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos,
      ← Real.rpow_add hlogT_pos]
    congr 1; push_cast; ring
  have hT_rpow_log := hlog_bd T ((le_max_left _ _).trans hT)
  have hC_tot_le : C_tot ≤ (1 / 24) * c_main * T ^ (1 / 4 : ℝ) := by
    have h4 : (24 * C_tot / c_main) ^ 4 ≤ T :=
      (by linarith : (24 * C_tot / c_main) ^ 4 ≤ (24 * C_tot / c_main) ^ 4 + 1).trans
        ((le_max_right _ _).trans hT)
    have hr : 24 * C_tot / c_main ≤ T ^ (1 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at this
    rw [div_le_iff₀ hc_main] at hr
    calc C_tot = (24 * C_tot) / 24 := by ring
      _ ≤ (T ^ (1 / 4 : ℝ) * c_main) / 24 := div_le_div_of_nonneg_right hr (by norm_num)
      _ = (1 / 24) * c_main * T ^ (1 / 4 : ℝ) := by ring
  have hD_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlog2_ge1 : 1 ≤ (Real.log T) ^ 2 := by nlinarith [hlogT_ge20]
  refine (mul_le_mul_of_nonneg_left hsum_LN (mul_nonneg hC_MN.le hD_nn)).trans ?_
  calc C_MN * (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)) *
        ((∑ L ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) L| / (L : ℝ)) *
          (∑ N₀ ∈ Finset.Icc 1 N_len, |freeCoeff k N₀| / (N₀ : ℝ)) *
          (64 * T ^ (11 / 16 : ℝ) * (Real.log T) ^ 3))
      ≤ C_MN * (Real.exp (|k - 1| * k * C_rs) * (Real.log T) ^ (|k - 1| * k)) *
          ((Real.exp (|k - 1| * C_rs) * (Real.log T) ^ |k - 1|) *
            (Real.exp (k * C_rs) * (Real.log T) ^ k) *
            (64 * T ^ (11 / 16 : ℝ) * (Real.log T) ^ 3)) := by gcongr
    _ = C_tot * (Real.log T) ^ (|k - 1| * k + |k - 1| + k + 3) * T ^ (11 / 16 : ℝ) := by
        calc _ = (64 * C_MN * (Real.exp (|k - 1| * k * C_rs) * Real.exp (|k - 1| * C_rs) *
                Real.exp (k * C_rs))) *
              ((Real.log T) ^ (|k - 1| * k) *
                ((Real.log T) ^ |k - 1| * (Real.log T) ^ k * (Real.log T) ^ 3)) *
              T ^ (11 / 16 : ℝ) := by ring
          _ = C_tot * (Real.log T) ^ (|k - 1| * k + |k - 1| + k + 3) * T ^ (11 / 16 : ℝ) := by
              rw [hlog_pow_eq]; dsimp only [C_tot]
              rw [show (|k - 1| * k + |k - 1| + k) * C_rs =
                |k - 1| * k * C_rs + |k - 1| * C_rs + k * C_rs by ring,
                Real.exp_add, Real.exp_add]
    _ ≤ ((1 / 24) * c_main * T ^ (1 / 4 : ℝ)) * T ^ (1 / 16 : ℝ) * T ^ (11 / 16 : ℝ) := by gcongr
    _ = (1 / 24) * c_main * T := by
        have hT_pow : T ^ (1 / 4 : ℝ) * T ^ (1 / 16 : ℝ) * T ^ (11 / 16 : ℝ) = T := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos,
            show (1 / 4 : ℝ) + 1 / 16 + 11 / 16 = 1 by norm_num, Real.rpow_one]
        calc ((1 / 24) * c_main * T ^ (1 / 4 : ℝ)) * T ^ (1 / 16 : ℝ) * T ^ (11 / 16 : ℝ)
            = (1 / 24) * c_main * (T ^ (1 / 4 : ℝ) * T ^ (1 / 16 : ℝ) * T ^ (11 / 16 : ℝ)) := by
              ring
          _ = (1 / 24) * c_main * T := by rw [hT_pow]
    _ ≤ (1 / 24) * c_main * T * (Real.log T) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hlog2_ge1

/-! ## Section 2: Small-Conductor Remainder (`2 ≤ q ≤ (log T)^B`) -/

private lemma ne_one_of_isPrimitive {q : ℕ} (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  have : NeZero q := ⟨by omega⟩
  intro h1
  rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hχ
  omega

private lemma exp_neg_sqrt_crush {C_pre c_half c_main T : ℝ} (K : ℕ)
    (hC_pre : 0 < C_pre) (hc_half : 0 < c_half) (hc_main : 0 < c_main)
    (hlogT20 : 20 ≤ Real.log T)
    (hlogT_thr : 24 * C_pre * (((2 * K + 2).factorial : ℝ) / c_half ^ (2 * K + 2)) / c_main ≤
      Real.log T) :
    C_pre * (Real.log T) ^ K * Real.exp (-c_half * Real.sqrt (Real.log T)) ≤
      (1 / 24) * c_main * (Real.log T) ^ 2 := by
  set u := Real.sqrt (Real.log T); set m := 2 * K + 2
  let C_fac : ℝ := (m.factorial : ℝ) / c_half ^ m
  have hu2 : u ^ 2 = Real.log T := Real.sq_sqrt (by linarith)
  have htay := Real.pow_div_factorial_le_exp (c_half * u) (by positivity) m
  have hpow_le : (Real.log T) ^ K * Real.exp (-c_half * u) ≤ C_fac / Real.log T := by
    have hu_eq : (Real.log T) ^ K * Real.log T = u ^ m := by
      rw [← hu2]; dsimp only [m]; ring
    have he1 : u ^ m ≤ C_fac * Real.exp (c_half * u) := by
      rw [mul_pow] at htay
      have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp htay
      dsimp only [C_fac]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [mul_comm (u ^ m), mul_comm (m.factorial : ℝ)]
      exact h1
    have h2 : (Real.log T) ^ K * Real.log T ≤ C_fac * Real.exp (c_half * u) := by
      rw [hu_eq]; exact he1
    rw [le_div_iff₀ (by linarith : 0 < Real.log T), neg_mul, Real.exp_neg]
    calc (Real.log T) ^ K * (Real.exp (c_half * u))⁻¹ * Real.log T
        = ((Real.log T) ^ K * Real.log T) * (Real.exp (c_half * u))⁻¹ := by ring
      _ ≤ (C_fac * Real.exp (c_half * u)) * (Real.exp (c_half * u))⁻¹ := by gcongr
      _ = C_fac := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hC_le : C_pre * (C_fac / Real.log T) ≤ (1 / 24) * c_main := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < Real.log T), mul_assoc]
    have hthr : 24 * (C_pre * C_fac) ≤ c_main * Real.log T := by
      have h1 := (div_le_iff₀ hc_main).mp hlogT_thr
      calc 24 * (C_pre * C_fac)
          = 24 * C_pre * (((2 * K + 2).factorial : ℝ) / c_half ^ (2 * K + 2)) := by
            dsimp only [C_fac, m]; ring
        _ ≤ Real.log T * c_main := h1
        _ = c_main * Real.log T := mul_comm _ _
    linarith
  have hlog2_ge1 : 1 ≤ (Real.log T) ^ 2 := by nlinarith [hlogT20]
  calc C_pre * (Real.log T) ^ K * Real.exp (-c_half * u)
      = C_pre * ((Real.log T) ^ K * Real.exp (-c_half * u)) := by ring
    _ ≤ C_pre * (C_fac / Real.log T) := by gcongr
    _ ≤ (1 / 24) * c_main := hC_le
    _ ≤ (1 / 24) * c_main * (Real.log T) ^ 2 := le_mul_of_one_le_right (by positivity) hlog2_ge1

private noncomputable def smallQInner (B L N₀ b : ℕ) (T : ℝ) : ℝ :=
  Real.log (b : ℝ) *
    ∑ q ∈ ((L / Nat.gcd b L).divisors.filter (fun q ↦ 2 ≤ q ∧ q ≤ ⌊(Real.log T) ^ B⌋₊)),
      (Real.sqrt (q : ℝ) / (((L / Nat.gcd b L).totient : ℝ))) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ‖Chebyshev.psiTwist χ (XRatio L N₀ T / (b : ℝ)) -
            Chebyshev.psiTwist χ (⌊Real.sqrt (XRatio L N₀ T)⌋₊ : ℝ)‖

private lemma smallQ_inner_pt_le {k C_sw c_sw T : ℝ} {B N_len L N₀ b : ℕ}
    (hC_sw : 0 < C_sw) (hc_sw : 0 < c_sw) (hT : Real.exp 20 ≤ T)
    (hlogT_4B : (4 : ℝ) ^ (B + 1 : ℕ) ≤ Real.log T)
    (hsw : ∀ (x : ℝ), 3 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ ((B : ℝ) + 1) →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖Chebyshev.psiTwist χ x‖ ≤ C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (hN_rpow : (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ)) (hL2 : 2 ≤ L) (hLN : L ≤ N_len)
    (hN0_1 : 1 ≤ N₀) (hN0_N : N₀ ≤ N_len)
    (hb : b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊) :
    (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| * smallQInner B L N₀ b T ≤
      (|freeCoeff (k - 1) (Nat.gcd b L)| / ((Nat.gcd b L : ℕ) : ℝ)) *
        ((2 : ℝ) ^ (L / Nat.gcd b L).primeFactors.card *
          |freeCoeff (k - 1) (L / Nat.gcd b L)| / ((L / Nat.gcd b L : ℕ) : ℝ)) *
        (|freeCoeff k N₀| / (N₀ : ℝ)) * ((b / Nat.gcd b L : ℕ) : ℝ)⁻¹ *
        (2 * C_sw * T * (Real.log T) ^ (3 * B + 1) *
          Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT
  have hT1 : 1 ≤ T := by linarith [Real.exp_pos 20, Real.add_one_le_exp (20 : ℝ)]
  have hlogT_ge20 : 20 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hT
  set X := XRatio L N₀ T
  obtain ⟨_, hX78, _, hX2, _, _⟩ := X_bounds hT hN_rpow hL2 hLN hN0_1 hN0_N
  have hX_pos : 0 < X := (Real.rpow_pos_of_pos hT_pos _).trans_le hX78
  obtain ⟨hb1, hbS⟩ := Finset.mem_Icc.mp hb
  have hsqrt_T : T ^ (1 / 4 : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) := by
    have hsq716 : T ^ (7 / 16 : ℝ) ≤ Real.sqrt X :=
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num :
        T ^ (7 / 16 : ℝ) = Real.sqrt (T ^ (7 / 8 : ℝ))).trans_le (Real.sqrt_le_sqrt hX78)
    have h316 : (2 : ℝ) ≤ T ^ (3 / 16 : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp (15 / 4 : ℝ) := by linarith [Real.add_one_le_exp (15 / 4 : ℝ)]
      calc (2 : ℝ) ≤ Real.exp (15 / 4 : ℝ) := h2e
        _ = (Real.exp 20) ^ (3 / 16 : ℝ) := by rw [← Real.exp_mul]; norm_num
        _ ≤ T ^ (3 / 16 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 20).le hT (by norm_num)
    have h1 : 2 * T ^ (1 / 4 : ℝ) ≤ T ^ (7 / 16 : ℝ) := by
      calc 2 * T ^ (1 / 4 : ℝ) ≤ T ^ (3 / 16 : ℝ) * T ^ (1 / 4 : ℝ) := by gcongr
        _ = T ^ (7 / 16 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hfl := Nat.lt_floor_add_one (Real.sqrt X)
    have hT14_ge1 : (1 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
    linarith
  have hT14_3 : (3 : ℝ) ≤ T ^ (1 / 4 : ℝ) := calc
    (3 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
    _ = (Real.exp 20) ^ (1 / 4 : ℝ) := by rw [← Real.exp_mul]; norm_num
    _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 20).le hT (by norm_num)
  have hS_le_Xb : (⌊Real.sqrt X⌋₊ : ℝ) ≤ X / (b : ℝ) := by
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have h1 : (⌊Real.sqrt X⌋₊ : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
    have hb_sq : (b : ℝ) ≤ Real.sqrt X := (Nat.cast_le.mpr hbS).trans h1
    exact h1.trans ((le_div_iff₀ hb_pos).mpr <| by
      nlinarith [Real.mul_self_sqrt hX_pos.le, Real.sqrt_nonneg X])
  set Q₀_cut := ⌊(Real.log T) ^ B⌋₊
  have hQ_cut : (Q₀_cut : ℝ) ≤ (Real.log T) ^ B := Nat.floor_le (by positivity)
  have hy_bd : ∀ {y : ℝ}, T ^ (1 / 4 : ℝ) ≤ y → y ≤ X / (b : ℝ) →
      ∀ {q : ℕ}, 2 ≤ q → q ≤ Q₀_cut → ∀ {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
        ‖Chebyshev.psiTwist χ y‖ ≤
          C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T)) := by
    intro y hy_lo hy_hi q hq2 hq_cut χ hχ_prim
    have : NeZero q := ⟨by omega⟩
    have hlogy_lo : (1 / 4 : ℝ) * Real.log T ≤ Real.log y := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hT_pos _) hy_lo
      rw [Real.log_rpow hT_pos] at h1; linarith
    have hq_logy : (q : ℝ) ≤ (Real.log y) ^ ((B : ℝ) + 1) := by
      have h4 : (1 : ℝ) ≤ (1 / 4 : ℝ) * Real.log T / (4 : ℝ) ^ B := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have : (4 : ℝ) ^ (B + 1 : ℕ) = 4 * (4 : ℝ) ^ B := by rw [pow_succ']
        linarith [hlogT_4B]
      have hpow_B : (Real.log T) ^ B ≤ ((1 / 4 : ℝ) * Real.log T) ^ ((B : ℝ) + 1) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one,
          Real.mul_rpow (by norm_num) (by linarith), one_div, Real.inv_rpow (by norm_num),
          Real.rpow_natCast, Real.rpow_natCast]
        calc (Real.log T) ^ B = 1 * (Real.log T) ^ B := (one_mul _).symm
          _ ≤ ((1 / 4 : ℝ) * Real.log T / (4 : ℝ) ^ B) * (Real.log T) ^ B := by gcongr
          _ = _ := by ring
      exact ((Nat.cast_le.mpr hq_cut).trans hQ_cut).trans (hpow_B.trans
        (Real.rpow_le_rpow (by linarith) hlogy_lo (by positivity)))
    have hsw_q := hsw y (hT14_3.trans hy_lo) q hq_logy χ (ne_one_of_isPrimitive hq2 hχ_prim)
    have hsqrt_lo : (1 / 2 : ℝ) * Real.sqrt (Real.log T) ≤ Real.sqrt (Real.log y) := by
      rw [show (1 / 2 : ℝ) * Real.sqrt (Real.log T) = Real.sqrt ((1 / 4 : ℝ) * Real.log T) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt hlogy_lo
    have hexp_le : Real.exp (-c_sw * Real.sqrt (Real.log y)) ≤
        Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T)) := Real.exp_le_exp.mpr (by nlinarith)
    exact hsw_q.trans (mul_le_mul (mul_le_mul_of_nonneg_left hy_hi hC_sw.le) hexp_le
      (Real.exp_pos _).le (by positivity))
  set g := Nat.gcd b L; set L' := L / g; set b' := b / g
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left L hb1
  have hL'_1 : 1 ≤ L' :=
    Nat.div_pos (Nat.le_of_dvd (by omega : 0 < L) (Nat.gcd_dvd_right b L)) hg1
  have hb'_1 : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b L)) hg1
  have hL_eq : L = g * L' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b L)).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b L)).symm
  have hq_sum_le : ∑ q ∈ L'.divisors.filter (fun q ↦ 2 ≤ q ∧ q ≤ Q₀_cut),
        (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive,
            ‖Chebyshev.psiTwist χ (X / (b : ℝ)) -
              Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖ ≤
      (Real.log T) ^ (3 * B) / (L'.totient : ℝ) *
        (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
    have hterm : ∀ q ∈ L'.divisors.filter (fun q ↦ 2 ≤ q ∧ q ≤ Q₀_cut),
        (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive,
            ‖Chebyshev.psiTwist χ (X / (b : ℝ)) -
              Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖ ≤
          ((Real.log T) ^ (2 * B) / (L'.totient : ℝ)) *
            (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
      intro q hq
      have hq_p := (Finset.mem_filter.mp hq).2
      have : NeZero q := ⟨by omega⟩
      have hcard_q : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive).card : ℝ) ≤ (q : ℝ) := by
        have h1 := Chebyshev.inv_totient_mul_card_primitive_le_one (d := q) (by omega)
        have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
        rw [inv_mul_le_one₀ htot_pos] at h1
        exact h1.trans (Nat.cast_le.mpr (Nat.totient_le q))
      have hchi : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ‖Chebyshev.psiTwist χ (X / (b : ℝ)) -
            Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖ ≤
          (q : ℝ) * (2 * C_sw * (X / (b : ℝ)) *
            Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
        calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive,
            ‖Chebyshev.psiTwist χ (X / (b : ℝ)) -
              Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖
            ≤ ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                DirichletCharacter.IsPrimitive,
              (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
              refine Finset.sum_le_sum fun χ hχ ↦ ?_
              have hχ_p := (Finset.mem_filter.mp hχ).2
              exact ((norm_sub_le _ _).trans (add_le_add
                (hy_bd (hsqrt_T.trans hS_le_Xb) le_rfl hq_p.1 hq_p.2 hχ_p)
                (hy_bd hsqrt_T hS_le_Xb hq_p.1 hq_p.2 hχ_p))).trans_eq (by ring)
          _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                DirichletCharacter.IsPrimitive).card : ℝ) *
              (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard_q (by positivity)
      have hq_r : (q : ℝ) ≤ (Real.log T) ^ B := (Nat.cast_le.mpr hq_p.2).trans hQ_cut
      have hq_32 : Real.sqrt (q : ℝ) * (q : ℝ) ≤ (Real.log T) ^ (2 * B) := by
        have hsq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
          rw [Real.sqrt_le_left (Nat.cast_nonneg q)]
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
          nlinarith
        calc Real.sqrt (q : ℝ) * (q : ℝ) ≤ (q : ℝ) * (q : ℝ) := by gcongr
          _ ≤ (Real.log T) ^ B * (Real.log T) ^ B :=
              mul_le_mul hq_r hq_r (by positivity) (by positivity)
          _ = (Real.log T) ^ (2 * B) := by rw [← pow_add, show B + B = 2 * B by ring]
      calc (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) * _
          ≤ (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) * ((q : ℝ) *
              (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T)))) :=
            mul_le_mul_of_nonneg_left hchi (by positivity)
        _ = (Real.sqrt (q : ℝ) * (q : ℝ) / (L'.totient : ℝ)) *
              (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
            ring
        _ ≤ ((Real.log T) ^ (2 * B) / (L'.totient : ℝ)) *
              (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_32 (Nat.cast_nonneg _))
              (by positivity)
    have hcard_flt : ((L'.divisors.filter (fun q ↦ 2 ≤ q ∧ q ≤ Q₀_cut)).card : ℝ) ≤
        (Real.log T) ^ B := by
      have hsub : L'.divisors.filter (fun q ↦ 2 ≤ q ∧ q ≤ Q₀_cut) ⊆ Finset.Icc 1 Q₀_cut :=
        fun q hq ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hq).2.1; omega,
          (Finset.mem_filter.mp hq).2.2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans hQ_cut
    calc _ ≤ ∑ _q ∈ L'.divisors.filter (fun q ↦ 2 ≤ q ∧ q ≤ Q₀_cut),
          ((Real.log T) ^ (2 * B) / (L'.totient : ℝ)) *
            (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) :=
        Finset.sum_le_sum hterm
      _ = ((L'.divisors.filter (fun q ↦ 2 ≤ q ∧ q ≤ Q₀_cut)).card : ℝ) *
            ((Real.log T) ^ (2 * B) / (L'.totient : ℝ)) *
            (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Real.log T) ^ B * ((Real.log T) ^ (2 * B) / (L'.totient : ℝ)) * _ := by gcongr
      _ = (Real.log T) ^ (3 * B) / (L'.totient : ℝ) * _ := by
          rw [mul_div_assoc', ← pow_add, show B + 2 * B = 3 * B by ring]
  have hlogb_le : Real.log (b : ℝ) ≤ Real.log T := by
    have hb_le_T : (b : ℝ) ≤ T :=
      ((Nat.cast_le.mpr hbS).trans (Nat.floor_le (Real.sqrt_nonneg X))).trans
        ((Real.sqrt_le_sqrt hX2).trans_eq (Real.sqrt_sq hT_pos.le))
    exact Real.log_le_log (Nat.cast_pos.mpr hb1) hb_le_T
  have hfc_L : |freeCoeff (k - 1) L| ≤ |freeCoeff (k - 1) g| * |freeCoeff (k - 1) L'| := by
    nth_rw 1 [hL_eq]; exact abs_freeCoeff_mul_le (k - 1) (by omega) (by omega)
  have htot_L' : (L' : ℝ) / (L'.totient : ℝ) ≤ (2 : ℝ) ^ L'.primeFactors.card :=
    nat_div_totient_le_two_pow_omega hL'_1
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_natCast_nonneg b
  have hpre : (|freeCoeff (k - 1) L| / (L : ℝ)) * (X / (b : ℝ)) / (L'.totient : ℝ) ≤
      (|freeCoeff (k - 1) g| / (g : ℝ)) *
        ((2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) *
        (N₀ : ℝ)⁻¹ * (b' : ℝ)⁻¹ * T := by
    have hLc : (L : ℝ) = (g : ℝ) * (L' : ℝ) := by exact_mod_cast hL_eq
    have hbc : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq
    have heq1 : (|freeCoeff (k - 1) L| / (L : ℝ)) * (X / (b : ℝ)) / (L'.totient : ℝ) =
        (|freeCoeff (k - 1) L| * ((L' : ℝ) / (L'.totient : ℝ)) /
          ((g : ℝ) * (L' : ℝ))) * (N₀ : ℝ)⁻¹ * (b' : ℝ)⁻¹ * T / (2 * Real.pi) := by
      dsimp only [X]; rw [XRatio_def, hLc, hbc]; field_simp
    rw [heq1]
    refine (div_le_self (by positivity) h2pi_ge1).trans ?_
    calc (|freeCoeff (k - 1) L| * ((L' : ℝ) / (L'.totient : ℝ)) / ((g : ℝ) * (L' : ℝ))) *
          (N₀ : ℝ)⁻¹ * (b' : ℝ)⁻¹ * T
        ≤ ((|freeCoeff (k - 1) g| * |freeCoeff (k - 1) L'|) *
            (2 : ℝ) ^ L'.primeFactors.card / ((g : ℝ) * (L' : ℝ))) *
            (N₀ : ℝ)⁻¹ * (b' : ℝ)⁻¹ * T := by gcongr
      _ = _ := by field_simp
  dsimp only [smallQInner]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_sum_le hlogb_nn)
    (by positivity)).trans ?_
  calc (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| * (Real.log (b : ℝ) *
        ((Real.log T) ^ (3 * B) / (L'.totient : ℝ) *
          (2 * C_sw * (X / (b : ℝ)) * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T)))))
      = ((|freeCoeff (k - 1) L| / (L : ℝ)) * (X / (b : ℝ)) / (L'.totient : ℝ)) *
          |freeCoeff k N₀| * Real.log (b : ℝ) *
          (2 * C_sw * (Real.log T) ^ (3 * B) *
            Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by ring
    _ ≤ ((|freeCoeff (k - 1) g| / (g : ℝ)) *
          ((2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) *
          (N₀ : ℝ)⁻¹ * (b' : ℝ)⁻¹ * T) * |freeCoeff k N₀| * Real.log T *
          (2 * C_sw * (Real.log T) ^ (3 * B) *
            Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by gcongr
    _ = _ := by dsimp only [g, L', b']; rw [pow_succ]; ring

private lemma smallQ_relabel_sum_le {k T : ℝ} (hT : Real.exp 20 ≤ T) {N_len N₀ : ℕ}
    (hN_rpow : (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ)) (hN0_1 : 1 ≤ N₀) (hN0_N : N₀ ≤ N_len) :
    ∑ L ∈ Finset.Icc 2 N_len, ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊,
        (|freeCoeff (k - 1) (Nat.gcd b L)| / ((Nat.gcd b L : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (L / Nat.gcd b L).primeFactors.card *
            |freeCoeff (k - 1) (L / Nat.gcd b L)| / ((L / Nat.gcd b L : ℕ) : ℝ)) *
          (|freeCoeff k N₀| / (N₀ : ℝ)) * ((b / Nat.gcd b L : ℕ) : ℝ)⁻¹ ≤
      (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
        (∑ L' ∈ Finset.Icc 1 N_len,
          (2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) *
        (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) := by
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT
  let S := (Finset.Icc 2 N_len).sigma fun L ↦ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ := fun p ↦
    (Nat.gcd p.2 p.1, p.1 / Nat.gcd p.2 p.1, p.2 / Nat.gcd p.2 p.1)
  have hinj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨L₁, b₁⟩ _ ⟨L₂, b₂⟩ _ heq
    have hg1 : Nat.gcd b₁ L₁ ∣ L₁ := Nat.gcd_dvd_right b₁ L₁
    have hg2 : Nat.gcd b₂ L₂ ∣ L₂ := Nat.gcd_dvd_right b₂ L₂
    have hb1 : Nat.gcd b₁ L₁ ∣ b₁ := Nat.gcd_dvd_left b₁ L₁
    have hb2 : Nat.gcd b₂ L₂ ∣ b₂ := Nat.gcd_dvd_left b₂ L₂
    have hf : Nat.gcd b₁ L₁ = Nat.gcd b₂ L₂ := congrArg Prod.fst heq
    have hL' : L₁ / Nat.gcd b₁ L₁ = L₂ / Nat.gcd b₂ L₂ := congrArg (fun x ↦ x.2.1) heq
    have hb' : b₁ / Nat.gcd b₁ L₁ = b₂ / Nat.gcd b₂ L₂ := congrArg (fun x ↦ x.2.2) heq
    have hL_eq : L₁ = L₂ := by
      calc L₁ = Nat.gcd b₁ L₁ * (L₁ / Nat.gcd b₁ L₁) := (Nat.mul_div_cancel' hg1).symm
        _ = Nat.gcd b₂ L₂ * (L₂ / Nat.gcd b₂ L₂) := by rw [hL', hf]
        _ = L₂ := Nat.mul_div_cancel' hg2
    have hb_eq : b₁ = b₂ := by
      calc b₁ = Nat.gcd b₁ L₁ * (b₁ / Nat.gcd b₁ L₁) := (Nat.mul_div_cancel' hb1).symm
        _ = Nat.gcd b₂ L₂ * (b₂ / Nat.gcd b₂ L₂) := by rw [hb', hf]
        _ = b₂ := Nat.mul_div_cancel' hb2
    subst hL_eq; subst hb_eq; rfl
  have hsub : S.image φ ⊆
      Finset.Icc 1 N_len ×ˢ Finset.Icc 1 N_len ×ˢ Finset.Icc 1 ⌊T⌋₊ := by
    intro x hp
    obtain ⟨⟨L, b⟩, hLb, rfl⟩ := Finset.mem_image.mp hp
    simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hLb
    obtain ⟨⟨hL2, hLN⟩, ⟨hb1, hbS⟩⟩ := hLb
    have hg1 : 1 ≤ Nat.gcd b L := Nat.gcd_pos_of_pos_left L hb1
    have hg_L : Nat.gcd b L ≤ L := Nat.le_of_dvd (by omega : 0 < L) (Nat.gcd_dvd_right b L)
    have hb_le_T : b ≤ ⌊T⌋₊ := by
      obtain ⟨_, _, _, hX2, _, _⟩ := X_bounds hT hN_rpow hL2 hLN hN0_1 hN0_N
      exact hbS.trans (Nat.floor_mono ((Real.sqrt_le_sqrt hX2).trans_eq (Real.sqrt_sq hT_pos.le)))
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hg_L.trans hLN⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos hg_L hg1,
        (Nat.div_le_self L _).trans hLN⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b L)) hg1,
          (Nat.div_le_self b _).trans hb_le_T⟩⟩⟩
  let F : ℕ × ℕ × ℕ → ℝ := fun x ↦
    (|freeCoeff (k - 1) x.1| / (x.1 : ℝ)) *
      ((2 : ℝ) ^ x.2.1.primeFactors.card * |freeCoeff (k - 1) x.2.1| / (x.2.1 : ℝ)) *
      (|freeCoeff k N₀| / (N₀ : ℝ)) * (x.2.2 : ℝ)⁻¹
  have hsigma : (∑ L ∈ Finset.Icc 2 N_len, ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊,
        (|freeCoeff (k - 1) (Nat.gcd b L)| / ((Nat.gcd b L : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (L / Nat.gcd b L).primeFactors.card *
            |freeCoeff (k - 1) (L / Nat.gcd b L)| / ((L / Nat.gcd b L : ℕ) : ℝ)) *
          (|freeCoeff k N₀| / (N₀ : ℝ)) * ((b / Nat.gcd b L : ℕ) : ℝ)⁻¹) =
      ∑ p ∈ S, F (φ p) := by
    rw [Finset.sum_sigma']
  rw [hsigma]
  calc ∑ p ∈ S, F (φ p)
      = ∑ x ∈ S.image φ, F x := (Finset.sum_image fun _ h1 _ h2 h ↦ hinj h1 h2 h).symm
    _ ≤ ∑ x ∈ Finset.Icc 1 N_len ×ˢ Finset.Icc 1 N_len ×ˢ Finset.Icc 1 ⌊T⌋₊, F x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp only [F]; positivity
    _ = _ := by
        rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.sum_product]
        have hinner : (|freeCoeff (k - 1) g| / (g : ℝ)) *
              (∑ L' ∈ Finset.Icc 1 N_len,
                (2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) =
            ∑ L' ∈ Finset.Icc 1 N_len, (|freeCoeff (k - 1) g| / (g : ℝ)) *
              ((2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) :=
          Finset.mul_sum _ _ _
        rw [hinner, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun L' _ ↦ ?_
        rw [Finset.mul_sum]

private lemma smallQ_sum_le {k C_MN c_main C_rs : ℝ} (hk : 0 < k) (hC_MN : 0 < C_MN)
    (hc_main : 0 < c_main) (B : ℕ)
    (hrs : ∀ {T : ℝ}, Real.exp (Real.exp 1) ≤ T → ∀ {N : ℕ}, (N : ℝ) ≤ T →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤ Real.log (Real.log T) + C_rs) :
    ∃ T_sm ≥ Real.exp 20, ∀ {T : ℝ} {N_len : ℕ}, T_sm ≤ T → 1 ≤ N_len →
      (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ) →
      C_MN * (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)) *
        (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
          (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
            ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, smallQInner B L N₀ b T) ≤
        (1 / 24) * c_main * T * (Real.log T) ^ 2 := by
  obtain ⟨C_sw, c_sw, hC_sw, hc_sw, hsw⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound ((B : ℝ) + 1) (by positivity)
  let K_exp : ℕ := ⌈|k - 1| * k + 3 * |k - 1| + k + 3 * (B : ℝ) + 2⌉₊
  let m_fac : ℕ := 2 * K_exp + 2
  let C_pre : ℝ := 4 * C_MN * C_sw * Real.exp ((|k - 1| * k + 3 * |k - 1| + k) * C_rs)
  let C_fac : ℝ := (m_fac.factorial : ℝ) / (c_sw / 2) ^ m_fac
  let thr_log : ℝ := max (4 ^ (B + 1 : ℕ)) (24 * C_pre * C_fac / c_main)
  refine ⟨max (Real.exp 20) (Real.exp thr_log), le_max_left _ _,
    fun {T N_len} hT hN1 hN_rpow ↦ ?_⟩
  have hT_20 : Real.exp 20 ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT_20
  have hT1 : 1 ≤ T := by linarith [Real.exp_pos 20, Real.add_one_le_exp (20 : ℝ)]
  have hlogT_ge20 : 20 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hT_20
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlogT_thr : thr_log ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hN_le_T : (N_len : ℝ) ≤ T := hN_rpow.trans
    ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 16 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one T))
  obtain ⟨hD_bd, hg_bd, hL'_bd, hN0_bd⟩ := euler_sum_bounds hk hT_20 hN1 hN_le_T hrs
  have hinv_b : ∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹ ≤ 2 * Real.log T :=
    sum_Icc_inv_le_two_log (hT_20.trans' (Real.exp_le_exp.mpr (by norm_num)))
      (Nat.floor_le hT_pos.le)
  let R : ℝ := 2 * C_sw * T * (Real.log T) ^ (3 * B + 1) *
    Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))
  have hR0 : 0 ≤ R := by positivity
  have houter : (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
          ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, smallQInner B L N₀ b T) ≤
      (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
        (∑ L' ∈ Finset.Icc 1 N_len,
          (2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) *
        (∑ N₀ ∈ Finset.Icc 1 N_len, |freeCoeff k N₀| / (N₀ : ℝ)) *
        (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) * R := by
    calc _ ≤ ∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
          ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊,
            (|freeCoeff (k - 1) (Nat.gcd b L)| / ((Nat.gcd b L : ℕ) : ℝ)) *
              ((2 : ℝ) ^ (L / Nat.gcd b L).primeFactors.card *
                |freeCoeff (k - 1) (L / Nat.gcd b L)| / ((L / Nat.gcd b L : ℕ) : ℝ)) *
              (|freeCoeff k N₀| / (N₀ : ℝ)) * ((b / Nat.gcd b L : ℕ) : ℝ)⁻¹ * R := by
          refine Finset.sum_le_sum fun L hL ↦ Finset.sum_le_sum fun N₀ hN₀ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb ↦ ?_
          have hL_I := Finset.mem_Icc.mp hL
          have hN0_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hN₀).1
          exact smallQ_inner_pt_le hC_sw hc_sw hT_20 ((le_max_left _ _).trans hlogT_thr) hsw
            hN_rpow hL_I.1 hL_I.2 hN0_I.1 hN0_I.2 hb
      _ ≤ ∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ Finset.Icc 1 N_len,
          ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊,
            (|freeCoeff (k - 1) (Nat.gcd b L)| / ((Nat.gcd b L : ℕ) : ℝ)) *
              ((2 : ℝ) ^ (L / Nat.gcd b L).primeFactors.card *
                |freeCoeff (k - 1) (L / Nat.gcd b L)| / ((L / Nat.gcd b L : ℕ) : ℝ)) *
              (|freeCoeff k N₀| / (N₀ : ℝ)) * ((b / Nat.gcd b L : ℕ) : ℝ)⁻¹ * R :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = ∑ N₀ ∈ Finset.Icc 1 N_len,
          (∑ L ∈ Finset.Icc 2 N_len, ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊,
            (|freeCoeff (k - 1) (Nat.gcd b L)| / ((Nat.gcd b L : ℕ) : ℝ)) *
              ((2 : ℝ) ^ (L / Nat.gcd b L).primeFactors.card *
                |freeCoeff (k - 1) (L / Nat.gcd b L)| / ((L / Nat.gcd b L : ℕ) : ℝ)) *
              (|freeCoeff k N₀| / (N₀ : ℝ)) * ((b / Nat.gcd b L : ℕ) : ℝ)⁻¹) * R := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun N₀ _ ↦ ?_
          simp_rw [← Finset.sum_mul]
      _ ≤ ∑ N₀ ∈ Finset.Icc 1 N_len,
          ((∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
            (∑ L' ∈ Finset.Icc 1 N_len,
              (2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) *
            (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹)) * R :=
          Finset.sum_le_sum fun N₀ hN₀ ↦ mul_le_mul_of_nonneg_right
            (smallQ_relabel_sum_le hT_20 hN_rpow (Finset.mem_Icc.mp hN₀).1
              (Finset.mem_Icc.mp hN₀).2) hR0
      _ = _ := by
          rw [← Finset.sum_mul]; congr 1
          have hm : (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
                (∑ L' ∈ Finset.Icc 1 N_len,
                  (2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) *
                (∑ N₀ ∈ Finset.Icc 1 N_len, |freeCoeff k N₀| / (N₀ : ℝ)) =
              ∑ N₀ ∈ Finset.Icc 1 N_len,
                (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
                  (∑ L' ∈ Finset.Icc 1 N_len,
                    (2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) *
                  (|freeCoeff k N₀| / (N₀ : ℝ)) := Finset.mul_sum _ _ _
          rw [hm]; exact (Finset.sum_mul _ _ _).symm
  have hlog_pow_eq : (Real.log T) ^ (|k - 1| * k) *
      ((Real.log T) ^ |k - 1| * (Real.log T) ^ (2 * |k - 1|) * (Real.log T) ^ k *
        Real.log T * (Real.log T) ^ (3 * B + 1)) =
      (Real.log T) ^ (|k - 1| * k + 3 * |k - 1| + k + 3 * (B : ℝ) + 2) := by
    have h1 : (Real.log T) ^ (|k - 1| * k) *
        ((Real.log T) ^ |k - 1| * (Real.log T) ^ (2 * |k - 1|) * (Real.log T) ^ k *
          (Real.log T) ^ (1 : ℝ) * (Real.log T) ^ ((3 * B + 1 : ℕ) : ℝ)) =
        (Real.log T) ^ (|k - 1| * k + 3 * |k - 1| + k + 3 * (B : ℝ) + 2) := by
      simp only [← Real.rpow_add hlogT_pos]; congr 1; push_cast; ring
    rw [Real.rpow_one, Real.rpow_natCast] at h1; exact h1
  have hK_le : (Real.log T) ^ (|k - 1| * k + 3 * |k - 1| + k + 3 * (B : ℝ) + 2) ≤
      (Real.log T) ^ K_exp := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  have hcrush := exp_neg_sqrt_crush (C_pre := C_pre) (c_half := c_sw / 2) K_exp
    (by positivity) (by positivity) hc_main hlogT_ge20 ((le_max_right _ _).trans hlogT_thr)
  have hD_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine (mul_le_mul_of_nonneg_left houter (mul_nonneg hC_MN.le hD_nn)).trans ?_
  calc C_MN * (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)) *
        ((∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
          (∑ L' ∈ Finset.Icc 1 N_len,
            (2 : ℝ) ^ L'.primeFactors.card * |freeCoeff (k - 1) L'| / (L' : ℝ)) *
          (∑ N₀ ∈ Finset.Icc 1 N_len, |freeCoeff k N₀| / (N₀ : ℝ)) *
          (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) * R)
      ≤ C_MN * (Real.exp (|k - 1| * k * C_rs) * (Real.log T) ^ (|k - 1| * k)) *
          ((Real.exp (|k - 1| * C_rs) * (Real.log T) ^ |k - 1|) *
            (Real.exp (2 * |k - 1| * C_rs) * (Real.log T) ^ (2 * |k - 1|)) *
            (Real.exp (k * C_rs) * (Real.log T) ^ k) *
            (2 * Real.log T) * R) := by gcongr
    _ = C_pre * T * (Real.log T) ^ (|k - 1| * k + 3 * |k - 1| + k + 3 * (B : ℝ) + 2) *
          Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T)) := by
        calc _ = (4 * C_MN * C_sw * (Real.exp (|k - 1| * k * C_rs) * Real.exp (|k - 1| * C_rs) *
                Real.exp (2 * |k - 1| * C_rs) * Real.exp (k * C_rs))) * T *
              ((Real.log T) ^ (|k - 1| * k) *
                ((Real.log T) ^ |k - 1| * (Real.log T) ^ (2 * |k - 1|) * (Real.log T) ^ k *
                  Real.log T * (Real.log T) ^ (3 * B + 1))) *
              Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T)) := by dsimp only [R]; ring
          _ = C_pre * T * (Real.log T) ^ (|k - 1| * k + 3 * |k - 1| + k + 3 * (B : ℝ) + 2) *
                Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T)) := by
              rw [hlog_pow_eq]; dsimp only [C_pre]
              rw [show (|k - 1| * k + 3 * |k - 1| + k) * C_rs =
                |k - 1| * k * C_rs + |k - 1| * C_rs + 2 * |k - 1| * C_rs + k * C_rs by ring,
                Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ C_pre * T * (Real.log T) ^ K_exp * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T)) := by
        gcongr
    _ = T * (C_pre * (Real.log T) ^ K_exp * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log T))) := by
        ring
    _ ≤ T * ((1 / 24) * c_main * (Real.log T) ^ 2) := by gcongr
    _ = (1 / 24) * c_main * T * (Real.log T) ^ 2 := by ring

/-! ## Section 3: Master Bound for `nonPrincipalErrSum` -/

/-- Master analytic bound `C_MN * nonPrincipalErrSum M k T N_len ≤ (1 / 8) * c_main * T * (log T)^2`
for Proposition 3.4 (`prop_four`), combining polynomial-saving terms, Siegel–Walfisz
(`2 ≤ q ≤ (log T)^B`), and Vaughan + large sieve (`(log T)^B < q ≤ N_len`). -/
theorem nonPrincipalErr_le {k C_MN c_main : ℝ} (hk : 0 < k) (hC_MN : 0 < C_MN)
    (hc_main : 0 < c_main) :
    ∃ T_np ≥ Real.exp 100, ∀ (M N_len : ℕ) {T : ℝ}, T_np ≤ T → 1 ≤ N_len →
      (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ) →
      C_MN * nonPrincipalErrSum M k T N_len ≤ (1 / 8) * c_main * T * (Real.log T) ^ 2 := by
  obtain ⟨C_rs, _, hrs⟩ := exists_prime_one_div_le
  let B : ℕ := 4 * (⌈|k - 1| * k + 3 * |k - 1| + k⌉₊ + 8)
  have hB : |k - 1| * k + 3 * |k - 1| + k + 8 ≤ (B : ℝ) / 4 := by
    have h1 := Nat.le_ceil (|k - 1| * k + 3 * |k - 1| + k)
    dsimp only [B]; push_cast; linarith
  obtain ⟨T_poly, _, hpoly⟩ := poly_term_nonPrinc_le hk hC_MN hc_main hrs
  obtain ⟨T_sm, _, hsm⟩ := smallQ_sum_le hk hC_MN hc_main B hrs
  obtain ⟨T_lg, hT_lg, hlg⟩ := largeQ_sum_le hk hC_MN hc_main B hB hrs
  refine ⟨max T_lg (max T_poly T_sm), hT_lg.trans (le_max_left _ _),
    fun M N_len {T} hT hN1 hN_rpow ↦ ?_⟩
  have hT_lg_le : T_lg ≤ T := (le_max_left _ _).trans hT
  have hT_poly_le : T_poly ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT_sm_le : T_sm ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT_100 : Real.exp 100 ≤ T := hT_lg.trans hT_lg_le
  have hT_20 : Real.exp 20 ≤ T := (Real.exp_le_exp.mpr (by norm_num)).trans hT_100
  have hT1 : 1 < T := by linarith [Real.exp_pos 20, Real.add_one_le_exp (20 : ℝ), hT_20]
  have hinner_pt : ∀ L ∈ Finset.Icc 2 N_len, ∀ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
      ‖nonPrincipalInnerSum L N₀ (XRatio L N₀ T)‖ ≤
        (2 * (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
          2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) *
            (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
          4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 *
            Real.sqrt (XRatio L N₀ T)) +
        ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, smallQInner B L N₀ b T +
        ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T := by
    intro L hL N₀ hN₀
    obtain ⟨hL2, hLN⟩ := Finset.mem_Icc.mp hL
    obtain ⟨hN0I, hcop⟩ := Finset.mem_filter.mp hN₀
    obtain ⟨hN0_1, hN0_N⟩ := Finset.mem_Icc.mp hN0I
    obtain ⟨hX4, _, _, _, _, _⟩ := X_bounds hT_20 hN_rpow hL2 hLN hN0_1 hN0_N
    have hnorm := nonPrincipalInnerSum_norm_le hL2 hN0_1 hcop hX4
    have hsplit_q : (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, Real.log (b : ℝ) *
          ∑ q ∈ (L / Nat.gcd b L).divisors.filter (2 ≤ ·),
            (Real.sqrt (q : ℝ) / ((L / Nat.gcd b L).totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  DirichletCharacter.IsPrimitive,
                ‖Chebyshev.psiTwist χ (XRatio L N₀ T / (b : ℝ)) -
                  Chebyshev.psiTwist χ (⌊Real.sqrt (XRatio L N₀ T)⌋₊ : ℝ)‖) =
        (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, smallQInner B L N₀ b T) +
        (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [smallQInner]; rw [largeQInner_def, ← mul_add]; congr 1
      have hpart := Finset.sum_filter_add_sum_filter_not
        ((L / Nat.gcd b L).divisors.filter (2 ≤ ·))
        (fun q ↦ q ≤ ⌊(Real.log T) ^ B⌋₊)
        (fun q ↦ (Real.sqrt (q : ℝ) / ((L / Nat.gcd b L).totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive,
            ‖Chebyshev.psiTwist χ (XRatio L N₀ T / (b : ℝ)) -
              Chebyshev.psiTwist χ (⌊Real.sqrt (XRatio L N₀ T)⌋₊ : ℝ)‖)
      rw [← hpart]; congr 1
      · rw [Finset.filter_filter]
      · rw [Finset.filter_filter]
        refine Finset.sum_congr (by ext q; simp only [Finset.mem_filter, not_le]) fun _ _ ↦ rfl
    linarith [hnorm, hsplit_q]
  have houter := nonPrincipalErrSum_le_outer M hT1 hk N_len
  have hD_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_split : (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
          ‖nonPrincipalInnerSum L N₀ (XRatio L N₀ T)‖) ≤
      (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
          (2 * (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
            2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) *
              (Real.log (XRatio L N₀ T)) ^ 2 * Real.sqrt (XRatio L N₀ T) +
            4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log (XRatio L N₀ T)) ^ 2 *
              Real.sqrt (XRatio L N₀ T))) +
      (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
          ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, smallQInner B L N₀ b T) +
      (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
          ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T) := by
    refine (Finset.sum_le_sum fun L hL ↦ Finset.sum_le_sum fun N₀ hN₀ ↦
      mul_le_mul_of_nonneg_left (hinner_pt L hL N₀ hN₀) (by positivity)).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hmain : C_MN * nonPrincipalErrSum M k T N_len ≤
      (1 / 24) * c_main * T * (Real.log T) ^ 2 +
      (1 / 24) * c_main * T * (Real.log T) ^ 2 +
      (1 / 24) * c_main * T * (Real.log T) ^ 2 := by
    have houter' := mul_le_mul_of_nonneg_left houter hC_MN.le
    simp only [← XRatio_def] at houter'
    rw [← mul_assoc C_MN] at houter'
    have h1 := houter'.trans
      (mul_le_mul_of_nonneg_left hsum_split (mul_nonneg hC_MN.le hD_nn))
    rw [mul_add, mul_add] at h1
    linarith [h1, hpoly hT_poly_le hN1 hN_rpow, hsm hT_sm_le hN1 hN_rpow,
      hlg hT_lg_le hN1 hN_rpow]
  exact hmain.trans_eq (by ring)

end Papers.arxiv_2106_03057
