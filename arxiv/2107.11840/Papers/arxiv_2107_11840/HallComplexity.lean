module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiong Chen, Ana I. Gómez, Domingo
   Gómez-Pérez, Andrew Tirkel, "Correlation, Linear Complexity, Maximum order Complexity on
   Families of binary Sequences", arXiv:2107.11840 (v1), https://arxiv.org/abs/2107.11840.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_11840.Basic
public import Papers.arxiv_2107_11840.HallSextic

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Papers.arxiv_2107_11840.ComplexityCorrelation

/-!
# Linear, Maximum-Order, and $K$-Error Complexity Bounds for Hall's Sextic Sequence

This module derives the linear complexity, $K$-error linear complexity, and maximum-order
complexity lower bounds for Hall's sextic residue sequence `hallSexticSeq T g` from the
Aly--Winterhof aperiodic correlation bound in `HallSextic.lean` and the general results in
`ComplexityCorrelation.lean` (`arXiv:2107.11840v1`, Section 3).

## Main declarations

* `Papers.arxiv_2107_11840.exists_const_nthLinearComplexity_hallSexticSeq_ge`: asymptotic
  $(\log N)^2$ lower bound on `nthLinearComplexity (hallSexticSeq T g) N` in the regime
  $2 T^{1/2 + \varepsilon} (\log T)^2 < N \le T$ (Corollary 6).
* `Papers.arxiv_2107_11840.exists_prime_hallSexticSeq_rpow_lt`: non-vacuity of the regime
  $2 T^{1/2 + \varepsilon} (\log T)^2 < N \le T$ across infinitely many primes $T \equiv 1 \pmod 6$
  via `Nat.forall_exists_prime_gt_and_modEq` for every $0 < \varepsilon < 1/2$.
* `Papers.arxiv_2107_11840.nthMaxOrderComplexity_hallSexticSeq_gt_logb`,
  `Papers.arxiv_2107_11840.nthMaxOrderComplexity_hallSexticSeq_gt_log`,
  `Papers.arxiv_2107_11840.exists_const_nthMaxOrderComplexity_hallSexticSeq_gt`: maximum-order
  complexity lower bounds $\log_2 N - 2$ and $\log N - 2$ for `hallSexticSeq T g`.
* `Papers.arxiv_2107_11840.exists_const_kErrorLinearComplexity_hallSexticSeq_ge`,
  `Papers.arxiv_2107_11840.exists_prime_kErrorLinearComplexity_hallSexticSeq`: repaired $K$-error
  linear complexity $(\log N)^2$ lower bound allowing up to $N / (2 \log N)$ bit switches on
  `Finset.range N` in the regime $2 T^{1/2 + \varepsilon} (\log T)^2 < N \le T$, with concrete
  nonzero-switch non-vacuity.

## Source correspondence

* `main.tex` (`arXiv:2107.11840v1`, Section 3):
  - Corollary 6 (lines 440--447):
    `exists_const_nthLinearComplexity_hallSexticSeq_ge`, `exists_prime_hallSexticSeq_rpow_lt`.
  - Maximum-order complexity remark (lines 545--547):
    `nthMaxOrderComplexity_hallSexticSeq_gt_logb`, `nthMaxOrderComplexity_hallSexticSeq_gt_log`,
    `exists_const_nthMaxOrderComplexity_hallSexticSeq_gt`.
  - Corollary 9 (lines 539--541):
    `exists_const_kErrorLinearComplexity_hallSexticSeq_ge`,
    `exists_prime_kErrorLinearComplexity_hallSexticSeq`.

## Formalization notes

* In `arXiv:2107.11840v1`, Corollary 6 omits the single-period upper bound $N \le T$ (without
  which periodicity bounds $L(\mathcal{H}, N) \le T$ while $(\log N)^2 \to \infty$; non-vacuous
  for $0 < \varepsilon < 1/2$).
* In `arXiv:2107.11840v1`, Corollary 9 omits the asymptotic threshold on $T$ and lower bound
  $N > 2 T^{1/2 + \varepsilon} (\log T)^2$, states $> (\log N)^2$ without an
  $\varepsilon$-dependent constant factor, and allows $N / 6$ bit switches instead of
  $O(N / \log N)$ switches compatible with correlation bounds up to order $K \asymp \log N$ under
  the $2 k M$ bit-flip stability bound (`aperiodicCorrelation_bit_flip_le`).
-/

public section

namespace Papers.arxiv_2107_11840

open Finset

/-! ### 1. Elementary Real-Analysis Helpers -/

section Helpers

private lemma one_div_add_one_lt_log_add_one_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hx hx1) ((div_lt_one hx1).mpr (lt_add_one x)).ne
  have hsub : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  rw [Real.log_div hx.ne' hx1.ne', hsub] at hlt
  linarith

private lemma three_halves_lt_log_seven : (3 / 2 : ℝ) < Real.log 7 := by
  have h34 := one_div_add_one_lt_log_add_one_sub_log (x := 3) (by norm_num)
  have hp := Real.log_lt_log (by positivity) (by norm_num : ((4 : ℝ) / 3) ^ 6 < 7)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hp
  norm_num at h34 hp
  linarith

private lemma fourteen_thirds_le_exp_two : (14 / 3 : ℝ) ≤ Real.exp 2 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h4 : (14 / 3 : ℝ) ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
  have hp : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  have hexp : (Real.exp (1 / 2 : ℝ)) ^ 4 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  exact h4.trans (hp.trans_eq hexp)

private lemma log_le_inv_mul_rpow {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have hle : Real.log (x ^ α) ≤ x ^ α :=
    (Real.log_le_iff_le_exp hy_pos).mpr (by linarith [Real.add_one_le_exp (x ^ α)])
  rw [Real.log_rpow hx_pos α] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hα.le)
  rwa [← mul_assoc, one_div_mul_cancel hα.ne', one_mul] at hmul

private lemma seven_le_of_mod_six_eq_one {T g : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) : 7 ≤ T := by
  by_contra hlt
  have hT1 : T = 1 := by omega
  subst hT1
  rw [Subsingleton.elim (g : ZMod 1) 1, orderOf_one] at hg
  omega

private lemma eps_lt_half_of_rpow_lt_le {ε : ℝ} {T N : ℕ} (hT7 : 7 ≤ T)
    (hN_gt : 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N) (hN_le : N ≤ T) :
    ε < 1 / 2 := by
  by_contra! hge
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT : (3 / 2 : ℝ) < Real.log T :=
    three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hT7))
  have hrpow : (T : ℝ) ≤ (T : ℝ) ^ (1 / 2 + ε : ℝ) := by
    have hle1 : (1 : ℝ) ≤ 1 / 2 + ε := by linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 hle1
  have h2log : (1 : ℝ) < 2 * (Real.log T) ^ 2 := by nlinarith
  have hTN : (T : ℝ) < N := by
    calc
      (T : ℝ) < (T : ℝ) * (2 * (Real.log T) ^ 2) := lt_mul_of_one_lt_right (by positivity) h2log
      _ ≤ (T : ℝ) ^ (1 / 2 + ε : ℝ) * (2 * (Real.log T) ^ 2) :=
          mul_le_mul_of_nonneg_right hrpow (by positivity)
      _ = 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 := by ring
      _ < N := hN_gt
  have hNT : (N : ℝ) ≤ T := by exact_mod_cast hN_le
  linarith

private lemma hall_threshold_core {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 7 ≤ T₀ ∧
      ∀ (T g : ℕ) [Fact T.Prime], T₀ ≤ T → T % 6 = 1 →
        orderOf (g : ZMod T) = T - 1 →
          ∀ N : ℕ, 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N → N ≤ T →
            ∀ S' : ℕ → Fin 2,
              (((Finset.range N).filter (fun n ↦ S' n ≠ hallSexticSeq T g n)).card : ℝ) ≤
                (N : ℝ) / (2 * Real.log N) →
                (ε / 16 : ℝ) * (Real.log N) ^ 2 ≤ nthLinearComplexity S' N := by
  let T₀ : ℕ :=
    max 7 (max (Nat.ceil (Real.exp (24 / ε)) + 1) (Nat.ceil ((72 / ε) ^ (6 / ε)) + 1))
  refine ⟨T₀, le_max_left _ _, fun T g _ hT₀ hT6 hg N hN_gt hN_le S' hflip ↦ ?_⟩
  have hT7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  have hε_half : ε < 1 / 2 := eps_lt_half_of_rpow_lt_le hT7 hN_gt hN_le
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hT_exp : Real.exp (24 / ε) < T := by
    have hceil : Nat.ceil (Real.exp (24 / ε)) + 1 ≤ T :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hT₀)
    have hreal : (Nat.ceil (Real.exp (24 / ε)) : ℝ) + 1 ≤ T := by exact_mod_cast hceil
    linarith [Nat.le_ceil (Real.exp (24 / ε))]
  have hlogT_ge : 24 / ε < Real.log T := by
    have hlt := Real.log_lt_log (Real.exp_pos (24 / ε)) hT_exp
    rwa [Real.log_exp] at hlt
  have h72_lt : (72 / ε) ^ (6 / ε) < T := by
    have hceil : Nat.ceil ((72 / ε) ^ (6 / ε)) + 1 ≤ T :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hT₀)
    have hreal : (Nat.ceil ((72 / ε) ^ (6 / ε)) : ℝ) + 1 ≤ T := by exact_mod_cast hceil
    linarith [Nat.le_ceil ((72 / ε) ^ (6 / ε))]
  have h72_le_rpow : 72 / ε ≤ (T : ℝ) ^ (ε / 6 : ℝ) := by
    have hdiv_pos : 0 < ε / 6 := by positivity
    have hr := Real.rpow_lt_rpow (by positivity) h72_lt hdiv_pos
    rw [← Real.rpow_mul (by positivity),
      show (6 / ε) * (ε / 6) = 1 by field_simp [hε.ne'], Real.rpow_one] at hr
    exact hr.le
  have hlogT_pos : (3 / 2 : ℝ) < Real.log T :=
    three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hT7))
  have hlogT_nn : (0 : ℝ) ≤ Real.log T := by linarith
  have hεlogT : 24 < ε * Real.log T := by
    have := mul_lt_mul_of_pos_left hlogT_ge hε
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  let t : ℕ := Nat.floor (ε * Real.log T / 8)
  let K : ℕ := 2 * t
  have hevenK : Even K := ⟨t, by ring⟩
  have ht_ge3 : 3 ≤ t := by
    have h3 : (3 : ℝ) ≤ ε * Real.log T / 8 := by linarith
    exact Nat.le_floor h3
  have hK4 : 4 ≤ K := by dsimp [K]; omega
  have hK2 : 2 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK_le : (K : ℝ) ≤ (ε / 4) * Real.log T := by
    have hf : (t : ℝ) ≤ ε * Real.log T / 8 := Nat.floor_le (by positivity)
    dsimp [K]
    push_cast
    linarith
  have hK_ge : (ε / 6) * Real.log T ≤ K := by
    have hf : ε * Real.log T / 8 - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
    dsimp [K]
    push_cast
    linarith
  have hK_le_eighth : (K : ℝ) ≤ (1 / 8) * Real.log T := by
    have hmul := mul_le_mul_of_nonneg_right (show ε / 4 ≤ 1 / 8 by linarith) hlogT_nn
    exact hK_le.trans hmul
  have hhalf_lt_N : (T : ℝ) ^ (1 / 2 : ℝ) < N := by
    have hTeps : (1 : ℝ) ≤ (T : ℝ) ^ ε := Real.one_le_rpow hT1 hε.le
    have h2log : (1 : ℝ) < 2 * (Real.log T) ^ 2 := by nlinarith
    have hrpow : (T : ℝ) ^ (1 / 2 : ℝ) ≤ (T : ℝ) ^ (1 / 2 + ε : ℝ) := by
      rw [Real.rpow_add hT_pos]
      exact le_mul_of_one_le_right (by positivity) hTeps
    calc
      (T : ℝ) ^ (1 / 2 : ℝ) ≤ (T : ℝ) ^ (1 / 2 + ε : ℝ) := hrpow
      _ < (T : ℝ) ^ (1 / 2 + ε : ℝ) * (2 * (Real.log T) ^ 2) :=
          lt_mul_of_one_lt_right (by positivity) h2log
      _ = 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 := by ring
      _ < N := hN_gt
  have hlogN_gt : (1 / 2 : ℝ) * Real.log T < Real.log N := by
    have hlt := Real.log_lt_log (by positivity) hhalf_lt_N
    rwa [Real.log_rpow hT_pos] at hlt
  have hlogN_pos : 0 < Real.log N := by linarith
  have hK_lt_quarter_logN : (K : ℝ) < (1 / 4) * Real.log N := by linarith
  have hKN : K ^ 2 < N := by
    have hlog_quarter := log_le_inv_mul_rpow hT1 (by norm_num : (0 : ℝ) < 1 / 4)
    have hK_rpow : (K : ℝ) ≤ (1 / 2) * (T : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hK_sq : (K : ℝ) ^ 2 ≤ (1 / 4) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (K : ℝ) ^ 2 ≤ ((1 / 2) * (T : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hK_pos.le hK_rpow 2
        _ = (1 / 4) * ((T : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
        _ = (1 / 4) * (T : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]
            norm_num
    have hreal : ((K ^ 2 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  have hexp_bound : 8 * (14 / 3 : ℝ) ^ K * (K : ℝ) * Real.log T ≤ (T : ℝ) ^ ε := by
    have hpow_exp : (14 / 3 : ℝ) ^ K ≤ (T : ℝ) ^ (ε / 2 : ℝ) := by
      have h1 : (14 / 3 : ℝ) ^ K ≤ (Real.exp 2) ^ K :=
        pow_le_pow_left₀ (by norm_num) fourteen_thirds_le_exp_two K
      have h2 : (Real.exp 2) ^ K = Real.exp (2 * (K : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_comm]
      have h3 : Real.exp (2 * (K : ℝ)) ≤ Real.exp ((ε / 2) * Real.log T) :=
        Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp ((ε / 2) * Real.log T) = (T : ℝ) ^ (ε / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]
        ring_nf
      exact h1.trans (h2 ▸ h3.trans_eq h4)
    have hlog_eps : Real.log T ≤ (6 / ε) * (T : ℝ) ^ (ε / 6 : ℝ) := by
      have h := log_le_inv_mul_rpow hT1 (by positivity : 0 < ε / 6)
      rwa [one_div_div] at h
    have hpoly : 8 * (K : ℝ) * Real.log T ≤ (T : ℝ) ^ (ε / 2 : ℝ) := by
      have hsq : (Real.log T) ^ 2 ≤ ((6 / ε) * (T : ℝ) ^ (ε / 6 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogT_nn hlog_eps 2
      have hsq_eq : ((6 / ε) * (T : ℝ) ^ (ε / 6 : ℝ)) ^ 2 =
          (36 / ε ^ 2) * (T : ℝ) ^ (ε / 3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ (ε / 6 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]
        push_cast
        ring_nf
      rw [hsq_eq] at hsq
      have hmul_eps : 2 * ε * (Real.log T) ^ 2 ≤ (72 / ε) * (T : ℝ) ^ (ε / 3 : ℝ) := by
        calc
          2 * ε * (Real.log T) ^ 2 ≤ 2 * ε * ((36 / ε ^ 2) * (T : ℝ) ^ (ε / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (72 / ε) * (T : ℝ) ^ (ε / 3 : ℝ) := by field_simp [hε.ne']; ring
      have h8K : 8 * (K : ℝ) * Real.log T ≤ 2 * ε * (Real.log T) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ 8 * Real.log T)
        linarith
      have h72_mul : (72 / ε) * (T : ℝ) ^ (ε / 3 : ℝ) ≤ (T : ℝ) ^ (ε / 2 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h72_le_rpow
          (Real.rpow_nonneg hT_pos.le (ε / 3 : ℝ))
        rwa [← Real.rpow_add hT_pos, show ε / 6 + ε / 3 = ε / 2 by ring] at hmul
      exact h8K.trans (hmul_eps.trans h72_mul)
    calc
      8 * (14 / 3 : ℝ) ^ K * (K : ℝ) * Real.log T
          = (14 / 3 : ℝ) ^ K * (8 * (K : ℝ) * Real.log T) := by ring
      _ ≤ (T : ℝ) ^ (ε / 2 : ℝ) * (T : ℝ) ^ (ε / 2 : ℝ) :=
          mul_le_mul hpow_exp hpoly (by positivity) (by positivity)
      _ = (T : ℝ) ^ ε := by rw [← Real.rpow_add hT_pos, add_halves]
  have hno_half : ∀ k : ℕ, 1 < k → k ≤ K → ¬ HasAperiodicHalfPeak S' k N := by
    intro k hk1 hkK
    rw [hasAperiodicHalfPeak_iff, not_le]
    have hflip_k : (aperiodicCorrelation S' k N : ℝ) ≤
        (aperiodicCorrelation (hallSexticSeq T g) k N : ℝ) +
          2 * (k : ℝ) * ((Finset.range N).filter (fun n ↦ S' n ≠ hallSexticSeq T g n)).card := by
      have hnat := aperiodicCorrelation_bit_flip_le (S := hallSexticSeq T g) (S' := S')
        (k := k) (N := N) le_rfl
      have hcast : ((aperiodicCorrelation S' k N : ℕ) : ℝ) ≤
          ((aperiodicCorrelation (hallSexticSeq T g) k N +
            2 * k * ((Finset.range N).filter (fun n ↦ S' n ≠ hallSexticSeq T g n)).card : ℕ) : ℝ) :=
        by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hcorr_k : (aperiodicCorrelation (hallSexticSeq T g) k N : ℝ) ≤
        2 * (14 / 3 : ℝ) ^ K * (K : ℝ) * Real.sqrt T * Real.log T := by
      have hbase := aperiodicCorrelation_hallSexticSeq_le hT6 hg (by omega : 1 ≤ k) hN_le
      have hpow_le : (14 / 3 : ℝ) ^ k ≤ (14 / 3 : ℝ) ^ K :=
        pow_le_pow_right₀ (by norm_num) hkK
      have hk_le : (k : ℝ) ≤ K := by exact_mod_cast hkK
      have hprod : (14 / 3 : ℝ) ^ k * (k : ℝ) ≤ (14 / 3 : ℝ) ^ K * (K : ℝ) :=
        mul_le_mul hpow_le hk_le (by positivity) (by positivity)
      have hmul : 2 * ((14 / 3 : ℝ) ^ k * (k : ℝ)) * (Real.sqrt T * Real.log T) ≤
          2 * ((14 / 3 : ℝ) ^ K * (K : ℝ)) * (Real.sqrt T * Real.log T) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2))
          (by positivity : 0 ≤ Real.sqrt T * Real.log T)
      have hmul' : 2 * (14 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt T * Real.log T ≤
          2 * (14 / 3 : ℝ) ^ K * (K : ℝ) * Real.sqrt T * Real.log T := by
        linarith
      exact hbase.trans hmul'
    have hhall_quarter : (aperiodicCorrelation (hallSexticSeq T g) k N : ℝ) < (N : ℝ) / 4 := by
      have hsqrt_eq : Real.sqrt T = (T : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
      have h1 : 2 * (14 / 3 : ℝ) ^ K * (K : ℝ) * Real.sqrt T * Real.log T ≤
          (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 2 + ε : ℝ) := by
        rw [hsqrt_eq, Real.rpow_add hT_pos]
        have := mul_le_mul_of_nonneg_right hexp_bound
          (mul_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ)) (Real.rpow_nonneg hT_pos.le (1 / 2)))
        linarith
      have h2log : (1 : ℝ) < 2 * (Real.log T) ^ 2 := by nlinarith
      have h2 : (T : ℝ) ^ (1 / 2 + ε : ℝ) < (N : ℝ) := by
        have hlt := lt_mul_of_one_lt_right (Real.rpow_pos_of_pos hT_pos (1 / 2 + ε)) h2log
        exact hlt.trans (by linarith)
      linarith
    have hflip_quarter :
        2 * (k : ℝ) * ((Finset.range N).filter (fun n ↦ S' n ≠ hallSexticSeq T g n)).card ≤
          (N : ℝ) / 4 := by
      have hk_le : (k : ℝ) ≤ K := by exact_mod_cast hkK
      have h2k_le : 2 * (k : ℝ) ≤ (1 / 2 : ℝ) * Real.log N := by linarith
      have hmul := mul_le_mul h2k_le hflip (by positivity) (by positivity)
      have hsimp : (1 / 2 : ℝ) * Real.log N * ((N : ℝ) / (2 * Real.log N)) = (N : ℝ) / 4 := by
        field_simp [hlogN_pos.ne']
        ring
      exact hmul.trans_eq hsimp
    linarith
  have hstirl := nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak hK2 hevenK hKN hno_half
  have hlogK_le1 : Real.log K ≤ (1 / 4 : ℝ) * Real.log N - 1 := by
    have h1 := Real.log_le_log hK_pos hK_lt_quarter_logN.le
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 / 4 : ℝ) * Real.log N)
    exact h1.trans h2
  have hlogK_leK : Real.log K ≤ K := by
    have h2 := Real.log_le_sub_one_of_pos hK_pos
    linarith
  have h4K : (4 : ℝ) ≤ K := by exact_mod_cast hK4
  have hlogN_le_T : Real.log N ≤ Real.log T :=
    Real.log_le_log (lt_trans (by positivity) hhalf_lt_N) (by exact_mod_cast hN_le)
  have hterm1 : (3 / 4 : ℝ) * Real.log N + 2 ≤ Real.log N + 1 - Real.log K := by linarith
  have hterm2 : (1 / 2 : ℝ) * K * ((3 / 4 : ℝ) * Real.log N + 2) ≤
      (1 / 2 : ℝ) * K * (Real.log N + 1 - Real.log K) :=
    mul_le_mul_of_nonneg_left hterm1 (by positivity)
  have hmain : (3 / 8 : ℝ) * K * Real.log N < nthLinearComplexity S' N := by linarith
  have hfinal : (ε / 16 : ℝ) * (Real.log N) ^ 2 ≤ (3 / 8 : ℝ) * K * Real.log N := by
    have hK_N : (ε / 6 : ℝ) * Real.log N ≤ K := by
      have h1 : (ε / 6 : ℝ) * Real.log N ≤ (ε / 6 : ℝ) * Real.log T :=
        mul_le_mul_of_nonneg_left hlogN_le_T (by positivity)
      exact h1.trans hK_ge
    have hmul := mul_le_mul_of_nonneg_right hK_N (by positivity : 0 ≤ (3 / 8 : ℝ) * Real.log N)
    linarith
  exact hfinal.trans hmain.le

private lemma exists_nat_two_mul_rpow_half_add_mul_log_sq_lt_self {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ T₀ : ℕ, 7 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < T := by
  let β : ℝ := (1 / 2 - ε) / 2
  let α : ℝ := β / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  let M : ℝ := 2 * (1 / α) ^ 2 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨max 7 (Nat.ceil (M ^ (1 / β)) + 1), le_max_left _ _, fun T hT ↦ ?_⟩
  have hT7 : 7 ≤ T := (le_max_left _ _).trans hT
  have hT_ceil : Nat.ceil (M ^ (1 / β)) + 1 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlog_le : Real.log T ≤ (1 / α) * (T : ℝ) ^ α := log_le_inv_mul_rpow hT1 hα_pos
  have hlog_sq : (Real.log T) ^ 2 ≤ (1 / α) ^ 2 * (T : ℝ) ^ β := by
    calc
      (Real.log T) ^ 2 ≤ ((1 / α) * (T : ℝ) ^ α) ^ 2 := pow_le_pow_left₀ hlogT_nn hlog_le 2
      _ = (1 / α) ^ 2 * ((T : ℝ) ^ α) ^ (2 : ℕ) := mul_pow _ _ 2
      _ = (1 / α) ^ 2 * (T : ℝ) ^ β := by
          rw [← Real.rpow_natCast ((T : ℝ) ^ α) 2, ← Real.rpow_mul hT_pos.le,
            show α * ((2 : ℕ) : ℝ) = β by dsimp [α, β]; ring]
  have hM_lt : M < (T : ℝ) ^ β := by
    have h2 : (Nat.ceil (M ^ (1 / β)) : ℝ) + 1 ≤ T := by exact_mod_cast hT_ceil
    have hlt : M ^ (1 / β) < T := by linarith [Nat.le_ceil (M ^ (1 / β))]
    have hr := Real.rpow_lt_rpow (by positivity) hlt hβ_pos
    rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hr
  have h2_lt_M : 2 * (1 / α) ^ 2 < M := by dsimp [M]; linarith
  calc
    2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2
        ≤ 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * ((1 / α) ^ 2 * (T : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    _ = (2 * (1 / α) ^ 2) * ((T : ℝ) ^ (1 / 2 + ε : ℝ) * (T : ℝ) ^ β) := by ring
    _ < M * ((T : ℝ) ^ (1 / 2 + ε : ℝ) * (T : ℝ) ^ β) :=
          mul_lt_mul_of_pos_right h2_lt_M (by positivity)
    _ ≤ (T : ℝ) ^ β * ((T : ℝ) ^ (1 / 2 + ε : ℝ) * (T : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_right hM_lt.le (by positivity)
    _ = (T : ℝ) := by
          rw [mul_comm ((T : ℝ) ^ β) _, mul_assoc, ← Real.rpow_add hT_pos,
            ← Real.rpow_add hT_pos, show (1 / 2 + ε : ℝ) + (β + β) = 1 by dsimp [β]; ring,
            Real.rpow_one]

private lemma exists_prime_ge_mod_six_eq_one (B : ℕ) :
    ∃ (T g : ℕ) (_ : Fact T.Prime), B ≤ T ∧ T % 6 = 1 ∧ orderOf (g : ZMod T) = T - 1 := by
  obtain ⟨T, hT_gt, hT_prime, hT_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (q := 6) (a := 1) (by decide) (by decide)
  let instFact : Fact T.Prime := ⟨hT_prime⟩
  obtain ⟨g, _, hg⟩ := exists_primitiveRoot_zmod T
  have hT6 : T % 6 = 1 := by simpa [Nat.ModEq] using hT_mod
  exact ⟨T, g, instFact, hT_gt.le, hT6, hg⟩

end Helpers

/-! ### 2. Linear Complexity of Hall's Sextic Residue Sequence (Corollary 6) -/

section LinearComplexity

/-- **Corollary 6** (`arXiv:2107.11840v1`): for every $\varepsilon > 0$, there exist a modulus
threshold $T_0 \ge 7$ and a constant $c > 0$ such that for every prime $T \ge T_0$ with
$T \equiv 1 \pmod 6$, primitive root $g \bmod T$, and prefix length $N$ satisfying
$2 T^{1/2 + \varepsilon} (\log T)^2 < N \le T$, $c (\log N)^2 \le L(\mathcal{H}, N)$. -/
theorem exists_const_nthLinearComplexity_hallSexticSeq_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (T₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (T g : ℕ) [Fact T.Prime], T₀ ≤ T → T % 6 = 1 →
        orderOf (g : ZMod T) = T - 1 →
          ∀ N : ℕ, 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N → N ≤ T →
            c * (Real.log N) ^ 2 ≤ nthLinearComplexity (hallSexticSeq T g) N := by
  obtain ⟨T₀, _, hcore⟩ := hall_threshold_core hε
  refine ⟨T₀, ε / 16, by positivity, fun T g _ hT₀ hT6 hg N hN_gt hN_le ↦ ?_⟩
  have hN_pos : 0 < N := by
    have hT7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
    have hlogT : (3 / 2 : ℝ) < Real.log T :=
      three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hT7))
    have hpos : (0 : ℝ) < N := lt_trans (by positivity) hN_gt
    exact_mod_cast hpos
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN_pos)
  refine hcore T g hT₀ hT6 hg N hN_gt hN_le (hallSexticSeq T g) ?_
  simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
  exact div_nonneg (Nat.cast_nonneg N) (by linarith)

/-- Non-vacuity of Corollary 6 in the single-period regime: for every $0 < \varepsilon < 1 / 2$,
there exists a threshold $T_0 \ge 7$ and infinitely many primes $T \ge T_0$ with
$T \equiv 1 \pmod 6$ and primitive roots $g \bmod T$ for which $N = T$ satisfies
$2 T^{1/2 + \varepsilon} (\log T)^2 < N \le T$ and
$(\varepsilon / 16) (\log N)^2 \le L(\mathcal{H}, N)$. -/
theorem exists_prime_hallSexticSeq_rpow_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ T₀ : ℕ, 7 ≤ T₀ ∧
      (∀ B : ℕ, ∃ (T g : ℕ) (_ : Fact T.Prime), B ≤ T ∧ T % 6 = 1 ∧
        orderOf (g : ZMod T) = T - 1) ∧
      ∀ (T g : ℕ) [Fact T.Prime], T₀ ≤ T → T % 6 = 1 →
        orderOf (g : ZMod T) = T - 1 →
          ∃ N : ℕ, 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N ∧ N ≤ T ∧
            (ε / 16 : ℝ) * (Real.log N) ^ 2 ≤ nthLinearComplexity (hallSexticSeq T g) N := by
  obtain ⟨T₁, hT₁, hcore⟩ := hall_threshold_core hε0
  obtain ⟨T₂, hT₂, hlt⟩ := exists_nat_two_mul_rpow_half_add_mul_log_sq_lt_self hε0 hε1
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), exists_prime_ge_mod_six_eq_one,
    fun T g _ hT₀ hT6 hg ↦ ?_⟩
  have hN_gt : 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < T :=
    hlt T ((le_max_right _ _).trans hT₀)
  refine ⟨T, hN_gt, le_rfl, hcore T g ((le_max_left _ _).trans hT₀) hT6 hg T hN_gt le_rfl
    (hallSexticSeq T g) ?_⟩
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (Fact.out : T.Prime).one_le)
  simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
  exact div_nonneg (Nat.cast_nonneg T) (by linarith)

end LinearComplexity

/-! ### 3. Maximum-Order Complexity of Hall's Sextic Residue Sequence -/

section MaxOrderComplexity

private lemma not_hasAperiodicHalfPeak_hallSexticSeq_two {T g N : ℕ} [Fact T.Prime]
    (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1)
    (hcorr : 66 * Real.sqrt T * Real.log T < N) (hN : N ≤ T) :
    ¬ HasAperiodicHalfPeak (hallSexticSeq T g) 2 N := by
  rw [hasAperiodicHalfPeak_iff, not_le]
  have hbound := aperiodicCorrelation_hallSexticSeq_le_seven_thirds hT6 hg (k := 2) (by decide) hN
  have hlogT : (3 / 2 : ℝ) < Real.log T :=
    three_halves_lt_log_seven.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast seven_le_of_mod_six_eq_one hT6 hg))
  have hsqrt : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hmul : 3 * (7 / 3 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * Real.sqrt T * Real.log T ≤
      33 * Real.sqrt T * Real.log T := by
    norm_num
    nlinarith
  linarith

/-- Base-2 logarithm lower bound on the $N$th maximum-order complexity of `hallSexticSeq T g`:
for every prime $T \equiv 1 \pmod 6$, primitive root $g \bmod T$, and prefix length $N \le T$
satisfying $66 \sqrt{T} \log T < N$, $\log_2 N - 2 < M(\mathcal{H}, N)$. -/
theorem nthMaxOrderComplexity_hallSexticSeq_gt_logb {T g N : ℕ} [Fact T.Prime]
    (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1)
    (hcorr : 66 * Real.sqrt T * Real.log T < N) (hN : N ≤ T) :
    Real.logb 2 N - 2 < nthMaxOrderComplexity (hallSexticSeq T g) N :=
  nthMaxOrderComplexity_gt_logb_sub_two_of_not_hasAperiodicHalfPeak
    (not_hasAperiodicHalfPeak_hallSexticSeq_two hT6 hg hcorr hN)

/-- Natural-logarithm lower bound on the $N$th maximum-order complexity of `hallSexticSeq T g`:
for every prime $T \equiv 1 \pmod 6$, primitive root $g \bmod T$, and prefix length $N \le T$
satisfying $66 \sqrt{T} \log T < N$, $\log N - 2 < M(\mathcal{H}, N)$. -/
theorem nthMaxOrderComplexity_hallSexticSeq_gt_log {T g N : ℕ} [Fact T.Prime]
    (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1)
    (hcorr : 66 * Real.sqrt T * Real.log T < N) (hN : N ≤ T) :
    Real.log N - 2 < nthMaxOrderComplexity (hallSexticSeq T g) N :=
  nthMaxOrderComplexity_gt_log_sub_two_of_not_hasAperiodicHalfPeak
    (not_hasAperiodicHalfPeak_hallSexticSeq_two hT6 hg hcorr hN)

/-- Asymptotic maximum-order complexity lower bound for `hallSexticSeq T g`: for every
$\varepsilon > 0$ and sufficiently large prime $T \equiv 1 \pmod 6$ with primitive root $g \bmod T$,
any prefix length $N$ satisfying $2 T^{1/2 + \varepsilon} (\log T)^2 < N \le T$ has
$\log_2 N - 2 < M(\mathcal{H}, N)$ and $\log N - 2 < M(\mathcal{H}, N)$. -/
theorem exists_const_nthMaxOrderComplexity_hallSexticSeq_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 7 ≤ T₀ ∧
      ∀ (T g : ℕ) [Fact T.Prime], T₀ ≤ T → T % 6 = 1 →
        orderOf (g : ZMod T) = T - 1 →
          ∀ N : ℕ, 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N → N ≤ T →
            Real.logb 2 N - 2 < nthMaxOrderComplexity (hallSexticSeq T g) N ∧
              Real.log N - 2 < nthMaxOrderComplexity (hallSexticSeq T g) N := by
  refine ⟨max 7 (Nat.ceil ((22 : ℝ) ^ (1 / ε)) + 1), le_max_left _ _,
    fun T g _ hT₀ hT6 hg N hN_gt hN_le ↦ ?_⟩
  have hT7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  have hT_pos : (0 : ℝ) < T := by positivity
  have hceil : Nat.ceil ((22 : ℝ) ^ (1 / ε)) + 1 ≤ T := (le_max_right _ _).trans hT₀
  have h22_lt : (22 : ℝ) ^ (1 / ε) < T := by
    have hreal : (Nat.ceil ((22 : ℝ) ^ (1 / ε)) : ℝ) + 1 ≤ T := by exact_mod_cast hceil
    linarith [Nat.le_ceil ((22 : ℝ) ^ (1 / ε))]
  have h22_le : (22 : ℝ) ≤ (T : ℝ) ^ ε := by
    have hr := Real.rpow_lt_rpow (by positivity) h22_lt hε
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at hr
    exact hr.le
  have hlogT : (3 / 2 : ℝ) < Real.log T :=
    three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hT7))
  have hlogT_nn : (0 : ℝ) ≤ Real.log T := by linarith
  have hsqrt : Real.sqrt T = (T : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  have hcorr : 66 * Real.sqrt T * Real.log T < N := by
    have h66 : (66 : ℝ) ≤ 2 * (T : ℝ) ^ ε * Real.log T := by nlinarith
    have hmul : 66 * (T : ℝ) ^ (1 / 2 : ℝ) * Real.log T ≤
        2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 := by
      rw [Real.rpow_add hT_pos]
      have := mul_le_mul_of_nonneg_right h66
        (mul_nonneg (Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ)) hlogT_nn)
      linarith
    rw [hsqrt]
    exact hmul.trans_lt hN_gt
  exact ⟨nthMaxOrderComplexity_hallSexticSeq_gt_logb hT6 hg hcorr hN_le,
    nthMaxOrderComplexity_hallSexticSeq_gt_log hT6 hg hcorr hN_le⟩

end MaxOrderComplexity

/-! ### 4. Repaired $K$-Error Linear Complexity of Hall's Sextic Sequence (Corollary 9) -/

section KErrorLinearComplexity

/-- **Repaired Corollary 9** (`arXiv:2107.11840v1`): for every $\varepsilon > 0$, there exist a
modulus threshold $T_0 \ge 7$ and a constant $c > 0$ such that for every prime $T \ge T_0$ with
$T \equiv 1 \pmod 6$, primitive root $g \bmod T$, prefix length $N$ satisfying
$2 T^{1/2 + \varepsilon} (\log T)^2 < N \le T$, and any binary sequence $S'$ differing from
`hallSexticSeq T g` in at most $N / (2 \log N)$ entries on `Finset.range N`,
$c (\log N)^2 \le L(S', N)$. -/
theorem exists_const_kErrorLinearComplexity_hallSexticSeq_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (T₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (T g : ℕ) [Fact T.Prime], T₀ ≤ T → T % 6 = 1 →
        orderOf (g : ZMod T) = T - 1 →
          ∀ (N : ℕ), 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N → N ≤ T →
            ∀ S' : ℕ → Fin 2,
              (((Finset.range N).filter (fun n ↦ S' n ≠ hallSexticSeq T g n)).card : ℝ) ≤
                (N : ℝ) / (2 * Real.log N) →
                c * (Real.log N) ^ 2 ≤ nthLinearComplexity S' N := by
  obtain ⟨T₀, hT₀, hcore⟩ := hall_threshold_core hε
  exact ⟨T₀, ε / 16, by positivity, hcore⟩

/-- Non-vacuity witness for the repaired $K$-error linear complexity bound of Hall's sextic
sequence: for every $0 < \varepsilon < 1 / 2$, there exist a prime $T \equiv 1 \pmod 6$, primitive
root $g \bmod T$, prefix length $N \le T$ with $2 T^{1/2 + \varepsilon} (\log T)^2 < N$, and a
perturbed sequence $S'$ differing from `hallSexticSeq T g` in a nonzero switch count
$1 \le M \le N / (2 \log N)$ entries on `Finset.range N` such that
$(\varepsilon / 16) (\log N)^2 \le L(S', N)$. -/
theorem exists_prime_kErrorLinearComplexity_hallSexticSeq {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (T g N M : ℕ) (_ : Fact T.Prime) (S' : ℕ → Fin 2),
      7 ≤ T ∧ T % 6 = 1 ∧ orderOf (g : ZMod T) = T - 1 ∧
        2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N ∧ N ≤ T ∧
        1 ≤ M ∧ (M : ℝ) ≤ (N : ℝ) / (2 * Real.log N) ∧
        ((Finset.range N).filter (fun n ↦ S' n ≠ hallSexticSeq T g n)).card = M ∧
        (ε / 16 : ℝ) * (Real.log N) ^ 2 ≤ nthLinearComplexity S' N := by
  obtain ⟨T₁, hT₁, hcore⟩ := hall_threshold_core hε0
  obtain ⟨T₂, hT₂, hlt⟩ := exists_nat_two_mul_rpow_half_add_mul_log_sq_lt_self hε0 hε1
  obtain ⟨T, g, instFact, hT_ge, hT6, hg⟩ := exists_prime_ge_mod_six_eq_one (max T₁ T₂)
  have hT₁_le : T₁ ≤ T := (le_max_left _ _).trans hT_ge
  have hT₂_le : T₂ ≤ T := (le_max_right _ _).trans hT_ge
  have hT7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  have hT_pos : (0 : ℝ) < T := by positivity
  have hlogT_pos : 0 < Real.log T :=
    lt_trans (by norm_num) (three_halves_lt_log_seven.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hT7)))
  have hN_gt : 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < T := hlt T hT₂_le
  have h2log_le_T : 2 * Real.log T ≤ T := by
    have hlog_half : Real.log ((T : ℝ) / 2) ≤ (T : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog2 : Real.log 2 < 1 := by
      have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hlog_eq : Real.log (T : ℝ) = Real.log ((T : ℝ) / 2) + Real.log 2 := by
      rw [Real.log_div hT_pos.ne' two_ne_zero]
      ring
    linarith
  let M : ℕ := Nat.floor ((T : ℝ) / (2 * Real.log T))
  have hM_ge1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) / (2 * Real.log T) :=
      (one_le_div (by positivity : (0 : ℝ) < 2 * Real.log T)).mpr h2log_le_T
    exact Nat.le_floor (by simpa using h1)
  have hM_le_div : (M : ℝ) ≤ (T : ℝ) / (2 * Real.log T) := Nat.floor_le (by positivity)
  have hM_le_T : M ≤ T := by
    have h2log1 : (1 : ℝ) ≤ 2 * Real.log T := by
      have h32 := three_halves_lt_log_seven.trans_le
        (Real.log_le_log (by norm_num) (by exact_mod_cast hT7 : (7 : ℝ) ≤ T))
      linarith
    have h1 : (M : ℝ) ≤ T / (2 * Real.log T) := hM_le_div
    have h2 : (T : ℝ) / (2 * Real.log T) ≤ T := div_le_self hT_pos.le h2log1
    exact_mod_cast h1.trans h2
  let S' : ℕ → Fin 2 := fun n ↦ if n < M then hallSexticSeq T g n + 1 else hallSexticSeq T g n
  have hne_add : ∀ x : Fin 2, x + 1 ≠ x := fun x ↦ by fin_cases x <;> decide
  have hfilt : (Finset.range T).filter (fun n ↦ S' n ≠ hallSexticSeq T g n) = Finset.range M := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, S']
    by_cases hn : n < M
    · rw [ite_eq_left hn]
      exact ⟨fun _ ↦ hn, fun _ ↦ ⟨lt_of_lt_of_le hn hM_le_T, hne_add _⟩⟩
    · rw [ite_eq_right hn]
      exact ⟨fun h ↦ absurd rfl h.2, fun h ↦ absurd h hn⟩
  have hcard : ((Finset.range T).filter (fun n ↦ S' n ≠ hallSexticSeq T g n)).card = M := by
    rw [hfilt, Finset.card_range]
  refine ⟨T, g, T, M, instFact, S', hT7, hT6, hg, hN_gt, le_rfl, hM_ge1, hM_le_div, hcard,
    hcore T g hT₁_le hT6 hg T hN_gt le_rfl S' (hcard ▸ hM_le_div)⟩

end KErrorLinearComplexity

end Papers.arxiv_2107_11840
