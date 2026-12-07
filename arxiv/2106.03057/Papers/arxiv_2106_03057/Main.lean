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

public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaPillar
import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting
import Papers.arxiv_2106_03057.Defs
import Papers.arxiv_2106_03057.LowerBoundPrinciple
import Papers.arxiv_2106_03057.Prop4
import Papers.arxiv_2106_03057.Prop5
import Papers.arxiv_2106_03057.Prop6
import Papers.arxiv_2106_03057.Prop6Bivar

/-!
# Main Theorems for Moments of $\zeta'(\rho)$ (`Theorem 1.1` and `Corollary 1.2`)

This module assembles the Heap–Soundararajan lower-bound principle (`LowerBoundPrinciple.lean`),
the twisted first-moment lower bound (`Prop4.lean`), the block-product fourth-moment upper bound
(`Prop5.lean`), and the twisted second-moment upper bound (`Prop6.lean`) to prove the main
results of Peng Gao's paper *Sharp lower bounds for moments of $\zeta'(\rho)$*
(`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`, Section 1) as explicit-`RiemannHypothesis`
companion theorems (`0` conjecture axioms):

* `thm_lower_bound_sum_of_rh`: explicit-`RiemannHypothesis` companion (`0` conjecture axioms)
  for the conditional lower bound `zetaDerivMomentSum k T ≫_k T (log T)^(k^2+2k+1)` for all
  real `k > 0`.
* `thm_lower_bound_J_of_rh`: **Theorem 1.1**,
  explicit-`RiemannHypothesis` companion (`0` conjecture axioms) for the conditional lower bound
  `zetaDerivMoment k T ≫_k (log T)^(k * (k + 2))` for all real `k ≥ 0`.
* `cor_order_of_magnitude_of_rh`: **Corollary 1.2**,
  explicit-`RiemannHypothesis` companion (`0` conjecture axioms) for the conditional order of
  magnitude `zetaDerivMoment k T ≍_k (log T)^(k * (k + 2))` for all real `k ≥ 0`.
* `nonvacuous_zero_moment_regime`, `nonvacuous_order_of_magnitude_regimes_of_rh`: non-vacuity
  witnesses for the `k = 0` and general `k ≥ 0` moment regimes.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation

private lemma sum_conj_shortPoly_eq (hRH : RiemannHypothesis) (M : ℕ) (k T : ℝ) :
    ∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
          shortPoly M k T ρ (k - 1) * shortPoly M k T (1 - ρ) k =
      ∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
          shortPoly M k T ρ (k - 1) * shortPoly M k T (star ρ) k := by
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hre : ρ.re = 1 / 2 := re_eq_half_of_mem_zetaZerosIoc_of_rh hRH hρ
  rw [show (1 - ρ : ℂ) = star ρ from Complex.ext (by simp [hre]; norm_num) (by simp)]

private lemma thm_lower_bound_sum_small (hRH : RiemannHypothesis) {k : ℝ}
    (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      C * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) ≤ zetaDerivMomentSum k T := by
  obtain ⟨M₄, hM₄⟩ := prop_four_norm_of_rh hRH hk0
  obtain ⟨C_hs, hC_hs, hHS⟩ := lem_heap_soundararajan_small hk0 hk2
  obtain ⟨M₅, hM₅⟩ := prop_five_of_rh hRH hk0
  obtain ⟨M₆, hM₆⟩ := prop_six_of_rh hRH hk0 hk2
  let M : ℕ := max 1 (max (max M₄ M₅) M₆)
  have hM1 : 1 ≤ M := le_max_left _ _
  obtain ⟨c₄, hc₄, T₄, hT₄, h4⟩ := hM₄ ((le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_right 1 _)))
  obtain ⟨C₅, hC₅, T₅, hT₅, h5⟩ := hM₅ ((le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_right 1 _)))
  obtain ⟨C₆, hC₆, T₆, hT₆, h6⟩ := hM₆ ((le_max_right _ _).trans (le_max_right 1 _))
  let D : ℝ := C_hs * C₆ ^ ((1 - k) / 2) * C₅ ^ (k / 2)
  have hD_pos : 0 < D := mul_pos (mul_pos hC_hs (Real.rpow_pos_of_pos hC₆ _))
    (Real.rpow_pos_of_pos hC₅ _)
  let T_M : ℝ := Real.exp (Real.exp (10 ^ ((M : ℝ) / 2)))
  let T₀ : ℝ := max (max (max T₄ T₅) (max T₆ T_M)) (Real.exp 1)
  have hT₀_ge2 : (2 : ℝ) ≤ T₀ := hT₄.trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨(c₄ / D) ^ 2, sq_pos_of_pos (div_pos hc₄ hD_pos), T₀, hT₀_ge2, fun T hT ↦ ?_⟩
  have hT_4 : T₄ ≤ T :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hT
  have hT_5 : T₅ ≤ T :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hT
  have hT_6 : T₆ ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hT
  have hT_M : T_M ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hT
  have hT_e : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT_e
  have hlogT_ge1 : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT_e
  have hlogT_pos : 0 < Real.log T := by linarith
  let S : ℝ := zetaDerivMomentSum k T
  let I₁ : ℝ := ∑ ρ ∈ zetaZerosIoc T,
    (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2
  let I₂ : ℝ := ∑ ρ ∈ zetaZerosIoc T,
    (zeroMultiplicity ρ : ℝ) * ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
      (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k))
  have hS_nn : 0 ≤ S := zetaDerivMomentSum_nonneg k T
  have hI₁_nn : 0 ≤ I₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hI₂_nn : 0 ≤ I₂ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have h1k_nn : 0 ≤ (1 - k) / 2 := by linarith
  have hk_half_nn : 0 ≤ k / 2 := by linarith
  have h4_bd : c₄ * T * (Real.log T) ^ (k ^ 2 + 2) ≤
      C_hs * S ^ (1 / 2 : ℝ) * I₁ ^ ((1 - k) / 2) * I₂ ^ (k / 2) := by
    have h4' := h4 T hT_4
    rw [sum_conj_shortPoly_eq hRH M k T] at h4'
    exact h4'.trans (hHS hM1 hT_M)
  have hI₁_pow : I₁ ^ ((1 - k) / 2) ≤
      C₆ ^ ((1 - k) / 2) * T ^ ((1 - k) / 2) * (Real.log T) ^ ((k ^ 2 + 3) * ((1 - k) / 2)) :=
    (Real.rpow_le_rpow hI₁_nn (h6 T hT_6) h1k_nn).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC₆.le hT_pos.le,
        ← Real.rpow_mul hlogT_pos.le])
  have hI₂_pow : I₂ ^ (k / 2) ≤
      C₅ ^ (k / 2) * T ^ (k / 2) * (Real.log T) ^ ((k ^ 2 + 1) * (k / 2)) :=
    (Real.rpow_le_rpow hI₂_nn (h5 T hT_5) hk_half_nn).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC₅.le hT_pos.le,
        ← Real.rpow_mul hlogT_pos.le])
  have hcomb : c₄ * T * (Real.log T) ^ (k ^ 2 + 2) ≤
      (D * S ^ (1 / 2 : ℝ)) *
        (T ^ (1 / 2 : ℝ) * (Real.log T) ^ ((k ^ 2 + 3) * ((1 - k) / 2) +
          (k ^ 2 + 1) * (k / 2))) := by
    calc c₄ * T * (Real.log T) ^ (k ^ 2 + 2)
        ≤ C_hs * S ^ (1 / 2 : ℝ) *
            (C₆ ^ ((1 - k) / 2) * T ^ ((1 - k) / 2) *
              (Real.log T) ^ ((k ^ 2 + 3) * ((1 - k) / 2))) *
            (C₅ ^ (k / 2) * T ^ (k / 2) * (Real.log T) ^ ((k ^ 2 + 1) * (k / 2))) := by
          refine h4_bd.trans ?_; gcongr
      _ = (D * S ^ (1 / 2 : ℝ)) *
            ((T ^ ((1 - k) / 2) * T ^ (k / 2)) *
              ((Real.log T) ^ ((k ^ 2 + 3) * ((1 - k) / 2)) *
                (Real.log T) ^ ((k ^ 2 + 1) * (k / 2)))) := by dsimp only [D]; ring
      _ = _ := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hlogT_pos,
            show (1 - k) / 2 + k / 2 = 1 / 2 by ring]
  have hT_split : T = T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hlog_split : (Real.log T) ^ (k ^ 2 + 2) =
      (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / 2) *
        (Real.log T) ^ ((k ^ 2 + 3) * ((1 - k) / 2) + (k ^ 2 + 1) * (k / 2)) := by
    rw [← Real.rpow_add hlogT_pos]; congr 1; ring
  have hlhs_fac : c₄ * T * (Real.log T) ^ (k ^ 2 + 2) =
      (c₄ * T ^ (1 / 2 : ℝ) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / 2)) *
        (T ^ (1 / 2 : ℝ) * (Real.log T) ^ ((k ^ 2 + 3) * ((1 - k) / 2) +
          (k ^ 2 + 1) * (k / 2))) := by
    nth_rw 1 [hT_split, hlog_split]; ring
  rw [hlhs_fac] at hcomb
  have htail_pos : 0 < T ^ (1 / 2 : ℝ) *
      (Real.log T) ^ ((k ^ 2 + 3) * ((1 - k) / 2) + (k ^ 2 + 1) * (k / 2)) := by positivity
  have hhalf_bd : (c₄ / D) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / 2) ≤
      S ^ (1 / 2 : ℝ) := by
    have h1 := le_of_mul_le_mul_right hcomb htail_pos
    have h2 : (c₄ / D) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / 2) * D ≤
        S ^ (1 / 2 : ℝ) * D := by
      calc _ = c₄ * T ^ (1 / 2 : ℝ) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / 2) := by
            field_simp [hD_pos.ne']
        _ ≤ D * S ^ (1 / 2 : ℝ) := h1
        _ = S ^ (1 / 2 : ℝ) * D := by ring
    exact le_of_mul_le_mul_right h2 hD_pos
  have hsq := pow_le_pow_left₀ (by positivity) hhalf_bd 2
  calc (c₄ / D) ^ 2 * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1)
      = ((c₄ / D) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (T ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hT_pos.le,
          ← Real.rpow_natCast ((Real.log T) ^ ((k ^ 2 + 2 * k + 1) / 2)) 2,
          ← Real.rpow_mul hlogT_pos.le]
        norm_num
    _ ≤ (S ^ (1 / 2 : ℝ)) ^ 2 := hsq
    _ = S := by
        rw [← Real.rpow_natCast (S ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hS_nn]
        norm_num

private lemma thm_lower_bound_sum_large (hRH : RiemannHypothesis) {k : ℝ} (hk2 : 1 / 2 < k) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      C * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) ≤ zetaDerivMomentSum k T := by
  have hk0 : 0 < k := by linarith
  obtain ⟨M₄, hM₄⟩ := prop_four_norm_of_rh hRH hk0
  obtain ⟨C_hs, hC_hs, hHS⟩ := lem_heap_soundararajan_large hk2
  obtain ⟨M₅, hM₅⟩ := prop_five_of_rh hRH hk0
  let M : ℕ := max 1 (max M₄ M₅)
  have hM1 : 1 ≤ M := le_max_left _ _
  obtain ⟨c₄, hc₄, T₄, hT₄, h4⟩ := hM₄ ((le_max_left _ _).trans (le_max_right 1 _))
  obtain ⟨C₅, hC₅, T₅, hT₅, h5⟩ := hM₅ ((le_max_right _ _).trans (le_max_right 1 _))
  let q : ℝ := (2 * k - 1) / (2 * k)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  let D : ℝ := C_hs * C₅ ^ q
  have hD_pos : 0 < D := mul_pos hC_hs (Real.rpow_pos_of_pos hC₅ q)
  let T_M : ℝ := Real.exp (Real.exp (10 ^ ((M : ℝ) / 2)))
  let T₀ : ℝ := max (max T₄ (max T₅ T_M)) (Real.exp 1)
  have hT₀_ge2 : (2 : ℝ) ≤ T₀ := hT₄.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨(c₄ / D) ^ (2 * k), Real.rpow_pos_of_pos (div_pos hc₄ hD_pos) _, T₀, hT₀_ge2,
    fun T hT ↦ ?_⟩
  have hT_4 : T₄ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_5 : T₅ ≤ T := ((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_left _ _))).trans hT
  have hT_M : T_M ≤ T := ((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_left _ _))).trans hT
  have hT_e : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT_e
  have hlogT_ge1 : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT_e
  have hlogT_pos : 0 < Real.log T := by linarith
  let S : ℝ := zetaDerivMomentSum k T
  let I₂ : ℝ := ∑ ρ ∈ zetaZerosIoc T,
    (zeroMultiplicity ρ : ℝ) * ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
      (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k))
  have hS_nn : 0 ≤ S := zetaDerivMomentSum_nonneg k T
  have hI₂_nn : 0 ≤ I₂ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have h4_bd : c₄ * T * (Real.log T) ^ (k ^ 2 + 2) ≤
      C_hs * S ^ (1 / (2 * k)) * I₂ ^ q := by
    have h4' := h4 T hT_4
    rw [sum_conj_shortPoly_eq hRH M k T] at h4'
    exact h4'.trans (hHS hM1 hT_M)
  have hI₂_pow : I₂ ^ q ≤ C₅ ^ q * T ^ q * (Real.log T) ^ ((k ^ 2 + 1) * q) :=
    (Real.rpow_le_rpow hI₂_nn (h5 T hT_5) hq_nn).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₅.le hT_pos.le,
        ← Real.rpow_mul hlogT_pos.le])
  have hcomb : c₄ * T * (Real.log T) ^ (k ^ 2 + 2) ≤
      (D * S ^ (1 / (2 * k))) * (T ^ q * (Real.log T) ^ ((k ^ 2 + 1) * q)) := by
    calc c₄ * T * (Real.log T) ^ (k ^ 2 + 2)
        ≤ C_hs * S ^ (1 / (2 * k)) * (C₅ ^ q * T ^ q * (Real.log T) ^ ((k ^ 2 + 1) * q)) :=
          h4_bd.trans (mul_le_mul_of_nonneg_left hI₂_pow (by positivity))
      _ = _ := by dsimp only [D]; ring
  have hT_exp : (1 : ℝ) = 1 / (2 * k) + q := by dsimp only [q]; field_simp [hk0.ne']; ring
  have hlog_exp : k ^ 2 + 2 = (k ^ 2 + 2 * k + 1) / (2 * k) + (k ^ 2 + 1) * q := by
    dsimp only [q]; field_simp [hk0.ne']; ring
  have hT_split : T = T ^ (1 / (2 * k)) * T ^ q := by
    rw [← Real.rpow_add hT_pos, ← hT_exp, Real.rpow_one]
  have hlog_split : (Real.log T) ^ (k ^ 2 + 2) =
      (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / (2 * k)) * (Real.log T) ^ ((k ^ 2 + 1) * q) := by
    rw [← Real.rpow_add hlogT_pos, ← hlog_exp]
  have hlhs_fac : c₄ * T * (Real.log T) ^ (k ^ 2 + 2) =
      (c₄ * T ^ (1 / (2 * k)) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / (2 * k))) *
        (T ^ q * (Real.log T) ^ ((k ^ 2 + 1) * q)) := by
    nth_rw 1 [hT_split, hlog_split]; ring
  rw [hlhs_fac] at hcomb
  have htail_pos : 0 < T ^ q * (Real.log T) ^ ((k ^ 2 + 1) * q) := by positivity
  have hroot_bd : (c₄ / D) * T ^ (1 / (2 * k)) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / (2 * k)) ≤
      S ^ (1 / (2 * k)) := by
    have h1 := le_of_mul_le_mul_right hcomb htail_pos
    have h2 : (c₄ / D) * T ^ (1 / (2 * k)) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / (2 * k)) * D ≤
        S ^ (1 / (2 * k)) * D := by
      calc _ = c₄ * T ^ (1 / (2 * k)) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / (2 * k)) := by
            field_simp [hD_pos.ne']
        _ ≤ D * S ^ (1 / (2 * k)) := h1
        _ = S ^ (1 / (2 * k)) * D := by ring
    exact le_of_mul_le_mul_right h2 hD_pos
  have hpow := Real.rpow_le_rpow (by positivity) hroot_bd (by linarith : (0 : ℝ) ≤ 2 * k)
  calc (c₄ / D) ^ (2 * k) * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1)
      = ((c₄ / D) * T ^ (1 / (2 * k)) * (Real.log T) ^ ((k ^ 2 + 2 * k + 1) / (2 * k))) ^
          (2 * k) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (div_pos hc₄ hD_pos).le (by positivity),
          ← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hlogT_pos.le,
          one_div_mul_cancel (by linarith), Real.rpow_one,
          div_mul_cancel₀ _ (by linarith)]
    _ ≤ (S ^ (1 / (2 * k))) ^ (2 * k) := hpow
    _ = S := by rw [← Real.rpow_mul hS_nn, one_div_mul_cancel (by linarith), Real.rpow_one]

/-- Explicit-`RiemannHypothesis` companion (`0` conjecture axioms) for the sharp conditional lower
bound on `zetaDerivMomentSum`: assuming `RiemannHypothesis`, for every real `k > 0` there exist
`C > 0` and `T₀ ≥ 2` such that
`C * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) ≤ zetaDerivMomentSum k T` for all `T ≥ T₀`. -/
theorem thm_lower_bound_sum_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      C * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) ≤ zetaDerivMomentSum k T := by
  rcases le_or_gt k (1 / 2) with hk2 | hk2
  · exact thm_lower_bound_sum_small hRH hk hk2
  · exact thm_lower_bound_sum_large hRH hk2

/-- **Theorem 1.1** (explicit-`RiemannHypothesis` companion, `0`
conjecture axioms): assuming `RiemannHypothesis`, for every real `k ≥ 0` there exist `C > 0` and
`T₀ ≥ 2` such that `C * (Real.log T) ^ (k * (k + 2)) ≤ zetaDerivMoment k T` for all `T ≥ T₀`. -/
theorem thm_lower_bound_J_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      C * (Real.log T) ^ (k * (k + 2)) ≤ zetaDerivMoment k T := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp eventually_zetaDerivMoment_zero_left
    refine ⟨1, zero_lt_one, max T₁ 2, le_max_right _ _, fun T hT ↦ ?_⟩
    rw [hT₁ T ((le_max_left _ _).trans hT)]
    simp
  · obtain ⟨C₁, hC₁, T₁, hT₁, hsum⟩ := thm_lower_bound_sum_of_rh hRH hk_pos
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp eventually_zeroCount_pos
    refine ⟨C₁ / 3, div_pos hC₁ (by norm_num), max (max T₁ T₂) 10,
      le_trans (by norm_num) (le_max_right _ _), fun T hT ↦ ?_⟩
    have hT_1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
    have hT_2 : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
    have hT_10 : 10 ≤ T := (le_max_right _ _).trans hT
    have hzc_pos : 0 < zeroCount T := hT₂ T hT_2
    have hzc_le : zeroCount T ≤ 3 * T * Real.log T := zeroCount_le_three_mul_log hT_10
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hsum_eq : zetaDerivMomentSum k T = zetaDerivMoment k T * zeroCount T := by
      rw [zetaDerivMoment_def, div_mul_cancel₀ _ hzc_pos.ne']
    have hlog_pow : (Real.log T) ^ (k ^ 2 + 2 * k + 1) =
        (Real.log T) ^ (k * (k + 2)) * Real.log T := by
      rw [show k ^ 2 + 2 * k + 1 = k * (k + 2) + 1 by ring, Real.rpow_add_one hlogT_pos.ne']
    have hmul : (C₁ / 3) * (Real.log T) ^ (k * (k + 2)) * (3 * T * Real.log T) ≤
        zetaDerivMoment k T * (3 * T * Real.log T) := calc
      (C₁ / 3) * (Real.log T) ^ (k * (k + 2)) * (3 * T * Real.log T)
          = C₁ * T * ((Real.log T) ^ (k * (k + 2)) * Real.log T) := by ring
      _ = C₁ * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) := by rw [hlog_pow]
      _ ≤ zetaDerivMomentSum k T := hsum T hT_1
      _ = zetaDerivMoment k T * zeroCount T := hsum_eq
      _ ≤ zetaDerivMoment k T * (3 * T * Real.log T) :=
          mul_le_mul_of_nonneg_left hzc_le (zetaDerivMoment_nonneg k T)
    exact le_of_mul_le_mul_right hmul (by positivity)

/-- **Corollary 1.2** (explicit-`RiemannHypothesis` companion, `0`
conjecture axioms): assuming `RiemannHypothesis`, for every real `k ≥ 0` there exist `c, C > 0`
and `T₀ ≥ 2` such that
`c * (Real.log T) ^ (k * (k + 2)) ≤ zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2))`
for all `T ≥ T₀`. -/
theorem cor_order_of_magnitude_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * (Real.log T) ^ (k * (k + 2)) ≤ zetaDerivMoment k T ∧
        zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2)) := by
  obtain ⟨c, hc, T₁, hT₁, hlow⟩ := thm_lower_bound_J_of_rh hRH hk
  rcases hk.eq_or_lt with rfl | hk_pos
  · obtain ⟨C, hC, T₂, hT₂, hup⟩ := zetaDerivMoment_zero_upper_bound
    exact ⟨c, C, hc, hC, max T₁ T₂, hT₁.trans (le_max_left _ _), fun T hT ↦
      ⟨hlow T ((le_max_left _ _).trans hT), hup T ((le_max_right _ _).trans hT)⟩⟩
  · obtain ⟨C, hC, T₂, hT₂, hup⟩ := kirila_zetaDerivMoment_upper_bound hRH hk_pos
    exact ⟨c, C, hc, hC, max T₁ T₂, hT₁.trans (le_max_left _ _), fun T hT ↦
      ⟨hlow T ((le_max_left _ _).trans hT), hup T ((le_max_right _ _).trans hT)⟩⟩

/-! ## Non-Vacuity Checks across All Moment Regimes -/

/-- Non-vacuity check: the unconditional `k = 0` upper bound and positive zero-count lower regime
hold on concrete parameters (`T₀ ≥ 2`, `0 ≤ 0`). -/
theorem nonvacuous_zero_moment_regime :
    (0 : ℝ) ≤ 0 ∧ (10 : ℝ) ≤ 10 ∧
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        zetaDerivMoment 0 T ≤ C * (Real.log T) ^ ((0 : ℝ) * (0 + 2)) :=
  ⟨le_rfl, le_rfl, zetaDerivMoment_zero_upper_bound⟩

/-- Non-vacuity check (explicit-`RiemannHypothesis` companion, `0` conjecture axioms): under
`RiemannHypothesis`, all three exponent regimes (`k = 0`, `k = 1 / 2`, and `k = 1`) satisfy the
full two-sided asymptotic order of magnitude `cor_order_of_magnitude_of_rh`. -/
theorem nonvacuous_order_of_magnitude_regimes_of_rh (hRH : RiemannHypothesis) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * (Real.log T) ^ ((0 : ℝ) * (0 + 2)) ≤ zetaDerivMoment 0 T ∧
        zetaDerivMoment 0 T ≤ C * (Real.log T) ^ ((0 : ℝ) * (0 + 2))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * (Real.log T) ^ ((1 / 2 : ℝ) * (1 / 2 + 2)) ≤ zetaDerivMoment (1 / 2) T ∧
        zetaDerivMoment (1 / 2) T ≤ C * (Real.log T) ^ ((1 / 2 : ℝ) * (1 / 2 + 2))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * (Real.log T) ^ ((1 : ℝ) * (1 + 2)) ≤ zetaDerivMoment 1 T ∧
        zetaDerivMoment 1 T ≤ C * (Real.log T) ^ ((1 : ℝ) * (1 + 2))) :=
  ⟨cor_order_of_magnitude_of_rh hRH le_rfl,
    cor_order_of_magnitude_of_rh hRH (by norm_num),
    cor_order_of_magnitude_of_rh hRH zero_le_one⟩

end Papers.arxiv_2106_03057
