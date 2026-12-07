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
public import Papers.arxiv_2106_03057.Prop4MainTerm

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Logarithmic `L`-Sums and Prime-Factor Growth Bounds for Proposition 3.4

This module formalizes coefficient dominance, weighted logarithmic `L`-sum bounds
(`sum_Icc_vonMangoldt_freeCoeff_div_le`, `sum_Icc_vonMangoldtTwo_add_le`), and uniform
prime-factor growth bounds (`exists_T₀_omega_mul_le`) for Proposition 3.4 in
Peng Gao's paper *Sharp lower bounds for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`,
`BoundsDerZetafcn.tex`, Subsection 3.7), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation

/-- Local prime-exponent bound `v_p(n) ≤ Ω(n)`. -/
theorem factorization_le_cardFactors (p n : ℕ) :
    n.factorization p ≤ ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  by_cases hp : p ∈ n.primeFactors
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
  · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
    exact Nat.zero_le _

/-- Submultiplicativity `|freeCoeff α (a * b)| ≤ |freeCoeff α a| * |freeCoeff α b|`. -/
theorem abs_freeCoeff_mul_le (α : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    |freeCoeff α (a * b)| ≤ |freeCoeff α a| * |freeCoeff α b| := by
  rw [freeCoeff_def, freeCoeff_def, freeCoeff_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (mul_ne_zero ha hb)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
    abs_div, abs_div, abs_div, abs_pow, abs_pow, abs_pow,
    abs_of_pos (multFuncG_pos _), abs_of_pos (multFuncG_pos _), abs_of_pos (multFuncG_pos _),
    ArithmeticFunction.cardFactors_mul ha hb, pow_add, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (multFuncG_pos a) (multFuncG_pos b))
    (multFuncG_mul_le ha hb)

/-- Nonnegativity of `freeCoeff α n` when `0 ≤ α`. -/
theorem freeCoeff_nonneg_of_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 0 ≤ freeCoeff α n := by
  rw [freeCoeff_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (pow_nonneg hα _) (multFuncG_pos n).le

/-- Exponential-decay bound `|freeCoeff α n| ≤ 2 ^ (-Ω(n)) * exp (2 |α| ω(n))`. -/
theorem abs_freeCoeff_le_two_neg_exp {α : ℝ} {n : ℕ} (hn : n ≠ 0) :
    |freeCoeff α n| ≤
      (2 : ℝ) ^ (-(ArithmeticFunction.cardFactors n : ℝ)) *
        Real.exp (2 * |α| * (n.primeFactors.card : ℝ)) := by
  have hexp : Real.exp (2 * |α| * (n.primeFactors.card : ℝ)) =
      ∏ _p ∈ n.primeFactors, Real.exp (2 * |α|) := by
    rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [freeCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), abs_div, abs_pow,
    abs_of_pos (multFuncG_pos n), ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum, multFuncG_def,
    ← Finset.prod_div_distrib, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, inv_eq_one_div, ← one_div_pow, ← Finset.prod_pow_eq_pow_sum,
    hexp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ ?_
  set e := n.factorization p
  have heq : |α| ^ e / (e.factorial : ℝ) =
      (1 / 2 : ℝ) ^ e * ((2 * |α|) ^ e / (e.factorial : ℝ)) := by
    rw [mul_pow, one_div, inv_pow, ← mul_div_assoc]; field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (2 * |α|) (by positivity) e)
    (by positivity)

/-- Blockwise dominance `|shortCoeff M k T α n| ≤ |freeCoeff α n|` for `1 < T`. -/
theorem abs_shortCoeff_le_abs_freeCoeff (M : ℕ) {k T : ℝ} (hT : 1 < T) (α : ℝ) (n : ℕ) :
    |shortCoeff M k T α n| ≤ |freeCoeff α n| := by
  rw [shortCoeff_def]; split_ifs with hcond
  · have hcop := blockFactor_pairwiseCoprime (kirilaJ M T) hT n
    have hprod_eq := prod_blockFactor_eq_self' (kirilaJ M T) hT hcond.1 hcond.2
    have hfc : |freeCoeff α n| = ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
        |freeCoeff α (blockFactor j T n)| := by
      nth_rw 1 [← hprod_eq, freeCoeff_prod_of_pairwiseCoprime α _ _ hcop, Finset.abs_prod]
    rw [Finset.abs_prod, hfc]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
    rw [blockCoeff_def, abs_mul, freeCoeff_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (blockFactor_pos j T n).ne')]
    have hi : |blockIndicator k j T (blockFactor j T n)| ≤ 1 := by
      rw [blockIndicator_def]; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  · rw [abs_zero]; exact abs_nonneg _

private lemma sum_prime_log_div_sq_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
      4 * (Real.log 4 + 4) := by
  have hlog4 : 0 < Real.log 4 + 4 := add_pos (Real.log_pos (by norm_num)) (by norm_num)
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [show Finset.Icc 1 0 = ∅ by decide, Finset.filter_empty, Finset.sum_empty]; positivity
  have hmaps : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      Nat.log 2 p ∈ Finset.range (Nat.log 2 N + 1) := fun p hp ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2))
  have hfib : ∀ k : ℕ,
      ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p ↦ Nat.log 2 p = k),
        Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ 2 * (Real.log 4 + 4) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    set F := ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p ↦ Nat.log 2 p = k)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hsub : F ⊆ Finset.Ioc 0 (2 ^ (k + 1)) := fun p hp ↦ by
      obtain ⟨hp1, hlog⟩ := Finset.mem_filter.mp hp
      have hp_pos : 0 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
      exact Finset.mem_Ioc.mpr ⟨hp_pos, (hlog ▸ Nat.lt_pow_succ_log_self one_lt_two p).le⟩
    have hterm : ∀ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ Λ p / (2 : ℝ) ^ (2 * k) := fun p hp ↦ by
      obtain ⟨hp1, hlog⟩ := Finset.mem_filter.mp hp
      have hp_pr := (Finset.mem_filter.mp hp1).2
      have h2k_le : (2 : ℝ) ^ k ≤ p := by
        exact_mod_cast (hlog ▸ Nat.pow_log_le_self 2 hp_pr.ne_zero)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, mul_comm 2 k, pow_mul]
      exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) (by positivity)
        (pow_le_pow_left₀ h2k_pos.le h2k_le 2)
    have hpsi := Chebyshev.psi_le_const_mul_self (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at hpsi
    calc ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ F, Λ p / (2 : ℝ) ^ (2 * k) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ F, Λ p) / (2 : ℝ) ^ (2 * k) := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ Finset.Ioc 0 (2 ^ (k + 1)), Λ p) / (2 : ℝ) ^ (2 * k) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
      _ ≤ ((Real.log 4 + 4) * ((2 ^ (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (2 * k) :=
          div_le_div_of_nonneg_right hpsi (by positivity)
      _ = 2 * (Real.log 4 + 4) * (1 / 2 : ℝ) ^ k := by
          rw [show ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k by push_cast; ring,
            show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [two_mul, pow_add],
            one_div, inv_pow]
          field_simp
  have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 :=
    Nat.rec (by simp) fun n ih ↦ by
      rw [Finset.sum_range_succ']; simp only [pow_zero, pow_succ', ← Finset.mul_sum]; linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ k ∈ Finset.range (Nat.log 2 N + 1),
        ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p ↦ Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range (Nat.log 2 N + 1), 2 * (Real.log 4 + 4) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ hfib k
    _ = 2 * (Real.log 4 + 4) * ∑ k ∈ Finset.range (Nat.log 2 N + 1), (1 / 2 : ℝ) ^ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (Real.log 4 + 4) * 2 :=
        mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
    _ = 4 * (Real.log 4 + 4) := by ring

/-- Weighted von Mangoldt logarithmic sum `∑_{1 ≤ d ≤ N} |freeCoeff α d| Λ(d) / d`. -/
theorem sum_Icc_vonMangoldt_freeCoeff_div_le (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    ∑ d ∈ Finset.Icc 1 N, |freeCoeff α d| * Λ d / (d : ℝ) ≤
      |α| * (Real.log (N : ℝ) + 7) + 4 * (Real.log 4 + 4) * Real.exp (2 * |α|) := by
  have hlog4 : 0 < Real.log 4 + 4 := add_pos (Real.log_pos (by norm_num)) (by norm_num)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
  have hpr : ∑ d ∈ (Finset.Icc 1 N).filter Nat.Prime, |freeCoeff α d| * Λ d / (d : ℝ) ≤
      |α| * (Real.log (N : ℝ) + 7) := by
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    rcases eq_or_lt_of_le hN with rfl | hN2
    · rw [show (Finset.Icc 1 1).filter Nat.Prime = ∅ by decide]; simp
    · have hmert := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
        (by exact_mod_cast hN2 : (2 : ℝ) ≤ N))).2
      rw [← EulerProduct.filter_Icc_one_prime_eq_primesLE, Nat.floor_natCast] at hmert
      have hsum_eq :
          (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, |freeCoeff α p| * Λ p / (p : ℝ)) =
          |α| * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpp := (Finset.mem_filter.mp hp).2
        have hfc1 := freeCoeff_prime_pow α hpp 1
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hfc1
        rw [hfc1, ArithmeticFunction.vonMangoldt_apply_prime hpp]; ring
      rw [hsum_eq]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  have hpp : ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), |freeCoeff α d| * Λ d / (d : ℝ) ≤
      4 * (Real.log 4 + 4) * Real.exp (2 * |α|) := by
    set S_np := ((Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime)).filter IsPrimePow
    have hfilt : (∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime),
          |freeCoeff α d| * Λ d / (d : ℝ)) =
        ∑ d ∈ S_np, |freeCoeff α d| * Λ d / (d : ℝ) := by
      dsimp only [S_np]; nth_rw 2 [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs with h
      · rfl
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, mul_zero, zero_div]
    set P := (Finset.Icc 1 N).filter Nat.Prime
    let powBox := P ×ˢ Finset.Icc 2 (Nat.log 2 N + 1)
    have hmaps : S_np ⊆ powBox.image (fun pe ↦ pe.1 ^ pe.2) := fun d hd ↦ by
      obtain ⟨hd1, hpp_d⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdI, hnp⟩ := Finset.mem_filter.mp hd1
      obtain ⟨p, e, hpr, he, hd_eq⟩ := (isPrimePow_nat_iff d).mp hpp_d
      subst hd_eq
      have he2 : 2 ≤ e := by
        by_contra hlt; obtain rfl : e = 1 := by omega
        rw [pow_one] at hnp; exact hnp hpr
      have hp_le : p ≤ N := (Nat.le_self_pow he.ne' p).trans (Finset.mem_Icc.mp hdI).2
      have he_le : e ≤ Nat.log 2 N + 1 := by
        by_contra hlt
        have h2e : N < 2 ^ e :=
          (Nat.lt_pow_succ_log_self one_lt_two N).trans_le (Nat.pow_le_pow_right two_pos
            (by omega))
        have hpe : N < p ^ e := h2e.trans_le (Nat.pow_le_pow_left hpr.two_le e)
        exact absurd (Finset.mem_Icc.mp hdI).2 (not_le.mpr hpe)
      exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hp_le⟩, hpr⟩,
          Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
    have hinj : Set.InjOn (fun pe : ℕ × ℕ ↦ pe.1 ^ pe.2) (powBox : Set (ℕ × ℕ)) := by
      rintro ⟨p₁, e₁⟩ h1 ⟨p₂, e₂⟩ h2 heq
      dsimp only at h1 h2 heq
      obtain ⟨hp1, he1⟩ := Finset.mem_product.mp h1
      obtain ⟨hp2, _⟩ := Finset.mem_product.mp h2
      have hpr1 := (Finset.mem_filter.mp hp1).2
      have hpr2 := (Finset.mem_filter.mp hp2).2
      have hfac : Finsupp.single p₁ e₁ = Finsupp.single p₂ e₂ := by
        rw [← hpr1.factorization_pow (k := e₁), ← hpr2.factorization_pow (k := e₂), heq]
      have hnz : Finsupp.single p₂ e₂ p₁ ≠ 0 := by
        rw [← hfac, Finsupp.single_eq_same]; have := (Finset.mem_Icc.mp he1).1; omega
      have hp_eq : p₁ = p₂ := by
        by_contra hne; exact hnz (Finsupp.single_eq_of_ne hne)
      subst hp_eq
      have he_eq : e₁ = e₂ := by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f p₁) hfac
        simpa only [Finsupp.single_eq_same] using this
      rw [he_eq]
    have hsum_box : ∑ d ∈ S_np, |freeCoeff α d| * Λ d / (d : ℝ) ≤
        ∑ pe ∈ powBox, |freeCoeff α (pe.1 ^ pe.2)| * Λ (pe.1 ^ pe.2) / ((pe.1 ^ pe.2 : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_image hinj]
    have hprod_eval : ∑ pe ∈ powBox,
          |freeCoeff α (pe.1 ^ pe.2)| * Λ (pe.1 ^ pe.2) / ((pe.1 ^ pe.2 : ℕ) : ℝ) ≤
        ∑ p ∈ P, Real.exp (2 * |α|) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
      dsimp only [powBox]; rw [Finset.sum_product]; refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hpr.two_le
      have hterm_pe : ∀ e ∈ Finset.Icc 2 (Nat.log 2 N + 1),
          |freeCoeff α (p ^ e)| * Λ (p ^ e) / ((p ^ e : ℕ) : ℝ) ≤
            Real.exp (2 * |α|) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (e - 1) := by
        intro e he; have he2 := (Finset.mem_Icc.mp he).1
        have hfac_abs : |(e.factorial : ℝ)| = e.factorial :=
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos e))
        rw [freeCoeff_prime_pow α hpr e, abs_div, abs_pow, hfac_abs,
          ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow]
        have hfc : |α| ^ e / (e.factorial : ℝ) ≤ Real.exp (2 * |α|) * (1 / 2 : ℝ) ^ e := by
          rw [show |α| ^ e / (e.factorial : ℝ) =
              ((2 * |α|) ^ e / (e.factorial : ℝ)) * (1 / 2 : ℝ) ^ e by
            rw [mul_pow, one_div, inv_pow]; field_simp]
          exact mul_le_mul_of_nonneg_right
            (Real.pow_div_factorial_le_exp (2 * |α|) (by positivity) e) (by positivity)
        have hpe : (1 / 2 : ℝ) ^ e / (p : ℝ) ^ e ≤ (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (e - 1) := by
          have he1_sub : e = (e - 1) + 1 := by omega
          have hp_pow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ e := pow_le_pow_right₀ (by linarith) he2
          calc (1 / 2 : ℝ) ^ e / (p : ℝ) ^ e
              ≤ (1 / 2 : ℝ) ^ e / (p : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hp_pow
            _ = (1 / 2 : ℝ) * ((1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (e - 1)) := by
                nth_rw 1 [he1_sub, pow_succ']; ring
            _ ≤ (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (e - 1) := by
                linarith [show 0 ≤ (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (e - 1) by positivity]
        calc (|α| ^ e / (e.factorial : ℝ)) * Real.log (p : ℝ) / (p : ℝ) ^ e
            ≤ (Real.exp (2 * |α|) * (1 / 2 : ℝ) ^ e) * Real.log (p : ℝ) / (p : ℝ) ^ e := by
              gcongr
          _ = Real.exp (2 * |α|) * Real.log (p : ℝ) * ((1 / 2 : ℝ) ^ e / (p : ℝ) ^ e) := by ring
          _ ≤ Real.exp (2 * |α|) * Real.log (p : ℝ) *
                ((1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (e - 1)) := by
              gcongr
          _ = _ := by ring
      have hgeom_tail : ∑ e ∈ Finset.Icc 2 (Nat.log 2 N + 1), (1 / 2 : ℝ) ^ (e - 1) ≤ 1 := by
        have hbij : ∑ e ∈ Finset.Icc 2 (Nat.log 2 N + 1), (1 / 2 : ℝ) ^ (e - 1) =
            ∑ m ∈ Finset.range (Nat.log 2 N), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          refine Finset.sum_bij (fun e _ ↦ e - 2)
            (fun e he ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp he; omega))
            (fun e₁ h1 e₂ h2 h ↦ by
              have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
            (fun m hm ↦ ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega,
              by have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
            (fun e he ↦ by
              have := Finset.mem_Icc.mp he
              rw [show e - 1 = (e - 2) + 1 by omega, pow_succ'])
        have hsum_half : ∀ M : ℕ, ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m ≤ 2 :=
          Nat.rec (by simp) fun n ih ↦ by
            rw [Finset.sum_range_succ']; simp only [pow_zero, pow_succ', ← Finset.mul_sum]; linarith
        rw [hbij, ← Finset.mul_sum]; linarith [hsum_half (Nat.log 2 N)]
      calc ∑ e ∈ Finset.Icc 2 (Nat.log 2 N + 1),
            |freeCoeff α (p ^ e)| * Λ (p ^ e) / ((p ^ e : ℕ) : ℝ)
          ≤ ∑ e ∈ Finset.Icc 2 (Nat.log 2 N + 1),
              Real.exp (2 * |α|) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (e - 1) :=
            Finset.sum_le_sum hterm_pe
        _ = Real.exp (2 * |α|) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) *
              ∑ e ∈ Finset.Icc 2 (Nat.log 2 N + 1), (1 / 2 : ℝ) ^ (e - 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (2 * |α|) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hgeom_tail (mul_nonneg (Real.exp_pos _).le
              (div_nonneg (Real.log_natCast_nonneg p) (by positivity)))
        _ = Real.exp (2 * |α|) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := mul_one _
    calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), |freeCoeff α d| * Λ d / (d : ℝ)
        = ∑ d ∈ S_np, |freeCoeff α d| * Λ d / (d : ℝ) := hfilt
      _ ≤ ∑ pe ∈ powBox,
            |freeCoeff α (pe.1 ^ pe.2)| * Λ (pe.1 ^ pe.2) / ((pe.1 ^ pe.2 : ℕ) : ℝ) := hsum_box
      _ ≤ ∑ p ∈ P, Real.exp (2 * |α|) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := hprod_eval
      _ = Real.exp (2 * |α|) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (2 * |α|) * (4 * (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left (sum_prime_log_div_sq_le N) (Real.exp_pos _).le
      _ = 4 * (Real.log 4 + 4) * Real.exp (2 * |α|) := by ring
  linarith

/-- Submultiplicative bilinear bound on `∑_{2 ≤ L ≤ N} w(L) (Λ₂(L) + Λ(L) log T) / L`. -/
theorem sum_Icc_vonMangoldtTwo_add_le {N : ℕ} {T : ℝ} (hNT : (N : ℝ) ≤ T) (hT1 : 1 ≤ T)
    (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hwmul : ∀ a b, a ≠ 0 → b ≠ 0 → w (a * b) ≤ w a * w b) :
    ∑ L ∈ Finset.Icc 2 N, w L * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 N, w d * Λ d / (d : ℝ)) ^ 2 +
        2 * Real.log T * (∑ d ∈ Finset.Icc 1 N, w d * Λ d / (d : ℝ)) := by
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  set S := ∑ d ∈ Finset.Icc 1 N, w d * Λ d / (d : ℝ)
  have hterm : ∀ L ∈ Finset.Icc 2 N, w L * (vonMangoldtTwo L + Λ L * Real.log T) / (L : ℝ) ≤
      (∑ d ∈ L.divisors, (w d * Λ d / (d : ℝ)) * (w (L / d) * Λ (L / d) / ((L / d : ℕ) : ℝ))) +
        2 * Real.log T * (w L * Λ L / (L : ℝ)) := fun L hL ↦ by
    obtain ⟨hL2, hLN⟩ := Finset.mem_Icc.mp hL
    have hL0 : L ≠ 0 := by omega
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have hlogL : Real.log (L : ℝ) ≤ Real.log T :=
      Real.log_le_log hL_pos ((Nat.cast_le.mpr hLN).trans hNT)
    rw [vonMangoldtTwo_eq_add]
    have hpart1 : w L * (∑ d ∈ L.divisors, Λ d * Λ (L / d)) / (L : ℝ) ≤
        ∑ d ∈ L.divisors, (w d * Λ d / (d : ℝ)) * (w (L / d) * Λ (L / d) / ((L / d : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_le_sum fun d hd ↦ ?_
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hd0 := ne_zero_of_dvd_ne_zero hL0 hdvd
      have hq0 := (Nat.div_ne_zero_iff_of_dvd hdvd).mpr ⟨hL0, hd0⟩
      have hmul_eq : d * (L / d) = L := Nat.mul_div_cancel' hdvd
      have hL_cast : (L : ℝ) = (d : ℝ) * ((L / d : ℕ) : ℝ) := by exact_mod_cast hmul_eq.symm
      rw [show w L * (Λ d * Λ (L / d)) / (L : ℝ) =
          w (d * (L / d)) * (Λ d / (d : ℝ) * (Λ (L / d) / ((L / d : ℕ) : ℝ))) by
        rw [hmul_eq, hL_cast]; ring]
      exact (mul_le_mul_of_nonneg_right (hwmul d (L / d) hd0 hq0) (mul_nonneg
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)))).trans_eq (by ring)
    have hpart2 : w L * (Λ L * Real.log (L : ℝ) + Λ L * Real.log T) / (L : ℝ) ≤
        2 * Real.log T * (w L * Λ L / (L : ℝ)) := calc
      _ ≤ w L * (Λ L * Real.log T + Λ L * Real.log T) / (L : ℝ) := by
          gcongr; exact hw0 L
      _ = 2 * Real.log T * (w L * Λ L / (L : ℝ)) := by ring
    calc w L * ((∑ d ∈ L.divisors, Λ d * Λ (L / d)) + Λ L * Real.log (L : ℝ) +
            Λ L * Real.log T) / (L : ℝ)
        = w L * (∑ d ∈ L.divisors, Λ d * Λ (L / d)) / (L : ℝ) +
            w L * (Λ L * Real.log (L : ℝ) + Λ L * Real.log T) / (L : ℝ) := by ring
      _ ≤ _ := add_le_add hpart1 hpart2
  have hfib_le : ∑ L ∈ Finset.Icc 2 N, ∑ d ∈ L.divisors,
        (w d * Λ d / (d : ℝ)) * (w (L / d) * Λ (L / d) / ((L / d : ℕ) : ℝ)) ≤ S ^ 2 := by
    let g : ℕ → ℝ := fun n ↦ w n * Λ n / (n : ℝ)
    have hg0 : ∀ n, 0 ≤ g n := fun n ↦
      div_nonneg (mul_nonneg (hw0 n) ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg n)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 N : Set ℕ) Nat.divisorsAntidiagonal :=
      fun L₁ _ L₂ _ hne ↦ Finset.disjoint_left.mpr fun ab h1 h2 ↦
        hne ((Nat.mem_divisorsAntidiagonal.mp h1).1.symm.trans
          (Nat.mem_divisorsAntidiagonal.mp h2).1)
    have hsub : (Finset.Icc 2 N).biUnion Nat.divisorsAntidiagonal ⊆
        Finset.Icc 1 N ×ˢ Finset.Icc 1 N := fun ab hab ↦ by
      obtain ⟨L, hL, hmem⟩ := Finset.mem_biUnion.mp hab
      obtain ⟨hmul, hL0⟩ := Nat.mem_divisorsAntidiagonal.mp hmem
      have hLN := (Finset.mem_Icc.mp hL).2
      have ha1 : 1 ≤ ab.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hmul.symm ▸ hL0))
      have hb1 : 1 ≤ ab.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmul.symm ▸ hL0))
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, (Nat.le_mul_of_pos_right _ hb1).trans (hmul.symm ▸ hLN)⟩,
         Finset.mem_Icc.mpr ⟨hb1, (Nat.le_mul_of_pos_left _ ha1).trans (hmul.symm ▸ hLN)⟩⟩
    calc ∑ L ∈ Finset.Icc 2 N, ∑ d ∈ L.divisors, g d * g (L / d)
        = ∑ L ∈ Finset.Icc 2 N, ∑ ab ∈ Nat.divisorsAntidiagonal L, g ab.1 * g ab.2 :=
          Finset.sum_congr rfl fun L _ ↦ (Nat.sum_divisorsAntidiagonal fun a b ↦ g a * g b).symm
      _ = ∑ ab ∈ (Finset.Icc 2 N).biUnion Nat.divisorsAntidiagonal, g ab.1 * g ab.2 :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, g ab.1 * g ab.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (hg0 _) (hg0 _)
      _ = S ^ 2 := by rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hlin_le : ∑ L ∈ Finset.Icc 2 N, 2 * Real.log T * (w L * Λ L / (L : ℝ)) ≤
      2 * Real.log T * S := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (by decide)) fun _ _ _ ↦
        div_nonneg (mul_nonneg (hw0 _) ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg _))
      (by positivity)
  exact (Finset.sum_le_sum hterm).trans
    ((Finset.sum_add_distrib.le).trans_eq rfl |>.trans (add_le_add hfib_le hlin_le))

/-- Uniform prime-factor count bound `max |k - 1| k * ω(n) ≤ (1 / 32) * log T` for `n ≤ T`. -/
theorem exists_T₀_omega_mul_le (k : ℝ) (hk : 0 < k) :
    ∃ T₁ ≥ (2 : ℝ), ∀ {T : ℝ}, T₁ ≤ T → ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) ≤ T →
      max |k - 1| k * (n.primeFactors.card : ℝ) ≤ (1 / 32 : ℝ) * Real.log T := by
  obtain ⟨Cω, hCω, hω⟩ := exists_card_primeFactors_le_div_log_log
  set K₀ := max |k - 1| k
  have hK0 : 0 < K₀ := lt_of_lt_of_le hk (le_max_right _ _)
  set L₀ : ℝ := max (Real.exp 10)
    (max (64 * K₀ / Real.log 2) ((64 * K₀ * (1 + 2 * Cω / 10)) ^ 2))
  have hL0_pos : 0 < L₀ := lt_of_lt_of_le (Real.exp_pos 10) (le_max_left _ _)
  have hL0_2 : Real.exp (Real.exp 10) ≤ Real.exp L₀ :=
    Real.exp_le_exp.mpr (le_max_left _ _)
  have hL0_4 : 64 * K₀ * (1 + 2 * Cω / 10) ≤ L₀ := by
    have h1 : 1 ≤ Real.sqrt L₀ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt
        ((by linarith [Real.add_one_le_exp (10 : ℝ)] : (1 : ℝ) ≤ Real.exp 10).trans
          (le_max_left _ _))
    have h2 : 64 * K₀ * (1 + 2 * Cω / 10) ≤ Real.sqrt L₀ :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans (le_max_right _ _))
    have hsq : Real.sqrt L₀ * Real.sqrt L₀ = L₀ := Real.mul_self_sqrt hL0_pos.le
    nlinarith [Real.sqrt_nonneg L₀]
  refine ⟨Real.exp (Real.exp L₀), ?_, fun {T} hT {n} hn1 hnT ↦ ?_⟩
  · have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact h2e.trans (Real.exp_le_exp.mpr (Real.one_le_exp hL0_pos.le))
  have hlogT : Real.exp L₀ ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos L₀) hlogT
  have hLL : L₀ ≤ Real.log (Real.log T) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT
  have hLL10 : 10 ≤ Real.log (Real.log T) :=
    (by linarith [Real.add_one_le_exp (10 : ℝ)] : (10 : ℝ) ≤ Real.exp 10).trans
      ((le_max_left _ _).trans hLL)
  have hsqrt_le : Real.sqrt (Real.log T) ≤ Real.log T / L₀ := by
    have hLL_le_sq : L₀ ^ 2 ≤ Real.log T := calc
      L₀ ^ 2 ≤ (Real.log (Real.log T)) ^ 2 := pow_le_pow_left₀ hL0_pos.le hLL 2
      _ ≤ (Real.log (Real.log T)) ^ 4 / 24 := by
          have : 10 ≤ Real.log (Real.log T) := hLL10
          have : (24 : ℝ) ≤ (Real.log (Real.log T)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (Real.log (Real.log T))]
      _ ≤ Real.exp (Real.log (Real.log T)) := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.log (Real.log T) by linarith) 5
          have hsingle : (Real.log (Real.log T)) ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
              ∑ i ∈ Finset.range 5, (Real.log (Real.log T)) ^ i / (i.factorial : ℝ) :=
            Finset.single_le_sum (f := fun i : ℕ ↦ (Real.log (Real.log T)) ^ i / (i.factorial : ℝ))
              (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
          have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
          linarith
      _ = Real.log T := Real.exp_log hlogT_pos
    rw [le_div_iff₀ hL0_pos]
    exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hLL_le_sq)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hlogT_pos.le)
  rcases le_or_gt (Real.log (n : ℝ)) (Real.sqrt (Real.log T)) with hsm | hbg
  · have h2pow : (2 : ℝ) ^ n.primeFactors.card ≤ n := by
      exact_mod_cast ((Finset.prod_const 2).symm.le.trans
        (Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)).trans
        (Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n))
    have hlog_2pow : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) h2pow
    have h64 : 64 * K₀ / Real.log 2 ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hcoef_le : K₀ / (Real.log 2 * L₀) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (mul_pos hlog2 hL0_pos) (by norm_num)]
      nlinarith [div_le_iff₀ hlog2 |>.mp h64]
    calc K₀ * (n.primeFactors.card : ℝ)
        ≤ (K₀ / Real.log 2) * Real.sqrt (Real.log T) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
          nlinarith [hlog_2pow.trans hsm]
      _ ≤ (K₀ / Real.log 2) * (Real.log T / L₀) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (K₀ / (Real.log 2 * L₀)) * Real.log T := by ring
      _ ≤ (1 / 64 : ℝ) * Real.log T := mul_le_mul_of_nonneg_right hcoef_le hlogT_pos.le
      _ ≤ (1 / 32 : ℝ) * Real.log T := by linarith [hlogT_pos]
  · have hn_sqrt_ge : Real.exp (Real.sqrt (Real.log T)) < (n : ℝ) := by
      nth_rw 1 [← Real.exp_log (Nat.cast_pos.mpr hn1)]; exact Real.exp_lt_exp.mpr hbg
    have hlog_ge_e1 : Real.exp 1 ≤ Real.sqrt (Real.log T) := by
      have he2 : (Real.exp 1) ^ 2 ≤ Real.exp (Real.exp 10) := by
        rw [← Real.exp_nat_mul]; push_cast
        exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (10 : ℝ)])
      exact Real.le_sqrt_of_sq_le (he2.trans (hL0_2.trans hlogT))
    have hn3 : 3 ≤ n := by
      have he1 : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        linarith [Real.add_one_le_exp (Real.exp 1), Real.exp_le_exp.mpr h1]
      have h3n : (3 : ℝ) < (n : ℝ) := he1.trans_lt ((Real.exp_le_exp.mpr hlog_ge_e1).trans_lt
        hn_sqrt_ge)
      by_contra hlt; exact absurd h3n (not_lt.mpr (by exact_mod_cast (by omega : n ≤ 3)))
    have hlln : Real.log (Real.log T) / 2 ≤ Real.log (Real.log (n : ℝ)) := by
      have := Real.log_le_log (Real.sqrt_pos.mpr hlogT_pos) hbg.le
      rwa [Real.sqrt_eq_rpow, Real.log_rpow hlogT_pos, one_div_mul_eq_div] at this
    have hlln10 : 5 ≤ Real.log (Real.log (n : ℝ)) := by linarith
    have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hlogn : Real.log (n : ℝ) ≤ Real.log T := Real.log_le_log (Nat.cast_pos.mpr hn1) hnT
    have hC1 : 1 + Cω / Real.log (Real.log (n : ℝ)) ≤ 1 + 2 * Cω / 10 := by
      have : Cω / Real.log (Real.log (n : ℝ)) ≤ Cω / 5 :=
        div_le_div_of_nonneg_left hCω.le (by norm_num) hlln10
      linarith
    have hcard : (n.primeFactors.card : ℝ) ≤
        2 * (Real.log T / Real.log (Real.log T)) * (1 + 2 * Cω / 10) := by
      have hratio : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
          2 * (Real.log T / Real.log (Real.log T)) := by
        have h1 : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
            Real.log T / Real.log (Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hlogn hlln_pos.le
        have h2 : Real.log T / Real.log (Real.log (n : ℝ)) ≤
            Real.log T / (Real.log (Real.log T) / 2) :=
          div_le_div_of_nonneg_left hlogT_pos.le (by positivity) hlln
        exact h1.trans (h2.trans_eq (by ring))
      exact (hω n hn3).trans (mul_le_mul hratio hC1 (by positivity) (by positivity))
    have hdiv_le : 2 * K₀ * (1 + 2 * Cω / 10) / Real.log (Real.log T) ≤ 1 / 32 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log (Real.log T))]
      linarith [hL0_4, hLL]
    calc K₀ * (n.primeFactors.card : ℝ)
        ≤ (2 * K₀ * (1 + 2 * Cω / 10) / Real.log (Real.log T)) * Real.log T := by
          have : K₀ * (n.primeFactors.card : ℝ) ≤
              K₀ * (2 * (Real.log T / Real.log (Real.log T)) * (1 + 2 * Cω / 10)) :=
            mul_le_mul_of_nonneg_left hcard hK0.le
          exact this.trans_eq (by ring)
      _ ≤ (1 / 32 : ℝ) * Real.log T := mul_le_mul_of_nonneg_right hdiv_le hlogT_pos.le

end Papers.arxiv_2106_03057
