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

import Mathlib.NumberTheory.Chebyshev

/-!
# Block-Factored Off-Diagonal Sums for Proposition 3.4

This module proves the vanishing of `Λ` and `Λ₂` on integers with at least three distinct prime
factors, the unweighted logarithmic sum bound `sum_Icc_vonMangoldt_div_le`, and the block
factorization of the inner `(N₀, d)` off-diagonal sum into `∏ j, blockOffDiag k j T L_j`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction
open RiemannZeta.DerivativeMoments

/-! ## Section 1: Logarithmic Weight Support and Unweighted `L`-Sums -/

/-- Vanishing of `Λ L` whenever `L` has at least three distinct prime factors. -/
theorem vonMangoldt_eq_zero_of_two_lt_card {L : ℕ} (hcard : 2 < L.primeFactors.card) :
    Λ L = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro hpp
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff L).mp hpp
  rw [Nat.primeFactors_pow _ he.ne', hp.primeFactors, Finset.card_singleton] at hcard
  omega

/-- Vanishing of `Λ₂ L` whenever `L` has at least three distinct prime factors. -/
theorem vonMangoldtTwo_eq_zero_of_two_lt_card {L : ℕ} (hcard : 2 < L.primeFactors.card) :
    vonMangoldtTwo L = 0 := by
  rw [vonMangoldtTwo_eq_add, vonMangoldt_eq_zero_of_two_lt_card hcard, zero_mul, add_zero]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  by_cases hd_pp : IsPrimePow d <;> by_cases hq_pp : IsPrimePow (L / d)
  · exfalso
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff d).mp hd_pp
    obtain ⟨q, b, hq, hb, hqb⟩ := (isPrimePow_nat_iff (L / p ^ a)).mp hq_pp
    have hL_eq : L = p ^ a * q ^ b := by
      rw [hqb, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    have hsub : L.primeFactors ⊆ {p, q} := fun r hr ↦ by
      rw [hL_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
        Finset.mem_union] at hr
      rcases hr with hrp | hrq
      · rw [Nat.primeFactors_pow _ ha.ne', hp.primeFactors, Finset.mem_singleton] at hrp
        exact hrp ▸ Finset.mem_insert_self p {q}
      · rw [Nat.primeFactors_pow _ hb.ne', hq.primeFactors, Finset.mem_singleton] at hrq
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hrq)
    have hle : L.primeFactors.card ≤ ({p, q} : Finset ℕ).card := Finset.card_le_card hsub
    have hpq : ({p, q} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hq_pp, mul_zero]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd_pp, zero_mul]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd_pp, zero_mul]

/-- Unweighted logarithmic sum bound `∑_{1 ≤ d ≤ N} Λ(d) / d ≪ log N + 1`. -/
theorem sum_Icc_vonMangoldt_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ) ≤
      2 * (Real.log 4 + 4) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
  have hlog4 : 0 < Real.log 4 + 4 := add_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hmaps : ∀ d ∈ Finset.Icc 1 N, Nat.log 2 d ∈ Finset.range (Nat.log 2 N + 1) := fun d hd ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Icc.mp hd).2))
  have hfib : ∀ m : ℕ,
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ Nat.log 2 d = m), Λ d / (d : ℝ) ≤
        2 * (Real.log 4 + 4) := fun m ↦ by
    set F := (Finset.Icc 1 N).filter (fun d ↦ Nat.log 2 d = m)
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsub : F ⊆ Finset.Ioc 0 (2 ^ (m + 1)) := fun d hd ↦ by
      have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdm := (Finset.mem_filter.mp hd).2
      exact Finset.mem_Ioc.mpr ⟨hd1, (hdm ▸ Nat.lt_pow_succ_log_self one_lt_two d).le⟩
    have hterm : ∀ d ∈ F, Λ d / (d : ℝ) ≤ Λ d / (2 : ℝ) ^ m := fun d hd ↦ by
      have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdm := (Finset.mem_filter.mp hd).2
      have h2m_le : (2 : ℝ) ^ m ≤ d := by
        exact_mod_cast (hdm ▸ Nat.pow_log_le_self 2 (Nat.ne_of_gt hd1))
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg h2m_pos h2m_le
    have hpsi := Chebyshev.psi_le_const_mul_self (x := ((2 ^ (m + 1) : ℕ) : ℝ)) (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at hpsi
    calc ∑ d ∈ F, Λ d / (d : ℝ) ≤ ∑ d ∈ F, Λ d / (2 : ℝ) ^ m := Finset.sum_le_sum hterm
      _ = (∑ d ∈ F, Λ d) / (2 : ℝ) ^ m := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ d ∈ Finset.Ioc 0 (2 ^ (m + 1)), Λ d) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) h2m_pos.le
      _ ≤ ((Real.log 4 + 4) * ((2 ^ (m + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right hpsi h2m_pos.le
      _ = 2 * (Real.log 4 + 4) := by
          rw [show ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m by push_cast; ring]
          field_simp [h2m_pos.ne']
  have hlog_le : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have h2 : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    exact (le_div_iff₀ hlog2).mpr hl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ m ∈ Finset.range (Nat.log 2 N + 1),
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ Nat.log 2 d = m), Λ d / (d : ℝ)
      ≤ ∑ _ ∈ Finset.range (Nat.log 2 N + 1), 2 * (Real.log 4 + 4) :=
        Finset.sum_le_sum fun m _ ↦ hfib m
    _ = 2 * (Real.log 4 + 4) * ((Nat.log 2 N : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]; push_cast; rfl
    _ ≤ 2 * (Real.log 4 + 4) * (Real.log (N : ℝ) / Real.log 2 + 1) := by gcongr

/-! ## Section 2: Block Factorization of the Off-Diagonal `(N₀, d)` Sum -/

private lemma blockFactor_mul' {j : ℕ} {T : ℝ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    blockFactor j T (a * b) = blockFactor j T a * blockFactor j T b := by
  refine Nat.factorization_inj (blockFactor_pos j T (a * b)).ne'
    (mul_ne_zero (blockFactor_pos j T a).ne' (blockFactor_pos j T b).ne') ?_
  ext q
  rw [Nat.factorization_mul (blockFactor_pos j T a).ne' (blockFactor_pos j T b).ne',
    Finsupp.coe_add, Pi.add_apply, blockFactor_factorization, blockFactor_factorization,
    blockFactor_factorization, Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> simp

private lemma blockFactor_dvd' {j : ℕ} {T : ℝ} {n : ℕ} (hn : n ≠ 0) :
    blockFactor j T n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (blockFactor_pos j T n).ne' hn]
  intro q; rw [blockFactor_factorization]; split_ifs <;> simp

/-- Vanishing of the inner `(N₀, d)` off-diagonal sum when `L` has a prime outside `P_J`. -/
theorem offDiag_L_sum_eq_zero_of_not_smooth {M : ℕ} {k T : ℝ} {L : ℕ}
    (hnot : ¬ ∀ p ∈ L.primeFactors,
      p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T)) :
    ∑ N₀ ∈ (Finset.Icc 1 ⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊).filter
        (Nat.Coprime L),
      ((vonMangoldtTwo L + Λ L * Real.log T) / ((L : ℝ) * (N₀ : ℝ))) *
        ‖∑ d ∈ Finset.Icc 1 (min
              (⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊ / L)
              (⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊ / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) *
              (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ = 0 := by
  have hL0 : L ≠ 0 := by
    intro h0; subst h0; exact hnot fun _ hp ↦ absurd hp (by simp)
  refine Finset.sum_eq_zero fun N₀ _ ↦ ?_
  have hzero : ∀ d ∈ Finset.Icc 1 (min
        (⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊ / L)
        (⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊ / N₀)),
      (shortCoeff M k T (k - 1) (d * L) : ℂ) * (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ) =
        0 := fun d hd ↦ by
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
    have hsc : shortCoeff M k T (k - 1) (d * L) = 0 := by
      rw [shortCoeff_def]; split_ifs with hc
      · exfalso; exact hnot fun p hp ↦ hc.2 p (Nat.primeFactors_mul hd0 hL0 ▸
          Finset.mem_union_right _ hp)
      · rfl
    simp [hsc]
  rw [Finset.sum_eq_zero hzero, norm_zero, mul_zero]

/-- Block factorization of the inner `(N₀, d)` sum into `∏_{j=1}^J blockOffDiag k j T L_j`. -/
theorem offDiag_L_sum_le_prod_blockOffDiag {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) {L : ℕ} (hL0 : L ≠ 0)
    (hLP : ∀ p ∈ L.primeFactors, p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T)) :
    ∑ N₀ ∈ (Finset.Icc 1 ⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊).filter
        (Nat.Coprime L),
      (1 / (N₀ : ℝ)) *
        ‖∑ d ∈ Finset.Icc 1 (min
              (⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊ / L)
              (⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊ / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) *
              (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ ≤
      ∏ j ∈ Finset.Icc 1 (kirilaJ M T), blockOffDiag k j T (blockFactor j T L) := by
  set E := 40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)
  set N_len := ⌊T ^ E⌋₊
  set J := kirilaJ M T
  set P_J := (Finset.Icc 1 J).biUnion (primeBlock · T)
  set B : ℕ → ℕ := fun j ↦ ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T
  obtain ⟨hT1, _⟩ := prod_block_bound_le hk hM hT
  have hterm_N₀ : ∀ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
      (1 / (N₀ : ℝ)) *
        ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) *
              (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ ≤
      if N₀ ≠ 0 ∧ ∀ p ∈ N₀.primeFactors, p ∈ P_J then
        ∏ j ∈ Finset.Icc 1 J,
          if (∀ p ∈ (blockFactor j T N₀).primeFactors, p ∈ primeBlock j T) ∧
              Nat.Coprime (blockFactor j T L) (blockFactor j T N₀) ∧
              ArithmeticFunction.cardFactors (blockFactor j T N₀) ≤ blockDeg k j T then
            (1 / (blockFactor j T N₀ : ℝ)) *
              |∑ d_j ∈ Finset.Icc 1 (B j),
                blockCoeff k j T (k - 1) (d_j * blockFactor j T L) *
                  blockCoeff k j T k (d_j * blockFactor j T N₀) / (d_j : ℝ)|
          else 0
      else 0 := fun N₀ hN₀ ↦ by
    obtain ⟨hN₀_Icc, hcop⟩ := Finset.mem_filter.mp hN₀
    have hN₀_pos : 0 < N₀ := (Finset.mem_Icc.mp hN₀_Icc).1
    have hN₀_ne : N₀ ≠ 0 := hN₀_pos.ne'
    by_cases hN₀_sm : ∀ p ∈ N₀.primeFactors, p ∈ P_J
    · have hcond_N₀ : N₀ ≠ 0 ∧ ∀ p ∈ N₀.primeFactors, p ∈ P_J := ⟨hN₀_ne, hN₀_sm⟩
      rw [ite_eq_left_iff.mpr (absurd hcond_N₀)]
      have hd_ext :
          (∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
              (shortCoeff M k T (k - 1) (d * L) : ℂ) *
                (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)) =
          ((∑ d ∈ Finset.Icc 1 N_len,
              shortCoeff M k T (k - 1) (d * L) * shortCoeff M k T k (d * N₀) / (d : ℝ) : ℝ) :
                ℂ) := by
        push_cast
        have hsub : Finset.Icc 1 (min (N_len / L) (N_len / N₀)) ⊆ Finset.Icc 1 N_len :=
          Finset.Icc_subset_Icc_right (min_le_of_right_le (Nat.div_le_self _ _))
        refine Finset.sum_subset hsub fun d hd hnot ↦ ?_
        have hd1 := (Finset.mem_Icc.mp hd).1
        rw [Finset.mem_Icc, not_and, not_le] at hnot
        rcases min_lt_iff.mp (hnot hd1) with hL_lt | hN_lt
        · have h1 : N_len < d * L := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hL0)] at hL_lt; linarith
          have hgt : T ^ E < ((d * L : ℕ) : ℝ) := Nat.lt_of_floor_lt (by exact_mod_cast h1)
          simp [shortCoeff_eq_zero_of_gt hk hM hT hgt]
        · have h1 : N_len < d * N₀ := by
            rw [Nat.div_lt_iff_lt_mul hN₀_pos] at hN_lt; linarith
          have hgt : T ^ E < ((d * N₀ : ℕ) : ℝ) := Nat.lt_of_floor_lt (by exact_mod_cast h1)
          simp [shortCoeff_eq_zero_of_gt hk hM hT hgt]
      rw [hd_ext, Complex.norm_real, Real.norm_eq_abs]
      let f_d : ℕ → ℕ → ℝ := fun j d_j ↦
        blockCoeff k j T (k - 1) (d_j * blockFactor j T L) *
          blockCoeff k j T k (d_j * blockFactor j T N₀) / (d_j : ℝ)
      have hf_d_supp : ∀ j ∈ Finset.Icc 1 J, ∀ d_j : ℕ, f_d j d_j ≠ 0 →
          d_j ≠ 0 ∧ (∀ p ∈ d_j.primeFactors, p ∈ primeBlock j T) ∧ d_j ≤ B j :=
        fun j _ d_j hne ↦ by
        dsimp only [f_d] at hne
        have hbc1 : blockCoeff k j T (k - 1) (d_j * blockFactor j T L) ≠ 0 := fun h0 ↦ by
          simp [h0] at hne
        have hind : blockIndicator k j T (d_j * blockFactor j T L) ≠ 0 := fun h0 ↦ by
          simp [blockCoeff_def, h0] at hbc1
        rw [blockIndicator_def] at hind; split_ifs at hind with hc
        · have hd0 : d_j ≠ 0 := left_ne_zero_of_mul hc.1
          have hdP : ∀ p ∈ d_j.primeFactors, p ∈ primeBlock j T := fun p hp ↦
            hc.2.1 p (Nat.primeFactors_mul hd0 (blockFactor_pos j T L).ne' ▸
              Finset.mem_union_left _ hp)
          have hd_le : d_j ≤ B j := by
            by_contra hgt
            exact hbc1 (blockCoeff_eq_zero_of_gt hT1
              ((not_le.mp hgt).trans_le (Nat.le_mul_of_pos_right d_j (blockFactor_pos j T L))))
          exact ⟨hd0, hdP, hd_le⟩
        · exact absurd rfl hind
      have hd_factor :
          (∑ d ∈ Finset.Icc 1 N_len,
              shortCoeff M k T (k - 1) (d * L) * shortCoeff M k T k (d * N₀) / (d : ℝ)) =
            ∏ j ∈ Finset.Icc 1 J, ∑ d_j ∈ Finset.Icc 1 (B j), f_d j d_j := by
        rw [← sum_Icc_blockFactor_eq_prod hk hM hT f_d hf_d_supp]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
        split_ifs with hsm
        · have hdL_sm : (d * L) ≠ 0 ∧ ∀ p ∈ (d * L).primeFactors, p ∈ P_J :=
            ⟨mul_ne_zero hd0 hL0, fun p hp ↦ by
              rw [Nat.primeFactors_mul hd0 hL0, Finset.mem_union] at hp
              exact hp.elim (hsm.2 p) (hLP p)⟩
          have hdN_sm : (d * N₀) ≠ 0 ∧ ∀ p ∈ (d * N₀).primeFactors, p ∈ P_J :=
            ⟨mul_ne_zero hd0 hN₀_ne, fun p hp ↦ by
              rw [Nat.primeFactors_mul hd0 hN₀_ne, Finset.mem_union] at hp
              exact hp.elim (hsm.2 p) (hN₀_sm p)⟩
          have hsc1 : shortCoeff M k T (k - 1) (d * L) =
              ∏ j ∈ Finset.Icc 1 J,
                blockCoeff k j T (k - 1) (blockFactor j T d * blockFactor j T L) := by
            rw [shortCoeff_def, ite_eq_left_iff.mpr (absurd hdL_sm)]
            exact Finset.prod_congr rfl fun j _ ↦ by rw [blockFactor_mul' hd0 hL0]
          have hsc2 : shortCoeff M k T k (d * N₀) =
              ∏ j ∈ Finset.Icc 1 J,
                blockCoeff k j T k (blockFactor j T d * blockFactor j T N₀) := by
            rw [shortCoeff_def, ite_eq_left_iff.mpr (absurd hdN_sm)]
            exact Finset.prod_congr rfl fun j _ ↦ by rw [blockFactor_mul' hd0 hN₀_ne]
          have hd_cast : (d : ℝ) = ∏ j ∈ Finset.Icc 1 J, (blockFactor j T d : ℝ) := by
            nth_rw 1 [← prod_blockFactor_eq_self' J hT1 hsm.1 hsm.2, Nat.cast_prod]
          rw [hsc1, hsc2, hd_cast, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        · have hsc0 : shortCoeff M k T (k - 1) (d * L) = 0 := by
            rw [shortCoeff_def]; split_ifs with hc
            · exfalso; refine hsm ⟨hd0, fun p hp ↦ hc.2 p (Nat.primeFactors_mul hd0 hL0 ▸
                Finset.mem_union_left _ hp)⟩
            · rfl
          simp [hsc0]
      rw [hd_factor, Finset.abs_prod]
      by_cases hprod_z : ∏ j ∈ Finset.Icc 1 J, |∑ d_j ∈ Finset.Icc 1 (B j), f_d j d_j| = 0
      · rw [hprod_z, mul_zero]
        exact Finset.prod_nonneg fun j _ ↦ by split_ifs <;> positivity
      · have hgood : ∀ j ∈ Finset.Icc 1 J,
            (∀ p ∈ (blockFactor j T N₀).primeFactors, p ∈ primeBlock j T) ∧
            Nat.Coprime (blockFactor j T L) (blockFactor j T N₀) ∧
            ArithmeticFunction.cardFactors (blockFactor j T N₀) ≤ blockDeg k j T := fun j hj ↦ by
          have hj_ne : ∑ d_j ∈ Finset.Icc 1 (B j), f_d j d_j ≠ 0 :=
            abs_ne_zero.mp (Finset.prod_ne_zero_iff.mp hprod_z j hj)
          obtain ⟨d_j, _, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj_ne
          have hbc2 : blockCoeff k j T k (d_j * blockFactor j T N₀) ≠ 0 := fun h0 ↦ by
            dsimp only [f_d] at hd_ne; simp [h0] at hd_ne
          have hind2 : blockIndicator k j T (d_j * blockFactor j T N₀) ≠ 0 := fun h0 ↦ by
            simp [blockCoeff_def, h0] at hbc2
          rw [blockIndicator_def] at hind2; split_ifs at hind2 with hc2
          · have hd_j0 : d_j ≠ 0 := left_ne_zero_of_mul hc2.1
            have hOm_le :
                ArithmeticFunction.cardFactors (blockFactor j T N₀) ≤ blockDeg k j T := by
              have h1 := hc2.2.2
              rw [ArithmeticFunction.cardFactors_mul hd_j0 (blockFactor_pos j T N₀).ne'] at h1
              omega
            refine ⟨fun p hp ↦ ?_,
              (hcop.coprime_dvd_left (blockFactor_dvd' hL0)).coprime_dvd_right
                (blockFactor_dvd' hN₀_ne), hOm_le⟩
            have hfac := Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp)
            rw [blockFactor_factorization] at hfac
            by_contra hnot; simp [hnot] at hfac
          · exact absurd rfl hind2
        have hN₀_cast : (1 / (N₀ : ℝ)) =
            ∏ j ∈ Finset.Icc 1 J, (1 / (blockFactor j T N₀ : ℝ)) := by
          nth_rw 1 [← prod_blockFactor_eq_self' J hT1 hN₀_ne hN₀_sm, Nat.cast_prod,
            Finset.prod_div_distrib, Finset.prod_const_one]
        rw [hN₀_cast, ← Finset.prod_mul_distrib]
        exact le_of_eq (Finset.prod_congr rfl fun j hj ↦ by
          rw [ite_eq_left_iff.mpr (absurd (hgood j hj))])
    · have hzero : ∀ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
          (shortCoeff M k T (k - 1) (d * L) : ℂ) *
            (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ) = 0 := fun d hd ↦ by
        have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
        have hsc : shortCoeff M k T k (d * N₀) = 0 := by
          rw [shortCoeff_def]; split_ifs with hc
          · exfalso; exact hN₀_sm fun p hp ↦ hc.2 p (Nat.primeFactors_mul hd0 hN₀_ne ▸
              Finset.mem_union_right _ hp)
          · rfl
        simp [hsc]
      rw [Finset.sum_eq_zero hzero, norm_zero, mul_zero]
      split_ifs
      · exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
      · exact le_rfl
  let g : ℕ → ℕ → ℝ := fun j n ↦
    if (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ Nat.Coprime (blockFactor j T L) n ∧
        ArithmeticFunction.cardFactors n ≤ blockDeg k j T then
      (1 / (n : ℝ)) *
        |∑ d_j ∈ Finset.Icc 1 (B j),
          blockCoeff k j T (k - 1) (d_j * blockFactor j T L) *
            blockCoeff k j T k (d_j * n) / (d_j : ℝ)|
    else 0
  have hg_supp : ∀ j ∈ Finset.Icc 1 J, ∀ n : ℕ, g j n ≠ 0 →
      n ≠ 0 ∧ (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ n ≤ B j := fun j hj n hne ↦ by
    dsimp only [g] at hne; split_ifs at hne with hc
    · have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hne
      have hB1 : 1 ≤ ⌊T ^ kirilaAlpha j T⌋₊ :=
        Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT1.le (kirilaAlpha_nonneg j T))
      have hn_le : n ≤ B j := by
        have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            (Nat.prod_factorization_pow_eq_self hn0).symm
        have hcard :
            ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
          rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
            Nat.support_factorization]
        calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod
          _ ≤ ∏ p ∈ n.primeFactors, ⌊T ^ kirilaAlpha j T⌋₊ ^ n.factorization p :=
              Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left
                (Nat.le_floor ((mem_primeBlock_iff (Finset.mem_Icc.mp hj).1 hT1).mp
                  (hc.1 p hp)).2.2) _
          _ = ⌊T ^ kirilaAlpha j T⌋₊ ^ ArithmeticFunction.cardFactors n := by
              rw [Finset.prod_pow_eq_pow_sum, ← hcard]
          _ ≤ B j := Nat.pow_le_pow_right hB1 hc.2.2
      exact ⟨hn0, hc.1, hn_le⟩
    · exact absurd rfl hne
  have hsum_N₀_le :
      (∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        (1 / (N₀ : ℝ)) *
          ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
              (shortCoeff M k T (k - 1) (d * L) : ℂ) *
                (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖) ≤
      ∑ N₀ ∈ Finset.Icc 1 N_len,
        if N₀ ≠ 0 ∧ ∀ p ∈ N₀.primeFactors, p ∈ P_J then
          ∏ j ∈ Finset.Icc 1 J, g j (blockFactor j T N₀)
        else 0 := by
    refine (Finset.sum_le_sum hterm_N₀).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ ?_
    split_ifs
    · exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · exact le_rfl
  refine hsum_N₀_le.trans ?_
  rw [sum_Icc_blockFactor_eq_prod hk hM hT g hg_supp]
  exact le_of_eq (Finset.prod_congr rfl fun j _ ↦ by
    dsimp only [g]; rw [blockOffDiag_def, Finset.sum_filter])

end Papers.arxiv_2106_03057
