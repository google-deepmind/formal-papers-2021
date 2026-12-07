module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl Pomerance, "A note on Carmichael
   numbers in residue classes", arXiv:2101.09906 (v1), https://arxiv.org/abs/2101.09906.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09906.ShiftedPrimes

import Papers.arxiv_2101_09906.CutoffAndSieve
import PaperLib.NumberTheory.CarmichaelNumber.ExceptionalModuliPillar

/-!
# Repaired Fixed-Factorization Prime Pool Construction (`exists_pomerance_primePool`)

This module formalizes the repaired fixed-$\omega(d)$ prime pool construction in Section 2 of
Carl Pomerance, *"A note on Carmichael numbers in residue classes"*, `arXiv:2101.09906v1`
(`main.tex`, lines 208–250, Equation (5)), using
`Nat.exists_agp_gluedQuadraticResidue_primes` and the unconditional Brun–Titchmarsh bound
`Papers.arxiv_2101_09906.card_gluedQRPrimes_filter_dvd_sub_one_div_le`.

Restricting to divisors $d \mid L$ with $\omega(d) = m$ maximizing $\binom{\omega(L)}{m} 2^m$ and
setting $Y := ML x^{1 - B} / y^m$ and $Z := (\log y)^{2 m} ML x^{1 - B}$ gives
$d Y \ge ML x^{1 - B}$ uniformly while keeping $Z \le x^{1 + \varepsilon}$, producing an integer
$k \ge 1$ coprime to $L$ and a prime pool $\mathcal{P}$ of size
$$|\mathcal{P}| \ge \frac{(3/2)^{\omega(L)}}{12 (\omega(L) + 1) \varphi(M) \log x}.$$

## Main declarations

* `Papers.arxiv_2101_09906.exists_pomerance_primePool`

## Source correspondence

`main.tex` (`arXiv:2101.09906v1`, Section 2):
* Lines 208–250 (Equation (5)): `Papers.arxiv_2101_09906.exists_pomerance_primePool`.

## Formalization notes

See `README.md#formalization-notes` for the prime-cutoff threshold discrepancy at
`main.tex:188-206`, repaired here by `Papers.arxiv_2101_09906.exists_pomerance_primePool`.
-/

public section

open Finset PaperLib

namespace Papers.arxiv_2101_09906

private lemma sixteen_le_exp_four' : (16 : ℝ) ≤ Real.exp 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  exact hpow

private lemma exists_max_choose_mul_two_pow (ω : ℕ) :
    ∃ m ∈ Finset.range (ω + 1),
      (3 : ℝ) ^ ω / (ω + 1 : ℝ) ≤ (ω.choose m : ℝ) * (2 : ℝ) ^ m := by
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (ω + 1))
    (fun k ↦ ω.choose k * 2 ^ k) ⟨0, mem_range.mpr (Nat.succ_pos ω)⟩
  refine ⟨m, hm_mem, ?_⟩
  have hsum : ∑ k ∈ Finset.range (ω + 1), ω.choose k * 2 ^ k = 3 ^ ω := by
    have hbin := add_pow 2 1 ω
    simp only [one_pow, mul_one, show (2 + 1 : ℕ) = 3 by norm_num] at hbin
    simpa [mul_comm] using hbin.symm
  have hle : 3 ^ ω ≤ (ω + 1) * (ω.choose m * 2 ^ m) := by
    rw [← hsum]
    calc ∑ k ∈ Finset.range (ω + 1), ω.choose k * 2 ^ k
      _ ≤ ∑ _k ∈ Finset.range (ω + 1), ω.choose m * 2 ^ m :=
        Finset.sum_le_sum fun k hk ↦ hm_max k hk
      _ = (ω + 1) * (ω.choose m * 2 ^ m) := by simp
  have hreal : (3 : ℝ) ^ ω ≤ ((ω + 1 : ℕ) : ℝ) * ((ω.choose m : ℝ) * (2 : ℝ) ^ m) := by
    exact_mod_cast hle
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (ω + 1 : ℝ))]
  push_cast at hreal
  linarith only [hreal]

private lemma coprime_of_dvd_sub_one {p d : ℕ} (hp : 1 ≤ p) (hd : d ∣ p - 1) : p.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hr_p : r ∣ p := hr_dvd.trans (Nat.gcd_dvd_left _ _)
  have hr_pm1 : r ∣ p - 1 := (hr_dvd.trans (Nat.gcd_dvd_right _ _)).trans hd
  have hr_1 : r ∣ 1 := by
    have : p - (p - 1) = 1 := by omega
    rw [← this]
    exact Nat.dvd_sub hr_p hr_pm1
  exact hr_pr.not_dvd_one hr_1

private lemma goodPrimes_div_m_bound {M a L m : ℕ} {B ε x y Y Z : ℝ}
    (hM : 2 ≤ M) (haM : a.Coprime M) (hB_lt : B < 5 / 12)
    (hε_bt : 864 * ε ≤ 1 - B)
    (hx_gt1 : 1 < x) (hy_pos : 0 < y) (hlog4 : 4 ≤ Real.log y)
    (hsqL : Squarefree L) (h3L : 3 ≤ L) (hoddL : Odd L) (hcopLM : L.Coprime M)
    (hpf_eq : ∀ q ∈ L.primeFactors, q.Prime ∧ y < (q : ℝ) ∧ (q : ℝ) ≤ y * (Real.log y) ^ 2)
    (hrecip_L : (∑ q ∈ L.primeFactors, (1 / (q : ℝ))) ≤ ε)
    (hqmax_pow : y * (Real.log y) ^ 2 ≤ x ^ ((1 - B) / 2))
    (htwo_le_half : 2 ≤ x ^ ((1 - B) / 2))
    (hlogZ_le_2x : Real.log Z ≤ 2 * Real.log x)
    (hY_def : Y = ((M * L : ℕ) : ℝ) * x ^ (1 - B) / y ^ m)
    (hZ_def : Z = (Real.log y) ^ (2 * m) * ((M * L : ℕ) : ℝ) * x ^ (1 - B))
    (hAGP_qr : ∀ (a' : ℕ), a'.Coprime M → ∀ d : ℕ, d ∣ L → ∀ z : ℝ,
      ((M * L : ℕ) : ℝ) * x ^ (1 - B) ≤ z →
      ((2 : ℝ) ^ d.primeFactors.card * (Nat.primeCounting ⌊z⌋₊ : ℝ) /
          ((2 : ℝ) ^ (L.primeFactors.card + 1) * ((M * d).totient : ℝ)) <
        ((Nat.gluedQRPrimes M d L a' z).card : ℝ)) ∧
      (z * (2 : ℝ) ^ d.primeFactors.card /
          (3 * (2 : ℝ) ^ L.primeFactors.card * ((M * d).totient : ℝ) * Real.log z) <
        ((Nat.gluedQRPrimes M d L a' z).card : ℝ)))
    {S : Finset ℕ} (hS_sub : S ⊆ L.primeFactors) (hS_card : S.card = m) :
    let d := ∏ q ∈ S, q
    d ∣ L ∧ d.primeFactors.card = m ∧
      (y ^ m ≤ (d : ℝ) ∧ (d : ℝ) ≤ y ^ m * (Real.log y) ^ (2 * m)) ∧
      ((M * L : ℕ) : ℝ) * x ^ (1 - B) ≤ (d : ℝ) * Y ∧
      (d : ℝ) * Y ≤ Z ∧
      (Y * (2 : ℝ) ^ m) / (12 * (2 : ℝ) ^ L.primeFactors.card * (M.totient : ℝ) * Real.log x) ≤
        (((Nat.gluedQRPrimes M d L a ((d : ℝ) * Y)).filter
          (fun p ↦ ((p - 1) / d).Coprime L)).card : ℝ) := by
  intro d
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have h1B_pos : 0 < 1 - B := by linarith only [hB_lt]
  have hlog_pos : 0 < Real.log y := by linarith only [hlog4]
  have hdL : d ∣ L := by
    rw [← Nat.prod_primeFactors_of_squarefree hsqL]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
  have hS_pr : ∀ q ∈ S, q.Prime := fun q hq ↦ (hpf_eq q (hS_sub hq)).1
  have hpf_d : d.primeFactors.card = m := by
    rw [Nat.primeFactors_prod hS_pr, hS_card]
  have hd_lo : y ^ m ≤ (d : ℝ) := by
    dsimp [d]
    rw [Nat.cast_prod, ← hS_card, ← Finset.prod_const y]
    gcongr with q hq
    exact (hpf_eq q (hS_sub hq)).2.1.le
  have hd_hi : (d : ℝ) ≤ y ^ m * (Real.log y) ^ (2 * m) := by
    dsimp [d]
    rw [Nat.cast_prod, show y ^ m * (Real.log y) ^ (2 * m) = (y * (Real.log y) ^ 2) ^ m by
      rw [mul_pow, ← pow_mul], ← hS_card, ← Finset.prod_const (y * (Real.log y) ^ 2)]
    gcongr with q hq
    exact (hpf_eq q (hS_sub hq)).2.2
  have hY_nn : 0 ≤ Y := by rw [hY_def]; positivity
  have hdY_ge : ((M * L : ℕ) : ℝ) * x ^ (1 - B) ≤ (d : ℝ) * Y := by
    have h1 : y ^ m * Y ≤ (d : ℝ) * Y := mul_le_mul_of_nonneg_right hd_lo hY_nn
    have h2 : y ^ m * Y = ((M * L : ℕ) : ℝ) * x ^ (1 - B) := by
      rw [hY_def]; field_simp [(pow_pos hy_pos m).ne']
    linarith only [h1, h2]
  have hdY_leZ : (d : ℝ) * Y ≤ Z := by
    have h1 : (d : ℝ) * Y ≤ (y ^ m * (Real.log y) ^ (2 * m)) * Y :=
      mul_le_mul_of_nonneg_right hd_hi hY_nn
    have h2 : (y ^ m * (Real.log y) ^ (2 * m)) * Y = Z := by
      rw [hY_def, hZ_def]; field_simp [(pow_pos hy_pos m).ne']
    linarith only [h1, h2]
  set z := (d : ℝ) * Y
  set ω := L.primeFactors.card
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hdY_ge
  have hlogz_pos : 0 < Real.log z := by
    have hML6 : (6 : ℝ) ≤ ((M * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hM h3L
    have hx1B : 1 ≤ x ^ (1 - B) := Real.one_le_rpow hx_gt1.le h1B_pos.le
    have h1 : 1 < ((M * L : ℕ) : ℝ) * x ^ (1 - B) := by nlinarith only [hML6, hx1B]
    exact Real.log_pos (h1.trans_le hdY_ge)
  have hlogz_le : Real.log z ≤ 2 * Real.log x :=
    (Real.log_le_log hz_pos hdY_leZ).trans hlogZ_le_2x
  have hagp := (hAGP_qr a haM d hdL z hdY_ge).2
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdL hoddL.pos
  have htot_Md_pos : (0 : ℝ) < (M * d).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (by omega : 0 < M) hd_pos)
  have hA_lo : z * (2 : ℝ) ^ m /
      (6 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x) <
      ((Nat.gluedQRPrimes M d L a z).card : ℝ) := by
    have h1 : z * (2 : ℝ) ^ m /
        (6 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x) ≤
        z * (2 : ℝ) ^ d.primeFactors.card /
          (3 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log z) := by
      rw [hpf_d]
      have hden : 3 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log z ≤
          6 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x := by
        have heq : 6 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x =
            3 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * (2 * Real.log x) := by ring
        rw [heq]
        gcongr
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    exact h1.trans_lt hagp
  let P_all := Nat.gluedQRPrimes M d L a z
  let P_bad := P_all.filter fun p ↦ ¬ ((p - 1) / d).Coprime L
  let P_good := P_all.filter fun p ↦ ((p - 1) / d).Coprime L
  have hbad_cov : P_bad ⊆
      L.primeFactors.biUnion fun q ↦ P_all.filter fun p ↦ q ∣ (p - 1) / d := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hp_all, hncop⟩
    rw [Nat.coprime_iff_gcd_eq_one] at hncop
    obtain ⟨q, hq_pr, hq_gcd⟩ := Nat.exists_prime_and_dvd hncop
    have hqL : q ∈ L.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_pr, hq_gcd.trans (Nat.gcd_dvd_right _ _), hoddL.pos.ne'⟩
    exact mem_biUnion.mpr ⟨q, hqL, mem_filter.mpr ⟨hp_all, hq_gcd.trans (Nat.gcd_dvd_left _ _)⟩⟩
  have hlog_half_pos : 0 < ((1 - B) / 2) * Real.log x := by positivity
  have hbad_sum : (P_bad.card : ℝ) ≤
      (72 * ε / (1 - B)) * (z * (2 : ℝ) ^ m /
        ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x)) := by
    have h1 : P_bad.card ≤ ∑ q ∈ L.primeFactors,
        (P_all.filter fun p ↦ q ∣ (p - 1) / d).card :=
      (card_le_card hbad_cov).trans card_biUnion_le
    have h2 : (P_bad.card : ℝ) ≤
        ∑ q ∈ L.primeFactors, ((P_all.filter fun p ↦ q ∣ (p - 1) / d).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans ?_
    have hterm : ∀ q ∈ L.primeFactors,
        ((P_all.filter fun p ↦ q ∣ (p - 1) / d).card : ℝ) ≤
          (36 * z * (2 : ℝ) ^ m /
            ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * (((1 - B) / 2) * Real.log x))) *
            (1 / (q : ℝ)) := fun q hq ↦ by
      have hq_le : (q : ℝ) ≤ y * (Real.log y) ^ 2 := (hpf_eq q hq).2.2
      have hq_posR : (0 : ℝ) < q := by exact_mod_cast (hpf_eq q hq).1.pos
      have hMqL_lt_z : ((M * q * L : ℕ) : ℝ) < z := by
        have hq_lt : (q : ℝ) < x ^ (1 - B) := by
          have hx_half : x ^ ((1 - B) / 2) * x ^ ((1 - B) / 2) = x ^ (1 - B) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
          calc (q : ℝ) ≤ y * (Real.log y) ^ 2 := hq_le
            _ ≤ x ^ ((1 - B) / 2) := hqmax_pow
            _ < 2 * x ^ ((1 - B) / 2) := by
                linarith only [Real.rpow_pos_of_pos hx_pos ((1 - B) / 2)]
            _ ≤ x ^ ((1 - B) / 2) * x ^ ((1 - B) / 2) :=
                mul_le_mul_of_nonneg_right htwo_le_half (by positivity)
            _ = x ^ (1 - B) := hx_half
        have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (by omega : 0 < M) hoddL.pos
        have hmul : ((M * q * L : ℕ) : ℝ) < ((M * L : ℕ) : ℝ) * x ^ (1 - B) := by
          have heq : ((M * q * L : ℕ) : ℝ) = ((M * L : ℕ) : ℝ) * (q : ℝ) := by
            push_cast; ring
          rw [heq]
          exact mul_lt_mul_of_pos_left hq_lt hML_pos
        exact hmul.trans_le hdY_ge
      have hbt :=
        card_gluedQRPrimes_filter_dvd_sub_one_div_le (by omega) haM hsqL hoddL hcopLM hdL hq
          hMqL_lt_z
      have hlog_ge : ((1 - B) / 2) * Real.log x ≤ Real.log (z / ((M * q * L : ℕ) : ℝ)) := by
        have hMqL_posR : (0 : ℝ) < ((M * q * L : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < M) (hpf_eq q hq).1.pos) hoddL.pos
        have hratio : x ^ ((1 - B) / 2) ≤ z / ((M * q * L : ℕ) : ℝ) := by
          rw [le_div_iff₀ hMqL_posR]
          have hx_half : x ^ ((1 - B) / 2) * x ^ ((1 - B) / 2) = x ^ (1 - B) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
          calc x ^ ((1 - B) / 2) * ((M * q * L : ℕ) : ℝ)
            _ = ((M * L : ℕ) : ℝ) * (x ^ ((1 - B) / 2) * (q : ℝ)) := by push_cast; ring
            _ ≤ ((M * L : ℕ) : ℝ) * (x ^ ((1 - B) / 2) * x ^ ((1 - B) / 2)) := by
                gcongr; exact hq_le.trans hqmax_pow
            _ = ((M * L : ℕ) : ℝ) * x ^ (1 - B) := by rw [hx_half]
            _ ≤ z := hdY_ge
        have hexp_eq : Real.log (x ^ ((1 - B) / 2)) = ((1 - B) / 2) * Real.log x :=
          Real.log_rpow hx_pos ((1 - B) / 2)
        exact hexp_eq ▸ Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hratio
      refine hbt.trans ?_
      rw [hpf_d]
      have halg : 36 * z * (2 : ℝ) ^ m /
          ((2 : ℝ) ^ ω * (q : ℝ) * ((M * d).totient : ℝ) *
            Real.log (z / ((M * q * L : ℕ) : ℝ))) =
          (36 * z * (2 : ℝ) ^ m /
            ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) *
              Real.log (z / ((M * q * L : ℕ) : ℝ)))) * (1 / (q : ℝ)) := by
        field_simp [hq_posR.ne', htot_Md_pos.ne',
          (lt_of_lt_of_le hlog_half_pos hlog_ge).ne',
          pow_ne_zero ω (two_ne_zero' ℝ)]
      rw [halg]
      gcongr
    calc ∑ q ∈ L.primeFactors, ((P_all.filter fun p ↦ q ∣ (p - 1) / d).card : ℝ)
      _ ≤ ∑ q ∈ L.primeFactors, (36 * z * (2 : ℝ) ^ m /
            ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * (((1 - B) / 2) * Real.log x))) *
            (1 / (q : ℝ)) := sum_le_sum hterm
      _ = (36 * z * (2 : ℝ) ^ m /
            ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * (((1 - B) / 2) * Real.log x))) *
            ∑ q ∈ L.primeFactors, (1 / (q : ℝ)) := by rw [← mul_sum]
      _ ≤ (36 * z * (2 : ℝ) ^ m /
            ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * (((1 - B) / 2) * Real.log x))) * ε := by
          gcongr
      _ = (72 * ε / (1 - B)) * (z * (2 : ℝ) ^ m /
            ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x)) := by
          field_simp [h1B_pos.ne', htot_Md_pos.ne', hlogx_pos.ne',
            pow_ne_zero ω (two_ne_zero' ℝ)]
          ring
  have hcoeff_bt : (72 * ε / (1 - B)) ≤ 1 / 12 := by
    rw [div_le_iff₀ h1B_pos]; linarith only [hε_bt]
  have hsplit : P_good.card + P_bad.card = P_all.card := by
    dsimp only [P_good, P_bad]
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact Finset.sum_filter_add_sum_filter_not P_all (fun p ↦ ((p - 1) / d).Coprime L) (fun _ ↦ 1)
  have hgood_real : z * (2 : ℝ) ^ m /
      (12 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x) ≤ (P_good.card : ℝ) := by
    have hbad_le : (P_bad.card : ℝ) ≤ z * (2 : ℝ) ^ m /
        (12 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x) := by
      have h1 : (72 * ε / (1 - B)) * (z * (2 : ℝ) ^ m /
          ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x)) ≤
          (1 / 12) * (z * (2 : ℝ) ^ m /
            ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x)) :=
        mul_le_mul_of_nonneg_right hcoeff_bt (by positivity)
      have h2 : (1 / 12) * (z * (2 : ℝ) ^ m /
          ((2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x)) =
          z * (2 : ℝ) ^ m /
            (12 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x) := by ring
      linarith only [hbad_sum, h1, h2]
    have hsum_real : (P_good.card : ℝ) + (P_bad.card : ℝ) = (P_all.card : ℝ) := by
      exact_mod_cast hsplit
    have hdouble : z * (2 : ℝ) ^ m / (6 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x) =
        2 * (z * (2 : ℝ) ^ m / (12 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x)) := by
      ring
    linarith only [hA_lo, hbad_le, hsum_real, hdouble]
  have hd_tot : 1 / (M.totient : ℝ) ≤ (d : ℝ) / ((M * d).totient : ℝ) := by
    have hcop_Md : M.Coprime d := (hcopLM.coprime_dvd_left hdL).symm
    rw [Nat.totient_mul hcop_Md, Nat.cast_mul]
    have hd_tot_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hM_tot_pos : (0 : ℝ) < M.totient := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < M)
    have hd_tot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    rw [div_le_div_iff₀ hM_tot_pos (mul_pos hM_tot_pos hd_tot_pos)]
    nlinarith only [hd_tot_le, hM_tot_pos]
  have halg_Y : (Y * (2 : ℝ) ^ m) / (12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x) ≤
      z * (2 : ℝ) ^ m / (12 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x) := by
    have h1 : Y / (M.totient : ℝ) ≤ z / ((M * d).totient : ℝ) := by
      calc Y / (M.totient : ℝ) = Y * (1 / (M.totient : ℝ)) := by ring
        _ ≤ Y * ((d : ℝ) / ((M * d).totient : ℝ)) := mul_le_mul_of_nonneg_left hd_tot hY_nn
        _ = z / ((M * d).totient : ℝ) := by dsimp [z]; ring
    have h2 : (Y * (2 : ℝ) ^ m) / (12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x) =
        (Y / (M.totient : ℝ)) * ((2 : ℝ) ^ m / (12 * (2 : ℝ) ^ ω * Real.log x)) := by ring
    have h3 : z * (2 : ℝ) ^ m / (12 * (2 : ℝ) ^ ω * ((M * d).totient : ℝ) * Real.log x) =
        (z / ((M * d).totient : ℝ)) * ((2 : ℝ) ^ m / (12 * (2 : ℝ) ^ ω * Real.log x)) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact ⟨hdL, hpf_d, ⟨hd_lo, hd_hi⟩, hdY_ge, hdY_leZ, halg_Y.trans hgood_real⟩

private lemma pomerance_primePool_at {M a D : ℕ} {B ε x₁ y : ℝ}
    (hM : 2 ≤ M) (haM : a.Coprime M) (hB_pos : 0 < B) (hB_lt : B < 5 / 12)
    (hε_pos : 0 < ε) (hε_bt : 864 * ε ≤ 1 - B) (hε_half : ε < 1 / 4) (hx₁_exp2 : Real.exp 2 ≤ x₁)
    (hAGP : ∀ x : ℝ, x₁ ≤ x → ∀ M' : ℕ, 1 ≤ M' → (M' : ℝ) ≤ Real.log x →
      ∀ calQ₀ : Finset ℕ, (∀ q ∈ calQ₀, q.Prime ∧ Odd q ∧ ¬ q ∣ M') →
      ((M' * ∏ q ∈ calQ₀, q : ℕ) : ℝ) ≤ x ^ B →
      ∃ calQ ⊆ calQ₀, (calQ₀ \ calQ).card ≤ D ∧
        let L := ∏ q ∈ calQ, q
        Squarefree L ∧ Odd L ∧ L.Coprime M' ∧ ((M' * L : ℕ) : ℝ) ≤ x ^ B ∧
          ∀ a' : ℕ, a'.Coprime M' → ∀ d : ℕ, d ∣ L → ∀ z : ℝ,
            ((M' * L : ℕ) : ℝ) * x ^ (1 - B) ≤ z →
            ((2 : ℝ) ^ d.primeFactors.card * (Nat.primeCounting ⌊z⌋₊ : ℝ) /
                ((2 : ℝ) ^ (L.primeFactors.card + 1) * ((M' * d).totient : ℝ)) <
              ((Nat.gluedQRPrimes M' d L a' z).card : ℝ)) ∧
            (z * (2 : ℝ) ^ d.primeFactors.card /
                (3 * (2 : ℝ) ^ L.primeFactors.card * ((M' * d).totient : ℝ) * Real.log z) <
              ((Nat.gluedQRPrimes M' d L a' z).card : ℝ)))
    (hy_exp4 : Real.exp 4 ≤ y)
    (hy_ll : max 4 ((4 * (1 + ε) / ((auxModulus M).totient : ℝ)) /
        (ε * ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ))))) ≤ Real.log (Real.log y))
    (hy_M1 : (M : ℝ) + 1 ≤ y)
    (hy_Mdiv : (M : ℝ) / (16 * ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ)))) ≤ y)
    (hy_x1 : Real.log x₁ / (16 * ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ)))) ≤ y)
    (hy_Mlog : Real.log (M : ℝ) /
        (8 * ε * ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ))) * B) ≤ y)
    (hy_q : 3 / (2 * (1 - B) * ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ)))) ≤ y)
    (hy_2 : 1 / (8 * (1 - B) * ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ)))) ≤ y)
    (hlogQ0_lo : ((1 - ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
      Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ))
    (hlogQ0_hi : Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) ≤
      ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2)
    (hpruned : ∀ calQ : Finset ℕ, calQ ⊆ shiftedPrimesQ0 M y →
      (shiftedPrimesQ0 M y).card - D ≤ calQ.card →
      let L : ℕ := ∏ q ∈ calQ, q
      Squarefree L ∧ 3 ≤ L ∧ Odd L ∧ L.Coprime M ∧ L.primeFactors = calQ ∧
        L ≤ ∏ q ∈ shiftedPrimesQ0 M y, q ∧
        ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ≤
          (L.primeFactors.card : ℝ) ∧
        (L.primeFactors.card : ℝ) ≤
          ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ∧
        ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
          Real.log (L : ℝ) ∧
        (∑ q ∈ L.primeFactors, (1 / (q : ℝ))) ≤ ε) :
    let x := pomeranceScaleX M B y
    ((1 - ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
      Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) ∧
    ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ))) * y * (Real.log y) ^ 2 ≤ Real.log x ∧
    Real.log x ≤ ((1 + 2 * ε) / (B * ((auxModulus M).totient : ℝ))) * y * (Real.log y) ^ 2 ∧
    ∃ calQ ⊆ shiftedPrimesQ0 M y,
      let L := ∏ q ∈ calQ, q
      Squarefree L ∧ 3 ≤ L ∧ Odd L ∧ L.Coprime M ∧ L.primeFactors = calQ ∧
      Nat.Coprime (ArithmeticFunction.carmichael L / 2) M.totient ∧
      ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ≤ (L.primeFactors.card : ℝ) ∧
      (L.primeFactors.card : ℝ) ≤ ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ∧
      ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤ Real.log (L : ℝ) ∧
      ((M * L : ℕ) : ℝ) ≤ x ^ B ∧
      (ArithmeticFunction.carmichael L : ℝ) ≤ (y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊) ∧
      ∃ (k : ℕ) (calP : Finset ℕ) (Z : ℝ),
        1 ≤ k ∧ L.Coprime k ∧ 1 < Z ∧
        (∀ p ∈ calP, p.Prime ∧ p - 1 ∣ k * L ∧ p ≡ 1 [MOD k] ∧ p ≡ a [MOD M] ∧
          p.Coprime L ∧ (∀ q ∈ L.primeFactors, IsSquare (p : ZMod q)) ∧ (p : ℝ) ≤ Z) ∧
        (3 / 2 : ℝ) ^ L.primeFactors.card /
          (12 * ((L.primeFactors.card + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) ≤
            (calP.card : ℝ) ∧
        ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ))) * y * (Real.log y) ^ 2 ≤ Real.log Z ∧
        Z ≤ x ^ (1 + ε) := by
  set Φ : ℝ := ((auxModulus M).totient : ℝ)
  have hΦ_pos : 0 < Φ := Nat.cast_pos.mpr (totient_auxModulus_pos (by omega))
  set c₀ : ℝ := (1 - 2 * ε) / (B * Φ)
  have hc₀_pos : 0 < c₀ := div_pos (by linarith only [hε_half]) (mul_pos hB_pos hΦ_pos)
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (Real.exp_pos 2) hx₁_exp2
  have h1B_pos : 0 < 1 - B := by linarith only [hB_lt]
  have hlog4 : 4 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hy_exp4
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hy_exp4
  have hlog_pos : 0 < Real.log y := by linarith only [hlog4]
  have hlog_sq16 : 16 ≤ (Real.log y) ^ 2 := by nlinarith only [hlog4]
  have hll_ge4 : 4 ≤ Real.log (Real.log y) := (le_max_left _ _).trans hy_ll
  have hll_pos : 0 < Real.log (Real.log y) := by linarith only [hll_ge4]
  let Q₀ := shiftedPrimesQ0 M y
  let x := pomeranceScaleX M B y
  have hx_pos : 0 < x := pomeranceScaleX_pos (by omega) B y
  have hlog_Q0_to_x : c₀ * y * (Real.log y) ^ 2 ≤ Real.log x := by
    rw [log_pomeranceScaleX (by omega) B y]
    have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_natCast_nonneg M
    have h1 : ((1 - 2 * ε) / Φ) * y * (Real.log y) ^ 2 ≤
        ((1 - ε) / Φ) * y * (Real.log y) ^ 2 := by
      gcongr; linarith only [hε_pos]
    have h2 : ((1 - 2 * ε) / Φ) * y * (Real.log y) ^ 2 ≤
        Real.log (M : ℝ) + Real.log ((∏ q ∈ Q₀, q : ℕ) : ℝ) := by
      dsimp only [Q₀]; linarith only [h1, hlogQ0_lo, hM_nn]
    have heq : c₀ * y * (Real.log y) ^ 2 = (((1 - 2 * ε) / Φ) * y * (Real.log y) ^ 2) / B := by
      simp only [c₀]; ring
    exact heq.le.trans (div_le_div_of_nonneg_right h2 hB_pos.le)
  have hlogx_hi : Real.log x ≤ ((1 + 2 * ε) / (B * Φ)) * y * (Real.log y) ^ 2 := by
    rw [log_pomeranceScaleX (by omega) B y]
    have hdenom : 0 < 8 * ε * c₀ * B := by positivity
    have hlogM_le : Real.log (M : ℝ) ≤ (ε / Φ) * y * (Real.log y) ^ 2 := by
      have h1 : Real.log (M : ℝ) ≤ y * (8 * ε * c₀ * B) := (div_le_iff₀ hdenom).mp hy_Mlog
      have h2 : 8 * ε * c₀ * B = (8 * (1 - 2 * ε)) * (ε / Φ) := by
        simp only [c₀]; field_simp [hB_pos.ne', hΦ_pos.ne']
      have hstep : 8 * (1 - 2 * ε) ≤ (Real.log y) ^ 2 := by linarith only [hlog_sq16, hε_pos]
      calc Real.log (M : ℝ) ≤ (8 * ε * c₀ * B) * y := by linarith only [h1]
        _ = (8 * (1 - 2 * ε)) * ((ε / Φ) * y) := by rw [h2]; ring
        _ ≤ (Real.log y) ^ 2 * ((ε / Φ) * y) := mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (ε / Φ) * y * (Real.log y) ^ 2 := by ring
    have hsum : Real.log (M : ℝ) + Real.log ((∏ q ∈ Q₀, q : ℕ) : ℝ) ≤
        ((1 + 2 * ε) / Φ) * y * (Real.log y) ^ 2 := by
      have hring : (ε / Φ) * y * (Real.log y) ^ 2 + ((1 + ε) / Φ) * y * (Real.log y) ^ 2 =
          ((1 + 2 * ε) / Φ) * y * (Real.log y) ^ 2 := by
        field_simp [hΦ_pos.ne']; ring
      dsimp only [Q₀]
      linarith only [hlogM_le, hlogQ0_hi, hring]
    exact (div_le_div_of_nonneg_right hsum hB_pos.le).trans_eq (by ring)
  have hx₁_le_x : x₁ ≤ x := by
    have h1 : Real.log x₁ ≤ y * (16 * c₀) := (div_le_iff₀ (by positivity)).mp hy_x1
    have h2 : 16 * c₀ * y ≤ c₀ * y * (Real.log y) ^ 2 := by
      calc 16 * c₀ * y = (c₀ * y) * 16 := by ring
        _ ≤ (c₀ * y) * (Real.log y) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq16 (by positivity)
    have h3 : Real.log x₁ ≤ Real.log x := by linarith only [h1, h2, hlog_Q0_to_x]
    exact Real.exp_log hx₁_pos ▸ Real.exp_log hx_pos ▸ Real.exp_le_exp.mpr h3
  have hM_logx : (M : ℝ) ≤ Real.log x := by
    have h1 : (M : ℝ) ≤ y * (16 * c₀) := (div_le_iff₀ (by positivity)).mp hy_Mdiv
    have h2 : 16 * c₀ * y ≤ c₀ * y * (Real.log y) ^ 2 := by
      calc 16 * c₀ * y = (c₀ * y) * 16 := by ring
        _ ≤ (c₀ * y) * (Real.log y) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq16 (by positivity)
    linarith only [h1, h2, hlog_Q0_to_x]
  have hQ₀_spec : ∀ q ∈ Q₀, q.Prime ∧ Odd q ∧ ¬ q ∣ M := fun q hq ↦ by
    rcases mem_shiftedPrimesQ0_iff.mp hq with ⟨hq_pr, hyq, _, _, _⟩
    have hq16 : 16 < (q : ℝ) := (sixteen_le_exp_four'.trans hy_exp4).trans_lt hyq
    have hq_gt2 : 2 < q := by exact_mod_cast (by linarith only [hq16] : (2 : ℝ) < q)
    have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
    have hMq : M < q := by exact_mod_cast (by linarith only [hy_M1, hyq] : (M : ℝ) < q)
    exact ⟨hq_pr, hq_odd, fun hdvd ↦ not_le_of_gt hMq (Nat.le_of_dvd (by omega) hdvd)⟩
  have hML₀ : ((M * ∏ q ∈ Q₀, q : ℕ) : ℝ) ≤ x ^ B :=
    mul_prod_le_rpow_pomeranceScaleX (by omega) hB_pos Subset.rfl
  obtain ⟨calQ, hcalQ_sub, _, hsqL, hoddL, hcopLM, hML_xB, hAGP_qr⟩ :=
    hAGP x hx₁_le_x M (by omega) hM_logx Q₀ hQ₀_spec hML₀
  have hcard_sub : Q₀.card - D ≤ calQ.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card hcalQ_sub
    omega
  obtain ⟨_, h3L, _, _, hpf_L, _, hω_lo, hω_hi, hlogL_lo, hrecip_L⟩ :=
    hpruned calQ hcalQ_sub hcard_sub
  set L := ∏ q ∈ calQ, q
  have hcop_lam : Nat.Coprime (ArithmeticFunction.carmichael L / 2) M.totient := by
    refine (even_carmichael_and_coprime_half_totient hM hsqL (by omega) fun q hq ↦ ?_).2.2
    rw [hpf_L] at hq
    exact (mem_shiftedPrimesQ0_iff.mp (hcalQ_sub hq)).2.2.2.1
  have hcarm_le : (ArithmeticFunction.carmichael L : ℝ) ≤
      (y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊) :=
    carmichael_prod_le_rpow_primeCounting (le_trans (Real.exp_le_exp.mpr (by norm_num)) hy_exp4)
      hcalQ_sub
  set ω : ℕ := L.primeFactors.card
  obtain ⟨m, hm_range, hm_bound⟩ := exists_max_choose_mul_two_pow ω
  have hm_le_ω : m ≤ ω := Nat.lt_succ_iff.mp (mem_range.mp hm_range)
  let Div_m := (calQ.powersetCard m).image (fun S ↦ ∏ q ∈ S, q)
  have hDiv_card : Div_m.card = ω.choose m := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard]
      dsimp only [ω]; rw [hpf_L]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
      exact Nat.eq_of_prod_prime_eq (fun q hq ↦ (hQ₀_spec q (hcalQ_sub (hS₁.1 hq))).1)
        (fun q hq ↦ (hQ₀_spec q (hcalQ_sub (hS₂.1 hq))).1) heq
  set Y : ℝ := ((M * L : ℕ) : ℝ) * x ^ (1 - B) / y ^ m
  set Z : ℝ := (Real.log y) ^ (2 * m) * ((M * L : ℕ) : ℝ) * x ^ (1 - B)
  have hx_gt1 : 1 < x := by
    have h1 : 1 ≤ y * (8 * (1 - B) * c₀) := (div_le_iff₀ (by positivity)).mp hy_2
    have h2 : 8 * (1 - B) * c₀ * y ≤ c₀ * y * (Real.log y) ^ 2 := by
      have ha : 8 * (1 - B) ≤ (Real.log y) ^ 2 := by linarith only [hlog_sq16, hB_pos]
      calc 8 * (1 - B) * c₀ * y = (8 * (1 - B)) * (c₀ * y) := by ring
        _ ≤ (Real.log y) ^ 2 * (c₀ * y) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = c₀ * y * (Real.log y) ^ 2 := by ring
    have hlogx1 : 1 ≤ Real.log x := by linarith only [h1, h2, hlog_Q0_to_x]
    exact Real.exp_zero ▸ Real.exp_log hx_pos ▸ Real.exp_lt_exp.mpr (by linarith only [hlogx1])
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hqmax_le_half : 3 * Real.log y ≤ ((1 - B) / 2) * Real.log x := by
    have h1 : 3 ≤ y * (2 * (1 - B) * c₀) := (div_le_iff₀ (by positivity)).mp hy_q
    have h2 : 3 * Real.log y ≤ ((1 - B) / 2) * (c₀ * y * (Real.log y) ^ 2) := by
      calc 3 * Real.log y ≤ (2 * (1 - B) * c₀ * y) * Real.log y :=
            mul_le_mul_of_nonneg_right (by linarith only [h1]) hlog_pos.le
        _ = ((1 - B) / 2) * (c₀ * y * (4 * Real.log y)) := by ring
        _ ≤ ((1 - B) / 2) * (c₀ * y * (Real.log y) ^ 2) := by
            gcongr; nlinarith only [hlog4]
    exact h2.trans (mul_le_mul_of_nonneg_left hlog_Q0_to_x (by positivity))
  have htwo_le_half : 2 ≤ x ^ ((1 - B) / 2) := by
    have h1 : 1 ≤ y * (8 * (1 - B) * c₀) := (div_le_iff₀ (by positivity)).mp hy_2
    have h2 : 1 ≤ ((1 - B) / 2) * Real.log x := by
      have h3 : 8 * (1 - B) * c₀ * y ≤ ((1 - B) / 2) * (c₀ * y * (Real.log y) ^ 2) := by
        have : 8 * (1 - B) * c₀ * y = ((1 - B) / 2) * (c₀ * y * 16) := by ring
        rw [this]
        gcongr
      have h1' : 1 ≤ 8 * (1 - B) * c₀ * y := by linarith only [h1]
      exact h1'.trans (h3.trans (mul_le_mul_of_nonneg_left hlog_Q0_to_x (by positivity)))
    have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.rpow_def_of_pos hx_pos]
    exact h2_exp.trans (Real.exp_le_exp.mpr (by linarith only [h2]))
  have hqmax_pow : y * (Real.log y) ^ 2 ≤ x ^ ((1 - B) / 2) := by
    have hlog_qmax : Real.log (y * (Real.log y) ^ 2) ≤ 3 * Real.log y := by
      rw [Real.log_mul hy_pos.ne' (pow_ne_zero 2 hlog_pos.ne'), Real.log_pow]
      push_cast
      linarith only [Real.log_le_sub_one_of_pos hlog_pos]
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log (by positivity : 0 < y * (Real.log y) ^ 2)]
    exact Real.exp_le_exp.mpr (by linarith only [hlog_qmax, hqmax_le_half])
  have hlogy_pow_x : (Real.log y) ^ (2 * ω) ≤ x ^ ε := by
    have hll_sq : (Real.log (Real.log y)) ^ 2 / 2 ≤ Real.log y := by
      have h := Real.pow_div_factorial_le_exp (Real.log (Real.log y)) hll_pos.le 2
      simpa [Nat.factorial, Real.exp_log hlog_pos] using h
    have hcond : (4 * (1 + ε) / Φ) / (ε * c₀) ≤ Real.log (Real.log y) :=
      (le_max_right _ _).trans hy_ll
    have h1 : 4 * (1 + ε) / Φ ≤ Real.log (Real.log y) * (ε * c₀) :=
      (div_le_iff₀ (by positivity)).mp hcond
    have h2 : (2 * (1 + ε) / Φ) * Real.log (Real.log y) ≤ (ε * c₀) * Real.log y := by
      have ha : (2 * (1 + ε) / Φ) * Real.log (Real.log y) =
          (4 * (1 + ε) / Φ) * (Real.log (Real.log y) / 2) := by ring
      have hb : (ε * c₀) * ((Real.log (Real.log y)) ^ 2 / 2) ≤ (ε * c₀) * Real.log y :=
        mul_le_mul_of_nonneg_left hll_sq (by positivity)
      calc (2 * (1 + ε) / Φ) * Real.log (Real.log y)
        _ = (4 * (1 + ε) / Φ) * (Real.log (Real.log y) / 2) := ha
        _ ≤ ((ε * c₀) * Real.log (Real.log y)) * (Real.log (Real.log y) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
        _ = (ε * c₀) * ((Real.log (Real.log y)) ^ 2 / 2) := by ring
        _ ≤ (ε * c₀) * Real.log y := hb
    have h3 : (2 * (ω : ℝ)) * Real.log (Real.log y) ≤ ε * Real.log x := by
      calc (2 * (ω : ℝ)) * Real.log (Real.log y)
        _ ≤ (2 * (((1 + ε) / Φ) * y * Real.log y)) * Real.log (Real.log y) := by gcongr
        _ = ((2 * (1 + ε) / Φ) * Real.log (Real.log y)) * (y * Real.log y) := by ring
        _ ≤ ((ε * c₀) * Real.log y) * (y * Real.log y) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε * (c₀ * y * (Real.log y) ^ 2) := by ring
        _ ≤ ε * Real.log x := mul_le_mul_of_nonneg_left hlog_Q0_to_x hε_pos.le
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log (pow_pos hlog_pos (2 * ω)), Real.log_pow]
    push_cast at h3 ⊢
    exact Real.exp_le_exp.mpr (by linarith only [h3])
  have hZ_le_x : Z ≤ x ^ (1 + ε) := by
    have hlog1 : 1 ≤ Real.log y := by linarith only [hlog4]
    have h1 : (Real.log y) ^ (2 * m) ≤ (Real.log y) ^ (2 * ω) :=
      pow_le_pow_right₀ hlog1 (by omega)
    have hlogm_x : (Real.log y) ^ (2 * m) ≤ x ^ ε := h1.trans hlogy_pow_x
    have h2 : (Real.log y) ^ (2 * m) * ((M * L : ℕ) : ℝ) * x ^ (1 - B) ≤
        x ^ ε * x ^ B * x ^ (1 - B) := by gcongr
    have h3 : x ^ ε * x ^ B * x ^ (1 - B) = x ^ (1 + ε) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1; ring
    exact h2.trans_eq h3
  have hlogZ_le : Real.log Z ≤ (1 + ε) * Real.log x := by
    have hZ_pos : 0 < Z := by positivity
    simpa [Real.log_rpow hx_pos] using Real.log_le_log hZ_pos hZ_le_x
  have hlogZ_le_2x : Real.log Z ≤ 2 * Real.log x :=
    hlogZ_le.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_half]) hlogx_pos.le)
  have hpf_eq : ∀ q ∈ L.primeFactors, q.Prime ∧ y < (q : ℝ) ∧ (q : ℝ) ≤ y * (Real.log y) ^ 2 := by
    intro q hq
    rw [hpf_L] at hq
    rcases mem_shiftedPrimesQ0_iff.mp (hcalQ_sub hq) with ⟨hq_pr, hyq, hqz, _, _⟩
    exact ⟨hq_pr, hyq, hqz⟩
  have hgood_bound : ∀ d ∈ Div_m, d ∣ L ∧ d.primeFactors.card = m ∧
      (y ^ m ≤ (d : ℝ) ∧ (d : ℝ) ≤ y ^ m * (Real.log y) ^ (2 * m)) ∧
      ((M * L : ℕ) : ℝ) * x ^ (1 - B) ≤ (d : ℝ) * Y ∧
      ((d : ℝ) * Y ≤ Z) ∧
      ((Y * (2 : ℝ) ^ m) / (12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x) ≤
        (((Nat.gluedQRPrimes M d L a ((d : ℝ) * Y)).filter
          (fun p ↦ ((p - 1) / d).Coprime L)).card : ℝ)) := by
    intro d hd
    rcases mem_image.mp hd with ⟨S, hS_mem, rfl⟩
    rcases mem_powersetCard.mp hS_mem with ⟨hS_sub, hS_card⟩
    exact goodPrimes_div_m_bound hM haM hB_lt hε_bt hx_gt1 hy_pos hlog4
      hsqL h3L hoddL hcopLM hpf_eq hrecip_L hqmax_pow htwo_le_half hlogZ_le_2x rfl rfl
      hAGP_qr (hpf_L.symm ▸ hS_sub) hS_card
  let goodPrimes : ℕ → Finset ℕ := fun d ↦
    (Nat.gluedQRPrimes M d L a ((d : ℝ) * Y)).filter fun p ↦ ((p - 1) / d).Coprime L
  let Pairs := Div_m.sigma goodPrimes
  have hPairs_card :
      ((Div_m.card : ℝ) * (Y * (2 : ℝ) ^ m)) /
        (12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x) ≤ (Pairs.card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc ((Div_m.card : ℝ) * (Y * (2 : ℝ) ^ m)) /
          (12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x)
      _ = ∑ _d ∈ Div_m, (Y * (2 : ℝ) ^ m) /
            (12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
      _ ≤ ∑ d ∈ Div_m, ((goodPrimes d).card : ℝ) :=
          Finset.sum_le_sum fun d hd ↦ (hgood_bound d hd).2.2.2.2.2
  have hPairs_bound :
      Y * (3 / 2 : ℝ) ^ ω / (12 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) ≤
        (Pairs.card : ℝ) := by
    have h1 : Y * (3 / 2 : ℝ) ^ ω / (12 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) ≤
        ((Div_m.card : ℝ) * (Y * (2 : ℝ) ^ m)) /
          (12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x) := by
      have hnum : Y * ((3 : ℝ) ^ ω / (ω + 1 : ℝ)) ≤ (Div_m.card : ℝ) * (Y * (2 : ℝ) ^ m) := by
        rw [hDiv_card]
        calc Y * ((3 : ℝ) ^ ω / (ω + 1 : ℝ))
          _ ≤ Y * ((ω.choose m : ℝ) * (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hm_bound (by positivity)
          _ = (ω.choose m : ℝ) * (Y * (2 : ℝ) ^ m) := by ring
      have hM_tot_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hdiv := div_le_div_of_nonneg_right hnum
        (by positivity : 0 ≤ 12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x)
      refine le_trans ?_ hdiv
      have heq : Y * (3 / 2 : ℝ) ^ ω /
          (12 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) =
          Y * ((3 : ℝ) ^ ω / (ω + 1 : ℝ)) /
            (12 * (2 : ℝ) ^ ω * (M.totient : ℝ) * Real.log x) := by
        rw [div_pow]; push_cast
        field_simp [hM_tot_pos.ne', hlogx_pos.ne',
          (by positivity : (0 : ℝ) < (ω + 1 : ℝ)), pow_ne_zero ω (two_ne_zero' ℝ)]
      exact heq.le
    exact h1.trans hPairs_card
  have hM_tot_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htarget_pos : 0 < (3 / 2 : ℝ) ^ ω /
      (12 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) := by positivity
  have hPairs_pos : 0 < Pairs.card := by
    have hY_pos : 0 < Y := div_pos
      (mul_pos (by exact_mod_cast Nat.mul_pos (by omega : 0 < M) hoddL.pos)
        (Real.rpow_pos_of_pos hx_pos (1 - B)))
      (pow_pos hy_pos m)
    have hcard_posR : (0 : ℝ) < (Pairs.card : ℝ) :=
      (mul_pos hY_pos htarget_pos).trans_le (by simpa [mul_div_assoc] using hPairs_bound)
    exact_mod_cast hcard_posR
  have hPairs_map : ∀ dp ∈ Pairs, (dp.2 - 1) / dp.1 ∈ Icc 1 ⌊Y⌋₊ := fun dp hdp ↦ by
    rcases mem_sigma.mp hdp with ⟨hd_mem, hp_mem⟩
    rcases mem_filter.mp hp_mem with ⟨hp_qr, _⟩
    rcases Nat.mem_gluedQRPrimes_iff.mp hp_qr with ⟨hp_pr, hp_le, _, hpd, _, _⟩
    have hd_pos : 1 ≤ dp.1 := Nat.pos_of_dvd_of_pos (hgood_bound dp.1 hd_mem).1 hoddL.pos
    have hd_dvd : dp.1 ∣ dp.2 - 1 := (Nat.modEq_iff_dvd' hp_pr.one_le).mp hpd.symm
    have hmul_eq : dp.1 * ((dp.2 - 1) / dp.1) = dp.2 - 1 := Nat.mul_div_cancel' hd_dvd
    have hq_pos : 1 ≤ (dp.2 - 1) / dp.1 :=
      Nat.div_pos (Nat.le_of_dvd (by have := hp_pr.two_le; omega) hd_dvd) hd_pos
    have hq_le_Y : (((dp.2 - 1) / dp.1 : ℕ) : ℝ) ≤ Y := by
      have hnat : dp.1 * ((dp.2 - 1) / dp.1) ≤ dp.2 := by
        rw [hmul_eq]; exact Nat.sub_le dp.2 1
      have hreal : (dp.1 : ℝ) * (((dp.2 - 1) / dp.1 : ℕ) : ℝ) ≤ (dp.2 : ℝ) := by
        exact_mod_cast hnat
      have hd_posR : (0 : ℝ) < dp.1 := by exact_mod_cast hd_pos
      exact (le_div_iff₀' hd_posR).mpr (hreal.trans hp_le) |>.trans_eq
        (mul_div_cancel_left₀ Y hd_posR.ne')
    exact mem_Icc.mpr ⟨hq_pos, Nat.le_floor hq_le_Y⟩
  have hIcc_ne : (Icc 1 ⌊Y⌋₊).Nonempty := by
    obtain ⟨dp₀, hdp₀⟩ := card_pos.mp hPairs_pos
    exact ⟨(dp₀.2 - 1) / dp₀.1, hPairs_map dp₀ hdp₀⟩
  have hfib_sum : (Pairs.card : ℝ) =
      ∑ k ∈ Icc 1 ⌊Y⌋₊, ((Pairs.filter fun dp ↦ (dp.2 - 1) / dp.1 = k).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise (f := fun dp : Σ _ : ℕ, ℕ ↦ (dp.2 - 1) / dp.1)
      (s := Pairs) (t := Icc 1 ⌊Y⌋₊) fun dp hdp ↦ hPairs_map dp hdp
    exact_mod_cast hnat
  set T : ℝ := (3 / 2 : ℝ) ^ ω / (12 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x)
  have hsum_le : ∑ _k ∈ Icc 1 ⌊Y⌋₊, T ≤
      ∑ k ∈ Icc 1 ⌊Y⌋₊, ((Pairs.filter fun dp ↦ (dp.2 - 1) / dp.1 = k).card : ℝ) := by
    have hfloor_le : ((Icc 1 ⌊Y⌋₊).card : ℝ) ≤ Y := by
      simpa [Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ Y)
    calc ∑ _k ∈ Icc 1 ⌊Y⌋₊, T = ((Icc 1 ⌊Y⌋₊).card : ℝ) * T := by simp
      _ ≤ Y * T := mul_le_mul_of_nonneg_right hfloor_le htarget_pos.le
      _ ≤ (Pairs.card : ℝ) := by simpa only [T, mul_div_assoc] using hPairs_bound
      _ = ∑ k ∈ Icc 1 ⌊Y⌋₊, ((Pairs.filter fun dp ↦ (dp.2 - 1) / dp.1 = k).card : ℝ) :=
          hfib_sum
  obtain ⟨k, hk_Icc, hk_card⟩ := Finset.exists_le_of_sum_le hIcc_ne hsum_le
  have hk_pos : 1 ≤ k := (mem_Icc.mp hk_Icc).1
  let F_k := Pairs.filter fun dp ↦ (dp.2 - 1) / dp.1 = k
  let calP := F_k.image Sigma.snd
  have hcalP_card : calP.card = F_k.card := by
    refine Finset.card_image_of_injOn fun dp₁ hdp₁ dp₂ hdp₂ heq ↦ ?_
    rcases mem_filter.mp (mem_coe.mp hdp₁) with ⟨hdp₁P, hk₁⟩
    rcases mem_filter.mp (mem_coe.mp hdp₂) with ⟨hdp₂P, hk₂⟩
    rcases mem_sigma.mp hdp₁P with ⟨_, hp₁_mem⟩
    rcases mem_sigma.mp hdp₂P with ⟨_, hp₂_mem⟩
    rcases Nat.mem_gluedQRPrimes_iff.mp (mem_filter.mp hp₁_mem).1 with
      ⟨hp₁_pr, _, _, hpd₁, _, _⟩
    rcases Nat.mem_gluedQRPrimes_iff.mp (mem_filter.mp hp₂_mem).1 with
      ⟨hp₂_pr, _, _, hpd₂, _, _⟩
    have hd₁ : dp₁.1 ∣ dp₁.2 - 1 := (Nat.modEq_iff_dvd' hp₁_pr.one_le).mp hpd₁.symm
    have hd₂ : dp₂.1 ∣ dp₂.2 - 1 := (Nat.modEq_iff_dvd' hp₂_pr.one_le).mp hpd₂.symm
    have heq₁ : dp₁.1 * k = dp₁.2 - 1 := hk₁ ▸ Nat.mul_div_cancel' hd₁
    have heq₂ : dp₂.1 * k = dp₂.2 - 1 := hk₂ ▸ Nat.mul_div_cancel' hd₂
    have heq_mul : dp₁.1 * k = dp₂.1 * k := by rw [heq₁, heq₂, heq]
    have hd_eq : dp₁.1 = dp₂.1 := Nat.eq_of_mul_eq_mul_right hk_pos heq_mul
    exact Sigma.ext hd_eq (heq_of_eq heq)
  have hF_k_ne : F_k.Nonempty := by
    refine Finset.card_pos.mp ?_
    exact_mod_cast htarget_pos.trans_le hk_card
  obtain ⟨dp₀, hdp₀_mem⟩ := hF_k_ne
  have hLk : L.Coprime k := by
    rcases mem_filter.mp hdp₀_mem with ⟨hdp₀P, hk₀⟩
    rcases mem_sigma.mp hdp₀P with ⟨_, hp₀_mem⟩
    exact (hk₀ ▸ (mem_filter.mp hp₀_mem).2).symm
  have hZ_gt1 : 1 < Z := by
    have hlog1 : 1 ≤ (Real.log y) ^ (2 * m) := one_le_pow₀ (by linarith only [hlog4])
    have hML6 : (6 : ℝ) ≤ ((M * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hM h3L
    have hx1B : 1 ≤ x ^ (1 - B) := Real.one_le_rpow hx_gt1.le h1B_pos.le
    have h12 : (6 : ℝ) ≤ (Real.log y) ^ (2 * m) * ((M * L : ℕ) : ℝ) := by
      nlinarith only [hlog1, hML6]
    have h123 : (6 : ℝ) ≤ Z := by dsimp [Z]; nlinarith only [h12, hx1B]
    linarith only [h123]
  have hlogZ_lo : ((1 - 2 * ε) / (B * Φ)) * y * (Real.log y) ^ 2 ≤ Real.log Z := by
    have h1 : 1 ≤ (Real.log y) ^ (2 * m) := one_le_pow₀ (by linarith only [hlog4])
    have hlog_y_nn : 0 ≤ Real.log ((Real.log y) ^ (2 * m)) := Real.log_nonneg h1
    have hlog_ML_ge : Real.log (L : ℝ) ≤ Real.log ((M * L : ℕ) : ℝ) := by
      refine Real.log_le_log (by exact_mod_cast hoddL.pos) ?_
      exact_mod_cast Nat.le_mul_of_pos_left L (by omega)
    have hZ_log_eq : Real.log Z =
        Real.log ((Real.log y) ^ (2 * m)) + Real.log ((M * L : ℕ) : ℝ) +
          (1 - B) * Real.log x := by
      have hpos1 : 0 < (Real.log y) ^ (2 * m) := pow_pos hlog_pos (2 * m)
      have hpos2 : (0 : ℝ) < ((M * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega : 0 < M) hoddL.pos
      have hpos3 : 0 < x ^ (1 - B) := Real.rpow_pos_of_pos hx_pos (1 - B)
      dsimp [Z]
      rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
        Real.log_rpow hx_pos]
    have hring : ((1 - 2 * ε) / Φ) * y * (Real.log y) ^ 2 +
        (1 - B) * (((1 - 2 * ε) / (B * Φ)) * y * (Real.log y) ^ 2) =
        ((1 - 2 * ε) / (B * Φ)) * y * (Real.log y) ^ 2 := by
      field_simp [hB_pos.ne', hΦ_pos.ne']
      ring
    have hlogx_c0 : ((1 - 2 * ε) / (B * Φ)) * y * (Real.log y) ^ 2 ≤ Real.log x := hlog_Q0_to_x
    have hx1B : (1 - B) * (((1 - 2 * ε) / (B * Φ)) * y * (Real.log y) ^ 2) ≤
        (1 - B) * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx_c0 h1B_pos.le
    linarith only [hZ_log_eq, hlog_y_nn, hlog_ML_ge, hlogL_lo, hx1B, hring]
  refine ⟨hlogQ0_lo, hlog_Q0_to_x, hlogx_hi, calQ, hcalQ_sub, hsqL, h3L, hoddL, hcopLM, hpf_L,
    hcop_lam, hω_lo, hω_hi, hlogL_lo, hML_xB, hcarm_le, k, calP, Z, hk_pos, hLk, hZ_gt1,
    fun p hp ↦ ?_, hcalP_card.symm ▸ hk_card, hlogZ_lo, hZ_le_x⟩
  obtain ⟨dp, hdp_Fk, rfl⟩ := mem_image.mp hp
  rcases mem_filter.mp hdp_Fk with ⟨hdpP, hkq⟩
  rcases mem_sigma.mp hdpP with ⟨hd_mem, hp_mem⟩
  rcases mem_filter.mp hp_mem with ⟨hp_qr, _⟩
  rcases Nat.mem_gluedQRPrimes_iff.mp hp_qr with ⟨hp_pr, hp_le, hpM, hpd, hpL', hp_sq⟩
  have hd_dvd_L : dp.1 ∣ L := (hgood_bound dp.1 hd_mem).1
  have hd_dvd_p : dp.1 ∣ dp.2 - 1 := (Nat.modEq_iff_dvd' hp_pr.one_le).mp hpd.symm
  have hmul_eq : dp.1 * k = dp.2 - 1 := hkq ▸ Nat.mul_div_cancel' hd_dvd_p
  have hdvd_kL : dp.2 - 1 ∣ k * L := by
    rw [← hmul_eq, mul_comm dp.1 k]
    exact Nat.mul_dvd_mul_left k hd_dvd_L
  have hmod_k : dp.2 ≡ 1 [MOD k] :=
    ((Nat.modEq_iff_dvd' hp_pr.one_le).mpr ⟨dp.1, by rw [← hmul_eq, mul_comm]⟩).symm
  have hcop_d : dp.2.Coprime dp.1 := coprime_of_dvd_sub_one hp_pr.one_le hd_dvd_p
  have hcop_L : dp.2.Coprime L := by
    rw [← Nat.mul_div_cancel' hd_dvd_L]
    exact hcop_d.mul_right hpL'
  exact ⟨hp_pr, hdvd_kL, hmod_k, hpM, hcop_L, hp_sq,
    hp_le.trans (hgood_bound dp.1 hd_mem).2.2.2.2.1⟩

/-- Repaired Pomerance prime pool construction (`main.tex`, lines 208–250, Equation (5)):
for $M \ge 2$, $\gcd(a, M) = 1$, $0 < B < 5/12$, and $0 < \varepsilon < 1/4$ satisfying
$864 \varepsilon \le 1 - B$, for all sufficiently large $y$ there exist a punctured smooth-prime
subset $\mathcal{Q} \subseteq \mathcal{Q}_0(M, y)$ (with product $L = \prod_{q \in \mathcal{Q}} q$),
an integer $k \ge 1$ coprime to $L$, a prime pool $\mathcal{P}$, and a cutoff
$Z \le x^{1 + \varepsilon}$ satisfying all congruence, Korselt, and quadratic-residue conditions
with
$$|\mathcal{P}| \ge \frac{(3/2)^{\omega(L)}}{12 (\omega(L) + 1) \varphi(M) \log x}.$$ -/
theorem exists_pomerance_primePool {M a : ℕ} (hM : 2 ≤ M) (haM : a.Coprime M)
    {B ε : ℝ} (hB_pos : 0 < B) (hB_lt : B < 5 / 12) (hε_pos : 0 < ε)
    (hε_bt : 864 * ε ≤ 1 - B) (hε_half : ε < 1 / 4) :
    ∃ y₁ : ℝ, Real.exp 4 ≤ y₁ ∧ (∀ y : ℝ, y₁ ≤ y →
      let x := pomeranceScaleX M B y
      ((1 - ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
        Real.log ((∏ q ∈ shiftedPrimesQ0 M y, q : ℕ) : ℝ) ∧
      ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ))) * y * (Real.log y) ^ 2 ≤
        Real.log x ∧
      Real.log x ≤ ((1 + 2 * ε) / (B * ((auxModulus M).totient : ℝ))) * y * (Real.log y) ^ 2 ∧
      ∃ calQ ⊆ shiftedPrimesQ0 M y,
        let L := ∏ q ∈ calQ, q
        Squarefree L ∧ 3 ≤ L ∧ Odd L ∧ L.Coprime M ∧ L.primeFactors = calQ ∧
        Nat.Coprime (ArithmeticFunction.carmichael L / 2) M.totient ∧
        ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ≤
          (L.primeFactors.card : ℝ) ∧
        (L.primeFactors.card : ℝ) ≤
          ((1 + ε) / ((auxModulus M).totient : ℝ)) * y * Real.log y ∧
        ((1 - 2 * ε) / ((auxModulus M).totient : ℝ)) * y * (Real.log y) ^ 2 ≤
          Real.log (L : ℝ) ∧
        ((M * L : ℕ) : ℝ) ≤ x ^ B ∧
        (ArithmeticFunction.carmichael L : ℝ) ≤
          (y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊) ∧
        ∃ (k : ℕ) (calP : Finset ℕ) (Z : ℝ),
          1 ≤ k ∧ L.Coprime k ∧ 1 < Z ∧
          (∀ p ∈ calP, p.Prime ∧ p - 1 ∣ k * L ∧ p ≡ 1 [MOD k] ∧ p ≡ a [MOD M] ∧
            p.Coprime L ∧ (∀ q ∈ L.primeFactors, IsSquare (p : ZMod q)) ∧ (p : ℝ) ≤ Z) ∧
          (3 / 2 : ℝ) ^ L.primeFactors.card /
            (12 * ((L.primeFactors.card + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) ≤
              (calP.card : ℝ) ∧
          ((1 - 2 * ε) / (B * ((auxModulus M).totient : ℝ))) * y * (Real.log y) ^ 2 ≤
            Real.log Z ∧
          Z ≤ x ^ (1 + ε)) := by
  obtain ⟨D, x₁, hx₁_exp2, hAGP⟩ := Nat.exists_agp_gluedQuadraticResidue_primes hB_pos hB_lt
  obtain ⟨y₀, hy₀_exp4, hy₀_bd⟩ := exists_shiftedPrimesQ0_and_pruned_bounds hM D hε_pos
    (by linarith only [hε_half])
  set Φ : ℝ := ((auxModulus M).totient : ℝ)
  set c₀ : ℝ := (1 - 2 * ε) / (B * Φ)
  set A_ll : ℝ := max 4 ((4 * (1 + ε) / Φ) / (ε * c₀))
  set Y_req : ℝ :=
    max y₀ <|
    max (Real.exp (Real.exp A_ll)) <|
    max ((M : ℝ) + 1) <|
    max ((M : ℝ) / (16 * c₀)) <|
    max (Real.log x₁ / (16 * c₀)) <|
    max (Real.log (M : ℝ) / (8 * ε * c₀ * B)) <|
    max (3 / (2 * (1 - B) * c₀))
        (1 / (8 * (1 - B) * c₀))
  refine ⟨Y_req, hy₀_exp4.trans (le_max_left _ _), fun y hy ↦ ?_⟩
  have hy_y₀ : y₀ ≤ y := (le_max_left _ _).trans hy
  have hy_r1 := (le_max_right _ _).trans hy
  have hy_expA : Real.exp (Real.exp A_ll) ≤ y := (le_max_left _ _).trans hy_r1
  have hy_r2 := (le_max_right _ _).trans hy_r1
  have hy_M1 : (M : ℝ) + 1 ≤ y := (le_max_left _ _).trans hy_r2
  have hy_r3 := (le_max_right _ _).trans hy_r2
  have hy_Mdiv : (M : ℝ) / (16 * c₀) ≤ y := (le_max_left _ _).trans hy_r3
  have hy_r4 := (le_max_right _ _).trans hy_r3
  have hy_x1 : Real.log x₁ / (16 * c₀) ≤ y := (le_max_left _ _).trans hy_r4
  have hy_r5 := (le_max_right _ _).trans hy_r4
  have hy_Mlog : Real.log (M : ℝ) / (8 * ε * c₀ * B) ≤ y := (le_max_left _ _).trans hy_r5
  have hy_r6 := (le_max_right _ _).trans hy_r5
  have hy_q : 3 / (2 * (1 - B) * c₀) ≤ y := (le_max_left _ _).trans hy_r6
  have hy_2 : 1 / (8 * (1 - B) * c₀) ≤ y := (le_max_right _ _).trans hy_r6
  have hll_ge_A : A_ll ≤ Real.log (Real.log y) := by
    have h1 : Real.exp A_ll ≤ Real.log y := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy_expA
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  rcases hy₀_bd y hy_y₀ with ⟨_, ⟨hlogQ0_lo, hlogQ0_hi⟩, _, hpruned⟩
  exact pomerance_primePool_at hM haM hB_pos hB_lt hε_pos hε_bt hε_half hx₁_exp2 hAGP
    (hy₀_exp4.trans hy_y₀) hll_ge_A hy_M1 hy_Mdiv hy_x1 hy_Mlog hy_q hy_2 hlogQ0_lo hlogQ0_hi
    hpruned

end Papers.arxiv_2101_09906

end
