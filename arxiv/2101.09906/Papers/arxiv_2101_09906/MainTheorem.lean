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
public import PaperLib.NumberTheory.CarmichaelNumber.QuadraticResiduePillar

import Papers.arxiv_2101_09906.CutoffAndSieve
import Papers.arxiv_2101_09906.GroupSubproduct
import Papers.arxiv_2101_09906.PrimePoolConstruction

/-!
# Carmichael Numbers in Coprime Residue Classes (`arXiv:2101.09906v1`, Main Theorem)

This module completes the formalization of Carl Pomerance, *"A note on Carmichael numbers in
residue classes"*, `arXiv:2101.09906v1` (`main.tex`), assembling
the Section 1 background theorems and introductory characterizations together with the full
quantitative Section 2 proof of Pomerance's main theorem (Theorem 1).

Specifically:
1. **Introductory characterizations, least Carmichael witness, and formalization notes**
   (`main.tex`, lines 58–60, 111–113, and 188–206; proved under standard Lean axioms):
   - `isCarmichael_iff_composite_and_forall_int_pow_modEq`: equivalence between `Nat.IsCarmichael`
     and composite integers $n > 1$ satisfying $b^n \equiv b \pmod n$ for every $b \in \mathbb{Z}$.
   - `least_carmichael_561`: $561$ is a Carmichael number and every natural number $n < 561$ is
     not Carmichael.
   - `banksPomerance_common_divisor_obstruction_15_20`: at $(a, M) = (15, 20)$,
     $g = \gcd(15, 20) = 5$ satisfies $\gcd(g, 2\varphi(g)) = 1$, yet no Carmichael number
     satisfies $n \equiv 15 \pmod{20}$.
   - `pomeranceScaleX_cutoff_standing_hypotheses_inhabited`: concrete non-vacuity witness for the
     hypotheses of `pomeranceScaleX_cutoff_obstruction`.
2. **Theorem 1 (`main.tex`, lines 94–99 and 327–349)**:
   - `exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log`: for every positive integer
     $M \ge 1$, there exists $X_0 \ge \exp(\exp(\exp 2))$ depending only on $M$ such that for
     every integer $a$ coprime to $M$ and every $X \ge X_0$,
     $$C_{a, M}(X) \ge X^{1 / (6 \log\log\log X)}.$$
   - `carmichaelCountMod_ge_rpow_one_div_six_log_log_log`, `infinite_isCarmichael_and_modEq`, and
     `main_theorem_quadratic_nonresidue_witness` (concrete intended-domain witness at
     $(a, M) = (3, 4)$ where $3$ is a quadratic nonresidue modulo $4$).
3. **Theorem W (`main.tex`, lines 82–87) and Theorem M (`main.tex`, lines 76–80)**:
   - `wright_exists_carmichaelCountMod_ge_rpow_div_log_log_log_sq`: Wright's lower bound
     $C_{a, M}(X) \ge X^{K_M / (\log\log\log X)^2}$ derived directly from Theorem 1 with
     $K_M = 1 / 6$.
   - `matomaki_exists_carmichaelCountMod_ge_rpow_one_fifth`: Matomäki's quadratic-residue lower
     bound $C_{a, M}(X) \ge X^{1 / 5}$ via `QuadraticResiduePillar` (proved unconditionally under
     standard Lean axioms).

## Main declarations

* `Papers.arxiv_2101_09906.isCarmichael_iff_composite_and_forall_int_pow_modEq`
* `Papers.arxiv_2101_09906.least_carmichael_561`
* `Papers.arxiv_2101_09906.banksPomerance_common_divisor_obstruction_15_20`
* `Papers.arxiv_2101_09906.pomeranceScaleX_cutoff_standing_hypotheses_inhabited`
* `Papers.arxiv_2101_09906.exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log`
* `Papers.arxiv_2101_09906.carmichaelCountMod_ge_rpow_one_div_six_log_log_log`
* `Papers.arxiv_2101_09906.infinite_isCarmichael_and_modEq`
* `Papers.arxiv_2101_09906.main_theorem_quadratic_nonresidue_witness`
* `Papers.arxiv_2101_09906.wright_exists_carmichaelCountMod_ge_rpow_div_log_log_log_sq`
* `Papers.arxiv_2101_09906.matomaki_exists_carmichaelCountMod_ge_rpow_one_fifth`

## Source correspondence

`main.tex` (`arXiv:2101.09906v1`):
* Lines 58–60 and 119–121 (Fermat-congruence definition of Carmichael numbers and least example
  $561$): `Papers.arxiv_2101_09906.isCarmichael_iff_composite_and_forall_int_pow_modEq`,
  `Papers.arxiv_2101_09906.least_carmichael_561`.
* Lines 76–80 (`Theorem M`):
  `Papers.arxiv_2101_09906.matomaki_exists_carmichaelCountMod_ge_rpow_one_fifth`.
* Lines 82–87 (`Theorem W`):
  `Papers.arxiv_2101_09906.wright_exists_carmichaelCountMod_ge_rpow_div_log_log_log_sq`.
* Lines 94–99 and 327–349 (Theorem 1):
  `Papers.arxiv_2101_09906.exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log`,
  `Papers.arxiv_2101_09906.carmichaelCountMod_ge_rpow_one_div_six_log_log_log`,
  `Papers.arxiv_2101_09906.infinite_isCarmichael_and_modEq`,
  `Papers.arxiv_2101_09906.main_theorem_quadratic_nonresidue_witness`.
* Lines 111–113 (common-divisor note):
  `Papers.arxiv_2101_09906.banksPomerance_common_divisor_obstruction_15_20`.

## Formalization notes

See `README.md#formalization-notes` for the prime-cutoff threshold discrepancy at
`main.tex:188-206` (repaired in `PrimePoolConstruction.lean` to prove Theorem 1 in full)
and the non-coprime progression note at `main.tex:111-113`.
-/

public section

open Finset PaperLib

namespace Papers.arxiv_2101_09906

/-! ### 1. Fermat-congruence characterization and non-vacuity / discrepancy witnesses -/

private lemma prod_primes_int_dvd {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) {z : ℤ}
    (hdvd : ∀ p ∈ S, (p : ℤ) ∣ z) : ((∏ p ∈ S, p : ℕ) : ℤ) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.cast_mul]
    have hp_pr : p.Prime := hprime p (mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hprime q (mem_insert_of_mem hq)
    have hcop_nat : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr fun heq ↦ hp (heq ▸ hq)
    have hcop_int : IsCoprime (p : ℤ) ((∏ q ∈ s, q : ℕ) : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr ((Int.gcd_natCast_natCast p (∏ q ∈ s, q)).trans hcop_nat)
    exact hcop_int.mul_dvd
      (hdvd p (mem_insert_self p s)) (ih hs_pr fun q hq ↦ hdvd q (mem_insert_of_mem hq))

/-- Equivalence between `Nat.IsCarmichael n` and Pomerance's Fermat-congruence definition: a
natural number $n$ is a Carmichael number if and only if $n > 1$ is composite and
$b^n \equiv b \pmod n$ holds for every integer $b \in \mathbb{Z}$. -/
theorem isCarmichael_iff_composite_and_forall_int_pow_modEq (n : ℕ) :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ b : ℤ, b ^ n ≡ b [ZMOD (n : ℤ)] := by
  refine ⟨fun hn ↦ ?_, fun ⟨h1, hnpr, hferm⟩ ↦ ?_⟩
  · rcases Nat.isCarmichael_iff_korselt.mp hn with ⟨h2, hnpr, hsq, hkors⟩
    refine ⟨by omega, hnpr, fun b ↦ ?_⟩
    have hdvd_prod : ((∏ p ∈ n.primeFactors, p : ℕ) : ℤ) ∣ b ^ n - b := by
      refine prod_primes_int_dvd (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) fun p hp ↦ ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hp_pr⟩
      obtain ⟨k, hk⟩ := hkors p hp_pr (Nat.dvd_of_mem_primeFactors hp)
      have hn_eq : n = (p - 1) * k + 1 := by omega
      have hZ : ((b ^ n - b : ℤ) : ZMod p) = 0 := by
        push_cast
        by_cases hx : (b : ZMod p) = 0
        · rw [hx, zero_pow (by omega), sub_zero]
        · rw [hn_eq, pow_add, pow_mul, pow_one, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul,
            sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hZ
    rw [Nat.prod_primeFactors_of_squarefree hsq] at hdvd_prod
    exact (Int.modEq_iff_dvd.mpr hdvd_prod).symm
  · have h2 : 2 < n := by
      by_contra hle2
      have hn2 : n = 2 := by omega
      exact hnpr (hn2 ▸ Nat.prime_two)
    refine ⟨h2, hnpr, fun b hb ↦ ?_⟩
    have hb_pos : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · exfalso
        have h1n : n = 1 := by simpa using hb
        omega
      · exact hpos
    rw [Nat.probablePrime_iff_modEq n hb_pos]
    have hZ := hferm (b : ℤ)
    have hdvdZ : (n : ℤ) ∣ (b : ℤ) * ((b : ℤ) ^ (n - 1) - 1) := by
      have heq : (b : ℤ) ^ n - (b : ℤ) = (b : ℤ) * ((b : ℤ) ^ (n - 1) - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      simpa [heq] using hZ.symm.dvd
    have hcopZ : IsCoprime (n : ℤ) (b : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hb.symm)
    have hdvd1 : (n : ℤ) ∣ (b : ℤ) ^ (n - 1) - 1 := hcopZ.dvd_of_dvd_mul_left hdvdZ
    have hmodZ : ((b ^ (n - 1) : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
      push_cast
      exact (Int.modEq_iff_dvd.mpr hdvd1).symm
    exact Int.natCast_modEq_iff.mp hmodZ

/-- $561$ is the least Carmichael number: $561$ is Carmichael and no natural number strictly below
$561$ is Carmichael. -/
theorem least_carmichael_561 : Nat.IsCarmichael 561 ∧ ∀ n < 561, ¬ n.IsCarmichael := by
  refine ⟨Nat.isCarmichael_561, fun n hn hc ↦ ?_⟩
  have hzero : Nat.carmichaelCountMod 0 1 560 = 0 :=
    Nat.carmichaelCountMod_eq_zero_of_lt_561 (by norm_num)
  have hmem : n ∈ Nat.carmichaelInAPFinset 0 1 560 :=
    Nat.mem_carmichaelInAPFinset_iff.mpr ⟨hc, by exact_mod_cast (by omega : n ≤ 560),
      Nat.modEq_one⟩
  rw [Nat.carmichaelCountMod_def, Finset.card_eq_zero] at hzero
  exact Finset.notMem_empty n (hzero ▸ hmem)

/-- Common-divisor progression counterexample under standard Lean axioms: for $(a, M) = (15, 20)$,
$g = \gcd(15, 20) = 5$ satisfies $\gcd(g, 2\varphi(g)) = 1$, yet no Carmichael number satisfies
$n \equiv 15 \pmod{20}$. -/
theorem banksPomerance_common_divisor_obstruction_15_20 :
    Nat.Coprime (Nat.gcd 15 20) (2 * (Nat.gcd 15 20).totient) ∧
      ¬ ∃ n : ℕ, n.IsCarmichael ∧ n ≡ 15 [MOD 20] := by
  refine ⟨by decide, fun ⟨n, hn, hmod⟩ ↦ ?_⟩
  have hobs := PaperLib.Nat.modEq_one_gcd_prime_sub_one_of_isCarmichael_of_modEq hn hmod
    (by decide : _root_.Nat.Prime 5) ⟨3, by norm_num⟩ ⟨4, by norm_num⟩
  exact absurd hobs (by decide)

/-- Joint non-vacuity witness for the standing hypotheses of `pomeranceScaleX_cutoff_obstruction`
under standard Lean axioms: at $M = 4$, $D = 1$, and $B = 83 / 200 \in (5 / 17, 5 / 12)$, there
exists $y \ge e^4$ where $\mathcal{Q}_0(4, y)$ is nonempty and the prime-cutoff threshold
comparison holds for every punctured subset $\mathcal{Q} \subseteq \mathcal{Q}_0(4, y)$ removing
at most one prime. -/
theorem pomeranceScaleX_cutoff_standing_hypotheses_inhabited :
    (2 : ℕ) ≤ 4 ∧ (83 / 200 : ℝ) ∈ Set.Ioo (5 / 17 : ℝ) (5 / 12) ∧
      (∃ y : ℝ, Real.exp 4 ≤ y ∧ (shiftedPrimesQ0 4 y).Nonempty ∧
        let L := ∏ q ∈ shiftedPrimesQ0 4 y, q
        3 ≤ L ∧ ∀ d : ℕ, d ∣ L →
          (d : ℝ) * (pomeranceScaleX 4 (83 / 200) y) ^ (1 - (83 / 200 : ℝ)) <
            ((4 : ℕ) * L : ℝ) * (pomeranceScaleX 4 (83 / 200) y) ^ (1 - (83 / 200 : ℝ))) := by
  have hM : (2 : ℕ) ≤ 4 := by omega
  have hB : (83 / 200 : ℝ) ∈ Set.Ioo (5 / 17 : ℝ) (5 / 12) := ⟨by norm_num, by norm_num⟩
  obtain ⟨y₀, hy₀, hobs⟩ := pomeranceScaleX_cutoff_obstruction hM 1 hB
  obtain ⟨h3L, _, hd_lt, _⟩ := (hobs y₀ le_rfl).2 (shiftedPrimesQ0 4 y₀) Subset.rfl (by simp)
  have hne : (shiftedPrimesQ0 4 y₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : ∏ q ∈ shiftedPrimesQ0 4 y₀, q = 1 := by rw [hemp, Finset.prod_empty]
    omega
  exact ⟨hM, hB, y₀, hy₀, hne, h3L, hd_lt⟩

/-! ### 2. Quantitative estimates for the final asymptotic evaluation -/

private lemma hundred_one_div_two_fifty_lt_log_three_halves :
    (101 / 250 : ℝ) < Real.log (3 / 2 : ℝ) := by
  have h1 : (249 / 250 : ℝ) ≤ Real.exp (-1 / 250 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 250 : ℝ)]
  have h2 : (2 / 3 : ℝ) < (249 / 250 : ℝ) ^ 101 := by norm_num
  have h3 : (249 / 250 : ℝ) ^ 101 ≤ Real.exp (-101 / 250 : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) h1 101).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; norm_num)
  have hlog := Real.log_lt_log (by norm_num) (h2.trans_le h3)
  rw [Real.log_exp, Real.log_div two_ne_zero (by norm_num)] at hlog
  rw [Real.log_div (by norm_num) two_ne_zero]
  linarith

private lemma log_sq_le_self_of_exp_six_le {y : ℝ} (hy : Real.exp 6 ≤ y) :
    (Real.log y) ^ 2 ≤ y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 6) hy
  have hs6 : 6 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 6) hy
  have hp3 := Real.pow_div_factorial_le_exp (Real.log y) (by linarith) 3
  rw [Real.exp_log hy_pos, show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] at hp3
  have hmul : (Real.log y) ^ 2 * 6 ≤ (Real.log y) ^ 3 := by
    calc (Real.log y) ^ 2 * 6 ≤ (Real.log y) ^ 2 * Real.log y :=
          mul_le_mul_of_nonneg_left hs6 (sq_nonneg _)
      _ = (Real.log y) ^ 3 := by ring
  linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp hp3]

private lemma two_mul_log_log_le_div_fifty_six {y : ℝ} (hy : Real.exp (Real.exp 224) ≤ y) :
    2 * Real.log (Real.log y) ≤ (1 / 56 : ℝ) * Real.log y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hlog_ge : Real.exp 224 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy
  have hlog_pos : 0 < Real.log y := lt_of_lt_of_le (Real.exp_pos 224) hlog_ge
  have hs224 : 224 ≤ Real.log (Real.log y) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 224) hlog_ge
  set s := Real.log (Real.log y)
  have hp2 := Real.pow_div_factorial_le_exp s (by linarith) 2
  rw [Real.exp_log hlog_pos, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat] at hp2
  have hs_sq : 224 * s ≤ s ^ 2 := by nlinarith [hs224]
  linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hp2]

private lemma exists_primeCounting_floor_le :
    ∃ y_pc : ℝ, Real.exp 4 ≤ y_pc ∧ ∀ y : ℝ, y_pc ≤ y →
      (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (7 / 5 : ℝ) * (y / Real.log y) := by
  obtain ⟨C₀, hC₀, hSW₀⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 1 zero_lt_one
  let U : ℝ := max 500 (25 * C₀)
  refine ⟨Real.exp U, Real.exp_le_exp.mpr ((by norm_num : (4 : ℝ) ≤ 500).trans (le_max_left _ _)),
    fun z hz ↦ ?_⟩
  have hU500 : 500 ≤ U := le_max_left _ _
  have hUC₀ : 25 * C₀ ≤ U := le_max_right _ _
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos U) hz
  have hz3 : 3 ≤ z := ((by linarith [Real.add_one_le_exp U] : (3 : ℝ) ≤ Real.exp U)).trans hz
  have hlogz_ge : U ≤ Real.log z := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos U) hz
  have hlogz_pos : 0 < Real.log z := by linarith
  let u : ℝ := z ^ (4 / 5 : ℝ)
  let P := Nat.primesLE ⌊z⌋₊
  let P₁ := P.filter fun p : ℕ ↦ (p : ℝ) ≤ u
  let P₂ := P.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ u)
  have hP_card : (Nat.primeCounting ⌊z⌋₊ : ℝ) = (P₁.card : ℝ) + (P₂.card : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := P)
      (p := fun p : ℕ ↦ (p : ℝ) ≤ u)).symm
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hz_pos _
  have hP₁_le : (P₁.card : ℝ) ≤ u := by
    have hsub : P₁ ⊆ Finset.Icc 1 ⌊u⌋₊ := fun p hp ↦ mem_Icc.mpr
      ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_le, Nat.le_floor (mem_filter.mp hp).2⟩
    exact ((by exact_mod_cast card_le_card hsub : (P₁.card : ℝ) ≤ (Finset.Icc 1 ⌊u⌋₊).card).trans
      (by simp)).trans (Nat.floor_le hu_pos.le)
  have hu_le_zlog : u ≤ z / (10 * Real.log z) := by
    have hexp := Real.sum_le_exp_of_nonneg (x := Real.log z / 5) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    have hz15 : 10 * Real.log z ≤ z ^ (1 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos hz_pos, show Real.log z * (1 / 5 : ℝ) = Real.log z / 5 by ring]
      nlinarith
    have hsplit : u * z ^ (1 / 5 : ℝ) = z := by
      dsimp [u]
      rw [← Real.rpow_add hz_pos, show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num, Real.rpow_one]
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hz15 hu_pos.le).trans_eq hsplit
  have hsw_1 := hSW₀ z hz3 1 le_rfl
    (by rw [Real.rpow_one, Nat.cast_one]; linarith) 0 (isCoprime_zero_left.mpr isUnit_one)
  rw [Nat.totient_one, Nat.cast_one, div_one, Real.rpow_one] at hsw_1
  have hθ1_up : Chebyshev.thetaIntMod z 1 0 ≤ (26 / 25 : ℝ) * z := by
    have h2 : C₀ * z / Real.log z ≤ (1 / 25 : ℝ) * z := by rw [div_le_iff₀ hlogz_pos]; nlinarith
    linarith [(abs_le.mp hsw_1).2]
  have hP₂_le : (P₂.card : ℝ) ≤ (13 / 10 : ℝ) * (z / Real.log z) := by
    have hlog_u : Real.log u = (4 / 5 : ℝ) * Real.log z := by
      dsimp [u]; rw [Real.log_rpow hz_pos, mul_comm]
    have hset : (Ioc 0 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]) =
        P := by
      ext p; rw [mem_filter, mem_Ioc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hle⟩, hp, _⟩ ↦ ⟨hle, hp⟩,
        fun ⟨hle, hp⟩ ↦ ⟨⟨hp.pos, hle⟩, hp, Int.modEq_one⟩⟩
    have hsum_lo : (P₂.card : ℝ) * ((4 / 5 : ℝ) * Real.log z) ≤
        Chebyshev.thetaIntMod z 1 0 := by
      rw [Chebyshev.thetaIntMod_def, hset]
      calc (P₂.card : ℝ) * ((4 / 5 : ℝ) * Real.log z)
          = ∑ _p ∈ P₂, Real.log u := by simp [hlog_u]
        _ ≤ ∑ p ∈ P₂, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp ↦
            Real.log_le_log hu_pos (not_le.mp (mem_filter.mp hp).2).le
        _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (filter_subset _ _) fun _ _ _ ↦ Real.log_natCast_nonneg _
    have hrew : (13 / 10 : ℝ) * (z / Real.log z) =
        ((26 / 25 : ℝ) * z) / ((4 / 5 : ℝ) * Real.log z) := by
      field_simp [hlogz_pos.ne']; norm_num
    rw [hrew]; exact (le_div_iff₀ (by positivity)).mpr (hsum_lo.trans hθ1_up)
  have hcomb : z / (10 * Real.log z) + (13 / 10 : ℝ) * (z / Real.log z) =
      (7 / 5 : ℝ) * (z / Real.log z) := by ring
  linarith [hP_card, hP₁_le.trans hu_le_zlog, hP₂_le]

private lemma mul_pow_four_le_exp_mul {C α y : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hy : 120 * C / α ^ 5 ≤ y) :
    C * y ^ 4 ≤ Real.exp (α * y) := by
  have hy_nn : 0 ≤ y := le_trans (by positivity) hy
  have hp5 := Real.pow_div_factorial_le_exp (α * y) (by positivity) 5
  rw [show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat] at hp5
  have h1 : 120 * C ≤ y * α ^ 5 := (div_le_iff₀ (pow_pos hα 5)).mp hy
  have h2 : C * y ^ 4 ≤ (α * y) ^ 5 / 120 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 120)]
    calc C * y ^ 4 * 120 = (120 * C) * y ^ 4 := by ring
      _ ≤ (y * α ^ 5) * y ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (α * y) ^ 5 := by ring
  exact h2.trans hp5

private lemma mul_sq_le_exp_mul {C α y : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hy : 6 * C / α ^ 3 ≤ y) :
    C * y ^ 2 ≤ Real.exp (α * y) := by
  have hy_nn : 0 ≤ y := le_trans (by positivity) hy
  have hp3 := Real.pow_div_factorial_le_exp (α * y) (by positivity) 3
  rw [show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] at hp3
  have h1 : 6 * C ≤ y * α ^ 3 := (div_le_iff₀ (pow_pos hα 3)).mp hy
  have h2 : C * y ^ 2 ≤ (α * y) ^ 3 / 6 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    calc C * y ^ 2 * 6 = (6 * C) * y ^ 2 := by ring
      _ ≤ (y * α ^ 3) * y ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
      _ = (α * y) ^ 3 := by ring
  exact h2.trans hp3

private lemma exists_ge_eleven (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ : ℝ) :
    ∃ Y : ℝ, a₁ ≤ Y ∧ a₂ ≤ Y ∧ a₃ ≤ Y ∧ a₄ ≤ Y ∧ a₅ ≤ Y ∧ a₆ ≤ Y ∧
      a₇ ≤ Y ∧ a₈ ≤ Y ∧ a₉ ≤ Y ∧ a₁₀ ≤ Y ∧ a₁₁ ≤ Y := by
  let Y : ℝ :=
    max a₁ (max a₂ (max a₃ (max a₄ (max a₅ (max a₆ (max a₇ (max a₈ (max a₉ (max a₁₀ a₁₁)))))))))
  have r1 : max a₂ (max a₃ (max a₄ (max a₅ (max a₆ (max a₇ (max a₈ (max a₉ (max a₁₀ a₁₁)))))))) ≤
      Y := le_max_right _ _
  have r2 := (le_max_right _ _).trans r1
  have r3 := (le_max_right _ _).trans r2
  have r4 := (le_max_right _ _).trans r3
  have r5 := (le_max_right _ _).trans r4
  have r6 := (le_max_right _ _).trans r5
  have r7 := (le_max_right _ _).trans r6
  have r8 := (le_max_right _ _).trans r7
  have r9 := (le_max_right _ _).trans r8
  exact ⟨Y, le_max_left _ _, (le_max_left _ _).trans r1, (le_max_left _ _).trans r2,
    (le_max_left _ _).trans r3, (le_max_left _ _).trans r4, (le_max_left _ _).trans r5,
    (le_max_left _ _).trans r6, (le_max_left _ _).trans r7, (le_max_left _ _).trans r8,
    (le_max_left _ _).trans r9, (le_max_right _ _).trans r9⟩

/-! ### 3. Proof of Theorem 1 -/

private lemma carmichael_le_exp_of_primeCounting {L : ℕ} {y : ℝ}
    (hy_e6 : Real.exp 6 ≤ y) (hy_224 : Real.exp (Real.exp 224) ≤ y)
    (hpc_bd : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (7 / 5 : ℝ) * (y / Real.log y))
    (hcarm_le : (ArithmeticFunction.carmichael L : ℝ) ≤
      (y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊)) :
    (ArithmeticFunction.carmichael L : ℝ) ≤ Real.exp ((57 / 40 : ℝ) * y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 6) hy_e6
  have hy_ge1 : (1 : ℝ) ≤ y := (Real.one_le_exp (by norm_num)).trans hy_e6
  have hlogy_ge6 : 6 ≤ Real.log y :=
    (Real.log_exp 6).symm.trans_le (Real.log_le_log (Real.exp_pos 6) hy_e6)
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le (by norm_num) hlogy_ge6
  have hll_bd := two_mul_log_log_le_div_fifty_six hy_224
  have hlog_yz : Real.log (y * (Real.log y) ^ 2) ≤ (57 / 56 : ℝ) * Real.log y := by
    rw [Real.log_mul hy_pos.ne' (pow_ne_zero 2 hlogy_pos.ne'), Real.log_pow]
    push_cast
    linarith only [hll_bd]
  have hyz_pos : 0 < y * (Real.log y) ^ 2 := by positivity
  have hyz_ge1 : 1 ≤ y * (Real.log y) ^ 2 := by nlinarith only [hy_ge1, hlogy_ge6]
  have hlog_pow : Real.log ((y * (Real.log y) ^ 2) ^ (Nat.primeCounting ⌊y⌋₊)) ≤
      (57 / 40 : ℝ) * y := by
    rw [Real.log_pow]
    calc (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log (y * (Real.log y) ^ 2)
      _ ≤ ((7 / 5 : ℝ) * (y / Real.log y)) * ((57 / 56 : ℝ) * Real.log y) :=
          mul_le_mul hpc_bd hlog_yz (Real.log_nonneg hyz_ge1) (by positivity)
      _ = (57 / 40 : ℝ) * y := by field_simp [hlogy_pos.ne']; ring
  refine hcarm_le.trans ?_
  rw [← Real.exp_log (pow_pos hyz_pos _)]
  exact Real.exp_le_exp.mpr hlog_pow

private lemma bakerSchmidt_add_davenport_modUnitSubgroup_le_exp {k M L : ℕ}
    [NeZero (k * M * L)] {B₀ C_x x y : ℝ} (hM : 2 ≤ M) (h3L : 3 ≤ L) (hcopLM : L.Coprime M)
    (hLk : L.Coprime k) (hB₀_pos : 0 < B₀) (hC_x_pos : 0 < C_x) (hx_pos : 0 < x)
    (hy_ge1 : (1 : ℝ) ≤ y) (hlogx_sq : Real.log x ≤ C_x * y ^ 2)
    (hML_xB : ((M * L : ℕ) : ℝ) ≤ x ^ B₀)
    (hcarm_exp : (ArithmeticFunction.carmichael L : ℝ) ≤ Real.exp ((57 / 40 : ℝ) * y))
    (hy_BG : 120 * (2 * ((M : ℝ) ^ 2 + 8) * (5 + B₀ * C_x) ^ 2 + 1) / (1 / 20 : ℝ) ^ 5 ≤ y) :
    (CommGroup.bakerSchmidtBound (modUnitSubgroup k M L) : ℝ) +
        (CommGroup.davenportConstant (modUnitSubgroup k M L) : ℝ) ≤
      Real.exp ((29 / 10 : ℝ) * y) := by
  let G := modUnitSubgroup k M L
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
  have hBG_bd := bakerSchmidtBound_modUnitSubgroup_le_real (k := k) hcopLM hLk
  have hDG_bd : (CommGroup.davenportConstant G : ℝ) ≤ (CommGroup.bakerSchmidtBound G : ℝ) + 1 := by
    exact_mod_cast CommGroup.davenportConstant_le_bakerSchmidtBound_add_one G
  have hcarm_sq : ((M : ℝ) * ArithmeticFunction.carmichael L) ^ 2 + 8 ≤
      ((M : ℝ) ^ 2 + 8) * Real.exp ((57 / 20 : ℝ) * y) := by
    have hsq : (ArithmeticFunction.carmichael L : ℝ) ^ 2 ≤ Real.exp ((57 / 20 : ℝ) * y) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcarm_exp 2).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hexp1 : (1 : ℝ) ≤ Real.exp ((57 / 20 : ℝ) * y) := Real.one_le_exp (by positivity)
    calc ((M : ℝ) * ArithmeticFunction.carmichael L) ^ 2 + 8
        = (M : ℝ) ^ 2 * (ArithmeticFunction.carmichael L : ℝ) ^ 2 + 8 * 1 := by ring
      _ ≤ (M : ℝ) ^ 2 * Real.exp ((57 / 20 : ℝ) * y) + 8 * Real.exp ((57 / 20 : ℝ) * y) :=
          add_le_add (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hexp1 (by norm_num))
      _ = ((M : ℝ) ^ 2 + 8) * Real.exp ((57 / 20 : ℝ) * y) := by ring
  have hlog2ML : Real.log (2 * (M : ℝ) * L) + 4 ≤ (5 + B₀ * C_x) * y ^ 2 := by
    have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have h1 : Real.log (2 * (M : ℝ) * L) = Real.log 2 + Real.log ((M * L : ℕ) : ℝ) := by
      rw [show 2 * (M : ℝ) * (L : ℝ) = 2 * ((M * L : ℕ) : ℝ) by push_cast; ring,
        Real.log_mul two_ne_zero hML_pos.ne']
    have h2 : Real.log ((M * L : ℕ) : ℝ) ≤ B₀ * Real.log x := by
      simpa [Real.log_rpow hx_pos] using Real.log_le_log hML_pos hML_xB
    have h3 : B₀ * Real.log x ≤ (B₀ * C_x) * y ^ 2 :=
      (mul_le_mul_of_nonneg_left hlogx_sq hB₀_pos.le).trans_eq (by ring)
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hy2_ge1 : (1 : ℝ) ≤ y ^ 2 := by nlinarith only [hy_ge1]
    calc Real.log (2 * (M : ℝ) * L) + 4
        = Real.log 2 + Real.log ((M * L : ℕ) : ℝ) + 4 := by rw [h1]
      _ ≤ 1 + (B₀ * C_x) * y ^ 2 + 4 := by linarith only [hlog2, h2, h3]
      _ ≤ 5 * y ^ 2 + (B₀ * C_x) * y ^ 2 := by linarith only [hy2_ge1]
      _ = (5 + B₀ * C_x) * y ^ 2 := by ring
  have hlog2ML_nn : 0 ≤ Real.log (2 * (M : ℝ) * L) + 4 := by
    have hML6 : (6 : ℝ) ≤ (M : ℝ) * L := by exact_mod_cast Nat.mul_le_mul hM h3L
    have h12 : (1 : ℝ) ≤ 2 * (M : ℝ) * L := by linarith only [hML6]
    have hln : 0 ≤ Real.log (2 * (M : ℝ) * L) := Real.log_nonneg h12
    linarith only [hln]
  have hBG_poly : (CommGroup.bakerSchmidtBound G : ℝ) ≤
      ((M : ℝ) ^ 2 + 8) * (5 + B₀ * C_x) ^ 2 * y ^ 4 * Real.exp ((57 / 20 : ℝ) * y) := by
    have hsq_log : (Real.log (2 * (M : ℝ) * L) + 4) ^ 2 ≤ (5 + B₀ * C_x) ^ 2 * y ^ 4 :=
      (pow_le_pow_left₀ hlog2ML_nn hlog2ML 2).trans_eq (by ring)
    calc (CommGroup.bakerSchmidtBound G : ℝ)
        ≤ (((M : ℝ) * ArithmeticFunction.carmichael L) ^ 2 + 8) *
            (Real.log (2 * (M : ℝ) * L) + 4) ^ 2 := hBG_bd
      _ ≤ (((M : ℝ) ^ 2 + 8) * Real.exp ((57 / 20 : ℝ) * y)) *
            ((5 + B₀ * C_x) ^ 2 * y ^ 4) :=
          mul_le_mul hcarm_sq hsq_log (sq_nonneg _) (by positivity)
      _ = ((M : ℝ) ^ 2 + 8) * (5 + B₀ * C_x) ^ 2 * y ^ 4 * Real.exp ((57 / 20 : ℝ) * y) := by
          ring
  set C_BG : ℝ := 2 * ((M : ℝ) ^ 2 + 8) * (5 + B₀ * C_x) ^ 2 + 1
  have h1_le : (1 : ℝ) ≤ y ^ 4 * Real.exp ((57 / 20 : ℝ) * y) := by
    have hy4 : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy_ge1
    have he : (1 : ℝ) ≤ Real.exp ((57 / 20 : ℝ) * y) := Real.one_le_exp (by positivity)
    nlinarith only [hy4, he]
  have hexpand : (C_BG * y ^ 4) * Real.exp ((57 / 20 : ℝ) * y) =
      2 * (((M : ℝ) ^ 2 + 8) * (5 + B₀ * C_x) ^ 2 * y ^ 4 * Real.exp ((57 / 20 : ℝ) * y)) +
        y ^ 4 * Real.exp ((57 / 20 : ℝ) * y) := by dsimp [C_BG]; ring
  have hsum_poly : (CommGroup.bakerSchmidtBound G : ℝ) + (CommGroup.davenportConstant G : ℝ) ≤
      (C_BG * y ^ 4) * Real.exp ((57 / 20 : ℝ) * y) := by
    linarith only [hDG_bd, hBG_poly, h1_le, hexpand]
  have hy4_exp : C_BG * y ^ 4 ≤ Real.exp ((1 / 20 : ℝ) * y) :=
    mul_pow_four_le_exp_mul (by dsimp [C_BG]; positivity) (by norm_num) hy_BG
  calc (CommGroup.bakerSchmidtBound G : ℝ) + (CommGroup.davenportConstant G : ℝ)
      ≤ (C_BG * y ^ 4) * Real.exp ((57 / 20 : ℝ) * y) := hsum_poly
    _ ≤ Real.exp ((1 / 20 : ℝ) * y) * Real.exp ((57 / 20 : ℝ) * y) :=
        mul_le_mul_of_nonneg_right hy4_exp (Real.exp_pos _).le
    _ = Real.exp ((29 / 10 : ℝ) * y) := by rw [← Real.exp_add]; congr 1; ring

private lemma calP_card_and_ratio_bounds {M ω P_card B_G t : ℕ} {Φ C_x x y : ℝ}
    (hM : 2 ≤ M) (hΦ_pos : 0 < Φ) (hΦ_ge1 : (1 : ℝ) ≤ Φ) (hC_x_pos : 0 < C_x)
    (hy_ge1 : (1 : ℝ) ≤ y) (hlogy_pos : 0 < Real.log y) (hy_log_le_sq : y * Real.log y ≤ y ^ 2)
    (hlogx_pos : 0 < Real.log x) (hlogx_sq : Real.log x ≤ C_x * y ^ 2)
    (hω_lo : ((1 - 2 * (1 / 2000 : ℝ)) / Φ) * y * Real.log y ≤ (ω : ℝ))
    (hω_hi : (ω : ℝ) ≤ ((1 + (1 / 2000 : ℝ)) / Φ) * y * Real.log y)
    (hcalP_card_lo : (3 / 2 : ℝ) ^ ω /
      (12 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) ≤ (P_card : ℝ))
    (hy_den : 120 * (72 * (M.totient : ℝ) * C_x) / (1 : ℝ) ^ 5 ≤ y)
    (hy_5 : Real.exp ((5 * Φ) / ((1 - 2 * (1 / 2000 : ℝ)) * (101 / 250))) ≤ y)
    (hy_4 : Real.exp ((4 * Φ) / ((1 / 2000 : ℝ) * (101 / 250))) ≤ y)
    (hBG_exp : (B_G : ℝ) ≤ Real.exp ((29 / 10 : ℝ) * y))
    (ht_pos : (0 : ℝ) < t) (ht_le_exp3y : (t : ℝ) ≤ Real.exp (3 * y)) :
    t ≤ P_card ∧
      0 < ((P_card - B_G : ℕ) : ℝ) / (t : ℝ) ∧
      ((1 - 3 * (1 / 2000 : ℝ)) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y ≤
        Real.log (((P_card - B_G : ℕ) : ℝ) / (t : ℝ)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
  have hω1_le : ((ω + 1 : ℕ) : ℝ) ≤ 3 * y ^ 2 := by
    have hω_sq : (ω : ℝ) ≤ (1 + (1 / 2000 : ℝ)) * y ^ 2 := calc
      (ω : ℝ) ≤ ((1 + (1 / 2000 : ℝ)) / Φ) * y * Real.log y := hω_hi
      _ = ((1 + (1 / 2000 : ℝ)) / Φ) * (y * Real.log y) := by ring
      _ ≤ (1 + (1 / 2000 : ℝ)) * (y * Real.log y) :=
          mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hΦ_ge1) (by positivity)
      _ ≤ (1 + (1 / 2000 : ℝ)) * y ^ 2 :=
          mul_le_mul_of_nonneg_left hy_log_le_sq (by norm_num)
    have hy2_ge1 : (1 : ℝ) ≤ y ^ 2 := by nlinarith only [hy_ge1]
    have hω_2 : (ω : ℝ) ≤ 2 * y ^ 2 :=
      hω_sq.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg y))
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hω_2, hy2_ge1]
  set C_den : ℝ := 72 * (M.totient : ℝ) * C_x
  have hden_le : 24 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x ≤ Real.exp y := by
    have hmul := mul_le_mul hω1_le hlogx_sq hlogx_pos.le (by positivity)
    have h1 : 24 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x ≤ C_den * y ^ 4 := calc
      24 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x
        = (24 * (M.totient : ℝ)) * (((ω + 1 : ℕ) : ℝ) * Real.log x) := by ring
      _ ≤ (24 * (M.totient : ℝ)) * ((3 * y ^ 2) * (C_x * y ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = C_den * y ^ 4 := by dsimp [C_den]; ring
    simpa using h1.trans
      (mul_pow_four_le_exp_mul (by dsimp [C_den]; positivity) zero_lt_one hy_den)
  have hM_tot_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcalP_exp : 2 * (3 / 2 : ℝ) ^ ω / Real.exp y ≤ (P_card : ℝ) := by
    have hdiv : 2 * (3 / 2 : ℝ) ^ ω / Real.exp y ≤
        (3 / 2 : ℝ) ^ ω / (12 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) := by
      rw [div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
      calc 2 * (3 / 2 : ℝ) ^ ω * (12 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x)
          = (3 / 2 : ℝ) ^ ω * (24 * ((ω + 1 : ℕ) : ℝ) * (M.totient : ℝ) * Real.log x) := by ring
        _ ≤ (3 / 2 : ℝ) ^ ω * Real.exp y := mul_le_mul_of_nonneg_left hden_le (by positivity)
    exact hdiv.trans hcalP_card_lo
  have hlog32 := hundred_one_div_two_fifty_lt_log_three_halves
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := lt_trans (by norm_num) hlog32
  have hpow32_ge_exp5y : Real.exp (5 * y) ≤ (3 / 2 : ℝ) ^ ω := by
    have hlog_ge : (5 * Φ) / ((1 - 2 * (1 / 2000 : ℝ)) * (101 / 250)) ≤ Real.log y :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hy_5)
    have h1 : 5 * Φ ≤ Real.log y * ((1 - 2 * (1 / 2000 : ℝ)) * (101 / 250)) :=
      (div_le_iff₀ (by norm_num)).mp hlog_ge
    have h2 : 5 * y ≤ (((1 - 2 * (1 / 2000 : ℝ)) / Φ) * y * Real.log y) * (101 / 250) := by
      rw [show (((1 - 2 * (1 / 2000 : ℝ)) / Φ) * y * Real.log y) * (101 / 250) =
        (y * (Real.log y * ((1 - 2 * (1 / 2000 : ℝ)) * (101 / 250)))) / Φ by ring]
      rw [le_div_iff₀ hΦ_pos, show 5 * y * Φ = y * (5 * Φ) by ring]
      exact mul_le_mul_of_nonneg_left h1 hy_pos.le
    have h3 : 5 * y ≤ (ω : ℝ) * Real.log (3 / 2 : ℝ) :=
      h2.trans (mul_le_mul hω_lo hlog32.le (by norm_num) (Nat.cast_nonneg ω))
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ ω), Real.log_pow]
    exact Real.exp_le_exp.mpr h3
  have hcalP_ge_2exp4y : 2 * Real.exp (4 * y) ≤ (P_card : ℝ) := by
    have h1 : 2 * Real.exp (4 * y) ≤ 2 * (3 / 2 : ℝ) ^ ω / Real.exp y := by
      rw [le_div_iff₀ (Real.exp_pos y), show 2 * Real.exp (4 * y) * Real.exp y =
        2 * (Real.exp (4 * y) * Real.exp y) by ring, ← Real.exp_add,
        show 4 * y + y = 5 * y by ring]
      exact mul_le_mul_of_nonneg_left hpow32_ge_exp5y zero_le_two
    exact h1.trans hcalP_exp
  have ht_up : t ≤ P_card := by
    have h34 : Real.exp (3 * y) ≤ Real.exp (4 * y) :=
      Real.exp_le_exp.mpr (by linarith only [hy_pos])
    have hexp_pos : 0 < Real.exp (4 * y) := Real.exp_pos (4 * y)
    have hexp_le : Real.exp (3 * y) ≤ 2 * Real.exp (4 * y) := by linarith only [h34, hexp_pos]
    exact_mod_cast ht_le_exp3y.trans (hexp_le.trans hcalP_ge_2exp4y)
  have hratio_ge : (3 / 2 : ℝ) ^ ω / Real.exp (4 * y) ≤
      ((P_card - B_G : ℕ) : ℝ) / (t : ℝ) := by
    have h29_4 : Real.exp ((29 / 10 : ℝ) * y) ≤ Real.exp (4 * y) :=
      Real.exp_le_exp.mpr (by linarith only [hy_pos])
    have hBG_half : (B_G : ℝ) ≤ (P_card : ℝ) / 2 := by
      linarith only [hBG_exp, h29_4, hcalP_ge_2exp4y]
    have hP_nn : (0 : ℝ) ≤ P_card := Nat.cast_nonneg P_card
    have hBG_le_P : B_G ≤ P_card := by
      have hle : (B_G : ℝ) ≤ (P_card : ℝ) := by linarith only [hBG_half, hP_nn]
      exact_mod_cast hle
    have hsub_ge : (P_card : ℝ) / 2 ≤ ((P_card - B_G : ℕ) : ℝ) := by
      have hcast : ((P_card - B_G : ℕ) : ℝ) = (P_card : ℝ) - (B_G : ℝ) := Nat.cast_sub hBG_le_P
      linarith only [hcast, hBG_half]
    calc (3 / 2 : ℝ) ^ ω / Real.exp (4 * y)
        = ((2 * (3 / 2 : ℝ) ^ ω / Real.exp y) / 2) / Real.exp (3 * y) := by
            rw [show (4 : ℝ) * y = y + 3 * y by ring, Real.exp_add]
            field_simp [(Real.exp_pos y).ne', (Real.exp_pos (3 * y)).ne']
      _ ≤ ((P_card : ℝ) / 2) / Real.exp (3 * y) := by gcongr
      _ ≤ ((P_card - B_G : ℕ) : ℝ) / Real.exp (3 * y) := by gcongr
      _ ≤ ((P_card - B_G : ℕ) : ℝ) / (t : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht_pos ht_le_exp3y
  have hbase_pos : 0 < ((P_card - B_G : ℕ) : ℝ) / (t : ℝ) :=
    lt_of_lt_of_le (by positivity) hratio_ge
  have hlog_ratio_ge :
      ((1 - 3 * (1 / 2000 : ℝ)) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y ≤
        Real.log (((P_card - B_G : ℕ) : ℝ) / (t : ℝ)) := by
    have hlog1 := Real.log_le_log (by positivity) hratio_ge
    rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog1
    have hlog_ge : (4 * Φ) / ((1 / 2000 : ℝ) * (101 / 250)) ≤ Real.log y :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hy_4)
    have h1 : 4 * Φ ≤ Real.log y * ((1 / 2000 : ℝ) * (101 / 250)) :=
      (div_le_iff₀ (by norm_num)).mp hlog_ge
    have h4a : 4 * y ≤ ((1 / 2000 : ℝ) / Φ) * (101 / 250) * y * Real.log y := by
      rw [show ((1 / 2000 : ℝ) / Φ) * (101 / 250) * y * Real.log y =
        (y * (Real.log y * ((1 / 2000 : ℝ) * (101 / 250)))) / Φ by ring]
      rw [le_div_iff₀ hΦ_pos, show 4 * y * Φ = y * (4 * Φ) by ring]
      exact mul_le_mul_of_nonneg_left h1 hy_pos.le
    have h4y_le : 4 * y ≤ ((1 / 2000 : ℝ) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y := by
      refine h4a.trans ?_
      rw [show ((1 / 2000 : ℝ) / Φ) * (101 / 250) * y * Real.log y =
          (((1 / 2000 : ℝ) / Φ) * y * Real.log y) * (101 / 250) by ring,
        show ((1 / 2000 : ℝ) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y =
          (((1 / 2000 : ℝ) / Φ) * y * Real.log y) * Real.log (3 / 2 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hlog32.le (by positivity)
    have hω_log : ((1 - 2 * (1 / 2000 : ℝ)) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y ≤
        (ω : ℝ) * Real.log (3 / 2 : ℝ) := by
      rw [show ((1 - 2 * (1 / 2000 : ℝ)) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y =
        (((1 - 2 * (1 / 2000 : ℝ)) / Φ) * y * Real.log y) * Real.log (3 / 2 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hω_lo hlog32_pos.le
    have hring : ((1 - 2 * (1 / 2000 : ℝ)) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y -
        ((1 / 2000 : ℝ) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y =
        ((1 - 3 * (1 / 2000 : ℝ)) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y := by
      field_simp [hΦ_pos.ne']; ring
    linarith only [hlog1, h4y_le, hω_log, hring]
  exact ⟨ht_up, hbase_pos, hlog_ratio_ge⟩

private lemma carmichaelCountMod_ge_at_large_X_pair {M a : ℕ} (hM : 2 ≤ M) (haM : a.Coprime M) :
    ∃ X_pair : ℝ, Real.exp (Real.exp (Real.exp 2)) ≤ X_pair ∧
      ∀ X : ℝ, X_pair ≤ X →
        X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) ≤
          (Nat.carmichaelCountMod a M X : ℝ) := by
  let B₀ : ℝ := 83 / 200
  let ε₀ : ℝ := 1 / 2000
  have hB₀_pos : 0 < B₀ := by norm_num [B₀]
  have hB₀_lt : B₀ < 5 / 12 := by norm_num [B₀]
  have hε₀_pos : 0 < ε₀ := by norm_num [ε₀]
  have hε₀_bt : 864 * ε₀ ≤ 1 - B₀ := by norm_num [B₀, ε₀]
  have hε₀_q : ε₀ < 1 / 4 := by norm_num [ε₀]
  have h1me_pos : 0 < 1 - ε₀ := by norm_num [ε₀]
  have h1m2e_pos : 0 < 1 - 2 * ε₀ := by norm_num [ε₀]
  have h1m3e_pos : 0 < 1 - 3 * ε₀ := by norm_num [ε₀]
  have h1pe_pos : 0 < 1 + ε₀ := by norm_num [ε₀]
  have h1p2e_pos : 0 < 1 + 2 * ε₀ := by norm_num [ε₀]
  obtain ⟨y₁, _, hPool⟩ :=
    exists_pomerance_primePool hM haM hB₀_pos hB₀_lt hε₀_pos hε₀_bt hε₀_q
  obtain ⟨y_pc, _, hPC⟩ := exists_primeCounting_floor_le
  set Φ : ℝ := ((auxModulus M).totient : ℝ)
  have hΦ_pos : 0 < Φ := Nat.cast_pos.mpr (totient_auxModulus_pos (by omega : 1 ≤ M))
  have hΦ_ge1 : (1 : ℝ) ≤ Φ :=
    Nat.one_le_cast.mpr (totient_auxModulus_pos (by omega : 1 ≤ M))
  set C_x : ℝ := (1 + 2 * ε₀) / (B₀ * Φ)
  set C_Z : ℝ := (1 + ε₀) * C_x
  set c_Z : ℝ := (1 - 2 * ε₀) / (B₀ * Φ)
  have hC_x_pos : 0 < C_x := by positivity
  have hC_Z_pos : 0 < C_Z := by positivity
  have hc_Z_pos : 0 < c_Z := by positivity
  set C_BG : ℝ := 2 * ((M : ℝ) ^ 2 + 8) * (5 + B₀ * C_x) ^ 2 + 1
  set C_den : ℝ := 72 * (M.totient : ℝ) * C_x
  obtain ⟨Y_req, hY_y₁, hY_pc, hY_e6, hY_224, hY_BG, hY_cZ, hY_CZ, hY_eps, hY_den, hY_5, hY_4⟩ :=
    exists_ge_eleven y₁ y_pc (Real.exp 6) (Real.exp (Real.exp 224))
      (120 * C_BG / (1 / 20 : ℝ) ^ 5) (1 / c_Z) (6 * C_Z / (1 / 20 : ℝ) ^ 3)
      (40 / ε₀) (120 * C_den / (1 : ℝ) ^ 5)
      (Real.exp ((5 * Φ) / ((1 - 2 * ε₀) * (101 / 250))))
      (Real.exp ((4 * Φ) / (ε₀ * (101 / 250))))
  refine ⟨Real.exp (Real.exp (3 * Y_req)), ?_, fun X hX ↦ ?_⟩
  · have he2 : Real.exp 2 ≤ 3 * Y_req := by
      have h1 : Real.exp 2 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
      have h2 : (0 : ℝ) < Real.exp 6 := Real.exp_pos 6
      linarith only [hY_e6, h1, h2]
    exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr he2)
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hlogX_ge : Real.exp (3 * Y_req) ≤ Real.log X :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hX)
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hllX_ge : 3 * Y_req ≤ Real.log (Real.log X) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogX_ge)
  set y : ℝ := Real.log (Real.log X) / 3
  have hy_ge : Y_req ≤ y := by dsimp [y]; linarith only [hllX_ge]
  have hy_y₁ : y₁ ≤ y := hY_y₁.trans hy_ge
  have hy_pc : y_pc ≤ y := hY_pc.trans hy_ge
  have hy_e6 : Real.exp 6 ≤ y := hY_e6.trans hy_ge
  have hy_224 : Real.exp (Real.exp 224) ≤ y := hY_224.trans hy_ge
  have hy_BG : 120 * C_BG / (1 / 20 : ℝ) ^ 5 ≤ y := hY_BG.trans hy_ge
  have hy_cZ : 1 / c_Z ≤ y := hY_cZ.trans hy_ge
  have hy_CZ : 6 * C_Z / (1 / 20 : ℝ) ^ 3 ≤ y := hY_CZ.trans hy_ge
  have hy_eps : 40 / ε₀ ≤ y := hY_eps.trans hy_ge
  have hy_den : 120 * C_den / (1 : ℝ) ^ 5 ≤ y := hY_den.trans hy_ge
  have hy_5 : Real.exp ((5 * Φ) / ((1 - 2 * ε₀) * (101 / 250))) ≤ y := hY_5.trans hy_ge
  have hy_4 : Real.exp ((4 * Φ) / (ε₀ * (101 / 250))) ≤ y := hY_4.trans hy_ge
  clear hY_y₁ hY_pc hY_e6 hY_224 hY_BG hY_cZ hY_CZ hY_eps hY_den hY_5 hY_4 hy_ge hllX_ge hlogX_ge
  have h3y_eq : 3 * y = Real.log (Real.log X) := by dsimp [y]; ring
  have hexp_3y : Real.exp (3 * y) = Real.log X := by rw [h3y_eq, Real.exp_log hlogX_pos]
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 6) hy_e6
  have hy_ge1 : (1 : ℝ) ≤ y := (Real.one_le_exp (by norm_num)).trans hy_e6
  have hlogy_ge6 : 6 ≤ Real.log y :=
    (Real.log_exp 6).symm.trans_le (Real.log_le_log (Real.exp_pos 6) hy_e6)
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le (by norm_num) hlogy_ge6
  have hlog_sq_le_y : (Real.log y) ^ 2 ≤ y := log_sq_le_self_of_exp_six_le hy_e6
  have hy_log_sq_le : y * (Real.log y) ^ 2 ≤ y ^ 2 := by nlinarith only [hy_pos, hlog_sq_le_y]
  have hy_log_le_sq : y * Real.log y ≤ y ^ 2 := by
    have hly_le_sq : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith only [hlogy_ge6]
    nlinarith only [hy_pos, hly_le_sq, hlog_sq_le_y]
  have hlllX_gt : Real.log y < Real.log (Real.log (Real.log X)) := by
    rw [← h3y_eq]
    exact Real.log_lt_log hy_pos (by linarith only [hy_pos])
  have hpc_y := hPC y hy_pc
  clear hPC hy_pc
  rcases hPool y hy_y₁ with
    ⟨_, hlogx_lo, hlogx_hi, calQ, _, hsqL, h3L, hoddL, hcopLM, _, hcop_lam, hω_lo, hω_hi,
      _, hML_xB, hcarm_le, k, calP, Z, hk_pos, hLk, hZ_gt1, hcalP_spec, hcalP_card_lo,
      hlogZ_lo, hZ_le_x⟩
  clear hPool hy_y₁
  set x := pomeranceScaleX M B₀ y
  set L := ∏ q ∈ calQ, q
  set ω := L.primeFactors.card
  have hx_pos : 0 < x := pomeranceScaleX_pos (by omega) B₀ y
  have hlogx_pos : 0 < Real.log x :=
    lt_of_lt_of_le (show 0 < c_Z * y * (Real.log y) ^ 2 by positivity) hlogx_lo
  have hlogx_sq : Real.log x ≤ C_x * y ^ 2 := calc
    Real.log x ≤ C_x * y * (Real.log y) ^ 2 := hlogx_hi
    _ = C_x * (y * (Real.log y) ^ 2) := mul_assoc _ _ _
    _ ≤ C_x * y ^ 2 := mul_le_mul_of_nonneg_left hy_log_sq_le hC_x_pos.le
  have hZ_pos : 0 < Z := zero_lt_one.trans hZ_gt1
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos hZ_gt1
  have hlogZ_ge1 : 1 ≤ Real.log Z := by
    have h1 : 1 ≤ c_Z * y := (div_le_iff₀' hc_Z_pos).mp hy_cZ
    have h2 : c_Z * y ≤ c_Z * y * (Real.log y) ^ 2 :=
      le_mul_of_one_le_right (by positivity) (by nlinarith only [hlogy_ge6])
    exact h1.trans (h2.trans hlogZ_lo)
  have hlogZ_hi : Real.log Z ≤ C_Z * y * (Real.log y) ^ 2 := by
    have h1 : Real.log Z ≤ (1 + ε₀) * Real.log x := by
      simpa [Real.log_rpow hx_pos] using Real.log_le_log hZ_pos hZ_le_x
    have h2 : (1 + ε₀) * Real.log x ≤ C_Z * y * (Real.log y) ^ 2 := calc
      (1 + ε₀) * Real.log x
        ≤ (1 + ε₀) * (C_x * y * (Real.log y) ^ 2) :=
          mul_le_mul_of_nonneg_left hlogx_hi h1pe_pos.le
      _ = C_Z * y * (Real.log y) ^ 2 := by dsimp [C_Z]; ring
    exact h1.trans h2
  have hlogZ_exp : Real.log Z ≤ Real.exp ((1 / 20 : ℝ) * y) := by
    have h1 : Real.log Z ≤ C_Z * y ^ 2 := calc
      Real.log Z ≤ C_Z * y * (Real.log y) ^ 2 := hlogZ_hi
      _ = C_Z * (y * (Real.log y) ^ 2) := mul_assoc _ _ _
      _ ≤ C_Z * y ^ 2 := mul_le_mul_of_nonneg_left hy_log_sq_le hC_Z_pos.le
    exact h1.trans (mul_sq_le_exp_mul hC_Z_pos.le (by norm_num) hy_CZ)
  set t : ℕ := ⌊Real.log X / Real.log Z⌋₊
  have ht_le_div : (t : ℝ) ≤ Real.log X / Real.log Z := Nat.floor_le (by positivity)
  have ht_le_exp3y : (t : ℝ) ≤ Real.exp (3 * y) :=
    (ht_le_div.trans (div_le_self hlogX_pos.le hlogZ_ge1)).trans_eq hexp_3y.symm
  have hdiv_ge_exp59 : Real.exp ((59 / 20 : ℝ) * y) ≤ Real.log X / Real.log Z := by
    rw [le_div_iff₀ hlogZ_pos, ← hexp_3y]
    calc Real.exp ((59 / 20 : ℝ) * y) * Real.log Z
        ≤ Real.exp ((59 / 20 : ℝ) * y) * Real.exp ((1 / 20 : ℝ) * y) :=
          mul_le_mul_of_nonneg_left hlogZ_exp (Real.exp_pos _).le
      _ = Real.exp (3 * y) := by rw [← Real.exp_add]; congr 1; ring
  have h2_eps_exp : 2 / ε₀ ≤ Real.exp ((1 / 20 : ℝ) * y) := by
    have heq : (40 : ℝ) / ε₀ = 20 * (2 / ε₀) := by ring
    have h1 : 2 / ε₀ ≤ (1 / 20 : ℝ) * y := by linarith only [hy_eps, heq]
    have hexp_lin := Real.add_one_le_exp ((1 / 20 : ℝ) * y)
    linarith only [h1, hexp_lin]
  have ht_ge_eps_div : (1 - ε₀) * (Real.log X / Real.log Z) ≤ (t : ℝ) := by
    have hfl_lt := Nat.lt_floor_add_one (Real.log X / Real.log Z)
    have hfl : Real.log X / Real.log Z - 1 ≤ (t : ℝ) := by linarith only [hfl_lt]
    have h59 : 2 / ε₀ ≤ Real.exp ((59 / 20 : ℝ) * y) :=
      h2_eps_exp.trans (Real.exp_le_exp.mpr (by linarith only [hy_pos]))
    have hmul := mul_le_mul_of_nonneg_left (h59.trans hdiv_ge_exp59) hε₀_pos.le
    have h2_le : 2 ≤ ε₀ * (Real.log X / Real.log Z) := by
      rwa [mul_div_cancel₀ _ hε₀_pos.ne'] at hmul
    have hdist : (1 - ε₀) * (Real.log X / Real.log Z) =
        Real.log X / Real.log Z - ε₀ * (Real.log X / Real.log Z) := by ring
    linarith only [hfl, h2_le, hdist]
  let _ : NeZero (k * M * L) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hk_pos (by omega)) (by omega))⟩
  let G := modUnitSubgroup k M L
  set B_G := CommGroup.bakerSchmidtBound G
  set D_G := CommGroup.davenportConstant G
  have hcarm_exp := carmichael_le_exp_of_primeCounting hy_e6 hy_224 hpc_y hcarm_le
  have hBGDG_exp : (B_G : ℝ) + (D_G : ℝ) ≤ Real.exp ((29 / 10 : ℝ) * y) :=
    bakerSchmidt_add_davenport_modUnitSubgroup_le_exp hM h3L hcopLM hLk hB₀_pos hC_x_pos
      hx_pos hy_ge1 hlogx_sq hML_xB hcarm_exp hy_BG
  have hBGDG_le_eps_t : (B_G : ℝ) + (D_G : ℝ) ≤ ε₀ * (t : ℝ) := by
    have h1 : Real.exp ((29 / 10 : ℝ) * y) * (2 / ε₀) ≤ Real.exp ((59 / 20 : ℝ) * y) := calc
      Real.exp ((29 / 10 : ℝ) * y) * (2 / ε₀)
        ≤ Real.exp ((29 / 10 : ℝ) * y) * Real.exp ((1 / 20 : ℝ) * y) :=
          mul_le_mul_of_nonneg_left h2_eps_exp (Real.exp_pos _).le
      _ = Real.exp ((59 / 20 : ℝ) * y) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((29 / 10 : ℝ) * y) ≤ (ε₀ / 2) * (Real.log X / Real.log Z) := calc
      Real.exp ((29 / 10 : ℝ) * y)
        = (ε₀ / 2) * (Real.exp ((29 / 10 : ℝ) * y) * (2 / ε₀)) := by field_simp [hε₀_pos.ne']
      _ ≤ (ε₀ / 2) * (Real.log X / Real.log Z) :=
          mul_le_mul_of_nonneg_left (h1.trans hdiv_ge_exp59) (by positivity)
    have hhalf_le : ε₀ / 2 ≤ ε₀ * (1 - ε₀) := by norm_num [ε₀]
    calc (B_G : ℝ) + (D_G : ℝ) ≤ Real.exp ((29 / 10 : ℝ) * y) := hBGDG_exp
      _ ≤ (ε₀ / 2) * (Real.log X / Real.log Z) := h2
      _ ≤ (ε₀ * (1 - ε₀)) * (Real.log X / Real.log Z) :=
          mul_le_mul_of_nonneg_right hhalf_le (by positivity)
      _ = ε₀ * ((1 - ε₀) * (Real.log X / Real.log Z)) := by ring
      _ ≤ ε₀ * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge_eps_div hε₀_pos.le
  have ht_low : B_G + D_G ≤ t := by
    have h1 : ε₀ * (t : ℝ) ≤ (t : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg t) (by norm_num [ε₀])
    have hleR : ((B_G + D_G : ℕ) : ℝ) ≤ (t : ℝ) := by
      rw [Nat.cast_add]
      exact hBGDG_le_eps_t.trans h1
    exact_mod_cast hleR
  have htsub_ge : (1 - ε₀) ^ 2 * (Real.log X / Real.log Z) ≤ ((t - B_G - D_G : ℕ) : ℝ) := by
    have hsub_eq : ((t - B_G - D_G : ℕ) : ℝ) = (t : ℝ) - ((B_G : ℝ) + (D_G : ℝ)) := by
      rw [Nat.sub_sub, Nat.cast_sub ht_low, Nat.cast_add]
    have hdist : (1 - ε₀) * (t : ℝ) = (t : ℝ) - ε₀ * (t : ℝ) := by ring
    have h1 : (1 - ε₀) * (t : ℝ) ≤ ((t - B_G - D_G : ℕ) : ℝ) := by
      linarith only [hsub_eq, hBGDG_le_eps_t, hdist]
    have h2 : (1 - ε₀) ^ 2 * (Real.log X / Real.log Z) ≤ (1 - ε₀) * (t : ℝ) := calc
      (1 - ε₀) ^ 2 * (Real.log X / Real.log Z)
        = (1 - ε₀) * ((1 - ε₀) * (Real.log X / Real.log Z)) := by ring
      _ ≤ (1 - ε₀) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge_eps_div h1me_pos.le
    exact h2.trans h1
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht_ge_eps_div
  have hBG_exp : (B_G : ℝ) ≤ Real.exp ((29 / 10 : ℝ) * y) := by
    have hDG_nn : (0 : ℝ) ≤ D_G := Nat.cast_nonneg D_G
    linarith only [hBGDG_exp, hDG_nn]
  obtain ⟨ht_up, hbase_pos, hlog_ratio_ge⟩ :=
    calP_card_and_ratio_bounds hM hΦ_pos hΦ_ge1 hC_x_pos hy_ge1 hlogy_pos hy_log_le_sq
      hlogx_pos hlogx_sq hω_lo hω_hi hcalP_card_lo hy_den hy_5 hy_4 hBG_exp ht_pos ht_le_exp3y
  have hpool_carm := carmichaelCountMod_ge_of_primePool hM h3L hoddL hsqL hcopLM hLk haM hcop_lam
    calP (fun p hp ↦ (hcalP_spec p hp).1) (fun p hp ↦ (hcalP_spec p hp).2.1)
    (fun p hp ↦ (hcalP_spec p hp).2.2.1) (fun p hp ↦ (hcalP_spec p hp).2.2.2.1)
    (fun p hp ↦ (hcalP_spec p hp).2.2.2.2.1) (fun p hp ↦ (hcalP_spec p hp).2.2.2.2.2.1)
    ht_low ht_up (fun p hp ↦ (hcalP_spec p hp).2.2.2.2.2.2)
  have hZt_le_X : Z ^ t ≤ X := by
    have hmul : (t : ℝ) * Real.log Z ≤ Real.log X := (le_div_iff₀ hlogZ_pos).mp ht_le_div
    rw [← Real.exp_log (pow_pos hZ_pos t), Real.log_pow, ← Real.exp_log hX_pos]
    exact Real.exp_le_exp.mpr hmul
  have hmono : (Nat.carmichaelCountMod a M (Z ^ t) : ℝ) ≤ (Nat.carmichaelCountMod a M X : ℝ) := by
    exact_mod_cast Nat.carmichaelCountMod_mono hZt_le_X
  have hlog32 := hundred_one_div_two_fifty_lt_log_three_halves
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := lt_trans (by norm_num) hlog32
  have hlog_prod_ge :
      Real.log X / (6 * Real.log (Real.log (Real.log X))) ≤
        ((t - B_G - D_G : ℕ) : ℝ) * Real.log (((calP.card - B_G : ℕ) : ℝ) / (t : ℝ)) := by
    have hprod1 :
        ((1 - ε₀) ^ 2 * (Real.log X / Real.log Z)) *
          (((1 - 3 * ε₀) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y) ≤
          ((t - B_G - D_G : ℕ) : ℝ) * Real.log (((calP.card - B_G : ℕ) : ℝ) / (t : ℝ)) :=
      mul_le_mul htsub_ge hlog_ratio_ge (by positivity) (Nat.cast_nonneg _)
    have hdiv_Z : (1 / (C_Z * y * (Real.log y) ^ 2)) ≤ 1 / Real.log Z :=
      one_div_le_one_div_of_le hlogZ_pos hlogZ_hi
    have hprod2 :
        (((1 - ε₀) ^ 2 * (1 - 3 * ε₀) * B₀ * Real.log (3 / 2 : ℝ)) /
          ((1 + ε₀) * (1 + 2 * ε₀))) * (Real.log X / Real.log y) ≤
          ((1 - ε₀) ^ 2 * (Real.log X / Real.log Z)) *
            (((1 - 3 * ε₀) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y) := by
      have halg :
          (((1 - ε₀) ^ 2 * (1 - 3 * ε₀) * B₀ * Real.log (3 / 2 : ℝ)) /
            ((1 + ε₀) * (1 + 2 * ε₀))) * (Real.log X / Real.log y) =
            ((1 - ε₀) ^ 2 * Real.log X *
              (((1 - 3 * ε₀) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y)) *
              (1 / (C_Z * y * (Real.log y) ^ 2)) := by
        dsimp [C_Z, C_x]
        field_simp [hΦ_pos.ne', hB₀_pos.ne', hy_pos.ne', hlogy_pos.ne',
          h1pe_pos.ne', h1p2e_pos.ne']
      have hrhs :
          ((1 - ε₀) ^ 2 * (Real.log X / Real.log Z)) *
            (((1 - 3 * ε₀) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y) =
            ((1 - ε₀) ^ 2 * Real.log X *
              (((1 - 3 * ε₀) / Φ) * Real.log (3 / 2 : ℝ) * y * Real.log y)) *
              (1 / Real.log Z) := by ring
      rw [halg, hrhs]
      exact mul_le_mul_of_nonneg_left hdiv_Z (by positivity)
    have hcoeff :
        (1 / 6 : ℝ) ≤
          ((1 - ε₀) ^ 2 * (1 - 3 * ε₀) * B₀ * Real.log (3 / 2 : ℝ)) /
            ((1 + ε₀) * (1 + 2 * ε₀)) := by
      have hnum : (1 / 6 : ℝ) <
          ((1 - ε₀) ^ 2 * (1 - 3 * ε₀) * B₀ * (101 / 250)) /
            ((1 + ε₀) * (1 + 2 * ε₀)) := by norm_num [B₀, ε₀]
      have hmono_log :
          ((1 - ε₀) ^ 2 * (1 - 3 * ε₀) * B₀ * (101 / 250)) /
            ((1 + ε₀) * (1 + 2 * ε₀)) ≤
            ((1 - ε₀) ^ 2 * (1 - 3 * ε₀) * B₀ * Real.log (3 / 2 : ℝ)) /
              ((1 + ε₀) * (1 + 2 * ε₀)) := by
        gcongr
      exact hnum.le.trans hmono_log
    have hstep0 :
        Real.log X / (6 * Real.log (Real.log (Real.log X))) ≤
          (1 / 6 : ℝ) * (Real.log X / Real.log y) := by
      rw [show Real.log X / (6 * Real.log (Real.log (Real.log X))) =
        (1 / 6 : ℝ) * (Real.log X / Real.log (Real.log (Real.log X))) by ring]
      gcongr
    exact hstep0.trans ((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans
      (hprod2.trans hprod1))
  have hrpow_le_pow :
      X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) ≤
        (((calP.card - B_G : ℕ) : ℝ) / (t : ℝ)) ^ (t - B_G - D_G) := by
    rw [Real.rpow_def_of_pos hX_pos,
      ← Real.exp_log (pow_pos hbase_pos (t - B_G - D_G)), Real.log_pow,
      show Real.log X * (1 / (6 * Real.log (Real.log (Real.log X)))) =
        Real.log X / (6 * Real.log (Real.log (Real.log X))) by ring]
    exact Real.exp_le_exp.mpr hlog_prod_ge
  exact hrpow_le_pow.trans (hpool_carm.trans hmono)

private lemma exists_carmichaelCountMod_ge_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 2)) ≤ X₀ ∧
      ∀ a : ℕ, a.Coprime M → ∀ X : ℝ, X₀ ≤ X →
        X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) ≤
          (Nat.carmichaelCountMod a M X : ℝ) := by
  classical
  let R := (Finset.range M).filter (·.Coprime M)
  have hex : ∀ r : ℕ, ∃ X_r : ℝ, Real.exp (Real.exp (Real.exp 2)) ≤ X_r ∧
      (r ∈ R → ∀ X : ℝ, X_r ≤ X →
        X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) ≤
          (Nat.carmichaelCountMod r M X : ℝ)) := fun r ↦ by
    by_cases hr : r ∈ R
    · obtain ⟨X_r, hXr_lo, hXr⟩ :=
        carmichaelCountMod_ge_at_large_X_pair hM (Finset.mem_filter.mp hr).2
      exact ⟨X_r, hXr_lo, fun _ ↦ hXr⟩
    · exact ⟨Real.exp (Real.exp (Real.exp 2)), le_rfl, fun hmem ↦ absurd hmem hr⟩
  choose X_fn hX_fn_lo hX_fn_bd using hex
  let X₀ : ℝ := R.sup' ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    Nat.coprime_one_left M⟩⟩ X_fn
  have h1_mem : 1 ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left M⟩
  refine ⟨X₀, (hX_fn_lo 1).trans (Finset.le_sup' X_fn h1_mem), fun a haM X hX ↦ ?_⟩
  let r := a % M
  have hr_cop : r.Coprime M := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec M r, Nat.mod_mod, ← Nat.gcd_rec M a, Nat.gcd_comm]
    exact haM
  have hr_mem : r ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a (by omega)), hr_cop⟩
  have hXr_le : X_fn r ≤ X := (Finset.le_sup' X_fn hr_mem).trans hX
  rw [← Nat.carmichaelCountMod_mod a M X]
  exact hX_fn_bd r hr_mem X hXr_le

/-- **Pomerance's Residue-Class Carmichael Number Theorem** (Carl Pomerance, *A note on Carmichael
numbers in residue classes*, `arXiv:2101.09906v1`, uniform-threshold form): for every positive
integer $M \ge 1$, there exists $X_0 \ge \exp(\exp(\exp 2))$ depending only on $M$ such that for
every integer $a$ coprime to $M$ and every $X \ge X_0$,
$$C_{a, M}(X) \ge X^{1 / (6 \log\log\log X)}.$$ -/
theorem exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log {M : ℕ} (hM : 1 ≤ M) :
    ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 2)) ≤ X₀ ∧
      ∀ a : ℕ, a.Coprime M → ∀ X : ℝ, X₀ ≤ X →
        X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) ≤
          (Nat.carmichaelCountMod a M X : ℝ) := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · obtain ⟨X₀, hX₀_lo, hX₀⟩ := exists_carmichaelCountMod_ge_of_two_le (M := 2) (by omega)
    refine ⟨X₀, hX₀_lo, fun a _ X hX ↦ ?_⟩
    have hsub : Nat.carmichaelInAPFinset 1 2 X ⊆ Nat.carmichaelInAPFinset a 1 X := fun n hn ↦ by
      rcases Nat.mem_carmichaelInAPFinset_iff.mp hn with ⟨hc, hle, _⟩
      exact Nat.mem_carmichaelInAPFinset_iff.mpr ⟨hc, hle, Nat.modEq_one⟩
    have hle : (Nat.carmichaelCountMod 1 2 X : ℝ) ≤ (Nat.carmichaelCountMod a 1 X : ℝ) := by
      rw [Nat.carmichaelCountMod_def, Nat.carmichaelCountMod_def]
      exact_mod_cast Finset.card_le_card hsub
    exact (hX₀ 1 (by decide) X hX).trans hle
  · exact exists_carmichaelCountMod_ge_of_two_le hM2

/-- Fixed-progression formulation of Pomerance's main theorem: for any positive modulus $M \ge 1$
and any integer $a$ coprime to $M$, $C_{a, M}(X) \ge X^{1 / (6 \log\log\log X)}$ for all
sufficiently large $X$. -/
theorem carmichaelCountMod_ge_rpow_one_div_six_log_log_log {a M : ℕ} (hM : 1 ≤ M)
    (haM : a.Coprime M) :
    ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 2)) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) ≤
          (Nat.carmichaelCountMod a M X : ℝ) := by
  obtain ⟨X₀, hX₀_lo, hX₀⟩ := exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log hM
  exact ⟨X₀, hX₀_lo, hX₀ a haM⟩

/-- Every coprime residue class $a \pmod M$ ($M \ge 1$, $\gcd(a, M) = 1$) contains infinitely many
Carmichael numbers. -/
theorem infinite_isCarmichael_and_modEq {a M : ℕ} (hM : 1 ≤ M) (haM : a.Coprime M) :
    {n : ℕ | n.IsCarmichael ∧ n ≡ a [MOD M]}.Infinite := by
  obtain ⟨X₀, hX₀_lo, hmain⟩ := carmichaelCountMod_ge_rpow_one_div_six_log_log_log hM haM
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  let K : ℝ := max (max 144 (Real.log (Real.log X₀))) ((B : ℝ) + 2)
  let X : ℝ := Real.exp (Real.exp K)
  have hK144 : 144 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK_pos : 0 < K := by linarith
  have hX₀_le_X : X₀ ≤ X := by
    have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.exp_pos _) hX₀_lo
    have hlogX₀_pos : 0 < Real.log X₀ := by
      have he1 : Real.exp (Real.exp 2) ≤ Real.log X₀ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX₀_lo
      exact lt_of_lt_of_le (Real.exp_pos _) he1
    have h1 : Real.log (Real.log X₀) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : Real.log X₀ ≤ Real.exp K :=
      (Real.exp_log hlogX₀_pos).symm.trans_le (Real.exp_le_exp.mpr h1)
    exact (Real.exp_log hX₀_pos).symm.trans_le (Real.exp_le_exp.mpr h2)
  have hmain_X := hmain X hX₀_le_X
  have hrpow_gt : (B : ℝ) + 2 ≤ X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) := by
    have hlogX : Real.log X = Real.exp K := Real.log_exp _
    have hllX : Real.log (Real.log X) = K := by rw [hlogX, Real.log_exp]
    have hlllX : Real.log (Real.log (Real.log X)) = Real.log K := by rw [hllX]
    have hlogK_pos : 0 < Real.log K := Real.log_pos (by linarith)
    have hexpK_ge : 6 * K * Real.log K ≤ Real.exp K := by
      have hp4 := Real.pow_div_factorial_le_exp K hK_pos.le 4
      rw [show (4 : ℕ).factorial = 24 by decide, Nat.cast_ofNat] at hp4
      have hlogK_le : Real.log K ≤ K := by linarith [Real.log_le_sub_one_of_pos hK_pos]
      have h1 : 6 * K * Real.log K ≤ 6 * K * K :=
        mul_le_mul_of_nonneg_left hlogK_le (by positivity)
      have h2 : 6 * K * K ≤ K ^ 4 / 24 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
        nlinarith [hK144, sq_nonneg (K - 12)]
      exact h1.trans (h2.trans hp4)
    have hK_le_div : K ≤ Real.exp K / (6 * Real.log K) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hB2_le_K : (B : ℝ) + 2 ≤ K := le_max_right _ _
    have hB2_le_expK : (B : ℝ) + 2 ≤ Real.exp K :=
      hB2_le_K.trans (by linarith [Real.add_one_le_exp K])
    have hexp_ge : Real.exp K ≤ X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) := by
      rw [hlllX, Real.rpow_def_of_pos (Real.exp_pos _), hlogX, mul_one_div]
      exact Real.exp_le_exp.mpr hK_le_div
    exact hB2_le_expK.trans hexp_ge
  have hsub : Nat.carmichaelInAPFinset a M X ⊆ Icc 1 B := fun n hn ↦ by
    rcases Nat.mem_carmichaelInAPFinset_iff.mp hn with ⟨hc, _, hmod⟩
    exact mem_Icc.mpr ⟨by have := hc.two_lt; omega, hB ⟨hc, hmod⟩⟩
  have hcard_le : (Nat.carmichaelCountMod a M X : ℝ) ≤ B := by
    rw [Nat.carmichaelCountMod_def]
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  linarith [hrpow_gt.trans hmain_X, hcard_le]

/-- Concrete intended-domain non-vacuity witness at $(a, M) = (3, 4)$: $1 \le 4$ and
$\gcd(3, 4) = 1$, $3$ is a quadratic nonresidue modulo $4$ (so quadratic-residue bounds do not
apply), yet infinitely many Carmichael numbers satisfy $n \equiv 3 \pmod 4$ and
$C_{3, 4}(X) \ge X^{1 / (6 \log\log\log X)}$ for all sufficiently large $X$. -/
theorem main_theorem_quadratic_nonresidue_witness :
    1 ≤ (4 : ℕ) ∧ (3 : ℕ).Coprime 4 ∧ ¬ IsSquare ((3 : ℕ) : ZMod 4) ∧
      {n : ℕ | n.IsCarmichael ∧ n ≡ 3 [MOD 4]}.Infinite ∧
      ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 2)) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X →
          X ^ (1 / (6 * Real.log (Real.log (Real.log X)))) ≤
            (Nat.carmichaelCountMod 3 4 X : ℝ) :=
  ⟨by omega, by decide, by rintro ⟨x, hx⟩; revert x; decide,
    infinite_isCarmichael_and_modEq (by omega) (by decide),
    carmichaelCountMod_ge_rpow_one_div_six_log_log_log (by omega) (by decide)⟩

/-! ### 4. Wright's Theorem (`Theorem W`) and Matomäki's Theorem (`Theorem M`) -/

/-- **Wright's Residue-Class Carmichael Number Theorem** (`Theorem W`, T. Wright, *Infinitely many
Carmichael numbers in arithmetic progressions*, Bull. Lond. Math. Soc. **45** (2013), 943--952;
derived directly as a corollary of Pomerance's main theorem with $K_M = 1 / 6$): for every
positive modulus $M \ge 1$, there exist positive constants $K_M > 0$ and $X_M > 0$ depending only
on $M$ such that for every integer $a$ coprime to $M$ and every $X \ge X_M$,
$$C_{a, M}(X) \ge X^{K_M / (\log\log\log X)^2}.$$ -/
theorem wright_exists_carmichaelCountMod_ge_rpow_div_log_log_log_sq {M : ℕ} (hM : 1 ≤ M) :
    ∃ K_M X_M : ℝ, 0 < K_M ∧ 0 < X_M ∧
      ∀ a : ℕ, a.Coprime M → ∀ X : ℝ, X_M ≤ X →
        X ^ (K_M / (Real.log (Real.log (Real.log X))) ^ 2) ≤
          (Nat.carmichaelCountMod a M X : ℝ) := by
  obtain ⟨X₀, hX₀_lo, hmain⟩ := exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log hM
  refine ⟨1 / 6, X₀, by norm_num, lt_of_lt_of_le (Real.exp_pos _) hX₀_lo,
    fun a haM X hX ↦ ?_⟩
  have hX_ge_eee2 : Real.exp (Real.exp (Real.exp 2)) ≤ X := hX₀_lo.trans hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (Real.exp_pos _).le).trans hX_ge_eee2
  have hlll_ge2 : 2 ≤ Real.log (Real.log (Real.log X)) := by
    have h1 : Real.exp (Real.exp 2) ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX_ge_eee2
    have h2 : Real.exp 2 ≤ Real.log (Real.log X) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) h2
  set L₃ := Real.log (Real.log (Real.log X))
  have hL₃_pos : 0 < L₃ := by linarith
  have hexp_le : (1 / 6 : ℝ) / L₃ ^ 2 ≤ 1 / (6 * L₃) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hL₃_pos) (by positivity)]
    nlinarith [hlll_ge2]
  exact (Real.rpow_le_rpow_of_exponent_le hX1 hexp_le).trans (hmain a haM X hX)

/-- **Matomäki's Quadratic-Residue Carmichael Number Theorem** (`Theorem M`, K. Matomäki,
*Carmichael numbers in arithmetic progressions*, J. Aust. Math. Soc. **94** (2013), 268--275): for
every positive modulus $M \ge 1$, there exists $X_0 \ge 561$ depending only on $M$ such that for
every integer $a$ coprime to $M$ that is a quadratic residue modulo $M$ and every $X \ge X_0$,
$$C_{a, M}(X) \ge X^{1 / 5}.$$ -/
theorem matomaki_exists_carmichaelCountMod_ge_rpow_one_fifth {M : ℕ} (hM : 1 ≤ M) :
    ∃ X₀ : ℝ, 561 ≤ X₀ ∧
      ∀ a : ℕ, a.Coprime M → IsSquare (a : ZMod M) → ∀ X : ℝ, X₀ ≤ X →
        X ^ (1 / 5 : ℝ) ≤ (Nat.carmichaelCountMod a M X : ℝ) :=
  Nat.exists_matomaki_carmichaelCountMod_ge_rpow_one_fifth hM

end Papers.arxiv_2101_09906

end
