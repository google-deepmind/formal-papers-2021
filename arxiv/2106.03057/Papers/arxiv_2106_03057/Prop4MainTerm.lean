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
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors

/-!
# Diagonal Main Term and Block Factorization for Proposition 3.4

This module formalizes the divisor-grouped diagonal main-term lower bound (`mainDiff_re_ge`),
block factorization (`sum_Icc_blockFactor_eq_prod`), and Euler-product lower bound (`sigmaZero_ge`)
for Proposition 3.4 in Peng Gao's paper *Sharp lower bounds for moments of
$\zeta'(\rho)$* (`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`, Subsection 3.7), under standard Lean
axioms.

## Main declarations

* `freeCoeff`, `posWeight`, `convLamLog`: untruncated multiplicative factorial weights, divisor
  positivity sums, and `Λ * log` convolution weights.
* `shortCoeff_eq_freeCoeff_of_dvd`, `posWeight_pos`: exact truncation agreement on divisors and
  uniform positivity of `posWeight (k - 1) N` for `k > 0`.
* `mainDiff_re_ge`: real-part lower bound on `mainRight - mainLeftConj` in terms of `sigmaZero`.
* `sum_Icc_blockFactor_eq_prod`, `blockDeg_tail_exp_le`, `sigmaZero_ge`: block-by-block Euler
  product lower bound `sigmaZero ≫_k (α_J log T)^{k^2}`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction
open RiemannZeta.DerivativeMoments
/-- Uniform positive lower bound `min 1 k ≤ E_r(k - 1)` for all `k > 0` and `r : ℕ`. -/
theorem truncExpReal_ge_min_one {k : ℝ} (hk : 0 < k) (r : ℕ) :
    min 1 k ≤ truncExpReal r (k - 1) := by
  rcases le_or_gt 1 k with hk1 | hk1
  · rw [min_eq_left hk1, truncExpReal_def]
    exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr hk1) i)
      (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.succ_pos r))).trans_eq' (by simp)
  · rw [min_eq_right hk1.le]; set x := 1 - k; have hx0 : 0 ≤ x := sub_nonneg.mpr hk1.le
    have hodd : ∀ m : ℕ, k ≤ truncExpReal (2 * m + 1) (-x) := fun m ↦ by
      induction m with
      | zero => rw [truncExpReal_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [x]
      | succ m ih =>
        rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring, truncExpReal_succ, truncExpReal_succ]
        have he : (-x) ^ (2 * m + 2) = x ^ (2 * m + 2) := by
          rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, neg_sq, ← pow_mul]
        have ho : (-x) ^ (2 * m + 3) = -x ^ (2 * m + 3) := by
          rw [show 2 * m + 3 = 2 * m + 2 + 1 by ring, pow_succ, he]; ring
        have hstep : x ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) ≤
            x ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity),
            show 2 * m + 3 = (2 * m + 2) + 1 by ring, Nat.factorial_succ (2 * m + 2),
            Nat.cast_mul, pow_succ, mul_assoc (x ^ (2 * m + 2))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by push_cast; linarith) (Nat.cast_nonneg _)) (pow_nonneg hx0 _)
        rw [add_assoc, show 2 * m + 1 + 1 = 2 * m + 2 by ring, he,
          show 2 * m + 2 + 1 = 2 * m + 3 by ring, ho, neg_div]; linarith
    rw [show k - 1 = -x by dsimp only [x]; ring]
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have ho : (-x) ^ (m + m + 1) = -x ^ (m + m + 1) := by
        rw [pow_succ, show m + m = 2 * m by ring, pow_mul, neg_sq, ← pow_mul]; ring
      exact (hodd m).trans (by
        rw [show 2 * m + 1 = m + m + 1 by ring, truncExpReal_succ, ho, neg_div]
        linarith [show 0 ≤ x ^ (m + m + 1) / ((m + m + 1).factorial : ℝ) by positivity])
    · exact hodd m

/-- Untruncated multiplicative factorial weight `α^{Ω(n)} / g(n)` for `n ≥ 1`. -/
noncomputable def freeCoeff (α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else α ^ ArithmeticFunction.cardFactors n / multFuncG n
/-- Definitional unfolding of `freeCoeff`. -/
theorem freeCoeff_def (α : ℝ) (n : ℕ) :
    freeCoeff α n = if n = 0 then 0 else α ^ ArithmeticFunction.cardFactors n / multFuncG n := by
  rfl
/-- At `n = 0`, `freeCoeff α 0 = 0`. -/
theorem freeCoeff_zero (α : ℝ) : freeCoeff α 0 = 0 := by simp [freeCoeff]
/-- At `n = 1`, `freeCoeff α 1 = 1`. -/
theorem freeCoeff_one (α : ℝ) : freeCoeff α 1 = 1 := by simp [freeCoeff]
/-- On prime powers, `freeCoeff α (p ^ e) = α ^ e / e!`. -/
theorem freeCoeff_prime_pow (α : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    freeCoeff α (p ^ e) = α ^ e / (e.factorial : ℝ) := by
  simp [freeCoeff, hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime_pow hp,
    multFuncG_prime_pow hp e]
/-- Multiplicativity of `freeCoeff α` on coprime integers. -/
theorem freeCoeff_mul_of_coprime (α : ℝ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    freeCoeff α (a * b) = freeCoeff α a * freeCoeff α b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp [freeCoeff_zero]
  rcases eq_or_ne b 0 with rfl | hb; · simp [freeCoeff_zero]
  simp only [freeCoeff, mul_ne_zero ha hb, ha, hb, ↓reduceIte,
    ArithmeticFunction.cardFactors_mul ha hb, multFuncG_mul hcop, pow_add, div_mul_div_comm]
/-- Finite-product multiplicativity of `freeCoeff α` on pairwise coprime integers. -/
theorem freeCoeff_prod_of_pairwiseCoprime {ι : Type*} (α : ℝ) (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j))) :
    freeCoeff α (∏ i ∈ s, f i) = ∏ i ∈ s, freeCoeff α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [freeCoeff_one]
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, freeCoeff_mul_of_coprime α
      (Nat.Coprime.prod_right fun j hj ↦ hcop (Finset.mem_insert_self i t)
        (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))),
      ih (hcop.mono (Finset.subset_insert i t))]
/-- Prime factorization exponent of `blockFactor j T n`. -/
theorem blockFactor_factorization (j : ℕ) (T : ℝ) (n q : ℕ) :
    (blockFactor j T n).factorization q = if q ∈ primeBlock j T then n.factorization q else 0 := by
  rw [blockFactor_def, Nat.factorization_prod_apply fun p hp ↦ pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero, Finset.sum_congr rfl
    fun p hp ↦ by rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization_pow,
      Finsupp.single_apply], Finset.sum_ite_eq']
  by_cases h1 : q ∈ n.primeFactors.filter (· ∈ primeBlock j T) <;> by_cases h2 : q ∈ primeBlock j T
  · simp [h1, h2]
  · exact absurd (Finset.mem_filter.mp h1).2 h2
  · have hq0 : n.factorization q = 0 := Finsupp.notMem_support_iff.mp
      (by rw [Nat.support_factorization]; exact fun h ↦ h1 (Finset.mem_filter.mpr ⟨h, h2⟩))
    simp [h1, h2, hq0]
  · simp [h1, h2]
/-- Divisibility preservation under `blockFactor j T`. -/
theorem blockFactor_dvd_of_dvd {j : ℕ} {T : ℝ} {m N : ℕ} (hmN : m ∣ N) (hN : N ≠ 0) :
    blockFactor j T m ∣ blockFactor j T N := by
  rw [← Nat.factorization_le_iff_dvd (blockFactor_pos j T m).ne' (blockFactor_pos j T N).ne']
  intro q; rw [blockFactor_factorization, blockFactor_factorization]; split_ifs
  · exact (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN hmN) hN).mpr hmN q
  · exact le_rfl
/-- Reconstruction of a `P_J`-smooth integer from its block factors. -/
theorem prod_blockFactor_eq_self' (J : ℕ) {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ≠ 0)
    (hsupp : ∀ p ∈ n.primeFactors, p ∈ (Finset.Icc 1 J).biUnion (primeBlock · T)) :
    ∏ j ∈ Finset.Icc 1 J, blockFactor j T n = n := by
  refine Nat.factorization_inj (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    (blockFactor_pos j T n).ne') hn ?_
  ext q; rw [Nat.factorization_prod_apply fun j _ ↦ (blockFactor_pos j T n).ne']
  simp_rw [blockFactor_factorization]
  by_cases hq : q ∈ n.primeFactors
  · obtain ⟨j₀, hj₀, hqb⟩ := Finset.mem_biUnion.mp (hsupp q hq)
    rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ ite_eq_right_iff.mpr fun hjb ↦ False.elim <| by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj).1 hlt hT) hjb hqb
      · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj₀).1 hlt hT)
          hqb hjb) (fun h ↦ absurd hj₀ h), ite_eq_left_iff.mpr (absurd hqb)]
  · simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
/-- Pairwise coprimality of block factors across distinct blocks `j ∈ [1, J]`. -/
theorem blockFactor_pairwiseCoprime (J : ℕ) {T : ℝ} (hT : 1 < T) (n : ℕ) :
    (Finset.Icc 1 J : Set ℕ).Pairwise (fun j₁ j₂ ↦
      Nat.Coprime (blockFactor j₁ T n) (blockFactor j₂ T n)) := fun j₁ hj₁ j₂ hj₂ hne ↦ by
  refine Nat.coprime_of_dvd fun p hp h1 h2 ↦ ?_
  have hf1 := (hp.factorization_pos_of_dvd (blockFactor_pos j₁ T n).ne' h1).ne'
  have hf2 := (hp.factorization_pos_of_dvd (blockFactor_pos j₂ T n).ne' h2).ne'
  rw [blockFactor_factorization] at hf1 hf2
  split_ifs at hf1 with hp1 <;> [skip; exact hf1 rfl]
  split_ifs at hf2 with hp2 <;> [skip; exact hf2 rfl]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj₁).1 hlt hT) hp1 hp2
  · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj₂).1 hlt hT) hp2 hp1
/-- Agreement of `shortCoeff` with `freeCoeff` on divisors of a supported integer. -/
theorem shortCoeff_eq_freeCoeff_of_dvd {M : ℕ} {k T β α : ℝ} (hT : 1 < T) {m N : ℕ}
    (hN : shortCoeff M k T β N ≠ 0) (hmN : m ∣ N) :
    shortCoeff M k T α m = freeCoeff α m := by
  rw [shortCoeff_def] at hN; split_ifs at hN with hcond <;> [skip; exact absurd rfl hN]
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hcond.1 hmN
  have hmsupp : ∀ p ∈ m.primeFactors, p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T) :=
    fun p hp ↦ hcond.2 p (Nat.primeFactors_mono hmN hcond.1 hp)
  rw [shortCoeff_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hm0, hmsupp⟩ hc]
  have hterm : ∀ j ∈ Finset.Icc 1 (kirilaJ M T),
      blockCoeff k j T α (blockFactor j T m) = freeCoeff α (blockFactor j T m) := fun j hj ↦ by
    have hbjN : blockIndicator k j T (blockFactor j T N) ≠ 0 := fun hz ↦
      hN (Finset.prod_eq_zero hj (by simp [blockCoeff_def, hz]))
    rw [blockIndicator_def] at hbjN; split_ifs at hbjN with hbN <;> [skip; exact absurd rfl hbjN]
    have hsub : ∀ p ∈ (blockFactor j T m).primeFactors, p ∈ primeBlock j T := fun p hp ↦ by
      have hf := Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp)
      rw [blockFactor_factorization] at hf; by_contra hnot; simp [hnot] at hf
    have hOm : ArithmeticFunction.cardFactors (blockFactor j T m) ≤ blockDeg k j T := by
      obtain ⟨c, hc⟩ := blockFactor_dvd_of_dvd hmN hcond.1
      have := hbN.2.2; rw [hc, ArithmeticFunction.cardFactors_mul
        (blockFactor_pos j T m).ne' (right_ne_zero_of_mul (hc ▸ hbN.1))] at this; omega
    have hind : blockIndicator k j T (blockFactor j T m) = 1 := by
      rw [blockIndicator_def]; exact ite_eq_left_iff.mpr fun hc ↦
        absurd ⟨(blockFactor_pos j T m).ne', hsub, hOm⟩ hc
    rw [blockCoeff_def, hind, mul_one, freeCoeff,
      ite_eq_right_iff.mpr fun h ↦ absurd h (blockFactor_pos j T m).ne']
  rw [Finset.prod_congr rfl hterm, ← freeCoeff_prod_of_pairwiseCoprime α _ _
    (blockFactor_pairwiseCoprime (kirilaJ M T) hT m), prod_blockFactor_eq_self' _ hT hm0 hmsupp]
/-- Divisor-sum factorization on coprime products. -/
theorem sum_divisors_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) (F : ℕ → ℝ) :
    ∑ d ∈ (m * n).divisors, F d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, F (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image (fun _ hx _ hy h ↦ hmn.mul_injOn_divisors hx hy h), Finset.sum_product]
/-- Divisor sum `∑_{m ∣ N} freeCoeff α m`, which equals `∏_{p^n ∥ N} E_n(α)`. -/
noncomputable def posWeight (α : ℝ) (N : ℕ) : ℝ := ∑ m ∈ N.divisors, freeCoeff α m
/-- Definitional unfolding of `posWeight`. -/
theorem posWeight_def (α : ℝ) (N : ℕ) :
    posWeight α N = ∑ m ∈ N.divisors, freeCoeff α m := by rfl
/-- Multiplicativity of `posWeight α` on coprime integers. -/
theorem posWeight_mul_of_coprime (α : ℝ) {a b : ℕ} (hcop : a.Coprime b) :
    posWeight α (a * b) = posWeight α a * posWeight α b := by
  rw [posWeight, sum_divisors_mul_of_coprime hcop, posWeight, posWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy ↦ freeCoeff_mul_of_coprime α
    ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hy))
/-- Euler-product evaluation of `posWeight α` on products of prime powers. -/
theorem posWeight_prod_prime_pow (α : ℝ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) : posWeight α (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, truncExpReal (e p) α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [posWeight, freeCoeff_one]
  | @insert p s hp ih =>
    have hp_p := hS p (Finset.mem_insert_self p s)
    have hpc : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) :=
      (Nat.Coprime.prod_right fun q hq ↦ (hp_p.coprime_iff_not_dvd.mpr fun hd ↦ hp <|
        ((Nat.dvd_prime (hS q (Finset.mem_insert_of_mem hq))).mp hd).resolve_left
          hp_p.ne_one ▸ hq).pow_right _).pow_left _
    rw [Finset.prod_insert hp, Finset.prod_insert hp, posWeight_mul_of_coprime α hpc, posWeight,
      Nat.sum_divisors_prime_pow hp_p, truncExpReal_def, Finset.sum_congr rfl
        (fun f _ ↦ freeCoeff_prime_pow α hp_p f), ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)]
private lemma prod_primeFactors_pow_factorization' {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
/-- Strict positivity `0 < posWeight (k - 1) N` for all `k > 0` and `N ≠ 0`. -/
theorem posWeight_pos {k : ℝ} (hk : 0 < k) {N : ℕ} (hN : N ≠ 0) :
    0 < posWeight (k - 1) N := by
  rw [← prod_primeFactors_pow_factorization' hN,
    posWeight_prod_prime_pow (k - 1) (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)]
  exact Finset.prod_pos fun _ _ ↦
    lt_of_lt_of_le (lt_min zero_lt_one hk) (truncExpReal_ge_min_one hk _)
private lemma sum_Icc_div_eq_sum_divisors (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / m), f m r) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ d.divisors, f m (d / m) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1 * x.2, x.1⟩) (fun ⟨m, r⟩ hx ↦ ?_)
    (fun ⟨m₁, _⟩ hx₁ ⟨m₂, _⟩ _ h ↦ ?_)
    (fun ⟨d, m⟩ hd ↦ ?_) (fun ⟨m, _⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hx; rw [Nat.mul_div_cancel_left _ hx.1.1])
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hx.1.1 hx.2.1,
      (Nat.mul_le_mul_left m hx.2.2).trans (Nat.mul_div_le N m)⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right m r, (Nat.mul_pos hx.1.1 hx.2.1).ne'⟩⟩
  · have hm1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx₁).1).1
    have hfst := congrArg Sigma.fst h; have hsnd := congrArg Sigma.snd h
    dsimp at hfst hsnd; subst hsnd; exact Sigma.ext rfl (heq_of_eq (Nat.mul_left_cancel hm1 hfst))
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hd
    have hm_pos := Nat.pos_of_dvd_of_pos hd.2.1 hd.1.1
    exact ⟨⟨m, d / m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos,
      (Nat.le_of_dvd hd.1.1 hd.2.1).trans hd.1.2⟩, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hd.1.1 hd.2.1) hm_pos, Nat.div_le_div_right hd.1.2⟩⟩,
      Sigma.ext (Nat.mul_div_cancel' hd.2.1) (heq_of_eq rfl)⟩
private lemma sum_divisors_abs_freeCoeff_prod_prime_pow {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) (α : ℝ) :
    ∑ a ∈ (∏ p ∈ S, p ^ e p).divisors, |freeCoeff α a| ≤ ∏ _ ∈ S, Real.exp |α| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [freeCoeff_one]
  | @insert p s hp ih =>
    have hp_p := hS p (Finset.mem_insert_self p s)
    have hpc : Nat.Coprime p (∏ q ∈ s, q ^ e q) := Nat.Coprime.prod_right fun q hq ↦
      (hp_p.coprime_iff_not_dvd.mpr fun hd ↦ hp <| ((Nat.dvd_prime
        (hS q (Finset.mem_insert_of_mem hq))).mp hd).resolve_left hp_p.ne_one ▸ hq).pow_right _
    rw [Finset.prod_insert hp, sum_divisors_mul_of_coprime (hpc.pow_left _),
      Nat.sum_divisors_prime_pow hp_p, Finset.prod_insert hp]
    have hfac : (∑ f ∈ Finset.range (e p + 1), ∑ b ∈ (∏ q ∈ s, q ^ e q).divisors,
        |freeCoeff α (p ^ f * b)|) = (∑ f ∈ Finset.range (e p + 1), |α| ^ f / (f.factorial : ℝ)) *
          ∑ b ∈ (∏ q ∈ s, q ^ e q).divisors, |freeCoeff α b| := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [freeCoeff_mul_of_coprime α
          ((hpc.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)).pow_left
          f), abs_mul, freeCoeff_prime_pow α hp_p f, abs_div, abs_pow, Nat.abs_cast]
    rw [hfac]; exact mul_le_mul (Real.sum_le_exp_of_nonneg (abs_nonneg _) _)
      (ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Real.exp_pos _).le
private lemma abs_sum_divisors_freeCoeff_two_prime_le {k : ℝ} (hk : 0 < k) {N : ℕ}
    (hN : N ≠ 0) {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ N.primeFactors) (hq₂ : q₂ ∈ N.primeFactors)
    (w : ℕ → ℕ → ℝ) {B : ℝ}
    (hw : ∀ a ≤ N.factorization q₁, ∀ b ≤ N.factorization q₂, |w a b| ≤ B) :
    |∑ m ∈ N.divisors, freeCoeff (k - 1) m * w (m.factorization q₁) (m.factorization q₂)| ≤
      (Real.exp |k - 1| / min 1 k) ^ 2 * B * posWeight (k - 1) N := by
  classical
  have hmin_pos : 0 < min 1 k := lt_min zero_lt_one hk
  set Ck := Real.exp |k - 1| / min 1 k; set S : Finset ℕ := {q₁, q₂}
  have hB0 : 0 ≤ B := (abs_nonneg (w 0 0)).trans (hw 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  have hS : S ⊆ N.primeFactors := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hq; exacts [hq₁, (Finset.mem_singleton.mp hq) ▸ hq₂]
  have hS_p : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hS hp)
  set M_S := ∏ p ∈ S, p ^ N.factorization p
  set N' := ∏ p ∈ N.primeFactors \ S, p ^ N.factorization p
  have hM0 : M_S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hS_p p hp).ne_zero
  have hN'0 : N' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).ne_zero
  have hMN : M_S * N' = N := (mul_comm M_S N').trans ((Finset.prod_sdiff hS).trans
    (prod_primeFactors_pow_factorization' hN))
  have hcop : Nat.Coprime M_S N' := Nat.Coprime.prod_left fun p hp ↦
    Nat.Coprime.prod_right fun q hq ↦ ((hS_p p hp).coprime_iff_not_dvd.mpr fun hd ↦
      (Finset.mem_sdiff.mp hq).2 <| ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors
        (Finset.mem_sdiff.mp hq).1)).mp hd |>.resolve_left (hS_p p hp).ne_one) ▸ hp).pow _ _
  have hfac_eq : ∀ a ∈ M_S.divisors, ∀ b ∈ N'.divisors, ∀ q ∈ S,
      (a * b).factorization q = a.factorization q := fun a ha b hb q hq ↦ by
    have ha0 := ne_zero_of_dvd_ne_zero hM0 (Nat.dvd_of_mem_divisors ha)
    have hb0 := ne_zero_of_dvd_ne_zero hN'0 (Nat.dvd_of_mem_divisors hb)
    have hq_dvd_M : q ∣ M_S := dvd_trans (dvd_pow_self q ((hS_p q hq).factorization_pos_of_dvd hN
      (Nat.dvd_of_mem_primeFactors (hS hq))).ne') (Finset.dvd_prod_of_mem _ hq)
    have hbq : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hqd ↦
      (hS_p q hq).ne_one ((Nat.coprime_self _).mp (hcop.symm.coprime_dvd_left
        (hqd.trans (Nat.dvd_of_mem_divisors hb)) |>.coprime_dvd_right hq_dvd_M))
    rw [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hbq, add_zero]
  have hsum_split : (∑ m ∈ N.divisors,
      freeCoeff (k - 1) m * w (m.factorization q₁) (m.factorization q₂)) =
      (∑ a ∈ M_S.divisors, freeCoeff (k - 1) a * w (a.factorization q₁) (a.factorization q₂)) *
        posWeight (k - 1) N' := by
    rw [← hMN, sum_divisors_mul_of_coprime hcop, posWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [freeCoeff_mul_of_coprime (k - 1)
      ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hb)), hfac_eq a ha b hb q₁ (Finset.mem_insert_self _ _),
      hfac_eq a ha b hb q₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]; ring
  have hpos_split : posWeight (k - 1) N =
      (∏ p ∈ S, truncExpReal (N.factorization p) (k - 1)) * posWeight (k - 1) N' := by
    conv_lhs => rw [← hMN]
    rw [posWeight_mul_of_coprime (k - 1) hcop, posWeight_prod_prime_pow (k - 1) hS_p]
  have hM_bd : |∑ a ∈ M_S.divisors, freeCoeff (k - 1) a * w (a.factorization q₁)
      (a.factorization q₂)| ≤ B * ∏ p ∈ S, Real.exp |k - 1| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a ha ↦ ?_).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left
        (sum_divisors_abs_freeCoeff_prod_prime_pow hS_p (N.factorization ·) (k - 1)) hB0)))
    have ha0 := ne_zero_of_dvd_ne_zero hM0 (Nat.dvd_of_mem_divisors ha)
    have hdM : a ∣ N := Nat.dvd_trans (Nat.dvd_of_mem_divisors ha) ⟨N', hMN.symm⟩
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
      (hw _ ((Nat.factorization_le_iff_dvd ha0 hN).mpr hdM q₁)
        _ ((Nat.factorization_le_iff_dvd ha0 hN).mpr hdM q₂)) (abs_nonneg _)
  have hN'_pos := posWeight_pos hk hN'0
  have hexp_le : ∏ p ∈ S, Real.exp |k - 1| ≤
      Ck ^ S.card * ∏ p ∈ S, truncExpReal (N.factorization p) (k - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun _ _ ↦ ?_
    rw [show Real.exp |k - 1| = Ck * min 1 k from by dsimp only [Ck]; field_simp [hmin_pos.ne'] ]
    exact mul_le_mul_of_nonneg_left (truncExpReal_ge_min_one hk _) (by positivity)
  have hCk1 : 1 ≤ Ck := (one_le_div hmin_pos).mpr
    ((min_le_left 1 k).trans (Real.one_le_exp (abs_nonneg _)))
  have hS_card : S.card ≤ 2 := Finset.card_le_two
  rw [hsum_split, abs_mul, abs_of_pos hN'_pos]
  calc _ ≤ (B * ∏ p ∈ S, Real.exp |k - 1|) * posWeight (k - 1) N' :=
        mul_le_mul_of_nonneg_right hM_bd hN'_pos.le
    _ ≤ B * (Ck ^ S.card * ∏ p ∈ S, truncExpReal (N.factorization p) (k - 1)) *
          posWeight (k - 1) N' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hB0) hN'_pos.le
    _ = Ck ^ S.card * B * posWeight (k - 1) N := by rw [hpos_split]; ring
    _ ≤ Ck ^ 2 * B * posWeight (k - 1) N := by gcongr; exact (posWeight_pos hk hN).le
private lemma log_eq_sum_primeFactors {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hsub : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ q ∈ S, (n.factorization q : ℝ) * Real.log (q : ℝ) := by
  have hnot : ∀ q ∈ S, q ∉ n.primeFactors → q ^ n.factorization q = 1 := fun q _ hqn ↦ by
    simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
  have hprod : n = ∏ q ∈ S, q ^ n.factorization q :=
    (prod_primeFactors_pow_factorization' hn).symm.trans (Finset.prod_subset hsub hnot)
  have hcast_ne : ∀ q ∈ S, ((q ^ n.factorization q : ℕ) : ℝ) ≠ 0 := fun q hq ↦ by
    by_cases hqn : q ∈ n.primeFactors
    · exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hqn).ne_zero)
    · simp [hnot q hq hqn]
  nth_rw 1 [hprod]; rw [Nat.cast_prod, Real.log_prod hcast_ne]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Nat.cast_pow, Real.log_pow]
private lemma log_div_eq_sum {N m : ℕ} (hN : N ≠ 0) (hm : m ∈ N.divisors) :
    Real.log ((N / m : ℕ) : ℝ) =
      ∑ q ∈ N.primeFactors, ((N.factorization q - m.factorization q : ℕ) : ℝ) * Real.log q := by
  have hdvd : m ∣ N := Nat.dvd_of_mem_divisors hm
  rw [log_eq_sum_primeFactors ((Nat.div_ne_zero_iff_of_dvd hdvd).mpr
    ⟨hN, ne_zero_of_dvd_ne_zero hN hdvd⟩) (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hN)]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Nat.factorization_div hdvd, Finsupp.coe_tsub, Pi.sub_apply]
private lemma abs_sum_divisors_freeCoeff_log_le {k : ℝ} (hk : 0 < k) {N : ℕ} (hN : N ≠ 0) :
    |∑ m ∈ N.divisors, freeCoeff (k - 1) m * Real.log ((N / m : ℕ) : ℝ)| ≤
      (Real.exp |k - 1| / min 1 k) ^ 2 * Real.log (N : ℝ) * posWeight (k - 1) N := by
  have hcongr : (∑ m ∈ N.divisors, freeCoeff (k - 1) m * Real.log ((N / m : ℕ) : ℝ)) =
      ∑ q ∈ N.primeFactors, Real.log (q : ℝ) * ∑ m ∈ N.divisors,
        freeCoeff (k - 1) m * ((N.factorization q - m.factorization q : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [log_div_eq_sum hN hm, Finset.mul_sum],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  set C := (Real.exp |k - 1| / min 1 k) ^ 2 * posWeight (k - 1) N
  rw [hcongr, log_eq_sum_primeFactors hN subset_rfl]
  have hrhs : ∑ q ∈ N.primeFactors, Real.log (q : ℝ) * (C * (N.factorization q : ℝ)) =
      C * ∑ q ∈ N.primeFactors, (N.factorization q : ℝ) * Real.log (q : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q hq ↦ ?_).trans_eq
    (hrhs.trans (by dsimp only [C]; ring)))
  have hq0 := Real.log_natCast_nonneg q; rw [abs_mul, abs_of_nonneg hq0]
  exact (mul_le_mul_of_nonneg_left (abs_sum_divisors_freeCoeff_two_prime_le hk hN hq hq
    (fun a _ ↦ ((N.factorization q - a : ℕ) : ℝ)) (B := (N.factorization q : ℝ))
    fun a _ _ _ ↦ by rw [Nat.abs_cast]; exact_mod_cast Nat.sub_le _ _) hq0).trans_eq
    (by dsimp only [C]; ring)
private lemma abs_sum_two_prime_log_freeCoeff_le {k : ℝ} (hk : 0 < k) {N : ℕ} (hN : N ≠ 0)
    (w : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ q₁ ∈ N.primeFactors, ∀ q₂ ∈ N.primeFactors, ∀ a ≤ N.factorization q₁,
      ∀ b ≤ N.factorization q₂, |w q₁ q₂ a b| ≤ (N.factorization q₁ : ℝ) * N.factorization q₂) :
    |∑ q₁ ∈ N.primeFactors, ∑ q₂ ∈ N.primeFactors, (Real.log (q₁ : ℝ) * Real.log q₂) *
        ∑ m ∈ N.divisors, freeCoeff (k - 1) m * w q₁ q₂ (m.factorization q₁) (m.factorization q₂)| ≤
      (Real.exp |k - 1| / min 1 k) ^ 2 * (Real.log (N : ℝ)) ^ 2 * posWeight (k - 1) N := by
  set C := (Real.exp |k - 1| / min 1 k) ^ 2 * posWeight (k - 1) N
  rw [log_eq_sum_primeFactors hN subset_rfl]
  have hrhs : ∑ q₁ ∈ N.primeFactors, ∑ q₂ ∈ N.primeFactors,
      (Real.log (q₁ : ℝ) * Real.log q₂) * (C * ((N.factorization q₁ : ℝ) * N.factorization q₂)) =
      C * (∑ q ∈ N.primeFactors, (N.factorization q : ℝ) * Real.log (q : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
    Finset.abs_sum_le_sum_abs _ _)).trans ((Finset.sum_le_sum fun q₁ hq₁ ↦
      Finset.sum_le_sum fun q₂ hq₂ ↦ ?_).trans_eq (hrhs.trans (by dsimp only [C]; ring)))
  have hqq := mul_nonneg (Real.log_natCast_nonneg q₁) (Real.log_natCast_nonneg q₂)
  rw [abs_mul, abs_of_nonneg hqq]
  exact (mul_le_mul_of_nonneg_left (abs_sum_divisors_freeCoeff_two_prime_le hk hN hq₁ hq₂
    (w q₁ q₂) (hw q₁ hq₁ q₂ hq₂)) hqq).trans_eq (by dsimp only [C]; ring)
private lemma abs_sum_divisors_freeCoeff_log_sq_le {k : ℝ} (hk : 0 < k) {N : ℕ} (hN : N ≠ 0) :
    |∑ m ∈ N.divisors, freeCoeff (k - 1) m * (Real.log ((N / m : ℕ) : ℝ)) ^ 2| ≤
      (Real.exp |k - 1| / min 1 k) ^ 2 * (Real.log (N : ℝ)) ^ 2 * posWeight (k - 1) N := by
  have hcongr : (∑ m ∈ N.divisors, freeCoeff (k - 1) m * (Real.log ((N / m : ℕ) : ℝ)) ^ 2) =
      ∑ q₁ ∈ N.primeFactors, ∑ q₂ ∈ N.primeFactors, (Real.log (q₁ : ℝ) * Real.log q₂) *
        ∑ m ∈ N.divisors, freeCoeff (k - 1) m *
          (((N.factorization q₁ - m.factorization q₁ : ℕ) : ℝ) *
          ((N.factorization q₂ - m.factorization q₂ : ℕ) : ℝ)) := by
    have hsq : ∀ m ∈ N.divisors, freeCoeff (k - 1) m * (Real.log ((N / m : ℕ) : ℝ)) ^ 2 =
        ∑ q₁ ∈ N.primeFactors, ∑ q₂ ∈ N.primeFactors, (Real.log (q₁ : ℝ) * Real.log q₂) *
          (freeCoeff (k - 1) m * (((N.factorization q₁ - m.factorization q₁ : ℕ) : ℝ) *
            ((N.factorization q₂ - m.factorization q₂ : ℕ) : ℝ))) := fun m hm ↦ by
      rw [log_div_eq_sum hN hm, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  rw [hcongr]; exact abs_sum_two_prime_log_freeCoeff_le hk hN
    (fun q₁ q₂ a b ↦ ((N.factorization q₁ - a : ℕ) : ℝ) * ((N.factorization q₂ - b : ℕ) : ℝ))
    fun q₁ _ q₂ _ a _ b _ ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (by exact_mod_cast Nat.sub_le _ _) (by exact_mod_cast Nat.sub_le _ _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Dirichlet convolution `(Λ * log)(r) = ∑_{d ∣ r} Λ(d) log(r / d)`. -/
noncomputable def convLamLog (r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors, Λ d * Real.log ((r / d : ℕ) : ℝ)
/-- Definitional unfolding of `convLamLog`. -/
theorem convLamLog_def (r : ℕ) :
    convLamLog r = ∑ d ∈ r.divisors, Λ d * Real.log ((r / d : ℕ) : ℝ) := by rfl
private lemma convLamLog_eq_sum {N m : ℕ} (hN : N ≠ 0) (hm : m ∈ N.divisors) :
    convLamLog (N / m) = ∑ q₁ ∈ N.primeFactors, ∑ q₂ ∈ N.primeFactors,
      (Real.log (q₁ : ℝ) * Real.log q₂) *
        ∑ a ∈ Finset.Icc 1 (N.factorization q₁ - m.factorization q₁),
          (((N.factorization q₂ - m.factorization q₂) - (if q₂ = q₁ then a else 0) : ℕ) : ℝ) := by
  set r := N / m; have hm_dvd : m ∣ N := Nat.dvd_of_mem_divisors hm
  have hr0 : r ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hm_dvd).mpr ⟨hN, ne_zero_of_dvd_ne_zero hN hm_dvd⟩
  have hpp : convLamLog r =
      ∑ d ∈ r.divisors.filter IsPrimePow, Λ d * Real.log ((r / d : ℕ) : ℝ) := by
    rw [convLamLog, Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, zero_mul]
  have hbij : (∑ d ∈ r.divisors.filter IsPrimePow, Λ d * Real.log ((r / d : ℕ) : ℝ)) =
      ∑ q₁ ∈ N.primeFactors, ∑ a ∈ Finset.Icc 1 (r.factorization q₁),
        Real.log (q₁ : ℝ) * Real.log ((r / q₁ ^ a : ℕ) : ℝ) := by
    rw [Finset.sum_sigma']; refine (Finset.sum_bij (fun x _ ↦ x.1 ^ x.2) ?_ ?_ ?_ ?_).symm
    · rintro ⟨q₁, a⟩ hx; obtain ⟨hq₁, ha⟩ := Finset.mem_sigma.mp hx
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.pow_dvd_pow q₁ (Finset.mem_Icc.mp ha).2).trans (Nat.ordProj_dvd r q₁), hr0⟩,
        (Nat.prime_of_mem_primeFactors hq₁).isPrimePow.pow
          (by have := (Finset.mem_Icc.mp ha).1; omega)⟩
    · rintro ⟨q₁, a₁⟩ hx₁ ⟨q₂, a₂⟩ hx₂ h
      obtain ⟨hq₁, ha₁⟩ := Finset.mem_sigma.mp hx₁; obtain ⟨hq₂, ha₂⟩ := Finset.mem_sigma.mp hx₂
      have hp₁ := Nat.prime_of_mem_primeFactors hq₁; have hp₂ := Nat.prime_of_mem_primeFactors hq₂
      have hmin := congrArg Nat.minFac h
      rw [hp₁.pow_minFac (by have := (Finset.mem_Icc.mp ha₁).1; omega),
        hp₂.pow_minFac (by have := (Finset.mem_Icc.mp ha₂).1; omega)] at hmin
      subst hmin; exact Sigma.ext rfl (heq_of_eq (Nat.pow_right_injective hp₁.two_le h))
    · intro d hd; obtain ⟨hd_div, hpp⟩ := Finset.mem_filter.mp hd
      obtain ⟨q₁, a, hq₁p, ha, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      have hdvd : q₁ ^ a ∣ r := Nat.dvd_of_mem_divisors hd_div
      exact ⟨⟨q₁, a⟩, Finset.mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hq₁p, (dvd_trans (dvd_pow_self q₁ ha.ne') hdvd).trans (Nat.div_dvd_of_dvd hm_dvd), hN⟩,
        Finset.mem_Icc.mpr ⟨ha, (hq₁p.pow_dvd_iff_le_factorization hr0).mp hdvd⟩⟩, rfl⟩
    · rintro ⟨q₁, a⟩ hx; obtain ⟨hq₁, ha⟩ := Finset.mem_sigma.mp hx
      have ha1 := (Finset.mem_Icc.mp ha).1
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primeFactors hq₁)]
  rw [hpp, hbij]; refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
  have hq₁p := Nat.prime_of_mem_primeFactors hq₁
  have hr_fac : ∀ q : ℕ, r.factorization q = N.factorization q - m.factorization q := fun q ↦ by
    rw [Nat.factorization_div hm_dvd, Finsupp.coe_tsub, Pi.sub_apply]
  have hcongr : (∑ a ∈ Finset.Icc 1 (r.factorization q₁),
      Real.log (q₁ : ℝ) * Real.log ((r / q₁ ^ a : ℕ) : ℝ)) =
      ∑ a ∈ Finset.Icc 1 (r.factorization q₁), ∑ q₂ ∈ N.primeFactors,
        (Real.log (q₁ : ℝ) * Real.log q₂) *
          (((r.factorization q₂ - (if q₂ = q₁ then a else 0) : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdvd : q₁ ^ a ∣ r :=
      (Nat.pow_dvd_pow q₁ (Finset.mem_Icc.mp ha).2).trans (Nat.ordProj_dvd r q₁)
    rw [log_eq_sum_primeFactors ((Nat.div_ne_zero_iff_of_dvd hdvd).mpr
        ⟨hr0, pow_ne_zero a hq₁p.ne_zero⟩)
      ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hr0).trans
        (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hm_dvd) hN)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Nat.factorization_div hdvd, Finsupp.coe_tsub, Pi.sub_apply, hq₁p.factorization_pow,
      Finsupp.single_apply]
    by_cases h : q₂ = q₁
    · subst h; simp only [↓reduceIte]; ring
    · have h' : q₁ ≠ q₂ := Ne.symm h; simp only [h, h', ↓reduceIte, Nat.sub_zero]; ring
  rw [← hr_fac q₁, hcongr, Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hr_fac q₂]
private lemma abs_sum_divisors_freeCoeff_convLamLog_le {k : ℝ} (hk : 0 < k) {N : ℕ} (hN : N ≠ 0) :
    |∑ m ∈ N.divisors, freeCoeff (k - 1) m * convLamLog (N / m)| ≤
      (Real.exp |k - 1| / min 1 k) ^ 2 * (Real.log (N : ℝ)) ^ 2 * posWeight (k - 1) N := by
  have hcongr : (∑ m ∈ N.divisors, freeCoeff (k - 1) m * convLamLog (N / m)) =
      ∑ q₁ ∈ N.primeFactors, ∑ q₂ ∈ N.primeFactors, (Real.log (q₁ : ℝ) * Real.log q₂) *
        ∑ m ∈ N.divisors, freeCoeff (k - 1) m *
          ∑ a ∈ Finset.Icc 1 (N.factorization q₁ - m.factorization q₁),
            (((N.factorization q₂ - m.factorization q₂) -
              (if q₂ = q₁ then a else 0) : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [convLamLog_eq_sum hN hm, Finset.mul_sum],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [hcongr]
  refine abs_sum_two_prime_log_freeCoeff_le hk hN
    (fun q₁ q₂ a b ↦ ∑ c ∈ Finset.Icc 1 (N.factorization q₁ - a),
      (((N.factorization q₂ - b) - (if q₂ = q₁ then c else 0) : ℕ) : ℝ))
    fun q₁ _ q₂ _ a _ b _ ↦ ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  calc _ ≤ ∑ _ ∈ Finset.Icc 1 (N.factorization q₁ - a), (N.factorization q₂ : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    _ ≤ (N.factorization q₁ : ℝ) * (N.factorization q₂ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
/-- Real-part lower bound on `mainRight - mainLeftConj` in terms of `sigmaZero`. -/
theorem mainDiff_re_ge {M : ℕ} {k T : ℝ} (hk : 0 < k) (hT : 2 * Real.pi ≤ T)
    (hLT : Real.log T / 2 ≤ Real.log (T / (2 * Real.pi)))
    (hT_poly : 2 * |1 - Real.eulerMascheroniConstant| * Real.log (T / (2 * Real.pi)) +
      |4 - 2 * (1 + Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2 +
        3 * (-(deriv _root_.riemannZeta₀ 1).re))| ≤ (Real.log (T / (2 * Real.pi))) ^ 2 / 8)
    (hE_small : (4 * (Real.exp |k - 1| / min 1 k) ^ 2 *
        (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) *
        (2 * Real.log (T / (2 * Real.pi)) + 2 * |1 - Real.eulerMascheroniConstant|) *
        Real.log T + 12 * (Real.exp |k - 1| / min 1 k) ^ 2 *
        (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) ^ 2 * (Real.log T) ^ 2) ≤
      (Real.log (T / (2 * Real.pi))) ^ 2 / 4) :
    let E := 40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)
    let N_len := ⌊T ^ E⌋₊
    let L_T := Real.log (T / (2 * Real.pi))
    let γ₀ := Real.eulerMascheroniConstant
    let γ₁ := -(deriv _root_.riemannZeta₀ 1).re
    let mainRight : ℂ := ((T / (2 * Real.pi) : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc 1 N_len, ∑ r ∈ Finset.Icc 1 (N_len / m),
        (shortCoeff M k T (k - 1) m * shortCoeff M k T k (m * r) / ((m * r : ℕ) : ℂ)) *
          ((((L_T ^ 2 - 2 * L_T + 2) - 2 * (L_T - 1) * Real.log r +
            (∑ d ∈ r.divisors, ArithmeticFunction.vonMangoldt d *
              Real.log ((r / d : ℕ) : ℝ))) : ℝ) : ℂ)
    let mainLeftConj : ℂ := ((T / (4 * Real.pi) : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc 1 N_len, ∑ r ∈ Finset.Icc 1 (N_len / m),
        (shortCoeff M k T (k - 1) m * shortCoeff M k T k (m * r) / ((m * r : ℕ) : ℂ)) *
          ((((L_T - Real.log r) ^ 2 - 2 * (1 + γ₀) * (L_T - Real.log r) +
            2 * (1 + γ₀ + γ₀ ^ 2 + 3 * γ₁) : ℝ) : ℂ))
    let sigmaZero : ℝ := ∑ N ∈ Finset.Icc 1 N_len,
      (shortCoeff M k T k N / (N : ℝ)) * posWeight (k - 1) N
    (T / (32 * Real.pi)) * (Real.log T) ^ 2 * sigmaZero ≤ (mainRight - mainLeftConj).re := by
  intro E N_len L_T γ₀ γ₁ mainRight mainLeftConj sigmaZero
  have hT1 : 1 < T := by nlinarith [Real.pi_gt_three]
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  set c₂ := 2 * (1 + γ₀ + γ₀ ^ 2 + 3 * γ₁); set Ck := Real.exp |k - 1| / min 1 k
  have hre_eq : (mainRight - mainLeftConj).re = (T / (4 * Real.pi)) *
      ∑ N ∈ Finset.Icc 1 N_len, (shortCoeff M k T k N / (N : ℝ)) *
        ∑ m ∈ N.divisors, shortCoeff M k T (k - 1) m *
          ((L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) -
            (2 * L_T - 2 * (1 - γ₀)) * Real.log ((N / m : ℕ) : ℝ) -
            (Real.log ((N / m : ℕ) : ℝ)) ^ 2 + 2 * convLamLog (N / m)) := by
    have hre_sum : ∀ f : ℕ → ℕ → ℝ,
        (∑ m ∈ Finset.Icc 1 N_len, ∑ r ∈ Finset.Icc 1 (N_len / m),
          ((shortCoeff M k T (k - 1) m : ℂ) * (shortCoeff M k T k (m * r) : ℂ) /
            ((m * r : ℕ) : ℂ)) * (f m r : ℂ)).re =
          ∑ m ∈ Finset.Icc 1 N_len, ∑ r ∈ Finset.Icc 1 (N_len / m),
            (shortCoeff M k T (k - 1) m * shortCoeff M k T k (m * r) / ((m * r : ℕ) : ℝ)) * f m r :=
      fun f ↦ by
        simp_rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by
          rw [show ((shortCoeff M k T (k - 1) m : ℂ) * (shortCoeff M k T k (m * r) : ℂ) /
              ((m * r : ℕ) : ℂ)) * (f m r : ℂ) = (((shortCoeff M k T (k - 1) m *
              shortCoeff M k T k (m * r) / ((m * r : ℕ) : ℝ)) * f m r : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_re]
    dsimp only [mainRight, mainLeftConj]
    simp_rw [show ∀ r : ℕ, (∑ d ∈ r.divisors, ArithmeticFunction.vonMangoldt d *
        Real.log ((r / d : ℕ) : ℝ)) = convLamLog r from fun _ ↦ rfl]
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hre_sum (fun _ r ↦ (L_T ^ 2 - 2 * L_T + 2) - 2 * (L_T - 1) * Real.log r + convLamLog r),
      hre_sum (fun _ r ↦ (L_T - Real.log r) ^ 2 - 2 * (1 + γ₀) * (L_T - Real.log r) + c₂),
      sum_Icc_div_eq_sum_divisors, sum_Icc_div_eq_sum_divisors,
      show T / (2 * Real.pi) = (T / (4 * Real.pi)) * 2 by ring, mul_assoc, ← mul_sub,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]; ring
  have hterm_ge : ∀ N ∈ Finset.Icc 1 N_len, (shortCoeff M k T k N / (N : ℝ)) *
      ((L_T ^ 2 - (L_T ^ 2 / 8 + L_T ^ 2 / 4)) * posWeight (k - 1) N) ≤
      (shortCoeff M k T k N / (N : ℝ)) * ∑ m ∈ N.divisors, shortCoeff M k T (k - 1) m *
        ((L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) - (2 * L_T - 2 * (1 - γ₀)) *
          Real.log ((N / m : ℕ) : ℝ) - (Real.log ((N / m : ℕ) : ℝ)) ^ 2 +
          2 * convLamLog (N / m)) := by
    intro N hN; by_cases hsc : shortCoeff M k T k N = 0; · simp [hsc]
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    have hN_ne : N ≠ 0 := Nat.ne_of_gt hN1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (shortCoeff_nonneg_of_nonneg M k T hk.le N)
      hN_pos.le)
    let S₁ := ∑ m ∈ N.divisors, freeCoeff (k - 1) m * Real.log ((N / m : ℕ) : ℝ)
    let S₂ := ∑ m ∈ N.divisors, freeCoeff (k - 1) m * (Real.log ((N / m : ℕ) : ℝ)) ^ 2
    let S₃ := ∑ m ∈ N.divisors, freeCoeff (k - 1) m * convLamLog (N / m)
    have hlogN : Real.log (N : ℝ) ≤ E * Real.log T := (Real.log_le_log hN_pos
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hN).2).trans
        (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)))).trans_eq (Real.log_rpow hT_pos E)
    have hsum_split : (∑ m ∈ N.divisors, shortCoeff M k T (k - 1) m *
        ((L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) - (2 * L_T - 2 * (1 - γ₀)) *
          Real.log ((N / m : ℕ) : ℝ) - (Real.log ((N / m : ℕ) : ℝ)) ^ 2 +
          2 * convLamLog (N / m))) = L_T ^ 2 * posWeight (k - 1) N +
        (-2 * (1 - γ₀) * L_T + (4 - c₂)) * posWeight (k - 1) N -
        (2 * L_T - 2 * (1 - γ₀)) * S₁ - S₂ + 2 * S₃ := by
      have hsc_div : (∑ m ∈ N.divisors, shortCoeff M k T (k - 1) m *
          ((L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) - (2 * L_T - 2 * (1 - γ₀)) *
            Real.log ((N / m : ℕ) : ℝ) - (Real.log ((N / m : ℕ) : ℝ)) ^ 2 +
            2 * convLamLog (N / m))) =
          ∑ m ∈ N.divisors, freeCoeff (k - 1) m *
            ((L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) - (2 * L_T - 2 * (1 - γ₀)) *
              Real.log ((N / m : ℕ) : ℝ) - (Real.log ((N / m : ℕ) : ℝ)) ^ 2 +
              2 * convLamLog (N / m)) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [shortCoeff_eq_freeCoeff_of_dvd hT1 hsc (Nat.dvd_of_mem_divisors hm)]
      rw [hsc_div]
      dsimp only [posWeight, S₁, S₂, S₃]; simp_rw [Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpw := posWeight_pos hk hN_ne
    have hLT_nn : 0 ≤ L_T := Real.log_nonneg ((one_le_div (by positivity)).mpr hT)
    have hlin_bd : |-2 * (1 - γ₀) * L_T + (4 - c₂)| * posWeight (k - 1) N ≤
        (L_T ^ 2 / 8) * posWeight (k - 1) N := mul_le_mul_of_nonneg_right
      (((abs_add_le _ _).trans_eq
      (by rw [show -2 * (1 - γ₀) * L_T = -(2 * (1 - γ₀) * L_T) by ring, abs_neg, abs_mul,
        abs_mul, abs_of_pos two_pos, abs_of_nonneg hLT_nn])).trans hT_poly) hpw.le
    have h1 : |2 * L_T - 2 * (1 - γ₀)| ≤ 2 * L_T + 2 * |1 - γ₀| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hLT_nn])
    have ht1 : |(2 * L_T - 2 * (1 - γ₀)) * S₁| ≤
        ((2 * L_T + 2 * |1 - γ₀|) * (Ck ^ 2 * (E * Real.log T))) * posWeight (k - 1) N := by
      rw [abs_mul]; refine (mul_le_mul_of_nonneg_left
        (abs_sum_divisors_freeCoeff_log_le hk hN_ne) (abs_nonneg _)).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul h1
        (mul_le_mul_of_nonneg_left hlogN (by positivity)) (by positivity) (by positivity)) hpw.le
    have hL2 : Ck ^ 2 * (Real.log (N : ℝ)) ^ 2 * posWeight (k - 1) N ≤
        (Ck ^ 2 * (E * Real.log T) ^ 2) * posWeight (k - 1) N := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg N) hlogN 2)
        (by positivity)) hpw.le
    have hb2 := (abs_sum_divisors_freeCoeff_log_sq_le hk hN_ne).trans hL2
    have hb3 := (abs_sum_divisors_freeCoeff_convLamLog_le hk hN_ne).trans hL2
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1.le
    have h3a : (2 * L_T + 2 * |1 - γ₀|) * (Ck ^ 2 * (E * Real.log T)) ≤
        4 * Ck ^ 2 * E * (2 * L_T + 2 * |1 - γ₀|) * Real.log T := by
      have : 0 ≤ Ck ^ 2 * E * (2 * L_T + 2 * |1 - γ₀|) * Real.log T :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith [abs_nonneg (1 - γ₀)])) hlogT_nn
      linarith
    have h3b : 3 * (Ck ^ 2 * (E * Real.log T) ^ 2) ≤ 12 * Ck ^ 2 * E ^ 2 * (Real.log T) ^ 2 := by
      have : 0 ≤ Ck ^ 2 * E ^ 2 * (Real.log T) ^ 2 := by positivity
      linarith [show (E * Real.log T) ^ 2 = E ^ 2 * (Real.log T) ^ 2 by ring]
    have herr_bd : |(2 * L_T - 2 * (1 - γ₀)) * S₁| + |S₂| + 2 * |S₃| ≤
        (L_T ^ 2 / 4) * posWeight (k - 1) N :=
      by linarith [mul_le_mul_of_nonneg_right (le_trans (add_le_add h3a h3b) hE_small) hpw.le]
    rw [hsum_split]; linarith [mul_le_mul_of_nonneg_right (neg_le_abs (-2 * (1 - γ₀) * L_T +
      (4 - c₂))) hpw.le, le_abs_self ((2 * L_T - 2 * (1 - γ₀)) * S₁), le_abs_self S₂,
      neg_le_abs S₃, show (L_T ^ 2 - (L_T ^ 2 / 8 + L_T ^ 2 / 4)) * posWeight (k - 1) N =
        L_T ^ 2 * posWeight (k - 1) N - (L_T ^ 2 / 8 * posWeight (k - 1) N +
          L_T ^ 2 / 4 * posWeight (k - 1) N) by ring]
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [show (∑ N ∈ Finset.Icc 1 N_len, (shortCoeff M k T k N / (N : ℝ)) *
      ((L_T ^ 2 - (L_T ^ 2 / 8 + L_T ^ 2 / 4)) * posWeight (k - 1) N)) =
      (L_T ^ 2 - (L_T ^ 2 / 8 + L_T ^ 2 / 4)) * sigmaZero from by
    dsimp only [sigmaZero]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    at hsum_ge
  have hsigma_nn : 0 ≤ sigmaZero := Finset.sum_nonneg fun N hN ↦ mul_nonneg (div_nonneg
    (shortCoeff_nonneg_of_nonneg M k T hk.le N) (Nat.cast_nonneg N)) (posWeight_pos hk
    (Nat.ne_of_gt (Finset.mem_Icc.mp hN).1)).le
  have hL_sq : (Real.log T) ^ 2 / 4 ≤ L_T ^ 2 :=
    (show (Real.log T) ^ 2 / 4 = (Real.log T / 2) ^ 2 by ring) ▸
      pow_le_pow_left₀ (div_nonneg (Real.log_nonneg hT1.le) zero_le_two) hLT 2
  calc (T / (32 * Real.pi)) * (Real.log T) ^ 2 * sigmaZero
      = (T / (4 * Real.pi)) * (((Real.log T) ^ 2 / 8) * sigmaZero) := by ring
    _ ≤ (T / (4 * Real.pi)) * ((L_T ^ 2 - (L_T ^ 2 / 8 + L_T ^ 2 / 4)) * sigmaZero) := by
        gcongr; linarith [sq_nonneg (Real.log T)]
    _ ≤ (mainRight - mainLeftConj).re := by
        rw [hre_eq]; exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Block-degree product bound `∏_{j=1}^J ⌊T^{α_j}⌋^{K_j} ≤ ⌊T^E⌋` for large `T`. -/
theorem prod_block_bound_le {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    1 < T ∧ (∏ j ∈ Finset.Icc 1 (kirilaJ M T),
        ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T) ≤
      ⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊ := by
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [Real.exp_pos (10 ^ ((M : ℝ) / 2))])).trans_le hT
  refine ⟨hT1, Nat.le_floor ?_⟩
  push_cast
  have hT_nn : 0 ≤ T := zero_le_one.trans hT1.le
  have hprod : (∏ j ∈ Finset.Icc 1 (kirilaJ M T),
      (⌊T ^ kirilaAlpha j T⌋₊ : ℝ) ^ blockDeg k j T) ≤
      ∏ j ∈ Finset.Icc 1 (kirilaJ M T), T ^ (kirilaAlpha j T * (blockDeg k j T : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le (Real.rpow_nonneg hT_nn _)) _).trans_eq
        (by rw [← Real.rpow_natCast _ (blockDeg k j T), ← Real.rpow_mul hT_nn])
  have hrpow : (∏ j ∈ Finset.Icc 1 (kirilaJ M T),
      T ^ (kirilaAlpha j T * (blockDeg k j T : ℝ))) =
      T ^ ∑ j ∈ Finset.Icc 1 (kirilaJ M T), kirilaAlpha j T * (blockDeg k j T : ℝ) := by
    classical
    induction (Finset.Icc 1 (kirilaJ M T)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← Real.rpow_add (zero_lt_one.trans hT1)]
  exact (hprod.trans_eq hrpow).trans
    (Real.rpow_le_rpow_of_exponent_le hT1.le (sum_kirilaAlpha_mul_blockDeg_le hk hM hT))

private lemma blockFactor_mul_of_ne_zero {j : ℕ} {T : ℝ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    blockFactor j T (a * b) = blockFactor j T a * blockFactor j T b := by
  refine Nat.factorization_inj (blockFactor_pos j T (a * b)).ne'
    (mul_ne_zero (blockFactor_pos j T a).ne' (blockFactor_pos j T b).ne') ?_
  ext q; rw [Nat.factorization_mul (blockFactor_pos j T a).ne' (blockFactor_pos j T b).ne',
    Finsupp.coe_add, Pi.add_apply, blockFactor_factorization, blockFactor_factorization,
    blockFactor_factorization, Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> simp

private lemma blockFactor_prod_Icc {J : ℕ} {T : ℝ} (hT : 1 < T) (m : ℕ → ℕ)
    (hm0 : ∀ j ∈ Finset.Icc 1 J, m j ≠ 0)
    (hsupp : ∀ j ∈ Finset.Icc 1 J, ∀ p ∈ (m j).primeFactors, p ∈ primeBlock j T)
    {j₀ : ℕ} (hj₀ : j₀ ∈ Finset.Icc 1 J) :
    blockFactor j₀ T (∏ j ∈ Finset.Icc 1 J, m j) = m j₀ := by
  have hprod0 : (∏ j ∈ Finset.Icc 1 J, m j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hm0 j hj
  refine Nat.factorization_inj (blockFactor_pos j₀ T _).ne' (hm0 j₀ hj₀) ?_
  ext q; rw [blockFactor_factorization, Nat.factorization_prod_apply fun j hj ↦ hm0 j hj]
  by_cases hq : q ∈ primeBlock j₀ T
  · rw [ite_eq_left_iff.mpr (absurd hq), Finset.sum_eq_single j₀ (fun j hj hne ↦ by
      by_contra hnz
      have hqp : q ∈ (m j).primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hnz
      have hqj := hsupp j hj q hqp
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj).1 hlt hT)
          hqj hq
      · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj₀).1 hlt hT)
          hq hqj) (fun h ↦ absurd hj₀ h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]; symm; by_contra hnz
    exact hq (hsupp j₀ hj₀ q (Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr hnz))

/-- Factorization of sums of block-multiplicative functions over `[1, ⌊T^E⌋]`. -/
theorem sum_Icc_blockFactor_eq_prod {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (f : ℕ → ℕ → ℝ)
    (hf : ∀ j ∈ Finset.Icc 1 (kirilaJ M T), ∀ m : ℕ, f j m ≠ 0 →
      m ≠ 0 ∧ (∀ p ∈ m.primeFactors, p ∈ primeBlock j T) ∧
        m ≤ ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T) :
    (∑ n ∈ Finset.Icc 1 ⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊,
      if n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
          p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T) then
        ∏ j ∈ Finset.Icc 1 (kirilaJ M T), f j (blockFactor j T n)
      else 0) =
    ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
      ∑ m ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T), f j m := by
  classical
  obtain ⟨hT1, hN_le⟩ := prod_block_bound_le hk hM hT
  set J := kirilaJ M T
  set B : ℕ → ℕ := fun j ↦ ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T
  let extG : ((a : ℕ) → a ∈ Finset.Icc 1 J → ℕ) → ℕ → ℕ := fun g j ↦
    if h : j ∈ Finset.Icc 1 J then g j h else 1
  have hextG : ∀ g {j} (hj : j ∈ Finset.Icc 1 J), extG g j = g j hj := fun g j hj ↦ by
    dsimp only [extG]; split_ifs; rfl
  have hprod_dite : ∀ g : (a : ℕ) → a ∈ Finset.Icc 1 J → ℕ,
      (∏ x ∈ (Finset.Icc 1 J).attach, f x.1 (g x.1 x.2)) =
      ∏ j ∈ Finset.Icc 1 J, f j (extG g j) := fun g ↦ by
    rw [← Finset.prod_attach (Finset.Icc 1 J) fun j ↦ f j (extG g j)]
    exact Finset.prod_congr rfl fun x _ ↦ by rw [hextG g x.2]
  rw [Finset.prod_sum]
  refine (Finset.sum_bij_ne_zero (fun g _ _ ↦ ∏ j ∈ Finset.Icc 1 J, extG g j) ?_ ?_ ?_ ?_).symm
  · intro g _ hne
    have hm : ∀ j ∈ Finset.Icc 1 J,
        extG g j ≠ 0 ∧ (∀ p ∈ (extG g j).primeFactors, p ∈ primeBlock j T) ∧
        extG g j ≤ B j := fun j hj ↦ by
      rw [hextG g hj]
      exact hf j hj _ (Finset.prod_ne_zero_iff.mp hne ⟨j, hj⟩ (Finset.mem_attach _ _))
    refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      (hm j hj).1), (Finset.prod_le_prod fun j hj ↦ (hm j hj).2.2).trans hN_le⟩
  · intro g₁ _ hne₁ g₂ _ hne₂ heq
    ext j hj
    have h1 : ∀ i ∈ Finset.Icc 1 J,
        extG g₁ i ≠ 0 ∧ ∀ p ∈ (extG g₁ i).primeFactors, p ∈ primeBlock i T := fun i hi ↦ by
      rw [hextG g₁ hi]
      have h0 := hf i hi _ (Finset.prod_ne_zero_iff.mp hne₁ ⟨i, hi⟩ (Finset.mem_attach _ _))
      exact ⟨h0.1, h0.2.1⟩
    have h2 : ∀ i ∈ Finset.Icc 1 J,
        extG g₂ i ≠ 0 ∧ ∀ p ∈ (extG g₂ i).primeFactors, p ∈ primeBlock i T := fun i hi ↦ by
      rw [hextG g₂ hi]
      have h0 := hf i hi _ (Finset.prod_ne_zero_iff.mp hne₂ ⟨i, hi⟩ (Finset.mem_attach _ _))
      exact ⟨h0.1, h0.2.1⟩
    have hbf := congrArg (blockFactor j T) heq
    rw [blockFactor_prod_Icc hT1 _ (fun i hi ↦ (h1 i hi).1) (fun i hi ↦ (h1 i hi).2) hj,
      blockFactor_prod_Icc hT1 _ (fun i hi ↦ (h2 i hi).1) (fun i hi ↦ (h2 i hi).2) hj,
      hextG g₁ hj, hextG g₂ hj] at hbf
    exact hbf
  · intro n _ hne
    split_ifs at hne with hcond
    · have hbf : ∀ j ∈ Finset.Icc 1 J, blockFactor j T n ∈ Finset.Icc 1 (B j) := fun j hj ↦ by
        have h0 := hf j hj _ (Finset.prod_ne_zero_iff.mp hne j hj)
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0.1, h0.2.2⟩
      refine ⟨fun j _ ↦ blockFactor j T n, Finset.mem_pi.mpr hbf, ?_, ?_⟩
      · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mp hne j.1 j.2
      · rw [Finset.prod_congr rfl fun j hj ↦ hextG (fun j _ ↦ blockFactor j T n) hj]
        exact prod_blockFactor_eq_self' J hT1 hcond.1 hcond.2
    · exact absurd rfl hne
  · intro g _ hne
    have hm : ∀ j ∈ Finset.Icc 1 J,
        extG g j ≠ 0 ∧ ∀ p ∈ (extG g j).primeFactors, p ∈ primeBlock j T := fun j hj ↦ by
      rw [hextG g hj]
      have h0 := hf j hj _ (Finset.prod_ne_zero_iff.mp hne ⟨j, hj⟩ (Finset.mem_attach _ _))
      exact ⟨h0.1, h0.2.1⟩
    set n := ∏ j ∈ Finset.Icc 1 J, extG g j
    have hn0 : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ (hm j hj).1
    have hnsupp : ∀ p ∈ n.primeFactors,
        p ∈ (Finset.Icc 1 J).biUnion (primeBlock · T) := fun p hp ↦ by
      have hpf : n.primeFactors ⊆ (Finset.Icc 1 J).biUnion (fun j ↦ (extG g j).primeFactors) := by
        intro q hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hd_mem : ∀ s : Finset ℕ, q ∣ ∏ j ∈ s, extG g j → ∃ j ∈ s, q ∣ extG g j := by
          intro s; induction s using Finset.induction_on with
          | empty => intro h; rw [Finset.prod_empty] at h; exact absurd h hqp.not_dvd_one
          | @insert a s ha ih =>
            intro h; rw [Finset.prod_insert ha] at h
            rcases hqp.dvd_mul.mp h with hqa | hqs
            · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
            · obtain ⟨j, hj, hqj⟩ := ih hqs; exact ⟨j, Finset.mem_insert_of_mem hj, hqj⟩
        obtain ⟨j, hj, hqj⟩ := hd_mem (Finset.Icc 1 J) hqd
        exact Finset.mem_biUnion.mpr ⟨j, hj, Nat.mem_primeFactors.mpr ⟨hqp, hqj, (hm j hj).1⟩⟩
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp (hpf hp)
      exact Finset.mem_biUnion.mpr ⟨j, hj, (hm j hj).2 p hpj⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn0, hnsupp⟩ h, hprod_dite g]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [blockFactor_prod_Icc hT1 _ (fun i hi ↦ (hm i hi).1) (fun i hi ↦ (hm i hi).2) hj]

/-- Elementary bound `exp(x - x^2 / 2) ≤ 1 + x` for `x ≥ 0`. -/
theorem one_add_ge_exp_sub_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (x - x ^ 2 / 2) ≤ 1 + x := by
  have h1x : 0 < 1 + x := by linarith
  rw [← Real.le_log_iff_exp_le h1x]
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hf_d : ∀ t : ℝ, 0 < t → HasDerivAt f ((1 + t)⁻¹ - (1 - t)) t := fun t ht ↦
    ((((hasDerivAt_id' t).const_add 1).log (by linarith)).sub
      ((hasDerivAt_id' t).sub (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)))
      ).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (ContinuousOn.sub (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun t ht ↦ ne_of_gt (by linarith [Set.mem_Ici.mp ht])) (by fun_prop))
      (fun t ht ↦ (hf_d t (by simpa [interior_Ici] using ht)).hasDerivWithinAt)
      fun t ht ↦ by
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have hpos : 0 ≤ (1 + t)⁻¹ - (1 - t) := by
          have : (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) := by
            field_simp [(by linarith : 1 + t ≠ 0)]; ring
          rw [this]; positivity
        exact hpos
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only [f] at hle; simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

/-- Elementary bound `exp(-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  rw [← Real.le_log_iff_exp_le h1x]
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + 2 * t
  have hg_d : ∀ t : ℝ, t < 1 → HasDerivAt g (2 - (1 - t)⁻¹) t := fun t ht ↦
    ((((hasDerivAt_id' t).const_sub 1).log (by linarith)).add
      ((hasDerivAt_id' t).const_mul 2)).congr_deriv (by
        field_simp [(by linarith : 1 - t ≠ 0)]; ring)
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (ContinuousOn.add (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ ne_of_gt (by linarith [ht.2])) (by fun_prop))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hg_d t (by linarith [ht.2])).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have : 2 - (1 - t)⁻¹ = (1 - 2 * t) / (1 - t) := by
          field_simp [(by linarith [ht.2] : 1 - t ≠ 0)]; ring
        rw [this]; exact div_nonneg (by linarith [ht.2]) (by linarith [ht.2])
  have hle := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx1⟩ hx0
  dsimp only [g] at hle; simp at hle; linarith

/-- Prime reciprocal square sum bound `∑_{p ∈ S} 1 / p^2 ≤ 2`. -/
theorem sum_prime_one_div_sq_le_two {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 2 := by
  have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have htail := (EulerProduct.tsum_prime_gt_one_div_sq_le h4).trans_eq
    (div_self (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 4))).ne')
  have hsplit : (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) =
      (∑ p ∈ S.filter (· ≤ 4), (1 / (p : ℝ) ^ 2)) + ∑ p ∈ S.filter (4 < ·), (1 / (p : ℝ) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ 4)]
    congr 2; ext p; simp only [Finset.mem_filter, not_le]
  have hsmall : ∑ p ∈ S.filter (· ≤ 4), (1 / (p : ℝ) ^ 2) ≤ 1 / (2 : ℝ) ^ 2 + 1 / (3 : ℝ) ^ 2 := by
    have hsub : S.filter (· ≤ 4) ⊆ {2, 3} := fun p hp ↦ by
      have hp1 := hS p (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have h4np : ¬ (4 : ℕ).Prime := by decide
      have : p = 2 ∨ p = 3 := by
        rcases eq_or_ne p 2 with rfl | h2
        · exact Or.inl rfl
        · rcases eq_or_ne p 3 with rfl | h3
          · exact Or.inr rfl
          · have h2p := hp1.two_le
            have hp4 : p = 4 := by omega
            exact absurd (hp4 ▸ hp1) h4np
      rcases this with rfl | rfl <;> simp
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
      (Finset.sum_pair (by norm_num))
  have hbig : ∑ p ∈ S.filter (4 < ·), (1 / (p : ℝ) ^ 2) ≤ 1 := by
    have hcongr : ∑ p ∈ S.filter (4 < ·), (1 / (p : ℝ) ^ 2) =
        ∑ p ∈ S.filter (4 < ·), if p.Prime ∧ (4 : ℝ) < p then (1 / (p : ℝ) ^ 2) else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hpf := Finset.mem_filter.mp hp
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hS p hpf.1, by exact_mod_cast hpf.2⟩ h]
    rw [hcongr]
    exact ((EulerProduct.summable_prime_gt_one_div_sq 4).sum_le_tsum (S.filter (4 < ·))
      fun _ _ ↦ by split_ifs <;> positivity).trans htail
  linarith

/-- Exponential domination of `exp(c * ∑_{p ∈ I_j} 1 / p)` by `2^{blockDeg k j T}`. -/
theorem blockDeg_tail_exp_le {c k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M → ∃ R₀ : ℝ, (10 : ℝ) ^ ((M : ℝ) / 2) ≤ R₀ ∧
      ∀ {T : ℝ}, Real.exp (Real.exp R₀) ≤ T →
        (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ)) *
            Real.exp (c * ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ))) ≤ 1 / 2 ∧
          ∀ j ∈ Finset.Icc 2 (kirilaJ M T),
            (2 : ℝ) ^ (-(blockDeg k j T : ℝ)) *
              Real.exp (c * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) ≤
              (1 / 2 : ℝ) ^ (kirilaJ M T - j + 1) := by
  obtain ⟨Cmm, hCmm, hmm⟩ := sum_primeBlock_one_one_div_le
  set A : ℝ := (10 * c + Real.log 2) / Real.log 2 + 1
  have hA : 0 < A := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_cutoffM_blockDeg (div_pos hk hA)
  refine ⟨M₀, fun {M} hM ↦ ?_⟩
  set B₁ : ℝ := (c + c * Cmm + Real.log 2) / (Real.exp 2 * k * Real.log 2) + 1
  refine ⟨max (max 10 (10 ^ ((M : ℝ) / 2))) (B₁ ^ 2 + 1),
    le_trans (le_max_right _ _) (le_max_left _ _),
    fun {T} hT ↦ ?_⟩
  have hR₀10 : 10 ≤ max (max 10 (10 ^ ((M : ℝ) / 2))) (B₁ ^ 2 + 1) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hR₀B : B₁ ^ 2 + 1 ≤ max (max 10 (10 ^ ((M : ℝ) / 2))) (B₁ ^ 2 + 1) := le_max_right _ _
  have hT_exp10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hR₀10)).trans hT
  have hT_expM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T :=
    (Real.exp_le_exp.mpr
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _)))).trans hT
  have hT_e1 : Real.exp 1 < T :=
    (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10))).trans_le hT_exp10
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ)) *
      Real.exp (c * ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ))) ≤ 1 / 2 := by
    set u := Real.log (Real.log T)
    have hu_ge : B₁ ^ 2 + 1 ≤ u := by
      have : Real.exp (B₁ ^ 2 + 1) ≤ Real.log T := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
          ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hR₀B)).trans hT)
      simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
    have hu1 : 1 ≤ u := by nlinarith [sq_nonneg B₁]
    have hu_pos : 0 < u := by linarith
    have hsqrt_u : B₁ ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
    have ha1 : (kirilaAlpha 1 T) ^ (-(3 / 4 : ℝ)) = u * Real.sqrt u := by
      have hu2 : kirilaAlpha 1 T = u ^ (-2 : ℝ) := by
        rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero, one_div,
          ← Real.rpow_natCast u 2, ← Real.rpow_neg hu_pos.le]; norm_cast
      rw [hu2, ← Real.rpow_mul hu_pos.le, show (-2 : ℝ) * -(3 / 4 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hu_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hdeg1 : c * (u + Cmm) + Real.log 2 ≤ Real.log 2 * (blockDeg k 1 T : ℝ) := by
      have hceil : Real.exp 2 * k * (u * Real.sqrt u) ≤ (blockDeg k 1 T : ℝ) := by
        rw [blockDeg_def, ha1]; exact Nat.le_ceil _
      have hu_sqrt : B₁ * u ≤ u * Real.sqrt u := by
        rw [mul_comm B₁ u]; exact mul_le_mul_of_nonneg_left hsqrt_u hu_pos.le
      have hB_mul : c + c * Cmm + Real.log 2 ≤ (Real.exp 2 * k * Real.log 2) * B₁ := by
        have hne : Real.exp 2 * k * Real.log 2 ≠ 0 := by positivity
        dsimp only [B₁]; field_simp [hne]; nlinarith [mul_pos (Real.exp_pos 2) (mul_pos hk hlog2)]
      have h1' : c * (u + Cmm) + Real.log 2 ≤ (c + c * Cmm + Real.log 2) * u := by
        have hnn : 0 ≤ c * Cmm + Real.log 2 := by positivity
        nlinarith [hu1, hnn]
      calc c * (u + Cmm) + Real.log 2 ≤ (c + c * Cmm + Real.log 2) * u := h1'
        _ ≤ (Real.exp 2 * k * Real.log 2) * B₁ * u := mul_le_mul_of_nonneg_right hB_mul hu_pos.le
        _ = (Real.exp 2 * k * Real.log 2) * (B₁ * u) := by ring
        _ ≤ (Real.exp 2 * k * Real.log 2) * (u * Real.sqrt u) :=
            mul_le_mul_of_nonneg_left hu_sqrt (by positivity)
        _ = Real.log 2 * (Real.exp 2 * k * (u * Real.sqrt u)) := by ring
        _ ≤ Real.log 2 * (blockDeg k 1 T : ℝ) := mul_le_mul_of_nonneg_left hceil hlog2.le
    have hsum1 := hmm hT_exp10
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    rw [Real.rpow_def_of_pos zero_lt_two, mul_neg, ← Real.exp_add, hhalf]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsum1 hc])
  refine ⟨h1, fun j hj ↦ ?_⟩
  obtain ⟨hj2, hjJ⟩ := Finset.mem_Icc.mp hj
  have hsumj : ∑ p ∈ primeBlock j T, (1 / (p : ℝ)) ≤ 10 :=
    sum_primeBlock_one_div_le_ten hj2 hT_exp10
  have ha_eq : kirilaAlpha j T =
      kirilaAlpha (kirilaJ M T) T * (1 / 20 : ℝ) ^ (kirilaJ M T - j) := by
    rw [kirilaAlpha_of_pos (by omega) T, kirilaAlpha_of_pos (by omega : 1 ≤ kirilaJ M T) T]
    have hp : (20 : ℝ) ^ (kirilaJ M T - 1) = (20 : ℝ) ^ (j - 1) * (20 : ℝ) ^ (kirilaJ M T - j) := by
      rw [← pow_add]; congr 1; omega
    rw [hp, one_div, inv_pow]; field_simp [(by positivity : (20 : ℝ) ^ (kirilaJ M T - j) ≠ 0)]
  have ha_le : kirilaAlpha j T ≤
      (20 * (10 : ℝ) ^ (-(M : ℤ))) * (1 / 20 : ℝ) ^ (kirilaJ M T - j) := by
    rw [ha_eq]
    exact mul_le_mul_of_nonneg_right (kirilaAlpha_le_twenty_mul hT_expM le_rfl) (by positivity)
  have h20_ge : (2 : ℝ) ≤ (20 : ℝ) ^ (3 / 4 : ℝ) := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (by positivity) (by rw [← Real.rpow_natCast ((20 : ℝ) ^ (3 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num)]; norm_num)
  have hpow_ge : ((kirilaJ M T - j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (kirilaJ M T - j) := by
    have : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m ↦ by
      induction m with | zero => norm_num | succ m ih => rw [pow_succ]; omega
    exact_mod_cast this (kirilaJ M T - j)
  have hdegj : (10 * c + ((kirilaJ M T - j + 1 : ℕ) : ℝ) * Real.log 2) ≤
      Real.log 2 * (blockDeg k j T : ℝ) := by
    have hM' := hM₀ M hM
    have hA_eq_mul : Real.exp 2 * (k / A) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) * A =
        Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by field_simp [hA.ne']
    have hA_le : A ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by
      rw [← hA_eq_mul]; exact le_mul_of_one_le_left hA.le hM'
    have ha_pos := kirilaAlpha_pos (by omega : 1 ≤ j) hT_e1
    have hpow_r : ((1 / 20 : ℝ) ^ (kirilaJ M T - j)) ^ (-(3 / 4 : ℝ)) =
        ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (kirilaJ M T - j) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (20 : ℝ), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((20 : ℝ) ^ (3 / 4 : ℝ)),
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hrp_ge : (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) *
        ((kirilaJ M T - j + 1 : ℕ) : ℝ) ≤ (kirilaAlpha j T) ^ (-(3 / 4 : ℝ)) := by
      have hmid : (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) *
            ((kirilaJ M T - j + 1 : ℕ) : ℝ) ≤
          (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) *
            ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (kirilaJ M T - j) :=
        mul_le_mul_of_nonneg_left (hpow_ge.trans (pow_le_pow_left₀ zero_le_two h20_ge _))
          (by positivity)
      calc _ ≤ (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) *
              ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (kirilaJ M T - j) := hmid
        _ = ((20 * (10 : ℝ) ^ (-(M : ℤ))) * (1 / 20 : ℝ) ^ (kirilaJ M T - j)) ^ (-(3 / 4 : ℝ)) := by
            nth_rw 2 [Real.mul_rpow (by positivity) (by positivity)]; rw [hpow_r]
        _ ≤ (kirilaAlpha j T) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos ha_pos ha_le (by norm_num)
    have hceil : A * ((kirilaJ M T - j + 1 : ℕ) : ℝ) ≤ (blockDeg k j T : ℝ) := by
      rw [blockDeg_def]
      calc A * ((kirilaJ M T - j + 1 : ℕ) : ℝ)
          ≤ (Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))) *
              ((kirilaJ M T - j + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hA_le (Nat.cast_nonneg _)
        _ = (Real.exp 2 * k) * ((20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) *
              ((kirilaJ M T - j + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (Real.exp 2 * k) * (kirilaAlpha j T) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrp_ge (by positivity)
        _ ≤ (⌈Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hA_mul : 10 * c + Real.log 2 ≤ Real.log 2 * A := by
      dsimp only [A]; nlinarith [mul_div_cancel₀ (10 * c + Real.log 2) hlog2.ne']
    have hm1 : (1 : ℝ) ≤ ((kirilaJ M T - j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    nlinarith [mul_le_mul_of_nonneg_left hceil hlog2.le,
      mul_le_mul_of_nonneg_right hA_mul (by linarith : 0 ≤ ((kirilaJ M T - j + 1 : ℕ) : ℝ))]
  have hpow_half : (1 / 2 : ℝ) ^ (kirilaJ M T - j + 1) =
      Real.exp (-(((kirilaJ M T - j + 1 : ℕ) : ℝ) * Real.log 2)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm,
      ← Real.exp_neg]
  rw [Real.rpow_def_of_pos zero_lt_two, mul_neg, ← Real.exp_add, hpow_half]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsumj hc])

/-- Nonnegativity of `blockCoeff k j T k m` for `0 ≤ k`. -/
theorem blockCoeff_nonneg {k : ℝ} (hk : 0 ≤ k) (j : ℕ) (T : ℝ) (m : ℕ) :
    0 ≤ blockCoeff k j T k m := by
  rw [blockCoeff_def, blockIndicator_def]
  exact mul_nonneg (div_nonneg (pow_nonneg hk _) (multFuncG_pos _).le) (by split_ifs <;> norm_num)

/-- Uniform Euler-product lower bound `sigmaZero ≥ c_k * (α_J * log T)^{k^2}`. -/
theorem sigmaZero_ge {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hT_x : 2 ≤ T ^ kirilaAlpha (kirilaJ M T) T)
    (hT_mert : 15 / Real.log (T ^ kirilaAlpha (kirilaJ M T) T) ≤ 1)
    (h1 : (2 : ℝ) ^ (-(blockDeg k 1 T : ℝ)) *
        Real.exp (2 * k ^ 2 * ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ))) ≤ 1 / 2)
    (hj : ∀ j ∈ Finset.Icc 2 (kirilaJ M T),
      (2 : ℝ) ^ (-(blockDeg k j T : ℝ)) *
        Real.exp (2 * k ^ 2 * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) ≤
        (1 / 2 : ℝ) ^ (kirilaJ M T - j + 1)) :
    let E := 40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)
    let N_len := ⌊T ^ E⌋₊
    let sigmaZero : ℝ := ∑ N ∈ Finset.Icc 1 N_len,
      (shortCoeff M k T k N / (N : ℝ)) * posWeight (k - 1) N
    (1 / 2 : ℝ) * Real.exp (-2 + k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4) *
        (kirilaAlpha (kirilaJ M T) T * Real.log T) ^ (k ^ 2) ≤ sigmaZero := by
  intro E N_len sigmaZero
  set J := kirilaJ M T
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [Real.exp_pos (10 ^ ((M : ℝ) / 2))])).trans_le hT
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hJ2 : 2 ≤ J := two_le_kirilaJ hT
  have hsig_eq : sigmaZero = ∏ j ∈ Finset.Icc 1 J,
      ∑ m ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T),
        (blockCoeff k j T k m / (m : ℝ)) * posWeight (k - 1) m := by
    rw [← sum_Icc_blockFactor_eq_prod hk hM hT
      (fun j m ↦ (blockCoeff k j T k m / (m : ℝ)) * posWeight (k - 1) m) fun j _ m hm ↦ by
        have hbc : blockCoeff k j T k m ≠ 0 := fun h0 ↦ by simp [h0] at hm
        have hind : blockIndicator k j T m ≠ 0 := fun h0 ↦ by simp [blockCoeff_def, h0] at hbc
        rw [blockIndicator_def] at hind; split_ifs at hind with hc
        · exact ⟨hc.1, hc.2.1, not_lt.mp fun hgt ↦ hbc (blockCoeff_eq_zero_of_gt hT1 hgt)⟩
        · exact absurd rfl hind]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn1
    split_ifs with hcond
    · rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Nat.cast_prod,
        prod_blockFactor_eq_self' J hT1 hn0 hcond.2, shortCoeff_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      congr 1; clear hn1
      have hpw : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
          (s : Set ℕ).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j)) →
          posWeight (k - 1) (∏ i ∈ s, f i) = ∏ i ∈ s, posWeight (k - 1) (f i) := by
        intro s f hcop; classical
        induction s using Finset.induction_on with
        | empty => simp [posWeight, freeCoeff_one]
        | @insert i t hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi, posWeight_mul_of_coprime _
            (Nat.Coprime.prod_right fun l hl ↦ hcop (Finset.mem_insert_self i t)
              (Finset.mem_insert_of_mem hl) (fun h ↦ hi (h ▸ hl))),
            ih (hcop.mono (Finset.subset_insert i t))]
      rw [← hpw _ _ (blockFactor_pairwiseCoprime J hT1 n),
        prod_blockFactor_eq_self' J hT1 hn0 hcond.2]
    · have h0 : shortCoeff M k T k n = 0 := by
        rw [shortCoeff_def, ite_eq_right_iff]; exact fun hc ↦ absurd hc hcond
      simp [h0]
  have hblk_ge : ∀ j ∈ Finset.Icc 1 J,
      (1 - (2 : ℝ) ^ (-(blockDeg k j T : ℝ)) *
          Real.exp (2 * k ^ 2 * ∑ p ∈ primeBlock j T, (1 / (p : ℝ)))) *
        ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T),
        (blockCoeff k j T k m / (m : ℝ)) * posWeight (k - 1) m := by
    intro j hj_mem
    set P := primeBlock j T; set K := blockDeg k j T; set B := ⌊T ^ kirilaAlpha j T⌋₊ ^ K
    have hP : ∀ p ∈ P, p.Prime := fun p hp ↦
      (mem_primeBlock_iff (Finset.mem_Icc.mp hj_mem).1 hT1).mp hp |>.1
    have hB_ge1 : 1 ≤ ⌊T ^ kirilaAlpha j T⌋₊ :=
      Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT1.le (kirilaAlpha_nonneg j T))
    let mapS : Finset ℕ → ℕ := fun S ↦ ∏ p ∈ S, p
    have hinj : Set.InjOn mapS (P.powerset.filter (·.card ≤ K)) := fun S₁ hS₁ S₂ hS₂ heq ↦ by
      have hsub₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have hsub₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      dsimp only [mapS] at heq ⊢
      rw [← Nat.primeFactors_prod (fun p hp ↦ hP p (hsub₁ hp)), heq,
        Nat.primeFactors_prod (fun p hp ↦ hP p (hsub₂ hp))]
    have hmem_Icc : ∀ S ∈ P.powerset.filter (·.card ≤ K), mapS S ∈ Finset.Icc 1 B := fun S hS ↦ by
      have hSf := Finset.mem_filter.mp hS
      have hsub := Finset.mem_powerset.mp hSf.1
      have hn0 : mapS S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hP p (hsub hp)).ne_zero
      refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, ?_⟩
      calc mapS S ≤ ∏ _ ∈ S, ⌊T ^ kirilaAlpha j T⌋₊ := Finset.prod_le_prod fun p hp ↦ by
              exact Nat.le_floor ((mem_primeBlock_iff (Finset.mem_Icc.mp hj_mem).1 hT1).mp
                (hsub hp)).2.2
        _ = ⌊T ^ kirilaAlpha j T⌋₊ ^ S.card := Finset.prod_const _
        _ ≤ B := Nat.pow_le_pow_right hB_ge1 hSf.2
    have hval : ∀ S ∈ P.powerset.filter (·.card ≤ K),
        (blockCoeff k j T k (mapS S) / (mapS S : ℝ)) * posWeight (k - 1) (mapS S) =
          ∏ p ∈ S, (k ^ 2 / (p : ℝ)) := fun S hS ↦ by
      have hSf := Finset.mem_filter.mp hS
      have hsub := Finset.mem_powerset.mp hSf.1
      have hn0 : mapS S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hP p (hsub hp)).ne_zero
      have hpf : (mapS S).primeFactors = S := Nat.primeFactors_prod fun p hp ↦ hP p (hsub hp)
      have hOm : ArithmeticFunction.cardFactors (mapS S) = S.card := by
        have hOm_aux : ∀ T_S : Finset ℕ, (∀ p ∈ T_S, p ∈ P) →
            ArithmeticFunction.cardFactors (∏ p ∈ T_S, p) = T_S.card := by
          intro T_S hTS
          induction T_S using Finset.induction_on with
          | empty => simp
          | @insert p s hp ih =>
            have hps : p ∈ insert p s := Finset.mem_insert_self p s
            have hsub' : ∀ q ∈ s, q ∈ P := fun q hq ↦ hTS q (Finset.mem_insert_of_mem hq)
            have h0 : (∏ q ∈ s, q) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hP q (hsub' q hq)).ne_zero
            rw [Finset.prod_insert hp,
              ArithmeticFunction.cardFactors_mul (hP p (hTS p hps)).ne_zero h0,
              ArithmeticFunction.cardFactors_apply_prime (hP p (hTS p hps)),
              ih hsub', Finset.card_insert_of_notMem hp, add_comm]
        exact hOm_aux S fun p hp ↦ hsub hp
      have hind : blockIndicator k j T (mapS S) = 1 := by
        rw [blockIndicator_def]; exact ite_eq_left_iff.mpr fun hc ↦
          absurd ⟨hn0, fun p hp ↦ hsub (hpf ▸ hp), hOm.symm ▸ hSf.2⟩ hc
      have hmg : multFuncG (mapS S) = 1 := by
        rw [multFuncG_def, hpf]
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hcop : Nat.Coprime p (∏ q ∈ S.erase p, q) := Nat.Coprime.prod_right fun q hq ↦
          (hP p (hsub hp)).coprime_iff_not_dvd.mpr fun hd ↦ (Finset.mem_erase.mp hq).1 <|
            ((Nat.dvd_prime (hP q (hsub (Finset.mem_erase.mp hq).2))).mp hd).resolve_left
              (hP p (hsub hp)).ne_one |>.symm
        have hfac : (mapS S).factorization p = 1 := by
          rw [show mapS S = p * ∏ q ∈ S.erase p, q from (Finset.mul_prod_erase S id hp).symm,
            Nat.factorization_mul (hP p (hsub hp)).ne_zero
              (Finset.prod_ne_zero_iff.mpr fun q hq ↦
                (hP q (hsub (Finset.mem_erase.mp hq).2)).ne_zero),
            Finsupp.coe_add, Pi.add_apply, (hP p (hsub hp)).factorization_self,
            Nat.factorization_eq_zero_of_not_dvd fun hd ↦ (hP p (hsub hp)).ne_one
              ((Nat.coprime_self p).mp (hcop.coprime_dvd_right hd)), add_zero]
        simp [hfac]
      have hpw : posWeight (k - 1) (mapS S) = k ^ S.card := by
        have he : mapS S = ∏ p ∈ S, p ^ 1 := Finset.prod_congr rfl fun _ _ ↦ (pow_one _).symm
        rw [he, posWeight_prod_prime_pow (k - 1) fun p hp ↦ hP p (hsub hp)]
        exact (Finset.prod_congr rfl fun _ _ ↦ by
          rw [truncExpReal_def, Finset.sum_range_succ, Finset.sum_range_one]; simp).trans
          (Finset.prod_const _)
      rw [blockCoeff_def, hind, mul_one, hOm, hmg, div_one, hpw, Nat.cast_prod,
        show k ^ S.card / (∏ p ∈ S, (p : ℝ)) * k ^ S.card =
          (k ^ 2) ^ S.card / (∏ p ∈ S, (p : ℝ)) by ring, ← Finset.prod_const,
        ← Finset.prod_div_distrib]
    have hsum_sqf : ∑ S ∈ P.powerset.filter (·.card ≤ K), ∏ p ∈ S, (k ^ 2 / (p : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 B, (blockCoeff k j T k m / (m : ℝ)) * posWeight (k - 1) m := by
      have him : ∑ S ∈ P.powerset.filter (·.card ≤ K), ∏ p ∈ S, (k ^ 2 / (p : ℝ)) =
          ∑ m ∈ (P.powerset.filter (·.card ≤ K)).image mapS,
            (blockCoeff k j T k m / (m : ℝ)) * posWeight (k - 1) m := by
        rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h ↦ hinj hS₁ hS₂ h)]
        exact (Finset.sum_congr rfl hval).symm
      rw [him]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m hm _ ↦ ?_)
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm; exact hmem_Icc S hS
      · exact mul_nonneg (div_nonneg (blockCoeff_nonneg hk.le j T m) (Nat.cast_nonneg m))
          (posWeight_pos hk (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)).le
    have hprod_split : ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) =
        (∑ S ∈ P.powerset.filter (·.card ≤ K), ∏ p ∈ S, (k ^ 2 / (p : ℝ))) +
          ∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ K), ∏ p ∈ S, (k ^ 2 / (p : ℝ)) := by
      rw [Finset.prod_one_add, Finset.sum_filter_add_sum_filter_not]
    have htail_bd : ∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ K), ∏ p ∈ S, (k ^ 2 / (p : ℝ)) ≤
        (2 : ℝ) ^ (-(K : ℝ)) * Real.exp (2 * k ^ 2 * ∑ p ∈ P, (1 / (p : ℝ))) := by
      have hterm : ∀ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ K),
          ∏ p ∈ S, (k ^ 2 / (p : ℝ)) ≤ (2 : ℝ) ^ (-(K : ℝ)) * ∏ p ∈ S, (2 * k ^ 2 / (p : ℝ)) := by
        intro S hS; have hK_lt : K < S.card := Nat.lt_of_not_le (Finset.mem_filter.mp hS).2
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ)) * (2 : ℝ) ^ S.card := by
          rw [← Real.rpow_natCast (2 : ℝ) S.card, ← Real.rpow_add zero_lt_two]
          have hKS : (0 : ℝ) ≤ -(K : ℝ) + S.card := by
            have : (K : ℝ) ≤ S.card := by exact_mod_cast hK_lt.le
            linarith
          exact Real.one_le_rpow one_le_two hKS
        calc ∏ p ∈ S, (k ^ 2 / (p : ℝ))
            ≤ ((2 : ℝ) ^ (-(K : ℝ)) * (2 : ℝ) ^ S.card) * ∏ p ∈ S, (k ^ 2 / (p : ℝ)) :=
              le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity) h2pow
          _ = (2 : ℝ) ^ (-(K : ℝ)) * ((∏ _ ∈ S, (2 : ℝ)) * ∏ p ∈ S, (k ^ 2 / (p : ℝ))) := by
              rw [Finset.prod_const]; ring
          _ = (2 : ℝ) ^ (-(K : ℝ)) * ∏ p ∈ S, (2 * k ^ 2 / (p : ℝ)) := by
              rw [← Finset.prod_mul_distrib]; congr 1
              exact Finset.prod_congr rfl fun _ _ ↦ by ring
      have hfull : ∑ S ∈ P.powerset, ∏ p ∈ S, (2 * k ^ 2 / (p : ℝ)) ≤
          Real.exp (2 * k ^ 2 * ∑ p ∈ P, (1 / (p : ℝ))) := by
        rw [← Finset.prod_one_add]
        calc ∏ p ∈ P, (1 + 2 * k ^ 2 / (p : ℝ))
            ≤ ∏ p ∈ P, Real.exp (2 * k ^ 2 / (p : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦
                (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
          _ = Real.exp (∑ p ∈ P, (2 * k ^ 2 / (p : ℝ))) := (Real.exp_sum _ _).symm
          _ = Real.exp (2 * k ^ 2 * ∑ p ∈ P, (1 / (p : ℝ))) := by
              rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      calc ∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ K), ∏ p ∈ S, (k ^ 2 / (p : ℝ))
          ≤ ∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ K),
              (2 : ℝ) ^ (-(K : ℝ)) * ∏ p ∈ S, (2 * k ^ 2 / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ (-(K : ℝ)) * ∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ K),
              ∏ p ∈ S, (2 * k ^ 2 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ (-(K : ℝ)) * ∑ S ∈ P.powerset, ∏ p ∈ S, (2 * k ^ 2 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ ≤ (2 : ℝ) ^ (-(K : ℝ)) * Real.exp (2 * k ^ 2 * ∑ p ∈ P, (1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hfull (by positivity)
    have hP_ge1 : (1 : ℝ) ≤ ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) := by
      induction P using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp]
        exact one_le_mul_of_one_le_of_one_le
          (by linarith [show (0 : ℝ) ≤ k ^ 2 / (p : ℝ) by positivity]) ih
    have hsub_le : (1 - (2 : ℝ) ^ (-(K : ℝ)) *
          Real.exp (2 * k ^ 2 * ∑ p ∈ P, (1 / (p : ℝ)))) * ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) ≤
        ∑ S ∈ P.powerset.filter (·.card ≤ K), ∏ p ∈ S, (k ^ 2 / (p : ℝ)) := by
      have hmul : (2 : ℝ) ^ (-(K : ℝ)) * Real.exp (2 * k ^ 2 * ∑ p ∈ P, (1 / (p : ℝ))) ≤
          ((2 : ℝ) ^ (-(K : ℝ)) * Real.exp (2 * k ^ 2 * ∑ p ∈ P, (1 / (p : ℝ)))) *
            ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hP_ge1
      linarith
    exact hsub_le.trans hsum_sqf
  let eps : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(blockDeg k j T : ℝ)) *
    Real.exp (2 * k ^ 2 * ∑ p ∈ primeBlock j T, (1 / (p : ℝ)))
  have heps_nn : ∀ j, 0 ≤ eps j := fun j ↦ by positivity
  have heps_half : ∀ j ∈ Finset.Icc 1 J, eps j ≤ 1 / 2 := fun j hj_mem ↦ by
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj_mem
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · exact h1
    · exact (hj j (Finset.mem_Icc.mpr ⟨hj2, hjJ⟩)).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ J - j + 1)).trans_eq
          (pow_one _))
  have hprod_ge : (∏ j ∈ Finset.Icc 1 J, (1 - eps j)) *
      (∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) ≤ sigmaZero := by
    rw [hsig_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j hj_mem ↦ mul_nonneg (by linarith [heps_half j hj_mem])
      (Finset.prod_nonneg fun _ _ ↦ by positivity)) hblk_ge
  have hpref_ge : (1 / 2 : ℝ) * Real.exp (-2) ≤ ∏ j ∈ Finset.Icc 1 J, (1 - eps j) := by
    have hsplit : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 1 ∉ Finset.Icc 2 J := by simp
    have hsum_eps : ∑ j ∈ Finset.Icc 2 J, eps j ≤ 1 := by
      have hgeom : ∑ j ∈ Finset.Icc 2 J, (1 / 2 : ℝ) ^ (J - j + 1) ≤ 1 := by
        have hbij : ∑ j ∈ Finset.Icc 2 J, (1 / 2 : ℝ) ^ (J - j + 1) =
            ∑ m ∈ Finset.range (J - 1), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          refine Finset.sum_bij (fun j _ ↦ J - j)
            (fun j hj ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; omega))
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj₂; omega)
            (fun m hm ↦ ⟨J - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega,
              by omega⟩, by have := Finset.mem_range.mp hm; omega⟩)
            (fun j _ ↦ by rw [pow_succ'])
        rw [hbij, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        linarith [show 0 ≤ (1 / 2 : ℝ) ^ (J - 1) by positivity,
          show ((1 / 2 : ℝ) ^ (J - 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (J - 1) by ring]
      exact (Finset.sum_le_sum hj).trans hgeom
    have hprod2 : Real.exp (-2) ≤ ∏ j ∈ Finset.Icc 2 J, (1 - eps j) := by
      calc Real.exp (-2) ≤ Real.exp (-2 * ∑ j ∈ Finset.Icc 2 J, eps j) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = ∏ j ∈ Finset.Icc 2 J, Real.exp (-2 * eps j) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ ≤ ∏ j ∈ Finset.Icc 2 J, (1 - eps j) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j hj_mem ↦
              exp_neg_two_mul_le_one_sub (heps_nn j) (heps_half j (Finset.mem_Icc.mpr
                ⟨by have := (Finset.mem_Icc.mp hj_mem).1; omega, (Finset.mem_Icc.mp hj_mem).2⟩))
    rw [hsplit, Finset.prod_insert hnot]
    exact mul_le_mul (by linarith [h1]) hprod2 (Real.exp_pos _).le (by linarith [h1])
  have hdisj_pb : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) (fun j ↦ primeBlock j T) :=
    fun j₁ hj₁ j₂ hj₂ hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact primeBlock_disjoint (Finset.mem_Icc.mp hj₁).1 hlt hT1
      · exact (primeBlock_disjoint (Finset.mem_Icc.mp hj₂).1 hlt hT1).symm
  set P_J := (Finset.Icc 1 ⌊T ^ kirilaAlpha J T⌋₊).filter Nat.Prime
  have hP_J_eq : (Finset.Icc 1 J).biUnion (primeBlock · T) = P_J := by
    rw [biUnion_primeBlock_eq J hT1]
    ext p; simp only [P_J, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
    exact ⟨fun ⟨h2, hp⟩ ↦ ⟨⟨hp.one_lt.le, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨h2, hp⟩⟩
  have hP_J_prime : ∀ p ∈ P_J, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hmert := (abs_le.mp
    (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hT_x)).1
  have hlog_alpha : 0 < kirilaAlpha J T * Real.log T := by
    rw [← Real.log_rpow hT_pos]; exact Real.log_pos (by linarith)
  have heuler_ge : Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4) *
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2) ≤
      ∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := by
    rw [← Finset.prod_biUnion hdisj_pb, hP_J_eq]
    have hprod_exp : Real.exp (k ^ 2 * ∑ p ∈ P_J, (1 / (p : ℝ)) -
          (k ^ 4 / 2) * ∑ p ∈ P_J, (1 / (p : ℝ) ^ 2)) ≤
        ∏ p ∈ P_J, (1 + k ^ 2 / (p : ℝ)) := by
      calc Real.exp (k ^ 2 * ∑ p ∈ P_J, (1 / (p : ℝ)) -
              (k ^ 4 / 2) * ∑ p ∈ P_J, (1 / (p : ℝ) ^ 2))
          = ∏ p ∈ P_J, Real.exp (k ^ 2 / (p : ℝ) - (k ^ 2 / (p : ℝ)) ^ 2 / 2) := by
            rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∏ p ∈ P_J, (1 + k ^ 2 / (p : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p _ ↦
              one_add_ge_exp_sub_half_sq (by positivity)
    have hsum1_ge : Real.log (kirilaAlpha J T * Real.log T) +
          (EulerProduct.meisselMertensConstant - 1) ≤ ∑ p ∈ P_J, (1 / (p : ℝ)) := by
      rw [← Real.log_rpow hT_pos]; linarith
    have hsum2_le := sum_prime_one_div_sq_le_two hP_J_prime
    have hexp_ge : k ^ 2 * Real.log (kirilaAlpha J T * Real.log T) +
          k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4 ≤
        k ^ 2 * ∑ p ∈ P_J, (1 / (p : ℝ)) - (k ^ 4 / 2) * ∑ p ∈ P_J, (1 / (p : ℝ) ^ 2) := by
      nlinarith [sq_nonneg k, sq_nonneg (k ^ 2)]
    calc Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4) *
            (kirilaAlpha J T * Real.log T) ^ (k ^ 2)
        = Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4) *
            Real.exp (Real.log (kirilaAlpha J T * Real.log T) * k ^ 2) := by
          rw [Real.rpow_def_of_pos hlog_alpha]
      _ = Real.exp (k ^ 2 * Real.log (kirilaAlpha J T * Real.log T) +
            k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (k ^ 2 * ∑ p ∈ P_J, (1 / (p : ℝ)) -
            (k ^ 4 / 2) * ∑ p ∈ P_J, (1 / (p : ℝ) ^ 2)) := Real.exp_le_exp.mpr hexp_ge
      _ ≤ ∏ p ∈ P_J, (1 + k ^ 2 / (p : ℝ)) := hprod_exp
  calc (1 / 2 : ℝ) * Real.exp (-2 + k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4) *
        (kirilaAlpha J T * Real.log T) ^ (k ^ 2)
      = ((1 / 2 : ℝ) * Real.exp (-2)) *
          (Real.exp (k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4) *
            (kirilaAlpha J T * Real.log T) ^ (k ^ 2)) := by
        rw [show -2 + k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4 =
            -2 + (k ^ 2 * (EulerProduct.meisselMertensConstant - 1) - k ^ 4) by ring, Real.exp_add]
        ring
    _ ≤ (∏ j ∈ Finset.Icc 1 J, (1 - eps j)) *
          (∏ j ∈ Finset.Icc 1 J, ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) :=
        mul_le_mul hpref_ge heuler_ge
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hlog_alpha.le _))
          (Finset.prod_nonneg fun j hj ↦ by linarith [heps_half j hj])
    _ ≤ sigmaZero := hprod_ge

end Papers.arxiv_2106_03057

