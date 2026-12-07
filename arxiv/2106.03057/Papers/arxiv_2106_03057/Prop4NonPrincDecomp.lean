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
public import PaperLib.NumberTheory.DirichletCharacter.NonPrincipalKernel
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
public import PaperLib.NumberTheory.Analytic.PolyaVinogradov

import Papers.arxiv_2106_03057.Prop4LogSums
import Papers.arxiv_2106_03057.Prop4SinglePrime
import PaperLib.NumberTheory.DirichletCharacter.GaussSum
import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Non-Principal Character Error Decomposition for Proposition 3.4

This module formalizes the outer factorization, multiplicative/Euler-product coefficient bounds,
and hyperbola-plus-character decomposition (`nonPrincipalErrSum_le_outer`,
`nonPrincipalInnerSum_norm_le`) for the non-principal off-diagonal exponential-sum remainder in
Proposition 3.4 of Peng Gao's paper *Sharp lower bounds for moments of
$\zeta'(\rho)$* (`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`, Subsection 3.7), under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction ArithmeticFunction.Moebius DirichletCharacter
open RiemannZeta.DerivativeMoments

/-! ## Section 1: Non-Principal Error Sum and Outer Factorization -/

/-- Non-principal off-diagonal exponential-sum remainder from the Milinovich–Ng formula. -/
noncomputable def nonPrincipalErrSum (M : ℕ) (k T : ℝ) (N_len : ℕ) : ℝ :=
  ‖∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
    ((∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
        (shortCoeff M k T (k - 1) (d * L) : ℂ) * (shortCoeff M k T k (d * N₀) : ℂ) /
          (d : ℂ)) / (L : ℂ)) *
      ∑ x ∈ Finset.Icc 1 ⌊(L : ℝ) * T / (2 * Real.pi * (N₀ : ℝ))⌋₊, (convLamLog x : ℂ) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x * N₀ : ℕ) : ℂ) / (L : ℂ)) -
          (ZMod.intRamanujanSum L (x : ℤ) : ℂ) / (L.totient : ℂ))‖

/-- Definitional unfolding of `nonPrincipalErrSum`. -/
theorem nonPrincipalErrSum_def (M : ℕ) (k T : ℝ) (N_len : ℕ) :
    nonPrincipalErrSum M k T N_len =
      ‖∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        ((∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) * (shortCoeff M k T k (d * N₀) : ℂ) /
              (d : ℂ)) / (L : ℂ)) *
          ∑ x ∈ Finset.Icc 1 ⌊(L : ℝ) * T / (2 * Real.pi * (N₀ : ℝ))⌋₊, (convLamLog x : ℂ) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x * N₀ : ℕ) : ℂ) / (L : ℂ)) -
              (ZMod.intRamanujanSum L (x : ℤ) : ℂ) / (L.totient : ℂ))‖ := by rfl

/-- Rewrites `nonPrincipalErrSum` in terms of
`PaperLib.DirichletCharacter.nonPrincipalExpKernel`. -/
theorem nonPrincipalErrSum_eq_expKernel (M : ℕ) (k T : ℝ) (N_len : ℕ) :
    nonPrincipalErrSum M k T N_len =
      ‖∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        ((∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
            (shortCoeff M k T (k - 1) (d * L) : ℂ) * (shortCoeff M k T k (d * N₀) : ℂ) /
              (d : ℂ)) / (L : ℂ)) *
          ∑ x ∈ Finset.Icc 1 ⌊(L : ℝ) * T / (2 * Real.pi * (N₀ : ℝ))⌋₊,
            (convLamLog x : ℂ) *
              PaperLib.DirichletCharacter.nonPrincipalExpKernel L N₀ x‖ := by
  rw [nonPrincipalErrSum_def]
  congr 1
  refine Finset.sum_congr rfl fun L hL ↦ Finset.sum_congr rfl fun N₀ hN₀ ↦ ?_
  have hL1 : 1 ≤ L := by have := (Finset.mem_Icc.mp hL).1; omega
  have hcop : Nat.Coprime L N₀ := (Finset.mem_filter.mp hN₀).2
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PaperLib.DirichletCharacter.nonPrincipalExpKernel_eq_exp_sub_ramanujanSum hL1 hcop]

/-- Inner `(Λ * log)`-weighted exponential-minus-Ramanujan sum of length `X`. -/
noncomputable def nonPrincipalInnerSum (L N₀ : ℕ) (X : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 ⌊X⌋₊, (convLamLog x : ℂ) *
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x * N₀ : ℕ) : ℂ) / (L : ℂ)) -
      (ZMod.intRamanujanSum L (x : ℤ) : ℂ) / (L.totient : ℂ))

/-- Definitional unfolding of `nonPrincipalInnerSum`. -/
theorem nonPrincipalInnerSum_def (L N₀ : ℕ) (X : ℝ) :
    nonPrincipalInnerSum L N₀ X =
      ∑ x ∈ Finset.Icc 1 ⌊X⌋₊, (convLamLog x : ℂ) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x * N₀ : ℕ) : ℂ) / (L : ℂ)) -
          (ZMod.intRamanujanSum L (x : ℤ) : ℂ) / (L.totient : ℂ)) := by rfl

/-- Outer triangle-inequality factorization of `nonPrincipalErrSum`. -/
theorem nonPrincipalErrSum_le_outer (M : ℕ) {k T : ℝ} (hT : 1 < T) (_hk : 0 < k) (N_len : ℕ) :
    nonPrincipalErrSum M k T N_len ≤
      (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)) *
        ∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
          (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
            ‖nonPrincipalInnerSum L N₀ ((L : ℝ) * T / (2 * Real.pi * (N₀ : ℝ)))‖ := by
  set D := ∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)
  rw [nonPrincipalErrSum_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L hL ↦ (norm_sum_le _ _).trans ?_)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun N₀ hN₀ ↦ ?_
  have hL0 : L ≠ 0 := by have := (Finset.mem_Icc.mp hL).1; omega
  have hN0 : N₀ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN₀).1).1; omega
  have hinner : ‖∑ d ∈ Finset.Icc 1 (min (N_len / L) (N_len / N₀)),
        (shortCoeff M k T (k - 1) (d * L) : ℂ) * (shortCoeff M k T k (d * N₀) : ℂ) / (d : ℂ)‖ ≤
      D * (|freeCoeff (k - 1) L| * |freeCoeff k N₀|) := by
    have hsub : Finset.Icc 1 (min (N_len / L) (N_len / N₀)) ⊆ Finset.Icc 1 N_len :=
      Finset.Icc_subset_Icc_right ((min_le_left _ _).trans (Nat.div_le_self N_len L))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d hd ↦ ?_).trans
      ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity))))
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := (abs_shortCoeff_le_abs_freeCoeff M (k := k) hT (k - 1) (d * L)).trans
      (abs_freeCoeff_mul_le (k - 1) hd0 hL0)
    have h2 := (abs_shortCoeff_le_abs_freeCoeff M (k := k) hT k (d * N₀)).trans
      (abs_freeCoeff_mul_le k hd0 hN0)
    exact (div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [norm_mul, norm_div, Complex.norm_natCast, ← nonPrincipalInnerSum_def]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hinner (Nat.cast_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

/-! ## Section 2: Arithmetic and Euler-Product Coefficient Bounds -/

private lemma Icc_subset_boxFinset (N : ℕ) :
    Finset.Icc 1 N ⊆ boxFinset ((Finset.Icc 1 N).filter Nat.Prime) (Nat.log 2 N + 1) := by
  have hP : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p.Prime :=
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  intro n hn; obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  refine (mem_boxFinset_iff hP).mpr ⟨by omega, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le,
      (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnN⟩, hpr⟩
  · have h2e : 2 ^ n.factorization p ≤ N :=
      ((Nat.pow_le_pow_left (hP p hp).two_le _).trans
        (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p))).trans hnN
    by_contra hgt
    have hlt : N < 2 ^ n.factorization p := (Nat.lt_pow_succ_log_self one_lt_two N).trans_le
      (Nat.pow_le_pow_right two_pos (by omega))
    omega

private lemma factor_pow_cardFactors_abs_freeCoeff_div {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (c α : ℝ) {n : ℕ} (hn0 : n ≠ 0) (hnP : ∀ p ∈ n.primeFactors, p ∈ P) :
    c ^ ArithmeticFunction.cardFactors n * |freeCoeff α n| / (n : ℝ) =
      ∏ p ∈ P, (c * |α| / (p : ℝ)) ^ n.factorization p / ((n.factorization p).factorial : ℝ) := by
  have hn_eq : n = ∏ p ∈ P, p ^ n.factorization p := by
    rw [← Finset.prod_subset hnP fun q _ hqn ↦ by
      simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]]
    simpa [Finsupp.prod,
      Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn0).symm
  have hOm : ArithmeticFunction.cardFactors n = ∑ p ∈ P, n.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    exact Finset.sum_subset hnP fun q _ hqn ↦
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  have hcop : (P : Set ℕ).Pairwise (fun p q ↦ Nat.Coprime (p ^ n.factorization p)
      (q ^ n.factorization q)) := fun p hp q hq hne ↦
    ((hP p hp).coprime_iff_not_dvd.mpr fun hd ↦ hne
      (((Nat.dvd_prime (hP q hq)).mp hd).resolve_left (hP p hp).ne_one)).pow _ _
  have hfc : |freeCoeff α n| = ∏ p ∈ P, |α| ^ n.factorization p /
      ((n.factorization p).factorial : ℝ) := by
    nth_rw 1 [hn_eq, freeCoeff_prod_of_pairwiseCoprime _ _ _ hcop, Finset.abs_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have ha : |((n.factorization p).factorial : ℝ)| = (n.factorization p).factorial :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [freeCoeff_prime_pow α (hP p hp), abs_div, abs_pow, ha]
  have hn_cast : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
    nth_rw 1 [hn_eq, Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.cast_pow]
  rw [hOm, ← Finset.prod_pow_eq_pow_sum, hfc, hn_cast, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [div_pow, mul_pow]; ring

private lemma sum_Icc_pow_cardFactors_abs_freeCoeff_div_le (c α : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, c ^ ArithmeticFunction.cardFactors n * |freeCoeff α n| / (n : ℝ) ≤
      Real.exp (c * |α| * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p) := by
  set P := (Finset.Icc 1 N).filter Nat.Prime; set K := Nat.log 2 N + 1
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  let f : ℕ → ℕ → ℝ := fun p e ↦ (c * |α| / (p : ℝ)) ^ e / (e.factorial : ℝ)
  calc _ ≤ ∑ n ∈ boxFinset P K, c ^ ArithmeticFunction.cardFactors n * |freeCoeff α n| / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_boxFinset N) fun _ _ _ ↦ by positivity
    _ = ∑ n ∈ boxFinset P K, ∏ p ∈ P, f p (n.factorization p) :=
        Finset.sum_congr rfl fun n hn ↦ by
          obtain ⟨hn0, hnP, _⟩ := (mem_boxFinset_iff hP).mp hn
          exact factor_pow_cardFactors_abs_freeCoeff_div hP c α hn0 hnP
    _ = ∏ p ∈ P, ∑ e ∈ Finset.range (K + 1), f p e := sum_boxFinset_prod_eq hP K f
    _ ≤ ∏ p ∈ P, Real.exp (c * |α| / (p : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun _ _ ↦
          Real.sum_le_exp_of_nonneg (by positivity) (K + 1)
    _ = Real.exp (c * |α| * ∑ p ∈ P, (1 : ℝ) / p) := by
        rw [← Real.exp_sum, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Euler-product upper bound on `∑_{1 ≤ n ≤ N} |freeCoeff α n| / n`. -/
theorem sum_Icc_abs_freeCoeff_div_le (α : ℝ) {N : ℕ} (_hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, |freeCoeff α n| / (n : ℝ) ≤
      Real.exp (|α| * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p) := by
  simpa only [one_pow, one_mul] using
    sum_Icc_pow_cardFactors_abs_freeCoeff_div_le 1 α zero_le_one N

/-- Euler-product upper bound on `∑_{1 ≤ n ≤ N} 2^{ω(n)} |freeCoeff α n| / n`. -/
theorem sum_Icc_two_pow_omega_abs_freeCoeff_div_le (α : ℝ) {N : ℕ} (_hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ n.primeFactors.card * |freeCoeff α n| / (n : ℝ) ≤
      Real.exp (2 * |α| * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p) := by
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
    (sum_Icc_pow_cardFactors_abs_freeCoeff_div_le 2 α zero_le_two N)
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have hle : n.primeFactors.card ≤ ArithmeticFunction.cardFactors n := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hn0 (Nat.dvd_of_mem_primeFactors hp)
  gcongr; exact one_le_two

/-- Euler-product upper bound on `∑_{1 ≤ d ≤ N} |freeCoeff (k - 1) d| |freeCoeff k d| / d`. -/
theorem sum_Icc_abs_freeCoeff_mul_div_le {k : ℝ} (hk : 0 < k) {N : ℕ} (_hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ) ≤
      Real.exp ((|k - 1| * k) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p) := by
  set P := (Finset.Icc 1 N).filter Nat.Prime; set K := Nat.log 2 N + 1
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have h1_mem : 1 ∈ boxFinset P K :=
    (mem_boxFinset_iff hP).mpr ⟨one_ne_zero, by simp, fun p _ ↦ by simp⟩
  have hsec_ge : (1 : ℝ) ≤ ∑ n ∈ boxFinset P K,
      (0 : ℝ) ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ) :=
    (Finset.single_le_sum (fun n _ ↦ div_nonneg (mul_nonneg (by positivity)
      (freeCoeff_nonneg_of_nonneg hk.le n)) (Nat.cast_nonneg _)) h1_mem).trans_eq'
      (by simp [freeCoeff_one])
  have hnn : ∀ d, 0 ≤ (1 : ℝ) ^ ArithmeticFunction.cardFactors d * |freeCoeff (k - 1) d| *
      freeCoeff k d / (d : ℝ) := fun d ↦
    div_nonneg (mul_nonneg (by positivity) (freeCoeff_nonneg_of_nonneg hk.le d)) (Nat.cast_nonneg _)
  calc _ = ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) ^ ArithmeticFunction.cardFactors d *
            |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) :=
          Finset.sum_congr rfl fun d _ ↦ by
            rw [one_pow, one_mul, abs_of_nonneg (freeCoeff_nonneg_of_nonneg hk.le d)]
    _ ≤ ∑ d ∈ boxFinset P K, (1 : ℝ) ^ ArithmeticFunction.cardFactors d *
          |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_boxFinset N) fun d _ _ ↦ hnn d
    _ ≤ _ * ∑ n ∈ boxFinset P K,
          (0 : ℝ) ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ) :=
        le_mul_of_one_le_right (Finset.sum_nonneg fun d _ ↦ hnn d) hsec_ge
    _ ≤ Real.exp ((1 * |k - 1| * k + 0 * k) * ∑ p ∈ P, (1 / (p : ℝ))) :=
        sum_smooth_box_tail_bound hP K hk 1 0 zero_le_one le_rfl
    _ = _ := by ring_nf

/-- Elementary totient ratio bound `r / φ(r) ≤ 2^{ω(r)}` for `1 ≤ r`. -/
theorem nat_div_totient_le_two_pow_omega {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) / (r.totient : ℝ) ≤ (2 : ℝ) ^ r.primeFactors.card := by
  have hprod : ∏ p ∈ r.primeFactors, p ≤
    2 ^ r.primeFactors.card * ∏ p ∈ r.primeFactors, (p - 1) := by
    rw [← Finset.prod_const 2, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun p hp ↦ by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hpos : 0 < ∏ p ∈ r.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp ↦ by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hnat : r ≤ r.totient * 2 ^ r.primeFactors.card := Nat.le_of_mul_le_mul_right (by
    rw [← Nat.totient_mul_prod_primeFactors r, mul_assoc]
    exact Nat.mul_le_mul_left r.totient hprod) hpos
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)), mul_comm]; exact_mod_cast hnat

/-- Supermultiplicativity `φ(m) * φ(q) ≤ φ(m * q)` of Euler's totient function. -/
theorem totient_mul_ge_mul_totient (m q : ℕ) : m.totient * q.totient ≤ (m * q).totient := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne q 0 with rfl | _hq; · simp
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left q
    (Nat.pos_of_ne_zero hm)))
  rw [Nat.totient_gcd_mul_totient_mul m q, mul_comm (m.totient * q.totient) (m.gcd q)]
  exact Nat.mul_le_mul_right _ (Nat.totient_le (m.gcd q))

/-- Asymptotic subpolynomial bound `|freeCoeff (k - 1) q| ≤ q^{1/4}` for all `q ≥ Q₀`. -/
theorem exists_q0_freeCoeff_rpow_le (k : ℝ) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → |freeCoeff (k - 1) q| ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hω⟩ := exists_card_primeFactors_le_div_log_log
  set L₀ : ℝ := max 1 (8 * |k - 1| * (1 + C))
  set Q₀ : ℕ := max 3 ⌈Real.exp (Real.exp L₀)⌉₊
  refine ⟨Q₀, le_trans (by norm_num) (le_max_left _ _), fun q hq ↦ ?_⟩
  have hq3 : 3 ≤ q := (le_max_left _ _).trans hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hlogq : Real.exp L₀ ≤ Real.log (q : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hq)))
  have hlogq_pos : 0 < Real.log (q : ℝ) := (Real.exp_pos L₀).trans_le hlogq
  have hllq : L₀ ≤ Real.log (Real.log (q : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogq
  have hllq1 : 1 ≤ Real.log (Real.log (q : ℝ)) := (le_max_left _ _).trans hllq
  have h2pow : (2 : ℝ) ^ (-(ArithmeticFunction.cardFactors q : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_le_one_of_one_le₀ (by rw [Real.rpow_natCast]; exact one_le_pow₀ one_le_two)
  have hω_le : (q.primeFactors.card : ℝ) ≤
      Real.log (q : ℝ) / Real.log (Real.log (q : ℝ)) * (1 + C) :=
    (hω q hq3).trans (mul_le_mul_of_nonneg_left (by linarith [div_le_self hC.le hllq1])
      (by positivity))
  have hexp_arg : 2 * |k - 1| * (q.primeFactors.card : ℝ) ≤ (1 / 4 : ℝ) * Real.log (q : ℝ) := by
    have hratio : 2 * |k - 1| * (1 + C) / Real.log (Real.log (q : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (zero_lt_one.trans_le hllq1)]; linarith [le_max_right 1 (8 * |k - 1| * (1 +
        C))]
    exact ((mul_le_mul_of_nonneg_left hω_le (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hratio hlogq_pos.le)
  calc |freeCoeff (k - 1) q|
      ≤ (2 : ℝ) ^ (-(ArithmeticFunction.cardFactors q : ℝ)) *
          Real.exp (2 * |k - 1| * (q.primeFactors.card : ℝ)) :=
            abs_freeCoeff_le_two_neg_exp (by omega)
    _ ≤ 1 * Real.exp (2 * |k - 1| * (q.primeFactors.card : ℝ)) :=
        mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le
    _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (q : ℝ)) := by
      rw [one_mul]; exact Real.exp_le_exp.mpr hexp_arg
    _ = (q : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hq_pos, mul_comm]

/-! ## Section 3: Hyperbola Split and Primitive Character Reduction -/

private noncomputable def nonPrincKernel (L N₀ x : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x * N₀ : ℕ) : ℂ) / (L : ℂ)) -
    (ZMod.intRamanujanSum L (x : ℤ) : ℂ) / (L.totient : ℂ)

private lemma nonPrincKernel_def (L N₀ x : ℕ) :
    nonPrincKernel L N₀ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x * N₀ : ℕ) : ℂ) / (L : ℂ)) -
        (ZMod.intRamanujanSum L (x : ℤ) : ℂ) / (L.totient : ℂ) := rfl

private lemma exp_eq_stdExp_div (L N₀ x : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x * N₀ : ℕ) : ℂ) / (L : ℂ)) =
      CircleMethod.stdExp (((x * N₀ : ℕ) : ℝ) / (L : ℝ)) := by
  rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring

private lemma norm_nonPrincKernel_le {L : ℕ} (hL : 2 ≤ L) (N₀ x : ℕ) :
    ‖nonPrincKernel L N₀ x‖ ≤ 2 := by
  have : NeZero L := ⟨by omega⟩
  rw [nonPrincKernel_def, exp_eq_stdExp_div]
  refine (norm_sub_le _ _).trans ?_
  rw [CircleMethod.norm_stdExp, norm_div, ← ZMod.ramanujanSum_natCast_eq_intRamanujanSum L x,
    ZMod.ramanujanSum_eq_sum_units, Complex.norm_natCast]
  have hram : ‖∑ u : (ZMod L)ˣ, ZMod.stdAddChar ((x : ZMod L) * (u : ZMod L))‖ ≤
    (L.totient : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hunit : ∀ u : (ZMod L)ˣ, ‖ZMod.stdAddChar ((x : ZMod L) * (u : ZMod L))‖ = 1 := fun u ↦ by
      have hz := CircleMethod.stdExp_div_eq_stdAddChar (q := L)
        (((x : ZMod L) * (u : ZMod L)).val : ℤ)
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
      rw [← hz, CircleMethod.norm_stdExp]
    simp_rw [hunit]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  linarith [(div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))).mpr hram]

private lemma nonPrincipalInnerSum_eq_hyperbola (L N₀ : ℕ) {X : ℝ} (hX : 4 ≤ X) :
    nonPrincipalInnerSum L N₀ X =
      (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (Λ a : ℂ) *
        ∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊, (Real.log (b : ℝ) : ℂ) * nonPrincKernel L N₀ (a * b)) +
      (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (Real.log (b : ℝ) : ℂ) *
        ∑ a ∈ Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊,
          (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)) := by
  set S := ⌊Real.sqrt X⌋₊; set M := ⌊X⌋₊; have hX0 : 0 ≤ X := by linarith
  have hS_sq : ∀ {a b : ℕ}, S < a → a * b ≤ M → b ≤ S := fun {a b} ha hab ↦ by
    by_contra hgt
    have ha' : Real.sqrt X < (a : ℝ) :=
      (Nat.lt_floor_add_one (Real.sqrt X)).trans_le (by exact_mod_cast ha)
    have hb' : Real.sqrt X < (b : ℝ) :=
      (Nat.lt_floor_add_one (Real.sqrt X)).trans_le (by exact_mod_cast (show S + 1 ≤ b by omega))
    have hle : ((a * b : ℕ) : ℝ) ≤ X := (Nat.cast_le.mpr hab).trans (Nat.floor_le hX0)
    rw [Nat.cast_mul] at hle; nlinarith [Real.mul_self_sqrt hX0, Real.sqrt_nonneg X]
  have hdiv_iff : ∀ {a b : ℕ}, 1 ≤ a → (a * b ≤ M ↔ b ≤ ⌊X / (a : ℝ)⌋₊) := fun {a b} ha ↦ by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    rw [Nat.le_floor_iff hX0, Nat.le_floor_iff (div_nonneg hX0 ha_pos.le), le_div_iff₀' ha_pos,
      Nat.cast_mul]
  let P_all : Finset (ℕ × ℕ) := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab ↦ ab.1 * ab.2 ≤ M)
  have hlhs : nonPrincipalInnerSum L N₀ X =
      ∑ ab ∈ P_all,
        (Λ ab.1 : ℂ) * (Real.log (ab.2 : ℝ) : ℂ) * nonPrincKernel L N₀ (ab.1 * ab.2) := by
    rw [nonPrincipalInnerSum_def]
    simp_rw [convLamLog_def, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
      ← nonPrincKernel_def]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.1 / x.2)) ?_ ?_ ?_ (fun ⟨x, a⟩ hxa ↦ by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hxa).2)])
    · rintro ⟨x, a⟩ hxa; obtain ⟨hx, ha⟩ := Finset.mem_sigma.mp hxa
      obtain ⟨hx1, hxM⟩ := Finset.mem_Icc.mp hx; have hdvd := Nat.dvd_of_mem_divisors ha
      have ha_pos := Nat.pos_of_dvd_of_pos hdvd hx1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha_pos, (Nat.le_of_dvd hx1 hdvd).trans hxM⟩,
         Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx1 hdvd) ha_pos,
           (Nat.div_le_self x a).trans hxM⟩⟩, (Nat.mul_div_cancel' hdvd).symm ▸ hxM⟩
    · rintro ⟨x₁, a₁⟩ h1 ⟨x₂, a₂⟩ h2 heq
      have hfst : a₁ = a₂ := congrArg Prod.fst heq
      have hsnd : x₁ / a₁ = x₂ / a₂ := congrArg Prod.snd heq
      have hd1 : a₁ ∣ x₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h1).2
      have hd2 : a₂ ∣ x₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h2).2
      have hx : x₁ = x₂ := by rw [← Nat.mul_div_cancel' hd1, hsnd, hfst, Nat.mul_div_cancel' hd2]
      exact Sigma.ext hx (heq_of_eq hfst)
    · rintro ⟨a, b⟩ hab; obtain ⟨hprod, hmul⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
      have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1
      exact ⟨⟨a * b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1, hmul⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right a b, (Nat.mul_pos ha1 hb1).ne'⟩⟩,
        Prod.ext rfl (Nat.mul_div_cancel_left b ha1)⟩
  have hpartA : ∑ ab ∈ P_all.filter (fun ab ↦ ab.1 ≤ S),
        (Λ ab.1 : ℂ) * (Real.log (ab.2 : ℝ) : ℂ) * nonPrincKernel L N₀ (ab.1 * ab.2) =
      ∑ a ∈ Finset.Icc 1 S, (Λ a : ℂ) *
        ∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊,
          (Real.log (b : ℝ) : ℂ) * nonPrincKernel L N₀ (a * b) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ab _ ↦ ⟨ab.1, ab.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨a, b⟩ hab; obtain ⟨hP, haS⟩ := Finset.mem_filter.mp hab
      obtain ⟨hprod, hmul⟩ := Finset.mem_filter.mp hP; obtain ⟨ha, hb⟩ :=
        Finset.mem_product.mp hprod
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, haS⟩,
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, (hdiv_iff (Finset.mem_Icc.mp ha).1).mp hmul⟩⟩
    · rintro ⟨_, _⟩ _ ⟨_,
      _⟩ _ h; exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (by cases h; rfl))
    · rintro ⟨a, b⟩ hab; obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hab
      have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1
      have hmul : a * b ≤ M := (hdiv_iff ha1).mpr (Finset.mem_Icc.mp hb).2
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, (Nat.le_mul_of_pos_right a hb1).trans hmul⟩,
         Finset.mem_Icc.mpr ⟨hb1, (Nat.le_mul_of_pos_left b ha1).trans hmul⟩⟩, hmul⟩,
        (Finset.mem_Icc.mp ha).2⟩, rfl⟩
  have hpartB : ∑ ab ∈ P_all.filter (fun ab ↦ ¬ ab.1 ≤ S),
        (Λ ab.1 : ℂ) * (Real.log (ab.2 : ℝ) : ℂ) * nonPrincKernel L N₀ (ab.1 * ab.2) =
      ∑ b ∈ Finset.Icc 1 S, (Real.log (b : ℝ) : ℂ) *
        ∑ a ∈ Finset.Ioc S ⌊X / (b : ℝ)⌋₊, (Λ a : ℂ) * nonPrincKernel L N₀ (a * b) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ab _ ↦ ⟨ab.2, ab.1⟩) ?_ ?_ ?_ (fun _ _ ↦ by ring)
    · rintro ⟨a, b⟩ hab; obtain ⟨hP, haS⟩ := Finset.mem_filter.mp hab
      obtain ⟨hprod, hmul⟩ := Finset.mem_filter.mp hP
      have hb1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hS_sq (not_le.mp haS) hmul⟩,
        Finset.mem_Ioc.mpr ⟨not_le.mp haS, (hdiv_iff hb1).mp (mul_comm a b ▸ hmul)⟩⟩
    · rintro ⟨_, _⟩ _ ⟨_,
      _⟩ _ h; exact Prod.ext (eq_of_heq (by cases h; rfl)) (congrArg Sigma.fst h)
    · rintro ⟨b, a⟩ hba; obtain ⟨hb, ha⟩ := Finset.mem_sigma.mp hba
      have hb1 := (Finset.mem_Icc.mp hb).1; have haS := (Finset.mem_Ioc.mp ha).1
      have ha1 : 1 ≤ a := Nat.succ_le_of_lt ((Nat.zero_le S).trans_lt haS)
      have hmul : a * b ≤ M := mul_comm b a ▸ (hdiv_iff hb1).mpr (Finset.mem_Ioc.mp ha).2
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, (Nat.le_mul_of_pos_right a hb1).trans hmul⟩,
         Finset.mem_Icc.mpr ⟨hb1, (Nat.le_mul_of_pos_left b ha1).trans hmul⟩⟩, hmul⟩,
        not_le.mpr haS⟩, rfl⟩
  rw [hlhs, ← Finset.sum_filter_add_sum_filter_not P_all (fun ab ↦ ab.1 ≤ S), hpartA, hpartB]

private lemma inv_le_distInt_div_of_not_dvd {L m : ℕ} (hL : 2 ≤ L) (hnd : ¬ L ∣ m) :
    (1 : ℝ) / (L : ℝ) ≤ Real.distInt ((m : ℝ) / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  obtain ⟨r, hr⟩ := Real.exists_int_distInt_eq ((m : ℝ) / (L : ℝ))
  rw [hr, show (m : ℝ) / (L : ℝ) - (r : ℝ) = (((m : ℤ) - r * (L : ℤ) : ℤ) : ℝ) / (L : ℝ) by
    push_cast; field_simp, abs_div, abs_of_pos hL_pos]
  refine div_le_div_of_nonneg_right ?_ hL_pos.le
  exact_mod_cast Int.one_le_abs (fun h0 ↦ hnd <| Int.ofNat_dvd.mp ⟨r, by linarith⟩)

private lemma norm_pieceA_le {L N₀ : ℕ} (hL : 2 ≤ L) (hcop : Nat.Coprime L N₀)
    {X : ℝ} (hX : 4 ≤ X) :
    ‖∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (Λ a : ℂ) *
      ∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊, (Real.log (b : ℝ) : ℂ) * nonPrincKernel L N₀ (a * b)‖ ≤
      2 * (L : ℝ) * (Real.log X) ^ 2 * Real.sqrt X := by
  have : NeZero L := ⟨by omega⟩
  have hX_pos : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hinner : ∀ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
      ‖∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊, (Real.log (b : ℝ) : ℂ) * nonPrincKernel L N₀ (a * b)‖ ≤
        2 * (L : ℝ) * Real.log X := fun a ha ↦ by
    obtain ⟨ha1, haS⟩ := Finset.mem_Icc.mp ha
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    have ha_le : (a : ℝ) ≤ Real.sqrt X :=
      (Nat.cast_le.mpr haS).trans (Nat.floor_le (Real.sqrt_nonneg X))
    have hY1 : 1 ≤ X / (a : ℝ) := (one_le_div ha_pos).mpr <|
      ha_le.trans (by nlinarith [Real.mul_self_sqrt hX_pos.le, Real.sqrt_nonneg X])
    have hlogY : Real.log (X / (a : ℝ)) ≤ Real.log X :=
      Real.log_le_log (by linarith) (div_le_self hX_pos.le (by exact_mod_cast ha1))
    by_cases hLa : L ∣ a
    · have hzero : ∀ b : ℕ, nonPrincKernel L N₀ (a * b) = 0 := fun b ↦ by
        obtain ⟨q, rfl⟩ := hLa; rw [nonPrincKernel_def, exp_eq_stdExp_div]
        have h1 : CircleMethod.stdExp ((((L * q * b * N₀ : ℕ) : ℝ)) / (L : ℝ)) = 1 := by
          rw [show (((L * q * b * N₀ : ℕ) : ℝ)) / (L : ℝ) = ((q * b * N₀ : ℕ) : ℝ) by
            push_cast; field_simp [show (L : ℝ) ≠
              0 by positivity]]; exact CircleMethod.stdExp_natCast _
        have h2 : (ZMod.intRamanujanSum L ((L * q * b : ℕ) : ℤ) : ℂ) = (L.totient : ℂ) := by
          rw [← ZMod.ramanujanSum_natCast_eq_intRamanujanSum L (L * q * b),
            show ((L * q * b : ℕ) : ZMod L) = 0 by push_cast; simp, ZMod.ramanujanSum_zero]
        rw [h1, h2, div_self (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'), sub_self]
      simp only [hzero, mul_zero, Finset.sum_const_zero, norm_zero]; positivity
    · have hbd_exp : ∀ m : ℕ, ¬ L ∣ m →
          ‖∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊,
            (Real.log (b : ℝ) : ℂ) * CircleMethod.stdExp ((b : ℝ) * ((m : ℝ) / (L : ℝ)))‖ ≤
            (L : ℝ) * Real.log X := fun m hm ↦ by
        have hd := inv_le_distInt_div_of_not_dvd hL hm
        have hd_pos : 0 < Real.distInt ((m : ℝ) / (L : ℝ)) := lt_of_lt_of_le (by positivity) hd
        have hcap : Real.expSumCap (X / (a : ℝ)) ((m : ℝ) / (L : ℝ)) ≤ (L : ℝ) :=
          (Real.expSumCap_le_inv_distInt hd_pos).trans
            (by rw [inv_le_comm₀ hd_pos (by positivity)]; simpa [one_div] using hd)
        exact (CircleMethod.norm_sum_Icc_log_mul_stdExp_le hY1 ((m : ℝ) / (L : ℝ))).trans
          ((mul_le_mul hlogY hcap (Real.expSumCap_nonneg (by linarith) _) hlogX).trans_eq
            (mul_comm _ _))
      have hsplit : (∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊,
            (Real.log (b : ℝ) : ℂ) * nonPrincKernel L N₀ (a * b)) =
          (∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊,
            (Real.log (b : ℝ)
              : ℂ) * CircleMethod.stdExp ((b : ℝ) * (((a * N₀ : ℕ) : ℝ) / (L : ℝ)))) -
          ((L.totient : ℂ)⁻¹ * ∑ u : (ZMod L)ˣ, ∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊,
            (Real.log (b : ℝ) : ℂ) *
              CircleMethod.stdExp ((b : ℝ) * (((a * u.val.val : ℕ) : ℝ) / (L : ℝ)))) := by
        simp_rw [nonPrincKernel_def, mul_sub, Finset.sum_sub_distrib, exp_eq_stdExp_div]
        congr 1
        · exact Finset.sum_congr rfl fun b _ ↦ by congr 2; push_cast; ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← ZMod.ramanujanSum_natCast_eq_intRamanujanSum L (a * b),
            ZMod.ramanujanSum_eq_sum_units, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hz : ZMod.stdAddChar (((a * b : ℕ) : ZMod L) * (u : ZMod L)) =
              CircleMethod.stdExp ((b : ℝ) * (((a * u.val.val : ℕ) : ℝ) / (L : ℝ))) := by
            have h1 :=
              (CircleMethod.stdExp_div_eq_stdAddChar (q := L) ((a * b * u.val.val : ℕ) : ℤ)).symm
            rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at h1
            rw [h1]; congr 1; push_cast; ring
          rw [hz]; ring
      have hterm1 := hbd_exp (a * N₀) (fun hd ↦ hLa (hcop.dvd_of_dvd_mul_right hd))
      have hterm2 : ‖(L.totient : ℂ)⁻¹ * ∑ u : (ZMod L)ˣ, ∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊,
            (Real.log (b : ℝ) : ℂ) *
              CircleMethod.stdExp ((b : ℝ) * (((a * u.val.val : ℕ) : ℝ) / (L : ℝ)))‖ ≤
            (L : ℝ) * Real.log X := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have htot_pos : (0 : ℝ) < L.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦
          hbd_exp (a * u.val.val) fun hd ↦ hLa <| ((ZMod.isUnit_iff_coprime u.val.val L).mp (by
            rw [ZMod.natCast_zmod_val]; exact u.isUnit)).symm.dvd_of_dvd_mul_right hd))
          (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
          inv_mul_cancel_left₀ htot_pos.ne']
      rw [hsplit]; exact (norm_sub_le _ _).trans (by linarith)
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, Real.log X * (2 * (L : ℝ) * Real.log X) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have ha_le : (a : ℝ) ≤ X := ((Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2).trans
          (Nat.floor_le (Real.sqrt_nonneg X))).trans
          (by nlinarith [Real.mul_self_sqrt hX_pos.le, Real.sqrt_nonneg X])
        exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
          (Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1) ha_le)) (hinner a ha) (norm_nonneg _) hlogX
    _ ≤ Real.sqrt X * (Real.log X * (2 * (L : ℝ) * Real.log X)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg X)) (by positivity)
    _ = _ := by ring

private lemma norm_pieceB_nonCoprime_le {L N₀ : ℕ} (hL : 2 ≤ L) {X : ℝ} (hX : 4 ≤ X) :
    ‖∑ b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (Real.log (b : ℝ) : ℂ) *
      ∑ a ∈ (Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊).filter (fun a ↦ ¬ a.Coprime L),
        (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)‖ ≤
      2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) *
        (Real.log X) ^ 2 * Real.sqrt X := by
  classical
  have hX_pos : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  set S_nc := (Finset.Icc 1 ⌊X⌋₊).filter (fun a ↦ ¬ a.Coprime L ∧ IsPrimePow a)
  have hS_sub : S_nc ⊆ (L.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 ⌊X⌋₊ + 1)).image
      (fun pe ↦ pe.1 ^ pe.2) := fun a ha ↦ by
    obtain ⟨haI, hnc, hpp⟩ := Finset.mem_filter.mp ha
    obtain ⟨p, e, hpr, he, rfl⟩ := (isPrimePow_nat_iff a).mp hpp
    have hpL : p ∣ L := by by_contra hnd; exact hnc ((hpr.coprime_iff_not_dvd.mpr hnd).pow_left e)
    have he_le : e ≤ Nat.log 2 ⌊X⌋₊ + 1 := by
      by_contra hgt
      have h2e : ⌊X⌋₊ < p ^ e := ((Nat.lt_pow_succ_log_self one_lt_two ⌊X⌋₊).trans_le
        (Nat.pow_le_pow_right two_pos (by omega))).trans_le (Nat.pow_le_pow_left hpr.two_le e)
      exact absurd (Finset.mem_Icc.mp haI).2 (not_le.mpr h2e)
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpL, by omega⟩, Finset.mem_Icc.mpr ⟨he, he_le⟩⟩, rfl⟩
  have hS_sum : ∑ a ∈ S_nc, Λ a ≤
      (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) * Real.log X := by
    have hcard : (S_nc.card : ℝ) ≤ (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) := by
      have h1 := (Finset.card_le_card hS_sub).trans Finset.card_image_le
      rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at h1; exact_mod_cast h1
    refine (Finset.sum_le_sum fun a ha ↦ ?_).trans
      ((by rw [Finset.sum_const, nsmul_eq_mul] : _ = (S_nc.card : ℝ) * Real.log X).le.trans
        (mul_le_mul_of_nonneg_right hcard hlogX))
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (Nat.cast_pos.mpr haI.1) ((Nat.cast_le.mpr haI.2).trans (Nat.floor_le hX_pos.le)))
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, Real.log X *
          (2 * ((L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) * Real.log X)) := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        obtain ⟨hb1, hbS⟩ := Finset.mem_Icc.mp hb
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_natCast_nonneg b)]
        have hb_le : (b : ℝ) ≤ X :=
          ((Nat.cast_le.mpr hbS).trans (Nat.floor_le (Real.sqrt_nonneg X))).trans
          (by nlinarith [Real.mul_self_sqrt hX_pos.le, Real.sqrt_nonneg X])
        have hsub' : ((Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊).filter
              (fun a ↦ ¬ a.Coprime L)).filter IsPrimePow ⊆ S_nc := fun a ha ↦ by
          obtain ⟨ha1, hpp⟩ := Finset.mem_filter.mp ha
          obtain ⟨haI, hnc⟩ := Finset.mem_filter.mp ha1
          have ha_pos : 1 ≤ a := by have := (Finset.mem_Ioc.mp haI).1; omega
          have hdiv_le : ⌊X / (b : ℝ)⌋₊ ≤ ⌊X⌋₊ :=
            Nat.floor_mono (div_le_self hX_pos.le (by exact_mod_cast hb1))
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨ha_pos, (Finset.mem_Ioc.mp haI).2.trans hdiv_le⟩, hnc, hpp⟩
        have hflt : ∑ a ∈ (Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊).filter
            (fun a ↦ ¬ a.Coprime L), Λ a ≤ ∑ a ∈ S_nc, Λ a := by
          rw [← Finset.sum_filter_of_ne fun a _ hne ↦
            ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ ↦
            ArithmeticFunction.vonMangoldt_nonneg
        have hinner : ‖∑ a ∈ (Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊).filter
              (fun a ↦ ¬ a.Coprime L), (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)‖ ≤
            2 * ((L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) * Real.log X) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans
            ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (hflt.trans hS_sum)
              zero_le_two)))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_nonPrincKernel_le hL N₀ (a * b))
            ArithmeticFunction.vonMangoldt_nonneg
        exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hb1) hb_le) hinner (norm_nonneg _) hlogX
    _ ≤ Real.sqrt X * (Real.log X * (2 * ((L.primeFactors.card : ℝ) *
          ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) * Real.log X))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg X)) (by positivity)
    _ = _ := by ring

private lemma norm_dirichletCharacter_le_one {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (y : ZMod m) : ‖ψ y‖ ≤ 1 := by
  by_cases hy : IsUnit y
  · have hpow : (ψ y) ^ Fintype.card (ZMod m)ˣ = 1 := by
      rw [← map_pow, ← hy.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
        map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero).le
  · rw [MulChar.map_nonunit ψ hy, norm_zero]; exact zero_le_one

private lemma star_dirichletCharacter_eq_inv_of_isUnit {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) {y : ZMod m} (hy : IsUnit y) : star (ψ y) = ψ y⁻¹ := by
  have hpow : (ψ y) ^ Fintype.card (ZMod m)ˣ = 1 := by
    rw [← map_pow, ← hy.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
      map_one]
  have hn : ‖ψ y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  have hne : ψ y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn; norm_num at hn
  apply mul_right_cancel₀ hne
  rw [Complex.star_def, Complex.conj_mul', hn, ← map_mul, ZMod.inv_mul_of_unit y hy,
    map_one]; norm_num

private lemma changeLevel_congr {N q₁ q₂ : ℕ} (hq : q₁ = q₂) (h₁ : q₁ ∣ N) (h₂ : q₂ ∣ N)
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) (hχ : HEq χ₁ χ₂) :
    DirichletCharacter.changeLevel h₁ χ₁ = DirichletCharacter.changeLevel h₂ χ₂ := by
  subst hq; cases eq_of_heq hχ; rfl

private lemma norm_gaussSum_mulShift_div_totient_le {L N₀ : ℕ} [NeZero L] (b : ℕ) (hL : 2 ≤ L)
    (hcop : Nat.Coprime L N₀) (ψ : DirichletCharacter ℂ L) :
    ‖(L.totient : ℂ)⁻¹ * gaussSum ψ (ZMod.stdAddChar.mulShift ((b * N₀ : ℕ) : ZMod L))‖ ≤
      if ψ.conductor ∣ L / Nat.gcd b L then
        Real.sqrt (ψ.conductor : ℝ) / ((L / Nat.gcd b L).totient : ℝ)
      else 0 := by
  have hgcd : Nat.gcd (b * N₀) L = Nat.gcd b L := hcop.symm.gcd_mul_right_cancel b
  rw [DirichletCharacter.gaussSum_mulShift_stdAddChar_natCast_eq_ite ψ (b * N₀), hgcd]
  split_ifs with hdvd
  · set L' := L / Nat.gcd b L
    have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
    have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right b L))
      (Nat.gcd_pos_of_pos_right b (by omega))
    have htot_dvd : L'.totient ∣ L.totient :=
      Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b L))
    have htotL_pos : (0 : ℝ) < L.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have htotL'_pos : (0 : ℝ) < L'.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hL'_pos)
    have hmu : ‖(μ (L' / ψ.conductor) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      by_cases hsq : Squarefree (L' / ψ.conductor)
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
          Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
        exact zero_le_one
    have hgs : ‖gaussSum ψ.primitiveCharacter ZMod.stdAddChar‖ = Real.sqrt (ψ.conductor : ℝ) := by
      have hcond : ψ.primitiveCharacter.conductor = ψ.conductor := ψ.primitiveCharacter_isPrimitive
      simpa only [hcond] using DirichletCharacter.norm_gaussSum_stdAddChar_of_squarefree_of_coprime
        (χ := ψ.primitiveCharacter) (by rw [hcond,
          Nat.div_self (NeZero.pos _)]; exact squarefree_one)
        (by rw [hcond, Nat.div_self (NeZero.pos _)]; exact Nat.coprime_one_left _)
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_natCast, Nat.cast_div htot_dvd htotL'_pos.ne', hgs]
    calc _ ≤ (L.totient : ℝ)⁻¹ * (((L.totient : ℝ) / (L'.totient : ℝ)) * 1 * 1 * 1 *
            Real.sqrt (ψ.conductor : ℝ)) := by
          gcongr
          · exact norm_dirichletCharacter_le_one _ _
          · exact norm_dirichletCharacter_le_one _ _
      _ = Real.sqrt (ψ.conductor : ℝ) / (L'.totient : ℝ) := by
          field_simp [htotL_pos.ne', htotL'_pos.ne']
  · simp

private lemma nonPrincKernel_eq_sum_erase {L N₀ b a : ℕ} [NeZero L]
    [DecidableEq (DirichletCharacter ℂ L)] (hL : 2 ≤ L)
    (hcop : Nat.Coprime L N₀) (ha : a.Coprime L) :
    nonPrincKernel L N₀ (a * b) =
      (L.totient : ℂ)⁻¹ * ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ L),
        gaussSum ψ (ZMod.stdAddChar.mulShift ((b * N₀ : ℕ) : ZMod L)) *
          star (ψ (a : ZMod L)) := by
  have hu : IsUnit (a : ZMod L) := (ZMod.isUnit_iff_coprime a L).mpr ha
  have hN₀u : IsUnit (N₀ : ZMod L) := (ZMod.isUnit_iff_coprime N₀ L).mpr hcop.symm
  have htot_ne : (L.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have horth : (L.totient : ℂ) * ZMod.stdAddChar (((a * b * N₀ : ℕ) : ZMod L)) =
      ∑ ψ : DirichletCharacter ℂ L,
        gaussSum ψ (ZMod.stdAddChar.mulShift ((b * N₀ : ℕ) : ZMod L)) * star (ψ (a : ZMod L)) := by
    have h1 : ∑ v : ZMod L, (∑ ψ : DirichletCharacter ℂ L, ψ (a : ZMod L)⁻¹ * ψ v) *
          ZMod.stdAddChar (((b * N₀ : ℕ) : ZMod L) * v) =
        (L.totient : ℂ) * ZMod.stdAddChar (((a * b * N₀ : ℕ) : ZMod L)) := by
      simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ (a : ZMod L)]
      simp only [Finset.mem_univ, ↓reduceIte]; congr 2; push_cast; ring
    rw [← h1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_; rw [gaussSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [AddChar.mulShift_apply, star_dirichletCharacter_eq_inv_of_isUnit ψ hu]; ring
  have h1_term : gaussSum (1 : DirichletCharacter ℂ L)
        (ZMod.stdAddChar.mulShift ((b * N₀ : ℕ) : ZMod L)) *
        star ((1 : DirichletCharacter ℂ L) (a : ZMod L)) =
      (ZMod.intRamanujanSum L ((a * b : ℕ) : ℤ) : ℂ) := by
    rw [MulChar.one_apply hu, star_one, mul_one, ← ZMod.ramanujanSum_def,
      ← ZMod.ramanujanSum_natCast_eq_intRamanujanSum L (a * b), Nat.cast_mul, Nat.cast_mul,
      mul_comm (b : ZMod L) (N₀ : ZMod L), ZMod.ramanujanSum_mul_of_isUnit_left hN₀u,
      ZMod.ramanujanSum_mul_of_isUnit_left hu]
  have hadd := Finset.add_sum_erase Finset.univ
    (fun ψ : DirichletCharacter ℂ L ↦
      gaussSum ψ (ZMod.stdAddChar.mulShift ((b * N₀ : ℕ) : ZMod L)) * star (ψ (a : ZMod L)))
    (Finset.mem_univ (1 : DirichletCharacter ℂ L))
  rw [h1_term] at hadd
  have hexp_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * b * N₀ : ℕ) : ℂ) / (L : ℂ)) =
      ZMod.stdAddChar (((a * b * N₀ : ℕ) : ZMod L)) := by
    rw [exp_eq_stdExp_div]
    have hz := CircleMethod.stdExp_div_eq_stdAddChar (q := L) ((a * b * N₀ : ℕ) : ℤ)
    simpa only [Int.cast_natCast] using hz
  rw [nonPrincKernel_def, hexp_eq, div_eq_inv_mul]
  apply mul_left_cancel₀ htot_ne
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ htot_ne, one_mul, ← mul_assoc, mul_inv_cancel₀ htot_ne,
    one_mul, horth, ← hadd, add_sub_cancel_left]

private lemma norm_pieceB_coprime_inner_le {L N₀ b : ℕ} (hL : 2 ≤ L) (hcop : Nat.Coprime L N₀)
    {X : ℝ} (hX : 4 ≤ X) (hb : b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊) :
    ‖∑ a ∈ (Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊).filter (fun a ↦ a.Coprime L),
        (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)‖ ≤
      4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * Real.log X +
      ∑ q ∈ (L / Nat.gcd b L).divisors.filter (2 ≤ ·),
        (Real.sqrt (q : ℝ) / ((L / Nat.gcd b L).totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive,
            ‖Chebyshev.psiTwist χ (X / (b : ℝ)) - Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖ := by
  classical
  have : NeZero L := ⟨by omega⟩
  set S := ⌊Real.sqrt X⌋₊; set L' := L / Nat.gcd b L
  obtain ⟨hb1, hbS⟩ := Finset.mem_Icc.mp hb
  have hX_pos : 0 < X := by linarith
  have hS2 : 2 ≤ S := Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num; linarith))
  have hb_le_sq : (b : ℝ) ≤ Real.sqrt X :=
    (Nat.cast_le.mpr hbS).trans (Nat.floor_le (Real.sqrt_nonneg X))
  have hXb2 : 2 ≤ X / (b : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hb1)).mpr <| by
    nlinarith [Real.mul_self_sqrt hX_pos.le, Real.le_sqrt_of_sq_le (show (2 : ℝ) ^ 2 ≤
      X by norm_num; linarith)]
  have hS_le_floor : S ≤ ⌊X / (b : ℝ)⌋₊ :=
    Nat.le_floor <| (le_div_iff₀ (Nat.cast_pos.mpr hb1)).mpr <| by
    nlinarith [Real.mul_self_sqrt hX_pos.le, Nat.floor_le (Real.sqrt_nonneg X)]
  have hsum_eq : (∑ a ∈ (Finset.Ioc S ⌊X / (b : ℝ)⌋₊).filter (fun a ↦ a.Coprime L),
        (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)) =
      ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ L),
        ((L.totient : ℂ)⁻¹ * gaussSum ψ (ZMod.stdAddChar.mulShift ((b * N₀ : ℕ) : ZMod L))) *
          star (Chebyshev.psiTwist ψ (X / (b : ℝ)) - Chebyshev.psiTwist ψ (S : ℝ)) := by
    have hstep : ∀ a ∈ (Finset.Ioc S ⌊X / (b : ℝ)⌋₊).filter (fun a ↦ a.Coprime L),
        (Λ a : ℂ) * nonPrincKernel L N₀ (a * b) =
          ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ L),
            ((L.totient : ℂ)⁻¹ * gaussSum ψ (ZMod.stdAddChar.mulShift ((b * N₀ : ℕ) : ZMod L))) *
              star ((Λ a : ℂ) * ψ (a : ZMod L)) := fun a ha ↦ by
      rw [nonPrincKernel_eq_sum_erase hL hcop (Finset.mem_filter.mp ha).2, Finset.mul_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun ψ _ ↦ by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    have hIoc_split : Finset.Ioc 0 ⌊X / (b : ℝ)⌋₊ =
      Finset.Ioc 0 S ∪ Finset.Ioc S ⌊X / (b : ℝ)⌋₊ := by
      ext a; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 S) (Finset.Ioc S ⌊X / (b : ℝ)⌋₊) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [Chebyshev.psiTwist_def, Chebyshev.psiTwist_def, Nat.floor_natCast, hIoc_split,
      Finset.sum_union hdisj, add_sub_cancel_left, star_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with hac
    · rfl
    · rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime a L).mp hac), mul_zero, star_zero]
  set F_err : (q : ℕ) → DirichletCharacter ℂ q → ℝ := fun q _ ↦
    (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) * (4 * Real.log (L : ℝ) * Real.log X)
  set F_main : (q : ℕ) → DirichletCharacter ℂ q → ℝ := fun q χ ↦
    (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) *
      ‖Chebyshev.psiTwist χ (X / (b : ℝ)) - Chebyshev.psiTwist χ (S : ℝ)‖
  have hbound_psi : ‖∑ a ∈ (Finset.Ioc S ⌊X / (b : ℝ)⌋₊).filter (fun a ↦ a.Coprime L),
        (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)‖ ≤
      ∑ ψ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ L)).filter (fun ψ ↦ ψ.conductor ∣ L'),
        (F_err ψ.conductor ψ.primitiveCharacter + F_main ψ.conductor ψ.primitiveCharacter) := by
    rw [hsum_eq]; refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun ψ _ ↦ ?_; rw [norm_mul, norm_star]
    have hgs := norm_gaussSum_mulShift_div_totient_le b hL hcop ψ
    split_ifs at hgs with hdvd
    · have hsw : ‖Chebyshev.psiTwist ψ (X / (b : ℝ)) - Chebyshev.psiTwist ψ (S : ℝ)‖ ≤
          4 * Real.log (L : ℝ) * Real.log X +
          ‖Chebyshev.psiTwist ψ.primitiveCharacter (X / (b : ℝ)) -
            Chebyshev.psiTwist ψ.primitiveCharacter (S : ℝ)‖ := by
        have hdecomp : Chebyshev.psiTwist ψ (X / (b : ℝ)) - Chebyshev.psiTwist ψ (S : ℝ) =
            (Chebyshev.psiTwist ψ (X / (b : ℝ)) -
              Chebyshev.psiTwist ψ.primitiveCharacter (X / (b : ℝ))) -
            (Chebyshev.psiTwist ψ (S : ℝ) - Chebyshev.psiTwist ψ.primitiveCharacter (S : ℝ)) +
            (Chebyshev.psiTwist ψ.primitiveCharacter (X / (b : ℝ)) -
              Chebyshev.psiTwist ψ.primitiveCharacter (S : ℝ)) := by ring
        have h1 := (Chebyshev.norm_psiTwist_sub_primitiveCharacter_le ψ hXb2).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith)
            (div_le_self hX_pos.le (by exact_mod_cast hb1)))
            (mul_nonneg zero_le_two (Real.log_natCast_nonneg L)))
        have hS_leX : (S : ℝ) ≤ X := (Nat.floor_le (Real.sqrt_nonneg X)).trans
          (by nlinarith [Real.mul_self_sqrt hX_pos.le, Real.sqrt_nonneg X])
        have h2 := (Chebyshev.norm_psiTwist_sub_primitiveCharacter_le ψ
          (by exact_mod_cast hS2)).trans (mul_le_mul_of_nonneg_left (Real.log_le_log
            (by exact_mod_cast (by omega : 0 < S)) hS_leX)
            (mul_nonneg zero_le_two (Real.log_natCast_nonneg L)))
        have hsub := norm_sub_le
          (Chebyshev.psiTwist ψ (X / (b : ℝ)) -
            Chebyshev.psiTwist ψ.primitiveCharacter (X / (b : ℝ)))
          (Chebyshev.psiTwist ψ (S : ℝ) - Chebyshev.psiTwist ψ.primitiveCharacter (S : ℝ))
        rw [hdecomp]
        exact (norm_add_le _ _).trans (by linarith)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
      exact (mul_le_mul hgs hsw (norm_nonneg _) (by positivity)).trans_eq (by
        dsimp only [F_err, F_main, L']; ring)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, le_antisymm hgs (norm_nonneg _), zero_mul]
  let sigDom : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (L'.divisors.filter (2 ≤ ·)).sigma fun q ↦
      (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive
  have hmap_prim : ∀ (G : (q : ℕ) → DirichletCharacter ℂ q → ℝ), (∀ q χ, 0 ≤ G q χ) →
      ∑ ψ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ L)).filter (fun ψ ↦ ψ.conductor ∣ L'),
        G ψ.conductor ψ.primitiveCharacter ≤
      ∑ q ∈ L'.divisors.filter (2 ≤ ·),
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          G q χ := fun G hG0 ↦ by
    set S_ψ := (Finset.univ.erase (1 : DirichletCharacter ℂ L)).filter (fun ψ ↦ ψ.conductor ∣ L')
    let φ : DirichletCharacter ℂ L → Σ q : ℕ, DirichletCharacter ℂ q :=
      fun ψ ↦ ⟨ψ.conductor, ψ.primitiveCharacter⟩
    have hinj : Set.InjOn φ (S_ψ : Set (DirichletCharacter ℂ L)) := fun ψ₁ _ ψ₂ _ heq ↦ by
      obtain ⟨hq, hχ⟩ := Sigma.mk.inj_iff.mp heq
      rw [← ψ₁.changeLevel_primitiveCharacter, ← ψ₂.changeLevel_primitiveCharacter]
      exact changeLevel_congr hq ψ₁.conductor_dvd_level ψ₂.conductor_dvd_level _ _ hχ
    have hsub : S_ψ.image φ ⊆ sigDom := fun x hx ↦ by
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hψ1, hdvd⟩ := Finset.mem_filter.mp hψ
      have hc2 : 2 ≤ ψ.conductor := by
        have hc0 := ψ.conductor_ne_zero; by_contra hlt; have hc1 : ψ.conductor = 1 := by omega
        refine (Finset.mem_erase.mp hψ1).1 ?_
        rw [← ψ.changeLevel_primitiveCharacter]
        have h1 : ψ.primitiveCharacter = 1 := by
          ext z; have : Subsingleton (ZMod ψ.conductor) := hc1 ▸ inferInstance
          rw [Subsingleton.elim z 1, Units.val_one, map_one, map_one]
        rw [h1, map_one]
      have hL'0 : L' ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right b L))
        (Nat.gcd_pos_of_pos_right b (by omega))).ne'
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hL'0⟩, hc2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ψ.primitiveCharacter_isPrimitive⟩⟩
    rw [← Finset.sum_sigma (L'.divisors.filter (2 ≤ ·)) _ (fun x ↦ G x.1 x.2),
      ← Finset.sum_image (f := fun x : Σ q : ℕ, DirichletCharacter ℂ q ↦ G x.1 x.2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hG0 x.1 x.2
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have herr_bd : ∑ q ∈ L'.divisors.filter (2 ≤ ·),
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          F_err q χ ≤ 4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * Real.log X := by
    have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right b L))
      (Nat.gcd_pos_of_pos_right b (by omega))
    have hL'_le : L' ≤ L := Nat.div_le_self L (Nat.gcd b L)
    have htot1 : (1 : ℝ) ≤ L'.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hL'_pos)
    have hterm : ∀ q ∈ L'.divisors.filter (2 ≤ ·),
        ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          F_err q _χ ≤ (q.totient : ℝ) * (Real.sqrt (L : ℝ) *
            (4 * Real.log (L : ℝ) * Real.log X)) :=
      fun q hq ↦ by
        have hq_le : q ≤ L := (Nat.le_of_dvd hL'_pos (Nat.dvd_of_mem_divisors
          (Finset.mem_filter.mp hq).1)).trans hL'_le
        have : NeZero q := ⟨by have := (Finset.mem_filter.mp hq).2; omega⟩
        have hcard_q : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive).card : ℝ) ≤ (q.totient : ℝ) := by
          have h1 := Finset.card_le_univ ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive)
          rw [Fintype.card_eq_nat_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h1
          exact_mod_cast h1
        have hsq_le : Real.sqrt (q : ℝ) / (L'.totient : ℝ) ≤ Real.sqrt (L : ℝ) :=
          (div_le_self (Real.sqrt_nonneg _) htot1).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hq_le))
        dsimp only [F_err]; rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul hcard_q (mul_le_mul_of_nonneg_right hsq_le (by positivity)) (by positivity)
          (Nat.cast_nonneg _)
    have hsum_tot : ∑ q ∈ L'.divisors.filter (2 ≤ ·), (q.totient : ℝ) ≤ (L : ℝ) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq (by exact_mod_cast Nat.sum_totient L')).trans
        (Nat.cast_le.mpr hL'_le)
    have hL32 : (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg L) (by norm_num)]; norm_num
    exact ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right hsum_tot (by positivity)).trans_eq (by
        rw [← mul_assoc, hL32]; ring))
  have hmain_eq : (∑ q ∈ L'.divisors.filter (2 ≤ ·),
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        F_main q χ) =
      ∑ q ∈ L'.divisors.filter (2 ≤ ·), (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          ‖Chebyshev.psiTwist χ (X / (b : ℝ)) - Chebyshev.psiTwist χ (S : ℝ)‖ :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  exact (hbound_psi.trans_eq Finset.sum_add_distrib).trans (add_le_add
    ((hmap_prim F_err fun _ _ ↦ by dsimp only [F_err]; positivity).trans herr_bd)
    ((hmap_prim F_main fun _ _ ↦ by dsimp only [F_main]; positivity).trans_eq hmain_eq))

/-- Master hyperbola-plus-primitive-character bound on `‖nonPrincipalInnerSum L N₀ X‖`. -/
theorem nonPrincipalInnerSum_norm_le {L N₀ : ℕ} (hL : 2 ≤ L) (_hN₀ : 1 ≤ N₀)
    (hcop : Nat.Coprime L N₀) {X : ℝ} (hX : 4 ≤ X) :
    ‖nonPrincipalInnerSum L N₀ X‖ ≤
      2 * (L : ℝ) * (Real.log X) ^ 2 * Real.sqrt X +
      2 * (L.primeFactors.card : ℝ) * ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) *
        (Real.log X) ^ 2 * Real.sqrt X +
      4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log X) ^ 2 * Real.sqrt X +
      ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, Real.log (b : ℝ) *
        ∑ q ∈ (L / Nat.gcd b L).divisors.filter (2 ≤ ·),
          (Real.sqrt (q : ℝ) / ((L / Nat.gcd b L).totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                DirichletCharacter.IsPrimitive,
              ‖Chebyshev.psiTwist χ (X / (b : ℝ)) -
                Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖ := by
  have hX_pos : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  rw [nonPrincipalInnerSum_eq_hyperbola L N₀ hX]
  set pA := ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (Λ a : ℂ) *
    ∑ b ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊, (Real.log (b : ℝ) : ℂ) * nonPrincKernel L N₀ (a * b)
  set pB1 := ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (Real.log (b : ℝ) : ℂ) *
    ∑ a ∈ (Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊).filter (fun a ↦ ¬ a.Coprime L),
      (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)
  set pB2 := ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (Real.log (b : ℝ) : ℂ) *
    ∑ a ∈ (Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊).filter (fun a ↦ a.Coprime L),
      (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)
  have hB_split : (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (Real.log (b : ℝ) : ℂ) *
      ∑ a ∈ Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊, (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)) =
      pB1 + pB2 := by
    rw [add_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  have hpB2 : ‖pB2‖ ≤
    4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * (Real.log X) ^ 2 * Real.sqrt X +
      ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, Real.log (b : ℝ) *
        ∑ q ∈ (L / Nat.gcd b L).divisors.filter (2 ≤ ·),
          (Real.sqrt (q : ℝ) / ((L / Nat.gcd b L).totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                DirichletCharacter.IsPrimitive,
              ‖Chebyshev.psiTwist χ (X / (b : ℝ)) - Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖ := by
    have hE_nn : 0 ≤ 4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * Real.log X := by positivity
    have hterm : ∀ b ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
        ‖(Real.log (b : ℝ) : ℂ) * ∑ a ∈ (Finset.Ioc ⌊Real.sqrt X⌋₊ ⌊X / (b : ℝ)⌋₊).filter
            (fun a ↦ a.Coprime L), (Λ a : ℂ) * nonPrincKernel L N₀ (a * b)‖ ≤
          Real.log X * (4 * (L : ℝ) ^ (3 / 2 : ℝ) * Real.log (L : ℝ) * Real.log X) +
          Real.log (b : ℝ) * ∑ q ∈ (L / Nat.gcd b L).divisors.filter (2 ≤ ·),
            (Real.sqrt (q : ℝ) / ((L / Nat.gcd b L).totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  DirichletCharacter.IsPrimitive,
                ‖Chebyshev.psiTwist χ (X / (b : ℝ)) -
                  Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖ := fun b hb ↦ by
      obtain ⟨hb1, hbS⟩ := Finset.mem_Icc.mp hb
      have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_natCast_nonneg b
      have hb_le : (b : ℝ) ≤ X :=
        ((Nat.cast_le.mpr hbS).trans (Nat.floor_le (Real.sqrt_nonneg X))).trans
        (by nlinarith [Real.mul_self_sqrt hX_pos.le, Real.sqrt_nonneg X])
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogb_nn]
      refine (mul_le_mul_of_nonneg_left (norm_pieceB_coprime_inner_le hL hcop hX hb)
        hlogb_nn).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr hb1) hb_le) hE_nn) le_rfl
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg X))
      (mul_nonneg hlogX hE_nn)).trans_eq (by ring)) le_rfl
  rw [hB_split]
  have htri : ‖pA + (pB1 + pB2)‖ ≤ ‖pA‖ + (‖pB1‖ + ‖pB2‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  linarith [norm_pieceA_le hL hcop hX, norm_pieceB_nonCoprime_le (N₀ := N₀) hL hX]

/-! ## Section 4: Euler-Product and Ratio Bounds for `nonPrincipalErr_le` -/

/-- Effective Dirichlet-polynomial summation ratio `L * T / (2 * π * N₀)`. -/
noncomputable def XRatio (L N₀ : ℕ) (T : ℝ) : ℝ :=
  (L : ℝ) * T / (2 * Real.pi * (N₀ : ℝ))

/-- Definitional unfolding of `XRatio`. -/
theorem XRatio_def (L N₀ : ℕ) (T : ℝ) :
    XRatio L N₀ T = (L : ℝ) * T / (2 * Real.pi * (N₀ : ℝ)) := by rfl

/-- Mertens prime reciprocal upper bound `∑_{p ≤ N} 1/p ≤ log (log T) + C_rs` for `N ≤ T`. -/
theorem exists_prime_one_div_le :
    ∃ C_rs > 0, ∀ {T : ℝ}, Real.exp (Real.exp 1) ≤ T → ∀ {N : ℕ}, (N : ℝ) ≤ T →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤
        Real.log (Real.log T) + C_rs := by
  obtain ⟨b, C, hC, hrs⟩ := lem_RS
  refine ⟨|b| + C + 1, by positivity, fun {T} hT {N} hNT ↦ ?_⟩
  have hT2 : 2 ≤ T := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he1 : Real.exp 1 ≤ Real.exp (Real.exp 1) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    exact h2e.trans (he1.trans hT)
  have hlogT : Real.exp 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT1 : 1 ≤ Real.log T :=
    (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ Real.exp 1).trans hlogT
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊T⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.le_floor hNT))
  have hsum_le : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤
      ∑ p ∈ (Finset.Icc 1 ⌊T⌋₊).filter Nat.Prime, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hm := (abs_le.mp (hrs hT2)).2
  have hC_le : C / Real.log T ≤ C := div_le_self hC.le hlogT1
  linarith [le_abs_self b]

/-- Exponential prime-reciprocal upper bound `exp(α ∑_{p ≤ N} 1/p) ≤ exp(α C_rs) (log T)^α`. -/
theorem exp_mul_prime_one_div_le {C_rs α T : ℝ} {N : ℕ} (hα : 0 ≤ α)
    (hT : Real.exp (Real.exp 1) ≤ T)
    (hrs : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log T) + C_rs) :
    Real.exp (α * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p) ≤
      Real.exp (α * C_rs) * (Real.log T) ^ α := by
  have hlogT : Real.exp 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos 1).trans_le hlogT
  calc Real.exp (α * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p)
      ≤ Real.exp (α * (Real.log (Real.log T) + C_rs)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs hα)
    _ = Real.exp (α * C_rs) * Real.exp (Real.log (Real.log T) * α) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (α * C_rs) * (Real.log T) ^ α := by
        rw [← Real.rpow_def_of_pos hlogT_pos]

/-- Combined Euler-product `log T`-power bounds for `freeCoeff` sums over `[1, N_len]`. -/
theorem euler_sum_bounds {k C_rs T : ℝ} {N_len : ℕ} (hk : 0 < k)
    (hT : Real.exp 20 ≤ T) (hN1 : 1 ≤ N_len) (hN_le : (N_len : ℝ) ≤ T)
    (hrs : ∀ {T : ℝ}, Real.exp (Real.exp 1) ≤ T → ∀ {N : ℕ}, (N : ℝ) ≤ T →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤ Real.log (Real.log T) + C_rs) :
    (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)) ≤
      Real.exp (|k - 1| * k * C_rs) * (Real.log T) ^ (|k - 1| * k) ∧
    (∑ n ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) n| / (n : ℝ)) ≤
      Real.exp (|k - 1| * C_rs) * (Real.log T) ^ |k - 1| ∧
    (∑ n ∈ Finset.Icc 1 N_len, (2 : ℝ) ^ n.primeFactors.card * |freeCoeff (k - 1) n| / (n : ℝ)) ≤
      Real.exp (2 * |k - 1| * C_rs) * (Real.log T) ^ (2 * |k - 1|) ∧
    (∑ n ∈ Finset.Icc 1 N_len, |freeCoeff k n| / (n : ℝ)) ≤
      Real.exp (k * C_rs) * (Real.log T) ^ k := by
  have hT_ee1 : Real.exp (Real.exp 1) ≤ T :=
    (Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])).trans hT
  have hrs_N := hrs hT_ee1 hN_le
  have hN0 := (sum_Icc_abs_freeCoeff_div_le k hN1).trans
    (exp_mul_prime_one_div_le (abs_nonneg _) hT_ee1 hrs_N)
  rw [abs_of_pos hk] at hN0
  exact ⟨(sum_Icc_abs_freeCoeff_mul_div_le hk hN1).trans
      (exp_mul_prime_one_div_le (by positivity) hT_ee1 hrs_N),
    (sum_Icc_abs_freeCoeff_div_le (k - 1) hN1).trans
      (exp_mul_prime_one_div_le (abs_nonneg _) hT_ee1 hrs_N),
    (sum_Icc_two_pow_omega_abs_freeCoeff_div_le (k - 1) hN1).trans
      (exp_mul_prime_one_div_le (by positivity) hT_ee1 hrs_N),
    hN0⟩

/-- Harmonic partial sum bound `∑_{1 ≤ b ≤ M} b⁻¹ ≤ 2 log T` for `M ≤ T` and `T ≥ e`. -/
theorem sum_Icc_inv_le_two_log {T : ℝ} (hT : Real.exp 1 ≤ T) {M : ℕ}
    (hMT : (M : ℝ) ≤ T) : ∑ b ∈ Finset.Icc 1 M, (b : ℝ)⁻¹ ≤ 2 * Real.log T := by
  have hlogT1 : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT
  have hind : ∀ n : ℕ, ∑ b ∈ Finset.Icc 1 n, (b : ℝ)⁻¹ ≤ 1 + Real.log (max n 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have hk1 : 1 ≤ k := by omega
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hstep := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hstep
        have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          have : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
            push_cast; field_simp; ring
          linarith
        have hmax1 : max (k : ℝ) 1 = k := max_eq_left (by exact_mod_cast hk1)
        have hmax2 : max ((k + 1 : ℕ) : ℝ) 1 = (k + 1 : ℕ) :=
          max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1))
        rw [hmax1] at ih; rw [hmax2]; linarith
  have hmax_le : max (M : ℝ) 1 ≤ T := max_le hMT (by linarith [Real.exp_one_gt_d9])
  exact (hind M).trans (by linarith [Real.log_le_log (by positivity) hmax_le])

/-- Upper and lower polynomial/logarithmic bounds for `XRatio L N₀ T`. -/
theorem X_bounds {T : ℝ} (hT : Real.exp 20 ≤ T) {N_len L N₀ : ℕ}
    (hN_rpow : (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ)) (hL2 : 2 ≤ L) (hLN : L ≤ N_len)
    (hN0_1 : 1 ≤ N₀) (hN0_N : N₀ ≤ N_len) :
    4 ≤ XRatio L N₀ T ∧ T ^ (7 / 8 : ℝ) ≤ XRatio L N₀ T ∧
      XRatio L N₀ T ≤ T ^ (17 / 16 : ℝ) ∧ XRatio L N₀ T ≤ T ^ 2 ∧
      Real.log (XRatio L N₀ T) ≤ 2 * Real.log T ∧
      ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * Real.log T := by
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT
  have hT1 : 1 ≤ T := by linarith [Real.exp_pos 20, Real.add_one_le_exp (20 : ℝ)]
  have hlogT_ge20 : 20 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hT
  have hT16_ge : Real.pi ≤ T ^ (1 / 16 : ℝ) := by
    have h4exp : Real.pi ≤ Real.exp (5 / 4 : ℝ) := by
      have h54 : Real.exp (5 / 4 : ℝ) = Real.exp 1 * Real.exp (1 / 4 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2' : (1.25 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
        have := Real.add_one_le_exp (1 / 4 : ℝ); linarith
      have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
      nlinarith
    calc Real.pi ≤ Real.exp (5 / 4 : ℝ) := h4exp
      _ = (Real.exp 20) ^ (1 / 16 : ℝ) := by rw [← Real.exp_mul]; norm_num
      _ ≤ T ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 20).le hT (by norm_num)
  have hN0_le : (N₀ : ℝ) ≤ T ^ (1 / 16 : ℝ) := (Nat.cast_le.mpr hN0_N).trans hN_rpow
  have hL_le : (L : ℝ) ≤ T ^ (1 / 16 : ℝ) := (Nat.cast_le.mpr hLN).trans hN_rpow
  have hX_lo1 : T ^ (15 / 16 : ℝ) / Real.pi ≤ XRatio L N₀ T := by
    have h2L : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    have hT_eq : T = T ^ (15 / 16 : ℝ) * T ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add hT_pos]; norm_num
    calc T ^ (15 / 16 : ℝ) / Real.pi
        = (2 * (T ^ (15 / 16 : ℝ) * T ^ (1 / 16 : ℝ))) /
            (2 * Real.pi * T ^ (1 / 16 : ℝ)) := by field_simp [Real.pi_ne_zero]
      _ = (2 * T) / (2 * Real.pi * T ^ (1 / 16 : ℝ)) := by rw [← hT_eq]
      _ ≤ XRatio L N₀ T := by dsimp only [XRatio]; gcongr
  have hX_lo2 : T ^ (7 / 8 : ℝ) ≤ XRatio L N₀ T := calc
    T ^ (7 / 8 : ℝ) = T ^ (7 / 8 : ℝ) * (T ^ (1 / 16 : ℝ) / T ^ (1 / 16 : ℝ)) := by field_simp
    _ ≤ T ^ (7 / 8 : ℝ) * (T ^ (1 / 16 : ℝ) / Real.pi) := by gcongr
    _ = T ^ (15 / 16 : ℝ) / Real.pi := by rw [mul_div_assoc', ← Real.rpow_add hT_pos]; norm_num
    _ ≤ XRatio L N₀ T := hX_lo1
  have hX4 : 4 ≤ XRatio L N₀ T := by
    have h1 : (4 : ℝ) ≤ T ^ (7 / 8 : ℝ) := calc
      (4 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      _ ≤ (Real.exp 20) ^ (7 / 8 : ℝ) := by
        rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by norm_num)
      _ ≤ T ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 20).le hT (by norm_num)
    exact h1.trans hX_lo2
  have hX_hi1 : XRatio L N₀ T ≤ T ^ (17 / 16 : ℝ) := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi * (N₀ : ℝ) := by
      have h1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN0_1
      nlinarith [Real.pi_gt_three]
    calc XRatio L N₀ T ≤ (L : ℝ) * T := div_le_self (by positivity) h2pi
      _ ≤ T ^ (1 / 16 : ℝ) * T := mul_le_mul_of_nonneg_right hL_le hT_pos.le
      _ = T ^ (17 / 16 : ℝ) := by
          nth_rw 2 [← Real.rpow_one T]; rw [← Real.rpow_add hT_pos]; norm_num
  have hX_hi2 : XRatio L N₀ T ≤ T ^ 2 :=
    hX_hi1.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (17 / 16 : ℝ) ≤ 2)).trans_eq
      (Real.rpow_natCast T 2))
  have hlogX : Real.log (XRatio L N₀ T) ≤ 2 * Real.log T := by
    have := Real.log_le_log (by linarith) hX_hi2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hnat_log : ((Nat.log 2 ⌊XRatio L N₀ T⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * Real.log T := by
    have hfl_ne : ⌊XRatio L N₀ T⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith)).ne'
    have hpow : ((2 ^ Nat.log 2 ⌊XRatio L N₀ T⌋₊ : ℕ) : ℝ) ≤ XRatio L N₀ T :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne :
        ((2 ^ Nat.log 2 ⌊XRatio L N₀ T⌋₊ : ℕ) : ℝ) ≤ ⌊XRatio L N₀ T⌋₊).trans
        (Nat.floor_le (by linarith))
    push_cast at hpow
    have hlp := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlp
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast; nlinarith [hlp, hlogX, hlogT_ge20]
  exact ⟨hX4, hX_lo2, hX_hi1, hX_hi2, hlogX, hnat_log⟩

end Papers.arxiv_2106_03057
