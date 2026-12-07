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

import PaperLib.NumberTheory.ZetaDerivativeMoments.ZeroMeanValue
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Moment Upper Bounds for Block Dirichlet Polynomial Products and Fourth Powers

This module formalizes Proposition 3.5 and the fourth-moment estimate Eq. (3.37)
from Peng Gao's paper *Sharp lower bounds for moments of $\zeta'(\rho)$*
(`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`, Subsections 3.9 and 3.10) under `RiemannHypothesis`,
using `sum_Ioc_norm_dirichletPoly_sq_le`, Euler-product factorizations over disjoint dyadic prime
blocks, and dyadic summation over nontrivial zeros `0 < Im ρ ≤ T`.

## Main declarations

* `prop_five_dyadic_of_rh`: conditional dyadic mean-value bound over `U < Im ρ ≤ 2 * U` for
  the product of block polynomials and auxiliary error polynomials.
* `prop_five_of_rh`: conditional full-range mean-value bound over `0 < Im ρ ≤ T` for Prop. 3.5.
* `sum_shortPoly_sq_dyadic_le_of_rh`: general conditional dyadic fourth-moment bound for
  `shortPoly M k T ρ α`.
* `sum_Ioc_norm_shortPoly_pow_four_le_of_rh`, `sum_shortPoly_pow_four_le_of_rh`: conditional dyadic
  and full-range fourth-moment bounds for `shortPoly M k T ρ (k - 1)`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation

/-! ## Section 1: Multiplicative Prime-Block Expansions and Diagonal Factorizations -/

private lemma one_le_floor_alpha {j : ℕ} {T : ℝ} (hT : 1 < T) :
    1 ≤ ⌊T ^ kirilaAlpha j T⌋₊ :=
  Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT.le (kirilaAlpha_nonneg j T))

private lemma factorization_eq_zero_of_notMem {n q : ℕ} (hq : q ∉ n.primeFactors) :
    n.factorization q = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

private lemma cardFactors_eq_sum_primeFactors (n : ℕ) :
    ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma le_pow_of_primeFactors_subset {B K n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p ∈ n.primeFactors, p ≤ B) (hB : 1 ≤ B)
    (hK : ArithmeticFunction.cardFactors n ≤ K) : n ≤ B ^ K := calc
  n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (prod_primeFactors_pow_factorization hn).symm
  _ ≤ ∏ p ∈ n.primeFactors, B ^ n.factorization p :=
      Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hP p hp) _
  _ = B ^ ArithmeticFunction.cardFactors n := by
      rw [Finset.prod_pow_eq_pow_sum, ← cardFactors_eq_sum_primeFactors]
  _ ≤ B ^ K := Nat.pow_le_pow_right hB hK

private lemma prime_and_le_of_mem_primeBlock {j : ℕ} {T : ℝ} {p : ℕ}
    (hp : p ∈ primeBlock j T) : p.Prime ∧ p ≤ ⌊T ^ kirilaAlpha j T⌋₊ := by
  rw [primeBlock_def, Finset.mem_filter, Finset.mem_Ioc] at hp; exact ⟨hp.2, hp.1.2⟩

private lemma primeFactors_blockFactor_subset (j : ℕ) (T : ℝ) (n : ℕ) :
    ∀ p ∈ (blockFactor j T n).primeFactors, p ∈ n.primeFactors.filter (· ∈ primeBlock j T) := by
  intro p hp; have hp_p := Nat.prime_of_mem_primeFactors hp
  rw [blockFactor_def] at *
  obtain ⟨q, hq, hpq⟩ :=
    (hp_p.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
  have hq_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact (((Nat.dvd_prime hq_p).mp (hp_p.dvd_of_dvd_pow hpq)).resolve_left hp_p.ne_one) ▸ hq

private lemma blockFactor_mul {j : ℕ} {T : ℝ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    blockFactor j T (m * n) = blockFactor j T m * blockFactor j T n := by
  set U := (m.primeFactors ∪ n.primeFactors).filter (· ∈ primeBlock j T)
  have hsub : ∀ {a : ℕ}, a.primeFactors ⊆ m.primeFactors ∪ n.primeFactors →
      blockFactor j T a = ∏ p ∈ U, p ^ a.factorization p := fun {a} hsub_a ↦
    (blockFactor_def j T a).trans (Finset.prod_subset (Finset.filter_subset_filter _ hsub_a)
      fun p hpU hpa ↦ by
        simp [factorization_eq_zero_of_notMem fun h ↦
          hpa (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hpU).2⟩)])
  rw [hsub Finset.subset_union_left, hsub Finset.subset_union_right, ← Finset.prod_mul_distrib,
    blockFactor_def, Nat.primeFactors_mul hm hn]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, pow_add]

private lemma pairwiseDisjoint_filter_primeBlock (J : ℕ) {T : ℝ} (hT : 1 < T) (n : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ)
      fun j ↦ n.primeFactors.filter (· ∈ primeBlock j T) := fun j₁ hj₁ j₂ hj₂ hne ↦ by
  change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj₁).1 hlt hT)
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  · exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj₂).1 hlt hT)
      (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hp₁).2

private lemma prod_blockFactor_eq_self {J : ℕ} {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ≠ 0)
    (hsupp : ∀ p ∈ n.primeFactors, p ∈ (Finset.Icc 1 J).biUnion (fun j ↦ primeBlock j T)) :
    ∏ j ∈ Finset.Icc 1 J, blockFactor j T n = n := by
  have hbi : (Finset.Icc 1 J).biUnion (fun j ↦ n.primeFactors.filter (· ∈ primeBlock j T)) =
      n.primeFactors := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦
      let ⟨j, hj, hpb⟩ := Finset.mem_biUnion.mp (hsupp p hp); ⟨j, hj, hp, hpb⟩⟩
  simp_rw [blockFactor_def]
  rw [← Finset.prod_biUnion (pairwiseDisjoint_filter_primeBlock J hT n), hbi]
  exact prod_primeFactors_pow_factorization hn

private lemma natCast_mul_cpow_neg (a b : ℕ) (s : ℂ) :
    ((a * b : ℕ) : ℂ) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) := by
  simpa only [Complex.ofReal_natCast, Nat.cast_mul] using
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) (-s)

private noncomputable def multFuncG_nat (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (n.factorization p).factorial
private lemma multFuncG_nat_pos (n : ℕ) : 0 < multFuncG_nat n :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
private lemma multFuncG_nat_cast (n : ℕ) : (multFuncG_nat n : ℝ) = multFuncG n := by
  rw [multFuncG_nat, multFuncG_def, Nat.cast_prod]
private lemma one_le_multFuncG (n : ℕ) : 1 ≤ multFuncG n := by
  rw [← multFuncG_nat_cast]; exact_mod_cast multFuncG_nat_pos n

private lemma sum_prime_pow_eq_sum_smooth {F : Type*} [Field F] [CharZero F]
    (f : ℕ → F) (hf1 : f 1 = 1) (hfmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) = f a * f b)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r N : ℕ)
    (hN_bd : ∀ n : ℕ, n ≠ 0 → (∀ p ∈ n.primeFactors, p ∈ P) →
      ArithmeticFunction.cardFactors n = r → n ≤ N) :
    (∑ p ∈ P, f p) ^ r =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦
          (∀ p ∈ n.primeFactors, p ∈ P) ∧ ArithmeticFunction.cardFactors n = r),
        ((r.factorial : F) / (multFuncG_nat n : F)) * f n := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  have hfac : ∀ {d : ℕ → ℕ}, d ∈ P.piAntidiag r →
      ∀ q, (∏ p ∈ P, p ^ d p).factorization q = d q := fun {d} hd q ↦ by
    rw [Nat.factorization_prod_apply fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero,
      Finset.sum_congr rfl fun p hp ↦ by rw [(hP p hp).factorization_pow, Finsupp.single_apply],
      Finset.sum_ite_eq' P q d]
    split_ifs with hq
    · rfl
    · by_contra hne; exact hq ((Finset.mem_piAntidiag.mp hd).2 q (Ne.symm hne))
  have hpf_sub : ∀ {d : ℕ → ℕ}, d ∈ P.piAntidiag r →
      (∏ p ∈ P, p ^ d p).primeFactors ⊆ P := fun {d} hd q hq ↦
    (Finset.mem_piAntidiag.mp hd).2 q
      (hfac hd q ▸ (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hq)))
  have hpow_f : ∀ (P' : Finset ℕ), (∀ p ∈ P', p.Prime) → ∀ (d : ℕ → ℕ),
      (∏ p ∈ P', f p ^ d p) = f (∏ p ∈ P', p ^ d p) := fun P' hP' d ↦ by
    induction P' using Finset.induction_on with
    | empty => simp [hf1]
    | @insert p t hp ih =>
      have hp0 := (hP' p (Finset.mem_insert_self p t)).ne_zero
      have hfp : ∀ m : ℕ, f p ^ m = f (p ^ m) := Nat.rec (by simp [hf1])
        (fun _ ih' ↦ by rw [pow_succ, pow_succ, ih', hfmul _ _ (pow_ne_zero _ hp0) hp0])
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        ih (fun q hq ↦ hP' q (Finset.mem_insert_of_mem hq)), hfp (d p),
        hfmul _ _ (pow_ne_zero _ hp0) (Finset.prod_ne_zero_iff.mpr fun q hq ↦
          pow_ne_zero _ (hP' q (Finset.mem_insert_of_mem hq)).ne_zero)]
  have hterm : ∀ d ∈ P.piAntidiag r, (Nat.multinomial P d : F) * (∏ p ∈ P, f p ^ d p) =
      ((r.factorial : F) / (multFuncG_nat (∏ p ∈ P, p ^ d p) : F)) * f (∏ p ∈ P, p ^ d p) := by
    intro d hd; set n := ∏ p ∈ P, p ^ d p
    have hmg : multFuncG_nat n = ∏ p ∈ P, (d p).factorial := by
      rw [multFuncG_nat, Finset.prod_subset (hpf_sub hd)
        fun _ _ hqn ↦ by rw [factorization_eq_zero_of_notMem hqn, Nat.factorial_zero]]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [hfac hd p]
    have hspec : (multFuncG_nat n : F) * (Nat.multinomial P d : F) = (r.factorial : F) := by
      rw [hmg]
      exact_mod_cast (Nat.multinomial_spec P d).trans
        (congrArg Nat.factorial (Finset.mem_piAntidiag.mp hd).1)
    rw [← hspec, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (multFuncG_nat_pos n).ne'),
      hpow_f P hP d]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun d _ ↦ ∏ p ∈ P, p ^ d p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd; set n := ∏ p ∈ P, p ^ d p
    have hn0 : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero
    have hnOm : ArithmeticFunction.cardFactors n = r := by
      rw [cardFactors_eq_sum_primeFactors, Finset.sum_subset (hpf_sub hd)
        fun _ _ ↦ factorization_eq_zero_of_notMem]
      exact (Finset.sum_congr rfl fun q _ ↦ hfac hd q).trans (Finset.mem_piAntidiag.mp hd).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hn0, hN_bd n hn0 (hpf_sub hd) hnOm⟩, hpf_sub hd, hnOm⟩
  · intro d₁ hd₁ d₂ hd₂ heq; ext q; rw [← hfac hd₁ q, ← hfac hd₂ q, heq]
  · intro n hn; obtain ⟨hnI, hnP, hnOm⟩ := Finset.mem_filter.mp hn
    let d : ℕ → ℕ := fun p ↦ if p ∈ P then n.factorization p else 0
    refine ⟨d, Finset.mem_piAntidiag.mpr ⟨by
      rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr (absurd hp),
        ← Finset.sum_subset hnP fun _ _ ↦ factorization_eq_zero_of_notMem,
        ← cardFactors_eq_sum_primeFactors, hnOm],
      fun p hp ↦ by by_contra hpP; simp [d, hpP] at hp⟩, ?_⟩
    rw [Finset.prod_congr rfl fun p hp ↦ congrArg (p ^ ·) (ite_eq_left_iff.mpr (absurd hp)),
      ← Finset.prod_subset hnP fun _ _ hqn ↦ by
        rw [factorization_eq_zero_of_notMem hqn, pow_zero]]
    exact prod_primeFactors_pow_factorization (by have := (Finset.mem_Icc.mp hnI).1; omega)

private lemma sum_smooth_pow_div_multFuncG_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ∈ P),
        c ^ ArithmeticFunction.cardFactors n / ((multFuncG n) ^ 2 * (n : ℝ)) ≤
      Real.exp (c * ∑ p ∈ P, (1 / (p : ℝ))) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    rw [show (Finset.Icc 1 N).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) =
        if 1 ≤ N then {1} else ∅ by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty]
      split_ifs with hN
      · exact ⟨fun ⟨hn, hpf⟩ ↦ Finset.mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp
            (Finset.eq_empty_iff_forall_notMem.mpr hpf)).resolve_left (by omega)),
          fun h ↦ by simp [Finset.mem_singleton.mp h, hN]⟩
      · simp only [Finset.notMem_empty, iff_false]; omega]
    split_ifs <;> simp
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    let g : ℕ → ℝ := fun n ↦ c ^ ArithmeticFunction.cardFactors n / ((multFuncG n) ^ 2 * (n : ℝ))
    let F_ins := (Finset.Icc 1 N).filter (fun n ↦ ∀ q ∈ n.primeFactors, q ∈ insert p P)
    let F_P := (Finset.Icc 1 N).filter (fun m ↦ ∀ q ∈ m.primeFactors, q ∈ P)
    let e : ℕ → ℕ × ℕ := fun n ↦ (n.factorization p, n / p ^ n.factorization p)
    have hmaps : ∀ n ∈ F_ins, e n ∈ Finset.range (N + 1) ×ˢ F_P := fun n hn ↦ by
      obtain ⟨hnI, hnsupp⟩ := Finset.mem_filter.mp hn; obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
      have hpe_dvd := Nat.ordProj_dvd n p
      have hm0 : n / p ^ n.factorization p ≠ 0 :=
        (Nat.div_ne_zero_iff_of_dvd hpe_dvd).mpr ⟨by omega, pow_ne_zero _ hp.ne_zero⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (lt_of_lt_of_le
        (Nat.lt_pow_self one_lt_two)
        ((Nat.pow_le_pow_left hp.two_le _).trans ((Nat.le_of_dvd hn1 hpe_dvd).trans hnN))).le),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0,
          (Nat.div_le_self n _).trans hnN⟩, fun q hq ↦ ?_⟩⟩
      obtain ⟨hq_p, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
      exact (Finset.mem_insert.mp (hnsupp q (Nat.mem_primeFactors.mpr
        ⟨hq_p, hq_dvd.trans (Nat.div_dvd_of_dvd hpe_dvd), by omega⟩))).resolve_left
        fun hq_eq ↦ absurd (hq_eq ▸ hq_dvd) (Nat.not_dvd_ordCompl hp (by omega))
    have hinj : Set.InjOn e (F_ins : Set ℕ) := fun n₁ _ n₂ _ heq ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact (Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p)).symm.trans ((congrArg₂ (· * ·)
        (congrArg (p ^ ·) h1) h2).trans (Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p)))
    have hfactor : ∀ n ∈ F_ins, g n =
        ((c / (p : ℝ)) ^ (e n).1 / ((e n).1.factorial : ℝ) ^ 2) * g (e n).2 := fun n hn ↦ by
      set k := n.factorization p; set m := n / p ^ k
      have hn_eq : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
      have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hn_eq; exact hn0 hn_eq.symm
      have hcop : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn0)).pow_left k
      dsimp only [g, e]
      rw [show ArithmeticFunction.cardFactors n = k + ArithmeticFunction.cardFactors m by
          rw [← hn_eq, ArithmeticFunction.cardFactors_mul (pow_ne_zero k hp.ne_zero) hm0,
            ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hp,
            mul_one],
        show multFuncG n = (k.factorial : ℝ) * multFuncG m by
          rw [← hn_eq, multFuncG_mul hcop, multFuncG_prime_pow hp k],
        show (n : ℝ) = (p : ℝ) ^ k * (m : ℝ) by rw [← hn_eq]; push_cast; rfl,
        pow_add, mul_pow, div_pow]; ring
    let f_pair : ℕ × ℕ → ℝ := fun x ↦ ((c / (p : ℝ)) ^ x.1 / (x.1.factorial : ℝ) ^ 2) * g x.2
    have hsum_le : ∑ n ∈ F_ins, g n ≤
        (∑ k ∈ Finset.range (N + 1), (c / (p : ℝ)) ^ k / (k.factorial : ℝ) ^ 2) *
          ∑ m ∈ F_P, g m :=
      (Finset.sum_congr rfl hfactor).trans_le <|
        (Finset.sum_image (f := f_pair) (fun _ ha _ hb h ↦ hinj ha hb h)).symm.trans_le <|
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ ↦ by dsimp only [f_pair, g]; positivity).trans_eq <| by
              rw [Finset.sum_product, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [f_pair]; rw [Finset.mul_sum]
    have hpow_le : ∑ k ∈ Finset.range (N + 1), (c / (p : ℝ)) ^ k / (k.factorial : ℝ) ^ 2 ≤
        Real.exp (c / (p : ℝ)) := by
      refine (Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_left
        (pow_nonneg (div_nonneg hc (Nat.cast_nonneg p)) k)
        (Nat.cast_pos.mpr (Nat.factorial_pos k)) ?_).trans
        (Real.sum_le_exp_of_nonneg (div_nonneg hc (Nat.cast_nonneg p)) (N + 1))
      rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg _)
        (Nat.one_le_cast.mpr (Nat.factorial_pos k))
    refine hsum_le.trans ((mul_le_mul hpow_le
      (ih fun q hq ↦ hP q (Finset.mem_insert_of_mem hq))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Real.exp_nonneg _)).trans_eq ?_)
    rw [← Real.exp_add, Finset.sum_insert hpP]; congr 1; ring

private noncomputable def prodBlockCoeff (J : ℕ) (T : ℝ) (a : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
      p ∈ (Finset.Icc 1 J).biUnion (fun j ↦ primeBlock j T) then
    ∏ j ∈ Finset.Icc 1 J, a j (blockFactor j T n)
  else 0
private lemma prodBlockCoeff_def (J : ℕ) (T : ℝ) (a : ℕ → ℕ → ℝ) (n : ℕ) :
    prodBlockCoeff J T a n =
      if n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
          p ∈ (Finset.Icc 1 J).biUnion (fun j ↦ primeBlock j T) then
        ∏ j ∈ Finset.Icc 1 J, a j (blockFactor j T n)
      else 0 := by rfl
private lemma prodBlockCoeff_sq (J : ℕ) (T : ℝ) (a : ℕ → ℕ → ℝ) (n : ℕ) :
    prodBlockCoeff J T (fun j m ↦ (a j m) ^ 2) n = (prodBlockCoeff J T a n) ^ 2 := by
  rw [prodBlockCoeff_def, prodBlockCoeff_def]; split_ifs <;> simp [Finset.prod_pow]

private lemma prod_blockSum_eq_sum_prodBlockCoeff {R : Type*} [CommSemiring R]
    (castR : ℝ →+* R) (φ : ℕ → R) (hφ1 : φ 1 = 1)
    (hφmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a * φ b)
    (J : ℕ) {T : ℝ} (hT : 1 < T) (N : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (hsupp : ∀ j ∈ Finset.Icc 1 J, ∀ n : ℕ, a j n ≠ 0 →
      1 ≤ n ∧ n ≤ N j ∧ ∀ p ∈ n.primeFactors, p ∈ primeBlock j T) :
    (∏ j ∈ Finset.Icc 1 J, ∑ n ∈ Finset.Icc 1 (N j), castR (a j n) * φ n) =
      ∑ n ∈ Finset.Icc 1 (∏ j ∈ Finset.Icc 1 J, N j),
        castR (prodBlockCoeff J T a n) * φ n := by
  induction J with
  | zero => simp [prodBlockCoeff_def, hφ1]
  | @succ J ih =>
    set P := ∏ j ∈ Finset.Icc 1 J, N j
    have hnot : J + 1 ∉ Finset.Icc 1 J := by simp
    have hIcc : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsuppJ : ∀ j ∈ Finset.Icc 1 J, ∀ n : ℕ, a j n ≠ 0 →
        1 ≤ n ∧ n ≤ N j ∧ ∀ p ∈ n.primeFactors, p ∈ primeBlock j T :=
      fun j hj ↦ hsupp j (Finset.Icc_subset_Icc_right (Nat.le_succ J) hj)
    rw [hIcc, Finset.prod_insert hnot, mul_comm (∑ n ∈ Finset.Icc 1 (N (J + 1)), _), ih hsuppJ,
      Finset.sum_mul_sum, ← Finset.sum_product', Finset.prod_insert hnot, mul_comm (N (J + 1)) P]
    have hbf_cop : ∀ m d : ℕ, m ≠ 0 → d ≠ 0 →
        (∀ p ∈ m.primeFactors, p ∈ (Finset.Icc 1 J).biUnion (primeBlock · T)) →
        (∀ p ∈ d.primeFactors, p ∈ primeBlock (J + 1) T) →
        (∀ j ∈ Finset.Icc 1 J, blockFactor j T (m * d) = blockFactor j T m) ∧
          blockFactor (J + 1) T (m * d) = d := fun m d hm hd hmP hdP ↦
      ⟨fun j hj ↦ by
        rw [blockFactor_mul hm hd, blockFactor_def (n := d), Finset.filter_eq_empty_iff.mpr
          fun p hp hpb ↦ Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj).1
            (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2) hT) hpb (hdP p hp),
          Finset.prod_empty, mul_one], by
        rw [blockFactor_mul hm hd, blockFactor_def (n := m), blockFactor_def (n := d),
          Finset.filter_eq_empty_iff.mpr (fun p hp ↦
            let ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp (hmP p hp)
            Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hi).1
              (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2) hT) hpi),
          Finset.prod_empty, one_mul, Finset.filter_true_of_mem hdP,
          prod_primeFactors_pow_factorization hd]⟩
    have hextract : ∀ {x : ℕ × ℕ},
        (castR (prodBlockCoeff J T a x.1) * φ x.1) * (castR (a (J + 1) x.2) * φ x.2) ≠ 0 →
        (x.1 ≠ 0 ∧ ∀ p ∈ x.1.primeFactors, p ∈ (Finset.Icc 1 J).biUnion (primeBlock · T)) ∧
          (x.2 ≠ 0 ∧ ∀ p ∈ x.2.primeFactors, p ∈ primeBlock (J + 1) T) := fun {x} hx ↦ by
      have h1 : prodBlockCoeff J T a x.1 ≠ 0 := fun h0 ↦ by simp [h0] at hx
      have h2 : a (J + 1) x.2 ≠ 0 := fun h0 ↦ by simp [h0] at hx
      rw [prodBlockCoeff_def] at h1; split_ifs at h1 with c1 <;> [skip; exact absurd rfl h1]
      obtain ⟨hx2_pos, _, hx2P⟩ := hsupp (J + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) x.2 h2
      exact ⟨c1, ⟨by omega, hx2P⟩⟩
    refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x.1 * x.2) ?_ ?_ ?_ ?_
    · intro x hx _; obtain ⟨hm, hd⟩ := Finset.mem_product.mp hx
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hd).1,
        Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hd).2⟩
    · intro x₁ _ hne₁ x₂ _ hne₂ heq
      obtain ⟨hm₁, hd₁⟩ := hextract hne₁; obtain ⟨hm₂, hd₂⟩ := hextract hne₂
      have hd_eq : x₁.2 = x₂.2 := by
        rw [← (hbf_cop x₁.1 x₁.2 hm₁.1 hd₁.1 hm₁.2 hd₁.2).2, heq,
          (hbf_cop x₂.1 x₂.2 hm₂.1 hd₂.1 hm₂.2 hd₂.2).2]
      exact Prod.ext (mul_right_cancel₀ hd₁.1 (heq.trans (by rw [hd_eq]))) hd_eq
    · intro n _ hne
      have hs_ne : prodBlockCoeff (J + 1) T a n ≠ 0 := fun h0 ↦ by simp [h0] at hne
      rw [prodBlockCoeff_def] at hs_ne
      split_ifs at hs_ne with hcond <;> [skip; exact absurd rfl hs_ne]
      rw [hIcc, Finset.prod_insert hnot] at hs_ne
      set d := blockFactor (J + 1) T n; set m := ∏ j ∈ Finset.Icc 1 J, blockFactor j T n
      have hmd : m * d = n := by
        have h := prod_blockFactor_eq_self hT hcond.1 hcond.2
        rwa [hIcc, Finset.prod_insert hnot, mul_comm] at h
      have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hmd; exact hcond.1 hmd.symm
      have hd0 : d ≠ 0 := (blockFactor_pos (J + 1) T n).ne'
      have hmP : ∀ p ∈ m.primeFactors, p ∈ (Finset.Icc 1 J).biUnion (primeBlock · T) :=
        fun p hp ↦ by
          obtain ⟨j, hj, hpd⟩ :=
            ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff
              (fun j ↦ blockFactor j T n)).mp (Nat.dvd_of_mem_primeFactors hp)
          exact Finset.mem_biUnion.mpr ⟨j, hj, (Finset.mem_filter.mp
            (primeFactors_blockFactor_subset j T n p (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors hp, hpd, (blockFactor_pos j T n).ne'⟩))).2⟩
      have hdP : ∀ p ∈ d.primeFactors, p ∈ primeBlock (J + 1) T := fun p hp ↦
        (Finset.mem_filter.mp (primeFactors_blockFactor_subset (J + 1) T n p hp)).2
      have hms_eq : prodBlockCoeff J T a m = ∏ j ∈ Finset.Icc 1 J, a j (blockFactor j T n) := by
        rw [prodBlockCoeff_def, ite_eq_left_iff.mpr (absurd ⟨hm0, hmP⟩)]
        exact Finset.prod_congr rfl fun j hj ↦ by
          have := (hbf_cop m d hm0 hd0 hmP hdP).1 j hj; rw [hmd] at this; rw [this]
      have hm_le : m ≤ P := Finset.prod_le_prod fun j hj ↦ by
        by_contra hgt; exact (hms_eq ▸ right_ne_zero_of_mul hs_ne)
          (hms_eq ▸ Finset.prod_eq_zero hj (by by_contra hnz; exact hgt (hsuppJ j hj _ hnz).2.1))
      have hd_le : d ≤ N (J + 1) := (hsupp (J + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) d
        (fun h0 ↦ hs_ne (mul_eq_zero_of_left h0 _))).2.1
      refine ⟨(m, d), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hm_le⟩,
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, hd_le⟩⟩, fun hz ↦ hne ?_, hmd⟩
      rw [prodBlockCoeff_def, ite_eq_left_iff.mpr (absurd hcond), hIcc, Finset.prod_insert hnot,
        ← hms_eq, map_mul, ← hmd, (hbf_cop m d hm0 hd0 hmP hdP).2, hφmul m d hm0 hd0]
      exact (by ring : (castR (a (J + 1) d) * castR (prodBlockCoeff J T a m)) * (φ m * φ d) =
        (castR (prodBlockCoeff J T a m) * φ m) * (castR (a (J + 1) d) * φ d)).trans hz
    · intro x _ hne; obtain ⟨hm, hd⟩ := hextract hne
      have hprod_cond : x.1 * x.2 ≠ 0 ∧ ∀ p ∈ (x.1 * x.2).primeFactors,
          p ∈ (Finset.Icc 1 (J + 1)).biUnion (primeBlock · T) := by
        refine ⟨mul_ne_zero hm.1 hd.1, fun p hp ↦ ?_⟩
        rw [Nat.primeFactors_mul hm.1 hd.1, Finset.mem_union] at hp
        rcases hp with hpm | hpd
        · obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp (hm.2 p hpm)
          exact Finset.mem_biUnion.mpr ⟨j, Finset.Icc_subset_Icc_right (Nat.le_succ J) hj, hpj⟩
        · exact Finset.mem_biUnion.mpr ⟨J + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hd.2 p hpd⟩
      have hcop := hbf_cop x.1 x.2 hm.1 hd.1 hm.2 hd.2
      rw [prodBlockCoeff_def (J + 1), ite_eq_left_iff.mpr (absurd hprod_cond), hIcc,
        Finset.prod_insert hnot, hcop.2,
        Finset.prod_congr rfl (fun j hj ↦ congrArg (a j) (hcop.1 j hj)),
        ← show prodBlockCoeff J T a x.1 = ∏ j ∈ Finset.Icc 1 J, a j (blockFactor j T x.1) from by
          rw [prodBlockCoeff_def, ite_eq_left_iff.mpr (absurd hm)],
        map_mul, hφmul x.1 x.2 hm.1 hd.1]; ring

private lemma prod_dirichlet_eq_and_diag (J : ℕ) {T : ℝ} (hT : 1 < T) (N : ℕ → ℕ)
    (a : ℕ → ℕ → ℝ) (hsupp : ∀ j ∈ Finset.Icc 1 J, ∀ n : ℕ, a j n ≠ 0 →
      1 ≤ n ∧ n ≤ N j ∧ ∀ p ∈ n.primeFactors, p ∈ primeBlock j T) :
    (∀ s : ℂ, ∏ j ∈ Finset.Icc 1 J, ∑ n ∈ Finset.Icc 1 (N j), (a j n : ℂ) * (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 (∏ j ∈ Finset.Icc 1 J, N j),
        (prodBlockCoeff J T a n : ℂ) * (n : ℂ) ^ (-s)) ∧
    (∑ n ∈ Finset.Icc 1 (∏ j ∈ Finset.Icc 1 J, N j), (prodBlockCoeff J T a n) ^ 2 / (n : ℝ) =
      ∏ j ∈ Finset.Icc 1 J, ∑ n ∈ Finset.Icc 1 (N j), (a j n) ^ 2 / (n : ℝ)) := by
  refine ⟨fun s ↦ prod_blockSum_eq_sum_prodBlockCoeff Complex.ofRealHom (fun n ↦ (n : ℂ) ^ (-s))
      (by simp) (fun m d _ _ ↦ natCast_mul_cpow_neg m d s) J hT N a hsupp, ?_⟩
  have hreal := prod_blockSum_eq_sum_prodBlockCoeff (RingHom.id ℝ) (fun n : ℕ ↦ 1 / (n : ℝ))
    (by simp) (fun m d _ _ ↦ by push_cast; ring) J hT N (fun j n ↦ (a j n) ^ 2)
    (fun j hj n hnz ↦ hsupp j hj n (fun h0 ↦ by simp [h0] at hnz))
  simp only [RingHom.id_apply, mul_one_div] at hreal
  simp_rw [← prodBlockCoeff_sq]; exact hreal.symm

/-! ## Section 2: Auxiliary Block Polynomials `auxPolyQ` and `shortPoly^2` Coefficient Bounds -/

private noncomputable def qCoeff (k : ℝ) (j : ℕ) (T : ℝ) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧
      ArithmeticFunction.cardFactors n = auxExpR k * blockDeg k j T then
    (64 * max (2 : ℝ) (k + 3 / 2) / (blockDeg k j T : ℝ)) ^ (auxExpR k * blockDeg k j T) *
      (((auxExpR k * blockDeg k j T).factorial : ℝ) / multFuncG n)
  else 0

private lemma qCoeff_def (k : ℝ) (j : ℕ) (T : ℝ) (n : ℕ) :
    qCoeff k j T n =
      if n ≠ 0 ∧ (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧
          ArithmeticFunction.cardFactors n = auxExpR k * blockDeg k j T then
        (64 * max (2 : ℝ) (k + 3 / 2) / (blockDeg k j T : ℝ)) ^ (auxExpR k * blockDeg k j T) *
          (((auxExpR k * blockDeg k j T).factorial : ℝ) / multFuncG n)
      else 0 := by rfl

private lemma qCoeff_support {k : ℝ} {j : ℕ} {T : ℝ} (hT : 1 < T) {n : ℕ}
    (hn : qCoeff k j T n ≠ 0) :
    1 ≤ n ∧ n ≤ ⌊T ^ kirilaAlpha j T⌋₊ ^ (auxExpR k * blockDeg k j T) ∧
      ∀ p ∈ n.primeFactors, p ∈ primeBlock j T := by
  rw [qCoeff_def] at hn; split_ifs at hn with h
  · exact ⟨Nat.pos_of_ne_zero h.1, le_pow_of_primeFactors_subset h.1
      (fun p hp ↦ (prime_and_le_of_mem_primeBlock (h.2.1 p hp)).2)
      (one_le_floor_alpha hT) h.2.2.le, h.2.1⟩
  · exact absurd rfl hn

private lemma auxPolyQ_pow_eq_sum_qCoeff (k : ℝ) (j : ℕ) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    (auxPolyQ k j T s) ^ auxExpR k =
      ∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (auxExpR k * blockDeg k j T)),
        (qCoeff k j T n : ℂ) * (n : ℂ) ^ (-s) := by
  set R := auxExpR k; set K := blockDeg k j T; set N := ⌊T ^ kirilaAlpha j T⌋₊ ^ (R * K)
  have hP : ∀ p ∈ primeBlock j T, p.Prime := fun _ hp ↦ (prime_and_le_of_mem_primeBlock hp).1
  rw [auxPolyQ_def, mul_div_right_comm, ← pow_mul, mul_comm K R, mul_pow, blockPrimePoly_def,
    sum_prime_pow_eq_sum_smooth (fun n : ℕ ↦ (n : ℂ) ^ (-s)) (by simp)
      (fun a b _ _ ↦ natCast_mul_cpow_neg a b s) (primeBlock j T) hP (R * K) N
      (fun n hn hsub hOm ↦ le_pow_of_primeFactors_subset hn
        (fun p hp ↦ (prime_and_le_of_mem_primeBlock (hsub p hp)).2)
        (one_le_floor_alpha hT) hOm.le),
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  split_ifs with hcond
  · rw [qCoeff_def, ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨hn0, hcond⟩ hc), ← multFuncG_nat_cast]
    push_cast; ring
  · rw [qCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2⟩ hcond]; simp

private lemma sum_qCoeff_sq_div_le (k : ℝ) (j : ℕ) {T : ℝ} (hT : 1 < T) :
    ∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (auxExpR k * blockDeg k j T)),
        (qCoeff k j T n) ^ 2 / (n : ℝ) ≤
      ((64 * max (2 : ℝ) (k + 3 / 2)) ^ 2 * (auxExpR k : ℝ) *
        (∑ p ∈ primeBlock j T, (1 / (p : ℝ))) / (blockDeg k j T : ℝ)) ^
        (auxExpR k * blockDeg k j T) := by
  set R := auxExpR k; set K := blockDeg k j T; set N := ⌊T ^ kirilaAlpha j T⌋₊ ^ (R * K)
  set A_k : ℝ := 64 * max (2 : ℝ) (k + 3 / 2)
  have hP : ∀ p ∈ primeBlock j T, p.Prime := fun _ hp ↦ (prime_and_le_of_mem_primeBlock hp).1
  let S := (Finset.Icc 1 N).filter (fun n ↦
    (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ ArithmeticFunction.cardFactors n = R * K)
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (qCoeff k j T n) ^ 2 / (n : ℝ) =
      ∑ n ∈ S, ((A_k / (K : ℝ)) ^ (2 * (R * K)) *
        (((R * K).factorial : ℝ) / multFuncG n) ^ 2 / (n : ℝ)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    split_ifs with hcond
    · rw [qCoeff_def, ite_eq_left_iff.mpr (absurd ⟨hn0, hcond⟩),
        mul_pow, ← pow_mul, mul_comm (R * K) 2, mul_div_assoc]
    · rw [qCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2⟩ hcond]; simp
  have hterm_le : ∀ n ∈ S,
      (A_k / (K : ℝ)) ^ (2 * (R * K)) * (((R * K).factorial : ℝ) / multFuncG n) ^ 2 /
          (n : ℝ) ≤ (A_k / (K : ℝ)) ^ (2 * (R * K)) * ((R * K).factorial : ℝ) *
          (((R * K).factorial : ℝ) / multFuncG n * (1 / (n : ℝ))) := fun n _ ↦ by
    have h1 := div_le_self (Nat.cast_nonneg (R * K).factorial) (one_le_multFuncG n)
    have hmg_pos := multFuncG_pos n
    calc _ = ((A_k / (K : ℝ)) ^ (2 * (R * K)) * (((R * K).factorial : ℝ) / multFuncG n)) *
            (((R * K).factorial : ℝ) / multFuncG n * (1 / (n : ℝ))) := by ring
      _ ≤ _ := by gcongr
  have hsum_cast : (∑ n ∈ S, ((R * K).factorial : ℝ) / multFuncG n * (1 / (n : ℝ))) =
      (∑ p ∈ primeBlock j T, (1 / (p : ℝ))) ^ (R * K) := by
    rw [sum_prime_pow_eq_sum_smooth (fun n : ℕ ↦ (1 / (n : ℝ))) (by simp)
      (fun a b _ _ ↦ by push_cast; ring) (primeBlock j T) hP (R * K) N
      (fun n hn hsub hOm ↦ le_pow_of_primeFactors_subset hn
        (fun p hp ↦ (prime_and_le_of_mem_primeBlock (hsub p hp)).2)
        (one_le_floor_alpha hT) hOm.le)]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [multFuncG_nat_cast]
  have hbase_le : (A_k / (K : ℝ)) ^ (2 * (R * K)) * ((R * K).factorial : ℝ) *
      (∑ p ∈ primeBlock j T, (1 / (p : ℝ))) ^ (R * K) ≤
      (A_k ^ 2 * (R : ℝ) * (∑ p ∈ primeBlock j T, (1 / (p : ℝ))) / (K : ℝ)) ^ (R * K) := by
    rcases eq_or_ne K 0 with hK0 | hK0; · simp [hK0]
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
    calc _ ≤ (A_k / (K : ℝ)) ^ (2 * (R * K)) * ((R * K : ℕ) : ℝ) ^ (R * K) *
            (∑ p ∈ primeBlock j T, (1 / (p : ℝ))) ^ (R * K) := by
          gcongr; exact_mod_cast Nat.factorial_le_pow (R * K)
      _ = (A_k ^ 2 * (R : ℝ) * (∑ p ∈ primeBlock j T, (1 / (p : ℝ))) / (K : ℝ)) ^ (R * K) := by
          rw [pow_mul, Nat.cast_mul, ← mul_pow, ← mul_pow]; congr 1; field_simp [hK_pos.ne']
  rw [hsum_eq]
  exact ((Finset.sum_le_sum hterm_le).trans_eq
    (by rw [← Finset.mul_sum, hsum_cast])).trans hbase_le

private noncomputable def shortSqBlockCoeff (k : ℝ) (j : ℕ) (T α : ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors, blockCoeff k j T α a * blockCoeff k j T α (m / a)

private lemma shortSqBlockCoeff_support {k : ℝ} {j : ℕ} {T α : ℝ} (hT : 1 < T) {m : ℕ}
    (hm : shortSqBlockCoeff k j T α m ≠ 0) :
    1 ≤ m ∧ m ≤ ⌊T ^ kirilaAlpha j T⌋₊ ^ (2 * blockDeg k j T) ∧
      ∀ p ∈ m.primeFactors, p ∈ primeBlock j T := by
  dsimp only [shortSqBlockCoeff] at hm
  obtain ⟨a, ha_div, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hm0 : m ≠ 0 := (Nat.mem_divisors.mp ha_div).2
  have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hm0 (Nat.mem_divisors.mp ha_div).1
  have hb0 : m / a ≠ 0 :=
    (Nat.div_ne_zero_iff_of_dvd (Nat.mem_divisors.mp ha_div).1).mpr ⟨hm0, ha0⟩
  have hmul : a * (m / a) = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha_div).1
  have hi1 : blockIndicator k j T a ≠ 0 :=
    fun hz ↦ left_ne_zero_of_mul ha_ne (by simp [blockCoeff_def, hz])
  have hi2 : blockIndicator k j T (m / a) ≠ 0 :=
    fun hz ↦ right_ne_zero_of_mul ha_ne (by simp [blockCoeff_def, hz])
  rw [blockIndicator_def] at hi1 hi2
  split_ifs at hi1 with c1 <;> [skip; exact absurd rfl hi1]
  split_ifs at hi2 with c2 <;> [skip; exact absurd rfl hi2]
  have hmP : ∀ p ∈ m.primeFactors, p ∈ primeBlock j T := fun p hp ↦ by
    rw [← hmul, Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
    exact hp.elim (c1.2.1 p) (c2.2.1 p)
  have hmOm : ArithmeticFunction.cardFactors m ≤ 2 * blockDeg k j T := by
    rw [← hmul, ArithmeticFunction.cardFactors_mul ha0 hb0]; omega
  exact ⟨Nat.pos_of_ne_zero hm0, le_pow_of_primeFactors_subset hm0
    (fun p hp ↦ (prime_and_le_of_mem_primeBlock (hmP p hp)).2)
    (one_le_floor_alpha hT) hmOm, hmP⟩

private lemma blockPoly_sq_eq_sum_shortSqBlockCoeff (k : ℝ) (j : ℕ) {T : ℝ} (hT : 1 < T)
    (s : ℂ) (α : ℝ) :
    (blockPoly k j T s α) ^ 2 =
      ∑ m ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (2 * blockDeg k j T)),
        (shortSqBlockCoeff k j T α m : ℂ) * (m : ℂ) ^ (-s) := by
  set M_j := ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T
  rw [blockPoly_eq_sum_blockCoeff k j hT s α, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ ab ∈ Finset.Icc 1 M_j ×ˢ Finset.Icc 1 M_j,
      ab.1 * ab.2 ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (2 * blockDeg k j T)) :=
    fun ab hab ↦ by
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have hmul_le : ab.1 * ab.2 ≤ M_j ^ 2 :=
        (Nat.mul_le_mul (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2).trans_eq (sq M_j).symm
      rw [← pow_mul, mul_comm (blockDeg k j T) 2] at hmul_le
      exact Finset.mem_Icc.mpr
        ⟨Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1, hmul_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  rw [Finset.sum_congr rfl fun ab hab ↦ by
      rw [show ((blockCoeff k j T α ab.1 : ℂ) * (ab.1 : ℂ) ^ (-s)) *
          ((blockCoeff k j T α ab.2 : ℂ) * (ab.2 : ℂ) ^ (-s)) =
          ((blockCoeff k j T α ab.1 * blockCoeff k j T α ab.2 : ℝ) : ℂ) * (m : ℂ) ^ (-s) by
        rw [← (Finset.mem_filter.mp hab).2, Complex.ofReal_mul, natCast_mul_cpow_neg]; ring],
    ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 2; rw [shortSqBlockCoeff,
    (Nat.sum_divisorsAntidiagonal fun a b ↦ blockCoeff k j T α a * blockCoeff k j T α b).symm]
  refine Finset.sum_subset (fun ab hab ↦ Nat.mem_divisorsAntidiagonal.mpr
    ⟨(Finset.mem_filter.mp hab).2, hm0⟩) fun ab hab hnot ↦ ?_
  obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  have ha0 := left_ne_zero_of_mul (hmul.symm ▸ hm0)
  have hb0 := right_ne_zero_of_mul (hmul.symm ▸ hm0)
  have hlt : M_j < ab.1 ∨ M_j < ab.2 := by
    by_contra hle; push Not at hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, hle.1⟩,
       Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb0, hle.2⟩⟩, hmul⟩)
  rcases hlt with h1 | h2 <;> simp [blockCoeff_eq_zero_of_gt hT (by assumption)]

private lemma sum_divisors_inv_multFuncG_eq :
    ∀ m : ℕ, m ≠ 0 →
      ∑ a ∈ m.divisors, 1 / (multFuncG a * multFuncG (m / a)) =
        (2 : ℝ) ^ ArithmeticFunction.cardFactors m / multFuncG m := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm0; rcases eq_or_ne m 1 with rfl | hm1; · simp
    set p := m.minFac; have hp : p.Prime := Nat.minFac_prime hm1
    set r := m.factorization p
    have hr1 : 1 ≤ r := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
    set m' := m / p ^ r; have hm_eq : p ^ r * m' = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hm'0 : m' ≠ 0 := fun h ↦ by simp [h] at hm_eq; exact hm0 hm_eq.symm
    have hm'_lt : m' < m := (one_mul m').symm ▸ hm_eq ▸
      Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega)) (Nat.pos_of_ne_zero hm'0)
    have hcop : Nat.Coprime (p ^ r) m' :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm0)).pow_left r
    have hsum_pr : ∑ u ∈ (p ^ r).divisors, 1 / (multFuncG u * multFuncG (p ^ r / u)) =
        (2 : ℝ) ^ r / (r.factorial : ℝ) := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
      have hterm : ∀ i ∈ Finset.range (r + 1),
          1 / (multFuncG (p ^ i) * multFuncG (p ^ r / p ^ i)) =
            ((r.choose i : ℕ) : ℝ) / (r.factorial : ℝ) := fun i hi ↦ by
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.pow_div hir hp.pos, multFuncG_prime_pow hp i, multFuncG_prime_pow hp (r - i)]
        have hch : (r.choose i : ℝ) * (i.factorial : ℝ) * ((r - i).factorial : ℝ) =
            (r.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
        rw [div_eq_div_iff (by positivity) (by positivity), ← hch]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
    have hprod_bij : ∑ a ∈ m.divisors, 1 / (multFuncG a * multFuncG (m / a)) =
        (∑ u ∈ (p ^ r).divisors, 1 / (multFuncG u * multFuncG (p ^ r / u))) *
          (∑ v ∈ m'.divisors, 1 / (multFuncG v * multFuncG (m' / v))) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine (Finset.sum_bij (fun uv _ ↦ uv.1 * uv.2) ?_ ?_ ?_ ?_).symm
      · intro uv huv; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        exact Nat.mem_divisors.mpr
          ⟨hm_eq ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv), hm0⟩
      · intro uv₁ h₁ uv₂ h₂ heq
        obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp h₁
        obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp h₂
        have hu_eq : uv₁.1 = uv₂.1 := dvd_antisymm
          ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hu₁) |>.coprime_dvd_right
            (Nat.dvd_of_mem_divisors hv₂)).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
          ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hu₂) |>.coprime_dvd_right
            (Nat.dvd_of_mem_divisors hv₁)).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _))
        exact Prod.ext hu_eq (Nat.mul_left_cancel (Nat.pos_of_mem_divisors hu₁)
          (heq.trans (by rw [hu_eq])))
      · intro a ha
        exact ⟨(a.gcd (p ^ r), a.gcd m'), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.gcd_dvd_right _ _, pow_ne_zero _ hp.ne_zero⟩, Nat.mem_divisors.mpr
          ⟨Nat.gcd_dvd_right _ _, hm'0⟩⟩, (hcop.gcd_mul a).symm.trans (Nat.gcd_eq_left
          (hm_eq ▸ Nat.dvd_of_mem_divisors ha))⟩
      · intro uv huv; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        have hudvd := Nat.dvd_of_mem_divisors hu; have hvdvd := Nat.dvd_of_mem_divisors hv
        have hdiv_eq : m / (uv.1 * uv.2) = (p ^ r / uv.1) * (m' / uv.2) := by
          refine Nat.eq_of_mul_eq_mul_left
            (mul_pos (Nat.pos_of_mem_divisors hu) (Nat.pos_of_mem_divisors hv)) ?_
          rw [Nat.mul_div_cancel' (hm_eq ▸ mul_dvd_mul hudvd hvdvd), ← hm_eq,
            show uv.1 * uv.2 * ((p ^ r / uv.1) * (m' / uv.2)) =
              (uv.1 * (p ^ r / uv.1)) * (uv.2 * (m' / uv.2)) by ring,
            Nat.mul_div_cancel' hudvd, Nat.mul_div_cancel' hvdvd]
        rw [hdiv_eq, multFuncG_mul ((hcop.coprime_dvd_left hudvd).coprime_dvd_right hvdvd),
          multFuncG_mul ((hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hudvd)).coprime_dvd_right
            (Nat.div_dvd_of_dvd hvdvd))]; ring
    rw [hprod_bij, hsum_pr, ih m' hm'_lt hm'0, ← hm_eq,
      ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) hm'0,
      ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hp, mul_one,
      multFuncG_mul hcop, multFuncG_prime_pow hp r, pow_add]; ring

private lemma sum_shortSqBlockCoeff_sq_div_le (k : ℝ) (j : ℕ) {T : ℝ} (hT : 1 < T) (α : ℝ) :
    ∑ m ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (2 * blockDeg k j T)),
        (shortSqBlockCoeff k j T α m) ^ 2 / (m : ℝ) ≤
      Real.exp ((2 * α) ^ 2 * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) := by
  set N := ⌊T ^ kirilaAlpha j T⌋₊ ^ (2 * blockDeg k j T)
  have hP : ∀ p ∈ primeBlock j T, p.Prime := fun _ hp ↦ (prime_and_le_of_mem_primeBlock hp).1
  have hcoeff_bd : ∀ m : ℕ, m ≠ 0 → |shortSqBlockCoeff k j T α m| ≤
      (2 * |α|) ^ ArithmeticFunction.cardFactors m / multFuncG m := fun m hm0 ↦ by
    dsimp only [shortSqBlockCoeff]
    have hbc : ∀ x : ℕ, |blockCoeff k j T α x| ≤
        |α| ^ ArithmeticFunction.cardFactors x / multFuncG x := fun x ↦ by
      rw [blockCoeff_def, abs_mul, abs_div, abs_pow, abs_of_pos (multFuncG_pos x)]
      exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg _) _) (multFuncG_pos x).le)
        (by rw [blockIndicator_def]; split_ifs <;> norm_num)
    calc |∑ a ∈ m.divisors, blockCoeff k j T α a * blockCoeff k j T α (m / a)|
        ≤ ∑ a ∈ m.divisors,
            |α| ^ ArithmeticFunction.cardFactors m / (multFuncG a * multFuncG (m / a)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ by
            have ha_dvd := Nat.dvd_of_mem_divisors ha
            have ha0 := ne_zero_of_dvd_ne_zero hm0 ha_dvd
            have hb0 := (Nat.div_ne_zero_iff_of_dvd ha_dvd).mpr ⟨hm0, ha0⟩
            rw [abs_mul]; refine (mul_le_mul (hbc a) (hbc (m / a)) (abs_nonneg _)
              (div_nonneg (pow_nonneg (abs_nonneg _) _) (multFuncG_pos a).le)).trans_eq ?_
            rw [div_mul_div_comm, ← pow_add, ← ArithmeticFunction.cardFactors_mul ha0 hb0,
              Nat.mul_div_cancel' ha_dvd])
      _ = |α| ^ ArithmeticFunction.cardFactors m *
            ∑ a ∈ m.divisors, 1 / (multFuncG a * multFuncG (m / a)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (2 * |α|) ^ ArithmeticFunction.cardFactors m / multFuncG m := by
          rw [sum_divisors_inv_multFuncG_eq m hm0, mul_pow]; ring
  have hsum_eq : ∑ m ∈ Finset.Icc 1 N, (shortSqBlockCoeff k j T α m) ^ 2 / (m : ℝ) =
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ ∀ p ∈ m.primeFactors, p ∈ primeBlock j T),
        (shortSqBlockCoeff k j T α m) ^ 2 / (m : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hP_m; · rfl
    rw [show shortSqBlockCoeff k j T α m = 0 from
      by_contra fun hne ↦ hP_m (shortSqBlockCoeff_support hT hne).2.2]; simp
  rw [hsum_eq]; refine (Finset.sum_le_sum fun m hm ↦ ?_).trans
    (sum_smooth_pow_div_multFuncG_sq_le (primeBlock j T) hP N (sq_nonneg _))
  have h1 := pow_le_pow_left₀ (abs_nonneg _)
    (hcoeff_bd m (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega)) 2
  rw [sq_abs, div_pow, ← pow_mul, mul_comm (ArithmeticFunction.cardFactors m) 2, pow_mul,
    show (2 * |α|) ^ 2 = (2 * α) ^ 2 by rw [mul_pow, sq_abs]; ring] at h1
  exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq (div_div _ _ _)

/-! ## Section 3: Euler Product Bounds -/

private lemma sum_primeBlock_le_log_log :
    ∃ C > 0, ∀ {M : ℕ} {T : ℝ}, 2 ≤ M →
      Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T →
      ∑ j ∈ Finset.Icc 1 (kirilaJ M T), ∑ p ∈ primeBlock j T, (1 / (p : ℝ)) ≤
        Real.log (Real.log T) + C := by
  obtain ⟨b, C_rs, hC_rs, hRS⟩ := lem_RS
  refine ⟨|b| + C_rs + 1, by positivity, fun {M T} hM hT ↦ ?_⟩
  have hexp10 : (1 : ℝ) ≤ Real.exp 10 := Real.one_le_exp (by norm_num)
  have hT_exp10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ((Real.rpow_one 10).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by have : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM; linarith))))).trans hT
  have hlogT : Real.exp 10 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_exp10
  have hT2 : 2 ≤ T := (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
    ((Real.exp_le_exp.mpr hexp10).trans hT_exp10)
  have hT1 : 1 < T := by linarith
  set J := kirilaJ M T
  have h10M : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 100 := by
    rw [zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
  have halphaJ : kirilaAlpha J T ≤ 1 := by linarith [kirilaAlpha_le_twenty_mul hT (le_refl J)]
  have hsub : (Finset.Iic ⌊T ^ kirilaAlpha J T⌋₊).filter Nat.Prime ⊆
      (Finset.Icc 1 ⌊T⌋₊).filter Nat.Prime := fun p hp ↦ by
    obtain ⟨hp_le, hp_prime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le,
      (Finset.mem_Iic.mp hp_le).trans (Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le
        hT1.le halphaJ).trans_eq (Real.rpow_one T)))⟩, hp_prime⟩
  calc ∑ j ∈ Finset.Icc 1 J, ∑ p ∈ primeBlock j T, (1 / (p : ℝ))
      = ∑ p ∈ (Finset.Iic ⌊T ^ kirilaAlpha J T⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
        rw [← Finset.sum_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦ (lt_or_gt_of_ne hne).elim
          (fun hlt ↦ primeBlock_disjoint (Finset.mem_Icc.mp hj₁).1 hlt hT1)
          (fun hlt ↦ (primeBlock_disjoint (Finset.mem_Icc.mp hj₂).1 hlt hT1).symm),
          biUnion_primeBlock_eq J hT1]
    _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊T⌋₊).filter Nat.Prime, (1 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ Real.log (Real.log T) + (|b| + C_rs + 1) := by
        linarith [le_abs_self b, (abs_le.mp (hRS hT2)).2,
          div_le_self hC_rs.le (hexp10.trans hlogT)]

private lemma blockDeg_ge_sub_add_one {M j : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hj : j ∈ Finset.Icc 1 (kirilaJ M T)) :
    kirilaJ M T - j + 1 ≤ blockDeg k j T := by
  set J := kirilaJ M T; obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
  have hT_gt_e : Real.exp 1 < T :=
    (Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])).trans_le
      ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
        (Real.one_le_rpow (by norm_num) (by positivity)))).trans hT)
  have hJ_pos := kirilaAlpha_pos (by omega : 1 ≤ J) hT_gt_e
  have ha_eq : kirilaAlpha j T = kirilaAlpha J T * (1 / 20 : ℝ) ^ (J - j) := by
    rw [kirilaAlpha_of_pos hj1 T, kirilaAlpha_of_pos (by omega : 1 ≤ J) T,
      show (20 : ℝ) ^ (J - 1) = (20 : ℝ) ^ (j - 1) * (20 : ℝ) ^ (J - j) by
        rw [← pow_add]; congr 1; omega, one_div, inv_pow]
    field_simp [(by positivity : (20 : ℝ) ^ (J - j) ≠ 0)]
  have h20_inv :
      ((1 / 20 : ℝ) ^ (J - j)) ^ (-(3 / 4 : ℝ)) = ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (J - j) := by
    rw [one_div, inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast (20 : ℝ) (J - j), ← Real.rpow_mul (by norm_num),
      mul_comm ((J - j : ℕ) : ℝ) _, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have ha_rpow : kirilaAlpha j T ^ (-(3 / 4 : ℝ)) =
      kirilaAlpha J T ^ (-(3 / 4 : ℝ)) * ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (J - j) := by
    rw [ha_eq, Real.mul_rpow hJ_pos.le (by positivity), h20_inv]
  have h20_gt : (5 : ℝ) ≤ (20 : ℝ) ^ (3 / 4 : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      (by rw [← Real.rpow_natCast ((20 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num)
  have hJ_ge : 1 ≤ Real.exp 2 * k * kirilaAlpha J T ^ (-(3 / 4 : ℝ)) := hM.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hJ_pos
      (kirilaAlpha_le_twenty_mul hT (le_refl J)) (by norm_num)) (by positivity))
  have hpow5 : ∀ m : ℕ, m + 1 ≤ 5 ^ m :=
    Nat.rec (by simp) (fun _ _ ↦ by rw [pow_succ']; omega)
  rw [blockDeg_def]; refine (Nat.cast_le (α := ℝ)).mp ?_
  calc ((J - j + 1 : ℕ) : ℝ) ≤ ((5 ^ (J - j) : ℕ) : ℝ) := Nat.cast_le.mpr (hpow5 (J - j))
    _ = 1 * (5 : ℝ) ^ (J - j) := by push_cast; ring
    _ ≤ (Real.exp 2 * k * kirilaAlpha J T ^ (-(3 / 4 : ℝ))) *
          ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (J - j) :=
        mul_le_mul hJ_ge (pow_le_pow_left₀ (by norm_num) h20_gt _) (by positivity) (by positivity)
    _ = Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)) := by rw [ha_rpow]; ring
    _ ≤ (⌈Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))⌉₊ : ℝ) := Nat.le_ceil _

private lemma exists_M_blockDiag_bound {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧
      (∀ M ≥ M₀, (1 : ℝ) ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))) ∧
      (∀ M ≥ M₀, 10 * (64 * max (2 : ℝ) (k + 3 / 2)) ^ 2 * (auxExpR k : ℝ) ≤
        (1 / 2 : ℝ) * (Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))) ∧
      (∀ M ≥ M₀, (auxExpR k : ℝ) * (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) ≤
        1 / 8) := by
  set A_k : ℝ := 64 * max (2 : ℝ) (k + 3 / 2); set R : ℕ := auxExpR k
  set c : ℝ := Real.exp 2 * k * (20 : ℝ) ^ (-(3 / 4 : ℝ)); have hc : 0 < c := by positivity
  set target : ℝ := max 1 (20 * A_k ^ 2 * (R : ℝ))
  obtain ⟨M₁, hM₁⟩ := pow_unbounded_of_one_lt (target / c) one_lt_two
  obtain ⟨M₂, hM₂⟩ := pow_unbounded_of_one_lt (8 * (R : ℝ) * (40 * Real.exp 2 * k)) one_lt_two
  have htarget_bound : ∀ M : ℕ, M₁ ≤ M →
      target ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := fun M hM1 ↦ by
    have h2_le_10 : (2 : ℝ) ^ M ≤ (10 : ℝ) ^ (3 * (M : ℝ) / 4) :=
      (pow_le_pow_left₀ zero_le_two (le_of_pow_le_pow_left₀ (b := (10 : ℝ) ^ (3 / 4 : ℝ))
        (by decide : 4 ≠ 0) (by positivity)
        (by rw [← Real.rpow_natCast ((10 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
            norm_num)) M).trans_eq (by
        rw [← Real.rpow_natCast ((10 : ℝ) ^ (3 / 4 : ℝ)) M, ← Real.rpow_mul (by norm_num)]
        congr 1; ring)
    calc target = c * (target / c) := by field_simp [hc.ne']
      _ ≤ c * (2 : ℝ) ^ M :=
          mul_le_mul_of_nonneg_left (hM₁.le.trans (pow_le_pow_right₀ one_le_two hM1)) hc.le
      _ ≤ c * (10 : ℝ) ^ (3 * (M : ℝ) / 4) := mul_le_mul_of_nonneg_left h2_le_10 hc.le
      _ = Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            show ((10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) = (10 : ℝ) ^ (3 * (M : ℝ) / 4) by
              rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring]
          dsimp only [c]; ring
  refine ⟨max 3 (max M₁ (4 * M₂)), le_max_left _ _,
    fun M hM ↦ (le_max_left _ _).trans
      (htarget_bound M ((le_max_left _ _).trans ((le_max_right _ _).trans hM))),
    fun M hM ↦ by linarith [le_max_right (1 : ℝ) (20 * A_k ^ 2 * (R : ℝ)),
      htarget_bound M ((le_max_left _ _).trans ((le_max_right _ _).trans hM))],
    fun M hM ↦ ?_⟩
  have hM2 : 4 * M₂ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have h10_ge : (2 : ℝ) ^ M₂ ≤ (10 : ℝ) ^ ((M : ℝ) / 4) :=
    (pow_le_pow_left₀ zero_le_two (by norm_num) M₂).trans
      ((by rw [← Real.rpow_natCast]; congr 1; push_cast; ring :
        (10 : ℝ) ^ M₂ = (10 : ℝ) ^ (((4 * M₂ : ℕ) : ℝ) / 4)).symm ▸
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hM2) (by norm_num)))
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (auxExpR_pos k)
  rw [show (10 : ℝ) ^ (-(M : ℝ) / 4) = ((10 : ℝ) ^ ((M : ℝ) / 4))⁻¹ by
    rw [← Real.rpow_neg (by norm_num)]; congr 1; ring]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (hM₂.le.trans h10_ge)) (by positivity)) (by positivity)).trans_eq
    (by field_simp [hR_pos.ne', hk.ne'])

private lemma prod_exp_primeBlock_le {J : ℕ} {T c C_rs : ℝ} (hc : 0 ≤ c)
    (hlogT_pos : 0 < Real.log T)
    (hPB : ∑ j ∈ Finset.Icc 1 J, ∑ p ∈ primeBlock j T, (1 / (p : ℝ)) ≤
      Real.log (Real.log T) + C_rs) :
    ∏ j ∈ Finset.Icc 1 J, Real.exp (c * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) ≤
      Real.exp (c * C_rs) * (Real.log T) ^ c := by
  rw [← Real.exp_sum, ← Finset.mul_sum]
  calc Real.exp (c * ∑ j ∈ Finset.Icc 1 J, ∑ p ∈ primeBlock j T, (1 / (p : ℝ)))
      ≤ Real.exp (c * (Real.log (Real.log T) + C_rs)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hPB hc)
    _ = Real.exp (c * C_rs) * Real.exp (Real.log (Real.log T) * c) := by
        rw [mul_add, mul_comm c (Real.log (Real.log T)), Real.exp_add, mul_comm]
    _ = Real.exp (c * C_rs) * (Real.log T) ^ c := by rw [← Real.rpow_def_of_pos hlogT_pos]

private lemma prod_blockDiag_add_qDiag_le {k : ℝ} (hk : 0 < k) {M : ℕ} (hM3 : 3 ≤ M)
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_q : 10 * (64 * max (2 : ℝ) (k + 3 / 2)) ^ 2 * (auxExpR k : ℝ) ≤
      (1 / 2 : ℝ) * (Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))) :
    ∃ C > 0, ∃ T₁ ≥ (25 : ℝ), ∀ {T : ℝ}, T₁ ≤ T →
      Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T →
      ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
        ((∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (auxExpR k * blockDeg k j T)),
            (blockCoeff k j T k n) ^ 2 / (n : ℝ)) +
          (∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (auxExpR k * blockDeg k j T)),
            (qCoeff k j T n) ^ 2 / (n : ℝ))) ≤
        C * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨C_1, hC_1, hPB1⟩ := sum_primeBlock_one_one_div_le
  obtain ⟨C_rs, _, hPB_all⟩ := sum_primeBlock_le_log_log
  set A_k : ℝ := 64 * max (2 : ℝ) (k + 3 / 2); set R : ℕ := auxExpR k
  set C_u : ℝ := 2 * A_k ^ 2 * (R : ℝ) * (1 + C_1) / (Real.exp 2 * k)
  set u₀ : ℝ := max 10 (C_u ^ 2 + 1)
  refine ⟨Real.exp (1 + k ^ 2 * C_rs), Real.exp_pos _, max 25 (Real.exp (Real.exp u₀)),
    le_max_left _ _, fun {T} hT hTM ↦ ?_⟩
  have hT_exp_u₀ : Real.exp (Real.exp u₀) ≤ T := (le_max_right _ _).trans hT
  have hT_exp10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT_exp_u₀
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 10)
    (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_exp10)
  have hT_gt_e : Real.exp 1 < T :=
    (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num))).trans_le hT_exp10
  have hT1 : 1 < T := (one_lt_exp_iff.mpr one_pos).trans hT_gt_e
  set J := kirilaJ M T
  have hj_bound : ∀ j ∈ Finset.Icc 1 J,
      (∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (R * blockDeg k j T)),
          (blockCoeff k j T k n) ^ 2 / (n : ℝ)) +
        (∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (R * blockDeg k j T)),
          (qCoeff k j T n) ^ 2 / (n : ℝ)) ≤
        (1 + (1 / 2 : ℝ) ^ (J - j + 1)) *
          Real.exp (k ^ 2 * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) := fun j hj ↦ by
    have hP : ∀ p ∈ primeBlock j T, p.Prime := fun _ hp ↦ (prime_and_le_of_mem_primeBlock hp).1
    have hj1 := (Finset.mem_Icc.mp hj).1; have hjJ := (Finset.mem_Icc.mp hj).2
    have hB_le : ∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (R * blockDeg k j T)),
        (blockCoeff k j T k n) ^ 2 / (n : ℝ) ≤
        Real.exp (k ^ 2 * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) := by
      have hsub_eq : ∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (R * blockDeg k j T)),
            (blockCoeff k j T k n) ^ 2 / (n : ℝ) =
          ∑ n ∈ (Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (R * blockDeg k j T))).filter
              (fun n ↦ ∀ p ∈ n.primeFactors, p ∈ primeBlock j T),
            (blockCoeff k j T k n) ^ 2 / (n : ℝ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with hP_n; · rfl
        simp [blockCoeff_def, show blockIndicator k j T n = 0 by
          rw [blockIndicator_def, ite_eq_right_iff]; exact fun h ↦ absurd h.2.1 hP_n]
      rw [hsub_eq]; refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
        (sum_smooth_pow_div_multFuncG_sq_le (primeBlock j T) hP _ (sq_nonneg k))
      rw [blockCoeff_def, mul_pow, div_pow, ← pow_mul, mul_comm _ 2, pow_mul]
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right
        (div_nonneg (pow_nonneg (sq_nonneg k) _) (sq_nonneg _))
        (by rw [blockIndicator_def]; split_ifs <;> norm_num))
        (Nat.cast_nonneg _)).trans_eq (div_div _ _ _)
    have hK_pos : (0 : ℝ) < (blockDeg k j T : ℝ) :=
      Nat.cast_pos.mpr (one_le_blockDeg hk hj1 hT_gt_e)
    have hbase_half : A_k ^ 2 * (R : ℝ) * (∑ p ∈ primeBlock j T, (1 / (p : ℝ))) /
        (blockDeg k j T : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hK_pos two_pos]
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
      · set u := Real.log (Real.log T)
        have hu0_le : u₀ ≤ u := by
          simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos _)
            (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_exp_u₀)
        have hu1 : 1 ≤ u :=
          (by linarith [le_max_left 10 (C_u ^ 2 + 1)] : (1 : ℝ) ≤ u₀).trans hu0_le
        have hsqrt_ge : C_u ≤ Real.sqrt u := Real.le_sqrt_of_sq_le
          ((by linarith [le_max_right 10 (C_u ^ 2 + 1)] : C_u ^ 2 ≤ u₀).trans hu0_le)
        have ha1_rpow : kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) = u * Real.sqrt u := by
          have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
          rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero, one_div,
            Real.inv_rpow (sq_nonneg u), Real.rpow_neg (sq_nonneg u), inv_inv,
            ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le,
            show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hu_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        calc (A_k ^ 2 * (R : ℝ) * ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ))) * 2
            ≤ (A_k ^ 2 * (R : ℝ) * ((1 + C_1) * u)) * 2 := by
              gcongr
              exact (hPB1 hT_exp10).trans (by linarith [le_mul_of_one_le_right hC_1.le hu1])
          _ = Real.exp 2 * k * C_u * u := by dsimp only [C_u]; field_simp [hk.ne']
          _ ≤ Real.exp 2 * k * Real.sqrt u * u := by gcongr
          _ ≤ 1 * (blockDeg k 1 T : ℝ) := by
              rw [one_mul, mul_assoc, mul_comm (Real.sqrt u) u, ← ha1_rpow, blockDeg_def]
              exact Nat.le_ceil _
      · calc (A_k ^ 2 * (R : ℝ) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) * 2
            ≤ (A_k ^ 2 * (R : ℝ) * 10) * 2 := by
              gcongr; exact sum_primeBlock_one_div_le_ten hj2 hT_exp10
          _ ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by linarith [hM_q]
          _ ≤ 1 * (blockDeg k j T : ℝ) := by
              rw [one_mul, blockDeg_def]
              exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
                (kirilaAlpha_pos hj1 hT_gt_e) (kirilaAlpha_le_twenty_mul hTM hjJ)
                (by norm_num)) (by positivity)).trans (Nat.le_ceil _)
    have hQ_le : ∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ (R * blockDeg k j T)),
        (qCoeff k j T n) ^ 2 / (n : ℝ) ≤ (1 / 2 : ℝ) ^ (J - j + 1) :=
      (sum_qCoeff_sq_div_le k j hT1).trans ((pow_le_pow_left₀ (by positivity) hbase_half _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          ((blockDeg_ge_sub_add_one hk hM_deg hTM hj).trans
            (Nat.le_mul_of_pos_left _ (auxExpR_pos k)))))
    have hexp_ge1 : 1 ≤ Real.exp (k ^ 2 * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) :=
      Real.one_le_exp (mul_nonneg (sq_nonneg k) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have := le_mul_of_one_le_right (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (J - j + 1)) hexp_ge1
    linarith
  have hsum_half : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ (N - j + 1) ≤ 1 :=
    Nat.rec (by simp) fun N ih ↦ by
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_one,
        Finset.sum_congr rfl (fun j hj ↦ show (1 / 2 : ℝ) ^ (N + 1 - j + 1) =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (N - j + 1) by
          rw [show N + 1 - j + 1 = (N - j + 1) + 1 by
            have := (Finset.mem_Icc.mp hj).2; omega, pow_succ']), ← Finset.mul_sum]
      linarith
  have h1half_le : ∏ j ∈ Finset.Icc 1 J, (1 + (1 / 2 : ℝ) ^ (J - j + 1)) ≤ Real.exp 1 :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
      (Real.add_one_le_exp _).trans_eq' (add_comm _ _)).trans
      ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.mpr (hsum_half J)))
  exact ((Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hj_bound).trans_eq
    (Finset.prod_mul_distrib)).trans ((mul_le_mul h1half_le
    (prod_exp_primeBlock_le (sq_nonneg k) hlogT_pos (hPB_all (by omega : 2 ≤ M) hTM))
    (by positivity) (by positivity)).trans_eq (by rw [Real.exp_add]; ring))

/-! ## Section 4: Dyadic and Full-Range Dirichlet Polynomial Mean-Value Helpers -/

private lemma cpow_neg_of_re_eq_half {u : ℕ} (hu : 1 ≤ u) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    (u : ℂ) ^ (-ρ) = ((1 / Real.sqrt (u : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hu0 : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  nth_rw 1 [show -ρ = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + -(ρ.im : ℂ) * Complex.I from
    Complex.ext (by simp [hre]) (by simp)]
  rw [Complex.cpow_add _ _ hu0, ← Complex.ofReal_natCast u, ← Complex.ofReal_cpow hu_pos.le,
    Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow, one_div]

private lemma re_eq_half_of_mem_zetaZerosIoc (hRH : RiemannHypothesis) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ zetaZerosIoc T) : ρ.re = 1 / 2 := by
  obtain ⟨hζ, him_pos, _⟩ := mem_zetaZerosIoc.mp hρ
  refine hRH ρ hζ (fun ⟨n, hn⟩ ↦ ?_) (fun h ↦ by simp [h] at him_pos)
  have him0 : ρ.im = 0 := by simp [hn]
  linarith

private lemma zeroCount_two_mul_le_of_five_le {x : ℝ} (hx : 5 ≤ x) :
    zeroCount (2 * x) ≤ (2 / Real.pi + 6) * x * Real.log x := by
  have hbd := (abs_le.mp (abs_zeroCount_sub_main_le (by linarith : 10 ≤ 2 * x))).2
  have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    nlinarith [Real.two_le_pi, Real.add_one_le_exp (1 : ℝ)]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))).le
  have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by positivity) (by nlinarith : 2 * x ≤ x ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have ht1 : (2 * x / (2 * Real.pi)) * Real.log (2 * x / (2 * Real.pi * Real.exp 1)) ≤
      (2 / Real.pi) * x * Real.log x :=
    (mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity)
      (div_le_self (by positivity) h2pie)).trans hlog2x) (by positivity)).trans_eq (by ring)
  have h8 : 8 * Real.log x ≤ (8 / 5 : ℝ) * x * Real.log x := by nlinarith [hx, hlogx_ge1]
  have h22 : (22 : ℝ) ≤ (22 / 5 : ℝ) * x * Real.log x := by nlinarith [hx, hlogx_ge1]
  linarith [ht1, hlog2x, h8, h22]

private lemma exists_dyadic_dirichlet_family_const (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {T V : ℝ} {U_len : ℕ} {ι : Type*} (I : Finset ι) (c : ι → ℕ → ℝ),
      25 ≤ T → Real.sqrt T ≤ V → V ≤ T → 1 ≤ U_len → (U_len : ℝ) ≤ T ^ (1 / 8 : ℝ) →
      ∑ ρ ∈ zetaZerosIoc (2 * V) \ zetaZerosIoc V,
          (zeroMultiplicity ρ : ℝ) *
            ∑ i ∈ I, ‖∑ u ∈ Finset.Icc 1 U_len, (c i u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2 ≤
        C * V * Real.log T *
          ∑ i ∈ I, ∑ u ∈ Finset.Icc 1 U_len, (c i u) ^ 2 / (u : ℝ) := by
  obtain ⟨C_N, hC_N, hN_dyad⟩ := zeroCount_dyadic_le
  obtain ⟨C_mv, hC_mv, hMV⟩ := sum_Ioc_norm_dirichletPoly_sq_le hRH
  refine ⟨C_N + C_mv * 18, by positivity,
    fun {T V U_len ι} I c hT25 hsqrt_V hVT hU1 hU_len ↦ ?_⟩
  have hT1 : 1 < T := by linarith
  have hV2 : 2 ≤ V := by linarith [Real.le_sqrt_of_sq_le (by linarith : (5 : ℝ) ^ 2 ≤ T)]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))).le
  have hU_le_T : (U_len : ℝ) ≤ T := hU_len.trans
    ((Real.rpow_le_rpow_of_exponent_le hT1.le (by norm_num)).trans_eq (Real.rpow_one T))
  have hlogU : Real.log ((U_len : ℝ) + 2) ≤ 2 * Real.log T :=
    (Real.log_le_log (by positivity) (by nlinarith : (U_len : ℝ) + 2 ≤ T ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hU2_le : (U_len : ℝ) ^ 2 ≤ V ^ (1 / 2 : ℝ) :=
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hU_len 2).trans_eq (by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by linarith)]; congr 1; norm_num)).trans
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_V (by norm_num))
  have hlogV_sq : (Real.log V) ^ 2 ≤ 16 * V ^ (1 / 2 : ℝ) := by
    have hlogV4 : Real.log V ≤ 4 * V ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < V) (1 / 4))
      rw [Real.log_rpow (by linarith)] at h; linarith
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogV4 2
    rw [mul_pow, ← Real.rpow_natCast (V ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith)] at hsq
    norm_num at hsq; exact hsq
  have hU_logV : (U_len : ℝ) ^ 2 * (Real.log V) ^ 2 ≤ 16 * V * Real.log T :=
    ((mul_le_mul hU2_le hlogV_sq (by positivity) (by positivity)).trans_eq (by
      rw [mul_left_comm, ← Real.rpow_add (by linarith),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one])).trans
      (le_mul_of_one_le_right (by linarith) hlogT_ge1)
  have hN_bd : zeroCount (2 * V) - zeroCount V ≤ C_N * V * Real.log T :=
    (hN_dyad hV2).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hVT)
      (by positivity))
  have hpre : zeroCount (2 * V) - zeroCount V +
      C_mv * (V * Real.log ((U_len : ℝ) + 2) + (U_len : ℝ) ^ 2 * (Real.log V) ^ 2) ≤
      (C_N + C_mv * 18) * V * Real.log T := by
    linarith [mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hlogU (by linarith : 0 ≤ V)) hU_logV) hC_mv.le]
  conv_lhs => arg 2; ext ρ; rw [Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let d : ℕ → ℂ := fun u ↦ ((c i u / Real.sqrt (u : ℝ) : ℝ) : ℂ)
  have heval : ∑ ρ ∈ zetaZerosIoc (2 * V) \ zetaZerosIoc V, (zeroMultiplicity ρ : ℝ) *
        ‖∑ u ∈ Finset.Icc 1 U_len, (c i u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2 =
      ∑ ρ ∈ zetaZerosIoc (2 * V) \ zetaZerosIoc V, (zeroMultiplicity ρ : ℝ) *
        ‖∑ u ∈ Finset.Icc 1 U_len, d u * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ ^ 2 :=
    Finset.sum_congr rfl fun ρ hρ ↦ by
      have hre := re_eq_half_of_mem_zetaZerosIoc hRH (Finset.mem_sdiff.mp hρ).1
      congr 3; exact Finset.sum_congr rfl fun u hu ↦ by
        rw [cpow_neg_of_re_eq_half (Finset.mem_Icc.mp hu).1 hre]; dsimp only [d]; push_cast; ring
  have hnorm_d : ∑ u ∈ Finset.Icc 1 U_len, ‖d u‖ ^ 2 =
      ∑ u ∈ Finset.Icc 1 U_len, (c i u) ^ 2 / (u : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ by simp [d, div_pow, Real.sq_sqrt (Nat.cast_nonneg u)]
  rw [heval]; have hmv_bd := hMV d hV2 hU1; rw [hnorm_d] at hmv_bd
  have hsum_nn : 0 ≤ ∑ u ∈ Finset.Icc 1 U_len, (c i u) ^ 2 / (u : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact hmv_bd.trans (mul_le_mul_of_nonneg_right hpre hsum_nn)

private lemma zetaZerosIoc_dyadic_sum_split (T : ℝ) (L : ℕ) (f : ℂ → ℝ) :
    ∑ ρ ∈ zetaZerosIoc T, f ρ =
      (∑ ρ ∈ zetaZerosIoc (T / 2 ^ L), f ρ) +
        ∑ m ∈ Finset.range L,
          ∑ ρ ∈ zetaZerosIoc (2 * (T / 2 ^ (m + 1))) \ zetaZerosIoc (T / 2 ^ (m + 1)), f ρ := by
  induction L with
  | zero => simp
  | @succ L ih =>
    have hstep : ∑ ρ ∈ zetaZerosIoc (T / 2 ^ L), f ρ =
        (∑ ρ ∈ zetaZerosIoc (T / 2 ^ (L + 1)), f ρ) +
          ∑ ρ ∈ zetaZerosIoc (2 * (T / 2 ^ (L + 1))) \ zetaZerosIoc (T / 2 ^ (L + 1)), f ρ := by
      rw [show 2 * (T / 2 ^ (L + 1)) = T / 2 ^ L by rw [pow_succ']; ring]
      rcases le_or_gt T 0 with hT0 | hT0
      · have h1 : T / 2 ^ (L + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hT0 (by positivity)
        have h2 : T / 2 ^ L ≤ 0 := div_nonpos_of_nonpos_of_nonneg hT0 (by positivity)
        simp [zetaZerosIoc_eq_empty_of_nonpos h1, zetaZerosIoc_eq_empty_of_nonpos h2]
      · exact (Finset.sum_sdiff (zetaZerosIoc_mono (div_le_div_of_nonneg_left hT0.le
          (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_succ L))))).symm.trans
          (add_comm _ _)
    rw [ih, hstep, Finset.sum_range_succ]; ring

private lemma exists_full_dirichlet_family_const (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {T : ℝ} {U_len : ℕ} {ι : Type*} (I : Finset ι) (c : ι → ℕ → ℝ),
      25 ≤ T → 1 ≤ U_len → (U_len : ℝ) ≤ T ^ (1 / 8 : ℝ) →
      ∑ ρ ∈ zetaZerosIoc T,
          (zeroMultiplicity ρ : ℝ) *
            ∑ i ∈ I, ‖∑ u ∈ Finset.Icc 1 U_len, (c i u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2 ≤
        C * T * Real.log T *
          ∑ i ∈ I, ∑ u ∈ Finset.Icc 1 U_len, (c i u) ^ 2 / (u : ℝ) := by
  obtain ⟨C_d, hC_d, hdyad⟩ := exists_dyadic_dirichlet_family_const hRH
  refine ⟨C_d + (1 / Real.pi + 3), by positivity, fun {T U_len ι} I c hT25 hU1 hU_len ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hex : ∃ m : ℕ, T / 2 ^ (m + 1) < Real.sqrt T := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T / Real.sqrt T) one_lt_two
    exact ⟨m, (div_le_div_of_nonneg_left hT_pos.le (by positivity)
      (pow_le_pow_right₀ one_lt_two.le (Nat.le_succ m))).trans_lt <| by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hT_pos)] at hm; linarith⟩
  classical
  set L : ℕ := Nat.find hex
  have hL_lt : T / 2 ^ (L + 1) < Real.sqrt T := Nat.find_spec hex
  have hL_min : ∀ m < L, Real.sqrt T ≤ T / 2 ^ (m + 1) :=
    fun m hm ↦ not_lt.mp (Nat.find_min hex hm)
  have hsqrt_ge5 : 5 ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (by linarith)
  set f : ℂ → ℝ := fun ρ ↦ (zeroMultiplicity ρ : ℝ) *
    ∑ i ∈ I, ‖∑ u ∈ Finset.Icc 1 U_len, (c i u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2
  set B : ℝ := ∑ i ∈ I, ∑ u ∈ Finset.Icc 1 U_len, (c i u) ^ 2 / (u : ℝ)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hgeom : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - (1 / 2 : ℝ) ^ N :=
    fun N ↦ Nat.rec (by simp) (fun m ih ↦ by rw [Finset.sum_range_succ, pow_succ']; linarith) N
  have hdyad_sum : ∑ m ∈ Finset.range L,
      ∑ ρ ∈ zetaZerosIoc (2 * (T / 2 ^ (m + 1))) \ zetaZerosIoc (T / 2 ^ (m + 1)), f ρ ≤
      C_d * T * Real.log T * B := by
    refine (Finset.sum_le_sum fun m hm ↦ hdyad I c hT25 (hL_min m (Finset.mem_range.mp hm))
      (div_le_self hT_pos.le (one_le_pow₀ one_le_two)) hU1 hU_len).trans ?_
    rw [show ∑ m ∈ Finset.range L, C_d * (T / 2 ^ (m + 1)) * Real.log T * B =
        C_d * T * Real.log T * B * ∑ m ∈ Finset.range L, (1 / 2 : ℝ) ^ (m + 1) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [one_div, inv_pow]; ring]
    exact mul_le_of_le_one_right (by positivity)
      ((hgeom L).trans (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L by positivity]))
  have hUlast_le : T / 2 ^ L ≤ 2 * Real.sqrt T := by
    rw [show T / 2 ^ L = 2 * (T / 2 ^ (L + 1)) by rw [pow_succ']; ring]; linarith
  have hpt : ∀ ρ ∈ zetaZerosIoc (T / 2 ^ L),
      ∑ i ∈ I, ‖∑ u ∈ Finset.Icc 1 U_len, (c i u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2 ≤
        T ^ (1 / 8 : ℝ) * B := fun ρ hρ ↦ by
    have hre := re_eq_half_of_mem_zetaZerosIoc hRH hρ
    refine ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hU_len hB_nn)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 U_len)
      (f := fun u ↦ |c i u / Real.sqrt (u : ℝ)|)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcs
    have htri : ‖∑ u ∈ Finset.Icc 1 U_len, (c i u : ℂ) * (u : ℂ) ^ (-ρ)‖ ≤
        ∑ u ∈ Finset.Icc 1 U_len, |c i u / Real.sqrt (u : ℝ)| :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦ by
        have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (Finset.mem_Icc.mp hu).1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast u,
          Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, show (-ρ).re = -(1 / 2 : ℝ) by simp [hre],
          Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow,
          ← abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu_pos)), ← abs_mul, div_eq_mul_inv])
    exact ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs).trans_eq (by
      congr 1; exact Finset.sum_congr rfl fun u _ ↦ by
        rw [sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg u)])
  have hzc : zeroCount (T / 2 ^ L) ≤ (1 / Real.pi + 3) * Real.sqrt T * Real.log T :=
    (zeroCount_mono hUlast_le).trans ((zeroCount_two_mul_le_of_five_le hsqrt_ge5).trans_eq
      (by rw [Real.log_sqrt hT_pos.le]; ring))
  have hT58 : Real.sqrt T * T ^ (1 / 8 : ℝ) ≤ T := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
      (Real.rpow_one T)
  have hlow_sum : ∑ ρ ∈ zetaZerosIoc (T / 2 ^ L), f ρ ≤
      (1 / Real.pi + 3) * T * Real.log T * B :=
    ((Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hpt ρ hρ)
      (Nat.cast_nonneg _)).trans_eq (by rw [← Finset.sum_mul, zeroCount_def])).trans
      (((mul_le_mul_of_nonneg_right hzc (by positivity)).trans_eq (show
        (1 / Real.pi + 3) * Real.sqrt T * Real.log T * (T ^ (1 / 8 : ℝ) * B) =
        (1 / Real.pi + 3) * (Real.sqrt T * T ^ (1 / 8 : ℝ)) * Real.log T * B by ring)).trans
        (by gcongr))
  rw [zetaZerosIoc_dyadic_sum_split T L f]
  linarith [hlow_sum, hdyad_sum]

/-! ## Section 5: Main Theorems (`prop_five_of_rh` and `sum_shortPoly_pow_four_le_of_rh`) -/

private lemma prod_floor_kirilaAlpha_pow_mul_le {k T : ℝ} (hk : 0 < k) {M r : ℕ}
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_len : (r : ℝ) * (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) ≤ 1 / 8)
    (hT25 : 25 ≤ T) (hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    let U_len := ∏ j ∈ Finset.Icc 1 (kirilaJ M T), ⌊T ^ kirilaAlpha j T⌋₊ ^ (r * blockDeg k j T)
    1 ≤ U_len ∧ (U_len : ℝ) ≤ T ^ (1 / 8 : ℝ) := by
  intro U_len; have hT1 : 1 < T := by linarith
  refine ⟨Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ pow_pos (one_le_floor_alpha hT1) _), ?_⟩
  have hprod_le : (U_len : ℝ) ≤ ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
      T ^ (kirilaAlpha j T * ((r : ℝ) * (blockDeg k j T : ℝ))) := by
    dsimp only [U_len]; rw [Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (Real.rpow_nonneg (by linarith) _)) _).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_mul])
  have hsum_exp : (∑ j ∈ Finset.Icc 1 (kirilaJ M T),
      kirilaAlpha j T * ((r : ℝ) * (blockDeg k j T : ℝ))) ≤ 1 / 8 := by
    rw [show ∑ j ∈ Finset.Icc 1 (kirilaJ M T), kirilaAlpha j T * ((r : ℝ) * (blockDeg k j T : ℝ))
        = (r : ℝ) * ∑ j ∈ Finset.Icc 1 (kirilaJ M T), kirilaAlpha j T * (blockDeg k j T : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_left (sum_kirilaAlpha_mul_blockDeg_le hk hM_deg hTM)
      (Nat.cast_nonneg _)).trans hM_len
  exact (hprod_le.trans_eq (Real.rpow_sum_of_pos (by linarith : 0 < T) _ _).symm).trans
    (Real.rpow_le_rpow_of_exponent_le hT1.le hsum_exp)

private lemma prop_five_setup {k : ℝ} (hk : 0 < k) {M : ℕ}
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_len : (auxExpR k : ℝ) * (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) ≤ 1 / 8)
    {T : ℝ} (hT25 : 25 ≤ T) (hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    let J := kirilaJ M T
    let N : ℕ → ℕ := fun j ↦ ⌊T ^ kirilaAlpha j T⌋₊ ^ (auxExpR k * blockDeg k j T)
    let U_len := ∏ j ∈ Finset.Icc 1 J, N j
    let I := (Finset.Icc 1 J).powerset
    let c : Finset ℕ → ℕ → ℝ := fun S u ↦
      prodBlockCoeff J T (fun j n ↦ if j ∈ S then qCoeff k j T n else blockCoeff k j T k n) u
    (1 ≤ U_len ∧ (U_len : ℝ) ≤ T ^ (1 / 8 : ℝ)) ∧
    (∀ ρ : ℂ, ∏ j ∈ Finset.Icc 1 J,
        (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) =
      ∑ S ∈ I, ‖∑ u ∈ Finset.Icc 1 U_len, (c S u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2) ∧
    (∑ S ∈ I, ∑ u ∈ Finset.Icc 1 U_len, (c S u) ^ 2 / (u : ℝ) =
      ∏ j ∈ Finset.Icc 1 J,
        ((∑ n ∈ Finset.Icc 1 (N j), (blockCoeff k j T k n) ^ 2 / (n : ℝ)) +
          (∑ n ∈ Finset.Icc 1 (N j), (qCoeff k j T n) ^ 2 / (n : ℝ)))) := by
  intro J N U_len I c; have hT1 : 1 < T := by linarith
  have hU := prod_floor_kirilaAlpha_pow_mul_le hk hM_deg hM_len hT25 hTM
  have hsupp_branch : ∀ S : Finset ℕ, ∀ j ∈ Finset.Icc 1 J, ∀ n : ℕ,
      (if j ∈ S then qCoeff k j T n else blockCoeff k j T k n) ≠ 0 →
      1 ≤ n ∧ n ≤ N j ∧ ∀ p ∈ n.primeFactors, p ∈ primeBlock j T := fun S j _ n hn ↦ by
    split_ifs at hn
    · exact qCoeff_support hT1 hn
    · have hi0 : blockIndicator k j T n ≠ 0 := fun hz ↦ hn (by simp [blockCoeff_def, hz])
      rw [blockIndicator_def] at hi0; split_ifs at hi0 with hc <;> [skip; exact absurd rfl hi0]
      exact ⟨Nat.pos_of_ne_zero hc.1, le_pow_of_primeFactors_subset hc.1
        (fun p hp ↦ (prime_and_le_of_mem_primeBlock (hc.2.1 p hp)).2) (one_le_floor_alpha hT1)
        (hc.2.2.trans (Nat.le_mul_of_pos_left _ (auxExpR_pos k))), hc.2.1⟩
  have hdir_S := fun S ↦ prod_dirichlet_eq_and_diag J hT1 N
    (fun j n ↦ if j ∈ S then qCoeff k j T n else blockCoeff k j T k n) (hsupp_branch S)
  have hfilt_not : ∀ S : Finset ℕ, (Finset.Icc 1 J).filter (· ∉ S) = Finset.Icc 1 J \ S :=
    fun S ↦ by ext j; simp [Finset.mem_sdiff]
  have hblock_exp : ∀ j ∈ Finset.Icc 1 J, ∀ ρ : ℂ, blockPoly k j T ρ k =
      ∑ n ∈ Finset.Icc 1 (N j), (blockCoeff k j T k n : ℂ) * (n : ℂ) ^ (-ρ) :=
    fun j _ ρ ↦ (blockPoly_eq_sum_blockCoeff k j hT1 ρ k).trans
      (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.pow_le_pow_right
        (one_le_floor_alpha hT1) (Nat.le_mul_of_pos_left _ (auxExpR_pos k)))) fun n hn hnot ↦ by
        simp [blockCoeff_eq_zero_of_gt hT1 (by_contra fun hle ↦
          hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, not_lt.mp hle⟩))])
  refine ⟨hU, fun ρ ↦ ?_, ?_⟩
  · rw [show ∏ j ∈ Finset.Icc 1 J,
        (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) =
        ∑ S ∈ I, (∏ j ∈ S, ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) *
          (∏ j ∈ Finset.Icc 1 J \ S, ‖blockPoly k j T ρ k‖ ^ 2) by
        simp_rw [add_comm (‖blockPoly k _ T ρ k‖ ^ 2)]; exact Finset.prod_add _ _ _]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hpoly_eq : (∏ j ∈ Finset.Icc 1 J, ∑ n ∈ Finset.Icc 1 (N j),
          ((if j ∈ S then qCoeff k j T n else blockCoeff k j T k n : ℝ) : ℂ) * (n : ℂ) ^ (-ρ)) =
        (∏ j ∈ S, (auxPolyQ k j T ρ) ^ auxExpR k) *
          (∏ j ∈ Finset.Icc 1 J \ S, blockPoly k j T ρ k) := by
      calc _ = ∏ j ∈ Finset.Icc 1 J,
            if j ∈ S then (auxPolyQ k j T ρ) ^ auxExpR k else blockPoly k j T ρ k :=
            Finset.prod_congr rfl fun j hj ↦ by
              split_ifs with hjS
              · exact (auxPolyQ_pow_eq_sum_qCoeff k j hT1 ρ).symm
              · exact (hblock_exp j hj ρ).symm
        _ = _ := by rw [Finset.prod_ite, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS), hfilt_not S]
    rw [← (hdir_S S).1 ρ, hpoly_eq, norm_mul, mul_pow, norm_prod, norm_prod,
      ← Finset.prod_pow (s := S), ← Finset.prod_pow (s := Finset.Icc 1 J \ S)]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_pow, ← pow_mul, mul_comm (auxExpR k) 2]
  · rw [Finset.sum_congr rfl fun S hS ↦ (hdir_S S).2.trans (by
      rw [Finset.prod_congr rfl (fun j _ ↦ show (∑ n ∈ Finset.Icc 1 (N j),
              (if j ∈ S then qCoeff k j T n else blockCoeff k j T k n) ^ 2 / (n : ℝ)) =
              if j ∈ S then ∑ n ∈ Finset.Icc 1 (N j), (qCoeff k j T n) ^ 2 / (n : ℝ)
              else ∑ n ∈ Finset.Icc 1 (N j), (blockCoeff k j T k n) ^ 2 / (n : ℝ) by
            split_ifs <;> rfl), Finset.prod_ite, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS), hfilt_not S])]
    simp_rw [add_comm (∑ n ∈ Finset.Icc 1 (N _), (blockCoeff k _ T k n) ^ 2 / (n : ℝ))]
    exact (Finset.prod_add _ _ _).symm

private lemma prop_five_finish {k : ℝ} (hk : 0 < k) {M : ℕ} (hM3 : 3 ≤ M)
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_q : 10 * (64 * max (2 : ℝ) (k + 3 / 2)) ^ 2 * (auxExpR k : ℝ) ≤
      (1 / 2 : ℝ) * (Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))))
    (hM_len : (auxExpR k : ℝ) * (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) ≤ 1 / 8)
    {C_fam : ℝ} (hC_fam : 0 < C_fam) {zeros : ℝ → ℝ → Finset ℂ} {P : ℝ → ℝ → Prop}
    (hbound : ∀ {T V : ℝ} {U_len : ℕ} (I : Finset (Finset ℕ)) (c : Finset ℕ → ℕ → ℝ),
      25 ≤ T → 0 ≤ V → V ≤ T → 1 ≤ U_len → (U_len : ℝ) ≤ T ^ (1 / 8 : ℝ) → P T V →
      ∑ ρ ∈ zeros T V, (zeroMultiplicity ρ : ℝ) *
          ∑ S ∈ I, ‖∑ u ∈ Finset.Icc 1 U_len, (c S u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2 ≤
        C_fam * V * Real.log T *
          ∑ S ∈ I, ∑ u ∈ Finset.Icc 1 U_len, (c S u) ^ 2 / (u : ℝ)) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {T V : ℝ}, T₀ ≤ T → 0 ≤ V → V ≤ T → P T V →
      ∑ ρ ∈ zeros T V, (zeroMultiplicity ρ : ℝ) *
          ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
            (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) ≤
        C * V * (Real.log T) ^ (k ^ 2 + 1) := by
  obtain ⟨C_eu, hC_eu, T₁, hT₁, hEuler⟩ := prod_blockDiag_add_qDiag_le hk hM3 hM_deg hM_q
  refine ⟨C_fam * C_eu, by positivity, max T₁ (Real.exp (Real.exp (10 ^ ((M : ℝ) / 2)))),
    (by linarith : (2 : ℝ) ≤ 25).trans (hT₁.trans (le_max_left _ _)),
    fun {T V} hT hV0 hVT hP ↦ ?_⟩
  have hT25 : 25 ≤ T := hT₁.trans ((le_max_left _ _).trans hT)
  have hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := (le_max_right _ _).trans hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  obtain ⟨⟨hU1, hU_le⟩, hprod, hdiag⟩ := prop_five_setup hk hM_deg hM_len hT25 hTM
  set J := kirilaJ M T
  set c : Finset ℕ → ℕ → ℝ := fun S u ↦
    prodBlockCoeff J T (fun j n ↦ if j ∈ S then qCoeff k j T n else blockCoeff k j T k n) u
  have hmain := hbound (Finset.Icc 1 J).powerset c hT25 hV0 hVT hU1 hU_le hP
  simp_rw [← hprod] at hmain; rw [hdiag] at hmain
  refine (hmain.trans (mul_le_mul_of_nonneg_left
    (hEuler ((le_max_left _ _).trans hT) hTM) (by positivity))).trans_eq
    (by rw [Real.rpow_add_one hlogT_pos.ne']; ring)

/-- Dyadic mean-value upper bound over `U < Im ρ ≤ 2 * U` for the block polynomial product. -/
theorem prop_five_dyadic_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {T U : ℝ}, T₀ ≤ T → Real.sqrt T ≤ U → U ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * U) \
            RiemannZeta.PairCorrelation.zetaZerosIoc U,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ∏ j ∈ Finset.Icc 1 (RiemannZeta.DerivativeMoments.kirilaJ M T),
              (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) ≤
          C * U * (Real.log T) ^ (k ^ 2 + 1) := by
  obtain ⟨M₀, hM3, hM_deg, hM_q, hM_len⟩ := exists_M_blockDiag_bound hk
  obtain ⟨C_d, hC_d, hdyad⟩ := exists_dyadic_dirichlet_family_const hRH
  refine ⟨M₀, fun {M} hM ↦ ?_⟩
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := prop_five_finish hk (hM3.trans hM) (hM_deg M hM) (hM_q M hM)
    (hM_len M hM) hC_d (zeros := fun _ V ↦ zetaZerosIoc (2 * V) \ zetaZerosIoc V)
    (P := fun T V ↦ Real.sqrt T ≤ V) fun I c hT25 _ hVT hU1 hU_le hsqrt ↦
      hdyad I c hT25 hsqrt hVT hU1 hU_le
  exact ⟨C, hC, T₀, hT₀, fun {T U} hT hsqrt hUT ↦
    hbd hT (Real.sqrt_nonneg T |>.trans hsqrt) hUT hsqrt⟩

/-- Conditional full-range mean-value upper bound over `0 < Im ρ ≤ T` for the block polynomial
product. -/
theorem prop_five_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ∏ j ∈ Finset.Icc 1 (RiemannZeta.DerivativeMoments.kirilaJ M T),
              (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) ≤
          C * T * (Real.log T) ^ (k ^ 2 + 1) := by
  obtain ⟨M₀, hM3, hM_deg, hM_q, hM_len⟩ := exists_M_blockDiag_bound hk
  obtain ⟨C_f, hC_f, hfull⟩ := exists_full_dirichlet_family_const hRH
  refine ⟨M₀, fun {M} hM ↦ ?_⟩
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := prop_five_finish hk (hM3.trans hM) (hM_deg M hM) (hM_q M hM)
    (hM_len M hM) hC_f (zeros := fun T _ ↦ zetaZerosIoc T) (P := fun T V ↦ T = V)
    (by rintro T V U_len I c hT25 _ _ hU1 hU_le rfl; exact hfull I c hT25 hU1 hU_le)
  exact ⟨C, hC, T₀, hT₀, fun T hT ↦ hbd hT (by linarith) le_rfl rfl⟩

private lemma shortPoly_sq_setup {k : ℝ} (hk : 0 < k) {M : ℕ}
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_len : (2 : ℝ) * (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) ≤ 1 / 8)
    {T : ℝ} (hT25 : 25 ≤ T) (hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (α : ℝ) :
    let J := kirilaJ M T
    let N : ℕ → ℕ := fun j ↦ ⌊T ^ kirilaAlpha j T⌋₊ ^ (2 * blockDeg k j T)
    let U_len := ∏ j ∈ Finset.Icc 1 J, N j
    let c : ℕ → ℝ := prodBlockCoeff J T (shortSqBlockCoeff k · T α)
    (1 ≤ U_len ∧ (U_len : ℝ) ≤ T ^ (1 / 8 : ℝ)) ∧
    (∀ ρ : ℂ, ‖shortPoly M k T ρ α‖ ^ 4 =
      ‖∑ u ∈ Finset.Icc 1 U_len, (c u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2) ∧
    (∑ u ∈ Finset.Icc 1 U_len, (c u) ^ 2 / (u : ℝ) =
      ∏ j ∈ Finset.Icc 1 J,
        ∑ n ∈ Finset.Icc 1 (N j), (shortSqBlockCoeff k j T α n) ^ 2 / (n : ℝ)) := by
  intro J N U_len c; have hT1 : 1 < T := by linarith
  have hU := prod_floor_kirilaAlpha_pow_mul_le hk hM_deg (by exact_mod_cast hM_len) hT25 hTM
  have hdir := prod_dirichlet_eq_and_diag J hT1 N (shortSqBlockCoeff k · T α)
    (fun _ _ _ hn ↦ shortSqBlockCoeff_support hT1 hn)
  refine ⟨hU, fun ρ ↦ ?_, hdir.2⟩
  rw [← show (shortPoly M k T ρ α) ^ 2 = ∑ u ∈ Finset.Icc 1 U_len, (c u : ℂ) * (u : ℂ) ^ (-ρ)
      from by rw [shortPoly_def, ← Finset.prod_pow]; exact (Finset.prod_congr rfl fun j _ ↦
        blockPoly_sq_eq_sum_shortSqBlockCoeff k j hT1 ρ α).trans (hdir.1 ρ),
    norm_pow, ← pow_mul]

private lemma exists_M_shortPoly_sq {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧
      (∀ M ≥ M₀, (1 : ℝ) ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))) ∧
      (∀ M ≥ M₀, (2 : ℝ) * (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) ≤ 1 / 8) := by
  obtain ⟨M₀, hM3, hM_deg, _, hM_len⟩ := exists_M_blockDiag_bound hk
  refine ⟨M₀, hM3, hM_deg, fun M hM ↦ (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans
    (hM_len M hM)⟩
  rw [auxExpR_def]; split_ifs with hk2
  · exact_mod_cast (by omega : 2 ≤ 2 + ⌈1 / k⌉₊)
  · have := Nat.ceil_pos.mpr
      (div_pos (by linarith : 0 < 2 * k) (by linarith [lt_of_not_ge hk2] : 0 < 2 * k - 1))
    exact_mod_cast (by omega : 2 ≤ 1 + ⌈2 * k / (2 * k - 1)⌉₊)

private lemma shortPoly_pow_four_finish {k : ℝ} (hk : 0 < k) {M : ℕ} (hM3 : 3 ≤ M)
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_len : (2 : ℝ) * (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) ≤ 1 / 8)
    {C_fam : ℝ} (hC_fam : 0 < C_fam) {zeros : ℝ → ℝ → Finset ℂ} {P : ℝ → ℝ → Prop}
    (hbound : ∀ {T V : ℝ} {U_len : ℕ} (I : Finset Unit) (c : Unit → ℕ → ℝ),
      25 ≤ T → 0 ≤ V → V ≤ T → 1 ≤ U_len → (U_len : ℝ) ≤ T ^ (1 / 8 : ℝ) → P T V →
      ∑ ρ ∈ zeros T V, (zeroMultiplicity ρ : ℝ) *
          ∑ i ∈ I, ‖∑ u ∈ Finset.Icc 1 U_len, (c i u : ℂ) * (u : ℂ) ^ (-ρ)‖ ^ 2 ≤
        C_fam * V * Real.log T *
          ∑ i ∈ I, ∑ u ∈ Finset.Icc 1 U_len, (c i u) ^ 2 / (u : ℝ))
    (α : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {T V : ℝ}, T₀ ≤ T → 0 ≤ V → V ≤ T → P T V →
      ∑ ρ ∈ zeros T V, (zeroMultiplicity ρ : ℝ) * ‖shortPoly M k T ρ α‖ ^ 4 ≤
        C * V * (Real.log T) ^ ((2 * α) ^ 2 + 1) := by
  obtain ⟨C_rs, _, hPB⟩ := sum_primeBlock_le_log_log
  refine ⟨C_fam * Real.exp ((2 * α) ^ 2 * C_rs), by positivity,
    max 25 (Real.exp (Real.exp (10 ^ ((M : ℝ) / 2)))), le_trans (by norm_num) (le_max_left _ _),
    fun {T V} hT hV0 hVT hP ↦ ?_⟩
  have hT25 : 25 ≤ T := (le_max_left _ _).trans hT
  have hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := (le_max_right _ _).trans hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  obtain ⟨⟨hU1, hU_le⟩, hsq, hdiag⟩ := shortPoly_sq_setup hk hM_deg hM_len hT25 hTM α
  set J := kirilaJ M T
  have hmain := hbound ({()} : Finset Unit)
    (fun _ ↦ prodBlockCoeff J T (shortSqBlockCoeff k · T α)) hT25 hV0 hVT hU1 hU_le hP
  simp only [Finset.sum_singleton] at hmain; simp_rw [← hsq] at hmain; rw [hdiag] at hmain
  refine (hmain.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    fun j _ ↦ sum_shortSqBlockCoeff_sq_div_le k j (by linarith) α) (by positivity))).trans
    ((mul_le_mul_of_nonneg_left (prod_exp_primeBlock_le (sq_nonneg _) hlogT_pos
      (hPB (by omega : 2 ≤ M) hTM)) (by positivity)).trans_eq
      (by rw [Real.rpow_add_one hlogT_pos.ne']; ring))

/-- Conditional dyadic fourth-moment upper bound for `shortPoly M k T ρ α` over
`U < Im ρ ≤ 2 * U`. -/
theorem sum_shortPoly_sq_dyadic_le_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) (α : ℝ) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {T U : ℝ}, T₀ ≤ T → Real.sqrt T ≤ U → U ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * U) \
            RiemannZeta.PairCorrelation.zetaZerosIoc U,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖shortPoly M k T ρ α‖ ^ 4 ≤
          C * U * (Real.log T) ^ ((2 * α) ^ 2 + 1) := by
  obtain ⟨M₀, hM3, hM_deg, hM_len⟩ := exists_M_shortPoly_sq hk
  obtain ⟨C_d, hC_d, hdyad⟩ := exists_dyadic_dirichlet_family_const hRH
  refine ⟨M₀, fun {M} hM ↦ ?_⟩
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := shortPoly_pow_four_finish hk (hM3.trans hM) (hM_deg M hM)
    (hM_len M hM) hC_d (zeros := fun _ V ↦ zetaZerosIoc (2 * V) \ zetaZerosIoc V)
    (P := fun T V ↦ Real.sqrt T ≤ V)
    (fun I c hT25 _ hVT hU1 hU_le hsqrt ↦ hdyad I c hT25 hsqrt hVT hU1 hU_le) α
  exact ⟨C, hC, T₀, hT₀, fun {T U} hT hsqrt hUT ↦
    hbd hT (Real.sqrt_nonneg T |>.trans hsqrt) hUT hsqrt⟩

/-- Conditional dyadic fourth-moment upper bound over `T < Im ρ ≤ 2 * T` for
`shortPoly M k T ρ (k - 1)`. -/
theorem sum_Ioc_norm_shortPoly_pow_four_le_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 4 ≤
          C * T * (Real.log T) ^ ((2 * k - 2) ^ 2 + 1) := by
  obtain ⟨M₀, hM₀⟩ := sum_shortPoly_sq_dyadic_le_of_rh hRH hk (k - 1)
  refine ⟨M₀, fun {M} hM ↦ ?_⟩
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := hM₀ hM
  exact ⟨C, hC, T₀, hT₀, fun T hT ↦ by
    simpa only [show 2 * (k - 1) = 2 * k - 2 by ring] using
      hbd hT (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) le_rfl⟩

/-- Conditional full-range fourth-moment upper bound over `0 < Im ρ ≤ T` for
`shortPoly M k T ρ (k - 1)`. -/
theorem sum_shortPoly_pow_four_le_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 4 ≤
          C * T * (Real.log T) ^ ((2 * k - 2) ^ 2 + 1) := by
  obtain ⟨M₀, hM3, hM_deg, hM_len⟩ := exists_M_shortPoly_sq hk
  obtain ⟨C_f, hC_f, hfull⟩ := exists_full_dirichlet_family_const hRH
  refine ⟨M₀, fun {M} hM ↦ ?_⟩
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := shortPoly_pow_four_finish hk (hM3.trans hM) (hM_deg M hM)
    (hM_len M hM) hC_f (zeros := fun T _ ↦ zetaZerosIoc T) (P := fun T V ↦ T = V)
    (by rintro T V U_len I c hT25 _ _ hU1 hU_le rfl; exact hfull I c hT25 hU1 hU_le) (k - 1)
  exact ⟨C, hC, T₀, hT₀, fun T hT ↦ by
    simpa only [show 2 * (k - 1) = 2 * k - 2 by ring] using hbd hT (by linarith) le_rfl rfl⟩

end Papers.arxiv_2106_03057
