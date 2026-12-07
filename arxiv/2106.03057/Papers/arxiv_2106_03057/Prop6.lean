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

import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaPillar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2106_03057.Prop5
import Papers.arxiv_2106_03057.Prop6Bivar
import Papers.arxiv_2106_03057.Prop6Expectation
import Papers.arxiv_2106_03057.Prop6Steinhaus
import Papers.arxiv_2106_03057.Prop6TruncExp

/-!
# Twisted Second-Moment Upper Bound for `deriv riemannZeta` (`prop_six_of_rh`, Proposition 3.6)

This module formalizes Proposition 3.6 from Peng Gao's paper *Sharp lower bounds
for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`, Subsection 3.10) under
`RiemannHypothesis`, bounding
$$\sum_{0 < \mathrm{Im}\rho \le T} m_\rho |\zeta'(\rho)|^2 |N(\rho, k - 1)|^2
  \ll_k T (\log T)^{k^2 + 3}$$
for $0 < k \le 1 / 2$ via Kirila's dyadic decomposition $S(0), S(j), S(J_U)$, the bivariate
mean-value bridge from `Prop6Bivar`, and the joint Steinhaus polytorus expectations from
`Prop6Expectation`.

## Main declarations

* `prop_six_dyadic_of_rh`: conditional dyadic twisted second-moment bound over
  `U < Im ρ ≤ 2 * U` for `T ^ (3 / 4) ≤ U ≤ T`.
* `prop_six_of_rh`: conditional full-range twisted second-moment bound over `0 < Im ρ ≤ T` for
  `0 < k ≤ 1 / 2`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation SteinhausMultiplicative

/-! ## Section 1: Cutoff Thresholds and the Three Partition Regions -/

private lemma exists_M_ten_neg_quarter_le (c : ℝ) (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ c := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / c) one_lt_two
  refine ⟨4 * K, fun M hM ↦ ?_⟩
  have hK_le : (K : ℝ) ≤ (M : ℝ) / 4 := by
    have hKM : (4 * K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  calc (10 : ℝ) ^ (-(M : ℝ) / 4)
      ≤ (10 : ℝ) ^ (-(K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ (2 : ℝ) ^ (-(K : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg zero_le_two]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow zero_le_two (by norm_num) (Nat.cast_nonneg K))
    _ = 1 / (2 : ℝ) ^ K := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
    _ ≤ c := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hc] at hK; linarith

private lemma ten_zpow_neg_le_rpow_quarter (M : ℕ) :
    (10 : ℝ) ^ (-(M : ℤ)) ≤ (10 : ℝ) ^ (-(M : ℝ) / 4) := by
  rw [← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)

private lemma prop6_M_cutoff {k C₁ : ℝ} (hk0 : 0 < k) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      (∀ M ≥ M₀, 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))) ∧
      (∀ M ≥ M₀, 8 ≤ Real.exp 2 * 1 * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))) ∧
      (∀ M ≥ M₀, (160 / 3 : ℝ) * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 / 20) ∧
      (∀ M ≥ M₀, (80 : ℝ) * Real.exp 2 * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 / 20) ∧
      (∀ M ≥ M₀, 20 * (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 160) ∧
      (∀ M ≥ M₀, 20 * (10 : ℝ) ^ (-(M : ℤ)) ≤ Real.exp (-(320 * (20 * C₁ + 2)))) := by
  obtain ⟨M₁, hM₁⟩ := exists_cutoffM_blockDeg hk0
  obtain ⟨M₂, hM₂⟩ := exists_cutoffM_blockDeg (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨M₃, hM₃⟩ := exists_M_ten_neg_quarter_le
    ((1 / 20 : ℝ) / ((160 / 3 : ℝ) * Real.exp 2 * k)) (by positivity)
  obtain ⟨M₄, hM₄⟩ := exists_M_ten_neg_quarter_le
    ((1 / 20 : ℝ) / (80 * Real.exp 2)) (by positivity)
  obtain ⟨M₅, hM₅⟩ := exists_M_ten_neg_quarter_le
    (min (1 / 3200 : ℝ) (Real.exp (-(320 * (20 * C₁ + 2))) / 20)) (by positivity)
  let M₀ : ℕ := max 2 (max M₁ (max M₂ (max M₃ (max M₄ M₅))))
  refine ⟨M₀, le_max_left _ _, fun M hM ↦ ?_, fun M hM ↦ ?_, fun M hM ↦ ?_,
    fun M hM ↦ ?_, fun M hM ↦ ?_, fun M hM ↦ ?_⟩
  · exact hM₁ M ((le_max_left _ _).trans ((le_max_right 2 _).trans hM))
  · have h := hM₂ M ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right 2 _).trans hM)))
    linarith only [h]
  · have h := hM₃ M ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right 2 _).trans hM))))
    rw [le_div_iff₀ (by positivity)] at h; linarith only [h]
  · have h := hM₄ M ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hM)))))
    rw [le_div_iff₀ (by positivity)] at h; linarith only [h]
  · have h := ((ten_zpow_neg_le_rpow_quarter M).trans
      (hM₅ M ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right 2 _).trans hM))))))).trans (min_le_left _ _)
    linarith only [h]
  · have h := ((ten_zpow_neg_le_rpow_quarter M).trans
      (hM₅ M ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right 2 _).trans hM))))))).trans (min_le_right _ _)
    linarith only [h]

private lemma sum_union_le_add_nonneg {α : Type*} [DecidableEq α] (A B : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ B, 0 ≤ f x) : ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have hdisj : Disjoint A (B \ A) :=
    Finset.disjoint_left.mpr fun _ hA hBA ↦ (Finset.mem_sdiff.mp hBA).2 hA
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union hdisj]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    fun x hx _ ↦ hf x hx)

private lemma sum_biUnion_le_sum_nonneg {ι α : Type*} [DecidableEq α] (S : Finset ι)
    (F : ι → Finset α) {f : α → ℝ} (hf : ∀ i ∈ S, ∀ x ∈ F i, 0 ≤ f x) :
    ∑ x ∈ S.biUnion F, f x ≤ ∑ i ∈ S, ∑ x ∈ F i, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine (sum_union_le_add_nonneg (F i) (S.biUnion F) fun x hx ↦ ?_).trans
      (add_le_add le_rfl (ih fun j hj x hx ↦ hf j (Finset.mem_insert_of_mem hj) x hx))
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hf j (Finset.mem_insert_of_mem hj) x hxj

private lemma mem_filter_iff' {α : Type*} {s : Finset α} {p : α → Prop} {d : DecidablePred p}
    {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p d s a

private lemma zetaZerosIoc_dyadic_partition_cover {M : ℕ} {U Y : ℝ}
    (hJ : 2 ≤ kirilaJ M U) :
    let J_U := kirilaJ M U
    let Z_U := zetaZerosIoc (2 * U) \ zetaZerosIoc U
    let S₀ := Z_U.filter fun (ρ : ℂ) ↦ ∃ l ∈ Finset.Icc (1 : ℕ) J_U,
      kirilaAlpha 1 U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y 1 l U ρ.im|
    let S_tail := Z_U.filter fun (ρ : ℂ) ↦ ∀ l ∈ Finset.Icc (1 : ℕ) J_U,
      |kirilaDirichletSum Y l J_U U ρ.im| ≤ kirilaAlpha l U ^ (-(3 / 4 : ℝ))
    let S_mid := fun j : ℕ ↦ @Finset.filter ℂ (fun ρ ↦
      (∀ l ∈ Finset.Icc (1 : ℕ) j,
        |kirilaDirichletSum Y l j U ρ.im| ≤ kirilaAlpha l U ^ (-(3 / 4 : ℝ))) ∧
      (∃ m ∈ Finset.Icc (j + 1) J_U,
        kirilaAlpha (j + 1) U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y (j + 1) m U ρ.im|))
      (fun _ ↦ Classical.propDecidable _) Z_U
    Z_U ⊆ S₀ ∪ S_tail ∪ (Finset.Icc 1 (J_U - 1)).biUnion S_mid := by
  intro J_U Z_U S₀ S_tail S_mid ρ hρ
  by_cases h0 : ∃ l ∈ Finset.Icc 1 J_U,
      kirilaAlpha 1 U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y 1 l U ρ.im|
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_filter_iff'.mpr ⟨hρ, h0⟩))
  push Not at h0
  by_cases hall : ∀ l ∈ Finset.Icc 1 J_U, ∀ m ∈ Finset.Icc l J_U,
      |kirilaDirichletSum Y l m U ρ.im| ≤ kirilaAlpha l U ^ (-(3 / 4 : ℝ))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_filter_iff'.mpr ⟨hρ, fun l hl ↦
        hall l hl J_U (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).2, le_rfl⟩)⟩))
  push Not at hall
  classical
  have hex : ∃ l : ℕ, l ∈ Finset.Icc 1 J_U ∧ ∃ m ∈ Finset.Icc l J_U,
      kirilaAlpha l U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y l m U ρ.im| := hall
  let l₀ := Nat.find hex
  have hl₀_spec := Nat.find_spec hex
  have hl₀_ne1 : l₀ ≠ 1 := fun heq ↦ by
    obtain ⟨m, hm, hgt⟩ := hl₀_spec.2
    dsimp only [l₀] at heq
    rw [heq] at hm hgt
    exact absurd hgt (not_lt.mpr (h0 m hm))
  have hl₀1 : 1 ≤ l₀ := (Finset.mem_Icc.mp hl₀_spec.1).1
  have hl₀J : l₀ ≤ J_U := (Finset.mem_Icc.mp hl₀_spec.1).2
  let j : ℕ := l₀ - 1
  have hj1 : 1 ≤ j := by omega
  have hjJ : j ≤ J_U - 1 := by omega
  have hj_succ : j + 1 = l₀ := by omega
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjJ⟩, ?_⟩)
  dsimp only [S_mid]; rw [mem_filter_iff']
  refine ⟨hρ, fun l hl ↦ ?_, ?_⟩
  · have hl_lt : l < l₀ := by have := (Finset.mem_Icc.mp hl).2; omega
    have hnot : ¬ (l ∈ Finset.Icc 1 J_U ∧ ∃ m ∈ Finset.Icc l J_U,
        kirilaAlpha l U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y l m U ρ.im|) :=
      Nat.find_min hex hl_lt
    push Not at hnot
    exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1,
      (Finset.mem_Icc.mp hl).2.trans (by omega : j ≤ J_U)⟩) j
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).2, by omega⟩)
  · simpa only [hj_succ] using hl₀_spec.2

private lemma prod_one_add_half_pow_randBlockDegG_le {M j : ℕ} {U : ℝ} (hM : 1 ≤ M)
    (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U) (hjJ : j ≤ kirilaJ M U) :
    ∏ l ∈ Finset.Icc 1 j, (1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U) ≤ Real.exp 4 := by
  let J_U := kirilaJ M U
  have pow5_ge : ∀ m : ℕ, m + 1 ≤ 5 ^ m :=
    Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ']; omega)
  have hterm : ∀ l ∈ Finset.Icc 1 j,
      1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U ≤ Real.exp (4 * (1 / 2 : ℝ) ^ (J_U - l + 1)) :=
    fun l hl ↦ by
      have hl1 := (Finset.mem_Icc.mp hl).1
      have hlJ : l ≤ J_U := (Finset.mem_Icc.mp hl).2.trans hjJ
      have hdeg_ge : J_U - l + 1 ≤ randBlockDegG l U := by
        have h1 : ((J_U - l + 1 : ℕ) : ℝ) ≤ (5 ^ (J_U - l) : ℝ) := by
          exact_mod_cast pow5_ge (J_U - l)
        exact_mod_cast h1.trans (randBlockDegG_ge_five_pow hM hUM hl1 hlJ)
      have hpow : (1 / 2 : ℝ) ^ randBlockDegG l U ≤ (1 / 2 : ℝ) ^ (J_U - l + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hdeg_ge
      calc 1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U
          ≤ 1 + 4 * (1 / 2 : ℝ) ^ (J_U - l + 1) := by gcongr
        _ ≤ Real.exp (4 * (1 / 2 : ℝ) ^ (J_U - l + 1)) :=
            (Real.add_one_le_exp _).trans_eq' (add_comm _ _)
  have hsum_half : ∑ l ∈ Finset.Icc 1 J_U, (1 / 2 : ℝ) ^ (J_U - l + 1) ≤ 1 := by
    have hbij : ∑ l ∈ Finset.Icc 1 J_U, (1 / 2 : ℝ) ^ (J_U - l + 1) =
        ∑ m ∈ Finset.range J_U, (1 / 2 : ℝ) ^ (m + 1) :=
      Finset.sum_bij (fun l _ ↦ J_U - l)
        (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
        (fun m hm ↦ ⟨J_U - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega,
          by omega⟩, by have := Finset.mem_range.mp hm; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hgeom : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - (1 / 2 : ℝ) ^ N :=
      fun N ↦ Nat.rec (by simp) (fun m ih ↦ by
        rw [Finset.sum_range_succ, pow_succ']; linarith) N
    linarith [hgeom J_U, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J_U by positivity]
  calc ∏ l ∈ Finset.Icc 1 j, (1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U)
      ≤ ∏ l ∈ Finset.Icc 1 j, Real.exp (4 * (1 / 2 : ℝ) ^ (J_U - l + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
    _ = Real.exp (4 * ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (J_U - l + 1)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ Real.exp (4 * ∑ l ∈ Finset.Icc 1 J_U, (1 / 2 : ℝ) ^ (J_U - l + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hjJ)
            fun _ _ _ ↦ by positivity) (by norm_num))
    _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith)

/-! ## Section 2: Bounds on `S₀`, `S_tail`, and `S_mid j` -/

private lemma prop6_dyadic_S0_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2)
    {C_LV C₈ C₅ : ℝ} (hCLV : 0 < C_LV) (hC₈ : 0 < C₈) (hC₅ : 0 < C₅)
    {M : ℕ} {T U Y : ℝ}
    (hU25 : Real.exp (Real.exp 25) ≤ U)
    (hTU : T ^ (3 / 4 : ℝ) ≤ U) (hUT : U ≤ T)
    (hllT_big : 1600 ≤ Real.log (Real.log T))
    (hLV : ((zetaZerosIoc (2 * U) \ zetaZerosIoc U).filter fun (ρ : ℂ) ↦
        ∃ l ∈ Finset.Icc (1 : ℕ) (kirilaJ M U),
          kirilaAlpha 1 U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y 1 l U ρ.im|).sum
        (fun (ρ : ℂ) ↦ (zeroMultiplicity ρ : ℝ)) ≤
      C_LV * U * Real.log U * Real.exp (-(Real.log (Real.log U)) ^ 2 / 10))
    (h8 : zetaDerivMomentSum 4 (2 * U) ≤ C₈ * (2 * U) * (Real.log (2 * U)) ^ 25)
    (h5 : ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
        (zeroMultiplicity ρ : ℝ) * ‖shortPoly M k T ρ (k - 1)‖ ^ 4 ≤
      C₅ * U * (Real.log T) ^ ((2 * k - 2) ^ 2 + 1)) :
    let S₀ := (zetaZerosIoc (2 * U) \ zetaZerosIoc U).filter fun (ρ : ℂ) ↦
      ∃ l ∈ Finset.Icc (1 : ℕ) (kirilaJ M U),
        kirilaAlpha 1 U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y 1 l U ρ.im|
    ∑ ρ ∈ S₀, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
        ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
      (C_LV ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ)) *
        U * (Real.log T) ^ (k ^ 2 + 3) := by
  intro S₀
  obtain ⟨_, hU1, hUe, hllU25⟩ := T_bounds_25 hU25
  have hT1 : 1 < T := hU1.trans_le hUT
  have hU_pos : 0 < U := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT1
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hT25 : Real.exp (Real.exp 25) ≤ T := hU25.trans hUT
    have hlog := Real.log_le_log (Real.exp_pos _) hT25
    rw [Real.log_exp] at hlog
    linarith only [hlog, Real.add_one_le_exp (25 : ℝ)]
  let w : ℂ → ℝ := fun ρ ↦ (zeroMultiplicity ρ : ℝ)
  let d : ℂ → ℝ := fun ρ ↦ ‖deriv riemannZeta ρ‖
  let a : ℂ → ℝ := fun ρ ↦ ‖shortPoly M k T ρ (k - 1)‖
  have hcs1 : ∑ ρ ∈ S₀, w ρ * d ρ ^ 2 * a ρ ^ 2 ≤
      (∑ ρ ∈ S₀, w ρ * d ρ ^ 4) ^ (1 / 2 : ℝ) *
      (∑ ρ ∈ S₀, w ρ * a ρ ^ 4) ^ (1 / 2 : ℝ) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg S₀
      (by rw [Real.holderConjugate_iff]; norm_num : Real.HolderConjugate (2 : ℝ) 2)
      (f := fun ρ ↦ Real.sqrt (w ρ) * d ρ ^ 2)
      (g := fun ρ ↦ Real.sqrt (w ρ) * a ρ ^ 2)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [show (∑ ρ ∈ S₀, (Real.sqrt (w ρ) * d ρ ^ 2) * (Real.sqrt (w ρ) * a ρ ^ 2)) =
        ∑ ρ ∈ S₀, w ρ * d ρ ^ 2 * a ρ ^ 2 from Finset.sum_congr rfl fun ρ _ ↦ by
        rw [show (Real.sqrt (w ρ) * d ρ ^ 2) * (Real.sqrt (w ρ) * a ρ ^ 2) =
            (Real.sqrt (w ρ) * Real.sqrt (w ρ)) * d ρ ^ 2 * a ρ ^ 2 by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg _)],
      show (∑ ρ ∈ S₀, (Real.sqrt (w ρ) * d ρ ^ 2) ^ (2 : ℝ)) = ∑ ρ ∈ S₀, w ρ * d ρ ^ 4 from
        Finset.sum_congr rfl fun ρ _ ↦ (by
          rw [Real.rpow_two, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]),
      show (∑ ρ ∈ S₀, (Real.sqrt (w ρ) * a ρ ^ 2) ^ (2 : ℝ)) = ∑ ρ ∈ S₀, w ρ * a ρ ^ 4 from
        Finset.sum_congr rfl fun ρ _ ↦ (by
          rw [Real.rpow_two, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul])] at h
    simpa only [one_div] using h
  have hcs2 : ∑ ρ ∈ S₀, w ρ * d ρ ^ 4 ≤
      (∑ ρ ∈ S₀, w ρ) ^ (1 / 2 : ℝ) * (∑ ρ ∈ S₀, w ρ * d ρ ^ 8) ^ (1 / 2 : ℝ) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg S₀
      (by rw [Real.holderConjugate_iff]; norm_num : Real.HolderConjugate (2 : ℝ) 2)
      (f := fun ρ ↦ Real.sqrt (w ρ))
      (g := fun ρ ↦ Real.sqrt (w ρ) * d ρ ^ 4)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [show (∑ ρ ∈ S₀, Real.sqrt (w ρ) * (Real.sqrt (w ρ) * d ρ ^ 4)) =
        ∑ ρ ∈ S₀, w ρ * d ρ ^ 4 from Finset.sum_congr rfl fun ρ _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)],
      show (∑ ρ ∈ S₀, (Real.sqrt (w ρ)) ^ (2 : ℝ)) = ∑ ρ ∈ S₀, w ρ from
        Finset.sum_congr rfl fun ρ _ ↦ by
          rw [Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)],
      show (∑ ρ ∈ S₀, (Real.sqrt (w ρ) * d ρ ^ 4) ^ (2 : ℝ)) = ∑ ρ ∈ S₀, w ρ * d ρ ^ 8 from
        Finset.sum_congr rfl fun ρ _ ↦ (by
          rw [Real.rpow_two, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul])] at h
    simpa only [one_div] using h
  have hS₀_8 : ∑ ρ ∈ S₀, w ρ * d ρ ^ 8 ≤ zetaDerivMomentSum 4 (2 * U) := by
    have hsub : S₀ ⊆ zetaZerosIoc (2 * U) := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    rw [zetaDerivMomentSum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
    exact Finset.sum_congr rfl fun ρ _ ↦ by
      rw [show (2 * (4 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlog2U : Real.log (2 * U) ≤ 2 * Real.log T := by
    have h2T : 2 ≤ T := by linarith only [hUe, hUT, Real.add_one_le_exp (1 : ℝ)]
    have h2UT : 2 * U ≤ T ^ 2 := by nlinarith only [h2T, hUT]
    exact (Real.log_le_log (by positivity) h2UT).trans_eq (by rw [Real.log_pow]; norm_num)
  have h8_T : ∑ ρ ∈ S₀, w ρ * d ρ ^ 8 ≤ ((2 : ℝ) ^ 26 * C₈) * U * (Real.log T) ^ 25 := by
    refine hS₀_8.trans (h8.trans ?_)
    have hpow25 : (Real.log (2 * U)) ^ 25 ≤ (2 * Real.log T) ^ 25 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2U 25
    calc C₈ * (2 * U) * (Real.log (2 * U)) ^ 25
        ≤ C₈ * (2 * U) * (2 * Real.log T) ^ 25 := by gcongr
      _ = ((2 : ℝ) ^ 26 * C₈) * U * (Real.log T) ^ 25 := by ring
  have h5_T : ∑ ρ ∈ S₀, w ρ * a ρ ^ 4 ≤ C₅ * U * (Real.log T) ^ 5 := by
    have hsub : ∑ ρ ∈ S₀, w ρ * a ρ ^ 4 ≤
        ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U, w ρ * a ρ ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    have hexp_le5 : (2 * k - 2) ^ 2 + 1 ≤ (5 : ℝ) := by nlinarith [hk0, hk2]
    calc ∑ ρ ∈ S₀, w ρ * a ρ ^ 4
        ≤ C₅ * U * (Real.log T) ^ ((2 * k - 2) ^ 2 + 1) := hsub.trans h5
      _ ≤ C₅ * U * (Real.log T) ^ 5 := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le hlogT_ge1 hexp_le5).trans_eq
            (Real.rpow_natCast _ 5)
  have hllU_ge : (1 / 2 : ℝ) * Real.log (Real.log T) ≤ Real.log (Real.log U) := by
    have hlogU_ge : (3 / 4 : ℝ) * Real.log T ≤ Real.log U := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hTU
      rw [Real.log_rpow (by linarith)] at h; exact h
    have hlog_34 : -(1 : ℝ) ≤ Real.log (3 / 4 : ℝ) := by
      have h1 : Real.exp (-1 : ℝ) ≤ 3 / 4 := by linarith only [Real.exp_neg_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    have h2 := Real.log_le_log (by positivity) hlogU_ge
    rw [Real.log_mul (by norm_num) hlogT_pos.ne'] at h2
    linarith only [h2, hlog_34, hllT_big]
  have hLV_T : ∑ ρ ∈ S₀, w ρ ≤
      C_LV * U * Real.log T * Real.exp (-(Real.log (Real.log T)) ^ 2 / 40) := by
    have hlogUT : Real.log U ≤ Real.log T := Real.log_le_log hU_pos hUT
    have hexp_sq : -(Real.log (Real.log U)) ^ 2 / 10 ≤ -(Real.log (Real.log T)) ^ 2 / 40 := by
      nlinarith only [hllU_ge, hllT_big]
    refine hLV.trans ?_; gcongr
  have hw_nn : 0 ≤ ∑ ρ ∈ S₀, w ρ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hd8_nn : 0 ≤ ∑ ρ ∈ S₀, w ρ * d ρ ^ 8 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hd4_bd : (∑ ρ ∈ S₀, w ρ * d ρ ^ 4) ^ (1 / 2 : ℝ) ≤
      (C_LV ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ)) * U ^ (1 / 2 : ℝ) *
        (Real.log T) ^ (13 / 2 : ℝ) * Real.exp (-(Real.log (Real.log T)) ^ 2 / 160) := by
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hcs2
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (Real.rpow_nonneg hw_nn _) (Real.rpow_nonneg hd8_nn _),
      ← Real.rpow_mul hw_nn, ← Real.rpow_mul hd8_nn,
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1
    have hLV_q : (∑ ρ ∈ S₀, w ρ) ^ (1 / 4 : ℝ) ≤
        C_LV ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) *
          Real.exp (-(Real.log (Real.log T)) ^ 2 / 160) := by
      calc (∑ ρ ∈ S₀, w ρ) ^ (1 / 4 : ℝ)
          ≤ (C_LV * U * Real.log T *
              Real.exp (-(Real.log (Real.log T)) ^ 2 / 40)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hw_nn hLV_T (by norm_num)
        _ = C_LV ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) *
              (Real.exp (-(Real.log (Real.log T)) ^ 2 / 40)) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hCLV.le hU_pos.le]
        _ = _ := by rw [← Real.exp_mul]; congr 2; ring
    have h8_q : (∑ ρ ∈ S₀, w ρ * d ρ ^ 8) ^ (1 / 4 : ℝ) ≤
        ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) * (Real.log T) ^ (25 / 4 : ℝ) := by
      calc (∑ ρ ∈ S₀, w ρ * d ρ ^ 8) ^ (1 / 4 : ℝ)
          ≤ (((2 : ℝ) ^ 26 * C₈) * U * (Real.log T) ^ 25) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hd8_nn h8_T (by norm_num)
        _ = ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) *
              ((Real.log T) ^ 25) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hU_pos.le]
        _ = _ := by
            rw [← Real.rpow_natCast (Real.log T) 25, ← Real.rpow_mul hlogT_pos.le]; norm_num
    calc (∑ ρ ∈ S₀, w ρ * d ρ ^ 4) ^ (1 / 2 : ℝ)
        ≤ (∑ ρ ∈ S₀, w ρ) ^ (1 / 4 : ℝ) * (∑ ρ ∈ S₀, w ρ * d ρ ^ 8) ^ (1 / 4 : ℝ) := h1
      _ ≤ (C_LV ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) *
              Real.exp (-(Real.log (Real.log T)) ^ 2 / 160)) *
            (((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) *
              (Real.log T) ^ (25 / 4 : ℝ)) := by gcongr
      _ = (C_LV ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ)) *
            (U ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ)) *
            ((Real.log T) ^ (1 / 4 : ℝ) * (Real.log T) ^ (25 / 4 : ℝ)) *
            Real.exp (-(Real.log (Real.log T)) ^ 2 / 160) := by ring
      _ = _ := by rw [← Real.rpow_add hU_pos, ← Real.rpow_add hlogT_pos]; norm_num
  have ha4_bd : (∑ ρ ∈ S₀, w ρ * a ρ ^ 4) ^ (1 / 2 : ℝ) ≤
      C₅ ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) * (Real.log T) ^ (5 / 2 : ℝ) := by
    calc (∑ ρ ∈ S₀, w ρ * a ρ ^ 4) ^ (1 / 2 : ℝ)
        ≤ (C₅ * U * (Real.log T) ^ 5) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) h5_T (by norm_num)
      _ = C₅ ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) * ((Real.log T) ^ 5) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₅.le hU_pos.le]
      _ = _ := by
          rw [← Real.rpow_natCast (Real.log T) 5, ← Real.rpow_mul hlogT_pos.le]; norm_num
  have hlog9_kill : (Real.log T) ^ (9 : ℝ) * Real.exp (-(Real.log (Real.log T)) ^ 2 / 160) ≤
      (Real.log T) ^ (k ^ 2 + 3) := by
    set u := Real.log (Real.log T)
    have hlog9_le : (Real.log T) ^ (9 : ℝ) ≤ (Real.log T) ^ (10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (by norm_num)
    have hlog10_eq : (Real.log T) ^ (10 : ℝ) = Real.exp (10 * u) := by
      rw [Real.rpow_def_of_pos hlogT_pos, mul_comm]
    have hle1 : (Real.log T) ^ (9 : ℝ) * Real.exp (-u ^ 2 / 160) ≤ 1 := by
      calc (Real.log T) ^ (9 : ℝ) * Real.exp (-u ^ 2 / 160)
          ≤ Real.exp (10 * u) * Real.exp (-u ^ 2 / 160) :=
            mul_le_mul_of_nonneg_right (hlog9_le.trans_eq hlog10_eq) (Real.exp_nonneg _)
        _ = Real.exp (10 * u - u ^ 2 / 160) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith only [hllT_big])
        _ = 1 := Real.exp_zero
    exact hle1.trans (Real.one_le_rpow hlogT_ge1 (by positivity))
  calc ∑ ρ ∈ S₀, w ρ * d ρ ^ 2 * a ρ ^ 2
      ≤ (∑ ρ ∈ S₀, w ρ * d ρ ^ 4) ^ (1 / 2 : ℝ) *
          (∑ ρ ∈ S₀, w ρ * a ρ ^ 4) ^ (1 / 2 : ℝ) := hcs1
    _ ≤ ((C_LV ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ)) * U ^ (1 / 2 : ℝ) *
            (Real.log T) ^ (13 / 2 : ℝ) * Real.exp (-(Real.log (Real.log T)) ^ 2 / 160)) *
          (C₅ ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) * (Real.log T) ^ (5 / 2 : ℝ)) := by gcongr
    _ = (C_LV ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ)) *
          (U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) *
          (((Real.log T) ^ (13 / 2 : ℝ) * (Real.log T) ^ (5 / 2 : ℝ)) *
            Real.exp (-(Real.log (Real.log T)) ^ 2 / 160)) := by ring
    _ = (C_LV ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ)) * U *
          ((Real.log T) ^ (9 : ℝ) * Real.exp (-(Real.log (Real.log T)) ^ 2 / 160)) := by
          rw [← Real.rpow_add hU_pos, ← Real.rpow_add hlogT_pos]; norm_num
    _ ≤ (C_LV ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ)) * U *
          (Real.log T) ^ (k ^ 2 + 3) := by gcongr

private lemma prop6_dyadic_tail_le {k C₁ C₂ C_zmv C_tail : ℝ} (hk0 : 0 < k)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCzmv : 0 < C_zmv) (hCtail : 0 < C_tail)
    {M : ℕ} (hM2 : 2 ≤ M)
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_one : 8 ≤ Real.exp 2 * 1 * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_lenT : (160 / 3 : ℝ) * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 / 20)
    (hM_lenU : 80 * Real.exp 2 * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 / 20)
    (hRH : RiemannHypothesis) {T U : ℝ}
    (hU25 : Real.exp (Real.exp 25) ≤ U)
    (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U)
    (hTU : T ^ (3 / 4 : ℝ) ≤ U) (hUT : U ≤ T)
    (hKP : ∀ {ρ : ℂ}, ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U →
      ‖deriv riemannZeta ρ‖ ^ 2 ≤ C₂ * (Real.log U) ^ 2 *
        Real.exp (C₁ / kirilaAlpha (kirilaJ M U) U +
          2 * ∑ l ∈ Finset.Icc 1 (kirilaJ M U),
            kirilaDirichletSum (Real.log (U / (2 * Real.pi))) l (kirilaJ M U) U ρ.im))
    (hZMV : ∀ {A B : ℕ} {fZ : ℝ → ℂ} {fS : (ℕ → Circle) → ℂ},
      (A : ℝ) * (B : ℝ) ≤ U ^ (1 / 4 : ℝ) → RepBivar fZ fS A B →
      ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
          (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 ≤
        C_zmv * U * Real.log U * ∫ x : ℕ → Circle, ‖fS x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle))
    (hInt : (∫ x : ℕ → Circle,
        (∏ l ∈ Finset.Icc 1 (kirilaJ M U),
          ‖truncExp (randBlockDegG l U : ℝ)
            (randKirilaSum (Real.log (U / (2 * Real.pi))) l (kirilaJ M U) U x : ℂ)‖ ^ 2) *
        (∏ l' ∈ Finset.Icc 1 (kirilaJ M T), ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
        ∂TauCeti.haarProb (ℕ → Circle)) ≤ C_tail * (Real.log T) ^ (k ^ 2)) :
    let Y := Real.log (U / (2 * Real.pi))
    let S_tail := (zetaZerosIoc (2 * U) \ zetaZerosIoc U).filter fun (ρ : ℂ) ↦
      ∀ l ∈ Finset.Icc (1 : ℕ) (kirilaJ M U),
        |kirilaDirichletSum Y l (kirilaJ M U) U ρ.im| ≤ kirilaAlpha l U ^ (-(3 / 4 : ℝ))
    ∑ ρ ∈ S_tail, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
        ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
      (C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * C_zmv * C_tail) *
        U * (Real.log T) ^ (k ^ 2 + 3) := by
  intro Y S_tail
  let J_U := kirilaJ M U
  let J_T := kirilaJ M T
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  have hT1 : 1 < T := hU1.trans_le hUT
  have hlogU_le : Real.log U ≤ Real.log T := Real.log_le_log (by linarith) hUT
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT1
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg hU1.le
  have hJ_pos : 1 ≤ J_U := (two_le_kirilaJ hUM).trans' (by decide)
  have hC1_alpha : C₁ / kirilaAlpha J_U U ≤ C₁ * (10 : ℝ) ^ M := by
    have hlt := lt_kirilaAlpha_kirilaJ hUM
    rw [zpow_neg, zpow_natCast] at hlt
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (kirilaAlpha_pos hJ_pos hUe) (by positivity)).mpr hlt.le |>.trans_eq
        (inv_inv _)) hC₁.le
  have hfac4 : ∏ l ∈ Finset.Icc 1 J_U, (1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U) ≤ Real.exp 4 :=
    prod_one_add_half_pow_randBlockDegG_le (by omega) hUM le_rfl
  let fZ : ℝ → ℂ := fun t ↦
    (∏ l ∈ Finset.Icc 1 J_U,
      truncExp (randBlockDegG l U : ℝ) (kirilaDirichletSum Y l J_U U t : ℂ)) *
    shortPoly M k T ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (k - 1)
  let fS : (ℕ → Circle) → ℂ := fun x ↦
    (∏ l ∈ Finset.Icc 1 J_U,
      truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l J_U U x : ℂ)) *
    (∏ l' ∈ Finset.Icc 1 J_T, randBlockPoly k l' T x (k - 1))
  let A_U : ℕ := ∏ l ∈ Finset.Icc 1 J_U, ⌊U ^ kirilaAlpha l U⌋₊ ^ randBlockDegG l U
  let A_T : ℕ := ∏ l' ∈ Finset.Icc 1 J_T, ⌊T ^ kirilaAlpha l' T⌋₊ ^ blockDeg k l' T
  have hrep : RepBivar fZ fS (A_U * A_T) (A_U * 1) := by
    refine (RepBivar.finsetProd (Finset.Icc 1 J_U) _ _ _ _ fun l _ ↦ ?_).mul
      (RepBivar.shortPoly M k hT1.le (k - 1))
    simpa only [Nat.ceil_natCast] using
      (RepBivar.kirilaSum Y l J_U hU1.le).truncExp (randBlockDegG l U : ℝ)
  have hAB : ((A_U * A_T : ℕ) : ℝ) * ((A_U * 1 : ℕ) : ℝ) ≤ U ^ (1 / 4 : ℝ) := by
    have hAU2 : (A_U : ℝ) ^ 2 ≤ U ^ (1 / 20 : ℝ) :=
      prod_randBlockDegG_length_le hU25 hUM hM_one hM_lenU le_rfl
    have hAT : (A_T : ℝ) ≤ U ^ (1 / 20 : ℝ) :=
      prod_blockDeg_length_le hk0 hU25 hUM hTU hUT hM_deg hM_lenT
    push_cast
    calc (A_U : ℝ) * A_T * (A_U * 1) = (A_U : ℝ) ^ 2 * A_T := by ring
      _ ≤ U ^ (1 / 20 : ℝ) * U ^ (1 / 20 : ℝ) := mul_le_mul hAU2 hAT (by positivity) (by positivity)
      _ = U ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ U ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1.le (by norm_num)
  have hpt : ∀ ρ ∈ S_tail,
      (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
        C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * (Real.log T) ^ 2 *
          ((zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2) := fun ρ hρ ↦ by
    obtain ⟨hρZ, hρ_le⟩ := Finset.mem_filter.mp hρ
    have hre : ρ.re = 1 / 2 :=
      re_eq_half_of_mem_zetaZerosIoc_of_rh hRH (Finset.mem_sdiff.mp hρZ).1
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
      rw [Complex.ext_iff]; simp [hre]
    have htrunc : ∀ l ∈ Finset.Icc 1 J_U,
        Real.exp (2 * kirilaDirichletSum Y l J_U U ρ.im) ≤
          (1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U) *
            ‖truncExp (randBlockDegG l U : ℝ) (kirilaDirichletSum Y l J_U U ρ.im : ℂ)‖ ^ 2 :=
      fun l hl ↦ by
        have h1 := exp_two_mul_le_one_add_truncExpReal_sq (eight_le_randBlockDegG l U)
          ((hρ_le l hl).trans (kirilaAlpha_rpow_neg_le_randBlockDegG_div l U))
        rw [truncExp_ofReal, Nat.ceil_natCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact h1
    have hexp_prod : Real.exp (C₁ / kirilaAlpha J_U U +
          2 * ∑ l ∈ Finset.Icc 1 J_U, kirilaDirichletSum Y l J_U U ρ.im) ≤
        Real.exp (C₁ * (10 : ℝ) ^ M + 4) *
          ∏ l ∈ Finset.Icc 1 J_U,
            ‖truncExp (randBlockDegG l U : ℝ)
              (kirilaDirichletSum Y l J_U U ρ.im : ℂ)‖ ^ 2 := by
      rw [Real.exp_add, Finset.mul_sum, Real.exp_sum, Real.exp_add]
      calc Real.exp (C₁ / kirilaAlpha J_U U) *
            ∏ l ∈ Finset.Icc 1 J_U, Real.exp (2 * kirilaDirichletSum Y l J_U U ρ.im)
          ≤ Real.exp (C₁ * (10 : ℝ) ^ M) *
              ∏ l ∈ Finset.Icc 1 J_U, ((1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U) *
                ‖truncExp (randBlockDegG l U : ℝ)
                  (kirilaDirichletSum Y l J_U U ρ.im : ℂ)‖ ^ 2) :=
            mul_le_mul (Real.exp_le_exp.mpr hC1_alpha)
              (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) htrunc)
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_nonneg _)
        _ = Real.exp (C₁ * (10 : ℝ) ^ M) *
              (∏ l ∈ Finset.Icc 1 J_U, (1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U)) *
              (∏ l ∈ Finset.Icc 1 J_U, ‖truncExp (randBlockDegG l U : ℝ)
                (kirilaDirichletSum Y l J_U U ρ.im : ℂ)‖ ^ 2) := by
            rw [Finset.prod_mul_distrib]; ring
        _ ≤ Real.exp (C₁ * (10 : ℝ) ^ M) * Real.exp 4 *
              (∏ l ∈ Finset.Icc 1 J_U, ‖truncExp (randBlockDegG l U : ℝ)
                (kirilaDirichletSum Y l J_U U ρ.im : ℂ)‖ ^ 2) := by gcongr
        _ = _ := by ring
    have hkp := (hKP hρZ).trans (mul_le_mul_of_nonneg_left hexp_prod (by positivity))
    have hlogU_sq : (Real.log U) ^ 2 ≤ (Real.log T) ^ 2 := pow_le_pow_left₀ hlogU_nn hlogU_le 2
    have hnorm_fZ : ‖fZ ρ.im‖ ^ 2 =
        (∏ l ∈ Finset.Icc 1 J_U,
          ‖truncExp (randBlockDegG l U : ℝ) (kirilaDirichletSum Y l J_U U ρ.im : ℂ)‖ ^ 2) *
          ‖shortPoly M k T ρ (k - 1)‖ ^ 2 := by
      dsimp only [fZ]; rw [← hρ_eq, norm_mul, mul_pow, norm_prod, Finset.prod_pow]
    calc (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2
        ≤ (zeroMultiplicity ρ : ℝ) *
            (C₂ * (Real.log U) ^ 2 * (Real.exp (C₁ * (10 : ℝ) ^ M + 4) *
              ∏ l ∈ Finset.Icc 1 J_U, ‖truncExp (randBlockDegG l U : ℝ)
                (kirilaDirichletSum Y l J_U U ρ.im : ℂ)‖ ^ 2)) *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 2 := by gcongr
      _ ≤ (zeroMultiplicity ρ : ℝ) *
            (C₂ * (Real.log T) ^ 2 * (Real.exp (C₁ * (10 : ℝ) ^ M + 4) *
              ∏ l ∈ Finset.Icc 1 J_U, ‖truncExp (randBlockDegG l U : ℝ)
                (kirilaDirichletSum Y l J_U U ρ.im : ℂ)‖ ^ 2)) *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 2 := by gcongr
      _ = C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * (Real.log T) ^ 2 *
            ((zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2) := by rw [hnorm_fZ]; ring
  have hsum_Z : ∑ ρ ∈ S_tail, (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 ≤
      C_zmv * U * Real.log U * (C_tail * (Real.log T) ^ (k ^ 2)) := by
    have hsub : ∑ ρ ∈ S_tail, (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 ≤
        ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
          (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    have hint_eq : (∫ x : ℕ → Circle, ‖fS x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) =
        ∫ x : ℕ → Circle,
          (∏ l ∈ Finset.Icc 1 J_U,
            ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l J_U U x : ℂ)‖ ^ 2) *
          (∏ l' ∈ Finset.Icc 1 J_T, ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
          ∂TauCeti.haarProb (ℕ → Circle) := by
      congr 1; ext x; dsimp only [fS]
      rw [norm_mul, mul_pow, norm_prod, norm_prod, Finset.prod_pow, Finset.prod_pow]
    exact (hsub.trans (hZMV hAB hrep)).trans
      (mul_le_mul_of_nonneg_left (hint_eq ▸ hInt) (by positivity))
  have hlog3 : (Real.log T) ^ 2 * Real.log U * (Real.log T) ^ (k ^ 2) ≤
      (Real.log T) ^ (k ^ 2 + 3) := by
    calc (Real.log T) ^ 2 * Real.log U * (Real.log T) ^ (k ^ 2)
        ≤ (Real.log T) ^ 2 * Real.log T * (Real.log T) ^ (k ^ 2) := by gcongr
      _ = (Real.log T) ^ (k ^ 2) * (Real.log T) ^ ((3 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; ring
      _ = (Real.log T) ^ (k ^ 2 + 3) := by rw [← Real.rpow_add hlogT_pos, Nat.cast_ofNat]
  calc ∑ ρ ∈ S_tail, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
          ‖shortPoly M k T ρ (k - 1)‖ ^ 2
      ≤ ∑ ρ ∈ S_tail, C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * (Real.log T) ^ 2 *
          ((zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2) := Finset.sum_le_sum hpt
    _ = C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * (Real.log T) ^ 2 *
          ∑ ρ ∈ S_tail, (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * (Real.log T) ^ 2 *
          (C_zmv * U * Real.log U * (C_tail * (Real.log T) ^ (k ^ 2))) := by gcongr
    _ = (C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * C_zmv * C_tail) * U *
          ((Real.log T) ^ 2 * Real.log U * (Real.log T) ^ (k ^ 2)) := by ring
    _ ≤ (C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * C_zmv * C_tail) * U *
          (Real.log T) ^ (k ^ 2 + 3) := by gcongr

private lemma prop6_dyadic_mid_j_le {k C₁ C₂ C_zmv C_mid : ℝ} (hk0 : 0 < k)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCzmv : 0 < C_zmv) (hCmid : 0 < C_mid)
    {M j : ℕ} (hM2 : 2 ≤ M)
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_one : 8 ≤ Real.exp 2 * 1 * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_lenT : (160 / 3 : ℝ) * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 / 20)
    (hM_lenU : 80 * Real.exp 2 * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 / 20)
    (hM_160 : 20 * (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 160)
    (hM_exp : 20 * (10 : ℝ) ^ (-(M : ℤ)) ≤ Real.exp (-(320 * (20 * C₁ + 2))))
    (hRH : RiemannHypothesis) {T U : ℝ}
    (hU25 : Real.exp (Real.exp 25) ≤ U)
    (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U)
    (hTU : T ^ (3 / 4 : ℝ) ≤ U) (hUT : U ≤ T)
    (hj1 : 1 ≤ j) (hjJ : j < kirilaJ M U)
    (hKP : ∀ {ρ : ℂ}, ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U →
      ‖deriv riemannZeta ρ‖ ^ 2 ≤ C₂ * (Real.log U) ^ 2 *
        Real.exp (C₁ / kirilaAlpha j U +
          2 * ∑ l ∈ Finset.Icc 1 j,
            kirilaDirichletSum (Real.log (U / (2 * Real.pi))) l j U ρ.im))
    (hZMV : ∀ {A B : ℕ} {fZ : ℝ → ℂ} {fS : (ℕ → Circle) → ℂ},
      (A : ℝ) * (B : ℝ) ≤ U ^ (1 / 4 : ℝ) → RepBivar fZ fS A B →
      ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
          (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 ≤
        C_zmv * U * Real.log U * ∫ x : ℕ → Circle, ‖fS x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle))
    (hInt : ∀ {m s : ℕ}, j + 1 ≤ m → m ≤ kirilaJ M U →
      (∫ x : ℕ → Circle,
        (randKirilaSum (Real.log (U / (2 * Real.pi))) (j + 1) m U x) ^ (2 * s) *
        (∏ l ∈ Finset.Icc 1 j,
          ‖truncExp (randBlockDegG l U : ℝ)
            (randKirilaSum (Real.log (U / (2 * Real.pi))) l j U x : ℂ)‖ ^ 2) *
        (∏ l' ∈ Finset.Icc 1 (kirilaJ M T), ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
        ∂TauCeti.haarProb (ℕ → Circle)) ≤
      C_mid * (1 / kirilaAlpha (j + 1) U) * (40 * (s : ℝ)) ^ s * (Real.log T) ^ (k ^ 2)) :
    let Y := Real.log (U / (2 * Real.pi))
    let S_mid_j := @Finset.filter ℂ (fun ρ ↦
      (∀ l ∈ Finset.Icc (1 : ℕ) j,
        |kirilaDirichletSum Y l j U ρ.im| ≤ kirilaAlpha l U ^ (-(3 / 4 : ℝ))) ∧
      (∃ m ∈ Finset.Icc (j + 1) (kirilaJ M U),
        kirilaAlpha (j + 1) U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y (j + 1) m U ρ.im|))
      (fun _ ↦ Classical.propDecidable _) (zetaZerosIoc (2 * U) \ zetaZerosIoc U)
    ∑ ρ ∈ S_mid_j, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
        ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
      (C₂ * Real.exp 4 * C_zmv * C_mid) * (1 / 2 : ℝ) ^ (kirilaJ M U - j) *
        U * (Real.log T) ^ (k ^ 2 + 3) := by
  intro Y S_mid_j
  let J_U := kirilaJ M U
  let J_T := kirilaJ M T
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  have hT1 : 1 < T := hU1.trans_le hUT
  have hlogU_le : Real.log U ≤ Real.log T := Real.log_le_log (by linarith) hUT
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT1
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg hU1.le
  let a : ℝ := kirilaAlpha (j + 1) U
  have ha_pos : 0 < a := kirilaAlpha_pos (by omega : 1 ≤ j + 1) hUe
  have ha_le20 : a ≤ 20 * (10 : ℝ) ^ (-(M : ℤ)) := kirilaAlpha_le_twenty_mul hUM (by omega)
  have ha_160 : a ≤ 1 / 160 := ha_le20.trans hM_160
  have ha_exp : a ≤ Real.exp (-(320 * (20 * C₁ + 2))) := ha_le20.trans hM_exp
  let s : ℕ := ⌊1 / (80 * a)⌋₊
  have hs_up : (s : ℝ) ≤ 1 / (80 * a) := Nat.floor_le (by positivity)
  have hs_lo : 1 / (160 * a) ≤ (s : ℝ) := by
    have hx2 : 2 ≤ 1 / (80 * a) := by rw [le_div_iff₀ (by positivity)]; linarith only [ha_160]
    have hlt := Nat.lt_floor_add_one (1 / (80 * a))
    have h1 : 1 / (160 * a) = (1 / (80 * a)) / 2 := by ring
    linarith only [hlt, hx2, h1]
  have hs1 : 1 ≤ s := by
    have : 2 ≤ 1 / (80 * a) := by rw [le_div_iff₀ (by positivity)]; linarith only [ha_160]
    exact Nat.le_floor (by linarith only [this])
  have ha_succ : a = 20 * kirilaAlpha j U := kirilaAlpha_succ hj1 U
  have hfac4 : ∏ l ∈ Finset.Icc 1 j, (1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U) ≤ Real.exp 4 :=
    prod_one_add_half_pow_randBlockDegG_le (by omega) hUM hjJ.le
  let S_m : ℕ → Finset ℂ := fun m ↦ (zetaZerosIoc (2 * U) \ zetaZerosIoc U).filter fun (ρ : ℂ) ↦
    (∀ l ∈ Finset.Icc (1 : ℕ) j,
      |kirilaDirichletSum Y l j U ρ.im| ≤ kirilaAlpha l U ^ (-(3 / 4 : ℝ))) ∧
    a ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y (j + 1) m U ρ.im|
  have hcover : S_mid_j ⊆ (Finset.Icc (j + 1) J_U).biUnion S_m := fun ρ hρ ↦ by
    rw [mem_filter_iff'] at hρ
    obtain ⟨hρZ, hρl, m, hm, hρm⟩ := hρ
    exact Finset.mem_biUnion.mpr ⟨m, hm, mem_filter_iff'.mpr ⟨hρZ, hρl, hρm⟩⟩
  have hm_bd : ∀ m ∈ Finset.Icc (j + 1) J_U,
      ∑ ρ ∈ S_m m, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
          ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
        (C₂ * Real.exp 4 * C_zmv * C_mid) *
          (Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
            a ^ ((3 / 2 : ℝ) * (s : ℝ))) *
          U * (Real.log T) ^ (k ^ 2 + 3) := fun m hm ↦ by
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hm2 := (Finset.mem_Icc.mp hm).2
    let fZ : ℝ → ℂ := fun t ↦
      ((kirilaDirichletSum Y (j + 1) m U t : ℂ) ^ s) *
      (∏ l ∈ Finset.Icc 1 j,
        truncExp (randBlockDegG l U : ℝ) (kirilaDirichletSum Y l j U t : ℂ)) *
      shortPoly M k T ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (k - 1)
    let fS : (ℕ → Circle) → ℂ := fun x ↦
      ((randKirilaSum Y (j + 1) m U x : ℂ) ^ s) *
      (∏ l ∈ Finset.Icc 1 j,
        truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)) *
      (∏ l' ∈ Finset.Icc 1 J_T, randBlockPoly k l' T x (k - 1))
    let A_mid : ℕ := ⌊U ^ a⌋₊ ^ s
    let A_U : ℕ := ∏ l ∈ Finset.Icc 1 j, ⌊U ^ kirilaAlpha l U⌋₊ ^ randBlockDegG l U
    let A_T : ℕ := ∏ l' ∈ Finset.Icc 1 J_T, ⌊T ^ kirilaAlpha l' T⌋₊ ^ blockDeg k l' T
    have hrep : RepBivar fZ fS (A_mid * A_U * A_T) (A_mid * A_U * 1) := by
      have hG : RepBivar
          (fun t ↦ ∏ l ∈ Finset.Icc 1 j,
            truncExp (randBlockDegG l U : ℝ) (kirilaDirichletSum Y l j U t : ℂ))
          (fun x ↦ ∏ l ∈ Finset.Icc 1 j,
            truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)) A_U A_U := by
        refine RepBivar.finsetProd (Finset.Icc 1 j) _ _ _ _ fun l _ ↦ ?_
        simpa only [Nat.ceil_natCast] using
          (RepBivar.kirilaSum Y l j hU1.le).truncExp (randBlockDegG l U : ℝ)
      exact (((RepBivar.kirilaSum Y (j + 1) m hU1.le).pow s).mul hG).mul
        (RepBivar.shortPoly M k hT1.le (k - 1))
    have hAB : ((A_mid * A_U * A_T : ℕ) : ℝ) * ((A_mid * A_U * 1 : ℕ) : ℝ) ≤
        U ^ (1 / 4 : ℝ) := by
      have hAmid2 : (A_mid : ℝ) ^ 2 ≤ U ^ (1 / 40 : ℝ) := by
        have h1 : (A_mid : ℝ) ^ 2 = (⌊U ^ a⌋₊ : ℝ) ^ (2 * s) := by
          dsimp only [A_mid]; push_cast; rw [← pow_mul]; congr 1; ring
        have h2 : (⌊U ^ a⌋₊ : ℝ) ^ (2 * s) ≤ U ^ (a * ((2 * s : ℕ) : ℝ)) :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.floor_le (Real.rpow_nonneg (by linarith) _)) _).trans_eq
            (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)])
        have hexp : a * ((2 * s : ℕ) : ℝ) ≤ 1 / 40 := by
          push_cast
          calc a * (2 * (s : ℝ)) ≤ a * (2 * (1 / (80 * a))) := by gcongr
            _ = 1 / 40 := by field_simp [ha_pos.ne']; ring
        exact (h1 ▸ h2).trans (Real.rpow_le_rpow_of_exponent_le hU1.le hexp)
      have hAU2 : (A_U : ℝ) ^ 2 ≤ U ^ (1 / 20 : ℝ) :=
        prod_randBlockDegG_length_le hU25 hUM hM_one hM_lenU hjJ.le
      have hAT : (A_T : ℝ) ≤ U ^ (1 / 20 : ℝ) :=
        prod_blockDeg_length_le hk0 hU25 hUM hTU hUT hM_deg hM_lenT
      push_cast
      calc (A_mid : ℝ) * A_U * A_T * (A_mid * A_U * 1) = (A_mid : ℝ) ^ 2 * (A_U : ℝ) ^ 2 * A_T :=
            by ring
        _ ≤ U ^ (1 / 40 : ℝ) * U ^ (1 / 20 : ℝ) * U ^ (1 / 20 : ℝ) := by gcongr
        _ = U ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
        _ ≤ U ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1.le (by norm_num)
    have hpt : ∀ ρ ∈ S_m m,
        (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
          C₂ * Real.exp (C₁ / kirilaAlpha j U + 4) * a ^ ((3 / 2 : ℝ) * (s : ℝ)) *
            (Real.log T) ^ 2 * ((zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2) := fun ρ hρ ↦ by
      obtain ⟨hρZ, hρ_le, hρ_gt⟩ := Finset.mem_filter.mp hρ
      have hre : ρ.re = 1 / 2 :=
        re_eq_half_of_mem_zetaZerosIoc_of_rh hRH (Finset.mem_sdiff.mp hρZ).1
      have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
        rw [Complex.ext_iff]; simp [hre]
      have hgt1 : 1 ≤ a ^ ((3 / 2 : ℝ) * (s : ℝ)) *
          (kirilaDirichletSum Y (j + 1) m U ρ.im) ^ (2 * s) := by
        have hlt1 : 1 < a ^ (3 / 4 : ℝ) * |kirilaDirichletSum Y (j + 1) m U ρ.im| := by
          have hmul := mul_lt_mul_of_pos_left hρ_gt (Real.rpow_pos_of_pos ha_pos (3 / 4 : ℝ))
          rwa [← Real.rpow_add ha_pos, add_neg_cancel, Real.rpow_zero] at hmul
        have hpow := pow_le_pow_left₀ zero_le_one hlt1.le (2 * s)
        rw [one_pow, mul_pow, ← Real.rpow_natCast (a ^ (3 / 4 : ℝ)) (2 * s),
          ← Real.rpow_mul ha_pos.le,
          show (3 / 4 : ℝ) * ((2 * s : ℕ) : ℝ) = (3 / 2 : ℝ) * (s : ℝ) by push_cast; ring,
          pow_mul, sq_abs, ← pow_mul] at hpow
        exact hpow
      have htrunc : ∀ l ∈ Finset.Icc 1 j,
          Real.exp (2 * kirilaDirichletSum Y l j U ρ.im) ≤
            (1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U) *
              ‖truncExp (randBlockDegG l U : ℝ) (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2 :=
        fun l hl ↦ by
          have h1 := exp_two_mul_le_one_add_truncExpReal_sq (eight_le_randBlockDegG l U)
            ((hρ_le l hl).trans (kirilaAlpha_rpow_neg_le_randBlockDegG_div l U))
          rw [truncExp_ofReal, Nat.ceil_natCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact h1
      have hexp_prod : Real.exp (C₁ / kirilaAlpha j U +
            2 * ∑ l ∈ Finset.Icc 1 j, kirilaDirichletSum Y l j U ρ.im) ≤
          Real.exp (C₁ / kirilaAlpha j U + 4) *
            ∏ l ∈ Finset.Icc 1 j,
              ‖truncExp (randBlockDegG l U : ℝ) (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2 := by
        rw [Real.exp_add, Finset.mul_sum, Real.exp_sum, Real.exp_add]
        calc Real.exp (C₁ / kirilaAlpha j U) *
              ∏ l ∈ Finset.Icc 1 j, Real.exp (2 * kirilaDirichletSum Y l j U ρ.im)
            ≤ Real.exp (C₁ / kirilaAlpha j U) *
                ∏ l ∈ Finset.Icc 1 j, ((1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U) *
                  ‖truncExp (randBlockDegG l U : ℝ)
                    (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) htrunc)
                (Real.exp_nonneg _)
          _ = Real.exp (C₁ / kirilaAlpha j U) *
                (∏ l ∈ Finset.Icc 1 j, (1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U)) *
                (∏ l ∈ Finset.Icc 1 j, ‖truncExp (randBlockDegG l U : ℝ)
                  (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2) := by
              rw [Finset.prod_mul_distrib]; ring
          _ ≤ Real.exp (C₁ / kirilaAlpha j U) * Real.exp 4 *
                (∏ l ∈ Finset.Icc 1 j, ‖truncExp (randBlockDegG l U : ℝ)
                  (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2) := by gcongr
          _ = _ := by ring
      have hkp := (hKP hρZ).trans (mul_le_mul_of_nonneg_left hexp_prod (by positivity))
      have hlogU_sq : (Real.log U) ^ 2 ≤ (Real.log T) ^ 2 := pow_le_pow_left₀ hlogU_nn hlogU_le 2
      have hnorm_fZ : ‖fZ ρ.im‖ ^ 2 =
          (kirilaDirichletSum Y (j + 1) m U ρ.im) ^ (2 * s) *
          (∏ l ∈ Finset.Icc 1 j,
            ‖truncExp (randBlockDegG l U : ℝ) (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2) *
          ‖shortPoly M k T ρ (k - 1)‖ ^ 2 := by
        dsimp only [fZ]; rw [← hρ_eq, norm_mul, norm_mul, mul_pow, mul_pow, norm_prod,
          Finset.prod_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul,
          mul_comm s 2, pow_mul, sq_abs, ← pow_mul]
      have hd_bd : ‖deriv riemannZeta ρ‖ ^ 2 ≤
          C₂ * (Real.log T) ^ 2 * Real.exp (C₁ / kirilaAlpha j U + 4) *
            a ^ ((3 / 2 : ℝ) * (s : ℝ)) * (kirilaDirichletSum Y (j + 1) m U ρ.im) ^ (2 * s) *
            (∏ l ∈ Finset.Icc 1 j, ‖truncExp (randBlockDegG l U : ℝ)
              (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2) := by
        calc ‖deriv riemannZeta ρ‖ ^ 2
            ≤ (C₂ * (Real.log T) ^ 2 * (Real.exp (C₁ / kirilaAlpha j U + 4) *
                ∏ l ∈ Finset.Icc 1 j, ‖truncExp (randBlockDegG l U : ℝ)
                  (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2)) * 1 := by
              rw [mul_one]; exact hkp.trans (by gcongr)
          _ ≤ (C₂ * (Real.log T) ^ 2 * (Real.exp (C₁ / kirilaAlpha j U + 4) *
                ∏ l ∈ Finset.Icc 1 j, ‖truncExp (randBlockDegG l U : ℝ)
                  (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2)) *
                (a ^ ((3 / 2 : ℝ) * (s : ℝ)) *
                  (kirilaDirichletSum Y (j + 1) m U ρ.im) ^ (2 * s)) :=
              mul_le_mul_of_nonneg_left hgt1 (by positivity)
          _ = _ := by ring
      calc (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2
          ≤ (zeroMultiplicity ρ : ℝ) *
              (C₂ * (Real.log T) ^ 2 * Real.exp (C₁ / kirilaAlpha j U + 4) *
                a ^ ((3 / 2 : ℝ) * (s : ℝ)) * (kirilaDirichletSum Y (j + 1) m U ρ.im) ^ (2 * s) *
                (∏ l ∈ Finset.Icc 1 j, ‖truncExp (randBlockDegG l U : ℝ)
                  (kirilaDirichletSum Y l j U ρ.im : ℂ)‖ ^ 2)) *
              ‖shortPoly M k T ρ (k - 1)‖ ^ 2 := by gcongr
        _ = C₂ * Real.exp (C₁ / kirilaAlpha j U + 4) * a ^ ((3 / 2 : ℝ) * (s : ℝ)) *
              (Real.log T) ^ 2 * ((zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2) := by
            rw [hnorm_fZ]; ring
    have hint_eq : (∫ x : ℕ → Circle, ‖fS x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) =
        ∫ x : ℕ → Circle,
          (randKirilaSum Y (j + 1) m U x) ^ (2 * s) *
          (∏ l ∈ Finset.Icc 1 j,
            ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)‖ ^ 2) *
          (∏ l' ∈ Finset.Icc 1 J_T, ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
          ∂TauCeti.haarProb (ℕ → Circle) := by
      congr 1; ext x; dsimp only [fS]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_prod, norm_prod, Finset.prod_pow,
        Finset.prod_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul,
        mul_comm s 2, pow_mul, sq_abs, ← pow_mul]
    have hsum_Z : ∑ ρ ∈ S_m m, (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 ≤
        C_zmv * U * Real.log U *
          (C_mid * (1 / a) * (40 * (s : ℝ)) ^ s * (Real.log T) ^ (k ^ 2)) := by
      have hsub : ∑ ρ ∈ S_m m, (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 ≤
          ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
            (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      exact (hsub.trans (hZMV hAB hrep)).trans
        (mul_le_mul_of_nonneg_left (hint_eq ▸ hInt hm1 hm2) (by positivity))
    have hlog3 : (Real.log T) ^ 2 * Real.log U * (Real.log T) ^ (k ^ 2) ≤
        (Real.log T) ^ (k ^ 2 + 3) := by
      calc (Real.log T) ^ 2 * Real.log U * (Real.log T) ^ (k ^ 2)
          ≤ (Real.log T) ^ 2 * Real.log T * (Real.log T) ^ (k ^ 2) := by gcongr
        _ = (Real.log T) ^ (k ^ 2) * (Real.log T) ^ ((3 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; ring
        _ = (Real.log T) ^ (k ^ 2 + 3) := by rw [← Real.rpow_add hlogT_pos, Nat.cast_ofNat]
    calc ∑ ρ ∈ S_m m, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 2
        ≤ ∑ ρ ∈ S_m m, C₂ * Real.exp (C₁ / kirilaAlpha j U + 4) * a ^ ((3 / 2 : ℝ) * (s : ℝ)) *
            (Real.log T) ^ 2 * ((zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2) := Finset.sum_le_sum hpt
      _ = C₂ * Real.exp (C₁ / kirilaAlpha j U + 4) * a ^ ((3 / 2 : ℝ) * (s : ℝ)) *
            (Real.log T) ^ 2 * ∑ ρ ∈ S_m m, (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C₂ * Real.exp (C₁ / kirilaAlpha j U + 4) * a ^ ((3 / 2 : ℝ) * (s : ℝ)) *
            (Real.log T) ^ 2 * (C_zmv * U * Real.log U *
              (C_mid * (1 / a) * (40 * (s : ℝ)) ^ s * (Real.log T) ^ (k ^ 2))) := by gcongr
      _ = (C₂ * Real.exp 4 * C_zmv * C_mid) *
            (Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
              a ^ ((3 / 2 : ℝ) * (s : ℝ))) * U *
            ((Real.log T) ^ 2 * Real.log U * (Real.log T) ^ (k ^ 2)) := by
          rw [Real.exp_add (C₁ / kirilaAlpha j U) 4]; ring
      _ ≤ (C₂ * Real.exp 4 * C_zmv * C_mid) *
            (Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
              a ^ ((3 / 2 : ℝ) * (s : ℝ))) * U * (Real.log T) ^ (k ^ 2 + 3) := by gcongr
  have hdecay : ((J_U - j : ℕ) : ℝ) *
      (Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
        a ^ ((3 / 2 : ℝ) * (s : ℝ))) ≤ (1 / 2 : ℝ) ^ (J_U - j) := by
    have ha_le1 : a ≤ 1 := ha_160.trans (by norm_num)
    have h40s_le : (40 * (s : ℝ)) ^ s ≤ a ^ (-(s : ℝ)) := by
      have h1 : 40 * (s : ℝ) ≤ a⁻¹ := by
        calc 40 * (s : ℝ) ≤ 40 * (1 / (80 * a)) := by gcongr
          _ = (1 / 2 : ℝ) * a⁻¹ := by ring
          _ ≤ 1 * a⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = a⁻¹ := one_mul _
      calc (40 * (s : ℝ)) ^ s ≤ (a⁻¹) ^ s := pow_le_pow_left₀ (by positivity) h1 s
        _ = a ^ (-(s : ℝ)) := by rw [Real.rpow_neg ha_pos.le, Real.rpow_natCast, inv_pow]
    have ha_s2 : a ^ (-(s : ℝ)) * a ^ ((3 / 2 : ℝ) * (s : ℝ)) ≤
        Real.exp (-(20 * C₁ + 2) / a) := by
      rw [← Real.rpow_add ha_pos, show -(s : ℝ) + (3 / 2 : ℝ) * (s : ℝ) = (s : ℝ) / 2 by ring]
      have h1 : (1 / (320 * a) : ℝ) ≤ (s : ℝ) / 2 := by
        have hdiv : (1 / (320 * a) : ℝ) = (1 / (160 * a)) / 2 := by ring
        linarith only [hs_lo, hdiv]
      calc a ^ ((s : ℝ) / 2) ≤ a ^ (1 / (320 * a)) :=
            Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 h1
        _ ≤ (Real.exp (-(320 * (20 * C₁ + 2)))) ^ (1 / (320 * a)) :=
            Real.rpow_le_rpow ha_pos.le ha_exp (by positivity)
        _ = Real.exp (-(20 * C₁ + 2) / a) := by
            rw [← Real.exp_mul]; congr 1; field_simp [ha_pos.ne']
    have hC1_eq : C₁ / kirilaAlpha j U = 20 * C₁ / a := by
      rw [ha_succ]; field_simp [ha_pos.ne']
    have h1a_exp : 1 / a ≤ Real.exp (1 / a) := by linarith only [Real.add_one_le_exp (1 / a)]
    have hexp_1a : Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
        a ^ ((3 / 2 : ℝ) * (s : ℝ)) ≤ Real.exp (-1 / a) := by
      calc Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
              a ^ ((3 / 2 : ℝ) * (s : ℝ))
          = (Real.exp (C₁ / kirilaAlpha j U) * (1 / a)) *
              ((40 * (s : ℝ)) ^ s * a ^ ((3 / 2 : ℝ) * (s : ℝ))) := by ring
        _ ≤ (Real.exp (20 * C₁ / a) * Real.exp (1 / a)) * Real.exp (-(20 * C₁ + 2) / a) := by
            rw [hC1_eq]
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1a_exp (Real.exp_nonneg _))
              ((mul_le_mul_of_nonneg_right h40s_le (by positivity)).trans ha_s2)
              (by positivity) (by positivity)
        _ = Real.exp (-1 / a) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have ha_pow20 : a ≤ (1 / 20 : ℝ) ^ (J_U - j) := by
      have ha_eq : a = kirilaAlpha J_U U * (1 / 20 : ℝ) ^ (J_U - (j + 1)) := by
        dsimp only [a]
        rw [kirilaAlpha_of_pos (by omega : 1 ≤ j + 1) U,
          kirilaAlpha_of_pos (by omega : 1 ≤ J_U) U]
        have hpow : (20 : ℝ) ^ (J_U - 1) = (20 : ℝ) ^ (j + 1 - 1) * (20 : ℝ) ^ (J_U - (j + 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, one_div, inv_pow]; field_simp [(by positivity : (20 : ℝ) ^ (J_U - (j + 1)) ≠ 0)]
      have hJ_le : kirilaAlpha J_U U ≤ 1 / 20 :=
        (kirilaAlpha_le_twenty_mul hUM le_rfl).trans (hM_160.trans (by norm_num))
      have hpow_succ : J_U - j = (J_U - (j + 1)) + 1 := by omega
      calc a ≤ (1 / 20 : ℝ) * (1 / 20 : ℝ) ^ (J_U - (j + 1)) := by
            rw [ha_eq]; exact mul_le_mul_of_nonneg_right hJ_le (by positivity)
        _ = (1 / 20 : ℝ) ^ (J_U - j) := by rw [hpow_succ, pow_succ']
    have hpow20_ge : 2 * (J_U - j) ≤ 20 ^ (J_U - j) := by
      have h2m : ∀ t : ℕ, 2 * t ≤ 20 ^ t := Nat.rec (by simp) (fun n ih ↦ by
        have h1 : 1 ≤ 20 ^ n := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ']; omega)
      exact h2m (J_U - j)
    have h1a_ge : 2 * ((J_U - j : ℕ) : ℝ) ≤ 1 / a := by
      have h1 : (20 : ℝ) ^ (J_U - j) ≤ 1 / a := by
        have hinv := (inv_le_inv₀ (by positivity : (0 : ℝ) < (1 / 20 : ℝ) ^ (J_U - j)) ha_pos).mpr
          ha_pow20
        rwa [one_div, inv_pow, inv_inv, ← one_div] at hinv
      have h2 : (2 * ((J_U - j : ℕ) : ℝ)) ≤ (20 : ℝ) ^ (J_U - j) := by exact_mod_cast hpow20_ge
      exact h2.trans h1
    have hexp_neg1_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      linarith only [Real.exp_neg_one_lt_d9]
    calc ((J_U - j : ℕ) : ℝ) * (Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
            a ^ ((3 / 2 : ℝ) * (s : ℝ)))
        ≤ ((J_U - j : ℕ) : ℝ) * Real.exp (-1 / a) :=
          mul_le_mul_of_nonneg_left (hexp_1a.trans_eq' (by ring)) (Nat.cast_nonneg _)
      _ ≤ ((J_U - j : ℕ) : ℝ) * Real.exp (-2 * ((J_U - j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have hneg : -(1 / a) ≤ -2 * ((J_U - j : ℕ) : ℝ) := by linarith only [h1a_ge]
            linarith only [hneg, show (-1 : ℝ) / a = -(1 / a) by ring])) (Nat.cast_nonneg _)
      _ ≤ Real.exp ((J_U - j : ℕ) : ℝ) * Real.exp (-2 * ((J_U - j : ℕ) : ℝ)) := by
          gcongr; linarith only [Real.add_one_le_exp ((J_U - j : ℕ) : ℝ)]
      _ = (Real.exp (-1 : ℝ)) ^ (J_U - j) := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ (J_U - j) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_neg1_half _
  calc ∑ ρ ∈ S_mid_j, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
          ‖shortPoly M k T ρ (k - 1)‖ ^ 2
      ≤ ∑ ρ ∈ (Finset.Icc (j + 1) J_U).biUnion S_m,
          (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
    _ ≤ ∑ m ∈ Finset.Icc (j + 1) J_U, ∑ ρ ∈ S_m m,
          (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 2 :=
        sum_biUnion_le_sum_nonneg _ _ fun _ _ _ _ ↦ by positivity
    _ ≤ ∑ _m ∈ Finset.Icc (j + 1) J_U,
          (C₂ * Real.exp 4 * C_zmv * C_mid) *
            (Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
              a ^ ((3 / 2 : ℝ) * (s : ℝ))) * U * (Real.log T) ^ (k ^ 2 + 3) :=
        Finset.sum_le_sum hm_bd
    _ = (C₂ * Real.exp 4 * C_zmv * C_mid) *
          (((J_U - j : ℕ) : ℝ) * (Real.exp (C₁ / kirilaAlpha j U) * (1 / a) * (40 * (s : ℝ)) ^ s *
            a ^ ((3 / 2 : ℝ) * (s : ℝ)))) * U * (Real.log T) ^ (k ^ 2 + 3) := by
        rw [Finset.sum_const, Nat.card_Icc,
          show J_U + 1 - (j + 1) = J_U - j by omega, nsmul_eq_mul]; ring
    _ ≤ (C₂ * Real.exp 4 * C_zmv * C_mid) * (1 / 2 : ℝ) ^ (J_U - j) *
          U * (Real.log T) ^ (k ^ 2 + 3) := by gcongr

/-! ## Section 3: Main Dyadic and Full-Range Second-Moment Bounds (`prop_six_of_rh`) -/

/-- Conditional (under `RiemannHypothesis`) dyadic twisted second-moment bound over
`U < Im ρ ≤ 2 * U` for `T ^ (3 / 4) ≤ U ≤ T`. -/
theorem prop_six_dyadic_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M → ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {T U : ℝ},
      T₀ ≤ T → T ^ (3 / 4 : ℝ) ≤ U → U ≤ T →
      ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
        (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
        C * U * (Real.log T) ^ (k ^ 2 + 3) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hKP⟩ := kirila_deriv_riemannZeta_upper_bound_sub_log_two_pi hRH
  obtain ⟨C_LV, hCLV, hLV⟩ := kirila_large_values_zero_count_bound hRH
  obtain ⟨C₈, hC₈, T₈, hT₈, h8⟩ := kirila_zetaDerivMomentSum_eighth_le hRH
  obtain ⟨C_zmv, hCzmv, hZMV⟩ := exists_zmv_const_of_repBivar_of_rh hRH
  obtain ⟨C_tail, hCtail, hInt_tail⟩ := integral_prop6_tail_le hk0 hk2
  obtain ⟨C_mid, hCmid, hInt_mid⟩ := integral_prop6_mid_le hk0 hk2
  obtain ⟨M₅, hM₅⟩ := sum_shortPoly_sq_dyadic_le_of_rh hRH hk0 (k - 1)
  obtain ⟨M_c, hM_c2, hM_deg, hM_one, hM_lenT, hM_lenU, hM_160, hM_exp⟩ :=
    prop6_M_cutoff hk0
  refine ⟨max M_c M₅, fun {M} hM ↦ ?_⟩
  have hMMc : M_c ≤ M := (le_max_left _ _).trans hM
  have hM2 : 2 ≤ M := hM_c2.trans hMMc
  have hM1 : 1 ≤ M := by omega
  obtain ⟨T_kp, hT_kp, hKP_M⟩ := hKP M hM1
  obtain ⟨T_lv, hT_lv, hLV_M⟩ := hLV M hM1
  obtain ⟨C₅, hC₅, T₅, hT₅, h5_M⟩ := hM₅ ((le_max_right _ _).trans hM)
  let C_S0 := C_LV ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ 26 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ)
  let C_tl := C₂ * Real.exp (C₁ * (10 : ℝ) ^ M + 4) * C_zmv * C_tail
  let C_md := 2 * (C₂ * Real.exp 4 * C_zmv * C_mid)
  let U₀ : ℝ := max (max T_kp T_lv) (max (max T₈ (Real.exp (Real.exp 25))) 10)
  let T₀ : ℝ := max T₅ (max U₀ (Real.exp (Real.exp 1600))) ^ (4 / 3 : ℝ)
  have hU₀_ge25 : Real.exp (Real.exp 25) ≤ U₀ :=
    (le_max_right _ _).trans (le_max_left _ _ |>.trans (le_max_right _ _))
  have hT₀_ge2 : (2 : ℝ) ≤ T₀ := by
    have h25_2 : (2 : ℝ) ≤ Real.exp (Real.exp 25) := by
      linarith only [Real.add_one_le_exp (Real.exp 25), Real.add_one_le_exp (25 : ℝ)]
    have hU1 : 1 ≤ max T₅ (max U₀ (Real.exp (Real.exp 1600))) :=
      (by linarith : (1 : ℝ) ≤ 2).trans ((h25_2.trans hU₀_ge25).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    have hx_le : max T₅ (max U₀ (Real.exp (Real.exp 1600))) ≤ T₀ := by
      dsimp only [T₀]
      calc max T₅ (max U₀ (Real.exp (Real.exp 1600)))
          = max T₅ (max U₀ (Real.exp (Real.exp 1600))) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ max T₅ (max U₀ (Real.exp (Real.exp 1600))) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
    exact (h25_2.trans (hU₀_ge25.trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hx_le
  refine ⟨C_S0 + C_tl + C_md, by positivity, T₀, hT₀_ge2, fun {T U} hT hTU hUT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith only [hT₀_ge2, hT])
  have hU_base : max U₀ (Real.exp (Real.exp 1600)) ≤ T ^ (3 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hcancel : (max T₅ (max U₀ (Real.exp (Real.exp 1600))) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
        max T₅ (max U₀ (Real.exp (Real.exp 1600))) := by
      rw [← Real.rpow_mul (by positivity)]; norm_num
    rw [hcancel] at h
    exact (le_max_right _ _).trans h
  have hU_U₀ : U₀ ≤ U := ((le_max_left _ _).trans hU_base).trans hTU
  have hU25 : Real.exp (Real.exp 25) ≤ U := hU₀_ge25.trans hU_U₀
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos _) hU25
  have hU_Tkp : T_kp ≤ U := ((le_max_left _ _).trans (le_max_left _ _)).trans hU_U₀
  have hU_Tlv : T_lv ≤ U := ((le_max_right _ _).trans (le_max_left _ _)).trans hU_U₀
  have h2U_T8 : T₈ ≤ 2 * U := by
    have h1 : T₈ ≤ U :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hU_U₀
    linarith [h1, hU_pos]
  have hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U := hT_kp.trans hU_Tkp
  have hT5 : T₅ ≤ T := by
    have h1 : T₅ ≤ T ^ (3 / 4 : ℝ) := (le_max_left _ _).trans (by
      have h := Real.rpow_le_rpow (by positivity) hT (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hc : (max T₅ (max U₀ (Real.exp (Real.exp 1600))) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
          max T₅ (max U₀ (Real.exp (Real.exp 1600))) := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
      rwa [hc] at h)
    exact h1.trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one T))
  have hsqrtU : Real.sqrt T ≤ U := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)).trans
      hTU
  have hllT_big : 1600 ≤ Real.log (Real.log T) := by
    have h1600_U : Real.exp (Real.exp 1600) ≤ U := ((le_max_right _ _).trans hU_base).trans hTU
    have h1600_T : Real.exp (Real.exp 1600) ≤ T := h1600_U.trans hUT
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) (by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1600_T)
  let Y := Real.log (U / (2 * Real.pi))
  have hY_nonneg : 0 ≤ Y := by
    have h2pi_le : 2 * Real.pi ≤ U := by
      have h25 : (25 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
      have hU25' : (25 : ℝ) ≤ U := by
        linarith only [h25, hU25, Real.add_one_le_exp (Real.exp 25)]
      linarith only [hU25', Real.pi_lt_four]
    exact Real.log_nonneg ((one_le_div (by positivity)).mpr h2pi_le)
  have hY_le : Y ≤ Real.log U :=
    Real.log_le_log (div_pos hU_pos (by positivity))
      (div_le_self hU_pos.le (by linarith [Real.pi_gt_d2]))
  let J_U := kirilaJ M U
  let Z_U := zetaZerosIoc (2 * U) \ zetaZerosIoc U
  have hJ2 : 2 ≤ J_U := two_le_kirilaJ hUM
  let S₀ := Z_U.filter fun (ρ : ℂ) ↦ ∃ l ∈ Finset.Icc (1 : ℕ) J_U,
    kirilaAlpha 1 U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y 1 l U ρ.im|
  let S_tail := Z_U.filter fun (ρ : ℂ) ↦ ∀ l ∈ Finset.Icc (1 : ℕ) J_U,
    |kirilaDirichletSum Y l J_U U ρ.im| ≤ kirilaAlpha l U ^ (-(3 / 4 : ℝ))
  let S_mid := fun j : ℕ ↦ @Finset.filter ℂ (fun ρ ↦
    (∀ l ∈ Finset.Icc (1 : ℕ) j,
      |kirilaDirichletSum Y l j U ρ.im| ≤ kirilaAlpha l U ^ (-(3 / 4 : ℝ))) ∧
    (∃ m ∈ Finset.Icc (j + 1) J_U,
      kirilaAlpha (j + 1) U ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y (j + 1) m U ρ.im|))
    (fun _ ↦ Classical.propDecidable _) Z_U
  have hS0_raw := prop6_dyadic_S0_le hk0 hk2 hCLV hC₈ hC₅ hU25 hTU hUT hllT_big
    (hLV_M hU_Tlv hY_nonneg hY_le) (h8 (2 * U) h2U_T8)
    ((h5_M hT5 hsqrtU hUT).trans_eq (by rw [show 2 * (k - 1) = 2 * k - 2 by ring]))
  have hS0 : ∑ ρ ∈ S₀, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
      ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤ C_S0 * U * (Real.log T) ^ (k ^ 2 + 3) := hS0_raw
  have hStail_raw := prop6_dyadic_tail_le hk0 hC₁ hC₂ hCzmv hCtail hM2 (hM_deg M hMMc)
    (hM_one M hMMc) (hM_lenT M hMMc) (hM_lenU M hMMc) hRH hU25 hUM hTU hUT
    (fun hρ ↦ hKP_M hU_Tkp (hJ2.trans' (by decide)) le_rfl hρ)
    (fun hAB hrep ↦ hZMV hU25 hAB hrep)
    (hInt_tail hM2 (hM_deg M hMMc) hY_le hU25 hUM hTU hUT)
  have hStail : ∑ ρ ∈ S_tail, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
      ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤ C_tl * U * (Real.log T) ^ (k ^ 2 + 3) := hStail_raw
  have hSmid_j : ∀ j ∈ Finset.Icc 1 (J_U - 1),
      ∑ ρ ∈ S_mid j, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
          ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
        (C₂ * Real.exp 4 * C_zmv * C_mid) * (1 / 2 : ℝ) ^ (J_U - j) *
          U * (Real.log T) ^ (k ^ 2 + 3) := fun j hj ↦
    prop6_dyadic_mid_j_le hk0 hC₁ hC₂ hCzmv hCmid hM2 (hM_deg M hMMc)
      (hM_one M hMMc) (hM_lenT M hMMc) (hM_lenU M hMMc) (hM_160 M hMMc) (hM_exp M hMMc)
      hRH hU25 hUM hTU hUT (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)
      (fun hρ ↦ hKP_M hU_Tkp (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega) hρ)
      (fun hAB hrep ↦ hZMV hU25 hAB hrep)
      (fun hjm hmJ ↦ hInt_mid hM2 (hM_deg M hMMc) hY_le hU25 hUM hTU hUT
        (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega) hjm hmJ)
  have hsum_half : ∑ j ∈ Finset.Icc 1 (J_U - 1), (1 / 2 : ℝ) ^ (J_U - j) ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Icc 1 (J_U - 1), (1 / 2 : ℝ) ^ (J_U - j) =
        ∑ r ∈ Finset.range (J_U - 1), (1 / 2 : ℝ) ^ (r + 1) :=
      Finset.sum_bij (fun j _ ↦ J_U - 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun r hr ↦ ⟨J_U - 1 - r, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hr; omega,
          by omega⟩, by have := Finset.mem_range.mp hr; omega⟩)
        (fun j hj ↦ by congr 1; have := Finset.mem_Icc.mp hj; omega)
    rw [hbij]
    have hgeom : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - (1 / 2 : ℝ) ^ N :=
      fun N ↦ Nat.rec (by simp) (fun m ih ↦ by
        rw [Finset.sum_range_succ, pow_succ']; linarith) N
    linarith [hgeom (J_U - 1), show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J_U - 1) by positivity]
  have hSmid_sum :
      ∑ j ∈ Finset.Icc 1 (J_U - 1),
        ∑ ρ ∈ S_mid j, (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 *
          ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
      C_md * U * (Real.log T) ^ (k ^ 2 + 3) := calc
    _ ≤ ∑ j ∈ Finset.Icc 1 (J_U - 1), (C₂ * Real.exp 4 * C_zmv * C_mid) *
          (1 / 2 : ℝ) ^ (J_U - j) * U * (Real.log T) ^ (k ^ 2 + 3) :=
        Finset.sum_le_sum hSmid_j
    _ = (C₂ * Real.exp 4 * C_zmv * C_mid) * U * (Real.log T) ^ (k ^ 2 + 3) *
          ∑ j ∈ Finset.Icc 1 (J_U - 1), (1 / 2 : ℝ) ^ (J_U - j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (C₂ * Real.exp 4 * C_zmv * C_mid) * U * (Real.log T) ^ (k ^ 2 + 3) * 2 :=
        mul_le_mul_of_nonneg_left hsum_half
          (mul_nonneg (by positivity) (Real.rpow_nonneg hlogT_pos.le _))
    _ = C_md * U * (Real.log T) ^ (k ^ 2 + 3) := by dsimp only [C_md]; ring
  let f : ℂ → ℝ := fun ρ ↦
    (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2
  have hcover : Z_U ⊆ S₀ ∪ S_tail ∪ (Finset.Icc 1 (J_U - 1)).biUnion S_mid :=
    zetaZerosIoc_dyadic_partition_cover (Y := Y) hJ2
  have h1 : ∑ ρ ∈ Z_U, f ρ ≤
      ∑ ρ ∈ S₀ ∪ S_tail ∪ (Finset.Icc 1 (J_U - 1)).biUnion S_mid, f ρ :=
    Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
  have h2 := sum_union_le_add_nonneg (S₀ ∪ S_tail)
    ((Finset.Icc 1 (J_U - 1)).biUnion S_mid) (f := f) fun _ _ ↦ by positivity
  have h3 := sum_union_le_add_nonneg S₀ S_tail (f := f) fun _ _ ↦ by positivity
  have h4 := sum_biUnion_le_sum_nonneg (Finset.Icc 1 (J_U - 1)) S_mid (f := f)
    fun _ _ _ _ ↦ by positivity
  calc ∑ ρ ∈ Z_U, f ρ
      ≤ (∑ ρ ∈ S₀, f ρ) + (∑ ρ ∈ S_tail, f ρ) + ∑ j ∈ Finset.Icc 1 (J_U - 1), ∑ ρ ∈ S_mid j, f ρ :=
        h1.trans (h2.trans (add_le_add h3 h4))
    _ ≤ C_S0 * U * (Real.log T) ^ (k ^ 2 + 3) + C_tl * U * (Real.log T) ^ (k ^ 2 + 3) +
          C_md * U * (Real.log T) ^ (k ^ 2 + 3) := add_le_add (add_le_add hS0 hStail) hSmid_sum
    _ = (C_S0 + C_tl + C_md) * U * (Real.log T) ^ (k ^ 2 + 3) := by ring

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

/-- Conditional full-range twisted second-moment bound over `0 < Im ρ ≤ T` for `0 < k ≤ 1 / 2`
under `RiemannHypothesis`:
`∑_{0 < Im ρ ≤ T} m_ρ ‖ζ'(ρ)‖^2 ‖N(ρ, k - 1)‖^2 ≤ C * T * (log T)^(k^2 + 3)`. -/
theorem prop_six_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M → ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
        C * T * (Real.log T) ^ (k ^ 2 + 3) := by
  obtain ⟨M_d, hM_d⟩ := prop_six_dyadic_of_rh hRH hk0 hk2
  obtain ⟨M₅, hM₅⟩ := sum_shortPoly_pow_four_le_of_rh hRH hk0
  obtain ⟨C₈, hC₈, T₈, hT₈, h8⟩ := kirila_zetaDerivMomentSum_eighth_le hRH
  refine ⟨max M_d M₅, fun {M} hM ↦ ?_⟩
  obtain ⟨C_d, hC_d, T_d, hT_d, hdyad⟩ := hM_d ((le_max_left _ _).trans hM)
  obtain ⟨C₅, hC₅, T₅, hT₅, h5⟩ := hM₅ ((le_max_right _ _).trans hM)
  let C_low : ℝ := (12 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ) * (72 : ℝ) ^ 9
  let U₀ : ℝ := max (max T₈ 10) (17 : ℝ)
  let T₀ : ℝ := max (max T_d T₅) (U₀ ^ (4 / 3 : ℝ))
  have hT₀_ge2 : (2 : ℝ) ≤ T₀ := hT_d.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_d + C_low, by positivity, T₀, hT₀_ge2, fun T hT ↦ ?_⟩
  have hT_d' : T_d ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_5' : T₅ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hU₀_le : U₀ ≤ T ^ (3 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hT)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rwa [← Real.rpow_mul (by positivity),
      show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hT_pos : 0 < T := by linarith only [hT₀_ge2, hT]
  have hT_17 : (17 : ℝ) ≤ T ^ (3 / 4 : ℝ) := (le_max_right _ _).trans hU₀_le
  have hT_T8 : T₈ ≤ T ^ (3 / 4 : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hU₀_le
  have hT_10 : (10 : ℝ) ≤ T ^ (3 / 4 : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hU₀_le
  have hT_ge17 : (17 : ℝ) ≤ T := hT_17.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one T))
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he17 : Real.exp 1 ≤ 17 := by linarith only [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he17.trans hT_ge17)
  have hlogT_pos : 0 < Real.log T := by linarith
  have hex : ∃ m : ℕ, T / 2 ^ (m + 1) < T ^ (3 / 4 : ℝ) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T / T ^ (3 / 4 : ℝ)) one_lt_two
    exact ⟨m, (div_le_div_of_nonneg_left hT_pos.le (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.le_succ m))).trans_lt <| by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (Real.rpow_pos_of_pos hT_pos _)] at hm; linarith⟩
  classical
  set L : ℕ := Nat.find hex
  have hL_lt : T / 2 ^ (L + 1) < T ^ (3 / 4 : ℝ) := Nat.find_spec hex
  have hL_min : ∀ m < L, T ^ (3 / 4 : ℝ) ≤ T / 2 ^ (m + 1) :=
    fun m hm ↦ not_lt.mp (Nat.find_min hex hm)
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    have hlt : T / 2 < T ^ (3 / 4 : ℝ) := by simpa [hL0] using hL_lt
    have hge : 2 ≤ T ^ (1 / 4 : ℝ) := by
      by_contra hlt2
      have hpow : (T ^ (1 / 4 : ℝ)) ^ 3 < 2 ^ 3 :=
        pow_lt_pow_left₀ (not_le.mp hlt2) (by positivity) (by decide)
      have hT34 : (T ^ (1 / 4 : ℝ)) ^ 3 = T ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
      rw [hT34] at hpow; linarith only [hT_17, hpow]
    have hT_le : T ≤ 2 * T ^ (3 / 4 : ℝ) := by linarith only [hlt]
    have h2T : 2 * T ^ (3 / 4 : ℝ) ≤ T := by
      have hm := mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hT_pos.le (3 / 4 : ℝ))
      rwa [← Real.rpow_add hT_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hm
    linarith only [hlt, h2T]
  let f : ℂ → ℝ := fun ρ ↦
    (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2
  have hdyad_sum : ∑ m ∈ Finset.range L,
      ∑ ρ ∈ zetaZerosIoc (2 * (T / 2 ^ (m + 1))) \ zetaZerosIoc (T / 2 ^ (m + 1)), f ρ ≤
      C_d * T * (Real.log T) ^ (k ^ 2 + 3) := by
    have hterm : ∀ m ∈ Finset.range L,
        ∑ ρ ∈ zetaZerosIoc (2 * (T / 2 ^ (m + 1))) \ zetaZerosIoc (T / 2 ^ (m + 1)), f ρ ≤
          C_d * (T / 2 ^ (m + 1)) * (Real.log T) ^ (k ^ 2 + 3) := fun m hm ↦
      hdyad hT_d' (hL_min m (Finset.mem_range.mp hm))
        (div_le_self hT_pos.le (one_le_pow₀ one_le_two))
    have hgeom : ∑ m ∈ Finset.range L, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
      have hg : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - (1 / 2 : ℝ) ^ N :=
        fun N ↦ Nat.rec (by simp) (fun m ih ↦ by rw [Finset.sum_range_succ, pow_succ']; linarith) N
      linarith [hg L, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L by positivity]
    calc ∑ m ∈ Finset.range L,
          ∑ ρ ∈ zetaZerosIoc (2 * (T / 2 ^ (m + 1))) \ zetaZerosIoc (T / 2 ^ (m + 1)), f ρ
        ≤ ∑ m ∈ Finset.range L, C_d * (T / 2 ^ (m + 1)) * (Real.log T) ^ (k ^ 2 + 3) :=
          Finset.sum_le_sum hterm
      _ = C_d * T * (Real.log T) ^ (k ^ 2 + 3) *
            ∑ m ∈ Finset.range L, (1 / 2 : ℝ) ^ (m + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [one_div, inv_pow]; ring
      _ ≤ C_d * T * (Real.log T) ^ (k ^ 2 + 3) := mul_le_of_le_one_right (by positivity) hgeom
  set X : ℝ := T / 2 ^ L
  have hX_ge : T ^ (3 / 4 : ℝ) ≤ X := by
    have h := hL_min (L - 1) (by omega)
    rwa [show L - 1 + 1 = L by omega] at h
  have hX_le_two : X ≤ 2 * T ^ (3 / 4 : ℝ) := by
    have h2 : X = 2 * (T / 2 ^ (L + 1)) := by dsimp only [X]; rw [pow_succ']; ring
    linarith only [h2, hL_lt]
  have hX_le_T : X ≤ T := div_le_self hT_pos.le (one_le_pow₀ one_le_two)
  have hX_pos : 0 < X := (Real.rpow_pos_of_pos hT_pos _).trans_le hX_ge
  have hX_10 : 10 ≤ X := hT_10.trans hX_ge
  have hX_T8 : T₈ ≤ X := hT_T8.trans hX_ge
  have hlogX_le : Real.log X ≤ Real.log T := Real.log_le_log hX_pos hX_le_T
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hX_10])
  let w : ℂ → ℝ := fun ρ ↦ (zeroMultiplicity ρ : ℝ)
  let d : ℂ → ℝ := fun ρ ↦ ‖deriv riemannZeta ρ‖
  let a : ℂ → ℝ := fun ρ ↦ ‖shortPoly M k T ρ (k - 1)‖
  have hcs1 : ∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 2 * a ρ ^ 2 ≤
      (∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 4) ^ (1 / 2 : ℝ) *
      (∑ ρ ∈ zetaZerosIoc X, w ρ * a ρ ^ 4) ^ (1 / 2 : ℝ) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (zetaZerosIoc X)
      (by rw [Real.holderConjugate_iff]; norm_num : Real.HolderConjugate (2 : ℝ) 2)
      (f := fun ρ ↦ Real.sqrt (w ρ) * d ρ ^ 2)
      (g := fun ρ ↦ Real.sqrt (w ρ) * a ρ ^ 2)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [show (∑ ρ ∈ zetaZerosIoc X, (Real.sqrt (w ρ) * d ρ ^ 2) * (Real.sqrt (w ρ) * a ρ ^ 2)) =
        ∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 2 * a ρ ^ 2 from Finset.sum_congr rfl fun ρ _ ↦ by
        rw [show (Real.sqrt (w ρ) * d ρ ^ 2) * (Real.sqrt (w ρ) * a ρ ^ 2) =
            (Real.sqrt (w ρ) * Real.sqrt (w ρ)) * d ρ ^ 2 * a ρ ^ 2 by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg _)],
      show (∑ ρ ∈ zetaZerosIoc X, (Real.sqrt (w ρ) * d ρ ^ 2) ^ (2 : ℝ)) =
          ∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 4 from
        Finset.sum_congr rfl fun ρ _ ↦ (by
          rw [Real.rpow_two, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]),
      show (∑ ρ ∈ zetaZerosIoc X, (Real.sqrt (w ρ) * a ρ ^ 2) ^ (2 : ℝ)) =
          ∑ ρ ∈ zetaZerosIoc X, w ρ * a ρ ^ 4 from
        Finset.sum_congr rfl fun ρ _ ↦ (by
          rw [Real.rpow_two, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul])] at h
    simpa only [one_div] using h
  have hcs2 : ∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 4 ≤
      (zeroCount X) ^ (1 / 2 : ℝ) * (zetaDerivMomentSum 4 X) ^ (1 / 2 : ℝ) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (zetaZerosIoc X)
      (by rw [Real.holderConjugate_iff]; norm_num : Real.HolderConjugate (2 : ℝ) 2)
      (f := fun ρ ↦ Real.sqrt (w ρ))
      (g := fun ρ ↦ Real.sqrt (w ρ) * d ρ ^ 4)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [show (∑ ρ ∈ zetaZerosIoc X, Real.sqrt (w ρ) * (Real.sqrt (w ρ) * d ρ ^ 4)) =
        ∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 4 from Finset.sum_congr rfl fun ρ _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)],
      show (∑ ρ ∈ zetaZerosIoc X, (Real.sqrt (w ρ)) ^ (2 : ℝ)) = zeroCount X from by
        rw [zeroCount_def]; exact Finset.sum_congr rfl fun ρ _ ↦ by
          rw [Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)],
      show (∑ ρ ∈ zetaZerosIoc X, (Real.sqrt (w ρ) * d ρ ^ 4) ^ (2 : ℝ)) =
          zetaDerivMomentSum 4 X from (by
        rw [zetaDerivMomentSum_def]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        dsimp only [w, d]
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul,
          show (2 : ℝ) * 4 = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])] at h
    simpa only [one_div] using h
  have hzc_bd : zeroCount X ≤ 6 * T ^ (3 / 4 : ℝ) * Real.log T := by
    have h1 := zeroCount_le_three_mul_log hX_10
    have h2 : 3 * X * Real.log X ≤ 3 * (2 * T ^ (3 / 4 : ℝ)) * Real.log T := by gcongr
    linarith only [h1, h2]
  have h8_bd : zetaDerivMomentSum 4 X ≤ 2 * C₈ * T ^ (3 / 4 : ℝ) * (Real.log T) ^ 25 := by
    have h1 := h8 X hX_T8
    have h2 : C₈ * X * (Real.log X) ^ 25 ≤ C₈ * (2 * T ^ (3 / 4 : ℝ)) * (Real.log T) ^ 25 := by
      gcongr
    exact h1.trans (h2.trans_eq (by ring))
  have h5_bd : ∑ ρ ∈ zetaZerosIoc X, w ρ * a ρ ^ 4 ≤ C₅ * T * (Real.log T) ^ 5 := by
    have hsub : ∑ ρ ∈ zetaZerosIoc X, w ρ * a ρ ^ 4 ≤
        ∑ ρ ∈ zetaZerosIoc T, w ρ * a ρ ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg (zetaZerosIoc_mono hX_le_T) fun _ _ _ ↦ by positivity
    have hexp_le5 : (2 * k - 2) ^ 2 + 1 ≤ (5 : ℝ) := by nlinarith [hk0, hk2]
    calc ∑ ρ ∈ zetaZerosIoc X, w ρ * a ρ ^ 4
        ≤ C₅ * T * (Real.log T) ^ ((2 * k - 2) ^ 2 + 1) := hsub.trans (h5 T hT_5')
      _ ≤ C₅ * T * (Real.log T) ^ 5 := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le hlogT_ge1 hexp_le5).trans_eq
            (Real.rpow_natCast _ 5)
  have hzc_q : (zeroCount X) ^ (1 / 4 : ℝ) ≤
      (6 : ℝ) ^ (1 / 4 : ℝ) * T ^ (3 / 16 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by
    calc (zeroCount X) ^ (1 / 4 : ℝ)
        ≤ (6 * T ^ (3 / 4 : ℝ) * Real.log T) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (zeroCount_nonneg X) hzc_bd (by norm_num)
      _ = (6 : ℝ) ^ (1 / 4 : ℝ) * (T ^ (3 / 4 : ℝ)) ^ (1 / 4 : ℝ) *
            (Real.log T) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hlogT_pos.le,
            Real.mul_rpow (by positivity) (by positivity)]
      _ = _ := by rw [← Real.rpow_mul hT_pos.le]; norm_num
  have h8_q : (zetaDerivMomentSum 4 X) ^ (1 / 4 : ℝ) ≤
      (2 * C₈) ^ (1 / 4 : ℝ) * T ^ (3 / 16 : ℝ) * (Real.log T) ^ (25 / 4 : ℝ) := by
    calc (zetaDerivMomentSum 4 X) ^ (1 / 4 : ℝ)
        ≤ (2 * C₈ * T ^ (3 / 4 : ℝ) * (Real.log T) ^ 25) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (zetaDerivMomentSum_nonneg _ _) h8_bd (by norm_num)
      _ = (2 * C₈) ^ (1 / 4 : ℝ) * (T ^ (3 / 4 : ℝ)) ^ (1 / 4 : ℝ) *
            ((Real.log T) ^ 25) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ = _ := by
          rw [← Real.rpow_mul hT_pos.le, ← Real.rpow_natCast (Real.log T) 25,
            ← Real.rpow_mul hlogT_pos.le]; norm_num
  have h5_h : (∑ ρ ∈ zetaZerosIoc X, w ρ * a ρ ^ 4) ^ (1 / 2 : ℝ) ≤
      C₅ ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ (5 / 2 : ℝ) := by
    calc (∑ ρ ∈ zetaZerosIoc X, w ρ * a ρ ^ 4) ^ (1 / 2 : ℝ)
        ≤ (C₅ * T * (Real.log T) ^ 5) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) h5_bd (by norm_num)
      _ = C₅ ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * ((Real.log T) ^ 5) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₅.le hT_pos.le]
      _ = _ := by
          rw [← Real.rpow_natCast (Real.log T) 5, ← Real.rpow_mul hlogT_pos.le]; norm_num
  have hd4_h : (∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 4) ^ (1 / 2 : ℝ) ≤
      (zeroCount X) ^ (1 / 4 : ℝ) * (zetaDerivMomentSum 4 X) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hcs2
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [Real.mul_rpow (Real.rpow_nonneg (zeroCount_nonneg X) _)
        (Real.rpow_nonneg (zetaDerivMomentSum_nonneg _ _) _),
      ← Real.rpow_mul (zeroCount_nonneg X), ← Real.rpow_mul (zetaDerivMomentSum_nonneg _ _),
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1
  have hlog9_T : T ^ (7 / 8 : ℝ) * (Real.log T) ^ (9 : ℝ) ≤
      (72 : ℝ) ^ 9 * T * (Real.log T) ^ (k ^ 2 + 3) := by
    have hlog72 : Real.log T ≤ 72 * T ^ (1 / 72 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos (1 / 72))
      rw [Real.log_rpow hT_pos] at h; linarith
    have hpow9 : (Real.log T) ^ (9 : ℝ) ≤ (72 : ℝ) ^ 9 * T ^ (1 / 8 : ℝ) := by
      have h := pow_le_pow_left₀ hlogT_pos.le hlog72 9
      rw [mul_pow, ← Real.rpow_natCast (T ^ (1 / 72 : ℝ)) 9, ← Real.rpow_mul hT_pos.le,
        ← Real.rpow_natCast (Real.log T) 9] at h
      norm_num at h ⊢; exact h
    calc T ^ (7 / 8 : ℝ) * (Real.log T) ^ (9 : ℝ)
        ≤ T ^ (7 / 8 : ℝ) * ((72 : ℝ) ^ 9 * T ^ (1 / 8 : ℝ)) := by gcongr
      _ = (72 : ℝ) ^ 9 * (T ^ (7 / 8 : ℝ) * T ^ (1 / 8 : ℝ)) := by ring
      _ = (72 : ℝ) ^ 9 * T := by
          rw [← Real.rpow_add hT_pos, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one]
      _ ≤ (72 : ℝ) ^ 9 * T * (Real.log T) ^ (k ^ 2 + 3) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlogT_ge1 (by positivity))
  have hcoeff12 : (6 : ℝ) ^ (1 / 4 : ℝ) * (2 * C₈) ^ (1 / 4 : ℝ) = (12 * C₈) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have hzc_q_nn : 0 ≤ (zeroCount X) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (zeroCount_nonneg X) _
  have h8_q_nn : 0 ≤ (zetaDerivMomentSum 4 X) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (zetaDerivMomentSum_nonneg _ _) _
  have hlow_sum : ∑ ρ ∈ zetaZerosIoc X, f ρ ≤ C_low * T * (Real.log T) ^ (k ^ 2 + 3) := calc
    ∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 2 * a ρ ^ 2
        ≤ (∑ ρ ∈ zetaZerosIoc X, w ρ * d ρ ^ 4) ^ (1 / 2 : ℝ) *
            (∑ ρ ∈ zetaZerosIoc X, w ρ * a ρ ^ 4) ^ (1 / 2 : ℝ) := hcs1
    _ ≤ ((zeroCount X) ^ (1 / 4 : ℝ) * (zetaDerivMomentSum 4 X) ^ (1 / 4 : ℝ)) *
          (C₅ ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ (5 / 2 : ℝ)) :=
        mul_le_mul hd4_h h5_h (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
          (mul_nonneg hzc_q_nn h8_q_nn)
    _ ≤ (((6 : ℝ) ^ (1 / 4 : ℝ) * T ^ (3 / 16 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ)) *
            ((2 * C₈) ^ (1 / 4 : ℝ) * T ^ (3 / 16 : ℝ) * (Real.log T) ^ (25 / 4 : ℝ))) *
          (C₅ ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hzc_q h8_q h8_q_nn (by positivity)) (by positivity)
    _ = ((6 : ℝ) ^ (1 / 4 : ℝ) * (2 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ)) *
          (T ^ (3 / 16 : ℝ) * T ^ (3 / 16 : ℝ) * T ^ (1 / 2 : ℝ)) *
          ((Real.log T) ^ (1 / 4 : ℝ) * (Real.log T) ^ (25 / 4 : ℝ) *
            (Real.log T) ^ (5 / 2 : ℝ)) := by ring
    _ = ((12 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ)) *
          (T ^ (7 / 8 : ℝ) * (Real.log T) ^ (9 : ℝ)) := by
          rw [hcoeff12, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos,
            ← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos]
          norm_num; ring
    _ ≤ ((12 * C₈) ^ (1 / 4 : ℝ) * C₅ ^ (1 / 2 : ℝ)) *
          ((72 : ℝ) ^ 9 * T * (Real.log T) ^ (k ^ 2 + 3)) := by gcongr
    _ = C_low * T * (Real.log T) ^ (k ^ 2 + 3) := by dsimp only [C_low]; ring
  rw [zetaZerosIoc_dyadic_sum_split T L f]
  linarith only [hlow_sum, hdyad_sum]

end Papers.arxiv_2106_03057
