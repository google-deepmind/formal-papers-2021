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

public import Papers.arxiv_2106_03057.Prop6Cross
public import Papers.arxiv_2106_03057.Prop6BadBlocks

import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Joint `(U, T)` Steinhaus Expectation Bounds for Proposition 3.6

This module combines the cross-prime and bad-block bounds from `Prop6Cross` and `Prop6BadBlocks`
to establish the joint `(U, T)` Steinhaus polytorus expectation bounds `integral_prop6_tail_le`
and `integral_prop6_mid_le` needed for Proposition 3.6 (`Prop6.lean`) in Peng Gao's paper
*Sharp lower bounds for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`, Subsection 3.10).

## Main declarations

* `integral_prop6_tail_le`: Steinhaus expectation bound at `j = kirilaJ M U`.
* `integral_prop6_mid_le`: Steinhaus expectation bound for `1 ≤ j < kirilaJ M U` with an arbitrary
  even power `(randKirilaSum Y (j + 1) m U x) ^ (2 * s)`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology
open RiemannZeta.DerivativeMoments SteinhausMultiplicative

private lemma nth_primeCounting_sub_one {p : ℕ} (hp : p.Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting p - 1) = p := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
    ite_eq_left_iff.mpr (fun h ↦ absurd hp h), Nat.add_sub_cancel, Nat.nth_count hp]

private lemma primeBlock_partition_inter (A_S P_all B : Finset ℕ) (hB : B ⊆ P_all) :
    B = (B ∩ A_S) ∪ (B ∩ (P_all \ A_S)) ∧ Disjoint (B ∩ A_S) (B ∩ (P_all \ A_S)) :=
  ⟨by ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun hp ↦ if hpA : p ∈ A_S then Or.inl ⟨hp, hpA⟩ else Or.inr ⟨hp, hB hp, hpA⟩,
        fun h ↦ h.elim And.left And.left⟩,
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2⟩

private lemma pow5_ge_add_one (m : ℕ) : m + 1 ≤ 5 ^ m :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ']; omega) m

private lemma sum_union_le_add {α : Type*} [DecidableEq α] (A B : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have hdisj : Disjoint A (B \ A) :=
    Finset.disjoint_left.mpr fun _ hA hBA ↦ (Finset.mem_sdiff.mp hBA).2 hA
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union hdisj]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    fun x hx _ ↦ hf x hx)

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (S : Finset ι)
    (F : ι → Finset α) {f : α → ℝ} (hf : ∀ i ∈ S, ∀ x ∈ F i, 0 ≤ f x) :
    ∑ x ∈ S.biUnion F, f x ≤ ∑ i ∈ S, ∑ x ∈ F i, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine (sum_union_le_add (F i) (S.biUnion F) fun x hx ↦ ?_).trans
      (add_le_add le_rfl (ih fun j hj x hx ↦ hf j (Finset.mem_insert_of_mem hj) x hx))
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hf j (Finset.mem_insert_of_mem hj) x hxj

private lemma integral_prop6_pair_le {k CM : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) {M j m s : ℕ}
    (hM : 2 ≤ M) {T U Y : ℝ} (hY : Y ≤ Real.log U) (hU25 : Real.exp (Real.exp 25) ≤ U)
    (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U)
    (hTU : T ^ (3 / 4 : ℝ) ≤ U) (hUT : U ≤ T)
    (hj1 : 1 ≤ j) (hjJ : j ≤ kirilaJ M U) (hm_lt : j < kirilaJ M U → j + 1 ≤ m ∧ m ≤ kirilaJ M U)
    (hCM : ∀ {X : ℝ}, Real.exp (Real.exp 10) ≤ X →
      ∑ p ∈ primeBlock 1 X, (1 / (p : ℝ)) ≤ Real.log (Real.log X) + CM)
    {S_U S_T : Finset ℕ} (hSU_sub : S_U ⊆ Finset.Icc 1 j)
    (hST_sub : S_T ⊆ Finset.Icc 1 (kirilaJ M T)) :
    let J_U := kirilaJ M U; let J_T := kirilaJ M T
    let C_C := Real.exp (4 + 3 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16))
    let wU : ℕ → ℝ := fun l ↦ Real.exp (4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ))) *
      (if l = 1 then
        2 * Real.exp (-3 * (Real.sqrt (Real.log (Real.log U))) ^ 3 +
          103 * (Real.log (Real.log U) + CM))
      else 2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4))
    let wT : ℕ → ℝ := fun l' ↦ Real.exp (4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ))) *
      (if l' = 1 then
        2 * Real.exp (-3 * k * (Real.sqrt (Real.log (Real.log T))) ^ 3 +
          100 * (Real.log (Real.log T) + CM))
      else 2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4))
    let F_pair : (ℕ → Circle) → ℝ := fun x ↦
      (if j < J_U then (randKirilaSum Y (j + 1) m U x) ^ (2 * s) else 1) *
      (∏ l ∈ Finset.Icc 1 j \ S_U, Real.exp (2 * randKirilaSum Y l j U x)) *
      (∏ l' ∈ Finset.Icc 1 J_T \ S_T, Real.exp (2 * (k - 1) * (randPrimePoly l' T x).re)) *
      (∏ l ∈ S_U, Real.exp (-3 * ((randBlockDegG l U : ℝ) / Real.exp 2)) *
        Real.exp (5 * |randKirilaSum Y l j U x|)) *
      (∏ l' ∈ S_T, Real.exp (-3 * ((blockDeg k l' T : ℝ) / Real.exp 2)) *
        Real.exp (5 * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l' T x‖))
    (∫ x : ℕ → Circle, F_pair x ∂μH) ≤
      (Real.exp 61 * (∏ l ∈ S_U, wU l) * (∏ l' ∈ S_T, wT l')) *
        (if j < J_U then (40 * (s : ℝ)) ^ s else 1) *
        (C_C * (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
          (Real.log T) ^ (k ^ 2)) := by
  intro J_U J_T C_C wU wT F_pair
  have hT25 : Real.exp (Real.exp 25) ≤ T := hU25.trans hUT
  have hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := hUM.trans hUT
  obtain ⟨hU10, hU1, _, _⟩ := T_bounds_25 hU25
  obtain ⟨hT10, hT1, _, _⟩ := T_bounds_25 hT25
  let P_all : Finset ℕ := (Finset.Icc 1 J_U).biUnion (primeBlock · U) ∪
    (Finset.Icc 1 J_T).biUnion (primeBlock · T)
  let A_S : Finset ℕ := (if j < J_U then primeBlock (j + 1) U else ∅) ∪
    S_U.biUnion (primeBlock · U) ∪ S_T.biUnion (primeBlock · T)
  let C_S : Finset ℕ := P_all \ A_S
  have hA_U : ∀ l ∈ S_U, primeBlock l U ⊆ A_S := fun l hl p hp ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hl, hp⟩))
  have hA_T : ∀ l' ∈ S_T, primeBlock l' T ⊆ A_S := fun l' hl' p hp ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l', hl', hp⟩)
  have hA_prime : ∀ p ∈ A_S, p.Prime := fun p hp ↦ by
    obtain h12 | h3 := Finset.mem_union.mp hp
    · obtain h1 | h2 := Finset.mem_union.mp h12
      · split_ifs at h1 with hj_lt
        · exact prime_of_mem_primeBlock h1
        · simp at h1
      · obtain ⟨_, _, hpU⟩ := Finset.mem_biUnion.mp h2; exact prime_of_mem_primeBlock hpU
    · obtain ⟨_, _, hpT⟩ := Finset.mem_biUnion.mp h3; exact prime_of_mem_primeBlock hpT
  have hC_prime : ∀ p ∈ C_S, p.Prime := fun p hp ↦ by
    obtain h1 | h2 := Finset.mem_union.mp (Finset.mem_sdiff.mp hp).1
    · obtain ⟨_, _, hpU⟩ := Finset.mem_biUnion.mp h1; exact prime_of_mem_primeBlock hpU
    · obtain ⟨_, _, hpT⟩ := Finset.mem_biUnion.mp h2; exact prime_of_mem_primeBlock hpT
  let G_mid : (ℕ → Circle) → ℝ := fun x ↦
    if j < J_U then (randKirilaSum Y (j + 1) m U x) ^ (2 * s) else 1
  let Bad_U : ℕ → (ℕ → Circle) → ℝ := fun l x ↦
    Real.exp (-3 * ((randBlockDegG l U : ℝ) / Real.exp 2)) *
      Real.exp (5 * |randKirilaSum Y l j U x|)
  let Bad_T : ℕ → (ℕ → Circle) → ℝ := fun l' x ↦
    Real.exp (-3 * ((blockDeg k l' T : ℝ) / Real.exp 2)) *
      Real.exp (5 * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l' T x‖)
  let E_cross : (ℕ → Circle) → ℝ := crossProdExpr k M j T U Y S_U S_T A_S
  let F_C : (ℕ → Circle) → ℝ := crossProdExpr k M j T U Y S_U S_T C_S
  let F_A : (ℕ → Circle) → ℝ := fun x ↦ G_mid x * E_cross x *
    (∏ l ∈ S_U, Bad_U l x) * (∏ l' ∈ S_T, Bad_T l' x)
  have hsplit_AC : ∀ x : ℕ → Circle, F_pair x = F_A x * F_C x := fun x ↦ by
    have hGU : (∏ l ∈ Finset.Icc 1 j \ S_U, Real.exp (2 * randKirilaSum Y l j U x)) =
        (∏ l ∈ Finset.Icc 1 j \ S_U, ∏ p ∈ primeBlock l U ∩ A_S,
          Real.exp ((2 * kirilaWeight Y j U p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
            (if l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
             then (2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
             else 0))) *
        (∏ l ∈ Finset.Icc 1 j \ S_U, ∏ p ∈ primeBlock l U ∩ C_S,
          Real.exp ((2 * kirilaWeight Y j U p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
            (if l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
             then (2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
             else 0))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hlI := (Finset.mem_sdiff.mp hl).1
      have hl1 := (Finset.mem_Icc.mp hlI).1
      have hlJ := (Finset.mem_Icc.mp hlI).2.trans hjJ
      have hsub : primeBlock l U ⊆ P_all := fun p hp ↦
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlJ⟩, hp⟩)
      obtain ⟨hpart, hdisj⟩ := primeBlock_partition_inter A_S P_all (primeBlock l U) hsub
      have hGood_eq : Real.exp (2 * randKirilaSum Y l j U x) = ∏ p ∈ primeBlock l U,
          Real.exp ((2 * kirilaWeight Y j U p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
            (if l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
             then (2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
             else 0)) := by
        rw [← Real.exp_sum]; congr 1
        rcases eq_or_lt_of_le hl1 with rfl | hl2
        · rw [randKirilaSum_one_eq_sum_primeBlock Y j hU1 x, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [true_and]; split_ifs <;> ring
        · rw [randKirilaSum_eq_sum_primeBlock hY hl2 hU25 x, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            have hne : l ≠ 1 := by omega
            simp only [hne, false_and, ↓reduceIte, add_zero]; ring
      conv_lhs => rw [hGood_eq, hpart, Finset.prod_union hdisj]
    have hGT : (∏ l' ∈ Finset.Icc 1 J_T \ S_T, Real.exp (2 * (k - 1) * (randPrimePoly l' T x).re)) =
        (∏ l' ∈ Finset.Icc 1 J_T \ S_T, ∏ p ∈ primeBlock l' T ∩ A_S,
          Real.exp ((2 * (k - 1) / Real.sqrt p) * (steinhausChar p x : ℂ).re)) *
        (∏ l' ∈ Finset.Icc 1 J_T \ S_T, ∏ p ∈ primeBlock l' T ∩ C_S,
          Real.exp ((2 * (k - 1) / Real.sqrt p) * (steinhausChar p x : ℂ).re)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l' hl' ↦ ?_
      have hlI := (Finset.mem_sdiff.mp hl').1
      have hsub : primeBlock l' T ⊆ P_all := fun p hp ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l', hlI, hp⟩)
      obtain ⟨hpart, hdisj⟩ := primeBlock_partition_inter A_S P_all (primeBlock l' T) hsub
      have hGood_eq : Real.exp (2 * (k - 1) * (randPrimePoly l' T x).re) = ∏ p ∈ primeBlock l' T,
          Real.exp ((2 * (k - 1) / Real.sqrt p) * (steinhausChar p x : ℂ).re) := by
        rw [randPrimePoly_def, Complex.re_sum, Finset.mul_sum, ← Real.exp_sum]
        exact congrArg Real.exp (Finset.sum_congr rfl fun p _ ↦ by
          rw [Complex.re_ofReal_mul]; ring)
      conv_lhs => rw [hGood_eq, hpart, Finset.prod_union hdisj]
    dsimp only [F_pair, F_A, E_cross, F_C]
    rw [hGU, hGT, crossProdExpr_def, crossProdExpr_def]; ring
  have hcont_G : Continuous G_mid := by
    dsimp only [G_mid]; split_ifs
    · exact (continuous_randKirilaSum Y (j + 1) m U).pow (2 * s)
    · exact continuous_const
  have hcont_BadU : ∀ l, Continuous (Bad_U l) := fun l ↦
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_randKirilaSum Y l j U).abs))
  have hcont_BadT : ∀ l', Continuous (Bad_T l') := fun l' ↦
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul (continuous_randPrimePoly l' T)).norm))
  have hcont_E : Continuous E_cross := continuous_crossProdExpr k M j T U Y S_U S_T A_S
  have hcont_C : Continuous F_C := continuous_crossProdExpr k M j T U Y S_U S_T C_S
  have hcont_FA : Continuous F_A :=
    ((hcont_G.mul hcont_E).mul (continuous_finsetProd _ fun _ _ ↦ hcont_BadU _)).mul
      (continuous_finsetProd _ fun _ _ ↦ hcont_BadT _)
  have hprime_eq_on : ∀ P : Finset ℕ, ∀ x y : ℕ → Circle,
      (∀ p ∈ P, x (Nat.primeCounting p - 1) = y (Nat.primeCounting p - 1)) →
      (∀ p ∈ P, p.Prime) → ∀ p ∈ P, (steinhausChar p x : ℂ) = (steinhausChar p y : ℂ) :=
    fun _ x y hxy hPp p hp ↦ by
      rw [steinhausChar_prime_eq_apply (hPp p hp) x,
        steinhausChar_prime_eq_apply (hPp p hp) y, hxy p hp]
  have hdep_FA : ∀ x y : ℕ → Circle,
      (∀ i ∈ A_S.image (fun p ↦ Nat.primeCounting p - 1), x i = y i) → F_A x = F_A y :=
    fun x y hxy ↦ by
      have hp_on : ∀ p ∈ A_S, x (Nat.primeCounting p - 1) = y (Nat.primeCounting p - 1) :=
        fun p hp ↦ hxy _ (Finset.mem_image_of_mem _ hp)
      dsimp only [F_A]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
      · dsimp only [G_mid]; split_ifs with hj_lt
        · rw [randKirilaSum_eq_of_eqOn hY (by omega) hU25 fun p hp ↦
            hp_on p (Finset.mem_union_left _ (Finset.mem_union_left _
              (by simp [hj_lt, hp])))]
        · rfl
      · dsimp only [E_cross]; rw [crossProdExpr_def, crossProdExpr_def]; congr 1
        · refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun p hp ↦ ?_
          have hpA := (Finset.mem_inter.mp hp).2
          rw [hprime_eq_on A_S x y hp_on hA_prime p hpA]
        · refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun p hp ↦ ?_
          have hpA := (Finset.mem_inter.mp hp).2
          rw [hprime_eq_on A_S x y hp_on hA_prime p hpA]
      · refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hl1 := (Finset.mem_Icc.mp (hSU_sub hl)).1
        dsimp only [Bad_U]
        rw [randKirilaSum_eq_of_eqOn hY hl1 hU25 fun p hp ↦ hp_on p (hA_U l hl hp)]
      · refine Finset.prod_congr rfl fun l' hl' ↦ ?_
        dsimp only [Bad_T]
        rw [randPrimePoly_eq_of_eqOn fun p hp ↦ hp_on p (hA_T l' hl' hp)]
  have hdep_FC : ∀ x y : ℕ → Circle,
      (∀ i ∈ C_S.image (fun p ↦ Nat.primeCounting p - 1), x i = y i) → F_C x = F_C y :=
    fun x y hxy ↦ by
      have hp_on : ∀ p ∈ C_S, x (Nat.primeCounting p - 1) = y (Nat.primeCounting p - 1) :=
        fun p hp ↦ hxy _ (Finset.mem_image_of_mem _ hp)
      dsimp only [F_C]; rw [crossProdExpr_def, crossProdExpr_def]; congr 1
      · refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun p hp ↦ ?_
        have hpC := (Finset.mem_inter.mp hp).2
        rw [hprime_eq_on C_S x y hp_on hC_prime p hpC]
      · refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun p hp ↦ ?_
        have hpC := (Finset.mem_inter.mp hp).2
        rw [hprime_eq_on C_S x y hp_on hC_prime p hpC]
  have hdisj_idx : Disjoint (A_S.image (fun p ↦ Nat.primeCounting p - 1))
      (C_S.image (fun p ↦ Nat.primeCounting p - 1)) := by
    rw [Finset.disjoint_left]; intro idx hiA hiC
    obtain ⟨pA, hpA, hAeq⟩ := Finset.mem_image.mp hiA
    obtain ⟨pC, hpC, hCeq⟩ := Finset.mem_image.mp hiC
    have hp_eq : pA = pC := by
      rw [← nth_primeCounting_sub_one (hA_prime pA hpA),
        ← nth_primeCounting_sub_one (hC_prime pC hpC), hAeq, hCeq]
    exact (Finset.mem_sdiff.mp hpC).2 (hp_eq ▸ hpA)
  have hfac_AC : (∫ x, F_pair x ∂μH) = (∫ x, F_A x ∂μH) * (∫ x, F_C x ∂μH) := by
    rw [show F_pair = fun x ↦ ∏ b : Bool, (if b then F_A else F_C) x from
      funext fun x ↦ by simpa [Fintype.prod_bool, mul_comm] using hsplit_AC x]
    have := integral_finset_prod_disjoint_coords_haarProb (Finset.univ : Finset Bool)
      (fun b ↦ if b then A_S.image (fun p ↦ Nat.primeCounting p - 1) else
        C_S.image (fun p ↦ Nat.primeCounting p - 1))
      (by intro b₁ _ b₂ _ hne
          cases b₁ <;> cases b₂
          · exact absurd rfl hne
          · exact hdisj_idx.symm
          · exact hdisj_idx
          · exact absurd rfl hne)
      (fun b ↦ if b then F_A else F_C)
      (fun b _ ↦ by cases b <;> simpa using ‹_›)
      (fun b _ x y h ↦ by cases b <;> [exact hdep_FC x y h; exact hdep_FA x y h])
    simpa [Fintype.prod_bool] using this
  have hFC_bd := integral_good_C_S_le (Y := Y) hk0 hk2 hM hU25 hUM hTU hUT hj1 hjJ
    S_U S_T A_S hA_U hA_T
  have hG_bd : (∫ x, (G_mid x) ^ 4 ∂μH) ≤
      (if j < J_U then (40 * (s : ℝ)) ^ s else 1) ^ 4 := by
    dsimp only [G_mid]; split_ifs with hj_lt
    · have hm := hm_lt hj_lt
      have h1 := integral_randKirilaSum_pow_le hY (by omega : 2 ≤ j + 1) hm.1 hU25 (4 * s)
      have hfac : ((4 * s).factorial : ℝ) ≤ (4 * (s : ℝ)) ^ (4 * s) := by
        exact_mod_cast Nat.factorial_le_pow (4 * s)
      simp_rw [show (fun x ↦ (randKirilaSum Y (j + 1) m U x ^ (2 * s)) ^ 4) =
          fun x ↦ randKirilaSum Y (j + 1) m U x ^ (2 * (4 * s)) from funext fun _ ↦ by
        rw [← pow_mul]; congr 1; ring]
      calc (∫ x, randKirilaSum Y (j + 1) m U x ^ (2 * (4 * s)) ∂μH)
          ≤ ((4 * s).factorial : ℝ) * 10 ^ (4 * s) := h1
        _ ≤ (4 * (s : ℝ)) ^ (4 * s) * 10 ^ (4 * s) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = ((40 * (s : ℝ)) ^ s) ^ 4 := by
            rw [← mul_pow, show 4 * (s : ℝ) * 10 = 40 * (s : ℝ) by ring, mul_comm 4 s, pow_mul]
    · simp only [one_pow, integral_const, probReal_univ, one_smul, le_refl]
  have hE_bd := integral_E_cross_four_le (M := M) (Y := Y) hk0 hk2 hU25 hUT hj1 S_U S_T A_S hA_prime
  have hBadU_bd : (∫ x, (∏ l ∈ S_U, Bad_U l x) ^ 4 ∂μH) ≤
      (∏ l ∈ S_U, if l = 1 then
        2 * Real.exp (-3 * (Real.sqrt (Real.log (Real.log U))) ^ 3 +
          103 * (Real.log (Real.log U) + CM))
      else
        2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4)) ^ 4 := by
    have hdisjSU : (S_U : Set ℕ).PairwiseDisjoint (fun l ↦ primeBlock l U) :=
      fun l₁ hl₁ l₂ hl₂ hne ↦ by
        have h1 := (Finset.mem_Icc.mp (hSU_sub hl₁)).1
        have h2 := (Finset.mem_Icc.mp (hSU_sub hl₂)).1
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact primeBlock_disjoint h1 hlt hU1
        · exact (primeBlock_disjoint h2 hlt hU1).symm
    have hcoordSU : (S_U : Set ℕ).PairwiseDisjoint
        (fun l ↦ (primeBlock l U).image (fun p ↦ Nat.primeCounting p - 1)) :=
      fun l₁ hl₁ l₂ hl₂ hne ↦ by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro _ hi1 hi2
        obtain ⟨p₁, hp₁, h1⟩ := Finset.mem_image.mp hi1
        obtain ⟨p₂, hp₂, h2⟩ := Finset.mem_image.mp hi2
        have heq : p₁ = p₂ := by
          rw [← nth_primeCounting_sub_one (prime_of_mem_primeBlock hp₁),
            ← nth_primeCounting_sub_one (prime_of_mem_primeBlock hp₂), h1, h2]
        exact Finset.disjoint_left.mp (hdisjSU hl₁ hl₂ hne) hp₁ (heq ▸ hp₂)
    conv_lhs => arg 2; ext x; rw [← Finset.prod_pow]
    conv_rhs => rw [← Finset.prod_pow]
    rw [integral_finset_prod_disjoint_coords_haarProb S_U
      (fun l ↦ (primeBlock l U).image (fun p ↦ Nat.primeCounting p - 1)) hcoordSU
      (fun l x ↦ (Bad_U l x) ^ 4) (fun l _ ↦ (hcont_BadU l).pow 4)
      (fun l hl x y h ↦ by
        have hl1 := (Finset.mem_Icc.mp (hSU_sub hl)).1
        dsimp only [Bad_U]
        rw [randKirilaSum_eq_of_eqOn hY hl1 hU25 fun p hp ↦
          h _ (Finset.mem_image_of_mem _ hp)])]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      fun l hl ↦ ?_
    have hlI := Finset.mem_Icc.mp (hSU_sub hl)
    dsimp only [Bad_U]
    exact (bad_U_four_integral_le hY hU25 (hCM hU10) hlI.1 hlI.2).trans_eq
      (by split_ifs <;> rfl)
  have hBadT_bd : (∫ x, (∏ l' ∈ S_T, Bad_T l' x) ^ 4 ∂μH) ≤
      (∏ l' ∈ S_T, if l' = 1 then
        2 * Real.exp (-3 * k * (Real.sqrt (Real.log (Real.log T))) ^ 3 +
          100 * (Real.log (Real.log T) + CM))
      else
        2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4)) ^ 4 := by
    have hdisjST : (S_T : Set ℕ).PairwiseDisjoint (fun l' ↦ primeBlock l' T) :=
      fun l₁ hl₁ l₂ hl₂ hne ↦ by
        have h1 := (Finset.mem_Icc.mp (hST_sub hl₁)).1
        have h2 := (Finset.mem_Icc.mp (hST_sub hl₂)).1
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact primeBlock_disjoint h1 hlt hT1
        · exact (primeBlock_disjoint h2 hlt hT1).symm
    have hcoordST : (S_T : Set ℕ).PairwiseDisjoint
        (fun l' ↦ (primeBlock l' T).image (fun p ↦ Nat.primeCounting p - 1)) :=
      fun l₁ hl₁ l₂ hl₂ hne ↦ by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro _ hi1 hi2
        obtain ⟨p₁, hp₁, h1⟩ := Finset.mem_image.mp hi1
        obtain ⟨p₂, hp₂, h2⟩ := Finset.mem_image.mp hi2
        have heq : p₁ = p₂ := by
          rw [← nth_primeCounting_sub_one (prime_of_mem_primeBlock hp₁),
            ← nth_primeCounting_sub_one (prime_of_mem_primeBlock hp₂), h1, h2]
        exact Finset.disjoint_left.mp (hdisjST hl₁ hl₂ hne) hp₁ (heq ▸ hp₂)
    conv_lhs => arg 2; ext x; rw [← Finset.prod_pow]
    conv_rhs => rw [← Finset.prod_pow]
    rw [integral_finset_prod_disjoint_coords_haarProb S_T
      (fun l' ↦ (primeBlock l' T).image (fun p ↦ Nat.primeCounting p - 1)) hcoordST
      (fun l' x ↦ (Bad_T l' x) ^ 4) (fun l' _ ↦ (hcont_BadT l').pow 4)
      (fun l' _ x y h ↦ by
        dsimp only [Bad_T]; rw [randPrimePoly_eq_of_eqOn fun p hp ↦
          h _ (Finset.mem_image_of_mem _ hp)])]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      fun l' hl' ↦ ?_
    have hlI := Finset.mem_Icc.mp (hST_sub hl')
    dsimp only [Bad_T]
    exact (bad_T_four_integral_le hk0 hk2 hT25 (hCM hT10) hlI.1).trans_eq
      (by split_ifs <;> rfl)
  have hFA_cs := integral_four_mul_le hcont_G hcont_E
    (continuous_finsetProd _ fun l _ ↦ hcont_BadU l)
    (continuous_finsetProd _ fun l' _ ↦ hcont_BadT l')
    (fun _ ↦ by
      dsimp only [G_mid]; split_ifs
      · exact Even.pow_nonneg (even_two_mul s) _
      · exact zero_le_one)
    (fun x ↦ by dsimp only [E_cross]; rw [crossProdExpr_def]; positivity)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (by split_ifs <;> positivity)
    (by positivity)
    (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    hG_bd hE_bd hBadU_bd hBadT_bd
  have hsum_A : ∑ p ∈ A_S, (1 / (p : ℝ)) ≤
      10 + (∑ l ∈ S_U, ∑ p ∈ primeBlock l U, (1 / (p : ℝ))) +
        (∑ l' ∈ S_T, ∑ p ∈ primeBlock l' T, (1 / (p : ℝ))) := by
    have h1 : ∑ p ∈ A_S, (1 / (p : ℝ)) ≤
        (∑ p ∈ (if j < J_U then primeBlock (j + 1) U else ∅), (1 / (p : ℝ))) +
        (∑ p ∈ S_U.biUnion (primeBlock · U), (1 / (p : ℝ))) +
        (∑ p ∈ S_T.biUnion (primeBlock · T), (1 / (p : ℝ))) :=
      (sum_union_le_add _ _ fun _ _ ↦ by positivity).trans
        (add_le_add (sum_union_le_add _ _ fun _ _ ↦ by positivity) le_rfl)
    have hmid_10 : ∑ p ∈ (if j < J_U then primeBlock (j + 1) U else ∅), (1 / (p : ℝ)) ≤ 10 := by
      split_ifs with hj_lt
      · exact sum_primeBlock_one_div_le_ten (by omega) hU10
      · simp
    have hU_bi : ∑ p ∈ S_U.biUnion (primeBlock · U), (1 / (p : ℝ)) ≤
        ∑ l ∈ S_U, ∑ p ∈ primeBlock l U, (1 / (p : ℝ)) :=
      sum_biUnion_le_sum S_U (primeBlock · U) fun _ _ _ _ ↦ by positivity
    have hT_bi : ∑ p ∈ S_T.biUnion (primeBlock · T), (1 / (p : ℝ)) ≤
        ∑ l' ∈ S_T, ∑ p ∈ primeBlock l' T, (1 / (p : ℝ)) :=
      sum_biUnion_le_sum S_T (primeBlock · T) fun _ _ _ _ ↦ by positivity
    linarith only [h1, hmid_10, hU_bi, hT_bi]
  have hE_abs : Real.exp 21 * Real.exp (4 * ∑ p ∈ A_S, (1 / (p : ℝ))) ≤
      Real.exp 61 * (∏ l ∈ S_U, Real.exp (4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ)))) *
        (∏ l' ∈ S_T, Real.exp (4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ)))) := by
    calc Real.exp 21 * Real.exp (4 * ∑ p ∈ A_S, (1 / (p : ℝ)))
        ≤ Real.exp 21 * Real.exp (4 * (10 + (∑ l ∈ S_U, ∑ p ∈ primeBlock l U, (1 / (p : ℝ))) +
            (∑ l' ∈ S_T, ∑ p ∈ primeBlock l' T, (1 / (p : ℝ))))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsum_A]))
            (Real.exp_nonneg _)
      _ = (Real.exp 21 * Real.exp 40) *
            Real.exp (∑ l ∈ S_U, 4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ))) *
            Real.exp (∑ l' ∈ S_T, 4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          conv_lhs => rw [← Real.exp_add]
          conv_rhs => rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ = Real.exp 61 * (∏ l ∈ S_U, Real.exp (4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ)))) *
            (∏ l' ∈ S_T, Real.exp (4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ)))) := by
          rw [Real.exp_sum, Real.exp_sum, ← Real.exp_add]; norm_num
  have hFA_bd : (∫ x, F_A x ∂μH) ≤
      (if j < J_U then (40 * (s : ℝ)) ^ s else 1) *
        (Real.exp 61 * (∏ l ∈ S_U, wU l) * (∏ l' ∈ S_T, wT l')) := by
    have hFA_eq : F_A = fun x ↦ G_mid x * E_cross x *
        (∏ l ∈ S_U, Bad_U l x) * (∏ l' ∈ S_T, Bad_T l' x) := rfl
    rw [hFA_eq]
    refine hFA_cs.trans ?_
    rw [show (∏ l ∈ S_U, wU l) =
        (∏ l ∈ S_U, Real.exp (4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ)))) *
          (∏ l ∈ S_U, if l = 1 then
            2 * Real.exp (-3 * (Real.sqrt (Real.log (Real.log U))) ^ 3 +
              103 * (Real.log (Real.log U) + CM))
          else
            2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4)) from
        Finset.prod_mul_distrib,
      show (∏ l' ∈ S_T, wT l') =
        (∏ l' ∈ S_T, Real.exp (4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ)))) *
          (∏ l' ∈ S_T, if l' = 1 then
            2 * Real.exp (-3 * k * (Real.sqrt (Real.log (Real.log T))) ^ 3 +
              100 * (Real.log (Real.log T) + CM))
          else
            2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4)) from
        Finset.prod_mul_distrib]
    calc _ = (if j < J_U then (40 * (s : ℝ)) ^ s else 1) *
          ((Real.exp 21 * Real.exp (4 * ∑ p ∈ A_S, (1 / (p : ℝ)))) *
          ((∏ l ∈ S_U, _) * (∏ l' ∈ S_T, _))) := by ring
      _ ≤ (if j < J_U then (40 * (s : ℝ)) ^ s else 1) *
          ((Real.exp 61 * (∏ l ∈ S_U, Real.exp (4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ)))) *
            (∏ l' ∈ S_T, Real.exp (4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ))))) *
          ((∏ l ∈ S_U, _) * (∏ l' ∈ S_T, _))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE_abs
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)
              (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)))
            (by split_ifs <;> positivity)
      _ = _ := by ring
  rw [hfac_AC]
  calc (∫ x, F_A x ∂μH) * (∫ x, F_C x ∂μH)
      ≤ ((if j < J_U then (40 * (s : ℝ)) ^ s else 1) *
          (Real.exp 61 * (∏ l ∈ S_U, wU l) * (∏ l' ∈ S_T, wT l'))) *
          (C_C * (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
            (Real.log T) ^ (k ^ 2)) :=
        mul_le_mul hFA_bd hFC_bd
          (integral_nonneg fun x ↦ by dsimp only [F_C]; rw [crossProdExpr_def]; positivity)
          (mul_nonneg (by split_ifs <;> positivity)
            (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ by dsimp only [wU]; split_ifs <;> positivity))
              (Finset.prod_nonneg fun _ _ ↦ by dsimp only [wT]; split_ifs <;> positivity)))
    _ = _ := by ring

private lemma integral_prop6_core_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ C > 0, ∀ {M : ℕ}, 2 ≤ M →
      1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) →
      ∀ {T U Y : ℝ}, Y ≤ Real.log U → Real.exp (Real.exp 25) ≤ U →
        Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U →
        T ^ (3 / 4 : ℝ) ≤ U → U ≤ T →
        ∀ {j m s : ℕ}, 1 ≤ j → j ≤ kirilaJ M U →
          (j < kirilaJ M U → j + 1 ≤ m ∧ m ≤ kirilaJ M U) →
        (∫ x : ℕ → Circle,
          (if j < kirilaJ M U then (randKirilaSum Y (j + 1) m U x) ^ (2 * s) else 1) *
          (∏ l ∈ Finset.Icc 1 j,
            ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)‖ ^ 2) *
          (∏ l' ∈ Finset.Icc 1 (kirilaJ M T), ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
          ∂TauCeti.haarProb (ℕ → Circle)) ≤
          C * (if j = kirilaJ M U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
            (if j < kirilaJ M U then (40 * (s : ℝ)) ^ s else 1) * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨CM, hCM_pos, hCM⟩ := sum_primeBlock_one_one_div_le
  let C_U1 : ℝ := 2 * Real.exp (107 * CM + 107 ^ 3 / 9)
  let C_T1 : ℝ := 2 * Real.exp (104 * CM + 104 ^ 3 / (9 * k ^ 2))
  let C_prod : ℝ := ((1 + C_U1) * (1 + 2 * Real.exp 1040) ^ 7 * Real.exp 2) *
    ((1 + C_T1) * (1 + 2 * Real.exp 1040) ^ 7 * Real.exp 2)
  let C_C : ℝ := Real.exp (4 + 3 + 10 + 2 + k ^ 2 * (|EulerProduct.meisselMertensConstant| + 16))
  let C_tot : ℝ := Real.exp 7 * (Real.exp 61 * C_prod) * C_C
  refine ⟨C_tot, by positivity, fun {M} hM hM_deg {T U Y} hY hU25 hUM hTU hUT
      {j m s} hj1 hjJ hm_lt ↦ ?_⟩
  have hT25 : Real.exp (Real.exp 25) ≤ T := hU25.trans hUT
  have hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := hUM.trans hUT
  obtain ⟨hU10, hU1, _, hllU⟩ := T_bounds_25 hU25
  obtain ⟨hT10, hT1, _, hllT⟩ := T_bounds_25 hT25
  set J_U := kirilaJ M U; set J_T := kirilaJ M T
  have hJ_T_ge1 : 1 ≤ J_T := (two_le_kirilaJ hTM).trans' (by decide)
  let α_U : ℕ → ℝ := fun l ↦ 1 + 4 * (1 / 2 : ℝ) ^ randBlockDegG l U
  let Good_U : ℕ → (ℕ → Circle) → ℝ := fun l x ↦ Real.exp (2 * randKirilaSum Y l j U x)
  let Bad_U : ℕ → (ℕ → Circle) → ℝ := fun l x ↦
    Real.exp (-3 * ((randBlockDegG l U : ℝ) / Real.exp 2)) *
      Real.exp (5 * |randKirilaSum Y l j U x|)
  let α_T : ℕ → ℝ := fun l' ↦ 1 + 3 * (1 / 2 : ℝ) ^ blockDeg k l' T
  let Good_T : ℕ → (ℕ → Circle) → ℝ := fun l' x ↦
    Real.exp (2 * (k - 1) * (randPrimePoly l' T x).re)
  let Bad_T : ℕ → (ℕ → Circle) → ℝ := fun l' x ↦
    Real.exp (-3 * ((blockDeg k l' T : ℝ) / Real.exp 2)) *
      Real.exp (5 * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l' T x‖)
  have hU_pt : ∀ l ∈ Finset.Icc 1 j, ∀ x : ℕ → Circle,
      ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)‖ ^ 2 ≤
        α_U l * Good_U l x + Bad_U l x := fun l _ x ↦ by
    set R := randBlockDegG l U; set G := randKirilaSum Y l j U x
    by_cases hg : |G| ≤ (R : ℝ) / Real.exp 2
    · have hnorm := norm_truncExp_le_of_norm_le (ℓ := (R : ℝ)) (z := (G : ℂ))
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hg)
      simp only [Nat.ceil_natCast, Complex.ofReal_re] at hnorm
      have hsq : ‖truncExp (R : ℝ) (G : ℂ)‖ ^ 2 ≤ (1 + (1 / 2 : ℝ) ^ R) ^ 2 * Good_U l x :=
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
          (by rw [mul_pow, ← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]; rfl)
      have hv0 : 0 ≤ (1 / 2 : ℝ) ^ R := by positivity
      have hv1 : (1 / 2 : ℝ) ^ R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h4 : (1 + (1 / 2 : ℝ) ^ R) ^ 2 ≤ α_U l := by
        dsimp only [α_U]; nlinarith only [hv0, hv1]
      exact (hsq.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)).trans
        (le_add_of_nonneg_right (by dsimp only [Bad_U]; positivity))
    · have h1 := (norm_truncExp_le_exp_norm (R : ℝ) (G : ℂ)).trans_eq
        (by rw [Complex.norm_real, Real.norm_eq_abs])
      have hsq : ‖truncExp (R : ℝ) (G : ℂ)‖ ^ 2 ≤ Real.exp (2 * |G|) :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq
          (by rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat])
      have hlt : (R : ℝ) / Real.exp 2 < |G| := lt_of_not_ge hg
      have hmul : 1 ≤ Real.exp (-3 * ((R : ℝ) / Real.exp 2)) * Real.exp (3 * |G|) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith only [hlt]
      have hexp5 : Real.exp (2 * |G|) *
          (Real.exp (-3 * ((R : ℝ) / Real.exp 2)) * Real.exp (3 * |G|)) = Bad_U l x := by
        dsimp only [Bad_U]
        rw [mul_left_comm, ← Real.exp_add, show 2 * |G| + 3 * |G| = 5 * |G| by ring]
      exact ((hsq.trans (le_mul_of_one_le_right (Real.exp_pos _).le hmul)).trans_eq hexp5).trans
        (le_add_of_nonneg_left (mul_nonneg (by dsimp only [α_U]; positivity) (Real.exp_pos _).le))
  have hT_pt : ∀ l' ∈ Finset.Icc 1 J_T, ∀ x : ℕ → Circle,
      ‖randBlockPoly k l' T x (k - 1)‖ ^ 2 ≤ α_T l' * Good_T l' x + Bad_T l' x := fun l' _ x ↦ by
    set K := blockDeg k l' T; set Z := ((k - 1 : ℝ) : ℂ) * randPrimePoly l' T x
    by_cases hg : ‖Z‖ ≤ (K : ℝ) / Real.exp 2
    · have hnorm := norm_truncExp_le_of_norm_le
        (ℓ := Real.exp 2 * k * kirilaAlpha l' T ^ (-(3 / 4 : ℝ)))
        (by simpa only [← blockDeg_def] using hg)
      rw [← blockDeg_def, ← randBlockPoly_def, Complex.re_ofReal_mul] at hnorm
      have hsq : ‖randBlockPoly k l' T x (k - 1)‖ ^ 2 ≤
          (1 + (1 / 2 : ℝ) ^ K) ^ 2 * Good_T l' x :=
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
          (by dsimp only [Good_T, K]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
      have hv0 : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
      have hv1 : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : (1 + (1 / 2 : ℝ) ^ K) ^ 2 ≤ α_T l' := by
        dsimp only [α_T]; nlinarith only [hv0, hv1]
      exact (hsq.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)).trans
        (le_add_of_nonneg_right (by dsimp only [Bad_T]; positivity))
    · have h1 := norm_truncExp_le_exp_norm (Real.exp 2 * k * kirilaAlpha l' T ^ (-(3 / 4 : ℝ))) Z
      rw [← randBlockPoly_def] at h1
      have hsq : ‖randBlockPoly k l' T x (k - 1)‖ ^ 2 ≤ Real.exp (2 * ‖Z‖) :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq
          (by rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat])
      have hlt : (K : ℝ) / Real.exp 2 < ‖Z‖ := lt_of_not_ge hg
      have hmul : 1 ≤ Real.exp (-3 * ((K : ℝ) / Real.exp 2)) * Real.exp (3 * ‖Z‖) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith only [hlt]
      have hexp5 : Real.exp (2 * ‖Z‖) *
          (Real.exp (-3 * ((K : ℝ) / Real.exp 2)) * Real.exp (3 * ‖Z‖)) = Bad_T l' x := by
        dsimp only [Bad_T]
        rw [mul_left_comm, ← Real.exp_add, show 2 * ‖Z‖ + 3 * ‖Z‖ = 5 * ‖Z‖ by ring]
      exact ((hsq.trans (le_mul_of_one_le_right (Real.exp_pos _).le hmul)).trans_eq hexp5).trans
        (le_add_of_nonneg_left (mul_nonneg (by dsimp only [α_T]; positivity) (Real.exp_pos _).le))
  have hαU_prod : ∀ S_U ⊆ Finset.Icc 1 j, ∏ l ∈ Finset.Icc 1 j \ S_U, α_U l ≤ Real.exp 4 := by
    intro S_U _
    have hpt : ∀ l ∈ Finset.Icc 1 j \ S_U, α_U l ≤ Real.exp (4 * (1 / 2 : ℝ) ^ (J_U - l + 1)) := by
      intro l hl
      have hlI := (Finset.mem_sdiff.mp hl).1
      have hl1 := (Finset.mem_Icc.mp hlI).1
      have hlJ : l ≤ J_U := (Finset.mem_Icc.mp hlI).2.trans hjJ
      have h5 : ((J_U - l + 1 : ℕ) : ℝ) ≤ (randBlockDegG l U : ℝ) :=
        (by exact_mod_cast pow5_ge_add_one (J_U - l) :
          ((J_U - l + 1 : ℕ) : ℝ) ≤ (5 : ℝ) ^ (J_U - l)).trans
          (randBlockDegG_ge_five_pow (by omega) hUM hl1 hlJ)
      have h5n : J_U - l + 1 ≤ randBlockDegG l U := by exact_mod_cast h5
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h5n
      exact (by dsimp only [α_U]; linarith only [hpow] :
        α_U l ≤ 1 + 4 * (1 / 2 : ℝ) ^ (J_U - l + 1)).trans
        (by simpa [add_comm] using Real.add_one_le_exp (4 * (1 / 2 : ℝ) ^ (J_U - l + 1)))
    have hsum : ∑ l ∈ Finset.Icc 1 j \ S_U, 4 * (1 / 2 : ℝ) ^ (J_U - l + 1) ≤ 4 := by
      have hsub : Finset.Icc 1 j \ S_U ⊆ Finset.Icc 1 J_U := fun l hl ↦ by
        have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hl).1
        exact Finset.mem_Icc.mpr ⟨this.1, this.2.trans hjJ⟩
      have hgeom : ∑ l ∈ Finset.Icc 1 J_U, (1 / 2 : ℝ) ^ (J_U - l + 1) =
          ∑ t ∈ Finset.range J_U, (1 / 2 : ℝ) ^ (t + 1) := Finset.sum_bij (fun l _ ↦ J_U - l)
        (fun l hl ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₂; omega)
        (fun t ht ↦ ⟨J_U - t, Finset.mem_Icc.mpr
          ⟨by have := Finset.mem_range.mp ht; omega, by omega⟩,
          by have := Finset.mem_range.mp ht; omega⟩) (fun _ _ ↦ rfl)
      have hgeom_bd : ∑ t ∈ Finset.range J_U, (1 / 2 : ℝ) ^ (t + 1) ≤ 1 := by
        simp_rw [pow_succ', ← Finset.mul_sum]
        have hg : ∑ t ∈ Finset.range J_U, (1 / 2 : ℝ) ^ t ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          linarith only [(by positivity : 0 ≤ (1 / 2 : ℝ) ^ J_U),
            show ((1 / 2 : ℝ) ^ J_U - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J_U by ring]
        linarith only [hg]
      rw [← Finset.mul_sum]
      calc 4 * ∑ l ∈ Finset.Icc 1 j \ S_U, (1 / 2 : ℝ) ^ (J_U - l + 1)
          ≤ 4 * ∑ l ∈ Finset.Icc 1 J_U, (1 / 2 : ℝ) ^ (J_U - l + 1) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by norm_num)
        _ ≤ 4 := by rw [hgeom]; linarith only [hgeom_bd]
    exact ((Finset.prod_le_prod₀ (fun _ _ ↦ by dsimp only [α_U]; positivity) hpt).trans_eq
      (Real.exp_sum _ _).symm).trans (Real.exp_le_exp.mpr hsum)
  have hαT_prod : ∀ S_T ⊆ Finset.Icc 1 J_T, ∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l' ≤ Real.exp 3 := by
    intro S_T _
    have hpt : ∀ l' ∈ Finset.Icc 1 J_T \ S_T,
        α_T l' ≤ Real.exp (3 * (1 / 2 : ℝ) ^ (J_T - l' + 1)) := by
      intro l' hl'
      have hlI := (Finset.mem_sdiff.mp hl').1
      have hl1 := (Finset.mem_Icc.mp hlI).1
      have hlJ := (Finset.mem_Icc.mp hlI).2
      have h5 : ((J_T - l' + 1 : ℕ) : ℝ) ≤ (blockDeg k l' T : ℝ) :=
        (by exact_mod_cast pow5_ge_add_one (J_T - l') :
          ((J_T - l' + 1 : ℕ) : ℝ) ≤ (5 : ℝ) ^ (J_T - l')).trans
          (deg_ge_five_pow hk0 hM_deg hTM hl1 hlJ)
      have h5n : J_T - l' + 1 ≤ blockDeg k l' T := by exact_mod_cast h5
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h5n
      exact (by dsimp only [α_T]; linarith only [hpow] :
        α_T l' ≤ 1 + 3 * (1 / 2 : ℝ) ^ (J_T - l' + 1)).trans
        (by simpa [add_comm] using Real.add_one_le_exp (3 * (1 / 2 : ℝ) ^ (J_T - l' + 1)))
    have hsum : ∑ l' ∈ Finset.Icc 1 J_T \ S_T, 3 * (1 / 2 : ℝ) ^ (J_T - l' + 1) ≤ 3 := by
      have hsub : Finset.Icc 1 J_T \ S_T ⊆ Finset.Icc 1 J_T := Finset.sdiff_subset
      have hgeom : ∑ l' ∈ Finset.Icc 1 J_T, (1 / 2 : ℝ) ^ (J_T - l' + 1) =
          ∑ t ∈ Finset.range J_T, (1 / 2 : ℝ) ^ (t + 1) := Finset.sum_bij (fun l' _ ↦ J_T - l')
        (fun l' hl' ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl'; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₂; omega)
        (fun t ht ↦ ⟨J_T - t, Finset.mem_Icc.mpr
          ⟨by have := Finset.mem_range.mp ht; omega, by omega⟩,
          by have := Finset.mem_range.mp ht; omega⟩) (fun _ _ ↦ rfl)
      have hgeom_bd : ∑ t ∈ Finset.range J_T, (1 / 2 : ℝ) ^ (t + 1) ≤ 1 := by
        simp_rw [pow_succ', ← Finset.mul_sum]
        have hg : ∑ t ∈ Finset.range J_T, (1 / 2 : ℝ) ^ t ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          linarith only [(by positivity : 0 ≤ (1 / 2 : ℝ) ^ J_T),
            show ((1 / 2 : ℝ) ^ J_T - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J_T by ring]
        linarith only [hg]
      rw [← Finset.mul_sum]
      calc 3 * ∑ l' ∈ Finset.Icc 1 J_T \ S_T, (1 / 2 : ℝ) ^ (J_T - l' + 1)
          ≤ 3 * ∑ l' ∈ Finset.Icc 1 J_T, (1 / 2 : ℝ) ^ (J_T - l' + 1) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by norm_num)
        _ ≤ 3 := by rw [hgeom]; linarith only [hgeom_bd]
    exact ((Finset.prod_le_prod₀ (fun _ _ ↦ by dsimp only [α_T]; positivity) hpt).trans_eq
      (Real.exp_sum _ _).symm).trans (Real.exp_le_exp.mpr hsum)
  let G_mid : (ℕ → Circle) → ℝ := fun x ↦
    if j < J_U then (randKirilaSum Y (j + 1) m U x) ^ (2 * s) else 1
  let F_main : (ℕ → Circle) → ℝ := fun x ↦ G_mid x *
    (∏ l ∈ Finset.Icc 1 j, ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)‖ ^ 2) *
    (∏ l' ∈ Finset.Icc 1 J_T, ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
  let F_pair : Finset ℕ → Finset ℕ → (ℕ → Circle) → ℝ := fun S_U S_T x ↦
    G_mid x * (∏ l ∈ Finset.Icc 1 j \ S_U, Good_U l x) *
      (∏ l' ∈ Finset.Icc 1 J_T \ S_T, Good_T l' x) *
      (∏ l ∈ S_U, Bad_U l x) * (∏ l' ∈ S_T, Bad_T l' x)
  have hcont_G : Continuous G_mid := by
    dsimp only [G_mid]; split_ifs
    · exact (continuous_randKirilaSum Y (j + 1) m U).pow (2 * s)
    · exact continuous_const
  have hcont_BadU : ∀ l, Continuous (Bad_U l) := fun l ↦
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_randKirilaSum Y l j U).abs))
  have hcont_BadT : ∀ l', Continuous (Bad_T l') := fun l' ↦
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul (continuous_randPrimePoly l' T)).norm))
  have hcont_GoodU : ∀ l, Continuous (Good_U l) := fun l ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_randKirilaSum Y l j U))
  have hcont_GoodT : ∀ l', Continuous (Good_T l') := fun l' ↦
    Real.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_re.comp (continuous_randPrimePoly l' T)))
  have hcont_F_main : Continuous F_main := by
    refine (hcont_G.mul (continuous_finsetProd _ fun l _ ↦ ?_)).mul
      (continuous_finsetProd _ fun l' _ ↦ ?_)
    · exact ((continuous_finsetSum (Finset.range (⌈(randBlockDegG l U : ℝ)⌉₊ + 1)) fun r _ ↦
        ((Complex.continuous_ofReal.comp (continuous_randKirilaSum Y l j U)).pow r).div_const
          _).congr fun _ ↦ (truncExp_def _ _).symm).norm.pow 2
    · exact (continuous_randBlockPoly k l' T (k - 1)).norm.pow 2
  have hpt_expand : ∀ x : ℕ → Circle, F_main x ≤
      Real.exp 7 * ∑ S_U ∈ (Finset.Icc 1 j).powerset, ∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
        F_pair S_U S_T x := fun x ↦ by
    have h1 : (∏ l ∈ Finset.Icc 1 j,
          ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)‖ ^ 2) ≤
        ∑ S_U ∈ (Finset.Icc 1 j).powerset,
          (∏ l ∈ S_U, Bad_U l x) * (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l * Good_U l x) := by
      calc (∏ l ∈ Finset.Icc 1 j,
            ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)‖ ^ 2)
          ≤ ∏ l ∈ Finset.Icc 1 j, (Bad_U l x + α_U l * Good_U l x) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun l hl ↦
              (hU_pt l hl x).trans_eq (add_comm _ _)
        _ = ∑ S_U ∈ (Finset.Icc 1 j).powerset,
            (∏ l ∈ S_U, Bad_U l x) * (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l * Good_U l x) :=
            Finset.prod_add _ _ _
    have h2 : (∏ l' ∈ Finset.Icc 1 J_T, ‖randBlockPoly k l' T x (k - 1)‖ ^ 2) ≤
        ∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
          (∏ l' ∈ S_T, Bad_T l' x) * (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l' * Good_T l' x) := by
      calc (∏ l' ∈ Finset.Icc 1 J_T, ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
          ≤ ∏ l' ∈ Finset.Icc 1 J_T, (Bad_T l' x + α_T l' * Good_T l' x) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun l' hl' ↦
              (hT_pt l' hl' x).trans_eq (add_comm _ _)
        _ = ∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
            (∏ l' ∈ S_T, Bad_T l' x) * (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l' * Good_T l' x) :=
            Finset.prod_add _ _ _
    have hG_nn : 0 ≤ G_mid x := by
      dsimp only [G_mid]; split_ifs
      · exact Even.pow_nonneg (even_two_mul s) _
      · exact zero_le_one
    have hmul12 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (Finset.prod_nonneg fun _ _ ↦ by dsimp only [α_U]; positivity))
    have hterm_le : ∀ S_U ∈ (Finset.Icc 1 j).powerset, ∀ S_T ∈ (Finset.Icc 1 J_T).powerset,
        G_mid x * ((∏ l ∈ S_U, Bad_U l x) * (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l * Good_U l x) *
          ((∏ l' ∈ S_T, Bad_T l' x) * (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l' * Good_T l' x))) ≤
          Real.exp 7 * F_pair S_U S_T x := fun S_U hSU S_T hST ↦ by
      have hαU := hαU_prod S_U (Finset.mem_powerset.mp hSU)
      have hαT := hαT_prod S_T (Finset.mem_powerset.mp hST)
      have h7 : (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l) *
          (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l') ≤ Real.exp 7 :=
        (mul_le_mul hαU hαT (Finset.prod_nonneg fun _ _ ↦ by dsimp only [α_T]; positivity)
          (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; norm_num)
      have hF_nn : 0 ≤ F_pair S_U S_T x := by
        dsimp only [F_pair]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hG_nn
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
          (Finset.prod_nonneg fun _ _ ↦ by positivity))
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
      have heq : G_mid x * ((∏ l ∈ S_U, Bad_U l x) *
            (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l * Good_U l x) *
            ((∏ l' ∈ S_T, Bad_T l' x) *
              (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l' * Good_T l' x))) =
          ((∏ l ∈ Finset.Icc 1 j \ S_U, α_U l) *
            (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l')) * F_pair S_U S_T x := by
        dsimp only [F_pair]
        rw [show (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l * Good_U l x) =
            (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l) * (∏ l ∈ Finset.Icc 1 j \ S_U, Good_U l x) from
            Finset.prod_mul_distrib,
          show (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l' * Good_T l' x) =
            (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l') *
              (∏ l' ∈ Finset.Icc 1 J_T \ S_T, Good_T l' x) from
            Finset.prod_mul_distrib]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right h7 hF_nn
    calc F_main x
        = G_mid x * ((∏ l ∈ Finset.Icc 1 j,
            ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)‖ ^ 2) *
            (∏ l' ∈ Finset.Icc 1 J_T, ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)) := by
          dsimp only [F_main]; rw [mul_assoc]
      _ ≤ G_mid x * ((∑ S_U ∈ (Finset.Icc 1 j).powerset,
              (∏ l ∈ S_U, Bad_U l x) * (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l * Good_U l x)) *
            (∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
              (∏ l' ∈ S_T, Bad_T l' x) *
                (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l' * Good_T l' x))) :=
          mul_le_mul_of_nonneg_left hmul12 hG_nn
      _ = ∑ S_U ∈ (Finset.Icc 1 j).powerset, ∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
            G_mid x * ((∏ l ∈ S_U, Bad_U l x) *
              (∏ l ∈ Finset.Icc 1 j \ S_U, α_U l * Good_U l x) *
              ((∏ l' ∈ S_T, Bad_T l' x) *
                (∏ l' ∈ Finset.Icc 1 J_T \ S_T, α_T l' * Good_T l' x))) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      _ ≤ ∑ S_U ∈ (Finset.Icc 1 j).powerset, ∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
          Real.exp 7 * F_pair S_U S_T x :=
          Finset.sum_le_sum fun S_U hSU ↦ Finset.sum_le_sum fun S_T hST ↦ hterm_le S_U hSU S_T hST
      _ = Real.exp 7 * ∑ S_U ∈ (Finset.Icc 1 j).powerset, ∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
          F_pair S_U S_T x := by simp_rw [← Finset.mul_sum]
  have hcont_F_pair : ∀ S_U S_T, Continuous (F_pair S_U S_T) := fun S_U S_T ↦
    (((hcont_G.mul (continuous_finsetProd _ fun l _ ↦ hcont_GoodU l)).mul
      (continuous_finsetProd _ fun l' _ ↦ hcont_GoodT l')).mul
      (continuous_finsetProd _ fun l _ ↦ hcont_BadU l)).mul
      (continuous_finsetProd _ fun l' _ ↦ hcont_BadT l')
  have hmono_int : (∫ x, F_main x ∂μH) ≤ Real.exp 7 * ∑ S_U ∈ (Finset.Icc 1 j).powerset,
      ∑ S_T ∈ (Finset.Icc 1 J_T).powerset, ∫ x, F_pair S_U S_T x ∂μH := by
    have hsum_int : Integrable (fun x ↦ Real.exp 7 * ∑ S_U ∈ (Finset.Icc 1 j).powerset,
        ∑ S_T ∈ (Finset.Icc 1 J_T).powerset, F_pair S_U S_T x) μH :=
      haarInt (continuous_const.mul (continuous_finsetSum _ fun S_U _ ↦
        continuous_finsetSum _ fun S_T _ ↦ hcont_F_pair S_U S_T))
    refine (integral_mono (haarInt hcont_F_main) hsum_int hpt_expand).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ haarInt (continuous_finsetSum _ fun _ _ ↦
      hcont_F_pair _ _)]
    congr 1; refine Finset.sum_congr rfl fun S_U _ ↦ ?_
    exact integral_finsetSum _ fun _ _ ↦ haarInt (hcont_F_pair _ _)
  let wU : ℕ → ℝ := fun l ↦ Real.exp (4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ))) *
    (if l = 1 then
      2 * Real.exp (-3 * (Real.sqrt (Real.log (Real.log U))) ^ 3 +
        103 * (Real.log (Real.log U) + CM))
    else 2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4))
  let wT : ℕ → ℝ := fun l' ↦ Real.exp (4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ))) *
    (if l' = 1 then
      2 * Real.exp (-3 * k * (Real.sqrt (Real.log (Real.log T))) ^ 3 +
        100 * (Real.log (Real.log T) + CM))
    else 2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4))
  have hwU_sum : ∑ S_U ∈ (Finset.Icc 1 j).powerset, (∏ l ∈ S_U, wU l) ≤
      (1 + C_U1) * (1 + 2 * Real.exp 1040) ^ 7 * Real.exp 2 := by
    rw [← Finset.prod_one_add (Finset.Icc 1 j)]
    refine prod_one_add_bad_block_le hj1 hjJ
      (fun l ↦ by dsimp only [wU]; split_ifs <;> positivity) (by positivity) ?_ ?_ ?_
    · dsimp only [wU, C_U1]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      set L := Real.log (Real.log U); set u := Real.sqrt L
      have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith only [hllU])
      have hcq := cubic_quad_diff_le (a := 107) (c := 3) (by norm_num) (by norm_num)
        (Real.sqrt_nonneg L)
      rw [hu2] at hcq
      calc Real.exp (4 * ∑ p ∈ primeBlock 1 U, (1 / (p : ℝ))) *
            (2 * Real.exp (-3 * u ^ 3 + 103 * (L + CM)))
          ≤ Real.exp (4 * (L + CM)) * (2 * Real.exp (-3 * u ^ 3 + 103 * (L + CM))) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hCM hU10]))
              (by positivity)
        _ = 2 * Real.exp (-3 * u ^ 3 + 107 * (L + CM)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (107 * CM + 107 ^ 3 / 9) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hcq])) zero_le_two
    · intro l hl _
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      dsimp only [wU]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have h10 := sum_primeBlock_one_div_le_ten hl2 hU10
      calc Real.exp (4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ))) *
            (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4))
          ≤ Real.exp 40 * (2 * Real.exp 1000 * 1) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith only [h10]))
              (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity))
              (by positivity) (Real.exp_nonneg _)
        _ = 2 * Real.exp 1040 := by
            rw [mul_one, ← mul_assoc, mul_comm (Real.exp 40) 2, mul_assoc, ← Real.exp_add]
            norm_num
    · intro l hl hm
      have hl1 := (Finset.mem_Icc.mp hl).1
      have hlJ : l ≤ J_U := (Finset.mem_Icc.mp hl).2.trans hjJ
      dsimp only [wU]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have h10 := sum_primeBlock_one_div_le_ten hl1 hU10
      calc Real.exp (4 * ∑ p ∈ primeBlock l U, (1 / (p : ℝ))) *
            (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4))
          ≤ Real.exp 40 * (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [h10]))
              (by positivity)
        _ = 2 * Real.exp 1040 * (1 / 2 : ℝ) ^ (randBlockDegG l U / 4) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm (Real.exp 40) 2, mul_assoc (2 : ℝ),
              ← Real.exp_add]
            norm_num
        _ ≤ (1 / 2 : ℝ) ^ (J_U - l) :=
            two_mul_exp_1040_mul_half_pow_le hm
              (randBlockDegG_ge_five_pow (by omega) hUM (by omega) hlJ)
  have hwT_sum : ∑ S_T ∈ (Finset.Icc 1 J_T).powerset, (∏ l' ∈ S_T, wT l') ≤
      (1 + C_T1) * (1 + 2 * Real.exp 1040) ^ 7 * Real.exp 2 := by
    rw [← Finset.prod_one_add (Finset.Icc 1 J_T)]
    refine prod_one_add_bad_block_le hJ_T_ge1 le_rfl
      (fun l' ↦ by dsimp only [wT]; split_ifs <;> positivity) (by positivity) ?_ ?_ ?_
    · dsimp only [wT, C_T1]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      set L := Real.log (Real.log T); set u := Real.sqrt L
      have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith only [hllT])
      have hcq := cubic_quad_diff_le (a := 104) (c := 3 * k) (by norm_num) (by positivity)
        (Real.sqrt_nonneg L)
      rw [hu2] at hcq
      have h9 : 104 ^ 3 / (3 * k) ^ 2 = 104 ^ 3 / (9 * k ^ 2) := by ring
      calc Real.exp (4 * ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ))) *
            (2 * Real.exp (-3 * k * u ^ 3 + 100 * (L + CM)))
          ≤ Real.exp (4 * (L + CM)) * (2 * Real.exp (-3 * k * u ^ 3 + 100 * (L + CM))) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hCM hT10]))
              (by positivity)
        _ = 2 * Real.exp (-3 * k * u ^ 3 + 104 * (L + CM)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (104 * CM + 104 ^ 3 / (9 * k ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hcq, h9]))
              zero_le_two
    · intro l' hl' _
      have hl2 : 2 ≤ l' := (Finset.mem_Icc.mp hl').1
      dsimp only [wT]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have h10 := sum_primeBlock_one_div_le_ten hl2 hT10
      calc Real.exp (4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ))) *
            (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4))
          ≤ Real.exp 40 * (2 * Real.exp 1000 * 1) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith only [h10]))
              (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity))
              (by positivity) (Real.exp_nonneg _)
        _ = 2 * Real.exp 1040 := by
            rw [mul_one, ← mul_assoc, mul_comm (Real.exp 40) 2, mul_assoc, ← Real.exp_add]
            norm_num
    · intro l' hl' hm
      have hl1 := (Finset.mem_Icc.mp hl').1
      have hlJ := (Finset.mem_Icc.mp hl').2
      dsimp only [wT]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have h10 := sum_primeBlock_one_div_le_ten hl1 hT10
      calc Real.exp (4 * ∑ p ∈ primeBlock l' T, (1 / (p : ℝ))) *
            (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4))
          ≤ Real.exp 40 * (2 * Real.exp 1000 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [h10]))
              (by positivity)
        _ = 2 * Real.exp 1040 * (1 / 2 : ℝ) ^ (blockDeg k l' T / 4) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm (Real.exp 40) 2, mul_assoc (2 : ℝ),
              ← Real.exp_add]
            norm_num
        _ ≤ (1 / 2 : ℝ) ^ (J_T - l') :=
            two_mul_exp_1040_mul_half_pow_le hm (deg_ge_five_pow hk0 hM_deg hTM (by omega) hlJ)
  set tail_fac : ℝ := (if j < J_U then (40 * (s : ℝ)) ^ s else 1) *
    (C_C * (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
      (Real.log T) ^ (k ^ 2))
  have htail_nn : 0 ≤ tail_fac := by
    have hlogT_nn : 0 ≤ Real.log T := (Real.log_pos hT1).le
    have ha_nn : 0 ≤ kirilaAlpha (j + 1) U := kirilaAlpha_nonneg _ _
    dsimp only [tail_fac]
    exact mul_nonneg (by split_ifs <;> positivity)
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by split_ifs <;> positivity))
        (Real.rpow_nonneg hlogT_nn _))
  calc (∫ x, F_main x ∂μH)
      ≤ Real.exp 7 * ∑ S_U ∈ (Finset.Icc 1 j).powerset, ∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
          ∫ x, F_pair S_U S_T x ∂μH := hmono_int
    _ ≤ Real.exp 7 * ∑ S_U ∈ (Finset.Icc 1 j).powerset, ∑ S_T ∈ (Finset.Icc 1 J_T).powerset,
          (Real.exp 61 * (∏ l ∈ S_U, wU l) * (∏ l' ∈ S_T, wT l')) * tail_fac :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S_U hSU ↦
          Finset.sum_le_sum fun S_T hST ↦
            (integral_prop6_pair_le hk0 hk2 hM hY hU25 hUM hTU hUT hj1 hjJ hm_lt hCM
              (Finset.mem_powerset.mp hSU) (Finset.mem_powerset.mp hST) (s := s)).trans_eq
              (by dsimp only [tail_fac]; ring)) (Real.exp_nonneg _)
    _ = Real.exp 7 * Real.exp 61 * tail_fac *
          ((∑ S_U ∈ (Finset.Icc 1 j).powerset, ∏ l ∈ S_U, wU l) *
            (∑ S_T ∈ (Finset.Icc 1 J_T).powerset, ∏ l' ∈ S_T, wT l')) := by
        rw [Finset.sum_mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp 7 * Real.exp 61 * tail_fac * C_prod :=
        mul_le_mul_of_nonneg_left (mul_le_mul hwU_sum hwT_sum
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
            dsimp only [wT]; split_ifs <;> positivity)
          (by positivity)) (by positivity)
    _ = C_tot * (if j = J_U then 80 / 3 else (16 / 3) * (1 / kirilaAlpha (j + 1) U)) *
          (if j < J_U then (40 * (s : ℝ)) ^ s else 1) * (Real.log T) ^ (k ^ 2) := by
        dsimp only [C_tot, tail_fac]; ring

/-- Joint Steinhaus polytorus expectation bound at the terminal block `j = kirilaJ M U`. -/
theorem integral_prop6_tail_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ C > 0, ∀ {M : ℕ}, 2 ≤ M →
      1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) →
      ∀ {T U Y : ℝ}, Y ≤ Real.log U → Real.exp (Real.exp 25) ≤ U →
        Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U →
        T ^ (3 / 4 : ℝ) ≤ U → U ≤ T →
        (∫ x : ℕ → Circle,
          (∏ l ∈ Finset.Icc 1 (kirilaJ M U),
            ‖truncExp (randBlockDegG l U : ℝ)
              (randKirilaSum Y l (kirilaJ M U) U x : ℂ)‖ ^ 2) *
          (∏ l' ∈ Finset.Icc 1 (kirilaJ M T), ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
          ∂TauCeti.haarProb (ℕ → Circle)) ≤
          C * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨C, hC, hcore⟩ := integral_prop6_core_le hk0 hk2
  refine ⟨C * (80 / 3), by positivity, fun {M} hM hM_deg {T U Y} hY hU25 hUM hTU hUT ↦ ?_⟩
  have hj1 : 1 ≤ kirilaJ M U := (two_le_kirilaJ hUM).trans' (by decide)
  have h := hcore hM hM_deg hY hU25 hUM hTU hUT (j := kirilaJ M U) (m := kirilaJ M U) (s := 0)
    hj1 le_rfl (fun hlt ↦ absurd hlt (lt_irrefl _))
  simp only [lt_irrefl, ↓reduceIte, one_mul, mul_one] at h
  refine h.trans_eq ?_; ring

/-- Joint Steinhaus polytorus expectation bound for intermediate indices `1 ≤ j < kirilaJ M U`. -/
theorem integral_prop6_mid_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ C > 0, ∀ {M : ℕ}, 2 ≤ M →
      1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) →
      ∀ {T U Y : ℝ}, Y ≤ Real.log U → Real.exp (Real.exp 25) ≤ U →
        Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U →
        T ^ (3 / 4 : ℝ) ≤ U → U ≤ T →
        ∀ {j m s : ℕ}, 1 ≤ j → j < kirilaJ M U → j + 1 ≤ m → m ≤ kirilaJ M U →
        (∫ x : ℕ → Circle,
          (randKirilaSum Y (j + 1) m U x) ^ (2 * s) *
          (∏ l ∈ Finset.Icc 1 j,
            ‖truncExp (randBlockDegG l U : ℝ) (randKirilaSum Y l j U x : ℂ)‖ ^ 2) *
          (∏ l' ∈ Finset.Icc 1 (kirilaJ M T), ‖randBlockPoly k l' T x (k - 1)‖ ^ 2)
          ∂TauCeti.haarProb (ℕ → Circle)) ≤
          C * (1 / kirilaAlpha (j + 1) U) * (40 * (s : ℝ)) ^ s * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨C, hC, hcore⟩ := integral_prop6_core_le hk0 hk2
  refine ⟨C * (16 / 3), by positivity, fun {M} hM hM_deg {T U Y} hY hU25 hUM hTU hUT
      {j m s} hj1 hjJ hjm hmJ ↦ ?_⟩
  have h := hcore hM hM_deg hY hU25 hUM hTU hUT (j := j) (m := m) (s := s)
    hj1 hjJ.le (fun _ ↦ ⟨hjm, hmJ⟩)
  simp only [hjJ, hjJ.ne, ↓reduceIte] at h
  refine h.trans_eq ?_; ring

end Papers.arxiv_2106_03057
