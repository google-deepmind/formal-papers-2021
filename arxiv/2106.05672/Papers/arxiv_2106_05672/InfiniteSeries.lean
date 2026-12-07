module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05672.DirichletDifference
public import Papers.arxiv_2106_05672.FibonacciAutomata
public import Papers.arxiv_2106_05672.ZeckendorfDelta

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2106_05672.DirichletContinuation
import Papers.arxiv_2106_05672.DirichletSeries
import Papers.arxiv_2106_05672.MorphicWords

/-!
# Infinite Series Involving the Infinite Fibonacci Word (Subsection 5.1)

This module formalizes Subsection 5.1 of `arXiv:2106.05672v2` (Eqs. (14)–(24), Propositions 8–9,
and Corollary 3):

1. **Difference Dirichlet series `P(s)` (Eqs. (14)–(19))**:
   `P(s) = ∑_{n ≥ 2} r(n) (δ(n - 1)^{-s} - δ(n)^{-s})` converges absolutely on
   `{s | 0 < \mathrm{Re}(s)}`, satisfies `P(s) = (1 - β^{-s}) K_{1, β / √5}^{(0)}(s)` (Eq. (14))
   and `P(s) = ((1 - β^{-s} - β^{-2s}) / (1 + β^{-s})) G(s)` on `{s | 1 < \mathrm{Re}(s)}`
   (Eq. (17)), admits an analytic/meromorphic continuation `meroP` with `meroP 0 = 0` and
   `deriv meroP 0 = ln(β) (β - 1) / √5` (Eq. (15)), and evaluates at `s = 1` to
   `P(1) = (√5 / β^4) ln β`.
2. **Evaluations of infinite series (Propositions 8–9 and Corollary 3)**:
   Using `meroP 1 = (√5 / β^4) ln β` and the telescoping identity
   `∑_{n ≥ 2} (1 / δ(n - 1) - 1 / δ(n)) = 1 / δ(1) = √5 / β^2`, this module establishes the
   repaired closed-form values of the series weighted by `r(n)`, the indicator of `d(n) = 1`,
   the indicator of `d(n) = 2`, and `t(n)`.

## Main declarations

* `Papers.arxiv_2106_05672.dirichletP`, `Papers.arxiv_2106_05672.meroP`:
  the Dirichlet series `P(s)` and its global meromorphic continuation.
* `Papers.arxiv_2106_05672.dirichletP_eq_mul_dirichletK`,
  `Papers.arxiv_2106_05672.deriv_meroP_zero`,
  `Papers.arxiv_2106_05672.dirichletP_eq_mul_dirichletG`: Equations (14), (15), and (17).
* `Papers.arxiv_2106_05672.meroP_one`,
  `Papers.arxiv_2106_05672.tsum_seqR_mul_inv_delta_sub`,
  `Papers.arxiv_2106_05672.tsum_inv_delta_sub_of_zeckSuffixClass_one`,
  `Papers.arxiv_2106_05672.tsum_inv_delta_sub_of_zeckSuffixClass_two`,
  `Papers.arxiv_2106_05672.hasSum_inv_delta_succ_sub`,
  `Papers.arxiv_2106_05672.eq23_false`,
  `Papers.arxiv_2106_05672.tsum_seqT_mul_inv_delta_sub`: repaired Propositions 8–9,
  Eq. (23) divergence witness, and Corollary 3.

## Source correspondence

* Section 5, Subsection 5.1, Propositions 8–9, Corollary 3, Equations (14)–(24)
  (`g0_5_.tex`, lines 409–516).
-/

public section

namespace Papers.arxiv_2106_05672

open scoped Topology Real
open Complex Filter Set

/-! ### 1. Definitions of `dirichletP`, `meroP`, `dirichletQ`, and `meroQ` -/

/-- The Dirichlet series `P(s) = ∑_{n ≥ 2} r(n) (δ(n - 1)^{-s} - δ(n)^{-s})`. -/
noncomputable def dirichletP (s : ℂ) : ℂ :=
  ∑' n : ℕ, (seqR (n + 2) : ℂ) *
    (1 / (delta (n + 1) : ℂ) ^ s - 1 / (delta (n + 2) : ℂ) ^ s)

/-- Explicit unfolding of `dirichletP`. -/
theorem dirichletP_def (s : ℂ) :
    dirichletP s = ∑' n : ℕ, (seqR (n + 2) : ℂ) *
      (1 / (delta (n + 1) : ℂ) ^ s - 1 / (delta (n + 2) : ℂ) ^ s) := by
  rfl

/-- Global meromorphic continuation of `P(s)` via `(1 - β^{-s}) K_{1, β / √5}^{(0)}(s)`. -/
noncomputable def meroP (s : ℂ) : ℂ :=
  (1 - (beta : ℂ) ^ (-s)) * meroK 1 (beta / √5) 0 s

/-- Explicit unfolding of `meroP`. -/
theorem meroP_def (s : ℂ) :
    meroP s = (1 - (beta : ℂ) ^ (-s)) * meroK 1 (beta / √5) 0 s := by
  rfl

/-! ### 2. Subsection 5.1: Equation (14), continuation, and `deriv meroP 0` (Eq. (15)) -/

private noncomputable def termK0 (s : ℂ) (k : ℕ) : ℂ :=
  if zeckSuffixClass (k + 1) = 0 then
    1 / (delta (k + 1) : ℂ) ^ s - 1 / ((delta (k + 1) + beta / √5 : ℝ) : ℂ) ^ s
  else 0

private noncomputable def termP1 (s : ℂ) (n : ℕ) : ℂ :=
  if zeckSuffixClass (n + 2) = 1 then
    1 / (delta (n + 1) : ℂ) ^ s - 1 / (delta (n + 2) : ℂ) ^ s
  else 0

private noncomputable def termP2 (s : ℂ) (n : ℕ) : ℂ :=
  if zeckSuffixClass (n + 2) = 2 then
    1 / (delta (n + 1) : ℂ) ^ s - 1 / (delta (n + 2) : ℂ) ^ s
  else 0

private lemma beta_div_sqrt_five_pos' : 0 < beta / √5 :=
  div_pos beta_pos (Real.sqrt_pos.mpr (by norm_num))

private lemma abs_beta_div_sqrt_five_le_one : |beta / √5| ≤ 1 := by
  rw [abs_of_pos beta_div_sqrt_five_pos', div_le_one (Real.sqrt_pos.mpr (by norm_num))]
  have h5 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb : beta = (1 + √5) / 2 := rfl
  linarith

private lemma dirichletK_one_zero_eq_tsum (s : ℂ) :
    dirichletK 1 (beta / √5) 0 s = ∑' k : ℕ, termK0 s k := by
  rw [dirichletK_def]
  refine tsum_congr fun k ↦ ?_
  dsimp [termK0]
  split_ifs <;> simp

private lemma summable_norm_termK0 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ ↦ ‖termK0 s k‖) := by
  have hK := summable_norm_dirichletK_pos_re (a := 1) (b := beta / √5)
    one_ne_zero (by simpa using abs_beta_div_sqrt_five_le_one) (i := 0) hs
  refine hK.congr fun k ↦ ?_
  dsimp [termK0]
  split_ifs <;> simp

private lemma termP1_eq_termK0 (s : ℂ) (n : ℕ) : termP1 s n = termK0 s n := by
  dsimp [termP1, termK0]
  have hiff : zeckSuffixClass (n + 2) = 1 ↔ zeckSuffixClass (n + 1) = 0 :=
    zeckSuffixClass_succ_eq_one_iff (Nat.succ_pos n)
  by_cases hd0 : zeckSuffixClass (n + 1) = 0
  · have hd1 : zeckSuffixClass (n + 2) = 1 := hiff.mpr hd0
    have hlast : lastZeckBit (n + 1) = 1 :=
      (zeckSuffixClass_eq_zero_iff_lastZeckBit (Nat.succ_pos n)).mp hd0
    have hstep : delta (n + 2) = delta (n + 1) + beta / √5 := by
      have hsub := delta_succ_sub_delta_of_lastZeckBit_eq_one hlast
      linarith
    simp [hd0, hd1, hstep]
  · have hd1 : zeckSuffixClass (n + 2) ≠ 1 := mt hiff.mp hd0
    simp [hd0, hd1]

private def tau0Pred (k : ℕ) : ℕ :=
  tau0 (k + 1) - 1

private lemma two_le_tau0_succ (k : ℕ) : 2 ≤ tau0 (k + 1) :=
  two_le_tau0 (Nat.succ_pos k)

private lemma tau0Pred_add_one (k : ℕ) : tau0Pred k + 1 = tau0 (k + 1) := by
  have h2 := two_le_tau0_succ k
  dsimp [tau0Pred]; omega

private lemma tau0Pred_add_two (k : ℕ) : tau0Pred k + 2 = tau1 (k + 1) := by
  have h1 := tau0Pred_add_one k
  rw [tau1_eq_tau0_add_one]; omega

private lemma tau0Pred_injective : Function.Injective tau0Pred := by
  intro a b h
  have ha := two_le_tau0_succ a
  have hb := two_le_tau0_succ b
  dsimp [tau0Pred] at h
  have htau : tau0 (a + 1) = tau0 (b + 1) := by omega
  have hsucc : a + 1 = b + 1 := Nat.fibSuccShift_injective htau
  omega

private lemma zeckSuffixClass_tau0Pred_add_two_eq_two_iff (n : ℕ) :
    zeckSuffixClass (n + 2) = 2 ↔ ∃ k : ℕ, zeckSuffixClass (k + 1) = 0 ∧ tau0Pred k = n := by
  have hmem : n + 2 ∈ {m : ℕ | 1 ≤ m ∧ zeckSuffixClass m = 2} ↔
      zeckSuffixClass (n + 2) = 2 := by
    simp only [Set.mem_ofPred_eq]; omega
  rw [← hmem, tau0_of_zeckSuffixClass_zero_succ]
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, ⟨hm1, hmd0⟩, hm_eq⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨k, hmd0, ?_⟩
    dsimp [tau0Pred]; omega
  · rintro ⟨k, hkd0, rfl⟩
    refine ⟨k + 1, ⟨Nat.succ_pos k, hkd0⟩, ?_⟩
    have h2 := two_le_tau0_succ k
    dsimp [tau0Pred]; omega

private noncomputable def equivSuffixZeroToTwo :
    {k : ℕ // zeckSuffixClass (k + 1) = 0} ≃ {n : ℕ // zeckSuffixClass (n + 2) = 2} :=
  Equiv.ofBijective
    (fun k ↦ ⟨tau0Pred k.1, (zeckSuffixClass_tau0Pred_add_two_eq_two_iff _).mpr ⟨k.1, k.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (tau0Pred_injective (Subtype.ext_iff.mp h)),
     fun ⟨n, hn⟩ ↦ by
       rcases (zeckSuffixClass_tau0Pred_add_two_eq_two_iff n).mp hn with ⟨k, hkd0, rfl⟩
       exact ⟨⟨k, hkd0⟩, rfl⟩⟩

@[simp] private lemma equivSuffixZeroToTwo_apply (k : {k : ℕ // zeckSuffixClass (k + 1) = 0}) :
    (equivSuffixZeroToTwo k).1 = tau0Pred k.1 := rfl

private lemma termP2_tau0Pred (s : ℂ) (k : ℕ) (hk : zeckSuffixClass (k + 1) = 0) :
    termP2 s (tau0Pred k) = (beta : ℂ) ^ (-s) * termK0 s k := by
  have hd2 : zeckSuffixClass (tau0Pred k + 2) = 2 :=
    (zeckSuffixClass_tau0Pred_add_two_eq_two_iff _).mpr ⟨k, hk, rfl⟩
  simp only [termP2, termK0, hd2, hk, ↓reduceIte]
  rw [tau0Pred_add_one, tau0Pred_add_two, delta_tau0, delta_tau1]
  have h1 : 1 / ((beta * delta (k + 1) : ℝ) : ℂ) ^ s =
      (beta : ℂ) ^ (-s) * (1 / (delta (k + 1) : ℂ) ^ s) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg beta_pos.le (delta_succ_pos k).le,
      one_div, one_div, mul_inv, ← Complex.cpow_neg]
  have hsum_eq : beta * delta (k + 1) + beta ^ 2 / √5 = beta * (delta (k + 1) + beta / √5) := by
    ring
  have hpos_sum : 0 < delta (k + 1) + beta / √5 :=
    add_pos (delta_succ_pos k) beta_div_sqrt_five_pos'
  have h2 : 1 / ((beta * delta (k + 1) + beta ^ 2 / √5 : ℝ) : ℂ) ^ s =
      (beta : ℂ) ^ (-s) * (1 / ((delta (k + 1) + beta / √5 : ℝ) : ℂ) ^ s) := by
    rw [hsum_eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg beta_pos.le hpos_sum.le,
      one_div, one_div, mul_inv, ← Complex.cpow_neg]
  rw [h1, h2]
  ring

private lemma summable_norm_termP2 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ ‖termP2 s n‖) := by
  let S₂ : Set ℕ := {n : ℕ | zeckSuffixClass (n + 2) = 2}
  have hsub0 : Summable (fun k : {k : ℕ // zeckSuffixClass (k + 1) = 0} ↦
      ‖(beta : ℂ) ^ (-s)‖ * ‖termK0 s k.1‖) :=
    ((summable_norm_termK0 hs).subtype _).mul_left _
  have hsub2 : Summable (fun n : S₂ ↦ ‖termP2 s n.1‖) := by
    change Summable (fun n : {n : ℕ // zeckSuffixClass (n + 2) = 2} ↦ ‖termP2 s n.1‖)
    rw [← equivSuffixZeroToTwo.summable_iff]
    refine hsub0.congr fun k ↦ ?_
    simp [termP2_tau0Pred s k.1 k.2]
  have hind : Summable (S₂.indicator (fun n : ℕ ↦ ‖termP2 s n‖)) :=
    (summable_subtype_iff_indicator (s := S₂) (f := fun n : ℕ ↦ ‖termP2 s n‖)).mp hsub2
  refine hind.congr fun n ↦ ?_
  by_cases hn : n ∈ S₂
  · simp [hn, Set.indicator_of_mem]
  · have hn' : zeckSuffixClass (n + 2) ≠ 2 := hn
    simp [hn, hn', termP2, Set.indicator_of_notMem]

private lemma tsum_termP2 (s : ℂ) :
    (∑' n : ℕ, termP2 s n) = (beta : ℂ) ^ (-s) * dirichletK 1 (beta / √5) 0 s := by
  let S₀ : Set ℕ := {k : ℕ | zeckSuffixClass (k + 1) = 0}
  let S₂ : Set ℕ := {n : ℕ | zeckSuffixClass (n + 2) = 2}
  have h1 : (∑' n : ℕ, termP2 s n) = ∑' n : S₂, termP2 s n.1 := by
    have hind : (∑' n : ℕ, termP2 s n) = ∑' n : ℕ, S₂.indicator (fun k ↦ termP2 s k) n := by
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n ∈ S₂
      · simp [hn, Set.indicator_of_mem]
      · have hn' : zeckSuffixClass (n + 2) ≠ 2 := hn
        simp [hn, hn', termP2, Set.indicator_of_notMem]
    rw [hind, tsum_subtype (s := S₂) (f := fun k ↦ termP2 s k)]
  have h2 : (∑' n : S₂, termP2 s n.1) = ∑' k : S₀, termP2 s (equivSuffixZeroToTwo k).1 :=
    (equivSuffixZeroToTwo.tsum_eq (fun n : S₂ ↦ termP2 s n.1)).symm
  have h3 : (∑' k : S₀, termP2 s (equivSuffixZeroToTwo k).1) =
      ∑' k : S₀, (beta : ℂ) ^ (-s) * termK0 s k.1 :=
    tsum_congr fun k ↦ termP2_tau0Pred s k.1 k.2
  have h4 : (∑' k : S₀, termK0 s k.1) = dirichletK 1 (beta / √5) 0 s := by
    have hind : (∑' k : ℕ, termK0 s k) = ∑' k : ℕ, S₀.indicator (fun j ↦ termK0 s j) k := by
      refine tsum_congr fun k ↦ ?_
      by_cases hk : k ∈ S₀
      · simp [hk, Set.indicator_of_mem]
      · have hk' : zeckSuffixClass (k + 1) ≠ 0 := hk
        simp [hk, hk', termK0, Set.indicator_of_notMem]
    rw [dirichletK_one_zero_eq_tsum, hind, tsum_subtype (s := S₀) (f := fun j ↦ termK0 s j)]
  rw [h1, h2, h3, tsum_mul_left, h4]

private lemma termP_eq_termP1_sub_termP2 (s : ℂ) (n : ℕ) :
    (seqR (n + 2) : ℂ) * (1 / (delta (n + 1) : ℂ) ^ s - 1 / (delta (n + 2) : ℂ) ^ s) =
      termP1 s n - termP2 s n := by
  have hlt := zeckSuffixClass_lt_three (n + 2)
  have hpos : 1 ≤ n + 2 := by omega
  dsimp [termP1, termP2]
  rcases Nat.lt_trichotomy (zeckSuffixClass (n + 2)) 1 with h0 | h1 | h2
  · have hd0 : zeckSuffixClass (n + 2) = 0 := by omega
    rw [seqR_eq_zero_of_zeckSuffixClass_eq_zero hpos hd0]
    simp [hd0]
  · rw [seqR_eq_one_of_zeckSuffixClass_eq_one hpos h1]
    simp [h1]
  · have hd2 : zeckSuffixClass (n + 2) = 2 := by omega
    rw [seqR_eq_neg_one_of_zeckSuffixClass_eq_two hpos hd2]
    simp [hd2]

/-- `dirichletP` converges absolutely on `{s | 0 < \mathrm{Re}(s)}`. -/
theorem summable_norm_dirichletP {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ ‖(seqR (n + 2) : ℂ) *
      (1 / (delta (n + 1) : ℂ) ^ s - 1 / (delta (n + 2) : ℂ) ^ s)‖) := by
  have h1 : Summable (fun n : ℕ ↦ ‖termP1 s n‖) :=
    (summable_norm_termK0 hs).congr fun n ↦ by rw [termP1_eq_termK0]
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h1.add (summable_norm_termP2 hs))
  rw [termP_eq_termP1_sub_termP2]
  exact norm_sub_le _ _

/-- Factorization `dirichletP s = (1 - β^{-s}) dirichletK 1 (β / √5) 0 s` on
`{s | 0 < \mathrm{Re}(s)}`. -/
theorem dirichletP_eq_mul_dirichletK {s : ℂ} (hs : 0 < s.re) :
    dirichletP s = (1 - (beta : ℂ) ^ (-s)) * dirichletK 1 (beta / √5) 0 s := by
  have h1 : Summable (fun n : ℕ ↦ termP1 s n) :=
    ((summable_norm_termK0 hs).of_norm).congr fun n ↦ by rw [termP1_eq_termK0]
  have h2 : Summable (fun n : ℕ ↦ termP2 s n) := (summable_norm_termP2 hs).of_norm
  rw [dirichletP_def]
  simp_rw [termP_eq_termP1_sub_termP2]
  rw [h1.tsum_sub h2]
  have hts1 : (∑' n : ℕ, termP1 s n) = dirichletK 1 (beta / √5) 0 s := by
    simp_rw [termP1_eq_termK0]
    exact (dirichletK_one_zero_eq_tsum s).symm
  rw [hts1, tsum_termP2 s]
  ring

/-- `meroP` is meromorphic across the entire complex plane `ℂ`. -/
theorem meromorphic_meroP : Meromorphic meroP := by
  intro z
  have hd : Differentiable ℂ (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w)) :=
    (differentiable_const 1).sub
      (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr beta_ne_zero)))
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w)) z :=
    DifferentiableOn.analyticOnNhd hd.differentiableOn isOpen_univ z (mem_univ z)
  exact h1.meromorphicAt.mul ((meromorphicNFOn_meroK 1 (beta / √5) 0 (mem_univ z)).meromorphicAt)

/-- `meroP` is meromorphic on `univ : Set ℂ`. -/
theorem meromorphicOn_meroP : MeromorphicOn meroP univ :=
  meromorphicOn_univ.mpr meromorphic_meroP

/-- `meroP` agrees with `dirichletP` on `{s | 0 < \mathrm{Re}(s)}`. -/
theorem meroP_eqOn_dirichletP : EqOn meroP dirichletP {s : ℂ | 0 < s.re} := by
  intro s hs
  have hK := (continuation_meroK (a := 1) (b := beta / √5) one_ne_zero
    (by simpa using abs_beta_div_sqrt_five_le_one) (by omega : 0 ≤ 3)).2 hs
  rw [meroP_def, hK, dirichletP_eq_mul_dirichletK hs]

/-- `meroP` is analytic on `{s | 0 < \mathrm{Re}(s)}`. -/
theorem analyticOnNhd_meroP_pos_re : AnalyticOnNhd ℂ meroP {s : ℂ | 0 < s.re} := by
  intro s hs
  have hK := analyticOnNhd_dirichletK_pos_re (a := 1) (b := beta / √5) one_ne_zero
    (by simpa using abs_beta_div_sqrt_five_le_one) (by omega : 0 ≤ 3) s hs
  have hd : Differentiable ℂ (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w)) :=
    (differentiable_const 1).sub
      (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr beta_ne_zero)))
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w)) s :=
    DifferentiableOn.analyticOnNhd hd.differentiableOn isOpen_univ s (mem_univ s)
  have hev : meroP =ᶠ[𝓝 s] fun w : ℂ ↦ (1 - (beta : ℂ) ^ (-w)) * dirichletK 1 (beta / √5) 0 w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    rw [meroP_eqOn_dirichletP hw, dirichletP_eq_mul_dirichletK hw]
  exact (h1.mul hK).congr hev.symm

/-- `meroP` is analytic at `s = 0`. -/
theorem analyticAt_meroP_zero : AnalyticAt ℂ meroP 0 := by
  have hK := analyticAt_meroK_zero (a := 1) (b := beta / √5) one_ne_zero
    (by simpa using abs_beta_div_sqrt_five_le_one) (by omega : 0 ≤ 3)
  have hd : Differentiable ℂ (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w)) :=
    (differentiable_const 1).sub
      (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr beta_ne_zero)))
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w)) 0 :=
    DifferentiableOn.analyticOnNhd hd.differentiableOn isOpen_univ 0 (mem_univ 0)
  exact h1.mul hK

/-- `meroP 0 = 0`. -/
theorem meroP_zero : meroP 0 = 0 := by
  simp [meroP_def]

private lemma hasDerivAt_one_sub_beta_cpow_neg (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w)) ((Real.log beta : ℂ) * (beta : ℂ) ^ (-s)) s := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hlog : Complex.log (beta : ℂ) = (Real.log beta : ℂ) :=
    (Complex.ofReal_log beta_pos.le).symm
  have h1 : HasDerivAt (fun w : ℂ ↦ -w) (-1) s := (hasDerivAt_id s).neg
  have h2 : HasDerivAt (fun z : ℂ ↦ (beta : ℂ) ^ z)
      ((beta : ℂ) ^ (-s) * Complex.log (beta : ℂ)) (-s) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (-s)).const_cpow (.inl hb0)
  have h3 := (h2.comp s h1).const_sub 1
  have hval : -(↑beta ^ (-s) * Complex.log (beta : ℂ) * -1) =
      (Real.log beta : ℂ) * (beta : ℂ) ^ (-s) := by
    rw [hlog]; ring
  simpa only [Function.comp_def, hval] using h3

/-- Derivative of `meroP` at `0` in `HasDerivAt` form: `ln(β) (β - 1) / √5`. -/
theorem hasDerivAt_meroP_zero :
    HasDerivAt meroP ((Real.log beta : ℂ) * (((beta - 1) / √5 : ℝ) : ℂ)) 0 := by
  have hK_an := analyticAt_meroK_zero (a := 1) (b := beta / √5) one_ne_zero
    (by simpa using abs_beta_div_sqrt_five_le_one) (by omega : 0 ≤ 3)
  have hK0 := meroK_zero_apply_zero (a := 1) (b := beta / √5) one_ne_zero
    (by simpa using abs_beta_div_sqrt_five_le_one)
  have hmul := (hasDerivAt_one_sub_beta_cpow_neg 0).mul hK_an.differentiableAt.hasDerivAt
  have hreal : (beta / √5 / 1) * (1 - beta⁻¹) = (beta - 1) / √5 := by
    have hb0 : beta ≠ 0 := beta_ne_zero
    have hbsq : beta ^ 2 = beta + 1 := beta_sq
    field_simp [hb0]
  have hval :
      (Real.log beta : ℂ) * (beta : ℂ) ^ (-(0 : ℂ)) * meroK 1 (beta / √5) 0 0 +
          (1 - (beta : ℂ) ^ (-(0 : ℂ))) * deriv (meroK 1 (beta / √5) 0) 0 =
        (Real.log beta : ℂ) * (((beta - 1) / √5 : ℝ) : ℂ) := by
    rw [neg_zero, Complex.cpow_zero, mul_one, sub_self, zero_mul, add_zero, hK0, ← hreal]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv]
  rw [hval] at hmul
  exact hmul

/-- Derivative of `meroP` at `0`: `deriv meroP 0 = ln(β) (β - 1) / √5`. -/
theorem deriv_meroP_zero :
    deriv meroP 0 = (Real.log beta : ℂ) * (((beta - 1) / √5 : ℝ) : ℂ) :=
  hasDerivAt_meroP_zero.deriv

/-! ### 3. Equation (17), Proposition 8, Corollary 3, and Proposition 9 -/

private lemma tsum_termP1_eq_dirichletG_sub_dirichletI {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, termP1 s n) = dirichletG s - dirichletI s := by
  have hG1 : dirichletG s =
      ∑' n : ℕ, if zeckSuffixClass (n + 2) = 1 then 1 / (delta (n + 1) : ℂ) ^ s else 0 := by
    rw [dirichletG_def]
    refine tsum_congr fun n ↦ ?_
    have hiff := zeckSuffixClass_succ_eq_one_iff (Nat.succ_pos n)
    by_cases hd0 : zeckSuffixClass (n + 1) = 0
    · simp [hd0, hiff.mpr hd0]
    · simp [hd0, mt hiff.mp hd0]
  have hI1 : dirichletI s =
      ∑' n : ℕ, if zeckSuffixClass (n + 2) = 1 then 1 / (delta (n + 2) : ℂ) ^ s else 0 := by
    rw [dirichletI_def, (summable_dirichletI hs).tsum_eq_zero_add]
    simp [zeckSuffixClass_one]
  have hsG : Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 2) = 1 then 1 / (delta (n + 1) : ℂ) ^ s else 0) := by
    refine (summable_dirichletG hs).congr fun n ↦ ?_
    have hiff := zeckSuffixClass_succ_eq_one_iff (Nat.succ_pos n)
    by_cases hd0 : zeckSuffixClass (n + 1) = 0
    · simp [hd0, hiff.mpr hd0]
    · simp [hd0, mt hiff.mp hd0]
  have hsI : Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 2) = 1 then 1 / (delta (n + 2) : ℂ) ^ s else 0) :=
    (summable_dirichletI hs).comp_injective (add_left_injective 1)
  rw [hG1, hI1, ← hsG.tsum_sub hsI]
  refine tsum_congr fun n ↦ ?_
  dsimp [termP1]
  split_ifs <;> simp

private lemma tsum_termP2_eq_mul_dirichletG_sub_dirichletJ {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, termP2 s n) = (beta : ℂ) ^ (-s) * dirichletG s - dirichletJ s := by
  let S₀ : Set ℕ := {k : ℕ | zeckSuffixClass (k + 1) = 0}
  let S₂ : Set ℕ := {n : ℕ | zeckSuffixClass (n + 2) = 2}
  have h1 : (∑' n : ℕ, if zeckSuffixClass (n + 2) = 2 then 1 / (delta (n + 1) : ℂ) ^ s else 0) =
      (beta : ℂ) ^ (-s) * dirichletG s := by
    have ha : (∑' n : ℕ, if zeckSuffixClass (n + 2) = 2 then 1 / (delta (n + 1) : ℂ) ^ s else 0) =
        ∑' n : S₂, 1 / (delta (n.1 + 1) : ℂ) ^ s := by
      have hind :
          (∑' n : ℕ, if zeckSuffixClass (n + 2) = 2 then 1 / (delta (n + 1) : ℂ) ^ s else 0) =
            ∑' n : ℕ, S₂.indicator (fun m ↦ 1 / (delta (m + 1) : ℂ) ^ s) n := by
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n ∈ S₂
        · have hn' : zeckSuffixClass (n + 2) = 2 := hn
          simp [hn, hn', Set.indicator_of_mem]
        · have hn' : zeckSuffixClass (n + 2) ≠ 2 := hn
          simp [hn, hn', Set.indicator_of_notMem]
      rw [hind, tsum_subtype (s := S₂) (f := fun m : ℕ ↦ 1 / (delta (m + 1) : ℂ) ^ s)]
    have hb : (∑' n : S₂, 1 / (delta (n.1 + 1) : ℂ) ^ s) =
        ∑' k : S₀, (beta : ℂ) ^ (-s) * (1 / (delta (k.1 + 1) : ℂ) ^ s) := by
      refine (equivSuffixZeroToTwo.tsum_eq
        (fun n : {n : ℕ // zeckSuffixClass (n + 2) = 2} ↦
          1 / (delta (n.1 + 1) : ℂ) ^ s)).symm.trans ?_
      refine tsum_congr fun k ↦ ?_
      rw [equivSuffixZeroToTwo_apply, tau0Pred_add_one, delta_tau0, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg beta_pos.le (delta_succ_pos k.1).le,
        one_div, one_div, mul_inv, ← Complex.cpow_neg]
    have hc : (∑' k : S₀, 1 / (delta (k.1 + 1) : ℂ) ^ s) = dirichletG s := by
      have hind : dirichletG s =
          ∑' k : ℕ, S₀.indicator (fun m ↦ 1 / (delta (m + 1) : ℂ) ^ s) k := by
        rw [dirichletG_def]
        refine tsum_congr fun k ↦ ?_
        by_cases hk : k ∈ S₀
        · have hk' : zeckSuffixClass (k + 1) = 0 := hk
          simp [hk, hk', Set.indicator_of_mem]
        · have hk' : zeckSuffixClass (k + 1) ≠ 0 := hk
          simp [hk, hk', Set.indicator_of_notMem]
      rw [hind, tsum_subtype (s := S₀) (f := fun m : ℕ ↦ 1 / (delta (m + 1) : ℂ) ^ s)]
    rw [ha, hb, tsum_mul_left, hc]
  have h2 : (∑' n : ℕ, if zeckSuffixClass (n + 2) = 2 then 1 / (delta (n + 2) : ℂ) ^ s else 0) =
      dirichletJ s := by
    rw [dirichletJ_def, (summable_dirichletJ hs).tsum_eq_zero_add]
    simp [zeckSuffixClass_one]
  have hs1 : Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 2) = 2 then 1 / (delta (n + 1) : ℂ) ^ s else 0) := by
    refine .of_norm_bounded (summable_norm_dirichletF hs) fun n ↦ ?_
    split_ifs <;> simp
  have hs2 : Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 2) = 2 then 1 / (delta (n + 2) : ℂ) ^ s else 0) :=
    (summable_dirichletJ hs).comp_injective (add_left_injective 1)
  rw [← h1, ← h2, ← hs1.tsum_sub hs2]
  refine tsum_congr fun n ↦ ?_
  dsimp [termP2]
  split_ifs <;> simp

/-- Rational-exponential relation `dirichletP s = ((1 - β^{-s} - β^{-2s}) / (1 + β^{-s})) G(s)`
on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem dirichletP_eq_mul_dirichletG {s : ℂ} (hs : 1 < s.re) :
    dirichletP s =
      ((1 - (beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-2 * s)) / (1 + (beta : ℂ) ^ (-s))) *
        dirichletG s := by
  have hs0 : 0 < s.re := by linarith
  have h1 : Summable (fun n : ℕ ↦ termP1 s n) :=
    ((summable_norm_termK0 hs0).of_norm).congr fun n ↦ by rw [termP1_eq_termK0]
  have h2 : Summable (fun n : ℕ ↦ termP2 s n) := (summable_norm_termP2 hs0).of_norm
  rw [dirichletP_def]
  simp_rw [termP_eq_termP1_sub_termP2]
  rw [h1.tsum_sub h2, tsum_termP1_eq_dirichletG_sub_dirichletI hs,
    tsum_termP2_eq_mul_dirichletG_sub_dirichletJ hs, dirichletI_eq_mul_dirichletG hs,
    dirichletJ_eq_mul_dirichletG hs]
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hb_split : (beta : ℂ) ^ (-2 * s) = ((beta : ℂ) ^ (-s)) ^ 2 := by
    rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  have hnorm1 : ‖(beta : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos beta_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_beta (by simp; linarith)
  have hne_sub : 1 - (beta : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have heq : (beta : ℂ) ^ (-s) = 1 := by linear_combination -h0
    rw [heq, norm_one] at hnorm1
    linarith
  have hne_add : 1 + (beta : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have heq : (beta : ℂ) ^ (-s) = -1 := by linear_combination h0
    rw [heq, norm_neg, norm_one] at hnorm1
    linarith
  have hne_two : 1 - (beta : ℂ) ^ (-2 * s) ≠ 0 := by
    rw [hb_split]
    intro h0
    have hfac : (1 - (beta : ℂ) ^ (-s)) * (1 + (beta : ℂ) ^ (-s)) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact hne_sub ha
    · exact hne_add hb
  rw [hb_split] at hne_two ⊢
  field_simp [hne_sub, hne_add, hne_two]
  ring

private lemma isPreconnected_pos_re_sdiff_one :
    IsPreconnected ({w : ℂ | 0 < w.re} \ ({1} : Set ℂ)) := by
  let reL : ℂ →ₗ[ℝ] ℝ :=
    { toFun := Complex.re, map_add' := Complex.add_re, map_smul' := fun r z ↦ by simp }
  let imL : ℂ →ₗ[ℝ] ℝ :=
    { toFun := Complex.im, map_add' := Complex.add_im, map_smul' := fun r z ↦ by simp }
  let H₁ : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 1}
  let H₂ : Set ℂ := {w : ℂ | 1 < w.re}
  let H₃ : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w : ℂ | 0 < w.im}
  let H₄ : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w : ℂ | w.im < 0}
  have hp1 : IsPreconnected H₁ :=
    ((convex_halfSpace_gt reL.isLinear 0).inter (convex_halfSpace_lt reL.isLinear 1)).isPreconnected
  have hp2 : IsPreconnected H₂ := (convex_halfSpace_gt reL.isLinear 1).isPreconnected
  have hp3 : IsPreconnected H₃ :=
    ((convex_halfSpace_gt reL.isLinear 0).inter (convex_halfSpace_gt imL.isLinear 0)).isPreconnected
  have hp4 : IsPreconnected H₄ :=
    ((convex_halfSpace_gt reL.isLinear 0).inter (convex_halfSpace_lt imL.isLinear 0)).isPreconnected
  have hm1 : (1 : ℂ) / 2 + Complex.I ∈ H₁ := by
    simp only [H₁, mem_inter_iff, mem_ofPred_eq, Complex.add_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.I_re, add_zero]
    norm_num
  have hm3a : (1 : ℂ) / 2 + Complex.I ∈ H₃ := by
    simp only [H₃, mem_inter_iff, mem_ofPred_eq, Complex.add_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.I_re, Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
      Complex.I_im]
    norm_num
  have hm3b : (2 : ℂ) + Complex.I ∈ H₃ := by
    simp only [H₃, mem_inter_iff, mem_ofPred_eq, Complex.add_re, Complex.re_ofNat, Complex.I_re,
      Complex.add_im, Complex.im_ofNat, Complex.I_im]
    norm_num
  have hm2 : (2 : ℂ) + Complex.I ∈ H₂ := by
    simp only [H₂, mem_ofPred_eq, Complex.add_re, Complex.re_ofNat, Complex.I_re]
    norm_num
  have hm4 : (1 : ℂ) / 2 - Complex.I ∈ H₄ := by
    simp only [H₄, mem_inter_iff, mem_ofPred_eq, Complex.sub_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.I_re, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
      Complex.I_im]
    norm_num
  have hm1' : (1 : ℂ) / 2 - Complex.I ∈ H₁ := by
    simp only [H₁, mem_inter_iff, mem_ofPred_eq, Complex.sub_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.I_re, sub_zero]
    norm_num
  have hp13 : IsPreconnected (H₁ ∪ H₃) :=
    IsPreconnected.union ((1 : ℂ) / 2 + Complex.I) hm1 hm3a hp1 hp3
  have hp132 : IsPreconnected ((H₁ ∪ H₃) ∪ H₂) :=
    IsPreconnected.union ((2 : ℂ) + Complex.I) (Or.inr hm3b) hm2 hp13 hp2
  have hp1324 : IsPreconnected (((H₁ ∪ H₃) ∪ H₂) ∪ H₄) :=
    IsPreconnected.union ((1 : ℂ) / 2 - Complex.I) (Or.inl (Or.inl hm1')) hm4 hp132 hp4
  have hunion : (((H₁ ∪ H₃) ∪ H₂) ∪ H₄) = ({w : ℂ | 0 < w.re} \ ({1} : Set ℂ)) := by
    ext w
    simp only [H₁, H₂, H₃, H₄, mem_union, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff,
      mem_singleton_iff, Complex.ext_iff, Complex.one_re, Complex.one_im]
    constructor
    · rintro (((⟨h0, hlt⟩ | ⟨h0, him⟩) | hgt) | ⟨h0, him⟩)
      · exact ⟨h0, fun h ↦ by linarith [h.1]⟩
      · exact ⟨h0, fun h ↦ by linarith [h.2]⟩
      · exact ⟨by linarith, fun h ↦ by linarith [h.1]⟩
      · exact ⟨h0, fun h ↦ by linarith [h.2]⟩
    · rintro ⟨h0, hne⟩
      rcases lt_trichotomy w.re 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨h0, hlt⟩))
      · have him : w.im ≠ 0 := fun h ↦ hne ⟨heq, h⟩
        rcases lt_trichotomy w.im 0 with him_lt | him_eq | him_gt
        · exact Or.inr ⟨h0, him_lt⟩
        · exact False.elim (him him_eq)
        · exact Or.inl (Or.inl (Or.inr ⟨h0, him_gt⟩))
      · exact Or.inl (Or.inr hgt)
  rwa [hunion] at hp1324

private lemma one_add_beta_cpow_neg_ne_zero {w : ℂ} (hw : 0 < w.re) :
    1 + (beta : ℂ) ^ (-w) ≠ 0 := by
  have hnorm : ‖(beta : ℂ) ^ (-w)‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos beta_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_beta (by simp; linarith)
  intro h0
  have heq : (beta : ℂ) ^ (-w) = -1 := by linear_combination h0
  rw [heq, norm_neg, norm_one] at hnorm
  linarith

private lemma meroP_eq_mul_meroG_of_ne_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    meroP s =
      ((1 - (beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-2 * s)) / (1 + (beta : ℂ) ^ (-s))) *
        meroG s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re} \ ({1} : Set ℂ)
  let rhs : ℂ → ℂ := fun w ↦
    ((1 - (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-2 * w)) / (1 + (beta : ℂ) ^ (-w))) * meroG w
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hd_num : Differentiable ℂ (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-2 * w)) :=
    ((differentiable_const 1).sub
      (differentiable_id.neg.const_cpow (.inl hb0))).sub
      ((differentiable_id.const_mul (-2)).const_cpow (.inl hb0))
  have hd_den : Differentiable ℂ (fun w : ℂ ↦ 1 + (beta : ℂ) ^ (-w)) :=
    (differentiable_const 1).add (differentiable_id.neg.const_cpow (.inl hb0))
  have han_rhs : AnalyticOnNhd ℂ rhs U := by
    intro w hw
    have hw0 : 0 < w.re := by
      simp only [U, Set.mem_sdiff, mem_ofPred_eq] at hw
      exact hw.1
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - (beta : ℂ) ^ (-z) - (beta : ℂ) ^ (-2 * z)) w :=
      DifferentiableOn.analyticOnNhd hd_num.differentiableOn isOpen_univ w (mem_univ w)
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ 1 + (beta : ℂ) ^ (-z)) w :=
      DifferentiableOn.analyticOnNhd hd_den.differentiableOn isOpen_univ w (mem_univ w)
    exact (h1.div h2 (one_add_beta_cpow_neg_ne_zero hw0)).mul (analyticOnNhd_meroG_pos_re w hw)
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), meroP w = rhs w := by
    have hopen : IsOpen ({w : ℂ | 1 < w.re} : Set ℂ) :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : ({w : ℂ | 1 < w.re} : Set ℂ) ∈ 𝓝 (2 : ℂ) :=
      hopen.mem_nhds (by simp)
    have hnhds : ({w : ℂ | 1 < w.re} : Set ℂ) ∈ 𝓝[≠] (2 : ℂ) :=
      nhdsWithin_le_nhds hmem
    refine Frequently.mono (Filter.eventually_mem_set.mpr hnhds).frequently fun w hw ↦ ?_
    have hw1 : 1 < w.re := hw
    have hw0 : 0 < w.re := by linarith
    dsimp only [rhs]
    rw [meroP_eqOn_dirichletP hw0, meroG_eqOn_dirichletG hw1, dirichletP_eq_mul_dirichletG hw1]
  have h2U : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_sdiff, mem_ofPred_eq, Complex.re_ofNat, mem_singleton_iff]
    exact ⟨by norm_num, by norm_num⟩
  have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun w hw ↦ by
      simp only [U, Set.mem_sdiff, mem_ofPred_eq] at hw
      exact analyticOnNhd_meroP_pos_re w hw.1)
    han_rhs isPreconnected_pos_re_sdiff_one h2U hfreq
  exact heqOn ⟨hs, hs1⟩

private lemma hasDerivAt_numP_one :
    HasDerivAt (fun w : ℂ ↦ 1 - (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-2 * w))
      ((Real.log beta : ℂ) * ((beta : ℂ)⁻¹ + 2 * ((beta : ℂ)⁻¹) ^ 2)) 1 := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hlog : Complex.log (beta : ℂ) = (Real.log beta : ℂ) :=
    (Complex.ofReal_log beta_pos.le).symm
  have hd1 : HasDerivAt (fun w : ℂ ↦ -w) (-1) 1 := (hasDerivAt_id (1 : ℂ)).neg
  have hc1 : HasDerivAt (fun z : ℂ ↦ (beta : ℂ) ^ z)
      ((beta : ℂ) ^ (-(1 : ℂ)) * Complex.log (beta : ℂ)) (-(1 : ℂ)) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (-(1 : ℂ))).const_cpow (.inl hb0)
  have hd2 : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_mul (-2 : ℂ)
  have hc2 : HasDerivAt (fun z : ℂ ↦ (beta : ℂ) ^ z)
      ((beta : ℂ) ^ (-2 * (1 : ℂ)) * Complex.log (beta : ℂ)) (-2 * (1 : ℂ)) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (-2 * (1 : ℂ))).const_cpow (.inl hb0)
  have hcomb := ((hc1.comp 1 hd1).const_sub 1).sub (hc2.comp 1 hd2)
  have hpow1 : (beta : ℂ) ^ (-(1 : ℂ)) = (beta : ℂ)⁻¹ := Complex.cpow_neg_one _
  have hpow2 : (beta : ℂ) ^ (-2 * (1 : ℂ)) = ((beta : ℂ)⁻¹) ^ 2 := by
    have : (-2 * (1 : ℂ)) = -(2 : ℕ) := by norm_num
    rw [this, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
  have hval :
      -(↑beta ^ (-(1 : ℂ)) * Complex.log (beta : ℂ) * -1) -
          ↑beta ^ (-2 * (1 : ℂ)) * Complex.log (beta : ℂ) * -2 =
        (Real.log beta : ℂ) * ((beta : ℂ)⁻¹ + 2 * ((beta : ℂ)⁻¹) ^ 2) := by
    rw [hlog, hpow1, hpow2]
    ring
  rw [hval] at hcomb
  convert hcomb using 1
  rfl

private lemma beta_add_two_eq_sqrt_five_mul_beta : beta + 2 = √5 * beta := by
  have hbsq : beta ^ 2 = beta + 1 := beta_sq
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : (beta + 2) ^ 2 = (√5 * beta) ^ 2 := by
    calc (beta + 2) ^ 2 = beta ^ 2 + 4 * beta + 4 := by ring
      _ = (beta + 1) + 4 * beta + 4 := by rw [hbsq]
      _ = 5 * (beta + 1) := by ring
      _ = 5 * beta ^ 2 := by rw [← hbsq]
      _ = (√5) ^ 2 * beta ^ 2 := by rw [h5sq]
      _ = (√5 * beta) ^ 2 := by ring
  have hpos1 : 0 ≤ beta + 2 := by linarith [beta_pos]
  have hpos2 : 0 ≤ √5 * beta := by positivity
  nlinarith

private lemma meroP_one_factor_real :
    ((beta⁻¹ + 2 * beta⁻¹ ^ 2) / (1 + beta⁻¹)) * (1 - beta⁻¹) = √5 / beta ^ 4 := by
  have hb0 : beta ≠ 0 := beta_ne_zero
  have hbsq : beta ^ 2 = beta + 1 := beta_sq
  have h1 : 1 + beta⁻¹ = beta := by
    have hmul : (1 + beta⁻¹) * beta = beta * beta := by
      rw [add_mul, one_mul, inv_mul_cancel₀ hb0, ← sq, hbsq]
    exact mul_right_cancel₀ hb0 hmul
  have h2 : 1 - beta⁻¹ = beta⁻¹ ^ 2 := by
    linarith [inv_beta_add_inv_beta_sq]
  have h3 : beta⁻¹ + 2 * beta⁻¹ ^ 2 = (√5 * beta) / beta ^ 2 := by
    rw [← beta_add_two_eq_sqrt_five_mul_beta]
    field_simp [hb0]
  rw [h1, h2, h3]
  field_simp [hb0]

/-- Evaluation of `meroP` at `s = 1`: `P(1) = (√5 / β^4) ln β`. -/
theorem meroP_one :
    meroP 1 = (Real.log beta : ℂ) * ((√5 / beta ^ 4 : ℝ) : ℂ) := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have h1_sub : 1 - (beta : ℂ) ^ (-(1 : ℂ)) - (beta : ℂ) ^ (-2 * (1 : ℂ)) = 0 := by
    have hpow1 : (beta : ℂ) ^ (-(1 : ℂ)) = (beta : ℂ)⁻¹ := Complex.cpow_neg_one _
    have hpow2 : (beta : ℂ) ^ (-2 * (1 : ℂ)) = ((beta : ℂ)⁻¹) ^ 2 := by
      have : (-2 * (1 : ℂ)) = -(2 : ℕ) := by norm_num
      rw [this, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
    rw [hpow1, hpow2]
    have hinv : (beta : ℂ)⁻¹ + ((beta : ℂ)⁻¹) ^ 2 = 1 := by exact_mod_cast inv_beta_add_inv_beta_sq
    linear_combination -hinv
  have hslope : Tendsto
      (fun w : ℂ ↦ (1 - (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-2 * w)) / (w - 1))
      (𝓝[≠] (1 : ℂ))
      (𝓝 ((Real.log beta : ℂ) * ((beta : ℂ)⁻¹ + 2 * ((beta : ℂ)⁻¹) ^ 2))) := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_numP_one
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    rw [slope_def_field, h1_sub, sub_zero]
  have hden_cont : Continuous (fun w : ℂ ↦ 1 + (beta : ℂ) ^ (-w)) :=
    continuous_const.add (continuous_id.neg.const_cpow (.inl hb0))
  have hden_lim : Tendsto (fun w : ℂ ↦ 1 + (beta : ℂ) ^ (-w))
      (𝓝[≠] (1 : ℂ)) (𝓝 (1 + (beta : ℂ)⁻¹)) := by
    have hc : Tendsto (fun w : ℂ ↦ 1 + (beta : ℂ) ^ (-w))
        (𝓝[≠] (1 : ℂ)) (𝓝 (1 + (beta : ℂ) ^ (-(1 : ℂ)))) :=
      (hden_cont.continuousAt (x := (1 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
    rwa [Complex.cpow_neg_one] at hc
  have hden_ne : 1 + (beta : ℂ)⁻¹ ≠ 0 := by
    simpa [Complex.cpow_neg_one] using one_add_beta_cpow_neg_ne_zero (w := 1) (by simp)
  have hprod : Tendsto
      (fun w : ℂ ↦
        ((1 - (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-2 * w)) / (w - 1)) /
          (1 + (beta : ℂ) ^ (-w)) * ((w - 1) * meroG w))
      (𝓝[≠] (1 : ℂ))
      (𝓝 ((((Real.log beta : ℂ) * ((beta : ℂ)⁻¹ + 2 * ((beta : ℂ)⁻¹) ^ 2)) /
        (1 + (beta : ℂ)⁻¹)) * (1 - (beta : ℂ)⁻¹))) :=
    (hslope.div hden_lim hden_ne).mul tendsto_sub_one_mul_meroG_one
  have hev : (fun w : ℂ ↦
        ((1 - (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-2 * w)) / (w - 1)) /
          (1 + (beta : ℂ) ^ (-w)) * ((w - 1) * meroG w)) =ᶠ[𝓝[≠] (1 : ℂ)] meroP := by
    have hopen : IsOpen ({w : ℂ | 0 < w.re} : Set ℂ) :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : ({w : ℂ | 0 < w.re} : Set ℂ) ∈ 𝓝[≠] (1 : ℂ) :=
      nhdsWithin_le_nhds (hopen.mem_nhds (by simp))
    filter_upwards [self_mem_nhdsWithin, hmem] with w (hw1 : w ≠ 1) (hw0 : 0 < w.re)
    have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    rw [meroP_eq_mul_meroG_of_ne_one hw0 hw1]
    field_simp [hsub, one_add_beta_cpow_neg_ne_zero hw0]
  have hlimP : Tendsto meroP (𝓝[≠] (1 : ℂ)) (𝓝 (meroP 1)) :=
    (analyticOnNhd_meroP_pos_re 1 (by simp)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
  have heq := tendsto_nhds_unique hlimP (hprod.congr' hev)
  have hcast :
      (((beta : ℂ)⁻¹ + 2 * ((beta : ℂ)⁻¹) ^ 2) / (1 + (beta : ℂ)⁻¹)) * (1 - (beta : ℂ)⁻¹) =
        ((√5 / beta ^ 4 : ℝ) : ℂ) := by
    rw [← meroP_one_factor_real]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [heq, mul_div_assoc, mul_assoc, hcast]

/-- The real difference series `∑_{n ≥ 2} r(n) (1 / δ(n - 1) - 1 / δ(n))` converges absolutely. -/
theorem summable_seqR_mul_inv_delta_sub :
    Summable (fun n : ℕ ↦ (seqR (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2))) := by
  have hC := (summable_norm_dirichletP (s := 1) (by simp)).of_norm
  have hre : Summable (fun n : ℕ ↦
      ((seqR (n + 2) : ℂ) *
        (1 / (delta (n + 1) : ℂ) ^ (1 : ℂ) - 1 / (delta (n + 2) : ℂ) ^ (1 : ℂ))).re) :=
    Complex.reCLM.summable hC
  refine hre.congr fun n ↦ ?_
  simp only [Complex.cpow_one]
  norm_cast

/-- Closed-form sum `∑_{n ≥ 2} r(n) (1 / δ(n - 1) - 1 / δ(n)) = (√5 / β^4) ln β`. -/
theorem tsum_seqR_mul_inv_delta_sub :
    (∑' n : ℕ, (seqR (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2))) =
      (√5 / beta ^ 4) * Real.log beta := by
  have h1 : dirichletP 1 = meroP 1 := (meroP_eqOn_dirichletP (x := 1) (by simp)).symm
  rw [dirichletP_def, meroP_one] at h1
  have hcast :
      (((∑' n : ℕ, (seqR (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2))) : ℝ) : ℂ) =
        (((√5 / beta ^ 4) * Real.log beta : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    convert h1 using 1
    · refine tsum_congr fun n ↦ ?_
      simp only [Complex.cpow_one]
      norm_cast
    · rw [Complex.ofReal_mul, mul_comm]
  exact Complex.ofReal_inj.mp hcast

/-- Unconditional convergence of `∑_{n ≥ 2} r(n) (1 / δ(n - 1) - 1 / δ(n))` to
`(√5 / β^4) ln β`. -/
theorem hasSum_seqR_mul_inv_delta_sub :
    HasSum (fun n : ℕ ↦ (seqR (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2)))
      ((√5 / beta ^ 4) * Real.log beta) :=
  tsum_seqR_mul_inv_delta_sub ▸ summable_seqR_mul_inv_delta_sub.hasSum

private noncomputable def termD1Real (n : ℕ) : ℝ :=
  if zeckSuffixClass (n + 1) = 1 then 1 / delta n - 1 / delta (n + 1) else 0

private noncomputable def termD2Real (n : ℕ) : ℝ :=
  if zeckSuffixClass (n + 1) = 2 then 1 / delta n - 1 / delta (n + 1) else 0

/-- The series `∑_{n ≥ 1, d(n) = 1} (1 / δ(n - 1) - 1 / δ(n))` converges. -/
theorem summable_inv_delta_sub_of_zeckSuffixClass_one :
    Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 1) = 1 then 1 / delta n - 1 / delta (n + 1) else 0) := by
  have hC : Summable (fun n : ℕ ↦ termP1 1 n) :=
    ((summable_norm_termK0 (s := 1) (by simp)).of_norm).congr fun n ↦ by rw [termP1_eq_termK0]
  have hre : Summable (fun n : ℕ ↦ (termP1 1 n).re) := Complex.reCLM.summable hC
  have hshift : Summable (fun n : ℕ ↦ termD1Real (n + 1)) := by
    refine hre.congr fun n ↦ ?_
    dsimp [termP1, termD1Real]
    split_ifs <;> simp
  exact (summable_nat_add_iff 1).mp hshift

/-- The series `∑_{n ≥ 1, d(n) = 2} (1 / δ(n - 1) - 1 / δ(n))` converges. -/
theorem summable_inv_delta_sub_of_zeckSuffixClass_two :
    Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 1) = 2 then 1 / delta n - 1 / delta (n + 1) else 0) := by
  have hC : Summable (fun n : ℕ ↦ termP2 1 n) :=
    (summable_norm_termP2 (s := 1) (by simp)).of_norm
  have hre : Summable (fun n : ℕ ↦ (termP2 1 n).re) := Complex.reCLM.summable hC
  have hshift : Summable (fun n : ℕ ↦ termD2Real (n + 1)) := by
    refine hre.congr fun n ↦ ?_
    dsimp [termP2, termD2Real]
    split_ifs <;> simp
  exact (summable_nat_add_iff 1).mp hshift

private lemma tsum_termD1_and_termD2 :
    (∑' n : ℕ, termD1Real n) = (√5 / beta ^ 2) * Real.log beta ∧
      (∑' n : ℕ, termD2Real n) = (√5 / beta ^ 3) * Real.log beta := by
  have h0_1 : termD1Real 0 = 0 := by simp [termD1Real, zeckSuffixClass_one]
  have h0_2 : termD2Real 0 = 0 := by simp [termD2Real, zeckSuffixClass_one]
  have hs1 : Summable termD1Real := summable_inv_delta_sub_of_zeckSuffixClass_one
  have hs2 : Summable termD2Real := summable_inv_delta_sub_of_zeckSuffixClass_two
  have hts1 : (∑' n : ℕ, termD1Real n) = ∑' n : ℕ, termD1Real (n + 1) := by
    rw [hs1.tsum_eq_zero_add, h0_1, zero_add]
  have hts2 : (∑' n : ℕ, termD2Real n) = ∑' n : ℕ, termD2Real (n + 1) := by
    rw [hs2.tsum_eq_zero_add, h0_2, zero_add]
  have hP1 : (∑' n : ℕ, termP1 1 n) = ((∑' n : ℕ, termD1Real n : ℝ) : ℂ) := by
    rw [hts1, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp [termP1, termD1Real]
    split_ifs <;> simp
  have hP2 : (∑' n : ℕ, termP2 1 n) = ((∑' n : ℕ, termD2Real n : ℝ) : ℂ) := by
    rw [hts2, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp [termP2, termD2Real]
    split_ifs <;> simp
  have hratioC : (∑' n : ℕ, termP2 1 n) = (beta : ℂ)⁻¹ * ∑' n : ℕ, termP1 1 n := by
    rw [tsum_termP2 1, Complex.cpow_neg_one]
    congr 1
    simp_rw [termP1_eq_termK0]
    exact dirichletK_one_zero_eq_tsum 1
  rw [hP1, hP2] at hratioC
  have hratio : (∑' n : ℕ, termD2Real n) = beta⁻¹ * ∑' n : ℕ, termD1Real n := by
    exact Complex.ofReal_inj.mp (by simpa using hratioC)
  have hdiff : (∑' n : ℕ, termD1Real n) - (∑' n : ℕ, termD2Real n) =
      (√5 / beta ^ 4) * Real.log beta := by
    rw [← tsum_seqR_mul_inv_delta_sub, hts1, hts2,
      ← ((summable_nat_add_iff 1).mpr hs1).tsum_sub ((summable_nat_add_iff 1).mpr hs2)]
    refine tsum_congr fun n ↦ ?_
    have hlt := zeckSuffixClass_lt_three (n + 2)
    have hpos : 1 ≤ n + 2 := by omega
    dsimp [termD1Real, termD2Real]
    rcases Nat.lt_trichotomy (zeckSuffixClass (n + 2)) 1 with h0 | h1 | h2
    · have hd0 : zeckSuffixClass (n + 2) = 0 := by omega
      rw [seqR_eq_zero_of_zeckSuffixClass_eq_zero hpos hd0]
      simp only [Nat.add_assoc, Nat.reduceAdd, hd0, zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat,
        Int.cast_zero, zero_mul, sub_self]
    · rw [seqR_eq_one_of_zeckSuffixClass_eq_one hpos h1]
      simp only [Nat.add_assoc, Nat.reduceAdd, h1, ↓reduceIte, OfNat.one_ne_ofNat, Int.cast_one,
        one_mul, sub_zero]
    · have hd2 : zeckSuffixClass (n + 2) = 2 := by omega
      rw [seqR_eq_neg_one_of_zeckSuffixClass_eq_two hpos hd2]
      simp only [Nat.add_assoc, Nat.reduceAdd, hd2, OfNat.ofNat_ne_one, ↓reduceIte, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul, zero_sub]
  have hb0 : beta ≠ 0 := beta_ne_zero
  have hinv2 : 1 - beta⁻¹ = beta⁻¹ ^ 2 := by linarith [inv_beta_add_inv_beta_sq]
  have hS1 : (∑' n : ℕ, termD1Real n) = (√5 / beta ^ 2) * Real.log beta := by
    have hmul : (1 - beta⁻¹) * (∑' n : ℕ, termD1Real n) = (√5 / beta ^ 4) * Real.log beta := by
      linarith
    rw [hinv2] at hmul
    have hmul' := congrArg (fun x ↦ beta ^ 2 * x) hmul
    field_simp [hb0] at hmul' ⊢
    linarith
  have hS2 : (∑' n : ℕ, termD2Real n) = (√5 / beta ^ 3) * Real.log beta := by
    rw [hratio, hS1]
    field_simp [hb0]
  exact ⟨hS1, hS2⟩

/-- Closed-form sum `∑_{n ≥ 1, d(n) = 1} (1 / δ(n - 1) - 1 / δ(n)) = (√5 / β^2) ln β`. -/
theorem tsum_inv_delta_sub_of_zeckSuffixClass_one :
    (∑' n : ℕ,
      if zeckSuffixClass (n + 1) = 1 then 1 / delta n - 1 / delta (n + 1) else 0) =
      (√5 / beta ^ 2) * Real.log beta :=
  tsum_termD1_and_termD2.1

/-- Unconditional convergence of `∑_{n ≥ 1, d(n) = 1} (1 / δ(n - 1) - 1 / δ(n))` to
`(√5 / β^2) ln β`. -/
theorem hasSum_inv_delta_sub_of_zeckSuffixClass_one :
    HasSum (fun n : ℕ ↦
      if zeckSuffixClass (n + 1) = 1 then 1 / delta n - 1 / delta (n + 1) else 0)
      ((√5 / beta ^ 2) * Real.log beta) :=
  tsum_inv_delta_sub_of_zeckSuffixClass_one ▸ summable_inv_delta_sub_of_zeckSuffixClass_one.hasSum

/-- Closed-form sum `∑_{n ≥ 1, d(n) = 2} (1 / δ(n - 1) - 1 / δ(n)) = (√5 / β^3) ln β`. -/
theorem tsum_inv_delta_sub_of_zeckSuffixClass_two :
    (∑' n : ℕ,
      if zeckSuffixClass (n + 1) = 2 then 1 / delta n - 1 / delta (n + 1) else 0) =
      (√5 / beta ^ 3) * Real.log beta :=
  tsum_termD1_and_termD2.2

/-- Unconditional convergence of `∑_{n ≥ 1, d(n) = 2} (1 / δ(n - 1) - 1 / δ(n))` to
`(√5 / β^3) ln β`. -/
theorem hasSum_inv_delta_sub_of_zeckSuffixClass_two :
    HasSum (fun n : ℕ ↦
      if zeckSuffixClass (n + 1) = 2 then 1 / delta n - 1 / delta (n + 1) else 0)
      ((√5 / beta ^ 3) * Real.log beta) :=
  tsum_inv_delta_sub_of_zeckSuffixClass_two ▸ summable_inv_delta_sub_of_zeckSuffixClass_two.hasSum

/-- Telescoping reciprocal identity `∑_{n ≥ 2} (1 / δ(n - 1) - 1 / δ(n)) = √5 / β^2`. -/
theorem hasSum_inv_delta_succ_sub :
    HasSum (fun n : ℕ ↦ 1 / delta (n + 1) - 1 / delta (n + 2)) (√5 / beta ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, (1 / delta (n + 1) - 1 / delta (n + 2))) =
          1 / delta 1 - 1 / delta (N + 1) := by
      intro N
      simpa using (Finset.sum_range_sub' (fun n : ℕ ↦ 1 / delta (n + 1)) N)
    simp_rw [hsum]
    have h0 : Tendsto (fun N : ℕ ↦ 1 / delta (N + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_delta_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 : 1 / delta 1 = √5 / beta ^ 2 := by
      rw [delta_one, one_div_div]
    simpa [h1] using tendsto_const_nhds.sub h0
  · intro n
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (delta_succ_pos n)
      (strictMono_delta.monotone (by omega)))

/-- Discrepancy witness for Equation (23) (`arXiv:2106.05672v2`, line 508): the literal series
`∑_{n ≥ 2} (δ(n) - δ(n + 1))` diverges (`tsum` evaluates to `0`), whereas `δ(2) > 0`. -/
theorem eq23_false :
    delta 2 ≠ ∑' n : ℕ, (delta (n + 2) - delta (n + 3)) := by
  intro h
  have h2pos : 0 < delta 2 := delta_pos (by decide : 1 ≤ 2)
  by_cases hs : Summable (fun n : ℕ ↦ delta (n + 2) - delta (n + 3))
  · have hlim := hs.hasSum.tendsto_sum_nat
    have hsub : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, (delta (n + 2) - delta (n + 3))) = delta 2 - delta (N + 2) :=
      fun N ↦ by simpa using Finset.sum_range_sub' (fun n : ℕ ↦ delta (n + 2)) N
    simp_rw [hsub, ← h] at hlim
    have hdel0 : Tendsto (fun N : ℕ ↦ delta (N + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := delta 2)).sub hlim
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdel0.eventually (Iio_mem_nhds h2pos))
    have hlt : delta (N + 1 + 2) < delta 2 := hN (N + 1) (by omega)
    have hgt : delta 2 < delta (N + 1 + 2) := strictMono_delta (by omega)
    linarith
  · rw [tsum_eq_zero_of_not_summable hs] at h
    linarith

/-- The series `∑_{n ≥ 2} t(n) (1 / δ(n - 1) - 1 / δ(n))` converges. -/
theorem summable_seqT_mul_inv_delta_sub :
    Summable (fun n : ℕ ↦ (seqT (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2))) := by
  have hsub := hasSum_inv_delta_succ_sub.summable.sub summable_seqR_mul_inv_delta_sub
  refine hsub.congr fun n ↦ ?_
  have hT : (seqT (n + 2) : ℝ) = 1 - (seqR (n + 2) : ℝ) := by
    exact_mod_cast seqT_eq_one_sub_seqR (by omega : 1 ≤ n + 2)
  rw [hT]
  ring

/-- Closed-form sum `∑_{n ≥ 2} t(n) (1 / δ(n - 1) - 1 / δ(n)) = √5 / β^2 - (√5 / β^4) ln β`. -/
theorem tsum_seqT_mul_inv_delta_sub :
    (∑' n : ℕ, (seqT (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2))) =
      √5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta := by
  have hsub :
      (∑' n : ℕ, ((1 / delta (n + 1) - 1 / delta (n + 2)) -
        (seqR (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2)))) =
      (∑' n : ℕ, (1 / delta (n + 1) - 1 / delta (n + 2))) -
        (∑' n : ℕ, (seqR (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2))) :=
    hasSum_inv_delta_succ_sub.summable.tsum_sub summable_seqR_mul_inv_delta_sub
  have heq :
      (∑' n : ℕ, (seqT (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2))) =
      (∑' n : ℕ, ((1 / delta (n + 1) - 1 / delta (n + 2)) -
        (seqR (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2)))) := by
    refine tsum_congr fun n ↦ ?_
    have hT : (seqT (n + 2) : ℝ) = 1 - (seqR (n + 2) : ℝ) := by
      exact_mod_cast seqT_eq_one_sub_seqR (by omega : 1 ≤ n + 2)
    rw [hT]
    ring
  rw [heq, hsub, hasSum_inv_delta_succ_sub.tsum_eq, tsum_seqR_mul_inv_delta_sub]

/-- Unconditional convergence of `∑_{n ≥ 2} t(n) (1 / δ(n - 1) - 1 / δ(n))` to
`√5 / β^2 - (√5 / β^4) ln β`. -/
theorem hasSum_seqT_mul_inv_delta_sub :
    HasSum (fun n : ℕ ↦ (seqT (n + 2) : ℝ) * (1 / delta (n + 1) - 1 / delta (n + 2)))
      (√5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta) :=
  tsum_seqT_mul_inv_delta_sub ▸ summable_seqT_mul_inv_delta_sub.hasSum

end Papers.arxiv_2106_05672
