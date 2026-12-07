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

public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs
public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks
public import PaperLib.NumberTheory.ZetaDerivativeMoments.AnalyticBounds
public import PaperLib.NumberTheory.ZetaDerivativeMoments.GonekLandauPillar
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Preliminaries and Block Dirichlet Polynomials for Moments of $\zeta'(\rho)$

This module formalizes the Section 2 analytic preliminaries and Section 3.1 Harper–Kirila–Gao
block Dirichlet polynomial setup from Peng Gao's paper *Sharp lower bounds for moments of
$\zeta'(\rho)$* (`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`, Sections 2 and 3.1), under
standard Lean axioms (plus the Gonek–Landau uniform explicit formula pillar from
`PaperLib.NumberTheory.ZetaDerivativeMoments.GonekLandauPillar` used to prove
`lem_landau_of_rh`).

## Main declarations

* `lem_landau_of_rh`, `zeroCount_dyadic_le`, `lem_RS`, `lem_MVDP`: Section 2 auxiliary estimates.
* `primeBlock`, `sum_primeBlock_one_div_le_ten`, `sum_primeBlock_one_one_div_le`: dyadic prime
  intervals `(T ^ α_{j - 1}, T ^ α_j]` and prime reciprocal bounds.
* `truncExp`, `blockDeg`, `sum_kirilaAlpha_mul_blockDeg_le`, `exists_cutoffM_blockDeg`:
  truncated exponential polynomials and block degree length bounds.
* `blockPrimePoly`, `blockPoly`, `shortPoly`, `auxPolyQ`, `auxExpR`: block Dirichlet
  polynomials, short Dirichlet polynomial approximations, and auxiliary error polynomials.
* `multFuncG`, `blockIndicator`, `blockCoeff`, `blockFactor`, `shortCoeff`: multiplicative
  factorial weights, Dirichlet-series expansions (`blockPoly_eq_sum_blockCoeff`,
  `shortPoly_eq_sum_shortCoeff`), support and coefficient bounds, submultiplicativity, and norm
  upper bounds (`norm_shortPoly_le`).
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation

/-! ## Section 1: Section 2 Preliminaries -/

/-- Explicit-`RiemannHypothesis` companion of `lem_landau`: conditional dyadic rational zero
exponential sum bound under standard Lean axioms plus `GonekLandauPillar` (`0` conjecture
axioms). -/
theorem lem_landau_of_rh (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {T : ℝ} {a b : ℕ}, 2 ≤ T → 1 ≤ a → 1 ≤ b →
      ‖(∑ ρ ∈ zetaZerosIoc (2 * T) \ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℂ) * ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) -
        (if a = b then
          ((zeroCount (2 * T) - zeroCount T : ℝ) : ℂ)
        else if b < a then
          ((-(T / (2 * Real.pi)) *
            (vonMangoldtReal ((a : ℝ) / (b : ℝ)) /
              Real.sqrt ((a : ℝ) / (b : ℝ))) : ℝ) : ℂ)
        else
          ((-(T / (2 * Real.pi)) *
            (vonMangoldtReal ((b : ℝ) / (a : ℝ)) /
              Real.sqrt ((b : ℝ) / (a : ℝ))) : ℝ) : ℂ))‖ ≤
        if a = b then 0 else C * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 :=
  gonek_kirila_landau_zero_exp_sum hRH

/-- Unconditional dyadic zero-count upper bound `N(2T) - N(T) ≤ C T log T` for `T ≥ 2`. -/
theorem zeroCount_dyadic_le :
    ∃ C > 0, ∀ {T : ℝ}, 2 ≤ T → zeroCount (2 * T) - zeroCount T ≤ C * T * Real.log T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 2 / Real.pi + 15 / Real.log 2 + zeroCount 10 / (2 * Real.log 2)
  refine ⟨C, by have := zeroCount_nonneg 10; positivity, fun {T} hT ↦ ?_⟩
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT
  refine (sub_le_self _ (zeroCount_nonneg T)).trans ?_
  rcases le_or_gt 5 T with hT5 | hT5
  · have hbd := (abs_le.mp (abs_zeroCount_sub_main_le (by linarith : 10 ≤ 2 * T))).2
    have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
      nlinarith [Real.two_le_pi, Real.add_one_le_exp (1 : ℝ)]
    have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T :=
      (Real.log_le_log (by positivity) (by nlinarith : 2 * T ≤ T ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have h1_le : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2).mpr hlogT
    have hT_ge : 1 ≤ T / 5 := (one_le_div (by norm_num)).mpr hT5
    have hdiv : (8 : ℝ) / 5 ≤ 4 / Real.log 2 :=
      (div_le_div_iff₀ (by norm_num) hlog2).mpr (by linarith [Real.log_two_lt_d9])
    have ht1 : (2 * T / (2 * Real.pi)) * Real.log (2 * T / (2 * Real.pi * Real.exp 1)) ≤
        (2 / Real.pi) * T * Real.log T :=
      (mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity)
        (div_le_self (by positivity) h2pie)).trans hlog2T) (by positivity)).trans_eq (by ring)
    have h8 : 8 * Real.log T ≤ (4 / Real.log 2) * T * Real.log T :=
      (show 8 * Real.log T = (8 / 5) * (5 * Real.log T) by ring).le.trans
        ((by gcongr : (8 / 5) * (5 * Real.log T) ≤ (4 / Real.log 2) * (T * Real.log T)).trans_eq
          (by ring))
    have h22 : (22 : ℝ) ≤ (11 / Real.log 2) * T * Real.log T := calc
      (22 : ℝ) ≤ 22 * (T / 5) * (Real.log T / Real.log 2) := by
        simpa using mul_le_mul (mul_le_mul_of_nonneg_left hT_ge (by norm_num)) h1_le
          zero_le_one (by positivity)
      _ = ((22 / 5) / Real.log 2) * T * Real.log T := by ring
      _ ≤ (11 / Real.log 2) * T * Real.log T := by gcongr; norm_num
    have hsum : zeroCount (2 * T) ≤ (2 / Real.pi + 15 / Real.log 2) * T * Real.log T := by
      linarith [show (2 / Real.pi) * T * Real.log T + (4 / Real.log 2) * T * Real.log T +
        (11 / Real.log 2) * T * Real.log T =
        (2 / Real.pi + 15 / Real.log 2) * T * Real.log T by ring]
    have hC1 : 2 / Real.pi + 15 / Real.log 2 ≤ C :=
      le_add_of_nonneg_right (div_nonneg (zeroCount_nonneg 10) (by positivity))
    exact hsum.trans (by gcongr)
  · have h1 : 1 ≤ (T * Real.log T) / (2 * Real.log 2) :=
      (one_le_div (by positivity)).mpr (mul_le_mul hT hlogT hlog2.le (by linarith))
    have h2 : zeroCount 10 ≤ (zeroCount 10 / (2 * Real.log 2)) * T * Real.log T :=
      (le_mul_of_one_le_right (zeroCount_nonneg 10) h1).trans_eq (by ring)
    have h3 : zeroCount 10 / (2 * Real.log 2) ≤ C := by
      dsimp only [C]; linarith [show 0 ≤ 2 / Real.pi + 15 / Real.log 2 by positivity]
    exact ((zeroCount_mono (by linarith : 2 * T ≤ 10)).trans h2).trans (by gcongr)

/-- Quantitative Mertens prime reciprocal asymptotic. -/
theorem lem_RS :
    ∃ b : ℝ, ∃ C > 0, ∀ {x : ℝ}, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        Real.log (Real.log x) - b| ≤ C / Real.log x :=
  let ⟨C, hC, h⟩ := EulerProduct.exists_abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le
  ⟨EulerProduct.meisselMertensConstant, C, hC, fun hx ↦ h _ hx⟩

private lemma natCast_add_one_cpow_I_mul (n : ℕ) (s : ℝ) :
    ((n + 1 : ℕ) : ℂ) ^ ((s : ℂ) * Complex.I) =
      Complex.exp (((s * Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_pos.mpr (Nat.succ_pos n)).le]
  congr 1; push_cast; ring
private lemma star_natCast_add_one_cpow_neg_I_mul (n : ℕ) (t : ℝ) :
    star (((n + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      ((n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  rw [show ((n + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
      ((n + 1 : ℕ) : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
    natCast_add_one_cpow_I_mul n (-t), natCast_add_one_cpow_I_mul n t,
    Complex.star_def, ← Complex.exp_conj]
  congr 1; simp
private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ m ∈ Finset.range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma lem_MVDP_finite {C : ℝ}
    (hMV : ∀ (w w' : ℝ → ℝ) {T₁ T₂ : ℝ}, 0 < T₁ → T₁ ≤ T₂ →
      (∀ t ∈ Set.Icc T₁ T₂, HasDerivAt w (w' t) t) → IntervalIntegrable w' volume T₁ T₂ →
      ∀ (N : ℕ) (a b : ℕ → ℂ),
        ‖(∫ t in T₁..T₂, ((w t : ℝ) : ℂ) *
            (∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
              star (∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) -
          ((∫ t in T₁..T₂, w t : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 N, a n * star (b n)‖ ≤
          C * (|w T₁| + |w T₂| + ∫ t in T₁..T₂, |w' t|) *
            Real.sqrt ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2) *
              (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖b n‖ ^ 2)))
    (hC : 0 < C) {T₁ T₂ : ℝ} (g : ℝ → ℝ) (a b : ℕ → ℂ)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hg : ContDiffOn ℝ 1 g (Set.Icc T₁ T₂)) (N : ℕ) :
    ‖(∫ t in T₁..T₂, (g t : ℂ) *
          (∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          (∑ n ∈ Finset.range N, b (n + 1) * ((n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I))) -
        ((∫ t in T₁..T₂, g t : ℝ) : ℂ) * (∑ n ∈ Finset.range N, a (n + 1) * b (n + 1))‖ ≤
      C * (|g T₁| + |g T₂| + ∫ t in T₁..T₂, |derivWithin g (Set.Icc T₁ T₂) t|) *
        Real.sqrt (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) := by
  rcases eq_or_lt_of_le hT with rfl | hlt
  · simp only [intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul, sub_self, norm_zero,
      add_zero]; positivity
  set g' : ℝ → ℝ := fun t ↦ derivWithin g (Set.Icc T₁ T₂) t
  let w : ℝ → ℝ := fun t ↦
    if t < T₁ then g T₁ + g' T₁ * (t - T₁) else if T₂ < t then g T₂ + g' T₂ * (t - T₂) else g t
  let w' : ℝ → ℝ := fun t ↦ if t < T₁ then g' T₁ else if T₂ < t then g' T₂ else g' t
  have hw_eq : ∀ t ∈ Set.Icc T₁ T₂, w t = g t := fun t ht ↦ by
    dsimp only [w]; split_ifs <;> linarith [ht.1, ht.2]
  have hw'_eq : ∀ t ∈ Set.Icc T₁ T₂, w' t = g' t := fun t ht ↦ by
    dsimp only [w']; split_ifs <;> linarith [ht.1, ht.2]
  have hw_deriv : ∀ t ∈ Set.Icc T₁ T₂, HasDerivAt w (w' t) t := fun t ht ↦ by
    rw [hw'_eq t ht]
    have hw_within : HasDerivWithinAt w (g' t) (Set.Icc T₁ T₂) t :=
      ((hg.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr
        (fun x hx ↦ hw_eq x hx) (hw_eq t ht)
    rcases eq_or_lt_of_le ht.1 with ht1_eq | ht1
    · rw [← ht1_eq] at ht hw_within ⊢
      have haff : HasDerivAt (fun x : ℝ ↦ g T₁ + g' T₁ * (x - T₁)) (g' T₁) T₁ := by
        simpa using ((hasDerivAt_id T₁).sub_const T₁ |>.const_mul (g' T₁)).const_add (g T₁)
      have hleft : HasDerivWithinAt w (g' T₁) (Set.Iic T₁) T₁ :=
        haff.hasDerivWithinAt.congr (fun x hx ↦ by
          by_cases hxt : x < T₁
          · dsimp only [w]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxt h)]
          · rw [le_antisymm (Set.mem_Iic.mp hx) (not_lt.mp hxt), hw_eq T₁ ht]; ring)
          (by rw [hw_eq T₁ ht]; ring)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact hleft.union (hw_within.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt))
    rcases eq_or_lt_of_le ht.2 with ht2_eq | ht2
    · rw [ht2_eq] at ht hw_within ⊢
      have haff : HasDerivAt (fun x : ℝ ↦ g T₂ + g' T₂ * (x - T₂)) (g' T₂) T₂ := by
        simpa using ((hasDerivAt_id T₂).sub_const T₂ |>.const_mul (g' T₂)).const_add (g T₂)
      have hright : HasDerivWithinAt w (g' T₂) (Set.Ici T₂) T₂ :=
        haff.hasDerivWithinAt.congr (fun x hx ↦ by
          dsimp only [w]; split_ifs
          · linarith [Set.mem_Ici.mp hx, hlt]
          · rfl
          · have hx_eq : x = T₂ := by linarith [Set.mem_Ici.mp hx]
            rw [hx_eq]; ring) (by rw [hw_eq T₂ ht]; ring)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact (hw_within.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlt)).union hright
    exact hw_within.hasDerivAt (Icc_mem_nhds ht1 ht2)
  have hw'_int : IntervalIntegrable w' volume T₁ T₂ :=
    ((hg.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).congr
      fun t ht ↦ hw'_eq t ht).intervalIntegrable_of_Icc hT
  have hmain := hMV w w' hT₁ hT hw_deriv hw'_int N a (fun n ↦ star (b n))
  have hB : ∀ t : ℝ,
      star (∑ n ∈ Finset.Icc 1 N, star (b n) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        ∑ m ∈ Finset.range N, b (m + 1) * ((m + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := fun t ↦ by
    rw [sum_Icc_one_eq_sum_range, star_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [star_mul', star_star, star_natCast_add_one_cpow_neg_I_mul]
  have hint_LHS :
      (∫ t in T₁..T₂, ((w t : ℝ) : ℂ) *
          (∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            star (∑ n ∈ Finset.Icc 1 N, star (b n) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
        ∫ t in T₁..T₂, (g t : ℂ) *
          (∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          (∑ n ∈ Finset.range N, b (n + 1) * ((n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [hw_eq t (Set.uIcc_of_le hT ▸ ht), sum_Icc_one_eq_sum_range, hB t]
  have hAB : (∑ n ∈ Finset.Icc 1 N, a n * star (star (b n))) =
      ∑ m ∈ Finset.range N, a (m + 1) * b (m + 1) := by
    rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun m _ ↦ by simp
  have hSb : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖star (b n)‖ ^ 2) =
      ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * ‖b (m + 1)‖ ^ 2 := by
    rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun m _ ↦ by simp
  rw [hint_LHS, intervalIntegral.integral_congr (fun t ht ↦ hw_eq t (Set.uIcc_of_le hT ▸ ht)),
    hAB, hw_eq T₁ (Set.left_mem_Icc.mpr hT), hw_eq T₂ (Set.right_mem_Icc.mpr hT),
    intervalIntegral.integral_congr
      (fun t ht ↦ congrArg abs (hw'_eq t (Set.uIcc_of_le hT ▸ ht))),
    sum_Icc_one_eq_sum_range, hSb,
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hmain
  simpa only [mul_assoc] using hmain

/-- Infinite-series weighted mean-value theorem for Dirichlet polynomials on `[T₁, T₂]`. -/
theorem lem_MVDP :
    ∃ C > 0, ∀ {T₁ T₂ : ℝ} (g : ℝ → ℝ) (a b : ℕ → ℂ),
      0 < T₁ → T₁ ≤ T₂ → ContDiffOn ℝ 1 g (Set.Icc T₁ T₂) →
      Summable (fun n : ℕ ↦ ‖a (n + 1)‖) → Summable (fun n : ℕ ↦ ‖b (n + 1)‖) →
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ ^ 2) →
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) →
      ‖(∫ t in T₁..T₂, (g t : ℂ) *
          (∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          (∑' n : ℕ, b (n + 1) * ((n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I))) -
        ((∫ t in T₁..T₂, g t : ℝ) : ℂ) * (∑' n : ℕ, a (n + 1) * b (n + 1))‖ ≤
        C * (|g T₁| + |g T₂| + ∫ t in T₁..T₂, |derivWithin g (Set.Icc T₁ T₂) t|) *
          Real.sqrt (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ ^ 2) *
          Real.sqrt (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) := by
  obtain ⟨C, hC, hMV⟩ := exists_real_weighted_dirichlet_poly_mean_value_sub_le
  refine ⟨C, hC, fun {T₁ T₂} g a b hT₁ hT hg ha₁ hb₁ ha₂ hb₂ ↦ ?_⟩
  let S_N : (ℕ → ℂ) → ℝ → ℕ → ℝ → ℂ := fun c s N t ↦
    ∑ n ∈ Finset.range N, c (n + 1) * ((n + 1 : ℕ) : ℂ) ^ ((s * t : ℝ) * Complex.I)
  let S_inf : (ℕ → ℂ) → ℝ → ℝ → ℂ := fun c s t ↦
    ∑' n : ℕ, c (n + 1) * ((n + 1 : ℕ) : ℂ) ^ ((s * t : ℝ) * Complex.I)
  have hnorm_u : ∀ (n : ℕ) (u : ℝ), ‖((n + 1 : ℕ) : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 :=
    fun n u ↦ by rw [natCast_add_one_cpow_I_mul, Complex.norm_exp_ofReal_mul_I]
  have hs_summ : ∀ {c : ℕ → ℂ} (hc : Summable (fun n : ℕ ↦ ‖c (n + 1)‖)) (s t : ℝ),
      Summable (fun n : ℕ ↦ c (n + 1) * ((n + 1 : ℕ) : ℂ) ^ ((s * t : ℝ) * Complex.I)) :=
    fun hc s t ↦ .of_norm_bounded hc fun n ↦ by rw [norm_mul, hnorm_u n (s * t), mul_one]
  have hS_bd : ∀ {c : ℕ → ℂ} (hc : Summable (fun n : ℕ ↦ ‖c (n + 1)‖)) (s : ℝ) (N : ℕ) (t : ℝ),
      ‖S_N c s N t‖ ≤ ∑' n : ℕ, ‖c (n + 1)‖ := fun hc s N t ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ by
      rw [norm_mul, hnorm_u n (s * t), mul_one]).trans (hc.sum_le_tsum _ fun _ _ ↦ norm_nonneg _))
  have hS_cont : ∀ (c : ℕ → ℂ) (s : ℝ) (N : ℕ), Continuous (S_N c s N) := fun c s N ↦ by
    induction N with
    | zero => simp only [S_N, Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ N ih =>
      simp only [S_N, Finset.sum_range_succ] at ih ⊢
      refine ih.add (continuous_const.mul (Continuous.congr
        (f := fun t : ℝ ↦ Complex.exp (((s * t * Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.I)) (by fun_prop) fun t ↦ ?_))
      rw [natCast_add_one_cpow_I_mul]
  have hA_eq : ∀ t : ℝ, (∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      S_inf a (-1) t := fun t ↦ tsum_congr fun n ↦ by congr 2; push_cast; ring
  have hB_eq : ∀ t : ℝ, (∑' n : ℕ, b (n + 1) * ((n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
      S_inf b 1 t := fun t ↦ tsum_congr fun n ↦ by congr 2; push_cast; ring
  have hAN_eq : ∀ (N : ℕ) (t : ℝ),
      (∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        S_N a (-1) N t := fun N t ↦ Finset.sum_congr rfl fun n _ ↦ by congr 2; push_cast; ring
  have hBN_eq : ∀ (N : ℕ) (t : ℝ),
      (∑ n ∈ Finset.range N, b (n + 1) * ((n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
        S_N b 1 N t := fun N t ↦ Finset.sum_congr rfl fun n _ ↦ by congr 2; push_cast; ring
  have hInt_tendsto :
      Tendsto (fun N : ℕ ↦ ∫ t in T₁..T₂, (g t : ℂ) * S_N a (-1) N t * S_N b 1 N t) atTop
        (𝓝 (∫ t in T₁..T₂, (g t : ℂ) * S_inf a (-1) t * S_inf b 1 t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ |g t| * (∑' n : ℕ, ‖a (n + 1)‖) * (∑' n : ℕ, ‖b (n + 1)‖)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun N ↦ ?_
      have hc : ContinuousOn (fun t ↦ (g t : ℂ) * S_N a (-1) N t * S_N b 1 N t) (Set.Icc T₁ T₂) :=
        ((Complex.continuous_ofReal.comp_continuousOn hg.continuousOn).mul
          (hS_cont a (-1) N).continuousOn).mul (hS_cont b 1 N).continuousOn
      simpa only [Set.uIoc_of_le hT] using (hc.intervalIntegrable_of_Icc hT).1.aestronglyMeasurable
    · exact Eventually.of_forall fun N ↦ Eventually.of_forall fun t _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hS_bd ha₁ (-1) N t) (abs_nonneg _))
          (hS_bd hb₁ 1 N t) (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _))
    · exact ((hg.continuousOn.abs.mul continuousOn_const).mul
        continuousOn_const).intervalIntegrable_of_Icc hT
    · exact Eventually.of_forall fun t _ ↦
        (tendsto_const_nhds.mul (hs_summ ha₁ (-1) t).hasSum.tendsto_sum_nat).mul
          (hs_summ hb₁ 1 t).hasSum.tendsto_sum_nat
  have hab_summ : Summable (fun n : ℕ ↦ a (n + 1) * b (n + 1)) :=
    .of_norm_bounded (ha₂.add hb₂) fun n ↦ by
      rw [norm_mul]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
      exact (by nlinarith [sq_nonneg (‖a (n + 1)‖ - ‖b (n + 1)‖)] :
        ‖a (n + 1)‖ * ‖b (n + 1)‖ ≤ ‖a (n + 1)‖ ^ 2 + ‖b (n + 1)‖ ^ 2).trans (add_le_add
          (le_mul_of_one_le_left (sq_nonneg _) hn1) (le_mul_of_one_le_left (sq_nonneg _) hn1))
  have hRHS_lim := (hInt_tendsto.sub (tendsto_const_nhds
    (x := ((∫ t in T₁..T₂, g t : ℝ) : ℂ)).mul hab_summ.hasSum.tendsto_sum_nat)).norm
  simp_rw [hA_eq, hB_eq]
  refine le_of_tendsto hRHS_lim (Eventually.of_forall fun N ↦ ?_)
  have hSa := ha₂.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  have hSb := hb₂.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  have hint_nn : 0 ≤ ∫ t in T₁..T₂, |derivWithin g (Set.Icc T₁ T₂) t| :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  have hpre_nn : 0 ≤ C * (|g T₁| + |g T₂| + ∫ t in T₁..T₂, |derivWithin g (Set.Icc T₁ T₂) t|) :=
    by positivity
  have hfin := lem_MVDP_finite hMV hC g a b hT₁ hT hg N
  simp_rw [hAN_eq, hBN_eq] at hfin
  exact hfin.trans (by gcongr)

/-! ## Section 2: Dyadic Prime Blocks, Truncated Exponentials, and Block Degrees -/

/-- The `j`-th dyadic prime block `I_j = {p prime | T^{α_{j-1}(T)} < p ≤ T^{α_j(T)}}`. -/
noncomputable def primeBlock (j : ℕ) (T : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊T ^ kirilaAlpha (j - 1) T⌋₊ ⌊T ^ kirilaAlpha j T⌋₊).filter Nat.Prime

/-- Definitional unfolding of `primeBlock`. -/
theorem primeBlock_def (j : ℕ) (T : ℝ) :
    primeBlock j T =
      (Finset.Ioc ⌊T ^ kirilaAlpha (j - 1) T⌋₊ ⌊T ^ kirilaAlpha j T⌋₊).filter Nat.Prime := by rfl

/-- At `j = 0`, `primeBlock 0 T = ∅`. -/
@[simp, grind =] theorem primeBlock_zero_left (T : ℝ) : primeBlock 0 T = ∅ := by
  simp [primeBlock_def]

/-- Membership characterization for `primeBlock j T` when `1 ≤ j` and `1 < T`. -/
theorem mem_primeBlock_iff {j : ℕ} (_hj : 1 ≤ j) {T : ℝ} (hT : 1 < T) {p : ℕ} :
    p ∈ primeBlock j T ↔
      p.Prime ∧ T ^ kirilaAlpha (j - 1) T < (p : ℝ) ∧ (p : ℝ) ≤ T ^ kirilaAlpha j T := by
  simp only [primeBlock_def, Finset.mem_filter, Finset.mem_Ioc,
    Nat.floor_lt (Real.rpow_nonneg (by linarith) _),
    Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)]
  tauto

/-- Distinct prime blocks `primeBlock j₁ T` and `primeBlock j₂ T` are disjoint for `1 < T`. -/
theorem primeBlock_disjoint {j₁ j₂ : ℕ} (_hj₁ : 1 ≤ j₁) (h : j₁ < j₂) {T : ℝ} (hT : 1 < T) :
    Disjoint (primeBlock j₁ T) (primeBlock j₂ T) := by
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  rw [primeBlock_def, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
  have hle : ⌊T ^ kirilaAlpha j₁ T⌋₊ ≤ ⌊T ^ kirilaAlpha (j₂ - 1) T⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le
      (kirilaAlpha_mono (by omega : j₁ ≤ j₂ - 1) T))
  omega

/-- Union of the first `J` prime blocks equals all primes up to `⌊T ^ kirilaAlpha J T⌋₊`. -/
theorem biUnion_primeBlock_eq (J : ℕ) {T : ℝ} (hT : 1 < T) :
    (Finset.Icc 1 J).biUnion (fun j ↦ primeBlock j T) =
      (Finset.Iic ⌊T ^ kirilaAlpha J T⌋₊).filter Nat.Prime := by
  ext p; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic,
    primeBlock_def, Finset.mem_Ioc]
  refine ⟨fun ⟨j, ⟨_, hjJ⟩, ⟨⟨_, hp_le⟩, hp⟩⟩ ↦ ⟨hp_le.trans (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hT.le (kirilaAlpha_mono hjJ T))), hp⟩, fun ⟨hp_le, hp⟩ ↦ ?_⟩
  have hset : ∃ j : ℕ, j ≤ J ∧ p ≤ ⌊T ^ kirilaAlpha j T⌋₊ := ⟨J, le_rfl, hp_le⟩
  classical
  let j := Nat.find hset; have hj_spec := Nat.find_spec hset
  have hj_pos : 1 ≤ j := by
    by_contra h0; have hp_le' : p ≤ ⌊T ^ kirilaAlpha 0 T⌋₊ := (by omega : j = 0) ▸ hj_spec.2
    rw [show ⌊T ^ kirilaAlpha 0 T⌋₊ = 1 by simp] at hp_le'; exact absurd hp.two_le (by omega)
  refine ⟨j, ⟨hj_pos, hj_spec.1⟩, ⟨⟨?_, hj_spec.2⟩, hp⟩⟩
  by_contra hnot; exact Nat.find_min hset (by omega : j - 1 < j) ⟨by omega, not_lt.mp hnot⟩

private lemma two_le_rpow_kirilaAlpha_one {T : ℝ} (hT : Real.exp (Real.exp 10) ≤ T) :
    2 ≤ T ^ kirilaAlpha 1 T := by
  have hlogT : Real.exp 10 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hllT : 10 ≤ Real.log (Real.log T) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT
  let u : ℝ := Real.log (Real.log T); have hu_pos : 0 < u := by linarith
  have hsum_exp := Real.sum_le_exp_of_nonneg hu_pos.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum_exp
  norm_num at hsum_exp
  have hexp_u : Real.exp u = Real.log T := Real.exp_log (by linarith [Real.exp_pos 10])
  have hpow_le : Real.log 2 ≤ kirilaAlpha 1 T * Real.log T := by
    rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero, one_div]
    change Real.log 2 ≤ (u ^ 2)⁻¹ * Real.log T
    rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hu_pos), ← hexp_u]
    exact (mul_le_of_le_one_left (sq_nonneg u)
      (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])).trans (by nlinarith)
  nth_rw 1 [← Real.exp_log zero_lt_two]
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le (Real.exp_pos _) hT), mul_comm]
  exact Real.exp_le_exp.mpr hpow_le

/-- Prime reciprocal sum bound on block `j ≥ 2`: `∑_{p ∈ I_j} 1/p ≤ 10`. -/
theorem sum_primeBlock_one_div_le_ten {j : ℕ} (hj : 2 ≤ j) {T : ℝ}
    (hT : Real.exp (Real.exp 10) ≤ T) : ∑ p ∈ primeBlock j T, (1 / (p : ℝ)) ≤ 10 := by
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10)])).trans_le hT
  set y : ℝ := T ^ kirilaAlpha (j - 1) T; set z : ℝ := T ^ kirilaAlpha j T
  have hy2 : 2 ≤ y := (two_le_rpow_kirilaAlpha_one hT).trans
    (Real.rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono (by omega) T))
  have hz_eq : z = y ^ (20 : ℝ) := by
    dsimp only [y, z]; rw [← Real.rpow_mul (by linarith), show j = (j - 1) + 1 by omega,
      kirilaAlpha_succ (by omega : 1 ≤ j - 1) T, Nat.add_sub_cancel, mul_comm]
  have hyz : y ≤ z := by
    rw [hz_eq]; exact (Real.rpow_one y).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  rw [primeBlock_def]; exact sum_Ioc_prime_one_div_le_ten_of_le_pow hy2 hyz hz_eq.le

/-- Prime reciprocal sum bound on the first block `j = 1`. -/
theorem sum_primeBlock_one_one_div_le :
    ∃ C > 0, ∀ {T : ℝ}, Real.exp (Real.exp 10) ≤ T →
      ∑ p ∈ primeBlock 1 T, (1 / (p : ℝ)) ≤ Real.log (Real.log T) + C := by
  refine ⟨EulerProduct.meisselMertensConstant + 15 / Real.log 2 + 1, ?_, fun {T} hT ↦ ?_⟩
  · have h0 := EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le
      (x := 2) le_rfl
    have hsum2 : (Finset.Icc 1 ⌊(2 : ℝ)⌋₊).filter Nat.Prime = {2} := by
      rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; decide
    rw [hsum2, Finset.sum_singleton, abs_le] at h0
    linarith [Real.log_nonpos (Real.log_pos one_lt_two).le (by linarith [Real.log_two_lt_d9])]
  have hx : 2 ≤ T ^ kirilaAlpha 1 T := two_le_rpow_kirilaAlpha_one hT
  have hlogT : Real.exp 10 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hllT : 10 ≤ Real.log (Real.log T) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT
  have halpha_le : kirilaAlpha 1 T ≤ 1 := by
    rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero, one_div]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hlogx_le : Real.log (T ^ kirilaAlpha 1 T) ≤ Real.log T := by
    rw [Real.log_rpow (lt_of_lt_of_le (Real.exp_pos _) hT)]
    exact mul_le_of_le_one_left (by linarith [Real.exp_pos 10]) halpha_le
  have hllx_le := Real.log_le_log (Real.log_pos (by linarith)) hlogx_le
  have h15_le : 15 / Real.log (T ^ kirilaAlpha 1 T) ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
      (Real.log_le_log zero_lt_two hx)
  have hmertens := (abs_le.mp
    (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hx)).2
  have hset : primeBlock 1 T = (Finset.Icc 1 ⌊T ^ kirilaAlpha 1 T⌋₊).filter Nat.Prime := by
    rw [primeBlock_def, Nat.sub_self, kirilaAlpha_zero_left, Real.rpow_zero,
      show ⌊(1 : ℝ)⌋₊ = 1 by norm_num]
    ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_lt.le, h2⟩, hp⟩,
      fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_lt, h2⟩, hp⟩⟩
  rw [hset]; linarith

/-- Complex truncated exponential polynomial `E_ℓ(z) = ∑_{r=0}^{⌈ℓ⌉₊} z^r / r!`. -/
noncomputable def truncExp (ℓ : ℝ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (⌈ℓ⌉₊ + 1), z ^ r / (r.factorial : ℂ)
/-- Definitional unfolding of `truncExp`. -/
theorem truncExp_def (ℓ : ℝ) (z : ℂ) :
    truncExp ℓ z = ∑ r ∈ Finset.range (⌈ℓ⌉₊ + 1), z ^ r / (r.factorial : ℂ) := by rfl
/-- At `z = 0`, `truncExp ℓ 0 = 1`. -/
@[simp, grind =] theorem truncExp_zero_right (ℓ : ℝ) : truncExp ℓ 0 = 1 := by
  rw [truncExp_def, Finset.sum_range_succ']; simp
/-- Bridge from `truncExp` on real inputs to `truncExpReal`. -/
theorem truncExp_ofReal (ℓ x : ℝ) : truncExp ℓ (x : ℂ) = (truncExpReal ⌈ℓ⌉₊ x : ℂ) := by
  rw [truncExp_def, truncExpReal_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by push_cast; rfl
/-- Complex conjugation commutes with `truncExp`. -/
theorem truncExp_conj (ℓ : ℝ) (z : ℂ) : truncExp ℓ (star z) = star (truncExp ℓ z) := by
  rw [truncExp_def, truncExp_def, star_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [star_div₀, star_pow, Complex.star_def, Complex.conj_natCast]

/-- Block truncation degree `blockDeg k j T = ⌈e^2 * k * α_j(T)^{-3/4}⌉₊`. -/
noncomputable def blockDeg (k : ℝ) (j : ℕ) (T : ℝ) : ℕ :=
  ⌈Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))⌉₊
/-- Definitional unfolding of `blockDeg`. -/
theorem blockDeg_def (k : ℝ) (j : ℕ) (T : ℝ) :
    blockDeg k j T = ⌈Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))⌉₊ := by rfl
/-- `blockDeg k j T ≥ 1` for `0 < k`, `1 ≤ j`, and `exp 1 < T`. -/
theorem one_le_blockDeg {k : ℝ} (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) {T : ℝ} (hT : Real.exp 1 < T) :
    1 ≤ blockDeg k j T :=
  Nat.ceil_pos.mpr (mul_pos (mul_pos (Real.exp_pos 2) hk)
    (Real.rpow_pos_of_pos (kirilaAlpha_pos hj hT) _))

/-- Cutoff existence for `M` ensuring `1 ≤ e^2 k (20 * 10^{-M})^{-3/4}`. -/
theorem exists_cutoffM_blockDeg {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by
  set c : ℝ := Real.exp 2 * k * (20 : ℝ) ^ (-(3 / 4 : ℝ)); have hc : 0 < c := by positivity
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (1 / c) one_lt_two
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have h2_base : (2 : ℝ) ≤ (10 : ℝ) ^ (3 / 4 : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
      (by rw [← Real.rpow_natCast ((10 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num)
  have h2_le_10 : (2 : ℝ) ^ M ≤ (10 : ℝ) ^ (3 * (M : ℝ) / 4) :=
    (pow_le_pow_left₀ zero_le_two h2_base M).trans_eq (by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ (3 / 4 : ℝ)) M, ← Real.rpow_mul (by norm_num)]
      congr 1; ring)
  have hpow_10 : ((10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) = (10 : ℝ) ^ (3 * (M : ℝ) / 4) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  calc (1 : ℝ) = c * (1 / c) := by field_simp [hc.ne']
    _ ≤ c * (2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_left (hM₀.le.trans (pow_le_pow_right₀ one_le_two hM)) hc.le
    _ ≤ c * (10 : ℝ) ^ (3 * (M : ℝ) / 4) := mul_le_mul_of_nonneg_left h2_le_10 hc.le
    _ = Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), hpow_10]; dsimp only [c]; ring

/-- Total block-degree exponent bound `∑_{j=1}^J α_j ⌈e^2 k α_j^{-3/4}⌉ ≤ 40 e^2 k 10^{-M/4}`. -/
theorem sum_kirilaAlpha_mul_blockDeg_le {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    ∑ j ∈ Finset.Icc 1 (kirilaJ M T), kirilaAlpha j T * (blockDeg k j T : ℝ) ≤
      40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) := by
  set J := kirilaJ M T; have hJ2 : 2 ≤ J := two_le_kirilaJ hT
  have h1_le_10M : 1 ≤ (10 : ℝ) ^ ((M : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hT_gt_e : Real.exp 1 < T :=
    (Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])).trans_le
      ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h1_le_10M)).trans hT)
  have hterm : ∀ j ∈ Finset.Icc 1 J, kirilaAlpha j T * (blockDeg k j T : ℝ) ≤
      2 * Real.exp 2 * k * kirilaAlpha J T ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (J - j)) := by
    intro j hj; obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj
    have ha_pos : 0 < kirilaAlpha j T := kirilaAlpha_pos hj1 hT_gt_e
    have hge1 : 1 ≤ Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)) := hM.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha_pos
        (kirilaAlpha_le_twenty_mul hT hjJ) (by norm_num)) (by positivity))
    have hceil_le : (blockDeg k j T : ℝ) ≤
        2 * (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))) := by
      rw [blockDeg_def]; linarith [Nat.ceil_lt_add_one (by positivity :
        0 ≤ Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)))]
    have ha_eq : kirilaAlpha j T = kirilaAlpha J T * (1 / 20 : ℝ) ^ (J - j) := by
      rw [kirilaAlpha_of_pos hj1 T, kirilaAlpha_of_pos (by omega : 1 ≤ J) T]
      have hpow20 : (20 : ℝ) ^ (J - 1) = (20 : ℝ) ^ (j - 1) * (20 : ℝ) ^ (J - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow20, one_div, inv_pow]; field_simp [(by positivity : (20 : ℝ) ^ (J - j) ≠ 0)]
    have hq_le : (1 / 20 : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 2 :=
      le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
        (by rw [← Real.rpow_natCast ((1 / 20 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
            norm_num)
    have ha_quarter : kirilaAlpha j T ^ (1 / 4 : ℝ) ≤
        kirilaAlpha J T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (J - j) := by
      rw [ha_eq, Real.mul_rpow (kirilaAlpha_nonneg J T) (by positivity),
        ← Real.rpow_natCast ((1 / 20 : ℝ)) (J - j), ← Real.rpow_mul (by norm_num),
        mul_comm ((J - j : ℕ) : ℝ) (1 / 4 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_le (J - j))
        (Real.rpow_nonneg (kirilaAlpha_nonneg J T) _)
    calc kirilaAlpha j T * (blockDeg k j T : ℝ)
        ≤ kirilaAlpha j T * (2 * (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hceil_le ha_pos.le
      _ = 2 * Real.exp 2 * k * (kirilaAlpha j T ^ (1 : ℝ) * kirilaAlpha j T ^ (-(3 / 4 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 2 * Real.exp 2 * k * kirilaAlpha j T ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add ha_pos]; norm_num
      _ ≤ 2 * Real.exp 2 * k * (kirilaAlpha J T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (J - j)) := by
          gcongr
      _ = 2 * Real.exp 2 * k * kirilaAlpha J T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (J - j) := by ring
  have hgeom : ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ (J - j) ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ (J - j) =
        ∑ m ∈ Finset.range J, (1 / 2 : ℝ) ^ m :=
      Finset.sum_bij (fun j _ ↦ J - j)
        (fun j hj ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj₂; omega)
        (fun m hm ↦ ⟨J - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega,
          by omega⟩, by have := Finset.mem_range.mp hm; omega⟩) (fun _ _ ↦ rfl)
    rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ J by positivity,
      show ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J by ring]
  have h20_le : (20 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 :=
    le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
      (by rw [← Real.rpow_natCast ((20 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num)
  have hJ_quarter : kirilaAlpha J T ^ (1 / 4 : ℝ) ≤ 3 * (10 : ℝ) ^ (-(M : ℝ) / 4) := by
    calc kirilaAlpha J T ^ (1 / 4 : ℝ)
        ≤ (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow
          (kirilaAlpha_nonneg J T) (kirilaAlpha_le_twenty_mul hT (le_refl J)) (by norm_num)
      _ = (20 : ℝ) ^ (1 / 4 : ℝ) * (10 : ℝ) ^ (-(M : ℝ) / 4) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_intCast,
            ← Real.rpow_mul (by norm_num)]; congr 2; push_cast; ring
      _ ≤ 3 * (10 : ℝ) ^ (-(M : ℝ) / 4) := by gcongr
  have hJ_nn : 0 ≤ kirilaAlpha J T ^ (1 / 4 : ℝ) := Real.rpow_nonneg (kirilaAlpha_nonneg J T) _
  calc ∑ j ∈ Finset.Icc 1 J, kirilaAlpha j T * (blockDeg k j T : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 J,
          2 * Real.exp 2 * k * kirilaAlpha J T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (J - j) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.exp 2 * k * kirilaAlpha J T ^ (1 / 4 : ℝ) *
          ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ (J - j) := by rw [← Finset.mul_sum]
    _ ≤ 2 * Real.exp 2 * k * kirilaAlpha J T ^ (1 / 4 : ℝ) * 2 := by gcongr
    _ ≤ 2 * Real.exp 2 * k * (3 * (10 : ℝ) ^ (-(M : ℝ) / 4)) * 2 := by gcongr
    _ ≤ 40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) := by
        linarith [show 0 ≤ Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) by positivity]

/-! ## Section 3: Block Dirichlet Polynomials and Auxiliary Expressions -/

/-- Prime-sum block polynomial `P_j(s) = ∑_{p ∈ I_j} p^{-s}`. -/
noncomputable def blockPrimePoly (j : ℕ) (T : ℝ) (s : ℂ) : ℂ := ∑ p ∈ primeBlock j T, (p : ℂ) ^ (-s)
/-- Definitional unfolding of `blockPrimePoly`. -/
theorem blockPrimePoly_def (j : ℕ) (T : ℝ) (s : ℂ) :
    blockPrimePoly j T s = ∑ p ∈ primeBlock j T, (p : ℂ) ^ (-s) := by rfl
/-- At `j = 0`, `blockPrimePoly 0 T s = 0`. -/
@[simp, grind =] theorem blockPrimePoly_zero_left (T : ℝ) (s : ℂ) :
    blockPrimePoly 0 T s = 0 := by simp [blockPrimePoly_def]

private lemma star_natCast_cpow_neg {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    star ((p : ℂ) ^ (-s)) = (p : ℂ) ^ (-star s) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hexp : ∀ z : ℂ, (p : ℂ) ^ (-z) = Complex.exp ((Real.log p : ℂ) * (-z)) := fun z ↦ by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hp_pos.le]
  rw [hexp s, hexp (star s), Complex.star_def, ← Complex.exp_conj]
  congr 1; rw [map_mul, map_neg, Complex.conj_ofReal]

/-- Conjugation symmetry `P_j(conj s) = conj (P_j(s))`. -/
theorem blockPrimePoly_conj (j : ℕ) (T : ℝ) (s : ℂ) :
    blockPrimePoly j T (star s) = star (blockPrimePoly j T s) := by
  rw [blockPrimePoly_def, blockPrimePoly_def, star_sum]
  exact Finset.sum_congr rfl fun p hp ↦
    (star_natCast_cpow_neg ((Finset.mem_filter.mp hp).2).ne_zero s).symm

/-- Block truncated-exponential Dirichlet polynomial `N_j(s, α)`. -/
noncomputable def blockPoly (k : ℝ) (j : ℕ) (T : ℝ) (s : ℂ) (α : ℝ) : ℂ :=
  truncExp (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))) ((α : ℂ) * blockPrimePoly j T s)
/-- Definitional unfolding of `blockPoly`. -/
theorem blockPoly_def (k : ℝ) (j : ℕ) (T : ℝ) (s : ℂ) (α : ℝ) :
    blockPoly k j T s α = truncExp (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)))
      ((α : ℂ) * blockPrimePoly j T s) := by rfl
/-- At `j = 0`, `blockPoly k 0 T s α = 1`. -/
@[simp, grind =] theorem blockPoly_zero_left (k T : ℝ) (s : ℂ) (α : ℝ) :
    blockPoly k 0 T s α = 1 := by simp [blockPoly_def]
/-- At `α = 0`, `blockPoly k j T s 0 = 1`. -/
@[simp, grind =] theorem blockPoly_zero_right (k : ℝ) (j : ℕ) (T : ℝ) (s : ℂ) :
    blockPoly k j T s 0 = 1 := by simp [blockPoly_def]
/-- Conjugation symmetry `N_j(conj s, α) = conj (N_j(s, α))`. -/
theorem blockPoly_conj (k : ℝ) (j : ℕ) (T : ℝ) (s : ℂ) (α : ℝ) :
    blockPoly k j T (star s) α = star (blockPoly k j T s α) := by
  rw [blockPoly_def, blockPoly_def, blockPrimePoly_conj, ← truncExp_conj]; congr 1; simp

/-- Product short Dirichlet polynomial `N(s, α) = ∏_{j=1}^J N_j(s, α)`. -/
noncomputable def shortPoly (M : ℕ) (k T : ℝ) (s : ℂ) (α : ℝ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 (kirilaJ M T), blockPoly k j T s α
/-- Definitional unfolding of `shortPoly`. -/
theorem shortPoly_def (M : ℕ) (k T : ℝ) (s : ℂ) (α : ℝ) :
    shortPoly M k T s α = ∏ j ∈ Finset.Icc 1 (kirilaJ M T), blockPoly k j T s α := by rfl
/-- At `α = 0`, `shortPoly M k T s 0 = 1`. -/
@[simp, grind =] theorem shortPoly_zero_right (M : ℕ) (k T : ℝ) (s : ℂ) :
    shortPoly M k T s 0 = 1 := by simp [shortPoly_def]
/-- Conjugation symmetry `N(conj s, α) = conj (N(s, α))`. -/
theorem shortPoly_conj (M : ℕ) (k T : ℝ) (s : ℂ) (α : ℝ) :
    shortPoly M k T (star s) α = star (shortPoly M k T s α) := by
  rw [shortPoly_def, shortPoly_def, star_prod]
  exact Finset.prod_congr rfl fun j _ ↦ blockPoly_conj k j T s α
/-- Norm invariance of `shortPoly` under complex conjugation. -/
theorem norm_shortPoly_conj (M : ℕ) (k T : ℝ) (s : ℂ) (α : ℝ) :
    ‖shortPoly M k T (star s) α‖ = ‖shortPoly M k T s α‖ := by rw [shortPoly_conj, norm_star]
/-- On the critical line `Re ρ = 1 / 2`, `N(1 - ρ, α) = conj (N(ρ, α))`. -/
theorem shortPoly_one_sub_eq_conj_of_re_eq_half (M : ℕ) (k T : ℝ) {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    (α : ℝ) : shortPoly M k T (1 - ρ) α = star (shortPoly M k T ρ α) := by
  rw [show 1 - ρ = star ρ from Complex.ext (by simp [hρ]; norm_num) (by simp), shortPoly_conj]

/-- Auxiliary error polynomial `Q_j(s, k)`. -/
noncomputable def auxPolyQ (k : ℝ) (j : ℕ) (T : ℝ) (s : ℂ) : ℂ :=
  (((64 * max (2 : ℝ) (k + 3 / 2) : ℝ) : ℂ) * blockPrimePoly j T s /
    (blockDeg k j T : ℂ)) ^ blockDeg k j T
/-- Definitional unfolding of `auxPolyQ`. -/
theorem auxPolyQ_def (k : ℝ) (j : ℕ) (T : ℝ) (s : ℂ) :
    auxPolyQ k j T s = (((64 * max (2 : ℝ) (k + 3 / 2) : ℝ) : ℂ) * blockPrimePoly j T s /
      (blockDeg k j T : ℂ)) ^ blockDeg k j T := by rfl
/-- Conjugation symmetry `Q_j(conj s, k) = conj (Q_j(s, k))`. -/
theorem auxPolyQ_conj (k : ℝ) (j : ℕ) (T : ℝ) (s : ℂ) :
    auxPolyQ k j T (star s) = star (auxPolyQ k j T s) := by
  rw [auxPolyQ_def, auxPolyQ_def, blockPrimePoly_conj, star_pow, star_div₀, star_mul']; simp

/-- Auxiliary exponent `r_k` (`2 + ⌈1/k⌉₊` for `k ≤ 1/2`, `1 + ⌈2k/(2k-1)⌉₊` for `k > 1/2`). -/
noncomputable def auxExpR (k : ℝ) : ℕ :=
  if k ≤ 1 / 2 then 2 + ⌈1 / k⌉₊ else 1 + ⌈2 * k / (2 * k - 1)⌉₊
/-- Definitional unfolding of `auxExpR`. -/
theorem auxExpR_def (k : ℝ) :
    auxExpR k = if k ≤ 1 / 2 then 2 + ⌈1 / k⌉₊ else 1 + ⌈2 * k / (2 * k - 1)⌉₊ := by rfl
/-- `auxExpR k` is strictly positive for all `k : ℝ`. -/
theorem auxExpR_pos (k : ℝ) : 0 < auxExpR k := by rw [auxExpR_def]; split_ifs <;> omega
/-- Value of `auxExpR k` for `k ≤ 1 / 2`. -/
theorem auxExpR_of_le_half {k : ℝ} (hk : k ≤ 1 / 2) : auxExpR k = 2 + ⌈1 / k⌉₊ := by
  rw [auxExpR_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
/-- Value of `auxExpR k` for `1 / 2 < k`. -/
theorem auxExpR_of_half_lt {k : ℝ} (hk : 1 / 2 < k) :
    auxExpR k = 1 + ⌈2 * k / (2 * k - 1)⌉₊ := by
  rw [auxExpR_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hk))]

/-! ## Section 4: Multiplicative Weights, Expansions, and Coefficient Bounds -/

/-- Factorial multiplicative function `n ↦ ∏_{p^r ‖ n} r!`. -/
noncomputable def multFuncG (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, ((n.factorization p).factorial : ℝ)
/-- Definitional unfolding of `multFuncG`. -/
theorem multFuncG_def (n : ℕ) :
    multFuncG n = ∏ p ∈ n.primeFactors, ((n.factorization p).factorial : ℝ) := by rfl
/-- At `n = 0`, `multFuncG 0 = 1`. -/
@[simp, grind =] theorem multFuncG_zero : multFuncG 0 = 1 := by simp [multFuncG_def]
/-- At `n = 1`, `multFuncG 1 = 1`. -/
@[simp, grind =] theorem multFuncG_one : multFuncG 1 = 1 := by simp [multFuncG_def]
/-- `multFuncG n` is strictly positive for all `n : ℕ`. -/
theorem multFuncG_pos (n : ℕ) : 0 < multFuncG n :=
  Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- On prime powers `p ^ r`, `multFuncG (p ^ r) = r!`. -/
theorem multFuncG_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    multFuncG (p ^ r) = (r.factorial : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr; · simp
  rw [multFuncG_def, Nat.primeFactors_pow p hr, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

/-- Multiplicativity of `multFuncG` on coprime integers. -/
theorem multFuncG_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    multFuncG (m * n) = multFuncG m * multFuncG n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp only [Nat.coprime_zero_left] at hcop; subst hcop; simp
  rcases eq_or_ne n 0 with rfl | hn; · simp only [Nat.coprime_zero_right] at hcop; subst hcop; simp
  rw [multFuncG_def, Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors,
    multFuncG_def, multFuncG_def]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpn : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rw [Nat.support_factorization]
          exact Finset.disjoint_left.mp hcop.disjoint_primeFactors hp)
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, hpn, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpm : m.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rw [Nat.support_factorization]
          exact Finset.disjoint_right.mp hcop.disjoint_primeFactors hp)
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, hpm, zero_add]

/-- Super-multiplicativity `multFuncG m * multFuncG n ≤ multFuncG (m * n)` for `m, n ≠ 0`. -/
theorem multFuncG_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    multFuncG m * multFuncG n ≤ multFuncG (m * n) := by
  set U := m.primeFactors ∪ n.primeFactors
  have hsub : ∀ {a : ℕ}, a.primeFactors ⊆ U →
      multFuncG a = ∏ p ∈ U, ((a.factorization p).factorial : ℝ) := fun {a} hsub_a ↦
    (multFuncG_def _).trans (Finset.prod_subset hsub_a fun p _ hpa ↦ by
      have : a.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [this])
  rw [hsub Finset.subset_union_left, hsub Finset.subset_union_right, ← Finset.prod_mul_distrib,
    multFuncG_def, Nat.primeFactors_mul hm hn]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ ?_
  rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply]
  have hch := Nat.choose_mul_factorial_mul_factorial
    (Nat.le_add_right (m.factorization p) (n.factorization p))
  have hpos := Nat.choose_pos (Nat.le_add_right (m.factorization p) (n.factorization p))
  rw [Nat.add_sub_cancel_left] at hch
  exact_mod_cast (by nlinarith : (m.factorization p).factorial * (n.factorization p).factorial ≤
    (m.factorization p + n.factorization p).factorial)

/-- Block indicator `b_j(n)` for integers supported on `primeBlock j T` with `Ω(n) ≤ blockDeg`. -/
noncomputable def blockIndicator (k : ℝ) (j : ℕ) (T : ℝ) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧
      ArithmeticFunction.cardFactors n ≤ blockDeg k j T then 1 else 0
/-- Definitional unfolding of `blockIndicator`. -/
theorem blockIndicator_def (k : ℝ) (j : ℕ) (T : ℝ) (n : ℕ) :
    blockIndicator k j T n = if n ≠ 0 ∧ (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧
      ArithmeticFunction.cardFactors n ≤ blockDeg k j T then 1 else 0 := by rfl
/-- At `n = 0`, `blockIndicator k j T 0 = 0`. -/
@[simp, grind =] theorem blockIndicator_zero (k : ℝ) (j : ℕ) (T : ℝ) :
    blockIndicator k j T 0 = 0 := by simp [blockIndicator_def]
/-- At `n = 1`, `blockIndicator k j T 1 = 1`. -/
@[simp, grind =] theorem blockIndicator_one (k : ℝ) (j : ℕ) (T : ℝ) :
    blockIndicator k j T 1 = 1 := by simp [blockIndicator_def]

/-- Block Dirichlet coefficient `α^{Ω(n)} / multFuncG n * b_j(n)`. -/
noncomputable def blockCoeff (k : ℝ) (j : ℕ) (T α : ℝ) (n : ℕ) : ℝ :=
  α ^ (ArithmeticFunction.cardFactors n) / multFuncG n * blockIndicator k j T n
/-- Definitional unfolding of `blockCoeff`. -/
theorem blockCoeff_def (k : ℝ) (j : ℕ) (T α : ℝ) (n : ℕ) :
    blockCoeff k j T α n =
      α ^ (ArithmeticFunction.cardFactors n) / multFuncG n * blockIndicator k j T n := by rfl
/-- At `n = 0`, `blockCoeff k j T α 0 = 0`. -/
@[simp, grind =] theorem blockCoeff_zero (k : ℝ) (j : ℕ) (T α : ℝ) :
    blockCoeff k j T α 0 = 0 := by simp [blockCoeff_def]
/-- At `n = 1`, `blockCoeff k j T α 1 = 1`. -/
@[simp, grind =] theorem blockCoeff_one (k : ℝ) (j : ℕ) (T α : ℝ) :
    blockCoeff k j T α 1 = 1 := by simp [blockCoeff_def]

private lemma cardFactors_eq_sum_primeFactors (n : ℕ) :
    ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
private lemma le_pow_of_primeFactors_subset {B K n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p ∈ n.primeFactors, p ≤ B) (hB : 1 ≤ B)
    (hK : ArithmeticFunction.cardFactors n ≤ K) : n ≤ B ^ K := by
  calc n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
        (prod_primeFactors_pow_factorization hn).symm
    _ ≤ ∏ p ∈ n.primeFactors, B ^ (n.factorization p) :=
        Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hP p hp) _
    _ = B ^ (ArithmeticFunction.cardFactors n) := by
        rw [Finset.prod_pow_eq_pow_sum, ← cardFactors_eq_sum_primeFactors]
    _ ≤ B ^ K := Nat.pow_le_pow_right hB hK

/-- Support bound for `blockCoeff`: vanishes above `⌊T^{α_j(T)}⌋₊ ^ blockDeg k j T`. -/
theorem blockCoeff_eq_zero_of_gt {k : ℝ} {j : ℕ} {T α : ℝ} (hT : 1 < T) {n : ℕ}
    (hn : ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T < n) : blockCoeff k j T α n = 0 := by
  rw [blockCoeff_def, blockIndicator_def]; split_ifs with h
  · have hB : 1 ≤ ⌊T ^ kirilaAlpha j T⌋₊ :=
      Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT.le (kirilaAlpha_nonneg j T))
    have hle := le_pow_of_primeFactors_subset h.1 (fun p hp ↦
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.2.1 p hp)).1).2) hB h.2.2
    omega
  · simp

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (hd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hd; exact absurd hd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
private lemma natCast_mul_cpow_neg (a b : ℕ) (s : ℂ) :
    ((a * b : ℕ) : ℂ) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) := by
  have h := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) (-s)
  simpa only [Complex.ofReal_natCast, Nat.cast_mul] using h
private lemma natCast_pow_cpow_neg {q e : ℕ} (s : ℂ) :
    ((q ^ e : ℕ) : ℂ) ^ (-s) = ((q : ℂ) ^ (-s)) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, natCast_mul_cpow_neg, ih, pow_succ]
private lemma prod_cpow_neg_pow (s : ℂ) (P : Finset ℕ) (d : ℕ → ℕ) :
    (∏ p ∈ P, ((p : ℂ) ^ (-s)) ^ d p) = ((∏ p ∈ P, p ^ d p : ℕ) : ℂ) ^ (-s) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ih, ← natCast_pow_cpow_neg s,
      natCast_mul_cpow_neg]
private lemma smooth_pow_div_factorial (s : ℂ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r N : ℕ) (hN_bd : ∀ n : ℕ, n ≠ 0 → (∀ p ∈ n.primeFactors, p ∈ P) →
      ArithmeticFunction.cardFactors n = r → n ≤ N) :
    (∑ p ∈ P, (p : ℂ) ^ (-s)) ^ r / (r.factorial : ℂ) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦
          (∀ p ∈ n.primeFactors, p ∈ P) ∧ ArithmeticFunction.cardFactors n = r),
        (1 / multFuncG n : ℂ) * (n : ℂ) ^ (-s) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  have hfac : ∀ {d : ℕ → ℕ}, d ∈ P.piAntidiag r →
      ∀ q, (∏ p ∈ P, p ^ d p).factorization q = d q := fun {d} hd q ↦ by
    obtain ⟨_, hd_supp⟩ := Finset.mem_piAntidiag.mp hd
    rw [Nat.factorization_prod_apply fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero,
      Finset.sum_congr rfl fun p hp ↦ by rw [(hP p hp).factorization_pow, Finsupp.single_apply],
      Finset.sum_ite_eq' P q d]
    split_ifs with hq
    · rfl
    · by_contra hne; exact hq (hd_supp q (Ne.symm hne))
  have hpf_sub : ∀ {d : ℕ → ℕ}, d ∈ P.piAntidiag r →
      (∏ p ∈ P, p ^ d p).primeFactors ⊆ P := fun {d} hd q hq ↦
    (Finset.mem_piAntidiag.mp hd).2 q
      (hfac hd q ▸ (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hq)))
  have hterm : ∀ d ∈ P.piAntidiag r,
      (Nat.multinomial P d : ℂ) * (∏ p ∈ P, ((p : ℂ) ^ (-s)) ^ d p) / (r.factorial : ℂ) =
        (1 / multFuncG (∏ p ∈ P, p ^ d p) : ℂ) * ((∏ p ∈ P, p ^ d p : ℕ) : ℂ) ^ (-s) := by
    intro d hd; set n := ∏ p ∈ P, p ^ d p
    have hmg : multFuncG n = ((∏ p ∈ P, (d p).factorial : ℕ) : ℝ) := by
      rw [multFuncG_def, Nat.cast_prod, Finset.prod_subset (hpf_sub hd) (fun q _ hqn ↦ by
        have h0 : n.factorization q = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [h0])]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [hfac hd p]
    have hspec : (multFuncG n : ℂ) * (Nat.multinomial P d : ℂ) = (r.factorial : ℂ) := by
      rw [hmg]; exact_mod_cast (Nat.multinomial_spec P d).trans
        (by rw [(Finset.mem_piAntidiag.mp hd).1])
    have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hmult0 : (Nat.multinomial P d : ℂ) ≠ 0 := right_ne_zero_of_mul (hspec.symm ▸ hr0)
    have hm0 : (multFuncG n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multFuncG_pos n).ne'
    rw [prod_cpow_neg_pow s P d, ← hspec]
    change (Nat.multinomial P d : ℂ) * (n : ℂ) ^ (-s) /
      ((multFuncG n : ℂ) * (Nat.multinomial P d : ℂ)) = (1 / (multFuncG n : ℂ)) * (n : ℂ) ^ (-s)
    field_simp [hm0, hmult0]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun d _ ↦ ∏ p ∈ P, p ^ d p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd; set n := ∏ p ∈ P, p ^ d p
    have hn0 : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero
    have hnP : ∀ q ∈ n.primeFactors, q ∈ P := fun q hq ↦ hpf_sub hd hq
    have hnOm : ArithmeticFunction.cardFactors n = r := by
      rw [cardFactors_eq_sum_primeFactors, Finset.sum_subset (hpf_sub hd) fun q _ hqn ↦
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
      exact (Finset.sum_congr rfl fun q _ ↦ hfac hd q).trans (Finset.mem_piAntidiag.mp hd).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hN_bd n hn0 hnP hnOm⟩, hnP, hnOm⟩
  · intro d₁ hd₁ d₂ hd₂ heq; ext q; rw [← hfac hd₁ q, ← hfac hd₂ q, heq]
  · intro n hn; obtain ⟨hnI, hnP, hnOm⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    let d : ℕ → ℕ := fun p ↦ if p ∈ P then n.factorization p else 0
    refine ⟨d, Finset.mem_piAntidiag.mpr ⟨by
      rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        ← Finset.sum_subset hnP fun q _ hqn ↦
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]),
        ← cardFactors_eq_sum_primeFactors, hnOm],
      fun p hp ↦ by by_contra hpP; simp [d, hpP] at hp⟩, ?_⟩
    have hprod_d : (∏ p ∈ P, p ^ d p) = ∏ p ∈ P, p ^ n.factorization p :=
      Finset.prod_congr rfl fun p hp ↦ by dsimp only [d]; rw [ite_eq_left_iff.mpr (absurd hp)]
    rw [hprod_d, ← Finset.prod_subset hnP (fun q _ hqn ↦ by
      have h0 : n.factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [h0])]
    exact prod_primeFactors_pow_factorization hn0

/-- Dirichlet-series expansion of `blockPoly` over `1 ≤ n ≤ ⌊T^{α_j(T)}⌋₊ ^ blockDeg k j T`. -/
theorem blockPoly_eq_sum_blockCoeff (k : ℝ) (j : ℕ) {T : ℝ} (hT : 1 < T) (s : ℂ) (α : ℝ) :
    blockPoly k j T s α =
      ∑ n ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T),
        (blockCoeff k j T α n : ℂ) * (n : ℂ) ^ (-s) := by
  set K := blockDeg k j T; set N := ⌊T ^ kirilaAlpha j T⌋₊ ^ K
  have hB : 1 ≤ ⌊T ^ kirilaAlpha j T⌋₊ :=
    Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT.le (kirilaAlpha_nonneg j T))
  have hP : ∀ p ∈ primeBlock j T, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hN_bd : ∀ r ∈ Finset.range (K + 1), ∀ n : ℕ, n ≠ 0 →
      (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) →
      ArithmeticFunction.cardFactors n = r → n ≤ N := fun r hr n hn hsub hOm ↦
    le_pow_of_primeFactors_subset hn (fun p hp ↦
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hsub p hp)).1).2) hB
      (hOm.symm ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [blockPoly_def, truncExp_def, ← blockDeg_def]
  have hstep :
      ∑ r ∈ Finset.range (K + 1), ((α : ℂ) * blockPrimePoly j T s) ^ r / (r.factorial : ℂ) =
        ∑ r ∈ Finset.range (K + 1), ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦
            (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ ArithmeticFunction.cardFactors n = r),
          (blockCoeff k j T α n : ℂ) * (n : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [mul_pow, mul_div_assoc, blockPrimePoly_def,
      smooth_pow_div_factorial s (primeBlock j T) hP r N (hN_bd r hr), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnf := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnf.1).1; omega
    have hind : blockIndicator k j T n = 1 := by
      rw [blockIndicator_def]; exact ite_eq_left_iff.mpr fun h ↦
        False.elim (h ⟨hn0, hnf.2.1, hnf.2.2.symm ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩)
    rw [blockCoeff_def, hind, mul_one, hnf.2.2]; push_cast; ring
  have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ) fun r ↦
      (Finset.Icc 1 N).filter (fun n ↦
        (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ ArithmeticFunction.cardFactors n = r) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hn₁ hn₂ ↦
      hne (((Finset.mem_filter.mp hn₁).2.2).symm.trans (Finset.mem_filter.mp hn₂).2.2)
  have hbi : (Finset.range (K + 1)).biUnion (fun r ↦ (Finset.Icc 1 N).filter (fun n ↦
      (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ ArithmeticFunction.cardFactors n = r)) =
      (Finset.Icc 1 N).filter (fun n ↦
        (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ ArithmeticFunction.cardFactors n ≤ K) := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff]
    exact ⟨fun ⟨r, hr, hI, hP, hO⟩ ↦ ⟨hI, hP, hO ▸ hr⟩,
      fun ⟨hI, hP, hO⟩ ↦ ⟨ArithmeticFunction.cardFactors n, hO, hI, hP, rfl⟩⟩
  rw [show (∑ r ∈ Finset.range (K + 1),
      ((α : ℂ) * blockPrimePoly j T s) ^ r / (r.factorial : ℂ)) = _ from hstep,
    ← Finset.sum_biUnion hdisj, hbi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with h
  · rfl
  · have hind0 : blockIndicator k j T n = 0 := by
      rw [blockIndicator_def]; split_ifs with hc
      · exact absurd ⟨hc.2.1, hc.2.2⟩ h
      · rfl
    simp [blockCoeff_def, hind0]

/-- Product decomposition factor `n_j = ∏_{p ∈ primeBlock j T} p^{v_p(n)}`. -/
noncomputable def blockFactor (j : ℕ) (T : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ∈ primeBlock j T), p ^ (n.factorization p)
/-- Definitional unfolding of `blockFactor`. -/
theorem blockFactor_def (j : ℕ) (T : ℝ) (n : ℕ) :
    blockFactor j T n =
      ∏ p ∈ n.primeFactors.filter (· ∈ primeBlock j T), p ^ (n.factorization p) := by rfl
/-- At `n = 0`, `blockFactor j T 0 = 1`. -/
@[simp, grind =] theorem blockFactor_zero (j : ℕ) (T : ℝ) : blockFactor j T 0 = 1 := by
  simp [blockFactor_def]
/-- At `n = 1`, `blockFactor j T 1 = 1`. -/
@[simp, grind =] theorem blockFactor_one (j : ℕ) (T : ℝ) : blockFactor j T 1 = 1 := by
  simp [blockFactor_def]
/-- `blockFactor j T n` is strictly positive for all `j, T, n`. -/
theorem blockFactor_pos (j : ℕ) (T : ℝ) (n : ℕ) : 0 < blockFactor j T n :=
  Finset.prod_pos fun _ hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma blockFactor_mul {j : ℕ} {T : ℝ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    blockFactor j T (m * n) = blockFactor j T m * blockFactor j T n := by
  set U := (m.primeFactors ∪ n.primeFactors).filter (· ∈ primeBlock j T)
  have hsub : ∀ {a : ℕ}, a.primeFactors ⊆ m.primeFactors ∪ n.primeFactors →
      blockFactor j T a = ∏ p ∈ U, p ^ (a.factorization p) := fun {a} hsub_a ↦
    (blockFactor_def j T a).trans (Finset.prod_subset (Finset.filter_subset_filter _ hsub_a)
      fun p hpU hpa ↦ by
        have : p ∉ a.primeFactors := fun h ↦
          hpa (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hpU).2⟩)
        simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])])
  rw [hsub Finset.subset_union_left, hsub Finset.subset_union_right, ← Finset.prod_mul_distrib,
    blockFactor_def, Nat.primeFactors_mul hm hn]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, pow_add]
private lemma primeFactors_blockFactor_subset (j : ℕ) (T : ℝ) (n : ℕ) :
    ∀ p ∈ (blockFactor j T n).primeFactors, p ∈ n.primeFactors.filter (· ∈ primeBlock j T) := by
  intro p hp; have hp_prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_prime (Nat.dvd_of_mem_primeFactors hp)
  have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact (((Nat.dvd_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)).resolve_left
    hp_prime.ne_one) ▸ hq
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

/-- Short Dirichlet polynomial coefficient `a_α(n)`. -/
noncomputable def shortCoeff (M : ℕ) (k T α : ℝ) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
      p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (fun j ↦ primeBlock j T) then
    ∏ j ∈ Finset.Icc 1 (kirilaJ M T), blockCoeff k j T α (blockFactor j T n)
  else 0
/-- Definitional unfolding of `shortCoeff`. -/
theorem shortCoeff_def (M : ℕ) (k T α : ℝ) (n : ℕ) :
    shortCoeff M k T α n =
      if n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
          p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (fun j ↦ primeBlock j T) then
        ∏ j ∈ Finset.Icc 1 (kirilaJ M T), blockCoeff k j T α (blockFactor j T n)
      else 0 := by rfl
/-- At `n = 0`, `shortCoeff M k T α 0 = 0`. -/
@[simp, grind =] theorem shortCoeff_zero (M : ℕ) (k T α : ℝ) :
    shortCoeff M k T α 0 = 0 := by simp [shortCoeff_def]
/-- At `n = 1`, `shortCoeff M k T α 1 = 1`. -/
@[simp, grind =] theorem shortCoeff_one (M : ℕ) (k T α : ℝ) :
    shortCoeff M k T α 1 = 1 := by simp [shortCoeff_def]

/-- Nonnegativity of `shortCoeff` when `0 ≤ α`. -/
theorem shortCoeff_nonneg_of_nonneg (M : ℕ) (k T : ℝ) {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    0 ≤ shortCoeff M k T α n := by
  rw [shortCoeff_def]; split_ifs
  · exact Finset.prod_nonneg fun j _ ↦ by
      rw [blockCoeff_def, blockIndicator_def]
      exact mul_nonneg (div_nonneg (pow_nonneg hα _) (multFuncG_pos _).le)
        (by split_ifs <;> norm_num)
  · exact le_rfl

private noncomputable def shortCoeffPrefix (J : ℕ) (k T α : ℝ) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
      p ∈ (Finset.Icc 1 J).biUnion (fun j ↦ primeBlock j T) then
    ∏ j ∈ Finset.Icc 1 J, blockCoeff k j T α (blockFactor j T n)
  else 0
private lemma rpow_sum_of_pos {ι : Type*} {x : ℝ} (hx : 0 < x) (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← Real.rpow_add hx]
private lemma prod_blockPoly_eq_sum_shortCoeffPrefix (J : ℕ) (k : ℝ) {T : ℝ} (hT : 1 < T)
    (s : ℂ) (α : ℝ) :
    ∏ j ∈ Finset.Icc 1 J, blockPoly k j T s α =
      ∑ n ∈ Finset.Icc 1 (∏ j ∈ Finset.Icc 1 J, ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T),
        (shortCoeffPrefix J k T α n : ℂ) * (n : ℂ) ^ (-s) := by
  set N_j : ℕ → ℕ := fun j ↦ ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T
  induction J with
  | zero => simp [shortCoeffPrefix]
  | succ J ih =>
    set P := ∏ j ∈ Finset.Icc 1 J, N_j j
    have hnot : J + 1 ∉ Finset.Icc 1 J := by simp
    have hIcc : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hnot, mul_comm (blockPoly k (J + 1) T s α), ih,
      blockPoly_eq_sum_blockCoeff k (J + 1) hT s α, Finset.sum_mul_sum,
      ← Finset.sum_product', Finset.prod_insert hnot, mul_comm (N_j (J + 1)) P]
    have hbf_cop : ∀ m d : ℕ, m ≠ 0 → d ≠ 0 →
        (∀ p ∈ m.primeFactors, p ∈ (Finset.Icc 1 J).biUnion (primeBlock · T)) →
        (∀ p ∈ d.primeFactors, p ∈ primeBlock (J + 1) T) →
        (∀ j ∈ Finset.Icc 1 J, blockFactor j T (m * d) = blockFactor j T m) ∧
          blockFactor (J + 1) T (m * d) = d := fun m d hm hd hmP hdP ↦
      ⟨fun j hj ↦ by
        rw [blockFactor_mul hm hd, blockFactor_def (n := d), Finset.filter_eq_empty_iff.mpr
          (fun p hp hpb ↦ Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hj).1
            (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2) hT) hpb (hdP p hp)),
          Finset.prod_empty, mul_one], by
        rw [blockFactor_mul hm hd, blockFactor_def (n := m), blockFactor_def (n := d),
          Finset.filter_eq_empty_iff.mpr (fun p hp ↦ by
            obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp (hmP p hp)
            exact Finset.disjoint_left.mp (primeBlock_disjoint (Finset.mem_Icc.mp hi).1
              (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2) hT) hpi),
          Finset.prod_empty, one_mul, Finset.filter_true_of_mem hdP,
          prod_primeFactors_pow_factorization hd]⟩
    have hextract : ∀ {x : ℕ × ℕ},
        ((shortCoeffPrefix J k T α x.1 : ℂ) * (x.1 : ℂ) ^ (-s)) *
          ((blockCoeff k (J + 1) T α x.2 : ℂ) * (x.2 : ℂ) ^ (-s)) ≠ 0 →
        (x.1 ≠ 0 ∧ ∀ p ∈ x.1.primeFactors, p ∈ (Finset.Icc 1 J).biUnion (primeBlock · T)) ∧
          (x.2 ≠ 0 ∧ ∀ p ∈ x.2.primeFactors, p ∈ primeBlock (J + 1) T) := fun {x} hx ↦ by
      have h1 : shortCoeffPrefix J k T α x.1 ≠ 0 := fun h0 ↦ by simp [h0] at hx
      have h2 : blockIndicator k (J + 1) T x.2 ≠ 0 := fun h0 ↦ by simp [blockCoeff_def, h0] at hx
      dsimp only [shortCoeffPrefix] at h1; rw [blockIndicator_def] at h2
      split_ifs at h1 with c1 <;> [skip; exact absurd rfl h1]
      split_ifs at h2 with c2 <;> [exact ⟨c1, ⟨c2.1, c2.2.1⟩⟩; exact absurd rfl h2]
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
      have hs_ne : shortCoeffPrefix (J + 1) k T α n ≠ 0 := fun h0 ↦ by simp [h0] at hne
      dsimp only [shortCoeffPrefix] at hs_ne
      split_ifs at hs_ne with hcond <;> [skip; exact absurd rfl hs_ne]
      rw [hIcc, Finset.prod_insert hnot] at hs_ne
      have hd_ne : blockCoeff k (J + 1) T α (blockFactor (J + 1) T n) ≠ 0 :=
        fun h0 ↦ hs_ne (mul_eq_zero_of_left h0 _)
      set d := blockFactor (J + 1) T n; set m := ∏ j ∈ Finset.Icc 1 J, blockFactor j T n
      have hmd : m * d = n := by
        have := prod_blockFactor_eq_self hT hcond.1 hcond.2
        rw [hIcc, Finset.prod_insert hnot, mul_comm] at this; exact this
      have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hmd; exact hcond.1 hmd.symm
      have hd0 : d ≠ 0 := (blockFactor_pos (J + 1) T n).ne'
      have hmP : ∀ p ∈ m.primeFactors,
          p ∈ (Finset.Icc 1 J).biUnion (primeBlock · T) := fun p hp ↦ by
        obtain ⟨j, hj, hpd⟩ := prime_dvd_finset_prod (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_biUnion.mpr ⟨j, hj, (Finset.mem_filter.mp
          (primeFactors_blockFactor_subset j T n p (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, hpd, (blockFactor_pos j T n).ne'⟩))).2⟩
      have hdP : ∀ p ∈ d.primeFactors, p ∈ primeBlock (J + 1) T := fun p hp ↦
        (Finset.mem_filter.mp (primeFactors_blockFactor_subset (J + 1) T n p hp)).2
      have hms_eq : shortCoeffPrefix J k T α m =
          ∏ j ∈ Finset.Icc 1 J, blockCoeff k j T α (blockFactor j T n) := by
        dsimp only [shortCoeffPrefix]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨hm0, hmP⟩ hc)]
        exact Finset.prod_congr rfl fun j hj ↦ by
          have := (hbf_cop m d hm0 hd0 hmP hdP).1 j hj; rw [hmd] at this; rw [this]
      have hm_ne : shortCoeffPrefix J k T α m ≠ 0 :=
        hms_eq ▸ right_ne_zero_of_mul hs_ne
      have hm_le : m ≤ P := Finset.prod_le_prod fun j hj ↦ by
        by_contra hgt; exact hm_ne (hms_eq ▸ Finset.prod_eq_zero hj
          (blockCoeff_eq_zero_of_gt hT (not_le.mp hgt)))
      have hd_le : d ≤ N_j (J + 1) := by
        by_contra hgt; exact hd_ne (blockCoeff_eq_zero_of_gt hT (not_le.mp hgt))
      refine ⟨(m, d), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hm_le⟩,
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, hd_le⟩⟩, ?_, hmd⟩
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hm_ne)
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hm0))))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd_ne)
          (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hd0))))
    · intro x _ hne
      obtain ⟨hm, hd⟩ := hextract hne
      have hprod_cond : x.1 * x.2 ≠ 0 ∧
          ∀ p ∈ (x.1 * x.2).primeFactors,
            p ∈ (Finset.Icc 1 (J + 1)).biUnion (primeBlock · T) := by
        refine ⟨mul_ne_zero hm.1 hd.1, fun p hp ↦ ?_⟩
        rw [Nat.primeFactors_mul hm.1 hd.1, Finset.mem_union] at hp
        rcases hp with hpm | hpd
        · obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp (hm.2 p hpm)
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩, hpj⟩
        · exact Finset.mem_biUnion.mpr ⟨J + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hd.2 p hpd⟩
      have hcop := hbf_cop x.1 x.2 hm.1 hd.1 hm.2 hd.2
      have hsc_eq : shortCoeffPrefix (J + 1) k T α (x.1 * x.2) =
          shortCoeffPrefix J k T α x.1 * blockCoeff k (J + 1) T α x.2 := by
        dsimp only [shortCoeffPrefix]
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hprod_cond hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hm hc), hIcc, Finset.prod_insert hnot,
          mul_comm (blockCoeff k (J + 1) T α _), hcop.2]
        congr 1; exact Finset.prod_congr rfl fun j hj ↦ by rw [hcop.1 j hj]
      rw [hsc_eq, Complex.ofReal_mul, natCast_mul_cpow_neg]; ring
private lemma prod_floor_kirilaAlpha_pow_le {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    1 < T ∧ ((∏ j ∈ Finset.Icc 1 (kirilaJ M T),
        ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T : ℕ) : ℝ) ≤
      T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) := by
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [Real.exp_pos (10 ^ ((M : ℝ) / 2))])).trans_le hT
  refine ⟨hT1, ?_⟩
  push_cast
  have hprod_le : (∏ j ∈ Finset.Icc 1 (kirilaJ M T),
      (⌊T ^ kirilaAlpha j T⌋₊ : ℝ) ^ blockDeg k j T) ≤
      ∏ j ∈ Finset.Icc 1 (kirilaJ M T), T ^ (kirilaAlpha j T * (blockDeg k j T : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le (Real.rpow_nonneg (by linarith) _)) _).trans_eq
        (by rw [← Real.rpow_natCast _ (blockDeg k j T), ← Real.rpow_mul (by linarith)])
  exact (hprod_le.trans_eq (rpow_sum_of_pos (zero_lt_one.trans hT1) _ _)).trans
    (Real.rpow_le_rpow_of_exponent_le hT1.le (sum_kirilaAlpha_mul_blockDeg_le hk hM hT))
private lemma shortCoeff_eq_zero_of_prod_lt {M : ℕ} {k T α : ℝ} (hT : 1 < T) {n : ℕ}
    (hn : (∏ j ∈ Finset.Icc 1 (kirilaJ M T), ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T) < n) :
    shortCoeff M k T α n = 0 := by
  by_contra hne0; rw [shortCoeff_def] at hne0; split_ifs at hne0 with hcond
  · have hle : n ≤ ∏ j ∈ Finset.Icc 1 (kirilaJ M T), ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T := by
      rw [← prod_blockFactor_eq_self hT hcond.1 hcond.2]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      by_contra hgt
      exact hne0 (Finset.prod_eq_zero hj (blockCoeff_eq_zero_of_gt hT (not_le.mp hgt)))
    omega
  · exact absurd rfl hne0

/-- Support bound for `shortCoeff`: vanishes for `n > T^{40 e^2 k 10^{-M/4}}`. -/
theorem shortCoeff_eq_zero_of_gt {M : ℕ} {k T α : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) {n : ℕ}
    (hn : T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) < (n : ℝ)) :
    shortCoeff M k T α n = 0 := by
  obtain ⟨hT1, hP⟩ := prod_floor_kirilaAlpha_pow_le hk hM hT
  exact shortCoeff_eq_zero_of_prod_lt hT1 (Nat.cast_lt.mp (hP.trans_lt hn))
/-- Short Dirichlet series expansion of `shortPoly` over `1 ≤ n ≤ ⌊T^{40 e^2 k 10^{-M/4}}⌋₊`. -/
theorem shortPoly_eq_sum_shortCoeff {M : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (s : ℂ) (α : ℝ) :
    shortPoly M k T s α =
      ∑ n ∈ Finset.Icc 1 ⌊T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4))⌋₊,
        (shortCoeff M k T α n : ℂ) * (n : ℂ) ^ (-s) := by
  obtain ⟨hT1, hN₁_real⟩ := prod_floor_kirilaAlpha_pow_le hk hM hT
  have hpre : shortPoly M k T s α =
      ∑ n ∈ Finset.Icc 1 (∏ j ∈ Finset.Icc 1 (kirilaJ M T),
          ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T),
        (shortCoeff M k T α n : ℂ) * (n : ℂ) ^ (-s) := by
    simpa only [shortPoly_def, shortCoeff_def, shortCoeffPrefix] using
      prod_blockPoly_eq_sum_shortCoeffPrefix (kirilaJ M T) k hT1 s α
  rw [hpre]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_floor hN₁_real)) fun n hn hn₁ ↦ ?_
  have hn_gt : (∏ j ∈ Finset.Icc 1 (kirilaJ M T), ⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T) < n := by
    have := Finset.mem_Icc.mp hn
    by_contra hle; exact hn₁ (Finset.mem_Icc.mpr ⟨this.1, not_lt.mp hle⟩)
  simp [shortCoeff_eq_zero_of_prod_lt hT1 hn_gt]
private lemma abs_blockCoeff_le_exp_card (k : ℝ) (j : ℕ) (T α : ℝ) {m : ℕ} :
    |blockCoeff k j T α m| ≤ Real.exp (|α| * (m.primeFactors.card : ℝ)) := by
  have hind : |blockIndicator k j T m| ≤ 1 := by rw [blockIndicator_def]; split_ifs <;> norm_num
  have hdiv : |α ^ ArithmeticFunction.cardFactors m / multFuncG m| ≤
      Real.exp (|α| * (m.primeFactors.card : ℝ)) := by
    rw [abs_div, abs_pow, abs_of_pos (multFuncG_pos m), cardFactors_eq_sum_primeFactors,
      ← Finset.prod_pow_eq_pow_sum, multFuncG_def, ← Finset.prod_div_distrib]
    exact ((Finset.prod_le_prod₀
      (fun _ _ ↦ div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
      (fun _ _ ↦ Real.pow_div_factorial_le_exp |α| (abs_nonneg α) _)).trans_eq
      (Finset.prod_const _)).trans_eq (by rw [← Real.exp_nat_mul, mul_comm])
  rw [blockCoeff_def, abs_mul]
  exact (mul_le_mul_of_nonneg_left hind (abs_nonneg _)).trans (by simpa using hdiv)
/-- Coefficient bound `|a_α(n)| ≤ exp (|α| ω(n))`. -/
theorem abs_shortCoeff_le_exp_omega {M : ℕ} {k T : ℝ} (hT : 1 < T) (α : ℝ) (n : ℕ) :
    |shortCoeff M k T α n| ≤ Real.exp (|α| * (ArithmeticFunction.cardDistinctFactors n : ℝ)) := by
  rw [shortCoeff_def]; split_ifs with hcond
  · rw [Finset.abs_prod]
    have hcard_sum : ∑ j ∈ Finset.Icc 1 (kirilaJ M T), (blockFactor j T n).primeFactors.card ≤
        n.primeFactors.card := by
      have hsub := Finset.sum_le_sum (s := Finset.Icc 1 (kirilaJ M T)) fun j _ ↦
        Finset.card_le_card (fun p hp ↦ primeFactors_blockFactor_subset j T n p hp)
      rw [← Finset.card_biUnion (pairwiseDisjoint_filter_primeBlock (kirilaJ M T) hT n)] at hsub
      exact hsub.trans (Finset.card_le_card fun p hp ↦
        (Finset.mem_filter.mp (Finset.mem_biUnion.mp hp).choose_spec.2).1)
    exact ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      (fun j _ ↦ abs_blockCoeff_le_exp_card k j T α)).trans_eq
      (by rw [← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum])).trans (by
        rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_sum) (abs_nonneg _)))
  · rw [abs_zero]; positivity

/-- Submultiplicativity `|a_α(m * n)| ≤ |a_α(m)| * |a_α(n)|`. -/
theorem abs_shortCoeff_mul_le (M : ℕ) (k T α : ℝ) (m n : ℕ) :
    |shortCoeff M k T α (m * n)| ≤ |shortCoeff M k T α m| * |shortCoeff M k T α n| := by
  by_cases h0 : shortCoeff M k T α (m * n) = 0; · rw [h0, abs_zero]; positivity
  have hsc := h0; rw [shortCoeff_def] at hsc; split_ifs at hsc with hcond
  · have hm0 : m ≠ 0 := left_ne_zero_of_mul hcond.1
    have hn0 : n ≠ 0 := right_ne_zero_of_mul hcond.1
    have hmp : ∀ p ∈ m.primeFactors,
        p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T) := fun p hp ↦
      hcond.2 p (by rw [Nat.primeFactors_mul hm0 hn0]; exact Finset.mem_union_left _ hp)
    have hnp : ∀ p ∈ n.primeFactors,
        p ∈ (Finset.Icc 1 (kirilaJ M T)).biUnion (primeBlock · T) := fun p hp ↦
      hcond.2 p (by rw [Nat.primeFactors_mul hm0 hn0]; exact Finset.mem_union_right _ hp)
    have hterm : ∀ j ∈ Finset.Icc 1 (kirilaJ M T),
        |blockCoeff k j T α (blockFactor j T (m * n))| ≤
          |blockCoeff k j T α (blockFactor j T m)| *
            |blockCoeff k j T α (blockFactor j T n)| := fun j hj ↦ by
      have hind : blockIndicator k j T (blockFactor j T (m * n)) ≠ 0 := fun hz ↦
        hsc (Finset.prod_eq_zero hj (by simp [blockCoeff_def, hz]))
      rw [blockIndicator_def] at hind; split_ifs at hind with hbi
      · set A := blockFactor j T m; set B := blockFactor j T n
        have hA0 : A ≠ 0 := (blockFactor_pos j T m).ne'
        have hB0 : B ≠ 0 := (blockFactor_pos j T n).ne'
        have hAB : blockFactor j T (m * n) = A * B := blockFactor_mul hm0 hn0
        have hOm := ArithmeticFunction.cardFactors_mul hA0 hB0
        have hdeg_le : ArithmeticFunction.cardFactors (A * B) ≤ blockDeg k j T := hAB ▸ hbi.2.2
        have hIA : blockIndicator k j T A = 1 := by
          rw [blockIndicator_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hA0, fun p hp ↦
            (Finset.mem_filter.mp (primeFactors_blockFactor_subset j T m p hp)).2, by omega⟩ hc
        have hIB : blockIndicator k j T B = 1 := by
          rw [blockIndicator_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hB0, fun p hp ↦
            (Finset.mem_filter.mp (primeFactors_blockFactor_subset j T n p hp)).2, by omega⟩ hc
        rw [hAB, blockCoeff_def, blockCoeff_def, blockCoeff_def, hIA, hIB, mul_one, mul_one,
          show blockIndicator k j T (A * B) = 1 by
            rw [blockIndicator_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd (hAB ▸ hbi) hc,
          mul_one, hOm, pow_add, abs_div, abs_div, abs_div, abs_mul,
          abs_of_pos (multFuncG_pos (A * B)), abs_of_pos (multFuncG_pos A),
          abs_of_pos (multFuncG_pos B), div_mul_div_comm]
        exact div_le_div_of_nonneg_left (by positivity)
          (mul_pos (multFuncG_pos A) (multFuncG_pos B)) (multFuncG_mul_le hA0 hB0)
      · exact absurd rfl hind
    rw [shortCoeff_def, shortCoeff_def, shortCoeff_def,
      ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc),
      ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨hm0, hmp⟩ hc),
      ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨hn0, hnp⟩ hc),
      Finset.abs_prod, Finset.abs_prod, Finset.abs_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
  · exact absurd rfl hsc

private lemma omega_le_log_div_log_log {Cω : ℝ} (hCω : 0 < Cω)
    (hω : ∀ n : ℕ, 3 ≤ n → (n.primeFactors.card : ℝ) ≤
      Real.log n / Real.log (Real.log n) * (1 + Cω / Real.log (Real.log n)))
    {T : ℝ} (hT : Real.exp (Real.exp 10) ≤ T) {n : ℕ} (hn1 : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
      (Real.log T / Real.log (Real.log T)) * (1 + 2 * Cω / Real.log (Real.log T)) := by
  set L := Real.log T; set LL := Real.log (Real.log T)
  have hlogT : Real.exp 10 ≤ L := by
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hLL : 10 ≤ LL := by simpa [LL, L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT
  have hLL_pos : 0 < LL := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 10) hlogT
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  rcases le_or_gt (Real.log n) (Real.log 2 * (L / LL)) with hsmall | hbig
  · have h2pow : (2 : ℕ) ^ n.primeFactors.card ≤ n :=
      ((Finset.prod_const 2).symm.le.trans
        (Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)).trans
        (Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n))
    have hlog_2pow : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity)
        (show (2 : ℝ) ^ n.primeFactors.card ≤ n by exact_mod_cast h2pow)
    exact (le_of_mul_le_mul_right ((hlog_2pow.trans hsmall).trans_eq (mul_comm _ _))
      (Real.log_pos one_lt_two)).trans (le_mul_of_one_le_right (div_nonneg hL_pos.le hLL_pos.le)
        (by linarith [show 0 ≤ 2 * Cω / LL by positivity]))
  · have hL_cube : LL ^ 3 / 6 ≤ L := by
      have hexp_sum := Real.sum_le_exp_of_nonneg hLL_pos.le 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hexp_sum
      have hexp_LL : Real.exp LL = L := Real.exp_log hL_pos
      norm_num at hexp_sum; nlinarith [sq_nonneg LL]
    have hLL2 : (100 : ℝ) ≤ LL ^ 2 := by nlinarith
    have hLL3 : 100 * LL ≤ LL ^ 3 := by
      have := mul_le_mul_of_nonneg_right hLL2 hLL_pos.le; linarith
    have hratio_gt : 16 < L / LL := (lt_div_iff₀ hLL_pos).mpr (by linarith)
    have hlogn_gt11 : 11 < Real.log n := by nlinarith [Real.log_two_gt_d9]
    have he1_le_logn : Real.exp 1 ≤ Real.log n := by linarith [Real.exp_one_lt_d9]
    have hn3 : 3 ≤ n := by
      have hlog3_lt : Real.log 3 < 11 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      by_contra hlt3
      have hn_le3 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
      linarith [Real.log_le_log (Nat.cast_pos.mpr hn1) hn_le3]
    have hlln_ge : LL / 2 ≤ Real.log (Real.log n) := by
      have hlogLL : Real.log LL ≤ LL / Real.exp 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hLL_pos (Real.exp_pos 1))
        rw [Real.log_div hLL_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h; linarith
      have hloglog2 : -1 < Real.log (Real.log 2) := by
        have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
          rw [inv_eq_one_div, one_div_lt_one_div (Real.exp_pos 1) zero_lt_two]
          linarith [Real.exp_one_gt_d9]
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-1))
          (by rw [Real.exp_neg]; linarith [Real.log_two_gt_d9] : Real.exp (-1 : ℝ) < Real.log 2)
      have hll_lo := Real.log_le_log (by positivity) hbig.le
      rw [Real.log_mul (Real.log_pos one_lt_two).ne' (div_pos hL_pos hLL_pos).ne',
        Real.log_div hL_pos.ne' hLL_pos.ne', show Real.log L = LL from rfl] at hll_lo
      have hinv_e : LL / Real.exp 1 ≤ LL / (5 / 2 : ℝ) :=
        div_le_div_of_nonneg_left hLL_pos.le (by norm_num) (by linarith [Real.exp_one_gt_d9])
      linarith
    have hlln_pos : 0 < Real.log (Real.log n) := by linarith
    have hmono : Real.log n / Real.log (Real.log n) ≤ L / LL := by
      have hlog_u_ge1 : 1 ≤ Real.log (Real.log n) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1_le_logn
      have hlogn_le : Real.log n ≤ L := Real.log_le_log (Nat.cast_pos.mpr hn1) hnT
      have hlog_div := Real.log_le_sub_one_of_pos (div_pos hL_pos (by linarith : 0 < Real.log n))
      rw [Real.log_div hL_pos.ne' (by linarith : Real.log n ≠ 0)] at hlog_div
      have hmul : Real.log n * Real.log L - Real.log n * Real.log (Real.log n) ≤
          L - Real.log n := calc
        Real.log n * Real.log L - Real.log n * Real.log (Real.log n)
            = Real.log n * (Real.log L - Real.log (Real.log n)) := by ring
        _ ≤ Real.log n * (L / Real.log n - 1) := mul_le_mul_of_nonneg_left hlog_div (by linarith)
        _ = L - Real.log n := by field_simp [(by linarith : Real.log n ≠ 0)]
      have hvu := le_mul_of_one_le_right (by linarith : 0 ≤ L - Real.log n) hlog_u_ge1
      exact (div_le_div_iff₀ hlln_pos hLL_pos).mpr
        (by rw [show Real.log L = LL from rfl] at hmul; linarith)
    have h1C : 1 + Cω / Real.log (Real.log n) ≤ 1 + 2 * Cω / LL := by
      have hdiv := (div_le_div_iff₀ hlln_pos hLL_pos).mpr
        (by nlinarith : Cω * LL ≤ 2 * Cω * Real.log (Real.log n))
      linarith
    exact (hω n hn3).trans
      (mul_le_mul hmono h1C (by positivity) (div_nonneg hL_pos.le hLL_pos.le))

/-- Upper bound for `‖shortPoly M k T s α‖` in the half-plane `Re(s) ≥ -1 / log T`. -/
theorem norm_shortPoly_le :
    ∃ C > 0, ∀ {M : ℕ} {k T : ℝ} {s : ℂ} (α : ℝ),
      0 < k → 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) →
      40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 →
      Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T → -(1 / Real.log T) ≤ s.re →
      ‖shortPoly M k T s α‖ ≤ Real.exp (|α| * (Real.log T / Real.log (Real.log T)) *
          (1 + C / Real.log (Real.log T))) *
        T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) * (1 + 1 / Real.log T)) := by
  obtain ⟨Cω, hCω, hω⟩ := exists_card_primeFactors_le_div_log_log
  refine ⟨2 * Cω, by positivity, fun {M k T s} α hk hM hE hT hs ↦ ?_⟩
  set E : ℝ := 40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)
  have hM3 : 3 ≤ M := by
    have h20 : (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) =
        (20 : ℝ) ^ (-(3 / 4 : ℝ)) * (10 : ℝ) ^ (3 * (M : ℝ) / 4) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_intCast,
        ← Real.rpow_mul (by norm_num)]; congr 2; push_cast; ring
    have hexp : (10 : ℝ) ^ (-(M : ℝ) / 4) * (10 : ℝ) ^ M =
        (10 : ℝ) ^ (3 * (M : ℝ) / 4) := by
      rw [← Real.rpow_natCast (10 : ℝ) M, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have h1 : (40 : ℝ) ≤ (20 : ℝ) ^ (-(3 / 4 : ℝ)) * (10 : ℝ) ^ M := calc
      (40 : ℝ) ≤ 40 * (Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))) := by
        linarith
      _ = E * ((20 : ℝ) ^ (-(3 / 4 : ℝ)) * (10 : ℝ) ^ M) := by
        rw [h20, ← hexp]; dsimp only [E]; ring
      _ ≤ 1 * ((20 : ℝ) ^ (-(3 / 4 : ℝ)) * (10 : ℝ) ^ M) :=
        mul_le_mul_of_nonneg_right hE (by positivity)
      _ = (20 : ℝ) ^ (-(3 / 4 : ℝ)) * (10 : ℝ) ^ M := one_mul _
    have hmul : (40 : ℝ) * (20 : ℝ) ^ (3 / 4 : ℝ) ≤ (10 : ℝ) ^ M :=
      ((mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num) _)).trans_eq
        (mul_right_comm _ _ _)).trans_eq (by
          rw [← Real.rpow_add (by norm_num), show -(3 / 4 : ℝ) + 3 / 4 = 0 by ring,
            Real.rpow_zero, one_mul])
    have h5_20 : (5 : ℝ) < (20 : ℝ) ^ (3 / 4 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 4 (by positivity)
        (by rw [← Real.rpow_natCast ((20 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
            norm_num)
    by_contra hlt; nlinarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by omega : M ≤ 2)]
  have h10_ge : 10 ≤ (10 : ℝ) ^ ((M : ℝ) / 2) := (Real.rpow_one 10).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have : (3 : ℝ) ≤ M := Nat.cast_le.mpr hM3; linarith))
  have hT_exp10 : Real.exp (Real.exp 10) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h10_ge)).trans hT
  have hlogT : Real.exp 10 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_exp10
  set L := Real.log T; set LL := Real.log (Real.log T)
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 10) hlogT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_exp10
  have hT1 : 1 < T := (Real.log_pos_iff hT_pos.le).mp hL_pos
  have hTE_le_T : T ^ E ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT1.le hE).trans_eq (Real.rpow_one T)
  rw [shortPoly_eq_sum_shortCoeff hk hM hT s α]
  have hterm_bd : ∀ n ∈ Finset.Icc 1 ⌊T ^ E⌋₊,
      ‖(shortCoeff M k T α n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        Real.exp (|α| * (L / LL) * (1 + 2 * Cω / LL)) * T ^ (E / L) := fun n hn ↦ by
    obtain ⟨hn1, hn_le⟩ := Finset.mem_Icc.mp hn
    have hn_le_TE : (n : ℝ) ≤ T ^ E :=
      (Nat.cast_le.mpr hn_le).trans (Nat.floor_le (Real.rpow_nonneg hT_pos.le _))
    have hcoeff : |shortCoeff M k T α n| ≤ Real.exp (|α| * (L / LL) * (1 + 2 * Cω / LL)) :=
      (abs_shortCoeff_le_exp_omega hT1 α n).trans (Real.exp_le_exp.mpr (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (omega_le_log_div_log_log hCω hω hT_exp10 hn1 (hn_le_TE.trans hTE_le_T))
          (abs_nonneg α)))
    have hn_rpow : (n : ℝ) ^ (-s.re) ≤ T ^ (E / L) := calc
      (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (1 / L) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)
      _ ≤ (T ^ E) ^ (1 / L) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le_TE (by positivity)
      _ = T ^ (E / L) := by rw [← Real.rpow_mul hT_pos.le, mul_one_div]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (by omega)) (-s), Complex.neg_re]
    exact mul_le_mul hcoeff hn_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_nonneg _)
  calc ‖∑ n ∈ Finset.Icc 1 ⌊T ^ E⌋₊, (shortCoeff M k T α n : ℂ) * (n : ℂ) ^ (-s)‖
      ≤ ∑ _ ∈ Finset.Icc 1 ⌊T ^ E⌋₊,
          Real.exp (|α| * (L / LL) * (1 + 2 * Cω / LL)) * T ^ (E / L) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
    _ ≤ T ^ E * (Real.exp (|α| * (L / LL) * (1 + 2 * Cω / LL)) * T ^ (E / L)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        gcongr; exact Nat.floor_le (Real.rpow_nonneg hT_pos.le _)
    _ = Real.exp (|α| * (L / LL) * (1 + 2 * Cω / LL)) * T ^ (E * (1 + 1 / L)) := by
        rw [mul_left_comm, mul_assoc, ← Real.rpow_add hT_pos]; congr 2; ring

end Papers.arxiv_2106_03057
