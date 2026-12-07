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

public import Papers.arxiv_2106_05672.InfiniteSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Papers.arxiv_2106_05672.DirichletContinuation
import Papers.arxiv_2106_05672.DirichletSeries
import Papers.arxiv_2106_05672.FibonacciAutomata
import Papers.arxiv_2106_05672.MorphicWords
import Papers.arxiv_2106_05672.ZeckendorfDelta

/-!
# Signed Dirichlet Series `Q(s)` and Theorem 2 (Subsection 5.2 & Section 1)

This module formalizes Subsection 5.2 (Eqs. (25)–(33), Proposition 10) and Theorem 2 of
`arXiv:2106.05672v2`:

1. **Signed Dirichlet series `Q(s)` (Subsection 5.2, Eqs. (25)–(33))**:
   The partial sums `∑_{n=1}^{N} s(n) / δ(n)^s` converge to `-P(s)` on `{s | 0 < \mathrm{Re}(s)}`
   (and converge absolutely with `Q(s) = -P(s)` on `{s | 1 < \mathrm{Re}(s)}`), `Q` continues
   meromorphically via `meroQ = -meroP` with `meroQ 0 = 0` and
   `deriv meroQ 0 = ln(β) (β / √5 - 1)` (Eq. (31)), and the real series `∑_{n ≥ 2} s(n) / δ(n)`
   converges conditionally (not absolutely) to `√5 / β^2 - (√5 / β^4) ln β` (repaired
   Proposition 10).
2. **Theorem 2 (`g0_5_.tex`, lines 84–92) and errata counterexamples**:
   Combining Propositions 8–10 and Corollary 3 with Proposition 11
   (`one_div_delta_eq_sqrt_five_div`), all five fractional-part infinite series identities of
   Theorem 2 are proved, together with Lean theorems showing that each of the five literal
   right-hand constants printed in `arXiv:2106.05672v2` differs from the true sum.

## Main declarations

* `Papers.arxiv_2106_05672.dirichletQ`, `Papers.arxiv_2106_05672.meroQ`:
  the signed Dirichlet series `Q(s)` and its meromorphic continuation.
* `Papers.arxiv_2106_05672.tendsto_partialSum_dirichletQ_of_pos_re`,
  `Papers.arxiv_2106_05672.hasSum_dirichletQ_of_one_lt_re`,
  `Papers.arxiv_2106_05672.dirichletQ_eq_neg_dirichletP`,
  `Papers.arxiv_2106_05672.meromorphicOn_meroQ`,
  `Papers.arxiv_2106_05672.deriv_meroQ_zero`: convergence, continuation, and `Q'(0)` (Eq. (31)).
* `Papers.arxiv_2106_05672.tendsto_partialSum_seqS_div_delta`,
  `Papers.arxiv_2106_05672.not_summable_abs_seqS_div_delta`: repaired Proposition 10 and
  non-absolute convergence.
* `Papers.arxiv_2106_05672.theorem2_part1`, `Papers.arxiv_2106_05672.theorem2_part2`,
  `Papers.arxiv_2106_05672.theorem2_part3`, `Papers.arxiv_2106_05672.theorem2_part4`,
  `Papers.arxiv_2106_05672.tendsto_partialSum_theorem2_part5`: all five fractional-part series
  identities of Theorem 2.

## Source correspondence

* Section 1, Theorem 2 (`g0_5_.tex`, lines 84–92).
* Section 5, Subsection 5.2, Proposition 10, Equations (25)–(33)
  (`g0_5_.tex`, lines 518–604).
-/

public section

namespace Papers.arxiv_2106_05672

open scoped Topology Real
open Complex Filter Set

/-! ### 1. Definitions of `dirichletQ` and `meroQ` -/

/-- The signed Dirichlet series `Q(s) = ∑_{n ≥ 1} s(n) / δ(n)^s`. -/
noncomputable def dirichletQ (s : ℂ) : ℂ :=
  ∑' n : ℕ, (seqS (n + 1) : ℂ) / (delta (n + 1) : ℂ) ^ s

/-- Explicit unfolding of `dirichletQ`. -/
theorem dirichletQ_def (s : ℂ) :
    dirichletQ s = ∑' n : ℕ, (seqS (n + 1) : ℂ) / (delta (n + 1) : ℂ) ^ s := by
  rfl

/-- Global meromorphic continuation of `Q(s)` via `-meroP s`. -/
noncomputable def meroQ (s : ℂ) : ℂ :=
  -meroP s

/-- Explicit unfolding of `meroQ`. -/
theorem meroQ_def (s : ℂ) : meroQ s = -meroP s := by
  rfl

/-! ### 2. Subsection 5.2: Continuation of `Q(s)`, `Q'(0)` (Eq. (31)), and Proposition 10 -/

private lemma partialSum_seqS_div_delta_cpow (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (seqS (n + 1) : ℂ) / (delta (n + 1) : ℂ) ^ s) =
      -(∑ k ∈ Finset.range N, (seqR (k + 2) : ℂ) *
          (1 / (delta (k + 1) : ℂ) ^ s - 1 / (delta (k + 2) : ℂ) ^ s)) -
        (seqR (N + 2) : ℂ) / (delta (N + 1) : ℂ) ^ s := by
  induction N with
  | zero =>
    simp [seqS_one, seqR_two]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hS : (seqS (N + 2) : ℂ) = (seqR (N + 2) : ℂ) - (seqR (N + 3) : ℂ) := by
      exact_mod_cast seqS_eq_seqR_sub_succ (by omega : 1 ≤ N + 2)
    rw [hS]
    ring

private lemma tendsto_seqR_div_delta_cpow_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ (seqR (N + 2) : ℂ) / (delta (N + 1) : ℂ) ^ s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun N : ℕ ↦ 1 / delta (N + 1) ^ s.re) (fun N ↦ ?_) ?_
  · rw [norm_div, Complex.norm_intCast, Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos N)]
    have hR : |(seqR (N + 2) : ℝ)| ≤ 1 := by exact_mod_cast abs_seqR_le_one (N + 2)
    exact div_le_div_of_nonneg_right hR (Real.rpow_nonneg (delta_succ_pos N).le _)
  · exact tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hs).comp (tendsto_delta_atTop.comp (tendsto_add_atTop_nat 1)))

/-- On `{s | 0 < \mathrm{Re}(s)}`, the partial sums `∑_{n=1}^{N} s(n) / δ(n)^s` converge to
`-P(s)`. -/
theorem tendsto_partialSum_dirichletQ_of_pos_re {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (seqS (n + 1) : ℂ) / (delta (n + 1) : ℂ) ^ s)
      atTop (𝓝 (-dirichletP s)) := by
  rw [← tendsto_add_atTop_iff_nat 1, dirichletP_def]
  have hP : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (seqR (k + 2) : ℂ) *
      (1 / (delta (k + 1) : ℂ) ^ s - 1 / (delta (k + 2) : ℂ) ^ s)) atTop
      (𝓝 (∑' n : ℕ, (seqR (n + 2) : ℂ) *
        (1 / (delta (n + 1) : ℂ) ^ s - 1 / (delta (n + 2) : ℂ) ^ s))) :=
    ((summable_norm_dirichletP hs).of_norm.hasSum).tendsto_sum_nat
  have hlim : Tendsto (fun N : ℕ ↦
      -(∑ k ∈ Finset.range N, (seqR (k + 2) : ℂ) *
          (1 / (delta (k + 1) : ℂ) ^ s - 1 / (delta (k + 2) : ℂ) ^ s)) -
        (seqR (N + 2) : ℂ) / (delta (N + 1) : ℂ) ^ s)
      atTop (𝓝 (-(∑' n : ℕ, (seqR (n + 2) : ℂ) *
        (1 / (delta (n + 1) : ℂ) ^ s - 1 / (delta (n + 2) : ℂ) ^ s)) - 0)) :=
    hP.neg.sub (tendsto_seqR_div_delta_cpow_zero hs)
  rw [sub_zero] at hlim
  refine hlim.congr fun N ↦ ?_
  exact (partialSum_seqS_div_delta_cpow s N).symm

/-- On `{s | 1 < \mathrm{Re}(s)}`, `∑_{n ≥ 1} s(n) / δ(n)^s` converges unconditionally to
`-P(s)`. -/
theorem hasSum_dirichletQ_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (seqS (n + 1) : ℂ) / (delta (n + 1) : ℂ) ^ s) (-dirichletP s) := by
  have hsumm : Summable (fun n : ℕ ↦ (seqS (n + 1) : ℂ) / (delta (n + 1) : ℂ) ^ s) := by
    refine .of_norm_bounded ((summable_norm_dirichletF hs).mul_left 2) fun n ↦ ?_
    rw [norm_div, Complex.norm_intCast, one_div, norm_inv]
    have hS : |(seqS (n + 1) : ℝ)| ≤ 2 := by exact_mod_cast abs_seqS_le_two (n + 1)
    calc |(seqS (n + 1) : ℝ)| / ‖(delta (n + 1) : ℂ) ^ s‖
        ≤ 2 / ‖(delta (n + 1) : ℂ) ^ s‖ := div_le_div_of_nonneg_right hS (norm_nonneg _)
      _ = 2 * ‖(delta (n + 1) : ℂ) ^ s‖⁻¹ := div_eq_mul_inv _ _
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat
    (tendsto_partialSum_dirichletQ_of_pos_re (by linarith)) ▸ hsumm.hasSum

/-- On `{s | 1 < \mathrm{Re}(s)}`, `Q(s) = -P(s)`. -/
theorem dirichletQ_eq_neg_dirichletP {s : ℂ} (hs : 1 < s.re) :
    dirichletQ s = -dirichletP s :=
  (hasSum_dirichletQ_of_one_lt_re hs).tsum_eq

/-- `meroQ` agrees with `dirichletQ` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem meroQ_eqOn_dirichletQ : EqOn meroQ dirichletQ {s : ℂ | 1 < s.re} := by
  intro s hs
  have hs' : 1 < s.re := hs
  rw [meroQ_def, meroP_eqOn_dirichletP (by linarith : 0 < s.re), dirichletQ_eq_neg_dirichletP hs']

/-- `meroQ` is meromorphic on `univ : Set ℂ`. -/
theorem meromorphicOn_meroQ : MeromorphicOn meroQ univ :=
  meromorphicOn_meroP.neg

/-- `meroQ` is analytic at `s = 0`. -/
theorem analyticAt_meroQ_zero : AnalyticAt ℂ meroQ 0 :=
  analyticAt_meroP_zero.neg

/-- `meroQ 0 = 0`. -/
theorem meroQ_zero : meroQ 0 = 0 := by
  simp [meroQ_def, meroP_zero]

/-- Equation (31): `HasDerivAt meroQ (ln(β) (β / √5 - 1)) 0`. -/
theorem hasDerivAt_meroQ_zero :
    HasDerivAt meroQ ((Real.log beta : ℂ) * (((beta / √5 - 1 : ℝ) : ℂ))) 0 := by
  have hd := hasDerivAt_meroP_zero.neg
  have hreal : -((beta - 1) / √5) = beta / √5 - 1 := by
    have h5ne : (√5 : ℝ) ≠ 0 := by positivity
    field_simp [h5ne]
    linarith
  have hval : -((Real.log beta : ℂ) * (((beta - 1) / √5 : ℝ) : ℂ)) =
      (Real.log beta : ℂ) * (((beta / √5 - 1 : ℝ) : ℂ)) := by
    rw [← mul_neg, ← Complex.ofReal_neg, hreal]
  rw [hval] at hd
  exact hd

/-- Equation (31): `deriv meroQ 0 = ln(β) (β / √5 - 1)`. -/
theorem deriv_meroQ_zero :
    deriv meroQ 0 = (Real.log beta : ℂ) * (((beta / √5 - 1 : ℝ) : ℂ)) :=
  hasDerivAt_meroQ_zero.deriv

/-- Convergence of the partial sums `∑_{n=1}^{N} s(n) / δ(n)` to `-(√5 / β^4) ln β`. -/
theorem tendsto_partialSum_seqS_div_delta_full :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (seqS (n + 1) : ℝ) / delta (n + 1))
      atTop (𝓝 (-((√5 / beta ^ 4) * Real.log beta))) := by
  have hC := tendsto_partialSum_dirichletQ_of_pos_re (s := 1) (by simp)
  have hre : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, (seqS (n + 1) : ℂ) / (delta (n + 1) : ℂ) ^ (1 : ℂ)).re)
      atTop (𝓝 (-dirichletP 1).re) :=
    (Complex.reCLM.continuous.tendsto _).comp hC
  have hP1 : (-dirichletP 1).re = -((√5 / beta ^ 4) * Real.log beta) := by
    rw [← meroP_eqOn_dirichletP (x := 1) (by simp), meroP_one, Complex.neg_re,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rw [hP1] at hre
  refine hre.congr fun N ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Complex.cpow_one]
  norm_cast

/-- Repaired Proposition 10 (`arXiv:2106.05672v2`, lines 599–604):
the partial sums `∑_{n=2}^{N+1} s(n) / δ(n)` converge conditionally to
`√5 / β^2 - (√5 / β^4) ln β`. -/
theorem tendsto_partialSum_seqS_div_delta :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (seqS (n + 2) : ℝ) / delta (n + 2))
      atTop (𝓝 (√5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta)) := by
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr tendsto_partialSum_seqS_div_delta_full
  have h0 : (seqS 1 : ℝ) / delta 1 = -(√5 / beta ^ 2) := by
    rw [seqS_one, delta_one]
    simp only [Int.cast_neg, Int.cast_one, neg_div, one_div_div]
  have hlim : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range (N + 1), (seqS (n + 1) : ℝ) / delta (n + 1)) -
        (seqS 1 : ℝ) / delta 1)
      atTop (𝓝 (-((√5 / beta ^ 4) * Real.log beta) - (seqS 1 : ℝ) / delta 1)) :=
    hshift.sub tendsto_const_nhds
  have hval : -((√5 / beta ^ 4) * Real.log beta) - (seqS 1 : ℝ) / delta 1 =
      √5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta := by
    rw [h0]; ring
  rw [hval] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [Finset.sum_range_succ']
  ring

/-- The series `∑_{n ≥ 2} s(n) / δ(n)` does not converge absolutely. -/
theorem not_summable_abs_seqS_div_delta :
    ¬ Summable (fun n : ℕ ↦ |(seqS (n + 2) : ℝ) / delta (n + 2)|) := by
  intro habs
  have hcomp : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 3 : ℕ) : ℝ)) := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) habs
    have hS : (1 : ℝ) ≤ |(seqS (n + 2) : ℝ)| := by
      exact_mod_cast one_le_abs_seqS (by omega : 1 ≤ n + 2)
    have hdel_pos : 0 < delta (n + 2) := delta_succ_pos (n + 1)
    have hdel_lt : delta (n + 2) ≤ ((n + 3 : ℕ) : ℝ) := by
      have hlt := (sub_one_lt_delta_and_lt_add_one (by omega : 1 ≤ n + 2)).2
      push_cast at hlt ⊢
      linarith
    rw [abs_div, abs_of_pos hdel_pos]
    exact div_le_div₀ (by positivity) hS hdel_pos hdel_lt
  have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 3).mp
    (by simpa [Nat.cast_add] using hcomp)
  exact Real.not_summable_one_div_natCast (by simpa [one_div] using hshift)

/-! ### 3. Theorem 2 (`g0_5_.tex`, lines 84–92) and errata counterexamples -/

/-- Theorem 2, identity 1 (`arXiv:2106.05672v2`, line 86):
`∑_{n ≥ 2} r(n) (√5 / ((n - 1)√5 - {β(n - 1)} + 1 - f(n - 1)) -
√5 / (n√5 - {β n} + 1 - f(n))) = (√5 / β^4) ln β`. -/
theorem theorem2_part1 :
    (∑' n : ℕ, (seqR (n + 2) : ℝ) *
      (√5 / (((n + 1 : ℕ) : ℝ) * √5 - Int.fract (beta * ((n + 1 : ℕ) : ℝ)) +
          1 - (fibWord (n + 1) : ℝ)) -
        √5 / (((n + 2 : ℕ) : ℝ) * √5 - Int.fract (beta * ((n + 2 : ℕ) : ℝ)) +
          1 - (fibWord (n + 2) : ℝ)))) =
      (√5 / beta ^ 4) * Real.log beta := by
  rw [← tsum_seqR_mul_inv_delta_sub]
  refine tsum_congr fun n ↦ ?_
  rw [one_div_delta_eq_sqrt_five_div (by omega : 1 ≤ n + 1),
    one_div_delta_eq_sqrt_five_div (by omega : 1 ≤ n + 2)]

/-- Theorem 2, identity 2 (`arXiv:2106.05672v2`, line 87):
`∑_{n ≥ 1, d(n) = 1} (√5 / ((n - 1)√5 - {β(n - 1)} + 1 - f(n - 1)) -
√5 / (n√5 - {β n} + 1 - f(n))) = (√5 / β^2) ln β`. -/
theorem theorem2_part2 :
    (∑' n : ℕ, if zeckSuffixClass (n + 1) = 1 then
      √5 / ((n : ℝ) * √5 - Int.fract (beta * (n : ℝ)) + 1 - (fibWord n : ℝ)) -
        √5 / (((n + 1 : ℕ) : ℝ) * √5 - Int.fract (beta * ((n + 1 : ℕ) : ℝ)) +
          1 - (fibWord (n + 1) : ℝ))
    else 0) =
      (√5 / beta ^ 2) * Real.log beta := by
  rw [← tsum_inv_delta_sub_of_zeckSuffixClass_one]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zeckSuffixClass_one]
  · rw [one_div_delta_eq_sqrt_five_div hn,
      one_div_delta_eq_sqrt_five_div (by omega : 1 ≤ n + 1)]

/-- Theorem 2, identity 3 (`arXiv:2106.05672v2`, line 88):
`∑_{n ≥ 1, d(n) = 2} (√5 / ((n - 1)√5 - {β(n - 1)} + 1 - f(n - 1)) -
√5 / (n√5 - {β n} + 1 - f(n))) = (√5 / β^3) ln β`. -/
theorem theorem2_part3 :
    (∑' n : ℕ, if zeckSuffixClass (n + 1) = 2 then
      √5 / ((n : ℝ) * √5 - Int.fract (beta * (n : ℝ)) + 1 - (fibWord n : ℝ)) -
        √5 / (((n + 1 : ℕ) : ℝ) * √5 - Int.fract (beta * ((n + 1 : ℕ) : ℝ)) +
          1 - (fibWord (n + 1) : ℝ))
    else 0) =
      (√5 / beta ^ 3) * Real.log beta := by
  rw [← tsum_inv_delta_sub_of_zeckSuffixClass_two]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zeckSuffixClass_one]
  · rw [one_div_delta_eq_sqrt_five_div hn,
      one_div_delta_eq_sqrt_five_div (by omega : 1 ≤ n + 1)]

/-- Theorem 2, identity 4 (`arXiv:2106.05672v2`, line 89):
`∑_{n ≥ 2} t(n) (√5 / ((n - 1)√5 - {β(n - 1)} + 1 - f(n - 1)) -
√5 / (n√5 - {β n} + 1 - f(n))) = √5 / β^2 - (√5 / β^4) ln β`. -/
theorem theorem2_part4 :
    (∑' n : ℕ, (seqT (n + 2) : ℝ) *
      (√5 / (((n + 1 : ℕ) : ℝ) * √5 - Int.fract (beta * ((n + 1 : ℕ) : ℝ)) +
          1 - (fibWord (n + 1) : ℝ)) -
        √5 / (((n + 2 : ℕ) : ℝ) * √5 - Int.fract (beta * ((n + 2 : ℕ) : ℝ)) +
          1 - (fibWord (n + 2) : ℝ)))) =
      √5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta := by
  rw [← tsum_seqT_mul_inv_delta_sub]
  refine tsum_congr fun n ↦ ?_
  rw [one_div_delta_eq_sqrt_five_div (by omega : 1 ≤ n + 1),
    one_div_delta_eq_sqrt_five_div (by omega : 1 ≤ n + 2)]

/-- Theorem 2, identity 5 (`arXiv:2106.05672v2`, line 90):
the partial sums `∑_{n=2}^{N+1} s(n) √5 / (n√5 - {β n} + 1 - f(n))` converge conditionally to
`√5 / β^2 - (√5 / β^4) ln β`. -/
theorem tendsto_partialSum_theorem2_part5 :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (seqS (n + 2) : ℝ) * √5 /
        (((n + 2 : ℕ) : ℝ) * √5 - Int.fract (beta * ((n + 2 : ℕ) : ℝ)) +
          1 - (fibWord (n + 2) : ℝ)))
      atTop (𝓝 (√5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta)) := by
  refine tendsto_partialSum_seqS_div_delta.congr fun N ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 := one_div_delta_eq_sqrt_five_div (by omega : 1 ≤ n + 2)
  calc (seqS (n + 2) : ℝ) / delta (n + 2)
      = (seqS (n + 2) : ℝ) * (1 / delta (n + 2)) := by ring
    _ = (seqS (n + 2) : ℝ) * √5 /
          (((n + 2 : ℕ) : ℝ) * √5 - Int.fract (beta * ((n + 2 : ℕ) : ℝ)) +
            1 - (fibWord (n + 2) : ℝ)) := by rw [h1]; ring

private lemma sqrt_five_ne_beta : √5 ≠ beta := by
  intro h
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hbsq : beta ^ 2 = beta + 1 := beta_sq
  have hb : beta = (1 + √5) / 2 := rfl
  nlinarith

/-- Discrepancy witness for Proposition 8 / Theorem 2 (1): the true sum `(√5 / β^4) ln β`
differs from the literal preprint constant `((β - 1) / β^2) ln β`. -/
theorem theorem2_part1_literal_ne :
    (√5 / beta ^ 4) * Real.log beta ≠ ((beta - 1) / beta ^ 2) * Real.log beta := by
  intro h
  have hlog : Real.log beta ≠ 0 := (Real.log_pos one_lt_beta).ne'
  have hfac : √5 / beta ^ 4 = (beta - 1) / beta ^ 2 := mul_right_cancel₀ hlog h
  have hb0 : beta ≠ 0 := beta_ne_zero
  have hbsq : beta ^ 2 = beta + 1 := beta_sq
  have hmul := congrArg (· * beta ^ 4) hfac
  have hlhs : √5 / beta ^ 4 * beta ^ 4 = √5 := div_mul_cancel₀ _ (pow_ne_zero 4 hb0)
  have hrhs : (beta - 1) / beta ^ 2 * beta ^ 4 = (beta - 1) * beta ^ 2 := by
    have h4 : beta ^ 4 = beta ^ 2 * beta ^ 2 := by ring
    rw [h4, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hb0)]
  rw [hlhs, hrhs] at hmul
  apply sqrt_five_ne_beta
  nlinarith

/-- Discrepancy witness for Corollary 3 (21) / Theorem 2 (2): the true sum `(√5 / β^2) ln β`
differs from the literal preprint constant `β⁻¹ ln β`. -/
theorem theorem2_part2_literal_ne :
    (√5 / beta ^ 2) * Real.log beta ≠ beta⁻¹ * Real.log beta := by
  intro h
  have hlog : Real.log beta ≠ 0 := (Real.log_pos one_lt_beta).ne'
  have hfac : √5 / beta ^ 2 = beta⁻¹ := mul_right_cancel₀ hlog h
  have hb0 : beta ≠ 0 := beta_ne_zero
  have hmul := congrArg (· * beta ^ 2) hfac
  have hlhs : √5 / beta ^ 2 * beta ^ 2 = √5 := div_mul_cancel₀ _ (pow_ne_zero 2 hb0)
  have hrhs : beta⁻¹ * beta ^ 2 = beta := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  rw [hlhs, hrhs] at hmul
  exact sqrt_five_ne_beta hmul

/-- Discrepancy witness for Corollary 3 (22) / Theorem 2 (3): the true sum `(√5 / β^3) ln β`
differs from the literal preprint constant `β⁻² ln β`. -/
theorem theorem2_part3_literal_ne :
    (√5 / beta ^ 3) * Real.log beta ≠ beta⁻¹ ^ 2 * Real.log beta := by
  intro h
  have hlog : Real.log beta ≠ 0 := (Real.log_pos one_lt_beta).ne'
  have hfac : √5 / beta ^ 3 = beta⁻¹ ^ 2 := mul_right_cancel₀ hlog h
  have hb0 : beta ≠ 0 := beta_ne_zero
  have hmul := congrArg (· * beta ^ 3) hfac
  have hlhs : √5 / beta ^ 3 * beta ^ 3 = √5 := div_mul_cancel₀ _ (pow_ne_zero 3 hb0)
  have hrhs : beta⁻¹ ^ 2 * beta ^ 3 = beta := by
    have : beta⁻¹ ^ 2 * beta ^ 3 = (beta⁻¹ * beta) ^ 2 * beta := by ring
    rw [this, inv_mul_cancel₀ hb0, one_pow, one_mul]
  rw [hlhs, hrhs] at hmul
  exact sqrt_five_ne_beta hmul

/-- Discrepancy witness for Proposition 9 / Theorem 2 (4): the true sum
`√5 / β^2 - (√5 / β^4) ln β` differs from the literal preprint constant
`β^2 - ((β - 1) / β^2) ln β`. -/
theorem theorem2_part4_literal_ne :
    √5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta ≠
      beta ^ 2 - ((beta - 1) / beta ^ 2) * Real.log beta := by
  intro h
  have hlog : 0 < Real.log beta := Real.log_pos one_lt_beta
  have h5gt : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb : beta = (1 + √5) / 2 := rfl
  have h5lt : √5 < (3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbsq : beta ^ 2 = beta + 1 := beta_sq
  have hb_gt : (3 / 2 : ℝ) < beta := by linarith
  have hb_lt : beta < 2 := by linarith
  have hb0 : beta ≠ 0 := beta_ne_zero
  have h2 : (beta - 1) / beta ^ 2 = beta / beta ^ 4 := by
    refine mul_right_cancel₀ (pow_ne_zero 4 hb0) ?_
    have hlhs : (beta - 1) / beta ^ 2 * beta ^ 4 = (beta - 1) * beta ^ 2 := by
      have h4 : beta ^ 4 = beta ^ 2 * beta ^ 2 := by ring
      rw [h4, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hb0)]
    have hrhs : beta / beta ^ 4 * beta ^ 4 = beta := div_mul_cancel₀ _ (pow_ne_zero 4 hb0)
    rw [hlhs, hrhs]
    nlinarith
  rw [h2] at h
  have hsub : ((√5 - beta) / beta ^ 4) * Real.log beta = √5 / beta ^ 2 - beta ^ 2 := by
    ring_nf at h ⊢
    linarith
  have hpos : 0 < ((√5 - beta) / beta ^ 4) * Real.log beta := by
    have : 0 < √5 - beta := by linarith
    positivity
  have hneg : √5 / beta ^ 2 - beta ^ 2 < 0 := by
    have h1 : √5 / beta ^ 2 < √5 / 1 :=
      div_lt_div_of_pos_left (by positivity) zero_lt_one (by nlinarith)
    linarith
  linarith

/-- Discrepancy witness for Proposition 10 / Theorem 2 (5): the true sum
`√5 / β^2 - (√5 / β^4) ln β` differs from the literal preprint constant
`(3 / 2 * β⁻⁴ - β⁻²) ln β`. -/
theorem theorem2_part5_literal_ne :
    √5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta ≠
      (3 / 2 * beta⁻¹ ^ 4 - beta⁻¹ ^ 2) * Real.log beta := by
  intro h
  have hlog_pos : 0 < Real.log beta := Real.log_pos one_lt_beta
  have h5lt : √5 < (3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb : beta = (1 + √5) / 2 := rfl
  have hb_lt2 : beta < 2 := by linarith
  have hlog_lt1 : Real.log beta < 1 := by
    rw [Real.log_lt_iff_lt_exp beta_pos]
    linarith [Real.exp_one_gt_d9]
  have hbsq : beta ^ 2 = beta + 1 := beta_sq
  have hb_gt1 : (1 : ℝ) < beta := one_lt_beta
  have hlhs_pos : 0 < √5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta := by
    have hb0 : beta ≠ 0 := beta_ne_zero
    have hfac : √5 / beta ^ 2 - (√5 / beta ^ 4) * Real.log beta =
        (√5 / beta ^ 4) * (beta ^ 2 - Real.log beta) := by
      field_simp [hb0]
    rw [hfac]
    have : 0 < beta ^ 2 - Real.log beta := by linarith
    positivity
  have hrhs_neg : (3 / 2 * beta⁻¹ ^ 4 - beta⁻¹ ^ 2) * Real.log beta < 0 := by
    have hb0 : beta ≠ 0 := beta_ne_zero
    have hfac : 3 / 2 * beta⁻¹ ^ 4 - beta⁻¹ ^ 2 = (3 / 2 - beta ^ 2) / beta ^ 4 := by
      field_simp [hb0]
    rw [hfac]
    have : 3 / 2 - beta ^ 2 < 0 := by linarith
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos this (by positivity)) hlog_pos
  linarith

end Papers.arxiv_2106_05672
