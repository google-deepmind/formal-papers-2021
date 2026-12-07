module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Weighted unary-binary
   trees, Hex-trees, marked ordered trees, and related structures", arXiv:2106.14782 (v2),
   https://arxiv.org/abs/2106.14782. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.HortonStrahlerFluctuation
public import Papers.arxiv_2106_14782.UnaryBinaryAsymptotics

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Analytic Continuation and Sectorial Singular Expansion of Total Register Series

Complex analytic continuation and Mellin-derived singular expansion of the unnormalized
Horton–Strahler register generating function from Section 3 (lines 549–596) of Helmut Prodinger,
*"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related structures"*
(`arXiv:2106.14782v2`), under standard Lean axioms.

## Main declarations

* `dyadicDivSeries`, `analyticTotalRegister`, `iteratedDeriv_analyticTotalRegister_div_factorial`.
* `analyticOscSum`, `ubLinearCoeff`, `ubSingularModel`, `analyticTotalRegister_local_expansion`.

## Source correspondence

Section 3 (lines 549–596) of `main.tex`: total register series in
$u$ (`analyticTotalRegister`) and singular expansion (`ubSingularModel`,
`analyticTotalRegister_local_expansion`).

## Formalization Notes

None in the unnormalized singular expansion of lines 549–596.
-/

public section

namespace Papers.arxiv_2106_14782

open Asymptotics Combinatorics.Analytic Filter Finset PowerSeries Set
open scoped Topology Real Asymptotics

/-! ### Analytic continuation of the total register generating series -/

/-- Divided dyadic Lambert series $L_2(u) / u = \sum_{p=0}^{\infty}
\frac{u^{2^{p+1} - 1}}{1 - u^{2^{p+1}}}$ on `Metric.ball 0 1`. -/
noncomputable def dyadicDivSeries (u : ℂ) : ℂ :=
  ∑' p : ℕ, u ^ (2 ^ (p + 1) - 1) / (1 - u ^ (2 ^ (p + 1)))

/-- Definitional expansion of `dyadicDivSeries`. -/
theorem dyadicDivSeries_def (u : ℂ) :
    dyadicDivSeries u = ∑' p : ℕ, u ^ (2 ^ (p + 1) - 1) / (1 - u ^ (2 ^ (p + 1))) := by rfl

/-- Exact algebraic relation `u * dyadicDivSeries u = dyadicLambertSeries u`. -/
theorem mul_dyadicDivSeries_eq (u : ℂ) : u * dyadicDivSeries u = dyadicLambertSeries u := by
  rw [dyadicDivSeries_def, dyadicLambertSeries_def, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hge : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow
  rw [← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel hge]

private lemma norm_dyadicGeomTerm_le {u : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ‖u‖ ≤ r) {k e d : ℕ} (he : k ≤ e) (hd : d ≠ 0) :
    ‖u ^ e / (1 - u ^ d)‖ ≤ r ^ k / (1 - r) := by
  have hpow : ‖u‖ ^ e ≤ r ^ k :=
    (pow_le_pow_left₀ (norm_nonneg u) hu _).trans (pow_le_pow_of_le_one hr0 hr1.le he)
  have hden : 1 - r ≤ ‖1 - u ^ d‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (u ^ d)
    rw [norm_one, norm_pow] at htri
    linarith [pow_le_pow_left₀ (norm_nonneg u) hu d, pow_le_of_le_one hr0 hr1.le hd]
  rw [norm_div, norm_pow]
  exact div_le_div₀ (pow_nonneg hr0 _) hpow (by linarith) hden

private lemma differentiableOn_dyadicGeomSum (e d : ℕ → ℕ)
    (he : ∀ k, k ≤ e k) (hd : ∀ k, d k ≠ 0) :
    DifferentiableOn ℂ (fun u : ℂ ↦ ∑' k : ℕ, u ^ (e k) / (1 - u ^ (d k))) (Metric.ball 0 1) := by
  intro u₀ hu₀
  rw [Metric.mem_ball, dist_zero_right] at hu₀
  set r := (‖u₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hu₀_in : u₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hmaj : Summable fun k : ℕ ↦ r ^ k / (1 - r) :=
    (summable_geometric_of_lt_one hr0 hr1).div_const (1 - r)
  have hball : DifferentiableOn ℂ
      (fun u : ℂ ↦ ∑' k : ℕ, u ^ (e k) / (1 - u ^ (d k))) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj (fun k ↦ ?_)
      Metric.isOpen_ball (fun k u hu ↦ ?_)
    · refine (differentiableOn_id.pow _).div
        ((differentiableOn_const 1).sub (differentiableOn_id.pow _)) fun u hu hsub ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hu
      have h1 : (1 : ℝ) = ‖u‖ ^ (d k) := by
        rw [← norm_pow, ← norm_one (α := ℂ), sub_eq_zero.mp hsub]
      linarith [pow_lt_one₀ (norm_nonneg u) (hu.trans hr1) (hd k)]
    · rw [Metric.mem_ball, dist_zero_right] at hu
      exact norm_dyadicGeomTerm_le hr0 hr1 hu.le (he k) (hd k)
  exact (hball.differentiableAt (Metric.isOpen_ball.mem_nhds hu₀_in)).differentiableWithinAt

private lemma summable_dyadicDivTerm {u : ℂ} (hu : ‖u‖ < 1) :
    Summable fun p : ℕ ↦ u ^ (2 ^ (p + 1) - 1) / (1 - u ^ (2 ^ (p + 1))) :=
  .of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg u) hu).div_const (1 - ‖u‖))
    fun p ↦ norm_dyadicGeomTerm_le (norm_nonneg u) hu le_rfl
      (by have := @Nat.lt_two_pow_self (p + 1); omega) (pow_ne_zero _ two_ne_zero)

/-- Holomorphicity of `dyadicDivSeries` on `Metric.ball 0 1`. -/
theorem differentiableOn_dyadicDivSeries :
    DifferentiableOn ℂ dyadicDivSeries (Metric.ball 0 1) :=
  differentiableOn_dyadicGeomSum _ _
    (fun p ↦ by have := @Nat.lt_two_pow_self (p + 1); omega)
    (fun p ↦ pow_ne_zero (p + 1) two_ne_zero)

/-- Complex continuation of `ubTotalRegisterSeries ℂ a`. -/
noncomputable def analyticTotalRegister (a : ℕ) (z : ℂ) : ℂ :=
  (1 - analyticUBParam a z ^ 2) * dyadicDivSeries (analyticUBParam a z)

/-- Definitional expansion of `analyticTotalRegister`. -/
theorem analyticTotalRegister_def (a : ℕ) (z : ℂ) :
    analyticTotalRegister a z =
      (1 - analyticUBParam a z ^ 2) * dyadicDivSeries (analyticUBParam a z) := by rfl

/-- Holomorphicity of `analyticTotalRegister a` across the $\Delta$-domain. -/
theorem differentiableOn_analyticTotalRegister (a : ℕ) :
    DifferentiableOn ℂ (analyticTotalRegister a)
      (rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) := by
  have hu := differentiableOn_analyticUBParam a
  refine ((differentiableOn_const 1).sub (hu.pow 2)).mul
    (differentiableOn_dyadicDivSeries.comp hu fun z hz ↦ ?_)
  rw [Metric.mem_ball, dist_zero_right]; exact norm_analyticUBParam_lt_one a hz

private lemma differentiableOn_dyadicDivTail (N : ℕ) :
    DifferentiableOn ℂ
      (fun u : ℂ ↦ ∑' k : ℕ,
        u ^ (2 ^ (k + N + 1) - 1 - (N + 1)) / (1 - u ^ (2 ^ (k + N + 1))))
      (Metric.ball 0 1) :=
  differentiableOn_dyadicGeomSum _ _
    (fun k ↦ by have := @Nat.lt_two_pow_self (k + N + 1); omega)
    (fun k ↦ pow_ne_zero (k + N + 1) two_ne_zero)

private lemma analyticJetAtZero_tailTerm (a p : ℕ) :
    analyticJetAtZero (fun z : ℂ ↦
      (1 - analyticUBParam a z ^ 2) *
        (analyticUBParam a z ^ (2 ^ (p + 1) - 1) / (1 - analyticUBParam a z ^ (2 ^ (p + 1))))) =
      ubTailSeries ℂ a (p + 1) := by
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos a).le
    ((ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos))
  have h0D : (0 : ℂ) ∈ D := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain
      ((ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos))
      (zero_lt_one.trans (one_lt_ubDeltaOuter a))
  let num : ℂ → ℂ := fun z ↦
    (1 - analyticUBParam a z ^ 2) * analyticUBParam a z ^ (2 ^ (p + 1) - 1)
  let den : ℂ → ℂ := fun z ↦ 1 - analyticUBParam a z ^ (2 ^ (p + 1))
  let quot : ℂ → ℂ := fun z ↦
    (1 - analyticUBParam a z ^ 2) *
      (analyticUBParam a z ^ (2 ^ (p + 1) - 1) / (1 - analyticUBParam a z ^ (2 ^ (p + 1))))
  have hden_ne : ∀ z ∈ D, den z ≠ 0 := fun z hz h0 ↦ by
    have hn := norm_analyticUBParam_lt_one a hz
    have h1 : (1 : ℝ) = ‖analyticUBParam a z‖ ^ (2 ^ (p + 1)) := by
      rw [← norm_pow, ← norm_one (α := ℂ), (sub_eq_zero.mp h0).symm]
    linarith [pow_lt_one₀ (norm_nonneg _) hn (pow_ne_zero (p + 1) two_ne_zero)]
  have han_u : AnalyticAt ℂ (analyticUBParam a) 0 := analyticAt_zero_analyticUBParam a
  have han_sq : AnalyticAt ℂ (fun z : ℂ ↦ analyticUBParam a z ^ 2) 0 := han_u.pow 2
  have han_1sub : AnalyticAt ℂ (fun z : ℂ ↦ 1 - analyticUBParam a z ^ 2) 0 :=
    analyticAt_const.sub han_sq
  have han_p1 : AnalyticAt ℂ (fun z : ℂ ↦ analyticUBParam a z ^ (2 ^ (p + 1) - 1)) 0 :=
    han_u.pow _
  have han_p2 : AnalyticAt ℂ (fun z : ℂ ↦ analyticUBParam a z ^ (2 ^ (p + 1))) 0 := han_u.pow _
  have han_num : AnalyticAt ℂ num 0 := han_1sub.mul han_p1
  have han_den : AnalyticAt ℂ den 0 := analyticAt_const.sub han_p2
  have hquot_diff : DifferentiableOn ℂ quot D :=
    ((differentiableOn_const 1).sub ((differentiableOn_analyticUBParam a).pow 2)).mul
      (((differentiableOn_analyticUBParam a).pow _).div
        ((differentiableOn_const 1).sub ((differentiableOn_analyticUBParam a).pow _)) hden_ne)
  have han_quot : AnalyticAt ℂ quot 0 := (hquot_diff.analyticOnNhd hopen) 0 h0D
  have hev : (fun z : ℂ ↦ quot z * den z) =ᶠ[𝓝 0] num := by
    filter_upwards [hopen.mem_nhds h0D] with z hz
    dsimp [quot, num, den]
    rw [mul_assoc, div_mul_cancel₀ _ (hden_ne z hz)]
  have hjet := analyticJetAtZero_congr hev
  rw [analyticJetAtZero_mul han_quot han_den] at hjet
  have hnum_jet : analyticJetAtZero num =
      (1 - unaryBinaryParam ℂ a ^ 2) * unaryBinaryParam ℂ a ^ (2 ^ (p + 1) - 1) := by
    dsimp [num]
    rw [analyticJetAtZero_mul han_1sub han_p1, analyticJetAtZero_sub analyticAt_const han_sq,
      analyticJetAtZero_one, analyticJetAtZero_pow han_u, analyticJetAtZero_pow han_u,
      analyticJetAtZero_analyticUBParam]
  have hden_jet : analyticJetAtZero den = 1 - unaryBinaryParam ℂ a ^ (2 ^ (p + 1)) := by
    dsimp [den]
    rw [analyticJetAtZero_sub analyticAt_const han_p2, analyticJetAtZero_one,
      analyticJetAtZero_pow han_u, analyticJetAtZero_analyticUBParam]
  rw [hnum_jet, hden_jet] at hjet
  have hunit : IsUnit (1 - unaryBinaryParam ℂ a ^ (2 ^ (p + 1))) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  rw [ubTailSeries_eq_explicit]
  calc analyticJetAtZero quot
    _ = analyticJetAtZero quot *
          ((1 - unaryBinaryParam ℂ a ^ (2 ^ (p + 1))) *
            Ring.inverse (1 - unaryBinaryParam ℂ a ^ (2 ^ (p + 1)))) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = (analyticJetAtZero quot * (1 - unaryBinaryParam ℂ a ^ (2 ^ (p + 1)))) *
          Ring.inverse (1 - unaryBinaryParam ℂ a ^ (2 ^ (p + 1))) := by ring
    _ = (1 - unaryBinaryParam ℂ a ^ 2) * unaryBinaryParam ℂ a ^ (2 ^ (p + 1) - 1) *
          Ring.inverse (1 - unaryBinaryParam ℂ a ^ (2 ^ (p + 1))) := by rw [hjet]

/-- Exact Taylor-coefficient bridge between `analyticTotalRegister a` at `0` and the combinatorial
sum `ubTotalRegister a N`. -/
theorem iteratedDeriv_analyticTotalRegister_div_factorial (a N : ℕ) :
    iteratedDeriv N (analyticTotalRegister a) 0 / (N.factorial : ℂ) =
      (ubTotalRegister a N : ℂ) := by
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos a).le
    ((ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos))
  have h0D : (0 : ℂ) ∈ D := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain
      ((ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos))
      (zero_lt_one.trans (one_lt_ubDeltaOuter a))
  let finPart : ℂ → ℂ := fun z ↦
    ∑ p ∈ Finset.range N, (1 - analyticUBParam a z ^ 2) *
      (analyticUBParam a z ^ (2 ^ (p + 1) - 1) / (1 - analyticUBParam a z ^ (2 ^ (p + 1))))
  let tailCof : ℂ → ℂ := fun z ↦
    (1 - analyticUBParam a z ^ 2) *
      ∑' k : ℕ, analyticUBParam a z ^ (2 ^ (k + N + 1) - 1 - (N + 1)) /
        (1 - analyticUBParam a z ^ (2 ^ (k + N + 1)))
  have han_u : AnalyticAt ℂ (analyticUBParam a) 0 := analyticAt_zero_analyticUBParam a
  have htailCof_diff : DifferentiableOn ℂ tailCof D :=
    ((differentiableOn_const 1).sub ((differentiableOn_analyticUBParam a).pow 2)).mul
      ((differentiableOn_dyadicDivTail N).comp (differentiableOn_analyticUBParam a) fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right]; exact norm_analyticUBParam_lt_one a hz)
  have han_tailCof : AnalyticAt ℂ tailCof 0 := (htailCof_diff.analyticOnNhd hopen) 0 h0D
  have han_rem : AnalyticAt ℂ (fun z : ℂ ↦ analyticUBParam a z ^ (N + 1) * tailCof z) 0 :=
    (han_u.fun_pow (N + 1)).fun_mul han_tailCof
  have han_term : ∀ p : ℕ, AnalyticAt ℂ (fun z : ℂ ↦
      (1 - analyticUBParam a z ^ 2) *
        (analyticUBParam a z ^ (2 ^ (p + 1) - 1) /
          (1 - analyticUBParam a z ^ (2 ^ (p + 1))))) 0 := by
    intro p
    refine ((((differentiableOn_const 1).sub ((differentiableOn_analyticUBParam a).pow 2)).mul
      (((differentiableOn_analyticUBParam a).pow _).div
        ((differentiableOn_const 1).sub ((differentiableOn_analyticUBParam a).pow _))
        fun z hz h0 ↦ ?_)).analyticOnNhd hopen) 0 h0D
    dsimp at h0
    have hn := norm_analyticUBParam_lt_one a hz
    have h1 : (1 : ℝ) = ‖analyticUBParam a z‖ ^ (2 ^ (p + 1)) := by
      rw [← norm_pow, ← norm_one (α := ℂ), (sub_eq_zero.mp h0).symm]
    linarith [pow_lt_one₀ (norm_nonneg _) hn (pow_ne_zero (p + 1) two_ne_zero)]
  have han_fin : ∀ m : ℕ, AnalyticAt ℂ (fun z : ℂ ↦
      ∑ p ∈ Finset.range m, (1 - analyticUBParam a z ^ 2) *
        (analyticUBParam a z ^ (2 ^ (p + 1) - 1) /
          (1 - analyticUBParam a z ^ (2 ^ (p + 1))))) 0 := by
    intro m
    induction m with
    | zero => simpa using (analyticAt_const (v := (0 : ℂ)))
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (han_term k)
  have hev : analyticTotalRegister a =ᶠ[𝓝 0]
      fun z : ℂ ↦ finPart z + analyticUBParam a z ^ (N + 1) * tailCof z := by
    filter_upwards [hopen.mem_nhds h0D] with z hz
    have hu_lt := norm_analyticUBParam_lt_one a hz
    rw [analyticTotalRegister_def, dyadicDivSeries_def,
      ← (summable_dyadicDivTerm hu_lt).sum_add_tsum_nat_add N, mul_add, Finset.mul_sum]
    dsimp [finPart, tailCof]
    congr 1
    have htsum_eq : (∑' k : ℕ, analyticUBParam a z ^ (2 ^ (k + N + 1) - 1) /
        (1 - analyticUBParam a z ^ (2 ^ (k + N + 1)))) =
        analyticUBParam a z ^ (N + 1) *
          ∑' k : ℕ, analyticUBParam a z ^ (2 ^ (k + N + 1) - 1 - (N + 1)) /
            (1 - analyticUBParam a z ^ (2 ^ (k + N + 1))) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : N + 1 ≤ 2 ^ (k + N + 1) - 1 := by
        have hlt : k + N + 1 < 2 ^ (k + N + 1) := Nat.lt_two_pow_self
        omega
      rw [← mul_div_assoc, ← pow_add, Nat.add_sub_of_le hexp]
    rw [htsum_eq]; ring
  have hjet := analyticJetAtZero_congr hev
  rw [analyticJetAtZero_add (han_fin N) han_rem,
    analyticJetAtZero_mul (han_u.fun_pow (N + 1)) han_tailCof,
    analyticJetAtZero_pow han_u, analyticJetAtZero_analyticUBParam] at hjet
  have hfin_jet : ∀ m : ℕ, coeff N (analyticJetAtZero (fun z : ℂ ↦
      ∑ p ∈ Finset.range m, (1 - analyticUBParam a z ^ 2) *
        (analyticUBParam a z ^ (2 ^ (p + 1) - 1) /
          (1 - analyticUBParam a z ^ (2 ^ (p + 1)))))) =
      ∑ p ∈ Finset.range m, (ubTailCount a N (p + 1) : ℂ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      rw [analyticJetAtZero_add (han_fin m) (han_term m), map_add, ih,
        analyticJetAtZero_tailTerm, coeff_ubTailSeries]
  have hdvd : X ^ (N + 1) ∣ unaryBinaryParam ℂ a ^ (N + 1) * analyticJetAtZero tailCof :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
      (X_dvd_iff.mpr (constantCoeff_unaryBinaryParam ℂ a)) (N + 1)) _
  have hrem_zero : coeff N (unaryBinaryParam ℂ a ^ (N + 1) * analyticJetAtZero tailCof) = 0 :=
    (X_pow_dvd_iff.mp hdvd) N (Nat.lt_succ_self N)
  rw [← coeff_analyticJetAtZero, hjet, map_add, hrem_zero, add_zero, hfin_jet N,
    (ubTotalRegister_eq_sums a N).2, Nat.cast_sum]
  refine Finset.sum_bij (fun p _ ↦ p + 1)
    (fun p hp ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hp; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun q hq ↦ ⟨q - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
      by have := Finset.mem_Icc.mp hq; omega⟩)
    (fun _ _ ↦ rfl)

/-! ### Oscillatory model function on the $\Delta$-domain (`main.tex:595`) -/

private noncomputable def uScale (a : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt ((a : ℝ) + 4) : ℂ) * (1 - z / (ubRadius a : ℂ)) ^ (1 / 2 : ℂ)

/-- Complex oscillatory singular sum on the $\Delta$-domain (`main.tex:595`):
$$\frac{2}{\log 2}\sum_{k \ne 0} \Gamma(\chi_k)\zeta(\chi_k) (a + 4)^{(1 - \chi_k)/2}
  (1 - z / \rho_a)^{(1 - \chi_k)/2}.$$ -/
noncomputable def analyticOscSum (a : ℕ) (z : ℂ) : ℂ :=
  ((2 / Real.log 2 : ℝ) : ℂ) * ∑' k : {k : ℤ // k ≠ 0},
    Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
      ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
      (1 - z / (ubRadius a : ℂ)) ^ ((1 - dyadicMellinPole k.1) / 2)

/-- Definitional expansion of `analyticOscSum`. -/
theorem analyticOscSum_def (a : ℕ) (z : ℂ) :
    analyticOscSum a z = ((2 / Real.log 2 : ℝ) : ℂ) * ∑' k : {k : ℤ // k ≠ 0},
      Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
        ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
        (1 - z / (ubRadius a : ℂ)) ^ ((1 - dyadicMellinPole k.1) / 2) := by rfl

private lemma uScale_sector_and_log (a : ℕ) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) :
    0 < (uScale a z).re ∧
      |(uScale a z).arg| ≤ (Real.pi - ubDeltaAngle a) / 2 ∧
      Complex.log (uScale a z) =
        ((Real.log ((a : ℝ) + 4) : ℂ) + Complex.log (1 - z / (ubRadius a : ℂ))) / 2 := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set w : ℂ := 1 - z / (ubRadius a : ℂ)
  have hφ0 := (ubDeltaAngle_pos a).le
  have hφπ : ubDeltaAngle a < Real.pi :=
    (ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos)
  have hw_slit : w ∈ Complex.slitPlane :=
    one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hφ0 hz
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hmem := (mem_deltaDomain_iff_re_lt_cos_mul_norm hφ0 hφπ).mp hz
  have hw_re_ineq : -Real.cos (ubDeltaAngle a) * ‖w‖ < w.re := by
    have h2 := hmem.2
    rw [show z / (ubRadius a : ℂ) - 1 = -w by dsimp [w]; ring, Complex.neg_re, norm_neg] at h2
    linarith
  have hw_arg_lt : |w.arg| < Real.pi - ubDeltaAngle a := by
    have hcos_gt : Real.cos (Real.pi - ubDeltaAngle a) < Real.cos |w.arg| := by
      rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hw_ne,
        lt_div_iff₀ (norm_pos_iff.mpr hw_ne)]
      exact hw_re_ineq
    have h1 : |w.arg| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩
    have h2 : Real.pi - ubDeltaAngle a ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    by_contra hge
    push Not at hge
    exact not_le_of_gt hcos_gt (Real.strictAntiOn_cos.antitoneOn h2 h1 hge)
  have him_half : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    have hl : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := by
      rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
    rw [hl]
    have hrew : ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  have him_bounds : -Real.pi < (Complex.log w * (1 / 2 : ℂ)).im ∧
      (Complex.log w * (1 / 2 : ℂ)).im ≤ Real.pi := by
    rw [him_half]
    exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩
  have hlog_q : Complex.log (w ^ (1 / 2 : ℂ)) = Complex.log w / 2 := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.log_exp him_bounds.1 him_bounds.2]; ring
  have hq_arg : (w ^ (1 / 2 : ℂ)).arg = w.arg / 2 := by
    rw [← Complex.log_im, hlog_q, div_eq_mul_one_div, him_half]
  have hq_ne : w ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ hw_ne ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  have hsqrt_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hu_arg : (uScale a z).arg = w.arg / 2 := by
    dsimp [uScale, A, w]; rw [Complex.arg_real_mul _ hsqrt_pos, hq_arg]
  have hu_abs_arg : |(uScale a z).arg| ≤ (Real.pi - ubDeltaAngle a) / 2 := by
    rw [hu_arg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right hw_arg_lt.le zero_le_two
  have hu_ne : uScale a z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne') hq_ne
  have hu_re : 0 < (uScale a z).re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp
      (hu_abs_arg.trans_lt (by linarith [ubDeltaAngle_pos a]))).resolve_right hu_ne
  have hlog_u : Complex.log (uScale a z) = ((Real.log A : ℂ) + Complex.log w) / 2 := by
    dsimp [uScale]
    rw [Complex.log_ofReal_mul hsqrt_pos hq_ne, Real.log_sqrt hA_pos.le, hlog_q]
    push_cast; ring
  exact ⟨hu_re, hu_abs_arg, hlog_u⟩

private lemma uScale_norm_eq (a : ℕ) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) :
    ‖uScale a z‖ = Real.sqrt ((a : ℝ) + 4) * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
  have hq_ne0 : 1 - z / (ubRadius a : ℂ) ≠ 0 :=
    Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hz)
  have hpos_w : 0 < ‖1 - z / (ubRadius a : ℂ)‖ := norm_pos_iff.mpr hq_ne0
  dsimp [uScale]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero hq_ne0, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.log_im, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos hpos_w]

private lemma uScale_ne_zero (a : ℕ) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) :
    uScale a z ≠ 0 := by
  have h := (uScale_sector_and_log a hz).1
  intro h0; rw [h0, Complex.zero_re] at h; exact lt_irrefl 0 h

private lemma norm_one_sub_div_ubRadius_cpow_half (a : ℕ) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) :
    ‖(1 - z / (ubRadius a : ℂ)) ^ (1 / 2 : ℂ)‖ = ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
  have hA : (0 : ℝ) < (a : ℝ) + 4 := by positivity
  have h1 := uScale_norm_eq a hz
  dsimp [uScale] at h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hA)] at h1
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hA).ne' h1

private lemma analyticOscSum_eq_dyadicOscillatorySum (a : ℕ) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) :
    analyticOscSum a z = (2 * uScale a z / Real.log 2) * dyadicOscillatorySum (uScale a z) := by
  obtain ⟨_, _, hlog_u⟩ := uScale_sector_and_log a hz
  have hu_ne := uScale_ne_zero a hz
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_ne : ((a : ℂ) + 4) ≠ 0 := by
    rw [show ((a : ℂ) + 4) = (A : ℂ) by dsimp [A]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hw_ne : 1 - z / (ubRadius a : ℂ) ≠ 0 :=
    Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hz)
  have hlog_A : Complex.log ((a : ℂ) + 4) = (Real.log A : ℂ) := by
    rw [show ((a : ℂ) + 4) = (A : ℂ) by dsimp [A]; push_cast; rfl, ← Complex.ofReal_log hA_pos.le]
  rw [analyticOscSum_def, dyadicOscillatorySum_def]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hu_pow : uScale a z * (uScale a z) ^ (-dyadicMellinPole k.1) =
      ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
        (1 - z / (ubRadius a : ℂ)) ^ ((1 - dyadicMellinPole k.1) / 2) := by
    have h1 : uScale a z * (uScale a z) ^ (-dyadicMellinPole k.1) =
        (uScale a z) ^ (1 - dyadicMellinPole k.1) := by
      rw [show (1 : ℂ) - dyadicMellinPole k.1 = 1 + (-dyadicMellinPole k.1) by ring,
        Complex.cpow_add _ _ hu_ne, Complex.cpow_one]
    rw [h1, Complex.cpow_def_of_ne_zero hu_ne, hlog_u,
      Complex.cpow_def_of_ne_zero hA_ne, hlog_A, Complex.cpow_def_of_ne_zero hw_ne,
      ← Complex.exp_add]
    congr 1; dsimp [A]; ring
  calc ((2 / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
          ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
          (1 - z / (ubRadius a : ℂ)) ^ ((1 - dyadicMellinPole k.1) / 2))
    _ = ((2 / Real.log 2 : ℝ) : ℂ) *
          (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)) *
          (((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
            (1 - z / (ubRadius a : ℂ)) ^ ((1 - dyadicMellinPole k.1) / 2)) := by ring
    _ = ((2 / Real.log 2 : ℝ) : ℂ) *
          (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)) *
          (uScale a z * (uScale a z) ^ (-dyadicMellinPole k.1)) := by rw [← hu_pow]
    _ = 2 * uScale a z / (Real.log 2 : ℂ) *
          (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
            (uScale a z) ^ (-dyadicMellinPole k.1)) := by push_cast; ring

/-- Holomorphicity of `analyticOscSum a` across the $\Delta$-domain. -/
theorem differentiableOn_analyticOscSum (a : ℕ) :
    DifferentiableOn ℂ (analyticOscSum a)
      (rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) := by
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  have hu_diff : DifferentiableOn ℂ (uScale a) D :=
    (((differentiableOn_const 1).sub (differentiableOn_id.div_const _)).cpow_const fun z hz ↦
      one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hz).const_mul _
  have hrhs_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ (2 * uScale a z / Real.log 2) * dyadicOscillatorySum (uScale a z)) D :=
    ((hu_diff.const_mul 2).div_const _).mul
      (differentiableOn_dyadicOscillatorySum.comp hu_diff fun z hz ↦
        (uScale_sector_and_log a hz).1)
  exact hrhs_diff.congr fun z hz ↦ analyticOscSum_eq_dyadicOscillatorySum a hz

/-! ### Sectorial singular expansion of `analyticTotalRegister` on `D` -/

private lemma norm_sinh_twice_sub_two_mul_le :
    ∃ C > 0, ∀ ⦃t : ℂ⦄, ‖t‖ ≤ 1 →
      ‖(Complex.exp t - Complex.exp (-t)) - 2 * t‖ ≤ C * ‖t‖ ^ 3 := by
  let E : ℂ → ℂ := fun t ↦ (Complex.exp t - Complex.exp (-t)) - 2 * t
  let E₁ : ℂ → ℂ := dslope E 0
  let E₂ : ℂ → ℂ := dslope E₁ 0
  let E₃ : ℂ → ℂ := dslope E₂ 0
  have hE_diff : Differentiable ℂ E :=
    (Complex.differentiable_exp.sub (Complex.differentiable_exp.comp differentiable_neg)).sub
      (differentiable_id.const_mul 2)
  have hE_an : AnalyticOnNhd ℂ E Set.univ := hE_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hE₁_an : AnalyticOnNhd ℂ E₁ Set.univ := hE_an.dslope 0
  have hE₂_an : AnalyticOnNhd ℂ E₂ Set.univ := hE₁_an.dslope 0
  have hE₃_an : AnalyticOnNhd ℂ E₃ Set.univ := hE₂_an.dslope 0
  have hE0 : E 0 = 0 := by simp [E]
  have hE₁0 : E₁ 0 = 0 := by
    rw [show E₁ 0 = deriv E 0 from dslope_same E 0]
    have hd : HasDerivAt E (Complex.exp 0 - Complex.exp (-0) * (-1) - 2 * 1) 0 :=
      ((Complex.hasDerivAt_exp 0).sub
        ((Complex.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))).sub
        ((hasDerivAt_id 0).const_mul 2)
    rw [hd.deriv]; simp; norm_num
  have hE₁_even : ∀ t : ℂ, E₁ (-t) = E₁ t := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
      dsimp [E₁]
      rw [dslope_of_ne _ hnt, dslope_of_ne _ ht, slope_def_field, slope_def_field, hE0]
      dsimp [E]; rw [neg_neg]; field_simp [ht, hnt]; ring
  have hE₂0 : E₂ 0 = 0 := by
    rw [show E₂ 0 = deriv E₁ 0 from dslope_same E₁ 0]
    have hd1 : HasDerivAt E₁ (deriv E₁ 0) 0 :=
      (hE₁_an 0 (Set.mem_univ 0)).differentiableAt.hasDerivAt
    have hd1_neg0 : HasDerivAt E₁ (deriv E₁ 0) (-0) := by simpa only [neg_zero] using hd1
    have hd_neg : HasDerivAt (fun t : ℂ ↦ E₁ (-t)) (deriv E₁ 0 * (-1)) 0 :=
      hd1_neg0.comp (0 : ℂ) (hasDerivAt_neg 0)
    have hd_eq : HasDerivAt E₁ (deriv E₁ 0 * (-1)) 0 := by
      simpa [Function.comp_def, hE₁_even] using hd_neg
    have hzero : deriv E₁ 0 = deriv E₁ 0 * (-1) := hd1.unique hd_eq
    linear_combination hzero / 2
  obtain ⟨t_max, _, ht_max⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (hE₃_an.differentiableOn.mono (Set.subset_univ _)).continuousOn.norm
  set C := ‖E₃ t_max‖ + 1
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have hfac : E t = t ^ 3 * E₃ t := by
    have h1 : E t = t * E₁ t := by simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hE0 t).symm
    have h2 : E₁ t = t * E₂ t := by simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hE₁0 t).symm
    have h3 : E₂ t = t * E₃ t := by simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hE₂0 t).symm
    rw [h1, h2, h3]; ring
  have hle_C : ‖E₃ t‖ ≤ C := by
    have hm : t ∈ Metric.closedBall (0 : ℂ) 1 := by rwa [Metric.mem_closedBall, dist_zero_right]
    linarith [show ‖E₃ t‖ ≤ ‖E₃ t_max‖ from ht_max hm]
  change ‖E t‖ ≤ C * ‖t‖ ^ 3
  rw [hfac, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hle_C (pow_nonneg (norm_nonneg t) 3)

private lemma norm_neg_log_one_sub_sub_le :
    ∃ C > 0, ∀ ⦃w : ℂ⦄, ‖w‖ ≤ 1 / 2 → ‖-Complex.log (1 - w) - w‖ ≤ C * ‖w‖ ^ 2 := by
  let g : ℂ → ℂ := fun w ↦ -Complex.log (1 - w) - w
  let g₁ : ℂ → ℂ := dslope g 0
  let g₂ : ℂ → ℂ := dslope g₁ 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hslit : 1 - w ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]
    have hsub : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z) w :=
      (differentiableAt_const 1).sub differentiableAt_id
    exact ((((Complex.hasDerivAt_log hslit).differentiableAt.comp w hsub).neg).sub
      differentiableAt_id).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg_diff.analyticOnNhd Metric.isOpen_ball
  have hg₂_an : AnalyticOnNhd ℂ g₂ (Metric.ball 0 1) := (hg_an.dslope 0).dslope 0
  have hg0 : g 0 = 0 := by simp [g]
  have hg₁0 : g₁ 0 = 0 := by
    rw [show g₁ 0 = deriv g 0 from dslope_same g 0]
    have hslit0 : (1 : ℂ) - 0 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have hsub0 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
    have hd : HasDerivAt g (-(((1 - 0 : ℂ)⁻¹) * (-1)) - 1) 0 :=
      (((Complex.hasDerivAt_log hslit0).comp 0 hsub0).neg).sub (hasDerivAt_id 0)
    rw [hd.deriv]; norm_num
  have hcb_sub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨w_max, _, hw_max⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    (hg₂_an.differentiableOn.mono hcb_sub).continuousOn.norm
  set C := ‖g₂ w_max‖ + 1
  refine ⟨C, by positivity, fun w hw ↦ ?_⟩
  have hfac : g w = w ^ 2 * g₂ w := by
    have h1 : g w = w * g₁ w := by simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hg0 w).symm
    have h2 : g₁ w = w * g₂ w := by simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hg₁0 w).symm
    rw [h1, h2]; ring
  have hm : w ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hle_C : ‖g₂ w‖ ≤ C := by linarith [show ‖g₂ w‖ ≤ ‖g₂ w_max‖ from hw_max hm]
  change ‖g w‖ ≤ C * ‖w‖ ^ 2
  rw [hfac, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hle_C (pow_nonneg (norm_nonneg w) 2)

private lemma one_sub_analyticUBParam_sub_uScale_isBigO (a : ℕ) :
    (fun z : ℂ ↦ (1 - analyticUBParam a z) - uScale a z)
      =O[𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ)]
      fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ := by
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  set ρ : ℂ := (ubRadius a : ℂ)
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_neC : ((a : ℂ) + 4) ≠ 0 := by
    rw [show ((a : ℂ) + 4) = (A : ℂ) by dsimp [A]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hp_at_ρ : 1 - (a : ℂ) * ρ = ((4 / A : ℝ) : ℂ) := by
    dsimp [ρ, A]; rw [ubRadius_def]; push_cast
    have h4a : (4 : ℂ) + (a : ℂ) ≠ 0 := fun h ↦ hA_neC (by linear_combination h)
    field_simp [h4a, hA_neC]; ring
  have hp_slit_ρ : 1 - (a : ℂ) * ρ ∈ Complex.slitPlane := by
    rw [hp_at_ρ]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hA_pos]))
  let pFun : ℂ → ℂ := fun z ↦ (1 - (a : ℂ) * z) ^ (1 / 2 : ℂ)
  have hp_diff : DifferentiableAt ℂ pFun ρ :=
    (((differentiableAt_const 1).sub
      ((differentiableAt_const _).mul differentiableAt_id)).cpow_const hp_slit_ρ)
  obtain ⟨C_p, hCp_pos, hlip⟩ : ∃ C_p > 0, ∀ᶠ z in 𝓝 ρ, ‖pFun z - pFun ρ‖ ≤ C_p * ‖z - ρ‖ := by
    obtain ⟨C₀, hC₀_pos, hb⟩ := hp_diff.isBigO_sub.exists_pos
    exact ⟨C₀, hC₀_pos, hb.bound.mono fun _ hz ↦ by simpa using hz⟩
  have hp_ρ_val : pFun ρ = ((2 / Real.sqrt A : ℝ) : ℂ) := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    dsimp [pFun]
    rw [hp_at_ρ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Real.div_rpow (by norm_num) hA_pos.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsqrt4]
  have hev_p : ∀ᶠ z in 𝓝 ρ, 1 / Real.sqrt A ≤ (pFun z).re := by
    have hre_cont : ContinuousAt (fun z ↦ (pFun z).re) ρ :=
      Complex.continuous_re.continuousAt.comp hp_diff.continuousAt
    have hgt : 1 / Real.sqrt A < (pFun ρ).re := by
      rw [hp_ρ_val, Complex.ofReal_re]
      exact div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.mpr hA_pos)
    exact (hre_cont.eventually (lt_mem_nhds hgt)).mono fun _ h ↦ h.le
  have hnorm_tend : Tendsto (fun z : ℂ ↦ ‖1 - z / ρ‖) (𝓝 ρ) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ ‖1 - z / ρ‖) ρ :=
      ((continuous_const.sub (continuous_id.div_const ρ)).norm).continuousAt
    have hval : ‖(1 : ℂ) - ρ / ρ‖ = 0 := by rw [div_self (ubRadius_ne_zero a), sub_self, norm_zero]
    rw [← hval]; exact hcont.tendsto
  set K₁ : ℝ := A * (C_p / A + 1)
  rw [Asymptotics.isBigO_iff]
  refine ⟨K₁, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hlip, nhdsWithin_le_nhds hev_p,
    nhdsWithin_le_nhds (hnorm_tend.eventually (gt_mem_nhds zero_lt_one)), self_mem_nhdsWithin]
    with z hz_lip hz_re hz_small hzD
  set q := (1 - z / ρ) ^ (1 / 2 : ℂ)
  have hq_norm : ‖q‖ = ‖1 - z / ρ‖ ^ (1 / 2 : ℝ) := norm_one_sub_div_ubRadius_cpow_half a hzD
  have hq_sq_norm : ‖q‖ ^ 2 = ‖1 - z / ρ‖ := by
    rw [hq_norm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hq_re_pos : 0 < q.re := by
    have h1 := (uScale_sector_and_log a hzD).1
    dsimp [uScale, A, ρ, q] at h1 ⊢
    rw [Complex.re_ofReal_mul] at h1
    exact pos_of_mul_pos_right h1 (Real.sqrt_pos.mpr hA_pos).le
  have hpq_ge : 1 / Real.sqrt A ≤ ‖pFun z + q‖ := by
    have h1 : (pFun z + q).re ≤ ‖pFun z + q‖ := Complex.re_le_norm _
    rw [Complex.add_re] at h1; linarith
  have hpq_ne : pFun z + q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hpq_ge)
  have h1a : 1 - ((a : ℂ) + 4) * z = 1 - z / ρ := by
    dsimp [ρ]; rw [ubRadius_def, Complex.ofReal_inv, div_inv_eq_mul]; push_cast; ring
  have hδ_sub : (1 - analyticUBParam a z) - uScale a z =
      -(Real.sqrt A : ℂ) * q * ((pFun z - pFun ρ) + q) / (pFun z + q) := by
    have hp_mul : (Real.sqrt A : ℂ) * pFun ρ = 2 := by
      rw [hp_ρ_val]
      have hsA : (Real.sqrt A : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA_pos).ne'
      push_cast; field_simp [hsA]
    have hu_eq : uScale a z = (Real.sqrt A : ℂ) * q := rfl
    have hparam_eq : analyticUBParam a z = (pFun z - q) / (pFun z + q) := by
      rw [analyticUBParam_def, h1a]
    rw [hparam_eq, hu_eq]
    field_simp [hpq_ne]
    linear_combination -q * hp_mul
  have hz_sub : ‖z - ρ‖ = ‖1 - z / ρ‖ / A := by
    have hρ0 : ρ ≠ 0 := ubRadius_ne_zero a
    have hρ_eq : z - ρ = -ρ * (1 - z / ρ) := by field_simp [hρ0]; ring
    rw [hρ_eq, norm_mul, norm_neg]
    have hρ_norm : ‖ρ‖ = A⁻¹ := by
      dsimp [ρ, A]; rw [ubRadius_def, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hA_pos)]
    rw [hρ_norm, inv_mul_eq_div]
  have hq_le1 : ‖q‖ ≤ 1 := by
    rw [hq_norm]; exact Real.rpow_le_one (norm_nonneg _) hz_small.le (by norm_num)
  rw [Real.norm_of_nonneg (norm_nonneg _), hδ_sub, norm_div, norm_mul, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hA_pos)]
  have hnum : ‖(pFun z - pFun ρ) + q‖ ≤ (C_p / A + 1) * ‖q‖ := by
    refine (norm_add_le _ _).trans ?_
    have hl : ‖pFun z - pFun ρ‖ ≤ C_p / A * ‖q‖ := by
      calc ‖pFun z - pFun ρ‖
        _ ≤ C_p * ‖z - ρ‖ := hz_lip
        _ = C_p / A * ‖q‖ ^ 2 := by rw [hz_sub, hq_sq_norm]; ring
        _ ≤ C_p / A * ‖q‖ := by
            rw [sq, ← mul_assoc]
            exact mul_le_of_le_one_right (by positivity : 0 ≤ C_p / A * ‖q‖) hq_le1
    linarith
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hpq_ge)]
  calc Real.sqrt A * ‖q‖ * ‖(pFun z - pFun ρ) + q‖
    _ ≤ Real.sqrt A * ‖q‖ * ((C_p / A + 1) * ‖q‖) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = (K₁ * ‖q‖ ^ 2) * (1 / Real.sqrt A) := by
        dsimp [K₁]
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        have hsqA := Real.sq_sqrt hA_pos.le
        field_simp [hsA]; nlinarith
    _ ≤ (K₁ * ‖1 - z / ρ‖) * ‖pFun z + q‖ := by
        rw [hq_sq_norm]; exact mul_le_mul_of_nonneg_left hpq_ge (by positivity)

private lemma tendsto_norm_one_sub_div_ubRadius (a : ℕ) :
    Tendsto (fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖) (ubRadius a : ℂ) :=
    ((continuous_const.sub (continuous_id.div_const _)).norm).continuousAt
  have hval : ‖(1 : ℂ) - (ubRadius a : ℂ) / (ubRadius a : ℂ)‖ = 0 := by
    rw [div_self (ubRadius_ne_zero a), sub_self, norm_zero]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_norm_one_sub_div_ubRadius (a : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ p)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
  have h := (tendsto_norm_one_sub_div_ubRadius a).rpow_const (Or.inr hp.le)
  rwa [Real.zero_rpow hp.ne'] at h

private lemma summable_osc_exp_bound (C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Summable fun k : {k : ℤ // k ≠ 0} ↦ C * Real.exp (-κ * |(k.1 : ℝ)|) := by
  have hnat : Summable fun m : ℕ ↦ Real.exp (-κ * (m : ℝ)) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-κ)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).congr
      fun m ↦ by rw [← Real.exp_nat_mul]; ring_nf
  have hint : Summable fun n : ℤ ↦ Real.exp (-κ * |(n : ℝ)|) :=
    Summable.of_nat_of_neg
      (hnat.congr fun m ↦ by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])
      (hnat.congr fun m ↦ by
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])
  exact (hint.mul_left C).subtype _

private lemma neg_log_analyticUBParam_sub_uScale_isBigO (a : ℕ) :
    (fun z : ℂ ↦ -Complex.log (analyticUBParam a z) - uScale a z)
      =O[𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ)]
      fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨K₀, hK₀⟩ := (one_sub_analyticUBParam_sub_uScale_isBigO a).bound
  obtain ⟨C_L, hCL_pos, hlog_bd⟩ := norm_neg_log_one_sub_sub_le
  set K₁ : ℝ := |K₀| + 1
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  set r_small : ℝ := min 1 ((1 / (4 * (Real.sqrt A + K₁))) ^ 2)
  have hr_small_pos : 0 < r_small := by dsimp [r_small]; positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨K₁ + C_L * (Real.sqrt A + K₁) ^ 2, ?_⟩
  filter_upwards [hK₀, (tendsto_norm_one_sub_div_ubRadius a).eventually (gt_mem_nhds hr_small_pos),
    self_mem_nhdsWithin] with z hz_sub hz_small hzD
  set δ : ℂ := 1 - analyticUBParam a z
  set q : ℝ := ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)
  have hq_nn : 0 ≤ q := Real.rpow_nonneg (norm_nonneg _) _
  have hq_sq : q ^ 2 = ‖1 - z / (ubRadius a : ℂ)‖ := by
    dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hq_le1 : q ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) (hz_small.le.trans (min_le_left _ _)) (by norm_num)
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hz_sub ⊢
  have hδ_sub_le : ‖δ - uScale a z‖ ≤ K₁ * ‖1 - z / (ubRadius a : ℂ)‖ :=
    hz_sub.trans (mul_le_mul_of_nonneg_right
      (by dsimp [K₁]; linarith [le_abs_self K₀]) (norm_nonneg _))
  have hδ_norm_le : ‖δ‖ ≤ (Real.sqrt A + K₁) * q := by
    have hu_norm : ‖uScale a z‖ = Real.sqrt A * q := uScale_norm_eq a hzD
    have htri : ‖δ‖ ≤ ‖uScale a z‖ + ‖δ - uScale a z‖ := by
      simpa using norm_add_le (uScale a z) (δ - uScale a z)
    have hsub_q : K₁ * ‖1 - z / (ubRadius a : ℂ)‖ ≤ K₁ * q := by
      rw [← hq_sq, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq_nn hq_le1) hK₁_pos.le
    linarith
  have hδ_half : ‖δ‖ ≤ 1 / 2 := by
    have hq_bound : q ≤ 1 / (4 * (Real.sqrt A + K₁)) := by
      have hsq : q ^ 2 ≤ (1 / (4 * (Real.sqrt A + K₁))) ^ 2 := by
        rw [hq_sq]; exact hz_small.le.trans (min_le_right _ _)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    calc ‖δ‖
      _ ≤ (Real.sqrt A + K₁) * q := hδ_norm_le
      _ ≤ (Real.sqrt A + K₁) * (1 / (4 * (Real.sqrt A + K₁))) :=
          mul_le_mul_of_nonneg_left hq_bound (by positivity : 0 ≤ Real.sqrt A + K₁)
      _ = 1 / 4 := by field_simp [show Real.sqrt A + K₁ ≠ 0 by positivity]
      _ ≤ 1 / 2 := by norm_num
  have htri : ‖-Complex.log (analyticUBParam a z) - uScale a z‖ ≤
      ‖-Complex.log (1 - δ) - δ‖ + ‖δ - uScale a z‖ := by
    rw [show analyticUBParam a z = 1 - δ by dsimp [δ]; ring]
    simpa [sub_add_sub_cancel] using norm_add_le (-Complex.log (1 - δ) - δ) (δ - uScale a z)
  have hδ_sq_le : ‖δ‖ ^ 2 ≤ (Real.sqrt A + K₁) ^ 2 * ‖1 - z / (ubRadius a : ℂ)‖ := by
    calc ‖δ‖ ^ 2
      _ ≤ ((Real.sqrt A + K₁) * q) ^ 2 := pow_le_pow_left₀ (norm_nonneg δ) hδ_norm_le 2
      _ = (Real.sqrt A + K₁) ^ 2 * ‖1 - z / (ubRadius a : ℂ)‖ := by rw [mul_pow, hq_sq]
  have hc_mul := mul_le_mul_of_nonneg_left hδ_sq_le hCL_pos.le
  linarith [htri, hlog_bd hδ_half, hδ_sub_le, hc_mul]

private lemma tendsto_neg_log_analyticUBParam_div_uScale (a : ℕ) :
    Tendsto (fun z : ℂ ↦ (-Complex.log (analyticUBParam a z)) / uScale a z)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 1) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨C, hC⟩ := (neg_log_analyticUBParam_sub_uScale_isBigO a).bound
  have hq_tend : Tendsto
      (fun z : ℂ ↦ (|C| / Real.sqrt A) * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ))
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    simpa using (tendsto_rpow_norm_one_sub_div_ubRadius a (by norm_num)).const_mul
      (|C| / Real.sqrt A)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hC, hq_tend.eventually (gt_mem_nhds hε), self_mem_nhdsWithin]
    with z hz_bd hz_lt hzD
  have hq_ne0 : 1 - z / (ubRadius a : ℂ) ≠ 0 :=
    Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hzD)
  have hpos_w : 0 < ‖1 - z / (ubRadius a : ℂ)‖ := norm_pos_iff.mpr hq_ne0
  have hu_norm : ‖uScale a z‖ = Real.sqrt A * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) :=
    uScale_norm_eq a hzD
  have hu_ne : uScale a z ≠ 0 := norm_pos_iff.mp (by rw [hu_norm]; positivity)
  rw [dist_eq_norm, div_sub_one hu_ne, norm_div, hu_norm]
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hz_bd
  have hC_le : C * ‖1 - z / (ubRadius a : ℂ)‖ ≤
      |C| * (‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 2 := by
    have hsq : (‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖1 - z / (ubRadius a : ℂ)‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_w.le]; norm_num
    rw [hsq]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hpos_w.le
  calc ‖-Complex.log (analyticUBParam a z) - uScale a z‖ /
        (Real.sqrt A * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ))
    _ ≤ (|C| * (‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 2) /
          (Real.sqrt A * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) :=
        div_le_div_of_nonneg_right (hz_bd.trans hC_le) (by positivity)
    _ = (|C| / Real.sqrt A) * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
        have hne : ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        field_simp [hne, hsA]
    _ < ε := hz_lt

private lemma tendsto_norm_neg_log_analyticUBParam (a : ℕ) :
    Tendsto (fun z : ℂ ↦ ‖-Complex.log (analyticUBParam a z)‖)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
  have h1 := (tendsto_neg_log_analyticUBParam_div_uScale a).norm.mul
    ((tendsto_rpow_norm_one_sub_div_ubRadius a (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (Real.sqrt ((a : ℝ) + 4)))
  rw [norm_one, mul_zero, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hzD
  rw [← uScale_norm_eq a hzD, ← norm_mul, div_mul_cancel₀ _ (uScale_ne_zero a hzD)]

private noncomputable def ubSubsectorAngle (a : ℕ) : ℝ :=
  ((Real.pi - ubDeltaAngle a) / 2 + Real.pi / 2) / 2

private lemma ubSubsectorAngle_bounds (a : ℕ) :
    0 ≤ ubSubsectorAngle a ∧ ubSubsectorAngle a < Real.pi / 2 ∧
      (Real.pi - ubDeltaAngle a) / 2 < ubSubsectorAngle a := by
  unfold ubSubsectorAngle
  exact ⟨by linarith [ubDeltaAngle_lt_pi_div_two a, Real.pi_pos],
    by linarith [ubDeltaAngle_pos a],
    by linarith [ubDeltaAngle_pos a]⟩

private lemma eventually_neg_log_sector_and_log (a : ℕ) :
    ∀ᶠ z in 𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ),
      0 < (-Complex.log (analyticUBParam a z)).re ∧
        |(-Complex.log (analyticUBParam a z)).arg| ≤ ubSubsectorAngle a ∧
        Complex.log (-Complex.log (analyticUBParam a z)) =
          Complex.log (uScale a z) +
            Complex.log ((-Complex.log (analyticUBParam a z)) / uScale a z) ∧
        analyticUBParam a z ≠ 0 := by
  obtain ⟨_, hθ₁_lt, hθ₀_lt₁⟩ := ubSubsectorAngle_bounds a
  have hrat_tend := tendsto_neg_log_analyticUBParam_div_uScale a
  have harg_rat : Tendsto (fun z : ℂ ↦ |((-Complex.log (analyticUBParam a z)) / uScale a z).arg|)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    have hcont : ContinuousAt (fun w : ℂ ↦ |w.arg|) 1 :=
      continuous_abs.continuousAt.comp
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)))
    have h0 : (0 : ℝ) = |(1 : ℂ).arg| := by simp
    rw [h0]
    exact hcont.tendsto.comp hrat_tend
  obtain ⟨K₀, hK₀⟩ := (one_sub_analyticUBParam_sub_uScale_isBigO a).bound
  have hu_tend1 : Tendsto (fun z : ℂ ↦ ‖1 - analyticUBParam a z‖)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    have hmaj_t := ((tendsto_rpow_norm_one_sub_div_ubRadius a
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.sqrt ((a : ℝ) + 4))).add
      ((tendsto_norm_one_sub_div_ubRadius a).const_mul (|K₀| + 1))
    rw [mul_zero, mul_zero, add_zero] at hmaj_t
    refine squeeze_zero_norm' ?_ hmaj_t
    filter_upwards [hK₀, self_mem_nhdsWithin] with z hz_bd hzD
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hz_bd ⊢
    have htri : ‖1 - analyticUBParam a z‖ ≤
        ‖uScale a z‖ + ‖(1 - analyticUBParam a z) - uScale a z‖ := by
      simpa using norm_add_le (uScale a z) ((1 - analyticUBParam a z) - uScale a z)
    rw [uScale_norm_eq a hzD] at htri
    have hle_K : K₀ * ‖1 - z / (ubRadius a : ℂ)‖ ≤ (|K₀| + 1) * ‖1 - z / (ubRadius a : ℂ)‖ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₀]) (norm_nonneg _)
    linarith
  have hdiff_pos : 0 < ubSubsectorAngle a - (Real.pi - ubDeltaAngle a) / 2 := by linarith
  filter_upwards [hrat_tend.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
    harg_rat.eventually (gt_mem_nhds hdiff_pos),
    hu_tend1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with z hz_ball hz_arg hz_u1 hzD
  obtain ⟨_, hu_arg, _⟩ := uScale_sector_and_log a hzD
  have hu_ne := uScale_ne_zero a hzD
  set q := (-Complex.log (analyticUBParam a z)) / uScale a z
  have hq_dist : ‖q - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  have hq_re : 0 < q.re := by
    have h1 := (Complex.abs_re_le_norm (q - 1)).trans_lt hq_dist
    rw [Complex.sub_re, Complex.one_re] at h1; linarith [abs_lt.mp h1]
  have hq_ne : q ≠ 0 := by intro h; rw [h, Complex.zero_re] at hq_re; exact lt_irrefl 0 hq_re
  have hmul_eq : uScale a z * q = -Complex.log (analyticUBParam a z) := mul_div_cancel₀ _ hu_ne
  have hsum_abs : |(uScale a z).arg + q.arg| ≤ ubSubsectorAngle a :=
    (abs_add_le _ _).trans (by linarith [hu_arg, show |q.arg| < _ from hz_arg])
  have hlt_pi : ubSubsectorAngle a < Real.pi := hθ₁_lt.trans (half_lt_self Real.pi_pos)
  have hlog_mul := Complex.log_mul hu_ne hq_ne
    ⟨by linarith [(abs_le.mp hsum_abs).1], (abs_le.mp hsum_abs).2.trans hlt_pi.le⟩
  rw [hmul_eq] at hlog_mul
  have ht_arg : |(-Complex.log (analyticUBParam a z)).arg| ≤ ubSubsectorAngle a := by
    rw [← Complex.log_im, hlog_mul, Complex.add_im, Complex.log_im, Complex.log_im]
    exact hsum_abs
  have ht_ne : -Complex.log (analyticUBParam a z) ≠ 0 := by
    rw [← hmul_eq]; exact mul_ne_zero hu_ne hq_ne
  have ht_re : 0 < (-Complex.log (analyticUBParam a z)).re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (ht_arg.trans_lt hθ₁_lt)).resolve_right ht_ne
  have hu_param_ne : analyticUBParam a z ≠ 0 := by
    intro h0; rw [h0, sub_zero, norm_one] at hz_u1; norm_num at hz_u1
  exact ⟨ht_re, ht_arg, hlog_mul, hu_param_ne⟩

private lemma tendsto_dyadicOscillatorySum_sub (a : ℕ) :
    Tendsto (fun z : ℂ ↦
      dyadicOscillatorySum (-Complex.log (analyticUBParam a z)) -
        dyadicOscillatorySum (uScale a z))
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
  obtain ⟨hθ₁_nn, hθ₁_lt, hθ₀_lt₁⟩ := ubSubsectorAngle_bounds a
  obtain ⟨C, _, κ, hκ_pos, hsec⟩ := summable_norm_dyadicOscillatoryTerm_of_arg_le hθ₁_nn hθ₁_lt
  have hrat_tend := tendsto_neg_log_analyticUBParam_div_uScale a
  have hev_sector := eventually_neg_log_sector_and_log a
  let f : ℂ → {k : ℤ // k ≠ 0} → ℂ := fun z k ↦
    Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
      ((-Complex.log (analyticUBParam a z)) ^ (-dyadicMellinPole k.1) -
        (uScale a z) ^ (-dyadicMellinPole k.1))
  have hmaj := summable_osc_exp_bound (2 * C) hκ_pos
  have hterm_tend : ∀ k : {k : ℤ // k ≠ 0}, Tendsto (fun z : ℂ ↦ f z k)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    intro k
    have hq_cpow : Tendsto
        (fun z : ℂ ↦ ((-Complex.log (analyticUBParam a z)) / uScale a z) ^
          (-dyadicMellinPole k.1) - 1)
        (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
        (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℂ ↦ w ^ (-dyadicMellinPole k.1) - 1) 1 :=
        (differentiableAt_id.cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))).continuousAt.sub continuousAt_const
      have h0 : (0 : ℂ) = (1 : ℂ) ^ (-dyadicMellinPole k.1) - 1 := by simp
      rw [h0]
      exact hc.tendsto.comp hrat_tend
    have hbd_tend := (hq_cpow.norm).const_mul (C * Real.exp (-κ * |(k.1 : ℝ)|))
    rw [norm_zero, mul_zero] at hbd_tend
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hev_sector, hbd_tend.eventually (gt_mem_nhds hε), self_mem_nhdsWithin]
      with z ⟨ht_re, _, hlog_eq, _⟩ hz_lt hzD
    obtain ⟨hu_re, hu_arg, _⟩ := uScale_sector_and_log a hzD
    have hu_ne := uScale_ne_zero a hzD
    have ht_ne : -Complex.log (analyticUBParam a z) ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at ht_re; exact lt_irrefl 0 ht_re
    have hq_ne : (-Complex.log (analyticUBParam a z)) / uScale a z ≠ 0 := div_ne_zero ht_ne hu_ne
    have hpow_mul : (-Complex.log (analyticUBParam a z)) ^ (-dyadicMellinPole k.1) =
        (uScale a z) ^ (-dyadicMellinPole k.1) *
          ((-Complex.log (analyticUBParam a z)) / uScale a z) ^ (-dyadicMellinPole k.1) := by
      rw [Complex.cpow_def_of_ne_zero ht_ne, hlog_eq, add_mul, Complex.exp_add,
        ← Complex.cpow_def_of_ne_zero hu_ne, ← Complex.cpow_def_of_ne_zero hq_ne]
    have hfz : f z k = (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
          (uScale a z) ^ (-dyadicMellinPole k.1)) *
        (((-Complex.log (analyticUBParam a z)) / uScale a z) ^ (-dyadicMellinPole k.1) - 1) := by
      dsimp [f]; rw [hpow_mul]; ring
    have hu_sec := (hsec hu_re (hu_arg.trans hθ₀_lt₁.le)).1 k
    rw [dist_zero_right, hfz, norm_mul]
    exact (mul_le_mul_of_nonneg_right hu_sec (norm_nonneg _)).trans_lt hz_lt
  have hbound : ∀ᶠ z in
      𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ),
      ∀ k : {k : ℤ // k ≠ 0}, ‖f z k‖ ≤ 2 * C * Real.exp (-κ * |(k.1 : ℝ)|) := by
    filter_upwards [hev_sector, self_mem_nhdsWithin] with z ⟨ht_re, ht_arg, _, _⟩ hzD k
    obtain ⟨hu_re, hu_arg, _⟩ := uScale_sector_and_log a hzD
    have h1 := (hsec ht_re ht_arg).1 k
    have h2 := (hsec hu_re (hu_arg.trans hθ₀_lt₁.le)).1 k
    dsimp [f]; rw [mul_sub]; exact (norm_sub_le _ _).trans (by linarith)
  have htann := tendsto_tsum_of_dominated_convergence hmaj hterm_tend hbound
  rw [tsum_zero] at htann
  refine htann.congr' ?_
  filter_upwards [hev_sector, self_mem_nhdsWithin] with z ⟨ht_re, ht_arg, _, _⟩ hzD
  obtain ⟨hu_re, hu_arg, _⟩ := uScale_sector_and_log a hzD
  have hs1 := (hsec ht_re ht_arg).2.of_norm
  have hs2 := (hsec hu_re (hu_arg.trans hθ₀_lt₁.le)).2.of_norm
  rw [dyadicOscillatorySum_def, dyadicOscillatorySum_def, ← hs1.tsum_sub hs2]
  exact tsum_congr fun _ ↦ by dsimp [f]; ring

/-- Real coefficient $\frac{\gamma - \log \pi}{\log 2} - \frac{1}{2} + \frac{\log(a + 4)}{2\log 2}$
of $\sqrt{a + 4}\,\sqrt{1 - (a + 4) z}$ in the singular expansion (`main.tex:594`). -/
noncomputable def ubLinearCoeff (a : ℕ) : ℝ :=
  (Real.eulerMascheroniConstant - Real.log Real.pi) / Real.log 2 - 1 / 2 +
    Real.log ((a : ℝ) + 4) / (2 * Real.log 2)

/-- Definitional expansion of `ubLinearCoeff`. -/
theorem ubLinearCoeff_def (a : ℕ) :
    ubLinearCoeff a =
      (Real.eulerMascheroniConstant - Real.log Real.pi) / Real.log 2 - 1 / 2 +
        Real.log ((a : ℝ) + 4) / (2 * Real.log 2) := by rfl

/-- Explicit complex singular model function on the $\Delta$-domain (`main.tex:585, 593–595`). -/
noncomputable def ubSingularModel (a : ℕ) (z : ℂ) : ℂ :=
  2 + ((Real.sqrt ((a : ℝ) + 4) / (2 * Real.log 2) : ℝ) : ℂ) *
      sqrtMulLogFunc (z / (ubRadius a : ℂ)) +
    ((ubLinearCoeff a * Real.sqrt ((a : ℝ) + 4) : ℝ) : ℂ) *
      (1 - z / (ubRadius a : ℂ)) ^ (1 / 2 : ℂ) +
    analyticOscSum a z

/-- Definitional expansion of `ubSingularModel`. -/
theorem ubSingularModel_def (a : ℕ) (z : ℂ) :
    ubSingularModel a z =
      2 + ((Real.sqrt ((a : ℝ) + 4) / (2 * Real.log 2) : ℝ) : ℂ) *
          sqrtMulLogFunc (z / (ubRadius a : ℂ)) +
        ((ubLinearCoeff a * Real.sqrt ((a : ℝ) + 4) : ℝ) : ℂ) *
          (1 - z / (ubRadius a : ℂ)) ^ (1 / 2 : ℂ) +
        analyticOscSum a z := by rfl

/-- Holomorphicity of `ubSingularModel a` across the $\Delta$-domain. -/
theorem differentiableOn_ubSingularModel (a : ℕ) :
    DifferentiableOn ℂ (ubSingularModel a)
      (rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) := by
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  have h1sub : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - z / (ubRadius a : ℂ)) D :=
    (differentiableOn_const 1).sub (differentiableOn_id.div_const _)
  have hslit : ∀ z ∈ D, 1 - z / (ubRadius a : ℂ) ∈ Complex.slitPlane :=
    fun _ hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hz
  have hsqrt : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z / (ubRadius a : ℂ)) ^ (1 / 2 : ℂ)) D :=
    h1sub.cpow_const (c := (1 / 2 : ℂ)) hslit
  have hlog : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.log (1 - z / (ubRadius a : ℂ))) D :=
    fun z hz ↦ by
      simpa [Function.comp_def] using
        (((Complex.hasDerivAt_log (hslit z hz)).comp z
          (((hasDerivAt_id z).div_const (ubRadius a : ℂ)).const_sub
            (1 : ℂ))).differentiableAt).differentiableWithinAt
  have hmulLog : DifferentiableOn ℂ (fun z : ℂ ↦ sqrtMulLogFunc (z / (ubRadius a : ℂ))) D :=
    (hsqrt.mul hlog).congr fun z _ ↦ by rw [sqrtMulLogFunc_def, Pi.mul_apply]
  exact ((((differentiableOn_const (2 : ℂ)).add
    (hmulLog.const_mul ((Real.sqrt ((a : ℝ) + 4) / (2 * Real.log 2) : ℝ) : ℂ))).add
    (hsqrt.const_mul ((ubLinearCoeff a * Real.sqrt ((a : ℝ) + 4) : ℝ) : ℂ))).add
    (differentiableOn_analyticOscSum a)).congr fun z _ ↦ by
      rw [ubSingularModel_def]; simp only [Pi.add_apply]

private lemma rpow_half_mul_abs_log_le_four_rpow_quarter {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ (1 / 2 : ℝ) * |Real.log x| ≤ 4 * x ^ (1 / 4 : ℝ) := by
  rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1.le)]
  set y := (x⁻¹) ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hlog_y : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hlog_eq : Real.log y = -Real.log x / 4 := by
    dsimp [y]; rw [Real.log_rpow (inv_pos.mpr hx0), Real.log_inv]; ring
  have hy_mul : x ^ (1 / 2 : ℝ) * y = x ^ (1 / 4 : ℝ) := by
    dsimp [y]; rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; norm_num
  calc x ^ (1 / 2 : ℝ) * (-Real.log x)
    _ ≤ x ^ (1 / 2 : ℝ) * (4 * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0.le _)
    _ = 4 * (x ^ (1 / 2 : ℝ) * y) := by ring
    _ = 4 * x ^ (1 / 4 : ℝ) := by rw [hy_mul]

private lemma tendsto_rat_sub_one_mul_log_uScale (a : ℕ) :
    Tendsto (fun z : ℂ ↦
      ‖(-Complex.log (analyticUBParam a z)) / uScale a z - 1‖ *
        (Real.sqrt ((a : ℝ) + 4) *
          (|Real.log ((a : ℝ) + 4)| + |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi) /
          Real.log 2))
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C_sub, hC_sub⟩ := (neg_log_analyticUBParam_sub_uScale_isBigO a).bound
  have hpow_quarter : Tendsto
      (fun z : ℂ ↦ ((|C_sub| + 1) / Real.log 2) *
        (|Real.log ((a : ℝ) + 4)| * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) +
          4 * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 4 : ℝ) +
          Real.pi * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)))
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    have h12 := tendsto_rpow_norm_one_sub_div_ubRadius a (by norm_num : (0 : ℝ) < 1 / 2)
    have h14 := tendsto_rpow_norm_one_sub_div_ubRadius a (by norm_num : (0 : ℝ) < 1 / 4)
    simpa using (((h12.const_mul |Real.log ((a : ℝ) + 4)|).add (h14.const_mul 4)).add
      (h12.const_mul Real.pi)).const_mul ((|C_sub| + 1) / Real.log 2)
  refine squeeze_zero_norm' ?_ hpow_quarter
  filter_upwards [hC_sub,
    (tendsto_norm_one_sub_div_ubRadius a).eventually (gt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with z hz_bd hw_lt1 hzD
  have hne0 : 1 - z / (ubRadius a : ℂ) ≠ 0 :=
    Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hzD)
  have hpw : 0 < ‖1 - z / (ubRadius a : ℂ)‖ := norm_pos_iff.mpr hne0
  have hu_ne := uScale_ne_zero a hzD
  rw [Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hz_bd
  have hrat_le : ‖(-Complex.log (analyticUBParam a z)) / uScale a z - 1‖ *
      Real.sqrt ((a : ℝ) + 4) ≤ (|C_sub| + 1) * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
    rw [div_sub_one hu_ne, norm_div, uScale_norm_eq a hzD]
    have hsq : ‖1 - z / (ubRadius a : ℂ)‖ =
        (‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpw.le]; norm_num
    have hbd2 : ‖-Complex.log (analyticUBParam a z) - uScale a z‖ ≤
        (|C_sub| + 1) * (‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 2 := by
      calc ‖-Complex.log (analyticUBParam a z) - uScale a z‖
        _ ≤ C_sub * ‖1 - z / (ubRadius a : ℂ)‖ := hz_bd
        _ ≤ (|C_sub| + 1) * ‖1 - z / (ubRadius a : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_sub]) hpw.le
        _ = (|C_sub| + 1) * (‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 2 := by rw [← hsq]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hbd2 (by positivity)).trans_eq (by ring)
  have hlog_q := rpow_half_mul_abs_log_le_four_rpow_quarter hpw hw_lt1
  calc ‖(-Complex.log (analyticUBParam a z)) / uScale a z - 1‖ *
        (Real.sqrt ((a : ℝ) + 4) *
          (|Real.log ((a : ℝ) + 4)| + |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi) /
          Real.log 2)
    _ = (‖(-Complex.log (analyticUBParam a z)) / uScale a z - 1‖ * Real.sqrt ((a : ℝ) + 4)) *
          (|Real.log ((a : ℝ) + 4)| + |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi) /
          Real.log 2 := by ring
    _ ≤ ((|C_sub| + 1) * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) *
          (|Real.log ((a : ℝ) + 4)| + |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi) /
          Real.log 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrat_le (by positivity)) hlog2_pos.le
    _ = ((|C_sub| + 1) / Real.log 2) *
          (|Real.log ((a : ℝ) + 4)| * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) +
            ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) * |Real.log ‖1 - z / (ubRadius a : ℂ)‖| +
            Real.pi * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ ((|C_sub| + 1) / Real.log 2) *
          (|Real.log ((a : ℝ) + 4)| * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) +
            4 * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 4 : ℝ) +
            Real.pi * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hlog_q]) (by positivity)

private lemma tendsto_two_mul_tFun_err (a : ℕ) (C_fp K_lin : ℝ) :
    Tendsto (fun z : ℂ ↦
      C_fp * (‖(-Complex.log (analyticUBParam a z)) / uScale a z‖ ^ 2 * ((a : ℝ) + 4) *
          ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) +
        ‖(-Complex.log (analyticUBParam a z)) / uScale a z - 1‖ *
          (Real.sqrt ((a : ℝ) + 4) *
            (|Real.log ((a : ℝ) + 4)| + |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi) /
            Real.log 2) +
        ‖(-Complex.log (analyticUBParam a z)) / uScale a z‖ * Real.sqrt ((a : ℝ) + 4) *
          ‖Complex.log ((-Complex.log (analyticUBParam a z)) / uScale a z)‖ / Real.log 2 +
        K_lin * ‖(-Complex.log (analyticUBParam a z)) / uScale a z - 1‖ +
        (2 * Real.sqrt ((a : ℝ) + 4) / Real.log 2) *
          ‖dyadicOscillatorySum (-Complex.log (analyticUBParam a z)) -
            dyadicOscillatorySum (uScale a z)‖)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
  have hrat := tendsto_neg_log_analyticUBParam_div_uScale a
  have hlog_rat : Tendsto
      (fun z : ℂ ↦ ‖Complex.log ((-Complex.log (analyticUBParam a z)) / uScale a z)‖)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    have hc := (hrat.clog (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))).norm
    rwa [Complex.log_one, norm_zero] at hc
  have h12 := tendsto_rpow_norm_one_sub_div_ubRadius a (by norm_num : (0 : ℝ) < 1 / 2)
  have ht1 : Tendsto (fun z : ℂ ↦
      C_fp * (‖(-Complex.log (analyticUBParam a z)) / uScale a z‖ ^ 2 * ((a : ℝ) + 4) *
        ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)))
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    simpa using (((hrat.norm.pow 2).mul_const ((a : ℝ) + 4)).mul h12).const_mul C_fp
  have ht3 : Tendsto (fun z : ℂ ↦
      ‖(-Complex.log (analyticUBParam a z)) / uScale a z‖ * Real.sqrt ((a : ℝ) + 4) *
        ‖Complex.log ((-Complex.log (analyticUBParam a z)) / uScale a z)‖ / Real.log 2)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    simpa using (((hrat.norm.mul_const (Real.sqrt ((a : ℝ) + 4))).mul hlog_rat).div_const
      (Real.log 2))
  have ht4 : Tendsto
      (fun z : ℂ ↦ K_lin * ‖(-Complex.log (analyticUBParam a z)) / uScale a z - 1‖)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    simpa using ((hrat.sub_const (1 : ℂ)).norm).const_mul K_lin
  have ht5 : Tendsto (fun z : ℂ ↦
      (2 * Real.sqrt ((a : ℝ) + 4) / Real.log 2) *
        ‖dyadicOscillatorySum (-Complex.log (analyticUBParam a z)) -
          dyadicOscillatorySum (uScale a z)‖)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    simpa using ((tendsto_dyadicOscillatorySum_sub a).norm).const_mul _
  simpa using (((ht1.add (tendsto_rat_sub_one_mul_log_uScale a)).add ht3).add ht4).add ht5

private lemma norm_add6_le (z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    ‖z₁ + (z₂ + z₃ + z₄ + z₅ + z₆)‖ ≤
      ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ := by
  linarith [norm_add_le z₁ (z₂ + z₃ + z₄ + z₅ + z₆),
    norm_add_le (z₂ + z₃ + z₄ + z₅) z₆, norm_add_le (z₂ + z₃ + z₄) z₅,
    norm_add_le (z₂ + z₃) z₄, norm_add_le z₂ z₃]

private lemma two_mul_tFun_dyadicHarmonicSum_sub_model (a : ℕ) :
    (fun z : ℂ ↦ 2 * (-Complex.log (analyticUBParam a z)) *
        dyadicHarmonicSum (-Complex.log (analyticUBParam a z)) - ubSingularModel a z)
      =o[𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ)]
      fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hθ₁_nn, hθ₁_lt, _⟩ := ubSubsectorAngle_bounds a
  obtain ⟨δ_fp, hδ_fp, C_fp, _, hfp⟩ :=
    flajolet_prodinger_two_mul_dyadicHarmonicSum hθ₁_nn hθ₁_lt
  obtain ⟨C_osc, _, κ, hκ_pos, hsec_osc⟩ :=
    summable_norm_dyadicOscillatoryTerm_of_arg_le hθ₁_nn hθ₁_lt
  let tFun : ℂ → ℂ := fun z ↦ -Complex.log (analyticUBParam a z)
  set c_lin : ℝ := (Real.eulerMascheroniConstant - Real.log Real.pi) / Real.log 2 - 1 / 2
  set M_osc : ℝ := ∑' k : {k : ℤ // k ≠ 0}, C_osc * Real.exp (-κ * |(k.1 : ℝ)|)
  set K_lin : ℝ := |c_lin| * Real.sqrt A + 2 * Real.sqrt A * |M_osc| / Real.log 2
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_neg_log_sector_and_log a,
    (tendsto_norm_neg_log_analyticUBParam a).eventually (gt_mem_nhds hδ_fp),
    (tendsto_two_mul_tFun_err a C_fp K_lin).eventually (gt_mem_nhds hε),
    self_mem_nhdsWithin] with z ⟨ht_re, ht_arg, hlog_mul, _⟩ hz_t hz_err hzD
  obtain ⟨_, _, hlog_u⟩ := uScale_sector_and_log a hzD
  have hu_ne := uScale_ne_zero a hzD
  set q := tFun z / uScale a z
  have hmul_uq : q * uScale a z = tFun z := div_mul_cancel₀ _ hu_ne
  have hfp_z := hfp ht_re ht_arg hz_t.le
  have hmodel_id : 2 + uScale a z * Complex.log (uScale a z) / Real.log 2 +
      (c_lin : ℂ) * uScale a z +
      (2 * uScale a z / Real.log 2) * dyadicOscillatorySum (uScale a z) =
      ubSingularModel a z := by
    rw [ubSingularModel_def, analyticOscSum_eq_dyadicOscillatorySum a hzD, hlog_u,
      sqrtMulLogFunc_def, ubLinearCoeff_def]
    dsimp [uScale, c_lin, A]
    have hl2_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
    push_cast; field_simp [hl2_ne]; ring
  have hsplit : 2 * tFun z * dyadicHarmonicSum (tFun z) - ubSingularModel a z =
      (2 * tFun z * dyadicHarmonicSum (tFun z) -
        (2 + tFun z * Complex.log (tFun z) / Real.log 2 +
          (c_lin : ℂ) * tFun z +
          (2 * tFun z / Real.log 2) * dyadicOscillatorySum (tFun z))) +
      ((q - 1) * uScale a z * Complex.log (uScale a z) / Real.log 2 +
        q * uScale a z * Complex.log q / Real.log 2 +
        (c_lin : ℂ) * (q - 1) * uScale a z +
        (2 * (q - 1) * uScale a z / Real.log 2) * dyadicOscillatorySum (tFun z) +
        (2 * uScale a z / Real.log 2) *
          (dyadicOscillatorySum (tFun z) - dyadicOscillatorySum (uScale a z))) := by
    rw [← hmodel_id, hlog_mul, ← hmul_uq]; ring
  have hs := hsec_osc ht_re ht_arg
  have hosc_norm : ‖dyadicOscillatorySum (tFun z)‖ ≤ |M_osc| := by
    rw [dyadicOscillatorySum_def]
    exact ((norm_tsum_le_tsum_norm hs.2).trans
      (hs.2.tsum_le_tsum hs.1 (summable_osc_exp_bound C_osc hκ_pos))).trans (le_abs_self M_osc)
  have hlog_u_norm : ‖Complex.log (uScale a z)‖ ≤
      |Real.log A| + |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi := by
    rw [hlog_u, show Complex.log (1 - z / (ubRadius a : ℂ)) =
      (Real.log ‖1 - z / (ubRadius a : ℂ)‖ : ℂ) +
        ((1 - z / (ubRadius a : ℂ)).arg : ℂ) * Complex.I by
      rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]]
    have htri1 := norm_add_le (Real.log A : ℂ)
      ((Real.log ‖1 - z / (ubRadius a : ℂ)‖ : ℂ) +
        ((1 - z / (ubRadius a : ℂ)).arg : ℂ) * Complex.I)
    have htri2 := norm_add_le (Real.log ‖1 - z / (ubRadius a : ℂ)‖ : ℂ)
      (((1 - z / (ubRadius a : ℂ)).arg : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_eq_abs] at htri1 htri2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at htri2
    rw [norm_div, Complex.norm_ofNat]
    linarith [Complex.abs_arg_le_pi (1 - z / (ubRadius a : ℂ)), abs_nonneg (Real.log A),
      abs_nonneg (Real.log ‖1 - z / (ubRadius a : ℂ)‖), Real.pi_pos]
  set rHalf : ℝ := ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)
  have hp_w_nn : 0 ≤ rHalf := Real.rpow_nonneg (norm_nonneg _) _
  have hu_norm : ‖uScale a z‖ = Real.sqrt A * rHalf := uScale_norm_eq a hzD
  have ht_sq_eq : ‖tFun z‖ ^ 2 = (‖q‖ ^ 2 * A * rHalf) * rHalf := by
    have h1 : ‖tFun z‖ = ‖q‖ * (Real.sqrt A * rHalf) := by rw [← hu_norm, ← norm_mul, hmul_uq]
    rw [h1]; ring_nf; rw [Real.sq_sqrt hA_pos.le]; ring
  rw [Real.norm_of_nonneg hp_w_nn]
  have hb1 : ‖2 * tFun z * dyadicHarmonicSum (tFun z) -
      (2 + tFun z * Complex.log (tFun z) / Real.log 2 + (c_lin : ℂ) * tFun z +
        (2 * tFun z / Real.log 2) * dyadicOscillatorySum (tFun z))‖ ≤
      C_fp * (‖q‖ ^ 2 * A * rHalf) * rHalf := by
    have h := hfp_z; dsimp [c_lin]; rwa [ht_sq_eq, ← mul_assoc] at h
  have hb2 : ‖(q - 1) * uScale a z * Complex.log (uScale a z) / (Real.log 2 : ℂ)‖ ≤
      (‖q - 1‖ * (Real.sqrt A *
        (|Real.log A| + |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi) / Real.log 2)) *
        rHalf := by
    rw [norm_div, norm_mul, norm_mul, hu_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlog2_pos]
    have hm := mul_le_mul_of_nonneg_left hlog_u_norm
      (mul_nonneg (norm_nonneg (q - 1)) (mul_nonneg (Real.sqrt_nonneg A) hp_w_nn))
    exact (div_le_div_of_nonneg_right hm hlog2_pos.le).trans_eq (by ring)
  have hb3 : ‖q * uScale a z * Complex.log q / (Real.log 2 : ℂ)‖ =
      (‖q‖ * Real.sqrt A * ‖Complex.log q‖ / Real.log 2) * rHalf := by
    rw [norm_div, norm_mul, norm_mul, hu_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlog2_pos]; ring
  have hb4 : ‖(c_lin : ℂ) * (q - 1) * uScale a z‖ =
      (|c_lin| * Real.sqrt A * ‖q - 1‖) * rHalf := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm]; ring
  have hb5 : ‖(2 * (q - 1) * uScale a z / (Real.log 2 : ℂ)) * dyadicOscillatorySum (tFun z)‖ ≤
      (2 * Real.sqrt A * |M_osc| / Real.log 2 * ‖q - 1‖) * rHalf := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, hu_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog2_pos]
    exact (mul_le_mul_of_nonneg_left hosc_norm (by positivity)).trans_eq (by ring)
  have hb6 : ‖(2 * uScale a z / (Real.log 2 : ℂ)) *
      (dyadicOscillatorySum (tFun z) - dyadicOscillatorySum (uScale a z))‖ =
      ((2 * Real.sqrt A / Real.log 2) *
        ‖dyadicOscillatorySum (tFun z) - dyadicOscillatorySum (uScale a z)‖) * rHalf := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, hu_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlog2_pos]; ring
  have htri_all := norm_add6_le
    (2 * tFun z * dyadicHarmonicSum (tFun z) -
      (2 + tFun z * Complex.log (tFun z) / Real.log 2 + (c_lin : ℂ) * tFun z +
        (2 * tFun z / Real.log 2) * dyadicOscillatorySum (tFun z)))
    ((q - 1) * uScale a z * Complex.log (uScale a z) / (Real.log 2 : ℂ))
    (q * uScale a z * Complex.log q / (Real.log 2 : ℂ))
    ((c_lin : ℂ) * (q - 1) * uScale a z)
    ((2 * (q - 1) * uScale a z / (Real.log 2 : ℂ)) * dyadicOscillatorySum (tFun z))
    ((2 * uScale a z / (Real.log 2 : ℂ)) *
      (dyadicOscillatorySum (tFun z) - dyadicOscillatorySum (uScale a z)))
  rw [← hsplit] at htri_all
  have hsum_le : ‖2 * tFun z * dyadicHarmonicSum (tFun z) - ubSingularModel a z‖ ≤
      (C_fp * (‖q‖ ^ 2 * A * rHalf) +
        ‖q - 1‖ * (Real.sqrt A *
          (|Real.log A| + |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi) / Real.log 2) +
        ‖q‖ * Real.sqrt A * ‖Complex.log q‖ / Real.log 2 +
        K_lin * ‖q - 1‖ +
        (2 * Real.sqrt A / Real.log 2) *
          ‖dyadicOscillatorySum (tFun z) - dyadicOscillatorySum (uScale a z)‖) * rHalf := by
    dsimp [K_lin]; linarith [htri_all, hb1, hb2, hb3, hb4, hb5, hb6]
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hz_err.le hp_w_nn)

private lemma tendsto_ubSingularModel_at_ubRadius (a : ℕ) :
    Tendsto (ubSingularModel a)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h14 := tendsto_rpow_norm_one_sub_div_ubRadius a (by norm_num : (0 : ℝ) < 1 / 4)
  have h12 := tendsto_rpow_norm_one_sub_div_ubRadius a (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog_t : Tendsto (fun z : ℂ ↦ sqrtMulLogFunc (z / (ubRadius a : ℂ)))
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    have hmaj_log := (h14.const_mul 4).add (h12.const_mul Real.pi)
    rw [mul_zero, mul_zero, add_zero] at hmaj_log
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ hmaj_log)
    filter_upwards [(tendsto_norm_one_sub_div_ubRadius a).eventually (gt_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with z hw_lt1 hzD
    have hne0 : 1 - z / (ubRadius a : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero
        (one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hzD)
    have hpw : 0 < ‖1 - z / (ubRadius a : ℂ)‖ := norm_pos_iff.mpr hne0
    have hlog_norm : ‖Complex.log (1 - z / (ubRadius a : ℂ))‖ ≤
        |Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi := by
      rw [show Complex.log (1 - z / (ubRadius a : ℂ)) =
        (Real.log ‖1 - z / (ubRadius a : ℂ)‖ : ℂ) +
          ((1 - z / (ubRadius a : ℂ)).arg : ℂ) * Complex.I by
        rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
      exact add_le_add le_rfl (Complex.abs_arg_le_pi _)
    rw [Real.norm_of_nonneg (norm_nonneg _), sqrtMulLogFunc_def, norm_mul,
      norm_one_sub_div_ubRadius_cpow_half a hzD]
    calc ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) * ‖Complex.log (1 - z / (ubRadius a : ℂ))‖
      _ ≤ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) *
            (|Real.log ‖1 - z / (ubRadius a : ℂ)‖| + Real.pi) :=
          mul_le_mul_of_nonneg_left hlog_norm (by positivity)
      _ = ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) * |Real.log ‖1 - z / (ubRadius a : ℂ)‖| +
            Real.pi * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by ring
      _ ≤ 4 * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 4 : ℝ) +
            Real.pi * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
          linarith [rpow_half_mul_abs_log_le_four_rpow_quarter hpw hw_lt1]
  have hsqrt_t : Tendsto (fun z : ℂ ↦ (1 - z / (ubRadius a : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (h12.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with _ hzD
    exact (norm_one_sub_div_ubRadius_cpow_half a hzD).symm
  obtain ⟨hθ₁_nn, hθ₁_lt, hθ₀_lt₁⟩ := ubSubsectorAngle_bounds a
  obtain ⟨C_osc, _, κ, hκ_pos, hsec_osc⟩ :=
    summable_norm_dyadicOscillatoryTerm_of_arg_le hθ₁_nn hθ₁_lt
  set M_osc : ℝ := ∑' k : {k : ℤ // k ≠ 0}, C_osc * Real.exp (-κ * |(k.1 : ℝ)|)
  have hosc_t : Tendsto (analyticOscSum a)
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 0) := by
    have hmaj_osc := h12.const_mul (2 * Real.sqrt ((a : ℝ) + 4) * |M_osc| / Real.log 2)
    rw [mul_zero] at hmaj_osc
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ hmaj_osc)
    filter_upwards [self_mem_nhdsWithin] with z hzD
    obtain ⟨hu_re, hu_arg, _⟩ := uScale_sector_and_log a hzD
    have hs := hsec_osc hu_re (hu_arg.trans hθ₀_lt₁.le)
    have hosc_le : ‖dyadicOscillatorySum (uScale a z)‖ ≤ |M_osc| := by
      rw [dyadicOscillatorySum_def]
      exact ((norm_tsum_le_tsum_norm hs.2).trans
        (hs.2.tsum_le_tsum hs.1 (summable_osc_exp_bound C_osc hκ_pos))).trans (le_abs_self M_osc)
    rw [Real.norm_of_nonneg (norm_nonneg _), analyticOscSum_eq_dyadicOscillatorySum a hzD,
      norm_mul, norm_div, norm_mul, Complex.norm_ofNat, uScale_norm_eq a hzD,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog2_pos]
    have hcoef_nn : 0 ≤ 2 * (Real.sqrt ((a : ℝ) + 4) * ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)) /
        Real.log 2 := div_nonneg (mul_nonneg zero_le_two
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))) hlog2_pos.le
    exact (mul_le_mul_of_nonneg_left hosc_le hcoef_nn).trans_eq (by ring)
  have hsum := (((tendsto_const_nhds (x := (2 : ℂ))).add
    (hlog_t.const_mul ((Real.sqrt ((a : ℝ) + 4) / (2 * Real.log 2) : ℝ) : ℂ))).add
    (hsqrt_t.const_mul ((ubLinearCoeff a * Real.sqrt ((a : ℝ) + 4) : ℝ) : ℂ))).add hosc_t
  rw [mul_zero, add_zero, mul_zero, add_zero, add_zero] at hsum
  exact hsum.congr fun z ↦ (ubSingularModel_def a z).symm

/-- Local singular expansion of `analyticTotalRegister a` around `ubRadius a` (`main.tex:593–596`).
-/
theorem analyticTotalRegister_local_expansion (a : ℕ) :
    (fun z : ℂ ↦ analyticTotalRegister a z - ubSingularModel a z)
      =o[𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ)]
      fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let tFun : ℂ → ℂ := fun z ↦ -Complex.log (analyticUBParam a z)
  have hlo2 := two_mul_tFun_dyadicHarmonicSum_sub_model a
  have h12 := tendsto_rpow_norm_one_sub_div_ubRadius a (by norm_num : (0 : ℝ) < 1 / 2)
  have h2tH_tend : Tendsto (fun z : ℂ ↦ 2 * tFun z * dyadicHarmonicSum (tFun z))
      (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
      (𝓝 2) := by
    have hdiff0 : Tendsto
        (fun z : ℂ ↦ 2 * tFun z * dyadicHarmonicSum (tFun z) - ubSingularModel a z)
        (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
        (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ h12)
      filter_upwards [hlo2.bound zero_lt_one] with z hz
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hz
      simpa [tFun] using hz
    simpa using hdiff0.add (tendsto_ubSingularModel_at_ubRadius a)
  obtain ⟨C_sinh, _, hsinh⟩ := norm_sinh_twice_sub_two_mul_le
  have hrat_tend := tendsto_neg_log_analyticUBParam_div_uScale a
  have hlo1 : (fun z : ℂ ↦
      analyticTotalRegister a z - 2 * tFun z * dyadicHarmonicSum (tFun z))
      =o[𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ)]
      fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
    have herr1 : Tendsto (fun z : ℂ ↦
        (3 / 2) * C_sinh * ‖tFun z / uScale a z‖ ^ 2 * A *
          ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ))
        (𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ))
        (𝓝 0) := by
      simpa [tFun] using
        ((((hrat_tend.norm.pow 2).const_mul ((3 / 2) * C_sinh)).mul_const A).mul h12)
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_neg_log_sector_and_log a,
      (tendsto_norm_neg_log_analyticUBParam a).eventually (gt_mem_nhds zero_lt_one),
      (h2tH_tend.norm).eventually (gt_mem_nhds (by norm_num : ‖(2 : ℂ)‖ < 3)),
      herr1.eventually (gt_mem_nhds hε),
      self_mem_nhdsWithin] with z ⟨ht_re, _, _, hu_ne0⟩ ht_lt1 h2tH_lt3 hz_err hzD
    have ht_ne0 : tFun z ≠ 0 := by
      intro h; dsimp [tFun] at h; rw [h, Complex.zero_re] at ht_re; exact lt_irrefl 0 ht_re
    have hexp_neg_t : Complex.exp (-tFun z) = analyticUBParam a z := by
      dsimp [tFun]; rw [neg_neg, Complex.exp_log hu_ne0]
    have hreg_eq : analyticTotalRegister a z =
        (Complex.exp (tFun z) - Complex.exp (-tFun z)) * dyadicHarmonicSum (tFun z) := by
      rw [analyticTotalRegister_def, dyadicHarmonicSum_def, hexp_neg_t]
      have hmul := mul_dyadicDivSeries_eq (analyticUBParam a z)
      have hexp_inv : Complex.exp (tFun z) = (analyticUBParam a z)⁻¹ := by
        rw [show tFun z = -(-tFun z) by ring, Complex.exp_neg, hexp_neg_t]
      rw [hexp_inv, ← hmul]; field_simp [hu_ne0]
    have hdiff_eq : analyticTotalRegister a z - 2 * tFun z * dyadicHarmonicSum (tFun z) =
        ((Complex.exp (tFun z) - Complex.exp (-tFun z)) - 2 * tFun z) / (2 * tFun z) *
          (2 * tFun z * dyadicHarmonicSum (tFun z)) := by
      rw [hreg_eq]; field_simp [ht_ne0]
    set rHalf : ℝ := ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ)
    have hp_w_nn : 0 ≤ rHalf := Real.rpow_nonneg (norm_nonneg _) _
    have ht_sq_eq : ‖tFun z‖ ^ 2 = ‖tFun z / uScale a z‖ ^ 2 * A * rHalf * rHalf := by
      have hun : ‖uScale a z‖ = Real.sqrt A * rHalf := uScale_norm_eq a hzD
      have h1 : ‖tFun z‖ = ‖tFun z / uScale a z‖ * (Real.sqrt A * rHalf) := by
        rw [← hun, ← norm_mul, div_mul_cancel₀ _ (uScale_ne_zero a hzD)]
      rw [h1]; ring_nf; rw [Real.sq_sqrt hA_pos.le]; ring
    rw [hdiff_eq, Real.norm_of_nonneg hp_w_nn, norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have hsinh_z := hsinh ht_lt1.le
    have ht_pos : 0 < ‖tFun z‖ := norm_pos_iff.mpr ht_ne0
    have hdiv_le : ‖(Complex.exp (tFun z) - Complex.exp (-tFun z)) - 2 * tFun z‖ /
        (2 * ‖tFun z‖) ≤ (C_sinh / 2) * ‖tFun z‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact hsinh_z.trans_eq (by ring)
    calc ‖(Complex.exp (tFun z) - Complex.exp (-tFun z)) - 2 * tFun z‖ / (2 * ‖tFun z‖) *
          ‖2 * tFun z * dyadicHarmonicSum (tFun z)‖
      _ ≤ ((C_sinh / 2) * ‖tFun z‖ ^ 2) * 3 :=
          mul_le_mul hdiv_le h2tH_lt3.le (norm_nonneg _) (by positivity)
      _ = ((3 / 2) * C_sinh * ‖tFun z / uScale a z‖ ^ 2 * A * rHalf) * rHalf := by
          rw [ht_sq_eq]; ring
      _ ≤ ε * rHalf := mul_le_mul_of_nonneg_right hz_err.le hp_w_nn
  exact (hlo1.add hlo2).congr'
    (Eventually.of_forall fun z ↦ by dsimp only [Pi.add_apply, tFun]; ring)
    EventuallyEq.rfl

end Papers.arxiv_2106_14782
