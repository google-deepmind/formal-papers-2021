module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syo Kamata, Tatsuhiro Misumi, Naohisa
   Sueishi, Mithat Ünsal, "Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum
   mechanics with Grassmann fields and Wess-Zumino terms", arXiv:2111.05922 (v4),
   https://arxiv.org/abs/2111.05922, DOI: https://doi.org/10.1103/PhysRevD.107.045019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05922.PerturbativeCycles
public import PaperLib.Analysis.SpecialFunctions.MellinLogPower
public import PaperLib.Analysis.SpecialFunctions.StirlingAppell
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Mellin Transforms, Shifted Stirling–Bernoulli Asymptotics, and $\bar{G}$ (arXiv:2111.05922v4)

Formalization of Appendix A of Kamata–Misumi–Sueishi–Ünsal (`arXiv:2111.05922v4`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Truncated Mellin transforms (App. A.1, Eqs. (2011)–(2026))**: defines `truncatedMellin`,
   proves `truncatedMellin_pow_mul_log_pow`, `truncatedMellin_pow_mul_log_pow_one`,
   `truncatedMellin_pow`, and `truncatedMellin_pow_one`, and bridges to Mathlib's `mellin`.
2. **Mellin transforms $M_n[\log \bar{B}](s)$ and analytic pole extraction (App. A.2, Eq. (175))**:
   defines `dwMellinLogB` and `twMellinLogB` ($-1 \le n \le 5$), proves the bion action residues
   $S_{\mathrm{B}} = 1/3, 1/4$, and extracts $(\beta, \alpha)$ via `HasDerivAt` of
   $(s - m)^2 M_n(s)$ with Euler–Mascheroni cancellation.
3. **Bernoulli reflection and shifted Stirling–Appell asymptotics (App. A.3, Eqs. (2130)–(2204))**:
   proves `bernoulli_eval_half_add_sub_eq_zero`, `bernoulliFun_half_add_sub_eq_zero`,
   `bernoulliFun_two_half_add_sub`, `bernoulliFun_four_half_add_sub`, and uniform shifted
   Stirling–Appell Gamma-pair bounds `dwGammaPair_stirlingAppell_le` and
   `twGammaPair_stirlingAppell_le`.
4. **Derivation of $\bar{G}_{-1..4}(E)$ (Eqs. (2171), (2176), (2225), (2229), (1341)–(1359))**:
   verifies $\beta$–$\bar{F}$ and $\log 2$ cancellation and proves `dwGbarMellinPoly_eval` and
   `twGbarMellinPoly_eval` over any $\mathbb{Q}$-algebra.

## Formalization Notes

* Appendix A.2, `M_3[\log \bar{B}](s)` (double-well): prints `+ 6 p^2`; the genuine coefficient
  matching $\bar{F}_3$ and $\bar{G}_3$ is `-6 p^2` (`dwMellinLogB_three_ne_printed`).
* Appendix A.2, `M_5[\log \bar{B}](s)` (double-well): prints `\Gamma(-s)^s`; the genuine factor is
  `\Gamma(-s)` (`dwMellinLogB_five_ne_printed`).
-/

public section

namespace Papers.arxiv_2111_05922

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Real Topology

/-! ### 1. Truncated Mellin Transforms -/

/-- The truncated Mellin transform `∫ x in (0, L), x ^ (-s - 1) * f x` of `f : ℝ → ℝ`. -/
def truncatedMellin (f : ℝ → ℝ) (L s : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) L, x ^ (-s - 1) * f x

/-- Definitional unfolding of `truncatedMellin`. -/
theorem truncatedMellin_def :
    truncatedMellin = fun f L s ↦ ∫ x in Set.Ioo (0 : ℝ) L, x ^ (-s - 1) * f x := (rfl)

@[simp, grind =]
theorem truncatedMellin_apply (f : ℝ → ℝ) (L s : ℝ) :
    truncatedMellin f L s = ∫ x in Set.Ioo (0 : ℝ) L, x ^ (-s - 1) * f x := (rfl)

/-- Closed-form truncated Mellin transform of `x ^ n * (log x) ^ m` on `(0, L)` for `s < n`. -/
theorem truncatedMellin_pow_mul_log_pow {L s : ℝ} (hL : 0 < L) (n m : ℕ) (hs : s < n) :
    truncatedMellin (fun x ↦ x ^ n * (Real.log x) ^ m) L s =
      L ^ ((n : ℝ) - s) * ∑ k ∈ Finset.range (m + 1), ((m.factorial : ℝ) /
        ((m - k).factorial : ℝ)) * ((-1 : ℝ) ^ k * (Real.log L) ^ (m - k) /
          ((n : ℝ) - s) ^ (k + 1)) := by
  rw [truncatedMellin_apply, ← Real.integral_Ioo_rpow_mul_log_pow hL (sub_pos.mpr hs) m]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    rw [← mul_assoc, ← Real.rpow_natCast x n, ← Real.rpow_add hx.1]; congr 2; ring

/-- Unit-interval truncated Mellin transform of `x ^ n * (log x) ^ m` for `s < n`. -/
theorem truncatedMellin_pow_mul_log_pow_one {s : ℝ} (n m : ℕ) (hs : s < n) :
    truncatedMellin (fun x ↦ x ^ n * (Real.log x) ^ m) 1 s =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) / ((n : ℝ) - s) ^ (m + 1) := by
  rw [truncatedMellin_apply, ← Real.integral_Ioo_zero_one_rpow_mul_log_pow (sub_pos.mpr hs) m]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    rw [← mul_assoc, ← Real.rpow_natCast x n, ← Real.rpow_add hx.1]; congr 2; ring

/-- Truncated Mellin transform of `x ^ n` on `(0, L)` for `s < n`. -/
theorem truncatedMellin_pow {L s : ℝ} (hL : 0 < L) (n : ℕ) (hs : s < n) :
    truncatedMellin (fun x ↦ x ^ n) L s = L ^ ((n : ℝ) - s) / ((n : ℝ) - s) := by
  simpa [div_eq_mul_inv] using truncatedMellin_pow_mul_log_pow hL n 0 hs

/-- Unit-interval truncated Mellin transform of `x ^ n` for `s < n`. -/
theorem truncatedMellin_pow_one {s : ℝ} (n : ℕ) (hs : s < n) :
    truncatedMellin (fun x ↦ x ^ n) 1 s = 1 / ((n : ℝ) - s) := by
  simpa using truncatedMellin_pow_mul_log_pow_one n 0 hs

/-- Bridge connecting truncated log-power Mellin transforms to Mathlib's `HasMellin`. -/
theorem hasMellin_indicator_Ioo_pow_mul_log_pow {L : ℝ} (hL : 0 < L) (n m : ℕ) {s : ℂ}
    (hs : s.re < n) :
    HasMellin (Set.indicator (Set.Ioo (0 : ℝ) L)
        (fun x : ℝ ↦ (x : ℂ) ^ n * (Complex.log (x : ℂ)) ^ m)) (-s)
      ((L : ℂ) ^ ((n : ℂ) - s) * ∑ k ∈ Finset.range (m + 1), ((m.factorial : ℂ) /
        ((m - k).factorial : ℂ)) * ((-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k) /
          ((n : ℂ) - s) ^ (k + 1))) := by
  have hre : 0 < ((n : ℂ) - s).re := by simpa using sub_pos.mpr hs
  have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • Set.indicator (Set.Ioo (0 : ℝ) L)
        (fun x : ℝ ↦ (x : ℂ) ^ n * (Complex.log (x : ℂ)) ^ m) t) (Set.indicator (Set.Ioo (0 : ℝ) L)
          (fun t : ℝ ↦ (t : ℂ) ^ (((n : ℂ) - s) - 1) * (Complex.log (t : ℂ)) ^ m)) (Ioi 0) :=
    fun t _ ↦ by
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) L
      · simp only [Set.indicator_of_mem ht, smul_eq_mul, ← mul_assoc, ← Complex.cpow_natCast _ n,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]; congr 2; ring
      · simp [Set.indicator_of_notMem ht]
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent, integrableOn_congr_fun heq measurableSet_Ioi, integrableOn_indicator_iff
      measurableSet_Ioo.nullMeasurableSet, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact Complex.integrableOn_cpow_mul_log_pow_Ioo hL hre m
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator
      measurableSet_Ioo, Set.inter_eq_right.mpr Ioo_subset_Ioi_self]
    exact Complex.integral_Ioo_cpow_mul_log_pow hL hre m

/-- Mathlib `mellin` formula for the indicator of `x ^ n * (log x) ^ m` on `(0, L)`. -/
theorem mellin_indicator_Ioo_pow_mul_log_pow {L : ℝ} (hL : 0 < L) (n m : ℕ) {s : ℂ}
    (hs : s.re < n) :
    mellin (Set.indicator (Set.Ioo (0 : ℝ) L)
        (fun x : ℝ ↦ (x : ℂ) ^ n * (Complex.log (x : ℂ)) ^ m)) (-s) =
      (L : ℂ) ^ ((n : ℂ) - s) * ∑ k ∈ Finset.range (m + 1), ((m.factorial : ℂ) /
        ((m - k).factorial : ℂ)) * ((-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k) /
          ((n : ℂ) - s) ^ (k + 1)) :=
  (hasMellin_indicator_Ioo_pow_mul_log_pow hL n m hs).2

/-- Unit-interval Mathlib `mellin` formula for `x ^ n * (log x) ^ m`. -/
theorem mellin_indicator_Ioo_pow_mul_log_pow_one (n m : ℕ) {s : ℂ} (hs : s.re < n) :
    mellin (Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun x : ℝ ↦ (x : ℂ) ^ n * (Complex.log (x : ℂ)) ^ m)) (-s) =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) / ((n : ℂ) - s) ^ (m + 1) := by
  rw [mellin_indicator_Ioo_pow_mul_log_pow zero_lt_one n m hs, Complex.ofReal_one,
    Complex.one_cpow, one_mul, Complex.log_one, Finset.sum_eq_single m (fun k hk hkm ↦ by
      simp [Nat.sub_ne_zero_iff_lt.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk)) hkm)])
      fun hm ↦ (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim]
  simp; ring

/-! ### 2. Mellin Transforms `M_n[log Bbar](s)` and Analytic Pole Extraction -/

/-- Corrected Mellin coefficients `M_n[log Bbar](s)` (`-1 ≤ n ≤ 5`) for the quantum-deformed
double-well potential. -/
def dwMellinLogB (n : ℤ) (p s : ℂ) : ℂ := match n with
  | -1 => -(2 : ℂ) ^ (3 * s - 2) * (Real.sqrt Real.pi : ℂ) *
      Complex.Gamma (1 - s) * Complex.Gamma (-s) / Complex.Gamma (-2 * s + 5 / 2)
  | 1 => (8 : ℂ) ^ s * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (-s - 1) * Complex.Gamma (-s) /
      Complex.Gamma (-2 * s - 1 / 2) * (-p ^ 2 + 2 * s / 3 + 1)
  | 3 => -(2 : ℂ) ^ (3 * s + 1) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (-s - 3) *
      Complex.Gamma (-s) / Complex.Gamma (-2 * s - 7 / 2) *
      (p ^ 4 - 4 * p ^ 2 * s / 3 - 6 * p ^ 2 + 28 * s ^ 2 / 45 + 152 * s / 45 + 5)
  | 5 => (8 : ℂ) ^ (s + 1) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (-s - 5) *
      Complex.Gamma (-s) / Complex.Gamma (-2 * s - 13 / 2) *
      (-p ^ 6 / 3 + 2 * p ^ 4 * s / 3 + 5 * p ^ 4 - 28 * p ^ 2 * s ^ 2 / 45 - 64 * p ^ 2 * s / 9 -
        67 * p ^ 2 / 3 + 248 * s ^ 3 / 945 + 988 * s ^ 2 / 315 + 11866 * s / 945 + 53 / 3)
  | _ => 0

/-- Literal printed double-well `M_3` with `+ 6 * p ^ 2` for errata verification. -/
def dwMellinLogB3Printed (p s : ℂ) : ℂ :=
  -(2 : ℂ) ^ (3 * s + 1) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (-s - 3) *
    Complex.Gamma (-s) / Complex.Gamma (-2 * s - 7 / 2) *
    (p ^ 4 - 4 * p ^ 2 * s / 3 + 6 * p ^ 2 + 28 * s ^ 2 / 45 + 152 * s / 45 + 5)

/-- Literal printed double-well `M_5` with `Complex.Gamma (-s) ^ s` for errata verification. -/
def dwMellinLogB5Printed (p s : ℂ) : ℂ :=
  (8 : ℂ) ^ (s + 1) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (-s - 5) *
    Complex.Gamma (-s) ^ s / Complex.Gamma (-2 * s - 13 / 2) *
    (-p ^ 6 / 3 + 2 * p ^ 4 * s / 3 + 5 * p ^ 4 - 28 * p ^ 2 * s ^ 2 / 45 - 64 * p ^ 2 * s / 9 -
      67 * p ^ 2 / 3 + 248 * s ^ 3 / 945 + 988 * s ^ 2 / 315 + 11866 * s / 945 + 53 / 3)

/-- Mellin coefficients `M_n[log Bbar](s)` (`-1 ≤ n ≤ 5`) for the quantum-deformed triple-well
potential. -/
def twMellinLogB (n : ℤ) (p s : ℂ) : ℂ := match n with
  | -1 => -3 * (2 : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) * Complex.Gamma (2 - s) *
      Complex.Gamma (-s) / Complex.Gamma (4 - 3 * s)
  | 1 => (2 : ℂ) ^ (s - 3) * Complex.Gamma (-s - 1) * Complex.Gamma (-s) ^ 2 /
      Complex.Gamma (-3 * s - 1) * (-3 * p ^ 2 + 2 * s + 3)
  | 2 => -(2 : ℂ) ^ (s - 3) * Complex.Gamma (-s - 2) * Complex.Gamma (-s - 1) *
      Complex.Gamma (-s) / Complex.Gamma (-3 * (s + 1)) * (p * (p ^ 2 - 1))
  | 3 => (2 : ℂ) ^ (s - 6) * (s + 3) * Complex.Gamma (-s - 3) ^ 2 * Complex.Gamma (-s) /
      (15 * Complex.Gamma (-3 * (s + 2))) *
      (45 * p ^ 4 - 60 * p ^ 2 * s - 270 * p ^ 2 + 28 * s ^ 2 + 152 * s + 225)
  | 4 => (2 : ℂ) ^ (s - 5) * Complex.Gamma (-s - 4) ^ 2 * Complex.Gamma (-s) /
      (3 * (3 * s + 8) * Complex.Gamma (-3 * (s + 3))) *
      (p * (p ^ 2 - 1) * (s + 4) * (-3 * p ^ 2 + 2 * s + 15))
  | 5 => (2 : ℂ) ^ (s - 8) * Complex.Gamma (-s - 5) ^ 2 * Complex.Gamma (-s) /
      ((3 * s + 10) * (3 * s + 11) * (3 * s + 13) * (3 * s + 14) * Complex.Gamma (-3 * (s + 5))) *
      (p ^ 6 * s + 23 * p ^ 6 / 9 - 2 * p ^ 4 * s ^ 2 - 21 * p ^ 4 * s - 385 * p ^ 4 / 9 +
        28 * p ^ 2 * s ^ 3 / 15 + 404 * p ^ 2 * s ^ 2 / 15 + 131 * p ^ 2 * s + 1781 * p ^ 2 / 9 -
        248 * s ^ 4 / 315 - 4772 * s ^ 3 / 405 - 62338 * s ^ 2 / 945 - 470413 * s / 2835 - 473 / 3)
  | _ => 0

private lemma half_sub_ne_neg_nat (n m : ℕ) : (1 / 2 - (n : ℝ)) ≠ -(m : ℝ) := fun h ↦ by
  have : 1 + 2 * m = 2 * n := by exact_mod_cast (by linarith : (1 : ℝ) + 2 * m = 2 * n)
  omega
private lemma complex_Gamma_half_sub_ne_zero_of {z : ℂ} (n : ℕ) (h : z = 1 / 2 - (n : ℂ)) :
    Complex.Gamma z ≠ 0 := by
  rw [h, show (1 / 2 : ℂ) - n = ((1 / 2 - (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.ofReal_ne_zero]; exact Real.Gamma_ne_zero (half_sub_ne_neg_nat n)

/-- The corrected double-well `M_3` differs from the literal printed formula with `+ 6 * p ^ 2`. -/
theorem dwMellinLogB_three_ne_printed :
    dwMellinLogB 3 1 (1 / 2) ≠ dwMellinLogB3Printed 1 (1 / 2) := by
  simp only [dwMellinLogB, dwMellinLogB3Printed]
  have hc : -(2 : ℂ) ^ (3 * (1 / 2 : ℂ) + 1) * (Real.sqrt Real.pi : ℂ) *
      Complex.Gamma (-(1 / 2 : ℂ) - 3) * Complex.Gamma (-(1 / 2 : ℂ)) /
      Complex.Gamma (-2 * (1 / 2 : ℂ) - 7 / 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero))) (Complex.ofReal_ne_zero.mpr
      (by positivity))) (complex_Gamma_half_sub_ne_zero_of 4 (by norm_num)))
      (complex_Gamma_half_sub_ne_zero_of 1 (by norm_num)))
      (complex_Gamma_half_sub_ne_zero_of 5 (by norm_num))
  exact fun h ↦ mul_ne_zero (by norm_num) hc (by linear_combination h : (-12 : ℂ) * _ = 0)

/-- The corrected double-well `M_5` differs from the literal printed formula with `Gamma(-s)^s`. -/
theorem dwMellinLogB_five_ne_printed :
    dwMellinLogB 5 0 (-1 / 2) ≠ dwMellinLogB5Printed 0 (-1 / 2) := by
  simp only [dwMellinLogB, dwMellinLogB5Printed]
  have hpi : 1 < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num), one_pow]; linarith [Real.pi_gt_three]
  have hGne : Complex.Gamma (-(-1 / 2 : ℂ)) ≠ Complex.Gamma (-(-1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) := by
    rw [show -(-1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ne_eq, Complex.ofReal_inj]
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hpi (by norm_num : (-1 / 2 : ℝ) < 0)]
  have hpref : (8 : ℂ) ^ ((-1 / 2 : ℂ) + 1) * (Real.sqrt Real.pi : ℂ) *
      Complex.Gamma (-(-1 / 2 : ℂ) - 5) / Complex.Gamma (-2 * (-1 / 2 : ℂ) - 13 / 2) *
      (-(0 : ℂ) ^ 6 / 3 + 2 * 0 ^ 4 * (-1 / 2) / 3 + 5 * 0 ^ 4 -
        28 * 0 ^ 2 * (-1 / 2) ^ 2 / 45 - 64 * 0 ^ 2 * (-1 / 2) / 9 - 67 * 0 ^ 2 / 3 +
        248 * (-1 / 2) ^ 3 / 945 + 988 * (-1 / 2) ^ 2 / 315 + 11866 * (-1 / 2) / 945 +
        53 / 3) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (.inl (by norm_num))) (Complex.ofReal_ne_zero.mpr (by positivity)))
      (complex_Gamma_half_sub_ne_zero_of 5 (by norm_num)))
      (complex_Gamma_half_sub_ne_zero_of 6 (by norm_num))) (by norm_num)
  exact fun h ↦ hGne (mul_right_cancel₀ hpref (by linear_combination h))

private lemma complex_gamma_one_half : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
    Real.Gamma_one_half_eq]
private lemma tendsto_self_mul_Gamma_neg :
    Tendsto (fun s : ℂ ↦ s * Complex.Gamma (-s)) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hneg : Tendsto (fun s : ℂ ↦ -s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ h ↦ neg_ne_zero.mpr h)
  simpa using (Complex.tendsto_self_mul_Gamma_nhds_zero.comp hneg).neg
private lemma continuousAt_gamma_add_mul (a b : ℝ) (h : ∀ m : ℕ, a ≠ -(m : ℝ)) :
    ContinuousAt (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) + (b : ℂ) * s)) 0 :=
  (Complex.continuousAt_Gamma _ fun m ↦ by
    rw [mul_zero, add_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ne_eq,
      Complex.ofReal_inj]; exact h m).comp (by fun_prop)
private lemma tendsto_mul_Gamma_neg {f : ℂ → ℂ} {c : ℂ} (hc : ContinuousAt f 0)
    (hf : f 0 * (-1) = c) : Tendsto (fun s ↦ f s * (s * Complex.Gamma (-s))) (𝓝[≠] 0) (𝓝 c) :=
  hf ▸ (hc.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_self_mul_Gamma_neg

/-- The residue of `dwMellinLogB (-1) p s` at `s = 0` equals the double-well bion action `1 / 3`. -/
theorem dwMellinLogB_neg_one_residue (p : ℂ) :
    Tendsto (fun s ↦ s * dwMellinLogB (-1) p s) (𝓝[≠] 0) (𝓝 (dwBionAction : ℂ)) := by
  rw [show (fun s ↦ s * dwMellinLogB (-1) p s) = fun s ↦ (-(2 : ℂ) ^ (3 * s - 2) *
      (Real.sqrt Real.pi : ℂ) * Complex.Gamma (1 - s) / Complex.Gamma (-2 * s + 5 / 2)) *
      (s * Complex.Gamma (-s)) by ext s; simp only [dwMellinLogB]; ring, dwBionAction_def]
  have h52 : Complex.Gamma (5 / 2 : ℂ) = (3 / 4 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (5 / 2 : ℂ) = 3 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      complex_gamma_one_half]; ring
  refine tendsto_mul_Gamma_neg ((((continuous_const_cpow' two_ne_zero).comp
      (by fun_prop)).neg.continuousAt.mul continuousAt_const).mul ?_ |>.div ?_ ?_) ?_
  · simpa [sub_eq_add_neg] using continuousAt_gamma_add_mul 1 (-1) fun m ↦ by linarith
  · simpa [add_comm, show ((5 / 2 : ℝ) : ℂ) = 5 / 2 by norm_num, show ((-2 : ℝ) : ℂ) = -2 by
      norm_num] using continuousAt_gamma_add_mul (5 / 2) (-2) fun m ↦
      by have := half_sub_ne_neg_nat 0 m; linarith
  · simpa [h52] using mul_ne_zero (by norm_num : (3 / 4 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.mpr (by positivity))
  · simp only [mul_zero, zero_sub, zero_add, h52, show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast]
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp; norm_num

/-- The residue of `twMellinLogB (-1) p s` at `s = 0` equals the triple-well bion action `1 / 4`. -/
theorem twMellinLogB_neg_one_residue (p : ℂ) :
    Tendsto (fun s ↦ s * twMellinLogB (-1) p s) (𝓝[≠] 0) (𝓝 (twBionAction : ℂ)) := by
  rw [show (fun s ↦ s * twMellinLogB (-1) p s) = fun s ↦ (-3 * (2 : ℂ) ^ (s - 1) *
      Complex.Gamma (1 - s) * Complex.Gamma (2 - s) / Complex.Gamma (4 - 3 * s)) *
      (s * Complex.Gamma (-s)) by ext s; simp only [twMellinLogB]; ring, twBionAction_def]
  have hG4 : Complex.Gamma (4 - 3 * (0 : ℂ)) = 6 := by
    rw [mul_zero, sub_zero, show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial]; norm_num
  refine tendsto_mul_Gamma_neg ((((((continuous_const_cpow' two_ne_zero).comp
      (by fun_prop)).const_mul _).continuousAt.mul ?_).mul ?_).div ?_
    (by rw [hG4]; norm_num)) ?_
  · simpa [sub_eq_add_neg] using continuousAt_gamma_add_mul 1 (-1) fun m ↦ by linarith
  · simpa [sub_eq_add_neg] using continuousAt_gamma_add_mul 2 (-1) fun m ↦ by linarith
  · simpa [sub_eq_add_neg] using continuousAt_gamma_add_mul 4 (-3) fun m ↦ by linarith
  · simp only [zero_sub, mul_zero, sub_zero, Complex.Gamma_one, show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1
      by norm_num, show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial,
      show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; push_cast; norm_num

private lemma Gamma_sub_range_prod (w : ℂ) : ∀ k : ℕ,
    (∀ j ∈ Finset.range k, w - ((j : ℂ) + 1) ≠ 0) →
    Complex.Gamma (w - k) * ∏ j ∈ Finset.range k, (w - ((j : ℂ) + 1)) = Complex.Gamma w
  | 0, _ => by simp | k + 1, h => by
    have ih := Gamma_sub_range_prod w k fun j hj ↦
      h j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self k)))
    have hrec := Complex.Gamma_add_one (w - ((k : ℂ) + 1))
      (h k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    rw [show w - ((k : ℂ) + 1) + 1 = w - k by ring] at hrec
    rw [Nat.cast_add, Nat.cast_one, Finset.prod_range_succ, ← ih, hrec]; ring
private lemma complex_log_two : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two]
private lemma hasDerivAt_gamma_one_sub :
    HasDerivAt (fun t : ℂ ↦ Complex.Gamma (1 - t)) (Real.eulerMascheroniConstant : ℂ) 0 :=
  (Complex.hasDerivAt_Gamma_one.comp_of_eq 0
    (by simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id' 0))
    (by ring)).congr_deriv (by ring)
private def dwCore (t : ℂ) : ℂ := (2 : ℂ) ^ (3 * t) * (Real.sqrt Real.pi : ℂ) *
  Complex.Gamma (1 - t) ^ 2 / Complex.Gamma (1 / 2 - 2 * t)
private lemma dwCore_zero : dwCore 0 = 1 := by
  simp only [dwCore, mul_zero, Complex.cpow_zero, one_mul, mul_one, sub_zero, Complex.Gamma_one,
    one_pow, complex_gamma_one_half]
  exact div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))
private lemma hasDerivAt_dwCore : HasDerivAt dwCore (-(Real.log 2 : ℂ)) 0 := by
  have h2 := ((hasDerivAt_id' (0 : ℂ)).const_mul 3).const_cpow (Or.inl two_ne_zero)
  have hsub : HasDerivAt (fun t : ℂ ↦ (1 / 2 : ℂ) - 2 * t) (-2) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (1 / 2 : ℂ)).fun_sub ((hasDerivAt_id' 0).const_mul 2)
  have hden0 : Complex.Gamma (1 / 2 - 2 * (0 : ℂ)) ≠ 0 := by
    rw [mul_zero, sub_zero, complex_gamma_one_half, Complex.ofReal_ne_zero]; positivity
  refine (((h2.mul_const (Real.sqrt Real.pi : ℂ)).fun_mul
      (hasDerivAt_gamma_one_sub.fun_pow 2)).fun_div
    (Complex.hasDerivAt_Gamma_one_half.comp_of_eq 0 hsub (by norm_num)) hden0).congr_deriv ?_
  simp only [Function.comp_apply, mul_zero, Complex.cpow_zero, one_mul, sub_zero, Complex.Gamma_one,
    one_pow, complex_gamma_one_half, complex_log_two]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp; ring
private def twCore (t : ℂ) : ℂ :=
  (2 : ℂ) ^ t * Complex.Gamma (1 - t) ^ 3 / Complex.Gamma (1 - 3 * t)
private lemma twCore_zero : twCore 0 = 1 := by simp [twCore]
private lemma hasDerivAt_twCore : HasDerivAt twCore (Real.log 2 : ℂ) 0 := by
  have hG3 : HasDerivAt (fun t : ℂ ↦ Complex.Gamma (1 - 3 * t))
      (3 * (Real.eulerMascheroniConstant : ℂ)) 0 := (Complex.hasDerivAt_Gamma_one.comp_of_eq 0
    (by simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub ((hasDerivAt_id' 0).const_mul 3))
    (by ring)).congr_deriv (by ring)
  refine (((hasDerivAt_id' (0 : ℂ)).const_cpow (Or.inl two_ne_zero)).fun_mul
    (hasDerivAt_gamma_one_sub.fun_pow 3)).fun_div hG3 (by simp) |>.congr_deriv ?_
  simp only [mul_zero, Complex.cpow_zero, one_mul, mul_one, sub_zero, Complex.Gamma_one, one_pow,
    complex_log_two]; ring
private def linProd (L : List (ℂ × ℂ)) (t : ℂ) : ℂ :=
  L.foldr (fun ab acc ↦ (ab.1 + ab.2 * t) * acc) 1
private def linProdJet (L : List (ℂ × ℂ)) : ℂ × ℂ :=
  L.foldr (fun ab acc ↦ (ab.1 * acc.1, ab.1 * acc.2 + ab.2 * acc.1)) (1, 0)
private lemma linProd_zero (L : List (ℂ × ℂ)) : linProd L 0 = (linProdJet L).1 := by
  induction L with | nil => rfl | cons ab L ih =>
    simp only [linProd, linProdJet, List.foldr_cons, mul_zero, add_zero] at ih ⊢; rw [ih]
private lemma linProd_append (A B : List (ℂ × ℂ)) (t : ℂ) :
    linProd (A ++ B) t = linProd A t * linProd B t := by
  induction A with | nil => simp [linProd] | cons ab A ih =>
    simp only [List.cons_append, linProd, List.foldr_cons] at ih ⊢; rw [ih, mul_assoc]
private lemma hasDerivAt_linProd (L : List (ℂ × ℂ)) :
    HasDerivAt (linProd L) (linProdJet L).2 0 := by
  induction L with | nil => exact hasDerivAt_const 0 1 | cons ab L ih =>
    have h1 : HasDerivAt (fun t : ℂ ↦ ab.1 + ab.2 * t) ab.2 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) ab.1).fun_add ((hasDerivAt_id' 0).const_mul ab.2)
    exact (h1.fun_mul ih).congr_deriv (by simp [linProd_zero, linProdJet]; ring)
private def natProdList (f : ℕ → ℂ × ℂ) : ℕ → List (ℂ × ℂ)
  | 0 => [] | k + 1 => f k :: natProdList f k
private lemma linProd_natProdList (f : ℕ → ℂ × ℂ) (k : ℕ) (t : ℂ) :
    linProd (natProdList f k) t = ∏ j ∈ Finset.range k, ((f j).1 + (f j).2 * t) := by
  induction k with | zero => rfl | succ k ih =>
    simp only [natProdList, linProd, List.foldr_cons, Finset.prod_range_succ] at ih ⊢
    rw [ih, mul_comm]
private def ratJetDeriv (dcore c P0 dP : ℂ) (num den : List (ℂ × ℂ)) : ℂ :=
  c * ((dcore * P0 + dP) * (linProdJet num).1 * (linProdJet den).1 + P0 *
    ((linProdJet num).2 * (linProdJet den).1 - (linProdJet num).1 * (linProdJet den).2)) /
    (linProdJet den).1 ^ 2
private lemma cpow_two_int_add (k : ℤ) (t : ℂ) :
    (2 : ℂ) ^ ((k : ℂ) + t) = (2 : ℂ) ^ k * (2 : ℂ) ^ t := by
  rw [Complex.cpow_add _ _ two_ne_zero, Complex.cpow_intCast]
private lemma cpow_eight_eq (z : ℂ) : (8 : ℂ) ^ z = (2 : ℂ) ^ (3 * z) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero two_ne_zero,
    show Complex.log 8 = 3 * Complex.log 2 by
      rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul,
        Complex.ofReal_log zero_le_two]; push_cast; rfl]; ring_nf
private lemma doublePole_of_sixth {M F : ℂ → ℂ} {m a b : ℂ} (hF : HasDerivAt F (-a) 0)
    (hF0 : F 0 = -b) (h : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 / 6 → t ^ 2 * M (m + t) = F t) :
    Tendsto (fun s ↦ (s - m) ^ 2 * M s) (𝓝[≠] m) (𝓝 (-b)) ∧
      HasDerivAt (Function.update (fun s ↦ (s - m) ^ 2 * M s) m (-b)) (-a) m := by
  have heq : ∀ᶠ s in 𝓝[≠] m, (s - m) ^ 2 * M s = F (s - m) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds m (by norm_num : (0 : ℝ) < 1 / 6)] with s hs hsm
    simpa only [add_sub_cancel] using h (s - m) (sub_ne_zero.mpr hsm)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
  refine ⟨((hF0 ▸ hF.continuousAt.tendsto.comp ((continuous_id.sub
    continuous_const).continuousAt.tendsto.trans (by simp))).mono_left
    nhdsWithin_le_nhds).congr' (heq.mono fun _ hh ↦ hh.symm), ?_⟩
  have hcomp : HasDerivAt (fun s ↦ F (s - m)) (-a) m := (hF.comp_of_eq m
    ((hasDerivAt_id' m).fun_sub (hasDerivAt_const m m)) (sub_self m).symm).congr_deriv (by ring)
  rw [eventually_nhdsWithin_iff] at heq; exact hcomp.congr_of_eventuallyEq <| heq.mono fun s hs ↦
    by by_cases hsm : s = m <;> simp [Function.update, hsm, hF0, hs]
private lemma ratPole_of_sixth {M core P : ℂ → ℂ} {dcore dP c m a b : ℂ}
    (hc0 : core 0 = 1) (hcore : HasDerivAt core dcore 0) (hP : HasDerivAt P dP 0)
    (num den : List (ℂ × ℂ)) (hden : (linProdJet den).1 ≠ 0)
    (ha : ratJetDeriv dcore c (P 0) dP num den = -a)
    (hb : c * P 0 * (linProdJet num).1 / (linProdJet den).1 = -b)
    (h : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 / 6 →
      t ^ 2 * M (m + t) = c * core t * P t * linProd num t / linProd den t) :
    Tendsto (fun s ↦ (s - m) ^ 2 * M s) (𝓝[≠] m) (𝓝 (-b)) ∧
      HasDerivAt (Function.update (fun s ↦ (s - m) ^ 2 * M s) m (-b)) (-a) m :=
  doublePole_of_sixth (ha ▸ ((((hcore.const_mul c).fun_mul hP).fun_mul (hasDerivAt_linProd
    num)).fun_div (hasDerivAt_linProd den) (by simpa [linProd_zero] using hden)).congr_deriv
    (by simp only [hc0, linProd_zero, ratJetDeriv]; ring))
    (by simpa [hc0, linProd_zero] using hb) h
private lemma simplePole_of_sixth {M Q : ℂ → ℂ} {m a : ℂ} (hQ : ContinuousAt Q 0) (hQ0 : Q 0 = -a)
    (h : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 / 6 → t * M (m + t) = Q t) :
    Tendsto (fun s ↦ (s - m) ^ 2 * M s) (𝓝[≠] m) (𝓝 0) ∧
      HasDerivAt (Function.update (fun s ↦ (s - m) ^ 2 * M s) m 0) (-a) m := by
  have hF : HasDerivAt (fun t : ℂ ↦ t * Q t) (-a) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hs : ∀ᶠ t in 𝓝[≠] (0 : ℂ), slope (fun t ↦ t * Q t) 0 t = Q t := by
      rw [eventually_nhdsWithin_iff]; exact Eventually.of_forall fun t ht ↦ by
        simp only [slope_def_field, sub_zero, zero_mul, mul_div_cancel_left₀ _ ht]
    exact (hQ0 ▸ hQ.tendsto.mono_left nhdsWithin_le_nhds).congr' (hs.mono fun _ hh ↦ hh.symm)
  simpa using doublePole_of_sixth (b := 0) hF (by simp) fun t ht0 ht ↦ by
    rw [pow_two, mul_assoc, h t ht0 ht]
private lemma neg_one_pow_mul_two (m : ℕ) : (-1 : ℂ) ^ (m * 2) = 1 := by
  rw [mul_comm, pow_mul]; norm_num
private lemma norm_lt_sixth_re_bounds {t : ℂ} (ht : ‖t‖ < 1 / 6) :
    (∀ k : ℕ, 1 ≤ k → (k : ℂ) + t ≠ 0 ∧ (k : ℂ) + 3 * t ≠ 0) ∧
    (∀ j : ℕ, (j : ℂ) + 1 / 2 + 2 * t ≠ 0 ∧ (j : ℂ) + 1 / 2 - 2 * t ≠ 0) ∧
    Complex.Gamma (1 / 2 - 2 * t) ≠ 0 ∧ Complex.Gamma (1 - 3 * t) ≠ 0 := by
  have hre := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm t) ht)
  refine ⟨fun k hk ↦ ?_, fun j ↦ ?_, Complex.Gamma_ne_zero_of_re_pos (by simp; linarith),
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)⟩
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨?_, ?_⟩ <;> intro h <;> have h0 := congrArg Complex.re h <;> simp at h0 <;> linarith
  · have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨?_, ?_⟩ <;> intro h <;> have h0 := congrArg Complex.re h <;> simp at h0 <;> linarith
private lemma gamma_sub_linProd {w t : ℂ} (k : ℕ) (f : ℕ → ℂ × ℂ)
    (hf : ∀ j ∈ Finset.range k, w - ((j : ℂ) + 1) = -((f j).1 + (f j).2 * t))
    (hne : ∀ j ∈ Finset.range k, (f j).1 + (f j).2 * t ≠ 0) :
    Complex.Gamma (w - k) = (-1 : ℂ) ^ k * Complex.Gamma w / linProd (natProdList f k) t ∧
      linProd (natProdList f k) t ≠ 0 := by
  have hp : linProd (natProdList f k) t ≠ 0 :=
    (linProd_natProdList f k t).symm ▸ Finset.prod_ne_zero_iff.mpr hne
  have hG := Gamma_sub_range_prod w k fun j hj ↦ (hf j hj).symm ▸ neg_ne_zero.mpr (hne j hj)
  have hP : ∏ j ∈ Finset.range k, (w - ((j : ℂ) + 1)) =
      (-1 : ℂ) ^ k * linProd (natProdList f k) t := by
    rw [linProd_natProdList, show (-1 : ℂ) ^ k = ∏ _j ∈ Finset.range k, (-1 : ℂ) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [hf j hj]; ring
  rw [hP] at hG; refine ⟨?_, hp⟩; rw [eq_div_iff hp, ← hG, ← mul_assoc ((-1 : ℂ) ^ k),
    mul_comm ((-1 : ℂ) ^ k) (Complex.Gamma _), mul_assoc (Complex.Gamma _),
    ← mul_assoc ((-1 : ℂ) ^ k), ← mul_pow]; norm_num
private lemma gamma_neg_zero_eq {t : ℂ} (ht0 : t ≠ 0) :
    Complex.Gamma (-t) = -Complex.Gamma (1 - t) / t := by
  have h := Complex.Gamma_add_one (-t) (neg_ne_zero.mpr ht0)
  rw [show -t + 1 = 1 - t by ring] at h; rw [eq_div_iff ht0]; linear_combination h
private lemma gamma_neg_nat_eq (k : ℕ) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1 / 6) :
    Complex.Gamma (-(k : ℂ) - t) = (-1 : ℂ) ^ (k + 1) * Complex.Gamma (1 - t) /
        (t * linProd (natProdList (fun j ↦ ((j + 1 : ℂ), 1)) k) t) ∧
      linProd (natProdList (fun j ↦ ((j + 1 : ℂ), 1)) k) t ≠ 0 := by
  obtain ⟨hg, hne⟩ := gamma_sub_linProd (w := -t) (t := t) k (fun j ↦ ((j + 1 : ℂ), 1))
    (fun j _ ↦ by push_cast; ring) fun j _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using ((norm_lt_sixth_re_bounds ht).1 (j + 1) (by omega)).1
  rw [show -t - (k : ℂ) = -(k : ℂ) - t by ring, gamma_neg_zero_eq ht0] at hg
  refine ⟨?_, hne⟩; rw [hg, pow_succ']; ring
private lemma gamma_half_sub_eq (k : ℕ) {t : ℂ} (ht : ‖t‖ < 1 / 6) :
    Complex.Gamma (-(k : ℂ) + 1 / 2 - 2 * t) = (-1 : ℂ) ^ k * Complex.Gamma (1 / 2 - 2 * t) /
        linProd (natProdList (fun j ↦ ((j : ℂ) + 1 / 2, 2)) k) t ∧
      linProd (natProdList (fun j ↦ ((j : ℂ) + 1 / 2, 2)) k) t ≠ 0 := by
  simpa only [show (1 / 2 : ℂ) - 2 * t - (k : ℂ) = -(k : ℂ) + 1 / 2 - 2 * t by ring] using
    gamma_sub_linProd (w := 1 / 2 - 2 * t) (t := t) k (fun j ↦ ((j : ℂ) + 1 / 2, 2))
      (fun j _ ↦ by ring) fun j _ ↦ (norm_lt_sixth_re_bounds ht).2.1 j |>.1
private lemma gamma_neg_one_sub {w : ℂ} (hw : w ≠ 0) (hw1 : 1 + w ≠ 0) :
    Complex.Gamma (-w - 1) = Complex.Gamma (1 - w) / (w * (1 + w)) := by
  have hA := Complex.Gamma_add_one (-w) (neg_ne_zero.mpr hw)
  have hB := Complex.Gamma_add_one (-w - 1) (by rwa [show -w - 1 = -(1 + w) by ring, neg_ne_zero])
  rw [show -w + 1 = 1 - w by ring] at hA; rw [show -w - 1 + 1 = -w by ring] at hB
  rw [hB] at hA; rw [eq_div_iff (mul_ne_zero hw hw1)]; linear_combination -hA
private def dwNegOneNum (m : ℕ) := natProdList (fun j ↦ ((j : ℂ) + 1 / 2, 2)) (2 * m - 2)
private def dwNegOneDen (m : ℕ) :=
  natProdList (fun j ↦ ((j + 1 : ℂ), 1)) (m - 1) ++ natProdList (fun j ↦ ((j + 1 : ℂ), 1)) m
private def dwOneNum (m : ℕ) := natProdList (fun j ↦ ((j : ℂ) + 1 / 2, 2)) (2 * m + 1)
private def dwOneDen (m : ℕ) :=
  natProdList (fun j ↦ ((j + 1 : ℂ), 1)) (m + 1) ++ natProdList (fun j ↦ ((j + 1 : ℂ), 1)) m

private lemma dwMellinLogB_neg_one_pole_aux (m : ℕ) (hm : 1 ≤ m) (p a b : ℂ)
    (hden : (linProdJet (dwNegOneDen m)).1 ≠ 0)
    (ha : ratJetDeriv (-(Real.log 2 : ℂ)) ((2 : ℂ) ^ (3 * (m : ℤ) - 2)) 1 0
      (dwNegOneNum m) (dwNegOneDen m) = -a)
    (hb : (2 : ℂ) ^ (3 * (m : ℤ) - 2) * (linProdJet (dwNegOneNum m)).1 /
      (linProdJet (dwNegOneDen m)).1 = -b) :
    Tendsto (fun s ↦ (s - m) ^ 2 * dwMellinLogB (-1) p s) (𝓝[≠] (m : ℂ)) (𝓝 (-b)) ∧
      HasDerivAt (Function.update (fun s ↦ (s - m) ^ 2 * dwMellinLogB (-1) p s) m (-b))
        (-a) m := by
  refine ratPole_of_sixth dwCore_zero hasDerivAt_dwCore (hasDerivAt_const 0 1) _ _ hden ha
    (by simpa using hb) fun t ht0 ht ↦ ?_
  obtain ⟨hg1, hp1⟩ := gamma_neg_nat_eq (m - 1) ht0 ht
  obtain ⟨hg2, hp2⟩ := gamma_neg_nat_eq m ht0 ht
  obtain ⟨hg3, hp3⟩ := gamma_half_sub_eq (2 * m - 2) ht
  rw [show -((m - 1 : ℕ) : ℂ) - t = 1 - ((m : ℂ) + t) by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring, Nat.sub_add_cancel hm] at hg1
  rw [show -(m : ℂ) - t = -((m : ℂ) + t) by ring, pow_succ] at hg2
  rw [show -((2 * m - 2 : ℕ) : ℂ) + 1 / 2 - 2 * t = -2 * ((m : ℂ) + t) + 5 / 2 by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring, show (-1 : ℂ) ^ (2 * m - 2) = 1 by
    rw [show 2 * m - 2 = (m - 1) * 2 by omega]; exact neg_one_pow_mul_two _, one_mul] at hg3
  have h2p : (2 : ℂ) ^ (3 * ((m : ℂ) + t) - 2) = (2 : ℂ) ^ (3 * (m : ℤ) - 2) * (2 : ℂ) ^ (3 * t) :=
    by rw [show 3 * ((m : ℂ) + t) - 2 = ((3 * (m : ℤ) - 2 : ℤ) : ℂ) + 3 * t by push_cast; ring,
      cpow_two_int_add]
  simp only [dwMellinLogB, dwCore, dwNegOneNum, dwNegOneDen, linProd_append, h2p, hg1, hg2, hg3]
  field_simp [ht0, hp1, hp2, (norm_lt_sixth_re_bounds ht).2.2.1, hp3]
  rw [← pow_mul, neg_one_pow_mul_two]; ring

private lemma dwMellinLogB_one_pole_aux (m : ℕ) (p a b : ℂ)
    (hden : (linProdJet (dwOneDen m)).1 ≠ 0)
    (ha : ratJetDeriv (-(Real.log 2 : ℂ)) ((2 : ℂ) ^ (3 * (m : ℤ)))
      (-p ^ 2 + 2 * (m : ℂ) / 3 + 1) (2 / 3) (dwOneNum m) (dwOneDen m) = -a)
    (hb : (2 : ℂ) ^ (3 * (m : ℤ)) * (-p ^ 2 + 2 * (m : ℂ) / 3 + 1) *
      (linProdJet (dwOneNum m)).1 / (linProdJet (dwOneDen m)).1 = -b) :
    Tendsto (fun s ↦ (s - m) ^ 2 * dwMellinLogB 1 p s) (𝓝[≠] (m : ℂ)) (𝓝 (-b)) ∧
      HasDerivAt (Function.update (fun s ↦ (s - m) ^ 2 * dwMellinLogB 1 p s) m (-b))
        (-a) m := by
  have hP : HasDerivAt (fun t : ℂ ↦ -p ^ 2 + 2 * ((m : ℂ) + t) / 3 + 1) (2 / 3) 0 :=
    ((((hasDerivAt_id' (0 : ℂ)).const_add (m : ℂ)).const_mul 2).div_const 3
      |>.const_add (-p ^ 2) |>.add_const 1).congr_deriv (by norm_num)
  refine ratPole_of_sixth dwCore_zero hasDerivAt_dwCore hP _ _ hden
    (by simpa [add_zero] using ha) (by simpa [add_zero] using hb) fun t ht0 ht ↦ ?_
  obtain ⟨hg1, hp1⟩ := gamma_neg_nat_eq (m + 1) ht0 ht
  obtain ⟨hg2, hp2⟩ := gamma_neg_nat_eq m ht0 ht
  obtain ⟨hg3, hp3⟩ := gamma_half_sub_eq (2 * m + 1) ht
  rw [show -((m + 1 : ℕ) : ℂ) - t = -((m : ℂ) + t) - 1 by push_cast; ring,
    pow_succ _ (m + 1), pow_succ _ m] at hg1
  rw [show -(m : ℂ) - t = -((m : ℂ) + t) by ring, pow_succ] at hg2
  rw [show -((2 * m + 1 : ℕ) : ℂ) + 1 / 2 - 2 * t = -2 * ((m : ℂ) + t) - 1 / 2 by push_cast; ring,
    show (-1 : ℂ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, neg_one_mul] at hg3
  have h8p : (8 : ℂ) ^ ((m : ℂ) + t) = (2 : ℂ) ^ (3 * (m : ℤ)) * (2 : ℂ) ^ (3 * t) := by
    rw [cpow_eight_eq, show 3 * ((m : ℂ) + t) = ((3 * (m : ℤ) : ℤ) : ℂ) + 3 * t by push_cast; ring,
      cpow_two_int_add]
  simp only [dwMellinLogB, dwCore, dwOneNum, dwOneDen, linProd_append, h8p, hg1, hg2, hg3]
  field_simp [ht0, hp1, hp2, (norm_lt_sixth_re_bounds ht).2.2.1, hp3]
  rw [← pow_mul, neg_one_pow_mul_two]; ring

/-- Analytic extraction of `(β_{0,1}, α_{0,1}) = (-2, 2 + 2 log 2)` from `dwMellinLogB (-1)`. -/
theorem dwMellinLogB_neg_one_pole_one (p : ℂ) :
    Tendsto (fun s ↦ (s - 1) ^ 2 * dwMellinLogB (-1) p s) (𝓝[≠] 1) (𝓝 (-(-2 : ℂ))) ∧
      HasDerivAt (Function.update (fun s ↦ (s - 1) ^ 2 * dwMellinLogB (-1) p s) 1 (-(-2 : ℂ)))
        (-(2 + 2 * (Real.log 2 : ℂ))) 1 := by
  simpa only [Nat.cast_one] using dwMellinLogB_neg_one_pole_aux 1 le_rfl p
    (2 + 2 * (Real.log 2 : ℂ)) (-2) (by norm_num [dwNegOneDen, linProdJet, natProdList])
    (by simp [ratJetDeriv, dwNegOneNum, dwNegOneDen, linProdJet, natProdList]; ring)
    (by simp [dwNegOneNum, dwNegOneDen, linProdJet, natProdList])

/-- Analytic extraction of `(β_{0,2}, α_{0,2}) = (-6, -17 + 6 log 2)` from `dwMellinLogB (-1)`. -/
theorem dwMellinLogB_neg_one_pole_two (p : ℂ) :
    Tendsto (fun s ↦ (s - 2) ^ 2 * dwMellinLogB (-1) p s) (𝓝[≠] 2) (𝓝 (-(-6 : ℂ))) ∧
      HasDerivAt (Function.update (fun s ↦ (s - 2) ^ 2 * dwMellinLogB (-1) p s) 2 (-(-6 : ℂ)))
        (-(-17 + 6 * (Real.log 2 : ℂ))) 2 := by
  simpa only [Nat.cast_ofNat] using dwMellinLogB_neg_one_pole_aux 2 (by norm_num) p
    (-17 + 6 * (Real.log 2 : ℂ)) (-6) (by norm_num [dwNegOneDen, linProdJet, natProdList])
    (by simp [ratJetDeriv, dwNegOneNum, dwNegOneDen, linProdJet, natProdList]; norm_num; ring)
    (by simp [dwNegOneNum, dwNegOneDen, linProdJet, natProdList]; norm_num)

/-- Analytic extraction of `(β_{0,3}, α_{0,3}) = (-70, -236 + 70 log 2)` from
`dwMellinLogB (-1)`. -/
theorem dwMellinLogB_neg_one_pole_three (p : ℂ) :
    Tendsto (fun s ↦ (s - 3) ^ 2 * dwMellinLogB (-1) p s) (𝓝[≠] 3) (𝓝 (-(-70 : ℂ))) ∧
      HasDerivAt (Function.update (fun s ↦ (s - 3) ^ 2 * dwMellinLogB (-1) p s) 3 (-(-70 : ℂ)))
        (-(-236 + 70 * (Real.log 2 : ℂ))) 3 := by
  simpa only [Nat.cast_ofNat] using dwMellinLogB_neg_one_pole_aux 3 (by norm_num) p
    (-236 + 70 * (Real.log 2 : ℂ)) (-70) (by norm_num [dwNegOneDen, linProdJet, natProdList])
    (by simp [ratJetDeriv, dwNegOneNum, dwNegOneDen, linProdJet, natProdList]; norm_num; ring)
    (by simp [dwNegOneNum, dwNegOneDen, linProdJet, natProdList]; norm_num)

/-- Analytic extraction of `(β_{2,-1}, α_{2,-1}) = (0, 1/12 - p^2/4)` from
`dwMellinLogB 1` at `-1`. -/
theorem dwMellinLogB_one_pole_neg_one (p : ℂ) :
    Tendsto (fun s ↦ (s + 1) ^ 2 * dwMellinLogB 1 p s) (𝓝[≠] (-1)) (𝓝 0) ∧
      HasDerivAt (Function.update (fun s ↦ (s + 1) ^ 2 * dwMellinLogB 1 p s) (-1) 0)
        (-(1 / 12 - p ^ 2 / 4)) (-1) := by
  let Q : ℂ → ℂ := fun t ↦
    -(2 : ℂ) ^ (-3 : ℤ) * dwCore t * (-p ^ 2 + 2 * (-1 + t) / 3 + 1) / (1 / 2 - 2 * t)
  simpa only [sub_neg_eq_add] using simplePole_of_sixth (M := dwMellinLogB 1 p) (Q := Q)
    (m := -1) (a := 1 / 12 - p ^ 2 / 4) (((continuousAt_const.mul
      hasDerivAt_dwCore.continuousAt).mul (by fun_prop)).div (by fun_prop) (by norm_num))
    (by simp only [Q, dwCore_zero, mul_one, add_zero, mul_zero, sub_zero]; norm_num; ring)
    fun t ht0 ht ↦ by
      have hh : (1 / 2 : ℂ) - 2 * t ≠ 0 := by simpa using (norm_lt_sixth_re_bounds ht).2.1 0 |>.2
      simp only [Q, dwMellinLogB, dwCore]
      rw [cpow_eight_eq, show 3 * (-1 + t) = ((-3 : ℤ) : ℂ) + 3 * t by push_cast; ring,
        cpow_two_int_add, show -(-1 + t) - 1 = -t by ring, gamma_neg_zero_eq ht0, show -(-1 + t) =
        1 - t by ring, show -2 * (-1 + t) - 1 / 2 = (1 / 2 - 2 * t) + 1 by ring,
        Complex.Gamma_add_one _ hh]
      field_simp [ht0, hh, (norm_lt_sixth_re_bounds ht).2.2.1]

/-- Analytic extraction of `(β_{2,0}, α_{2,0})` from `dwMellinLogB 1` at `s = 0`. -/
theorem dwMellinLogB_one_pole_zero (p : ℂ) :
    Tendsto (fun s ↦ (s - 0) ^ 2 * dwMellinLogB 1 p s) (𝓝[≠] 0) (𝓝 (-(p ^ 2 / 2 - 1 / 2))) ∧
      HasDerivAt
        (Function.update (fun s ↦ (s - 0) ^ 2 * dwMellinLogB 1 p s) 0 (-(p ^ 2 / 2 - 1 / 2)))
        (-(3 * p ^ 2 / 2 - p ^ 2 / 2 * (Real.log 2 : ℂ) - 11 / 6 + 1 / 2 * (Real.log 2 : ℂ)))
        0 := by
  simpa only [Nat.cast_zero, sub_zero] using dwMellinLogB_one_pole_aux 0 p
    (3 * p ^ 2 / 2 - p ^ 2 / 2 * (Real.log 2 : ℂ) - 11 / 6 + 1 / 2 * (Real.log 2 : ℂ))
    (p ^ 2 / 2 - 1 / 2) (by norm_num [dwOneDen, linProdJet, natProdList])
    (by simp [ratJetDeriv, dwOneNum, dwOneDen, linProdJet, natProdList]; ring)
    (by simp [dwOneNum, dwOneDen, linProdJet, natProdList]; ring)

/-- Analytic extraction of `(β_{2,1}, α_{2,1})` from `dwMellinLogB 1` at `s = 1`. -/
theorem dwMellinLogB_one_pole_one (p : ℂ) :
    Tendsto (fun s ↦ (s - 1) ^ 2 * dwMellinLogB 1 p s) (𝓝[≠] 1)
        (𝓝 (-(15 * p ^ 2 / 2 - 25 / 2))) ∧
      HasDerivAt
        (Function.update (fun s ↦ (s - 1) ^ 2 * dwMellinLogB 1 p s) 1 (-(15 * p ^ 2 / 2 - 25 / 2)))
        (-(109 * p ^ 2 / 4 - 15 * p ^ 2 / 2 * (Real.log 2 : ℂ) - 605 / 12 +
          25 / 2 * (Real.log 2 : ℂ))) 1 := by
  simpa only [Nat.cast_one] using dwMellinLogB_one_pole_aux 1 p
    (109 * p ^ 2 / 4 - 15 * p ^ 2 / 2 * (Real.log 2 : ℂ) - 605 / 12 +
      25 / 2 * (Real.log 2 : ℂ)) (15 * p ^ 2 / 2 - 25 / 2)
    (by norm_num [dwOneDen, linProdJet, natProdList])
    (by simp [ratJetDeriv, dwOneNum, dwOneDen, linProdJet, natProdList]; norm_num; ring)
    (by simp [dwOneNum, dwOneDen, linProdJet, natProdList]; norm_num; ring)

/-- Analytic extraction of `(β, α) = (-3, 3 - 3 log 2)` from triple-well `twMellinLogB (-1)`
at `s = 1`. -/
theorem twMellinLogB_neg_one_pole_one (p : ℂ) :
    Tendsto (fun s ↦ (s - 1) ^ 2 * twMellinLogB (-1) p s) (𝓝[≠] 1) (𝓝 (-(-3 : ℂ))) ∧
      HasDerivAt (Function.update (fun s ↦ (s - 1) ^ 2 * twMellinLogB (-1) p s) 1 (-(-3 : ℂ)))
        (-(3 - 3 * (Real.log 2 : ℂ))) 1 := by
  refine ratPole_of_sixth (c := 3) twCore_zero hasDerivAt_twCore (hasDerivAt_const 0 1) [] [(1, 1)]
    (by norm_num [linProdJet]) (by simp [ratJetDeriv, linProdJet]; ring)
    (by simp [linProdJet]) fun t ht0 ht ↦ ?_
  obtain ⟨hg2, hp2⟩ := gamma_neg_nat_eq 1 ht0 ht
  simp only [natProdList, linProd, List.foldr_nil, List.foldr_cons, mul_one] at hg2 hp2
  rw [show -(1 : ℕ) - t = -((1 : ℂ) + t) by ring] at hg2
  simp only [twMellinLogB, twCore, linProd, List.foldr_cons, List.foldr_nil, mul_one,
    show (1 : ℂ) + t - 1 = t by ring, show 1 - ((1 : ℂ) + t) = -t by ring,
    show 2 - ((1 : ℂ) + t) = 1 - t by ring, show 4 - 3 * ((1 : ℂ) + t) = 1 - 3 * t by ring, hg2]
  rw [gamma_neg_zero_eq ht0]; field_simp [ht0, hp2, (norm_lt_sixth_re_bounds ht).2.2.2]; ring

/-- Analytic extraction of `(β_{2,-1}, α_{2,-1}) = (0, 1/16 - 3 p^2/16)` from
triple-well `twMellinLogB 1` at `s = -1`. -/
theorem twMellinLogB_one_pole_neg_one (p : ℂ) :
    Tendsto (fun s ↦ (s + 1) ^ 2 * twMellinLogB 1 p s) (𝓝[≠] (-1)) (𝓝 0) ∧
      HasDerivAt (Function.update (fun s ↦ (s + 1) ^ 2 * twMellinLogB 1 p s) (-1) 0)
        (-(1 / 16 - 3 * p ^ 2 / 16)) (-1) := by
  let Q : ℂ → ℂ := fun t ↦
    -(2 : ℂ) ^ (-4 : ℤ) * twCore t * (-3 * p ^ 2 + 2 * (-1 + t) + 3) / (1 - 3 * t)
  simpa only [sub_neg_eq_add] using simplePole_of_sixth (M := twMellinLogB 1 p) (Q := Q)
    (m := -1) (a := 1 / 16 - 3 * p ^ 2 / 16) (((continuousAt_const.mul
      hasDerivAt_twCore.continuousAt).mul (by fun_prop)).div (by fun_prop) (by norm_num))
    (by simp only [Q, twCore_zero, mul_one, add_zero, mul_zero, sub_zero]; norm_num; ring)
    fun t ht0 ht ↦ by
      have h13t : (1 : ℂ) - 3 * t ≠ 0 := by
        have := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm t) ht)).2
        intro h; have h0 := congrArg Complex.re h; simp at h0; linarith
      simp only [Q, twMellinLogB, twCore]
      rw [show -1 + t - 3 = ((-4 : ℤ) : ℂ) + t by push_cast; ring, cpow_two_int_add,
        show -(-1 + t) - 1 = -t by ring, gamma_neg_zero_eq ht0, show -(-1 + t) = 1 - t by ring,
        show -3 * (-1 + t) - 1 = (1 - 3 * t) + 1 by ring, Complex.Gamma_add_one _ h13t]
      field_simp [ht0, h13t, (norm_lt_sixth_re_bounds ht).2.2.2]

/-- Analytic extraction of `(β, α)` from triple-well `twMellinLogB 1` at `s = 0`. -/
theorem twMellinLogB_one_pole_zero (p : ℂ) :
    Tendsto (fun s ↦ s ^ 2 * twMellinLogB 1 p s) (𝓝[≠] 0) (𝓝 (-(9 * p ^ 2 / 8 - 9 / 8))) ∧
      HasDerivAt
        (Function.update (fun s ↦ s ^ 2 * twMellinLogB 1 p s) 0 (-(9 * p ^ 2 / 8 - 9 / 8)))
        (-(9 * p ^ 2 / 4 - 3 + (9 * p ^ 2 / 8 - 9 / 8) * (Real.log 2 : ℂ))) 0 := by
  have hP : HasDerivAt (fun t : ℂ ↦ -3 * p ^ 2 + 2 * t + 3) 2 0 :=
    ((((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (-3 * p ^ 2)).add_const 3).congr_deriv
      (by norm_num)
  simpa only [sub_zero] using ratPole_of_sixth (M := twMellinLogB 1 p) (m := 0) (c := 3 / 8)
    (a := 9 * p ^ 2 / 4 - 3 + (9 * p ^ 2 / 8 - 9 / 8) * (Real.log 2 : ℂ))
    (b := 9 * p ^ 2 / 8 - 9 / 8) twCore_zero hasDerivAt_twCore hP [(1, 3)] [(1, 1)]
    (by norm_num [linProdJet]) (by simp [ratJetDeriv, linProdJet]; ring)
    (by simp [linProdJet]; ring) fun t ht0 ht ↦ by
      have h1t : (1 : ℂ) + t ≠ 0 := by simpa using (norm_lt_sixth_re_bounds ht).1 1 le_rfl |>.1
      have h3s : (1 : ℂ) + 3 * t ≠ 0 := by simpa using (norm_lt_sixth_re_bounds ht).1 1 le_rfl |>.2
      simp only [zero_add, twMellinLogB, twCore, linProd, List.foldr_cons, List.foldr_nil, mul_one]
      rw [show t - 3 = ((-3 : ℤ) : ℂ) + t by push_cast; ring, cpow_two_int_add,
        gamma_neg_zero_eq ht0, gamma_neg_one_sub ht0 h1t, show (-3 : ℂ) * t - 1 = -(3 * t) - 1 by
        ring, gamma_neg_one_sub (mul_ne_zero (by norm_num) ht0) h3s]
      field_simp [ht0, h1t, h3s, (norm_lt_sixth_re_bounds ht).2.2.2]; norm_num; ring


/-! ### 3. Bernoulli Reflection and Shifted Stirling–Appell Asymptotics (App. A.3) -/

/-- Odd-index Bernoulli reflection cancellation at `(1 ± p) / 2` over `ℚ`. -/
theorem bernoulli_eval_half_add_sub_eq_zero {k : ℕ} (hk : Even k) (p : ℚ) :
    (Polynomial.bernoulli (k + 1)).eval ((1 + p) / 2) +
      (Polynomial.bernoulli (k + 1)).eval ((1 - p) / 2) = 0 := by
  rw [show (1 - p) / 2 = 1 - (1 + p) / 2 by ring, Polynomial.bernoulli_eval_one_sub,
    (hk.add_one).neg_one_pow]; ring

/-- Odd-index Bernoulli reflection cancellation at `(1 ± p) / 2` over `ℝ`. -/
theorem bernoulliFun_half_add_sub_eq_zero {k : ℕ} (hk : Even k) (p : ℝ) :
    bernoulliFun (k + 1) ((1 + p) / 2) + bernoulliFun (k + 1) ((1 - p) / 2) = 0 := by
  rw [show (1 - p) / 2 = 1 - (1 + p) / 2 by ring, bernoulliFun_eval_one_sub,
    (hk.add_one).neg_one_pow]; ring

private lemma bernoulli_eval_low :
    Polynomial.bernoulli 2 = Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6 : ℚ) ∧
    Polynomial.bernoulli 3 = Polynomial.X ^ 3 - Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ∧
    Polynomial.bernoulli 4 = Polynomial.X ^ 4 - Polynomial.C (2 : ℚ) * Polynomial.X ^ 3 +
      Polynomial.X ^ 2 - Polynomial.C (1 / 30 : ℚ) ∧
    Polynomial.bernoulli 5 = Polynomial.X ^ 5 - Polynomial.C (5 / 2 : ℚ) * Polynomial.X ^ 4 +
      Polynomial.C (5 / 3 : ℚ) * Polynomial.X ^ 3 - Polynomial.C (1 / 6 : ℚ) * Polynomial.X := by
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by rw [_root_.bernoulli]; norm_num
  have hb5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hch : Nat.choose 4 2 = 6 ∧ Nat.choose 5 3 = 10 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Polynomial.bernoulli_def, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, ← Polynomial.C_mul_X_pow_eq_monomial, hch.1, hch.2] <;>
    norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5,
      ← Polynomial.C_mul, Polynomial.C_1] <;> ring

private lemma eval_bernoulli_add_one {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (x : ℚ) :
    (Polynomial.bernoulli (k + 1)).eval x = match k with
      | 1 => x ^ 2 - x + 1 / 6 | 2 => x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x
      | 3 => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30
      | _ => x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x := by
  obtain ⟨hb2, hb3, hb4, hb5⟩ := bernoulli_eval_low
  interval_cases k; exacts [by simp [hb2], by simp [hb3], by simp [hb4], by simp [hb5]]

/-- Explicit `k = 1` Bernoulli pair evaluation `B_2((1+p)/2) + B_2((1-p)/2) = p^2/2 - 1/6`. -/
theorem bernoulliFun_two_half_add_sub (p : ℝ) :
    bernoulliFun 2 ((1 + p) / 2) + bernoulliFun 2 ((1 - p) / 2) = p ^ 2 / 2 - 1 / 6 := by
  simp only [bernoulliFun_two]; ring

/-- Explicit `k = 3` Bernoulli pair evaluation `B_4((1+p)/2) + B_4((1-p)/2)`. -/
theorem bernoulliFun_four_half_add_sub (p : ℝ) :
    bernoulliFun 4 ((1 + p) / 2) + bernoulliFun 4 ((1 - p) / 2) =
      p ^ 4 / 8 - p ^ 2 / 4 + 7 / 120 := by
  simp [bernoulliFun, bernoulli_eval_low.2.2.1]; ring

private lemma compact_half_shifts {H : Set ℝ} (hH : IsCompact H) :
    IsCompact ((fun p : ℝ ↦ (1 + p) / 2) '' H ∪ (fun p : ℝ ↦ (1 - p) / 2) '' H) :=
  (hH.image (by fun_prop)).union (hH.image (by fun_prop))

/-- Uniform shifted Stirling–Appell expansion for the double-well Gamma pair on any compact
deformation set `H ⊆ ℝ`. -/
theorem dwGammaPair_stirlingAppell_le (M : ℕ) {H : Set ℝ} (hH : IsCompact H) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ p ∈ H,
        0 < x + (1 + p) / 2 ∧ 0 < x + (1 - p) / 2 ∧
          |Real.log (Real.Gamma (x + (1 + p) / 2)) + Real.log (Real.Gamma (x + (1 - p) / 2)) -
              (2 * x * Real.log x - 2 * x + Real.log (2 * Real.pi) +
                ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
                  (bernoulliFun (k + 1) ((1 + p) / 2) + bernoulliFun (k + 1) ((1 - p) / 2)) /
                  ((k : ℝ) * (k + 1) * x ^ k))| ≤ C / x ^ (M + 1) := by
  obtain ⟨x₀, C₀, hx₀, hC₀, hbd⟩ :=
    Real.exists_abs_log_Gamma_add_sub_stirlingAppellApprox_le M (compact_half_shifts hH)
  refine ⟨x₀, 2 * C₀, hx₀, by positivity, fun x hx p hp ↦ ?_⟩
  obtain ⟨hp1, herr1⟩ := hbd x hx ((1 + p) / 2) (Or.inl ⟨p, hp, rfl⟩)
  obtain ⟨hp2, herr2⟩ := hbd x hx ((1 - p) / 2) (Or.inr ⟨p, hp, rfl⟩)
  have hsum : 2 * x * Real.log x - 2 * x + Real.log (2 * Real.pi) +
      ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * (bernoulliFun (k + 1) ((1 + p) / 2) +
        bernoulliFun (k + 1) ((1 - p) / 2)) / ((k : ℝ) * (k + 1) * x ^ k) =
      Real.stirlingAppellApprox M x ((1 + p) / 2) +
        Real.stirlingAppellApprox M x ((1 - p) / 2) := by
    simp only [Real.stirlingAppellApprox_def]; rw [add_add_add_comm, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
  refine ⟨hp1, hp2, ?_⟩; rw [hsum, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add herr1 herr2).trans_eq (by ring))

/-- Uniform shifted Stirling–Appell expansion for the triple-well Gamma pair on any compact
deformation set `H ⊆ ℝ`. -/
theorem twGammaPair_stirlingAppell_le (M : ℕ) {H : Set ℝ} (hH : IsCompact H) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ p ∈ H,
        0 < x + (1 - p) / 2 ∧ 0 < 2 * x + (1 + p) / 2 ∧
          |Real.log (Real.Gamma (x + (1 - p) / 2)) + Real.log (Real.Gamma (2 * x + (1 + p) / 2)) -
              (3 * x * Real.log x + (2 * x + p / 2) * Real.log 2 - 3 * x + Real.log (2 * Real.pi) +
                ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * (bernoulliFun (k + 1) ((1 - p) / 2) +
                    bernoulliFun (k + 1) ((1 + p) / 2) / (2 : ℝ) ^ k) /
                  ((k : ℝ) * (k + 1) * x ^ k))| ≤ C / x ^ (M + 1) := by
  obtain ⟨x₁, C₁, hx₁, hC₁, hbd1⟩ :=
    Real.exists_abs_log_Gamma_add_sub_stirlingAppellApprox_le M (compact_half_shifts hH)
  obtain ⟨x₂, C₂, hx₂, hC₂, hbd2⟩ :=
    Real.exists_abs_log_Gamma_mul_add_sub_stirlingScaledAppellApprox_le
      M (compact_half_shifts hH) (by norm_num : (0 : ℝ) < 2)
  refine ⟨max x₁ x₂, C₁ + C₂, lt_of_lt_of_le hx₁ (le_max_left _ _), add_nonneg hC₁ hC₂,
    fun x hx p hp ↦ ?_⟩
  obtain ⟨hp1, herr1⟩ := hbd1 x ((le_max_left _ _).trans hx) ((1 - p) / 2) (Or.inr ⟨p, hp, rfl⟩)
  obtain ⟨hp2, herr2⟩ :=
    hbd2 x ((le_max_right _ _).trans hx) 2 le_rfl ((1 + p) / 2) (Or.inl ⟨p, hp, rfl⟩)
  have hsum : 3 * x * Real.log x + (2 * x + p / 2) * Real.log 2 - 3 * x + Real.log (2 * Real.pi) +
      ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * (bernoulliFun (k + 1) ((1 - p) / 2) +
        bernoulliFun (k + 1) ((1 + p) / 2) / (2 : ℝ) ^ k) / ((k : ℝ) * (k + 1) * x ^ k) =
      Real.stirlingAppellApprox M x ((1 - p) / 2) +
        Real.stirlingScaledAppellApprox M 2 ((1 + p) / 2) x := by
    simp only [Real.stirlingAppellApprox_def, Real.stirlingScaledAppellApprox_def]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [div_eq_mul_inv, mul_inv]; ring
  refine ⟨hp1, hp2, ?_⟩; rw [hsum, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add herr1 herr2).trans_eq (by ring))

/-! ### 4. Exact Mellin–Bernoulli Derivation of `Gbar_{-1..4}(E)` -/

section
open Polynomial (C)

/-- Rational part `α^{rat}_{ℓ, m} ∈ ℚ[p]` of the double-well Mellin pole coefficients. -/
def dwAlphaRatPoly : ℕ → ℤ → Polynomial ℚ
  | 0, 1 => C 2 | 0, 2 => C (-17) | 0, 3 => C (-236) | 0, 4 => C (-49843 / 12)
  | 0, 5 => C (-335183 / 4) | 2, -1 => C (1 / 12) + C (-1 / 4) * polyParamP ^ 2
  | 2, 0 => C (-11 / 6) + C (3 / 2) * polyParamP ^ 2
  | 2, 1 => C (-605 / 12) + C (109 / 4) * polyParamP ^ 2
  | 2, 2 => C (-4522 / 3) + C 601 * polyParamP ^ 2
  | 2, 3 => C (-743439 / 16) + C (703399 / 48) * polyParamP ^ 2
  | 4, 0 => C (-17473 / 288) + C (3209 / 48) * polyParamP ^ 2 + C (-341 / 32) * polyParamP ^ 4
  | 4, 1 =>
      C (-616601 / 128) + C (703043 / 192) * polyParamP ^ 2 + C (-61393 / 128) * polyParamP ^ 4
  | _, _ => 0

/-- Logarithmic pole coefficient `β_{ℓ, m} ∈ ℚ[p]` of the double-well Mellin expansion. -/
def dwBetaPoly : ℕ → ℤ → Polynomial ℚ
  | 0, 1 => C (-2) | 0, 2 => C (-6) | 0, 3 => C (-70) | 0, 4 => C (-1155)
  | 0, 5 => C (-45045 / 2) | 2, 0 => C (-1 / 2) + C (1 / 2) * polyParamP ^ 2
  | 2, 1 => C (-25 / 2) + C (15 / 2) * polyParamP ^ 2
  | 2, 2 => C (-735 / 2) + C (315 / 2) * polyParamP ^ 2
  | 2, 3 => C (-45045 / 4) + C (15015 / 4) * polyParamP ^ 2
  | 4, 0 => C (-175 / 16) + C (105 / 8) * polyParamP ^ 2 + C (-35 / 16) * polyParamP ^ 4
  | 4, 1 => C (-31185 / 32) + C (12705 / 16) * polyParamP ^ 2 + C (-3465 / 32) * polyParamP ^ 4
  | _, _ => 0

/-- Rational part `α^{rat}_{ℓ, m} ∈ ℚ[p]` of the triple-well Mellin pole coefficients. -/
def twAlphaRatPoly : ℕ → ℤ → Polynomial ℚ
  | 0, 1 => C 3 | 0, 2 => C (-36) | 0, 3 => C (-906) | 0, 4 => C (-27588) | 0, 5 => C (-951228)
  | 2, -1 => C (1 / 16) + C (-3 / 16) * polyParamP ^ 2 | 2, 0 => C (-3) + C (9 / 4) * polyParamP ^ 2
  | 2, 1 => C (-567 / 4) + C (297 / 4) * polyParamP ^ 2
  | 2, 2 => C (-28497 / 4) + C (11133 / 4) * polyParamP ^ 2
  | 2, 3 => C (-369585) + C 114795 * polyParamP ^ 2
  | 3, 0 => C (-27 / 8) * polyParamP + C (27 / 8) * polyParamP ^ 3
  | 3, 1 => C (-543 / 4) * polyParamP + C (543 / 4) * polyParamP ^ 3
  | 3, 2 => C (-23211 / 4) * polyParamP + C (23211 / 4) * polyParamP ^ 3
  | 4, 0 => C (-12669 / 64) + C (6867 / 32) * polyParamP ^ 2 + C (-2169 / 64) * polyParamP ^ 4
  | 4, 1 => C (-833589 / 32) + C (312021 / 16) * polyParamP ^ 2 + C (-80973 / 32) * polyParamP ^ 4
  | 5, 0 =>
      C (-40905 / 64) * polyParamP + C (24417 / 32) * polyParamP ^ 3 +
        C (-7929 / 64) * polyParamP ^ 5
  | _, _ => 0

/-- Logarithmic pole coefficient `β_{ℓ, m} ∈ ℚ[p]` of the triple-well Mellin expansion. -/
def twBetaPoly : ℕ → ℤ → Polynomial ℚ
  | 0, 1 => C (-3) | 0, 2 => C (-18) | 0, 3 => C (-360) | 0, 4 => C (-10080)
  | 0, 5 => C (-332640) | 2, 0 => C (-9 / 8) + C (9 / 8) * polyParamP ^ 2
  | 2, 1 => C (-45) + C 27 * polyParamP ^ 2 | 2, 2 => C (-2205) + C 945 * polyParamP ^ 2
  | 2, 3 => C (-113400) + C 37800 * polyParamP ^ 2
  | 3, 0 => C (-9 / 8) * polyParamP + C (9 / 8) * polyParamP ^ 3
  | 3, 1 => C (-45) * polyParamP + C 45 * polyParamP ^ 3
  | 3, 2 => C (-1890) * polyParamP + C 1890 * polyParamP ^ 3
  | 4, 0 => C (-675 / 16) + C (405 / 8) * polyParamP ^ 2 + C (-135 / 16) * polyParamP ^ 4
  | 4, 1 => C (-25515 / 4) + C (10395 / 2) * polyParamP ^ 2 + C (-2835 / 4) * polyParamP ^ 4
  | 5, 0 =>
      C (-4725 / 32) * polyParamP + C (2835 / 16) * polyParamP ^ 3 + C (-945 / 32) * polyParamP ^ 5
  | _, _ => 0

end

/-- Extracts the `E ^ (≥ 0)` polynomial part `∑ i, P.coeff (i + k) * E ^ i` of `E ^ (-k) * P`. -/
def extractNonnegE (k : ℕ) (P : Polynomial (Polynomial ℚ)) : Polynomial (Polynomial ℚ) :=
  ∑ i ∈ Finset.range (P.natDegree + 1 - k), Polynomial.C (P.coeff (i + k)) * Polynomial.X ^ i

private lemma coeff_extractNonnegE (k : ℕ) (P : Polynomial (Polynomial ℚ)) (i : ℕ) :
    (extractNonnegE k P).coeff i = P.coeff (i + k) := by
  simp only [extractNonnegE, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hi
  exacts [rfl, (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm]

private lemma smul_extractNonnegE (c : ℚ) (k : ℕ) (P : Polynomial (Polynomial ℚ)) :
    c • extractNonnegE k P = extractNonnegE k (c • P) := by ext i; simp [coeff_extractNonnegE]

/-- Cauchy product of formal `ℏ`-series of polynomials in `E` over `ℚ[p]`. -/
def seriesMul (A B : ℕ → Polynomial (Polynomial ℚ)) (n : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ i ∈ Finset.range (n + 1), A i * B (n - i)

/-- Powers of a formal `ℏ`-series of polynomials in `E` over `ℚ[p]`. -/
def seriesPow (A : ℕ → Polynomial (Polynomial ℚ)) : ℕ → (ℕ → Polynomial (Polynomial ℚ))
  | 0 => fun n ↦ if n = 0 then 1 else 0 | k + 1 => seriesMul A (seriesPow A k)

/-- Double-well Bernoulli combination `B_{k+1}((1+p)/2) + B_{k+1}((1-p)/2)` in `ℚ[p]`. -/
def dwBernoulliComb (k : ℕ) : Polynomial ℚ :=
  (Polynomial.bernoulli (k + 1)).comp (((1 : ℚ) / 2) • (1 + polyParamP)) +
    (Polynomial.bernoulli (k + 1)).comp (((1 : ℚ) / 2) • (1 - polyParamP))

/-- Triple-well Bernoulli combination `B_{k+1}((1-p)/2) + B_{k+1}((1+p)/2) / 2^k` in `ℚ[p]`. -/
def twBernoulliComb (k : ℕ) : Polynomial ℚ :=
  (Polynomial.bernoulli (k + 1)).comp (((1 : ℚ) / 2) • (1 - polyParamP)) +
    ((1 : ℚ) / 2 ^ k) • (Polynomial.bernoulli (k + 1)).comp (((1 : ℚ) / 2) • (1 + polyParamP))

/-- Exact `E ^ (≥ 0)` Mellin–Bernoulli extraction of the `ℏ ^ n` coefficient of `Gbar(E, ℏ)`
from `(F, α^{rat}, bernComb)`. -/
def gbarMellinSeries (multF : ℚ) (F : ℕ → Polynomial (Polynomial ℚ))
    (alphaRat : ℕ → ℤ → Polynomial ℚ) (bernComb : ℕ → Polynomial ℚ) (n : ℕ) :
    Polynomial (Polynomial ℚ) :=
  let Fgt0 : ℕ → Polynomial (Polynomial ℚ) := fun j ↦ if j = 0 then 0 else F j
  let geom4 : ℕ → Polynomial (Polynomial ℚ) :=
    fun r ↦ ∑ l ∈ Finset.range 5, Polynomial.X ^ (4 - l) * seriesPow Fgt0 l r
  let termAlpha : Polynomial (Polynomial ℚ) := Polynomial.X ^ 20 * ∑ l ∈ Finset.range (n + 2),
    Polynomial.C (alphaRat l ((n : ℤ) - l + 1)) * Polynomial.X ^ (n + 1 - l)
  let term2 : Polynomial (Polynomial ℚ) := (-multF) • (Polynomial.X ^ 20 * F n +
    ∑ m ∈ Finset.Icc (1 : ℕ) 4, ((1 : ℚ) / (m : ℚ)) •
      (Polynomial.X ^ (20 - m) * seriesMul F (seriesPow Fgt0 m) n))
  let term3 : Polynomial (Polynomial ℚ) := ∑ k ∈ Finset.Icc (1 : ℕ) 4,
    Polynomial.C (((-1 : ℚ) ^ k / ((k : ℚ) * (k + 1))) • bernComb k) *
      (Polynomial.X ^ (20 - 5 * k) * seriesPow geom4 k n)
  extractNonnegE 20 (-termAlpha + term2 + term3)

/-- Double-well `Gbar_n(E)` (`-1 ≤ n ≤ 4`) derived directly from Mellin poles and Bernoulli
polynomials. -/
def dwGbarMellinPoly : ℤ → Polynomial (Polynomial ℚ)
  | -1 => Polynomial.C (Polynomial.C (1 / 3 : ℚ))
  | Int.ofNat n =>
      if n < 5 then gbarMellinSeries 2 dwFbarPoly dwAlphaRatPoly dwBernoulliComb n else 0
  | _ => 0

/-- Triple-well `Gbar_n(E)` (`-1 ≤ n ≤ 4`) derived directly from Mellin poles and Bernoulli
polynomials. -/
def twGbarMellinPoly : ℤ → Polynomial (Polynomial ℚ)
  | -1 => Polynomial.C (Polynomial.C (1 / 4 : ℚ))
  | Int.ofNat n =>
      if n < 5 then gbarMellinSeries 3 twFbarOutPoly twAlphaRatPoly twBernoulliComb n else 0
  | _ => 0

section Reflection

private abbrev ZP1 := List ℤ
private abbrev ZP2 := List ZP1
private abbrev ZP3 := List ZP2
private def zNorm : ZP1 → ZP1
  | [] => [] | c :: cs => let r := zNorm cs; if r.isEmpty && c == 0 then [] else c :: r
private def zAdd : ZP1 → ZP1 → ZP1
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: zAdd xs ys
private def zNeg (a : ZP1) : ZP1 := a.map Int.neg
private def zSmul (c : ℤ) (a : ZP1) : ZP1 := if c == 0 then [] else a.map (c * ·)
private def zMul : ZP1 → ZP1 → ZP1
  | [], _ => [] | c :: cs, b => zAdd (zSmul c b) (0 :: zMul cs b)
private def zp1Add : ZP2 → ZP2 → ZP2
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => zAdd x y :: zp1Add xs ys
private def zp1Sub (a b : ZP2) : ZP2 := zp1Add a (b.map zNeg)
private def zp1Smul (c : ZP1) (a : ZP2) : ZP2 := if (zNorm c).isEmpty then [] else a.map (zMul c)
private def zp1SmulZ (c : ℤ) (a : ZP2) : ZP2 := if c == 0 then [] else a.map (zSmul c)
private def zp1Mul : ZP2 → ZP2 → ZP2
  | [], _ => [] | c :: cs, b => zp1Add (zp1Smul c b) ([] :: zp1Mul cs b)
private def zp1Shift : ℕ → ZP2 → ZP2 | 0, a => a | k + 1, a => [] :: zp1Shift k a
private def zp1Drop : ℕ → ZP2 → ZP2 | 0, a => a | _ + 1, [] => [] | k + 1, _ :: as => zp1Drop k as
private def zp1Norm : ZP2 → ZP2
  | [] => [] | c :: cs => let r := zp1Norm cs; let cn := zNorm c
      if r.isEmpty && cn.isEmpty then [] else cn :: r
private def zp1IsZero (a : ZP2) : Bool := (zp1Norm a).isEmpty
private def zp3MulAt (a b : ZP3) (n : ℕ) : ZP2 := (List.range (n + 1)).foldl
  (fun acc i ↦ zp1Add acc (zp1Mul (a.getD i []) (b.getD (n - i) []))) []
private def zp3Mul (a b : ZP3) : ZP3 := (List.range 5).map fun i ↦ zp3MulAt a b i
private def zp3Pow (a : ZP3) : ℕ → ZP3 | 0 => [[[1]]] | k + 1 => zp3Mul a (zp3Pow a k)
private def zPow64 : ℕ → ℤ | 0 => 1 | n + 1 => 64 * zPow64 n
private def zToPoly : ZP1 → Polynomial ℚ
  | [] => 0 | c :: cs => Polynomial.C (c : ℚ) + Polynomial.X * zToPoly cs
private def zp1ToPoly : ZP2 → Polynomial (Polynomial ℚ)
  | [] => 0 | c :: cs => Polynomial.C (zToPoly c) + Polynomial.X * zp1ToPoly cs

private lemma zToPoly_add (a b : ZP1) : zToPoly (zAdd a b) = zToPoly a + zToPoly b := by
  induction a generalizing b with | nil => simp [zAdd, zToPoly] | cons x xs ih =>
    cases b <;> simp [zAdd, zToPoly, ih]; ring
private lemma zToPoly_neg (a : ZP1) : zToPoly (zNeg a) = -zToPoly a := by
  induction a with | nil => simp [zNeg, zToPoly] | cons x xs ih =>
    change Polynomial.C ((-x : ℤ) : ℚ) + Polynomial.X * zToPoly (zNeg xs) = _
    rw [Int.cast_neg, map_neg, ih]; simp only [zToPoly]; ring
private lemma zToPoly_smul (c : ℤ) (a : ZP1) : zToPoly (zSmul c a) = (c : ℚ) • zToPoly a := by
  dsimp only [zSmul]; split_ifs with hc; · simp [show c = 0 by simpa using hc, zToPoly]
  · induction a with | nil => simp [zToPoly] | cons x xs ih =>
      simp only [List.map_cons, zToPoly, Int.cast_mul, Algebra.smul_def,
        Polynomial.C_eq_algebraMap, map_mul] at ih ⊢; rw [ih]; ring
private lemma zToPoly_mul (a b : ZP1) : zToPoly (zMul a b) = zToPoly a * zToPoly b := by
  induction a with | nil => simp [zMul, zToPoly] | cons x xs ih =>
    simp only [zMul, zToPoly_add, zToPoly_smul, zToPoly, Int.cast_zero, map_zero, zero_add,
      Algebra.smul_def, Polynomial.C_eq_algebraMap, ih]; ring
private lemma zToPoly_norm (a : ZP1) : zToPoly (zNorm a) = zToPoly a := by
  induction a with | nil => rfl | cons c cs ih =>
    dsimp only [zNorm]; split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1] at ih; simp [zToPoly, h.2, ← ih]
    · simp [zToPoly, ih]
private lemma smul_rat_poly (q : ℚ) (p : Polynomial ℚ) : q • p = Polynomial.C q * p := by
  rw [Algebra.smul_def, Polynomial.algebraMap_eq]
private lemma smul_rat_poly2 (q : ℚ) (P : Polynomial (Polynomial ℚ)) :
    q • P = Polynomial.C (Polynomial.C q) * P := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ),
    Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]
private lemma zp1ToPoly_add (a b : ZP2) : zp1ToPoly (zp1Add a b) = zp1ToPoly a + zp1ToPoly b := by
  induction a generalizing b with | nil => simp [zp1Add, zp1ToPoly] | cons x xs ih =>
    cases b <;> simp [zp1Add, zp1ToPoly, zToPoly_add, ih]; ring
private lemma zp1ToPoly_sub (a b : ZP2) : zp1ToPoly (zp1Sub a b) = zp1ToPoly a - zp1ToPoly b := by
  have hn : ∀ u : ZP2, zp1ToPoly (u.map zNeg) = -zp1ToPoly u := fun u ↦ by
    induction u with | nil => simp [zp1ToPoly] | cons x xs ih =>
      simp only [List.map_cons, zp1ToPoly, zToPoly_neg, map_neg, ih]; ring
  rw [zp1Sub, zp1ToPoly_add, hn, sub_eq_add_neg]
private lemma zp1ToPoly_smul (c : ZP1) (a : ZP2) :
    zp1ToPoly (zp1Smul c a) = Polynomial.C (zToPoly c) * zp1ToPoly a := by
  dsimp only [zp1Smul]; split_ifs with hc
  · simp only [List.isEmpty_iff] at hc
    simp [zp1ToPoly, show zToPoly c = 0 by rw [← zToPoly_norm, hc]; rfl]
  · induction a with | nil => simp [zp1ToPoly] | cons x xs ih =>
      simp only [List.map_cons, zp1ToPoly, zToPoly_mul, map_mul] at ih ⊢; rw [ih]; ring
private lemma zp1ToPoly_smulZ (c : ℤ) (a : ZP2) :
    zp1ToPoly (zp1SmulZ c a) = (c : ℚ) • zp1ToPoly a := by
  dsimp only [zp1SmulZ]; split_ifs with hc; · simp [show c = 0 by simpa using hc, zp1ToPoly]
  · induction a with | nil => simp [zp1ToPoly] | cons x xs ih =>
      simp only [List.map_cons, zp1ToPoly, zToPoly_smul] at ih ⊢
      rw [ih, smul_add, Polynomial.smul_C, mul_smul_comm]
private lemma zp1ToPoly_mul (a b : ZP2) : zp1ToPoly (zp1Mul a b) = zp1ToPoly a * zp1ToPoly b := by
  induction a with | nil => simp [zp1Mul, zp1ToPoly] | cons x xs ih =>
    simp only [zp1Mul, zp1ToPoly_add, zp1ToPoly_smul, zp1ToPoly, zToPoly, map_zero, zero_add, ih]
    ring
private lemma zp1ToPoly_shift (k : ℕ) (a : ZP2) :
    zp1ToPoly (zp1Shift k a) = Polynomial.X ^ k * zp1ToPoly a := by
  induction k with | zero => simp [zp1Shift] | succ k ih =>
    simp only [zp1Shift, zp1ToPoly, zToPoly, map_zero, zero_add, ih, pow_succ']; ring
private lemma zp1ToPoly_drop (k : ℕ) (a : ZP2) :
    zp1ToPoly (zp1Drop k a) = extractNonnegE k (zp1ToPoly a) := by
  ext i; rw [coeff_extractNonnegE]
  induction k generalizing a i with | zero => simp [zp1Drop] | succ k ih =>
    cases a with | nil => simp [zp1Drop, zp1ToPoly] | cons c cs =>
      simp only [zp1Drop, ih, zp1ToPoly, Polynomial.coeff_add,
        Polynomial.coeff_C_of_ne_zero (by omega : i + (k + 1) ≠ 0), zero_add]
      rw [show i + (k + 1) = i + k + 1 by omega, Polynomial.coeff_X_mul]
private lemma zp1ToPoly_eq_of_sub_zero {a b : ZP2} (h : zp1IsZero (zp1Sub a b) = true) :
    zp1ToPoly a = zp1ToPoly b := by
  have hnorm : ∀ u : ZP2, zp1ToPoly (zp1Norm u) = zp1ToPoly u := fun u ↦ by
    induction u with | nil => rfl | cons c cs ih =>
      dsimp only [zp1Norm]; split_ifs with h1
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at h1; rw [h1.1] at ih
        simp [zp1ToPoly, show zToPoly c = 0 by rw [← zToPoly_norm, h1.2]; rfl, ← ih]
      · simp [zp1ToPoly, zToPoly_norm, ih]
  simp only [zp1IsZero, List.isEmpty_iff] at h
  have hz : zp1ToPoly (zp1Sub a b) = 0 := by rw [← hnorm, h]; rfl
  rwa [zp1ToPoly_sub, sub_eq_zero] at hz
private lemma zp1ToPoly_foldl_range (m : ℕ) (f : ℕ → ZP2) :
    zp1ToPoly ((List.range m).foldl (fun acc i ↦ zp1Add acc (f i)) []) =
      ∑ i ∈ Finset.range m, zp1ToPoly (f i) := by
  induction m with | zero => simp [zp1ToPoly] | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, zp1ToPoly_add, ih,
      Finset.sum_range_succ]
private lemma zp1ToPoly_foldl_1234 (f : ℕ → ZP2) :
    zp1ToPoly (([1, 2, 3, 4] : List ℕ).foldl (fun acc i ↦ zp1Add acc (f i)) []) =
      ∑ i ∈ Finset.Icc (1 : ℕ) 4, zp1ToPoly (f i) := by
  rw [show (Finset.Icc (1 : ℕ) 4) = {1, 2, 3, 4} by decide]
  simp [List.foldl_cons, List.foldl_nil, zp1ToPoly_add, zp1ToPoly]; ring
private lemma zPow64_eq (n : ℕ) : ((zPow64 n : ℤ) : ℚ) = (64 : ℚ) ^ n := by
  induction n with | zero => simp [zPow64] | succ n ih => simp [zPow64, ih, pow_succ']
private lemma zPow64_ne_zero (n : ℕ) : ((zPow64 n : ℤ) : ℚ) ≠ 0 := by rw [zPow64_eq]; positivity
private def scale64 (L : ZP3) (n : ℕ) : Polynomial (Polynomial ℚ) :=
  ((1 : ℚ) / (zPow64 n : ℚ)) • zp1ToPoly (L.getD n [])
private lemma seriesMul_scale64 (AL BL : ZP3) {n : ℕ} : seriesMul (scale64 AL) (scale64 BL) n =
    ((1 : ℚ) / (zPow64 n : ℚ)) • zp1ToPoly (zp3MulAt AL BL n) := by
  rw [seriesMul, zp3MulAt, zp1ToPoly_foldl_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; simp only [scale64, zp1ToPoly_mul, smul_mul_smul_comm]
  congr 1; simp only [zPow64_eq, one_div, ← mul_inv, ← pow_add,
    Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
private lemma scale64_zp3Pow (AL : ZP3) (k : ℕ) {n : ℕ} (hn : n < 5) :
    scale64 (zp3Pow AL k) n = seriesPow (scale64 AL) k n := by
  induction k generalizing n with
  | zero => rcases n with _ | n <;> simp [scale64, zp3Pow, zPow64, zp1ToPoly, zToPoly, seriesPow]
  | succ k ih =>
    rw [zp3Pow, show scale64 (zp3Mul AL (zp3Pow AL k)) n = seriesMul (scale64 AL)
      (scale64 (zp3Pow AL k)) n by rw [seriesMul_scale64, scale64, zp3Mul,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]; rfl,
      seriesPow, seriesMul, seriesMul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ih (by have := Finset.mem_range.mp hi; omega)]
private lemma seriesMul_congr {A₁ A₂ B₁ B₂ : ℕ → Polynomial (Polynomial ℚ)} {N : ℕ}
    (hA : ∀ r < N, A₁ r = A₂ r) (hB : ∀ r < N, B₁ r = B₂ r) {n : ℕ} (hn : n < N) :
    seriesMul A₁ B₁ n = seriesMul A₂ B₂ n := Finset.sum_congr rfl fun i hi ↦ by
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); rw [hA i (by omega), hB (n - i) (by omega)]
private lemma seriesPow_congr {A B : ℕ → Polynomial (Polynomial ℚ)} {N : ℕ}
    (h : ∀ r < N, A r = B r) (k : ℕ) : ∀ r < N, seriesPow A k r = seriesPow B k r := by
  induction k with | zero => intro _ _; rfl | succ k ih => exact fun r hr ↦ seriesMul_congr h ih hr
private def dwFbar64 : ZP3 :=
  [ [[], [-64]], [[-16, 0, 16], [], [-192]], [[], [-400, 0, 240], [], [-2240]],
    [[-350, 0, 420, 0, -70], [], [-11760, 0, 5040], [], [-36960]],
    [[], [-31185, 0, 25410, 0, -3465], [], [-360360, 0, 120120], [], [-720720]] ]
private def twFbar64 : ZP3 :=
  [ [[], [-64]], [[-24, 0, 24], [], [-384]], [[0, -24, 0, 24], [-960, 0, 576], [], [-7680]],
    [[-900, 0, 1080, 0, -180], [0, -960, 0, 960], [-47040, 0, 20160], [], [-215040]],
    [[0, -3150, 0, 3780, 0, -630], [-136080, 0, 110880, 0, -15120],
      [0, -40320, 0, 40320], [-2419200, 0, 806400], [], [-7096320]] ]
private def toPow64 (L : ZP3) : ZP3 :=
  [ [[], [-1]] ] ++ (List.range 4).map (fun i ↦ zp1SmulZ (zPow64 i) (L.getD (i + 1) []))
private lemma dwFbar64_eq (n : Fin 5) :
    zp1ToPoly (dwFbar64.getD n.1 []) = (64 : ℚ) • dwFbarPoly n.1 := by
  rw [smul_rat_poly2]; (fin_cases n <;> (rw [dwFbarPoly_def]; dsimp only; simp only [dwFbar64,
    polyParamP_def, List.getD_cons_zero, List.getD_cons_succ, zp1ToPoly, zToPoly, Int.cast_zero,
    Int.cast_neg, Int.cast_ofNat, map_zero, map_neg, mul_zero, add_zero, zero_add, mul_add,
    mul_neg, ← mul_assoc, ← Polynomial.C_mul])) <;> norm_num <;> ring
private lemma twFbar64_eq (n : Fin 5) :
    zp1ToPoly (twFbar64.getD n.1 []) = (64 : ℚ) • twFbarOutPoly n.1 := by
  rw [smul_rat_poly2]; (fin_cases n <;> (rw [twFbarOutPoly_def]; dsimp only; simp only [twFbar64,
    polyParamP_def, List.getD_cons_zero, List.getD_cons_succ, zp1ToPoly, zToPoly, Int.cast_zero,
    Int.cast_neg, Int.cast_ofNat, map_zero, map_neg, mul_zero, add_zero, zero_add, mul_add,
    mul_neg, ← mul_assoc, ← Polynomial.C_mul])) <;> norm_num <;> ring
private lemma scale64_toPow64 {L : ZP3} {F : ℕ → Polynomial (Polynomial ℚ)}
    (h0 : F 0 = -Polynomial.X) (hpos : ∀ n : Fin 5, zp1ToPoly (L.getD n.1 []) = (64 : ℚ) • F n.1) :
    ∀ r < 5, scale64 (toPow64 L) r = F r := fun r hr ↦ by
  rcases r with _ | j; · simp [scale64, toPow64, zPow64, zp1ToPoly, zToPoly, h0]
  · have hj := hpos ⟨j + 1, hr⟩; rw [List.getD_eq_getElem?_getD] at hj; dsimp only at hj
    simp only [scale64, toPow64, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : j < 4),
      Option.map_some, Option.getD_some, zp1ToPoly_smulZ, hj, zPow64_eq, smul_smul]
    rw [show (1 : ℚ) / (64 : ℚ) ^ (j + 1) * ((64 : ℚ) ^ j * 64) = 1 by
      rw [← pow_succ]; field_simp, one_smul]

private def dwBeta32Z : ℕ → ℤ → ZP1
  | 0, 1 => [-64] | 0, 2 => [-192] | 0, 3 => [-2240] | 0, 4 => [-36960] | 0, 5 => [-720720]
  | 2, 0 => [-16, 0, 16] | 2, 1 => [-400, 0, 240] | 2, 2 => [-11760, 0, 5040]
  | 2, 3 => [-360360, 0, 120120] | 4, 0 => [-350, 0, 420, 0, -70]
  | 4, 1 => [-31185, 0, 25410, 0, -3465] | _, _ => []
private def twBeta32Z : ℕ → ℤ → ZP1
  | 0, 1 => [-96] | 0, 2 => [-576] | 0, 3 => [-11520] | 0, 4 => [-322560] | 0, 5 => [-10644480]
  | 2, 0 => [-36, 0, 36] | 2, 1 => [-1440, 0, 864] | 2, 2 => [-70560, 0, 30240]
  | 2, 3 => [-3628800, 0, 1209600] | 3, 0 => [0, -36, 0, 36] | 3, 1 => [0, -1440, 0, 1440]
  | 3, 2 => [0, -60480, 0, 60480] | 4, 0 => [-1350, 0, 1620, 0, -270]
  | 4, 1 => [-204120, 0, 166320, 0, -22680] | 5, 0 => [0, -4725, 0, 5670, 0, -945] | _, _ => []
private def dwAlpha1152Z : ℕ → ℤ → ZP1
  | 0, 1 => [2304] | 0, 2 => [-19584] | 0, 3 => [-271872] | 0, 4 => [-4784928]
  | 0, 5 => [-96532704] | 2, -1 => [96, 0, -288] | 2, 0 => [-2112, 0, 1728]
  | 2, 1 => [-58080, 0, 31392] | 2, 2 => [-1736448, 0, 692352]
  | 2, 3 => [-53527608, 0, 16881576] | 4, 0 => [-69892, 0, 77016, 0, -12276]
  | 4, 1 => [-5549409, 0, 4218258, 0, -552537] | _, _ => []
private def twAlpha64Z : ℕ → ℤ → ZP1
  | 0, 1 => [192] | 0, 2 => [-2304] | 0, 3 => [-57984] | 0, 4 => [-1765632]
  | 0, 5 => [-60878592] | 2, -1 => [4, 0, -12] | 2, 0 => [-192, 0, 144]
  | 2, 1 => [-9072, 0, 4752] | 2, 2 => [-455952, 0, 178128]
  | 2, 3 => [-23653440, 0, 7346880] | 3, 0 => [0, -216, 0, 216]
  | 3, 1 => [0, -8688, 0, 8688] | 3, 2 => [0, -371376, 0, 371376]
  | 4, 0 => [-12669, 0, 13734, 0, -2169] | 4, 1 => [-1667178, 0, 1248084, 0, -161946]
  | 5, 0 => [0, -40905, 0, 48834, 0, -7929] | _, _ => []
private def dwGTarget5760 : ZP3 :=
  [ [], [[9120, 0, -4320], [], [97920]], [[], [269280, 0, -110880], [], [1307520]],
    [[288290, 0, -230580, 0, 30690], [], [8189040, 0, -2676240], [], [22766880]],
    [[], [25287270, 0, -15182700, 0, 1729350], [], [254136000, 0, -68275200], [], [457385760]] ]
private def twGTarget30720 : ZP3 :=
  [ [], [[80640, 0, -34560], [], [1105920]],
    [[0, 40320, 0, -40320], [3985920, 0, -1589760], [], [26173440]],
    [[4933440, 0, -3922560, 0, 509760], [0, 2396160, 0, -2396160],
      [202936320, 0, -64696320], [], [784465920]],
    [[0, 9255600, 0, -10847520, 0, 1591920], [720480960, 0, -427524480, 0, 47666880],
      [0, 117020160, 0, -117020160], [10582272000, 0, -2783324160], [], [26889338880]] ]
private def dwBern5760 : ℕ → ZP1 | 1 => [480, 0, -1440] | 3 => [-28, 0, 120, 0, -60] | _ => []
private def twBern30720 : ℕ → ZP1
  | 1 => [1920, 0, -5760] | 2 => [0, 480, 0, -480]
  | 3 => [-84, 0, 360, 0, -180] | 4 => [0, -105, 0, 150, 0, -45] | _ => []

private def gbarMellinZ (mult scale alphaMul : ℤ) (F64 : ZP3) (alphaZ : ℕ → ℤ → ZP1)
    (bernZ : ℕ → ZP1) (n : ℕ) : ZP2 :=
  let Fp := toPow64 F64; let Fgt0 := [] :: Fp.tail
  let Fpows : List ZP3 := [ [[[1]]], Fgt0, zp3Pow Fgt0 2, zp3Pow Fgt0 3, zp3Pow Fgt0 4 ]
  let geom4 : ZP3 := (List.range 5).map fun r ↦ (List.range 5).foldl
    (fun acc l ↦ zp1Add acc (zp1Shift (4 - l) ((Fpows.getD l []).getD r []))) []
  let gpows : List ZP3 := [ [], geom4, zp3Pow geom4 2, zp3Pow geom4 3, zp3Pow geom4 4 ]
  let termAlpha := zp1Shift 20 <| (List.range (n + 2)).foldl (fun acc (l : ℕ) ↦ zp1Add acc
    (zp1Shift (n + 1 - l) [zSmul (alphaMul * zPow64 n) (alphaZ l ((n : ℤ) - l + 1))])) []
  let term2a := zp1SmulZ (-mult * scale) (zp1Shift 20 (Fp.getD n []))
  let term2b := ([1, 2, 3, 4] : List ℕ).foldl (fun acc (m : ℕ) ↦ zp1Add acc (zp1SmulZ
    (-mult * (scale / (m : ℤ))) (zp1Shift (20 - m) (zp3MulAt Fp (Fpows.getD m []) n)))) []
  let term3 := ([1, 2, 3, 4] : List ℕ).foldl (fun acc (k : ℕ) ↦
    zp1Add acc (zp1Smul (bernZ k) (zp1Shift (20 - 5 * k) ((gpows.getD k []).getD n [])))) []
  zp1Drop 20 (zp1Add (zp1Sub (zp1Add term2a term2b) termAlpha) term3)

private lemma dw_beta_check : (List.range 5).all (fun n ↦ zp1IsZero (zp1Sub (dwFbar64.getD n [])
    ((List.range (n + 2)).foldl (fun acc l ↦
      zp1Add acc (zp1Shift (n + 1 - l) [dwBeta32Z l ((n : ℤ) - l + 1)])) []))) = true := by decide
private lemma tw_beta_check : (List.range 5).all (fun n ↦ zp1IsZero (zp1Sub
    (zp1SmulZ 3 (twFbar64.getD n [])) (zp1SmulZ 2 ((List.range (n + 2)).foldl (fun acc l ↦
      zp1Add acc (zp1Shift (n + 1 - l) [twBeta32Z l ((n : ℤ) - l + 1)])) [])))) = true := by decide
private lemma dw_gbar_check : (List.range 5).all (fun n ↦ zp1IsZero (zp1Sub (gbarMellinZ 2 5760 5
    dwFbar64 dwAlpha1152Z dwBern5760 n) (zp1SmulZ (zPow64 n) (dwGTarget5760.getD n [])))) =
    true := by decide
private lemma tw_gbar_check : (List.range 5).all (fun n ↦ zp1IsZero (zp1Sub (gbarMellinZ 3 30720
    480 twFbar64 twAlpha64Z twBern30720 n) (zp1SmulZ (zPow64 n) (twGTarget30720.getD n [])))) =
    true := by decide
private def zEval : ZP1 → ℚ → ℚ | [], _ => 0 | c :: cs, x => (c : ℚ) + x * zEval cs x
private lemma eval_zToPoly (a : ZP1) (x : ℚ) : (zToPoly a).eval x = zEval a x := by
  induction a with | nil => simp [zToPoly, zEval] | cons c cs ih => simp [zToPoly, zEval, ih]
private lemma seriesPow_one (A : ℕ → Polynomial (Polynomial ℚ)) (r : ℕ) :
    seriesPow A 1 r = A r := by
  simp only [seriesPow, seriesMul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r (fun i hi hir ↦ by simp [Nat.sub_ne_zero_iff_lt.mpr
    (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hir)]) fun h ↦
    (h (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim, Nat.sub_self]
  simp only [↓reduceIte]

private lemma gbarMellinSeries_eq_of_check {mult scale alphaMul : ℤ}
    (ha0 : alphaMul ≠ 0) (hs0 : (scale : ℚ) ≠ 0)
    (hdvd : ∀ m ∈ Finset.Icc (1 : ℕ) 4, (m : ℤ) ∣ scale) {F : ℕ → Polynomial (Polynomial ℚ)}
    {F64 target : ZP3} (hF : ∀ r < 5, scale64 (toPow64 F64) r = F r)
    {alphaRat : ℕ → ℤ → Polynomial ℚ} {alphaZ : ℕ → ℤ → ZP1}
    (halpha : ∀ l < 6, ∀ m ∈ Finset.Icc (-1 : ℤ) 5,
      zToPoly (alphaZ l m) = ((scale : ℚ) / (alphaMul : ℚ)) • alphaRat l m)
    {bernComb : ℕ → Polynomial ℚ} {bernZ : ℕ → ZP1} (hbern : ∀ k ∈ Finset.Icc (1 : ℕ) 4,
      zToPoly (bernZ k) = ((scale : ℚ) * ((-1 : ℚ) ^ k / ((k : ℚ) * (k + 1)))) • bernComb k)
    (hchk : (List.range 5).all (fun n ↦ zp1IsZero (zp1Sub (gbarMellinZ mult scale alphaMul F64
      alphaZ bernZ n) (zp1SmulZ (zPow64 n) (target.getD n [])))) = true) (n : Fin 5) :
    gbarMellinSeries (mult : ℚ) F alphaRat bernComb n.1 =
      ((1 : ℚ) / (scale : ℚ)) • zp1ToPoly (target.getD n.1 []) := by
  rcases n with ⟨n, hn⟩; dsimp only
  let Fp := toPow64 F64; let Fgt0Z := [] :: Fp.tail
  let Fgt0 : ℕ → Polynomial (Polynomial ℚ) := fun j ↦ if j = 0 then 0 else F j
  have hFgt0 : ∀ r < 5, scale64 Fgt0Z r = Fgt0 r := fun r hr ↦ by
    rcases r with _ | j; · simp [scale64, Fgt0Z, Fgt0, zp1ToPoly]
    · simpa [Fgt0, Fgt0Z, Fp, toPow64, scale64, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ] using hF (j + 1) hr
  let Fpows : List ZP3 := [ [[[1]]], Fgt0Z, zp3Pow Fgt0Z 2, zp3Pow Fgt0Z 3, zp3Pow Fgt0Z 4 ]
  have hFpows : ∀ l < 5, ∀ r < 5, scale64 (Fpows.getD l []) r = seriesPow Fgt0 l r :=
    fun l _ r hr ↦ by
      interval_cases l
      · exact (scale64_zp3Pow Fgt0Z 0 hr).trans (seriesPow_congr hFgt0 0 r hr)
      · simpa [Fpows, seriesPow_one] using hFgt0 r hr
      all_goals exact (scale64_zp3Pow Fgt0Z _ hr).trans (seriesPow_congr hFgt0 _ r hr)
  let geom4Z : ZP3 := (List.range 5).map fun r ↦ (List.range 5).foldl
    (fun acc l ↦ zp1Add acc (zp1Shift (4 - l) ((Fpows.getD l []).getD r []))) []
  let geom4 : ℕ → Polynomial (Polynomial ℚ) :=
    fun r ↦ ∑ l ∈ Finset.range 5, Polynomial.X ^ (4 - l) * seriesPow Fgt0 l r
  have hgeom4 : ∀ r < 5, scale64 geom4Z r = geom4 r := fun r hr ↦ by
    rw [scale64, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
    dsimp only [Option.map_some, Option.getD_some]; rw [zp1ToPoly_foldl_range, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [zp1ToPoly_shift, ← mul_smul_comm, ← hFpows l (Finset.mem_range.mp hl) r hr, scale64]
  let gpows : List ZP3 := [ [], geom4Z, zp3Pow geom4Z 2, zp3Pow geom4Z 3, zp3Pow geom4Z 4 ]
  have hgpows : ∀ k ∈ Finset.Icc (1 : ℕ) 4, scale64 (gpows.getD k []) n = seriesPow geom4 k n := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hk4⟩; interval_cases k
    · simpa [gpows, seriesPow_one] using hgeom4 n hn
    all_goals exact (scale64_zp3Pow geom4Z _ hn).trans (seriesPow_congr hgeom4 _ n hn)
  have hpow64 (L : ZP3) : (zPow64 n : ℚ) • scale64 L n = zp1ToPoly (L.getD n []) := by
    simp only [scale64, smul_smul, one_div, mul_inv_cancel₀ (zPow64_ne_zero n), one_smul]
  have hmain : ((scale : ℚ) * (zPow64 n : ℚ)) • gbarMellinSeries (mult : ℚ) F alphaRat bernComb n =
      zp1ToPoly (gbarMellinZ mult scale alphaMul F64 alphaZ bernZ n) := by
    dsimp only [gbarMellinSeries, gbarMellinZ]
    rw [smul_extractNonnegE, zp1ToPoly_drop, zp1ToPoly_add, zp1ToPoly_sub, zp1ToPoly_add]
    congr 1; simp only [smul_add, smul_neg]; rw [add_comm (-(_ • _)), ← sub_eq_add_neg]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · rw [← hF n hn, zp1ToPoly_smulZ, zp1ToPoly_shift, ← hpow64 Fp]
      simp only [mul_smul_comm, smul_smul]; dsimp only [Fp]; congr 1; push_cast; ring
    · rw [zp1ToPoly_foldl_1234, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm5 : m < 5 := by rw [Finset.mem_Icc] at hm; omega
      obtain ⟨q, hq⟩ := hdvd m hm; have hm0 : (m : ℤ) ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
      rw [((seriesMul_congr hF (hFpows m hm5) hn).symm).trans
        (seriesMul_scale64 (toPow64 F64) (Fpows.getD m [])), zp1ToPoly_smulZ, zp1ToPoly_shift]
      simp only [mul_smul_comm, smul_smul]; rw [hq, Int.mul_ediv_cancel_left q hm0]
      congr 1; push_cast; field_simp [zPow64_ne_zero n, show (m : ℚ) ≠ 0 by exact_mod_cast hm0]
    · rw [zp1ToPoly_shift, zp1ToPoly_foldl_range, ← mul_smul_comm, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_); rw [Finset.mem_range] at hl
      simp only [zp1ToPoly_shift, zp1ToPoly, zToPoly_smul, halpha l (by omega) ((n : ℤ) - l + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), mul_zero, add_zero, ← Polynomial.smul_C,
        smul_smul, Int.cast_mul, mul_comm (Polynomial.X ^ (n + 1 - l)), smul_mul_assoc]
      rw [show ((alphaMul : ℚ) * (zPow64 n : ℚ)) * ((scale : ℚ) / (alphaMul : ℚ)) =
        (scale : ℚ) * (zPow64 n : ℚ) by field_simp [Int.cast_ne_zero.mpr ha0]]
    · rw [zp1ToPoly_foldl_1234, Finset.smul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [zp1ToPoly_smul, zp1ToPoly_shift, hbern k hk, ← hgpows k hk, ← hpow64 (gpows.getD k [])]
      simp only [← Polynomial.smul_C, smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  rw [zp1ToPoly_eq_of_sub_zero (List.all_eq_true.mp hchk n (List.mem_range.mpr hn)),
    zp1ToPoly_smulZ] at hmain
  have hres := congrArg ((1 / ((scale : ℚ) * (zPow64 n : ℚ))) • ·) hmain
  rwa [smul_smul, one_div_mul_cancel (mul_ne_zero hs0 (zPow64_ne_zero n)), one_smul, smul_smul,
    show 1 / ((scale : ℚ) * (zPow64 n : ℚ)) * (zPow64 n : ℚ) = (1 : ℚ) / (scale : ℚ) by
      field_simp [hs0, zPow64_ne_zero n]] at hres

private lemma dwAlpha1152Z_eq (l : ℕ) (hl : l < 6) (m : ℤ) (hm : m ∈ Finset.Icc (-1 : ℤ) 5) :
    zToPoly (dwAlpha1152Z l m) = (1152 : ℚ) • dwAlphaRatPoly l m := by
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; rw [smul_rat_poly]
  interval_cases l <;> try (simp [dwAlpha1152Z, dwAlphaRatPoly, zToPoly]; done)
  all_goals interval_cases m <;> simp only [dwAlpha1152Z, dwAlphaRatPoly, zToPoly, polyParamP_def,
    Int.cast_zero, Int.cast_neg, Int.cast_ofNat, map_zero, map_neg, mul_zero, add_zero, zero_add,
    mul_add, mul_neg, ← mul_assoc, ← Polynomial.C_mul] <;> norm_num <;> ring

private lemma twAlpha64Z_eq (l : ℕ) (hl : l < 6) (m : ℤ) (hm : m ∈ Finset.Icc (-1 : ℤ) 5) :
    zToPoly (twAlpha64Z l m) = (64 : ℚ) • twAlphaRatPoly l m := by
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; rw [smul_rat_poly]
  interval_cases l <;> try (simp [twAlpha64Z, twAlphaRatPoly, zToPoly]; done)
  all_goals interval_cases m <;> simp only [twAlpha64Z, twAlphaRatPoly, zToPoly, polyParamP_def,
    Int.cast_zero, Int.cast_neg, Int.cast_ofNat, map_zero, map_neg, mul_zero, add_zero, zero_add,
    mul_add, mul_neg, ← mul_assoc, ← Polynomial.C_mul] <;> norm_num <;> ring

private lemma bern_zToPoly_eq_of (B : ℕ → ZP1) (C : ℕ → Polynomial ℚ) (s : ℚ)
    (h : ∀ k ∈ Finset.Icc (1 : ℕ) 4, ∀ x : ℚ,
      zEval (B k) x = s * ((-1 : ℚ) ^ k / ((k : ℚ) * (k + 1))) * (C k).eval x) :
    ∀ k ∈ Finset.Icc (1 : ℕ) 4,
      zToPoly (B k) = (s * ((-1 : ℚ) ^ k / ((k : ℚ) * (k + 1)))) • C k :=
  fun k hk ↦ Polynomial.funext fun x ↦ by
    rw [eval_zToPoly, Polynomial.eval_smul, smul_eq_mul, h k hk x]

private lemma dwGbarMellinPoly_eq_target (n : Fin 5) :
    dwGbarMellinPoly n.1 = ((1 : ℚ) / 5760) • zp1ToPoly (dwGTarget5760.getD n.1 []) := by
  have hbern := bern_zToPoly_eq_of dwBern5760 dwBernoulliComb 5760 fun k hk x ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk4⟩
    simp only [dwBernoulliComb, polyParamP_def, Polynomial.eval_smul, Polynomial.eval_add,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      smul_eq_mul, eval_bernoulli_add_one hk1 hk4]
    interval_cases k <;> (simp only [dwBern5760, zEval]; norm_num; ring)
  simpa [dwGbarMellinPoly, n.2] using gbarMellinSeries_eq_of_check (mult := 2) (scale := 5760)
    (alphaMul := 5) (by decide) (by norm_num) (by decide)
    (scale64_toPow64 (by rw [dwFbarPoly_def]) dwFbar64_eq)
    (fun l hl m hm ↦ by rw [dwAlpha1152Z_eq l hl m hm]; norm_num) hbern dw_gbar_check n

private lemma twGbarMellinPoly_eq_target (n : Fin 5) :
    twGbarMellinPoly n.1 = ((1 : ℚ) / 30720) • zp1ToPoly (twGTarget30720.getD n.1 []) := by
  have hbern := bern_zToPoly_eq_of twBern30720 twBernoulliComb 30720 fun k hk x ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk4⟩
    simp only [twBernoulliComb, polyParamP_def, Polynomial.eval_smul, Polynomial.eval_add,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      smul_eq_mul, eval_bernoulli_add_one hk1 hk4]
    interval_cases k <;> (simp only [twBern30720, zEval]; norm_num; ring)
  simpa [twGbarMellinPoly, n.2] using gbarMellinSeries_eq_of_check (mult := 3) (scale := 30720)
    (alphaMul := 480) (by decide) (by norm_num) (by decide)
    (scale64_toPow64 (by rw [twFbarOutPoly_def]) twFbar64_eq)
    (fun l hl m hm ↦ by rw [twAlpha64Z_eq l hl m hm]; norm_num) hbern tw_gbar_check n

private def evalPoly2Hom {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    Polynomial (Polynomial ℚ) →+* R where
  toFun P := evalPoly2 x pVal P
  map_one' := by simp [evalPoly2_apply]
  map_mul' _ _ := by simp [evalPoly2_apply]
  map_zero' := by simp [evalPoly2_apply]
  map_add' _ _ := by simp [evalPoly2_apply]
private lemma evalPoly2Hom_X {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    evalPoly2Hom x pVal Polynomial.X = x := by simp [evalPoly2Hom, evalPoly2_apply]
private lemma evalPoly2Hom_C_X {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    evalPoly2Hom x pVal (Polynomial.C Polynomial.X) = pVal := by
  simp [evalPoly2Hom, evalPoly2_apply]
private lemma evalPoly2Hom_C_C {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) (q : ℚ) :
    evalPoly2Hom x pVal (Polynomial.C (Polynomial.C q)) = algebraMap ℚ R q := by
  simp only [evalPoly2Hom, evalPoly2_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
private lemma evalPoly2Hom_smul {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) (q : ℚ)
    (P : Polynomial (Polynomial ℚ)) : evalPoly2Hom x pVal (q • P) = q • evalPoly2Hom x pVal P := by
  rw [smul_rat_poly2, map_mul, evalPoly2Hom_C_C, Algebra.smul_def]
private lemma evalPoly2_target_aux {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R)
    {P : Polynomial (Polynomial ℚ)} {T : ZP2} (s : ℚ) (hs : s ≠ 0)
    (hP : P = (1 / s) • zp1ToPoly T) {rhs : R}
    (h : s • rhs = evalPoly2Hom E p (zp1ToPoly T)) : evalPoly2 E p P = rhs := by
  refine smul_right_injective _ hs ?_; change s • evalPoly2Hom E p P = s • rhs
  rw [hP, evalPoly2Hom_smul, smul_smul, mul_one_div_cancel hs, one_smul, h]
private lemma zp1ToPoly_beta_sum (n : Fin 5) {Z : ℕ → ℤ → ZP1} {P : ℕ → ℤ → Polynomial ℚ}
    (hβ : ∀ l < 6, ∀ m ∈ Finset.Icc (0 : ℤ) 5, zToPoly (Z l m) = (32 : ℚ) • P l m) :
    zp1ToPoly ((List.range (n.1 + 2)).foldl (fun acc l ↦
      zp1Add acc (zp1Shift (n.1 + 1 - l) [Z l ((n.1 : ℤ) - l + 1)])) []) = (32 : ℚ) •
      ∑ l ∈ Finset.range (n.1 + 2), Polynomial.C (P l ((n.1 : ℤ) - l + 1)) *
        Polynomial.X ^ (n.1 + 1 - l) := by
  rw [zp1ToPoly_foldl_range, Finset.smul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl; rw [zp1ToPoly_shift, zp1ToPoly, zp1ToPoly,
    hβ l (by omega) ((n.1 : ℤ) - l + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  simp only [mul_zero, add_zero, ← Polynomial.smul_C, mul_smul_comm]; rw [mul_comm]

end Reflection

/-- The logarithmic pole coefficients `β_{ℓ, m}` sum to `2 * F̄_n(E)` at every order `0 ≤ n ≤ 4`. -/
theorem two_mul_dwFbarPoly_eq_sum_dwBeta (n : Fin 5) :
    (2 : ℚ) • dwFbarPoly n.1 = ∑ l ∈ Finset.range (n.1 + 2),
      Polynomial.C (dwBetaPoly l ((n.1 : ℤ) - l + 1)) * Polynomial.X ^ (n.1 + 1 - l) := by
  have hpoly := zp1ToPoly_eq_of_sub_zero
    (List.all_eq_true.mp dw_beta_check n.1 (List.mem_range.mpr n.2))
  have hβ : ∀ l < 6, ∀ m ∈ Finset.Icc (0 : ℤ) 5,
      zToPoly (dwBeta32Z l m) = (32 : ℚ) • dwBetaPoly l m := fun l hl m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; rw [smul_rat_poly]
    interval_cases l <;> try (simp [dwBeta32Z, dwBetaPoly, zToPoly]; done)
    all_goals interval_cases m <;> simp only [dwBeta32Z, dwBetaPoly, zToPoly, polyParamP_def,
      Int.cast_zero, Int.cast_neg, Int.cast_ofNat, map_zero, map_neg, mul_zero, add_zero,
      zero_add, mul_add, mul_neg, ← mul_assoc, ← Polynomial.C_mul] <;> norm_num <;> ring
  rw [dwFbar64_eq n, zp1ToPoly_beta_sum n hβ, show (64 : ℚ) • dwFbarPoly n.1 =
    (32 : ℚ) • ((2 : ℚ) • dwFbarPoly n.1) by rw [smul_smul]; norm_num] at hpoly
  exact smul_right_injective _ (by norm_num : (32 : ℚ) ≠ 0) hpoly

/-- The logarithmic pole coefficients `β_{ℓ, m}` sum to `3 * F̄_{out, n}(E)` at every order
`0 ≤ n ≤ 4`. -/
theorem three_mul_twFbarOutPoly_eq_sum_twBeta (n : Fin 5) :
    (3 : ℚ) • twFbarOutPoly n.1 = ∑ l ∈ Finset.range (n.1 + 2),
      Polynomial.C (twBetaPoly l ((n.1 : ℤ) - l + 1)) * Polynomial.X ^ (n.1 + 1 - l) := by
  have hpoly := zp1ToPoly_eq_of_sub_zero
    (List.all_eq_true.mp tw_beta_check n.1 (List.mem_range.mpr n.2))
  have hβ : ∀ l < 6, ∀ m ∈ Finset.Icc (0 : ℤ) 5,
      zToPoly (twBeta32Z l m) = (32 : ℚ) • twBetaPoly l m := fun l hl m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; rw [smul_rat_poly]
    interval_cases l <;> try (simp [twBeta32Z, twBetaPoly, zToPoly]; done)
    all_goals interval_cases m <;> simp only [twBeta32Z, twBetaPoly, zToPoly, polyParamP_def,
      Int.cast_zero, Int.cast_neg, Int.cast_ofNat, map_zero, map_neg, mul_zero, add_zero,
      zero_add, mul_add, mul_neg, ← mul_assoc, ← Polynomial.C_mul] <;> norm_num <;> ring
  rw [zp1ToPoly_smulZ, twFbar64_eq n, zp1ToPoly_smulZ, zp1ToPoly_beta_sum n hβ, smul_smul,
    smul_smul, show ((3 : ℤ) : ℚ) * 64 = 64 * 3 by norm_num,
    show ((2 : ℤ) : ℚ) * 32 = 64 by norm_num, ← smul_smul] at hpoly
  exact smul_right_injective _ (by norm_num : (64 : ℚ) ≠ 0) hpoly

/-- Exact cancellation of the `log 2` terms between `-∑ α_{ℓ, m}` and `-2 * F̄_n(E) * log 2`
in the double-well Mellin–Bernoulli derivation of `Ḡ_n(E)`. -/
theorem dw_log2_coeff_cancel (n : Fin 5) :
    -(∑ l ∈ Finset.range (n.1 + 2),
        Polynomial.C (-dwBetaPoly l ((n.1 : ℤ) - l + 1)) * Polynomial.X ^ (n.1 + 1 - l)) -
      (2 : ℚ) • dwFbarPoly n.1 = 0 := by simp [two_mul_dwFbarPoly_eq_sum_dwBeta]

/-- Exact cancellation of the `log 2` terms between `-∑ α_{ℓ, m}` and `+3 * F̄_{out, n}(E) * log 2`
in the triple-well Mellin–Bernoulli derivation of `Ḡ_n(E)`. -/
theorem tw_log2_coeff_cancel (n : Fin 5) :
    -(∑ l ∈ Finset.range (n.1 + 2),
        Polynomial.C (twBetaPoly l ((n.1 : ℤ) - l + 1)) * Polynomial.X ^ (n.1 + 1 - l)) +
      (3 : ℚ) • twFbarOutPoly n.1 = 0 := by
  rw [three_mul_twFbarOutPoly_eq_sum_twBeta, neg_add_cancel]

/-- Double-well bion action `Ḡ_{-1} = 1 / 3` from the Mellin–Bernoulli derivation over any
commutative `ℚ`-algebra. -/
theorem dwGbarMellinPoly_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) :
    evalPoly2 E p (dwGbarMellinPoly (-1)) = (1 / 3 : ℚ) • (1 : R) := by
  change evalPoly2Hom E p (dwGbarMellinPoly (-1)) = _
  rw [dwGbarMellinPoly, evalPoly2Hom_C_C, Algebra.smul_def, mul_one]

/-- Triple-well bion action `Ḡ_{-1} = 1 / 4` from the Mellin–Bernoulli derivation over any
commutative `ℚ`-algebra. -/
theorem twGbarMellinPoly_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) :
    evalPoly2 E p (twGbarMellinPoly (-1)) = (1 / 4 : ℚ) • (1 : R) := by
  change evalPoly2Hom E p (twGbarMellinPoly (-1)) = _
  rw [twGbarMellinPoly, evalPoly2Hom_C_C, Algebra.smul_def, mul_one]

/-- Exact evaluation of Mellin-derived double-well `Ḡ_n(E)` (`0 ≤ n ≤ 4`) over any commutative
`ℚ`-algebra. -/
theorem dwGbarMellinPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) (n : Fin 5) :
    evalPoly2 E p (dwGbarMellinPoly n.1) = match n.1 with
      | 0 => 0 | 1 => (17 : ℚ) • E ^ 2 - (3 / 4 : ℚ) • p ^ 2 + (19 / 12 : ℚ) • 1
      | 2 => (227 : ℚ) • E ^ 3 - (77 / 4 : ℚ) • (E * p ^ 2) + (187 / 4 : ℚ) • E
      | 3 => (47431 / 12 : ℚ) • E ^ 4 - (3717 / 8 : ℚ) • (E ^ 2 * p ^ 2) +
          (34121 / 24 : ℚ) • E ^ 2 + (341 / 64 : ℚ) • p ^ 4 - (1281 / 32 : ℚ) • p ^ 2 +
          (28829 / 576 : ℚ) • 1
      | 4 => (317629 / 4 : ℚ) • E ^ 5 - (35560 / 3 : ℚ) • (E ^ 3 * p ^ 2) +
          (264725 / 6 : ℚ) • E ^ 3 + (19215 / 64 : ℚ) • (E * p ^ 4) -
          (253045 / 96 : ℚ) • (E * p ^ 2) + (842909 / 192 : ℚ) • E
      | _ => 0 := by
  refine evalPoly2_target_aux E p 5760 (by norm_num) (dwGbarMellinPoly_eq_target n) ?_
  (fin_cases n <;> simp only [dwGTarget5760, List.getD_cons_zero, List.getD_cons_succ, zp1ToPoly,
    zToPoly, map_add, map_mul, map_zero, evalPoly2Hom_X, evalPoly2Hom_C_X, evalPoly2Hom_C_C,
    Int.cast_zero, Int.cast_neg, Int.cast_ofNat, smul_add, smul_sub, smul_zero, smul_smul]) <;>
    (norm_num; simp only [Algebra.smul_def, map_ofNat]; ring)

/-- Exact evaluation of Mellin-derived triple-well `Ḡ_n(E)` (`0 ≤ n ≤ 4`) over any commutative
`ℚ`-algebra. -/
theorem twGbarMellinPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) (n : Fin 5) :
    evalPoly2 E p (twGbarMellinPoly n.1) = match n.1 with
      | 0 => 0 | 1 => (36 : ℚ) • E ^ 2 - (9 / 8 : ℚ) • p ^ 2 + (21 / 8 : ℚ) • 1
      | 2 => (852 : ℚ) • E ^ 3 - (207 / 4 : ℚ) • (E * p ^ 2) + (519 / 4 : ℚ) • E -
          (21 / 16 : ℚ) • p ^ 3 + (21 / 16 : ℚ) • p
      | 3 => (25536 : ℚ) • E ^ 4 - (2106 : ℚ) • (E ^ 2 * p ^ 2) + (6606 : ℚ) • E ^ 2 -
          (78 : ℚ) • (E * p ^ 3) + (78 : ℚ) • (E * p) + (531 / 32 : ℚ) • p ^ 4 -
          (2043 / 16 : ℚ) • p ^ 2 + (5139 / 32 : ℚ) • 1
      | 4 => (875304 : ℚ) • E ^ 5 - (90603 : ℚ) • (E ^ 3 * p ^ 2) + (344475 : ℚ) • E ^ 3 -
          (15237 / 4 : ℚ) • (E ^ 2 * p ^ 3) + (15237 / 4 : ℚ) • (E ^ 2 * p) +
          (49653 / 32 : ℚ) • (E * p ^ 4) - (222669 / 16 : ℚ) • (E * p ^ 2) +
          (750501 / 32 : ℚ) • E + (6633 / 128 : ℚ) • p ^ 5 - (22599 / 64 : ℚ) • p ^ 3 +
          (38565 / 128 : ℚ) • p
      | _ => 0 := by
  refine evalPoly2_target_aux E p 30720 (by norm_num) (twGbarMellinPoly_eq_target n) ?_
  (fin_cases n <;> simp only [twGTarget30720, List.getD_cons_zero, List.getD_cons_succ, zp1ToPoly,
    zToPoly, map_add, map_mul, map_zero, evalPoly2Hom_X, evalPoly2Hom_C_X, evalPoly2Hom_C_C,
    Int.cast_zero, Int.cast_neg, Int.cast_ofNat, smul_add, smul_sub, smul_zero, smul_smul]) <;>
    (norm_num; simp only [Algebra.smul_def, map_ofNat]; ring)

end

end Papers.arxiv_2111_05922
