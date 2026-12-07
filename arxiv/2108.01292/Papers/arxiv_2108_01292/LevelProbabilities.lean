module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behzad Chitsaz, Ahmad Khonsari, Masoumeh
   Moradian, Aresh Dadlani, Mohammad Sadegh Talebi, "Scaling Power Management in Cloud Data
   Centers: A Multi-Level Continuous-Time MDP Approach", arXiv:2108.01292 (v2),
   https://arxiv.org/abs/2108.01292, DOI: https://doi.org/10.1109/TSC.2024.3354202. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import PaperLib.Probability.Queueing.InfiniteServer
public import Papers.arxiv_2108_01292.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Cdf

/-!
# Busy-Server and Idle/Waiting Level Boundary Probabilities and Conditional Means

Steady-state $M/M/\infty$ Poisson invariance, busy-level partitions, boundary probabilities,
meta-state birth-death balance uniqueness, and conditional intra-level expectations.

## Main declarations
- `trafficIntensity_eq_mmInfTrafficIntensity`, `mmInfKernel_invariant_poissonMeasure`,
  `IsValidBusyPartition.lt_succ`, `busyLevelSet_nonempty`, `disjoint_busyLevelSet`,
  `biUnion_busyLevelSet_eq_Icc`, `isValidBusyPartition_busyEndpoint`.
- `busyLowerBoundaryProb`, `busyUpperBoundaryProb`, `busyMeanServers`, `busyMeanServersExclLower`,
  `levelTrafficRatio`, `metaBirthDeathRate`, `iwLowerBoundaryProb`, `iwUpperBoundaryProb`,
  `iwConditionalProb`, `eq_iwLowerBoundaryProb_and_iwUpperBoundaryProb_of_balance`, `iwMeanValue`.

## Source correspondence
Sections 4.1, 4.2, and 5.1 (``, ``, ``) of
`ArXiv_TSC_submission.tex` (`arXiv:2108.01292v2`), including `\eqref{eq5}`, `\eqref{eq9}`,
`\eqref{eq21}`, Lemma 2 (``), and `\eqref{eq:I_agg_average}`.

## Formalization Notes
Proves `busyLevelSizePaper_thirty_counterexample` (`\eqref{eq5}`),
`zero_mem_iwLevelSetShifted_neg_one_and_iwLevelSet_neg`, and
`iwLowerBoundaryProb_mul_normFactor_ne_iwUpperBoundaryProb` (`README.md#formalization-notes`).
-/

public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2108_01292

/-! ### $M/M/\infty$ Queue Steady-State Poisson Bridge and Busy Partition Properties -/
/-- Agreement between `trafficIntensity` and `ProbabilityTheory.mmInfTrafficIntensity`. -/
theorem trafficIntensity_eq_mmInfTrafficIntensity (lam mu : ℝ) :
    trafficIntensity lam mu = ProbabilityTheory.mmInfTrafficIntensity lam mu := by
  rw [trafficIntensity_def, mmInfTrafficIntensity_apply]
/-- Invariance of `Po(lam / mu)` under `ProbabilityTheory.mmInfKernel` for $\mu > 0$. -/
theorem mmInfKernel_invariant_poissonMeasure (lam mu t : ℝ≥0) (hmu : 0 < (mu : ℝ)) :
    (ProbabilityTheory.mmInfKernel lam mu t).Invariant Po(lam / mu) := by
  exact ProbabilityTheory.invariant_mmInfKernel lam mu t hmu
/-- Strict step growth $U_B < U_{B+1}$ on active busy levels $0 \le B < L$. -/
theorem IsValidBusyPartition.lt_succ {C L : ℕ} {U : ℕ → ℕ} (hU : IsValidBusyPartition C L U)
    {B : ℕ} (hB : B < L) : U B < U (B + 1) := by
  exact (isValidBusyPartition_iff.mp hU).2.2.2 hB.le (Nat.succ_le_of_lt hB) (Nat.lt_succ_self B)
private lemma isValidBusyPartition_mono {C L : ℕ} {U : ℕ → ℕ} (hU : IsValidBusyPartition C L U)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) : U i ≤ U j :=
  (isValidBusyPartition_iff.mp hU).2.2.2.monotoneOn (hij.trans hj) hj hij
/-- Every active busy-level block $\{U_B, \ldots, U_{B+1} - 1\}$ with $B < L$ is nonempty. -/
theorem busyLevelSet_nonempty {C L : ℕ} {U : ℕ → ℕ} (hU : IsValidBusyPartition C L U)
    {B : ℕ} (hB : B < L) : (busyLevelSet U B).Nonempty := by
  exact ⟨U B, (mem_busyLevelSet_iff (hU.lt_succ hB)).mpr ⟨le_rfl, hU.lt_succ hB⟩⟩
/-- Distinct active busy-level blocks are disjoint. -/
theorem disjoint_busyLevelSet {C L : ℕ} {U : ℕ → ℕ} (hU : IsValidBusyPartition C L U)
    {B₁ B₂ : ℕ} (hB₁ : B₁ < L) (hB₂ : B₂ < L) (hne : B₁ ≠ B₂) :
    Disjoint (busyLevelSet U B₁) (busyLevelSet U B₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rw [mem_busyLevelSet_iff (hU.lt_succ hB₁)] at hx₁
  rw [mem_busyLevelSet_iff (hU.lt_succ hB₂)] at hx₂
  rcases lt_trichotomy B₁ B₂ with hlt | rfl | hgt
  · linarith [isValidBusyPartition_mono hU (by omega : B₁ + 1 ≤ B₂) hB₂.le]
  · exact hne rfl
  · linarith [isValidBusyPartition_mono hU (by omega : B₂ + 1 ≤ B₁) hB₁.le]
private lemma biUnion_range_busyLevelSet_eq_Ico {U : ℕ → ℕ} (h0 : U 0 = 0) {k : ℕ}
    (hmono : ∀ B < k, U B < U (B + 1)) :
    (Finset.range k).biUnion (busyLevelSet U) = Finset.Ico 0 (U k) := by
  induction k with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm,
      ih fun B hB ↦ hmono B (Nat.lt_succ_of_lt hB)]; have hm := hmono m (Nat.lt_succ_self m)
    ext x; simp only [Finset.mem_union, Finset.mem_Ico, zero_le, true_and, mem_busyLevelSet_iff hm]
    omega
/-- Active busy-level blocks $\{U_B, \ldots, U_{B+1} - 1\}$ for $0 \le B < L$ cover $[0, C]$. -/
theorem biUnion_busyLevelSet_eq_Icc {C L : ℕ} {U : ℕ → ℕ} (hU : IsValidBusyPartition C L U) :
    (Finset.range L).biUnion (busyLevelSet U) = Finset.Icc 0 C := by
  have hU' := isValidBusyPartition_iff.mp hU
  rw [biUnion_range_busyLevelSet_eq_Ico hU'.2.1 fun B hB ↦ hU.lt_succ hB, hU'.2.2.1]
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc, zero_le, true_and]; omega
/-- Nonnegativity of `betaLower`. -/
@[simp] theorem betaLower_nonneg (rho : ℝ) (KB : ℤ) (L : ℕ) : 0 ≤ betaLower rho KB L := by
  rw [betaLower_def]; exact le_max_right _ _
/-- Sufficient conditions for `busyEndpoint C L KB betaLo` to form a valid busy partition. -/
theorem isValidBusyPartition_busyEndpoint {C L : ℕ} {KB betaLo : ℤ} (hL : 1 ≤ L) (hKB : 1 ≤ KB)
    (hbeta : 0 ≤ betaLo) (hC : ((L - 1 : ℕ) : ℤ) * KB + betaLo ≤ (C : ℤ)) :
    IsValidBusyPartition C L (busyEndpoint C L KB betaLo) := by
  refine isValidBusyPartition_iff.mpr ⟨hL, busyEndpoint_zero C L KB betaLo,
    busyEndpoint_of_ge KB betaLo (by omega) le_rfl, fun i hi j hj hij ↦ ?_⟩
  simp only [Set.mem_Iic] at hi hj; rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
  · rw [busyEndpoint_zero]; rcases lt_or_eq_of_le hj with hjL | hj_eq
    · rw [busyEndpoint_of_pos_of_lt KB betaLo hij hjL]
      have : 0 < (j : ℤ) * KB + betaLo := by nlinarith [show (1 : ℤ) ≤ j by exact_mod_cast hij]
      omega
    · rw [hj_eq, busyEndpoint_of_ge KB betaLo (by omega) le_rfl]; omega
  · rw [busyEndpoint_of_pos_of_lt KB betaLo hi0 (lt_of_lt_of_le hij hj)]
    have hipos : 0 ≤ (i : ℤ) * KB + betaLo := by nlinarith [show (1 : ℤ) ≤ i by exact_mod_cast hi0]
    rcases lt_or_eq_of_le hj with hjL | hj_eq
    · rw [busyEndpoint_of_pos_of_lt KB betaLo (lt_trans hi0 hij) hjL]
      have : (i : ℤ) * KB < (j : ℤ) * KB := by
        nlinarith [show (i : ℤ) + 1 ≤ j by exact_mod_cast hij]
      omega
    · rw [hj_eq, busyEndpoint_of_ge KB betaLo (by omega) le_rfl]
      have : (i : ℤ) * KB + betaLo ≤ C := by nlinarith [show (i : ℤ) ≤ (L - 1 : ℕ) by omega]
      omega
/-- Reduction of `busyLevelSizePaper` to the integer floor of the confidence-interval quotient. -/
theorem busyLevelSizePaper_eq_floor (rho : ℝ≥0) (eps : ℝ) (L : ℕ) : busyLevelSizePaper rho eps L =
    ⌊(poissonQuantile rho (1 - eps / 2) - poissonQuantile rho (eps / 2)) / (L : ℝ)⌋ := by
  rw [busyLevelSizePaper_def, show (poissonQuantile rho (eps / 2) -
    poissonQuantile rho (1 - eps / 2)) / (L : ℝ) =
      -((poissonQuantile rho (1 - eps / 2) - poissonQuantile rho (eps / 2)) / (L : ℝ)) by ring,
    Int.ceil_neg, neg_neg]
/-- When the confidence-interval width lies in $[0, L)$, `busyLevelSizePaper` equals $0$. -/
theorem busyLevelSizePaper_eq_zero_of_sub_lt {rho : ℝ≥0} {eps : ℝ} {L : ℕ}
    (h0 : 0 ≤ poissonQuantile rho (1 - eps / 2) - poissonQuantile rho (eps / 2))
    (hlt : poissonQuantile rho (1 - eps / 2) - poissonQuantile rho (eps / 2) < (L : ℝ)) :
    busyLevelSizePaper rho eps L = 0 := by
  rw [busyLevelSizePaper_eq_floor, Int.floor_eq_iff]
  exact ⟨by simpa using div_nonneg h0 (lt_of_le_of_lt h0 hlt).le,
    by simpa using (div_lt_one (lt_of_le_of_lt h0 hlt)).mpr hlt⟩
/-- When the confidence-interval width lies in $(0, L)$, `busyLevelSizePaper` is $0$ and
`busyLevelSizeCeil` is $1$. -/
theorem busyLevelSizePaper_eq_zero_and_ceil_eq_one {rho : ℝ≥0} {eps : ℝ} {L : ℕ}
    (hpos : 0 < poissonQuantile rho (1 - eps / 2) - poissonQuantile rho (eps / 2))
    (hlt : poissonQuantile rho (1 - eps / 2) - poissonQuantile rho (eps / 2) < (L : ℝ)) :
    busyLevelSizePaper rho eps L = 0 ∧ busyLevelSizeCeil rho eps L = 1 := by
  refine ⟨busyLevelSizePaper_eq_zero_of_sub_lt hpos.le hlt, (busyLevelSizeCeil_def _ _ _).trans ?_⟩
  exact Int.ceil_eq_iff.mpr ⟨by simpa using div_pos hpos (lt_trans hpos hlt),
    by simpa using ((div_lt_one (lt_trans hpos hlt)).mpr hlt).le⟩

/-! ### Busy-Level Boundary Probabilities and Conditional Means -/
private lemma poissonCdf_natCast (rho : ℝ≥0) (n : ℕ) :
    poissonCdf rho (n : ℝ) = ∑ x ∈ Finset.Iic n, poissonPmf rho x := by
  rw [poissonCdf_def, MeasureTheory.Measure.cdf_map_natCast Po(rho) (Nat.cast_nonneg n),
    Nat.floor_natCast]; simp_rw [poissonPmf_def]
  rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_Iic]
private lemma poissonPmf_nonneg (rho : ℝ≥0) (n : ℕ) : 0 ≤ poissonPmf rho n :=
  (poissonPmf_def rho n).symm ▸ measureReal_nonneg
private lemma poissonPmf_pos {rho : ℝ≥0} (hrho : 0 < rho) (n : ℕ) : 0 < poissonPmf rho n :=
  (poissonPmf_def rho n).symm ▸ poissonMeasure_real_singleton_pos n hrho
private lemma poissonCdf_sub_eq_sum_Icc (rho : ℝ≥0) {uLo uHi : ℕ} (h : uLo < uHi) :
    poissonCdf rho ((uHi : ℝ) - 1) - poissonCdf rho ((uLo : ℝ) - 1) =
      ∑ x ∈ Finset.Icc uLo (uHi - 1), poissonPmf rho x := by
  rw [← show ((uHi - 1 : ℕ) : ℝ) = (uHi : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
    poissonCdf_natCast]
  rcases uLo with _ | k
  · rw [Nat.cast_zero, zero_sub, poissonCdf_def,
      MeasureTheory.Measure.cdf_map_natCast_of_neg Po(rho) (by norm_num), sub_zero]; rfl
  · rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring, poissonCdf_natCast,
      ← Finset.sum_sdiff_eq_sub (fun x hx ↦ by simp only [Finset.mem_Iic] at hx ⊢; omega)]
    congr 1; ext x; simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Icc]; omega
/-- Poisson CDF-difference identity over `busyLevelSet U B` when $U_B < U_{B+1}$. -/
theorem poissonCdf_sub_eq_sum_busyLevelSet (rho : ℝ≥0) {U : ℕ → ℕ} {B : ℕ} (h : U B < U (B + 1)) :
    poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1) =
      ∑ x ∈ busyLevelSet U B, poissonPmf rho x := by
  rw [busyLevelSet_def, poissonCdf_sub_eq_sum_Icc rho h]
/-- Positivity of $F(U_{B+1} - 1; \rho) - F(U_B - 1; \rho)$ when $\rho > 0$ and $U_B < U_{B+1}$. -/
theorem poissonCdf_sub_pos {rho : ℝ≥0} (hrho : 0 < rho) {U : ℕ → ℕ} {B : ℕ} (hU : U B < U (B + 1)) :
    0 < poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1) := by
  rw [poissonCdf_sub_eq_sum_busyLevelSet rho hU]
  exact Finset.sum_pos (fun x _ ↦ poissonPmf_pos hrho x)
    ⟨U B, (mem_busyLevelSet_iff hU).mpr ⟨le_rfl, hU⟩⟩
/-- Separation at $(\rho, \epsilon, L) = (30, 1/100, 100)$: `busyLevelSizePaper` is $0$ while
`busyLevelSizeCeil` is $1$. -/
theorem busyLevelSizePaper_thirty_counterexample :
    busyLevelSizePaper 30 (1 / 100) 100 = 0 ∧ busyLevelSizeCeil 30 (1 / 100) 100 = 1 := by
  have hexp30_lt : Real.exp 30 < (272 / 100 : ℝ) ^ 30 := by
    rw [show Real.exp 30 = Real.exp 1 ^ 30 by simp [← Real.exp_nat_mul]]
    exact pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le
      (by norm_num)
  have hq_lo_gt : (-1 / 2 : ℝ) < poissonQuantile 30 (1 / 200) := by
    rw [poissonQuantile_def, MeasureTheory.Measure.lt_quantile_iff Po(ℝ, 30) (by norm_num)
      (by norm_num), MeasureTheory.Measure.cdf_map_natCast_of_neg Po(30) (by norm_num)]; norm_num
  have hpmf30 : (1 / 200 : ℝ) < poissonPmf 30 30 := by
    rw [poissonPmf_eq_exp_mul_pow_div_factorial, NNReal.coe_ofNat, Real.exp_neg,
      lt_div_iff₀ (by positivity)]
    exact lt_of_lt_of_le (by norm_num [Nat.factorial]) (mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (by positivity) (Real.exp_pos 30)).mpr hexp30_lt.le) (by positivity))
  have hpmf29 : poissonPmf 30 29 = poissonPmf 30 30 := by
    rw [poissonPmf_eq_exp_mul_pow_div_factorial, poissonPmf_eq_exp_mul_pow_div_factorial,
      NNReal.coe_ofNat, mul_div_assoc, mul_div_assoc]; congr 1; norm_num [Nat.factorial]
  have hq_lo_le29 : poissonQuantile 30 (1 / 200) ≤ 29 := by
    rw [poissonQuantile_def, MeasureTheory.Measure.quantile_le_iff Po(ℝ, 30) (by norm_num)
      (by norm_num), ← poissonCdf_def, show (29 : ℝ) = ((29 : ℕ) : ℝ) by norm_num,
      poissonCdf_natCast]
    exact (hpmf29 ▸ hpmf30.le).trans
      (Finset.single_le_sum (fun x _ ↦ poissonPmf_nonneg 30 x) (by simp))
  have hq_hi_gt29 : 29 < poissonQuantile 30 (199 / 200) := by
    rw [poissonQuantile_def, MeasureTheory.Measure.lt_quantile_iff Po(ℝ, 30) (by norm_num)
      (by norm_num), ← poissonCdf_def]
    have hsplit := poissonCdf_sub_eq_sum_Icc 30 (show 30 < 31 by omega)
    rw [show ((31 : ℕ) : ℝ) - 1 = 30 by norm_num, show ((30 : ℕ) : ℝ) - 1 = 29 by norm_num,
      show 31 - 1 = 30 from rfl, Finset.Icc_self, Finset.sum_singleton] at hsplit
    linarith [(poissonCdf_def 30 30).symm ▸ ProbabilityTheory.cdf_le_one Po(ℝ, 30) 30]
  have hpois (r : ℝ≥0) : HasSum (poissonPmf r) 1 := by
    rw [funext (poissonPmf_eq_exp_mul_pow_div_factorial r)]; exact hasSum_one_poissonMeasure r
  have hq_hi_le99 : poissonQuantile 30 (199 / 200) ≤ 99 := by
    rw [poissonQuantile_def, MeasureTheory.Measure.quantile_le_iff Po(ℝ, 30) (by norm_num)
      (by norm_num), ← poissonCdf_def, show (99 : ℝ) = ((99 : ℕ) : ℝ) by norm_num,
      poissonCdf_natCast, show Finset.Iic 99 = Finset.range 100 by ext n; simp; omega]
    have htail := hasSum_le (fun m ↦ ?_) ((hasSum_nat_add_iff' 100).mpr (hpois 30))
      (((hasSum_nat_add_iff' 100).mpr (hpois 60)).mul_left (Real.exp 30 / 2 ^ 100))
    · have hsum60 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range 100) ↦ poissonPmf_nonneg 60 i
      have hexp_tail : Real.exp 30 / 2 ^ 100 < 1 / 200 :=
        (div_lt_div_of_pos_right hexp30_lt (by positivity)).trans (by norm_num)
      linarith [mul_le_of_le_one_right (show 0 ≤ Real.exp 30 / 2 ^ 100 by positivity)
        (by linarith : 1 - ∑ i ∈ Finset.range 100, poissonPmf 60 i ≤ 1)]
    · rw [poissonPmf_eq_exp_mul_pow_div_factorial, poissonPmf_eq_exp_mul_pow_div_factorial,
        NNReal.coe_ofNat, NNReal.coe_ofNat, show (Real.exp 30 / 2 ^ 100) *
          (Real.exp (-(60 : ℝ)) * (60 : ℝ) ^ (m + 100) / (Nat.factorial (m + 100) : ℝ)) =
          Real.exp (-(30 : ℝ)) * ((2 : ℝ) ^ m * (30 : ℝ) ^ (m + 100)) /
            (Nat.factorial (m + 100) : ℝ) by
          rw [show (60 : ℝ) ^ (m + 100) = (2 : ℝ) ^ m * (2 : ℝ) ^ 100 * (30 : ℝ) ^ (m + 100) by
            rw [show (60 : ℝ) = 2 * 30 by norm_num, mul_pow, pow_add, mul_assoc],
            ← show Real.exp 30 * Real.exp (-(60 : ℝ)) = Real.exp (-(30 : ℝ)) by
              rw [← Real.exp_add]; norm_num]; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) (Real.exp_pos _).le)
        (Nat.cast_nonneg _)
  exact busyLevelSizePaper_eq_zero_and_ceil_eq_one
    (by rw [show (1 : ℝ) - (1 / 100 : ℝ) / 2 = 199 / 200 by norm_num,
          show (1 / 100 : ℝ) / 2 = 1 / 200 by norm_num]; linarith)
    (by rw [show (1 : ℝ) - (1 / 100 : ℝ) / 2 = 199 / 200 by norm_num,
          show (1 / 100 : ℝ) / 2 = 1 / 200 by norm_num, Nat.cast_ofNat]; linarith)

/-- Conditional probability $\underline{p}(B)$ that the busy-server count lies at $U_B$. -/
def busyLowerBoundaryProb (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) : ℝ :=
  poissonPmf rho (U B) / (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1))
/-- Definitional equation for `busyLowerBoundaryProb`. -/
theorem busyLowerBoundaryProb_def (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) : busyLowerBoundaryProb rho U B =
    poissonPmf rho (U B) /
      (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1)) := by rfl
/-- Conditional probability $\overline{p}(B)$ that the busy-server count lies at $U_{B+1} - 1$. -/
def busyUpperBoundaryProb (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) : ℝ := poissonPmf rho (U (B + 1) - 1) /
  (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1))
/-- Definitional equation for `busyUpperBoundaryProb`. -/
theorem busyUpperBoundaryProb_def (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) : busyUpperBoundaryProb rho U B =
    poissonPmf rho (U (B + 1) - 1) /
      (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1)) := by rfl
/-- Conditional expected busy-server count $N_B$ within busy level $B$ under `Po(rho)`. -/
def busyMeanServers (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) : ℝ :=
  (1 / (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1))) *
    ∑ x ∈ busyLevelSet U B, (x : ℝ) * poissonPmf rho x
/-- Definitional equation for `busyMeanServers`. -/
theorem busyMeanServers_def (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) : busyMeanServers rho U B =
    (1 / (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1))) *
      ∑ x ∈ busyLevelSet U B, (x : ℝ) * poissonPmf rho x := by rfl
/-- Conditional busy-server expectation contribution $N_B^-$ on busy level $B$ excluding $U_B$. -/
def busyMeanServersExclLower (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) : ℝ :=
  (1 / (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1))) *
    ∑ x ∈ Finset.Icc (U B + 1) (U (B + 1) - 1), (x : ℝ) * poissonPmf rho x
/-- Definitional equation for `busyMeanServersExclLower`. -/
theorem busyMeanServersExclLower_def (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) :
    busyMeanServersExclLower rho U B =
      (1 / (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1))) *
        ∑ x ∈ Finset.Icc (U B + 1) (U (B + 1) - 1), (x : ℝ) * poissonPmf rho x := by rfl

section BusyProps
variable {rho : ℝ≥0} {U : ℕ → ℕ} {B : ℕ}
/-- Strict positivity of `busyLowerBoundaryProb` when $\rho > 0$ and $U_B < U_{B+1}$. -/
theorem busyLowerBoundaryProb_pos (hrho : 0 < rho) (hU : U B < U (B + 1)) :
    0 < busyLowerBoundaryProb rho U B := by
  exact div_pos (poissonPmf_pos hrho (U B)) (poissonCdf_sub_pos hrho hU)
/-- Upper bound $\underline{p}(B) \le 1$ when $\rho > 0$ and $U_B < U_{B+1}$. -/
theorem busyLowerBoundaryProb_le_one (hrho : 0 < rho) (hU : U B < U (B + 1)) :
    busyLowerBoundaryProb rho U B ≤ 1 := by
  rw [busyLowerBoundaryProb_def, div_le_one (poissonCdf_sub_pos hrho hU),
    poissonCdf_sub_eq_sum_busyLevelSet rho hU]
  exact Finset.single_le_sum (fun x _ ↦ poissonPmf_nonneg rho x)
    ((mem_busyLevelSet_iff hU).mpr ⟨le_rfl, hU⟩)
/-- Strict positivity of `busyUpperBoundaryProb` when $\rho > 0$ and $U_B < U_{B+1}$. -/
theorem busyUpperBoundaryProb_pos (hrho : 0 < rho) (hU : U B < U (B + 1)) :
    0 < busyUpperBoundaryProb rho U B := by
  exact div_pos (poissonPmf_pos hrho (U (B + 1) - 1)) (poissonCdf_sub_pos hrho hU)
/-- Upper bound $\overline{p}(B) \le 1$ when $\rho > 0$ and $U_B < U_{B+1}$. -/
theorem busyUpperBoundaryProb_le_one (hrho : 0 < rho) (hU : U B < U (B + 1)) :
    busyUpperBoundaryProb rho U B ≤ 1 := by
  rw [busyUpperBoundaryProb_def, div_le_one (poissonCdf_sub_pos hrho hU),
    poissonCdf_sub_eq_sum_busyLevelSet rho hU]
  exact Finset.single_le_sum (fun x _ ↦ poissonPmf_nonneg rho x)
    ((mem_busyLevelSet_iff hU).mpr ⟨by omega, by omega⟩)
/-- Lower bound $U_B \le N_B$ when $\rho > 0$ and $U_B < U_{B+1}$. -/
theorem le_busyMeanServers (hrho : 0 < rho) (hU : U B < U (B + 1)) :
    (U B : ℝ) ≤ busyMeanServers rho U B := by
  rw [busyMeanServers_def, one_div_mul_eq_div, le_div_iff₀ (poissonCdf_sub_pos hrho hU),
    poissonCdf_sub_eq_sum_busyLevelSet rho hU, Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast ((mem_busyLevelSet_iff hU).mp hx).1) (poissonPmf_nonneg rho x)
/-- Upper bound $N_B \le U_{B+1} - 1$ when $\rho > 0$ and $U_B < U_{B+1}$. -/
theorem busyMeanServers_le (hrho : 0 < rho) (hU : U B < U (B + 1)) :
    busyMeanServers rho U B ≤ ((U (B + 1) - 1 : ℕ) : ℝ) := by
  rw [busyMeanServers_def, one_div_mul_eq_div, div_le_iff₀ (poissonCdf_sub_pos hrho hU),
    poissonCdf_sub_eq_sum_busyLevelSet rho hU, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (poissonPmf_nonneg rho x)
  have hlt := ((mem_busyLevelSet_iff hU).mp hx).2; exact_mod_cast (by omega : x ≤ U (B + 1) - 1)
/-- Decomposition $N_B = U_B \underline{p}(B) + N_B^-$ when $U_B < U_{B+1}$. -/
theorem busyMeanServers_eq_add_exclLower (rho : ℝ≥0) (hU : U B < U (B + 1)) :
    busyMeanServers rho U B =
      (U B : ℝ) * busyLowerBoundaryProb rho U B + busyMeanServersExclLower rho U B := by
  rw [busyMeanServers_def, busyLowerBoundaryProb_def, busyMeanServersExclLower_def,
    show busyLevelSet U B = insert (U B) (Finset.Icc (U B + 1) (U (B + 1) - 1)) by
      rw [busyLevelSet_def]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]; ring
/-- Singleton-level evaluation $\underline{p}(B) = 1$ when $U_{B+1} = U_B + 1$ and $\rho > 0$. -/
theorem busyLowerBoundaryProb_of_succ_eq (hrho : 0 < rho) (hU : U (B + 1) = U B + 1) :
    busyLowerBoundaryProb rho U B = 1 := by
  rw [busyLowerBoundaryProb_def, poissonCdf_sub_eq_sum_busyLevelSet rho (by omega),
    busyLevelSet_def, hU, Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton,
    div_self (poissonPmf_pos hrho (U B)).ne']
/-- Singleton-level evaluation $\overline{p}(B) = 1$ when $U_{B+1} = U_B + 1$ and $\rho > 0$. -/
theorem busyUpperBoundaryProb_of_succ_eq (hrho : 0 < rho) (hU : U (B + 1) = U B + 1) :
    busyUpperBoundaryProb rho U B = 1 := by
  rw [busyUpperBoundaryProb_def, poissonCdf_sub_eq_sum_busyLevelSet rho (by omega),
    busyLevelSet_def, hU, Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton,
    div_self (poissonPmf_pos hrho (U B)).ne']
/-- Singleton-level evaluation $N_B^- = 0$ when $U_{B+1} = U_B + 1$. -/
theorem busyMeanServersExclLower_of_succ_eq (rho : ℝ≥0) (hU : U (B + 1) = U B + 1) :
    busyMeanServersExclLower rho U B = 0 := by
  rw [busyMeanServersExclLower_def, hU, Nat.add_sub_cancel,
    show Finset.Icc (U B + 1) (U B) = ∅ by simp, Finset.sum_empty, mul_zero]
/-- Singleton-level evaluation $N_B = U_B$ when $U_{B+1} = U_B + 1$ and $\rho > 0$. -/
theorem busyMeanServers_of_succ_eq (hrho : 0 < rho) (hU : U (B + 1) = U B + 1) :
    busyMeanServers rho U B = (U B : ℝ) := by
  rw [busyMeanServers_eq_add_exclLower rho (by omega), busyLowerBoundaryProb_of_succ_eq hrho hU,
    busyMeanServersExclLower_of_succ_eq rho hU, mul_one, add_zero]
/-- Meta-state conditional rate-averaging identity over $b \in \{U_B, \ldots, U_{B+1} - 1\}$. -/
theorem sum_busyLevelSet_condProb_mul_rate (hrho : 0 < rho) (hU : U B < U (B + 1))
    (mu gam A KI : ℝ) : ∑ b ∈ busyLevelSet U B, (poissonPmf rho b /
      (poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1))) *
        (mu * (b : ℝ) + gam * max A 0 * KI) =
      mu * busyMeanServers rho U B + gam * max A 0 * KI := by
  set D := poissonCdf rho ((U (B + 1) : ℝ) - 1) - poissonCdf rho ((U B : ℝ) - 1)
  rw [Finset.sum_congr rfl (fun b _ ↦ show (poissonPmf rho b / D) *
      (mu * (b : ℝ) + gam * max A 0 * KI) = mu * ((1 / D) * ((b : ℝ) * poissonPmf rho b)) +
        (gam * max A 0 * KI / D) * poissonPmf rho b by ring),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← busyMeanServers_def, ← poissonCdf_sub_eq_sum_busyLevelSet rho hU,
    div_mul_cancel₀ _ (poissonCdf_sub_pos hrho hU).ne']
end BusyProps
private lemma poissonCdf_sub_nonneg_of_le (rho : ℝ≥0) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ poissonCdf rho ((b : ℝ) - 1) - poissonCdf rho ((a : ℝ) - 1) := by
  rw [poissonCdf_def, poissonCdf_def, sub_nonneg]
  exact (ProbabilityTheory.monotone_cdf Po(ℝ, rho)) (sub_le_sub_right (by exact_mod_cast hab) 1)
/-- Nonnegativity of `busyMeanServers` for all parameters. -/
theorem busyMeanServers_nonneg (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) : 0 ≤ busyMeanServers rho U B := by
  rw [busyMeanServers_def]; by_cases hU : U B ≤ U (B + 1)
  · exact mul_nonneg (one_div_nonneg.mpr (poissonCdf_sub_nonneg_of_le rho hU))
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (Nat.cast_nonneg x) (poissonPmf_nonneg rho x))
  · rw [show busyLevelSet U B = ∅ by rw [busyLevelSet_def, Finset.Icc_eq_empty_iff]; omega,
      Finset.sum_empty, mul_zero]
/-- Nonnegativity of `busyMeanServersExclLower` for all parameters. -/
theorem busyMeanServersExclLower_nonneg (rho : ℝ≥0) (U : ℕ → ℕ) (B : ℕ) :
    0 ≤ busyMeanServersExclLower rho U B := by
  rw [busyMeanServersExclLower_def]; by_cases hU : U B ≤ U (B + 1)
  · exact mul_nonneg (one_div_nonneg.mpr (poissonCdf_sub_nonneg_of_le rho hU))
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (Nat.cast_nonneg x) (poissonPmf_nonneg rho x))
  · rw [show Finset.Icc (U B + 1) (U (B + 1) - 1) = ∅ by rw [Finset.Icc_eq_empty_iff]; omega,
      Finset.sum_empty, mul_zero]

/-! ### Meta-State Birth-Death Chain, I/W Level Boundary Probabilities, and Mean Value -/
/-- Meta-state birth-to-death traffic ratio $\eta(S, A)$. -/
def levelTrafficRatio (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℝ) (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  (mu * busyMeanServers rho U S.1.toNat + max A 0 * KI * gam) / lam
/-- Definitional equation for `levelTrafficRatio`. -/
theorem levelTrafficRatio_def (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℝ) (S : ℤ × ℤ)
    (A : ℝ) : levelTrafficRatio lam mu gam rho U KI S A =
      (mu * busyMeanServers rho U S.1.toNat + max A 0 * KI * gam) / lam := by rfl
/-- `levelTrafficRatio` depends on $A$ only through $A^+ = \max(A, 0)$. -/
theorem levelTrafficRatio_eq_of_max_zero (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℝ)
    (S : ℤ × ℤ) (A : ℝ) : levelTrafficRatio lam mu gam rho U KI S A =
      levelTrafficRatio lam mu gam rho U KI S (max A 0) := by
  rw [levelTrafficRatio_def, levelTrafficRatio_def, max_eq_left (le_max_right A 0)]
/-- Nonnegativity of `levelTrafficRatio` for nonnegative rates and level width. -/
theorem levelTrafficRatio_nonneg {lam mu gam : ℝ} (rho : ℝ≥0) (U : ℕ → ℕ) {KI : ℝ} (S : ℤ × ℤ)
    (A : ℝ) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hKI : 0 ≤ KI) :
    0 ≤ levelTrafficRatio lam mu gam rho U KI S A := by
  rw [levelTrafficRatio_def]; have := busyMeanServers_nonneg rho U S.1.toNat; positivity
/-- Finite reflecting birth-death transition rate kernel on `iwLevelSet KI I`. -/
def metaBirthDeathRate (birthRate deathRate : ℝ) (KI : ℕ) (I : ℤ)
    (x y : {i : ℤ // i ∈ iwLevelSet KI I}) : ℝ :=
  if y.1 = x.1 + 1 then birthRate else if y.1 = x.1 - 1 then deathRate else 0
/-- Definitional equation for `metaBirthDeathRate`. -/
theorem metaBirthDeathRate_def (birthRate deathRate : ℝ) (KI : ℕ) (I : ℤ)
    (x y : {i : ℤ // i ∈ iwLevelSet KI I}) : metaBirthDeathRate birthRate deathRate KI I x y =
      if y.1 = x.1 + 1 then birthRate else if y.1 = x.1 - 1 then deathRate else 0 := by rfl
private lemma mem_iwLevelSet_iff' {KI : ℕ} {I i : ℤ} :
    i ∈ iwLevelSet KI I ↔ I * (KI : ℤ) ≤ i ∧ i < I * (KI : ℤ) + (KI : ℤ) := by
  rw [mem_iwLevelSet_iff, add_one_mul]; omega
private def metaEdgeFlux (birthRate deathRate : ℝ) (KI : ℕ) (I : ℤ)
    (P : {i : ℤ // i ∈ iwLevelSet KI I} → ℝ) (k : ℤ) : ℝ :=
  if hk : k ∈ iwLevelSet KI I ∧ k + 1 ∈ iwLevelSet KI I then
    deathRate * P ⟨k + 1, hk.2⟩ - birthRate * P ⟨k, hk.1⟩ else 0
private lemma sum_subtype_eq_single_int {W : Finset ℤ} (f : {i : ℤ // i ∈ W} → ℝ) (k : ℤ) :
    (∑ s : {i : ℤ // i ∈ W}, if s.1 = k then f s else 0) = if hk : k ∈ W then f ⟨k, hk⟩ else 0 := by
  by_cases hk : k ∈ W <;> simp only [hk, ↓reduceDIte]
  · refine (Finset.sum_eq_single ⟨k, hk⟩ (fun s _ hs ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans (by simp)
    simp only [show s.1 ≠ k from fun hval ↦ hs (Subtype.ext hval), ↓reduceIte]
  · exact Finset.sum_eq_zero fun s _ ↦ by
      simp only [show s.1 ≠ k from fun hval ↦ hk (hval ▸ s.2), ↓reduceIte]
private lemma erase_sum_ite {W : Finset ℤ} (t : {i : ℤ // i ∈ W}) (a b : {i : ℤ // i ∈ W} → ℝ) :
    ∑ s ∈ Finset.univ.erase t, (if s.1 = t.1 + 1 then a s else if s.1 = t.1 - 1 then b s else 0) =
      (if hp : t.1 + 1 ∈ W then a ⟨t.1 + 1, hp⟩ else 0) +
        if hm : t.1 - 1 ∈ W then b ⟨t.1 - 1, hm⟩ else 0 := by
  have hsum := Finset.add_sum_erase Finset.univ (fun s : {i : ℤ // i ∈ W} ↦
    if s.1 = t.1 + 1 then a s else if s.1 = t.1 - 1 then b s else 0) (Finset.mem_univ t)
  simp only [show t.1 ≠ t.1 + 1 by omega, show t.1 ≠ t.1 - 1 by omega, ↓reduceIte, zero_add] at hsum
  rw [hsum]; have hsplit (s : {i : ℤ // i ∈ W}) :
      (if s.1 = t.1 + 1 then a s else if s.1 = t.1 - 1 then b s else 0) =
        (if s.1 = t.1 + 1 then a s else 0) + (if s.1 = t.1 - 1 then b s else 0) := by
    split_ifs <;> first | omega | ring
  simp_rw [hsplit, Finset.sum_add_distrib, sum_subtype_eq_single_int]
private lemma incoming_sub_outgoing_eq_flux_diff (birthRate deathRate : ℝ) (KI : ℕ) (I : ℤ)
    (P : {i : ℤ // i ∈ iwLevelSet KI I} → ℝ) (t : {i : ℤ // i ∈ iwLevelSet KI I}) :
    (∑ s ∈ Finset.univ.erase t, P s * metaBirthDeathRate birthRate deathRate KI I s t) -
        P t * ProbabilityTheory.outgoingRate (metaBirthDeathRate birthRate deathRate KI I) t =
      metaEdgeFlux birthRate deathRate KI I P t.1 -
        metaEdgeFlux birthRate deathRate KI I P (t.1 - 1) := by
  rw [ProbabilityTheory.outgoingRate_def, Finset.sum_congr rfl (fun s _ ↦ show
      P s * metaBirthDeathRate birthRate deathRate KI I s t =
        if s.1 = t.1 + 1 then P s * deathRate else if s.1 = t.1 - 1 then P s * birthRate else 0 by
      rw [metaBirthDeathRate_def]; split_ifs <;> first | omega | ring),
    erase_sum_ite, Finset.sum_congr rfl (fun s _ ↦ metaBirthDeathRate_def birthRate deathRate
      KI I t s), erase_sum_ite]; simp only [metaEdgeFlux, sub_add_cancel]
  by_cases hp : t.1 + 1 ∈ iwLevelSet KI I <;> by_cases hm : t.1 - 1 ∈ iwLevelSet KI I <;>
    simp only [t.2, hp, hm, and_self, and_false, false_and, ↓reduceDIte] <;> ring
/-- Equivalence between CTMC global balance for `metaBirthDeathRate` and the two-term detailed
balance recursion. -/
theorem isCTMCGlobalBalance_metaBirthDeathRate_iff (birthRate deathRate : ℝ) (KI : ℕ) (I : ℤ)
    (P : {i : ℤ // i ∈ iwLevelSet KI I} → ℝ) :
    ProbabilityTheory.IsCTMCGlobalBalance (metaBirthDeathRate birthRate deathRate KI I) P ↔
      ProbabilityTheory.IsProbWeight P ∧ ∀ (i : ℤ) (h0 : i ∈ iwLevelSet KI I)
        (h1 : i + 1 ∈ iwLevelSet KI I), deathRate * P ⟨i + 1, h1⟩ = birthRate * P ⟨i, h0⟩ := by
  rw [ProbabilityTheory.isCTMCGlobalBalance_iff]
  refine and_congr_right fun _ ↦ ⟨fun hbal i h0 h1 ↦ ?_, fun hrec t ↦ ?_⟩
  · have hstep (k : ℤ) (hk : k ∈ iwLevelSet KI I) : metaEdgeFlux birthRate deathRate KI I P k =
        metaEdgeFlux birthRate deathRate KI I P (k - 1) := by
      linarith [incoming_sub_outgoing_eq_flux_diff birthRate deathRate KI I P ⟨k, hk⟩, hbal ⟨k, hk⟩]
    have hzero (m : ℕ) (hm : I * (KI : ℤ) + (m : ℤ) ∈ iwLevelSet KI I) :
        metaEdgeFlux birthRate deathRate KI I P (I * (KI : ℤ) + (m : ℤ)) = 0 := by
      induction m with
      | zero => simp only [Nat.cast_zero, add_zero] at hm ⊢; rw [hstep _ hm]
                simp only [metaEdgeFlux, show I * (KI : ℤ) - 1 ∉ iwLevelSet KI I by
                  rw [mem_iwLevelSet_iff']; omega, false_and, ↓reduceDIte]
      | succ n ih =>
        rw [hstep _ hm, show I * (KI : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 = I * (KI : ℤ) + (n : ℤ) by
          push_cast; ring, ih (by rw [mem_iwLevelSet_iff'] at hm ⊢; omega)]
    have hi_lo := (mem_iwLevelSet_iff.mp h0).1
    have hi_eq : I * (KI : ℤ) + ((i - I * (KI : ℤ)).toNat : ℤ) = i := by omega
    have hfi := hzero (i - I * (KI : ℤ)).toNat (by rwa [hi_eq])
    rw [hi_eq] at hfi; simp only [metaEdgeFlux, h0, h1, and_self, ↓reduceDIte] at hfi; linarith
  · have hdiff := incoming_sub_outgoing_eq_flux_diff birthRate deathRate KI I P t
    have hflux0 (k : ℤ) : metaEdgeFlux birthRate deathRate KI I P k = 0 := by
      dsimp only [metaEdgeFlux]; split_ifs with hk
      · exact sub_eq_zero.mpr (hrec k hk.1 hk.2)
      · rfl
    rw [hflux0, hflux0, sub_self] at hdiff; linarith
/-- Conditional lower-boundary probability $\underline{u}(S, A)$ of I/W level $I$. -/
def iwLowerBoundaryProb (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  let eta := levelTrafficRatio lam mu gam rho U (KI : ℝ) S A
  if eta = 1 then (KI : ℝ)⁻¹ else (1 - eta) / (1 - eta ^ KI)
/-- Definitional equation for `iwLowerBoundaryProb`. -/
theorem iwLowerBoundaryProb_def (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ)
    (A : ℝ) : iwLowerBoundaryProb lam mu gam rho U KI S A =
      if levelTrafficRatio lam mu gam rho U (KI : ℝ) S A = 1 then (KI : ℝ)⁻¹
      else (1 - levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) /
        (1 - levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ KI) := by rfl
/-- Conditional upper-boundary probability $\overline{u}(S, A)$ of I/W level $I$. -/
def iwUpperBoundaryProb (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  let eta := levelTrafficRatio lam mu gam rho U (KI : ℝ) S A
  if eta = 1 then (KI : ℝ)⁻¹ else eta ^ (KI - 1) * ((1 - eta) / (1 - eta ^ KI))
/-- Definitional equation for `iwUpperBoundaryProb`. -/
theorem iwUpperBoundaryProb_def (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ)
    (A : ℝ) : iwUpperBoundaryProb lam mu gam rho U KI S A =
      if levelTrafficRatio lam mu gam rho U (KI : ℝ) S A = 1 then (KI : ℝ)⁻¹
      else levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ (KI - 1) *
        ((1 - levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) /
          (1 - levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ KI)) := by rfl
/-- Conditional meta-state probability $P(i \mid S, A)$ on `iwLevelSet KI S.2`. -/
def iwConditionalProb (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ)
    (i : ℤ) : ℝ := if i ∈ iwLevelSet KI S.2 then iwLowerBoundaryProb lam mu gam rho U KI S A *
  levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ (i - S.2 * (KI : ℤ)).toNat else 0
/-- Definitional equation for `iwConditionalProb`. -/
theorem iwConditionalProb_def (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ)
    (A : ℝ) (i : ℤ) : iwConditionalProb lam mu gam rho U KI S A i =
      if i ∈ iwLevelSet KI S.2 then iwLowerBoundaryProb lam mu gam rho U KI S A *
    levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ (i - S.2 * (KI : ℤ)).toNat else 0 := by rfl
/-- Conditional expected value $\overline{I}(S, A)$ of the I/W component on `iwLevelSet KI S.2`. -/
def iwMeanValue (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  ∑ i ∈ iwLevelSet KI S.2, (i : ℝ) * iwConditionalProb lam mu gam rho U KI S A i
/-- Definitional equation for `iwMeanValue`. -/
theorem iwMeanValue_def (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ) :
    iwMeanValue lam mu gam rho U KI S A =
      ∑ i ∈ iwLevelSet KI S.2, (i : ℝ) * iwConditionalProb lam mu gam rho U KI S A i := by rfl
/-- Unified relation $\overline{u}(S, A) = \eta(S, A)^{K_{\mathrm{I}} - 1} \underline{u}(S, A)$. -/
theorem iwUpperBoundaryProb_eq_pow_mul_iwLowerBoundaryProb (lam mu gam : ℝ) (rho : ℝ≥0)
    (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ) : iwUpperBoundaryProb lam mu gam rho U KI S A =
      levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ (KI - 1) *
        iwLowerBoundaryProb lam mu gam rho U KI S A := by
  rw [iwUpperBoundaryProb_def, iwLowerBoundaryProb_def]; split_ifs with h <;> simp [h]
/-- At $K_{\mathrm{I}} = 1$, `iwLowerBoundaryProb` equals $1$. -/
@[simp] theorem iwLowerBoundaryProb_one (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (S : ℤ × ℤ)
    (A : ℝ) : iwLowerBoundaryProb lam mu gam rho U 1 S A = 1 := by
  rw [iwLowerBoundaryProb_def]; split_ifs with h
  · norm_num
  · rw [pow_one, div_self (sub_ne_zero.mpr (Ne.symm h))]
/-- At $K_{\mathrm{I}} = 1$, `iwUpperBoundaryProb` equals $1$. -/
@[simp] theorem iwUpperBoundaryProb_one (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (S : ℤ × ℤ)
    (A : ℝ) : iwUpperBoundaryProb lam mu gam rho U 1 S A = 1 := by
  rw [iwUpperBoundaryProb_eq_pow_mul_iwLowerBoundaryProb, Nat.sub_self, pow_zero, one_mul,
    iwLowerBoundaryProb_one]
/-- Factored form of `iwMeanValue` pulling out `iwLowerBoundaryProb`. -/
theorem iwMeanValue_eq_lowerBoundaryProb_mul_sum (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ)
    (KI : ℕ) (S : ℤ × ℤ) (A : ℝ) : iwMeanValue lam mu gam rho U KI S A =
      iwLowerBoundaryProb lam mu gam rho U KI S A * ∑ i ∈ iwLevelSet KI S.2,
        (i : ℝ) * levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ (i - (KI : ℤ) * S.2).toNat := by
  rw [iwMeanValue_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [iwConditionalProb_def]; simp only [hi, ↓reduceIte]; rw [mul_comm (KI : ℤ) S.2]; ring
/-- At unit I/W level width $K_{\mathrm{I}} = 1$, `iwMeanValue` equals $I$. -/
@[simp] theorem iwMeanValue_one (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (S : ℤ × ℤ) (A : ℝ) :
    iwMeanValue lam mu gam rho U 1 S A = (S.2 : ℝ) := by
  have hset : iwLevelSet 1 S.2 = {S.2} := by
    rw [iwLevelSet_def]; ext i; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [iwMeanValue_def, hset, Finset.sum_singleton, iwConditionalProb_def, hset]
  simp [iwLowerBoundaryProb_one]
/-- Lower-boundary membership in `iwLevelSet KI I` when $K_{\mathrm{I}} \ge 1$. -/
theorem lower_mem_iwLevelSet {KI : ℕ} (hKI : 1 ≤ KI) (I : ℤ) :
    I * (KI : ℤ) ∈ iwLevelSet KI I := by rw [mem_iwLevelSet_iff']; omega
/-- Upper-boundary membership in `iwLevelSet KI I` when $K_{\mathrm{I}} \ge 1$. -/
theorem upper_mem_iwLevelSet {KI : ℕ} (hKI : 1 ≤ KI) (I : ℤ) :
    (I + 1) * (KI : ℤ) - 1 ∈ iwLevelSet KI I := by rw [mem_iwLevelSet_iff', add_one_mul]; omega

section IWProps
variable {lam mu gam : ℝ} {rho : ℝ≥0} {U : ℕ → ℕ} {KI : ℕ} {S : ℤ × ℤ} {A : ℝ}
/-- Evaluation of `iwLowerBoundaryProb` when $\eta(S, A) \ne 1$. -/
theorem iwLowerBoundaryProb_of_ne_one (h : levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ≠ 1) :
    iwLowerBoundaryProb lam mu gam rho U KI S A =
      (1 - levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) /
        (1 - levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ KI) := by
  rw [iwLowerBoundaryProb_def]; simp only [h, ↓reduceIte]
/-- Evaluation of `iwUpperBoundaryProb` when $\eta(S, A) \ne 1$. -/
theorem iwUpperBoundaryProb_of_ne_one (h : levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ≠ 1) :
    iwUpperBoundaryProb lam mu gam rho U KI S A =
      levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ (KI - 1) *
        ((1 - levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) /
          (1 - levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ KI)) := by
  rw [iwUpperBoundaryProb_def]; simp only [h, ↓reduceIte]
/-- Evaluation of `iwLowerBoundaryProb` when $\eta(S, A) = 1$. -/
theorem iwLowerBoundaryProb_of_eq_one (h : levelTrafficRatio lam mu gam rho U (KI : ℝ) S A = 1) :
    iwLowerBoundaryProb lam mu gam rho U KI S A = (KI : ℝ)⁻¹ := by
  rw [iwLowerBoundaryProb_def]; simp only [h, ↓reduceIte]
/-- Evaluation of `iwUpperBoundaryProb` when $\eta(S, A) = 1$. -/
theorem iwUpperBoundaryProb_of_eq_one (h : levelTrafficRatio lam mu gam rho U (KI : ℝ) S A = 1) :
    iwUpperBoundaryProb lam mu gam rho U KI S A = (KI : ℝ)⁻¹ := by
  rw [iwUpperBoundaryProb_def]; simp only [h, ↓reduceIte]
private lemma iwLowerBoundaryProb_mul_geom_sum (hKI : 1 ≤ KI)
    (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) :
    iwLowerBoundaryProb lam mu gam rho U KI S A *
      ∑ k ∈ Finset.range KI, levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ k = 1 := by
  rw [iwLowerBoundaryProb_def]; set eta := levelTrafficRatio lam mu gam rho U (KI : ℝ) S A
  split_ifs with h
  · rw [h]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  · rw [geom_sum_eq h KI, show (eta ^ KI - 1) / (eta - 1) = (1 - eta ^ KI) / (1 - eta) by
      rw [← neg_div_neg_eq (eta ^ KI - 1) (eta - 1)]; ring_nf]
    have hpow_ne : 1 - eta ^ KI ≠ 0 := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ heta hlt (by omega)))
      · exact sub_ne_zero.mpr (ne_of_lt (one_lt_pow₀ hgt (by omega)))
    rw [div_mul_div_comm, mul_comm (1 - eta) (1 - eta ^ KI),
      div_self (mul_ne_zero hpow_ne (sub_ne_zero.mpr (Ne.symm h)))]
/-- Positivity of `iwLowerBoundaryProb` for $K_{\mathrm{I}} \ge 1$ and $\eta(S, A) \ge 0$. -/
theorem iwLowerBoundaryProb_pos (hKI : 1 ≤ KI)
    (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) :
    0 < iwLowerBoundaryProb lam mu gam rho U KI S A := by
  rw [iwLowerBoundaryProb_def]; set eta := levelTrafficRatio lam mu gam rho U (KI : ℝ) S A
  split_ifs with h
  · positivity
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr (pow_lt_one₀ heta hlt (by omega)))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr (one_lt_pow₀ hgt (by omega)))
/-- Upper bound $\underline{u}(S, A) \le 1$ for $K_{\mathrm{I}} \ge 1$ and $\eta(S, A) \ge 0$. -/
theorem iwLowerBoundaryProb_le_one (hKI : 1 ≤ KI)
    (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) :
    iwLowerBoundaryProb lam mu gam rho U KI S A ≤ 1 := by
  have hsum := iwLowerBoundaryProb_mul_geom_sum hKI heta
  have h1le : (1 : ℝ) ≤
      ∑ k ∈ Finset.range KI, levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ k := by
    simpa only [pow_zero] using Finset.single_le_sum (fun k _ ↦ pow_nonneg heta k)
      (Finset.mem_range.mpr (by omega : 0 < KI))
  nlinarith [(iwLowerBoundaryProb_pos hKI heta).le]
/-- Nonnegativity of `iwUpperBoundaryProb` for $K_{\mathrm{I}} \ge 1$ and $\eta(S, A) \ge 0$. -/
theorem iwUpperBoundaryProb_nonneg (hKI : 1 ≤ KI)
    (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) :
    0 ≤ iwUpperBoundaryProb lam mu gam rho U KI S A := by
  rw [iwUpperBoundaryProb_eq_pow_mul_iwLowerBoundaryProb]
  exact mul_nonneg (pow_nonneg heta _) (iwLowerBoundaryProb_pos hKI heta).le
/-- Upper bound $\overline{u}(S, A) \le 1$ for $K_{\mathrm{I}} \ge 1$ and $\eta(S, A) \ge 0$. -/
theorem iwUpperBoundaryProb_le_one (hKI : 1 ≤ KI)
    (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) :
    iwUpperBoundaryProb lam mu gam rho U KI S A ≤ 1 := by
  rw [iwUpperBoundaryProb_eq_pow_mul_iwLowerBoundaryProb]
  have hsum := iwLowerBoundaryProb_mul_geom_sum hKI heta
  have hterm : levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ (KI - 1) ≤
      ∑ k ∈ Finset.range KI, levelTrafficRatio lam mu gam rho U (KI : ℝ) S A ^ k :=
    Finset.single_le_sum (fun k _ ↦ pow_nonneg heta k) (Finset.mem_range.mpr (by omega))
  nlinarith [(iwLowerBoundaryProb_pos hKI heta).le]
private lemma sum_iwLevelSet_eq_sum_range (KI : ℕ) (I : ℤ) (g : ℤ → ℝ) :
    ∑ i ∈ iwLevelSet KI I, g i = ∑ k ∈ Finset.range KI, g (I * (KI : ℤ) + (k : ℤ)) := by
  refine Finset.sum_bij (fun i _ ↦ (i - I * (KI : ℤ)).toNat)
    (fun i hi ↦ by rw [mem_iwLevelSet_iff'] at hi; rw [Finset.mem_range]; omega)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [mem_iwLevelSet_iff'] at hi₁ hi₂; omega)
    (fun k hk ↦ ⟨I * (KI : ℤ) + (k : ℤ),
      by rw [Finset.mem_range] at hk; rw [mem_iwLevelSet_iff']; omega, by omega⟩)
    (fun i hi ↦ by rw [mem_iwLevelSet_iff'] at hi; congr 1; omega)
/-- `iwConditionalProb` sums to $1$ on `iwLevelSet KI S.2` for $K_{\mathrm{I}} \ge 1$ and
$\eta(S, A) \ge 0$. -/
theorem sum_iwLevelSet_iwConditionalProb (hKI : 1 ≤ KI)
    (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) :
    ∑ i ∈ iwLevelSet KI S.2, iwConditionalProb lam mu gam rho U KI S A i = 1 := by
  rw [sum_iwLevelSet_eq_sum_range, ← iwLowerBoundaryProb_mul_geom_sum hKI heta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmem : S.2 * (KI : ℤ) + (k : ℤ) ∈ iwLevelSet KI S.2 := by
    rw [Finset.mem_range] at hk; rw [mem_iwLevelSet_iff']; omega
  rw [iwConditionalProb_def]; simp only [hmem, ↓reduceIte, add_sub_cancel_left, Int.toNat_natCast]
/-- `iwConditionalProb` satisfies CTMC global balance for `metaBirthDeathRate`. -/
theorem isCTMCGlobalBalance_iwConditionalProb (hKI : 1 ≤ KI) (S : ℤ × ℤ) (A : ℝ) (hlam : 0 < lam)
    (hbirth : 0 ≤ mu * busyMeanServers rho U S.1.toNat + max A 0 * (KI : ℝ) * gam) :
    ProbabilityTheory.IsCTMCGlobalBalance
      (metaBirthDeathRate (mu * busyMeanServers rho U S.1.toNat + max A 0 * (KI : ℝ) * gam)
        lam KI S.2) (fun x ↦ iwConditionalProb lam mu gam rho U KI S A x.1) := by
  have heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A :=
    (levelTrafficRatio_def lam mu gam rho U (KI : ℝ) S A).symm ▸ div_nonneg hbirth hlam.le
  rw [isCTMCGlobalBalance_metaBirthDeathRate_iff, ProbabilityTheory.isProbWeight_iff]
  refine ⟨⟨fun x ↦ ?_, ?_⟩, fun i h0 h1 ↦ ?_⟩
  · rw [iwConditionalProb_def]; simp only [x.2, ↓reduceIte]
    exact mul_nonneg (iwLowerBoundaryProb_pos hKI heta).le (pow_nonneg heta _)
  · rw [Finset.univ_eq_attach, Finset.sum_attach _ (iwConditionalProb lam mu gam rho U KI S A)]
    exact sum_iwLevelSet_iwConditionalProb hKI heta
  · rw [iwConditionalProb_def, iwConditionalProb_def]; simp only [h0, h1, ↓reduceIte]
    have hlo := (mem_iwLevelSet_iff.mp h0).1
    rw [show (i + 1 - S.2 * (KI : ℤ)).toNat = (i - S.2 * (KI : ℤ)).toNat + 1 by omega,
      pow_succ, levelTrafficRatio_def]; field_simp [hlam.ne']
/-- Stationary uniqueness and boundary probability derivation for the meta-state birth-death chain:
any distribution $P$ on `iwLevelSet KI S.2` satisfying CTMC global balance equals
`iwConditionalProb`, with boundary values `iwLowerBoundaryProb` and `iwUpperBoundaryProb`. -/
theorem eq_iwLowerBoundaryProb_and_iwUpperBoundaryProb_of_balance (hKI : 1 ≤ KI) (hlam : 0 < lam)
    {P : {i : ℤ // i ∈ iwLevelSet KI S.2} → ℝ}
    (hbal : ProbabilityTheory.IsCTMCGlobalBalance
      (metaBirthDeathRate (mu * busyMeanServers rho U S.1.toNat + max A 0 * (KI : ℝ) * gam)
        lam KI S.2) P) :
    (∀ x : {i : ℤ // i ∈ iwLevelSet KI S.2}, P x = iwConditionalProb lam mu gam rho U KI S A x.1) ∧
      P ⟨S.2 * (KI : ℤ), lower_mem_iwLevelSet hKI S.2⟩ =
        iwLowerBoundaryProb lam mu gam rho U KI S A ∧
      P ⟨(S.2 + 1) * (KI : ℤ) - 1, upper_mem_iwLevelSet hKI S.2⟩ =
        iwUpperBoundaryProb lam mu gam rho U KI S A := by
  rw [isCTMCGlobalBalance_metaBirthDeathRate_iff, ProbabilityTheory.isProbWeight_iff] at hbal
  rcases hbal with ⟨⟨hP_nonneg, hP_sum⟩, hrec⟩
  set eta := levelTrafficRatio lam mu gam rho U (KI : ℝ) S A
  let x0 : {i : ℤ // i ∈ iwLevelSet KI S.2} := ⟨S.2 * (KI : ℤ), lower_mem_iwLevelSet hKI S.2⟩
  have hgeom (k : ℕ) (hk : S.2 * (KI : ℤ) + (k : ℤ) ∈ iwLevelSet KI S.2) :
      P ⟨S.2 * (KI : ℤ) + (k : ℤ), hk⟩ = P x0 * eta ^ k := by
    induction k with
    | zero =>
      rw [show (⟨S.2 * (KI : ℤ) + ((0 : ℕ) : ℤ), hk⟩ : {i : ℤ // i ∈ iwLevelSet KI S.2}) = x0 from
        Subtype.ext (by simp [x0]), pow_zero, mul_one]
    | succ n ih =>
      have hprev : S.2 * (KI : ℤ) + (n : ℤ) ∈ iwLevelSet KI S.2 := by
        rw [mem_iwLevelSet_iff'] at hk ⊢; omega
      have hsucc : S.2 * (KI : ℤ) + ((n + 1 : ℕ) : ℤ) = (S.2 * (KI : ℤ) + (n : ℤ)) + 1 := by
        push_cast; ring
      have hk' : (S.2 * (KI : ℤ) + (n : ℤ)) + 1 ∈ iwLevelSet KI S.2 := hsucc ▸ hk
      rw [show (⟨S.2 * (KI : ℤ) + ((n + 1 : ℕ) : ℤ), hk⟩ : {i : ℤ // i ∈ iwLevelSet KI S.2}) =
          ⟨(S.2 * (KI : ℤ) + (n : ℤ)) + 1, hk'⟩ from Subtype.ext hsucc,
        ← mul_right_inj' hlam.ne', hrec _ hprev hk', ih hprev, pow_succ]
      simp only [eta, levelTrafficRatio_def]; field_simp [hlam.ne']
  have hP_x0 (x : {i : ℤ // i ∈ iwLevelSet KI S.2}) :
      P x = P x0 * eta ^ (x.1 - S.2 * (KI : ℤ)).toNat := by
    have hlo := (mem_iwLevelSet_iff.mp x.2).1; set k := (x.1 - S.2 * (KI : ℤ)).toNat
    have hxk : S.2 * (KI : ℤ) + (k : ℤ) = x.1 := by omega
    exact (congrArg P (Subtype.ext hxk.symm)).trans (hgeom k (hxk ▸ x.2))
  have hsum_eq : P x0 * ∑ k ∈ Finset.range KI, eta ^ k = 1 := by
    rw [Finset.mul_sum, ← hP_sum, Finset.univ_eq_attach, Finset.sum_congr rfl (fun x _ ↦ hP_x0 x),
      Finset.sum_attach (iwLevelSet KI S.2) (fun i ↦ P x0 * eta ^ (i - S.2 * (KI : ℤ)).toNat),
      sum_iwLevelSet_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [add_sub_cancel_left, Int.toNat_natCast]
  have hPx0_eq : P x0 = iwLowerBoundaryProb lam mu gam rho U KI S A := by
    rcases eq_or_lt_of_le hKI with rfl | hKI2
    · simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hsum_eq
      rw [hsum_eq, iwLowerBoundaryProb_one]
    · have hPx0_pos : 0 < P x0 := lt_of_le_of_ne (hP_nonneg x0)
        fun h0 ↦ by rw [← h0, zero_mul] at hsum_eq; norm_num at hsum_eq
      have hmem1 : S.2 * (KI : ℤ) + ((1 : ℕ) : ℤ) ∈ iwLevelSet KI S.2 := by
        rw [mem_iwLevelSet_iff']; omega
      have hP1 := hP_nonneg ⟨S.2 * (KI : ℤ) + ((1 : ℕ) : ℤ), hmem1⟩
      rw [hgeom 1 hmem1, pow_one] at hP1
      exact mul_right_cancel₀ (fun hz ↦ by rw [hz, mul_zero] at hsum_eq; norm_num at hsum_eq)
        (hsum_eq.trans (iwLowerBoundaryProb_mul_geom_sum hKI
          (nonneg_of_mul_nonneg_right hP1 hPx0_pos)).symm)
  have hP_all (x : {i : ℤ // i ∈ iwLevelSet KI S.2}) :
      P x = iwConditionalProb lam mu gam rho U KI S A x.1 := by
    rw [hP_x0 x, hPx0_eq, iwConditionalProb_def]; simp only [x.2, ↓reduceIte]; rfl
  refine ⟨hP_all, hPx0_eq, ?_⟩; rw [hP_all, iwConditionalProb_def]
  simp only [upper_mem_iwLevelSet hKI S.2, ↓reduceIte,
    iwUpperBoundaryProb_eq_pow_mul_iwLowerBoundaryProb]
  rw [show ((S.2 + 1) * (KI : ℤ) - 1 - S.2 * (KI : ℤ)).toNat = KI - 1 by rw [add_one_mul]; omega,
    mul_comm]
/-- Lower bound $I K_{\mathrm{I}} \le \overline{I}(S, A)$ for $K_{\mathrm{I}} \ge 1, \eta \ge 0$. -/
theorem le_iwMeanValue (hKI : 1 ≤ KI) (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) :
    ((S.2 * (KI : ℤ) : ℤ) : ℝ) ≤ iwMeanValue lam mu gam rho U KI S A := by
  rw [← mul_one ((S.2 * (KI : ℤ) : ℤ) : ℝ), ← sum_iwLevelSet_iwConditionalProb hKI heta,
    Finset.mul_sum, iwMeanValue_def]; refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mem_iwLevelSet_iff.mp hi).1) ?_
  rw [iwConditionalProb_def]; simp only [hi, ↓reduceIte]
  exact mul_nonneg (iwLowerBoundaryProb_pos hKI heta).le (pow_nonneg heta _)
/-- Upper bound $\overline{I}(S, A) \le (I + 1) K_{\mathrm{I}} - 1$ for $K_{\mathrm{I}} \ge 1$ and
$\eta(S, A) \ge 0$. -/
theorem iwMeanValue_le (hKI : 1 ≤ KI) (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) :
    iwMeanValue lam mu gam rho U KI S A ≤ (((S.2 + 1) * (KI : ℤ) - 1 : ℤ) : ℝ) := by
  rw [← mul_one (((S.2 + 1) * (KI : ℤ) - 1 : ℤ) : ℝ),
    ← sum_iwLevelSet_iwConditionalProb hKI heta, Finset.mul_sum, iwMeanValue_def]
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mem_iwLevelSet_iff.mp hi).2) ?_
  rw [iwConditionalProb_def]; simp only [hi, ↓reduceIte]
  exact mul_nonneg (iwLowerBoundaryProb_pos hKI heta).le (pow_nonneg heta _)
/-- Sign preservation on idle levels: $I \ge 0 \implies \overline{I}(S, A) \ge 0$. -/
theorem iwMeanValue_nonneg_of_nonneg (hKI : 1 ≤ KI)
    (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) (hI : 0 ≤ S.2) :
    0 ≤ iwMeanValue lam mu gam rho U KI S A := by
  exact (show (0 : ℝ) ≤ ((S.2 * (KI : ℤ) : ℤ) : ℝ) by
    exact_mod_cast mul_nonneg hI (Nat.cast_nonneg KI)).trans (le_iwMeanValue hKI heta)
/-- Sign preservation on waiting levels: $I < 0 \implies \overline{I}(S, A) \le -1$. -/
theorem iwMeanValue_le_neg_one_of_neg (hKI : 1 ≤ KI)
    (heta : 0 ≤ levelTrafficRatio lam mu gam rho U (KI : ℝ) S A) (hI : S.2 < 0) :
    iwMeanValue lam mu gam rho U KI S A ≤ -1 := by
  refine (iwMeanValue_le hKI heta).trans ?_
  have hprod := mul_nonpos_of_nonpos_of_nonneg (by omega : S.2 + 1 ≤ 0) (Nat.cast_nonneg KI)
  exact_mod_cast (by omega : (S.2 + 1) * (KI : ℤ) - 1 ≤ -1)
end IWProps
/-- Counterexample under all standing multi-level assumptions ($C = Q = 100$, $L = 20$,
$K_{\mathrm{I}} = C / L = 5$, $\lambda = 30$, $\mu = 1$, $\rho = \lambda / \mu = 30 > 10$,
$S = (0, 0) \in \mathcal{S}^{\mathrm{ml}}$, and feasible action
$A = 20 \in \mathcal{A}_S^{\mathrm{ml}}$) showing that multiplying `iwLowerBoundaryProb` by
$K_{\mathrm{I}}$ (when $\eta = 1$) or $(1 - \eta^{K_{\mathrm{I}}}) / (1 - \eta)$ (when
$\eta \ne 1$) yields $1 \ne \overline{u}(S, A)$. -/
theorem iwLowerBoundaryProb_mul_normFactor_ne_iwUpperBoundaryProb :
    let U := busyEndpoint 100 20 2 10
    let gam1 := (30 - busyMeanServers 30 U 0) / 100
    let eta2 := levelTrafficRatio 30 1 2 30 U ((5 : ℕ) : ℝ) (0, 0) 20
    IsValidBusyPartition 100 20 U ∧ iwLevelSizeReal 100 20 = 5 ∧
      ((0 : ℤ), (0 : ℤ)) ∈ mlStateSpace 100 20 5 ∧ (20 : ℝ) ∈ mlActionSet 100 U 5 (0, 0) ∧
      0 < gam1 ∧ levelTrafficRatio 30 1 gam1 30 U ((5 : ℕ) : ℝ) (0, 0) 20 = 1 ∧
      iwLowerBoundaryProb 30 1 gam1 30 U 5 (0, 0) 20 * 5 = 1 ∧
      iwUpperBoundaryProb 30 1 gam1 30 U 5 (0, 0) 20 = 1 / 5 ∧
      iwLowerBoundaryProb 30 1 gam1 30 U 5 (0, 0) 20 * 5 ≠
        iwUpperBoundaryProb 30 1 gam1 30 U 5 (0, 0) 20 ∧
      eta2 ≠ 1 ∧
      iwLowerBoundaryProb 30 1 2 30 U 5 (0, 0) 20 * ((1 - eta2 ^ 5) / (1 - eta2)) = 1 ∧
      iwLowerBoundaryProb 30 1 2 30 U 5 (0, 0) 20 * ((1 - eta2 ^ 5) / (1 - eta2)) ≠
        iwUpperBoundaryProb 30 1 2 30 U 5 (0, 0) 20 := by
  dsimp only
  have hvalid : IsValidBusyPartition 100 20 (busyEndpoint 100 20 2 10) :=
    isValidBusyPartition_busyEndpoint (by omega) (by omega) (by omega) (by norm_num)
  have hN_nn : 0 ≤ busyMeanServers 30 (busyEndpoint 100 20 2 10) 0 :=
    busyMeanServers_nonneg 30 _ 0
  have hN_le : busyMeanServers 30 (busyEndpoint 100 20 2 10) 0 ≤ 11 := by
    have hle := busyMeanServers_le (show (0 : ℝ≥0) < 30 by norm_num)
      (hvalid.lt_succ (show 0 < 20 by omega))
    rw [busyEndpoint_of_pos_of_lt 2 10 (by omega) (by omega)] at hle; simpa using hle
  have hgam1 : 0 < (30 - busyMeanServers 30 (busyEndpoint 100 20 2 10) 0) / 100 := by linarith
  have heta1 : levelTrafficRatio 30 1
      ((30 - busyMeanServers 30 (busyEndpoint 100 20 2 10) 0) / 100) 30
      (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20 = 1 := by
    rw [levelTrafficRatio_def]; norm_num; linarith
  have heta2_gt : 1 < levelTrafficRatio 30 1 2 30
      (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20 := by
    rw [levelTrafficRatio_def]; norm_num; linarith
  have heta2_ne : levelTrafficRatio 30 1 2 30
      (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20 ≠ 1 := ne_of_gt heta2_gt
  have hpow_gt : 1 < (levelTrafficRatio 30 1 2 30
      (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20) ^ 5 := one_lt_pow₀ heta2_gt (by omega)
  have hpow4 : 1 < (levelTrafficRatio 30 1 2 30
      (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20) ^ 4 := one_lt_pow₀ heta2_gt (by omega)
  have h1 : 1 - levelTrafficRatio 30 1 2 30
      (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20 ≠ 0 := by linarith
  have h5 : 1 - (levelTrafficRatio 30 1 2 30
      (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20) ^ 5 ≠ 0 := by linarith
  have hprod2 : iwLowerBoundaryProb 30 1 2 30 (busyEndpoint 100 20 2 10) 5 (0, 0) 20 *
      ((1 - (levelTrafficRatio 30 1 2 30 (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20) ^ 5) /
        (1 - levelTrafficRatio 30 1 2 30 (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20)) =
      1 := by
    rw [iwLowerBoundaryProb_of_ne_one heta2_ne]; field_simp
  have hup_ne : (1 : ℝ) ≠ iwUpperBoundaryProb 30 1 2 30 (busyEndpoint 100 20 2 10) 5 (0, 0) 20 := by
    rw [iwUpperBoundaryProb_of_ne_one heta2_ne]
    intro heq
    have hmul : 1 - (levelTrafficRatio 30 1 2 30
        (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20) ^ 5 =
        (levelTrafficRatio 30 1 2 30 (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20) ^ 4 *
          (1 - levelTrafficRatio 30 1 2 30 (busyEndpoint 100 20 2 10) ((5 : ℕ) : ℝ) (0, 0) 20) := by
      rw [show (5 : ℕ) - 1 = 4 from rfl] at heq
      field_simp at heq; linarith
    linarith
  refine ⟨hvalid, by norm_num [iwLevelSizeReal_apply], ?_, ?_, hgam1, heta1, ?_, ?_, ?_,
    heta2_ne, hprod2, hprod2.trans_ne hup_ne⟩
  · rw [mem_mlStateSpace_iff]; refine ⟨by omega, by omega, ?_, by omega⟩
    exact neg_nonpos.mpr (Int.ceil_nonneg (by norm_num))
  · rw [mem_mlActionSet_iff]; left; norm_num
  · simp only [iwLowerBoundaryProb_def, heta1]; norm_num
  · simp only [iwUpperBoundaryProb_def, heta1]; norm_num
  · simp only [iwLowerBoundaryProb_def, iwUpperBoundaryProb_def, heta1]; norm_num
/-- Separation of `iwLevelSetShifted` and `iwLevelSet` at $I = -1$ for $K_{\mathrm{I}} \ge 1$. -/
theorem zero_mem_iwLevelSetShifted_neg_one_and_iwLevelSet_neg {KI : ℕ} (hKI : 1 ≤ KI) :
    (0 : ℤ) ∈ iwLevelSetShifted KI (-1) ∧ ∀ i ∈ iwLevelSet KI (-1), i < 0 := by
  exact ⟨by rw [mem_iwLevelSetShifted_iff]; omega,
    fun i hi ↦ by rw [mem_iwLevelSet_iff] at hi; omega⟩

end Papers.arxiv_2108_01292
