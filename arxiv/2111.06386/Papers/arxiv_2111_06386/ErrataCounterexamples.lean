module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2111_06386.DecimationDetector
public import Papers.arxiv_2111_06386.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2111_06386.AddNoiseAsymptotic
import Papers.arxiv_2111_06386.AddNoiseTargeted
import Papers.arxiv_2111_06386.DecimationAsymptotic
import Papers.arxiv_2111_06386.OverlayCodes
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Errata Counterexamples for Keyless Authentication over AWGN Channels

Formalizes concrete counterexamples establishing the nine mathematical discrepancies in
Graves, Beemer, Kliewer, Kosut, and Yu, *"Keyless Authentication for AWGN Channels"*,
`arXiv:2111.06386`:

1. `Papers.arxiv_2111_06386.counterexample_lem_iwish_direction` (`lem:iwish`, line 1840):
   the inequality direction in $\gamma \leq \frac{1}{n}|\{i \mid \tau_i < \beta\}|$ is inverted
   (the intended hypothesis is $|\{i \mid \tau_i < \beta\}| \leq n\gamma$).
2. `Papers.arxiv_2111_06386.counterexample_cor_1stcode_trivial_rate` (`cor:1stcode`, lines 808,
   813): a genuine positive-rate uniform overlay code family (`M = Fin 2`, `n = 2(k+1)`, `L = 1`,
   `γ = 3/4`) has `0 < r_H = (log 2)/n` while `√((n/2) e^{-n r_H}) = √((k+1)/2) → ∞`, and for
   `ρ_Δ(n) = 1/(n+1)` (`n ρ_Δ² ↛ ∞`), `2 e^{-c₃ n ρ_Δ²} → 2` cannot be absorbed into
   `e^{-O(n ρ_Δ²)}`.
3. `Papers.arxiv_2111_06386.counterexample_decimate_theta_and_rate_subscript` (`code:decimate`,
   line 1258, and `thm:2ndcode`, line 1293): constructed on a genuinely feasible `(n, M, H, f)`
   satisfying `IsOverlayCode` and `hr_hyp`, showing `r‡ < r_H`, `e^{-n r_H} < e^{-n r‡}`, and
   both `decimationGridBound` and `decimationGridBoundRepaired` strictly decrease at `r‡`.
4. `Papers.arxiv_2111_06386.counterexample_thm_2ndcode_error_exponent` (`thm:2ndcode`, line 1293,
   vs. line 2341): on the same genuinely feasible `(n, M, H, f)` satisfying `IsOverlayCode` and
   `hr_hyp`, `√(2n e^{-n r_H}) < √((n/2) e^{-n r‡}) + √((n/2) e^{-n r_H}) < √(2n e^{-n r‡})`.
5. `Papers.arxiv_2111_06386.counterexample_decimate_shift_exceeds_power_bound` (`app:2ndcode`,
   line 2386): on a zero-power deterministic code `(n, M, H, f)` satisfying both `IsOverlayCode`
   and `hr_hyp`, `x_i(c) + t_i(c) ≤ √(n ω_H)` fails with probability at least `1/2`.
6. `Papers.arxiv_2111_06386.counterexample_cor_2ndcode_slow_rate` and
   `Papers.arxiv_2111_06386.counterexample_cor_2ndcode_log_schedule` (`cor:2ndcode`, lines
   931, 941–943): constructs a genuine uniform overlay family with `r_H(n) = Ω(n⁻¹ log n)` where
   `√(2n e^{-n r_H}) → ∞`, and shows `ρ_Δ(n) = 1/√(n+1)` violates `log n = o(n ρ_Δ²)` so
   `(2n + (2√(n ρ_Dec))⁻¹) e^{-c n ρ_Δ²} → ∞`.
7. `Papers.arxiv_2111_06386.counterexample_addnoise_omits_unit_level` (`code:addnoise`, line 738,
   and `eq:2ndcode:pac`, line 2371): checking only `k ∈ K ⊂ [0, 1)` omits `k = 1` (`I₁`), allowing
   arbitrarily large deviations on `f_i(c) = 1` coordinates.
8. `Papers.arxiv_2111_06386.counterexample_lem_onade_small_c` (`lem:onade`, line 2139): when
   `(b - a) * c < 1`, `⌊(b - a) * c⌋ ^ n = 0` so `XDagger = ∅` and no `xDag ∈ XDagger` exists.
9. `Papers.arxiv_2111_06386.counterexample_uniformOverlay_card_mismatch` (`def:overlay`,
   line 601): the printed endpoint `1 - |K̃|⁻¹ = L/(L+1)` yields `L + 1` levels in `[0, 1)` (and
   `L + 2` in `K̃`), rather than `L` levels ending at `(L-1)/(L+1)`.

## Main declarations

- `Papers.arxiv_2111_06386.counterexample_lem_iwish_direction`
- `Papers.arxiv_2111_06386.counterexample_cor_1stcode_trivial_rate`
- `Papers.arxiv_2111_06386.counterexample_decimate_theta_and_rate_subscript`
- `Papers.arxiv_2111_06386.counterexample_thm_2ndcode_error_exponent`
- `Papers.arxiv_2111_06386.counterexample_decimate_shift_exceeds_power_bound`
- `Papers.arxiv_2111_06386.counterexample_cor_2ndcode_slow_rate`
- `Papers.arxiv_2111_06386.counterexample_cor_2ndcode_log_schedule`
- `Papers.arxiv_2111_06386.counterexample_addnoise_omits_unit_level`
- `Papers.arxiv_2111_06386.counterexample_lem_onade_small_c`
- `Papers.arxiv_2111_06386.counterexample_uniformOverlay_card_mismatch`

## Source correspondence

In `main.tex`:
- Section `sec:results`, Definition `def:overlay` (line 601):
  `counterexample_uniformOverlay_card_mismatch`.
- Section `sec:results`, Code Modification `code:addnoise` (line 738) and Appendix `app:2ndcode`,
  Equation `eq:2ndcode:pac` (line 2371): `counterexample_addnoise_omits_unit_level`.
- Section `sec:results`, Corollary `cor:1stcode` (lines 789–817) and Theorem `thm:1stcode`
  (line 1204): `counterexample_cor_1stcode_trivial_rate`.
- Section `sec:results`, Corollary `cor:2ndcode` (lines 928–947):
  `counterexample_cor_2ndcode_slow_rate`, `counterexample_cor_2ndcode_log_schedule`.
- Appendix `app:gen`, Code Modification `code:decimate` (line 1258) and Theorem `thm:2ndcode`
  (lines 1293, 2341, 2386): `counterexample_decimate_theta_and_rate_subscript`,
  `counterexample_thm_2ndcode_error_exponent`, `counterexample_decimate_shift_exceeds_power_bound`.
- Appendix `app:1stcode`, Lemma `lem:iwish` (lines 1838–1844):
  `counterexample_lem_iwish_direction`.
- Appendix `app:2ndcode`, Lemma `lem:onade` (lines 2136–2149):
  `counterexample_lem_onade_small_c`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### Private helpers for the Gaussian tail counterexample (`lem:iwish`) -/

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  have hint : (gaussianReal 0 1)[id] = 0 := integral_id_gaussianReal
  rw [variance_of_integral_eq_zero aestronglyMeasurable_id.aemeasurable hint] at hvar
  simpa using hvar

private lemma integral_coord_sq_iidGaussian (n : ℕ) (i : Fin n) :
    ∫ g : Fin n → ℝ, (g i) ^ 2 ∂(iidGaussian n 1) = 1 := by
  have hmp : MeasurePreserving (Function.eval i) (iidGaussian n 1) (gaussianReal 0 1) := by
    rw [iidGaussian_def, show (1 : ℝ).toNNReal = 1 from Real.toNNReal_one]
    exact measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
  have hmap :
      ∫ x : ℝ, x ^ 2 ∂((iidGaussian n 1).map (Function.eval i)) =
        ∫ g : Fin n → ℝ, (g i) ^ 2 ∂(iidGaussian n 1) :=
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← hmap, hmp.map_eq, integral_sq_gaussianReal_zero_one]

private lemma half_le_iidGaussian_sum_sq_le_two_hundred :
    (1 / 2 : ℝ) ≤
      (iidGaussian 100 1).real {g : Fin 100 → ℝ | ∑ i : Fin 100, (g i) ^ 2 ≤ 200} := by
  set μ : Measure (Fin 100 → ℝ) := iidGaussian 100 1
  let S : (Fin 100 → ℝ) → ℝ := fun g ↦ ∑ i : Fin 100, (g i) ^ 2
  have hint_i : ∀ i : Fin 100, Integrable (fun g : Fin 100 → ℝ ↦ (g i) ^ 2) μ :=
    fun i ↦ integrable_of_integral_eq_one (integral_coord_sq_iidGaussian 100 i)
  have hS_meas : Measurable S := by fun_prop
  have hS_int : Integrable S μ := integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
  have hS_expect : ∫ g, S g ∂μ = 100 := by
    change ∫ g, ∑ i : Fin 100, (g i) ^ 2 ∂μ = 100
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    simp [μ, integral_coord_sq_iidGaussian]
  have hlint : ∫⁻ g, ENNReal.ofReal (S g) ∂μ = ENNReal.ofReal 100 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hS_int
      (Eventually.of_forall fun g ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)), hS_expect]
  have hmeas_ge : μ {g : Fin 100 → ℝ | (200 : ℝ) ≤ S g} ≤ ENNReal.ofReal (1 / 2) := by
    have hset : {g : Fin 100 → ℝ | (200 : ℝ) ≤ S g} =
        {g : Fin 100 → ℝ | (200 : ℝ≥0∞) ≤ ENNReal.ofReal (S g)} := by ext g; simp
    rw [hset]
    have h2 : μ {g | (200 : ℝ≥0∞) ≤ ENNReal.ofReal (S g)} ≤ ENNReal.ofReal 100 / (200 : ℝ≥0∞) :=
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)) |>.mpr
        (by simpa [mul_comm] using
          (mul_meas_ge_le_lintegral hS_meas.ennreal_ofReal 200).trans_eq hlint)
    refine h2.trans_eq ?_
    rw [show (200 : ℝ≥0∞) = ENNReal.ofReal 200 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 200)]
    norm_num
  have hreal_gt : μ.real {g : Fin 100 → ℝ | (200 : ℝ) < S g} ≤ 1 / 2 := by
    have hsub : {g : Fin 100 → ℝ | (200 : ℝ) < S g} ⊆ {g : Fin 100 → ℝ | (200 : ℝ) ≤ S g} :=
      fun _ (hg : (200 : ℝ) < S _) ↦ le_of_lt hg
    simpa [Measure.real] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hmeas_ge)
  have hcompl : {g : Fin 100 → ℝ | S g ≤ 200} = {g : Fin 100 → ℝ | (200 : ℝ) < S g}ᶜ := by
    ext g; simp [not_lt]
  have hreal_compl :
      μ.real {g : Fin 100 → ℝ | S g ≤ 200} = 1 - μ.real {g : Fin 100 → ℝ | (200 : ℝ) < S g} := by
    rw [Measure.real, hcompl,
      measure_compl (measurableSet_lt measurable_const hS_meas) (measure_ne_top μ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    simp [Measure.real]
  linarith

private lemma exp_bound_lem_iwish :
    Real.exp (-(1 / 8 : ℝ) * 100 * (1 / 2) * (97 / 101) ^ 2) +
      Real.exp (-(1 / 8 : ℝ) * 100 * (1 - 1 / 2) * (97 / 101) ^ 2) < 1 / 2 := by
  have hexp5 : Real.exp (-5 : ℝ) < 1 / 4 := by
    have h1 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 5) (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  linarith [Real.exp_le_exp.mpr (by norm_num :
      -(1 / 8 : ℝ) * 100 * (1 / 2) * (97 / 101) ^ 2 ≤ -5),
    Real.exp_le_exp.mpr (by norm_num :
      -(1 / 8 : ℝ) * 100 * (1 - 1 / 2) * (97 / 101) ^ 2 ≤ -5)]

/-! ### Counterexample 1: Inverted inequality direction in Lemma `lem:iwish` -/

/-- Counterexample to Lemma `lem:iwish` (`main.tex`, lines 1838–1844)
as printed: taking $n = 100$, $\alpha = 1$, $\beta = 100$, $\tau_i = 1$ for all $i$,
$\gamma = 1/2$, and $b = c = 1$, every hypothesis of `lem:iwish` holds (including
$\gamma \leq \frac{1}{n}|\{i \mid \tau_i < \beta\}| = 1$), $\lambda = 97/101$, and the printed
exponential upper bound is strictly smaller than $\Pr(\sum_{i=1}^{100} G_{\boldsymbol{\tau},i}^2
\leq 200) \geq 1/2$. -/
theorem counterexample_lem_iwish_direction :
    let n : ℕ := 100
    let α : ℝ := 1
    let β : ℝ := 100
    let τ : Fin n → ℝ := fun _ ↦ 1
    let γ : ℝ := 1 / 2
    let b : ℝ := 1
    let c : ℝ := 1
    let lam : ℝ := max 0 (1 - (1 + c) * b / (γ * α + (1 - γ) * β))
    (0 < α ∧ (∀ i, α ≤ τ i) ∧ α ≤ β ∧ 0 < b ∧ 0 < c ∧ 0 < γ ∧ γ < 1 ∧
      γ ≤ (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n ↦ τ i < β).card : ℝ)) ∧
    lam = 97 / 101 ∧
    Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * γ * lam ^ 2) +
        Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * (1 - γ) * lam ^ 2) <
      (heteroGaussian τ).real
        {g : Fin n → ℝ | ∑ i : Fin n, (g i) ^ 2 ≤ (n : ℝ) * (1 + c) * b} := by
  dsimp only
  refine ⟨?_, by norm_num, ?_⟩
  · refine ⟨by norm_num, fun _ ↦ le_rfl, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_⟩
    have hfilt : (Finset.univ.filter fun _ : Fin 100 ↦ (1 : ℝ) < 100) = Finset.univ := by
      ext i; simp
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    norm_num
  · have hlam : max (0 : ℝ) (1 - (1 + 1) * 1 / ((1 / 2) * 1 + (1 - 1 / 2) * 100)) = 97 / 101 := by
      norm_num
    rw [hlam, heteroGaussian_const]
    have hrhs :
        (1 / 2 : ℝ) ≤
          (iidGaussian 100 1).real
            {g : Fin 100 → ℝ | ∑ i : Fin 100, (g i) ^ 2 ≤ (100 : ℝ) * (1 + 1) * 1} := by
      convert half_le_iidGaussian_sum_sq_le_two_hundred using 3
      ext g; norm_num
    exact exp_bound_lem_iwish.trans_le hrhs

/-! ### Counterexample 2: Missing rate & `n ρ_Δ² → ∞` bounds in Corollary `cor:1stcode` -/

/-- Genuine positive-rate counterexample to Corollary `cor:1stcode`
(`main.tex`, lines 789–817): for `M = Fin 2`, block length
`n = 2(k+1)`, uniform overlay level `L = 1` (`K = {0}`), and `γ = 3/4`, the family `(H k, f k)`
satisfies `IsUniformOverlayCode` and `0 < codeRate`, yet `√((n/2) e^{-n r_H}) = √((k+1)/2) → ∞`;
moreover for `ρ_Δ(n) = 1/(n+1)` (`n ρ_Δ² ↛ ∞`), `2 e^{-c₃ n ρ_Δ²} → 2` cannot be absorbed into
`e^{-c n ρ_Δ²}` (`c > 0`). -/
theorem counterexample_cor_1stcode_trivial_rate :
    let n : ℕ → ℕ := fun k ↦ 2 * (k + 1)
    let H : ∀ k, DeterministicCode (Fin 2) (n k) := fun _ ↦
      { encoder := fun _ _ ↦ 0
        decoder := fun _ ↦ 0
        measurable_decoder := measurable_const }
    let f : ∀ k, Fin 2 → Fin (n k) → ℝ := fun k m i ↦
      if ((m : ℕ) = 0 ↔ i.1 < k + 1) then 0 else 1
    (∀ k : ℕ,
      0 < codeRate (H k).toStochasticCode ∧
      IsUniformOverlayCode (codeRate (H k).toStochasticCode) 1 (3 / 4) (f k) ∧
      Real.sqrt ((n k : ℝ) / 2 * Real.exp (-(n k : ℝ) * codeRate (H k).toStochasticCode)) =
        Real.sqrt (((k : ℝ) + 1) / 2)) ∧
    Tendsto (fun k : ℕ ↦
      Real.sqrt ((n k : ℝ) / 2 * Real.exp (-(n k : ℝ) * codeRate (H k).toStochasticCode)))
      atTop atTop ∧
    (let ρDelta : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
     (∀ n : ℕ, 0 < ρDelta n) ∧ Tendsto ρDelta atTop (𝓝 0) ∧
     ∀ (c c₃ : ℝ), 0 < c → 0 < c₃ →
       Tendsto (fun n : ℕ ↦ 2 * Real.exp (-c₃ * (n : ℝ) * (ρDelta n) ^ 2)) atTop (𝓝 2) ∧
       ∀ᶠ n : ℕ in atTop,
         Real.exp (-c * (n : ℝ) * (ρDelta n) ^ 2) <
           2 * Real.exp (-c₃ * (n : ℝ) * (ρDelta n) ^ 2)) := by
  classical
  intro n H f
  have hK_eq : uniformOverlayLevels 1 = ({0} : Finset ℝ) := by
    rw [uniformOverlayLevels_def, Finset.range_one, Finset.image_singleton]
    simp
  have hK_ext : (overlayExtendedLevels (uniformOverlayLevels 1)).card = 2 := by
    rw [hK_eq, overlayExtendedLevels_def, Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hblk (k : ℕ) : overlayBlockSize (uniformOverlayLevels 1) (n k) = k + 1 := by
    rw [overlayBlockSize_def, hK_ext]; dsimp only [n]; omega
  have hrate (k : ℕ) : codeRate (H k).toStochasticCode = Real.log 2 / (n k : ℝ) := by
    rw [codeRate_def, Fintype.card_fin]; norm_num
  have hsqrt (k : ℕ) :
      Real.sqrt ((n k : ℝ) / 2 * Real.exp (-(n k : ℝ) * codeRate (H k).toStochasticCode)) =
        Real.sqrt (((k : ℝ) + 1) / 2) := by
    have hn_pos : (0 : ℝ) < (n k : ℝ) := by dsimp only [n]; positivity
    rw [hrate k,
      show -(n k : ℝ) * (Real.log 2 / (n k : ℝ)) = -Real.log 2 by field_simp [hn_pos.ne'],
      Real.exp_neg, Real.exp_log (by norm_num)]
    congr 1; dsimp only [n]; push_cast; ring
  refine ⟨fun k ↦ ⟨?_, ?_, hsqrt k⟩, ?_, ?_⟩
  · rw [hrate k]
    exact div_pos (Real.log_pos (by norm_num)) (by dsimp only [n]; positivity)
  · rw [isUniformOverlayCode_def, hK_eq]
    refine ⟨?_, ?_, by norm_num, by norm_num, ?_, (by rw [codeRate_def]), ?_, ?_⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨le_rfl, zero_lt_one⟩
    · rw [hrate k]; exact div_pos (Real.log_pos (by norm_num)) (by dsimp only [n]; positivity)
    · intro m i; rw [overlayExtendedLevels_def]; dsimp only [f]; split_ifs <;> simp
    · intro m x hx
      rw [Finset.mem_singleton.mp hx, ← hK_eq, hblk k]
      fin_cases m
      · change (Finset.univ.filter fun i : Fin (n k) ↦ f k 0 i = 0).card = k + 1
        have hfilt : (Finset.univ.filter fun i : Fin (n k) ↦ f k 0 i = 0) =
            Finset.univ.filter fun i : Fin (n k) ↦ i.1 < k + 1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [f]
          split_ifs with h <;> simp_all
        rw [hfilt]
        have hbij : (Finset.univ.filter fun i : Fin (n k) ↦ i.1 < k + 1).card = k + 1 := by
          refine Finset.card_eq_of_bijective
            (fun j hj ↦ (⟨j, by dsimp only [n]; omega⟩ : Fin (n k)))
            (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2, rfl⟩)
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
            (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
        exact hbij
      · change (Finset.univ.filter fun i : Fin (n k) ↦ f k 1 i = 0).card = k + 1
        have hfilt : (Finset.univ.filter fun i : Fin (n k) ↦ f k 1 i = 0) =
            Finset.univ.filter fun i : Fin (n k) ↦ k + 1 ≤ i.1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [f]
          split_ifs with h <;> simp_all
        rw [hfilt]
        refine Finset.card_eq_of_bijective
          (fun j hj ↦ (⟨k + 1 + j, by dsimp only [n]; omega⟩ : Fin (n k)))
          (fun a ha ↦ ⟨a.1 - (k + 1), by
            have := (Finset.mem_filter.mp ha).2; have ha_lt := a.2
            dsimp only [n] at ha_lt; omega,
            Fin.ext (by have := (Finset.mem_filter.mp ha).2; dsimp; omega)⟩)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun _ _ _ _ h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega)
    · intro m m' hmm'
      refine ⟨0, Finset.mem_singleton_self 0, ?_, ?_⟩
      · have h0 : (Finset.univ.filter fun i : Fin (n k) ↦ f k m i = 0 ∧ f k m' i = 0) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          fin_cases m <;> fin_cases m' <;> simp_all [f]
        rw [h0, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · intro j hj hjl; rw [Finset.mem_singleton.mp hj] at hjl; exact absurd hjl (lt_irrefl 0)
  · simp_rw [hsqrt]
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil (2 * max B 0 ^ 2), fun k hk ↦ ?_⟩
    have hceil : 2 * max B 0 ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hsq : max B 0 ^ 2 ≤ ((k : ℝ) + 1) / 2 := by linarith
    calc
      B ≤ max B 0 := le_max_left B 0
      _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ Real.sqrt (((k : ℝ) + 1) / 2) := Real.sqrt_le_sqrt hsq
  · intro ρDelta
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine ⟨fun n ↦ by dsimp only [ρDelta]; positivity, ?_, fun c c₃ hc hc₃ ↦ ?_⟩
    · simpa only [ρDelta] using h1
    · have hprod_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ρDelta n) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun n ↦ by dsimp only [ρDelta]; positivity) (fun n ↦ ?_) h1
        dsimp only [ρDelta]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hn1) hn1]
        nlinarith
      have hexp_lim :
          Tendsto (fun n : ℕ ↦ 2 * Real.exp (-c₃ * (n : ℝ) * (ρDelta n) ^ 2)) atTop (𝓝 2) := by
        have harg : Tendsto (fun n : ℕ ↦ -c₃ * (n : ℝ) * (ρDelta n) ^ 2) atTop (𝓝 0) := by
          simpa [mul_assoc] using hprod_lim.const_mul (-c₃)
        have hcexp := ((Real.continuous_exp.tendsto 0).comp harg).const_mul 2
        rw [Real.exp_zero, mul_one] at hcexp
        exact hcexp
      refine ⟨hexp_lim, ?_⟩
      filter_upwards [hexp_lim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn
      have hle1 : Real.exp (-c * (n : ℝ) * (ρDelta n) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ c * (n : ℝ) * (ρDelta n) ^ 2 := by positivity
        linarith
      exact hle1.trans_lt hn

/-! ### Shared feasible overlay + `hr_hyp` witness (`thm:2ndcode`, #3, #4, #5) -/

private lemma log_div_nat_tendsto_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

private lemma exists_feasible_overlay_hr_hyp :
    ∃ (n : ℕ) (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
      (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
      (H : DeterministicCode M n) (f : M → Fin n → ℝ),
      let rH := codeRate H.toStochasticCode
      let ωH := codePower H.toStochasticCode
      let K := uniformOverlayLevels 15
      let lam := targetedAuthExponentParam 1 (1 / 10) 1 (1 / 2) K (3 / 4)
      let θRep := decimationGridBoundRepaired ωH rH 1 (1 / 10) (1 / 2) K lam n
      let rDagger := decimatedTargetRate rH (3 / 4) lam θRep K n
      32 ≤ n ∧
      ωH = 0 ∧
      (∀ c, H.encoder c = 0) ∧
      IsOverlayCode rH K (3 / 4) f ∧
      1 / 2 ≤ rH ∧ rH ≤ Real.log 16 ∧
      1 < decimationGridBound ωH rH 1 (1 / 10) (1 / 2) lam n ∧
      1 < θRep ∧
      0 < rDagger ∧ rDagger < rH ∧
      (1 - (3 / 4 : ℝ)) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 +
        (2 + Real.log (4 * (n : ℝ) * θRep)) / ((n - 1 : ℕ) : ℝ) ≤ rH := by
  classical
  let K := uniformOverlayLevels 15
  have hK_ico := uniformOverlayLevels_subset_Ico 15
  have hK_card : K.card = 15 := card_uniformOverlayLevels 15
  have h0_mem : (0 : ℝ) ∈ K := zero_mem_uniformOverlayLevels (by norm_num)
  have h1_notK : (1 : ℝ) ∉ K := fun h1 ↦ lt_irrefl (1 : ℝ) (hK_ico 1 h1).2
  have hKt_card : (overlayExtendedLevels K).card = 16 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem h1_notK, hK_card]
  have hhr_lt :
      (1 / 2 : ℝ) < (3 / 4 : ℝ) * Real.log ((overlayExtendedLevels K).card : ℝ) -
        3 / 4 - Real.binEntropy (3 / 4) := by
    rw [hKt_card, show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow,
      Nat.cast_ofNat]
    have hH := Real.binEntropy_le_log_two (p := (3 / 4 : ℝ))
    have hlog2 := Real.log_two_gt_d9
    linarith only [hH, hlog2]
  obtain ⟨N_ov, hov⟩ := exists_overlayCode_eventually (by norm_num) (by norm_num) hK_ico
    (by norm_num) hhr_lt
  let lam := targetedAuthExponentParam 1 (1 / 10) 1 (1 / 2) K (3 / 4)
  have hlam_bounds := targetedAuthExponentParam_le_div_add
    (ρDec := 1) (ρDelta := 1 / 10) (ρAdv := 1) (δ := 1 / 2) (γ := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hK_ico h0_mem
  have hlam_nn : 0 ≤ lam := hlam_bounds.1
  have hlam_le : lam ≤ 1 / 11 :=
    hlam_bounds.2.trans (by norm_num)
  have hev_err1 :
      ∀ᶠ n : ℕ in atTop,
        (2 + Real.log (4000 * (n : ℝ) ^ 2)) / ((n - 1 : ℕ) : ℝ) ≤ 1 / 8 := by
    have hlim :
        Tendsto (fun n : ℕ ↦ (2 + Real.log (4000 * (n : ℝ) ^ 2)) / ((n - 1 : ℕ) : ℝ))
          atTop (𝓝 0) := by
      have hnum :
          Tendsto (fun n : ℕ ↦ (2 + Real.log (4000 * (n : ℝ) ^ 2)) / (n : ℝ)) atTop (𝓝 0) := by
        have hrew : (fun n : ℕ ↦ (2 + Real.log (4000 * (n : ℝ) ^ 2)) / (n : ℝ)) =ᶠ[atTop]
            fun n : ℕ ↦ (2 + Real.log 4000) / (n : ℝ) +
              2 * (Real.log (n : ℝ) / (n : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with n hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hn_pos.ne'), Real.log_pow,
            Nat.cast_ofNat]
          ring
        refine Tendsto.congr' hrew.symm ?_
        have hc : Tendsto (fun n : ℕ ↦ (2 + Real.log 4000) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using hc.add (log_div_nat_tendsto_zero.const_mul 2)
      have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) =ᶠ[atTop]
            fun n : ℕ ↦ 1 / (1 - 1 / (n : ℝ)) := by
          filter_upwards [eventually_ge_atTop 2] with n hn2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          field_simp [hn_pos.ne', (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2] :
            (n : ℝ) - 1 ≠ 0)]
        refine Tendsto.congr' hrew.symm ?_
        have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
          have hsub0 := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
          rw [sub_zero] at hsub0
          exact hsub0
        have hdiv0 := (tendsto_const_nhds (x := (1 : ℝ))).div hsub one_ne_zero
        rw [div_one] at hdiv0
        exact hdiv0
      have hrew2 : (fun n : ℕ ↦ (2 + Real.log (4000 * (n : ℝ) ^ 2)) / ((n - 1 : ℕ) : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ ((2 + Real.log (4000 * (n : ℝ) ^ 2)) / (n : ℝ)) *
            ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        field_simp [hn_pos.ne']
      exact Tendsto.congr' hrew2.symm (by simpa using hnum.mul hrat)
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun _ h ↦ h.le
  have hev_err2 :
      ∀ᶠ n : ℕ in atTop, (2 + Real.log (2000 * (n : ℝ))) / (n : ℝ) ≤ 1 / 8 := by
    have hlim : Tendsto (fun n : ℕ ↦ (2 + Real.log (2000 * (n : ℝ))) / (n : ℝ)) atTop (𝓝 0) := by
      have hrew : (fun n : ℕ ↦ (2 + Real.log (2000 * (n : ℝ))) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ (2 + Real.log 2000) / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        rw [Real.log_mul (by norm_num) hn_pos.ne']; ring
      refine Tendsto.congr' hrew.symm ?_
      have hc : Tendsto (fun n : ℕ ↦ (2 + Real.log 2000) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hc.add log_div_nat_tendsto_zero
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun _ h ↦ h.le
  obtain ⟨n, ⟨⟨⟨hn_ov, hn32⟩, herr1_n⟩, herr2_n⟩⟩ :=
    (((eventually_ge_atTop N_ov).and (eventually_ge_atTop 32)).and hev_err1 |>.and
      hev_err2).exists
  obtain ⟨M, instFin, instDec, f, hf⟩ := hov n hn_ov
  have hM_pos : 0 < Fintype.card M := by
    by_contra h0; have h0' : Fintype.card M = 0 := by omega
    have hle := hf.rate_ge
    rw [h0', Nat.cast_zero, Real.log_zero, zero_div] at hle
    linarith only [hle]
  have instNE : Nonempty M := Fintype.card_pos_iff.mp hM_pos
  let instMS : MeasurableSpace M := ⊤
  have instMSC : MeasurableSingletonClass M := ⟨fun _ ↦ trivial⟩
  have ⟨m₀⟩ := instNE
  let H : DeterministicCode M n :=
    { encoder := fun _ _ ↦ 0
      decoder := fun _ ↦ m₀
      measurable_decoder := measurable_const }
  have hωH : codePower H.toStochasticCode = 0 := by
    rw [codePower_of_nonempty]
    have hcw : ∀ m : M, codewordPower H.toStochasticCode m = 0 := fun m ↦ by
      simp [codewordPower_deterministic, H]
    simp [hcw]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h32n : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
  have hblk_ge2 : 2 ≤ overlayBlockSize K n := by
    rw [overlayBlockSize_def, hKt_card]; omega
  have hrH_ge : 1 / 2 ≤ codeRate H.toStochasticCode := by
    rw [codeRate_def]; exact hf.rate_ge
  have hlog16_lt3 : Real.log 16 < 3 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hrH_le : codeRate H.toStochasticCode ≤ Real.log 16 := by
    have hinj : Function.Injective fun m : M ↦ fun i : Fin n ↦
        (⟨f m i, hf.range_subset m i⟩ : overlayExtendedLevels K) := by
      intro m m' hfeq
      by_contra hmm'
      obtain ⟨k, hkK, hk_ov, _⟩ := hf.pairwise_overlap m m' hmm'
      have hfm : ∀ i, f m i = f m' i := fun i ↦ congrArg Subtype.val (congrFun hfeq i)
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ f m i = k ∧ f m' i = k) =
          Finset.univ.filter fun i : Fin n ↦ f m i = k := by
        ext i; simp [hfm i]
      rw [hfilt, hf.level_count m k hkK] at hk_ov
      have hℓ1 : (1 : ℝ) ≤ (overlayBlockSize K n : ℝ) := by exact_mod_cast (by omega :
        1 ≤ overlayBlockSize K n)
      dsimp only [K] at hℓ1 hk_ov
      linarith only [hk_ov, hℓ1, hf.gamma_lt_one]
    have hcard_le : Fintype.card M ≤ 16 ^ n := by
      have h1 := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_fun, Fintype.card_fin, hKt_card] using h1
    have hlog_le : Real.log (Fintype.card M : ℝ) ≤ (n : ℝ) * Real.log 16 := by
      have hposM : (0 : ℝ) < (Fintype.card M : ℝ) := by exact_mod_cast hM_pos
      have hcast : (Fintype.card M : ℝ) ≤ ((16 : ℝ) ^ n) := by exact_mod_cast hcard_le
      simpa [Real.log_pow] using Real.log_le_log hposM hcast
    rw [codeRate_def, div_le_iff₀ hn_pos]; linarith only [hlog_le]
  have hf_rH : IsOverlayCode (codeRate H.toStochasticCode) K (3 / 4) f :=
    { subset_Ico := hf.subset_Ico
      pos_rate := lt_of_lt_of_le (by norm_num) hrH_ge
      half_lt_gamma := hf.half_lt_gamma
      gamma_lt_one := hf.gamma_lt_one
      range_subset := hf.range_subset
      rate_ge := by rw [codeRate_def]
      level_count := hf.level_count
      pairwise_overlap := hf.pairwise_overlap }
  have hθ_gt1 :
      1 < decimationGridBound 0 (codeRate H.toStochasticCode) 1 (1 / 10) (1 / 2) lam n := by
    rw [decimationGridBound_def]
    refine lt_max_of_lt_right ((Real.lt_sqrt (by norm_num)).mpr ?_)
    have hlam_sq : 0 ≤ lam ^ 2 := sq_nonneg _
    nlinarith only [h32n, hrH_ge, hlam_sq]
  have hpow_bound_le : addNoisePowerBound 0 (codeRate H.toStochasticCode) (1 / 10) K n ≤ 100 := by
    rw [addNoisePowerBound_def, hK_card, hKt_card]
    have hlog15 : Real.log (15 : ℝ) / (n : ℝ) ≤ 3 := by
      have h1 : Real.log (15 : ℝ) ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      exact (div_le_self (Real.log_nonneg (by norm_num)) (by linarith only [h32n])).trans
        (by linarith only [h1, hlog16_lt3])
    simp only [mul_zero, zero_mul, Real.sqrt_zero, zero_add]
    linarith only [hlog15, hrH_le, hlog16_lt3]
  have hpow_bound_nn : 0 ≤ addNoisePowerBound 0 (codeRate H.toStochasticCode) (1 / 10) K n := by
    rw [addNoisePowerBound_def, hK_card, hKt_card]
    have hlog_nn : 0 ≤ Real.log (15 : ℝ) / (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_num)) hn_pos.le
    have hrH_nn : 0 ≤ codeRate H.toStochasticCode := by linarith only [hrH_ge]
    positivity
  have hθRep_gt1 :
      1 < decimationGridBoundRepaired 0 (codeRate H.toStochasticCode) 1 (1 / 10) (1 / 2)
        K lam n := by
    rw [decimationGridBoundRepaired_def, decimationGridBound_def]
    refine hθ_gt1.trans_le ?_
    rw [decimationGridBound_def]
    refine max_le_max_left 1 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    linarith only [hpow_bound_nn]
  have hθRep_le :
      decimationGridBoundRepaired 0 (codeRate H.toStochasticCode) 1 (1 / 10) (1 / 2) K lam n ≤
        1000 * (n : ℝ) := by
    rw [decimationGridBoundRepaired_def, decimationGridBound_def]
    refine max_le (by linarith only [h32n]) (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith only [hlam_nn, hlam_le]
    have hpar : addNoisePowerBound 0 (codeRate H.toStochasticCode) (1 / 10) K n +
        (1 / 10 + 1 : ℝ) * (1 + 1 / 2 + 2 * lam ^ 2 + 2 * codeRate H.toStochasticCode) ≤ 120 := by
      linarith only [hpow_bound_le, hlam_sq, hrH_le, hlog16_lt3]
    have h1 : 3 * (n : ℝ) * (addNoisePowerBound 0 (codeRate H.toStochasticCode) (1 / 10) K n +
        (1 / 10 + 1 : ℝ) * (1 + 1 / 2 + 2 * lam ^ 2 + 2 * codeRate H.toStochasticCode)) ≤
        3 * (n : ℝ) * 120 := mul_le_mul_of_nonneg_left hpar (by positivity)
    nlinarith only [h1, h32n]
  have hlam_term_le :
      (1 - (3 / 4 : ℝ)) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 ≤
        1 / 128 := by
    have hℓ_le : (overlayBlockSize K n : ℝ) ≤ (n : ℝ) / 16 := by
      rw [le_div_iff₀ (by norm_num), overlayBlockSize_def, hKt_card]
      exact_mod_cast Nat.div_mul_le_self n 16
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_le_2nm1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith only [h32n]
    have hdiv_le : (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) ≤ 1 / 32 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hℓ_le, hn_le_2nm1]
    have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith only [hlam_nn, hlam_le]
    have hcoeff_le :
        (1 - (3 / 4 : ℝ)) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) ≤ 1 / 128 := by
      have h1 := mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℝ) ≤ 1 - 3 / 4)
      rw [← mul_div_assoc] at h1
      linarith only [h1]
    have h2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg lam)
    linarith only [h2, hlam_sq]
  have hlog_4nθ :
      (2 + Real.log (4 * (n : ℝ) *
        decimationGridBoundRepaired 0 (codeRate H.toStochasticCode) 1 (1 / 10) (1 / 2) K lam n)) /
          ((n - 1 : ℕ) : ℝ) ≤ 1 / 8 := by
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hprod : 4 * (n : ℝ) *
        decimationGridBoundRepaired 0 (codeRate H.toStochasticCode) 1 (1 / 10) (1 / 2) K lam n ≤
        4000 * (n : ℝ) ^ 2 := by
      nlinarith only [hθRep_le, hn_pos]
    have hlog := Real.log_le_log (by nlinarith only [hθRep_gt1, hn_pos]) hprod
    exact (div_le_div_of_nonneg_right (by linarith only [hlog]) hnm1_pos.le).trans herr1_n
  have hlog_2θ :
      (2 + Real.log (2 * decimationGridBoundRepaired 0 (codeRate H.toStochasticCode)
        1 (1 / 10) (1 / 2) K lam n)) / (n : ℝ) ≤ 1 / 8 := by
    have hprod : 2 * decimationGridBoundRepaired 0 (codeRate H.toStochasticCode)
        1 (1 / 10) (1 / 2) K lam n ≤ 2000 * (n : ℝ) := by linarith only [hθRep_le]
    have hlog := Real.log_le_log (by linarith only [hθRep_gt1]) hprod
    exact (div_le_div_of_nonneg_right (by linarith only [hlog]) hn_pos.le).trans herr2_n
  have hrD_lt :
      decimatedTargetRate (codeRate H.toStochasticCode) (3 / 4) lam
        (decimationGridBoundRepaired 0 (codeRate H.toStochasticCode) 1 (1 / 10) (1 / 2) K lam n)
        K n < codeRate H.toStochasticCode := by
    rw [decimatedTargetRate_def]
    have h1 : 0 < (codeRate H.toStochasticCode) / (n : ℝ) :=
      div_pos (by linarith only [hrH_ge]) hn_pos
    have h2 : 0 ≤ (1 - (3 / 4 : ℝ)) * (overlayBlockSize K n : ℝ) / (4 * (n : ℝ)) * lam ^ 2 := by
      positivity
    have hlog2 : 0 ≤ Real.log (2 *
        decimationGridBoundRepaired 0 (codeRate H.toStochasticCode) 1 (1 / 10) (1 / 2) K lam n) :=
      Real.log_nonneg (by linarith only [hθRep_gt1])
    have h3 : 0 < (2 + Real.log (2 * decimationGridBoundRepaired 0 (codeRate H.toStochasticCode)
        1 (1 / 10) (1 / 2) K lam n)) / (n : ℝ) :=
      div_pos (by linarith only [hlog2]) hn_pos
    have hrw : (1 - ((n : ℝ))⁻¹) * codeRate H.toStochasticCode =
        codeRate H.toStochasticCode - codeRate H.toStochasticCode / (n : ℝ) := by ring
    rw [hrw]; linarith only [h1, h2, h3]
  have hrD_pos :
      0 < decimatedTargetRate (codeRate H.toStochasticCode) (3 / 4) lam
        (decimationGridBoundRepaired 0 (codeRate H.toStochasticCode) 1 (1 / 10) (1 / 2) K lam n)
        K n := by
    rw [decimatedTargetRate_def]
    have hnm1_le_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hlam_n : (1 - (3 / 4 : ℝ)) * (overlayBlockSize K n : ℝ) / (4 * (n : ℝ)) * lam ^ 2 ≤
        (1 - (3 / 4 : ℝ)) * (overlayBlockSize K n : ℝ) /
          (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by positivity)
        (by linarith only [hnm1_le_n, hnm1_pos])) (sq_nonneg _)
    have hrate_div : codeRate H.toStochasticCode / (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_iff₀ hn_pos]; nlinarith only [hrH_le, hlog16_lt3, h32n]
    have hrw : (1 - ((n : ℝ))⁻¹) * codeRate H.toStochasticCode =
        codeRate H.toStochasticCode - codeRate H.toStochasticCode / (n : ℝ) := by ring
    rw [hrw]; linarith only [hrH_ge, hrate_div, hlam_n, hlam_term_le, hlog_2θ]
  have hhr_sum :
      (1 - (3 / 4 : ℝ)) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 +
        (2 + Real.log (4 * (n : ℝ) * decimationGridBoundRepaired 0 (codeRate H.toStochasticCode)
          1 (1 / 10) (1 / 2) K lam n)) / ((n - 1 : ℕ) : ℝ) ≤ codeRate H.toStochasticCode :=
    ((add_le_add hlam_term_le hlog_4nθ).trans (by norm_num)).trans hrH_ge
  refine ⟨n, M, instMS, instMSC, instFin, instDec, instNE, H, f, hn32, hωH, fun _ ↦ rfl,
    hf_rH, hrH_ge, hrH_le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hωH]; exact hθ_gt1
  · rw [hωH]; exact hθRep_gt1
  · rw [hωH]; exact hrD_pos
  · rw [hωH]; exact hrD_lt
  · rw [hωH]; exact hhr_sum

/-! ### Counterexample 3: Rate and power subscript mismatch in `code:decimate` and `thm:2ndcode` -/

/-- Counterexample on a genuinely feasible `(n, M, H, f)` witness satisfying `IsOverlayCode` and
`thm:2ndcode`'s `hr_hyp`, showing that `r‡ < r_H`, `e^{-n r_H} < e^{-n r‡}`, and substituting
`r‡` for `r_H` strictly decreases both `decimationGridBound` and `decimationGridBoundRepaired`
(`code:decimate`, `main.tex:1258, 2285`; `thm:2ndcode`, `main.tex:1293`). -/
theorem counterexample_decimate_theta_and_rate_subscript :
    ∃ (n : ℕ) (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
      (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
      (H : DeterministicCode M n) (f : M → Fin n → ℝ),
      let K := uniformOverlayLevels 15
      let γ : ℝ := 3 / 4
      let ρDec : ℝ := 1
      let ρDelta : ℝ := 1 / 10
      let ρAdv : ℝ := 1
      let δ : ℝ := 1 / 2
      let rH := codeRate H.toStochasticCode
      let ωH := codePower H.toStochasticCode
      let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
      let θ := decimationGridBoundRepaired ωH rH ρDec ρDelta δ K lam n
      let rDagger := decimatedTargetRate rH γ lam θ K n
      2 ≤ n ∧
      IsOverlayCode rH K γ f ∧
      (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 +
        (2 + Real.log (4 * (n : ℝ) * θ)) / ((n - 1 : ℕ) : ℝ) ≤ rH ∧
      0 < rDagger ∧ rDagger < rH ∧
      Real.exp (-(n : ℝ) * rH) < Real.exp (-(n : ℝ) * rDagger) ∧
      decimationGridBound ωH rDagger ρDec ρDelta δ lam n <
        decimationGridBound ωH rH ρDec ρDelta δ lam n ∧
      decimationGridBoundRepaired ωH rDagger ρDec ρDelta δ K lam n < θ := by
  obtain ⟨n, M, instMS, instMSC, instFin, instDec, instNE, H, f,
    hn32, hωH, _, hf, hr_ge, _, hθ_gt1, hθRep_gt1, hrD_pos, hrD_lt, hhr⟩ :=
    exists_feasible_overlay_hr_hyp
  let K := uniformOverlayLevels 15
  let rH := codeRate H.toStochasticCode
  let ωH := codePower H.toStochasticCode
  let lam := targetedAuthExponentParam 1 (1 / 10) 1 (1 / 2) K (3 / 4)
  let θ := decimationGridBoundRepaired ωH rH 1 (1 / 10) (1 / 2) K lam n
  let rD := decimatedTargetRate rH (3 / 4) lam θ K n
  have hK_card : K.card = 15 := card_uniformOverlayLevels 15
  have h1_notK : (1 : ℝ) ∉ K := fun h1 ↦
    lt_irrefl (1 : ℝ) (uniformOverlayLevels_subset_Ico 15 1 h1).2
  have hKt_card : (overlayExtendedLevels K).card = 16 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem h1_notK, hK_card]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨n, M, instMS, instMSC, instFin, instDec, instNE, H, f, by omega, hf, hhr,
    hrD_pos, hrD_lt, ?_, ?_, ?_⟩
  · rw [Real.exp_lt_exp]
    change -(n : ℝ) * rH < -(n : ℝ) * rD
    nlinarith only [hn_pos, hrD_lt]
  · rw [decimationGridBound_def]
    refine max_lt hθ_gt1 ?_
    rw [decimationGridBound_def] at hθ_gt1 ⊢
    have hω_nn : 0 ≤ ωH := hωH.ge
    have hlt_root :
        Real.sqrt (3 * (n : ℝ) * (ωH + (1 / 10 + 1 : ℝ) *
          (1 + 1 / 2 + 2 * lam ^ 2 + 2 * rD))) <
        Real.sqrt (3 * (n : ℝ) * (ωH + (1 / 10 + 1 : ℝ) *
          (1 + 1 / 2 + 2 * lam ^ 2 + 2 * rH))) := by
      refine Real.sqrt_lt_sqrt ?_ ?_
      · have hlam_sq : 0 ≤ lam ^ 2 := sq_nonneg lam
        have hrD_nn : 0 ≤ rD := hrD_pos.le
        positivity
      · have hlt : rD < rH := hrD_lt
        nlinarith only [hn_pos, hlt]
    exact hlt_root.trans_le (le_max_right _ _)
  · have hpow_lt :
        addNoisePowerBound ωH rD (1 / 10) K n < addNoisePowerBound ωH rH (1 / 10) K n := by
      rw [addNoisePowerBound_def, addNoisePowerBound_def, hKt_card]
      have hsqrt_le :
          2 * Real.sqrt (2 * ωH * (1 / 10) * (rD + 1)) ≤
            2 * Real.sqrt (2 * ωH * (1 / 10) * (rH + 1)) := by
        have h0 : ωH = 0 := hωH
        simp [h0]
      have hlt : rD < rH := hrD_lt
      nlinarith only [hsqrt_le, hlt]
    have hpow_nn : 0 ≤ addNoisePowerBound ωH rD (1 / 10) K n := by
      rw [addNoisePowerBound_def, hKt_card, hK_card]
      have hlog_nn : 0 ≤ Real.log ((15 : ℕ) : ℝ) / (n : ℝ) :=
        div_nonneg (Real.log_nonneg (by norm_num)) hn_pos.le
      have hsqrt_nn : 0 ≤ 2 * Real.sqrt (2 * ωH * (1 / 10) * (rD + 1)) := by positivity
      have hω_nn : 0 ≤ ωH := hωH.ge
      have hrD_nn : 0 ≤ rD := hrD_pos.le
      positivity
    have hlt_root :
        Real.sqrt (3 * (n : ℝ) * (addNoisePowerBound ωH rD (1 / 10) K n +
          (1 / 10 + 1 : ℝ) * (1 + 1 / 2 + 2 * lam ^ 2 + 2 * rD))) <
        Real.sqrt (3 * (n : ℝ) * (addNoisePowerBound ωH rH (1 / 10) K n +
          (1 / 10 + 1 : ℝ) * (1 + 1 / 2 + 2 * lam ^ 2 + 2 * rH))) := by
      refine Real.sqrt_lt_sqrt ?_ ?_
      · have hlam_sq : 0 ≤ lam ^ 2 := sq_nonneg lam
        have hrD_nn : 0 ≤ rD := hrD_pos.le
        positivity
      · have hlt : rD < rH := hrD_lt
        nlinarith only [hn_pos, hpow_lt, hlt]
    have hθ_rhs :
        Real.sqrt (3 * (n : ℝ) * (addNoisePowerBound ωH rH (1 / 10) K n +
          (1 / 10 + 1 : ℝ) * (1 + 1 / 2 + 2 * lam ^ 2 + 2 * rH))) ≤ θ := by
      dsimp only [θ]
      rw [decimationGridBoundRepaired_def, decimationGridBound_def]
      exact le_max_right (1 : ℝ) _
    have hlt_θ :
        Real.sqrt (3 * (n : ℝ) * (addNoisePowerBound ωH rD (1 / 10) K n +
          (1 / 10 + 1 : ℝ) * (1 + 1 / 2 + 2 * lam ^ 2 + 2 * rD))) < θ :=
      hlt_root.trans_le hθ_rhs
    conv_lhs => rw [decimationGridBoundRepaired_def, decimationGridBound_def]
    exact max_lt hθRep_gt1 hlt_θ

/-! ### Counterexample 4: Rate vs. decimated-rate exponent in `thm:2ndcode` -/

/-- Counterexample on a genuinely feasible `(n, M, H, f)` witness satisfying `IsOverlayCode` and
`thm:2ndcode`'s `hr_hyp`, showing that the printed error term $\sqrt{2 n e^{-n r_{\mathcal{H}}}}$
(`main.tex:1293`) is strictly smaller than both
$\sqrt{\frac{n}{2} e^{-n r^\ddagger}} + \sqrt{\frac{n}{2} e^{-n r_{\mathcal{H}}}}$ and
$\sqrt{2 n e^{-n r^\ddagger}}$ (`main.tex:2341`). -/
theorem counterexample_thm_2ndcode_error_exponent :
    ∃ (n : ℕ) (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
      (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
      (H : DeterministicCode M n) (f : M → Fin n → ℝ),
      let rH := codeRate H.toStochasticCode
      let ωH := codePower H.toStochasticCode
      let lam := targetedAuthExponentParam 1 (1 / 10) 1 (1 / 2) (uniformOverlayLevels 15) (3 / 4)
      let θ := decimationGridBoundRepaired ωH rH 1 (1 / 10) (1 / 2) (uniformOverlayLevels 15) lam n
      let rDagger := decimatedTargetRate rH (3 / 4) lam θ (uniformOverlayLevels 15) n
      2 ≤ n ∧
      IsOverlayCode rH (uniformOverlayLevels 15) (3 / 4) f ∧
      (1 - (3 / 4 : ℝ)) * (overlayBlockSize (uniformOverlayLevels 15) n : ℝ) /
          (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 +
        (2 + Real.log (4 * (n : ℝ) * θ)) / ((n - 1 : ℕ) : ℝ) ≤ rH ∧
      rDagger < rH ∧
      Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rH)) <
        Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rDagger)) +
          Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) ∧
      Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rH)) <
        Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) := by
  obtain ⟨n, M, instMS, instMSC, instFin, instDec, instNE, H, f,
    hn32, _, _, hf, _, _, _, _, _, hrD_lt, hhr⟩ := exists_feasible_overlay_hr_hyp
  let rH := codeRate H.toStochasticCode
  let rD := decimatedTargetRate rH (3 / 4)
    (targetedAuthExponentParam 1 (1 / 10) 1 (1 / 2) (uniformOverlayLevels 15) (3 / 4))
    (decimationGridBoundRepaired (codePower H.toStochasticCode) rH 1 (1 / 10) (1 / 2)
      (uniformOverlayLevels 15)
      (targetedAuthExponentParam 1 (1 / 10) 1 (1 / 2) (uniformOverlayLevels 15) (3 / 4)) n)
    (uniformOverlayLevels 15) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_lt : Real.exp (-(n : ℝ) * rH) < Real.exp (-(n : ℝ) * rD) := by
    rw [Real.exp_lt_exp]
    have hlt : rD < rH := hrD_lt
    nlinarith only [hn_pos, hlt]
  refine ⟨n, M, instMS, instMSC, instFin, instDec, instNE, H, f, by omega, hf, hhr,
    hrD_lt, ?_, ?_⟩
  · have hsqrt_half_lt :
        Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) <
          Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rD)) :=
      Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hexp_lt (by positivity))
    have h2eq :
        Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rH)) =
          2 * Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) := by
      rw [show 2 * (n : ℝ) * Real.exp (-(n : ℝ) * rH) =
          4 * ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) by ring,
        Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    change Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rH)) <
      Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rD)) +
        Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH))
    linarith only [hsqrt_half_lt, h2eq]
  · exact Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hexp_lt (by positivity))

/-! ### Counterexample 5: Unbounded shift `t_i(c)` exceeds `√(n ω_H)` (`line 2386`) -/

/-- Counterexample showing that in the proof of Theorem `thm:2ndcode`
(`main.tex`, line 2386, eq. `eq:2ndcode:mu1`), the claim that
$x_i(c) + t_i(c) \leq \sqrt{n \omega_{\mathcal{H}}}$ "due to the power constraint" fails with
probability at least $1/2$ even on a zero-power deterministic code `(n, M, H, f)` satisfying
both `IsOverlayCode` and `thm:2ndcode`'s `hr_hyp`. -/
theorem counterexample_decimate_shift_exceeds_power_bound :
    ∃ (n : ℕ) (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
      (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
      (H : DeterministicCode M n) (f : M → Fin n → ℝ),
      let rH := codeRate H.toStochasticCode
      let ωH := codePower H.toStochasticCode
      let θ := decimationGridBoundRepaired ωH rH 1 (1 / 10) (1 / 2) (uniformOverlayLevels 15)
        (targetedAuthExponentParam 1 (1 / 10) 1 (1 / 2) (uniformOverlayLevels 15) (3 / 4)) n
      2 ≤ n ∧
      ωH = 0 ∧
      IsOverlayCode rH (uniformOverlayLevels 15) (3 / 4) f ∧
      (1 - (3 / 4 : ℝ)) * (overlayBlockSize (uniformOverlayLevels 15) n : ℝ) /
          (4 * ((n - 1 : ℕ) : ℝ)) *
          targetedAuthExponentParam 1 (1 / 10) 1 (1 / 2) (uniformOverlayLevels 15) (3 / 4) ^ 2 +
        (2 + Real.log (4 * (n : ℝ) * θ)) / ((n - 1 : ℕ) : ℝ) ≤ rH ∧
      (1 / 2 : ℝ) ≤
        (addNoiseShiftMeasure M n (1 / 10) f).real
          {t | ¬ ∀ c i, H.encoder c i + t c i ≤ Real.sqrt ((n : ℝ) * ωH)} := by
  obtain ⟨n, M, instMS, instMSC, instFin, instDec, instNE, H, f,
    hn32, hωH, henc0, hf, _, _, _, _, _, _, hhr⟩ := exists_feasible_overlay_hr_hyp
  have ⟨c₀⟩ := instNE
  have h0_mem : (0 : ℝ) ∈ uniformOverlayLevels 15 := zero_mem_uniformOverlayLevels (by norm_num)
  have h1_notK : (1 : ℝ) ∉ uniformOverlayLevels 15 := fun h1 ↦
    lt_irrefl (1 : ℝ) (uniformOverlayLevels_subset_Ico 15 1 h1).2
  have hKt_card : (overlayExtendedLevels (uniformOverlayLevels 15)).card = 16 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem h1_notK,
      card_uniformOverlayLevels]
  have hfilt_card : (Finset.univ.filter fun i : Fin n ↦ f c₀ i = 0).card =
      overlayBlockSize (uniformOverlayLevels 15) n := hf.level_count c₀ 0 h0_mem
  have hblk_pos : 0 < overlayBlockSize (uniformOverlayLevels 15) n := by
    rw [overlayBlockSize_def, hKt_card]; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hfilt_card ▸ hblk_pos)
  have hf_zero : f c₀ i₀ = 0 := (Finset.mem_filter.mp hi₀).2
  have hmargin :
      (addNoiseShiftMeasure M n (1 / 10) f).map (fun t : M → Fin n → ℝ ↦ t c₀ i₀) =
        gaussianReal 0 ((1 / 10 : ℝ).toNNReal) := by
    rw [addNoiseShiftMeasure_eval_coord (1 / 10) f c₀ i₀, hf_zero]
    norm_num
  have hv_ne : ((1 / 10 : ℝ).toNNReal) ≠ 0 := (Real.toNNReal_pos.mpr (by norm_num)).ne'
  have hle_half :
      (addNoiseShiftMeasure M n (1 / 10) f).real {t : M → Fin n → ℝ | t c₀ i₀ ≤ 0} = 1 / 2 := by
    have hpre : {t : M → Fin n → ℝ | t c₀ i₀ ≤ 0} =
        (fun t : M → Fin n → ℝ ↦ t c₀ i₀) ⁻¹' Set.Iic (0 : ℝ) := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hmargin, ← cdf_eq_real]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 hv_ne
  have hmeas_le : MeasurableSet {t : M → Fin n → ℝ | t c₀ i₀ ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  have hgt_half :
      (addNoiseShiftMeasure M n (1 / 10) f).real {t : M → Fin n → ℝ | 0 < t c₀ i₀} = 1 / 2 := by
    have hcompl : {t : M → Fin n → ℝ | 0 < t c₀ i₀} =
        {t : M → Fin n → ℝ | t c₀ i₀ ≤ 0}ᶜ := by ext t; simp [not_le]
    rw [hcompl, Measure.real, measure_compl hmeas_le (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    change 1 - (addNoiseShiftMeasure M n (1 / 10) f).real {t | t c₀ i₀ ≤ 0} = 1 / 2
    linarith [hle_half]
  have hsub : {t : M → Fin n → ℝ | 0 < t c₀ i₀} ⊆
      {t | ¬ ∀ c i, H.encoder c i + t c i ≤
        Real.sqrt ((n : ℝ) * codePower H.toStochasticCode)} := by
    intro t ht hforall
    have hc0 := hforall c₀ i₀
    have he0 : H.encoder c₀ i₀ = 0 := congrFun (henc0 c₀) i₀
    rw [he0, hωH, mul_zero, Real.sqrt_zero, zero_add] at hc0
    exact not_le_of_gt ht hc0
  exact ⟨n, M, instMS, instMSC, instFin, instDec, instNE, H, f, by omega, hωH, hf, hhr,
    hgt_half.ge.trans (measureReal_mono hsub (measure_ne_top _ _))⟩

/-! ### Counterexample 6: Slow rate `r_H = Ω(n⁻¹ log n)` & `log n ↛ o(n ρ_Δ²)` (`cor:2ndcode`) -/

private structure SlowOverlayPkg (n : ℕ) where
  M : Type
  instMS : MeasurableSpace M
  instFin : Fintype M
  instNE : Nonempty M
  H : DeterministicCode M n
  f : M → Fin n → ℝ

/-- Counterexample on a genuine uniform overlay code sequence `(H n, f n)` showing that in
Corollary `cor:2ndcode` (`main.tex`, line 931), the condition
$r_{\mathcal{H}} = \Omega(n^{-1} \log n)$ permits `(1/4) n⁻¹ log n ≤ r_H(n) = (log ⌊√n⌋)/n`,
for which $\sqrt{2 n e^{-n r_{\mathcal{H}}(n)}} \geq \sqrt{2 \sqrt{n}} \to \infty$ instead of
decaying as $e^{-O(n\delta^2)}$. -/
theorem counterexample_cor_2ndcode_slow_rate :
    ∃ (M : ℕ → Type) (_ : ∀ n, MeasurableSpace (M n)) (_ : ∀ n, Fintype (M n))
      (_ : ∀ n, Nonempty (M n)) (H : ∀ n, DeterministicCode (M n) n)
      (f : ∀ n, M n → Fin n → ℝ),
      (∀ᶠ n in atTop,
        IsUniformOverlayCode (codeRate (H n).toStochasticCode) 15 (3 / 4) (f n) ∧
        0 < codeRate (H n).toStochasticCode ∧
        (1 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤ codeRate (H n).toStochasticCode ∧
        Real.sqrt (2 * Real.sqrt (n : ℝ)) ≤
          Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * codeRate (H n).toStochasticCode))) ∧
      Tendsto (fun n : ℕ ↦
        Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * codeRate (H n).toStochasticCode)))
        atTop atTop := by
  classical
  let K := uniformOverlayLevels 15
  let γ : ℝ := 3 / 4
  have hK_ico := uniformOverlayLevels_subset_Ico 15
  have hK_card : K.card = 15 := card_uniformOverlayLevels 15
  have h1_notK : (1 : ℝ) ∉ K := fun h1 ↦ lt_irrefl (1 : ℝ) (hK_ico 1 h1).2
  have hKt_card : (overlayExtendedLevels K).card = 16 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem h1_notK, hK_card]
  have hhr_lt :
      (1 / 2 : ℝ) < γ * Real.log ((overlayExtendedLevels K).card : ℝ) -
        γ - Real.binEntropy γ := by
    rw [hKt_card, show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow,
      Nat.cast_ofNat]
    have hH := Real.binEntropy_le_log_two (p := γ)
    have hlog2 := Real.log_two_gt_d9
    dsimp only [γ]; linarith
  obtain ⟨N₀, hov⟩ := exists_overlayCode_eventually (by norm_num) (by norm_num) hK_ico
    (by norm_num) hhr_lt
  have hpkg_ex : ∀ n : ℕ, ∃ p : SlowOverlayPkg n,
      max N₀ 16 ≤ n →
        let : MeasurableSpace p.M := p.instMS
        let : Fintype p.M := p.instFin
        let : Nonempty p.M := p.instNE
        IsUniformOverlayCode (codeRate p.H.toStochasticCode) 15 (3 / 4) p.f ∧
        0 < codeRate p.H.toStochasticCode ∧
        (1 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤ codeRate p.H.toStochasticCode ∧
        Real.sqrt (2 * Real.sqrt (n : ℝ)) ≤
          Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * codeRate p.H.toStochasticCode)) := by
    intro n
    by_cases hn : max N₀ 16 ≤ n
    · have hn0 : N₀ ≤ n := (le_max_left N₀ 16).trans hn
      have hn16 : 16 ≤ n := (le_max_right N₀ 16).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      obtain ⟨M₀, instFin₀, _, f₀, hf₀⟩ := hov n hn0
      have hsq_le_card : Nat.sqrt n ≤ Fintype.card M₀ := by
        have hexp_ge : (n : ℝ) ≤ Real.exp ((n : ℝ) / 2) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (n : ℝ) / 2) 3
          have hval : ∑ i ∈ Finset.range 3, ((n : ℝ) / 2) ^ i / (i.factorial : ℝ) =
              1 + (n : ℝ) / 2 + ((n : ℝ) / 2) ^ 2 / 2 := by
            simp [Finset.sum_range_succ, Nat.factorial]
          nlinarith [sq_nonneg ((n : ℝ) - 2)]
        have hsqrt_le_n : (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.sqrt_le_self n
        have hcard_pos : (0 : ℝ) < (Fintype.card M₀ : ℝ) := by
          by_contra h0
          have h1 : (Fintype.card M₀ : ℝ) ≤ 1 := by linarith [not_lt.mp h0]
          have hlog_le : Real.log (Fintype.card M₀ : ℝ) ≤ 0 :=
            Real.log_nonpos (Nat.cast_nonneg _) h1
          have hrate_le : Real.log (Fintype.card M₀ : ℝ) / (n : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hlog_le hn_pos.le
          linarith [hf₀.rate_ge]
        have hlog_ge : (n : ℝ) / 2 ≤ Real.log (Fintype.card M₀ : ℝ) := by
          have := hf₀.rate_ge
          rw [le_div_iff₀ hn_pos] at this
          linarith
        have hle_exp : (Nat.sqrt n : ℝ) ≤ (Fintype.card M₀ : ℝ) := by
          calc (Nat.sqrt n : ℝ) ≤ (n : ℝ) := hsqrt_le_n
            _ ≤ Real.exp ((n : ℝ) / 2) := hexp_ge
            _ ≤ Real.exp (Real.log (Fintype.card M₀ : ℝ)) := Real.exp_le_exp.mpr hlog_ge
            _ = (Fintype.card M₀ : ℝ) := Real.exp_log hcard_pos
        exact_mod_cast hle_exp
      obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
        (show Nat.sqrt n ≤ (Finset.univ : Finset M₀).card by simpa using hsq_le_card)
      have hS4 : 4 ≤ S.card := by
        rw [hScard]; exact (Nat.le_sqrt).mpr (by omega)
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
      have hr'_pos : 0 < Real.log (S.card : ℝ) / (n : ℝ) :=
        div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < S.card))) hn_pos
      have hfS := overlayCode_restrict S hf₀ hr'_pos
      let instMS_S : MeasurableSpace S := ⊤
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      have instNE_S : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      let H_S : DeterministicCode S n :=
        { encoder := fun _ _ ↦ 0
          decoder := fun _ ↦ instNE_S.some
          measurable_decoder := measurable_const }
      let f_S : S → Fin n → ℝ := fun m ↦ f₀ m.1
      have hrate_eq : codeRate H_S.toStochasticCode = Real.log (S.card : ℝ) / (n : ℝ) := by
        rw [codeRate_def, Fintype.card_coe]
      have hrate_lb : (1 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤
          codeRate H_S.toStochasticCode := by
        have hsqrt_gt : Real.sqrt (n : ℝ) / 2 ≤ (S.card : ℝ) := by
          have hlt : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast Nat.lt_succ_sqrt' n
          have hsqrt_lt : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
            rw [Real.sqrt_lt' (by exact_mod_cast (by omega : 0 < Nat.sqrt n + 1))]
            exact_mod_cast hlt
          have hns2 : (2 : ℝ) ≤ (Nat.sqrt n : ℝ) := by
            rw [hScard] at hS4
            exact_mod_cast (show 2 ≤ Nat.sqrt n by omega)
          have hsq4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast (by omega : 16 ≤ n)
          rw [hScard]; linarith
        have hlog_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (S.card : ℝ) := by
          have h1 : Real.log (Real.sqrt (n : ℝ) / 2) ≤ Real.log (S.card : ℝ) :=
            Real.log_le_log (by positivity) hsqrt_gt
          rw [Real.log_div (Real.sqrt_pos.mpr hn_pos).ne' (by norm_num),
            Real.sqrt_eq_rpow, Real.log_rpow hn_pos] at h1
          have hlogn : 4 * Real.log 2 ≤ Real.log (n : ℝ) := by
            have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn16
            simpa [Real.log_pow] using Real.log_le_log (by positivity) h16
          linarith
        rw [hrate_eq, mul_div_assoc']
        exact div_le_div_of_nonneg_right hlog_ge hn_pos.le
      have hblow : Real.sqrt (2 * Real.sqrt (n : ℝ)) ≤
          Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * codeRate H_S.toStochasticCode)) := by
        rw [hrate_eq,
          show -(n : ℝ) * (Real.log (S.card : ℝ) / (n : ℝ)) = -Real.log (S.card : ℝ) by
            field_simp [hn_pos.ne'],
          Real.exp_neg, Real.exp_log hS_pos]
        refine Real.sqrt_le_sqrt ?_
        have hS_le_sqrt : (S.card : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [hScard, Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
          exact_mod_cast Nat.sqrt_le' n
        have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) * (S.card : ℝ)⁻¹ := by
          rw [le_mul_inv_iff₀ hS_pos]
          calc Real.sqrt (n : ℝ) * (S.card : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_left hS_le_sqrt (Real.sqrt_nonneg _)
            _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        linarith
      have hfS' : IsUniformOverlayCode (codeRate H_S.toStochasticCode) 15 (3 / 4) f_S := by
        rw [isUniformOverlayCode_def, hrate_eq]
        exact hfS
      exact ⟨⟨S, instMS_S, inferInstance, instNE_S, H_S, f_S⟩, fun _ ↦
        ⟨hfS', hrate_eq ▸ hr'_pos, hrate_lb, hblow⟩⟩
    · exact ⟨⟨Unit, ⊤, inferInstance, inferInstance,
        ⟨fun _ _ ↦ 0, fun _ ↦ (), measurable_const⟩, fun _ _ ↦ 0⟩, fun hbad ↦ absurd hbad hn⟩
  let pkg : ∀ n, SlowOverlayPkg n := fun n ↦ (hpkg_ex n).choose
  let : ∀ n, MeasurableSpace (pkg n).M := fun n ↦ (pkg n).instMS
  let : ∀ n, Fintype (pkg n).M := fun n ↦ (pkg n).instFin
  let : ∀ n, Nonempty (pkg n).M := fun n ↦ (pkg n).instNE
  have hev : ∀ᶠ n in atTop,
      IsUniformOverlayCode (codeRate (pkg n).H.toStochasticCode) 15 (3 / 4) (pkg n).f ∧
      0 < codeRate (pkg n).H.toStochasticCode ∧
      (1 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤ codeRate (pkg n).H.toStochasticCode ∧
      Real.sqrt (2 * Real.sqrt (n : ℝ)) ≤
        Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * codeRate (pkg n).H.toStochasticCode)) :=
    (eventually_ge_atTop (max N₀ 16)).mono fun n hn ↦ (hpkg_ex n).choose_spec hn
  refine ⟨fun n ↦ (pkg n).M, fun n ↦ (pkg n).instMS, fun n ↦ (pkg n).instFin,
    fun n ↦ (pkg n).instNE, fun n ↦ (pkg n).H, fun n ↦ (pkg n).f, hev, ?_⟩
  have hlim_lb : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.sqrt (n : ℝ))) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil (max B 0 ^ 4 / 4), fun n hn ↦ ?_⟩
    have hn_cast : max B 0 ^ 4 / 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hsq1 : max B 0 ^ 2 ≤ 2 * Real.sqrt (n : ℝ) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [← Real.sqrt_sq (sq_nonneg (max B 0)),
        show 2 * Real.sqrt (n : ℝ) = Real.sqrt (4 * (n : ℝ)) by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt (by linarith [show (max B 0 ^ 2) ^ 2 = max B 0 ^ 4 by ring])
    calc B ≤ max B 0 := le_max_left B 0
      _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ Real.sqrt (2 * Real.sqrt (n : ℝ)) := Real.sqrt_le_sqrt hsq1
  exact tendsto_atTop_mono' atTop (hev.mono fun _ h ↦ h.2.2.2) hlim_lb

/-- Counterexample showing that in Corollary `cor:2ndcode`
(`main.tex`, lines 928–948), `ρ_Δ(n) = 1 / √(n + 1)` satisfies
`0 < ρ_Δ(n)` and `ρ_Δ → 0`, yet violates `log n / (n ρ_Δ²) → 0`, so the linear-in-`n` prefactor
in `thm:2ndcode` causes `(2n + (2√(n ρ_Dec))⁻¹) e^{-c n ρ_Δ²} → ∞` for every `c > 0`. -/
theorem counterexample_cor_2ndcode_log_schedule :
    let ρDelta : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ((n : ℝ) + 1)
    let ρDec : ℝ := 1
    (∀ n : ℕ, 0 < ρDelta n) ∧
    Tendsto ρDelta atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (ρDelta n) ^ 2)) atTop atTop ∧
    ¬ Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (ρDelta n) ^ 2)) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ ↦
        (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
          Real.exp (-c * (n : ℝ) * (ρDelta n) ^ 2)) atTop atTop := by
  intro ρDelta ρDec
  have hρ_pos : ∀ n : ℕ, 0 < ρDelta n := fun n ↦ by dsimp only [ρDelta]; positivity
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
    exact (le_max_left b 0).trans
      ((Real.le_sqrt (le_max_right b 0) ((sq_nonneg _).trans hx)).mpr hx)
  have hρ_lim : Tendsto ρDelta atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (hsqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hsq_eq (n : ℕ) : (n : ℝ) * (ρDelta n) ^ 2 = (n : ℝ) / ((n : ℝ) + 1) := by
    dsimp only [ρDelta]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]; ring
  have hlog_div :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (ρDelta n) ^ 2)) atTop atTop := by
    have hge : ∀ᶠ n : ℕ in atTop,
        Real.log (n : ℝ) ≤ Real.log (n : ℝ) / ((n : ℝ) * (ρDelta n) ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hfrac_le : (n : ℝ) * (ρDelta n) ^ 2 ≤ 1 := by
        rw [hsq_eq, div_le_one (by positivity)]; linarith
      have hprod_pos : 0 < (n : ℝ) * (ρDelta n) ^ 2 := by
        have : 0 < (n : ℝ) := by exact_mod_cast hn1
        exact mul_pos this (sq_pos_of_pos (hρ_pos n))
      exact (le_div_iff₀ hprod_pos).mpr (mul_le_of_le_one_right hlog_nn hfrac_le)
    exact tendsto_atTop_mono' atTop hge
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hnot_zero :
      ¬ Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (ρDelta n) ^ 2)) atTop (𝓝 0) := by
    intro h0
    have hlt := (h0.eventually (Iio_mem_nhds zero_lt_one)).and
      (hlog_div.eventually_ge_atTop (1 : ℝ))
    obtain ⟨n, hn1, hn2⟩ := hlt.exists
    linarith
  refine ⟨hρ_pos, hρ_lim, hlog_div, hnot_zero, fun c hc ↦ ?_⟩
  have hlim_lb : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-c) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlim_lb
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hprod_le1 : (n : ℝ) * (ρDelta n) ^ 2 ≤ 1 := by
    rw [hsq_eq, div_le_one (by positivity)]; linarith
  have hexp_ge : Real.exp (-c) ≤ Real.exp (-c * (n : ℝ) * (ρDelta n) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hprod_le1 hc.le
    linarith
  have hpre_ge : 2 * (n : ℝ) ≤ 2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec)) := by
    have : 0 ≤ 1 / (2 * Real.sqrt ((n : ℝ) * ρDec)) := by positivity
    linarith
  calc 2 * Real.exp (-c) * (n : ℝ) = (2 * (n : ℝ)) * Real.exp (-c) := by ring
    _ ≤ (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
          Real.exp (-c * (n : ℝ) * (ρDelta n) ^ 2) :=
        mul_le_mul hpre_ge hexp_ge (Real.exp_pos _).le (by positivity)

/-! ### Counterexample 7: Omission of `k = 1` (`I₁`) in `code:addnoise` (`line 738`, `2371`) -/

/-- Counterexample showing that the printed Code Modification 1 detector `addNoiseDecoder`
(`main.tex`, line 738) checks only levels `k ∈ K ⊂ [0, 1)` and
omits `k = 1`, invalidating the claimed acceptance bound `eq:2ndcode:pac` (line 2371) on
coordinates with `f c i = 1`, whereas the repaired detector `addNoiseDecoderFull` rejects the
perturbed observation. -/
theorem counterexample_addnoise_omits_unit_level :
    let H : DeterministicCode (Fin 2) 2 :=
      { encoder := fun _ _ ↦ 0
        decoder := fun _ ↦ 0
        measurable_decoder := measurable_const }
    let f : Fin 2 → Fin 2 → ℝ := fun m i ↦ if m = i then 0 else 1
    let t : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 10
    IsOverlayCode (codeRate H.toStochasticCode) ({0} : Finset ℝ) (3 / 4) f ∧
    f 0 1 = 1 ∧
    addNoiseDecoder H 1 1 (1 / 2) ({0} : Finset ℝ) f t y = Sum.inl 0 ∧
    Real.sqrt ((overlayBlockSize ({0} : Finset ℝ) 2 : ℝ) * (1 + 1 / 2) *
      ((f 0 1) ^ 2 * 1 + 1)) < |y 1 - t 0 1 - H.encoder 0 1| ∧
    addNoiseDecoderFull H 1 1 (1 / 2) ({0} : Finset ℝ) f t y = Sum.inr () := by
  intro H f t y
  have hK_ext : (overlayExtendedLevels ({0} : Finset ℝ)).card = 2 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hblk : overlayBlockSize ({0} : Finset ℝ) 2 = 1 := by
    rw [overlayBlockSize_def, hK_ext]
  have hf : IsOverlayCode (codeRate H.toStochasticCode) ({0} : Finset ℝ) (3 / 4) f := by
    refine ⟨?_, ?_, by norm_num, by norm_num, ?_, (by rw [codeRate_def]), ?_, ?_⟩
    · intro k hk; rw [Finset.mem_singleton.mp hk]; exact ⟨le_rfl, zero_lt_one⟩
    · rw [codeRate_def, Fintype.card_fin]
      exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
    · intro m i
      rw [overlayExtendedLevels_def]
      dsimp only [f]; split_ifs <;> simp
    · intro m k hk
      rw [Finset.mem_singleton.mp hk, hblk]
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ f m i = 0) = {m} := by
        ext i; fin_cases m <;> fin_cases i <;> simp [f]
      rw [hfilt, Finset.card_singleton]
    · intro m m' hmm'
      refine ⟨0, Finset.mem_singleton_self 0, ?_, ?_⟩
      · have h0 : (Finset.univ.filter fun i : Fin 2 ↦ f m i = 0 ∧ f m' i = 0) = ∅ := by
          ext i; fin_cases m <;> fin_cases m' <;> fin_cases i <;> simp_all [f]
        rw [h0, Finset.card_empty, Nat.cast_zero, hblk]; norm_num
      · intro j hj hjl; rw [Finset.mem_singleton.mp hj] at hjl; exact absurd hjl (lt_irrefl 0)
  have hf01 : f 0 1 = 1 := by simp [f]
  have hdetK : addNoiseDetector H 1 1 (1 / 2) ({0} : Finset ℝ) f t y := by
    rw [addNoiseDetector_def]; intro k hk
    rw [Finset.mem_singleton.mp hk, hblk]
    have hdec0 : H.decoder y = 0 := rfl
    rw [hdec0]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ f 0 i = 0) = {0} := by
      ext i; fin_cases i <;> simp [f]
    rw [hfilt, Finset.sum_singleton]
    simp [t, H, y]
    norm_num
  have hacc : addNoiseDecoder H 1 1 (1 / 2) ({0} : Finset ℝ) f t y = Sum.inl 0 :=
    addNoiseDecoder_of_pos hdetK
  have hpac_fail : Real.sqrt ((overlayBlockSize ({0} : Finset ℝ) 2 : ℝ) * (1 + 1 / 2) *
      ((f 0 1) ^ 2 * 1 + 1)) < |y 1 - t 0 1 - H.encoder 0 1| := by
    rw [hblk, hf01]
    have hlhs : Real.sqrt (((1 : ℕ) : ℝ) * (1 + 1 / 2) * (1 ^ 2 * 1 + 1)) = Real.sqrt 3 := by
      congr 1; norm_num
    have hrhs : |y 1 - t 0 1 - H.encoder 0 1| = 10 := by
      simp [y, t, H]
    rw [hlhs, hrhs]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hfull_rej : addNoiseDecoderFull H 1 1 (1 / 2) ({0} : Finset ℝ) f t y = Sum.inr () := by
    rw [addNoiseDecoderFull_def]
    have hnfull : ¬ addNoiseDetectorFull H 1 1 (1 / 2) ({0} : Finset ℝ) f t y := by
      rw [addNoiseDetectorFull_def]
      rintro ⟨_, hdet1⟩
      have hdec0 : H.decoder y = 0 := rfl
      rw [hdec0] at hdet1
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ f 0 i = 1) = {1} := by
        ext i; fin_cases i <;> simp [f]
      rw [hfilt, Finset.sum_singleton, Finset.card_singleton] at hdet1
      simp only [y, t, H, Nat.cast_one, one_mul] at hdet1
      norm_num at hdet1
    split_ifs
    rfl
  exact ⟨hf, hf01, hacc, hpac_fail, hfull_rej⟩

/-! ### Counterexample 8: Missing `1 ≤ (b - a) * c` hypothesis in `lem:onade` (`line 2139`) -/

/-- Counterexample to Lemma `lem:onade` (`main.tex`, lines
2136–2149) as printed: for `n = 1`, `a = 0`, `b = 1`, `c = 1/2`, and `ρ ≡ 1`, all literal
hypotheses hold (`a < b`, `0 < c`, `0 < ρ i`), yet `Nat.floor ((b - a) * c) ^ n = 0`, so any
grid `XDagger` of size `⌊(b - a) * c⌋ ^ n` is empty and no `xDag ∈ XDagger` exists. -/
theorem counterexample_lem_onade_small_c :
    let n : ℕ := 1
    let a : ℝ := 0
    let b : ℝ := 1
    let c : ℝ := 1 / 2
    let ρ : Fin n → ℝ := fun _ ↦ 1
    (a < b ∧ 0 < c ∧ ∀ i, 0 < ρ i) ∧
    Nat.floor ((b - a) * c) ^ n = 0 ∧
    ¬ ∃ XDagger : Finset (Fin n → ℝ),
      XDagger.card = Nat.floor ((b - a) * c) ^ n ∧
      ∀ (D : Set (Fin n → ℝ)), MeasurableSet D →
      ∀ (xStar : Fin n → ℝ), (∀ i, xStar i ∈ Set.Icc a b) →
      ∃ xDag ∈ XDagger,
        |(heteroGaussian ρ).real {g | g + xStar ∈ D} -
          (heteroGaussian ρ).real {g | g + xDag ∈ D}| ≤
            c⁻¹ * Real.sqrt (∑ i, 1 / (2 * ρ i)) := by
  refine ⟨⟨by norm_num, by norm_num, fun _ ↦ by norm_num⟩, ?_, ?_⟩
  · have hfl : Nat.floor (((1 : ℝ) - 0) * (1 / 2)) = 0 :=
      Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl, zero_pow (by norm_num)]
  · rintro ⟨XDagger, hcard, hprop⟩
    have hfl : Nat.floor (((1 : ℝ) - 0) * (1 / 2)) = 0 :=
      Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl, zero_pow (by norm_num), Finset.card_eq_zero] at hcard
    obtain ⟨xDag, hxDag, _⟩ := hprop Set.univ MeasurableSet.univ 0 fun _ ↦ by norm_num
    rw [hcard] at hxDag
    exact Finset.notMem_empty xDag hxDag

/-! ### Counterexample 9: Uniform overlay endpoint mismatch in `def:overlay` (`line 601`) -/

/-- Counterexample showing that Definition `def:overlay` (`main.tex`,
line 601) prints a self-inconsistent endpoint $1 - |\tilde{\mathcal{K}}|^{-1} = L / (L + 1)$
(instead of $(L - 1) / (L + 1)$): the grid `{j / (L + 1) | 0 ≤ j ≤ L}` ending at `1 - (L + 1)⁻¹`
has `L + 1` elements in `[0, 1)` (giving `|K ∪ {1}| = L + 2 ≠ L + 1`), and at `L = 1`,
`{0, 1 - 2⁻¹} = {0, 1/2}` has cardinality `2` vs. `(uniformOverlayLevels 1).card = 1`. -/
theorem counterexample_uniformOverlay_card_mismatch :
    ({0, 1 - ((2 : ℝ))⁻¹} : Finset ℝ).card = 2 ∧
    (uniformOverlayLevels 1).card = 1 ∧
    (overlayExtendedLevels (uniformOverlayLevels 1)).card = 2 ∧
    ∀ L : ℕ, 1 ≤ L →
      let K_lit := (Finset.range (L + 1)).image fun j : ℕ ↦ (j : ℝ) / ((L + 1 : ℕ) : ℝ)
      (0 : ℝ) ∈ K_lit ∧
      1 - ((L + 1 : ℕ) : ℝ)⁻¹ ∈ K_lit ∧
      K_lit.card = L + 1 ∧
      (uniformOverlayLevels L).card = L ∧
      (insert (1 : ℝ) K_lit).card = L + 2 := by
  have hpair : ({0, 1 - ((2 : ℝ))⁻¹} : Finset ℝ).card = 2 := by
    rw [Finset.card_pair (by norm_num)]
  refine ⟨hpair, card_uniformOverlayLevels 1, ?_, fun L hL ↦ ?_⟩
  · rw [overlayExtendedLevels_def,
      Finset.card_insert_of_notMem
        (fun h1 ↦ lt_irrefl (1 : ℝ) (uniformOverlayLevels_subset_Ico 1 1 h1).2),
      card_uniformOverlayLevels]
  · intro K_lit
    have hden : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hinj : Function.Injective fun j : ℕ ↦ (j : ℝ) / ((L + 1 : ℕ) : ℝ) := fun a b hab ↦
      Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hden)
        (by simpa [div_eq_mul_inv] using hab))
    have hcard_lit : K_lit.card = L + 1 := by
      dsimp only [K_lit]; rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have h1_not_lit : (1 : ℝ) ∉ K_lit := by
      dsimp only [K_lit]; intro h1
      rcases Finset.mem_image.mp h1 with ⟨j, hj, hj_eq⟩
      rw [Finset.mem_range] at hj
      have hlt : (j : ℝ) / ((L + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast hj)
      linarith
    refine ⟨?_, ?_, hcard_lit, card_uniformOverlayLevels L, ?_⟩
    · dsimp only [K_lit]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    · dsimp only [K_lit]
      refine Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (by omega), ?_⟩
      push_cast; field_simp [hden]; ring
    · rw [Finset.card_insert_of_notMem h1_not_lit, hcard_lit]

end Papers.arxiv_2111_06386

end
