module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01875.TotalCliques

import Papers.arxiv_2106_01875.LowerBound
import Papers.arxiv_2106_01875.Optimization
import Papers.arxiv_2106_01875.SelfAveraging

/-!
# Cliques in GIRGs: Total-Clique Errata & Non-Vacuity Witnesses (`arxiv-2106.01875`)

This module formalizes compiling disproofs of the literal printed limits in Theorem 2
(``) and Eq. `\eqref{eq:JG}` under standard Lean axioms, together with
joint intended-domain non-vacuity witnesses for Theorems 1–3 and Lemmas 4–5 of
`arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random graphs*, R. Michielan,
C. Stegehuis):

1. **Discrepancy 4a — Omitted Pareto density normalization in Theorem 2(i)**:
   Eq. `\eqref{eq:intmeanWNG}` omits the factor $((\tau - 1) w_0^{\tau - 1})^k$, carrying into
   ``(i). Whenever $(\tau - 1) w_0^{\tau - 1} \ne 1$, the printed limit
   $J^{\mathrm{NG}} / (\mu^{(\tau - 1) k / 2} k!)$ differs from the true limit
   `girgNGPrefactor w₀ τ k * girgJNG d τ γ k`, so convergence in probability to the printed limit
   is false.
2. **Discrepancy 4b — Omitted Pareto factor, sign-inverted $\mu^{1 - k}$, and $w_1 w_j$ typo in
   Theorem 2(ii) / Eq. `\eqref{eq:JG}`**:
   Theorem 2(ii) writes $J^{\mathrm{G}} / (\mu^{1 - k} k!)$ without the Pareto factor
   $((\tau - 1) w_0^{\tau - 1})^k$ and with $\mu^{1 - k}$ inverted in the denominator, while
   Eq. `\eqref{eq:JG}` prints $w_1 w_j$ instead of $w_i w_j$ (which diverges for $k \ge 3$).
3. **Joint intended-domain non-vacuity witnesses**: explicit witnesses in both the non-geometric
   regime ($\tau = 21 / 10$, $k = 3$) and the geometric regime ($\tau = 27 / 10$, $k = 3$)
   simultaneously satisfying all standing/regime hypotheses and the repaired Theorems 1–3 and
   Lemmas 4–5.

## Main declarations

* **Discrepancy 4a**: `disproof_thm_totalcliques_ng_unnormalized`,
  `disproof_thm_totalcliques_ng_unnormalized_example`.
* **Discrepancy 4b**: `disproof_thm_totalcliques_g_printed`,
  `disproof_thm_totalcliques_g_printed_example`, `disproof_thm_totalcliques_g_w1wj_typo_diverges`.
* **Joint non-vacuity witnesses**: `girg_nonvacuity_ng_example`, `girg_nonvacuity_g_example`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- ``(i), ``:
  `disproof_thm_totalcliques_ng_unnormalized`,
  `disproof_thm_totalcliques_ng_unnormalized_example`.
- ``(ii), ``, ``:
  `disproof_thm_totalcliques_g_printed`, `disproof_thm_totalcliques_g_printed_example`,
  `disproof_thm_totalcliques_g_w1wj_typo_diverges`.
- Theorems 1–3 and Lemmas 4–5 (``, ``,
  ``, ``, ``):
  `girg_nonvacuity_ng_example`, `girg_nonvacuity_g_example`.

## Formalization Notes

See `RescaledLimitsNG.lean`, `RescaledLimitsG.lean`, `IntegralsG.lean`, and `Errata.lean` for the
upstream repairs and Section 3 counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set Asymptotics
open scoped ENNReal NNReal Topology

private lemma girgOptAlpha_nonneg' (τ : ℝ) (k : ℕ) (i : Fin k) : 0 ≤ girgOptAlpha τ k i := by
  rw [girgOptAlpha_def, girgOptAlphaScalar_def]; split_ifs <;> norm_num

private lemma girgOptBeta_nonpos' (d : ℕ) (τ : ℝ) (k : ℕ) (i : {i : Fin k // 0 < i.1})
    (h : Fin d) : girgOptBeta d τ k i h ≤ 0 := by
  rw [girgOptBeta_def, girgOptBetaScalar_def]; split_ifs
  · exact le_rfl
  · exact neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg d))

/-! ### 1. Discrepancy 4a — Omitted Pareto Density Normalization in Theorem 2(i) -/

/-- Disproof of the literal printed Theorem 2(i) (``(i)) limit
$J^{\mathrm{NG}} / (\mu^{(\tau - 1) k / 2} k!)$ without the Pareto density normalization factor
$((\tau - 1) w_0^{\tau - 1})^k$, whenever $(\tau - 1) w_0^{\tau - 1} \ne 1$. -/
theorem disproof_thm_totalcliques_ng_unnormalized {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ}
    (hk : (k : ℝ) > 2 / (3 - τ)) (h_ne : (τ - 1) * w₀ ^ (τ - 1) ≠ 1) :
    ¬ TendstoInProbability Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun n ω ↦ girgCliqueCount k ω / (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2))
      (girgJNG d τ γ k /
        ((girgMean w₀ τ) ^ ((τ - 1) * (k : ℝ) / 2) * (k.factorial : ℝ))) := by
  intro hprint
  have hτ₁ : 1 < τ := by linarith
  let _ : ∀ n, IsProbabilityMeasure (girgMeasure d w₀ τ γ n) := fun n ↦
    isProbabilityMeasure_girgMeasure hw₀ hτ₁ γ n
  have heq := (thm_totalcliques_ng hd hw₀ hτ₂ hτ₃ hγ hk).unique hprint
  rw [girgNGPrefactor_def] at heq
  have hJ_pos : 0 < girgJNG d τ γ k := girgJNG_pos hd hτ₂ hτ₃ hγ hk
  have hμ_pos : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hden_ne : (girgMean w₀ τ) ^ ((τ - 1) * (k : ℝ) / 2) * (k.factorial : ℝ) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hμ_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
  have hpow_eq : ((τ - 1) * w₀ ^ (τ - 1)) ^ k = 1 := by
    field_simp [hden_ne, hJ_pos.ne'] at heq
    exact heq
  have hk_pos : 0 < k := Nat.cast_pos.mp ((div_pos zero_lt_two (sub_pos.mpr hτ₃)).trans hk)
  have hbase_nn : 0 ≤ (τ - 1) * w₀ ^ (τ - 1) := by positivity
  exact h_ne ((pow_eq_one_iff_of_nonneg hbase_nn hk_pos.ne').mp hpow_eq)

/-- Concrete non-geometric counterexample to the unnormalized printed limit in Theorem 2(i) at
$(d, w_0, \tau, \gamma, k) = (1, 1, 21 / 10, 2, 3)$, where
$(\tau - 1) w_0^{\tau - 1} = 11 / 10 \ne 1$. -/
theorem disproof_thm_totalcliques_ng_unnormalized_example :
    ¬ TendstoInProbability Filter.atTop (fun n ↦ girgMeasure 1 1 (21 / 10) 2 n)
      (fun n ω ↦ girgCliqueCount 3 ω / (n : ℝ) ^ ((3 - (21 / 10 : ℝ)) * (3 : ℝ) / 2))
      (girgJNG 1 (21 / 10) 2 3 /
        ((girgMean 1 (21 / 10)) ^ (((21 / 10 : ℝ) - 1) * (3 : ℝ) / 2) *
          ((3 : ℕ).factorial : ℝ))) := by
  have hk : ((3 : ℕ) : ℝ) > 2 / (3 - (21 / 10 : ℝ)) := by norm_num
  have h_ne : ((21 / 10 : ℝ) - 1) * (1 : ℝ) ^ ((21 / 10 : ℝ) - 1) ≠ 1 := by
    rw [Real.one_rpow, mul_one]; norm_num
  simpa only [Nat.cast_ofNat] using
    disproof_thm_totalcliques_ng_unnormalized Nat.zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) hk h_ne

/-! ### 2. Discrepancy 4b — Printed Geometric Limit & $w_1 w_j$ Typo -/

/-- Disproof of the literal printed Theorem 2(ii) (``(ii)) limit
$J^{\mathrm{G}} / (\mu^{1 - k} k!)$ omitting $((\tau - 1) w_0^{\tau - 1})^k$ and inverting
$\mu^{1 - k}$ in the denominator, whenever
$((\tau - 1) w_0^{\tau - 1})^k \ne \mu^{2 (k - 1)}$. -/
theorem disproof_thm_totalcliques_g_printed {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ))
    (h_ne : ((τ - 1) * w₀ ^ (τ - 1)) ^ k ≠ (girgMean w₀ τ) ^ (2 * ((k : ℝ) - 1))) :
    ¬ TendstoInProbability Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun n ω ↦ girgCliqueCount k ω / (n : ℝ))
      (girgJG d w₀ τ γ k / ((girgMean w₀ τ) ^ (1 - (k : ℝ)) * (k.factorial : ℝ))) := by
  intro hprint
  have hτ₁ : 1 < τ := by linarith
  let _ : ∀ n, IsProbabilityMeasure (girgMeasure d w₀ τ γ n) := fun n ↦
    isProbabilityMeasure_girgMeasure hw₀ hτ₁ γ n
  have heq := (thm_totalcliques_g hd hw₀ hτ₂ hτ₃ hγ hk₁ hk).unique hprint
  rw [girgGPrefactor_def] at heq
  have hJ_pos : 0 < girgJG d w₀ τ γ k := girgJG_pos hd hw₀ hτ₂ hτ₃ hγ hk₁ hk
  have hμ_pos : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hpow1_ne : (girgMean w₀ τ) ^ ((k : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hμ_pos _).ne'
  have hpow2_ne : (girgMean w₀ τ) ^ (1 - (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hμ_pos _).ne'
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul : ((τ - 1) * w₀ ^ (τ - 1)) ^ k * (girgMean w₀ τ) ^ (1 - (k : ℝ)) =
      (girgMean w₀ τ) ^ ((k : ℝ) - 1) := by
    field_simp [hpow1_ne, hpow2_ne, hfac_ne, hJ_pos.ne'] at heq
    exact heq
  apply h_ne
  calc ((τ - 1) * w₀ ^ (τ - 1)) ^ k
      = (girgMean w₀ τ) ^ ((k : ℝ) - 1) / (girgMean w₀ τ) ^ (1 - (k : ℝ)) :=
        (eq_div_iff hpow2_ne).mpr hmul
    _ = (girgMean w₀ τ) ^ (((k : ℝ) - 1) - (1 - (k : ℝ))) := (Real.rpow_sub hμ_pos _ _).symm
    _ = (girgMean w₀ τ) ^ (2 * ((k : ℝ) - 1)) := by congr 1; ring

/-- Concrete geometric counterexample to the printed limit in Theorem 2(ii) at
$(d, w_0, \tau, \gamma, k) = (1, 1, 27 / 10, 2, 3)$, where
$((\tau - 1) w_0^{\tau - 1})^3 = 4913 / 1000 \ne 83521 / 2401 = (17 / 7)^4$. -/
theorem disproof_thm_totalcliques_g_printed_example :
    ¬ TendstoInProbability Filter.atTop (fun n ↦ girgMeasure 1 1 (27 / 10) 2 n)
      (fun n ω ↦ girgCliqueCount 3 ω / (n : ℝ))
      (girgJG 1 1 (27 / 10) 2 3 /
        ((girgMean 1 (27 / 10)) ^ (1 - (3 : ℝ)) * ((3 : ℕ).factorial : ℝ))) := by
  have hk : ((3 : ℕ) : ℝ) < 2 / (3 - (27 / 10 : ℝ)) := by norm_num
  have h_ne : (((27 / 10 : ℝ) - 1) * (1 : ℝ) ^ ((27 / 10 : ℝ) - 1)) ^ (3 : ℕ) ≠
      (girgMean 1 (27 / 10)) ^ (2 * (((3 : ℕ) : ℝ) - 1)) := by
    rw [Real.one_rpow, girgMean_def]
    rw [show (2 : ℝ) * (((3 : ℕ) : ℝ) - 1) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  simpa only [Nat.cast_ofNat] using disproof_thm_totalcliques_g_printed Nat.zero_lt_one
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by decide) hk h_ne

/-- Concrete witness at $(d, w_0, \tau, \gamma, k) = (1, 1, 27 / 10, 2, 3)$ showing that the
literal $w_1 w_j$ integrand printed in Eq. `\eqref{eq:JG}` diverges (`girgJGTypoLintegral = ⊤`).
-/
theorem disproof_thm_totalcliques_g_w1wj_typo_diverges :
    girgJGTypoLintegral 1 1 (27 / 10) 2 3 = ⊤ :=
  girgJGTypoLintegral_eq_top Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by decide)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses (Theorems 1–3, Lemmas 4–5) -/

/-- Joint intended-domain non-vacuity witness in the non-geometric regime at
$(d, w_0, \tau, \gamma, k, \varepsilon) = (1, 1, 21 / 10, 2, 3, 1 / 4)$ establishing all standing
and regime hypotheses simultaneously alongside the conclusions of Theorems 1–3 and Lemmas 4–5
(for $p = 1 / 2$). -/
theorem girg_nonvacuity_ng_example :
    IsProbabilityMeasure (girgMeasure 1 1 (21 / 10) 2 3) ∧
    (3 : ℕ) ≤ 3 ∧
    (3 : ℝ) > 2 / (3 - (21 / 10 : ℝ)) ∧
    (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    (1 / 4 : ℝ) * 1 < 1 ∧
    (∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ girgExponent 1 (21 / 10) 2 3
          (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ≤
        ∫ ω, girgLocalizedCliqueCount 1 1 (21 / 10) n 3 (1 / 4)
          (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ω
          ∂girgMeasure 1 1 (21 / 10) 2 n) ∧
    (∀ (α : Fin 3 → ℝ) (β : {i : Fin 3 // 0 < i.1} → Fin 1 → ℝ),
      (∀ i, 0 ≤ α i) → (∀ i h, β i h ≤ 0) →
        ((∀ (α' : Fin 3 → ℝ) (β' : {i : Fin 3 // 0 < i.1} → Fin 1 → ℝ),
          (∀ i, 0 ≤ α' i) → (∀ i h, β' i h ≤ 0) →
            girgExponent 1 (21 / 10) 2 3 α' β' ≤ girgExponent 1 (21 / 10) 2 3 α β) ↔
          α = girgOptAlpha (21 / 10) 3 ∧ β = girgOptBeta 1 (21 / 10) 3)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦
        variance
            (girgLocalizedCliqueCount 1 1 (21 / 10) n 3 (1 / 4)
              (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3))
            (girgMeasure 1 1 (21 / 10) 2 n) /
          (∫ ω, girgLocalizedCliqueCount 1 1 (21 / 10) n 3 (1 / 4)
              (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ω
            ∂girgMeasure 1 1 (21 / 10) 2 n) ^ 2)
      Filter.atTop (nhds 0) ∧
    (∃ c > 0, Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure 1 1 (21 / 10) 2 n).real
        {ω | girgLocalizedCliqueCount 1 1 (21 / 10) n 3 (1 / 4)
            (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ω /
          (n : ℝ) ^ girgExponent 1 (21 / 10) 2 3
            (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ≤ c})
      Filter.atTop (nhds 0)) ∧
    girgJNGLintegral 1 (21 / 10) 2 3 < ⊤ ∧
    0 < girgJNG 1 (21 / 10) 2 3 ∧
    TendstoInProbability Filter.atTop (fun n ↦ girgMeasure 1 1 (21 / 10) 2 n)
      (fun n ω ↦ girgCliqueCount 3 ω / (n : ℝ) ^ ((3 - (21 / 10 : ℝ)) * (3 : ℝ) / 2))
      (girgNGPrefactor 1 (21 / 10) 3 * girgJNG 1 (21 / 10) 2 3) ∧
    IsThetaInProb Filter.atTop (fun n ↦ girgMeasure 1 1 (21 / 10) 2 n)
      (fun _ ω ↦ girgCliqueCount 3 ω)
      (fun n ↦ (n : ℝ) ^ ((3 - (21 / 10 : ℝ)) * (3 : ℝ) / 2)) ∧
    ((fun n : ℕ ↦ ∫ ω, girgCliqueCount 3 ω ∂girgMeasure 1 1 (21 / 10) 2 n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ max 1 ((3 - (21 / 10 : ℝ)) * (3 : ℝ) / 2))) ∧
    (∃ ε' > 0, ∀ (n : ℕ) (v : Fin 3 ↪ Fin n),
      (1 / 2 : ℝ) ≤ ((girgMeasure 1 1 (21 / 10) 2 n)[|girgCliqueEvent v]).real
        (girgWNGEvent 1 1 (21 / 10) n 3 ε' v)) := by
  have hk_ng : ((3 : ℕ) : ℝ) > 2 / (3 - (21 / 10 : ℝ)) := by norm_num
  have hk_ne : ((3 : ℕ) : ℝ) ≠ 2 / (3 - (21 / 10 : ℝ)) := by norm_num
  refine ⟨isProbabilityMeasure_girgMeasure zero_lt_one (by norm_num) 2 3, le_rfl,
    by simpa only [Nat.cast_ofNat] using hk_ng, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm_lowerbound_expected Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (girgOptAlpha_nonneg' _ _) (girgOptBeta_nonpos' _ _ _)
  · intro α β hα hβ
    exact thm_lowerbound_argmax Nat.zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by decide) hk_ne hα hβ
  · exact lemma_selfaveraging Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact thm_lowerbound_prob Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact lemma_integralconvergence_ng Nat.zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hk_ng
  · exact girgJNG_pos Nat.zero_lt_one (by norm_num) (by norm_num) (by norm_num) hk_ng
  · simpa only [Nat.cast_ofNat] using thm_totalcliques_ng Nat.zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) hk_ng
  · simpa only [Nat.cast_ofNat] using thm_totalcliques_ng_isThetaInProb Nat.zero_lt_one
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) hk_ng
  · simpa only [Nat.cast_ofNat] using expectation_girgCliqueCount_isBigO_max Nat.zero_lt_one
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by decide) hk_ne
  · exact thm_typicalcliques_ng Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hk_ng ⟨by norm_num, by norm_num⟩

/-- Joint intended-domain non-vacuity witness in the geometric regime at
$(d, w_0, \tau, \gamma, k, \varepsilon) = (1, 1, 27 / 10, 2, 3, 1 / 4)$ establishing all standing
and regime hypotheses simultaneously alongside the conclusions of Theorems 1–3 and Lemmas 4–5
(for $p = 1 / 2$). -/
theorem girg_nonvacuity_g_example :
    IsProbabilityMeasure (girgMeasure 1 1 (27 / 10) 2 3) ∧
    (3 : ℕ) ≤ 3 ∧
    (3 : ℝ) < 2 / (3 - (27 / 10 : ℝ)) ∧
    (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    (1 / 4 : ℝ) * 1 < 1 ∧
    (∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ girgExponent 1 (27 / 10) 2 3
          (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ≤
        ∫ ω, girgLocalizedCliqueCount 1 1 (27 / 10) n 3 (1 / 4)
          (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ω
          ∂girgMeasure 1 1 (27 / 10) 2 n) ∧
    (∀ (α : Fin 3 → ℝ) (β : {i : Fin 3 // 0 < i.1} → Fin 1 → ℝ),
      (∀ i, 0 ≤ α i) → (∀ i h, β i h ≤ 0) →
        ((∀ (α' : Fin 3 → ℝ) (β' : {i : Fin 3 // 0 < i.1} → Fin 1 → ℝ),
          (∀ i, 0 ≤ α' i) → (∀ i h, β' i h ≤ 0) →
            girgExponent 1 (27 / 10) 2 3 α' β' ≤ girgExponent 1 (27 / 10) 2 3 α β) ↔
          α = girgOptAlpha (27 / 10) 3 ∧ β = girgOptBeta 1 (27 / 10) 3)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦
        variance
            (girgLocalizedCliqueCount 1 1 (27 / 10) n 3 (1 / 4)
              (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3))
            (girgMeasure 1 1 (27 / 10) 2 n) /
          (∫ ω, girgLocalizedCliqueCount 1 1 (27 / 10) n 3 (1 / 4)
              (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ω
            ∂girgMeasure 1 1 (27 / 10) 2 n) ^ 2)
      Filter.atTop (nhds 0) ∧
    (∃ c > 0, Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure 1 1 (27 / 10) 2 n).real
        {ω | girgLocalizedCliqueCount 1 1 (27 / 10) n 3 (1 / 4)
            (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ω /
          (n : ℝ) ^ girgExponent 1 (27 / 10) 2 3
            (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ≤ c})
      Filter.atTop (nhds 0)) ∧
    girgJGLintegral 1 1 (27 / 10) 2 3 < ⊤ ∧
    0 < girgJG 1 1 (27 / 10) 2 3 ∧
    TendstoInProbability Filter.atTop (fun n ↦ girgMeasure 1 1 (27 / 10) 2 n)
      (fun n ω ↦ girgCliqueCount 3 ω / (n : ℝ))
      (girgGPrefactor 1 (27 / 10) 3 * girgJG 1 1 (27 / 10) 2 3) ∧
    IsThetaInProb Filter.atTop (fun n ↦ girgMeasure 1 1 (27 / 10) 2 n)
      (fun _ ω ↦ girgCliqueCount 3 ω) (fun n ↦ (n : ℝ)) ∧
    ((fun n : ℕ ↦ ∫ ω, girgCliqueCount 3 ω ∂girgMeasure 1 1 (27 / 10) 2 n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ max 1 ((3 - (27 / 10 : ℝ)) * (3 : ℝ) / 2))) ∧
    (∃ ε' > 0, ∀ (n : ℕ) (v : Fin 3 ↪ Fin n),
      (1 / 2 : ℝ) ≤ ((girgMeasure 1 1 (27 / 10) 2 n)[|girgCliqueEvent v]).real
        (girgWGEvent 1 1 (27 / 10) n 3 ε' v)) := by
  have hk_g : ((3 : ℕ) : ℝ) < 2 / (3 - (27 / 10 : ℝ)) := by norm_num
  have hk_ne : ((3 : ℕ) : ℝ) ≠ 2 / (3 - (27 / 10 : ℝ)) := by norm_num
  refine ⟨isProbabilityMeasure_girgMeasure zero_lt_one (by norm_num) 2 3, le_rfl,
    by simpa only [Nat.cast_ofNat] using hk_g, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm_lowerbound_expected Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (girgOptAlpha_nonneg' _ _) (girgOptBeta_nonpos' _ _ _)
  · intro α β hα hβ
    exact thm_lowerbound_argmax Nat.zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by decide) hk_ne hα hβ
  · exact lemma_selfaveraging Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact thm_lowerbound_prob Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact lemma_integralconvergence_g Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) hk_g
  · exact girgJG_pos Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by decide) hk_g
  · exact thm_totalcliques_g Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) hk_g
  · exact thm_totalcliques_g_isThetaInProb Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) hk_g
  · simpa only [Nat.cast_ofNat] using expectation_girgCliqueCount_isBigO_max Nat.zero_lt_one
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by decide) hk_ne
  · exact thm_typicalcliques_g Nat.zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by decide) hk_g ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2106_01875

end

end
