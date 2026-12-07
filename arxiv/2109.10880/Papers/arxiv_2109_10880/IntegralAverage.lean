module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_10880.SymmetricGauge
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Extended Geometric-Mean Integrals and Simultaneous Integral Approximation

This module develops the probability-space integration and simultaneous convex-combination
approximation machinery used for integral-average majorization and log-majorization in
`arXiv:2109.10880`:

* `expIntegralLog`: extended geometric-mean integral `exp (∫ log h dν)` implementing the convention
  `log 0 = -∞` and `exp (-∞) = 0`, together with monotonicity and squeezed convergence of
  regularized integrals `tendsto_exp_integral_log_add`.
* `exists_convex_comb_integral_approx`: simultaneous finite convex-combination approximation of `m`
  bounded measurable probability integrals on `(Ω, ν)`.
* `integral_exp_log_symmetricGauge_le`, `expIntegralLog_symmetricGauge_le`: integral symmetric
  gauge Hölder inequalities.
* `seminorm_integral_le`, `symmetricGauge_integral_le_of_weaklySubmajorizedBy`: Bochner Jensen
  dominance for symmetric gauge seminorms.

## Main declarations

* `Papers.arxiv_2109_10880.expIntegralLog`
* `Papers.arxiv_2109_10880.tendsto_exp_integral_log_add`
* `Papers.arxiv_2109_10880.exists_convex_comb_integral_approx`
* `Papers.arxiv_2109_10880.integral_exp_log_symmetricGauge_le`
* `Papers.arxiv_2109_10880.expIntegralLog_symmetricGauge_le`
* `Papers.arxiv_2109_10880.seminorm_integral_le`
* `Papers.arxiv_2109_10880.symmetricGauge_integral_le_of_weaklySubmajorizedBy`

## Source correspondence

Read against `TProd_Major_Ind_v3.tex` (`arXiv:2109.10880v2`):

* Line 783 convention (`log 0 = -∞`, `exp(-∞) = 0`) and `\label{eq:35}`--`\label{eq:42}`:
  `expIntegralLog`, `tendsto_exp_integral_log_add`, `exists_convex_comb_integral_approx`,
  `integral_exp_log_symmetricGauge_le`, `expIntegralLog_symmetricGauge_le`,
  `seminorm_integral_le`, `symmetricGauge_integral_le_of_weaklySubmajorizedBy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10880

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal

section IntegralHelpers

private lemma aestronglyMeasurable_fin_pi {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r : ℕ} {g : Ω → Fin r → ℝ} (hg : ∀ j, AEStronglyMeasurable (fun τ ↦ g τ j) ν) :
    AEStronglyMeasurable g ν := by
  have heq : g = ∑ j : Fin r, fun τ ↦ g τ j • Pi.single j (1 : ℝ) := by
    ext τ k
    classical
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact aestronglyMeasurable_sum univ fun j _ ↦ (hg j).smul_const (Pi.single j (1 : ℝ))

private lemma aestronglyMeasurable_log_comp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h ν) :
    AEStronglyMeasurable (fun τ ↦ Real.log (h τ)) ν :=
  (Real.measurable_log.comp_aemeasurable hh.aemeasurable).aestronglyMeasurable

/-- **Extended geometric-mean integral** `exp (∫ τ, log (h τ) ∂ν)` implementing the convention
`log 0 = -∞` and `exp (-∞) = 0`: equals `Real.exp (∫ τ, Real.log (h τ) ∂ν)` whenever `h` is
almost everywhere strictly positive and `Real.log ∘ h` is `ν`-integrable, and `0` otherwise. -/
noncomputable def expIntegralLog {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (h : Ω → ℝ) : ℝ :=
  have := Classical.propDecidable
  if (∀ᵐ τ ∂ν, 0 < h τ) ∧ Integrable (fun τ ↦ Real.log (h τ)) ν then
    Real.exp (∫ τ, Real.log (h τ) ∂ν)
  else 0

theorem expIntegralLog_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (h : Ω → ℝ) :
    expIntegralLog ν h =
      have := Classical.propDecidable
      if (∀ᵐ τ ∂ν, 0 < h τ) ∧ Integrable (fun τ ↦ Real.log (h τ)) ν then
        Real.exp (∫ τ, Real.log (h τ) ∂ν)
      else 0 := by
  rw [expIntegralLog]

/-- `expIntegralLog ν h` is always nonnegative. -/
@[simp]
theorem expIntegralLog_nonneg {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (h : Ω → ℝ) :
    0 ≤ expIntegralLog ν h := by
  classical
  rw [expIntegralLog_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- `expIntegralLog ν h` is strictly positive iff `0 < h` almost everywhere and `log ∘ h` is
integrable. -/
@[simp]
theorem expIntegralLog_pos_iff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (h : Ω → ℝ) :
    0 < expIntegralLog ν h ↔ (∀ᵐ τ ∂ν, 0 < h τ) ∧ Integrable (fun τ ↦ Real.log (h τ)) ν := by
  classical
  rw [expIntegralLog_def]
  split_ifs with hcond
  · simp [Real.exp_pos, hcond]
  · simp [hcond]

/-- Evaluation of `expIntegralLog` when `h` is a.e. positive and `log ∘ h` is integrable. -/
theorem expIntegralLog_eq_exp_of_ae_pos_integrable {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {h : Ω → ℝ} (hpos : ∀ᵐ τ ∂ν, 0 < h τ)
    (hint : Integrable (fun τ ↦ Real.log (h τ)) ν) :
    expIntegralLog ν h = Real.exp (∫ τ, Real.log (h τ) ∂ν) := by
  classical
  rw [expIntegralLog_def]
  split_ifs with hc
  · rfl
  · exact absurd ⟨hpos, hint⟩ hc

/-- Congruence of `expIntegralLog` under almost-everywhere equality. -/
theorem expIntegralLog_congr_ae {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {h₁ h₂ : Ω → ℝ} (h : h₁ =ᵐ[ν] h₂) :
    expIntegralLog ν h₁ = expIntegralLog ν h₂ := by
  classical
  have hpos : (∀ᵐ τ ∂ν, 0 < h₁ τ) ↔ (∀ᵐ τ ∂ν, 0 < h₂ τ) :=
    eventually_congr (h.mono fun _ hτ ↦ by rw [hτ])
  have hlog : (fun τ ↦ Real.log (h₁ τ)) =ᵐ[ν] fun τ ↦ Real.log (h₂ τ) :=
    h.mono fun _ hτ ↦ congr_arg Real.log hτ
  rw [expIntegralLog_def, expIntegralLog_def]
  split_ifs with hc₁ hc₂ hc₂
  · rw [integral_congr_ae hlog]
  · exact absurd ⟨hpos.mp hc₁.1, hc₁.2.congr hlog⟩ hc₂
  · exact absurd ⟨hpos.mpr hc₂.1, hc₂.2.congr hlog.symm⟩ hc₁
  · rfl

/-- On a probability space, if `h ≤ M` a.e. with `0 ≤ M`, then `expIntegralLog ν h ≤ M`. -/
theorem expIntegralLog_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {h : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hle : ∀ᵐ τ ∂ν, h τ ≤ M) :
    expIntegralLog ν h ≤ M := by
  classical
  rw [expIntegralLog_def]
  split_ifs with hc
  · have hM_pos : 0 < M := by
      obtain ⟨τ, hτ_pos, hτ_le⟩ := (hc.1.and hle).exists
      exact hτ_pos.trans_le hτ_le
    have hlog_le : ∀ᵐ τ ∂ν, Real.log (h τ) ≤ Real.log M :=
      (hc.1.and hle).mono fun τ ⟨hτ_pos, hτ_le⟩ ↦ Real.log_le_log hτ_pos hτ_le
    have hint_le := integral_mono_ae hc.2 (integrable_const (Real.log M)) hlog_le
    rw [integral_const, probReal_univ, one_smul] at hint_le
    exact (Real.exp_le_exp.mpr hint_le).trans_eq (Real.exp_log hM_pos)
  · exact hM

/-- On a probability space, if `h` is a.e. strongly measurable and uniformly bounded between
`δ > 0` and `M`, then `log ∘ h` is integrable and `expIntegralLog ν h = exp (∫ log h dν)`. -/
theorem expIntegralLog_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {h : Ω → ℝ} (hh : AEStronglyMeasurable h ν)
    {δ M : ℝ} (hδ : 0 < δ) (hbdd : ∀ᵐ τ ∂ν, δ ≤ h τ ∧ h τ ≤ M) :
    Integrable (fun τ ↦ Real.log (h τ)) ν ∧
      expIntegralLog ν h = Real.exp (∫ τ, Real.log (h τ) ∂ν) := by
  have hpos : ∀ᵐ τ ∂ν, 0 < h τ := hbdd.mono fun _ hτ ↦ hδ.trans_le hτ.1
  have hlog_meas : AEStronglyMeasurable (fun τ ↦ Real.log (h τ)) ν :=
    aestronglyMeasurable_log_comp hh
  have hint : Integrable (fun τ ↦ Real.log (h τ)) ν := by
    refine Integrable.of_bound hlog_meas (max |Real.log δ| |Real.log M|) ?_
    refine hbdd.mono fun τ ⟨h1, h2⟩ ↦ ?_
    have hl1 : Real.log δ ≤ Real.log (h τ) := Real.log_le_log hδ h1
    have hl2 : Real.log (h τ) ≤ Real.log M := Real.log_le_log (hδ.trans_le h1) h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log M|],
      by linarith [le_abs_self (Real.log M), le_max_right |Real.log δ| |Real.log M|]⟩
  exact ⟨hint, expIntegralLog_eq_exp_of_ae_pos_integrable hpos hint⟩

/-- Monotonicity of `expIntegralLog` under a.e. order and integrability of the dominating
function. -/
theorem expIntegralLog_mono {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {h₁ h₂ : Ω → ℝ} (hh₂ : AEStronglyMeasurable h₂ ν)
    (h₂_int : Integrable h₂ ν) (hle : ∀ᵐ τ ∂ν, h₁ τ ≤ h₂ τ) :
    expIntegralLog ν h₁ ≤ expIntegralLog ν h₂ := by
  classical
  rw [expIntegralLog_def]
  split_ifs with hc₁
  · have hpos₂ : ∀ᵐ τ ∂ν, 0 < h₂ τ :=
      (hc₁.1.and hle).mono fun _ ⟨h1, h12⟩ ↦ h1.trans_le h12
    have hlog_le : ∀ᵐ τ ∂ν, Real.log (h₁ τ) ≤ Real.log (h₂ τ) :=
      (hc₁.1.and hle).mono fun _ ⟨h1, h12⟩ ↦ Real.log_le_log h1 h12
    have hint₂ : Integrable (fun τ ↦ Real.log (h₂ τ)) ν := by
      refine Integrable.mono' (hc₁.2.norm.add h₂_int.norm) (aestronglyMeasurable_log_comp hh₂) ?_
      refine (hc₁.1.and hle).mono fun τ ⟨h1, h12⟩ ↦ ?_
      have h2 : 0 < h₂ τ := h1.trans_le h12
      have hupper : Real.log (h₂ τ) ≤ h₂ τ :=
        (Real.log_le_sub_one_of_pos h2).trans (by linarith)
      have hlower : Real.log (h₁ τ) ≤ Real.log (h₂ τ) := Real.log_le_log h1 h12
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log (h₁ τ)), abs_nonneg (h₂ τ)],
        by linarith [le_abs_self (h₂ τ), abs_nonneg (Real.log (h₁ τ))]⟩
    rw [expIntegralLog_eq_exp_of_ae_pos_integrable hpos₂ hint₂, Real.exp_le_exp]
    exact integral_mono_ae hc₁.2 hint₂ hlog_le
  · exact expIntegralLog_nonneg ν h₂

private lemma tendsto_exp_integral_log_add_inv_succ {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {h : Ω → ℝ} (hh : AEStronglyMeasurable h ν)
    {M : ℝ} (_hM : 0 ≤ M) (hbdd : ∀ᵐ τ ∂ν, 0 ≤ h τ ∧ h τ ≤ M) :
    Tendsto (fun k : ℕ ↦ Real.exp (∫ τ, Real.log (h τ + 1 / ((k : ℝ) + 1)) ∂ν))
      atTop (𝓝 (expIntegralLog ν h)) := by
  classical
  set δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ_le_one : ∀ k, δ k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hδ_anti : Antitone δ := fun a b hab ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set C : ℝ := Real.log (M + 1)
  set φ : ℕ → Ω → ℝ≥0∞ := fun k τ ↦ ENNReal.ofReal (C - Real.log (h τ + δ k))
  have hlog_int : ∀ k, Integrable (fun τ ↦ Real.log (h τ + δ k)) ν := fun k ↦
    (expIntegralLog_of_pos_bdd (h := fun τ ↦ h τ + δ k) (M := M + δ k) ν
      (hh.add aestronglyMeasurable_const) (hδ_pos k)
      (hbdd.mono fun τ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)).1
  have hφ_meas : ∀ k, AEMeasurable (φ k) ν := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_const.sub (hlog_int k).aestronglyMeasurable.aemeasurable)
  have hφ_mono : ∀ᵐ τ ∂ν, Monotone fun k ↦ φ k τ := by
    refine hbdd.mono fun τ ⟨h0, _⟩ a b hab ↦ ENNReal.ofReal_le_ofReal ?_
    exact sub_le_sub_left (Real.log_le_log (by linarith [hδ_pos b]) (by linarith [hδ_anti hab])) C
  have hφ_lint : ∀ k, ∫⁻ τ, φ k τ ∂ν =
      ENNReal.ofReal (C - ∫ τ, Real.log (h τ + δ k) ∂ν) := fun k ↦ by
    have hsub_int : Integrable (fun τ ↦ C - Real.log (h τ + δ k)) ν :=
      (integrable_const C).sub (hlog_int k)
    have hsub_nn : 0 ≤ᵐ[ν] fun τ ↦ C - Real.log (h τ + δ k) :=
      hbdd.mono fun τ ⟨_h0, _hle⟩ ↦ sub_nonneg.mpr <|
        Real.log_le_log (by linarith [hδ_pos k]) (by linarith [hδ_le_one k])
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn,
      integral_sub (integrable_const C) (hlog_int k), integral_const, probReal_univ, one_smul]
  have hmct : ∫⁻ τ, (⨆ k, φ k τ) ∂ν = ⨆ k, ∫⁻ τ, φ k τ ∂ν :=
    lintegral_iSup' hφ_meas hφ_mono
  have hsup_zero : ∀ τ, h τ = 0 → (⨆ k, φ k τ) = ⊤ := fun τ hτ0 ↦ by
    by_contra hne
    set S := ⨆ k, φ k τ
    have hdiv_zero : ∀ k : ℕ, Real.log (δ k) = -Real.log ((k : ℝ) + 1) := fun k ↦ by
      simp [δ, Real.log_inv]
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (S.toReal + 1 - C))
    have hk_log : S.toReal + 1 - C < Real.log ((k : ℝ) + 1) := by
      rw [← Real.log_exp (S.toReal + 1 - C)]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    have hle : φ k τ ≤ S := le_iSup (fun n ↦ φ n τ) k
    have hS_eq : ENNReal.ofReal S.toReal = S := ENNReal.ofReal_toReal hne
    have hlt : S < φ k τ := by
      rw [← hS_eq]
      have hlt' : ENNReal.ofReal S.toReal < ENNReal.ofReal (C + Real.log ((k : ℝ) + 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
      simpa [φ, hτ0, hdiv_zero k, sub_neg_eq_add] using hlt'
    exact not_lt_of_ge hle hlt
  have hsup_pos : ∀ τ, 0 < h τ → h τ ≤ M →
      (⨆ k, φ k τ) = ENNReal.ofReal (C - Real.log (h τ)) := fun τ hτ_pos _ ↦ by
    have htend_real : Tendsto (fun k ↦ C - Real.log (h τ + δ k)) atTop
        (𝓝 (C - Real.log (h τ))) := by
      have hadd : Tendsto (fun k ↦ h τ + δ k) atTop (𝓝 (h τ)) := by
        simpa using tendsto_const_nhds.add hδ_lim
      exact tendsto_const_nhds.sub ((Real.continuousAt_log hτ_pos.ne').tendsto.comp hadd)
    have htend_enn : Tendsto (fun k ↦ φ k τ) atTop
        (𝓝 (ENNReal.ofReal (C - Real.log (h τ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
    have hmono_τ : Monotone (fun k ↦ φ k τ) := fun a b hab ↦
      ENNReal.ofReal_le_ofReal <|
        sub_le_sub_left (Real.log_le_log (by linarith [hδ_pos b]) (by linarith [hδ_anti hab])) C
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_τ) htend_enn
  set L := ⨆ k, ∫⁻ τ, φ k τ ∂ν
  rcases eq_or_ne L ⊤ with hL_top | hL_ne_top
  · have hexp0 : expIntegralLog ν h = 0 := by
      rw [expIntegralLog_def]
      split_ifs with hc
      · exfalso
        obtain ⟨hpos, hint⟩ := hc
        have hae_eq : (fun τ ↦ ⨆ k, φ k τ) =ᵐ[ν]
            fun τ ↦ ENNReal.ofReal (C - Real.log (h τ)) :=
          (hpos.and hbdd).mono fun τ ⟨h1, _, h2⟩ ↦ hsup_pos τ h1 h2
        have hsub_int : Integrable (fun τ ↦ C - Real.log (h τ)) ν :=
          (integrable_const C).sub hint
        have hlt : ∫⁻ τ, ENNReal.ofReal (C - Real.log (h τ)) ∂ν < ⊤ := by
          refine (lintegral_mono fun τ ↦ ?_).trans_lt hsub_int.2
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        rw [← lintegral_congr_ae hae_eq, hmct, hL_top] at hlt
        exact lt_irrefl ⊤ hlt
      · rfl
    rw [hexp0, Metric.tendsto_atTop]
    intro ε hε
    set R := Real.log (ε / 2)
    have hlt_top : ENNReal.ofReal (C - R) < L := by simp [hL_top]
    obtain ⟨k₀, hk₀⟩ := lt_iSup_iff.mp hlt_top
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hmono_lint : ∫⁻ τ, φ k₀ τ ∂ν ≤ ∫⁻ τ, φ k τ ∂ν :=
      lintegral_mono_ae (hφ_mono.mono fun τ hτ ↦ hτ hk)
    have hlt_k : ENNReal.ofReal (C - R) < ENNReal.ofReal (C - ∫ τ, Real.log (h τ + δ k) ∂ν) := by
      rw [← hφ_lint k]
      exact hk₀.trans_le hmono_lint
    have hint_lt_R : ∫ τ, Real.log (h τ + δ k) ∂ν < R := by
      have := ENNReal.ofReal_lt_ofReal_iff'.mp hlt_k
      linarith [this.1]
    have hexp_lt : Real.exp (∫ τ, Real.log (h τ + δ k) ∂ν) < ε / 2 :=
      (Real.exp_lt_exp.mpr hint_lt_R).trans_eq (Real.exp_log (half_pos hε))
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
    linarith
  · have hae_fin : ∀ᵐ τ ∂ν, (⨆ k, φ k τ) < ⊤ :=
      ae_lt_top' (AEMeasurable.iSup hφ_meas) (hmct.trans_lt hL_ne_top.lt_top).ne
    have hpos : ∀ᵐ τ ∂ν, 0 < h τ := by
      refine (hbdd.and hae_fin).mono fun τ ⟨⟨h0, _⟩, hfin⟩ ↦ ?_
      rcases h0.eq_or_lt with hτ0 | hτ_pos
      · rw [hsup_zero τ hτ0.symm] at hfin
        exact absurd hfin (lt_irrefl ⊤)
      · exact hτ_pos
    have hae_eq : (fun τ ↦ ⨆ k, φ k τ) =ᵐ[ν]
        fun τ ↦ ENNReal.ofReal (C - Real.log (h τ)) :=
      (hpos.and hbdd).mono fun τ ⟨h1, _, h2⟩ ↦ hsup_pos τ h1 h2
    have hsub_nn : 0 ≤ᵐ[ν] fun τ ↦ C - Real.log (h τ) :=
      (hpos.and hbdd).mono fun τ ⟨h1, _, h2⟩ ↦
        sub_nonneg.mpr (Real.log_le_log h1 (by linarith))
    have hsub_int : Integrable (fun τ ↦ C - Real.log (h τ)) ν := by
      refine ⟨aestronglyMeasurable_const.sub (aestronglyMeasurable_log_comp hh), ?_⟩
      have henorm_eq : (fun τ ↦ ‖C - Real.log (h τ)‖ₑ) =ᵐ[ν] fun τ ↦ ⨆ k, φ k τ := by
        refine (hsub_nn.and hae_eq).mono fun τ ⟨hnn, heq⟩ ↦ ?_
        dsimp only [Pi.zero_apply] at hnn heq ⊢
        rw [heq, Real.eNorm_eq_ofReal hnn]
      rw [HasFiniteIntegral, lintegral_congr_ae henorm_eq, hmct]
      exact hL_ne_top.lt_top
    have hint_log : Integrable (fun τ ↦ Real.log (h τ)) ν :=
      ((integrable_const C).sub hsub_int).congr (Eventually.of_forall fun τ ↦ by dsimp; ring)
    rw [expIntegralLog_eq_exp_of_ae_pos_integrable hpos hint_log]
    have hL_eq : L = ENNReal.ofReal (C - ∫ τ, Real.log (h τ) ∂ν) := by
      rw [← hmct, lintegral_congr_ae hae_eq,
        ← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn,
        integral_sub (integrable_const C) hint_log, integral_const, probReal_univ, one_smul]
    have hmono_seq : Monotone (fun k ↦ ∫⁻ τ, φ k τ ∂ν) := fun a b hab ↦
      lintegral_mono_ae (hφ_mono.mono fun τ hτ ↦ hτ hab)
    have htend_enn : Tendsto (fun k ↦ ∫⁻ τ, φ k τ ∂ν) atTop (𝓝 L) :=
      tendsto_atTop_iSup hmono_seq
    have htend_toReal := (ENNReal.tendsto_toReal hL_ne_top).comp htend_enn
    have hnn_k : ∀ k, 0 ≤ C - ∫ τ, Real.log (h τ + δ k) ∂ν := fun k ↦ by
      have hle : ∀ᵐ τ ∂ν, Real.log (h τ + δ k) ≤ C :=
        hbdd.mono fun τ ⟨_, h2⟩ ↦ Real.log_le_log (by linarith [hδ_pos k])
          (by linarith [hδ_le_one k])
      have hint_le := integral_mono_ae (hlog_int k) (integrable_const C) hle
      rw [integral_const, probReal_univ, one_smul] at hint_le
      linarith
    have hnn_lim : 0 ≤ C - ∫ τ, Real.log (h τ) ∂ν := by
      have := integral_nonneg_of_ae hsub_nn
      rw [integral_sub (integrable_const C) hint_log, integral_const, probReal_univ, one_smul]
        at this
      exact this
    have hfn_eq : ((ENNReal.toReal ∘ fun k ↦ ∫⁻ τ, φ k τ ∂ν)) =
        fun k ↦ C - ∫ τ, Real.log (h τ + δ k) ∂ν := by
      ext k
      simp [hφ_lint k, ENNReal.toReal_ofReal (hnn_k k)]
    rw [hfn_eq, hL_eq, ENNReal.toReal_ofReal hnn_lim] at htend_toReal
    have htend_int : Tendsto (fun k ↦ ∫ τ, Real.log (h τ + δ k) ∂ν) atTop
        (𝓝 (∫ τ, Real.log (h τ) ∂ν)) := by
      have hsub_t := (tendsto_const_nhds (x := C)).sub htend_toReal
      simpa only [sub_sub_cancel] using hsub_t
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp htend_int
    simpa only [Function.comp_def] using hexp

/-- **Monotone/squeezed convergence of regularized geometric-mean integrals**: on a probability
space, for any bounded nonnegative measurable `h` (`0 ≤ h τ ≤ M` a.e.) and any positive null
sequence `δSeq n → 0`, `exp (∫ log (h τ + δSeq n) dν)` converges to `expIntegralLog ν h`. -/
theorem tendsto_exp_integral_log_add {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {h : Ω → ℝ} (hh : AEStronglyMeasurable h ν)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ᵐ τ ∂ν, 0 ≤ h τ ∧ h τ ≤ M)
    {δSeq : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δSeq n) (hδ_lim : Tendsto δSeq atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.exp (∫ τ, Real.log (h τ + δSeq n) ∂ν))
      atTop (𝓝 (expIntegralLog ν h)) := by
  have href := tendsto_exp_integral_log_add_inv_succ ν hh hM hbdd
  have hlower : ∀ n, expIntegralLog ν h ≤ Real.exp (∫ τ, Real.log (h τ + δSeq n) ∂ν) := fun n ↦ by
    have heq := (expIntegralLog_of_pos_bdd (h := fun τ ↦ h τ + δSeq n)
      (δ := δSeq n) (M := M + δSeq n) ν (hh.add aestronglyMeasurable_const) (hδ_pos n)
      (hbdd.mono fun τ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)).2
    rw [← heq]
    refine expIntegralLog_mono (h₂ := fun τ ↦ h τ + δSeq n) ν
      (hh.add aestronglyMeasurable_const) ?_
      (Eventually.of_forall fun _τ ↦ by linarith [hδ_pos n])
    exact (Integrable.of_bound hh M (hbdd.mono fun τ ⟨h1, h2⟩ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2)).add (integrable_const (δSeq n))
  rw [Metric.tendsto_atTop] at href ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := href (ε / 2) (half_pos hε)
  have hδ_small : ∀ᶠ n in atTop, δSeq n ≤ 1 / ((K : ℝ) + 1) :=
    hδ_lim.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hδ_small
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle_K : Real.exp (∫ τ, Real.log (h τ + δSeq n) ∂ν) ≤
      Real.exp (∫ τ, Real.log (h τ + 1 / ((K : ℝ) + 1)) ∂ν) := by
    rw [Real.exp_le_exp]
    have hint_n := (expIntegralLog_of_pos_bdd (h := fun τ ↦ h τ + δSeq n)
      (δ := δSeq n) (M := M + δSeq n) ν (hh.add aestronglyMeasurable_const) (hδ_pos n)
      (hbdd.mono fun τ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)).1
    have hK_pos : 0 < 1 / ((K : ℝ) + 1) := by positivity
    have hint_K := (expIntegralLog_of_pos_bdd (h := fun τ ↦ h τ + 1 / ((K : ℝ) + 1))
      (δ := 1 / ((K : ℝ) + 1)) (M := M + 1 / ((K : ℝ) + 1)) ν
      (hh.add aestronglyMeasurable_const) hK_pos
      (hbdd.mono fun τ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)).1
    refine integral_mono_ae hint_n hint_K ?_
    exact hbdd.mono fun τ ⟨_h0, _⟩ ↦
      Real.log_le_log (by linarith [hδ_pos n]) (by linarith [hN n hn])
  have hdist_K := hK K le_rfl
  rw [Real.dist_eq] at hdist_K ⊢
  rw [abs_lt] at hdist_K
  rw [abs_of_nonneg (sub_nonneg.mpr (hlower n))]
  linarith

/-- **Simultaneous finite convex-combination approximation of probability integrals**: for any
family of `m` uniformly bounded a.e. strongly measurable functions `F · i` on a probability space
`(Ω, ν)` and any `ε > 0`, there exist `k ≥ 1`, sample points `pts : Fin k → Ω`, and strictly
positive weights `α : Fin k → ℝ` summing to `1` (with every `pts q` outside a prescribed null set)
approximating all `m` integrals `∫ τ, F τ i ∂ν` simultaneously within `ε`. -/
theorem exists_convex_comb_integral_approx {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {m : ℕ} {F : Ω → Fin m → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (fun τ ↦ F τ i) ν)
    {B : ℝ} (_hB : 0 ≤ B) (hbdd : ∀ᵐ τ ∂ν, ∀ i, |F τ i| ≤ B)
    {S : Set Ω} (hS : ∀ᵐ τ ∂ν, τ ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (pts : Fin k → Ω) (α : Fin k → ℝ),
      0 < k ∧ (∀ q, pts q ∈ S) ∧ (∀ q, 0 < α q) ∧ ∑ q : Fin k, α q = 1 ∧
      ∀ i : Fin m, |(∫ τ, F τ i ∂ν) - ∑ q : Fin k, α q * F (pts q) i| ≤ ε := by
  classical
  set F₀ : Ω → Fin m → ℝ := fun τ i ↦ (hF i).mk (fun ω ↦ F ω i) τ
  have hF₀_meas : ∀ i, Measurable (fun τ ↦ F₀ τ i) := fun i ↦ (hF i).measurable_mk
  have hF₀_ae : ∀ᵐ τ ∂ν, ∀ i, F₀ τ i = F τ i :=
    ae_all_iff.mpr fun i ↦ (hF i).ae_eq_mk.symm
  set G : Set Ω := {τ | (∀ i, F₀ τ i = F τ i) ∧ (∀ i, |F τ i| ≤ B) ∧ τ ∈ S}
  have hG_ae : ∀ᵐ τ ∂ν, τ ∈ G := (hF₀_ae.and (hbdd.and hS)).mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2⟩
  have hGc_null : ν Gᶜ = 0 := ae_iff.mp hG_ae
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * (B + 1) / ε)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hN_gt
    linarith [div_pos (by positivity : 0 < 2 * (B + 1)) hε]
  set δ : ℝ := 2 * (B + 1) / (N : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_ε : δ ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    linarith [(div_lt_iff₀ hε).mp hN_gt]
  set J : Fin N → Set ℝ := fun l ↦
    Set.Ico (-(B + 1) + (l : ℝ) * δ) (-(B + 1) + ((l : ℝ) + 1) * δ)
  have hJ_disj : Pairwise fun l₁ l₂ ↦ Disjoint (J l₁) (J l₂) := fun l₁ l₂ hne ↦ by
    change Disjoint (J l₁) (J l₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((l₁ : ℝ) + 1) ≤ (l₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hx₁.2, hx₂.1, mul_le_mul_of_nonneg_right hle hδ_pos.le]
    · have hle : ((l₂ : ℝ) + 1) ≤ (l₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hx₂.2, hx₁.1, mul_le_mul_of_nonneg_right hle hδ_pos.le]
  have hJ_cover : ∀ x : ℝ, |x| ≤ B → ∃ l : Fin N, x ∈ J l := fun x hx ↦ by
    rw [abs_le] at hx
    set t := (x + (B + 1)) / δ
    have ht_nn : 0 ≤ t := div_nonneg (by linarith) hδ_pos.le
    have hNδ : (N : ℝ) * δ = 2 * (B + 1) := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')
    have ht_lt : t < N := (div_lt_iff₀ hδ_pos).mpr (by linarith)
    set ln := ⌊t⌋₊
    have hln_lt : ln < N := (Nat.floor_lt ht_nn).mpr ht_lt
    refine ⟨⟨ln, hln_lt⟩, ?_, ?_⟩
    · have := (le_div_iff₀ hδ_pos).mp (Nat.floor_le ht_nn)
      dsimp only [J]; linarith
    · have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one t)
      dsimp only [J]; linarith
  set E : (Fin m → Fin N) → Set Ω := fun q ↦ ⋂ i : Fin m, (fun τ ↦ F₀ τ i) ⁻¹' J (q i)
  have hE_meas : ∀ q, MeasurableSet (E q) := fun q ↦
    MeasurableSet.iInter fun i ↦ (hF₀_meas i) measurableSet_Ico
  have hE_disj : Pairwise fun q₁ q₂ ↦ Disjoint (E q₁) (E q₂) := fun q₁ q₂ hne ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Set.disjoint_left.mpr fun τ h1 h2 ↦
      Set.disjoint_left.mp (hJ_disj hi) (Set.mem_iInter.mp h1 i) (Set.mem_iInter.mp h2 i)
  have hG_sub : G ⊆ ⋃ q : Fin m → Fin N, E q := fun τ hτ ↦ by
    have hex : ∀ i : Fin m, ∃ l : Fin N, F₀ τ i ∈ J l := fun i ↦
      hJ_cover (F₀ τ i) (hτ.1 i ▸ hτ.2.1 i)
    exact Set.mem_iUnion.mpr ⟨fun i ↦ (hex i).choose,
      Set.mem_iInter.mpr fun i ↦ (hex i).choose_spec⟩
  set U := ⋃ q : Fin m → Fin N, E q
  have hUc_null : ν Uᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hG_sub) hGc_null
  set Q := (univ : Finset (Fin m → Fin N)).filter fun q ↦ 0 < ν (E q)
  have hE_zero : ∀ q, q ∉ Q → ν (E q) = 0 := fun q hq ↦ by
    simp only [Q, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hq
    exact hq
  have hsum_enn : ∑ q ∈ Q, ν (E q) = 1 := by
    have huniv_eq : ν U = 1 :=
      (prob_compl_eq_zero_iff (μ := ν) (MeasurableSet.iUnion hE_meas)).mp hUc_null
    have hu : U = ⋃ q ∈ (univ : Finset (Fin m → Fin N)), E q := by simp [U]
    rw [hu, measure_biUnion_finset (fun q₁ _ q₂ _ h ↦ hE_disj h) (fun q _ ↦ hE_meas q)] at huniv_eq
    exact (sum_subset (filter_subset _ univ) (fun q _ hq ↦ hE_zero q hq)).trans huniv_eq
  have hQ_nonempty_cell : ∀ q ∈ Q, (E q ∩ G).Nonempty := fun q hq ↦ by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : E q ⊆ Gᶜ := fun τ hτE hτG ↦ by
      have : τ ∈ (∅ : Set Ω) := hempty ▸ ⟨hτE, hτG⟩
      exact this
    have h0 : ν (E q) = 0 := measure_mono_null hsub hGc_null
    exact (mem_filter.mp hq).2.ne' h0
  have hsum_real : ∑ q ∈ Q, (ν (E q)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun q _ ↦ measure_ne_top ν (E q)), hsum_enn, ENNReal.toReal_one]
  have hQ_ne : Q.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum_real
    exact zero_ne_one hsum_real
  set k := Q.card
  have hk_pos : 0 < k := card_pos.mpr hQ_ne
  set eqv := Q.equivFin
  set pick : {q // q ∈ Q} → Ω := fun q ↦ (hQ_nonempty_cell q.1 q.2).choose
  have hpick_mem : ∀ q : {q // q ∈ Q}, pick q ∈ E q.1 ∩ G :=
    fun q ↦ (hQ_nonempty_cell q.1 q.2).choose_spec
  refine ⟨k, fun j ↦ pick (eqv.symm j), fun j ↦ (ν (E (eqv.symm j).1)).toReal,
    hk_pos, fun j ↦ (hpick_mem (eqv.symm j)).2.2.2,
    fun j ↦ ENNReal.toReal_pos ((mem_filter.mp (eqv.symm j).2).2).ne' (measure_ne_top ν _), ?_,
    fun i ↦ ?_⟩
  · have h1 := (Equiv.sum_comp eqv.symm (fun q : {q // q ∈ Q} ↦ (ν (E q.1)).toReal)).symm
    rw [Finset.univ_eq_attach, sum_attach Q (fun q ↦ (ν (E q)).toReal)] at h1
    exact h1.symm.trans hsum_real
  · have hsum_reidx : (∑ j : Fin k, (ν (E (eqv.symm j).1)).toReal * F (pick (eqv.symm j)) i) =
        ∑ q ∈ Q.attach, (ν (E q.1)).toReal * F (pick q) i := by
      have h1 := Equiv.sum_comp eqv.symm
        (fun q : {q // q ∈ Q} ↦ (ν (E q.1)).toReal * F (pick q) i)
      rwa [Finset.univ_eq_attach] at h1
    rw [hsum_reidx]
    have hF_int : Integrable (fun τ ↦ F τ i) ν :=
      Integrable.of_bound (hF i) B (hbdd.mono fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hτ i)
    have hint_decomp : ∫ τ, F τ i ∂ν = ∑ q ∈ Q.attach, ∫ τ in E q.1, F τ i ∂ν := by
      have hae_U : ∫ τ, F τ i ∂ν = ∫ τ in U, F τ i ∂ν := by
        rw [← setIntegral_univ]
        refine (setIntegral_congr_set ?_).symm
        rw [MeasureTheory.ae_eq_set]
        refine ⟨?_, ?_⟩
        · have hempty : U \ Set.univ = ∅ := by ext; simp
          rw [hempty, measure_empty]
        · have hcompl : Set.univ \ U = Uᶜ := by ext; simp
          rw [hcompl]
          exact hUc_null
      have hu : U = ⋃ q ∈ (univ : Finset (Fin m → Fin N)), E q := by simp [U]
      rw [hae_U, hu, integral_biUnion_finset univ (fun q _ ↦ hE_meas q)
        (fun q₁ _ q₂ _ h ↦ hE_disj h) (fun q _ ↦ hF_int.integrableOn)]
      have hsub_sum : ∑ q ∈ univ, ∫ τ in E q, F τ i ∂ν = ∑ q ∈ Q, ∫ τ in E q, F τ i ∂ν :=
        (sum_subset (filter_subset _ univ) fun q _ hq ↦ by
          rw [setIntegral_measure_zero (fun τ ↦ F τ i) (hE_zero q hq)]).symm
      rw [hsub_sum, ← sum_attach Q (fun q ↦ ∫ τ in E q, F τ i ∂ν)]
    rw [hint_decomp]
    have hterm_eq : ∀ q : {q // q ∈ Q},
        (ν (E q.1)).toReal * F (pick q) i = ∫ _τ in E q.1, F (pick q) i ∂ν := fun q ↦ by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    have hsum_const : ∑ q ∈ Q.attach, (ν (E q.1)).toReal * F (pick q) i =
        ∑ q ∈ Q.attach, ∫ _τ in E q.1, F (pick q) i ∂ν :=
      sum_congr rfl fun q _ ↦ hterm_eq q
    rw [hsum_const, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hcell_bound : ∀ q : {q // q ∈ Q},
        |(∫ τ in E q.1, F τ i ∂ν) - ∫ _τ in E q.1, F (pick q) i ∂ν| ≤
          (ν (E q.1)).toReal * δ := fun q ↦ by
      rw [← integral_sub hF_int.integrableOn (integrableOn_const (measure_ne_top ν _)),
        ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hae_cell : ∀ᵐ τ ∂(ν.restrict (E q.1)), ‖F τ i - F (pick q) i‖ ≤ δ := by
        rw [ae_restrict_iff' (hE_meas q.1)]
        refine hG_ae.mono fun τ hτG hτE ↦ ?_
        have hτJ : F τ i ∈ J (q.1 i) := hτG.1 i ▸ Set.mem_iInter.mp hτE i
        have hpJ : F (pick q) i ∈ J (q.1 i) :=
          (hpick_mem q).2.1 i ▸ Set.mem_iInter.mp (hpick_mem q).1 i
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hτJ.1, hpJ.2], by linarith [hτJ.2, hpJ.1]⟩
      refine (integral_mono_ae (hF_int.integrableOn.sub
        (integrableOn_const (measure_ne_top ν _))).norm
        (integrableOn_const (measure_ne_top ν _)) hae_cell).trans ?_
      rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    refine (sum_le_sum fun q _ ↦ hcell_bound q).trans ?_
    rw [← sum_mul, sum_attach Q (fun q ↦ (ν (E q)).toReal), hsum_real, one_mul]
    exact hδ_le_ε

private lemma symmetricGauge_bdd_of_coord_bdd {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {x : Fin r → ℝ} {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hx : ∀ j, c ≤ x j ∧ x j ≤ M) :
    c * ρ (fun _ ↦ 1) ≤ ρ x ∧ ρ x ≤ M * ρ (fun _ ↦ 1) := by
  set e : Fin r → ℝ := fun _ ↦ 1
  have h1 : |c • e| ≤ |x| := fun j ↦ by
    simp [e, abs_of_pos hc, abs_of_pos (hc.trans_le (hx j).1), (hx j).1]
  have h2 : |x| ≤ |M • e| := fun j ↦ by
    simp [e, abs_of_pos hM, abs_of_pos (hc.trans_le (hx j).1), (hx j).2]
  have hl := hρ.apply_le_of_abs_le h1
  have hu := hρ.apply_le_of_abs_le h2
  rw [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_pos hc] at hl
  rw [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_pos hM] at hu
  exact ⟨hl, hu⟩

/-- **Integral symmetric gauge inequality** for positive uniformly bounded measurable families:
on a probability space `(Ω, ν)`, if `ρ` is a symmetric gauge seminorm and `0 < c ≤ g τ j ≤ M` a.e.,
then `ρ (fun j ↦ exp (∫ τ, log (g τ j) ∂ν)) ≤ exp (∫ τ, log (ρ (g τ)) ∂ν)`. -/
theorem integral_exp_log_symmetricGauge_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : Ω → Fin r → ℝ} (hg : ∀ j, AEStronglyMeasurable (fun τ ↦ g τ j) ν)
    {c M : ℝ} (hc : 0 < c) (hbdd : ∀ᵐ τ ∂ν, ∀ j, c ≤ g τ j ∧ g τ j ≤ M) :
    ρ (fun j : Fin r ↦ Real.exp (∫ τ, Real.log (g τ j) ∂ν)) ≤
      Real.exp (∫ τ, Real.log (ρ (g τ)) ∂ν) := by
  classical
  rcases symmetricGauge_eq_zero_or_pos hρ with hzero | hpos
  · rw [hzero]; exact (Real.exp_pos _).le
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Subsingleton.elim (fun j : Fin 0 ↦ Real.exp (∫ τ, Real.log (g τ j) ∂ν)) 0, map_zero]
      exact (Real.exp_pos _).le
    · set e : Fin r → ℝ := fun _ ↦ 1
      have hρe_pos : 0 < ρ e := hpos e (fun h ↦ one_ne_zero (congr_fun h ⟨0, hr⟩))
      have hM_pos : 0 < M := by
        obtain ⟨τ, hτ⟩ := hbdd.exists
        exact hc.trans_le ((hτ ⟨0, hr⟩).1.trans (hτ ⟨0, hr⟩).2)
      have hρg_bdd : ∀ τ, (∀ j, c ≤ g τ j ∧ g τ j ≤ M) →
          c * ρ e ≤ ρ (g τ) ∧ ρ (g τ) ≤ M * ρ e :=
        fun τ hτ ↦ symmetricGauge_bdd_of_coord_bdd hρ hc hM_pos hτ
      have hρg_meas : AEStronglyMeasurable (fun τ ↦ ρ (g τ)) ν :=
        (continuous_seminorm_fin ρ).comp_aestronglyMeasurable (aestronglyMeasurable_fin_pi hg)
      set F : Ω → Fin (r + 1) → ℝ := fun τ ↦
        Fin.snoc (fun j : Fin r ↦ Real.log (g τ j)) (Real.log (ρ (g τ)))
      have hF_meas : ∀ i : Fin (r + 1), AEStronglyMeasurable (fun τ ↦ F τ i) ν := fun i ↦
        Fin.lastCases (by simpa [F] using aestronglyMeasurable_log_comp hρg_meas)
          (fun j ↦ by simpa [F] using aestronglyMeasurable_log_comp (hg j)) i
      set B₁ := max |Real.log c| |Real.log M|
      set B₂ := max |Real.log (c * ρ e)| |Real.log (M * ρ e)|
      set B := max B₁ B₂
      have hB_nn : 0 ≤ B := le_max_of_le_left (le_max_of_le_left (abs_nonneg _))
      have hF_bdd : ∀ᵐ τ ∂ν, ∀ i : Fin (r + 1), |F τ i| ≤ B := by
        refine hbdd.mono fun τ hτ i ↦ ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [F, Fin.snoc_last]
          obtain ⟨hl, hu⟩ := hρg_bdd τ hτ
          have hlog_l := Real.log_le_log (mul_pos hc hρe_pos) hl
          have hlog_u := Real.log_le_log ((mul_pos hc hρe_pos).trans_le hl) hu
          refine (abs_le.mpr ⟨?_, ?_⟩).trans (le_max_right B₁ B₂)
          · linarith [neg_abs_le (Real.log (c * ρ e)),
              le_max_left |Real.log (c * ρ e)| |Real.log (M * ρ e)|]
          · linarith [le_abs_self (Real.log (M * ρ e)),
              le_max_right |Real.log (c * ρ e)| |Real.log (M * ρ e)|]
        · simp only [F, Fin.snoc_castSucc]
          have hlog_l := Real.log_le_log hc (hτ j).1
          have hlog_u := Real.log_le_log (hc.trans_le (hτ j).1) (hτ j).2
          refine (abs_le.mpr ⟨?_, ?_⟩).trans (le_max_left B₁ B₂)
          · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
          · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]
      set S : Set Ω := {τ | ∀ j, c ≤ g τ j ∧ g τ j ≤ M}
      have hex_seq : ∀ n : ℕ,
          ∃ (k : ℕ) (pts : Fin k → Ω) (α : Fin k → ℝ),
            0 < k ∧ (∀ q, pts q ∈ S) ∧ (∀ q, 0 < α q) ∧ ∑ q : Fin k, α q = 1 ∧
            ∀ i : Fin (r + 1),
              |(∫ τ, F τ i ∂ν) - ∑ q : Fin k, α q * F (pts q) i| ≤ 1 / ((n : ℝ) + 1) :=
        fun n ↦ exists_convex_comb_integral_approx ν hF_meas hB_nn hF_bdd hbdd (by positivity)
      set kSeq : ℕ → ℕ := fun n ↦ (hex_seq n).choose
      set ptsSeq : ∀ n, Fin (kSeq n) → Ω := fun n ↦ (hex_seq n).choose_spec.choose
      set αSeq : ∀ n, Fin (kSeq n) → ℝ := fun n ↦ (hex_seq n).choose_spec.choose_spec.choose
      have hspec := fun n ↦ (hex_seq n).choose_spec.choose_spec.choose_spec
      set lhsApprox : ℕ → ℝ := fun n ↦
        ρ (fun j : Fin r ↦ Real.exp (∑ q : Fin (kSeq n), αSeq n q * Real.log (g (ptsSeq n q) j)))
      set rhsApprox : ℕ → ℝ := fun n ↦
        Real.exp (∑ q : Fin (kSeq n), αSeq n q * Real.log (ρ (g (ptsSeq n q))))
      have hstep_le : ∀ n, lhsApprox n ≤ rhsApprox n := fun n ↦ by
        obtain ⟨_, hptsS, hα_pos, hα_sum, _⟩ := hspec n
        have hg_pos : ∀ q j, 0 < g (ptsSeq n q) j := fun q j ↦ hc.trans_le (hptsS q j).1
        have hρ_pos : ∀ q, 0 < ρ (g (ptsSeq n q)) :=
          fun q ↦ (mul_pos hc hρe_pos).trans_le (hρg_bdd (ptsSeq n q) (hptsS q)).1
        have hlhs_eq : lhsApprox n =
            ρ (fun j : Fin r ↦ ∏ q : Fin (kSeq n), (g (ptsSeq n q) j) ^ (αSeq n q)) := by
          dsimp only [lhsApprox]; congr 1; ext j; rw [Real.exp_sum]
          exact prod_congr rfl fun q _ ↦ by rw [Real.rpow_def_of_pos (hg_pos q j), mul_comm]
        have hrhs_eq : rhsApprox n = ∏ q : Fin (kSeq n), (ρ (g (ptsSeq n q))) ^ (αSeq n q) := by
          dsimp only [rhsApprox]; rw [Real.exp_sum]
          exact prod_congr rfl fun q _ ↦ by rw [Real.rpow_def_of_pos (hρ_pos q), mul_comm]
        rw [hlhs_eq, hrhs_eq]
        exact symmetricGauge_holder hρ (fun q j ↦ (hg_pos q j).le) hα_pos hα_sum
      have hsum_tendsto : ∀ i : Fin (r + 1),
          Tendsto (fun n ↦ ∑ q : Fin (kSeq n), αSeq n q * F (ptsSeq n q) i)
            atTop (𝓝 (∫ τ, F τ i ∂ν)) := fun i ↦ by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        refine lt_of_le_of_lt ((hspec n).2.2.2.2 i) ?_
        have h1 : 1 / ε < (n : ℝ) + 1 := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]
        have h2 : 1 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hlhs_tendsto : Tendsto lhsApprox atTop
          (𝓝 (ρ (fun j : Fin r ↦ Real.exp (∫ τ, Real.log (g τ j) ∂ν)))) := by
        refine (continuous_seminorm_fin ρ).continuousAt.tendsto.comp ?_
        rw [tendsto_pi_nhds]; intro j
        have hj := Real.continuous_exp.continuousAt.tendsto.comp (hsum_tendsto j.castSucc)
        simpa only [Function.comp_def, lhsApprox, F, Fin.snoc_castSucc] using hj
      have hrhs_tendsto : Tendsto rhsApprox atTop
          (𝓝 (Real.exp (∫ τ, Real.log (ρ (g τ)) ∂ν))) := by
        have hl := Real.continuous_exp.continuousAt.tendsto.comp (hsum_tendsto (Fin.last r))
        simpa only [Function.comp_def, rhsApprox, F, Fin.snoc_last] using hl
      exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hstep_le)

/-- **Extended geometric-mean integral symmetric gauge inequality** for positive uniformly bounded
measurable families: `ρ (fun j ↦ expIntegralLog ν (fun τ ↦ g τ j)) ≤ expIntegralLog ν (ρ ∘ g)`. -/
theorem expIntegralLog_symmetricGauge_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : Ω → Fin r → ℝ} (hg : ∀ j, AEStronglyMeasurable (fun τ ↦ g τ j) ν)
    {c M : ℝ} (hc : 0 < c) (hbdd : ∀ᵐ τ ∂ν, ∀ j, c ≤ g τ j ∧ g τ j ≤ M) :
    ρ (fun j : Fin r ↦ expIntegralLog ν (fun τ ↦ g τ j)) ≤
      expIntegralLog ν (fun τ ↦ ρ (g τ)) := by
  rcases symmetricGauge_eq_zero_or_pos hρ with hzero | hpos
  · rw [hzero]; exact expIntegralLog_nonneg ν _
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Subsingleton.elim (fun j : Fin 0 ↦ expIntegralLog ν (fun τ ↦ g τ j)) 0, map_zero]
      exact expIntegralLog_nonneg ν _
    · set e : Fin r → ℝ := fun _ ↦ 1
      have hρe_pos : 0 < ρ e := hpos e (fun h ↦ one_ne_zero (congr_fun h ⟨0, hr⟩))
      have hM_pos : 0 < M := by
        obtain ⟨τ, hτ⟩ := hbdd.exists
        exact hc.trans_le ((hτ ⟨0, hr⟩).1.trans (hτ ⟨0, hr⟩).2)
      have hρg_bdd : ∀ᵐ τ ∂ν, c * ρ e ≤ ρ (g τ) ∧ ρ (g τ) ≤ M * ρ e :=
        hbdd.mono fun τ hτ ↦ symmetricGauge_bdd_of_coord_bdd hρ hc hM_pos hτ
      have hρg_meas : AEStronglyMeasurable (fun τ ↦ ρ (g τ)) ν :=
        (continuous_seminorm_fin ρ).comp_aestronglyMeasurable (aestronglyMeasurable_fin_pi hg)
      have hlhs_eq : (fun j : Fin r ↦ expIntegralLog ν (fun τ ↦ g τ j)) =
          fun j : Fin r ↦ Real.exp (∫ τ, Real.log (g τ j) ∂ν) :=
        funext fun j ↦ (expIntegralLog_of_pos_bdd ν (hg j) hc (hbdd.mono fun τ hτ ↦ hτ j)).2
      have hrhs_eq : expIntegralLog ν (fun τ ↦ ρ (g τ)) =
          Real.exp (∫ τ, Real.log (ρ (g τ)) ∂ν) :=
        (expIntegralLog_of_pos_bdd ν hρg_meas (mul_pos hc hρe_pos) hρg_bdd).2
      rw [hlhs_eq, hrhs_eq]
      exact integral_exp_log_symmetricGauge_le ν hρ hg hc hbdd

private lemma finset_integrable_sum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ν : Measure Ω} {s : Finset ι} {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun τ ↦ ∑ i ∈ s, f i τ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **Jensen/triangle inequality for seminorms on probability spaces**: for any seminorm
`ρ : Seminorm ℝ (Fin r → ℝ)` and coordinatewise integrable `g : Ω → Fin r → ℝ`, `ρ ∘ g` is
integrable and `ρ (fun j ↦ ∫ τ, g τ j ∂ν) ≤ ∫ τ, ρ (g τ) ∂ν`. -/
theorem seminorm_integral_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} (ρ : Seminorm ℝ (Fin r → ℝ))
    {g : Ω → Fin r → ℝ} (hg : ∀ j, Integrable (fun τ ↦ g τ j) ν) :
    Integrable (fun τ ↦ ρ (g τ)) ν ∧
      ρ (fun j : Fin r ↦ ∫ τ, g τ j ∂ν) ≤ ∫ τ, ρ (g τ) ∂ν := by
  set e : Fin r → Fin r → ℝ := fun j ↦ Pi.single j (1 : ℝ)
  have hg_int : Integrable g ν := by
    have heq : g = fun τ ↦ ∑ j : Fin r, g τ j • e j := by
      ext τ k
      classical
      simp [e, Pi.single_apply]
    rw [heq]
    exact finset_integrable_sum (s := univ) (f := fun j τ ↦ g τ j • e j)
      fun j _ ↦ (hg j).smul_const (e j)
  have hρg_int : Integrable (fun τ ↦ ρ (g τ)) ν := by
    refine Integrable.mono'
      (finset_integrable_sum (s := univ) fun j _ ↦ (hg j).norm.mul_const (ρ (e j)))
      ((continuous_seminorm_fin ρ).comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg ρ (g τ))]
    simpa [e, Real.norm_eq_abs] using seminorm_le_sum_single ρ (g τ)
  refine ⟨hρg_int, ?_⟩
  have heval : (fun j : Fin r ↦ ∫ τ, g τ j ∂ν) = ∫ τ, g τ ∂ν := by
    ext j
    let clm : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact clm.integral_comp_comm hg_int
  rw [heval]
  exact ρ.convexOn.map_integral_le (continuous_seminorm_fin ρ).continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hg_int hρg_int

/-- **Weak-submajorization integral dominance for symmetric gauge seminorms**: if `0 ≤ x`,
`x ≺_w (fun j ↦ ∫ τ, g τ j ∂ν)` on a probability space, and `ρ` is a symmetric gauge seminorm,
then `ρ x ≤ ∫ τ, ρ (g τ) ∂ν`. -/
theorem symmetricGauge_integral_le_of_weaklySubmajorizedBy {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {x : Fin r → ℝ} (hx : 0 ≤ x)
    {g : Ω → Fin r → ℝ} (hg : ∀ j, Integrable (fun τ ↦ g τ j) ν)
    (hsub : TauCeti.WeaklySubmajorizedBy x (fun j : Fin r ↦ ∫ τ, g τ j ∂ν)) :
    ρ x ≤ ∫ τ, ρ (g τ) ∂ν :=
  (symmetricGauge_le_of_weaklySubmajorizedBy hρ hx hsub).trans (seminorm_integral_le ν ρ hg).2

end IntegralHelpers

end Papers.arxiv_2109_10880
