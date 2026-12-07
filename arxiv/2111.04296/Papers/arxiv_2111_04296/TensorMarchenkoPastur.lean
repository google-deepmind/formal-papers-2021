module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04296.TensorQuadFormVariance
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Marchenko–Pastur Law for the Random Tensor Model (`arXiv:2111.04296`)

This module formalizes the uniform Lindeberg–fourth-moment condition and the truncation,
centering, variance, and trace-approximation arguments establishing quadratic-form concentration
under standard Lean axioms, together with the sufficiency direction of the Marchenko–Pastur
theorem for the symmetric random tensor model in Yaskov (*Electron. Commun. Probab.* **28**, 2023,
`arXiv:2111.04296`) via `ProbabilityTheory.yaskov_marchenkoPastur_of_quadFormConcentration`.

## Main declarations

* `Papers.arxiv_2111_04296.HasUniformTruncatedTensorMoments`: uniform truncated second- and
  fourth-moment condition for the generating triangular array `X`.
* `Papers.arxiv_2111_04296.hasUniformTruncatedTensorMoments_iff_forall`: equivalence between the
  supremum formulation and uniform convergence over `α : Fin (n N)`.
* `Papers.arxiv_2111_04296.tendsto_sq_div_of_hasUniformTruncatedTensorMoments`: proof that the
  uniform truncated moment condition implies `(d N : ℝ) ^ 2 / (n N : ℝ) → 0`,
  `(d N : ℝ) / (n N : ℝ) → 0`, and eventually `16 * d N ≤ n N`.
* `Papers.arxiv_2111_04296.quadForm_tendstoInMeasure_of_hasUniformTruncatedTensorMoments`:
  convergence in probability `(x_pᵀ A_p x_p - tr A_p) / p → 0` for all sequences of positive
  semidefinite matrices `A_p` with spectral norm at most `1`.
* `Papers.arxiv_2111_04296.conditionA_of_hasUniformTruncatedTensorMoments`: verification of
  `ConditionA` under `HasUniformTruncatedTensorMoments`.
* `Papers.arxiv_2111_04296.theorem_2_3_sufficient`: sufficiency direction of Theorem 2.3.
* `Papers.arxiv_2111_04296.rademacher_hasUniformTruncatedTensorMoments_nonvacuous`: Rademacher
  joint non-vacuity witness.

## Source correspondence

* `main.tex`:
  * Theorem 2.3 (equation (3), lines 141–146):
    `HasUniformTruncatedTensorMoments`, `hasUniformTruncatedTensorMoments_iff_forall`,
    `theorem_2_3_sufficient`.
  * Proof of Theorem 2.3 sufficiency (lines 218–273): tail truncation (lines 218–220),
    telescoping centering bound Step `(a)` (equations (5)–(6), lines 228–250),
    rescaled variance bound Step `(b)` (equation (7), lines 252–266), and diagonal covariance
    trace approximation Step `(c)` (lines 268–273), establishing `ConditionA`
    (`conditionA_of_hasUniformTruncatedTensorMoments`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-! ### Uniform Lindeberg–fourth-moment condition and scaling consequence -/

/-- Uniform Lindeberg-type second-moment tail and truncated fourth-moment condition on a
triangular array `X : ∀ N, Fin (n N) → Ω → ℝ` with tensor degree sequence `d : ℕ → ℕ`. -/
def HasUniformTruncatedTensorMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ → ℕ} (d : ℕ → ℕ) (X : ∀ N, Fin (n N) → Ω → ℝ) : Prop :=
  Tendsto (fun N ↦ ⨆ α : Fin (n N),
    (d N : ℝ) * ∫ ω in {ω | (n N : ℝ) < (d N : ℝ) * X N α ω ^ 2}, X N α ω ^ 2 ∂P)
    atTop (𝓝 0) ∧
  Tendsto (fun N ↦ ⨆ α : Fin (n N),
    ((d N : ℝ) ^ 2 / (n N : ℝ)) *
      ∫ ω in {ω | (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, X N α ω ^ 4 ∂P)
    atTop (𝓝 0)

lemma hasUniformTruncatedTensorMoments_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ → ℕ} (d : ℕ → ℕ) (X : ∀ N, Fin (n N) → Ω → ℝ) :
    HasUniformTruncatedTensorMoments P d X =
      (Tendsto (fun N ↦ ⨆ α : Fin (n N),
        (d N : ℝ) * ∫ ω in {ω | (n N : ℝ) < (d N : ℝ) * X N α ω ^ 2}, X N α ω ^ 2 ∂P)
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ⨆ α : Fin (n N),
        ((d N : ℝ) ^ 2 / (n N : ℝ)) *
          ∫ ω in {ω | (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, X N α ω ^ 4 ∂P)
        atTop (𝓝 0)) := by rfl

@[simp]
lemma hasUniformTruncatedTensorMoments_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ → ℕ} (d : ℕ → ℕ) (X : ∀ N, Fin (n N) → Ω → ℝ) :
    HasUniformTruncatedTensorMoments P d X ↔
      Tendsto (fun N ↦ ⨆ α : Fin (n N),
        (d N : ℝ) * ∫ ω in {ω | (n N : ℝ) < (d N : ℝ) * X N α ω ^ 2}, X N α ω ^ 2 ∂P)
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ⨆ α : Fin (n N),
        ((d N : ℝ) ^ 2 / (n N : ℝ)) *
          ∫ ω in {ω | (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, X N α ω ^ 4 ∂P)
        atTop (𝓝 0) := by rfl

private lemma ciSup_fin_nonneg {m : ℕ} {g : Fin m → ℝ} (hg : ∀ α, 0 ≤ g α) :
    0 ≤ ⨆ α : Fin m, g α := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact (hg ⟨0, hm⟩).trans (le_ciSup (Finite.bddAbove_range g) ⟨0, hm⟩)

private lemma le_ciSup_fin {m : ℕ} {g : Fin m → ℝ} (α : Fin m) :
    g α ≤ ⨆ β : Fin m, g β := by
  have : Nonempty (Fin m) := ⟨α⟩
  exact le_ciSup (Finite.bddAbove_range g) α

private lemma ciSup_fin_le {m : ℕ} {g : Fin m → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ α, g α ≤ C) :
    (⨆ α : Fin m, g α) ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hC0
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact ciSup_le hC

private lemma tendsto_ciSup_fin_zero_iff {n : ℕ → ℕ} {g : ∀ N, Fin (n N) → ℝ}
    (hg : ∀ N α, 0 ≤ g N α) :
    Tendsto (fun N ↦ ⨆ α : Fin (n N), g N α) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ N in atTop, ∀ α : Fin (n N), g N α < ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with N hN α
    have hsup_nonneg : 0 ≤ ⨆ β : Fin (n N), g N β := ciSup_fin_nonneg (hg N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg] at hN
    exact (le_ciSup_fin α).trans_lt hN
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with N hN
    have hsup_nonneg : 0 ≤ ⨆ β : Fin (n N), g N β := ciSup_fin_nonneg (hg N)
    have hsup_le : (⨆ β : Fin (n N), g N β) ≤ ε / 2 :=
      ciSup_fin_le (half_pos hε).le fun α ↦ (hN α).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    linarith

/-- Equivalence between `HasUniformTruncatedTensorMoments` and uniform convergence over all
coordinate indices `α : Fin (n N)`. -/
theorem hasUniformTruncatedTensorMoments_iff_forall {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ → ℕ} (d : ℕ → ℕ) (X : ∀ N, Fin (n N) → Ω → ℝ) :
    HasUniformTruncatedTensorMoments P d X ↔
      (∀ ε > 0, ∀ᶠ N in atTop, ∀ α : Fin (n N),
        (d N : ℝ) * ∫ ω in {ω | (n N : ℝ) < (d N : ℝ) * X N α ω ^ 2},
          X N α ω ^ 2 ∂P < ε) ∧
      (∀ ε > 0, ∀ᶠ N in atTop, ∀ α : Fin (n N),
        ((d N : ℝ) ^ 2 / (n N : ℝ)) *
          ∫ ω in {ω | (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)},
            X N α ω ^ 4 ∂P < ε) := by
  rw [hasUniformTruncatedTensorMoments_iff,
    tendsto_ciSup_fin_zero_iff (fun N α ↦ mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)),
    tendsto_ciSup_fin_zero_iff (fun N α ↦ mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ by positivity))]

/-- Under unit second moments and `1 ≤ d N ≤ n N`, `HasUniformTruncatedTensorMoments` forces
`(d N : ℝ) ^ 2 / (n N : ℝ) → 0`, `(d N : ℝ) / (n N : ℝ) → 0`, and eventually `16 * d N ≤ n N`. -/
theorem tendsto_sq_div_of_hasUniformTruncatedTensorMoments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ → ℕ}
    (hd : ∀ N, 1 ≤ d N) (hdn : ∀ N, d N ≤ n N)
    {X : ∀ N, Fin (n N) → Ω → ℝ}
    (hX_meas : ∀ N α, Measurable (X N α))
    (hX_sq_int : ∀ N α, Integrable (fun ω ↦ X N α ω ^ 2) P)
    (hX_sq : ∀ N α, ∫ ω, X N α ω ^ 2 ∂P = 1)
    (hmom : HasUniformTruncatedTensorMoments P d X) :
    Tendsto (fun N ↦ (d N : ℝ) ^ 2 / (n N : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ (d N : ℝ) / (n N : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ N in atTop, 16 * d N ≤ n N) := by
  obtain ⟨htail, hfourth⟩ := (hasUniformTruncatedTensorMoments_iff_forall P d X).1 hmom
  have hsq_lim : Tendsto (fun N ↦ (d N : ℝ) ^ 2 / (n N : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [htail (1 / 2) (by norm_num), hfourth (ε / 4) (by positivity)] with N hN1 hN4
    let α₀ : Fin (n N) := ⟨0, (hd N).trans (hdn N)⟩
    let E : Set Ω := {ω | (d N : ℝ) * X N α₀ ω ^ 2 ≤ (n N : ℝ)}
    have hE_meas : MeasurableSet E :=
      measurableSet_le (measurable_const.mul ((hX_meas N α₀).pow_const 2)) measurable_const
    have hcompl : Eᶜ = {ω | (n N : ℝ) < (d N : ℝ) * X N α₀ ω ^ 2} := by ext ω; simp [E]
    have hsplit : (∫ ω in E, X N α₀ ω ^ 2 ∂P) + (∫ ω in Eᶜ, X N α₀ ω ^ 2 ∂P) = 1 := by
      rw [integral_add_compl hE_meas (hX_sq_int N α₀), hX_sq N α₀]
    have hd_one : (1 : ℝ) ≤ (d N : ℝ) := Nat.one_le_cast.2 (hd N)
    have htail_nonneg : 0 ≤ ∫ ω in Eᶜ, X N α₀ ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have htail_half : ∫ ω in Eᶜ, X N α₀ ω ^ 2 ∂P < 1 / 2 := by
      have h1 := hN1 α₀; rw [← hcompl] at h1; nlinarith
    have hc_half : 1 / 2 ≤ ∫ ω in E, X N α₀ ω ^ 2 ∂P := by linarith
    let u2 : Ω → ℝ := E.indicator (fun ω ↦ X N α₀ ω ^ 2)
    have hu2_lp : MemLp u2 2 P := by
      refine MemLp.of_bound (((hX_meas N α₀).pow_const 2).indicator hE_meas).aestronglyMeasurable
        (n N : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ E
      · have hle : (d N : ℝ) * X N α₀ ω ^ 2 ≤ (n N : ℝ) := hω
        simp only [u2, indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X N α₀ ω))]
        nlinarith [sq_nonneg (X N α₀ ω)]
      · simp [u2, indicator_of_notMem hω]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu2_lp (memLp_const (1 : ℝ))
    have hu2_sq : (fun ω ↦ u2 ω ^ 2) = E.indicator (fun ω ↦ X N α₀ ω ^ 4) := by
      ext ω; by_cases hω : ω ∈ E <;> simp [u2, hω, ← pow_mul]
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, hu2_sq] at hcs
    rw [integral_indicator hE_meas, integral_indicator hE_meas] at hcs
    have h4_ge : (1 / 4 : ℝ) ≤ ∫ ω in E, X N α₀ ω ^ 4 ∂P := by nlinarith
    have h4_lt := hN4 α₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    nlinarith [show 0 ≤ (d N : ℝ) ^ 2 / (n N : ℝ) by positivity]
  have hdiv_lim : Tendsto (fun N ↦ (d N : ℝ) / (n N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) hsq_lim
    have hd_one : (1 : ℝ) ≤ (d N : ℝ) := Nat.one_le_cast.2 (hd N)
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  have hev16 : ∀ᶠ N in atTop, 16 * d N ≤ n N := by
    filter_upwards [hdiv_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with N hN
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((hd N).trans (hdn N)))
    rw [div_lt_iff₀ hn_pos] at hN
    exact_mod_cast (show 16 * (d N : ℝ) < (n N : ℝ) by linarith).le
  exact ⟨hsq_lim, hdiv_lim, hev16⟩

/-! ### Convergence-in-measure helper lemmas -/

private lemma tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun N ω ↦ f N ω + g N ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)))
    (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall fun N ↦ ?_)
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Pi.zero_apply, sub_zero, mem_ofPred, mem_union] at hω ⊢
  by_contra! hlt
  have htri := norm_add_le (f N ω) (g N ω)
  simp only [Real.norm_eq_abs] at hω htri
  linarith

private lemma tendstoInMeasure_of_tendsto_abs_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf_int : ∀ N, Integrable (f N) P)
    (hlim : Tendsto (fun N ↦ ∫ ω, |f N ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal (hlim.div_const ε))
    (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall fun N ↦ ?_)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun ω ↦ abs_nonneg (f N ω)) (hf_int N).abs ε
  have hset : {ω | ε ≤ ‖f N ω - (0 : Ω → ℝ) ω‖} = {ω | ε ≤ |f N ω|} := by
    ext ω; simp [Real.norm_eq_abs]
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hε).2 (by linarith))

private lemma tendstoInMeasure_of_eventually_variance_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c : ℕ → ℝ} {b : ℕ → ℝ}
    (hc : ∀ N, 0 < c N) (hb_lim : Tendsto b atTop (𝓝 0))
    (hev : ∀ᶠ N in atTop, MemLp (f N) 2 P ∧ variance (f N) P / (c N) ^ 2 ≤ b N) :
    TendstoInMeasure P (fun N ω ↦ (f N ω - ∫ ω', f N ω' ∂P) / c N) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal (hb_lim.div_const (ε ^ 2)))
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hev] with N ⟨hf_lp, hvar_le⟩
  have hset : {ω | ε ≤ ‖(f N ω - ∫ ω', f N ω' ∂P) / c N - (0 : Ω → ℝ) ω‖} =
      {ω | ε * c N ≤ |f N ω - ∫ ω', f N ω' ∂P|} := by
    ext ω; simp [Real.norm_eq_abs, abs_of_pos (hc N), le_div_iff₀ (hc N)]
  rw [hset]
  refine (ProbabilityTheory.meas_ge_le_variance_div_sq hf_lp (mul_pos hε (hc N))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [show variance (f N) P / (ε * c N) ^ 2 = (variance (f N) P / (c N) ^ 2) / ε ^ 2 by ring]
  exact div_le_div_of_nonneg_right hvar_le (by positivity)

private lemma tendstoInMeasure_const_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    TendstoInMeasure P (fun N (_ : Ω) ↦ a N) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha.eventually (Metric.ball_mem_nhds 0 hε)] with N hN
  have hempty : {ω : Ω | ε ≤ ‖a N - (0 : Ω → ℝ) ω‖} = ∅ := by
    ext ω; simpa [Real.norm_eq_abs, Metric.mem_ball, Real.dist_eq] using hN
  rw [hempty, measure_empty]

/-! ### Truncation, centering, and single-step bounds -/

private def truncFn (n d : ℕ) (t : ℝ) : ℝ :=
  if (d : ℝ) * t ^ 2 ≤ (n : ℝ) then t else 0

private lemma measurable_truncFn (n d : ℕ) : Measurable (truncFn n d) :=
  measurable_id.piecewise
    (measurableSet_le (measurable_const.mul (measurable_id.pow_const 2)) measurable_const)
    measurable_const

private lemma abs_truncFn_le {n d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    |truncFn n d t| ≤ 1 + (n : ℝ) := by
  dsimp only [truncFn]; split_ifs with h
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have ht2 : t ^ 2 ≤ (n : ℝ) := by nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
  · rw [abs_zero]; positivity

private lemma abs_centered_truncFn_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) {f : Ω → ℝ} (hf_meas : Measurable f) (ω : Ω) :
    |truncFn n d (f ω) - ∫ ω', truncFn n d (f ω') ∂P| ≤ 2 * (1 + (n : ℝ)) := by
  let Y : Ω → ℝ := fun ω' ↦ truncFn n d (f ω')
  have hY_b : ∀ ω', |Y ω'| ≤ 1 + (n : ℝ) := fun ω' ↦ abs_truncFn_le hd (f ω')
  have hY_int : Integrable Y P :=
    Integrable.of_bound ((measurable_truncFn n d).comp hf_meas).aestronglyMeasurable (1 + (n : ℝ))
      (Filter.Eventually.of_forall fun ω' ↦ by simpa [Real.norm_eq_abs] using hY_b ω')
  have hμ_b : |∫ ω', Y ω' ∂P| ≤ 1 + (n : ℝ) :=
    (norm_integral_le_integral_norm Y).trans (by
      simpa using integral_mono hY_int.norm (integrable_const _) fun ω' ↦ by
        simpa [Real.norm_eq_abs] using hY_b ω')
  linarith [abs_sub (Y ω) (∫ ω', Y ω' ∂P), hY_b ω, hμ_b]

private lemma truncFn_eq_indicator {Ω : Type*} (n d : ℕ) (f : Ω → ℝ) (ω : Ω) :
    truncFn n d (f ω) = {ω' | (d : ℝ) * f ω' ^ 2 ≤ (n : ℝ)}.indicator f ω := by
  simp [truncFn, Set.indicator_apply]

private lemma truncFn_pow_eq_indicator {Ω : Type*} (n d : ℕ) (f : Ω → ℝ) {c : ℕ} (hc : 1 ≤ c)
    (ω : Ω) :
    (truncFn n d (f ω)) ^ c =
      {ω' | (d : ℝ) * f ω' ^ 2 ≤ (n : ℝ)}.indicator (fun ω' ↦ f ω' ^ c) ω := by
  by_cases h : (d : ℝ) * f ω ^ 2 ≤ (n : ℝ)
  · simp [truncFn, h, show ω ∈ {ω' | (d : ℝ) * f ω' ^ 2 ≤ (n : ℝ)} from h]
  · simp [truncFn, h, show ω ∉ {ω' | (d : ℝ) * f ω' ^ 2 ≤ (n : ℝ)} from h,
      zero_pow (by omega : c ≠ 0)]

private lemma tailProb_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf2_int : Integrable (fun ω ↦ f ω ^ 2) P) :
    (n : ℝ) * P.real {ω | (n : ℝ) < (d : ℝ) * f ω ^ 2} ≤
      (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * f ω ^ 2}, f ω ^ 2 ∂P := by
  let T : Set Ω := {ω | (n : ℝ) < (d : ℝ) * f ω ^ 2}
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (measurable_const.mul (hf_meas.pow_const 2))
  have hint_le := integral_mono ((integrable_const (n : ℝ)).indicator hT)
    ((hf2_int.const_mul (d : ℝ)).indicator hT) fun ω ↦ by
      by_cases hω : ω ∈ T
      · simp only [Set.indicator_of_mem hω]; exact le_of_lt hω
      · simp [Set.indicator_of_notMem hω]
  rwa [integral_indicator hT, integral_indicator hT, setIntegral_const, smul_eq_mul,
    mul_comm (P.real T), integral_const_mul] at hint_le

private lemma abs_integral_truncFn_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f P) (hf_mean : ∫ ω, f ω ∂P = 0)
    (hf2_int : Integrable (fun ω ↦ f ω ^ 2) P) :
    |∫ ω, truncFn n d (f ω) ∂P| ≤
      Real.sqrt ((d : ℝ) / (n : ℝ)) *
        ∫ ω in {ω | (n : ℝ) < (d : ℝ) * f ω ^ 2}, f ω ^ 2 ∂P := by
  let E : Set Ω := {ω | (d : ℝ) * f ω ^ 2 ≤ (n : ℝ)}
  let T : Set Ω := {ω | (n : ℝ) < (d : ℝ) * f ω ^ 2}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_const.mul (hf_meas.pow_const 2)) measurable_const
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (measurable_const.mul (hf_meas.pow_const 2))
  have hcompl : Eᶜ = T := by ext ω; simp [E, T]
  have hsplit : (∫ ω in E, f ω ∂P) + (∫ ω in T, f ω ∂P) = 0 := by
    rw [← hcompl, integral_add_compl hE hf_int, hf_mean]
  have heq : ∫ ω, truncFn n d (f ω) ∂P = -(∫ ω in T, f ω ∂P) := by
    rw [show (fun ω ↦ truncFn n d (f ω)) = E.indicator f from funext (truncFn_eq_indicator n d f),
      integral_indicator hE]
    linarith
  have habs1 : |∫ ω, truncFn n d (f ω) ∂P| ≤ ∫ ω in T, |f ω| ∂P := by
    rw [heq, abs_neg]; simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hd.trans hdn))
  have hint_le := integral_mono (hf_int.abs.indicator hT)
    ((hf2_int.const_mul _).indicator hT) fun ω ↦ by
      by_cases hω : ω ∈ T
      · simp only [Set.indicator_of_mem hω]
        have h1 : 1 < ((d : ℝ) / (n : ℝ)) * f ω ^ 2 := by
          rw [div_mul_eq_mul_div, one_lt_div hn_pos]; exact hω
        have hsq_eq : (Real.sqrt ((d : ℝ) / (n : ℝ)) * |f ω|) ^ 2 =
            ((d : ℝ) / (n : ℝ)) * f ω ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        have h1_sqrt : 1 ≤ Real.sqrt ((d : ℝ) / (n : ℝ)) * |f ω| := by
          by_contra! hlt
          nlinarith [show 0 ≤ Real.sqrt ((d : ℝ) / (n : ℝ)) * |f ω| by positivity]
        have hmul := mul_le_mul_of_nonneg_right h1_sqrt (abs_nonneg (f ω))
        rwa [one_mul, mul_assoc, show |f ω| * |f ω| = f ω ^ 2 by rw [← sq, sq_abs]] at hmul
      · simp [Set.indicator_of_notMem hω]
  rw [integral_indicator hT, integral_indicator hT, integral_const_mul] at hint_le
  exact habs1.trans hint_le

private lemma centered_truncFn_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f P) (hf_mean : ∫ ω, f ω ∂P = 0)
    (hf2_int : Integrable (fun ω ↦ f ω ^ 2) P) (hf2 : ∫ ω, f ω ^ 2 ∂P = 1) :
    let Y : Ω → ℝ := fun ω ↦ truncFn n d (f ω)
    let μ : ℝ := ∫ ω, Y ω ∂P
    let Z : Ω → ℝ := fun ω ↦ Y ω - μ
    let L : ℝ := (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * f ω ^ 2}, f ω ^ 2 ∂P
    (∫ ω, Z ω ∂P = 0) ∧
    (0 ≤ ∫ ω, Z ω ^ 2 ∂P) ∧
    (∫ ω, Z ω ^ 2 ∂P ≤ 1) ∧
    (0 ≤ (d : ℝ) * (1 - ∫ ω, Z ω ^ 2 ∂P)) ∧
    ((d : ℝ) * (1 - ∫ ω, Z ω ^ 2 ∂P) ≤ L + L ^ 2) ∧
    (∫ ω, Z ω ^ 4 ∂P ≤ 16 * ∫ ω in {ω | (d : ℝ) * f ω ^ 2 ≤ (n : ℝ)}, f ω ^ 4 ∂P) := by
  intro Y μ Z L
  let B : ℝ := 1 + (n : ℝ)
  have hY_meas : Measurable Y := (measurable_truncFn n d).comp hf_meas
  have hY_bound : ∀ ω, |Y ω| ≤ B := fun ω ↦ abs_truncFn_le hd (f ω)
  have hY_lp : ∀ c : ℕ, MemLp (fun ω ↦ Y ω ^ c) 2 P := fun c ↦
    MemLp.of_bound (hY_meas.pow_const c).aestronglyMeasurable (B ^ c)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bound ω) c)
  have hY_int : Integrable Y P := by simpa using (hY_lp 1).integrable one_le_two
  have hY_pow_int : ∀ c : ℕ, Integrable (fun ω ↦ Y ω ^ c) P :=
    fun c ↦ (hY_lp c).integrable one_le_two
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    dsimp only [Z]; rw [integral_sub hY_int (integrable_const μ)]; simp [μ]
  let E : Set Ω := {ω | (d : ℝ) * f ω ^ 2 ≤ (n : ℝ)}
  let T : Set Ω := {ω | (n : ℝ) < (d : ℝ) * f ω ^ 2}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_const.mul (hf_meas.pow_const 2)) measurable_const
  have hcompl : Eᶜ = T := by ext ω; simp [E, T]
  have hY2_eq : ∫ ω, Y ω ^ 2 ∂P = ∫ ω in E, f ω ^ 2 ∂P := by
    rw [show (fun ω ↦ Y ω ^ 2) = E.indicator (fun ω ↦ f ω ^ 2) from
      funext (truncFn_pow_eq_indicator n d f (by omega)), integral_indicator hE]
  have hY4_eq : ∫ ω, Y ω ^ 4 ∂P = ∫ ω in E, f ω ^ 4 ∂P := by
    rw [show (fun ω ↦ Y ω ^ 4) = E.indicator (fun ω ↦ f ω ^ 4) from
      funext (truncFn_pow_eq_indicator n d f (by omega)), integral_indicator hE]
  have hsplit2 : (∫ ω in E, f ω ^ 2 ∂P) + (∫ ω in T, f ω ^ 2 ∂P) = 1 := by
    rw [← hcompl, integral_add_compl hE hf2_int, hf2]
  have hZ2_nonneg : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hZ2_expand : ∫ ω, Z ω ^ 2 ∂P = (∫ ω, Y ω ^ 2 ∂P) - μ ^ 2 := by
    have hY1_lp : MemLp Y 2 P := by simpa using hY_lp 1
    simpa [Z, μ, variance_eq_integral hY_meas.aemeasurable] using variance_eq_sub hY1_lp
  have htail_nonneg : 0 ≤ ∫ ω in T, f ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hZ2_eq_one_sub : ∫ ω, Z ω ^ 2 ∂P = 1 - (∫ ω in T, f ω ^ 2 ∂P) - μ ^ 2 := by
    linarith [hZ2_expand, hY2_eq, hsplit2]
  have hZ2_le_one : ∫ ω, Z ω ^ 2 ∂P ≤ 1 := by nlinarith [sq_nonneg μ]
  have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hμ_sq : μ ^ 2 ≤ ((d : ℝ) / (n : ℝ)) * (∫ ω in T, f ω ^ 2 ∂P) ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg μ)
      (abs_integral_truncFn_le hd hdn hf_meas hf_int hf_mean hf2_int) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hd_μ_sq : (d : ℝ) * μ ^ 2 ≤ L ^ 2 := by
    refine (?_ : (d : ℝ) * μ ^ 2 ≤ L ^ 2 / (n : ℝ)).trans
      (div_le_self (sq_nonneg L) (Nat.one_le_cast.2 (hd.trans hdn)))
    calc
      (d : ℝ) * μ ^ 2 ≤ (d : ℝ) * (((d : ℝ) / (n : ℝ)) * (∫ ω in T, f ω ^ 2 ∂P) ^ 2) :=
        mul_le_mul_of_nonneg_left hμ_sq hd_nonneg
      _ = L ^ 2 / (n : ℝ) := by dsimp only [L]; ring
  have hd_sub_le : (d : ℝ) * (1 - ∫ ω, Z ω ^ 2 ∂P) ≤ L + L ^ 2 := by
    have heq : (d : ℝ) * (1 - ∫ ω, Z ω ^ 2 ∂P) = L + (d : ℝ) * μ ^ 2 := by
      rw [hZ2_eq_one_sub]; dsimp only [L]; ring
    linarith
  have hZ4_le : ∫ ω, Z ω ^ 4 ∂P ≤ 16 * ∫ ω in E, f ω ^ 4 ∂P := by
    have hZ4_int : Integrable (fun ω ↦ Z ω ^ 4) P :=
      Integrable.of_bound ((hY_meas.sub measurable_const).pow_const 4).aestronglyMeasurable
        ((2 * (1 + (n : ℝ))) ^ 4) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_centered_truncFn_le hd hf_meas ω) 4)
    have hint_rhs : Integrable (fun ω ↦ 8 * (Y ω ^ 4 + μ ^ 4)) P :=
      ((hY_pow_int 4).add (integrable_const (μ ^ 4))).const_mul 8
    have hint4 := integral_mono hZ4_int hint_rhs fun ω ↦ by
      dsimp only [Z]
      linarith [show 0 ≤ (Y ω + μ) ^ 4 + 6 * (Y ω ^ 2 - μ ^ 2) ^ 2 by positivity]
    rw [integral_const_mul, integral_add (hY_pow_int 4) (integrable_const (μ ^ 4))] at hint4
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint4
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hY_lp 2) (memLp_const 1)
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
      show (fun x ↦ (Y x ^ 2) ^ 2) = fun x ↦ Y x ^ 4 from funext fun _ ↦ by ring] at hcs
    have hμ4_le_Y4 : μ ^ 4 ≤ ∫ ω, Y ω ^ 4 ∂P := by
      have h1 : (μ ^ 2) ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂P) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg μ) (by linarith [hZ2_nonneg, hZ2_expand]) 2
      linarith [show μ ^ 4 = (μ ^ 2) ^ 2 by ring]
    linarith [hY4_eq]
  exact ⟨hZ_mean, hZ2_nonneg, hZ2_le_one, mul_nonneg hd_nonneg (by linarith), hd_sub_le, hZ4_le⟩

/-! ### Independent finset products, subset counting, and quadratic-form Lipschitz bounds -/

private lemma integral_finset_prod_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {U : Fin n → Ω → ℝ}
    (hU_meas : ∀ α, Measurable (U α)) (hU_indep : iIndepFun U P) (s : Finset (Fin n)) :
    ∫ ω, (∏ α ∈ s, U α ω) ∂P = ∏ α ∈ s, ∫ ω, U α ω ∂P := by
  let g : Fin n → ℝ → ℝ := fun α t ↦ if α ∈ s then t else 1
  have hg_meas : ∀ α, AEStronglyMeasurable (g α) (Measure.map (U α) P) := fun α ↦ by
    dsimp only [g]; split_ifs
    · exact measurable_id'.aestronglyMeasurable
    · exact aestronglyMeasurable_const
  calc
    ∫ ω, (∏ α ∈ s, U α ω) ∂P = ∫ ω, (∏ α : Fin n, g α (U α ω)) ∂P := by
      simp [g]
    _ = ∏ α : Fin n, ∫ ω, g α (U α ω) ∂P :=
      hU_indep.integral_fun_prod_comp (fun α ↦ (hU_meas α).aemeasurable) hg_meas
    _ = ∏ α ∈ s, ∫ ω, U α ω ∂P := by
      rw [← Finset.prod_subset (Finset.subset_univ s)]
      · exact Finset.prod_congr rfl fun α hα ↦ by simp [g, hα]
      · intro α _ hα; simp [g, hα]

private lemma card_tensorProductIndex_mem_eq {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (κ : Fin n) :
    ((Finset.univ.filter fun i : tensorProductIndex n d ↦ κ ∈ i.1).card : ℝ) =
      (n.choose d : ℝ) * (d : ℝ) / (n : ℝ) := by
  have hcard_nat :
      (Finset.univ.filter fun i : tensorProductIndex n d ↦ κ ∈ i.1).card =
        (n - 1).choose (d - 1) := by
    have hbij :
        (Finset.univ.filter fun i : tensorProductIndex n d ↦ κ ∈ i.1).card =
          (((Finset.univ : Finset (Fin n)).erase κ).powersetCard (d - 1)).card :=
      Finset.card_bij (fun i _ ↦ i.1.erase κ)
        (fun i hi ↦ Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase κ (Finset.subset_univ _),
          by rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hi).2, i.2]⟩)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ Subtype.ext <| by
          rw [← Finset.insert_erase (Finset.mem_filter.1 hi₁).2,
            ← Finset.insert_erase (Finset.mem_filter.1 hi₂).2, heq])
        (fun s hs ↦ by
          obtain ⟨hsub, hscard⟩ := Finset.mem_powersetCard.1 hs
          have hκ_not : κ ∉ s := fun hmem ↦ (Finset.mem_erase.1 (hsub hmem)).1 rfl
          exact ⟨⟨insert κ s, by rw [Finset.card_insert_of_notMem hκ_not, hscard]; omega⟩,
            by simp, Finset.erase_insert hκ_not⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ κ),
      Finset.card_univ, Fintype.card_fin]
  have hn1 : 1 ≤ n := hd.trans hdn
  have hchoose := Nat.add_one_mul_choose_eq (n - 1) (d - 1)
  rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hd] at hchoose
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [hcard_nat, eq_div_iff hn_pos.ne']
  have hchoose_r : (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) = (n.choose d : ℝ) * (d : ℝ) := by
    exact_mod_cast hchoose
  linarith

private lemma abs_quadForm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA_symm : A.IsHermitian)
    (hA_norm : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1) (u v : ι → ℝ) :
    |u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v)| ≤
      Real.sqrt (∑ i, (u i - v i) ^ 2) *
        (Real.sqrt (∑ i, u i ^ 2) + Real.sqrt (∑ i, v i ^ 2)) := by
  open scoped Matrix.Norms.L2Operator in
  have hAT : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA_symm
  have hcross : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, dotProduct_comm]
  have hdiff : u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v) = (u - v) ⬝ᵥ (A *ᵥ (u + v)) := by
    rw [Matrix.mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct, hcross]; ring
  let eu : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let ev : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hT_norm : ‖T‖ ≤ 1 := by linarith [Matrix.l2_opNorm_def A]
  have hinner : inner ℝ (eu - ev) (T (eu + ev)) = (u - v) ⬝ᵥ (A *ᵥ (u + v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  have hbound : |(u - v) ⬝ᵥ (A *ᵥ (u + v))| ≤ ‖eu - ev‖ * (‖eu‖ + ‖ev‖) := by
    rw [← hinner]
    exact (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans <|
        (mul_le_mul_of_nonneg_left
          (mul_le_mul hT_norm (norm_add_le eu ev) (norm_nonneg _) zero_le_one)
          (norm_nonneg _)).trans_eq (by ring)
  have hnorm_eq : ∀ w : ι → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ ι)‖ =
      Real.sqrt (∑ i, w i ^ 2) := fun w ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hdiff]
  simpa [show eu - ev = WithLp.toLp 2 (u - v) from rfl, hnorm_eq] using hbound

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg
  exact (le_abs_self _).trans <|
    (Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt hcs).trans_eq
      (Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _)

/-! ### Bounded tensor integrability and fixed-`(n, d)` concentration steps -/

private lemma abs_symmetricTensorVector_le {n d : ℕ} {U : Fin n → ℝ} {B : ℝ}
    (hU : ∀ α, |U α| ≤ B) (i : tensorProductIndex n d) :
    |symmetricTensorVector U i| ≤ B ^ d := by
  rw [symmetricTensorVector_apply, Finset.abs_prod]
  have hgen : ∀ s : Finset (Fin n), ∏ α ∈ s, |U α| ≤ B ^ s.card := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hU a) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        ((abs_nonneg _).trans (hU a))
  exact (hgen i.1).trans_eq (congrArg (B ^ ·) i.2)

private lemma memLp_quadForm_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {U : Fin n → Ω → ℝ}
    (hU_meas : ∀ α, Measurable (U α)) {B : ℝ} (hB0 : 0 ≤ B)
    (hU_bound : ∀ α ω, |U α ω| ≤ B)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ) :
    MemLp (fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ U α ω) ⬝ᵥ
      (A *ᵥ symmetricTensorVector (d := d) (fun α ↦ U α ω))) 2 P := by
  let u : Ω → tensorProductIndex n d → ℝ :=
    fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ U α ω)
  have hu_meas : ∀ i, Measurable (fun ω ↦ u ω i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_symmetricTensorVector hU_meas)
  have hq_meas : Measurable (fun ω ↦ u ω ⬝ᵥ (A *ᵥ u ω)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum _ fun i _ ↦
      (hu_meas i).mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hu_meas j))
  refine MemLp.of_bound hq_meas.aestronglyMeasurable
    (∑ i : tensorProductIndex n d, ∑ j : tensorProductIndex n d, |A i j| * B ^ d * B ^ d)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  have hi := abs_symmetricTensorVector_le (fun α ↦ hU_bound α ω) i
  have hj := abs_symmetricTensorVector_le (fun α ↦ hU_bound α ω) j
  rw [show |u ω i * (A i j * u ω j)| = |A i j| * |u ω i| * |u ω j| by rw [abs_mul, abs_mul]; ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hj (abs_nonneg _) (by positivity)

private lemma step_a_l1_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ)
    (hA_symm : A.IsHermitian)
    (hA_norm : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1) :
    let Y : Fin n → Ω → ℝ := fun α ω ↦ truncFn n d (X α ω)
    let Z : Fin n → Ω → ℝ := fun α ω ↦ Y α ω - ∫ ω', Y α ω' ∂P
    let y : Ω → tensorProductIndex n d → ℝ :=
      fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ Y α ω)
    let z : Ω → tensorProductIndex n d → ℝ :=
      fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ Z α ω)
    let L : ℝ := ⨆ α : Fin n,
      (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P
    Integrable (fun ω ↦ z ω ⬝ᵥ (A *ᵥ z ω) - y ω ⬝ᵥ (A *ᵥ y ω)) P ∧
    ∫ ω, |z ω ⬝ᵥ (A *ᵥ z ω) - y ω ⬝ᵥ (A *ᵥ y ω)| ∂P ≤ 2 * (n.choose d : ℝ) * L := by
  intro Y Z y z L
  obtain ⟨_, hX_meas, hX_indep, hX_int, hX_mean, hX2_int, hX2, _⟩ :=
    (isRandomTensorModelWith_iff P X x).1 hx
  let B : ℝ := 2 * (1 + (n : ℝ))
  have hB0 : 0 ≤ B := by positivity
  let μ : Fin n → ℝ := fun α ↦ ∫ ω, Y α ω ∂P
  let W : ℕ → Fin n → Ω → ℝ := fun k α ω ↦ if α.1 < k then Z α ω else Y α ω
  let zVec : ℕ → Ω → tensorProductIndex n d → ℝ :=
    fun k ω ↦ symmetricTensorVector (d := d) (fun α ↦ W k α ω)
  have hW_meas : ∀ k α, Measurable (W k α) := fun k α ↦ by
    dsimp only [W]; split_ifs
    · exact ((measurable_truncFn n d).comp (hX_meas α)).sub_const _
    · exact (measurable_truncFn n d).comp (hX_meas α)
  have hW_bound : ∀ k α ω, |W k α ω| ≤ B := fun k α ω ↦ by
    dsimp only [W]; split_ifs
    · exact abs_centered_truncFn_le hd (hX_meas α) ω
    · exact (abs_truncFn_le hd (X α ω)).trans (by dsimp only [B]; linarith)
  have hW_indep : ∀ k, iIndepFun (W k) P := fun k ↦
    hX_indep.comp (fun α t ↦ if α.1 < k then truncFn n d t - μ α else truncFn n d t) fun α ↦ by
      split_ifs
      · exact (measurable_truncFn n d).sub_const _
      · exact measurable_truncFn n d
  have hW_sq_le : ∀ k α, ∫ ω, W k α ω ^ 2 ∂P ≤ 1 := fun k α ↦ by
    by_cases h : α.1 < k
    · simpa [W, h, Z, Y] using (centered_truncFn_moments hd hdn (hX_meas α) (hX_int α)
        (hX_mean α) (hX2_int α) (hX2 α)).2.2.1
    · have hpt : ∀ ω, Y α ω ^ 2 ≤ X α ω ^ 2 := fun ω ↦ by
        rw [truncFn_pow_eq_indicator n d (X α) (by omega) ω]
        by_cases hω : ω ∈ {ω' | (d : ℝ) * X α ω' ^ 2 ≤ (n : ℝ)}
        · simp [Set.indicator_of_mem hω]
        · simp [Set.indicator_of_notMem hω, sq_nonneg]
      have hY2_int : Integrable (fun ω ↦ Y α ω ^ 2) P :=
        Integrable.of_bound
          (((measurable_truncFn n d).comp (hX_meas α)).pow_const 2).aestronglyMeasurable
          ((1 + (n : ℝ)) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncFn_le hd (X α ω)) 2)
      simpa [W, h, hX2 α] using integral_mono hY2_int (hX2_int α) hpt
  have hzVec_int_q : ∀ k, Integrable (fun ω ↦ zVec k ω ⬝ᵥ (A *ᵥ zVec k ω)) P := fun k ↦
    (memLp_quadForm_of_bounded (hW_meas k) hB0 (hW_bound k) A).integrable one_le_two
  have hz0 : zVec 0 = y := by ext ω i; simp [zVec, W, y]
  have hzn : zVec n = z := by
    ext ω i; simp only [zVec, symmetricTensorVector_apply, z]
    exact Finset.prod_congr rfl fun α _ ↦ by simp [W, α.2]
  have hdiff_int : Integrable (fun ω ↦ z ω ⬝ᵥ (A *ᵥ z ω) - y ω ⬝ᵥ (A *ᵥ y ω)) P := by
    rw [← hzn, ← hz0]; exact (hzVec_int_q n).sub (hzVec_int_q 0)
  refine ⟨hdiff_int, ?_⟩
  have htele : ∀ ω, |z ω ⬝ᵥ (A *ᵥ z ω) - y ω ⬝ᵥ (A *ᵥ y ω)| ≤
      ∑ k ∈ Finset.range n,
        |zVec (k + 1) ω ⬝ᵥ (A *ᵥ zVec (k + 1) ω) - zVec k ω ⬝ᵥ (A *ᵥ zVec k ω)| := fun ω ↦ by
    rw [← hzn, ← hz0, ← Finset.sum_range_sub (fun k ↦ zVec k ω ⬝ᵥ (A *ᵥ zVec k ω)) n]
    exact Finset.abs_sum_le_sum_abs _ _
  have hstep_int : ∀ k, Integrable
      (fun ω ↦ |zVec (k + 1) ω ⬝ᵥ (A *ᵥ zVec (k + 1) ω) - zVec k ω ⬝ᵥ (A *ᵥ zVec k ω)|) P :=
    fun k ↦ ((hzVec_int_q (k + 1)).sub (hzVec_int_q k)).abs
  have hsum_le : ∫ ω, |z ω ⬝ᵥ (A *ᵥ z ω) - y ω ⬝ᵥ (A *ᵥ y ω)| ∂P ≤
      ∑ k ∈ Finset.range n,
        ∫ ω, |zVec (k + 1) ω ⬝ᵥ (A *ᵥ zVec (k + 1) ω) - zVec k ω ⬝ᵥ (A *ᵥ zVec k ω)| ∂P :=
    (integral_mono hdiff_int.abs (integrable_finsetSum _ fun k _ ↦ hstep_int k) htele).trans_eq
      (integral_finsetSum _ fun k _ ↦ hstep_int k)
  have hnorm_sq_le : ∀ k, ∫ ω, (∑ i, zVec k ω i ^ 2) ∂P ≤ (n.choose d : ℝ) := fun k ↦ by
    have hi_int : ∀ i : tensorProductIndex n d, Integrable (fun ω ↦ zVec k ω i ^ 2) P := fun i ↦
      Integrable.of_bound
        (((measurable_pi_apply i).comp
          (measurable_symmetricTensorVector (hW_meas k))).pow_const 2).aestronglyMeasurable
        ((B ^ d) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_symmetricTensorVector_le (fun α ↦ hW_bound k α ω) i) 2)
    rw [integral_finsetSum _ fun i _ ↦ hi_int i]
    calc
      ∑ i : tensorProductIndex n d, ∫ ω, zVec k ω i ^ 2 ∂P
          = ∑ i : tensorProductIndex n d, ∏ α ∈ i.1, ∫ ω, W k α ω ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq_prod : (fun ω ↦ zVec k ω i ^ 2) = fun ω ↦ ∏ α ∈ i.1, W k α ω ^ 2 := by
          ext ω; simp [zVec, Finset.prod_pow]
        rw [hsq_prod]
        exact integral_finset_prod_of_iIndepFun (fun α ↦ (hW_meas k α).pow_const 2)
          ((hW_indep k).comp (fun _ t ↦ t ^ 2) (fun _ ↦ measurable_id.pow_const 2)) i.1
      _ ≤ ∑ _i : tensorProductIndex n d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
        Finset.prod_le_one₀ (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun α _ ↦ hW_sq_le k α)
      _ = (n.choose d : ℝ) := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hd.trans hdn))
  have hterm_le : ∀ k ∈ Finset.range n,
      ∫ ω, |zVec (k + 1) ω ⬝ᵥ (A *ᵥ zVec (k + 1) ω) - zVec k ω ⬝ᵥ (A *ᵥ zVec k ω)| ∂P ≤
        2 * (n.choose d : ℝ) * L / (n : ℝ) := by
    intro k hk
    let κ : Fin n := ⟨k, Finset.mem_range.1 hk⟩
    let ξ : ℕ → Ω → ℝ := fun m ω ↦ Real.sqrt (∑ i, zVec m ω i ^ 2)
    let δ : Ω → ℝ := fun ω ↦ Real.sqrt (∑ i, (zVec (k + 1) ω i - zVec k ω i) ^ 2)
    have hξ_meas : ∀ m, Measurable (ξ m) := fun m ↦
      (Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp
          (measurable_symmetricTensorVector (hW_meas m))).pow_const 2).sqrt
    have hδ_meas : Measurable δ :=
      (Finset.measurable_sum _ fun i _ ↦
        (((measurable_pi_apply i).comp (measurable_symmetricTensorVector (hW_meas (k + 1)))).sub
          ((measurable_pi_apply i).comp
            (measurable_symmetricTensorVector (hW_meas k)))).pow_const 2).sqrt
    let Cξ : ℝ := Real.sqrt ((n.choose d : ℝ) * (B ^ d) ^ 2)
    have hξ_bound : ∀ m ω, |ξ m ω| ≤ Cξ := fun m ω ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt
        ((Finset.sum_le_sum (g := fun _ ↦ (B ^ d) ^ 2) fun i _ ↦ ?_).trans_eq (by simp))
      simpa [zVec, sq_abs] using pow_le_pow_left₀ (abs_nonneg (zVec m ω i))
        (abs_symmetricTensorVector_le (fun α ↦ hW_bound m α ω) i) 2
    have hδ_bound : ∀ ω, |δ ω| ≤ 2 * Cξ := fun ω ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Cξ),
        show (2 * Cξ) ^ 2 = (n.choose d : ℝ) * (2 * B ^ d) ^ 2 by
          dsimp only [Cξ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring]
      refine Real.sqrt_le_sqrt
        ((Finset.sum_le_sum (g := fun _ ↦ (2 * B ^ d) ^ 2) fun i _ ↦ ?_).trans_eq (by simp))
      have hsub : |zVec (k + 1) ω i - zVec k ω i| ≤ 2 * B ^ d := by
        linarith [abs_sub (zVec (k + 1) ω i) (zVec k ω i),
          abs_symmetricTensorVector_le (fun α ↦ hW_bound (k + 1) α ω) i,
          abs_symmetricTensorVector_le (fun α ↦ hW_bound k α ω) i]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsub 2
    have hξ_lp : ∀ m, MemLp (ξ m) 2 P := fun m ↦
      MemLp.of_bound (hξ_meas m).aestronglyMeasurable Cξ
        (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hξ_bound m ω)
    have hδ_lp : MemLp δ 2 P :=
      MemLp.of_bound hδ_meas.aestronglyMeasurable (2 * Cξ)
        (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hδ_bound ω)
    have hδξ_int : ∀ m, Integrable (fun ω ↦ δ ω * ξ m ω) P := fun m ↦ hδ_lp.integrable_mul (hξ_lp m)
    have hint_lip : ∫ ω,
        |zVec (k + 1) ω ⬝ᵥ (A *ᵥ zVec (k + 1) ω) - zVec k ω ⬝ᵥ (A *ᵥ zVec k ω)| ∂P ≤
          Real.sqrt (∫ ω, δ ω ^ 2 ∂P) *
            (Real.sqrt (∫ ω, ξ (k + 1) ω ^ 2 ∂P) + Real.sqrt (∫ ω, ξ k ω ^ 2 ∂P)) := by
      have h1 := integral_mono (hstep_int k) ((hδξ_int (k + 1)).add (hδξ_int k)) fun ω ↦ by
        simpa [δ, ξ, mul_add] using
          abs_quadForm_sub_le A hA_symm hA_norm (zVec (k + 1) ω) (zVec k ω)
      change _ ≤ ∫ ω, δ ω * ξ (k + 1) ω + δ ω * ξ k ω ∂P at h1
      rw [integral_add (hδξ_int (k + 1)) (hδξ_int k)] at h1
      linarith [integral_mul_le_sqrt_mul_sqrt hδ_lp (hξ_lp (k + 1)),
        integral_mul_le_sqrt_mul_sqrt hδ_lp (hξ_lp k)]
    have hξ_le : ∀ m, Real.sqrt (∫ ω, ξ m ω ^ 2 ∂P) ≤ Real.sqrt (n.choose d : ℝ) := fun m ↦ by
      simp_rw [show ∀ ω, ξ m ω ^ 2 = ∑ i, zVec m ω i ^ 2 from fun _ ↦
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.sqrt_le_sqrt (hnorm_sq_le m)
    have hdiff_entry : ∀ ω (i : tensorProductIndex n d),
        zVec (k + 1) ω i - zVec k ω i =
          if κ ∈ i.1 then (-μ κ) * ∏ α ∈ i.1.erase κ, W k α ω else 0 := by
      intro ω i
      have hW_other : ∀ α : Fin n, α ≠ κ → W (k + 1) α ω = W k α ω := fun α hne ↦ by
        have hiff : α.1 < k + 1 ↔ α.1 < k := by
          have : α.1 ≠ k := fun hval ↦ hne (Fin.ext hval); omega
        simp [W, hiff]
      have hW_κ : W (k + 1) κ ω - W k κ ω = -μ κ := by simp [W, κ, Nat.lt_succ_self k, Z, Y, μ]
      by_cases hκ : κ ∈ i.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hκ h]
        simp only [zVec, symmetricTensorVector_apply]
        rw [← Finset.mul_prod_erase i.1 (fun α ↦ W (k + 1) α ω) hκ,
          ← Finset.mul_prod_erase i.1 (fun α ↦ W k α ω) hκ,
          Finset.prod_congr rfl fun α hα ↦ hW_other α (Finset.ne_of_mem_erase hα),
          ← sub_mul, hW_κ]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hκ]
        simp only [zVec, symmetricTensorVector_apply]
        rw [Finset.prod_congr rfl fun α hα ↦ hW_other α (fun heq ↦ hκ (heq ▸ hα)), sub_self]
    have hδ_int_le : ∫ ω, δ ω ^ 2 ∂P ≤
        (μ κ) ^ 2 * ((n.choose d : ℝ) * (d : ℝ) / (n : ℝ)) := by
      simp_rw [show ∀ ω, δ ω ^ 2 = ∑ i, (zVec (k + 1) ω i - zVec k ω i) ^ 2 from fun _ ↦
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hi_int : ∀ i : tensorProductIndex n d,
          Integrable (fun ω ↦ (zVec (k + 1) ω i - zVec k ω i) ^ 2) P := fun i ↦
        Integrable.of_bound
          ((((measurable_pi_apply i).comp (measurable_symmetricTensorVector (hW_meas (k + 1)))).sub
            ((measurable_pi_apply i).comp
              (measurable_symmetricTensorVector (hW_meas k)))).pow_const 2).aestronglyMeasurable
          ((2 * B ^ d) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            have hsub : |zVec (k + 1) ω i - zVec k ω i| ≤ 2 * B ^ d := by
              linarith [abs_sub (zVec (k + 1) ω i) (zVec k ω i),
                abs_symmetricTensorVector_le (fun α ↦ hW_bound (k + 1) α ω) i,
                abs_symmetricTensorVector_le (fun α ↦ hW_bound k α ω) i]
            exact pow_le_pow_left₀ (abs_nonneg _) hsub 2)
      rw [integral_finsetSum _ fun i _ ↦ hi_int i]
      calc
        ∑ i : tensorProductIndex n d, ∫ ω, (zVec (k + 1) ω i - zVec k ω i) ^ 2 ∂P
            ≤ ∑ i : tensorProductIndex n d, (if κ ∈ i.1 then (μ κ) ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ ↦ by
            simp_rw [hdiff_entry]
            by_cases hκ : κ ∈ i.1
            · simp only [hκ, ↓reduceIte]
              rw [show (fun ω ↦ ((-μ κ) * ∏ α ∈ i.1.erase κ, W k α ω) ^ 2) =
                  fun ω ↦ (μ κ) ^ 2 * ∏ α ∈ i.1.erase κ, W k α ω ^ 2 from
                  funext fun ω ↦ by rw [mul_pow, Finset.prod_pow]; ring,
                integral_const_mul,
                integral_finset_prod_of_iIndepFun (fun α ↦ (hW_meas k α).pow_const 2)
                  ((hW_indep k).comp (fun _ t ↦ t ^ 2) (fun _ ↦ measurable_id.pow_const 2))]
              exact mul_le_of_le_one_right (sq_nonneg _) (Finset.prod_le_one₀
                (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun α _ ↦ hW_sq_le k α))
            · simp [hκ]
        _ = (μ κ) ^ 2 * ((n.choose d : ℝ) * (d : ℝ) / (n : ℝ)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm, card_tensorProductIndex_mem_eq hd hdn κ]
    have hδ_sqrt_le : Real.sqrt (∫ ω, δ ω ^ 2 ∂P) ≤
        |μ κ| * Real.sqrt (n.choose d : ℝ) * Real.sqrt ((d : ℝ) / (n : ℝ)) :=
      (Real.sqrt_le_sqrt hδ_int_le).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_div_assoc,
          Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc])
    have hμ_abs := abs_integral_truncFn_le hd hdn (hX_meas κ) (hX_int κ) (hX_mean κ) (hX2_int κ)
    have htail_κ_le : (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X κ ω ^ 2}, X κ ω ^ 2 ∂P ≤ L :=
      le_ciSup_fin (g := fun α ↦
        (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P) κ
    have hsq_p := Real.mul_self_sqrt (Nat.cast_nonneg (n.choose d))
    have hsq_dn := Real.mul_self_sqrt (show 0 ≤ (d : ℝ) / (n : ℝ) by positivity)
    calc
      ∫ ω, |zVec (k + 1) ω ⬝ᵥ (A *ᵥ zVec (k + 1) ω) - zVec k ω ⬝ᵥ (A *ᵥ zVec k ω)| ∂P
          ≤ (|μ κ| * Real.sqrt (n.choose d : ℝ) * Real.sqrt ((d : ℝ) / (n : ℝ))) *
              (2 * Real.sqrt (n.choose d : ℝ)) :=
        hint_lip.trans (mul_le_mul hδ_sqrt_le (by linarith [hξ_le (k + 1), hξ_le k])
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity))
      _ = 2 * (n.choose d : ℝ) * Real.sqrt ((d : ℝ) / (n : ℝ)) * |μ κ| := by
        linear_combination 2 * Real.sqrt ((d : ℝ) / (n : ℝ)) * |μ κ| * hsq_p
      _ ≤ 2 * (n.choose d : ℝ) * Real.sqrt ((d : ℝ) / (n : ℝ)) *
            (Real.sqrt ((d : ℝ) / (n : ℝ)) *
              ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X κ ω ^ 2}, X κ ω ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hμ_abs (by positivity)
      _ = 2 * (n.choose d : ℝ) *
            ((d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X κ ω ^ 2}, X κ ω ^ 2 ∂P) / (n : ℝ) := by
        have hmul : Real.sqrt ((d : ℝ) / (n : ℝ)) *
            (Real.sqrt ((d : ℝ) / (n : ℝ)) *
              ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X κ ω ^ 2}, X κ ω ^ 2 ∂P) =
            ((d : ℝ) / (n : ℝ)) *
              ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X κ ω ^ 2}, X κ ω ^ 2 ∂P := by
          rw [← mul_assoc, hsq_dn]
        rw [mul_assoc (2 * (n.choose d : ℝ)), hmul]; ring
      _ ≤ 2 * (n.choose d : ℝ) * L / (n : ℝ) := by gcongr
  calc
    ∫ ω, |z ω ⬝ᵥ (A *ᵥ z ω) - y ω ⬝ᵥ (A *ᵥ y ω)| ∂P
        ≤ ∑ _k ∈ Finset.range n, (2 * (n.choose d : ℝ) * L / (n : ℝ)) :=
      hsum_le.trans (Finset.sum_le_sum hterm_le)
    _ = (n : ℝ) * (2 * (n.choose d : ℝ) * L / (n : ℝ)) := by simp
    _ = 2 * (n.choose d : ℝ) * L := by field_simp [hn_pos.ne']

private lemma step_b_variance_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (hdn16 : 16 * d ≤ n)
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ)
    (hA_norm : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1)
    (hL_half : (⨆ α : Fin n,
      (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P) +
      (⨆ α : Fin n,
        (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P) ^ 2 ≤ 1 / 2)
    (hM4_small : 128 * (⨆ α : Fin n,
      ((d : ℝ) ^ 2 / (n : ℝ)) *
        ∫ ω in {ω | (d : ℝ) * X α ω ^ 2 ≤ (n : ℝ)}, X α ω ^ 4 ∂P) ≤ 1) :
    let Y : Fin n → Ω → ℝ := fun α ω ↦ truncFn n d (X α ω)
    let Z : Fin n → Ω → ℝ := fun α ω ↦ Y α ω - ∫ ω', Y α ω' ∂P
    let z : Ω → tensorProductIndex n d → ℝ :=
      fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ Z α ω)
    let M4 : ℝ := ⨆ α : Fin n,
      ((d : ℝ) ^ 2 / (n : ℝ)) *
        ∫ ω in {ω | (d : ℝ) * X α ω ^ 2 ≤ (n : ℝ)}, X α ω ^ 4 ∂P
    MemLp (fun ω ↦ z ω ⬝ᵥ (A *ᵥ z ω)) 2 P ∧
    variance (fun ω ↦ z ω ⬝ᵥ (A *ᵥ z ω)) P ≤ (n.choose d : ℝ) ^ 2 * (4096 * M4) := by
  open scoped Matrix.Norms.L2Operator in
  intro Y Z z M4
  obtain ⟨hdn, hX_meas, hX_indep, hX_int, hX_mean, hX2_int, hX2, _⟩ :=
    (isRandomTensorModelWith_iff P X x).1 hx
  let L : ℝ := ⨆ α : Fin n,
    (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P
  let B : ℝ := 2 * (1 + (n : ℝ))
  have hZ_meas : ∀ α, Measurable (Z α) := fun α ↦
    ((measurable_truncFn n d).comp (hX_meas α)).sub measurable_const
  have hZ_bound : ∀ α ω, |Z α ω| ≤ B := fun α ω ↦ abs_centered_truncFn_le hd (hX_meas α) ω
  refine ⟨memLp_quadForm_of_bounded hZ_meas (by positivity) hZ_bound A, ?_⟩
  let σSq : Fin n → ℝ := fun α ↦ ∫ ω, Z α ω ^ 2 ∂P
  have hσ_bounds : ∀ α, 1 / 2 ≤ σSq α ∧ σSq α ≤ 1 := fun α ↦ by
    have hm := centered_truncFn_moments hd hdn (hX_meas α) (hX_int α) (hX_mean α)
      (hX2_int α) (hX2 α)
    have hLα : (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P ≤ L :=
      le_ciSup_fin (g := fun β ↦
        (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X β ω ^ 2}, X β ω ^ 2 ∂P) α
    have hLα0 : 0 ≤ (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P :=
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsq_le := pow_le_pow_left₀ hLα0 hLα 2
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : 1 - σSq α ≤ (d : ℝ) * (1 - σSq α) := by nlinarith [hd1, hm.2.2.1]
    exact ⟨by linarith [hm.2.2.2.2.1, hL_half], hm.2.2.1⟩
  let Zbar : Fin n → Ω → ℝ := fun α ω ↦ Z α ω / Real.sqrt (σSq α)
  have hZbar_meas : ∀ α, Measurable (Zbar α) := fun α ↦ (hZ_meas α).div_const _
  have hZbar_indep : iIndepFun Zbar P :=
    hX_indep.comp (fun α t ↦ (truncFn n d t - ∫ ω', Y α ω' ∂P) / Real.sqrt (σSq α))
      (fun _ ↦ ((measurable_truncFn n d).sub measurable_const).div_const _)
  have hZbar_mean : ∀ α, ∫ ω, Zbar α ω ∂P = 0 := fun α ↦ by
    dsimp only [Zbar]
    rw [integral_div, (centered_truncFn_moments hd hdn (hX_meas α) (hX_int α) (hX_mean α)
      (hX2_int α) (hX2 α)).1, zero_div]
  have hZbar_sq : ∀ α, ∫ ω, Zbar α ω ^ 2 ∂P = 1 := fun α ↦ by
    have hpos : 0 < σSq α := by linarith [(hσ_bounds α).1]
    rw [show (fun ω ↦ Zbar α ω ^ 2) = fun ω ↦ Z α ω ^ 2 / σSq α from
      funext fun ω ↦ by simp [Zbar, div_pow, Real.sq_sqrt hpos.le], integral_div, div_self hpos.ne']
  have hZbar4_int : ∀ α, Integrable (fun ω ↦ Zbar α ω ^ 4) P := fun α ↦ by
    have hpos : 0 < Real.sqrt (σSq α) := Real.sqrt_pos.2 (by linarith [(hσ_bounds α).1])
    exact Integrable.of_bound ((hZbar_meas α).pow_const 4).aestronglyMeasurable
      ((B / Real.sqrt (σSq α)) ^ 4) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_div, abs_of_pos hpos]
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (hZ_bound α ω) hpos.le) 4)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hK_mul_le : maxFourthMoment P Zbar * (d : ℝ) ^ 2 / (n : ℝ) ≤ 64 * M4 := by
    have hK_le : maxFourthMoment P Zbar ≤ 64 * M4 * (n : ℝ) / (d : ℝ) ^ 2 := by
      refine maxFourthMoment_le_of_pos P hn1 fun α ↦ ?_
      have hm := centered_truncFn_moments hd hdn (hX_meas α) (hX_int α) (hX_mean α)
        (hX2_int α) (hX2 α)
      have hpos : 0 < σSq α := by linarith [(hσ_bounds α).1]
      have hs4 : Real.sqrt (σSq α) ^ 4 = σSq α ^ 2 := by
        rw [show Real.sqrt (σSq α) ^ 4 = (Real.sqrt (σSq α) ^ 2) ^ 2 by ring, Real.sq_sqrt hpos.le]
      rw [show (fun ω ↦ Zbar α ω ^ 4) = fun ω ↦ Z α ω ^ 4 / σSq α ^ 2 from
        funext fun ω ↦ by simp [Zbar, div_pow, hs4], integral_div]
      have hdiv_le : (∫ ω, Z α ω ^ 4 ∂P) / σSq α ^ 2 ≤
          64 * ∫ ω in {ω | (d : ℝ) * X α ω ^ 2 ≤ (n : ℝ)}, X α ω ^ 4 ∂P := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hm.2.2.2.2.2, show (1 / 4 : ℝ) ≤ σSq α ^ 2 by nlinarith [(hσ_bounds α).1],
          show 0 ≤ ∫ ω, Z α ω ^ 4 ∂P from integral_nonneg fun _ ↦ by positivity]
      have hM4α : ((d : ℝ) ^ 2 / (n : ℝ)) *
          ∫ ω in {ω | (d : ℝ) * X α ω ^ 2 ≤ (n : ℝ)}, X α ω ^ 4 ∂P ≤ M4 :=
        le_ciSup_fin (g := fun β ↦ ((d : ℝ) ^ 2 / (n : ℝ)) *
          ∫ ω in {ω | (d : ℝ) * X β ω ^ 2 ≤ (n : ℝ)}, X β ω ^ 4 ∂P) α
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hM4α hn_pos.le
      have h2 : (((d : ℝ) ^ 2 / (n : ℝ)) *
          ∫ ω in {ω | (d : ℝ) * X α ω ^ 2 ≤ (n : ℝ)}, X α ω ^ 4 ∂P) * (n : ℝ) =
          (∫ ω in {ω | (d : ℝ) * X α ω ^ 2 ≤ (n : ℝ)}, X α ω ^ 4 ∂P) * (d : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
      nlinarith
    rw [div_le_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_right hK_le (sq_nonneg (d : ℝ))
    have hcancel : 64 * M4 * (n : ℝ) / (d : ℝ) ^ 2 * (d : ℝ) ^ 2 = 64 * M4 * (n : ℝ) := by
      field_simp [hd_pos.ne']
    linarith
  have hK_cond : 2 * maxFourthMoment P Zbar * (d : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_right
      (show 2 * (maxFourthMoment P Zbar * (d : ℝ) ^ 2 / (n : ℝ)) ≤ 1 by
        linarith [hK_mul_le, hM4_small]) hn_pos.le
    have hcancel : 2 * (maxFourthMoment P Zbar * (d : ℝ) ^ 2 / (n : ℝ)) * (n : ℝ) =
        2 * maxFourthMoment P Zbar * (d : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    linarith
  let D_half : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ :=
    Matrix.diagonal fun i ↦ ∏ α ∈ i.1, Real.sqrt (σSq α)
  let Bmat : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ := D_half * A * D_half
  have hquad_eq : (fun ω ↦ z ω ⬝ᵥ (A *ᵥ z ω)) =
      fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ Zbar α ω) ⬝ᵥ
        (Bmat *ᵥ symmetricTensorVector (d := d) (fun α ↦ Zbar α ω)) := by
    ext ω
    let zb : tensorProductIndex n d → ℝ := symmetricTensorVector (d := d) (fun α ↦ Zbar α ω)
    have hz_eq : z ω = D_half *ᵥ zb := by
      ext i
      simp only [D_half, Matrix.mulVec_diagonal, z, zb, symmetricTensorVector_apply,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      have hpos : 0 < Real.sqrt (σSq α) := Real.sqrt_pos.2 (by linarith [(hσ_bounds α).1])
      dsimp only [Zbar]; field_simp [hpos.ne']
    change z ω ⬝ᵥ (A *ᵥ z ω) = zb ⬝ᵥ (Bmat *ᵥ zb)
    rw [hz_eq, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.diagonal_transpose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hD_norm : ‖D_half‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun α _ ↦
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (hσ_bounds α).2
  have hB_norm : ‖Bmat‖ ≤ 1 := by
    have hDA : ‖D_half * A‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by
        simpa using mul_le_mul hD_norm hA_norm (norm_nonneg _) zero_le_one)
    exact (norm_mul_le _ _).trans (by
      simpa using mul_le_mul hDA hD_norm (norm_nonneg _) zero_le_one)
  have htrace_le : (Bmat * Bmatᵀ).trace ≤ (n.choose d : ℝ) := by
    have hBT_norm : ‖Bmatᵀ‖ = ‖Bmat‖ := by simpa using Matrix.l2_opNorm_conjTranspose Bmat
    have hBBT_norm : ‖Bmat * Bmatᵀ‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by
        rw [hBT_norm]; simpa using mul_le_mul hB_norm hB_norm (norm_nonneg _) zero_le_one)
    have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (Bmat * Bmatᵀ)
    rw [card_tensorProductIndex, Real.norm_eq_abs] at htr
    linarith [le_abs_self (Bmat * Bmatᵀ).trace,
      mul_le_mul_of_nonneg_left hBBT_norm (Nat.cast_nonneg (n.choose d))]
  have htr_nonneg : 0 ≤ (Bmat * Bmatᵀ).trace := by
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hM4_nonneg : 0 ≤ M4 :=
    ciSup_fin_nonneg fun α ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hK_nonneg : 0 ≤ maxFourthMoment P Zbar := maxFourthMoment_nonneg P Zbar
  rw [hquad_eq]
  refine (variance_quadForm_symmetricTensorVector_le hd hdn16 hZbar_meas hZbar_indep
    hZbar_mean hZbar_sq hZbar4_int Bmat hK_cond).trans ?_
  calc
    (n.choose d : ℝ) * (Bmat * Bmatᵀ).trace *
        (64 * maxFourthMoment P Zbar * (d : ℝ) ^ 2 / (n : ℝ))
        ≤ (n.choose d : ℝ) * (n.choose d : ℝ) * (64 * (64 * M4)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left htrace_le (Nat.cast_nonneg _)) ?_
        (by positivity) (by positivity)
      rw [show 64 * maxFourthMoment P Zbar * (d : ℝ) ^ 2 / (n : ℝ) =
        64 * (maxFourthMoment P Zbar * (d : ℝ) ^ 2 / (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hK_mul_le (by positivity)
    _ = (n.choose d : ℝ) ^ 2 * (4096 * M4) := by ring

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu0 : ∀ α ∈ s, 0 ≤ u α) (hu1 : ∀ α ∈ s, u α ≤ 1) :
    0 ≤ 1 - ∏ α ∈ s, u α ∧ 1 - ∏ α ∈ s, u α ≤ ∑ α ∈ s, (1 - u α) := by
  classical
  refine ⟨sub_nonneg.2 (Finset.prod_le_one₀ hu0 hu1), ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu0_s : ∀ α ∈ s, 0 ≤ u α := fun α hα ↦ hu0 α (Finset.mem_insert_of_mem hα)
    have hu1_s : ∀ α ∈ s, u α ≤ 1 := fun α hα ↦ hu1 α (Finset.mem_insert_of_mem hα)
    have hprod_le1 : 0 ≤ 1 - ∏ α ∈ s, u α := sub_nonneg.2 (Finset.prod_le_one₀ hu0_s hu1_s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hid : 1 - u a * ∏ α ∈ s, u α = (1 - u a) + u a * (1 - ∏ α ∈ s, u α) := by ring
    rw [hid]
    have hmul : u a * (1 - ∏ α ∈ s, u α) ≤ 1 * ∑ α ∈ s, (1 - u α) :=
      (mul_le_mul_of_nonneg_right (hu1 a (Finset.mem_insert_self a s)) hprod_le1).trans
        (mul_le_mul_of_nonneg_left (ih hu0_s hu1_s) zero_le_one)
    linarith

private lemma step_c_trace_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ)
    (hA_norm : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1) :
    let Y : Fin n → Ω → ℝ := fun α ω ↦ truncFn n d (X α ω)
    let Z : Fin n → Ω → ℝ := fun α ω ↦ Y α ω - ∫ ω', Y α ω' ∂P
    let z : Ω → tensorProductIndex n d → ℝ :=
      fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ Z α ω)
    let L : ℝ := ⨆ α : Fin n,
      (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P
    |(∫ ω, z ω ⬝ᵥ (A *ᵥ z ω) ∂P) - A.trace| ≤ (n.choose d : ℝ) * (L + L ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  intro Y Z z L
  obtain ⟨_, hX_meas, hX_indep, hX_int, hX_mean, hX2_int, hX2, _⟩ :=
    (isRandomTensorModelWith_iff P X x).1 hx
  let B : ℝ := 2 * (1 + (n : ℝ))
  have hZ_meas : ∀ α, Measurable (Z α) := fun α ↦
    ((measurable_truncFn n d).comp (hX_meas α)).sub measurable_const
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun α t ↦ truncFn n d t - ∫ ω', Y α ω' ∂P)
      (fun _ ↦ (measurable_truncFn n d).sub measurable_const)
  have hZ_bound : ∀ α ω, |Z α ω| ≤ B := fun α ω ↦ abs_centered_truncFn_le hd (hX_meas α) ω
  let σSq : Fin n → ℝ := fun α ↦ ∫ ω, Z α ω ^ 2 ∂P
  have hz_prod_int : ∀ i j : tensorProductIndex n d, Integrable (fun ω ↦ z ω i * z ω j) P :=
    fun i j ↦
      Integrable.of_bound
        (((measurable_pi_apply i).comp (measurable_symmetricTensorVector hZ_meas)).mul
          ((measurable_pi_apply j).comp
            (measurable_symmetricTensorVector hZ_meas))).aestronglyMeasurable
        (B ^ d * B ^ d) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (abs_symmetricTensorVector_le (fun α ↦ hZ_bound α ω) i)
            (abs_symmetricTensorVector_le (fun α ↦ hZ_bound α ω) j)
            (abs_nonneg _) (by positivity))
  have hz_cov : ∀ i j : tensorProductIndex n d,
      ∫ ω, z ω i * z ω j ∂P = if i = j then ∏ α ∈ i.1, σSq α else 0 := by
    intro i j
    let U : Fin n → Ω → ℝ := fun α ω ↦ if α ∈ i.1 ∩ j.1 then Z α ω ^ 2 else Z α ω
    have hU_meas : ∀ α, Measurable (U α) := fun α ↦ by
      dsimp only [U]; split_ifs
      · exact (hZ_meas α).pow_const 2
      · exact hZ_meas α
    have hU_indep : iIndepFun U P :=
      hZ_indep.comp (fun α t ↦ if α ∈ i.1 ∩ j.1 then t ^ 2 else t) fun α ↦ by
        split_ifs
        · exact measurable_id.pow_const 2
        · exact measurable_id'
    have hU_mem : ∀ α ω, α ∈ i.1 ∩ j.1 → U α ω = Z α ω ^ 2 :=
      fun _ _ hα ↦ ite_eq_left_iff.mpr fun h ↦ absurd hα h
    have hU_notMem : ∀ α ω, α ∉ i.1 ∩ j.1 → U α ω = Z α ω :=
      fun _ _ hα ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα
    have hprod_eq : ∀ ω, z ω i * z ω j = ∏ α ∈ i.1 ∪ j.1, U α ω := fun ω ↦ by
      simp only [z, symmetricTensorVector_apply]
      rw [← Finset.prod_inter_mul_prod_sdiff i.1 (i.1 ∩ j.1) (fun α ↦ Z α ω),
        ← Finset.prod_inter_mul_prod_sdiff j.1 (i.1 ∩ j.1) (fun α ↦ Z α ω),
        ← Finset.prod_inter_mul_prod_sdiff (i.1 ∪ j.1) (i.1 ∩ j.1) (fun α ↦ U α ω),
        Finset.inter_eq_right.2 Finset.inter_subset_left,
        Finset.inter_eq_right.2 Finset.inter_subset_right,
        Finset.inter_eq_right.2 (Finset.inter_subset_left.trans Finset.subset_union_left),
        Finset.union_sdiff_distrib]
      have hdisj : Disjoint (i.1 \ (i.1 ∩ j.1)) (j.1 \ (i.1 ∩ j.1)) :=
        Finset.disjoint_left.2 fun α hα1 hα2 ↦ (Finset.mem_sdiff.1 hα1).2
          (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hα1).1, (Finset.mem_sdiff.1 hα2).1⟩)
      rw [Finset.prod_union hdisj,
        Finset.prod_congr rfl fun α hα ↦ hU_mem α ω hα,
        Finset.prod_congr rfl fun α hα ↦ hU_notMem α ω (Finset.mem_sdiff.1 hα).2,
        Finset.prod_congr rfl fun α hα ↦ hU_notMem α ω (Finset.mem_sdiff.1 hα).2,
        Finset.prod_pow]
      ring
    simp_rw [hprod_eq]
    rw [integral_finset_prod_of_iIndepFun hU_meas hU_indep (i.1 ∪ j.1)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.union_self]
      exact Finset.prod_congr rfl fun α hα ↦ by
        simp only [σSq]; congr 1; ext ω; exact hU_mem α ω (by simpa using hα)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hnsub : ¬ i.1 ⊆ j.1 := fun hsub ↦
        hij (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [i.2, j.2])))
      obtain ⟨α₀, hα₀i, hα₀j⟩ := Finset.not_subset.1 hnsub
      refine Finset.prod_eq_zero (Finset.mem_union_left j.1 hα₀i) ?_
      rw [funext fun ω ↦ hU_notMem α₀ ω fun hmem ↦ hα₀j (Finset.mem_inter.1 hmem).2]
      exact (centered_truncFn_moments hd hdn (hX_meas α₀) (hX_int α₀)
        (hX_mean α₀) (hX2_int α₀) (hX2 α₀)).1
  have hexp_eq : ∫ ω, z ω ⬝ᵥ (A *ᵥ z ω) ∂P = ∑ i, A i i * ∏ α ∈ i.1, σSq α := by
    have hfun : (fun ω ↦ z ω ⬝ᵥ (A *ᵥ z ω)) =
        fun ω ↦ ∑ i : tensorProductIndex n d, ∑ j : tensorProductIndex n d,
          A i j * (z ω i * z ω j) := funext fun ω ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hz_prod_int i j).const_mul (A i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hz_prod_int i j).const_mul (A i j)]
    have hinner : ∀ j : tensorProductIndex n d,
        ∫ ω, A i j * (z ω i * z ω j) ∂P = if i = j then A i i * ∏ α ∈ i.1, σSq α else 0 :=
      fun j ↦ by rw [integral_const_mul, hz_cov i j]; split_ifs with hij <;> simp [hij]
    simp [hinner]
  rw [hexp_eq, Matrix.trace]
  simp only [Matrix.diag_apply, ← Finset.sum_sub_distrib]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc
    |∑ i : tensorProductIndex n d, (A i i * (∏ α ∈ i.1, σSq α) - A i i)|
        ≤ ∑ i : tensorProductIndex n d, |A i i| * |1 - ∏ α ∈ i.1, σSq α| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [show A i i * (∏ α ∈ i.1, σSq α) - A i i = -(A i i * (1 - ∏ α ∈ i.1, σSq α)) by ring,
          abs_neg, abs_mul])
    _ ≤ ∑ _i : tensorProductIndex n d, 1 * (L + L ^ 2) := Finset.sum_le_sum fun i _ ↦ by
      have hAii : |A i i| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_l2_opNorm A i i).trans hA_norm
      have hσ1 : ∀ α ∈ i.1, σSq α ≤ 1 := fun α _ ↦
        (centered_truncFn_moments hd hdn (hX_meas α) (hX_int α) (hX_mean α)
          (hX2_int α) (hX2 α)).2.2.1
      obtain ⟨hnonneg, hsum_le⟩ :=
        one_sub_prod_le_sum i.1 (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hσ1
      rw [abs_of_nonneg hnonneg]
      refine mul_le_mul hAii (hsum_le.trans ?_) hnonneg zero_le_one
      calc
        ∑ α ∈ i.1, (1 - σSq α) ≤ ∑ _α ∈ i.1, (L + L ^ 2) / (d : ℝ) :=
          Finset.sum_le_sum fun α _ ↦ by
            have hm := centered_truncFn_moments hd hdn (hX_meas α) (hX_int α) (hX_mean α)
              (hX2_int α) (hX2 α)
            have hLα : (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P ≤ L :=
              le_ciSup_fin (g := fun β ↦ (d : ℝ) *
                ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X β ω ^ 2}, X β ω ^ 2 ∂P) α
            have hLα0 : 0 ≤ (d : ℝ) * ∫ ω in {ω | (n : ℝ) < (d : ℝ) * X α ω ^ 2}, X α ω ^ 2 ∂P :=
              mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
            have hsq_le := pow_le_pow_left₀ hLα0 hLα 2
            rw [le_div_iff₀ hd_pos, mul_comm]
            linarith [hm.2.2.2.2.1]
        _ = L + L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, i.2]; field_simp [hd_pos.ne']
    _ = (n.choose d : ℝ) * (L + L ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, card_tensorProductIndex, nsmul_eq_mul, one_mul]

/-! ### Quadratic-form concentration under uniform truncated tensor moments -/

/-- Under the symmetric random tensor model with `1 ≤ d N` and `HasUniformTruncatedTensorMoments`,
`(x_pᵀ A_p x_p - tr A_p) / p → 0` in probability for every deterministic sequence of positive
semidefinite matrices `A_p` with spectral norm at most `1`. -/
theorem quadForm_tendstoInMeasure_of_hasUniformTruncatedTensorMoments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ → ℕ} (hd : ∀ N, 1 ≤ d N)
    {X : ∀ N, Fin (n N) → Ω → ℝ}
    {x : ∀ N, Ω → tensorProductIndex (n N) (d N) → ℝ}
    (hx : ∀ N, IsRandomTensorModelWith P (X N) (x N))
    (hmom : HasUniformTruncatedTensorMoments P d X) :
    open scoped Matrix.Norms.L2Operator in
    ∀ A : ∀ N, Matrix (tensorProductIndex (n N) (d N)) (tensorProductIndex (n N) (d N)) ℝ,
      (∀ N, (A N).PosSemidef) →
      (∀ N, ‖A N‖ ≤ 1) →
      TendstoInMeasure P
        (fun N ω ↦
          ((x N ω ⬝ᵥ (A N *ᵥ x N ω)) - (A N).trace) /
            (Fintype.card (tensorProductIndex (n N) (d N)) : ℝ))
        atTop 0 := by
  open scoped Matrix.Norms.L2Operator in
  intro A hA_psd hA_norm
  have hx' := fun N ↦ (isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)
  have hdn : ∀ N, d N ≤ n N := fun N ↦ (hx' N).1
  obtain ⟨_, _, hev16⟩ := tendsto_sq_div_of_hasUniformTruncatedTensorMoments hd hdn
    (fun N ↦ (hx' N).2.1) (fun N ↦ (hx' N).2.2.2.2.2.1) (fun N ↦ (hx' N).2.2.2.2.2.2.1) hmom
  obtain ⟨hL_lim, hM4_lim⟩ := (hasUniformTruncatedTensorMoments_iff P d X).1 hmom
  let L : ℕ → ℝ := fun N ↦ ⨆ α : Fin (n N),
    (d N : ℝ) * ∫ ω in {ω | (n N : ℝ) < (d N : ℝ) * X N α ω ^ 2}, X N α ω ^ 2 ∂P
  let M4 : ℕ → ℝ := fun N ↦ ⨆ α : Fin (n N),
    ((d N : ℝ) ^ 2 / (n N : ℝ)) *
      ∫ ω in {ω | (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, X N α ω ^ 4 ∂P
  let p : ℕ → ℝ := fun N ↦ ((n N).choose (d N) : ℝ)
  have hp_pos : ∀ N, 0 < p N := fun N ↦ Nat.cast_pos.2 (Nat.choose_pos (hdn N))
  let Y : ∀ N, Fin (n N) → Ω → ℝ := fun N α ω ↦ truncFn (n N) (d N) (X N α ω)
  let Z : ∀ N, Fin (n N) → Ω → ℝ := fun N α ω ↦ Y N α ω - ∫ ω', Y N α ω' ∂P
  let y : ∀ N, Ω → tensorProductIndex (n N) (d N) → ℝ :=
    fun N ω ↦ symmetricTensorVector (d := d N) (fun α ↦ Y N α ω)
  let z : ∀ N, Ω → tensorProductIndex (n N) (d N) → ℝ :=
    fun N ω ↦ symmetricTensorVector (d := d N) (fun α ↦ Z N α ω)
  have h0_tail : TendstoInMeasure P
      (fun N ω ↦ (x N ω ⬝ᵥ (A N *ᵥ x N ω) - y N ω ⬝ᵥ (A N *ᵥ y N ω)) / p N) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hup : Tendsto (fun N ↦ ENNReal.ofReal (L N)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hL_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Filter.Eventually.of_forall fun _ ↦ zero_le)
      (Filter.Eventually.of_forall fun N ↦ ?_)
    let T : Fin (n N) → Set Ω := fun α ↦ {ω | (n N : ℝ) < (d N : ℝ) * X N α ω ^ 2}
    have hsub : {ω | ε ≤ ‖(x N ω ⬝ᵥ (A N *ᵥ x N ω) - y N ω ⬝ᵥ (A N *ᵥ y N ω)) / p N -
        (0 : Ω → ℝ) ω‖} ⊆ ⋃ α : Fin (n N), T α := by
      intro ω hω
      by_contra hnot
      simp only [mem_iUnion, not_exists] at hnot
      have hxy : x N ω = y N ω := by
        ext i
        rw [(hx' N).2.2.2.2.2.2.2 ω i]
        simp only [y, symmetricTensorVector_apply]
        exact Finset.prod_congr rfl fun α _ ↦ by
          have hle : (d N : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ) := not_lt.1 (hnot α)
          simp [Y, truncFn, hle]
      simp only [Pi.zero_apply, sub_zero, hxy, sub_self, zero_div, norm_zero, mem_ofPred] at hω
      linarith
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((hd N).trans (hdn N)))
    have hmeas_union : P (⋃ α : Fin (n N), T α) ≤ ENNReal.ofReal (L N) := by
      refine (measure_iUnion_fintype_le P T).trans ?_
      have hsum_real : ∑ α : Fin (n N), P (T α) =
          ∑ α : Fin (n N), ENNReal.ofReal (P.real (T α)) := Finset.sum_congr rfl fun α _ ↦ by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hsum_real, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        ∑ α : Fin (n N), P.real (T α) ≤ ∑ _α : Fin (n N), L N / (n N : ℝ) :=
          Finset.sum_le_sum fun α _ ↦ by
            rw [le_div_iff₀ hn_pos, mul_comm]
            exact (tailProb_mul_le ((hx' N).2.1 α) ((hx' N).2.2.2.2.2.1 α)).trans
              (le_ciSup_fin (g := fun β ↦ (d N : ℝ) *
                ∫ ω in {ω | (n N : ℝ) < (d N : ℝ) * X N β ω ^ 2}, X N β ω ^ 2 ∂P) α)
        _ = (n N : ℝ) * (L N / (n N : ℝ)) := by simp
        _ = L N := by field_simp [hn_pos.ne']
    exact (measure_mono hsub).trans hmeas_union
  have ha_step : TendstoInMeasure P
      (fun N ω ↦ (y N ω ⬝ᵥ (A N *ᵥ y N ω) - z N ω ⬝ᵥ (A N *ᵥ z N ω)) / p N) atTop 0 := by
    have hstep := fun N ↦ step_a_l1_bound (hd N) (hdn N) (hx N) (A N) (hA_psd N).1 (hA_norm N)
    refine tendstoInMeasure_of_tendsto_abs_integral
      (fun N ↦ by
        have hfun : (fun ω ↦ (y N ω ⬝ᵥ (A N *ᵥ y N ω) - z N ω ⬝ᵥ (A N *ᵥ z N ω)) / p N) =
            fun ω ↦ (-(z N ω ⬝ᵥ (A N *ᵥ z N ω) - y N ω ⬝ᵥ (A N *ᵥ y N ω))) / p N := by
          ext ω; ring
        rw [hfun]; exact (hstep N).1.neg.div_const (p N))
      (squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun N ↦ ?_)
        (by simpa using hL_lim.const_mul 2))
    have heq : (fun ω ↦ |(y N ω ⬝ᵥ (A N *ᵥ y N ω) - z N ω ⬝ᵥ (A N *ᵥ z N ω)) / p N|) =
        fun ω ↦ |z N ω ⬝ᵥ (A N *ᵥ z N ω) - y N ω ⬝ᵥ (A N *ᵥ y N ω)| / p N := by
      ext ω; rw [abs_div, abs_of_pos (hp_pos N), abs_sub_comm]
    rw [heq, integral_div, div_le_iff₀ (hp_pos N)]
    linarith [(hstep N).2]
  have hLL2_lim : Tendsto (fun N ↦ L N + L N ^ 2) atTop (𝓝 0) := by
    simpa using hL_lim.add (hL_lim.pow 2)
  have hb_step : TendstoInMeasure P
      (fun N ω ↦ (z N ω ⬝ᵥ (A N *ᵥ z N ω) - ∫ ω', z N ω' ⬝ᵥ (A N *ᵥ z N ω') ∂P) / p N)
      atTop 0 := by
    refine tendstoInMeasure_of_eventually_variance_div_sq hp_pos
      (b := fun N ↦ 4096 * M4 N) (by simpa using hM4_lim.const_mul 4096) ?_
    filter_upwards [hev16,
      hLL2_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hM4_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 128))] with N h16 hL_lt hM4_lt
    have hsb := step_b_variance_bound (hd N) h16 (hx N) (A N) (hA_norm N) hL_lt.le (by linarith)
    refine ⟨hsb.1, ?_⟩
    rw [div_le_iff₀ (pow_pos (hp_pos N) 2)]
    linarith [hsb.2]
  have hc_step : TendstoInMeasure P
      (fun N (_ : Ω) ↦ ((∫ ω', z N ω' ⬝ᵥ (A N *ᵥ z N ω') ∂P) - (A N).trace) / p N) atTop 0 := by
    refine tendstoInMeasure_const_of_tendsto_zero ?_
    refine squeeze_zero_norm (fun N ↦ ?_) hLL2_lim
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp_pos N), div_le_iff₀ (hp_pos N)]
    linarith [step_c_trace_bound (hd N) (hdn N) (hx N) (A N) (hA_norm N)]
  have hsum := tendstoInMeasure_add_zero
    (tendstoInMeasure_add_zero (tendstoInMeasure_add_zero h0_tail ha_step) hb_step) hc_step
  refine hsum.congr_left fun N ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [card_tensorProductIndex, p]; ring

/-- Under `IsRandomTensorModelWith` for independent standardized variables `X N` and
`HasUniformTruncatedTensorMoments P d X` with `1 ≤ d N`, `ConditionA P x` holds. -/
theorem conditionA_of_hasUniformTruncatedTensorMoments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ → ℕ} (hd : ∀ N, 1 ≤ d N)
    {X : ∀ N, Fin (n N) → Ω → ℝ}
    {x : ∀ N, Ω → tensorProductIndex (n N) (d N) → ℝ}
    (hx : ∀ N, IsRandomTensorModelWith P (X N) (x N))
    (hmom : HasUniformTruncatedTensorMoments P d X) :
    ConditionA P x :=
  quadForm_tendstoInMeasure_of_hasUniformTruncatedTensorMoments hd hx hmom

/-- Sufficiency direction of the Marchenko–Pastur law for the symmetric random tensor model: if
`1 ≤ d N ≤ n N` satisfy `\binom{n(N)}{d(N)} / N → ρ > 0`, `x_p` follows the random tensor model
generated by `X` satisfying `HasUniformTruncatedTensorMoments P d X`, and the sample columns `S N`
are i.i.d. copies of `x N`, then almost surely the empirical spectral distribution of the sample
covariance matrix converges weakly to the Marchenko–Pastur law `\mu_\rho`. -/
theorem theorem_2_3_sufficient
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ → ℕ} (hd : ∀ N, 1 ≤ d N)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ ((n N).choose (d N) : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {X : ∀ N, Fin (n N) → Ω → ℝ}
    {x : ∀ N, Ω → tensorProductIndex (n N) (d N) → ℝ}
    (hx : ∀ N, IsRandomTensorModelWith P (X N) (x N))
    {S : ∀ N, Ω → Matrix (tensorProductIndex (n N) (d N)) (Fin N) ℝ}
    (hS_iid : ∀ N, IsIIDSampleMatrix P N (x N) (S N))
    (hmom : HasUniformTruncatedTensorMoments P d X) :
    let : ∀ N, Nonempty (tensorProductIndex (n N) (d N)) :=
      fun N ↦ nonempty_tensorProductIndex ((isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)).1
    HasEmpiricalMPConvergence P S ρ hρ.le := by
  let : ∀ N, Nonempty (tensorProductIndex (n N) (d N)) :=
    fun N ↦ nonempty_tensorProductIndex ((isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)).1
  have hlim' :
      Tendsto (fun N ↦ (Fintype.card (tensorProductIndex (n N) (d N)) : ℝ) / (N : ℝ))
        atTop (𝓝 ρ) := by
    simpa [card_tensorProductIndex] using hlim
  have hx_meas : ∀ N, Measurable (x N) := fun N ↦ by
    obtain ⟨_, hX_meas, _, _, _, _, _, hx_eq⟩ :=
      (isRandomTensorModelWith_iff P (X N) (x N)).1 (hx N)
    have hfun : x N = fun ω ↦ symmetricTensorVector (d := d N) (fun α ↦ X N α ω) := by
      ext ω i; exact hx_eq ω i
    rw [hfun]
    exact measurable_symmetricTensorVector hX_meas
  exact theorem_2_1_part1 hρ hlim' hx_meas
    (conditionA_of_hasUniformTruncatedTensorMoments hd hx hmom) hS_iid

/-- Non-vacuity witness: for any `1 ≤ d` and `n N = (N + 16) * d ^ 2`, independent Rademacher
coordinates on `(Fin (n N) → Bool)` satisfy both `IsRandomTensorModelWith` and
`HasUniformTruncatedTensorMoments`. -/
theorem rademacher_hasUniformTruncatedTensorMoments_nonvacuous {d : ℕ} (hd : 1 ≤ d) :
    let n : ℕ → ℕ := fun N ↦ (N + 16) * d ^ 2
    ∃ (P : ∀ N, Measure (Fin (n N) → Bool)) (_ : ∀ N, IsProbabilityMeasure (P N))
      (X : ∀ N, Fin (n N) → (Fin (n N) → Bool) → ℝ)
      (x : ∀ N, (Fin (n N) → Bool) → tensorProductIndex (n N) d → ℝ),
      (∀ N, IsRandomTensorModelWith (P N) (X N) (x N)) ∧
      Tendsto (fun N ↦ ⨆ α : Fin (n N),
        (d : ℝ) * ∫ ω in {ω | (n N : ℝ) < (d : ℝ) * X N α ω ^ 2}, X N α ω ^ 2 ∂(P N))
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ⨆ α : Fin (n N),
        ((d : ℝ) ^ 2 / (n N : ℝ)) *
          ∫ ω in {ω | (d : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, X N α ω ^ 4 ∂(P N))
        atTop (𝓝 0) := by
  intro n
  let μ₁ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let μ₂ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  let μ₀ : Measure Bool := μ₁ + μ₂
  have : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, μ₁, μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let P : ∀ N, Measure (Fin (n N) → Bool) := fun N ↦ Measure.pi fun _ ↦ μ₀
  let X : ∀ N, Fin (n N) → (Fin (n N) → Bool) → ℝ := fun N α ω ↦ if ω α then 1 else -1
  let x : ∀ N, (Fin (n N) → Bool) → tensorProductIndex (n N) d → ℝ :=
    fun N ω ↦ symmetricTensorVector (d := d) (fun α ↦ X N α ω)
  have hdn : ∀ N, d ≤ n N := fun N ↦
    (show d ≤ d ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ N + 16))
  have hmod : ∀ N, IsRandomTensorModelWith (P N) (X N) (x N) := fun N ↦ by
    have hX_meas : ∀ α, Measurable (X N α) := fun _ ↦ measurable_of_finite _
    have hX_indep : iIndepFun (X N) (P N) :=
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
        (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) (fun _ ↦ measurable_of_finite _)
    have hX_mean : ∀ α, ∫ ω, X N α ω ∂(P N) = 0 := fun α ↦ by
      have hmap : Measure.map (fun ω : Fin (n N) → Bool ↦ ω α) (P N) = μ₀ :=
        (measurePreserving_eval (fun _ : Fin (n N) ↦ μ₀) α).map_eq
      rw [show (∫ ω, X N α ω ∂(P N)) = ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂μ₀ from by
        rw [← hmap, integral_map (measurable_pi_apply α).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]]
      simp only [μ₀]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
      simp [μ₁, μ₂]
    have hX_sq : ∀ α, ∫ ω, X N α ω ^ 2 ∂(P N) = 1 := fun α ↦ by
      have hsq1 : (fun ω ↦ X N α ω ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext ω; by_cases h : ω α <;> simp [X, h]
      simp [hsq1]
    exact IsRandomTensorModelWith.of_fourthMoment (hdn N) hX_meas hX_indep hX_mean hX_sq
      (fun _ ↦ Integrable.of_finite) (fun _ _ ↦ rfl)
  refine ⟨P, fun _ ↦ inferInstance, X, x, hmod, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    symm
    refine le_antisymm (ciSup_fin_le le_rfl fun α ↦ ?_)
      (ciSup_fin_nonneg fun α ↦ mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))
    have hempty : {ω : Fin (n N) → Bool | (n N : ℝ) < (d : ℝ) * X N α ω ^ 2} = ∅ := by
      ext ω
      have hx2 : X N α ω ^ 2 = 1 := by by_cases h : ω α <;> simp [X, h]
      simp only [hx2, mul_one, mem_ofPred, mem_empty_iff_false, iff_false, not_lt]
      exact_mod_cast hdn N
    simp [hempty]
  · refine squeeze_zero
      (fun N ↦ ciSup_fin_nonneg fun α ↦ mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ by positivity))
      (fun N ↦ ?_)
      (show Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 16)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine ciSup_fin_le (by positivity) fun α ↦ ?_
    have hx4 : ∀ ω, X N α ω ^ 4 = 1 := fun ω ↦ by by_cases h : ω α <;> norm_num [X, h]
    have hint_le : ∫ ω in {ω | (d : ℝ) * X N α ω ^ 2 ≤ (n N : ℝ)}, X N α ω ^ 4 ∂(P N) ≤ 1 := by
      simp_rw [hx4]; rw [setIntegral_const, smul_eq_mul, mul_one]; exact measureReal_le_one
    have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
      exact_mod_cast pow_pos (lt_of_lt_of_le Nat.zero_lt_one hd) 2
    have hdiv_eq : (d : ℝ) ^ 2 / (n N : ℝ) = 1 / ((N : ℝ) + 16) := by
      dsimp only [n]; push_cast; field_simp [hd_pos.ne']
    rw [hdiv_eq]
    exact mul_le_of_le_one_right (by positivity) hint_le

end Papers.arxiv_2111_04296
