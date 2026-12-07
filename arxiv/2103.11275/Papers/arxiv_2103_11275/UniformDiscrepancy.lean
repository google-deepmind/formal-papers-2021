module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import Papers.arxiv_2103_11275.Defs

import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2103_11275.VariationalOptimum

/-!
# Uniform Empirical Discrepancy and Dudley Chaining Bounds for Relative Predictive Coding

Bounded-critic admissibility, deterministic oscillation and parameter-Lipschitz bounds, joint
sample measurability, sub-Gaussian increment structure, and Dudley metric-entropy expectation
bounds for the Relative Predictive Coding empirical process (`arXiv:2103.11275v3`).

## Main declarations

- `Papers.arxiv_2103_11275.rpcPopulationScore_le_jRPC_of_bounded`: admissibility, upper
  boundedness of the population objective set, and `rpcPopulationScore ≤ jRPC` for bounded
  measurable critics.
- `Papers.arxiv_2103_11275.rpcBoundedDiffConst`,
  `Papers.arxiv_2103_11275.abs_rpcEmpiricalScore_sub_rpcPopulationScore_le`,
  `Papers.arxiv_2103_11275.rpcUniformDiscrepancy_bounds`,
  `Papers.arxiv_2103_11275.abs_rpcEmpiricalScore_sub_of_posSamples_eq_off`,
  `Papers.arxiv_2103_11275.abs_rpcEmpiricalScore_sub_of_negSamples_eq_off`:
  deterministic oscillation and coordinatewise bounded-difference bounds for bounded critic
  families.
- `Papers.arxiv_2103_11275.rpcIncrementConst`,
  `Papers.arxiv_2103_11275.abs_rpcEmpiricalScore_sub_le_lip`,
  `Papers.arxiv_2103_11275.abs_rpcPopulationScore_sub_le_lip`,
  `Papers.arxiv_2103_11275.continuousOn_rpcEmpiricalScore`,
  `Papers.arxiv_2103_11275.continuousOn_rpcPopulationScore`:
  parameter-Lipschitz continuity of empirical and population RPC scores.
- `Papers.arxiv_2103_11275.measurable_rpcUniformDiscrepancy`: joint sample measurability of
  `rpcUniformDiscrepancy` on compact nonempty parameter domains.
- `Papers.arxiv_2103_11275.isSubgaussianIncrementProcess_rpcDiscrepancy`,
  `Papers.arxiv_2103_11275.rpcExpectationConst`,
  `Papers.arxiv_2103_11275.integral_rpcUniformDiscrepancy_le`: sub-Gaussian increment property
  of the centered empirical RPC process and Dudley metric-entropy expectation bound of order
  `O((√d + 1) / √(min n m))`.

## Source correspondence

- `sections/2_method.tex` (``, ``) and
  `sections/proofs/proof_prop1.tex` (``, ``,
  ``, ``, ``,
  ``) in `arXiv:2103.11275v3`.

## Formalization Notes

None in uniform estimation discrepancy bounds; see `ConsistencyBounds.lean` and
`README.md#formalization-notes` for
the population approximation-bias decomposition on fixed compact parameter sets.
-/

public section

namespace Papers.arxiv_2103_11275

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Bounded-Critic Admissibility and Deterministic Discrepancy Bounds -/

section DeterministicBounds

private noncomputable def posScoreTerm (β u : ℝ) : ℝ := u - (β / 2) * u ^ 2

private noncomputable def negScoreTerm (α γ u : ℝ) : ℝ := α * u + (γ / 2) * u ^ 2

private lemma abs_le_criticSupBound {cL cU u : ℝ} (hL : cL ≤ u) (hU : u ≤ cU) :
    |u| ≤ criticSupBound cL cU := by
  rw [criticSupBound_def]
  rcases le_or_gt 0 u with hu | hu
  · exact (abs_of_nonneg hu).trans_le ((hU.trans (le_abs_self cU)).trans (le_max_left _ _))
  · exact (abs_of_neg hu).trans_le
      (((neg_le_neg hL).trans (neg_le_abs cL)).trans (le_max_right _ _))

private lemma criticRange_pos {cL cU : ℝ} (hc : cL < cU) : 0 < criticRange cL cU := by
  rw [criticRange_def]; linarith

private lemma criticSupBound_nonneg (cL cU : ℝ) : 0 ≤ criticSupBound cL cU := by
  rw [criticSupBound_def]; exact le_max_of_le_left (abs_nonneg cU)

/-- Any bounded measurable critic belongs to `admissibleCritics P_XY` on a probability space, the
population score image over `admissibleCritics P_XY` is bounded above for `β > 0` and `γ > 0`, and
`rpcPopulationScore α β γ P_XY f ≤ jRPC α β γ P_XY`. -/
theorem rpcPopulationScore_le_jRPC_of_bounded {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {α β γ cL cU : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {f : 𝒳 × 𝒴 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, cL ≤ f z ∧ f z ≤ cU) :
    f ∈ admissibleCritics P_XY ∧
      BddAbove (rpcPopulationScore α β γ P_XY '' admissibleCritics P_XY) ∧
      rpcPopulationScore α β γ P_XY f ≤ jRPC α β γ P_XY ∧
      |rpcPopulationScore α β γ P_XY f - jRPC α β γ P_XY| =
        jRPC α β γ P_XY - rpcPopulationScore α β γ P_XY f := by
  have hf_adm : f ∈ admissibleCritics P_XY :=
    mem_admissibleCritics_of_bounded hf_meas fun z ↦
      abs_le_criticSupBound (hf_bdd z).1 (hf_bdd z).2
  have hbdd := bddAbove_rpcPopulationScore_image α hβ hγ P_XY
  have hle : rpcPopulationScore α β γ P_XY f ≤ jRPC α β γ P_XY := by
    rw [jRPC_def]; exact le_csSup hbdd ⟨f, hf_adm, rfl⟩
  exact ⟨hf_adm, hbdd, hle, by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring⟩

/-- Explicit global oscillation and bounded-differences constant
`(1 + α) M + ((β + γ) / 2) U²` for bounded RPC critics with range `M = cU - cL` and magnitude
bound `U = max |cU| |cL|`. -/
noncomputable def rpcBoundedDiffConst (α β γ cL cU : ℝ) : ℝ :=
  (1 + α) * criticRange cL cU + ((β + γ) / 2) * criticSupBound cL cU ^ 2

lemma rpcBoundedDiffConst_def (α β γ cL cU : ℝ) :
    rpcBoundedDiffConst α β γ cL cU =
      (1 + α) * criticRange cL cU + ((β + γ) / 2) * criticSupBound cL cU ^ 2 := by rfl

/-- Strict positivity of `rpcBoundedDiffConst` when `α > 0`, `β > 0`, `γ > 0`, and `cL < cU`. -/
theorem rpcBoundedDiffConst_pos {α β γ cL cU : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU) :
    0 < rpcBoundedDiffConst α β γ cL cU := by
  rw [rpcBoundedDiffConst_def]; have := criticRange_pos hc; positivity

private lemma rpcEmpiricalScore_eq_pos_sub_neg {𝒳 𝒴 : Type*} (α β γ : ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) (f : 𝒳 × 𝒴 → ℝ) :
    rpcEmpiricalScore α β γ posSamples negSamples f =
      (n : ℝ)⁻¹ * (∑ i : Fin n, posScoreTerm β (f (posSamples i))) -
        (m : ℝ)⁻¹ * (∑ j : Fin m, negScoreTerm α γ (f (negSamples j))) := by
  rw [rpcEmpiricalScore_def]
  simp only [posScoreTerm, negScoreTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_sub, mul_add]
  ring

private lemma rpcPopulationScore_eq_pos_sub_neg {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {cL cU : ℝ} {f : 𝒳 × 𝒴 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, cL ≤ f z ∧ f z ≤ cU) :
    rpcPopulationScore α β γ P_XY f =
      (∫ z, posScoreTerm β (f z) ∂P_XY) - (∫ z, negScoreTerm α γ (f z) ∂marginalProd P_XY) := by
  obtain ⟨hf1, hf2⟩ := mem_admissibleCritics_iff.mp
    (mem_admissibleCritics_of_bounded (P_XY := P_XY) hf_meas fun z ↦
      abs_le_criticSupBound (hf_bdd z).1 (hf_bdd z).2)
  rw [rpcPopulationScore_def]
  have hp : ∫ z, posScoreTerm β (f z) ∂P_XY =
      (∫ z, f z ∂P_XY) - (β / 2) * (∫ z, f z ^ 2 ∂P_XY) := by
    simp only [posScoreTerm]
    rw [integral_sub (hf1.integrable one_le_two) (hf1.integrable_sq.const_mul _),
      integral_const_mul]
  have hn : ∫ z, negScoreTerm α γ (f z) ∂marginalProd P_XY =
      α * (∫ z, f z ∂marginalProd P_XY) + (γ / 2) * (∫ z, f z ^ 2 ∂marginalProd P_XY) := by
    simp only [negScoreTerm]
    rw [integral_add ((hf2.integrable one_le_two).const_mul _) (hf2.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul]
  linarith

private lemma posScoreTerm_mem_Icc {β cL cU u : ℝ} (hβ : 0 ≤ β) (hu : cL ≤ u ∧ u ≤ cU) :
    posScoreTerm β u ∈ Set.Icc (cL - (β / 2) * criticSupBound cL cU ^ 2) cU := by
  have hsq : u ^ 2 ≤ criticSupBound cL cU ^ 2 :=
    (sq_abs u).symm.trans_le (pow_le_pow_left₀ (abs_nonneg u) (abs_le_criticSupBound hu.1 hu.2) 2)
  simp only [posScoreTerm, Set.mem_Icc]
  exact ⟨by linarith [hu.1, mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ β / 2)],
    by linarith [hu.2, show 0 ≤ (β / 2) * u ^ 2 by positivity]⟩

private lemma negScoreTerm_mem_Icc {α γ cL cU u : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hu : cL ≤ u ∧ u ≤ cU) :
    negScoreTerm α γ u ∈ Set.Icc (α * cL) (α * cU + (γ / 2) * criticSupBound cL cU ^ 2) := by
  have hsq : u ^ 2 ≤ criticSupBound cL cU ^ 2 :=
    (sq_abs u).symm.trans_le (pow_le_pow_left₀ (abs_nonneg u) (abs_le_criticSupBound hu.1 hu.2) 2)
  simp only [negScoreTerm, Set.mem_Icc]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hu.1 hα, show 0 ≤ (γ / 2) * u ^ 2 by positivity],
    by linarith [mul_le_mul_of_nonneg_left hu.2 hα,
      mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ γ / 2)]⟩

private lemma abs_posScoreTerm_sub_le {β cL cU u v : ℝ} (hβ : 0 ≤ β)
    (hu : cL ≤ u ∧ u ≤ cU) (hv : cL ≤ v ∧ v ≤ cU) :
    |posScoreTerm β u - posScoreTerm β v| ≤
      criticRange cL cU + (β / 2) * criticSupBound cL cU ^ 2 := by
  have hu' := posScoreTerm_mem_Icc hβ hu; have hv' := posScoreTerm_mem_Icc hβ hv
  rw [criticRange_def, abs_le]; exact ⟨by linarith [hu'.1, hv'.2], by linarith [hu'.2, hv'.1]⟩

private lemma abs_negScoreTerm_sub_le {α γ cL cU u v : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hu : cL ≤ u ∧ u ≤ cU) (hv : cL ≤ v ∧ v ≤ cU) :
    |negScoreTerm α γ u - negScoreTerm α γ v| ≤
      α * criticRange cL cU + (γ / 2) * criticSupBound cL cU ^ 2 := by
  have hu' := negScoreTerm_mem_Icc hα hγ hu; have hv' := negScoreTerm_mem_Icc hα hγ hv
  rw [criticRange_def, abs_le]; exact ⟨by linarith [hu'.1, hv'.2], by linarith [hu'.2, hv'.1]⟩

/-- Coordinatewise bounded-difference bound on `rpcEmpiricalScore` when two positive sample tuples
agree away from index `i₀`. -/
theorem abs_rpcEmpiricalScore_sub_of_posSamples_eq_off {𝒳 𝒴 : Type*}
    {α β γ cL cU : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n)
    {pos₁ pos₂ : Fin n → 𝒳 × 𝒴} (neg : Fin m → 𝒳 × 𝒴) {i₀ : Fin n}
    (heq : ∀ i, i ≠ i₀ → pos₁ i = pos₂ i) {f : 𝒳 × 𝒴 → ℝ} (hf_bdd : ∀ z, cL ≤ f z ∧ f z ≤ cU) :
    |rpcEmpiricalScore α β γ pos₁ neg f - rpcEmpiricalScore α β γ pos₂ neg f| ≤
      (criticRange cL cU + (β / 2) * criticSupBound cL cU ^ 2) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [rpcEmpiricalScore_eq_pos_sub_neg, rpcEmpiricalScore_eq_pos_sub_neg,
    sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hnR), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_posScoreTerm_sub_le hβ (hf_bdd (pos₁ i₀)) (hf_bdd (pos₂ i₀))) (inv_nonneg.mpr hnR.le)
  · intro i _ hi; rw [heq i hi, sub_self]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Coordinatewise bounded-difference bound on `rpcEmpiricalScore` when two negative sample tuples
agree away from index `j₀`. -/
theorem abs_rpcEmpiricalScore_sub_of_negSamples_eq_off {𝒳 𝒴 : Type*}
    {α β γ cL cU : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) {n m : ℕ} (hm : 0 < m)
    (pos : Fin n → 𝒳 × 𝒴) {neg₁ neg₂ : Fin m → 𝒳 × 𝒴} {j₀ : Fin m}
    (heq : ∀ j, j ≠ j₀ → neg₁ j = neg₂ j) {f : 𝒳 × 𝒴 → ℝ} (hf_bdd : ∀ z, cL ≤ f z ∧ f z ≤ cU) :
    |rpcEmpiricalScore α β γ pos neg₁ f - rpcEmpiricalScore α β γ pos neg₂ f| ≤
      (α * criticRange cL cU + (γ / 2) * criticSupBound cL cU ^ 2) / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [rpcEmpiricalScore_eq_pos_sub_neg, rpcEmpiricalScore_eq_pos_sub_neg,
    sub_sub_sub_cancel_left, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hmR), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_negScoreTerm_sub_le hα hγ (hf_bdd (neg₂ j₀)) (hf_bdd (neg₁ j₀)))
      (inv_nonneg.mpr hmR.le)
  · intro j _ hj; rw [heq j hj, sub_self]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

private lemma abs_empirical_sub_integral_le_of_mem_Icc {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] {k : ℕ} (hk : 0 < k) (xs : Fin k → Ω₀)
    {g : Ω₀ → ℝ} (hg_meas : Measurable g) {a b : ℝ} (hg_mem : ∀ z, g z ∈ Set.Icc a b) :
    |(k : ℝ)⁻¹ * (∑ i : Fin k, g (xs i)) - ∫ z, g z ∂ν| ≤ b - a := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hemp : (k : ℝ)⁻¹ * (∑ i : Fin k, g (xs i)) ∈ Set.Icc a b :=
    ⟨(le_inv_mul_iff₀ hkR).mpr (by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hg_mem (xs i)).1),
     (inv_mul_le_iff₀ hkR).mpr (by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hg_mem (xs i)).2)⟩
  have hint : Integrable g ν :=
    Integrable.of_mem_Icc a b hg_meas.aemeasurable (ae_of_all _ hg_mem)
  have hpop : (∫ z, g z ∂ν) ∈ Set.Icc a b :=
    ⟨by simpa using integral_mono (integrable_const a) hint fun z ↦ (hg_mem z).1,
     by simpa using integral_mono hint (integrable_const b) fun z ↦ (hg_mem z).2⟩
  exact abs_le.mpr ⟨by linarith [hemp.1, hpop.2], by linarith [hemp.2, hpop.1]⟩

/-- Pointwise deterministic upper bound `rpcBoundedDiffConst α β γ cL cU` on the empirical-minus-
population score discrepancy of any member `F θ` (`θ ∈ Θ`) of a bounded critic family. -/
theorem abs_rpcEmpiricalScore_sub_rpcPopulationScore_le {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {α β γ cL cU : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ} (hBound : IsBoundedCriticFamily Θ F cL cU)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) {θ : Θ_type} (hθ : θ ∈ Θ) :
    |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
        rpcPopulationScore α β γ P_XY (F θ)| ≤
      rpcBoundedDiffConst α β γ cL cU := by
  obtain ⟨hf_meas, hf_bdd⟩ := (isBoundedCriticFamily_iff.mp hBound) θ hθ
  rw [rpcEmpiricalScore_eq_pos_sub_neg,
    rpcPopulationScore_eq_pos_sub_neg α β γ P_XY hf_meas hf_bdd]
  have hd1 := abs_empirical_sub_integral_le_of_mem_Icc P_XY hn posSamples
    (by simp only [posScoreTerm]; fun_prop) (fun z ↦ posScoreTerm_mem_Icc hβ (hf_bdd z))
  have hd2 := abs_empirical_sub_integral_le_of_mem_Icc (marginalProd P_XY) hm negSamples
    (by simp only [negScoreTerm]; fun_prop) (fun z ↦ negScoreTerm_mem_Icc hα hγ (hf_bdd z))
  have hrew : ((n : ℝ)⁻¹ * (∑ i, posScoreTerm β (F θ (posSamples i))) -
        (m : ℝ)⁻¹ * (∑ j, negScoreTerm α γ (F θ (negSamples j)))) -
      ((∫ z, posScoreTerm β (F θ z) ∂P_XY) -
        (∫ z, negScoreTerm α γ (F θ z) ∂marginalProd P_XY)) =
      ((n : ℝ)⁻¹ * (∑ i, posScoreTerm β (F θ (posSamples i))) -
        (∫ z, posScoreTerm β (F θ z) ∂P_XY)) -
      ((m : ℝ)⁻¹ * (∑ j, negScoreTerm α γ (F θ (negSamples j))) -
        (∫ z, negScoreTerm α γ (F θ z) ∂marginalProd P_XY)) := by ring
  rw [hrew, rpcBoundedDiffConst_def, criticRange_def]
  have htri := abs_sub
    ((n : ℝ)⁻¹ * (∑ i, posScoreTerm β (F θ (posSamples i))) - (∫ z, posScoreTerm β (F θ z) ∂P_XY))
    ((m : ℝ)⁻¹ * (∑ j, negScoreTerm α γ (F θ (negSamples j))) -
      (∫ z, negScoreTerm α γ (F θ z) ∂marginalProd P_XY))
  linarith

/-- Nonnegativity and deterministic boundedness of `rpcUniformDiscrepancy` on a nonempty parameter
set `Θ` satisfying `IsBoundedCriticFamily Θ F cL cU`. -/
theorem rpcUniformDiscrepancy_bounds {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {α β γ cL cU : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} (hΘ_ne : Θ.Nonempty)
    {F : Θ_type → 𝒳 × 𝒴 → ℝ} (hBound : IsBoundedCriticFamily Θ F cL cU)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) :
    0 ≤ rpcUniformDiscrepancy α β γ P_XY Θ F posSamples negSamples ∧
      rpcUniformDiscrepancy α β γ P_XY Θ F posSamples negSamples ≤
        rpcBoundedDiffConst α β γ cL cU := by
  rw [rpcUniformDiscrepancy_def]
  have hpt : ∀ θ ∈ Θ, |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
      rpcPopulationScore α β γ P_XY (F θ)| ≤ rpcBoundedDiffConst α β γ cL cU :=
    fun _ hθ ↦ abs_rpcEmpiricalScore_sub_rpcPopulationScore_le
      hα hβ hγ P_XY hBound hn hm posSamples negSamples hθ
  have hbdd : BddAbove ((fun θ ↦ |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
      rpcPopulationScore α β γ P_XY (F θ)|) '' Θ) :=
    ⟨rpcBoundedDiffConst α β γ cL cU, by rintro _ ⟨θ, hθ, rfl⟩; exact hpt θ hθ⟩
  have himg := hΘ_ne.image fun θ ↦
    |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
      rpcPopulationScore α β γ P_XY (F θ)|
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  exact ⟨(abs_nonneg _).trans (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩),
    csSup_le himg fun _ ⟨θ, hθ, h_eq⟩ ↦ h_eq ▸ hpt θ hθ⟩

end DeterministicBounds

/-! ### Parameter-Lipschitz Continuity and Joint Sample Measurability -/

section LipschitzAndMeasurability

private lemma abs_posScoreTerm_sub_le_lip {β cL cU u v : ℝ} (hβ : 0 ≤ β)
    (hu : cL ≤ u ∧ u ≤ cU) (hv : cL ≤ v ∧ v ≤ cU) :
    |posScoreTerm β u - posScoreTerm β v| ≤ (1 + β * criticSupBound cL cU) * |u - v| := by
  have hfac : posScoreTerm β u - posScoreTerm β v = (1 - (β / 2) * (u + v)) * (u - v) := by
    simp only [posScoreTerm]; ring
  rw [hfac, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hu' : |u| ≤ criticSupBound cL cU := abs_le_criticSupBound hu.1 hu.2
  have hv' : |v| ≤ criticSupBound cL cU := abs_le_criticSupBound hv.1 hv.2
  have hsum : |u + v| ≤ 2 * criticSupBound cL cU := (abs_add_le u v).trans (by linarith)
  have hmul : |(β / 2) * (u + v)| ≤ β * criticSupBound cL cU := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith
  linarith [abs_sub (1 : ℝ) ((β / 2) * (u + v)), show |(1 : ℝ)| = 1 by norm_num]

private lemma abs_negScoreTerm_sub_le_lip {α γ cL cU u v : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hu : cL ≤ u ∧ u ≤ cU) (hv : cL ≤ v ∧ v ≤ cU) :
    |negScoreTerm α γ u - negScoreTerm α γ v| ≤ (α + γ * criticSupBound cL cU) * |u - v| := by
  have hfac : negScoreTerm α γ u - negScoreTerm α γ v = (α + (γ / 2) * (u + v)) * (u - v) := by
    simp only [negScoreTerm]; ring
  rw [hfac, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hu' : |u| ≤ criticSupBound cL cU := abs_le_criticSupBound hu.1 hu.2
  have hv' : |v| ≤ criticSupBound cL cU := abs_le_criticSupBound hv.1 hv.2
  have hsum : |u + v| ≤ 2 * criticSupBound cL cU := (abs_add_le u v).trans (by linarith)
  have hmul : |(γ / 2) * (u + v)| ≤ γ * criticSupBound cL cU := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith
  linarith [abs_add_le α ((γ / 2) * (u + v)), abs_of_nonneg hα]

/-- Sub-Gaussian increment Lipschitz constant `ρ (1 + α + (β + γ) U)` of the empirical and
population RPC scores on `(Θ, dist)`. -/
noncomputable def rpcIncrementConst (α β γ cL cU ρ : ℝ) : ℝ :=
  ρ * (1 + α + (β + γ) * criticSupBound cL cU)

lemma rpcIncrementConst_def (α β γ cL cU ρ : ℝ) :
    rpcIncrementConst α β γ cL cU ρ = ρ * (1 + α + (β + γ) * criticSupBound cL cU) := by rfl

/-- Strict positivity of `rpcIncrementConst` when `α > 0`, `β > 0`, `γ > 0`, and `ρ > 0`. -/
theorem rpcIncrementConst_pos {α β γ cL cU ρ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) :
    0 < rpcIncrementConst α β γ cL cU ρ := by
  rw [rpcIncrementConst_def]; have := criticSupBound_nonneg cL cU; positivity

private lemma abs_avg_sub_le_of_pointwise {Ω₀ : Type*} {k : ℕ} (xs : Fin k → Ω₀)
    {g₁ g₂ : Ω₀ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ i, |g₁ (xs i) - g₂ (xs i)| ≤ C) :
    |(k : ℝ)⁻¹ * ∑ i : Fin k, (g₁ (xs i) - g₂ (xs i))| ≤ C := by
  rcases eq_zero_or_pos k with rfl | hk
  · simpa using hC
  · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [abs_mul, abs_of_pos (inv_pos.mpr hkR), inv_mul_le_iff₀ hkR]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by simp))

/-- Parameter-Lipschitz bound on `rpcEmpiricalScore` over a bounded smooth critic family. -/
theorem abs_rpcEmpiricalScore_sub_le_lip {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴)
    {θ₁ θ₂ : Θ_type} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    |rpcEmpiricalScore α β γ posSamples negSamples (F θ₁) -
        rpcEmpiricalScore α β γ posSamples negSamples (F θ₂)| ≤
      rpcIncrementConst α β γ cL cU ρ * dist θ₁ θ₂ := by
  have hb₁ := ((isBoundedCriticFamily_iff.mp hBound) θ₁ hθ₁).2
  have hb₂ := ((isBoundedCriticFamily_iff.mp hBound) θ₂ hθ₂).2
  have hs := isSmoothCriticFamily_iff.mp hSmooth
  have hU : 0 ≤ criticSupBound cL cU := criticSupBound_nonneg cL cU
  rw [rpcEmpiricalScore_eq_pos_sub_neg, rpcEmpiricalScore_eq_pos_sub_neg]
  have hrew : ((n : ℝ)⁻¹ * (∑ i, posScoreTerm β (F θ₁ (posSamples i))) -
        (m : ℝ)⁻¹ * (∑ j, negScoreTerm α γ (F θ₁ (negSamples j)))) -
      ((n : ℝ)⁻¹ * (∑ i, posScoreTerm β (F θ₂ (posSamples i))) -
        (m : ℝ)⁻¹ * (∑ j, negScoreTerm α γ (F θ₂ (negSamples j)))) =
      (n : ℝ)⁻¹ * (∑ i, (posScoreTerm β (F θ₁ (posSamples i)) -
        posScoreTerm β (F θ₂ (posSamples i)))) -
      (m : ℝ)⁻¹ * (∑ j, (negScoreTerm α γ (F θ₁ (negSamples j)) -
        negScoreTerm α γ (F θ₂ (negSamples j)))) := by
    simp only [Finset.sum_sub_distrib, mul_sub]; ring
  rw [hrew, rpcIncrementConst_def]
  have hp := abs_avg_sub_le_of_pointwise posSamples
    (g₁ := fun z ↦ posScoreTerm β (F θ₁ z)) (g₂ := fun z ↦ posScoreTerm β (F θ₂ z))
    (C := ρ * (1 + β * criticSupBound cL cU) * dist θ₁ θ₂)
    (mul_nonneg (by positivity) dist_nonneg)
    fun i ↦ (abs_posScoreTerm_sub_le_lip hβ (hb₁ (posSamples i)) (hb₂ (posSamples i))).trans (by
      have hsi := mul_le_mul_of_nonneg_left (hs (posSamples i) θ₁ hθ₁ θ₂ hθ₂)
        (by positivity : 0 ≤ 1 + β * criticSupBound cL cU)
      linarith [show (1 + β * criticSupBound cL cU) * (ρ * dist θ₁ θ₂) =
        ρ * (1 + β * criticSupBound cL cU) * dist θ₁ θ₂ by ring])
  have hq := abs_avg_sub_le_of_pointwise negSamples
    (g₁ := fun z ↦ negScoreTerm α γ (F θ₁ z)) (g₂ := fun z ↦ negScoreTerm α γ (F θ₂ z))
    (C := ρ * (α + γ * criticSupBound cL cU) * dist θ₁ θ₂)
    (mul_nonneg (by positivity) dist_nonneg)
    fun j ↦ (abs_negScoreTerm_sub_le_lip hα hγ
      (hb₁ (negSamples j)) (hb₂ (negSamples j))).trans (by
      have hsj := mul_le_mul_of_nonneg_left (hs (negSamples j) θ₁ hθ₁ θ₂ hθ₂)
        (by positivity : 0 ≤ α + γ * criticSupBound cL cU)
      linarith [show (α + γ * criticSupBound cL cU) * (ρ * dist θ₁ θ₂) =
        ρ * (α + γ * criticSupBound cL cU) * dist θ₁ θ₂ by ring])
  have htri := abs_sub
    ((n : ℝ)⁻¹ * ∑ i, (posScoreTerm β (F θ₁ (posSamples i)) -
      posScoreTerm β (F θ₂ (posSamples i))))
    ((m : ℝ)⁻¹ * ∑ j, (negScoreTerm α γ (F θ₁ (negSamples j)) -
      negScoreTerm α γ (F θ₂ (negSamples j))))
  linarith [show ρ * (1 + β * criticSupBound cL cU) * dist θ₁ θ₂ +
      ρ * (α + γ * criticSupBound cL cU) * dist θ₁ θ₂ =
      ρ * (1 + α + (β + γ) * criticSupBound cL cU) * dist θ₁ θ₂ by ring]

/-- Parameter-Lipschitz bound on `rpcPopulationScore` over a bounded smooth critic family. -/
theorem abs_rpcPopulationScore_sub_le_lip {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {θ₁ θ₂ : Θ_type} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    |rpcPopulationScore α β γ P_XY (F θ₁) - rpcPopulationScore α β γ P_XY (F θ₂)| ≤
      rpcIncrementConst α β γ cL cU ρ * dist θ₁ θ₂ := by
  obtain ⟨hm₁, hb₁⟩ := (isBoundedCriticFamily_iff.mp hBound) θ₁ hθ₁
  obtain ⟨hm₂, hb₂⟩ := (isBoundedCriticFamily_iff.mp hBound) θ₂ hθ₂
  have hs := isSmoothCriticFamily_iff.mp hSmooth
  have hU : 0 ≤ criticSupBound cL cU := criticSupBound_nonneg cL cU
  rw [rpcPopulationScore_eq_pos_sub_neg α β γ P_XY hm₁ hb₁,
    rpcPopulationScore_eq_pos_sub_neg α β γ P_XY hm₂ hb₂]
  let a₁ := cL - (β / 2) * criticSupBound cL cU ^ 2
  let a₂ := α * cL
  let b₂ := α * cU + (γ / 2) * criticSupBound cL cU ^ 2
  have hi_p1 : Integrable (fun z ↦ posScoreTerm β (F θ₁ z)) P_XY :=
    Integrable.of_mem_Icc a₁ cU (by simp only [posScoreTerm]; fun_prop)
      (ae_of_all _ fun z ↦ posScoreTerm_mem_Icc hβ (hb₁ z))
  have hi_p2 : Integrable (fun z ↦ posScoreTerm β (F θ₂ z)) P_XY :=
    Integrable.of_mem_Icc a₁ cU (by simp only [posScoreTerm]; fun_prop)
      (ae_of_all _ fun z ↦ posScoreTerm_mem_Icc hβ (hb₂ z))
  have hi_n1 : Integrable (fun z ↦ negScoreTerm α γ (F θ₁ z)) (marginalProd P_XY) :=
    Integrable.of_mem_Icc a₂ b₂ (by simp only [negScoreTerm]; fun_prop)
      (ae_of_all _ fun z ↦ negScoreTerm_mem_Icc hα hγ (hb₁ z))
  have hi_n2 : Integrable (fun z ↦ negScoreTerm α γ (F θ₂ z)) (marginalProd P_XY) :=
    Integrable.of_mem_Icc a₂ b₂ (by simp only [negScoreTerm]; fun_prop)
      (ae_of_all _ fun z ↦ negScoreTerm_mem_Icc hα hγ (hb₂ z))
  have hp : |(∫ z, posScoreTerm β (F θ₁ z) ∂P_XY) - (∫ z, posScoreTerm β (F θ₂ z) ∂P_XY)| ≤
      ρ * (1 + β * criticSupBound cL cU) * dist θ₁ θ₂ := by
    rw [← integral_sub hi_p1 hi_p2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (C := ρ * (1 + β * criticSupBound cL cU) * dist θ₁ θ₂)
      (ae_of_all _ fun z ↦ ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    linarith [abs_posScoreTerm_sub_le_lip hβ (hb₁ z) (hb₂ z),
      mul_le_mul_of_nonneg_left (hs z θ₁ hθ₁ θ₂ hθ₂)
        (by positivity : 0 ≤ 1 + β * criticSupBound cL cU),
      show (1 + β * criticSupBound cL cU) * (ρ * dist θ₁ θ₂) =
        ρ * (1 + β * criticSupBound cL cU) * dist θ₁ θ₂ by ring]
  have hq : |(∫ z, negScoreTerm α γ (F θ₁ z) ∂marginalProd P_XY) -
      (∫ z, negScoreTerm α γ (F θ₂ z) ∂marginalProd P_XY)| ≤
      ρ * (α + γ * criticSupBound cL cU) * dist θ₁ θ₂ := by
    rw [← integral_sub hi_n1 hi_n2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (C := ρ * (α + γ * criticSupBound cL cU) * dist θ₁ θ₂)
      (ae_of_all _ fun z ↦ ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    linarith [abs_negScoreTerm_sub_le_lip hα hγ (hb₁ z) (hb₂ z),
      mul_le_mul_of_nonneg_left (hs z θ₁ hθ₁ θ₂ hθ₂)
        (by positivity : 0 ≤ α + γ * criticSupBound cL cU),
      show (α + γ * criticSupBound cL cU) * (ρ * dist θ₁ θ₂) =
        ρ * (α + γ * criticSupBound cL cU) * dist θ₁ θ₂ by ring]
  have hrew : ((∫ z, posScoreTerm β (F θ₁ z) ∂P_XY) -
        (∫ z, negScoreTerm α γ (F θ₁ z) ∂marginalProd P_XY)) -
      ((∫ z, posScoreTerm β (F θ₂ z) ∂P_XY) -
        (∫ z, negScoreTerm α γ (F θ₂ z) ∂marginalProd P_XY)) =
      ((∫ z, posScoreTerm β (F θ₁ z) ∂P_XY) - (∫ z, posScoreTerm β (F θ₂ z) ∂P_XY)) -
      ((∫ z, negScoreTerm α γ (F θ₁ z) ∂marginalProd P_XY) -
        (∫ z, negScoreTerm α γ (F θ₂ z) ∂marginalProd P_XY)) := by ring
  rw [hrew, rpcIncrementConst_def]
  have htri := abs_sub
    ((∫ z, posScoreTerm β (F θ₁ z) ∂P_XY) - (∫ z, posScoreTerm β (F θ₂ z) ∂P_XY))
    ((∫ z, negScoreTerm α γ (F θ₁ z) ∂marginalProd P_XY) -
      (∫ z, negScoreTerm α γ (F θ₂ z) ∂marginalProd P_XY))
  linarith [show ρ * (1 + β * criticSupBound cL cU) * dist θ₁ θ₂ +
      ρ * (α + γ * criticSupBound cL cU) * dist θ₁ θ₂ =
      ρ * (1 + α + (β + γ) * criticSupBound cL cU) * dist θ₁ θ₂ by ring]

private lemma continuousOn_of_abs_sub_le_mul_dist {Θ_type : Type*} [PseudoMetricSpace Θ_type]
    {Θ : Set Θ_type} {g : Θ_type → ℝ} {L : ℝ}
    (hlip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |g θ₁ - g θ₂| ≤ L * dist θ₁ θ₂) :
    ContinuousOn g Θ := by
  refine Metric.continuousOn_iff.mpr fun θ₁ hθ₁ ε hε ↦ ?_
  set K := max 1 L
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨ε / K, div_pos hε hK_pos, fun θ₂ hθ₂ hd ↦ ?_⟩
  rw [Real.dist_eq]
  exact ((hlip θ₂ hθ₂ θ₁ hθ₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)).trans_lt
    ((mul_lt_mul_of_pos_left hd hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne'))

private lemma isSmoothCriticFamily_abs {𝒳 𝒴 Θ_type : Type*} [PseudoMetricSpace Θ_type]
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ} {ρ : ℝ} (hSmooth : IsSmoothCriticFamily Θ F ρ) :
    IsSmoothCriticFamily Θ F |ρ| := by
  rw [isSmoothCriticFamily_iff] at hSmooth ⊢
  exact fun z u hu v hv ↦
    (hSmooth z u hu v hv).trans (mul_le_mul_of_nonneg_right (le_abs_self ρ) dist_nonneg)

/-- Continuity of `θ ↦ rpcEmpiricalScore α β γ posSamples negSamples (F θ)` on `Θ` for a bounded
smooth critic family. -/
theorem continuousOn_rpcEmpiricalScore {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) :
    ContinuousOn (fun θ ↦ rpcEmpiricalScore α β γ posSamples negSamples (F θ)) Θ :=
  continuousOn_of_abs_sub_le_mul_dist fun _ hθ₁ _ hθ₂ ↦
    abs_rpcEmpiricalScore_sub_le_lip hα hβ hγ (abs_nonneg ρ) hBound
      (isSmoothCriticFamily_abs hSmooth) posSamples negSamples hθ₁ hθ₂

/-- Continuity of `θ ↦ rpcPopulationScore α β γ P_XY (F θ)` on `Θ` for a bounded smooth critic
family. -/
theorem continuousOn_rpcPopulationScore {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ) :
    ContinuousOn (fun θ ↦ rpcPopulationScore α β γ P_XY (F θ)) Θ :=
  continuousOn_of_abs_sub_le_mul_dist fun _ hθ₁ _ hθ₂ ↦
    abs_rpcPopulationScore_sub_le_lip hα hβ hγ P_XY hBound
      (isSmoothCriticFamily_abs hSmooth) hθ₁ hθ₂

private lemma measurable_finset_sup' {ι Ω : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ u, Measurable (g u)) :
    Measurable (fun ω ↦ s.sup' hs (fun u ↦ g u ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a
  | cons a T _ha hT ih => simp_rw [Finset.sup'_cons hT]; exact (hg a).max ih

private lemma exists_finset_nets_of_isCompact {Θ_type : Type*} [PseudoMetricSpace Θ_type]
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) (t₀ : Θ) (k : ℕ) :
    ∃ S : Finset Θ, t₀ ∈ S ∧ ∀ u : Θ, ∃ v ∈ S, dist u v ≤ 1 / ((k : ℝ) + 1) := by
  classical
  have _hcomp : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_comp
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover
    (fun v : Θ ↦ Metric.ball v (1 / ((k : ℝ) + 1))) (fun _ ↦ Metric.isOpen_ball)
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (by positivity)⟩)
  refine ⟨insert t₀ C, Finset.mem_insert_self t₀ C, fun u ↦ ?_⟩
  obtain ⟨v, hvC, huv⟩ := Set.mem_iUnion₂.mp (hC (Set.mem_univ u))
  exact ⟨v, Finset.mem_insert_of_mem hvC, (Metric.mem_ball.mp huv).le⟩

private lemma tendsto_sup'_discrepancy_of_nets {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} (hΘ_ne : Θ.Nonempty) {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (S : ℕ → Finset Θ) (hS_ne : ∀ k, (S k).Nonempty)
    (hScov : ∀ k (u : Θ), ∃ v ∈ S k, dist u v ≤ 1 / ((k : ℝ) + 1))
    (s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) :
    Filter.Tendsto
      (fun k : ℕ ↦ (S k).sup' (hS_ne k) (fun u ↦
        |rpcEmpiricalScore α β γ s.1 s.2 (F u.1) - rpcPopulationScore α β γ P_XY (F u.1)|))
      Filter.atTop (nhds (rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2)) := by
  let g : Θ → ℝ := fun u ↦
    |rpcEmpiricalScore α β γ s.1 s.2 (F u.1) - rpcPopulationScore α β γ P_XY (F u.1)|
  have hbdd : BddAbove ((fun θ ↦ |rpcEmpiricalScore α β γ s.1 s.2 (F θ) -
      rpcPopulationScore α β γ P_XY (F θ)|) '' Θ) :=
    ⟨rpcBoundedDiffConst α β γ cL cU, by
      rintro _ ⟨θ, hθ, rfl⟩
      exact abs_rpcEmpiricalScore_sub_rpcPopulationScore_le hα hβ hγ P_XY hBound hn hm s.1 s.2 hθ⟩
  have hlo : ∀ k, (S k).sup' (hS_ne k) g ≤
      rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2 := fun k ↦ by
    rw [rpcUniformDiscrepancy_def]
    exact Finset.sup'_le (hS_ne k) _ fun u _ ↦ le_csSup hbdd ⟨u.1, u.2, rfl⟩
  set L := 2 * rpcIncrementConst α β γ cL cU ρ
  have hhi : ∀ k, rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2 ≤
      (S k).sup' (hS_ne k) g + L * (1 / ((k : ℝ) + 1)) := fun k ↦ by
    rw [rpcUniformDiscrepancy_def]
    refine csSup_le (hΘ_ne.image _) fun _ ⟨θ, hθ, h_eq⟩ ↦ ?_
    rw [← h_eq]
    obtain ⟨v, hvS, hdv⟩ := hScov k ⟨θ, hθ⟩
    have hemp := abs_rpcEmpiricalScore_sub_le_lip hα hβ hγ hρ hBound hSmooth s.1 s.2 hθ v.2
    have hpop := abs_rpcPopulationScore_sub_le_lip hα hβ hγ P_XY hBound hSmooth hθ v.2
    have h1 := abs_abs_sub_abs_le_abs_sub
      (rpcEmpiricalScore α β γ s.1 s.2 (F θ) - rpcPopulationScore α β γ P_XY (F θ))
      (rpcEmpiricalScore α β γ s.1 s.2 (F v.1) - rpcPopulationScore α β γ P_XY (F v.1))
    have hrew : (rpcEmpiricalScore α β γ s.1 s.2 (F θ) - rpcPopulationScore α β γ P_XY (F θ)) -
        (rpcEmpiricalScore α β γ s.1 s.2 (F v.1) - rpcPopulationScore α β γ P_XY (F v.1)) =
        (rpcEmpiricalScore α β γ s.1 s.2 (F θ) - rpcEmpiricalScore α β γ s.1 s.2 (F v.1)) -
        (rpcPopulationScore α β γ P_XY (F θ) - rpcPopulationScore α β γ P_XY (F v.1)) := by ring
    have h2 : |(rpcEmpiricalScore α β γ s.1 s.2 (F θ) - rpcPopulationScore α β γ P_XY (F θ)) -
        (rpcEmpiricalScore α β γ s.1 s.2 (F v.1) - rpcPopulationScore α β γ P_XY (F v.1))| ≤
        L * dist θ v.1 := by
      rw [hrew]
      linarith [abs_sub
        (rpcEmpiricalScore α β γ s.1 s.2 (F θ) - rpcEmpiricalScore α β γ s.1 s.2 (F v.1))
        (rpcPopulationScore α β γ P_XY (F θ) - rpcPopulationScore α β γ P_XY (F v.1))]
    have hdiff : g ⟨θ, hθ⟩ - g v ≤ L * dist (⟨θ, hθ⟩ : Θ) v := (le_abs_self _).trans (h1.trans h2)
    have hL0 : 0 ≤ L := by
      have := criticSupBound_nonneg cL cU
      simp only [L, rpcIncrementConst_def]
      positivity
    linarith [Finset.le_sup' g hvS, mul_le_mul_of_nonneg_left hdv hL0]
  have hzero : Filter.Tendsto (fun k : ℕ ↦ L * (1 / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := L)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (Filter.Eventually.of_forall fun k ↦ sub_le_iff_le_add.mpr (hhi k))
    (Filter.Eventually.of_forall hlo)
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2)).sub hzero

private lemma measurable_rpcEmpiricalScore_sample {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (α β γ : ℝ) {n m : ℕ} {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) :
    Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      rpcEmpiricalScore α β γ s.1 s.2 f) := by
  simp only [rpcEmpiricalScore_def]
  fun_prop

/-- Joint sample measurability of `rpcUniformDiscrepancy` on `(Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)`
when `Θ` is compact and nonempty and `{F θ : θ ∈ Θ}` is bounded and parameter-Lipschitz. -/
theorem measurable_rpcUniformDiscrepancy {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2) := by
  obtain ⟨θ_base, hθ_base⟩ := hΘ_ne
  let t₀ : Θ := ⟨θ_base, hθ_base⟩
  choose S ht₀S hScov using fun k : ℕ ↦ exists_finset_nets_of_isCompact hΘ_comp t₀ k
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ ⟨t₀, ht₀S k⟩
  have hg_meas : ∀ u : Θ, Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      |rpcEmpiricalScore α β γ s.1 s.2 (F u.1) - rpcPopulationScore α β γ P_XY (F u.1)|) :=
    fun u ↦ ((measurable_rpcEmpiricalScore_sample α β γ
      (((isBoundedCriticFamily_iff.mp hBound) u.1 u.2).1)).sub measurable_const).norm
  exact measurable_of_tendsto_metrizable
    (fun k ↦ measurable_finset_sup' (hS_ne k) hg_meas)
    (tendsto_pi_nhds.mpr fun s ↦ tendsto_sup'_discrepancy_of_nets hα hβ hγ hρ P_XY
      ⟨θ_base, hθ_base⟩ hBound hSmooth hn hm S hS_ne hScov s)

end LipschitzAndMeasurability

/-! ### Sub-Gaussian Increment Process and Dudley Metric-Entropy Expectation Bound -/

section DudleyChainingBound

private lemma hasSubgaussianMGF_iid_empirical_diff {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] {k : ℕ} (hk : 0 < k)
    {g : Ω₀ → ℝ} (hg_meas : Measurable g) {a b : ℝ} (hab : a ≤ b)
    (hg_mem : ∀ z, g z ∈ Set.Icc a b) :
    HasSubgaussianMGF
      (fun xs : Fin k → Ω₀ ↦ (k : ℝ)⁻¹ * (∑ i : Fin k, g (xs i)) - ∫ z, g z ∂ν)
      (Real.toNNReal (((b - a) / (2 * √(k : ℝ))) ^ 2))
      (Measure.pi fun _ : Fin k ↦ ν) := by
  let μk := Measure.pi fun _ : Fin k ↦ ν
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set m_g := ∫ z, g z ∂ν
  have hsingle : HasSubgaussianMGF (fun z ↦ g z - m_g) ((‖b - a‖₊ / 2) ^ 2) ν :=
    hasSubgaussianMGF_of_mem_Icc hg_meas.aemeasurable (ae_of_all _ hg_mem)
  let coord : Fin k → (Fin k → Ω₀) → ℝ := fun i xs ↦ g (xs i) - m_g
  have hindep : iIndepFun coord μk :=
    (iIndepFun_pi (μ := fun _ : Fin k ↦ ν) fun _ ↦ aemeasurable_id).comp
      (fun _ z ↦ g z - m_g) (fun _ ↦ hg_meas.sub_const m_g)
  have hcoord_subg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasSubgaussianMGF (coord i) ((‖b - a‖₊ / 2) ^ 2) μk := fun i _ ↦ by
    have hmp : μk.map (fun xs : Fin k → Ω₀ ↦ xs i) = ν :=
      (measurePreserving_eval (fun _ : Fin k ↦ ν) i).map_eq
    exact HasSubgaussianMGF.of_map (μ := μk) (measurable_pi_apply i).aemeasurable
      (hmp.symm ▸ hsingle)
  refine (((HasSubgaussianMGF.sum_of_iIndepFun hindep hcoord_subg).const_mul
    (k : ℝ)⁻¹).mono ?_).congr (ae_of_all _ fun xs ↦ ?_)
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg _)]
    change ((k : ℝ)⁻¹) ^ 2 * ((∑ _i : Fin k, (‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤
      ((b - a) / (2 * √(k : ℝ))) ^ 2
    push_cast
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), div_pow, div_pow, mul_pow 2 √(k : ℝ),
      Real.sq_sqrt hkR.le]
    exact le_of_eq (by field_simp [hkR.ne'])
  · dsimp only
    simp only [coord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkR.ne']

private lemma hasSubgaussianMGF_rpcSample_diff {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {gp gn : 𝒳 × 𝒴 → ℝ} (hgp_meas : Measurable gp) (hgn_meas : Measurable gn)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    (hgp_mem : ∀ z, gp z ∈ Set.Icc a₁ b₁) (hgn_mem : ∀ z, gn z ∈ Set.Icc a₂ b₂) :
    HasSubgaussianMGF
      (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        ((n : ℝ)⁻¹ * (∑ i, gp (s.1 i)) - ∫ z, gp z ∂P_XY) -
          ((m : ℝ)⁻¹ * (∑ j, gn (s.2 j)) - ∫ z, gn z ∂marginalProd P_XY))
      (Real.toNNReal (((b₁ - a₁) / (2 * √(n : ℝ))) ^ 2) +
        Real.toNNReal (((b₂ - a₂) / (2 * √(m : ℝ))) ^ 2))
      (rpcSampleMeasure n m P_XY) := by
  let μ := rpcSampleMeasure n m P_XY
  have h1_pi := hasSubgaussianMGF_iid_empirical_diff P_XY hn hgp_meas hab₁ hgp_mem
  have h2_pi := hasSubgaussianMGF_iid_empirical_diff (marginalProd P_XY) hm hgn_meas hab₂ hgn_mem
  have hfst_map : μ.map Prod.fst = Measure.pi (fun _ : Fin n ↦ P_XY) := by
    rw [show μ = _ from rpcSampleMeasure_def n m P_XY]
    exact (measurePreserving_fst (μ := Measure.pi fun _ : Fin n ↦ P_XY)
      (ν := Measure.pi fun _ : Fin m ↦ marginalProd P_XY)).map_eq
  have hsnd_map : μ.map Prod.snd = Measure.pi (fun _ : Fin m ↦ marginalProd P_XY) := by
    rw [show μ = _ from rpcSampleMeasure_def n m P_XY]
    exact (measurePreserving_snd (μ := Measure.pi fun _ : Fin n ↦ P_XY)
      (ν := Measure.pi fun _ : Fin m ↦ marginalProd P_XY)).map_eq
  have hsub1 : HasSubgaussianMGF
      (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        (n : ℝ)⁻¹ * (∑ i, gp (s.1 i)) - ∫ z, gp z ∂P_XY)
      (Real.toNNReal (((b₁ - a₁) / (2 * √(n : ℝ))) ^ 2)) μ :=
    HasSubgaussianMGF.of_map
      (X := fun xs : Fin n → 𝒳 × 𝒴 ↦ (n : ℝ)⁻¹ * (∑ i, gp (xs i)) - ∫ z, gp z ∂P_XY)
      (μ := μ) measurable_fst.aemeasurable (hfst_map.symm ▸ h1_pi)
  have hsub2 : HasSubgaussianMGF
      (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        (m : ℝ)⁻¹ * (∑ j, gn (s.2 j)) - ∫ z, gn z ∂marginalProd P_XY)
      (Real.toNNReal (((b₂ - a₂) / (2 * √(m : ℝ))) ^ 2)) μ :=
    HasSubgaussianMGF.of_map
      (X := fun ys : Fin m → 𝒳 × 𝒴 ↦
        (m : ℝ)⁻¹ * (∑ j, gn (ys j)) - ∫ z, gn z ∂marginalProd P_XY)
      (μ := μ) measurable_snd.aemeasurable (hsnd_map.symm ▸ h2_pi)
  have hindep_diff :
      IndepFun (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
          (n : ℝ)⁻¹ * (∑ i, gp (s.1 i)) - ∫ z, gp z ∂P_XY)
        (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
          (m : ℝ)⁻¹ * (∑ j, gn (s.2 j)) - ∫ z, gn z ∂marginalProd P_XY) μ := by
    rw [show μ = _ from rpcSampleMeasure_def n m P_XY]
    exact indepFun_prod
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        hgp_meas.comp (measurable_pi_apply i))).sub measurable_const)
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        hgn_meas.comp (measurable_pi_apply j))).sub measurable_const)
  exact hsub1.sub_of_indepFun hsub2 hindep_diff

private lemma sq_div_two_sqrt_add_le {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (w₁ / (2 * √(n : ℝ))) ^ 2 + (w₂ / (2 * √(m : ℝ))) ^ 2 ≤
      (w₁ + w₂) ^ 2 / (4 * (min n m : ℝ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmin_pos : (0 : ℝ) < (min n m : ℝ) := by exact_mod_cast lt_min hn hm
  have hmin_n : 4 * (min n m : ℝ) ≤ 4 * (n : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left n m) (by norm_num)
  have hmin_m : 4 * (min n m : ℝ) ≤ 4 * (m : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right n m) (by norm_num)
  have hd1 : (w₁ / (2 * √(n : ℝ))) ^ 2 ≤ w₁ ^ 2 / (4 * (min n m : ℝ)) := by
    rw [div_pow, mul_pow 2 √(n : ℝ), Real.sq_sqrt hnR.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact div_le_div_of_nonneg_left (sq_nonneg w₁) (by positivity) hmin_n
  have hd2 : (w₂ / (2 * √(m : ℝ))) ^ 2 ≤ w₂ ^ 2 / (4 * (min n m : ℝ)) := by
    rw [div_pow, mul_pow 2 √(m : ℝ), Real.sq_sqrt hmR.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact div_le_div_of_nonneg_left (sq_nonneg w₂) (by positivity) hmin_m
  exact (add_le_add hd1 hd2).trans ((add_div _ _ _).symm.trans_le
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity)))

/-- The centered empirical RPC discrepancy `(θ : Θ) ↦ Ĵ^{m,n}_{RPC,θ} - 𝔼[Ĵ_{RPC,θ}]` forms a
sub-Gaussian increment process on `Θ` under `rpcSampleMeasure n m P_XY` with constant
`rpcIncrementConst α β γ cL cU ρ / √(min n m)`. -/
theorem isSubgaussianIncrementProcess_rpcDiscrepancy {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsSubgaussianIncrementProcess
      (fun (u : Θ) (s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) ↦
        rpcEmpiricalScore α β γ s.1 s.2 (F u.1) - rpcPopulationScore α β γ P_XY (F u.1))
      (Real.toNNReal (rpcIncrementConst α β γ cL cU ρ / √(min n m : ℝ)))
      (rpcSampleMeasure n m P_XY) := by
  rw [isSubgaussianIncrementProcess_iff]
  refine ⟨fun u ↦ (measurable_rpcEmpiricalScore_sample α β γ
    (((isBoundedCriticFamily_iff.mp hBound) u.1 u.2).1)).sub measurable_const, fun u v ↦ ?_⟩
  obtain ⟨hmu, hbu⟩ := (isBoundedCriticFamily_iff.mp hBound) u.1 u.2
  obtain ⟨hmv, hbv⟩ := (isBoundedCriticFamily_iff.mp hBound) v.1 v.2
  have hs := isSmoothCriticFamily_iff.mp hSmooth
  have hU : 0 ≤ criticSupBound cL cU := criticSupBound_nonneg cL cU
  have hmin_pos : (0 : ℝ) < (min n m : ℝ) := by exact_mod_cast lt_min hn hm
  set B₁ := ρ * (1 + β * criticSupBound cL cU) * dist u v
  set B₂ := ρ * (α + γ * criticSupBound cL cU) * dist u v
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  let gp : 𝒳 × 𝒴 → ℝ := fun z ↦ posScoreTerm β (F u.1 z) - posScoreTerm β (F v.1 z)
  let gn : 𝒳 × 𝒴 → ℝ := fun z ↦ negScoreTerm α γ (F u.1 z) - negScoreTerm α γ (F v.1 z)
  have hgp_mem : ∀ z, gp z ∈ Set.Icc (-B₁) B₁ := fun z ↦ by
    rw [Set.mem_Icc, ← abs_le]
    exact (abs_posScoreTerm_sub_le_lip hβ (hbu z) (hbv z)).trans (by
      have h2 := mul_le_mul_of_nonneg_left (hs z u.1 u.2 v.1 v.2)
        (by positivity : 0 ≤ 1 + β * criticSupBound cL cU)
      have hB₁_eq : (1 + β * criticSupBound cL cU) * (ρ * dist u.1 v.1) = B₁ := by
        simp only [B₁, Subtype.dist_eq]; ring
      linarith)
  have hgn_mem : ∀ z, gn z ∈ Set.Icc (-B₂) B₂ := fun z ↦ by
    rw [Set.mem_Icc, ← abs_le]
    exact (abs_negScoreTerm_sub_le_lip hα hγ (hbu z) (hbv z)).trans (by
      have h2 := mul_le_mul_of_nonneg_left (hs z u.1 u.2 v.1 v.2)
        (by positivity : 0 ≤ α + γ * criticSupBound cL cU)
      have hB₂_eq : (α + γ * criticSupBound cL cU) * (ρ * dist u.1 v.1) = B₂ := by
        simp only [B₂, Subtype.dist_eq]; ring
      linarith)
  have hcomb := hasSubgaussianMGF_rpcSample_diff P_XY hn hm
    (by simp only [gp, posScoreTerm]; fun_prop) (by simp only [gn, negScoreTerm]; fun_prop)
    (by linarith : -B₁ ≤ B₁) (by linarith : -B₂ ≤ B₂) hgp_mem hgn_mem
  have hmono_par :
      Real.toNNReal (((B₁ - -B₁) / (2 * √(n : ℝ))) ^ 2) +
        Real.toNNReal (((B₂ - -B₂) / (2 * √(m : ℝ))) ^ 2) ≤
      (Real.toNNReal (rpcIncrementConst α β γ cL cU ρ / √(min n m : ℝ)) * nndist u v) ^ 2 := by
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _),
      Real.coe_toNNReal _ (by rw [rpcIncrementConst_def]; positivity)]
    refine (sq_div_two_sqrt_add_le (by linarith) (by linarith) hn hm).trans_eq ?_
    have hsum_b : (B₁ - -B₁) + (B₂ - -B₂) = 2 * (rpcIncrementConst α β γ cL cU ρ * dist u v) := by
      simp only [B₁, B₂, rpcIncrementConst_def]; ring
    rw [hsum_b, div_mul_eq_mul_div, div_pow, Real.sq_sqrt hmin_pos.le]
    field_simp [hmin_pos.ne']; ring
  refine (hcomb.mono hmono_par).congr (ae_of_all _ fun s ↦ ?_)
  dsimp only
  let a₁ := cL - (β / 2) * criticSupBound cL cU ^ 2
  let a₂ := α * cL
  let b₂ := α * cU + (γ / 2) * criticSupBound cL cU ^ 2
  have hi_pu : Integrable (fun z ↦ posScoreTerm β (F u.1 z)) P_XY :=
    Integrable.of_mem_Icc a₁ cU (by simp only [posScoreTerm]; fun_prop)
      (ae_of_all _ fun z ↦ posScoreTerm_mem_Icc hβ (hbu z))
  have hi_pv : Integrable (fun z ↦ posScoreTerm β (F v.1 z)) P_XY :=
    Integrable.of_mem_Icc a₁ cU (by simp only [posScoreTerm]; fun_prop)
      (ae_of_all _ fun z ↦ posScoreTerm_mem_Icc hβ (hbv z))
  have hi_nu : Integrable (fun z ↦ negScoreTerm α γ (F u.1 z)) (marginalProd P_XY) :=
    Integrable.of_mem_Icc a₂ b₂ (by simp only [negScoreTerm]; fun_prop)
      (ae_of_all _ fun z ↦ negScoreTerm_mem_Icc hα hγ (hbu z))
  have hi_nv : Integrable (fun z ↦ negScoreTerm α γ (F v.1 z)) (marginalProd P_XY) :=
    Integrable.of_mem_Icc a₂ b₂ (by simp only [negScoreTerm]; fun_prop)
      (ae_of_all _ fun z ↦ negScoreTerm_mem_Icc hα hγ (hbv z))
  rw [rpcEmpiricalScore_eq_pos_sub_neg, rpcEmpiricalScore_eq_pos_sub_neg,
    rpcPopulationScore_eq_pos_sub_neg α β γ P_XY hmu hbu,
    rpcPopulationScore_eq_pos_sub_neg α β γ P_XY hmv hbv]
  simp only [gp, gn, Finset.sum_sub_distrib, integral_sub hi_pu hi_pv, integral_sub hi_nu hi_nv]
  ring

private lemma absDudleyEntropyIntegral_le_of_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ : Set E} {θ₀ : E} {R : ℝ} (hR : 0 ≤ R) (hΘ_ball : Θ ⊆ Metric.closedBall θ₀ R)
    (S : Finset Θ) :
    absDudleyEntropyIntegral (2 * R) (S : Set Θ) ≤ 4 * R * (√(Module.finrank ℝ E : ℝ) + 1) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  · let φ : Θ → E := fun u ↦ u.1 - θ₀
    have hφ_iso : Isometry φ := Isometry.of_dist_eq fun u v ↦ by
      simpa only [φ, Subtype.dist_eq] using dist_sub_right u.1 v.1 θ₀
    rw [← absDudleyEntropyIntegral_image_isometry hφ_iso hφ_iso.injective.injOn (2 * R)]
    let A : Set E := φ '' (S : Set Θ)
    have hA_ball : A ⊆ Metric.closedBall (0 : E) R := by
      rintro _ ⟨u, _, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp (hΘ_ball u.2)
    set d := Module.finrank ℝ E
    set C := √(2 * R * ((d : ℝ) + 1))
    have h2R_pos : 0 < 2 * R := by positivity
    have hpt : ∀ ε ∈ Set.Ioc 0 (2 * R),
        √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))) ≤
          C * ε ^ (-(1 / 2 : ℝ)) := by
      intro ε hε
      have hε_pos : 0 < ε := hε.1
      have hnat := ENat.toNat_le_of_le_natCast
        (SoftplusNetwork.coveringNumber_le_of_subset_closedBall hR hA_ball
          (Real.toNNReal_pos.mpr hε_pos))
      have hcoe : ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) ≤ (2 * R / ε + 1) ^ d :=
        (Nat.cast_le.mpr hnat).trans
          (by rw [Real.coe_toNNReal ε hε_pos.le]; exact Nat.floor_le (by positivity))
      rcases eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal ε) A).toNat with h0 | _hpos_nat
      · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε_pos.le _)
      · have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)) ≤
            2 * R * ((d : ℝ) + 1) / ε := by
          have hlog1 : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)) ≤
              Real.log 2 + (d : ℝ) * Real.log (2 * R / ε + 1) :=
            (Real.log_le_log (by positivity)
              (mul_le_mul_of_nonneg_left hcoe zero_le_two)).trans_eq
              (by rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow])
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
          have hlog_t : Real.log (2 * R / ε + 1) ≤ 2 * R / ε := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * R / ε + 1 by positivity)]
          have hone_le : 1 ≤ 2 * R / ε := (one_le_div hε_pos).mpr hε.2
          have hd_mul := mul_le_mul_of_nonneg_left hlog_t (Nat.cast_nonneg d)
          linarith [show (d : ℝ) * (2 * R / ε) + 2 * R / ε = 2 * R * ((d : ℝ) + 1) / ε by ring]
        calc √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)))
          _ ≤ √(2 * R * ((d : ℝ) + 1) / ε) := Real.sqrt_le_sqrt hlog_le
          _ = C * ε ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_div (by positivity), div_eq_mul_inv,
                Real.sqrt_eq_rpow ε, ← Real.rpow_neg hε_pos.le]
    have hint_lhs :=
      integrableOn_absDudleyEntropyIntegrand_of_finite (S.finite_toSet.image φ) (2 * R)
    have hint_rhs : IntegrableOn (fun ε : ℝ ↦ C * ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 (2 * R)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2R_pos.le).mp
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul C)
    rw [absDudleyEntropyIntegral_def]
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
    have hrhs_eq :
        (∫ ε in Set.Ioc 0 (2 * R), C * ε ^ (-(1 / 2 : ℝ))) = 4 * R * √((d : ℝ) + 1) := by
      rw [← intervalIntegral.integral_of_le h2R_pos.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      rw [show (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 by norm_num, sub_zero,
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show C = √(2 * R) * √((d : ℝ) + 1) from Real.sqrt_mul (by positivity) _,
        div_eq_mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
      calc √(2 * R) * √((d : ℝ) + 1) * (√(2 * R) * 2)
        _ = 2 * (√(2 * R) * √(2 * R)) * √((d : ℝ) + 1) := by ring
        _ = 2 * (2 * R) * √((d : ℝ) + 1) := by rw [Real.mul_self_sqrt h2R_pos.le]
        _ = 4 * R * √((d : ℝ) + 1) := by ring
    have hsqrt_d : √((d : ℝ) + 1) ≤ √(d : ℝ) + 1 := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
    exact hmono.trans (hrhs_eq.le.trans (mul_le_mul_of_nonneg_left hsqrt_d (by positivity)))

private lemma integral_abs_discrepancy_single_le {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {α β γ cL cU : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {f : 𝒳 × 𝒴 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, cL ≤ f z ∧ f z ≤ cU)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ s, |rpcEmpiricalScore α β γ s.1 s.2 f - rpcPopulationScore α β γ P_XY f|
        ∂rpcSampleMeasure n m P_XY ≤
      rpcBoundedDiffConst α β γ cL cU / √(min n m : ℝ) := by
  let μ := rpcSampleMeasure n m P_XY
  have hmin_pos : (0 : ℝ) < (min n m : ℝ) := by exact_mod_cast lt_min hn hm
  let a₁ := cL - (β / 2) * criticSupBound cL cU ^ 2
  let b₁ := cU
  let a₂ := α * cL
  let b₂ := α * cU + (γ / 2) * criticSupBound cL cU ^ 2
  have hab₁ : a₁ ≤ b₁ := by
    dsimp only [a₁, b₁]
    linarith [show 0 ≤ (β / 2) * criticSupBound cL cU ^ 2 by positivity]
  have hab₂ : a₂ ≤ b₂ := by
    dsimp only [a₂, b₂]
    linarith [mul_le_mul_of_nonneg_left hc.le hα.le,
      show 0 ≤ (γ / 2) * criticSupBound cL cU ^ 2 by positivity]
  let W : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) → ℝ := fun s ↦
    rpcEmpiricalScore α β γ s.1 s.2 f - rpcPopulationScore α β γ P_XY f
  have hW_subg : HasSubgaussianMGF W
      (Real.toNNReal (((b₁ - a₁) / (2 * √(n : ℝ))) ^ 2) +
        Real.toNNReal (((b₂ - a₂) / (2 * √(m : ℝ))) ^ 2)) μ := by
    refine (hasSubgaussianMGF_rpcSample_diff P_XY hn hm
      (by simp only [posScoreTerm]; fun_prop) (by simp only [negScoreTerm]; fun_prop)
      hab₁ hab₂ (fun z ↦ posScoreTerm_mem_Icc hβ.le (hf_bdd z))
      (fun z ↦ negScoreTerm_mem_Icc hα.le hγ.le (hf_bdd z))).congr (ae_of_all _ fun s ↦ ?_)
    simp only [W, rpcEmpiricalScore_eq_pos_sub_neg,
      rpcPopulationScore_eq_pos_sub_neg α β γ P_XY hf_meas hf_bdd]; ring
  set V := rpcBoundedDiffConst α β γ cL cU / √(min n m : ℝ)
  have hV_pos : 0 < V :=
    div_pos (rpcBoundedDiffConst_pos hα hβ hγ hc) (Real.sqrt_pos.mpr hmin_pos)
  have hsq_le : ∫ s, W s ^ 2 ∂μ ≤ V ^ 2 := by
    refine hW_subg.integral_sq_le.trans ?_
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _)]
    refine (sq_div_two_sqrt_add_le (sub_nonneg.mpr hab₁) (sub_nonneg.mpr hab₂) hn hm).trans ?_
    have hsum_bd : (b₁ - a₁) + (b₂ - a₂) = rpcBoundedDiffConst α β γ cL cU := by
      simp only [a₁, b₁, a₂, b₂, rpcBoundedDiffConst_def, criticRange_def]; ring
    have hV2 : V ^ 2 = rpcBoundedDiffConst α β γ cL cU ^ 2 / (min n m : ℝ) := by
      rw [div_pow, Real.sq_sqrt hmin_pos.le]
    rw [hsum_bd, hV2]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hmin_pos (by linarith)
  have hW_int : Integrable (fun s ↦ |W s|) μ := hW_subg.integrable.norm
  have hW_sq_int : Integrable (fun s ↦ W s ^ 2) μ := (hW_subg.memLp 2).integrable_sq
  have hpt : ∀ s, |W s| ≤ W s ^ 2 / (2 * V) + V / 2 := fun s ↦ by
    have hnonneg : 0 ≤ (|W s| - V) ^ 2 / (2 * V) := by positivity
    have hid : W s ^ 2 / (2 * V) + V / 2 - |W s| = (|W s| - V) ^ 2 / (2 * V) := by
      have hsq : |W s| ^ 2 = W s ^ 2 := sq_abs (W s); field_simp [hV_pos.ne']; linarith
    linarith
  have hdiv_le : (∫ s, W s ^ 2 ∂μ) / (2 * V) ≤ V ^ 2 / (2 * V) :=
    div_le_div_of_nonneg_right hsq_le (by positivity)
  calc ∫ s, |W s| ∂μ
    _ ≤ ∫ s, (W s ^ 2 / (2 * V) + V / 2) ∂μ :=
        integral_mono hW_int ((hW_sq_int.div_const _).add (integrable_const _)) hpt
    _ = (∫ s, W s ^ 2 ∂μ) / (2 * V) + V / 2 := by
        rw [integral_add (hW_sq_int.div_const _) (integrable_const _), integral_div]; simp
    _ ≤ V ^ 2 / (2 * V) + V / 2 := by linarith
    _ = V := by field_simp [hV_pos.ne']; ring

/-- Explicit Dudley chaining expectation constant
`48 * rpcIncrementConst α β γ cL cU ρ * R + rpcBoundedDiffConst α β γ cL cU`. -/
noncomputable def rpcExpectationConst (α β γ cL cU ρ R : ℝ) : ℝ :=
  48 * rpcIncrementConst α β γ cL cU ρ * R + rpcBoundedDiffConst α β γ cL cU

lemma rpcExpectationConst_def (α β γ cL cU ρ R : ℝ) :
    rpcExpectationConst α β γ cL cU ρ R =
      48 * rpcIncrementConst α β γ cL cU ρ * R + rpcBoundedDiffConst α β γ cL cU := by rfl

/-- Strict positivity of `rpcExpectationConst` when `α, β, γ, ρ > 0`, `cL < cU`, and `0 ≤ R`. -/
theorem rpcExpectationConst_pos {α β γ cL cU ρ R : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    0 < rpcExpectationConst α β γ cL cU ρ R := by
  rw [rpcExpectationConst_def]
  have := rpcIncrementConst_pos (cL := cL) (cU := cU) hα hβ hγ hρ
  have := rpcBoundedDiffConst_pos hα hβ hγ hc
  positivity

private lemma integral_sup'_abs_discrepancy_le {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α β γ cL cU ρ R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hR : 0 ≤ R) (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set E} {θ₀ : E} (hΘ_ball : Θ ⊆ Metric.closedBall θ₀ R) {F : E → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (t₀ : Θ) {S : Finset Θ} (hS_ne : S.Nonempty) (ht₀S : t₀ ∈ S) :
    ∫ s, S.sup' hS_ne (fun u ↦
        |rpcEmpiricalScore α β γ s.1 s.2 (F u.1) - rpcPopulationScore α β γ P_XY (F u.1)|)
      ∂rpcSampleMeasure n m P_XY ≤
      rpcExpectationConst α β γ cL cU ρ R *
        (√(Module.finrank ℝ E : ℝ) + 1) / √(min n m : ℝ) := by
  let μ := rpcSampleMeasure n m P_XY
  let X : Θ → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) → ℝ := fun u s ↦
    rpcEmpiricalScore α β γ s.1 s.2 (F u.1) - rpcPopulationScore α β γ P_XY (F u.1)
  have hX := isSubgaussianIncrementProcess_rpcDiscrepancy hα.le hβ.le hγ.le hρ.le P_XY hBound
    hSmooth hn hm
  have hdiam : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 2 * R := fun u _ v _ ↦
    (dist_triangle u.1 θ₀ v.1).trans (by
      rw [dist_comm θ₀ v.1]
      linarith [Metric.mem_closedBall.mp (hΘ_ball u.2), Metric.mem_closedBall.mp (hΘ_ball v.2)])
  have hdud := hX.integral_sup'_abs_sub_le_absDudleyEntropyIntegral hS_ne ht₀S
    (by positivity : 0 ≤ 2 * R) hdiam
  have hent := absDudleyEntropyIntegral_le_of_subset_closedBall hR hΘ_ball S
  obtain ⟨hft₀_meas, hft₀_bdd⟩ := (isBoundedCriticFamily_iff.mp hBound) t₀.1 t₀.2
  have hbase := integral_abs_discrepancy_single_le hα hβ hγ hc P_XY hft₀_meas hft₀_bdd hn hm
  have hsup_int : Integrable (fun s ↦ S.sup' hS_ne (fun u ↦ |X u s|)) μ :=
    Integrable.of_mem_Icc 0 (rpcBoundedDiffConst α β γ cL cU)
      (measurable_finset_sup' hS_ne fun u ↦ (hX.measurable u).norm).aemeasurable
      (ae_of_all _ fun s ↦ ⟨(abs_nonneg (X t₀ s)).trans (Finset.le_sup' (fun u ↦ |X u s|) ht₀S),
        Finset.sup'_le hS_ne _ fun u _ ↦
          abs_rpcEmpiricalScore_sub_rpcPopulationScore_le hα.le hβ.le hγ.le P_XY hBound hn hm
            s.1 s.2 u.2⟩)
  have hdiff_int : Integrable (fun s ↦ S.sup' hS_ne (fun u ↦ |X u s - X t₀ s|)) μ :=
    Integrable.of_mem_Icc 0 (2 * rpcBoundedDiffConst α β γ cL cU)
      (measurable_finset_sup' hS_ne fun u ↦
        ((hX.measurable u).sub (hX.measurable t₀)).norm).aemeasurable
      (ae_of_all _ fun s ↦ ⟨(abs_nonneg _).trans
        (Finset.le_sup' (fun u ↦ |X u s - X t₀ s|) ht₀S), Finset.sup'_le hS_ne _ fun u _ ↦ by
          linarith [abs_sub (X u s) (X t₀ s),
            abs_rpcEmpiricalScore_sub_rpcPopulationScore_le hα.le hβ.le hγ.le P_XY hBound hn hm
              s.1 s.2 u.2,
            abs_rpcEmpiricalScore_sub_rpcPopulationScore_le hα.le hβ.le hγ.le P_XY hBound hn hm
              s.1 s.2 t₀.2]⟩)
  have hbase_int : Integrable (fun s ↦ |X t₀ s|) μ :=
    Integrable.of_mem_Icc 0 (rpcBoundedDiffConst α β γ cL cU)
      (hX.measurable t₀).norm.aemeasurable (ae_of_all _ fun s ↦ ⟨abs_nonneg _,
        abs_rpcEmpiricalScore_sub_rpcPopulationScore_le hα.le hβ.le hγ.le P_XY hBound hn hm
          s.1 s.2 t₀.2⟩)
  have hstep1 : ∫ s, S.sup' hS_ne (fun u ↦ |X u s|) ∂μ ≤
      (∫ s, S.sup' hS_ne (fun u ↦ |X u s - X t₀ s|) ∂μ) + ∫ s, |X t₀ s| ∂μ :=
    (integral_mono hsup_int (hdiff_int.add hbase_int) fun s ↦ by
      dsimp only [Pi.add_apply]
      exact Finset.sup'_le hS_ne _ fun u hu ↦ by
        have h1 : |X u s| ≤ |X u s - X t₀ s| + |X t₀ s| := by
          simpa using abs_add_le (X u s - X t₀ s) (X t₀ s)
        linarith [Finset.le_sup' (fun v ↦ |X v s - X t₀ s|) hu]).trans_eq
      (integral_add hdiff_int hbase_int)
  have hinc_pos : 0 < rpcIncrementConst α β γ cL cU ρ := rpcIncrementConst_pos hα hβ hγ hρ
  rw [Real.coe_toNNReal _ (div_nonneg hinc_pos.le (Real.sqrt_nonneg _))] at hdud
  have hdud' : 12 * (rpcIncrementConst α β γ cL cU ρ / √(min n m : ℝ)) *
      absDudleyEntropyIntegral (2 * R) (S : Set Θ) ≤
      48 * rpcIncrementConst α β γ cL cU ρ * R *
        (√(Module.finrank ℝ E : ℝ) + 1) / √(min n m : ℝ) :=
    (mul_le_mul_of_nonneg_left hent (by positivity)).trans_eq (by ring)
  have hbase' : rpcBoundedDiffConst α β γ cL cU / √(min n m : ℝ) ≤
      rpcBoundedDiffConst α β γ cL cU * (√(Module.finrank ℝ E : ℝ) + 1) / √(min n m : ℝ) :=
    div_le_div_of_nonneg_right
      (by
        nlinarith [rpcBoundedDiffConst_pos hα hβ hγ hc,
          Real.sqrt_nonneg (Module.finrank ℝ E : ℝ)])
      (Real.sqrt_nonneg _)
  rw [rpcExpectationConst_def]
  linarith [hstep1, hdud, hdud', hbase, hbase',
    show (48 * rpcIncrementConst α β γ cL cU ρ * R + rpcBoundedDiffConst α β γ cL cU) *
        (√(Module.finrank ℝ E : ℝ) + 1) / √(min n m : ℝ) =
      48 * rpcIncrementConst α β γ cL cU ρ * R *
        (√(Module.finrank ℝ E : ℝ) + 1) / √(min n m : ℝ) +
      rpcBoundedDiffConst α β γ cL cU *
        (√(Module.finrank ℝ E : ℝ) + 1) / √(min n m : ℝ) by ring]

/-- Dudley metric-entropy integral expectation bound for `rpcUniformDiscrepancy` on any compact
nonempty parameter set `Θ ⊆ Metric.closedBall θ₀ R` in a finite-dimensional real normed space `E`:
`𝔼[rpcUniformDiscrepancy] ≤ rpcExpectationConst * (√(dim E) + 1) / √(min n m)`. -/
theorem integral_rpcUniformDiscrepancy_le {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α β γ cL cU ρ R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hR : 0 ≤ R)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set E} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {θ₀ : E} (hΘ_ball : Θ ⊆ Metric.closedBall θ₀ R)
    {F : E → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ s, rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2 ∂rpcSampleMeasure n m P_XY ≤
      rpcExpectationConst α β γ cL cU ρ R *
        (√(Module.finrank ℝ E : ℝ) + 1) / √(min n m : ℝ) := by
  let μ := rpcSampleMeasure n m P_XY
  obtain ⟨θ_base, hθ_base⟩ := hΘ_ne
  let t₀ : Θ := ⟨θ_base, hθ_base⟩
  let X : Θ → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) → ℝ := fun u s ↦
    rpcEmpiricalScore α β γ s.1 s.2 (F u.1) - rpcPopulationScore α β γ P_XY (F u.1)
  have hX_meas : ∀ u : Θ, Measurable (X u) := fun u ↦
    (measurable_rpcEmpiricalScore_sample α β γ
      (((isBoundedCriticFamily_iff.mp hBound) u.1 u.2).1)).sub measurable_const
  choose S ht₀S hScov using fun k : ℕ ↦ exists_finset_nets_of_isCompact hΘ_comp t₀ k
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ ⟨t₀, ht₀S k⟩
  have hfin_bound : ∀ k : ℕ,
      ∫ s, (S k).sup' (hS_ne k) (fun u ↦ |X u s|) ∂μ ≤
        rpcExpectationConst α β γ cL cU ρ R *
          (√(Module.finrank ℝ E : ℝ) + 1) / √(min n m : ℝ) := fun k ↦
    integral_sup'_abs_discrepancy_le hα hβ hγ hc hρ hR P_XY hΘ_ball hBound hSmooth hn hm t₀
      (hS_ne k) (ht₀S k)
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ ∫ s, (S k).sup' (hS_ne k) (fun u ↦ |X u s|) ∂μ) Filter.atTop
      (nhds (∫ s, rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ rpcBoundedDiffConst α β γ cL cU)
      (fun k ↦ (measurable_finset_sup' (hS_ne k) fun u ↦ (hX_meas u).norm).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦
        tendsto_sup'_discrepancy_of_nets hα.le hβ.le hγ.le hρ.le P_XY ⟨θ_base, hθ_base⟩ hBound
          hSmooth hn hm S hS_ne hScov s)
    rw [Real.norm_eq_abs, abs_of_nonneg
      ((abs_nonneg (X t₀ s)).trans (Finset.le_sup' (fun u ↦ |X u s|) (ht₀S k)))]
    exact Finset.sup'_le (hS_ne k) _ fun u _ ↦
      abs_rpcEmpiricalScore_sub_rpcPopulationScore_le hα.le hβ.le hγ.le P_XY hBound hn hm s.1 s.2
        u.2
  exact le_of_tendsto htend (Filter.Eventually.of_forall hfin_bound)

end DudleyChainingBound

end Papers.arxiv_2103_11275
