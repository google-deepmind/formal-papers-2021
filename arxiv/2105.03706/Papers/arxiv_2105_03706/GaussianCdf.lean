module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Unstandardized Berry–Esseen Bounds, CDF Convolutions, and Gaussian Interval Mass

This module develops the probabilistic normal-approximation infrastructure used to bound the
cardinality of $B_k[g]$ sets in `arXiv:2105.03706v2`:

1. **Centered Gaussian CDF rescaling and symmetry**: standardization of `cdf (gaussianReal 0 v)` at
   nonzero variance `v : ℝ≥0` (`v ≠ 0`) and positive scale `σ > 0`, together with the reflection
   identity `cdf (gaussianReal 0 v) (-x) + cdf (gaussianReal 0 v) x = 1`.
2. **Unstandardized non-i.i.d. Berry–Esseen inequalities**: pointwise and Kolmogorov `sSup` bounds
   comparing `P.real {ω | ∑ j ∈ Finset.range n, X j ω ≤ x}` and
   `cdf (P.map (fun ω ↦ ∑ j ∈ Finset.range n, X j ω)) x` directly against `cdf (gaussianReal 0 v) x`
   for `v = ⟨∑ j < n, ∫ ω, X j ω ^ 2 ∂P, _⟩`, together with `Fintype`-indexed wrappers (covering
   `Fin k`, `Fin ((k + 1) / 2)`, `Fin (k / 2)`, and `Finset` subtypes).
3. **Measure-convolution CDF difference bounds**: Stieltjes convolution inequality
   `sSup_x |cdf (μ₁ ∗ μ₂) x - cdf (ν₁ ∗ ν₂) x| ≤ sSup_u |cdf μ₁ u - cdf ν₁ u| +
   sSup_u |cdf μ₂ u - cdf ν₂ u|` valid for arbitrary probability measures without assuming Lebesgue
   densities, and its specialization to differences `Y₁ - Y₂` of independent real random variables
   against `gaussianReal 0 (v₁ + v₂)`.
4. **Symmetric Gaussian interval lower bounds**: exact half-open interval decomposition
   `P.real {ω | -t < W ω ∧ W ω ≤ t} = P.real {ω | W ω ≤ t} - P.real {ω | W ω ≤ -t}`, the density
   minorant `2 * t * exp (-t ^ 2 / (2 * σ ^ 2)) / (σ * √(2 * π)) ≤ Φ_σ(t) - Φ_σ(-t)`, and the
   combined Kolmogorov-perturbation lower bound on `P.real {ω | -t < W ω ∧ W ω ≤ t}`.

## Main declarations

* `Papers.arxiv_2105_03706.cdf_gaussianReal_zero_eq_cdf_std`,
  `Papers.arxiv_2105_03706.cdf_gaussianReal_zero_eq_std`,
  `Papers.arxiv_2105_03706.cdf_gaussianReal_zero_neg_add`: centered Gaussian CDF
  standardization and reflection symmetry.
* `Papers.arxiv_2105_03706.abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le`,
  `Papers.arxiv_2105_03706.abs_cdf_sum_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2105_03706.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le`,
  `Papers.arxiv_2105_03706.sSup_abs_cdf_sum_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2105_03706.abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2105_03706.sSup_abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2105_03706.sSup_abs_cdf_fintypeSum_sub_cdf_gaussianReal_le`:
  auxiliary unstandardized non-i.i.d. Berry–Esseen bounds (constant `27`) over `Finset.range n`
  and arbitrary `Fintype` index types.
* `Papers.arxiv_2105_03706.abs_cdf_conv_sub_cdf_conv_le`,
  `Papers.arxiv_2105_03706.sSup_abs_cdf_conv_sub_cdf_conv_le`,
  `Papers.arxiv_2105_03706.abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le`,
  `Papers.arxiv_2105_03706.sSup_abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le`:
  discrete-safe measure-convolution CDF difference inequalities and Gaussian difference
  specialization.
* `Papers.arxiv_2105_03706.measureReal_neg_lt_and_le_eq_sub`,
  `Papers.arxiv_2105_03706.mul_exp_div_le_cdf_gaussianReal_sub_neg`,
  `Papers.arxiv_2105_03706.mul_exp_div_sub_two_mul_sSup_le_measureReal_neg_lt_and_le`: half-open
  symmetric interval probability identity and Gaussian density lower bounds.

## Source correspondence

Corresponds to Section 2 of `arXiv:2105.03706v2`:
* Auxiliary non-i.i.d. Berry–Esseen infrastructure (constant `27` via
  `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate`, used for the small-cardinality
  Rademacher-split bounds and constant-`27` normal approximations; independent of recalled
  external Theorem 2.4 at constant `0.56`, whose i.i.d. applications in Lemma 2.6 are proved at
  exact `0.56` in `UpperBoundStats.lean` via `PaperLib`'s `0.4748` i.i.d. Shevtsova theorem):
  `Papers.arxiv_2105_03706.abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le`,
  `Papers.arxiv_2105_03706.abs_cdf_sum_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2105_03706.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le`,
  `Papers.arxiv_2105_03706.sSup_abs_cdf_sum_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2105_03706.abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2105_03706.sSup_abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2105_03706.sSup_abs_cdf_fintypeSum_sub_cdf_gaussianReal_le`.
* Lemma 2.6 (`main.tex:247-279`, convolution step):
  `Papers.arxiv_2105_03706.abs_cdf_conv_sub_cdf_conv_le`,
  `Papers.arxiv_2105_03706.sSup_abs_cdf_conv_sub_cdf_conv_le`,
  `Papers.arxiv_2105_03706.abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le`,
  `Papers.arxiv_2105_03706.sSup_abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le`.
* Theorem 1.6 (`main.tex:290-309`, symmetric interval probability lower bound):
  `Papers.arxiv_2105_03706.cdf_gaussianReal_zero_eq_cdf_std`,
  `Papers.arxiv_2105_03706.cdf_gaussianReal_zero_eq_std`,
  `Papers.arxiv_2105_03706.cdf_gaussianReal_zero_neg_add`,
  `Papers.arxiv_2105_03706.measureReal_neg_lt_and_le_eq_sub`,
  `Papers.arxiv_2105_03706.mul_exp_div_le_cdf_gaussianReal_sub_neg`,
  `Papers.arxiv_2105_03706.mul_exp_div_sub_two_mul_sSup_le_measureReal_neg_lt_and_le`.

## Formalization notes

* Theorem 2.4 (`main.tex:205-214`) recalls the external non-i.i.d. Berry–Esseen theorem at
  Shevtsova's constant `0.56` without proof and is applied in the paper solely to i.i.d. sums in
  (2.5) and Lemma 2.6. Those i.i.d. applications are proved at the exact `0.56` constant in
  `UpperBoundStats.lean` via `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpConstant`.
  Separately, the auxiliary unstandardized non-i.i.d. lemmas in this module include the
  nondegeneracy hypothesis `0 < ∑ j, ∫ ω, X j ω ^ 2 ∂P` and wrap
  `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate` at explicit universal constant `27`,
  which suffices for the small-cardinality Rademacher-split bounds and yields the identical
  $O(k^{-1/3})$ asymptotic upper bound in Theorem 1.6.
* In the proof of Lemma 2.6 (`main.tex:247-279`), the discrete sums $Y_1$ and $-Y_2$ do not
  possess Lebesgue probability density functions $f_{Y_1}, f_{-Y_2}$; additionally, lines 257–267
  pull $\int_{-\infty}^\infty \varphi_2(z - y)\,dz$ out of $\int_{-\infty}^x dz$ as if the outer
  integration limit were $\infty$. Formulating the identity directly via measure convolution
  `Measure.conv` (`∗`) and `Measure.cdf_conv` avoids densities entirely and yields the sharper
  two-term bound `sup_1 + sup_2`.
-/

public section

namespace Papers.arxiv_2105_03706

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Centered Gaussian CDF Standardization and Reflection Symmetry -/

/-- For any nonzero variance `v : ℝ≥0` (`v ≠ 0`) and `x : ℝ`, the centered Gaussian cumulative
distribution function satisfies
`cdf (gaussianReal 0 v) x = cdf (gaussianReal 0 1) ((√(v : ℝ))⁻¹ * x)`. -/
theorem cdf_gaussianReal_zero_eq_cdf_std {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal 0 v) x = cdf (gaussianReal 0 1) ((√(v : ℝ))⁻¹ * x) := by
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv x, sub_zero, div_eq_inv_mul]

/-- For any positive standard deviation `0 < σ` and `x : ℝ`, the centered Gaussian cumulative
distribution function of variance `σ ^ 2` satisfies
`cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) x = cdf (gaussianReal 0 1) (σ⁻¹ * x)`. -/
theorem cdf_gaussianReal_zero_eq_std {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) x = cdf (gaussianReal 0 1) (σ⁻¹ * x) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hcoe : (v : ℝ) = σ ^ 2 := rfl
  change cdf (gaussianReal 0 v) x = cdf (gaussianReal 0 1) (σ⁻¹ * x)
  rw [cdf_gaussianReal_zero_eq_cdf_std hv x, hcoe, Real.sqrt_sq hσ.le]

/-- Reflection symmetry of a centered nondegenerate Gaussian cumulative distribution function:
for `v : ℝ≥0` with `v ≠ 0` and any `x : ℝ`,
`cdf (gaussianReal 0 v) (-x) + cdf (gaussianReal 0 v) x = 1`. -/
theorem cdf_gaussianReal_zero_neg_add {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal 0 v) (-x) + cdf (gaussianReal 0 v) x = 1 := by
  rw [cdf_gaussianReal_zero_eq_cdf_std hv (-x), cdf_gaussianReal_zero_eq_cdf_std hv x, mul_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-! ### 2. Unstandardized Non-i.i.d. Berry–Esseen Inequalities -/

private lemma rpow_neg_three_halves_eq_inv_sqrt_cube {B : ℝ} (hB : 0 ≤ B) :
    B ^ (-(3 / 2 : ℝ)) = ((√B) ^ 3)⁻¹ := by
  calc
    B ^ (-(3 / 2 : ℝ)) = (B ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hB (3 / 2)
    _ = ((B ^ (1 / 2 : ℝ)) ^ (3 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast (B ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hB]
      norm_num
    _ = ((√B) ^ 3)⁻¹ := by rw [Real.sqrt_eq_rpow]

/-- **Unstandardized non-i.i.d. Berry–Esseen inequality (pointwise `Measure.real` form)**: for
mutually independent centered `P`-a.e. measurable real random variables `X 0, ..., X (n - 1)` on a
probability space `(Ω, P)` with integrable third absolute moments and positive total variance
`v = ⟨∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P, _⟩`, every threshold `x : ℝ` satisfies
`|P.real {ω | ∑ j < n, X j ω ≤ x} - cdf (gaussianReal 0 v) x| ≤
  27 * ((√v) ^ 3)⁻¹ * ∑ j < n, ∫ ω, |X j ω| ^ 3 ∂P`. -/
theorem abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) (x : ℝ) :
    |P.real {ω | ∑ j ∈ Finset.range n, X j ω ≤ x} -
        cdf (gaussianReal 0 ⟨∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P, hB.le⟩) x| ≤
      27 * ((√(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P)) ^ 3)⁻¹ *
        ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P := by
  let v : ℝ≥0 := ⟨∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P, hB.le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp hB.ne'
  have hscale : 0 < (√(v : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hB)
  have hset : {ω | ∑ j ∈ Finset.range n, X j ω ≤ x} =
      {ω | (√(v : ℝ))⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ (√(v : ℝ))⁻¹ * x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mul_le_mul_iff_right₀ hscale]
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX hind hint3 hmean hB
    ((√(v : ℝ))⁻¹ * x)
  rw [hset, cdf_gaussianReal_zero_eq_cdf_std hv x]
  exact hbe.trans_eq (by rw [rpow_neg_three_halves_eq_inv_sqrt_cube hB.le])

/-- **Unstandardized non-i.i.d. Berry–Esseen inequality (pointwise pushforward `cdf` form)**: for
mutually independent centered `P`-a.e. measurable real random variables `X 0, ..., X (n - 1)` on
`(Ω, P)` with integrable third absolute moments and positive total variance
`v = ⟨∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P, _⟩`, every `x : ℝ` satisfies
`|cdf (P.map (fun ω ↦ ∑ j < n, X j ω)) x - cdf (gaussianReal 0 v) x| ≤
  27 * ((√v) ^ 3)⁻¹ * ∑ j < n, ∫ ω, |X j ω| ^ 3 ∂P`. -/
theorem abs_cdf_sum_sub_cdf_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) (x : ℝ) :
    |cdf (P.map (fun ω ↦ ∑ j ∈ Finset.range n, X j ω)) x -
        cdf (gaussianReal 0 ⟨∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P, hB.le⟩) x| ≤
      27 * ((√(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P)) ^ 3)⁻¹ *
        ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P := by
  have hS : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range n, X j ω) P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun j hj ↦ hX j (Finset.mem_range.mp hj)
  rw [Measure.cdf_map P _ hS x]
  exact abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le hX hind hint3 hmean hB x

/-- **Unstandardized non-i.i.d. Berry–Esseen inequality (Kolmogorov `sSup` `Measure.real` form)**:
supremum over `x : ℝ` of
`Papers.arxiv_2105_03706.abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le`. -/
theorem sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | ∑ j ∈ Finset.range n, X j ω ≤ x} -
          cdf (gaussianReal 0 ⟨∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P, hB.le⟩) x|) ≤
      27 * ((√(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P)) ^ 3)⁻¹ *
        ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le hX hind hint3 hmean hB x

/-- **Unstandardized non-i.i.d. Berry–Esseen inequality (Kolmogorov `sSup` pushforward `cdf`
form)**: supremum over `x : ℝ` of
`Papers.arxiv_2105_03706.abs_cdf_sum_sub_cdf_gaussianReal_le`. -/
theorem sSup_abs_cdf_sum_sub_cdf_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |cdf (P.map (fun ω ↦ ∑ j ∈ Finset.range n, X j ω)) x -
          cdf (gaussianReal 0 ⟨∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P, hB.le⟩) x|) ≤
      27 * ((√(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P)) ^ 3)⁻¹ *
        ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_cdf_sum_sub_cdf_gaussianReal_le hX hind hint3 hmean hB x

/-- **Unstandardized non-i.i.d. Berry–Esseen inequality (`Fintype`-indexed pointwise form)**:
for a finite family `X : ι → Ω → ℝ` of mutually independent centered `P`-a.e. measurable real
random variables with integrable third absolute moments and positive total variance
`v = ⟨∑ i, ∫ ω, X i ω ^ 2 ∂P, _⟩`, every `x : ℝ` satisfies
`|P.real {ω | ∑ i, X i ω ≤ x} - cdf (gaussianReal 0 v) x| ≤
  27 * ((√v) ^ 3)⁻¹ * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P`. -/
theorem abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hint3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hB : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂P) (x : ℝ) :
    |P.real {ω | ∑ i, X i ω ≤ x} -
        cdf (gaussianReal 0 ⟨∑ i, ∫ ω, X i ω ^ 2 ∂P, hB.le⟩) x| ≤
      27 * ((√(∑ i, ∫ ω, X i ω ^ 2 ∂P)) ^ 3)⁻¹ * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  classical
  let m : ℕ := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let X' : ℕ → Ω → ℝ := fun j ↦ if hj : j < m then X (e.symm ⟨j, hj⟩) else 0
  have hsum_eq (F : (Ω → ℝ) → ℝ) :
      ∑ j ∈ Finset.range m, F (X' j) = ∑ i, F (X i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ F (X' j))]
    have hfin : ∀ k : Fin m, F (X' k.val) = F (X (e.symm k)) := fun k ↦ by
      dsimp only [X']
      rw [dite_eq_left k.isLt]
    simp_rw [hfin]
    exact e.symm.sum_comp (fun i ↦ F (X i))
  have hX' : ∀ j < m, AEMeasurable (X' j) P := fun j hj ↦ by
    dsimp only [X']; rw [dite_eq_left hj]; exact hX _
  have hint3' : ∀ j < m, Integrable (fun ω ↦ |X' j ω| ^ 3) P := fun j hj ↦ by
    dsimp only [X']; rw [dite_eq_left hj]; exact hint3 _
  have hmean' : ∀ j < m, ∫ ω, X' j ω ∂P = 0 := fun j hj ↦ by
    dsimp only [X']; rw [dite_eq_left hj]; exact hmean _
  have hind' : iIndepFun ((Finset.range m).restrict X') P := by
    let g : Finset.range m → ι := fun j ↦ e.symm ⟨j.1, Finset.mem_range.mp j.2⟩
    have hg : Function.Injective g := fun a b hab ↦
      Subtype.ext (Fin.mk.inj (e.symm.injective hab))
    have hrest : (Finset.range m).restrict X' = fun j ↦ X (g j) := by
      ext ⟨j, hj⟩ ω
      dsimp only [Finset.restrict, X', g]
      rw [dite_eq_left (Finset.mem_range.mp hj)]
    rw [hrest]
    exact hind.precomp hg
  have hvar_eq : (∑ j ∈ Finset.range m, ∫ ω, X' j ω ^ 2 ∂P) = ∑ i, ∫ ω, X i ω ^ 2 ∂P :=
    hsum_eq (fun Y ↦ ∫ ω, Y ω ^ 2 ∂P)
  have hB' : 0 < ∑ j ∈ Finset.range m, ∫ ω, X' j ω ^ 2 ∂P := hvar_eq.symm ▸ hB
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_zero_le hX' hind' hint3' hmean' hB' x
  have hset : {ω | ∑ j ∈ Finset.range m, X' j ω ≤ x} = {ω | ∑ i, X i ω ≤ x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsum_eq (fun Y : Ω → ℝ ↦ Y ω)]
  have hv_eq : (⟨∑ j ∈ Finset.range m, ∫ ω, X' j ω ^ 2 ∂P, hB'.le⟩ : ℝ≥0) =
      ⟨∑ i, ∫ ω, X i ω ^ 2 ∂P, hB.le⟩ := Subtype.ext hvar_eq
  rw [hset, hv_eq, hvar_eq, hsum_eq (fun Y ↦ ∫ ω, |Y ω| ^ 3 ∂P)] at hbe
  exact hbe

/-- **Unstandardized non-i.i.d. Berry–Esseen inequality (`Fintype`-indexed `sSup` `Measure.real`
form)**: supremum over `x : ℝ` of
`Papers.arxiv_2105_03706.abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le`. -/
theorem sSup_abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hint3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hB : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | ∑ i, X i ω ≤ x} -
          cdf (gaussianReal 0 ⟨∑ i, ∫ ω, X i ω ^ 2 ∂P, hB.le⟩) x|) ≤
      27 * ((√(∑ i, ∫ ω, X i ω ^ 2 ∂P)) ^ 3)⁻¹ * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le hX hind hint3 hmean hB x

/-- **Unstandardized non-i.i.d. Berry–Esseen inequality (`Fintype`-indexed `sSup` pushforward `cdf`
form)**: Kolmogorov distance bound between `P.map (fun ω ↦ ∑ i, X i ω)` and `gaussianReal 0 v`. -/
theorem sSup_abs_cdf_fintypeSum_sub_cdf_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hint3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hB : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂P) :
    sSup (Set.range fun x : ℝ ↦
        |cdf (P.map (fun ω ↦ ∑ i, X i ω)) x -
          cdf (gaussianReal 0 ⟨∑ i, ∫ ω, X i ω ^ 2 ∂P, hB.le⟩) x|) ≤
      27 * ((√(∑ i, ∫ ω, X i ω ^ 2 ∂P)) ^ 3)⁻¹ * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  have hS : AEMeasurable (fun ω ↦ ∑ i, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
  simp_rw [Measure.cdf_map P _ hS]
  exact sSup_abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le hX hind hint3 hmean hB

/-! ### 3. Two-Measure CDF Convolution Difference Bounds -/

private lemma abs_cdf_conv_sub_cdf_conv_right_le (μ α β : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] (x : ℝ) :
    |cdf (μ ∗ α) x - cdf (μ ∗ β) x| ≤ sSup (Set.range fun u : ℝ ↦ |cdf α u - cdf β u|) := by
  have hint_α : Integrable (fun y : ℝ ↦ cdf α (x - y)) μ :=
    (Measure.memLp_cdf_comp α (f := fun y : ℝ ↦ x - y) (by fun_prop) 1).integrable le_rfl
  have hint_β : Integrable (fun y : ℝ ↦ cdf β (x - y)) μ :=
    (Measure.memLp_cdf_comp β (f := fun y : ℝ ↦ x - y) (by fun_prop) 1).integrable le_rfl
  rw [Measure.cdf_conv μ α x, Measure.cdf_conv μ β x, ← integral_sub hint_α hint_β,
    ← Real.norm_eq_abs]
  calc
    ‖∫ y, (cdf α (x - y) - cdf β (x - y)) ∂μ‖
        ≤ ∫ y, ‖cdf α (x - y) - cdf β (x - y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, sSup (Set.range fun u : ℝ ↦ |cdf α u - cdf β u|) ∂μ :=
        integral_mono (hint_α.sub hint_β).norm (integrable_const _) fun y ↦ by
          rw [Real.norm_eq_abs]
          exact le_csSup (bddAbove_range_abs_cdf_sub α β) ⟨x - y, rfl⟩
    _ = sSup (Set.range fun u : ℝ ↦ |cdf α u - cdf β u|) := by
        rw [integral_const, probReal_univ, one_smul]

/-- **Two-measure CDF convolution difference inequality (pointwise form)**: for arbitrary Borel
probability measures `μ₁, μ₂, ν₁, ν₂` on `ℝ` and any `x : ℝ`,
`|cdf (μ₁ ∗ μ₂) x - cdf (ν₁ ∗ ν₂) x| ≤
  sSup (Set.range fun u ↦ |cdf μ₁ u - cdf ν₁ u|) +
  sSup (Set.range fun u ↦ |cdf μ₂ u - cdf ν₂ u|)`. -/
theorem abs_cdf_conv_sub_cdf_conv_le (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (x : ℝ) :
    |cdf (μ₁ ∗ μ₂) x - cdf (ν₁ ∗ ν₂) x| ≤
      sSup (Set.range fun u : ℝ ↦ |cdf μ₁ u - cdf ν₁ u|) +
        sSup (Set.range fun u : ℝ ↦ |cdf μ₂ u - cdf ν₂ u|) := by
  calc
    |cdf (μ₁ ∗ μ₂) x - cdf (ν₁ ∗ ν₂) x|
        ≤ |cdf (μ₁ ∗ μ₂) x - cdf (μ₁ ∗ ν₂) x| + |cdf (μ₁ ∗ ν₂) x - cdf (ν₁ ∗ ν₂) x| :=
          abs_sub_le _ _ _
    _ = |cdf (ν₂ ∗ μ₁) x - cdf (ν₂ ∗ ν₁) x| + |cdf (μ₁ ∗ μ₂) x - cdf (μ₁ ∗ ν₂) x| := by
          rw [Measure.conv_comm μ₁ ν₂, Measure.conv_comm ν₁ ν₂, add_comm]
    _ ≤ sSup (Set.range fun u : ℝ ↦ |cdf μ₁ u - cdf ν₁ u|) +
          sSup (Set.range fun u : ℝ ↦ |cdf μ₂ u - cdf ν₂ u|) :=
          add_le_add (abs_cdf_conv_sub_cdf_conv_right_le ν₂ μ₁ ν₁ x)
            (abs_cdf_conv_sub_cdf_conv_right_le μ₁ μ₂ ν₂ x)

/-- **Two-measure CDF convolution difference inequality (Kolmogorov `sSup` form)**: supremum over
`x : ℝ` of `Papers.arxiv_2105_03706.abs_cdf_conv_sub_cdf_conv_le`. -/
theorem sSup_abs_cdf_conv_sub_cdf_conv_le (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    sSup (Set.range fun x : ℝ ↦ |cdf (μ₁ ∗ μ₂) x - cdf (ν₁ ∗ ν₂) x|) ≤
      sSup (Set.range fun u : ℝ ↦ |cdf μ₁ u - cdf ν₁ u|) +
        sSup (Set.range fun u : ℝ ↦ |cdf μ₂ u - cdf ν₂ u|) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_cdf_conv_sub_cdf_conv_le μ₁ μ₂ ν₁ ν₂ x

/-- **Gaussian difference CDF approximation for independent random variables (pointwise form)**:
for independent `P`-a.e. measurable real random variables `Y₁, Y₂ : Ω → ℝ` on `(Ω, P)`, variances
`v₁, v₂ : ℝ≥0`, and any `x : ℝ`,
`|P.real {ω | Y₁ ω - Y₂ ω ≤ x} - cdf (gaussianReal 0 (v₁ + v₂)) x| ≤
  sSup_u |P.real {ω | Y₁ ω ≤ u} - cdf (gaussianReal 0 v₁) u| +
  sSup_u |P.real {ω | -Y₂ ω ≤ u} - cdf (gaussianReal 0 v₂) u|`. -/
theorem abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ P)
    (hind : IndepFun Y₁ Y₂ P) (v₁ v₂ : ℝ≥0) (x : ℝ) :
    |P.real {ω | Y₁ ω - Y₂ ω ≤ x} - cdf (gaussianReal 0 (v₁ + v₂)) x| ≤
      sSup (Set.range fun u : ℝ ↦ |P.real {ω | Y₁ ω ≤ u} - cdf (gaussianReal 0 v₁) u|) +
        sSup (Set.range fun u : ℝ ↦ |P.real {ω | -Y₂ ω ≤ u} - cdf (gaussianReal 0 v₂) u|) := by
  have hY₂_neg : AEMeasurable (fun ω ↦ -Y₂ ω) P := hY₂.neg
  have hprob₁ : IsProbabilityMeasure (P.map Y₁) :=
    (Measure.isProbabilityMeasure_map_iff hY₁).mpr inferInstance
  have hprob₂ : IsProbabilityMeasure (P.map (fun ω ↦ -Y₂ ω)) :=
    (Measure.isProbabilityMeasure_map_iff hY₂_neg).mpr inferInstance
  have hind_neg : IndepFun Y₁ (fun ω ↦ -Y₂ ω) P := hind.comp measurable_id measurable_neg
  have hmap_sub : P.map (fun ω ↦ Y₁ ω - Y₂ ω) = P.map Y₁ ∗ P.map (fun ω ↦ -Y₂ ω) := by
    have hfun : (fun ω ↦ Y₁ ω - Y₂ ω) = Y₁ + (fun ω ↦ -Y₂ ω) :=
      funext fun ω ↦ sub_eq_add_neg (Y₁ ω) (Y₂ ω)
    rw [hfun]
    exact hind_neg.map_add_eq_map_conv_map₀ hY₁ hY₂_neg
  have hgauss : gaussianReal 0 (v₁ + v₂) = gaussianReal 0 v₁ ∗ gaussianReal 0 v₂ := by
    simpa only [zero_add] using
      (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v₁) (v₂ := v₂)).symm
  have hlhs : P.real {ω | Y₁ ω - Y₂ ω ≤ x} = cdf (P.map Y₁ ∗ P.map (fun ω ↦ -Y₂ ω)) x := by
    rw [← hmap_sub, Measure.cdf_map P (fun ω ↦ Y₁ ω - Y₂ ω) (hY₁.sub hY₂) x]
    rfl
  rw [hlhs, hgauss]
  refine (abs_cdf_conv_sub_cdf_conv_le (P.map Y₁) (P.map (fun ω ↦ -Y₂ ω))
    (gaussianReal 0 v₁) (gaussianReal 0 v₂) x).trans_eq ?_
  simp_rw [Measure.cdf_map P Y₁ hY₁, Measure.cdf_map P (fun ω ↦ -Y₂ ω) hY₂_neg]
  rfl

/-- **Gaussian difference CDF approximation for independent random variables (Kolmogorov `sSup`
form)**: supremum over `x : ℝ` of
`Papers.arxiv_2105_03706.abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le`. -/
theorem sSup_abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ P)
    (hind : IndepFun Y₁ Y₂ P) (v₁ v₂ : ℝ≥0) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | Y₁ ω - Y₂ ω ≤ x} - cdf (gaussianReal 0 (v₁ + v₂)) x|) ≤
      sSup (Set.range fun u : ℝ ↦ |P.real {ω | Y₁ ω ≤ u} - cdf (gaussianReal 0 v₁) u|) +
        sSup (Set.range fun u : ℝ ↦ |P.real {ω | -Y₂ ω ≤ u} - cdf (gaussianReal 0 v₂) u|) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le hY₁ hY₂ hind v₁ v₂ x

/-! ### 4. Symmetric Half-Open Interval Mass and Gaussian Density Lower Bounds -/

/-- For any finite measure `P`, `P`-a.e. measurable real observable `W : Ω → ℝ`, and `0 ≤ t`,
`P.real {ω | -t < W ω ∧ W ω ≤ t} = P.real {ω | W ω ≤ t} - P.real {ω | W ω ≤ -t}`. -/
theorem measureReal_neg_lt_and_le_eq_sub
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {W : Ω → ℝ} (hW : AEMeasurable W P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | -t < W ω ∧ W ω ≤ t} = P.real {ω | W ω ≤ t} - P.real {ω | W ω ≤ -t} := by
  have hpre : {ω | -t < W ω ∧ W ω ≤ t} = W ⁻¹' Set.Ioc (-t) t := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hW measurableSet_Ioc, ← Set.Iic_sdiff_Iic,
    measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
    map_measureReal_apply_of_aemeasurable hW measurableSet_Iic,
    map_measureReal_apply_of_aemeasurable hW measurableSet_Iic]
  rfl

/-- **Symmetric centered Gaussian interval lower bound**: for `0 < σ` and `0 ≤ t`, the centered
Gaussian mass of `(-t, t]` satisfies
`2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi)) ≤
  cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) t - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (-t)`. -/
theorem mul_exp_div_le_cdf_gaussianReal_sub_neg {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi)) ≤
      cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) t -
        cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (-t) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hnt : -t ≤ t := by linarith
  have hpt : ∀ x ∈ Set.Ioc (-t) t, gaussianPDFReal 0 v t ≤ gaussianPDFReal 0 v x := fun x hx ↦ by
    rw [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hx_sq : (x - 0) ^ 2 ≤ (t - 0) ^ 2 := by
      rw [sub_zero, sub_zero, sq_le_sq, abs_of_nonneg ht]
      exact abs_le.mpr ⟨hx.1.le, hx.2⟩
    exact div_le_div_of_nonneg_right (neg_le_neg hx_sq) (by positivity)
  have hint_le : (2 * t) * gaussianPDFReal 0 v t ≤
      (gaussianReal 0 v).real (Set.Ioc (-t) t) := by
    calc
      (2 * t) * gaussianPDFReal 0 v t
          = volume.real (Set.Ioc (-t) t) * gaussianPDFReal 0 v t := by
              rw [Real.volume_real_Ioc_of_le hnt, sub_neg_eq_add, two_mul]
      _ = ∫ _ in Set.Ioc (-t) t, gaussianPDFReal 0 v t := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in Set.Ioc (-t) t, gaussianPDFReal 0 v x :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Ioc hpt
      _ = (gaussianReal 0 v).real (Set.Ioc (-t) t) := by
            rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
              ENNReal.toReal_ofReal
                (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ gaussianPDFReal_nonneg 0 v x)]
  rw [← (gaussianReal 0 v).measureReal_Ioc_eq_cdf_sub hnt]
  refine le_trans (le_of_eq ?_) hint_le
  have hcoe : (v : ℝ) = σ ^ 2 := rfl
  rw [gaussianPDFReal_def]
  dsimp only
  rw [hcoe, sub_zero, neg_div,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]
  have hpi_ne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hσ.ne', hpi_ne]

/-- **Kolmogorov-perturbed symmetric interval lower bound**: for any `P`-a.e. measurable real
observable `W : Ω → ℝ` on a probability space `(Ω, P)`, positive scale `0 < σ`, and `0 ≤ t`,
`2 * t * exp (-(t ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π)) -
  2 * sSup_x |P.real {ω | W ω ≤ x} - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) x| ≤
  P.real {ω | -t < W ω ∧ W ω ≤ t}`. -/
theorem mul_exp_div_sub_two_mul_sSup_le_measureReal_neg_lt_and_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : AEMeasurable W P) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi)) -
        2 * sSup (Set.range fun x : ℝ ↦
          |P.real {ω | W ω ≤ x} - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) x|) ≤
      P.real {ω | -t < W ω ∧ W ω ≤ t} := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |P.real {ω | W ω ≤ x} - cdf (gaussianReal 0 v) x|) :=
    ⟨1 + 1, by
      rintro _ ⟨x, rfl⟩
      exact (abs_sub _ _).trans <| add_le_add
        ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_le_one))
        ((abs_of_nonneg (cdf_nonneg _ x)).trans_le (cdf_le_one _ x))⟩
  have h_pos : |P.real {ω | W ω ≤ t} - cdf (gaussianReal 0 v) t| ≤
      sSup (Set.range fun x : ℝ ↦ |P.real {ω | W ω ≤ x} - cdf (gaussianReal 0 v) x|) :=
    le_csSup hbdd ⟨t, rfl⟩
  have h_neg : |P.real {ω | W ω ≤ -t} - cdf (gaussianReal 0 v) (-t)| ≤
      sSup (Set.range fun x : ℝ ↦ |P.real {ω | W ω ≤ x} - cdf (gaussianReal 0 v) x|) :=
    le_csSup hbdd ⟨-t, rfl⟩
  rw [measureReal_neg_lt_and_le_eq_sub P hW ht]
  linarith [mul_exp_div_le_cdf_gaussianReal_sub_neg hσ ht,
    neg_abs_le (P.real {ω | W ω ≤ t} - cdf (gaussianReal 0 v) t),
    le_abs_self (P.real {ω | W ω ≤ -t} - cdf (gaussianReal 0 v) (-t))]

end Papers.arxiv_2105_03706
