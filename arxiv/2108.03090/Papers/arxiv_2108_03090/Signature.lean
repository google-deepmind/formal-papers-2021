module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiebke Bartolomaeus, Youness Boutaib,
   Sandra Nestler, Holger Rauhut, "Path classification by stochastic linear recurrent neural
   networks", arXiv:2108.03090 (v2), https://arxiv.org/abs/2108.03090, DOI:
   https://doi.org/10.1186/s13662-022-03686-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03090.Generalization

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Scaling Limits, Partial Signatures, and Truncated ERM Approximation

Formalization of Sections 4.2 and 4.3 of Bartolomaeus, Boutaib, Nestler, and Rauhut,
*Path classification by stochastic linear recurrent neural networks* (`arXiv:2108.03090v2`):
asymptotic scaling and bias-shift limits (`Section 4.2`), partial signatures `Ŝ(x)_k`, iterated
time-integrals (`Remark 4.3`), information retained by linear RNNs
(`Theorem 4.4`), faithfulness (`Theorem 4.5`), factorial tail decay
(`Lemma 4.7`), and truncated-signature ERM approximation
(`Theorem 4.8`).

## Main declarations

* `Papers.arxiv_2108_03090.tendsto_empiricalRisk_scale_u_b_eq`,
  `tendsto_empiricalRisk_scale_u_b`, `tendsto_empiricalRisk_shift_b`,
  `stochasticLoss_rescale_cov` (Section 4.2).
* `Papers.arxiv_2108_03090.partialSignatureL1`, `partialSignature`, `iteratedSignature`,
  `iteratedSignature_succ_eq` (`Remark 4.3`),
  `injective_partialSignature` (`Theorem 4.5`).
* `Papers.arxiv_2108_03090.rnnMeanL1`, `rnnMeanSeriesTermL1`, `rnnMeanSeriesTerm`,
  `summable_rnnMeanSeriesTermL1`, `summable_rnnMeanSeriesTerm`,
  `rnnMeanL1_eq_tsum_partialSignatureL1`, `rnnMean_eq_tsum_partialSignature`,
  `abs_inner_rnnMeanL1_sub_partialSum_le`,
  `abs_inner_rnnMean_sub_partialSum_le` (`Lemma 4.7`).
* `Papers.arxiv_2108_03090.rnnMean_eq_of_partialSignature_eq`,
  `map_rnnState_eq_of_partialSignature_eq`, `stochasticLoss_eq_of_partialSignature_eq`,
  `empiricalRisk_eq_of_partialSignature_eq`,
  `rnn_determined_by_partialSignature` (`Theorem 4.4`).
* `Papers.arxiv_2108_03090.truncatedEmpiricalRisk`, `exists_truncated_erm_rnn`,
  `empiricalRisk_truncated_erm_sub_le` (`Theorem 4.8`).

## Source correspondence

* `arXiv:2108.03090`
  `Path-classification-by-stochastic-linear-recurrent-neural-networks.tex`
  (`arXiv:2108.03090v2`), Sections 4.2 and 4.3 (`Remark 4.3`, `Theorem 4.4`,
  `Theorem 4.5`, `Lemma 4.7`, `Theorem 4.8`).

## Formalization notes

* Section 4.2 (asymptotic scaling limit as `α → +∞`): if any sample point has zero signed
  margin `v_i (⟨ν_{x_i, u}, ω⟩ + b) = 0`, its expected loss stays `Φ(0) = 1/2` for all `α > 0`,
  so the empirical risk converges to `k / (2m)` where `k` is the count of zero-margin sample
  points, and converges to `0` iff all `m` sample points have strictly positive signed margin
  `0 < v_i (⟨ν_{x_i, u}, ω⟩ + b)` (`tendsto_empiricalRisk_scale_u_b_eq`,
  `tendsto_empiricalRisk_scale_u_b`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2108_03090

/-! ### 1. Asymptotic Scaling & Shift Limits and Rescaling Invariance (Section 4.2) -/

section Asymptotics

/-- Scaling linearity of `rnnMean` in the input weight matrix `u`. -/
lemma rnnMean_smul {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    rnnMean W (α • u) T x = α • rnnMean W u T x := by
  ext i
  simp only [rnnMean_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
    Matrix.mulVec_smul]
  exact intervalIntegral.integral_const_mul α _

/-- Limit of the standard normal CDF `Φ(z)` as `z → -∞`. -/
lemma tendsto_standardGaussianCDF_atBot :
    Tendsto standardGaussianCDF atBot (𝓝 0) := by
  have hrew : standardGaussianCDF = fun z : ℝ ↦ (1 + Real.erf (z / √2)) / 2 :=
    funext fun z ↦ TauCeti.Probability.cdf_gaussianReal_zero_one z
  rw [hrew, show (0 : ℝ) = (1 + (-1)) / 2 by norm_num]
  exact (tendsto_const_nhds.add (Real.tendsto_erf_atBot.comp
    (tendsto_id.atBot_div_const (Real.sqrt_pos.mpr zero_lt_two)))).div_const 2

/-- Exact asymptotic limit of the scaled empirical risk `R̂(H_{α u, ω, α b})` as `α → +∞`
when all sample means have nonnegative margin `0 ≤ v_i (⟨ν_{x_i, u}, ω⟩ + b)` (Section 4.2):
the limit equals `k / (2m)` where `k` is the number of zero-margin sample points
`⟨ν_{x_i, u}, ω⟩ + b = 0`. -/
theorem tendsto_empiricalRisk_scale_u_b_eq {n r d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel)
    (hsep : ∀ i : Fin m, 0 ≤ (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b)) :
    let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪rnnMean W u T (x i), ω⟫ + b = 0
    Tendsto (fun α : ℝ ↦
        empiricalRisk P x v (globalClassifier W (α • u) Sigma hB T hT ω (α * b)))
      atTop (𝓝 ((I₀.card : ℝ) / (2 * m))) := by
  intro I₀
  let s : ℝ := Real.sqrt (ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp)
  have hquad_pos : 0 < ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp :=
    lt_of_le_of_ne ((posSemidef_rnnCov W Sigma hT).dotProduct_mulVec_nonneg ω.ofLp)
      (Ne.symm (mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mpr hker))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hquad_pos
  have hterm_tend (i : Fin m) :
      Tendsto (fun α : ℝ ↦
        stochasticLoss P (globalClassifier W (α • u) Sigma hB T hT ω (α * b) (x i)) (v i))
        atTop (𝓝 (if ⟪rnnMean W u T (x i), ω⟫ + b = 0 then (1 / 2 : ℝ) else 0)) := by
    have hev : ∀ᶠ α : ℝ in atTop,
        stochasticLoss P (globalClassifier W (α • u) Sigma hB T hT ω (α * b) (x i)) (v i) =
          standardGaussianCDF (α * (-(v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b) / s)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α _
      rw [stochasticLoss_globalClassifier_eq W (α • u) Sigma hB hB_cont hT ω (α * b) (x i)
          (v i) hker, rnnMean_smul, real_inner_smul_left]
      congr 1; simp only [s]; ring
    rw [tendsto_congr' hev]
    by_cases hz : ⟪rnnMean W u T (x i), ω⟫ + b = 0
    · simp only [hz, mul_zero, zero_div, ↓reduceIte,
        standardGaussianCDF_zero, tendsto_const_nhds]
    · simp only [hz, ↓reduceIte]
      have hpos_marg : 0 < (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b) :=
        lt_of_le_of_ne (hsep i) (Ne.symm (mul_ne_zero (binaryLabel_ne_zero (v i)) hz))
      have hc_neg : -(v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b) / s < 0 :=
        div_neg_of_neg_of_pos (by linarith) hs_pos
      exact tendsto_standardGaussianCDF_atBot.comp
        (Tendsto.atTop_mul_const_of_neg hc_neg tendsto_id)
  simp_rw [empiricalRisk_eq_sum]
  have hsum_tend := tendsto_finsetSum Finset.univ fun i _ ↦ hterm_tend i
  have hlim_eq :
      (m : ℝ)⁻¹ * (∑ i : Fin m, if ⟪rnnMean W u T (x i), ω⟫ + b = 0 then (1 / 2 : ℝ) else 0) =
      (I₀.card : ℝ) / (2 * m) := by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun i : Fin m ↦
        ⟪rnnMean W u T (x i), ω⟫ + b = 0) = I₀ from rfl,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← hlim_eq]
  exact tendsto_const_nhds.mul hsum_tend

/-- Sharp asymptotic scaling limit (Section 4.2): if every training mean is strictly correctly
classified (`∀ i, 0 < v_i (⟨ν_{x_i, u}, ω⟩ + b)`), then
`lim_{α → +∞} R̂(H_{α u, ω, α b}) = 0`. -/
theorem tendsto_empiricalRisk_scale_u_b {n r d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel)
    (hstrict : ∀ i : Fin m, 0 < (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b)) :
    Tendsto (fun α : ℝ ↦
        empiricalRisk P x v (globalClassifier W (α • u) Sigma hB T hT ω (α * b)))
      atTop (𝓝 0) := by
  have hlim := tendsto_empiricalRisk_scale_u_b_eq W u Sigma hB hB_cont hT ω b hker x v
    fun i ↦ (hstrict i).le
  have hempty : (Finset.univ.filter fun i : Fin m ↦ ⟪rnnMean W u T (x i), ω⟫ + b = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ h0
    have := hstrict i
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  simpa [hempty] using hlim

/-- Asymptotic bias shift limit (Section 4.2): when all training labels are `+1`
(`∀ i, (v i).1 = 1`), for any `u, ω, b₀` with `rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0`,
`lim_{b → +∞} R̂(H_{u, ω, b₀ + b}) = 0`. -/
theorem tendsto_empiricalRisk_shift_b {n r d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ)
    (hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel)
    (hv_pos : ∀ i : Fin m, (v i).1 = 1) :
    Tendsto (fun b : ℝ ↦
        empiricalRisk P x v (globalClassifier W u Sigma hB T hT ω (b₀ + b)))
      atTop (𝓝 0) := by
  let s : ℝ := Real.sqrt (ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp)
  have hquad_pos : 0 < ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp :=
    lt_of_le_of_ne ((posSemidef_rnnCov W Sigma hT).dotProduct_mulVec_nonneg ω.ofLp)
      (Ne.symm (mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mpr hker))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hquad_pos
  have hterm_tend (i : Fin m) :
      Tendsto (fun b : ℝ ↦
        stochasticLoss P (globalClassifier W u Sigma hB T hT ω (b₀ + b) (x i)) (v i))
        atTop (𝓝 0) := by
    have hrew : (fun b : ℝ ↦
        stochasticLoss P (globalClassifier W u Sigma hB T hT ω (b₀ + b) (x i)) (v i)) =
        fun b : ℝ ↦ standardGaussianCDF
          (-(⟪rnnMean W u T (x i), ω⟫ + b₀) / s + b * (-(1 / s))) := by
      ext b
      rw [stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω (b₀ + b) (x i) (v i) hker,
        hv_pos i]
      congr 1; simp only [s]; ring
    rw [hrew]
    refine tendsto_standardGaussianCDF_atBot.comp ?_
    exact tendsto_const_nhds.add_atBot
      (Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hs_pos)) tendsto_id)
  simp_rw [empiricalRisk_eq_sum]
  simpa using tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hterm_tend i)

/-- Scale invariance between parameter amplification `(α u, ω, α b)` and noise reduction
`α⁻¹ • Σ` (`A / α²`) for `α > 0` (Section 4.2). -/
theorem stochasticLoss_rescale_cov {n r d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    {α : ℝ} (hα : 0 < α) (hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0) :
    stochasticLoss P (globalClassifier W (α • u) Sigma hB T hT ω (α * b) x) v =
      stochasticLoss P (globalClassifier W u (α⁻¹ • Sigma) hB T hT ω b x) v := by
  have hcov_eq : rnnCov W (α⁻¹ • Sigma) T = (α⁻¹) ^ 2 • rnnCov W Sigma T := by
    ext i j
    simp only [rnnCov_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hker_inv : rnnCov W (α⁻¹ • Sigma) T *ᵥ ω.ofLp ≠ 0 := by
    rw [hcov_eq, Matrix.smul_mulVec]
    exact smul_ne_zero (pow_ne_zero 2 (inv_ne_zero hα.ne')) hker
  rw [stochasticLoss_globalClassifier_eq W (α • u) Sigma hB hB_cont hT ω (α * b) x v hker,
    stochasticLoss_globalClassifier_eq W u (α⁻¹ • Sigma) hB hB_cont hT ω b x v hker_inv,
    rnnMean_smul, real_inner_smul_left, hcov_eq, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hα.le)]
  congr 1
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp

end Asymptotics

/-! ### 2. Partial Signatures, Iterated Integrals (`Remark 4.3`), and Faithfulness -/

section PartialSignatures

/-- Partial signature coordinate `Ŝ(x)_k = ∫_0^T ((T - s)^k / k!) x(s) ds` for a continuous
path `x : C([0, T], ℝ^r)`. -/
def partialSignature {r : ℕ} (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j : Fin r ↦
    ∫ s in (0 : ℝ)..T, ((T - s) ^ k / (k.factorial : ℝ)) * (pathExtend x s).ofLp j

/-- Definitional coordinate formula for `partialSignature`. -/
@[simp] theorem partialSignature_apply {r : ℕ} (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) (j : Fin r) :
    (partialSignature T x k).ofLp j =
      ∫ s in (0 : ℝ)..T, ((T - s) ^ k / (k.factorial : ℝ)) * (pathExtend x s).ofLp j := rfl

private lemma integrable_kernel_pathExtend {r : ℕ} (T t : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (k : ℕ) (j : Fin r) :
    IntervalIntegrable
      (fun s ↦ ((t - s) ^ k / (k.factorial : ℝ)) * (pathExtend x s).ofLp j) volume 0 t := by
  have hpoly : ContinuousOn (fun s : ℝ ↦ (t - s) ^ k / (k.factorial : ℝ)) (Set.Icc 0 t) :=
    (((continuous_const.sub continuous_id).pow k).div_const _).continuousOn
  have hx : ContinuousOn (fun s ↦ (pathExtend x s).ofLp j) (Set.Icc 0 t) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).comp_continuousOn
      ((continuousOn_pathExtend x).mono (Set.Icc_subset_Icc_right htT))
  exact (hpoly.mul hx).intervalIntegrable_of_Icc ht0

/-- Recursive iterated time-integrals of `pathExtend x`: level `1` is `∫_0^t x(s) ds` and
level `k + 1` integrates level `k` over `[0, t]`. -/
noncomputable def iteratedSignature {r : ℕ} (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin r)
  | 0, _ => 0
  | 1, t => WithLp.toLp 2 fun j : Fin r ↦ ∫ s in (0 : ℝ)..t, (pathExtend x s).ofLp j
  | k + 1, t =>
      WithLp.toLp 2 fun j : Fin r ↦
        ∫ u in (0 : ℝ)..t, (iteratedSignature T x k u).ofLp j

private lemma iteratedSignature_succ_eq_aux {r : ℕ} (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ j : Fin r,
      (iteratedSignature T x (k + 1) t).ofLp j =
        ∫ s in (0 : ℝ)..t, ((t - s) ^ k / (k.factorial : ℝ)) * (pathExtend x s).ofLp j := by
  induction k with
  | zero =>
    intro t _ _ j
    simp [iteratedSignature]
  | succ k ih =>
    intro t ht0 htT j
    have hrew : (iteratedSignature T x (k + 1 + 1) t).ofLp j =
        ∫ u in (0 : ℝ)..t, (iteratedSignature T x (k + 1) u).ofLp j := rfl
    rw [hrew]
    have hcongr : ∀ u ∈ Set.uIcc 0 t,
        (iteratedSignature T x (k + 1) u).ofLp j =
          ∫ s in (0 : ℝ)..u, ((u - s) ^ k / (k.factorial : ℝ)) * (pathExtend x s).ofLp j := by
      intro u hu
      rw [Set.uIcc_of_le ht0] at hu
      exact ih u hu.1 (hu.2.trans htT) j
    rw [intervalIntegral.integral_congr hcongr]
    let g_prod : ℝ × ℝ → ℝ := fun p ↦
      ((p.2 - p.1) ^ k / (k.factorial : ℝ)) * (pathExtend x p.1).ofLp j
    let F : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.1 < p.2} g_prod
    have hcont_g : ContinuousOn g_prod (Set.Icc 0 t ×ˢ Set.Icc 0 t) := by
      refine (((continuous_snd.sub continuous_fst).pow k).div_const _).continuousOn.mul ?_
      exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).comp_continuousOn
        ((continuousOn_pathExtend x).comp continuousOn_fst fun p hp ↦ ⟨hp.1.1, hp.1.2.trans htT⟩)
    have hint_F : Integrable F
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
      rw [Measure.prod_restrict]
      exact ((hcont_g.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    have hlhs : ∀ u ∈ Set.Ioc 0 t,
        ∫ s in (0 : ℝ)..u, ((u - s) ^ k / (k.factorial : ℝ)) * (pathExtend x s).ofLp j =
          ∫ s in Set.Ioc 0 t, F (s, u) := fun u hu ↦ by
      rw [intervalIntegral.integral_of_le hu.1.le,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      have hsub : Set.Ioo (0 : ℝ) u = Set.Ioc 0 t ∩ {s : ℝ | s < u} := by
        ext s
        simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hu.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hsub, ← MeasureTheory.setIntegral_indicator
        (measurableSet_lt measurable_id' measurable_const)]
      rfl
    have hrhs : ∀ s ∈ Set.Ioc 0 t,
        ∫ u in Set.Ioc 0 t, F (s, u) =
          ((t - s) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (pathExtend x s).ofLp j := fun s hs ↦ by
      have hsub : Set.Ioc s t = Set.Ioc 0 t ∩ {u : ℝ | s < u} := by
        ext u
        simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
      have hind : (∫ u in Set.Ioc 0 t, F (s, u)) =
          ∫ u in Set.Ioc s t, ((u - s) ^ k / (k.factorial : ℝ)) * (pathExtend x s).ofLp j := by
        change ∫ u in Set.Ioc 0 t, Set.indicator {u : ℝ | s < u}
            (fun u ↦ ((u - s) ^ k / (k.factorial : ℝ)) * (pathExtend x s).ofLp j) u = _
        rw [MeasureTheory.setIntegral_indicator (measurableSet_lt measurable_const measurable_id'),
          ← hsub]
      rw [hind, ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const]
      congr 1
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y ^ k) s, sub_self, integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero, div_div, Nat.factorial_succ]
      push_cast
      ring
    have hint_F' : Integrable (Function.uncurry fun s u : ℝ ↦ F (s, u))
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := hint_F
    rw [intervalIntegral.integral_of_le ht0,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hlhs,
      ← MeasureTheory.integral_integral_swap hint_F',
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hrhs,
      ← intervalIntegral.integral_of_le ht0]

/-- Iterated integral identity (`Remark 4.3`): for `0 ≤ T`, the `(k + 1)`-fold iterated
time-integral of `x` on `[0, T]` equals `partialSignature T x k`. -/
theorem iteratedSignature_succ_eq {r : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    iteratedSignature T x (k + 1) T = partialSignature T x k := by
  ext j
  exact iteratedSignature_succ_eq_aux T x k T hT le_rfl j

/-- Faithfulness of the partial signature (`Theorem 4.5`): for `T > 0`, the map
`x ↦ (k ↦ Ŝ(x)_k)` is injective on `C([0, T], ℝ^r)`. -/
theorem injective_partialSignature {r : ℕ} {T : ℝ} (hT : 0 < T) :
    Function.Injective (partialSignature (r := r) T) := by
  intro x₁ x₂ hsig
  ext ⟨t, ht0, htT⟩ j
  let h : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun s ↦ (x₁ s).ofLp j - (x₂ s).ofLp j,
      (((continuous_apply j).comp (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).comp
        x₁.continuous).sub
      (((continuous_apply j).comp (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).comp
        x₂.continuous)⟩
  let hExt : ℝ → ℝ := fun s ↦ (pathExtend x₁ s).ofLp j - (pathExtend x₂ s).ofLp j
  have hExt_eq : ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 T), hExt s = h ⟨s, hs⟩ := fun s hs ↦ by
    simp [hExt, h, pathExtend_of_mem _ hs]
  have hExt_cont : ContinuousOn hExt (Set.Icc 0 T) :=
    (((continuous_apply j).comp (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).comp_continuousOn
      (continuousOn_pathExtend x₁)).sub
    (((continuous_apply j).comp (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).comp_continuousOn
      (continuousOn_pathExtend x₂))
  have hpoly_zero : ∀ p : Polynomial ℝ,
      ∫ s in (0 : ℝ)..T, p.eval (T - s) * hExt s = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add, add_mul]
      have hp_int : IntervalIntegrable (fun s ↦ p.eval (T - s) * hExt s) volume 0 T :=
        ((p.continuous.comp (continuous_const.sub continuous_id)).continuousOn.mul
          hExt_cont).intervalIntegrable_of_Icc hT.le
      have hq_int : IntervalIntegrable (fun s ↦ q.eval (T - s) * hExt s) volume 0 T :=
        ((q.continuous.comp (continuous_const.sub continuous_id)).continuousOn.mul
          hExt_cont).intervalIntegrable_of_Icc hT.le
      rw [intervalIntegral.integral_add hp_int hq_int, hp, hq, add_zero]
    | monomial k a =>
      have hk := congrArg (fun f : ℕ → EuclideanSpace ℝ (Fin r) ↦ (f k).ofLp j) hsig
      simp only [partialSignature_apply, hExt] at hk ⊢
      have hint_diff :
          ∫ s in (0 : ℝ)..T, ((T - s) ^ k / (k.factorial : ℝ)) *
            ((pathExtend x₁ s).ofLp j - (pathExtend x₂ s).ofLp j) = 0 := by
        simp_rw [mul_sub]
        rw [intervalIntegral.integral_sub
          (integrable_kernel_pathExtend T T x₁ hT.le le_rfl k j)
          (integrable_kernel_pathExtend T T x₂ hT.le le_rfl k j), hk, sub_self]
      have hscale : (fun s ↦ (Polynomial.monomial k a).eval (T - s) *
          ((pathExtend x₁ s).ofLp j - (pathExtend x₂ s).ofLp j)) =
          fun s ↦ (a * (k.factorial : ℝ)) * (((T - s) ^ k / (k.factorial : ℝ)) *
            ((pathExtend x₁ s).ofLp j - (pathExtend x₂ s).ofLp j)) := by
        ext s
        simp only [Polynomial.eval_monomial]
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
      rw [hscale, intervalIntegral.integral_const_mul, hint_diff, mul_zero]
  have hint_sq_zero : ∫ s in (0 : ℝ)..T, (hExt s) ^ 2 = 0 := by
    have hne_0 : ∫ s in (0 : ℝ)..T, (hExt s) ^ 2 ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let g : C(Set.Icc (0 : ℝ) T, ℝ) :=
        ⟨fun s ↦ h ⟨T - s.1, sub_nonneg.mpr s.2.2, sub_le_self T s.2.1⟩,
          h.continuous.comp (Continuous.subtype_mk
            (continuous_const.sub continuous_subtype_val) _)⟩
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hExt_cont
      have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hT.le))
      let η : ℝ := ε / (T * (M + 1))
      have hη : 0 < η := by positivity
      obtain ⟨q, hq_dist⟩ := exists_polynomial_near_continuousMap 0 T g η hη
      have hq_unif : ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 T), |h ⟨s, hs⟩ - q.eval (T - s)| ≤ η :=
        fun s hs ↦ by
        let s' : Set.Icc (0 : ℝ) T := ⟨T - s, sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
        have hs'_eq : g s' = h ⟨s, hs⟩ := by
          dsimp [g, s']; congr 1; ext; ring
        have hdist_s' := (ContinuousMap.norm_coe_le_norm (q.toContinuousMapOn _ - g) s').trans_lt
          hq_dist
        rw [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply, Real.norm_eq_abs, hs'_eq,
          abs_sub_comm] at hdist_s'
        exact hdist_s'.le
      have hint_diff :
          IntervalIntegrable (fun s ↦ (hExt s - q.eval (T - s)) * hExt s) volume 0 T :=
        ((hExt_cont.sub (q.continuous.comp
          (continuous_const.sub continuous_id)).continuousOn).mul
          hExt_cont).intervalIntegrable_of_Icc hT.le
      have hrew_sq :
          ∫ s in (0 : ℝ)..T, (hExt s) ^ 2 =
            ∫ s in (0 : ℝ)..T, (hExt s - q.eval (T - s)) * hExt s := by
        have hint_p : IntervalIntegrable (fun s ↦ q.eval (T - s) * hExt s) volume 0 T :=
          ((q.continuous.comp (continuous_const.sub continuous_id)).continuousOn.mul
            hExt_cont).intervalIntegrable_of_Icc hT.le
        calc ∫ s in (0 : ℝ)..T, (hExt s) ^ 2
            = ∫ s in (0 : ℝ)..T,
                ((hExt s - q.eval (T - s)) * hExt s + q.eval (T - s) * hExt s) :=
              intervalIntegral.integral_congr fun s _ ↦ by ring
          _ = (∫ s in (0 : ℝ)..T, (hExt s - q.eval (T - s)) * hExt s) +
                ∫ s in (0 : ℝ)..T, q.eval (T - s) * hExt s :=
              intervalIntegral.integral_add hint_diff hint_p
          _ = ∫ s in (0 : ℝ)..T, (hExt s - q.eval (T - s)) * hExt s := by
              rw [hpoly_zero q, add_zero]
      have hpt : ∀ s ∈ Set.Icc 0 T, (hExt s - q.eval (T - s)) * hExt s ≤ η * (M + 1) :=
        fun s hs ↦ by
        calc (hExt s - q.eval (T - s)) * hExt s
            ≤ |(hExt s - q.eval (T - s)) * hExt s| := le_abs_self _
          _ = |hExt s - q.eval (T - s)| * |hExt s| := abs_mul _ _
          _ ≤ η * (M + 1) := by
              refine mul_le_mul ?_ ?_ (abs_nonneg _) hη.le
              · rw [hExt_eq s hs]; exact hq_unif s hs
              · exact (le_add_of_le_of_nonneg (by simpa [Real.norm_eq_abs] using hM s hs)
                  zero_le_one)
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ η * (M + 1)) volume 0 T :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ η * (M + 1))
          (Set.uIcc 0 T)).intervalIntegrable
      rw [hrew_sq]
      refine (intervalIntegral.integral_mono_on hT.le hint_diff hint_c hpt).trans_eq ?_
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, η]
      have hT_ne : T ≠ 0 := hT.ne'
      have hM_ne : M + 1 ≠ 0 := by linarith
      field_simp
    exact le_antisymm hne_0 (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
  have hzero_on : h ⟨t, ht0, htT⟩ = 0 := by
    by_contra hne
    have hpos : 0 < (h ⟨t, ht0, htT⟩) ^ 2 := sq_pos_iff.mpr hne
    have hcont_h : ContinuousOn hExt (Set.Icc 0 T) := hExt_cont
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont_h t ⟨ht0, htT⟩
      (|h ⟨t, ht0, htT⟩| / 2) (half_pos (abs_pos.mpr hne))
    let a : ℝ := max 0 (t - δ / 2)
    let b : ℝ := min T (t + δ / 2)
    have hab : a < b := by
      rw [lt_min_iff, max_lt_iff, max_lt_iff]
      refine ⟨⟨hT, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith
      · linarith
      · linarith
    have ha0 : 0 ≤ a := le_max_left _ _
    have hbT : b ≤ T := min_le_left _ _
    have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha0 hbT
    have hlower : ∀ s ∈ Set.Icc a b, (h ⟨t, ht0, htT⟩) ^ 2 / 4 ≤ (hExt s) ^ 2 :=
      fun s hs ↦ by
      have hsT : s ∈ Set.Icc 0 T := hsub hs
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;>
          linarith [hs.1, hs.2, le_max_right 0 (t - δ / 2), min_le_right T (t + δ / 2)]
      have hclose := hball s hsT hdist
      rw [Real.dist_eq, hExt_eq s hsT, hExt_eq t ⟨ht0, htT⟩] at hclose
      have habs_ge : |h ⟨t, ht0, htT⟩| / 2 ≤ |h ⟨s, hsT⟩| := by
        have htri : |h ⟨t, ht0, htT⟩| ≤ |h ⟨s, hsT⟩ - h ⟨t, ht0, htT⟩| + |h ⟨s, hsT⟩| := by
          calc |h ⟨t, ht0, htT⟩|
              = |-(h ⟨s, hsT⟩ - h ⟨t, ht0, htT⟩) + h ⟨s, hsT⟩| := by ring_nf
            _ ≤ |-(h ⟨s, hsT⟩ - h ⟨t, ht0, htT⟩)| + |h ⟨s, hsT⟩| := abs_add_le _ _
            _ = |h ⟨s, hsT⟩ - h ⟨t, ht0, htT⟩| + |h ⟨s, hsT⟩| := by rw [abs_neg]
        linarith
      calc (h ⟨t, ht0, htT⟩) ^ 2 / 4
          = (|h ⟨t, ht0, htT⟩| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
        _ ≤ |h ⟨s, hsT⟩| ^ 2 := pow_le_pow_left₀ (by positivity) habs_ge 2
        _ = (hExt s) ^ 2 := by rw [hExt_eq s hsT, sq_abs]
    have hint_sq : IntervalIntegrable (fun s ↦ (hExt s) ^ 2) volume 0 T :=
      (hExt_cont.pow 2).intervalIntegrable_of_Icc hT.le
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (h ⟨t, ht0, htT⟩) ^ 2 / 4) volume a b :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (h ⟨t, ht0, htT⟩) ^ 2 / 4)
        (Set.uIcc a b)).intervalIntegrable
    have h0a : IntervalIntegrable (fun s ↦ (hExt s) ^ 2) volume 0 a :=
      hint_sq.mono_set (by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ha0]
        exact Set.Icc_subset_Icc le_rfl (hab.le.trans hbT))
    have hab_int : IntervalIntegrable (fun s ↦ (hExt s) ^ 2) volume a b :=
      hint_sq.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hab.le]; exact hsub)
    have hbT_int : IntervalIntegrable (fun s ↦ (hExt s) ^ 2) volume b T :=
      hint_sq.mono_set (by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hbT]
        exact Set.Icc_subset_Icc (ha0.trans hab.le) le_rfl)
    have hsplit_int :
        (∫ s in (0 : ℝ)..a, (hExt s) ^ 2) + (∫ s in a..b, (hExt s) ^ 2) +
          (∫ s in b..T, (hExt s) ^ 2) = ∫ s in (0 : ℝ)..T, (hExt s) ^ 2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals h0a hab_int,
        intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab_int) hbT_int]
    have hmono : (b - a) * ((h ⟨t, ht0, htT⟩) ^ 2 / 4) ≤ ∫ s in a..b, (hExt s) ^ 2 := by
      refine (intervalIntegral.integral_mono_on hab.le hint_c hab_int hlower).trans_eq' ?_
      simp [smul_eq_mul, mul_div_assoc]
    have hpos_int : 0 < (b - a) * ((h ⟨t, ht0, htT⟩) ^ 2 / 4) :=
      mul_pos (sub_pos.mpr hab) (by positivity)
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..a, (hExt s) ^ 2 :=
      intervalIntegral.integral_nonneg ha0 fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ s in b..T, (hExt s) ^ 2 :=
      intervalIntegral.integral_nonneg hbT fun _ _ ↦ sq_nonneg _
    linarith
  exact sub_eq_zero.mp hzero_on

end PartialSignatures

/-! ### 3. Series Expansion & Factorial Tail Decay (`Lemma 4.7`) -/

section SeriesExpansion

/-- Partial signature coordinate `Ŝ(x)_k = ∫_0^T ((T - s)^k / k!) x(s) ds` for a general
(possibly discontinuous) path `x : ℝ → ℝ^r`. -/
def partialSignatureL1 {r : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin r)) (k : ℕ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j : Fin r ↦
    ∫ s in (0 : ℝ)..T, ((T - s) ^ k / (k.factorial : ℝ)) * (x s).ofLp j

/-- Definitional coordinate formula for `partialSignatureL1`. -/
@[simp] theorem partialSignatureL1_apply {r : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin r))
    (k : ℕ) (j : Fin r) :
    (partialSignatureL1 T x k).ofLp j =
      ∫ s in (0 : ℝ)..T, ((T - s) ^ k / (k.factorial : ℝ)) * (x s).ofLp j := rfl

/-- `partialSignature T x k` agrees definitionally with `partialSignatureL1 T (pathExtend x) k`. -/
theorem partialSignature_eq_partialSignatureL1 {r : ℕ} (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    partialSignature T x k = partialSignatureL1 T (pathExtend x) k := rfl

/-- Deterministic terminal mean `ν_{x, u} = ∫_0^T exp((T - s)(W - I)) u(x(s)) ds` for a general
path `x : ℝ → ℝ^r`. -/
def rnnMeanL1 {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∫ s in (0 : ℝ)..T, (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (x s).ofLp)) i

/-- Definitional coordinate formula for `rnnMeanL1`. -/
@[simp] theorem rnnMeanL1_apply {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    (rnnMeanL1 W u T x).ofLp i =
      ∫ s in (0 : ℝ)..T, (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (x s).ofLp)) i := rfl

/-- `rnnMean W u T x` agrees definitionally with `rnnMeanL1 W u T (pathExtend x)`. -/
theorem rnnMean_eq_rnnMeanL1 {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    rnnMean W u T x = rnnMeanL1 W u T (pathExtend x) := rfl

/-- `k`-th series term `(W - I)^k u Ŝ(x)_k` for a general path `x : ℝ → ℝ^r`. -/
def rnnMeanSeriesTermL1 {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin r)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((W - 1) ^ k *ᵥ (u *ᵥ (partialSignatureL1 T x k).ofLp))

/-- Definitional unfolding lemma for `rnnMeanSeriesTermL1`. -/
theorem rnnMeanSeriesTermL1_def {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin r)) (k : ℕ) :
    rnnMeanSeriesTermL1 W u T x k =
      WithLp.toLp 2 ((W - 1) ^ k *ᵥ (u *ᵥ (partialSignatureL1 T x k).ofLp)) := rfl

@[simp] theorem rnnMeanSeriesTermL1_apply {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin r))
    (k : ℕ) (i : Fin n) :
    (rnnMeanSeriesTermL1 W u T x k).ofLp i =
      ((W - 1) ^ k *ᵥ (u *ᵥ (partialSignatureL1 T x k).ofLp)) i := rfl

/-- `k`-th series term `(W - I)^k u Ŝ(x)_k` in the signature series of `rnnMean W u T x`. -/
def rnnMeanSeriesTerm {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  rnnMeanSeriesTermL1 W u T (pathExtend x) k

/-- Definitional unfolding lemma for `rnnMeanSeriesTerm`. -/
theorem rnnMeanSeriesTerm_def {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    rnnMeanSeriesTerm W u T x k =
      WithLp.toLp 2 ((W - 1) ^ k *ᵥ (u *ᵥ (partialSignature T x k).ofLp)) := rfl

@[simp] theorem rnnMeanSeriesTerm_apply {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) (i : Fin n) :
    (rnnMeanSeriesTerm W u T x k).ofLp i =
      ((W - 1) ^ k *ᵥ (u *ᵥ (partialSignature T x k).ofLp)) i := rfl

private lemma intervalIntegrable_kernel_L1 {r : ℕ} (T : ℝ) (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin r)} (hx : IntervalIntegrable x volume 0 T)
    (k : ℕ) (j : Fin r) :
    IntervalIntegrable
      (fun s ↦ ((T - s) ^ k / (k.factorial : ℝ)) * (x s).ofLp j) volume 0 T := by
  have hpoly : ContinuousOn (fun s : ℝ ↦ (T - s) ^ k / (k.factorial : ℝ)) (Set.Icc 0 T) :=
    (((continuous_const.sub continuous_id).pow k).div_const _).continuousOn
  let coord : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v.ofLp j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hx_j : IntervalIntegrable (fun s ↦ (x s).ofLp j) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (coord.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hx))
  exact hx_j.continuousOn_mul (by rwa [Set.uIcc_of_le hT])

private lemma norm_toLp_integral_le_sig {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i : Fin n, IntervalIntegrable (g i) volume 0 T)
    {B : ℝ → ℝ} (hB_int : IntervalIntegrable B volume 0 T)
    (hpt : ∀ s ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (fun i ↦ g i s)‖ ≤ B s) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ ∫ s in (0 : ℝ)..T, g i s)‖ ≤ ∫ s in (0 : ℝ)..T, B s := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ∫ s in (0 : ℝ)..T, g i s)
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact intervalIntegral.integral_nonneg hT fun s hs ↦ (norm_nonneg _).trans (hpt s hs)
  · let w : EuclideanSpace ℝ (Fin n) := (‖v‖)⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hv_eq : ‖v‖ = ⟪w, v⟫ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div,
        sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hv)]
    have hint_w : IntervalIntegrable (fun s ↦ ∑ i : Fin n, w.ofLp i * g i s) volume 0 T := by
      convert IntervalIntegrable.sum Finset.univ fun i _ ↦ (hg i).const_mul (w.ofLp i) using 1
      ext s; simp [Finset.sum_apply]
    have hv_int : ⟪w, v⟫ = ∫ s in (0 : ℝ)..T, ∑ i : Fin n, w.ofLp i * g i s := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, v]
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hg i).const_mul (w.ofLp i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, ← intervalIntegral.integral_const_mul]
    rw [hv_eq, hv_int]
    refine intervalIntegral.integral_mono_on hT hint_w hB_int fun s hs ↦ ?_
    have hinner : (∑ i : Fin n, w.ofLp i * g i s) = ⟪WithLp.toLp 2 (fun i ↦ g i s), w⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (by simpa [hw_norm] using hpt s hs)

private lemma spectralNorm_pow_le_sig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.spectralNorm (A ^ k) ≤ Matrix.spectralNorm A ^ k := by
  by_cases hk : k = 0
  · subst hk
    rw [pow_zero, pow_zero, Matrix.spectralNorm_eq_l2OpNorm]
    open scoped Matrix.Norms.L2Operator in
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin]
    change ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖
    rw [h1, one_mul]
  · open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_eq_l2OpNorm]
    exact norm_pow_le' A (Nat.pos_of_ne_zero hk)

/-- Euclidean norm bound `‖Ŝ(x)_k‖₂ ≤ (T^k / k!) ∫_0^T ‖x(s)‖₂ ds` for `0 ≤ T` and
`x ∈ L¹([0, T], ℝ^r)`. -/
theorem norm_partialSignatureL1_le {r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin r)} (hx : IntervalIntegrable x volume 0 T) (k : ℕ) :
    ‖partialSignatureL1 T x k‖ ≤
      (T ^ k / (k.factorial : ℝ)) * ∫ s in (0 : ℝ)..T, ‖x s‖ := by
  let g : Fin r → ℝ → ℝ := fun j s ↦
    ((T - s) ^ k / (k.factorial : ℝ)) * (x s).ofLp j
  have hg_int (j : Fin r) : IntervalIntegrable (g j) volume 0 T :=
    intervalIntegrable_kernel_L1 T hT hx k j
  let B : ℝ → ℝ := fun s ↦ (T ^ k / (k.factorial : ℝ)) * ‖x s‖
  have hB_int : IntervalIntegrable B volume 0 T := hx.norm.const_mul (T ^ k / (k.factorial : ℝ))
  have hpt : ∀ s ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (fun j ↦ g j s)‖ ≤ B s := fun s hs ↦ by
    have hsmul : WithLp.toLp 2 (fun j ↦ g j s) =
        ((T - s) ^ k / (k.factorial : ℝ)) • x s := by
      ext j; simp [g]
    have hnn : 0 ≤ (T - s) ^ k / (k.factorial : ℝ) :=
      div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) k) (Nat.cast_nonneg _)
    have hle : (T - s) ^ k / (k.factorial : ℝ) ≤ T ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs.2)
        (sub_le_self T hs.1) k) (Nat.cast_nonneg _)
    rw [hsmul, norm_smul, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  change ‖WithLp.toLp 2 (fun j : Fin r ↦ ∫ s in (0 : ℝ)..T, g j s)‖ ≤ _
  exact (norm_toLp_integral_le_sig hT g hg_int hB_int hpt).trans_eq
    (intervalIntegral.integral_const_mul _ _)

/-- Euclidean norm bound `‖Ŝ(x)_k‖₂ ≤ (T^k / k!) ∫_0^T ‖x(s)‖₂ ds` for continuous `x`. -/
theorem norm_partialSignature_le {r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    ‖partialSignature T x k‖ ≤
      (T ^ k / (k.factorial : ℝ)) * ∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ :=
  norm_partialSignatureL1_le hT (intervalIntegrable_pathExtend x 0 T) k

/-- Norm bound `‖(W - I)^k u Ŝ(x)_k‖₂ ≤ ‖u‖₂ ((‖W - I‖₂ T)^k / k!) ∫_0^T ‖x(s)‖₂ ds` for
`x ∈ L¹([0, T], ℝ^r)`. -/
theorem norm_rnnMeanSeriesTermL1_le {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin r)} (hx : IntervalIntegrable x volume 0 T) (k : ℕ) :
    ‖rnnMeanSeriesTermL1 W u T x k‖ ≤
      Matrix.spectralNorm u * ((Matrix.spectralNorm (W - 1) * T) ^ k / (k.factorial : ℝ)) *
        ∫ s in (0 : ℝ)..T, ‖x s‖ := by
  have h1 : ‖rnnMeanSeriesTermL1 W u T x k‖ ≤
      Matrix.spectralNorm ((W - 1) ^ k) *
        (Matrix.spectralNorm u * ‖partialSignatureL1 T x k‖) :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm ((W - 1) ^ k)
      (WithLp.toLp 2 (u *ᵥ (partialSignatureL1 T x k).ofLp))).trans
      (mul_le_mul_of_nonneg_left
        (Matrix.norm_toEuclideanLin_le_spectralNorm u (partialSignatureL1 T x k))
        (Matrix.spectralNorm_nonneg _))
  have h2 : Matrix.spectralNorm ((W - 1) ^ k) ≤ Matrix.spectralNorm (W - 1) ^ k :=
    spectralNorm_pow_le_sig (W - 1) k
  have h3 := norm_partialSignatureL1_le hT hx k
  calc ‖rnnMeanSeriesTermL1 W u T x k‖
      ≤ Matrix.spectralNorm ((W - 1) ^ k) *
          (Matrix.spectralNorm u * ‖partialSignatureL1 T x k‖) := h1
    _ ≤ Matrix.spectralNorm (W - 1) ^ k *
          (Matrix.spectralNorm u * ((T ^ k / (k.factorial : ℝ)) *
            ∫ s in (0 : ℝ)..T, ‖x s‖)) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (Matrix.spectralNorm_nonneg u))
          (mul_nonneg (Matrix.spectralNorm_nonneg u) (norm_nonneg _))
          (pow_nonneg (Matrix.spectralNorm_nonneg _) k)
    _ = Matrix.spectralNorm u *
          ((Matrix.spectralNorm (W - 1) * T) ^ k / (k.factorial : ℝ)) *
          ∫ s in (0 : ℝ)..T, ‖x s‖ := by
        rw [mul_pow]; ring

/-- Norm bound `‖(W - I)^k u Ŝ(x)_k‖₂ ≤ ‖u‖₂ ((‖W - I‖₂ T)^k / k!) ∫_0^T ‖x(s)‖₂ ds`. -/
theorem norm_rnnMeanSeriesTerm_le {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    ‖rnnMeanSeriesTerm W u T x k‖ ≤
      Matrix.spectralNorm u * ((Matrix.spectralNorm (W - 1) * T) ^ k / (k.factorial : ℝ)) *
        ∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ :=
  norm_rnnMeanSeriesTermL1_le W u hT (intervalIntegrable_pathExtend x 0 T) k

/-- Summability of the signature series `∑_{k=0}^∞ (W - I)^k u Ŝ(x)_k` for
`x ∈ L¹([0, T], ℝ^r)`. -/
theorem summable_rnnMeanSeriesTermL1 {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin r)} (hx : IntervalIntegrable x volume 0 T) :
    Summable (rnnMeanSeriesTermL1 W u T x) := by
  let I_x : ℝ := ∫ s in (0 : ℝ)..T, ‖x s‖
  have hmaj : Summable (fun k : ℕ ↦
      (Matrix.spectralNorm u * I_x) *
        ((Matrix.spectralNorm (W - 1) * T) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (Matrix.spectralNorm (W - 1) * T)).mul_left _
  exact Summable.of_norm_bounded hmaj fun k ↦
    (norm_rnnMeanSeriesTermL1_le W u hT hx k).trans_eq (by ring)

/-- Summability of the signature series `∑_{k=0}^∞ (W - I)^k u Ŝ(x)_k` in `ℝ^n`. -/
theorem summable_rnnMeanSeriesTerm {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    Summable (rnnMeanSeriesTerm W u T x) :=
  summable_rnnMeanSeriesTermL1 W u hT (intervalIntegrable_pathExtend x 0 T)

/-- Exact series expansion `ν_{x, u} = ∑_{k=0}^∞ (W - I)^k u Ŝ(x)_k` (`Lemma 4.7`
setup) for `0 ≤ T` and `x ∈ L¹([0, T], ℝ^r)`. -/
theorem rnnMeanL1_eq_tsum_partialSignatureL1 {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin r)} (hx : IntervalIntegrable x volume 0 T) :
    rnnMeanL1 W u T x = ∑' k : ℕ, rnnMeanSeriesTermL1 W u T x k := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    { toLinearEquiv := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
      continuous_toFun := PiLp.continuous_ofLp 2 _
      continuous_invFun := PiLp.continuous_toLp 2 _ }
  have hx_int_ioc : IntegrableOn x (Set.Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hx
  have hcoord : ∀ i : Fin n,
      (rnnMeanL1 W u T x).ofLp i = ∑' k : ℕ, (rnnMeanSeriesTermL1 W u T x k).ofLp i := by
    intro i
    let W₀ : Matrix (Fin n) (Fin n) ℝ := W - 1
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let h_term : ℕ → ℝ → ℝ := fun k s ↦
      ((T - s) ^ k / (k.factorial : ℝ)) * (W₀ ^ k *ᵥ (u *ᵥ (x s).ofLp)) i
    have hpoint : ∀ s : ℝ,
        (NormedSpace.exp ((T - s) • W₀) *ᵥ (u *ᵥ (x s).ofLp)) i =
          ∑' k : ℕ, h_term k s := fun s ↦ by
      open scoped Matrix.Norms.L2Operator in
      have hexp := congrArg (fun f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ ↦
        f ((T - s) • W₀))
        (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ))
      let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ (M *ᵥ (u *ᵥ (x s).ofLp)) i
            map_add' := fun A B ↦ by simp only [Matrix.add_mulVec, Pi.add_apply]
            map_smul' := fun c A ↦ by
              simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
      have hsum_exp : Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • ((T - s) • W₀) ^ k) := by
        change Summable (fun k : ℕ ↦ fun a b : Fin n ↦
          ((k.factorial : ℝ)⁻¹ • ((T - s) • W₀) ^ k) a b)
        rw [Pi.summable]
        intro a; rw [Pi.summable]; intro b
        refine Summable.of_norm_bounded (Real.summable_pow_div_factorial
            (|T - s| * Matrix.spectralNorm W₀)) fun k ↦ ?_
        let e_b : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single b 1
        have heb_norm : ‖e_b‖ ≤ 1 := by
          by_cases hn : n = 0
          · exact Fin.elim0 (hn ▸ b)
          · simp [e_b]
        have hnorm_ab : |(W₀ ^ k) a b| ≤ Matrix.spectralNorm W₀ ^ k := by
          have hpi := PiLp.norm_apply_le (WithLp.toLp 2 ((W₀ ^ k) *ᵥ e_b.ofLp)) a
          have hcol : (((W₀ ^ k) *ᵥ e_b.ofLp) a) = (W₀ ^ k) a b := by
            simp [e_b, Matrix.mulVec, dotProduct]
          rw [PiLp.toLp_apply, hcol, Real.norm_eq_abs] at hpi
          exact hpi.trans ((Matrix.norm_toEuclideanLin_le_spectralNorm (W₀ ^ k) e_b).trans
            (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) heb_norm |>.trans
              (spectralNorm_pow_le_sig W₀ k)))
        simp only [Real.norm_eq_abs, Matrix.smul_apply, smul_eq_mul, smul_pow]
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          abs_pow, mul_pow, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_ab
          (pow_nonneg (abs_nonneg _) k)) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
          (by ring)
      have hL := L.map_tsum hsum_exp
      change L (NormedSpace.exp ((T - s) • W₀)) = _
      rw [hexp, hL]
      refine tsum_congr fun k ↦ ?_
      change (((k.factorial : ℝ)⁻¹ • ((T - s) • W₀) ^ k) *ᵥ (u *ᵥ (x s).ofLp)) i = h_term k s
      rw [smul_pow, smul_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      simp only [h_term]; ring
    have h_meas : ∀ k : ℕ, AEStronglyMeasurable (h_term k) μ := fun k ↦ by
      have hpoly : Measurable (fun s : ℝ ↦ (T - s) ^ k / (k.factorial : ℝ)) :=
        ((continuous_const.sub continuous_id).pow k).div_const _ |>.measurable
      let lin : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ (W₀ ^ k *ᵥ (u *ᵥ v.ofLp)) i
            map_add' := fun v₁ v₂ ↦ by simp [Matrix.mulVec_add]
            map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul] }
      exact hpoly.aestronglyMeasurable.mul
        (lin.continuous.comp_aestronglyMeasurable hx_int_ioc.aestronglyMeasurable)
    let c_k : ℕ → ℝ := fun k ↦
      (T ^ k / (k.factorial : ℝ)) * (Matrix.spectralNorm W₀ ^ k * Matrix.spectralNorm u)
    have hc_nn : ∀ k : ℕ, 0 ≤ c_k k := fun k ↦
      mul_nonneg (div_nonneg (pow_nonneg hT k) (Nat.cast_nonneg _))
        (mul_nonneg (pow_nonneg (Matrix.spectralNorm_nonneg _) k) (Matrix.spectralNorm_nonneg _))
    have hpt_ae : ∀ k : ℕ, ∀ᵐ s ∂μ, ‖h_term k s‖ ≤ c_k k * ‖x s‖ := by
      intro k
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs ↦ ?_
      have hs_icc : s ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hs
      have hk1 : |(T - s) ^ k / (k.factorial : ℝ)| ≤ T ^ k / (k.factorial : ℝ) := by
        rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hs_icc.2) k) (Nat.cast_nonneg _))]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs_icc.2)
          (sub_le_self T hs_icc.1) k) (Nat.cast_nonneg _)
      have hk2 : |(W₀ ^ k *ᵥ (u *ᵥ (x s).ofLp)) i| ≤
          Matrix.spectralNorm W₀ ^ k * Matrix.spectralNorm u * ‖x s‖ := by
        have hpi := PiLp.norm_apply_le (WithLp.toLp 2 (W₀ ^ k *ᵥ (u *ᵥ (x s).ofLp))) i
        have h1 := (Matrix.norm_toEuclideanLin_le_spectralNorm (W₀ ^ k)
          (WithLp.toLp 2 (u *ᵥ (x s).ofLp))).trans
          (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm u (x s))
            (Matrix.spectralNorm_nonneg _))
        have h2 := mul_le_mul_of_nonneg_right (spectralNorm_pow_le_sig W₀ k)
          (mul_nonneg (Matrix.spectralNorm_nonneg u) (norm_nonneg (x s)))
        simpa only [Real.norm_eq_abs, PiLp.toLp_apply, mul_assoc] using hpi.trans (h1.trans h2)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hk1 hk2 (abs_nonneg _)
        (div_nonneg (pow_nonneg hT k) (Nat.cast_nonneg _))).trans_eq (by simp [c_k]; ring)
    have h_lintegral_ne_top : (∑' k : ℕ, ∫⁻ s, ‖h_term k s‖ₑ ∂μ) ≠ ∞ := by
      let I_x : ℝ := ∫ s in (0 : ℝ)..T, ‖x s‖
      have hIx_nn : 0 ≤ I_x := intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
      have hx_enorm (s : ℝ) : ‖x s‖ₑ = ENNReal.ofReal ‖x s‖ := by
        rw [eNorm_eq_nnNorm, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      have hint_x_enorm : (∫⁻ s, ‖x s‖ₑ ∂μ) = ENNReal.ofReal I_x := by
        have h1 := ofReal_integral_eq_lintegral_ofReal hx_int_ioc.norm
          (ae_of_all _ fun s ↦ norm_nonneg (x s))
        rw [← intervalIntegral.integral_of_le hT] at h1
        exact (lintegral_congr hx_enorm).trans h1.symm
      have hterm_le : ∀ k : ℕ, ∫⁻ s, ‖h_term k s‖ₑ ∂μ ≤ ENNReal.ofReal (c_k k * I_x) := fun k ↦ by
        calc ∫⁻ s, ‖h_term k s‖ₑ ∂μ
            ≤ ∫⁻ s, ENNReal.ofReal (c_k k) * ‖x s‖ₑ ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hpt_ae k] with s hs
              rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, hx_enorm s,
                ← ENNReal.ofReal_mul (hc_nn k)]
              exact ENNReal.ofReal_le_ofReal hs
          _ = ENNReal.ofReal (c_k k) * ∫⁻ s, ‖x s‖ₑ ∂μ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (c_k k * I_x) := by
              rw [hint_x_enorm, ENNReal.ofReal_mul (hc_nn k)]
      have hsumm_c : Summable (fun k : ℕ ↦ c_k k * I_x) := by
        have hrew : (fun k : ℕ ↦ c_k k * I_x) = fun k : ℕ ↦
            (Matrix.spectralNorm u * I_x) *
              ((T * Matrix.spectralNorm W₀) ^ k / (k.factorial : ℝ)) := by
          ext k; simp only [c_k, mul_pow]; ring
        rw [hrew]
        exact (Real.summable_pow_div_factorial (T * Matrix.spectralNorm W₀)).mul_left _
      have hsum_le : (∑' k : ℕ, ∫⁻ s, ‖h_term k s‖ₑ ∂μ) ≤
          ENNReal.ofReal (∑' k : ℕ, c_k k * I_x) :=
        (tsum_le_tsum hterm_le).trans_eq
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hc_nn k) hIx_nn) hsumm_c).symm
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
    have hint_tsum := MeasureTheory.integral_tsum h_meas h_lintegral_ne_top
    simp only [rnnMeanL1_apply]
    rw [intervalIntegral.integral_of_le hT]
    have hcongr : (fun s ↦ (NormedSpace.exp ((T - s) • W₀) *ᵥ (u *ᵥ (x s).ofLp)) i) =
        fun s ↦ ∑' k : ℕ, h_term k s := funext hpoint
    rw [hcongr, hint_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [← intervalIntegral.integral_of_le hT, rnnMeanSeriesTermL1]
    simp only [h_term, W₀]
    have hlin : (fun s ↦ ((T - s) ^ k / (k.factorial : ℝ)) *
        ((W - 1) ^ k *ᵥ (u *ᵥ (x s).ofLp)) i) =
        fun s ↦ ∑ a : Fin n, ∑ b : Fin r, (((W - 1) ^ k) i a * u a b) *
          (((T - s) ^ k / (k.factorial : ℝ)) * (x s).ofLp b) := by
      ext s
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hlin, intervalIntegral.integral_finsetSum]
    · simp only [Matrix.mulVec, dotProduct, partialSignatureL1_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, mul_assoc]
      · intro b _
        exact (intervalIntegrable_kernel_L1 T hT hx k b).const_mul _
    · intro a _
      convert IntervalIntegrable.sum Finset.univ fun b _ ↦
        (intervalIntegrable_kernel_L1 T hT hx k b).const_mul (((W - 1) ^ k) i a * u a b) using 1
      ext s; simp only [Finset.sum_apply]
  have he_eq : e (rnnMeanL1 W u T x) = ∑' k : ℕ, e (rnnMeanSeriesTermL1 W u T x k) := by
    have hsum_e : Summable (fun k : ℕ ↦ e (rnnMeanSeriesTermL1 W u T x k)) :=
      e.toContinuousLinearMap.summable (summable_rnnMeanSeriesTermL1 W u hT hx)
    ext i
    rw [Pi.tsum_apply hsum_e]
    exact hcoord i
  calc rnnMeanL1 W u T x
      = e.symm (e (rnnMeanL1 W u T x)) := (e.symm_apply_apply _).symm
    _ = e.symm (∑' k : ℕ, e (rnnMeanSeriesTermL1 W u T x k)) := by rw [he_eq]
    _ = ∑' k : ℕ, e.symm (e (rnnMeanSeriesTermL1 W u T x k)) :=
        e.symm.toContinuousLinearMap.map_tsum
          (e.toContinuousLinearMap.summable (summable_rnnMeanSeriesTermL1 W u hT hx))
    _ = ∑' k : ℕ, rnnMeanSeriesTermL1 W u T x k := by
        refine tsum_congr fun k ↦ e.symm_apply_apply _

/-- Exact series expansion `ν_{x, u} = ∑_{k=0}^∞ (W - I)^k u Ŝ(x)_k` (`Lemma 4.7`
setup) for `0 ≤ T` and continuous `x`. -/
theorem rnnMean_eq_tsum_partialSignature {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    rnnMean W u T x = ∑' k : ℕ, rnnMeanSeriesTerm W u T x k :=
  rnnMeanL1_eq_tsum_partialSignatureL1 W u hT (intervalIntegrable_pathExtend x 0 T)

private lemma pow_div_factorial_tail_le {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (∑' m : ℕ, a ^ (m + (N + 1)) / ((m + (N + 1)).factorial : ℝ)) ≤
      (a ^ (N + 1) / ((N + 1).factorial : ℝ)) * Real.exp a := by
  have hsumm_lhs : Summable (fun m : ℕ ↦ a ^ (m + (N + 1)) / ((m + (N + 1)).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial a).comp_injective (add_left_injective (N + 1))
  have hsumm_rhs : Summable (fun m : ℕ ↦
      (a ^ (N + 1) / ((N + 1).factorial : ℝ)) * (a ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial a).mul_left _
  have hterm : ∀ m : ℕ,
      a ^ (m + (N + 1)) / ((m + (N + 1)).factorial : ℝ) ≤
        (a ^ (N + 1) / ((N + 1).factorial : ℝ)) * (a ^ m / (m.factorial : ℝ)) := fun m ↦ by
    have hch : 1 ≤ (m + (N + 1)).choose (N + 1) :=
      Nat.choose_pos (Nat.le_add_left (N + 1) m)
    have hmul : (N + 1).factorial * m.factorial ≤
        (m + (N + 1)).choose (N + 1) * ((N + 1).factorial * m.factorial) :=
      Nat.le_mul_of_pos_left _ hch
    have hch_eq := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (N + 1) m)
    rw [Nat.add_sub_cancel] at hch_eq
    rw [← mul_assoc, hch_eq] at hmul
    have hfac : ((N + 1).factorial : ℝ) * (m.factorial : ℝ) ≤ ((m + (N + 1)).factorial : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.add_comm m (N + 1)] at hfac
    rw [Nat.add_comm m (N + 1), pow_add, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg ha _) (pow_nonneg ha _))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))) hfac
  refine (Summable.tsum_le_tsum hterm hsumm_lhs hsumm_rhs).trans_eq ?_
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
  congr 1
  exact (congrArg (fun f : ℝ → ℝ ↦ f a) (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))).symm

private lemma mul_five_rearrange (a b c d e : ℝ) :
    a * ((b * c) * (d * e)) = a * b * d * e * c := by ring

/-- Factorial tail decay of the signature series (`Lemma 4.7`) for any
integrable path `x ∈ L¹([0, T], ℝ^r)`, `0 ≤ T`, and truncation order `N : ℕ`:
$$\left|\langle \omega, \nu_{x, u}\rangle -
    \sum_{k=0}^N \langle \omega, (W - I)^k u \widehat{S}(x)_k\rangle\right|
  \le \|\omega\|_2 \|u\|_2 \frac{(\|W - I\|_2 T)^{N+1}}{(N+1)!} e^{\|W - I\|_2 T}
    \int_0^T \|x(s)\|_2\,\mathrm{d}s.$$ -/
theorem abs_inner_rnnMeanL1_sub_partialSum_le {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n))
    {x : ℝ → EuclideanSpace ℝ (Fin r)} (hx : IntervalIntegrable x volume 0 T) (N : ℕ) :
    |⟪ω, rnnMeanL1 W u T x⟫ - ∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTermL1 W u T x k⟫| ≤
      ‖ω‖ * Matrix.spectralNorm u *
        ((Matrix.spectralNorm (W - 1) * T) ^ (N + 1) / ((N + 1).factorial : ℝ)) *
        Real.exp (Matrix.spectralNorm (W - 1) * T) *
        ∫ s in (0 : ℝ)..T, ‖x s‖ := by
  have hsumm := summable_rnnMeanSeriesTermL1 W u hT hx
  have hsplit := hsumm.sum_add_tsum_nat_add (N + 1)
  have htail : rnnMeanL1 W u T x -
      ∑ k ∈ Finset.range (N + 1), rnnMeanSeriesTermL1 W u T x k =
      ∑' m : ℕ, rnnMeanSeriesTermL1 W u T x (m + (N + 1)) := by
    rw [rnnMeanL1_eq_tsum_partialSignatureL1 W u hT hx, ← hsplit, add_sub_cancel_left]
  have hlin_sum : ⟪ω, rnnMeanL1 W u T x⟫ -
      ∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTermL1 W u T x k⟫ =
      ⟪ω, rnnMeanL1 W u T x - ∑ k ∈ Finset.range (N + 1), rnnMeanSeriesTermL1 W u T x k⟫ := by
    rw [inner_sub_right, inner_sum]
  rw [hlin_sum, htail]
  have hsumm_shift : Summable (fun m : ℕ ↦ rnnMeanSeriesTermL1 W u T x (m + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr hsumm
  have hsumm_maj : Summable (fun m : ℕ ↦
      (Matrix.spectralNorm u * ∫ s in (0 : ℝ)..T, ‖x s‖) *
        ((Matrix.spectralNorm (W - 1) * T) ^ (m + (N + 1)) / ((m + (N + 1)).factorial : ℝ))) :=
    ((Real.summable_pow_div_factorial (Matrix.spectralNorm (W - 1) * T)).comp_injective
      (add_left_injective (N + 1))).mul_left _
  have hterm_maj : ∀ m : ℕ,
      ‖rnnMeanSeriesTermL1 W u T x (m + (N + 1))‖ ≤
        (Matrix.spectralNorm u * ∫ s in (0 : ℝ)..T, ‖x s‖) *
          ((Matrix.spectralNorm (W - 1) * T) ^ (m + (N + 1)) /
            ((m + (N + 1)).factorial : ℝ)) := fun m ↦
    (norm_rnnMeanSeriesTermL1_le W u hT hx (m + (N + 1))).trans_eq (mul_right_comm _ _ _)
  have htsum1 :
      (∑' m : ℕ, ‖rnnMeanSeriesTermL1 W u T x (m + (N + 1))‖) ≤
        (Matrix.spectralNorm u * ∫ s in (0 : ℝ)..T, ‖x s‖) *
          ∑' m : ℕ, (Matrix.spectralNorm (W - 1) * T) ^ (m + (N + 1)) /
            ((m + (N + 1)).factorial : ℝ) := by
    refine (Summable.tsum_le_tsum hterm_maj hsumm_shift.norm hsumm_maj).trans_eq ?_
    exact tsum_mul_left
  have htsum2 :
      (∑' m : ℕ, ‖rnnMeanSeriesTermL1 W u T x (m + (N + 1))‖) ≤
        (Matrix.spectralNorm u * ∫ s in (0 : ℝ)..T, ‖x s‖) *
          (((Matrix.spectralNorm (W - 1) * T) ^ (N + 1) / ((N + 1).factorial : ℝ)) *
            Real.exp (Matrix.spectralNorm (W - 1) * T)) :=
    htsum1.trans (mul_le_mul_of_nonneg_left
      (pow_div_factorial_tail_le (mul_nonneg (Matrix.spectralNorm_nonneg _) hT) N)
      (mul_nonneg (Matrix.spectralNorm_nonneg u)
        (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)))
  have h1 : |⟪ω, ∑' m : ℕ, rnnMeanSeriesTermL1 W u T x (m + (N + 1))⟫| ≤
      ‖ω‖ * ‖∑' m : ℕ, rnnMeanSeriesTermL1 W u T x (m + (N + 1))‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖∑' m : ℕ, rnnMeanSeriesTermL1 W u T x (m + (N + 1))‖ ≤
      ∑' m : ℕ, ‖rnnMeanSeriesTermL1 W u T x (m + (N + 1))‖ :=
    norm_tsum_le_tsum_norm hsumm_shift.norm
  have h12 : |⟪ω, ∑' m : ℕ, rnnMeanSeriesTermL1 W u T x (m + (N + 1))⟫| ≤
      ‖ω‖ * ∑' m : ℕ, ‖rnnMeanSeriesTermL1 W u T x (m + (N + 1))‖ :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg ω))
  have h13 : |⟪ω, ∑' m : ℕ, rnnMeanSeriesTermL1 W u T x (m + (N + 1))⟫| ≤
      ‖ω‖ * ((Matrix.spectralNorm u * ∫ s in (0 : ℝ)..T, ‖x s‖) *
        (((Matrix.spectralNorm (W - 1) * T) ^ (N + 1) / ((N + 1).factorial : ℝ)) *
          Real.exp (Matrix.spectralNorm (W - 1) * T))) :=
    h12.trans (mul_le_mul_of_nonneg_left htsum2 (norm_nonneg ω))
  exact h13.trans_eq (mul_five_rearrange _ _ _ _ _)

/-- Continuous-path specialization of `abs_inner_rnnMeanL1_sub_partialSum_le`
(`Lemma 4.7`). -/
theorem abs_inner_rnnMean_sub_partialSum_le {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n))
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (N : ℕ) :
    |⟪ω, rnnMean W u T x⟫ - ∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T x k⟫| ≤
      ‖ω‖ * Matrix.spectralNorm u *
        ((Matrix.spectralNorm (W - 1) * T) ^ (N + 1) / ((N + 1).factorial : ℝ)) *
        Real.exp (Matrix.spectralNorm (W - 1) * T) *
        ∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ :=
  abs_inner_rnnMeanL1_sub_partialSum_le W u hT ω (intervalIntegrable_pathExtend x 0 T) N

end SeriesExpansion

/-! ### 4. Information Retained by Linear RNNs (`Theorem 4.4`) -/

section RNNInformation

/-- Uniqueness of the terminal mean `rnnMean W u T x` from `partialSignature T x`
(`Theorem 4.4`): if `0 ≤ T` and `partialSignature T x₁ = partialSignature T x₂`,
then `rnnMean W u T x₁ = rnnMean W u T x₂`. -/
theorem rnnMean_eq_of_partialSignature_eq {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x₁ x₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))}
    (hsig : partialSignature T x₁ = partialSignature T x₂) :
    rnnMean W u T x₁ = rnnMean W u T x₂ := by
  rw [rnnMean_eq_tsum_partialSignature W u hT x₁, rnnMean_eq_tsum_partialSignature W u hT x₂]
  refine tsum_congr fun k ↦ ?_
  ext i
  simp only [rnnMeanSeriesTerm_apply, hsig]

/-- Uniqueness of the terminal state law `Measure.map (rnnState W u Sigma hB T x ⟨T, hT⟩) P`
from `partialSignature T x` (`Theorem 4.4`). -/
theorem map_rnnState_eq_of_partialSignature_eq {n r d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T)
    {x₁ x₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))}
    (hsig : partialSignature T x₁ = partialSignature T x₂) :
    Measure.map (rnnState W u Sigma hB T x₁ ⟨T, hT⟩) P =
      Measure.map (rnnState W u Sigma hB T x₂ ⟨T, hT⟩) P := by
  rw [(hasLaw_rnnState_terminal W u Sigma hB hB_cont hT x₁).map_eq,
    (hasLaw_rnnState_terminal W u Sigma hB hB_cont hT x₂).map_eq,
    rnnMean_eq_of_partialSignature_eq W u hT hsig]

/-- Uniqueness of the expected binary loss `stochasticLoss` from `partialSignature T x`
(`Theorem 4.4`), holding unconditionally both outside and inside `Ker A`. -/
theorem stochasticLoss_eq_of_partialSignature_eq {n r d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    {x₁ x₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))} (v : BinaryLabel)
    (hsig : partialSignature T x₁ = partialSignature T x₂) :
    stochasticLoss P (globalClassifier W u Sigma hB T hT ω b x₁) v =
      stochasticLoss P (globalClassifier W u Sigma hB T hT ω b x₂) v := by
  have hmean := rnnMean_eq_of_partialSignature_eq W u hT hsig
  by_cases hker : rnnCov W Sigma T *ᵥ ω.ofLp = 0
  · rw [stochasticLoss_globalClassifier_of_mem_ker W u Sigma hB hB_cont hT ω b x₁ v hker,
      stochasticLoss_globalClassifier_of_mem_ker W u Sigma hB hB_cont hT ω b x₂ v hker, hmean]
  · rw [stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b x₁ v hker,
      stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b x₂ v hker, hmean]

/-- Uniqueness of the empirical risk `empiricalRisk` across samples with identical partial
signatures (`Theorem 4.4`). -/
theorem empiricalRisk_eq_of_partialSignature_eq {n r d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    {x₁ x₂ : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))} (v : Fin m → BinaryLabel)
    (hsig : ∀ i : Fin m, partialSignature T (x₁ i) = partialSignature T (x₂ i)) :
    empiricalRisk P x₁ v (globalClassifier W u Sigma hB T hT ω b) =
      empiricalRisk P x₂ v (globalClassifier W u Sigma hB T hT ω b) := by
  rw [empiricalRisk_eq_sum, empiricalRisk_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    stochasticLoss_eq_of_partialSignature_eq W u Sigma hB hB_cont hT ω b (v i) (hsig i)

/-- Information retained by continuous-time stochastic linear RNNs (`Theorem 4.4`):
both during training (empirical risk over any sample) and classification (terminal Gaussian state
law, expected 0-1 loss, and predicted label distribution), the RNN depends on the input paths
`x` solely through their partial signatures `partialSignature T x`. -/
theorem rnn_determined_by_partialSignature {n r d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) :
    (∀ (u : Matrix (Fin n) (Fin r) ℝ)
      (x₁ x₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))),
      partialSignature T x₁ = partialSignature T x₂ →
      rnnMean W u T x₁ = rnnMean W u T x₂ ∧
      Measure.map (rnnState W u Sigma hB T x₁ ⟨T, hT⟩) P =
        Measure.map (rnnState W u Sigma hB T x₂ ⟨T, hT⟩) P) ∧
    (∀ (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
      (x₁ x₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))),
      partialSignature T x₁ = partialSignature T x₂ →
      Measure.map (globalClassifier W u Sigma hB T hT ω b x₁) P =
        Measure.map (globalClassifier W u Sigma hB T hT ω b x₂) P) ∧
    (∀ (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
      (x₁ x₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel),
      partialSignature T x₁ = partialSignature T x₂ →
      stochasticLoss P (globalClassifier W u Sigma hB T hT ω b x₁) v =
        stochasticLoss P (globalClassifier W u Sigma hB T hT ω b x₂) v) ∧
    (∀ (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
      (x₁ x₂ : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
      (v : Fin m → BinaryLabel),
      (∀ i : Fin m, partialSignature T (x₁ i) = partialSignature T (x₂ i)) →
      empiricalRisk P x₁ v (globalClassifier W u Sigma hB T hT ω b) =
        empiricalRisk P x₂ v (globalClassifier W u Sigma hB T hT ω b)) := by
  refine ⟨fun u x₁ x₂ hsig ↦
    ⟨rnnMean_eq_of_partialSignature_eq W u hT hsig,
      map_rnnState_eq_of_partialSignature_eq W u Sigma hB hB_cont hT hsig⟩,
    fun u ω b x₁ x₂ hsig ↦ ?_,
    fun u ω b x₁ x₂ v hsig ↦
      stochasticLoss_eq_of_partialSignature_eq W u Sigma hB hB_cont hT ω b v hsig,
    fun u ω b x₁ x₂ v hsig ↦
      empiricalRisk_eq_of_partialSignature_eq W u Sigma hB hB_cont hT ω b v hsig⟩
  have h1 : globalClassifier W u Sigma hB T hT ω b x₁ =
      hyperplaneClassifier ω b ∘ rnnState W u Sigma hB T x₁ ⟨T, hT⟩ := by
    ext ω_p; simp [globalClassifier_apply]
  have h2 : globalClassifier W u Sigma hB T hT ω b x₂ =
      hyperplaneClassifier ω b ∘ rnnState W u Sigma hB T x₂ ⟨T, hT⟩ := by
    ext ω_p; simp [globalClassifier_apply]
  rw [h1, h2,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_hyperplaneClassifier ω b).aemeasurable
      (hasLaw_rnnState_terminal W u Sigma hB hB_cont hT x₁).aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_hyperplaneClassifier ω b).aemeasurable
      (hasLaw_rnnState_terminal W u Sigma hB hB_cont hT x₂).aemeasurable,
    map_rnnState_eq_of_partialSignature_eq W u Sigma hB hB_cont hT hsig]

end RNNInformation

/-! ### 5. Truncated Signature ERM Approximation (`Theorem 4.8`) -/

section TruncatedSignatureERM

/-- Truncated signature empirical risk `R̂^N_{(X, V)}(H_{u, ω, b})` (`Theorem 4.8`)
obtained by truncating the series expansion of `⟨ν_{x_i, u}, ω⟩` at order `N`. -/
def truncatedEmpiricalRisk {n r m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (N : ℕ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel)
    (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, standardGaussianCDF
    (-(v i).1 * ((∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T (x i) k⟫ + b) /
      Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)))

/-- Definitional unfolding lemma for `truncatedEmpiricalRisk`. -/
theorem truncatedEmpiricalRisk_def {n r m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (N : ℕ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel)
    (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    truncatedEmpiricalRisk W A T N x v u ω b =
      (m : ℝ)⁻¹ * ∑ i : Fin m, standardGaussianCDF
        (-(v i).1 * ((∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T (x i) k⟫ + b) /
          Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))) := rfl

private lemma continuous_rnnMeanSeriesTerm_u {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (k : ℕ) :
    Continuous (fun u : Matrix (Fin n) (Fin r) ℝ ↦ rnnMeanSeriesTerm W u T x k) := by
  let L : Matrix (Fin n) (Fin r) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u ↦ rnnMeanSeriesTerm W u T x k
      map_add' := fun u₁ u₂ ↦ by
        ext i
        simp only [rnnMeanSeriesTerm_apply, WithLp.ofLp_add, Pi.add_apply, Matrix.add_mulVec,
          Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        ext i
        simp only [rnnMeanSeriesTerm_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Matrix.smul_mulVec, Matrix.mulVec_smul, RingHom.id_apply] }
  exact LinearMap.continuous_of_finiteDimensional L

private lemma continuous_quadForm_sig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun ω : EuclideanSpace ℝ (Fin n) ↦ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) := by
  have hrew : (fun ω : EuclideanSpace ℝ (Fin n) ↦ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) =
      fun ω ↦ ∑ i : Fin n, ω.ofLp i * ∑ j : Fin n, A i j * ω.ofLp j := by
    ext ω; simp [dotProduct, Matrix.mulVec]
  rw [hrew]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hcoord : ∀ k : Fin n, Continuous (fun ω : EuclideanSpace ℝ (Fin n) ↦ ω.ofLp k) :=
    fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)
  exact (hcoord i).mul (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (hcoord j))

private lemma continuous_standardGaussianCDF_sig : Continuous standardGaussianCDF :=
  continuous_iff_continuousAt.mpr fun z ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt

/-- Existence of a minimizer `(u_bar, ω_bar, b_bar) ∈ rnnParamSet n r Θ Λ` for the
`N`-truncated empirical risk `truncatedEmpiricalRisk W A T N x v`
(`Theorem 4.8`). -/
theorem exists_truncated_erm_rnn {n r m : ℕ} [NeZero n]
    (W : Matrix (Fin n) (Fin n) ℝ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (T : ℝ) (N : ℕ) {Θ Λ : ℝ} (hΘ : 0 ≤ Θ) (hΛ : 0 ≤ Λ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel) :
    ∃ p_bar ∈ rnnParamSet n r Θ Λ, ∀ p ∈ rnnParamSet n r Θ Λ,
      truncatedEmpiricalRisk W A T N x v p_bar.1 p_bar.2.1 p_bar.2.2 ≤
        truncatedEmpiricalRisk W A T N x v p.1 p.2.1 p.2.2 := by
  let F : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    truncatedEmpiricalRisk W A T N x v p.1 p.2.1 p.2.2
  have hlam_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hF_cont : ContinuousOn F (rnnParamSet n r Θ Λ) := by
    simp only [F, truncatedEmpiricalRisk_def]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuous_standardGaussianCDF_sig.comp_continuousOn (continuousOn_const.mul
        (ContinuousOn.div ?_ ?_ ?_)))
    · refine (continuous_finsetSum (Finset.range (N + 1)) fun k _ ↦
        (continuous_fst.comp continuous_snd).inner
          ((continuous_rnnMeanSeriesTerm_u W T (x i) k).comp continuous_fst)).add
        (continuous_snd.comp continuous_snd) |>.continuousOn
    · exact ((continuous_quadForm_sig A).comp
        (continuous_fst.comp continuous_snd)).sqrt.continuousOn
    · rintro ⟨_, ω, _⟩ hp
      rw [mem_rnnParamSet] at hp
      have hquad : hA.isHermitian.minEigenvalue ≤ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := by
        have h1 : ω.ofLp ⬝ᵥ ω.ofLp = 1 := by
          have hsq : ‖ω‖ ^ 2 = 1 := by rw [hp.1, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
        simpa [h1] using hA.isHermitian.minEigenvalue_mul_dotProduct_le ω.ofLp
      exact (Real.sqrt_pos.mpr (hlam_pos.trans_le hquad)).ne'
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have hne : (rnnParamSet n r Θ Λ).Nonempty :=
    ⟨⟨0, e0, 0⟩, mem_rnnParamSet.mpr ⟨by simp [e0], by simpa using hΘ,
      by simp [Matrix.spectralNorm_zero, hΛ]⟩⟩
  exact (isCompact_rnnParamSet n r Θ Λ).exists_isMinOn hne hF_cont

/-- Approximation error bound for truncated-signature empirical risk minimization
(`Theorem 4.8`): for `0 ≤ T`, positive-definite covariance `A = rnnCov W Sigma T`
(`0 < n`), nonnegative bounds `0 ≤ Λ`, `0 ≤ R`, and training paths `x i ∈ pathL1Ball r T R`,
if `p₀ = (u₀, ω₀, b₀) ∈ rnnParamSet n r Θ Λ` minimizes `empiricalRisk` and
`p_bar = (u_bar, ω_bar, b_bar) ∈ rnnParamSet n r Θ Λ` minimizes `truncatedEmpiricalRisk` at
order `N`, then
$$0 \le \widehat{R}_{(X, V)}(H_{\bar{u}, \bar{\omega}, \bar{b}}) -
    \widehat{R}_{(X, V)}(H_{u_0, \omega_0, b_0}) \le
  \Lambda R e^{\|W - I\| T} \sqrt{\frac{2}{\lambda_{\min}(A)\pi}}
    \frac{(\|W - I\| T)^{N+1}}{(N+1)!}.$$ -/
theorem empiricalRisk_truncated_erm_sub_le {n r d m : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    {Θ Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (N : ℕ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    (hx : ∀ i : Fin m, x i ∈ pathL1Ball r T R) (v : Fin m → BinaryLabel)
    {p₀ p_bar : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hp₀ : p₀ ∈ rnnParamSet n r Θ Λ)
    (hp₀_min : ∀ p ∈ rnnParamSet n r Θ Λ,
      empiricalRisk P x v (globalClassifier W p₀.1 Sigma hB T hT p₀.2.1 p₀.2.2) ≤
        empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2))
    (hp_bar : p_bar ∈ rnnParamSet n r Θ Λ)
    (hp_bar_min : ∀ p ∈ rnnParamSet n r Θ Λ,
      truncatedEmpiricalRisk W (rnnCov W Sigma T) T N x v p_bar.1 p_bar.2.1 p_bar.2.2 ≤
        truncatedEmpiricalRisk W (rnnCov W Sigma T) T N x v p.1 p.2.1 p.2.2) :
    0 ≤ empiricalRisk P x v
          (globalClassifier W p_bar.1 Sigma hB T hT p_bar.2.1 p_bar.2.2) -
        empiricalRisk P x v
          (globalClassifier W p₀.1 Sigma hB T hT p₀.2.1 p₀.2.2) ∧
    empiricalRisk P x v
          (globalClassifier W p_bar.1 Sigma hB T hT p_bar.2.1 p_bar.2.2) -
        empiricalRisk P x v
          (globalClassifier W p₀.1 Sigma hB T hT p₀.2.1 p₀.2.2) ≤
      Λ * R * Real.exp (Matrix.spectralNorm (W - 1) * T) *
        Real.sqrt (2 / (hA.isHermitian.minEigenvalue * Real.pi)) *
        ((Matrix.spectralNorm (W - 1) * T) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
  let A : Matrix (Fin n) (Fin n) ℝ := rnnCov W Sigma T
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam_pos : 0 < lamMin := hA.minEigenvalue_pos
  let tail : ℝ := (Matrix.spectralNorm (W - 1) * T) ^ (N + 1) / ((N + 1).factorial : ℝ)
  have htail_nn : 0 ≤ tail :=
    div_nonneg (pow_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) hT) _) (Nat.cast_nonneg _)
  let err : ℝ := (Real.sqrt (2 * Real.pi * lamMin))⁻¹ *
    (Λ * R * Real.exp (Matrix.spectralNorm (W - 1) * T) * tail)
  have herr_nn : 0 ≤ err := by positivity
  have happrox : ∀ p ∈ rnnParamSet n r Θ Λ,
      |empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2) -
        truncatedEmpiricalRisk W A T N x v p.1 p.2.1 p.2.2| ≤ err := by
    rintro ⟨u, ω, b⟩ hp
    rw [mem_rnnParamSet] at hp; rcases hp with ⟨hω1, _, huΛ⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [empiricalRisk_eq_sum, truncatedEmpiricalRisk_def, herr_nn]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hquad_ge : lamMin ≤ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := by
      have h1 : ω.ofLp ⬝ᵥ ω.ofLp = 1 := by
        have hsq : ‖ω‖ ^ 2 = 1 := by rw [hω1, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
      simpa [lamMin, h1] using hA.isHermitian.minEigenvalue_mul_dotProduct_le ω.ofLp
    have hs_ge : Real.sqrt lamMin ≤ Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) := Real.sqrt_le_sqrt hquad_ge
    have hs_pos : 0 < Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) :=
      (Real.sqrt_pos.mpr hlam_pos).trans_le hs_ge
    have hker : A *ᵥ ω.ofLp ≠ 0 :=
      mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp (hlam_pos.trans_le hquad_ge).ne'
    have hterm_le (i : Fin m) :
        |stochasticLoss P (globalClassifier W u Sigma hB T hT ω b (x i)) (v i) -
          standardGaussianCDF (-(v i).1 *
            ((∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T (x i) k⟫ + b) /
              Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)))| ≤ err := by
      rw [stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b (x i) (v i) hker,
        standardGaussianCDF_def, standardGaussianCDF_def]
      have hlip := lipschitzWith_standardGaussianCDF
        (-(v i).1 * ((⟪rnnMean W u T (x i), ω⟫ + b) / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)))
        (-(v i).1 * ((∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T (x i) k⟫ + b) /
          Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)))
      have harg_eq :
          -(v i).1 * ((⟪rnnMean W u T (x i), ω⟫ + b) / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)) -
          (-(v i).1 * ((∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T (x i) k⟫ + b) /
            Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))) =
          -(v i).1 * ((⟪ω, rnnMean W u T (x i)⟫ -
            ∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T (x i) k⟫) /
            Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)) := by rw [real_inner_comm]; ring
      have hv_abs : |-(v i).1| = 1 := by
        rw [abs_neg]; rcases (v i).2 with hv | hv <;> simp [hv]
      have htail_i :
          |⟪ω, rnnMean W u T (x i)⟫ -
            ∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T (x i) k⟫| ≤
          Λ * R * Real.exp (Matrix.spectralNorm (W - 1) * T) * tail := by
        have hdec := abs_inner_rnnMean_sub_partialSum_le W u hT ω (x i) N
        have hxL1 : ∫ s in (0 : ℝ)..T, ‖pathExtend (x i) s‖ ≤ R := (mem_pathL1Ball).mp (hx i)
        have hx_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖pathExtend (x i) s‖ :=
          intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
        rw [hω1, one_mul] at hdec
        exact hdec.trans (by
          calc Matrix.spectralNorm u * tail * Real.exp (Matrix.spectralNorm (W - 1) * T) *
                ∫ s in (0 : ℝ)..T, ‖pathExtend (x i) s‖
              ≤ Λ * tail * Real.exp (Matrix.spectralNorm (W - 1) * T) * R :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huΛ
                  htail_nn) (Real.exp_pos _).le) hxL1 hx_nn (by positivity)
            _ = Λ * R * Real.exp (Matrix.spectralNorm (W - 1) * T) * tail := by ring)
      have hsqrt_prod : (Real.sqrt (2 * Real.pi * lamMin))⁻¹ =
          (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt lamMin)⁻¹ := by
        rw [Real.sqrt_mul (by positivity), mul_inv]
      refine hlip.trans ?_
      rw [harg_eq, abs_mul, hv_abs, one_mul, abs_div, abs_of_pos hs_pos, div_eq_mul_inv]
      calc (Real.sqrt (2 * Real.pi))⁻¹ *
            (|⟪ω, rnnMean W u T (x i)⟫ -
              ∑ k ∈ Finset.range (N + 1), ⟪ω, rnnMeanSeriesTerm W u T (x i) k⟫| *
              (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
              ((Λ * R * Real.exp (Matrix.spectralNorm (W - 1) * T) * tail) *
                (Real.sqrt lamMin)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul htail_i
              (inv_anti₀ (Real.sqrt_pos.mpr hlam_pos) hs_ge)
              (inv_nonneg.mpr hs_pos.le) (by positivity)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = err := by dsimp only [err]; rw [hsqrt_prod]; ring
    rw [empiricalRisk_eq_sum, truncatedEmpiricalRisk_def, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hm_pos.le), ← Finset.sum_sub_distrib]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hm_pos.le)).trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ hterm_le i) (inv_nonneg.mpr hm_pos.le)).trans_eq
      (by simp [hm_pos.ne']))
  have h1 := (abs_sub_le_iff.mp (happrox p_bar hp_bar)).1
  have h2 := hp_bar_min p₀ hp₀
  have h3 := (abs_sub_le_iff.mp (happrox p₀ hp₀)).2
  have hsqrt_eq : Real.sqrt (2 / (lamMin * Real.pi)) =
      2 * (Real.sqrt (2 * Real.pi * lamMin))⁻¹ := by
    rw [show 2 / (lamMin * Real.pi) = 4 / (2 * Real.pi * lamMin) by ring,
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), div_eq_mul_inv]
  have hrhs_eq :
      Λ * R * Real.exp (Matrix.spectralNorm (W - 1) * T) *
        Real.sqrt (2 / (lamMin * Real.pi)) * tail = 2 * err := by
    dsimp only [err]; rw [hsqrt_eq]; ring
  refine ⟨sub_nonneg.mpr (hp₀_min p_bar hp_bar), ?_⟩
  change empiricalRisk P x v
        (globalClassifier W p_bar.1 Sigma hB T hT p_bar.2.1 p_bar.2.2) -
      empiricalRisk P x v
        (globalClassifier W p₀.1 Sigma hB T hT p₀.2.1 p₀.2.2) ≤
    Λ * R * Real.exp (Matrix.spectralNorm (W - 1) * T) *
      Real.sqrt (2 / (lamMin * Real.pi)) * tail
  rw [hrhs_eq]
  linarith

end TruncatedSignatureERM

end Papers.arxiv_2108_03090

end
