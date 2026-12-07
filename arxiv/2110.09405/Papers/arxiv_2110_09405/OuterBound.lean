module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Region Bounds for the K user Dispersive Nonlinear
   Optical WDM Channel with Peak Power Constraints", arXiv:2110.09405 (v3),
   https://arxiv.org/abs/2110.09405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09405.InnerBound
public import Papers.arxiv_2110_09405.OuterBoundLemma

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Genie-Aided Capacity Region Outer Bound (Theorem 1)

Formalization of Theorem 1 (`\label{thm:OBgenieK}`, eqs. `\label{eq:ob1}` and `\label{eq:ob2}`)
and its full genie-aided converse proof in Appendix B (`\label{app:genieK}`, eqs.
`\label{eq:convKg}`–`\label{eq:convf1K}`) of Ramachandran, Liga, Barreiro, and Alvarado
(`arXiv:2110.09405v3`), in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_09405.upperBoundRate`: Single-user genie-aided outer-bound rate
  $U_k = \log_2\bigl(1 + \frac{P_k}{2\sigma_k^2}\bigl(1 + \bigl(\sum_{w \in \mathcal{W}_k}
  P_w \sum_{m \in \mathcal{M}} c_{k,w}^m\bigr)^2\bigr)\bigr)$.
- `Papers.arxiv_2110_09405.outerBoundRegion`,
  `Papers.arxiv_2110_09405.isClosed_outerBoundRegion`:
  Cuboidal outer bound region $\mathcal{C}_{\mathrm{out}} = \{R : \forall k,\, 0 \le R_k \le U_k\}$.
- `Papers.arxiv_2110_09405.multivariateDiffEntropy_sub_noise_le_upperBound`: Appendix B
  single-symbol differential-entropy step (`\label{eq:convKg}` step `(j)` to `\label{eq:convf1K}`).
- `Papers.arxiv_2110_09405.le_upperBoundRate_of_isAchievable`,
  `Papers.arxiv_2110_09405.le_upperBoundRate_of_mem_capacityRegion`,
  `Papers.arxiv_2110_09405.isOuterBound_outerBoundRegion`,
  `singleUserCapacity_le_upperBoundRate`: **Theorem 1**, proving $\mathcal{C}_K \subseteq
  \mathcal{C}_{\mathrm{out}}$ and
  $C_k \le U_k$ via Fano's inequality, genie mutual-information data processing, tensorization,
  and Gaussian relative-entropy dominance.
- `Papers.arxiv_2110_09405.lowerBoundRate_le_upperBoundRate`,
  `Papers.arxiv_2110_09405.timeSharingSimplex_subset_outerBoundRegion`: Consistency comparison
  $\mathcal{C}_{\mathrm{in}} \subseteq \mathcal{C}_K \subseteq \mathcal{C}_{\mathrm{out}}$.

## Source correspondence

From `arxiv.tex` (`arXiv:2110.09405v3`):
- Theorem 1 (`\label{thm:OBgenieK}`, eqs. `\label{eq:ob1}`): `upperBoundRate`,
  `outerBoundRegion`, `isOuterBound_outerBoundRegion`, `singleUserCapacity_le_upperBoundRate`.
- Appendix B (`\label{app:genieK}`, eqs. `\label{eq:convKg}`–`\label{eq:convf1K}`):
  `klDiv_wdmOutputMeasure_le`, `multivariateDiffEntropy_sub_noise_le_upperBound`,
  `le_upperBoundRate_of_code`, `le_upperBoundRate_of_isAchievable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2110_09405

/-! ### Genie-aided upper bound rate and outer bound region -/

section UpperBoundRegion

/-- Genie-aided outer-bound rate `U_k` from Theorem 1:
`log₂(1 + P_k / (2 * σ_k^2) * (1 + (∑ w ∈ W_k, P_w * ∑ m ∈ M, c_{k,w}^m)^2))`. -/
def upperBoundRate (params : WDMChannelParams) (k : Fin params.numUsers) : ℝ :=
  Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k) *
    (1 + (∑ w ∈ interfererSet params.numUsers k,
      params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2))

/-- Definitional unfolding of `upperBoundRate`. -/
theorem upperBoundRate_def (params : WDMChannelParams) (k : Fin params.numUsers) :
    upperBoundRate params k =
      Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k) *
        (1 + (∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w *
            ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2)) := by rfl

/-- Nonnegativity of `upperBoundRate`. -/
theorem upperBoundRate_nonneg (params : WDMChannelParams) (k : Fin params.numUsers) :
    0 ≤ upperBoundRate params k := by
  rw [upperBoundRate_def]
  have hPk := params.peakPower_nonneg k; have hσ := params.noiseVar_pos k
  exact Real.logb_nonneg one_lt_two (by
    have hterm : 0 ≤ params.peakPower k / (2 * params.noiseVar k) *
        (1 + (∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w *
            ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2) := by positivity
    linarith)

/-- Natural-logarithm ratio representation of `upperBoundRate`. -/
theorem upperBoundRate_eq_log_div (params : WDMChannelParams) (k : Fin params.numUsers) :
    upperBoundRate params k =
      Real.log (1 + params.peakPower k / (2 * params.noiseVar k) *
        (1 + (∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w *
            ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2)) /
        Real.log 2 := by
  rw [upperBoundRate_def, Real.logb]

/-- Cuboidal genie-aided outer bound region `C_out` from Theorem 1:
`{R | ∀ k, 0 ≤ R k ∧ R k ≤ upperBoundRate params k}`. -/
def outerBoundRegion (params : WDMChannelParams) : Set (Fin params.numUsers → ℝ) :=
  {R | ∀ k : Fin params.numUsers, 0 ≤ R k ∧ R k ≤ upperBoundRate params k}

/-- Definitional unfolding of `outerBoundRegion`. -/
theorem outerBoundRegion_def (params : WDMChannelParams) :
    outerBoundRegion params =
      {R | ∀ k : Fin params.numUsers, 0 ≤ R k ∧ R k ≤ upperBoundRate params k} := by rfl

/-- Membership characterization for `outerBoundRegion`. -/
@[simp, grind =]
theorem mem_outerBoundRegion_iff (params : WDMChannelParams) (R : Fin params.numUsers → ℝ) :
    R ∈ outerBoundRegion params ↔
      ∀ k : Fin params.numUsers, 0 ≤ R k ∧ R k ≤ upperBoundRate params k := Iff.rfl

/-- `outerBoundRegion params` is topologically closed in `Fin params.numUsers → ℝ`. -/
theorem isClosed_outerBoundRegion (params : WDMChannelParams) :
    IsClosed (outerBoundRegion params) := by
  have heq : outerBoundRegion params =
      ⋂ k : Fin params.numUsers,
        (fun R : Fin params.numUsers → ℝ ↦ R k) ⁻¹' Set.Icc 0 (upperBoundRate params k) := by
    ext R; simp [mem_outerBoundRegion_iff, Set.mem_Icc]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (continuous_apply k)

/-- Comparison between Theorems 2 and 1: `lowerBoundRate params k ≤ upperBoundRate params k`. -/
theorem lowerBoundRate_le_upperBoundRate (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    lowerBoundRate params k ≤ upperBoundRate params k := by
  rw [lowerBoundRate_def, upperBoundRate_def]
  have hPk := params.peakPower_nonneg k; have hσ := params.noiseVar_pos k
  let φ : ℝ := ∑ w ∈ interfererSet params.numUsers k,
    params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m
  have h1le : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hdiv : params.peakPower k / (2 * params.noiseVar k * Real.exp 1) ≤
      params.peakPower k / (2 * params.noiseVar k) := by
    rw [show 2 * params.noiseVar k * Real.exp 1 = (2 * params.noiseVar k) * Real.exp 1 by ring]
    exact div_le_div_of_nonneg_left hPk (by positivity)
      (le_mul_of_one_le_right (by positivity) h1le)
  have hinner_pos : 0 < 1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1) *
      (1 + φ ^ 2) := by positivity
  refine Real.logb_le_logb_of_le one_lt_two hinner_pos ?_
  gcongr

end UpperBoundRegion

/-! ### Single-symbol Gaussian KL and Appendix B differential-entropy step -/

section SingleSymbolGaussianKL

private lemma multivariateGaussian_smul_one_eq_map_wdmOutput (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    (wdmOutputMeasure params x k i).map complexToEuclidean2 =
      multivariateGaussian (complexToEuclidean2 (wdmSignalOutput params x k i))
        (params.noiseVar k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let z₀ : ℂ := wdmSignalOutput params x k i
  let v_nn : ℝ≥0 := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  let σ : ℝ := Real.sqrt (params.noiseVar k)
  have hσ_sq : σ ^ 2 = params.noiseVar k := Real.sq_sqrt (params.noiseVar_pos k).le
  have hnn_eq : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = v_nn :=
    NNReal.eq (by simp [v_nn, hσ_sq]; rfl)
  have hre : (gaussianReal 0 1).map (fun t ↦ z₀.re + σ * t) = gaussianReal z₀.re v_nn := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, hnn_eq]
  have him : (gaussianReal 0 1).map (fun t ↦ z₀.im + σ * t) = gaussianReal z₀.im v_nn := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, hnn_eq]
  have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (Prod.map (fun t ↦ z₀.re + σ * t) (fun t ↦ z₀.im + σ * t)) =
      (gaussianReal z₀.re v_nn).prod (gaussianReal z₀.im v_nn) := by
    rw [← hre, ← him]
    exact (Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
      (by fun_prop : Measurable fun t ↦ z₀.re + σ * t)
      (by fun_prop : Measurable fun t ↦ z₀.im + σ * t)).symm
  have hLHS : (wdmOutputMeasure params x k i).map complexToEuclidean2 =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ complexToEuclidean2
          (Complex.measurableEquivRealProd.symm (z₀.re + σ * p.1, z₀.im + σ * p.2))) := by
    rw [wdmOutputMeasure_def]
    change (((gaussianReal z₀.re v_nn).prod (gaussianReal z₀.im v_nn)).map
        Complex.measurableEquivRealProd.symm).map complexToEuclidean2 = _
    rw [← hprod, Measure.map_map Complex.measurableEquivRealProd.symm.measurable
        (by fun_prop),
      Measure.map_map complexToEuclidean2.continuous.measurable (by fun_prop)]
    rfl
  let e2 := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hpi2 : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e2.symm :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).symm.map_eq.symm
  have hRHS : multivariateGaussian (complexToEuclidean2 z₀)
      (params.noiseVar k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ complexToEuclidean2 z₀ + σ • WithLp.toLp 2 (e2.symm p)) := by
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.PosSemidef.one) (complexToEuclidean2 z₀) σ
    rw [smul_zero, add_zero, hσ_sq,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0] at haff
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at haff
    rw [hpi2, Measure.map_map (by fun_prop) e2.symm.measurable,
      Measure.map_map (by fun_prop) (by fun_prop)] at haff
    exact haff.symm
  rw [hLHS, hRHS]
  congr 1
  ext ⟨a, b⟩ j
  fin_cases j <;> simp [e2]

private lemma inv_smul_one_fin_two {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma det_smul_one_fin_two (c : ℝ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = c ^ 2 := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma trace_smul_one_fin_two (c : ℝ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * c := by
  simp [mul_comm]

private lemma inner_sub_smul_one_toEuclideanLin (c : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    ⟪0 - μ, (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (0 - μ)⟫ = c * ‖μ‖ ^ 2 := by
  have heq : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (-μ) = c • (-μ) := by
    ext j; simp [Matrix.toEuclideanLin]
  rw [zero_sub, heq, inner_smul_right, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq]

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Single-symbol KL upper bound: for any multi-user input block `x` satisfying the per-user peak
power constraints `SatisfiesPeakPower (params.peakPower w) (x w)` for all users `w`, the
conditional output distribution `wdmOutputMeasure params x k i` has KL divergence at most
`ENNReal.ofReal (Real.log (1 + P_k / (2 * σ_k^2) * (1 + φ_max^2)))` relative to the isotropic
centered circular Gaussian reference measure of variance `v_max = P_k * (1 + φ_max^2) / 2 + σ_k^2`.
-/
theorem klDiv_wdmOutputMeasure_le (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ)
    (hx : ∀ w : Fin params.numUsers, SatisfiesPeakPower (params.peakPower w) (x w))
    (k : Fin params.numUsers) (i : Fin n) :
    let φ_max : ℝ := ∑ w ∈ interfererSet params.numUsers k,
      params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m
    let v_max : ℝ := params.peakPower k * (1 + φ_max ^ 2) / 2 + params.noiseVar k
    let ν : Measure ℂ := (multivariateGaussian 0 (v_max • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      complexToEuclidean2.symm
    klDiv (wdmOutputMeasure params x k i) ν ≤
      ENNReal.ofReal (Real.log (1 + params.peakPower k / (2 * params.noiseVar k) *
        (1 + φ_max ^ 2))) := by
  intro φ_max v_max ν
  let e : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    complexToEuclidean2.toHomeomorph.toMeasurableEquiv
  have he_map_ν : ν.map e =
      multivariateGaussian 0 (v_max • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    dsimp only [ν]
    rw [Measure.map_map e.measurable complexToEuclidean2.symm.continuous.measurable]
    have heid : (⇑e ∘ ⇑complexToEuclidean2.symm) = id :=
      funext fun z ↦ complexToEuclidean2.apply_symm_apply z
    rw [heid, Measure.map_id]
  have hPk := params.peakPower_nonneg k
  have hσ_pos := params.noiseVar_pos k
  have hv_max_pos : 0 < v_max := by dsimp [v_max]; positivity
  have hS₁ : (params.noiseVar k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hσ_pos
  have hS₂ : (v_max • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hv_max_pos
  have hkl_eq : klDiv (wdmOutputMeasure params x k i) ν =
      klDiv (multivariateGaussian (complexToEuclidean2 (wdmSignalOutput params x k i))
        (params.noiseVar k • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        (multivariateGaussian 0 (v_max • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    rw [← klDiv_map_measurableEquiv _ _ e, he_map_ν]
    exact congrArg (fun m ↦ klDiv m _)
      (multivariateGaussian_smul_one_eq_map_wdmOutput params x k i)
  rw [hkl_eq, klDiv_multivariateGaussian _ _ hS₁ hS₂, Fintype.card_fin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_smul_one_fin_two hv_max_pos.ne', det_smul_one_fin_two, det_smul_one_fin_two,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    trace_smul_one_fin_two, inner_sub_smul_one_toEuclideanLin, norm_sq_complexToEuclidean2,
    normSq_wdmSignalOutput]
  have hφ_nn : 0 ≤ nliPhaseShift params x k i := nliPhaseShift_nonneg params x k i
  have hφ_le : nliPhaseShift params x k i ≤ φ_max :=
    nliPhaseShift_le_max params (fun w _ ↦ hx w) i
  have hpow : Complex.normSq (x k i) * (1 + nliPhaseShift params x k i ^ 2) ≤
      params.peakPower k * (1 + φ_max ^ 2) :=
    mul_le_mul (hx k i) (add_le_add_right (pow_le_pow_left₀ hφ_nn hφ_le 2) 1)
      (by positivity) hPk
  have hratio_le : v_max⁻¹ * (params.noiseVar k * 2 +
      Complex.normSq (x k i) * (1 + nliPhaseShift params x k i ^ 2)) ≤ 2 := by
    have hsum : params.noiseVar k * 2 +
        Complex.normSq (x k i) * (1 + nliPhaseShift params x k i ^ 2) ≤ 2 * v_max := by
      dsimp only [v_max]; linarith
    rw [inv_mul_le_iff₀ hv_max_pos]
    linarith
  have hdet_eq : v_max ^ 2 / params.noiseVar k ^ 2 = (v_max / params.noiseVar k) ^ 2 := by
    rw [div_pow]
  have hlog_eq : Real.log ((v_max / params.noiseVar k) ^ 2) =
      2 * Real.log (v_max / params.noiseVar k) := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have hv_div : v_max / params.noiseVar k =
      1 + params.peakPower k / (2 * params.noiseVar k) * (1 + φ_max ^ 2) := by
    dsimp only [v_max]; field_simp [hσ_pos.ne']; ring
  rw [hdet_eq, hlog_eq, hv_div]
  linarith

/-- Appendix B differential-entropy bound (`\label{eq:convKg}` step `(j)` to `\label{eq:convf1K}`):
for any single-symbol user-`k` input law `μX` supported in the peak-power disk and fixed
nonnegative XPM phase shift `φ`, the output differential entropy minus the noise entropy
`log(2πe σ_k^2)` is at most `log(1 + P_k / (2 * σ_k^2) * (1 + φ^2))`. -/
theorem multivariateDiffEntropy_sub_noise_le_upperBound (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ} [IsProbabilityMeasure μX]
    (hpeak : ∀ᵐ z ∂μX, Complex.normSq z ≤ params.peakPower k) :
    multivariateDiffEntropy (wdmSingleOutputEuclideanLaw params k φ μX) -
        ((Real.log (2 * Real.pi * Real.exp 1 * params.noiseVar k) : ℝ) : EReal) ≤
      ((Real.log (1 + params.peakPower k / (2 * params.noiseVar k) * (1 + φ ^ 2)) : ℝ) :
        EReal) := by
  have hPk := params.peakPower_nonneg k
  have hσ := params.noiseVar_pos k
  have hent := multivariateDiffEntropy_wdmSingleOutputEuclideanLaw_le_of_peakPower
    params k φ hpeak
  have hsub := EReal.sub_le_sub hent
    (le_rfl : ((Real.log (2 * Real.pi * Real.exp 1 * params.noiseVar k) : ℝ) : EReal) ≤
      ((Real.log (2 * Real.pi * Real.exp 1 * params.noiseVar k) : ℝ) : EReal))
  refine hsub.trans_eq ?_
  rw [← EReal.coe_sub]
  refine congrArg ((↑) : ℝ → EReal) ?_
  have hnum_pos : 0 < Real.pi * Real.exp 1 *
      (params.peakPower k * (1 + φ ^ 2) + 2 * params.noiseVar k) := by positivity
  have hden_pos : 0 < 2 * Real.pi * Real.exp 1 * params.noiseVar k := by positivity
  rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp [hpi, hexp, hσ.ne']; ring

end SingleSymbolGaussianKL

/-! ### Genie-aided converse proof and Theorem 1 -/

section OuterBoundConverse

private def splitMsgEquiv (K : ℕ) (M : Fin K → ℕ) (k : Fin K) :
    (∀ j : Fin K, Fin (M j)) ≃
      Fin (M k) × (∀ w : {w : Fin K // w ≠ k}, Fin (M w.1)) where
  toFun m := (m k, fun w ↦ m w.1)
  invFun p j := if hj : j = k then hj ▸ p.1 else p.2 ⟨j, hj⟩
  left_inv m := funext fun j ↦ by
    dsimp only; split_ifs with hj
    · subst hj; rfl
    · rfl
  right_inv p := Prod.ext
    (by dsimp only; rw [dite_eq_left rfl])
    (funext fun w ↦ by dsimp only; rw [dite_eq_right w.2])

private lemma uniformMsgMeasure_map_splitMsgEquiv {K : ℕ} (M : Fin K → ℕ) [∀ j, NeZero (M j)]
    (k : Fin K) :
    (uniformMsgMeasure M).map (splitMsgEquiv K M k) =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (M k)))).prod
        (Measure.pi fun w : {w : Fin K // w ≠ k} ↦
          Measure.uniformOfFinset (Finset.univ : Finset (Fin (M w.1)))) := by
  classical
  let μk : Measure (Fin (M k)) := Measure.uniformOfFinset Finset.univ
  let μW : Measure (∀ w : {w : Fin K // w ≠ k}, Fin (M w.1)) :=
    Measure.pi fun w ↦ Measure.uniformOfFinset Finset.univ
  have heMeas : Measurable (splitMsgEquiv K M k) := by
    refine measurable_of_countable _ |>.comp measurable_id
  have hsing_meas : ∀ p : Fin (M k) × (∀ w : {w : Fin K // w ≠ k}, Fin (M w.1)),
      MeasurableSet ({p} : Set _) := fun p ↦ by
    rw [← Set.singleton_prod_singleton]
    refine (measurableSet_singleton p.1).prod ?_
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun w ↦ measurableSet_singleton (p.2 w)
  have hsing : ∀ p : Fin (M k) × (∀ w : {w : Fin K // w ≠ k}, Fin (M w.1)),
      ((uniformMsgMeasure M).map (splitMsgEquiv K M k)) {p} = (μk.prod μW) {p} := fun p ↦ by
    have hpre : (splitMsgEquiv K M k) ⁻¹' {p} = {(splitMsgEquiv K M k).symm p} := by
      ext m; simp [Equiv.eq_symm_apply]
    rw [Measure.map_apply heMeas (hsing_meas p), hpre, uniformMsgMeasure_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod]
    have hμk_sing : μk {p.1} = (M k : ℝ≥0∞)⁻¹ := by
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    have hμW_sing : μW {p.2} =
        ∏ w : {w : Fin K // w ≠ k}, (M w.1 : ℝ≥0∞)⁻¹ := by
      dsimp only [μW]
      have _ : ∀ w : {w : Fin K // w ≠ k},
          IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (M w.1)))) :=
        fun w ↦ ⟨by
          rw [Measure.uniformOfFinset_apply]
          simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
          exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne _)) (ENNReal.natCast_ne_top _)⟩
      rw [← Set.univ_pi_singleton, Measure.pi_pi]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    rw [hμk_sing, hμW_sing]
    have hprod_split : (∏ j : Fin K, (M j : ℝ≥0∞)) =
        (M k : ℝ≥0∞) * ∏ w : {w : Fin K // w ≠ k}, (M w.1 : ℝ≥0∞) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (M j : ℝ≥0∞)) (Finset.mem_univ k)]
      congr 1
      exact Finset.prod_subtype (Finset.univ.erase k)
        (fun w ↦ by simp) (fun j ↦ (M j : ℝ≥0∞))
    have hMk_ne0 : (M k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (M k))
    have hMk_ne_top : (M k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [hprod_split, ENNReal.mul_inv (Or.inl hMk_ne0) (Or.inl hMk_ne_top)]
    congr 1
    exact ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)
  ext s hs
  have hs_eq : s = ⋃ p ∈ (Finset.univ.filter fun p ↦ p ∈ s), {p} := by
    ext p; simp
  rw [hs_eq, measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun p _ ↦ hsing_meas p),
    measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun p _ ↦ hsing_meas p)]
  exact Finset.sum_congr rfl fun p _ ↦ hsing p

private lemma map_prodAssoc_symm_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    (μ.prod (ν.prod ρ)).map (@MeasurableEquiv.prodAssoc α β γ).symm = (μ.prod ν).prod ρ := by
  let e := (@MeasurableEquiv.prodAssoc α β γ).symm
  ext s hs
  rw [Measure.map_apply e.measurable hs, ← lintegral_indicator_one (hs.preimage e.measurable),
    ← lintegral_indicator_one hs]
  have hbind₁ : ∫⁻ p : α × (β × γ), (e ⁻¹' s).indicator 1 p ∂(μ.prod (ν.prod ρ)) =
      ∫⁻ a : α, ∫⁻ bc : β × γ, (e ⁻¹' s).indicator 1 (a, bc) ∂(ν.prod ρ) ∂μ :=
    lintegral_prod _ (measurable_const.indicator (hs.preimage e.measurable)).aemeasurable
  have hbind₂ : ∀ a : α, (∫⁻ bc : β × γ, (e ⁻¹' s).indicator 1 (a, bc) ∂(ν.prod ρ)) =
      ∫⁻ b : β, ∫⁻ c : γ, s.indicator 1 ((a, b), c) ∂ρ ∂ν := fun a ↦ by
    have hm : Measurable (fun bc : β × γ ↦ (e ⁻¹' s).indicator (1 : α × (β × γ) → ℝ≥0∞) (a, bc)) :=
      (measurable_const.indicator (hs.preimage e.measurable)).comp
        (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm.aemeasurable]; rfl
  have hbind₃ : ∫⁻ q : (α × β) × γ, s.indicator 1 q ∂((μ.prod ν).prod ρ) =
      ∫⁻ ab : α × β, ∫⁻ c : γ, s.indicator 1 (ab, c) ∂ρ ∂(μ.prod ν) :=
    lintegral_prod _ (measurable_const.indicator hs).aemeasurable
  have hbind₄ : ∫⁻ ab : α × β, (∫⁻ c : γ, s.indicator 1 (ab, c) ∂ρ) ∂(μ.prod ν) =
      ∫⁻ a : α, ∫⁻ b : β, ∫⁻ c : γ, s.indicator 1 ((a, b), c) ∂ρ ∂ν ∂μ := by
    have hm : Measurable
        (fun ab : α × β ↦ ∫⁻ c : γ, s.indicator (1 : (α × β) × γ → ℝ≥0∞) (ab, c) ∂ρ) :=
      (measurable_const.indicator hs).lintegral_prod_right'
    rw [lintegral_prod _ hm.aemeasurable]
  rw [hbind₁, hbind₃, hbind₄]
  exact lintegral_congr fun a ↦ hbind₂ a

/-- Finite-blocklength Fano + genie-aided outer-bound inequality (Appendix B
`\label{app:genieK}`): for any blocklength `n ≥ 1`, any `WDMCode params n M` with `1 ≤ M j`
for all `j`, and any rate `R_k ≤ log₂(M_k) / n`,
`(1 - P_e(C)) * R_k ≤ upperBoundRate params k + 1 / n`. -/
theorem le_upperBoundRate_of_code (params : WDMChannelParams) {n : ℕ} (hn : 1 ≤ n)
    {M : Fin params.numUsers → ℕ} (hM : ∀ j, 1 ≤ M j) (C : WDMCode params n M)
    (k : Fin params.numUsers) {Rk : ℝ} (hRk : Rk ≤ Real.logb 2 (M k) / (n : ℝ)) :
    (1 - wdmCodeErrorProb params C) * Rk ≤ upperBoundRate params k + 1 / (n : ℝ) := by
  have : ∀ j, NeZero (M j) := fun j ↦ ⟨Nat.pos_iff_ne_zero.mp (hM j)⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpe_nn : 0 ≤ 1 - wdmCodeErrorProb params C :=
    sub_nonneg.mpr (wdmCodeErrorProb_le_one params C)
  rcases Nat.lt_or_ge (M k) 2 with hMk1 | hMk2
  · have hMk_eq : M k = 1 := by have := hM k; omega
    have hRk0 : Rk ≤ 0 := by simpa [hMk_eq] using hRk
    calc (1 - wdmCodeErrorProb params C) * Rk
        ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpe_nn hRk0
      _ ≤ upperBoundRate params k + 1 / (n : ℝ) :=
        add_nonneg (upperBoundRate_nonneg params k) (by positivity)
  · let Ω := (∀ j, Fin (M j)) × (Fin params.numUsers → Fin n → ℂ)
    let P : Measure Ω := wdmJointMeasure params C
    let A := Fin (M k)
    let B := ∀ w : {w : Fin params.numUsers // w ≠ k}, Fin (M w.1)
    let Y := Fin n → ℂ
    let U : Ω → A := fun ω ↦ ω.1 k
    let V : Ω → A := fun ω ↦ C.decoder k (ω.2 k)
    let Y₁ : Ω → B × Y := fun ω ↦ (fun w ↦ ω.1 w.1, ω.2 k)
    have hU_meas : Measurable U := (measurable_pi_apply k).comp measurable_fst
    have hV_meas : Measurable V :=
      (C.measurable_decoder k).comp ((measurable_pi_apply k).comp measurable_snd)
    have hY₁_meas : Measurable Y₁ :=
      (measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply w.1).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    have hunif : ∀ x : A, (P.map U) {x} = (Fintype.card A : ℝ≥0∞)⁻¹ := fun x ↦ by
      have hfst : P.fst = uniformMsgMeasure M := by
        rw [show P = uniformMsgMeasure M ⊗ₘ wdmChannelKernelBlock params C from
          wdmJointMeasure_def params C, Measure.fst_compProd]
      have hmap : P.map U = (uniformMsgMeasure M).map (fun m ↦ m k) := by
        rw [← hfst, Measure.fst, Measure.map_map (measurable_pi_apply k) measurable_fst]; rfl
      rw [hmap, Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton x)]
      change uniformMsgMeasure M {m | m k = x} = _
      rw [uniformMsgMeasure_eval_eq M k x, Fintype.card_fin]
    have hcard : 2 ≤ Fintype.card A := by simpa [A] using hMk2
    have hcond_eq : condEntropyRVReal U V P = Real.log (M k) - (mutualInfoRV U V P).toReal := by
      have h := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
        hU_meas.aemeasurable hV_meas.aemeasurable
      rw [shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff (P.map U)).2 hunif,
        Fintype.card_fin] at h
      linarith
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P) hcard
      hU_meas.aemeasurable hV_meas.aemeasurable measurable_id
    rw [hcond_eq, Fintype.card_fin] at hfano
    have herr_le : P.real {ω | id (V ω) ≠ U ω} ≤ wdmCodeErrorProb params C :=
      userErrorProb_le_wdmCodeErrorProb params C k
    have hMk2_real : (2 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hMk2
    have hlogM_sub : 0 ≤ Real.log ((M k : ℝ) - 1) :=
      Real.log_nonneg (by linarith)
    have hlogM_le : Real.log ((M k : ℝ) - 1) ≤ Real.log (M k) :=
      Real.log_le_log (by linarith) (by linarith)
    have hmul_le : P.real {ω | id (V ω) ≠ U ω} * Real.log ((M k : ℝ) - 1) ≤
        wdmCodeErrorProb params C * Real.log (M k) :=
      mul_le_mul herr_le hlogM_le hlogM_sub (wdmCodeErrorProb_nonneg params C)
    have hdpi : mutualInfoRV U V P ≤ mutualInfoRV U Y₁ P := by
      have hV_comp : V = (fun q : B × Y ↦ C.decoder k q.2) ∘ Y₁ := rfl
      have hU_comp : U = id ∘ U := rfl
      have hg_meas : Measurable (fun q : B × Y ↦ C.decoder k q.2) :=
        (C.measurable_decoder k).comp measurable_snd
      exact hU_comp ▸ hV_comp ▸
        mutualInfoRV_comp_le hU_meas.aemeasurable hY₁_meas.aemeasurable measurable_id hg_meas
    let φ_max : ℝ := ∑ w ∈ interfererSet params.numUsers k,
      params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m
    let v_max : ℝ := params.peakPower k * (1 + φ_max ^ 2) / 2 + params.noiseVar k
    have hσ_pos := params.noiseVar_pos k
    have hPk := params.peakPower_nonneg k
    have hv_max_pos : 0 < v_max := by dsimp [v_max]; positivity
    let ν_cplx : Measure ℂ :=
      (multivariateGaussian 0 (v_max • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
        complexToEuclidean2.symm
    have hν_cplx_prob : IsProbabilityMeasure ν_cplx :=
      (Measure.isProbabilityMeasure_map_iff
        complexToEuclidean2.symm.continuous.measurable.aemeasurable).mpr inferInstance
    let ν_n : Measure Y := Measure.pi fun _ : Fin n ↦ ν_cplx
    let μk : Measure A := Measure.uniformOfFinset Finset.univ
    let μW : Measure B := Measure.pi fun w ↦ Measure.uniformOfFinset Finset.univ
    have hμk_prob : IsProbabilityMeasure μk := ⟨by
      rw [Measure.uniformOfFinset_apply]
      simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne _)) (ENNReal.natCast_ne_top _)⟩
    have hμW_prob : IsProbabilityMeasure μW := by
      have _ : ∀ w : {w : Fin params.numUsers // w ≠ k},
          IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (M w.1)))) :=
        fun w ↦ ⟨by
          rw [Measure.uniformOfFinset_apply]
          simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
          exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne _)) (ENNReal.natCast_ne_top _)⟩
      dsimp only [μW]; infer_instance
    let ρ : Measure (A × (B × Y)) := P.map fun ω ↦ (U ω, Y₁ ω)
    have hρ_fst : ρ.fst = μk := by
      have hfst : P.fst = uniformMsgMeasure M := by
        rw [show P = uniformMsgMeasure M ⊗ₘ wdmChannelKernelBlock params C from
          wdmJointMeasure_def params C, Measure.fst_compProd]
      have hmap : ρ.fst = (uniformMsgMeasure M).map (fun m ↦ m k) := by
        dsimp only [ρ]
        rw [Measure.fst, Measure.map_map measurable_fst (hU_meas.prodMk hY₁_meas)]
        change P.map (fun ω ↦ ω.1 k) = _
        rw [← hfst, Measure.fst, Measure.map_map (measurable_pi_apply k) measurable_fst]; rfl
      rw [hmap, uniformMsgMeasure_map_eval M k]
    have hmi_le_kl : mutualInfoRV U Y₁ P ≤ klDiv ρ (μk.prod (μW.prod ν_n)) := by
      rw [mutualInfoRV_def]; change mutualInfo ρ ≤ _
      have hle := mutualInfo_le_klDiv_fst_prod ρ (μW.prod ν_n)
      rwa [hρ_fst] at hle
    let eMsg := splitMsgEquiv params.numUsers M k
    let K_block : ProbabilityTheory.Kernel (A × B) Y :=
      { toFun := fun p ↦ Measure.pi fun i : Fin n ↦
          wdmOutputMeasure params (fun j ↦ C.encoder j (eMsg.symm p j)) k i
        measurable' := measurable_of_countable _ }
    have hK_markov : IsMarkovKernel K_block :=
      ⟨fun _ ↦ by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩
    let eSwap : A × (B × Y) ≃ᵐ (A × B) × Y := (@MeasurableEquiv.prodAssoc A B Y).symm
    have hρ_swap : ρ.map eSwap = (μk.prod μW) ⊗ₘ K_block := by
      have hmap_comp : ρ.map eSwap = P.map fun ω ↦ (eMsg ω.1, ω.2 k) := by
        dsimp only [ρ]
        rw [Measure.map_map eSwap.measurable (hU_meas.prodMk hY₁_meas)]; rfl
      rw [hmap_comp]
      ext E hE
      have heMeas : Measurable (fun ω : Ω ↦ (eMsg ω.1, ω.2 k)) :=
        ((measurable_of_countable _).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd)
      rw [Measure.map_apply heMeas hE, Measure.compProd_apply hE,
        ← uniformMsgMeasure_map_splitMsgEquiv M k,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hE) (measurable_of_countable _)]
      rw [show P = uniformMsgMeasure M ⊗ₘ wdmChannelKernelBlock params C from
        wdmJointMeasure_def params C, Measure.compProd_apply (hE.preimage heMeas)]
      refine lintegral_congr fun m ↦ ?_
      have hpre_eq : Prod.mk m ⁻¹' ((fun ω : Ω ↦ (eMsg ω.1, ω.2 k)) ⁻¹' E) =
          (fun y : Fin params.numUsers → Fin n → ℂ ↦ y k) ⁻¹' (Prod.mk (eMsg m) ⁻¹' E) := rfl
      have hmap_k : (wdmChannelKernelBlock params C m).map (fun y ↦ y k) = K_block (eMsg m) := by
        rw [wdmChannelKernelBlock_apply, wdmBlockOutputMeasure_def]
        have hmp := (MeasureTheory.measurePreserving_eval
          (fun j ↦ Measure.pi fun i : Fin n ↦
            wdmOutputMeasure params (fun u ↦ C.encoder u (m u)) j i) k).map_eq
        refine hmp.trans (congrArg Measure.pi (funext fun i ↦ ?_))
        change wdmOutputMeasure params (fun u ↦ C.encoder u (m u)) k i =
          wdmOutputMeasure params (fun u ↦ C.encoder u (eMsg.symm (eMsg m) u)) k i
        simp_rw [eMsg.symm_apply_apply]
      rw [hpre_eq, ← Measure.map_apply (measurable_pi_apply k) (measurable_prodMk_left hE), hmap_k]
    have hprod_swap : (μk.prod (μW.prod ν_n)).map eSwap =
        (μk.prod μW) ⊗ₘ ProbabilityTheory.Kernel.const (A × B) ν_n := by
      rw [Measure.compProd_const]; exact map_prodAssoc_symm_prod μk μW ν_n
    let bound : ℝ := Real.log (1 + params.peakPower k / (2 * params.noiseVar k) *
      (1 + φ_max ^ 2))
    have hkl_le : klDiv ρ (μk.prod (μW.prod ν_n)) ≤ (n : ℝ≥0∞) * ENNReal.ofReal bound := by
      rw [← klDiv_map_measurableEquiv ρ (μk.prod (μW.prod ν_n)) eSwap, hρ_swap, hprod_swap,
        TauCeti.klDiv_compProd_right]
      calc ∫⁻ p : A × B, klDiv (K_block p) (ProbabilityTheory.Kernel.const (A × B) ν_n p)
              ∂(μk.prod μW)
          ≤ ∫⁻ _p : A × B, (n : ℝ≥0∞) * ENNReal.ofReal bound ∂(μk.prod μW) := by
            refine lintegral_mono fun p ↦ ?_
            rw [ProbabilityTheory.Kernel.const_apply]
            change klDiv (Measure.pi fun i : Fin n ↦
              wdmOutputMeasure params (fun j ↦ C.encoder j (eMsg.symm p j)) k i)
              (Measure.pi fun _ : Fin n ↦ ν_cplx) ≤ _
            rw [klDiv_pi_eq_sum]
            calc ∑ i : Fin n, klDiv
                  (wdmOutputMeasure params (fun j ↦ C.encoder j (eMsg.symm p j)) k i) ν_cplx
                ≤ ∑ _i : Fin n, ENNReal.ofReal bound := Finset.sum_le_sum fun i _ ↦
                  klDiv_wdmOutputMeasure_le params
                    (fun j ↦ C.encoder j (eMsg.symm p j))
                    (fun w ↦ C.peakPower_spec w _) k i
              _ = (n : ℝ≥0∞) * ENNReal.ofReal bound := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (n : ℝ≥0∞) * ENNReal.ofReal bound := by simp
    have hbound_top : (n : ℝ≥0∞) * ENNReal.ofReal bound ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
    have hbound_nn : 0 ≤ bound := Real.log_nonneg (by
      have hterm : 0 ≤ params.peakPower k / (2 * params.noiseVar k) * (1 + φ_max ^ 2) := by
        positivity
      linarith)
    have hmi_toReal : (mutualInfoRV U V P).toReal ≤ (n : ℝ) * bound := by
      have h1 := ENNReal.toReal_mono hbound_top (hdpi.trans (hmi_le_kl.trans hkl_le))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hbound_nn] at h1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnlog2 : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2
    have hnat_step : (1 - wdmCodeErrorProb params C) * Real.log (M k) ≤
        (n : ℝ) * bound + Real.log 2 := by
      linarith
    have hdiv_step : (1 - wdmCodeErrorProb params C) * (Real.logb 2 (M k) / (n : ℝ)) ≤
        bound / Real.log 2 + 1 / (n : ℝ) := by
      rw [Real.logb, div_div, mul_comm (Real.log 2) (n : ℝ), ← mul_div_assoc,
        div_le_iff₀ hnlog2]
      calc (1 - wdmCodeErrorProb params C) * Real.log (M k)
          ≤ (n : ℝ) * bound + Real.log 2 := hnat_step
        _ = (bound / Real.log 2 + 1 / (n : ℝ)) * ((n : ℝ) * Real.log 2) := by
          field_simp [hn_pos.ne', hlog2.ne']
    have hup_eq : bound / Real.log 2 = upperBoundRate params k :=
      (upperBoundRate_eq_log_div params k).symm
    calc (1 - wdmCodeErrorProb params C) * Rk
        ≤ (1 - wdmCodeErrorProb params C) * (Real.logb 2 (M k) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hRk hpe_nn
      _ ≤ upperBoundRate params k + 1 / (n : ℝ) := hup_eq ▸ hdiv_step

/-- **Theorem 1 (Achievable rate converse)**:
every achievable rate tuple `R` satisfies `R k ≤ upperBoundRate params k` for every user `k`. -/
theorem le_upperBoundRate_of_isAchievable (params : WDMChannelParams)
    {R : Fin params.numUsers → ℝ} (hR : IsAchievableRateTuple params R)
    (k : Fin params.numUsers) :
    R k ≤ upperBoundRate params k := by
  rw [isAchievableRateTuple_iff] at hR
  rcases hR with ⟨_, M, C, hrate, htend⟩
  have hlhs : Filter.Tendsto (fun n ↦ (1 - wdmCodeErrorProb params (C n)) * R k)
      Filter.atTop (nhds (R k)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend).mul_const (R k)
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ upperBoundRate params k + 1 / (n : ℝ))
      Filter.atTop (nhds (upperBoundRate params k)) := by
    simpa using (tendsto_const_nhds (x := upperBoundRate params k)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      le_upperBoundRate_of_code params hn (fun j ↦ (hrate n hn j).1) (C n) k (hrate n hn k).2⟩)

/-- Every rate tuple in the operational capacity region `capacityRegion params` satisfies
`R k ≤ upperBoundRate params k` for every user `k`. -/
theorem le_upperBoundRate_of_mem_capacityRegion (params : WDMChannelParams)
    {R : Fin params.numUsers → ℝ} (hR : R ∈ capacityRegion params) (k : Fin params.numUsers) :
    R k ≤ upperBoundRate params k := by
  rw [capacityRegion_def] at hR
  exact closure_minimal
    (fun R' hR' ↦ le_upperBoundRate_of_isAchievable params
      ((mem_achievableRateTuples_iff params R').mp hR') k)
    (isClosed_Iic.preimage (continuous_apply k)) hR

/-- **Theorem 1 (Capacity region outer bound)** (`\label{thm:OBgenieK}`,
`\label{eq:ob1}`–`\label{eq:ob2}`): `outerBoundRegion params` is an outer bound to
`capacityRegion params`. -/
theorem isOuterBound_outerBoundRegion (params : WDMChannelParams) :
    IsOuterBound params (outerBoundRegion params) :=
  isOuterBound_of_isClosed params (isClosed_outerBoundRegion params) fun R hR k ↦
    ⟨((isAchievableRateTuple_iff params R).mp hR).1 k,
      le_upperBoundRate_of_isAchievable params hR k⟩

/-- Single-user capacity upper bound from Theorem 1:
`singleUserCapacity params k ≤ upperBoundRate params k` for every user `k`. -/
theorem singleUserCapacity_le_upperBoundRate (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    singleUserCapacity params k ≤ upperBoundRate params k := by
  obtain ⟨R, hR_mem, hR_eq⟩ := exists_mem_capacityRegion_eq_singleUserCapacity params k
  rw [← hR_eq]
  exact le_upperBoundRate_of_mem_capacityRegion params hR_mem k

/-- Consistency containment between Theorem 2's inner bound and Theorem 1's outer bound:
`timeSharingSimplex params ⊆ outerBoundRegion params`. -/
theorem timeSharingSimplex_subset_outerBoundRegion (params : WDMChannelParams) :
    timeSharingSimplex params ⊆ outerBoundRegion params :=
  subset_of_isInnerBound_of_isOuterBound params
    (isInnerBound_timeSharingSimplex params)
    (isOuterBound_outerBoundRegion params)

end OuterBoundConverse

end Papers.arxiv_2110_09405

end
