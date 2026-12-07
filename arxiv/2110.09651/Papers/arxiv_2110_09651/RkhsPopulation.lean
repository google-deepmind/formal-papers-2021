module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2110_09651.RkhsObjective

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Population Hessian Operator, Regularity Conditions, and Log-Ratio Objective

Formalizes the population gradient and Hessian integral operator (Appendix G), stationary-target
and local-interior criteria (Section 4.3, Propositions 4 and 5, Appendices D and F),
fractional-power range condition (Assumption 3), log-ratio sample objective (Appendix J), and a
two-point witness on `EuclideanSpace ℝ (Fin 2)` for Song Liu, *Estimating the Arc Length of the
Optimal ROC Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`).

## Main declarations

- `Papers.«arxiv-2110.09651»`: `popGradArcLoss`, `hessianOp`, `isSelfAdjoint_hessianOp`,
  `isPositive_hessianOp`, `norm_hessianOp_le`, `isCompactOperator_hessianOp`,
  `summable_inner_hessianOp_basis`, `tsum_inner_hessianOp_le`, `integral_empHessianOp`,
  `integral_gradEmpiricalArcLoss`, `IsStationaryScoreTarget`,
  `isStationaryScoreTarget_of_eq_arctan_ratio`, `HasLocalInteriorRegion`,
  `hasLocalInteriorRegion_of_Icc_arctan`, `InHessianRangePow`, `exists_eigenbasis_hessianOp`,
  `inHessianRangePow_iff_exists_spectralPow`, `logRatioSampleObj`, `arctan_exp_log_div`,
  `boolTwoFeature`, `boolTwoMeasure`, `boolTwoTarget`, `isStationaryScoreTarget_boolTwo`,
  `hasLocalInteriorRegion_boolTwo`, `inHessianRangePow_boolTwo`,
  `existsUnique_empiricalArcEstimator_boolTwo`.

## Source correspondence

`neurips_2022.tex`: Sec. 4.3 (`sec.theory`, `ass0`,
`prop.optimal.score`, `ass.local.region`, `prop.neigh`, `ass.2`), App. D, F, G
(`sec:proof.operator.properties`), J (`eq.sample.obj.logratio`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2110_09651

section CompactIntegral

variable {𝒳 H : Type*} [MeasurableSpace 𝒳]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every real scalar multiple of a rank-one operator `InnerProductSpace.rankOne ℝ u v` is
compact. -/
private lemma isCompactOperator_smul_rankOne (c : ℝ) (u v : H) :
    IsCompactOperator (c • InnerProductSpace.rankOne ℝ u v) := by
  rw [InnerProductSpace.rankOne_def']
  exact ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ v)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ u)).smul c

/-- The Bochner integral of compact operators on a Banach space is a compact operator. -/
private lemma isCompactOperator_integral_of_forall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure 𝒳) {T : 𝒳 → (E →L[ℝ] F)} (hT : ∀ x, IsCompactOperator (T x)) :
    IsCompactOperator ⇑(∫ x, T x ∂μ) := by
  let W : Submodule ℝ (E →L[ℝ] F) := compactOperator (RingHom.id ℝ) E F
  have hW_complete : CompleteSpace W := isClosed_setOfPred_isCompactOperator.completeSpace_coe
  let p : 𝒳 → W := fun x ↦ ⟨T x, hT x⟩
  let incl : ↥W →L[ℝ] (E →L[ℝ] F) :=
    { toLinearMap := { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      cont := continuous_subtype_val }
  have h_eq : (fun x ↦ incl (p x)) = T := rfl
  have h_int : ∫ x, T x ∂μ = incl (∫ x, p x ∂μ) := by
    rw [← h_eq]
    exact incl.integral_comp_comm' (K := 1) (fun _ _ ↦ by simp [Subtype.edist_eq, incl]) p
  exact h_int ▸ (∫ x, p x ∂μ).property

/-- On a real Hilbert space, Hilbert-space adjoint commutes with Bochner integration. -/
private lemma adjoint_integral [CompleteSpace H] (μ : Measure 𝒳) (T : 𝒳 → (H →L[ℝ] H)) :
    (∫ x, T x ∂μ).adjoint = ∫ x, (T x).adjoint ∂μ := by
  let adjLI : (H →L[ℝ] H) →ₗᵢ[ℝ] (H →L[ℝ] H) :=
    { toLinearMap :=
        { toFun := fun A ↦ A.adjoint
          map_add' := fun A B ↦ map_add _ A B
          map_smul' := fun r A ↦ by simp }
      norm_map' := fun A ↦ ContinuousLinearMap.adjoint.norm_map A }
  exact (adjLI.integral_comp_comm T).symm

end CompactIntegral

/-! ### Section 4.2: Empirical RKHS objective, derivatives, and unique minimizer -/

/-! ### Appendix G & Section 4.3: Population Hessian, gradient, assumptions, and propositions -/

section PopulationDefinitions

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Population gradient `𝔼[∇_v ℓ(v)]` of the empirical arc-length loss. -/
noncomputable def popGradArcLoss (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (v : H) : H :=
  -(∫ x, Real.cos ⟪v, φ x⟫_ℝ • φ x ∂PPos) + ∫ x, Real.sin ⟪v, φ x⟫_ℝ • φ x ∂PNeg

/-- Unfolding identity for `popGradArcLoss`. -/
theorem popGradArcLoss_def (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) : popGradArcLoss PPos PNeg φ =
    fun v ↦ -(∫ x, Real.cos ⟪v, φ x⟫_ℝ • φ x ∂PPos) + ∫ x, Real.sin ⟪v, φ x⟫_ℝ • φ x ∂PNeg := rfl

@[simp, grind =]
theorem popGradArcLoss_apply (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (v : H) :
    popGradArcLoss PPos PNeg φ v =
      -(∫ x, Real.cos ⟪v, φ x⟫_ℝ • φ x ∂PPos) + ∫ x, Real.sin ⟪v, φ x⟫_ℝ • φ x ∂PNeg := rfl

/-- Population Hessian integral operator `Σ_{v₀} = 𝔼[∇²_v ℓ(v₀)]`. -/
noncomputable def hessianOp (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (v₀ : H) : H →L[ℝ] H :=
  (∫ x, Real.sin ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PPos) +
    (∫ x, Real.cos ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PNeg)

/-- Unfolding identity for `hessianOp`. -/
theorem hessianOp_def (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (v₀ : H) : hessianOp PPos PNeg φ v₀ =
    (∫ x, Real.sin ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PPos) +
      (∫ x, Real.cos ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PNeg) := rfl

@[simp, grind =]
theorem hessianOp_apply (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (v₀ : H) : hessianOp PPos PNeg φ v₀ =
    (∫ x, Real.sin ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PPos) +
      (∫ x, Real.cos ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PNeg) := rfl

end PopulationDefinitions

section HessianProperties

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluation of `hessianOp` on a vector `u : H` under integrability. -/
theorem hessianOp_apply_vec {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {v₀ : H}
    (hPos : Integrable
      (fun x ↦ Real.sin ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x)) PPos)
    (hNeg : Integrable
      (fun x ↦ Real.cos ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x)) PNeg) (u : H) :
    hessianOp PPos PNeg φ v₀ u = (∫ x, (Real.sin ⟪v₀, φ x⟫_ℝ * ⟪φ x, u⟫_ℝ) • φ x ∂PPos) +
      (∫ x, (Real.cos ⟪v₀, φ x⟫_ℝ * ⟪φ x, u⟫_ℝ) • φ x ∂PNeg) := by
  rw [hessianOp_def, add_apply, ContinuousLinearMap.integral_apply hPos u,
    ContinuousLinearMap.integral_apply hNeg u]
  simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

/-- **Appendix G (self-adjointness)**: `hessianOp` is self-adjoint. -/
theorem isSelfAdjoint_hessianOp [CompleteSpace H] (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (v₀ : H) :
    IsSelfAdjoint (hessianOp PPos PNeg φ v₀) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hessianOp_def, map_add,
    adjoint_integral, adjoint_integral]
  congr 1 <;> refine integral_congr_ae (.of_forall fun x ↦ ?_) <;> · dsimp only; simp

private lemma inner_integral_smul_rankOne_nonneg [CompleteSpace H] {P : Measure 𝒳} {φ : 𝒳 → H}
    {c : 𝒳 → ℝ} (hc : ∀ x, 0 ≤ c x) (u : H) :
    0 ≤ ⟪(∫ x, c x • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂P) u, u⟫_ℝ := by
  let F : 𝒳 → (H →L[ℝ] H) := fun x ↦ c x • InnerProductSpace.rankOne ℝ (φ x) (φ x)
  let ev : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H u)
  by_cases hInt : Integrable F P
  · have heq : ⟪u, (∫ x, F x ∂P) u⟫_ℝ = ∫ x, ev (F x) ∂P := (ev.integral_comp_comm hInt).symm
    change 0 ≤ ⟪(∫ x, F x ∂P) u, u⟫_ℝ; rw [real_inner_comm, heq]
    refine integral_nonneg fun x ↦ (show ev (F x) = c x * ⟪φ x, u⟫_ℝ ^ 2 by
      simp [ev, F, InnerProductSpace.rankOne_apply, real_inner_comm, sq]) ▸
      mul_nonneg (hc x) (sq_nonneg _)
  · rw [integral_undef hInt]; simp

/-- **Appendix G (positivity)**: whenever `⟪v₀, φ x⟫_ℝ ∈ [0, π / 2]` for all `x`,
`hessianOp` is a positive operator. -/
theorem isPositive_hessianOp [CompleteSpace H] (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) {v₀ : H}
    (hv₀ : ∀ x, ⟪v₀, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) : (hessianOp PPos PNeg φ v₀).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_hessianOp PPos PNeg φ v₀, fun u ↦ ?_⟩
  rw [hessianOp_def, add_apply, inner_add_left]
  exact add_nonneg (inner_integral_smul_rankOne_nonneg (fun x ↦ Real.sin_nonneg_of_nonneg_of_le_pi
      (hv₀ x).1 ((hv₀ x).2.trans (half_le_self Real.pi_pos.le))) u)
    (inner_integral_smul_rankOne_nonneg (fun x ↦ Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hv₀ x).1, (hv₀ x).2⟩) u)

private lemma norm_integral_smul_rankOne_le {P : Measure 𝒳} [IsFiniteMeasure P] {φ : 𝒳 → H}
    {c : 𝒳 → ℝ} (hc : ∀ x, |c x| ≤ 1) {B : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ B) :
    ‖∫ x, c x • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂P‖ ≤ P.real Set.univ * B ^ 2 := by
  let F : 𝒳 → (H →L[ℝ] H) := fun x ↦ c x • InnerProductSpace.rankOne ℝ (φ x) (φ x)
  by_cases hInt : Integrable F P
  · refine (norm_integral_le_integral_norm F).trans ((integral_mono hInt.norm
        (integrable_const (B ^ 2)) fun x ↦ ?_).trans (by simp [smul_eq_mul]))
    rw [norm_smul, Real.norm_eq_abs, InnerProductSpace.norm_rankOne, ← sq]
    calc |c x| * ‖φ x‖ ^ 2 ≤ 1 * ‖φ x‖ ^ 2 := mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)
      _ ≤ B ^ 2 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hφ x) 2
  · rw [integral_undef hInt, norm_zero]; exact mul_nonneg measureReal_nonneg (sq_nonneg B)

/-- Finite-measure operator norm bound for `hessianOp`. -/
theorem norm_hessianOp_le_of_isFiniteMeasure (PPos PNeg : Measure 𝒳) [IsFiniteMeasure PPos]
    [IsFiniteMeasure PNeg] (φ : 𝒳 → H) (v₀ : H) {B : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ B) :
    ‖hessianOp PPos PNeg φ v₀‖ ≤ (PPos.real Set.univ + PNeg.real Set.univ) * B ^ 2 := by
  rw [hessianOp_def]
  have h1 := norm_integral_smul_rankOne_le (P := PPos) (c := fun x ↦ Real.sin ⟪v₀, φ x⟫_ℝ)
    (fun x ↦ Real.abs_sin_le_one _) hφ
  have h2 := norm_integral_smul_rankOne_le (P := PNeg) (c := fun x ↦ Real.cos ⟪v₀, φ x⟫_ℝ)
    (fun x ↦ Real.abs_cos_le_one _) hφ
  linarith [norm_add_le
    (∫ x, Real.sin ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PPos)
    (∫ x, Real.cos ⟪v₀, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PNeg)]

/-- **Appendix G (operator norm bound)**: for probability measures `PPos, PNeg` and `‖φ x‖ ≤ B`,
`‖hessianOp PPos PNeg φ v₀‖ ≤ 2 * B ^ 2`. -/
theorem norm_hessianOp_le (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] (φ : 𝒳 → H) (v₀ : H) {B : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ B) :
    ‖hessianOp PPos PNeg φ v₀‖ ≤ 2 * B ^ 2 := by
  have h := norm_hessianOp_le_of_isFiniteMeasure PPos PNeg φ v₀ hφ
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at h; linarith

/-- **Appendix G (compactness)**: `hessianOp` is a compact operator. -/
theorem isCompactOperator_hessianOp [CompleteSpace H] (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H)
    (v₀ : H) : IsCompactOperator ⇑(hessianOp PPos PNeg φ v₀) := by
  rw [hessianOp_def, FunLike.coe_add]
  exact (isCompactOperator_integral_of_forall PPos fun x ↦
    isCompactOperator_smul_rankOne _ _ _).add
    (isCompactOperator_integral_of_forall PNeg fun x ↦
      isCompactOperator_smul_rankOne _ _ _)

private lemma sum_abs_inner_integral_smul_rankOne_le [CompleteSpace H] {ι : Type*}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {φ : 𝒳 → H} {c : 𝒳 → ℝ} (hc : ∀ x, |c x| ≤ 1)
    {B : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ B) {ψ : ι → H} (hψ : Orthonormal ℝ ψ) (s : Finset ι) :
    ∑ i ∈ s, |⟪ψ i, (∫ x, c x • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂P) (ψ i)⟫_ℝ| ≤ B ^ 2 := by
  let F : 𝒳 → (H →L[ℝ] H) := fun x ↦ c x • InnerProductSpace.rankOne ℝ (φ x) (φ x)
  by_cases hInt : Integrable F P
  · let ev (i : ι) : (H →L[ℝ] H) →L[ℝ] ℝ :=
      (innerSL ℝ (ψ i)).comp (ContinuousLinearMap.apply ℝ H (ψ i))
    have hev (i : ι) : ⟪ψ i, (∫ x, F x ∂P) (ψ i)⟫_ℝ = ∫ x, c x * ⟪φ x, ψ i⟫_ℝ ^ 2 ∂P := by
      have heq : ⟪ψ i, (∫ x, F x ∂P) (ψ i)⟫_ℝ = ∫ x, ev i (F x) ∂P :=
        ((ev i).integral_comp_comm hInt).symm
      rw [heq]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [ev, F, InnerProductSpace.rankOne_apply, real_inner_comm, sq]
    have hInt_term (i : ι) : Integrable (fun x ↦ |c x| * ⟪φ x, ψ i⟫_ℝ ^ 2) P :=
      (show (fun x ↦ |c x| * ⟪φ x, ψ i⟫_ℝ ^ 2) = fun x ↦ ‖ev i (F x)‖ by
        ext x; simp [ev, F, InnerProductSpace.rankOne_apply, real_inner_comm, sq,
          Real.norm_eq_abs]) ▸ ((ev i).integrable_comp hInt).norm
    have hstep : ∑ i ∈ s, |⟪ψ i, (∫ x, F x ∂P) (ψ i)⟫_ℝ| ≤
        ∫ x, ∑ i ∈ s, |c x| * ⟪φ x, ψ i⟫_ℝ ^ 2 ∂P := by
      calc ∑ i ∈ s, |⟪ψ i, (∫ x, F x ∂P) (ψ i)⟫_ℝ|
          = ∑ i ∈ s, |∫ x, c x * ⟪φ x, ψ i⟫_ℝ ^ 2 ∂P| :=
            Finset.sum_congr rfl fun i _ ↦ congrArg abs (hev i)
        _ ≤ ∑ i ∈ s, ∫ x, |c x| * ⟪φ x, ψ i⟫_ℝ ^ 2 ∂P := Finset.sum_le_sum fun i _ ↦ by
            refine le_trans (by simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ c x * ⟪φ x, ψ i⟫_ℝ ^ 2)) (le_of_eq ?_)
            refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
            rw [abs_mul, abs_of_nonneg (sq_nonneg (⟪φ x, ψ i⟫_ℝ))]
        _ = ∫ x, ∑ i ∈ s, |c x| * ⟪φ x, ψ i⟫_ℝ ^ 2 ∂P :=
            (integral_finsetSum s fun i _ ↦ hInt_term i).symm
    have hpt (x : 𝒳) : ∑ i ∈ s, |c x| * ⟪φ x, ψ i⟫_ℝ ^ 2 ≤ B ^ 2 := calc
      ∑ i ∈ s, |c x| * ⟪φ x, ψ i⟫_ℝ ^ 2 ≤ ∑ i ∈ s, ‖⟪ψ i, φ x⟫_ℝ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [real_inner_comm (φ x) (ψ i)]
            simpa [Real.norm_eq_abs, sq_abs] using mul_le_of_le_one_left (sq_nonneg _) (hc x)
      _ ≤ ‖φ x‖ ^ 2 := hψ.sum_inner_products_le (φ x)
      _ ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφ x) 2
    change ∑ i ∈ s, |⟪ψ i, (∫ x, F x ∂P) (ψ i)⟫_ℝ| ≤ B ^ 2
    exact hstep.trans ((integral_mono (integrable_finsetSum s fun i _ ↦ hInt_term i)
      (integrable_const _) hpt).trans (by simp))
  · have hzero : ∫ x, F x ∂P = 0 := integral_undef hInt
    change ∑ i ∈ s, |⟪ψ i, (∫ x, F x ∂P) (ψ i)⟫_ℝ| ≤ B ^ 2; rw [hzero]; simp [sq_nonneg B]

private lemma sum_abs_inner_hessianOp_le [CompleteSpace H] (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (φ : 𝒳 → H) (v₀ : H)
    {B : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ B) {ι : Type*} {ψ : ι → H} (hψ : Orthonormal ℝ ψ) (s : Finset ι) :
    ∑ i ∈ s, |⟪ψ i, hessianOp PPos PNeg φ v₀ (ψ i)⟫_ℝ| ≤ 2 * B ^ 2 := by
  have h1 := sum_abs_inner_integral_smul_rankOne_le (P := PPos)
    (c := fun x ↦ Real.sin ⟪v₀, φ x⟫_ℝ) (fun x ↦ Real.abs_sin_le_one _) hφ hψ s
  have h2 := sum_abs_inner_integral_smul_rankOne_le (P := PNeg)
    (c := fun x ↦ Real.cos ⟪v₀, φ x⟫_ℝ) (fun x ↦ Real.abs_cos_le_one _) hφ hψ s
  calc ∑ i ∈ s, |⟪ψ i, hessianOp PPos PNeg φ v₀ (ψ i)⟫_ℝ|
      ≤ (∑ i ∈ s, |⟪ψ i, (∫ x, Real.sin ⟪v₀, φ x⟫_ℝ •
            InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PPos) (ψ i)⟫_ℝ|) +
          (∑ i ∈ s, |⟪ψ i, (∫ x, Real.cos ⟪v₀, φ x⟫_ℝ •
            InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂PNeg) (ψ i)⟫_ℝ|) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hessianOp_def, add_apply, inner_add_right]; exact abs_add_le _ _
    _ ≤ 2 * B ^ 2 := by linarith

/-- **Appendix G (trace-class summability)**: diagonal entries of `hessianOp`
with respect to any orthonormal family `ψ` are summable. -/
theorem summable_inner_hessianOp_basis [CompleteSpace H] (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (φ : 𝒳 → H) (v₀ : H)
    {B : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ B) {ι : Type*} {ψ : ι → H} (hψ : Orthonormal ℝ ψ) :
    Summable fun i ↦ ⟪ψ i, hessianOp PPos PNeg φ v₀ (ψ i)⟫_ℝ :=
  (summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := 2 * B ^ 2) fun s ↦ by
    simpa [Real.norm_eq_abs] using sum_abs_inner_hessianOp_le PPos PNeg φ v₀ hφ hψ s).of_norm

/-- **Appendix G (trace bound)**: `∑' i, ⟪ψ i, hessianOp PPos PNeg φ v₀ (ψ i)⟫_ℝ ≤ 2 * B ^ 2`. -/
theorem tsum_inner_hessianOp_le [CompleteSpace H] (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (φ : 𝒳 → H) (v₀ : H)
    {B : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ B) {ι : Type*} {ψ : ι → H} (hψ : Orthonormal ℝ ψ) :
    ∑' i, ⟪ψ i, hessianOp PPos PNeg φ v₀ (ψ i)⟫_ℝ ≤ 2 * B ^ 2 :=
  (summable_inner_hessianOp_basis PPos PNeg φ v₀ hφ hψ).tsum_le_of_sum_le fun s ↦
    (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans
      (sum_abs_inner_hessianOp_le PPos PNeg φ v₀ hφ hψ s)

private lemma integral_finAvg_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {nPos nNeg : ℕ} (hnPos : 0 < nPos) (hnNeg : 0 < nNeg)
    {FPos FNeg : 𝒳 → E} (hIntPos : Integrable FPos PPos) (hIntNeg : Integrable FNeg PNeg) :
    ∫ ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳), ((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, FPos (ω.1 i)) +
        ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, FNeg (ω.2 j))
        ∂((Measure.pi fun _ : Fin nPos ↦ PPos).prod (Measure.pi fun _ : Fin nNeg ↦ PNeg)) =
      (∫ x, FPos x ∂PPos) + (∫ x, FNeg x ∂PNeg) := by
  let μ := (Measure.pi fun _ : Fin nPos ↦ PPos).prod (Measure.pi fun _ : Fin nNeg ↦ PNeg)
  have hmpPos (i : Fin nPos) : MeasurePreserving
      (fun ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) ↦ ω.1 i) μ PPos :=
    (measurePreserving_eval (μ := fun _ : Fin nPos ↦ PPos) i).comp measurePreserving_fst
  have hmpNeg (j : Fin nNeg) : MeasurePreserving
      (fun ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) ↦ ω.2 j) μ PNeg :=
    (measurePreserving_eval (μ := fun _ : Fin nNeg ↦ PNeg) j).comp measurePreserving_snd
  have hint1 (i : Fin nPos) : Integrable (fun ω ↦ FPos (ω.1 i)) μ :=
    (hmpPos i).integrable_comp_of_integrable hIntPos
  have hint2 (j : Fin nNeg) : Integrable (fun ω ↦ FNeg (ω.2 j)) μ :=
    (hmpNeg j).integrable_comp_of_integrable hIntNeg
  have hS1 : Integrable (fun ω ↦ (nPos : ℝ)⁻¹ • ∑ i : Fin nPos, FPos (ω.1 i)) μ :=
    (integrable_finsetSum _ fun i _ ↦ hint1 i).smul _
  have hS2 : Integrable (fun ω ↦ (nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, FNeg (ω.2 j)) μ :=
    (integrable_finsetSum _ fun j _ ↦ hint2 j).smul _
  change ∫ ω, ((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, FPos (ω.1 i)) +
      ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, FNeg (ω.2 j)) ∂μ = _
  rw [integral_add hS1 hS2, integral_smul, integral_smul,
    integral_finsetSum _ fun i _ ↦ hint1 i, integral_finsetSum _ fun j _ ↦ hint2 j]
  have hi (i : Fin nPos) : ∫ ω, FPos (ω.1 i) ∂μ = ∫ x, FPos x ∂PPos :=
    (integral_map (hmpPos i).measurable.aemeasurable
      ((hmpPos i).map_eq ▸ hIntPos.aestronglyMeasurable)).symm.trans (by rw [(hmpPos i).map_eq])
  have hj (j : Fin nNeg) : ∫ ω, FNeg (ω.2 j) ∂μ = ∫ x, FNeg x ∂PNeg :=
    (integral_map (hmpNeg j).measurable.aemeasurable
      ((hmpNeg j).map_eq ▸ hIntNeg.aestronglyMeasurable)).symm.trans (by rw [(hmpNeg j).map_eq])
  have avg_eq {n : ℕ} (hn : 0 < n) (v : E) : (n : ℝ)⁻¹ • (∑ _i : Fin n, v) = v := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
  rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_congr rfl fun j _ ↦ hj j,
    avg_eq hnPos _, avg_eq hnNeg _]

/-- Expectation of `empHessianOp` under i.i.d. sampling equals
`hessianOp`. -/
theorem integral_empHessianOp (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (φ : 𝒳 → H) (v : H)
    {nPos nNeg : ℕ} (hnPos : 0 < nPos) (hnNeg : 0 < nNeg)
    (hIntPos : Integrable
      (fun x ↦ Real.sin ⟪v, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x)) PPos)
    (hIntNeg : Integrable
      (fun x ↦ Real.cos ⟪v, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x)) PNeg) :
    ∫ ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳), empHessianOp φ ω.1 ω.2 v
        ∂((Measure.pi fun _ : Fin nPos ↦ PPos).prod (Measure.pi fun _ : Fin nNeg ↦ PNeg)) =
      hessianOp PPos PNeg φ v := by
  have heq : (fun ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) ↦ empHessianOp φ ω.1 ω.2 v) =
      fun ω ↦ ((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.sin ⟪v, φ (ω.1 i)⟫_ℝ •
          InnerProductSpace.rankOne ℝ (φ (ω.1 i)) (φ (ω.1 i))) +
        ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.cos ⟪v, φ (ω.2 j)⟫_ℝ •
          InnerProductSpace.rankOne ℝ (φ (ω.2 j)) (φ (ω.2 j))) := rfl
  rw [heq, hessianOp_def]
  exact integral_finAvg_prod PPos PNeg hnPos hnNeg
    (FPos := fun x ↦ Real.sin ⟪v, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x))
    (FNeg := fun x ↦ Real.cos ⟪v, φ x⟫_ℝ • InnerProductSpace.rankOne ℝ (φ x) (φ x))
    hIntPos hIntNeg

end HessianProperties

section StationaryTarget

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma integrable_cos_inner_smul {P : Measure 𝒳} {φ : 𝒳 → H} (hInt : Integrable φ P)
    (v : H) : Integrable (fun x ↦ Real.cos ⟪v, φ x⟫_ℝ • φ x) P :=
  hInt.norm.mono' (((Real.continuous_cos.comp (continuous_const.inner
    continuous_id)).comp_aestronglyMeasurable hInt.aestronglyMeasurable).smul
    hInt.aestronglyMeasurable) (.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))

private lemma integrable_sin_inner_smul {P : Measure 𝒳} {φ : 𝒳 → H} (hInt : Integrable φ P)
    (v : H) : Integrable (fun x ↦ Real.sin ⟪v, φ x⟫_ℝ • φ x) P :=
  hInt.norm.mono' (((Real.continuous_sin.comp (continuous_const.inner
    continuous_id)).comp_aestronglyMeasurable hInt.aestronglyMeasurable).smul
    hInt.aestronglyMeasurable) (.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))

/-- Expectation of `gradEmpiricalArcLoss` under i.i.d. sampling equals
`popGradArcLoss`. -/
theorem integral_gradEmpiricalArcLoss (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] (φ : 𝒳 → H) (v : H) {nPos nNeg : ℕ} (hnPos : 0 < nPos)
    (hnNeg : 0 < nNeg) (hIntPos : Integrable φ PPos) (hIntNeg : Integrable φ PNeg) :
    ∫ ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳), gradEmpiricalArcLoss φ ω.1 ω.2 v
        ∂((Measure.pi fun _ : Fin nPos ↦ PPos).prod (Measure.pi fun _ : Fin nNeg ↦ PNeg)) =
      popGradArcLoss PPos PNeg φ v := by
  have heq : (fun ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) ↦ gradEmpiricalArcLoss φ ω.1 ω.2 v) =
      fun ω ↦ ((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, -(Real.cos ⟪v, φ (ω.1 i)⟫_ℝ • φ (ω.1 i))) +
        ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.sin ⟪v, φ (ω.2 j)⟫_ℝ • φ (ω.2 j)) := by
    ext ω; simp only [gradEmpiricalArcLoss_apply, Finset.sum_neg_distrib, smul_neg]
  have hpi := integral_finAvg_prod PPos PNeg hnPos hnNeg
    (FPos := fun x ↦ -(Real.cos ⟪v, φ x⟫_ℝ • φ x)) (FNeg := fun x ↦ Real.sin ⟪v, φ x⟫_ℝ • φ x)
    (integrable_cos_inner_smul hIntPos v).neg (integrable_sin_inner_smul hIntNeg v)
  rw [heq]; exact hpi.trans (by rw [integral_neg, popGradArcLoss_apply])

/-- **Assumption 1 (`\label{ass0}`)**: `vStar` is the unique element in `H` satisfying
`popGradArcLoss PPos PNeg φ vStar = 0` and `∀ x, ⟪vStar, φ x⟫_ℝ ∈ [0, π / 2]`. -/
def IsStationaryScoreTarget (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (vStar : H) : Prop :=
  popGradArcLoss PPos PNeg φ vStar = 0 ∧ (∀ x, ⟪vStar, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) ∧
    ∀ v, popGradArcLoss PPos PNeg φ v = 0 →
      (∀ x, ⟪v, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) → v = vStar

/-- Unfolding identity for `IsStationaryScoreTarget`. -/
theorem isStationaryScoreTarget_def (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (vStar : H) :
    IsStationaryScoreTarget PPos PNeg φ vStar = (popGradArcLoss PPos PNeg φ vStar = 0 ∧
      (∀ x, ⟪vStar, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) ∧ ∀ v, popGradArcLoss PPos PNeg φ v = 0 →
        (∀ x, ⟪v, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) → v = vStar) := rfl

@[simp, grind =]
theorem isStationaryScoreTarget_iff {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H} :
    IsStationaryScoreTarget PPos PNeg φ vStar ↔ popGradArcLoss PPos PNeg φ vStar = 0 ∧
      (∀ x, ⟪vStar, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) ∧ ∀ v, popGradArcLoss PPos PNeg φ v = 0 →
        (∀ x, ⟪v, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) → v = vStar := Iff.rfl

/-- Existence of a stationary score target is equivalent to unique existence of a feasible zero. -/
theorem exists_isStationaryScoreTarget_iff {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} :
    (∃ vStar, IsStationaryScoreTarget PPos PNeg φ vStar) ↔ ∃! vStar,
      popGradArcLoss PPos PNeg φ vStar = 0 ∧ ∀ x, ⟪vStar, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨fun ⟨v, h0, hr, hu⟩ ↦ ⟨v, ⟨h0, hr⟩, fun w ⟨hw0, hwr⟩ ↦ hu w hw0 hwr⟩,
    fun ⟨v, ⟨h0, hr⟩, hu⟩ ↦ ⟨v, h0, hr, fun w hw0 hwr ↦ hu w ⟨hw0, hwr⟩⟩⟩

private lemma mul_cos_sub_nonneg_of_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 (Real.pi / 2))
    (hb : b ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ (a - b) * (Real.cos b - Real.cos a) := by
  have ha' : a ∈ Set.Icc 0 Real.pi := ⟨ha.1, ha.2.trans (half_le_self Real.pi_pos.le)⟩
  have hb' : b ∈ Set.Icc 0 Real.pi := ⟨hb.1, hb.2.trans (half_le_self Real.pi_pos.le)⟩
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.strictAntiOn_cos.antitoneOn ha' hb' h))
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn hb' ha' h))

private lemma mul_sin_sub_nonneg_of_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 (Real.pi / 2))
    (hb : b ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ (a - b) * (Real.sin a - Real.sin b) := by
  have ha' : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ha.1, ha.2⟩
  have hb' : b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hb.1, hb.2⟩
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.strictMonoOn_sin.monotoneOn ha' hb' h))
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.strictMonoOn_sin.monotoneOn hb' ha' h))

private lemma eq_of_mul_sin_sub_eq_zero_of_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 (Real.pi / 2))
    (hb : b ∈ Set.Icc 0 (Real.pi / 2)) (h : (a - b) * (Real.sin a - Real.sin b) = 0) : a = b := by
  rcases mul_eq_zero.mp h with hab | hsin
  · exact sub_eq_zero.mp hab
  · exact Real.strictMonoOn_sin.injOn ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ha.1, ha.2⟩
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hb.1, hb.2⟩ (sub_eq_zero.mp hsin)

/-- Measure-theoretic version of **Proposition 4 (`\label{prop.optimal.score}`)**: if
`PPos = ν.withDensity (ofReal ∘ pPos)` and `PNeg = ν.withDensity (ofReal ∘ pNeg)` with
`pPos ≥ 0`, `pNeg > 0`, `vStar` represents `arctan (pPos / pNeg)`, and `φ` separates points
`PNeg`-a.e., then `IsStationaryScoreTarget PPos PNeg φ vStar` holds. -/
theorem isStationaryScoreTarget_of_eq_arctan_ratio_ae [CompleteSpace H]
    {ν PPos PNeg : Measure 𝒳} {pPos pNeg : 𝒳 → ℝ} {φ : 𝒳 → H} {vStar : H}
    (hPPos : PPos = ν.withDensity (fun x ↦ ENNReal.ofReal (pPos x)))
    (hPNeg : PNeg = ν.withDensity (fun x ↦ ENNReal.ofReal (pNeg x)))
    (hpPos_meas : Measurable pPos) (hpNeg_meas : Measurable pNeg)
    (hpPos_nn : ∀ x, 0 ≤ pPos x) (hpNeg_pos : ∀ x, 0 < pNeg x)
    (hIntPos : Integrable φ PPos) (hIntNeg : Integrable φ PNeg)
    (hvStar : ∀ x, ⟪vStar, φ x⟫_ℝ = Real.arctan (pPos x / pNeg x))
    (hsep : ∀ u : H, (∀ᵐ x ∂PNeg, ⟪u, φ x⟫_ℝ = 0) → u = 0) :
    IsStationaryScoreTarget PPos PNeg φ vStar := by
  have hgrad0 : popGradArcLoss PPos PNeg φ vStar = 0 := by
    rw [popGradArcLoss_apply, neg_add_eq_zero, hPPos, hPNeg]
    change ∫ x, Real.cos ⟪vStar, φ x⟫_ℝ • φ x ∂ν.withDensity
        (fun x ↦ (Real.toNNReal (pPos x) : ℝ≥0)) =
      ∫ x, Real.sin ⟪vStar, φ x⟫_ℝ • φ x ∂ν.withDensity
        (fun x ↦ (Real.toNNReal (pNeg x) : ℝ≥0))
    rw [integral_withDensity_eq_integral_smul hpPos_meas.real_toNNReal,
      integral_withDensity_eq_integral_smul hpNeg_meas.real_toNNReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hnn1 : ((Real.toNNReal (pPos x) : ℝ≥0) : ℝ) = pPos x := Real.coe_toNNReal _ (hpPos_nn x)
    have hnn2 : ((Real.toNNReal (pNeg x) : ℝ≥0) : ℝ) = pNeg x :=
      Real.coe_toNNReal _ (hpNeg_pos x).le
    simp_rw [show ∀ (r : ℝ≥0) (w : H), r • w = (r : ℝ) • w from fun _ _ ↦ rfl, hnn1, hnn2,
      smul_smul, hvStar x, Real.cos_arctan, Real.sin_arctan]
    congr 1; field_simp [(hpNeg_pos x).ne']
  have hrange : ∀ x, ⟪vStar, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2) := fun x ↦ by
    rw [hvStar x]; exact ⟨Real.arctan_nonneg.mpr (div_nonneg (hpPos_nn x) (hpNeg_pos x).le),
      (Real.arctan_lt_pi_div_two _).le⟩
  refine ⟨hgrad0, hrange, fun v hv0 hvr ↦ ?_⟩
  have heqPos := neg_add_eq_zero.mp ((popGradArcLoss_apply PPos PNeg φ v) ▸ hv0)
  have heqStar := neg_add_eq_zero.mp ((popGradArcLoss_apply PPos PNeg φ vStar) ▸ hgrad0)
  have hint_pos := ((integrable_cos_inner_smul hIntPos vStar).sub
    (integrable_cos_inner_smul hIntPos v)).congr (.of_forall fun x ↦ (sub_smul _ _ _).symm)
  have hint_neg := ((integrable_sin_inner_smul hIntNeg v).sub
    (integrable_sin_inner_smul hIntNeg vStar)).congr (.of_forall fun x ↦ (sub_smul _ _ _).symm)
  have hdiff : (∫ x, (Real.cos ⟪vStar, φ x⟫_ℝ - Real.cos ⟪v, φ x⟫_ℝ) • φ x ∂PPos) +
      (∫ x, (Real.sin ⟪v, φ x⟫_ℝ - Real.sin ⟪vStar, φ x⟫_ℝ) • φ x ∂PNeg) = 0 := by
    simp_rw [sub_smul]; rw [integral_sub (integrable_cos_inner_smul hIntPos vStar)
      (integrable_cos_inner_smul hIntPos v), integral_sub (integrable_sin_inner_smul hIntNeg v)
      (integrable_sin_inner_smul hIntNeg vStar), heqStar, heqPos]; abel
  let L : H →L[ℝ] ℝ := innerSL ℝ (v - vStar)
  have hinner0 : (∫ x, (⟪v, φ x⟫_ℝ - ⟪vStar, φ x⟫_ℝ) *
        (Real.cos ⟪vStar, φ x⟫_ℝ - Real.cos ⟪v, φ x⟫_ℝ) ∂PPos) +
      (∫ x, (⟪v, φ x⟫_ℝ - ⟪vStar, φ x⟫_ℝ) *
        (Real.sin ⟪v, φ x⟫_ℝ - Real.sin ⟪vStar, φ x⟫_ℝ) ∂PNeg) = 0 := by
    have h0 : L ((∫ x, (Real.cos ⟪vStar, φ x⟫_ℝ - Real.cos ⟪v, φ x⟫_ℝ) • φ x ∂PPos) +
        (∫ x, (Real.sin ⟪v, φ x⟫_ℝ - Real.sin ⟪vStar, φ x⟫_ℝ) • φ x ∂PNeg)) = 0 := by
      rw [hdiff, map_zero]
    rw [map_add, ← L.integral_comp_comm hint_pos, ← L.integral_comp_comm hint_neg] at h0
    convert h0 using 2 <;> refine integral_congr_ae (.of_forall fun x ↦ ?_) <;> simp [L, mul_comm]
  have hnn_pos : 0 ≤ ∫ x, (⟪v, φ x⟫_ℝ - ⟪vStar, φ x⟫_ℝ) *
      (Real.cos ⟪vStar, φ x⟫_ℝ - Real.cos ⟪v, φ x⟫_ℝ) ∂PPos :=
    integral_nonneg fun x ↦ mul_cos_sub_nonneg_of_Icc (hvr x) (hrange x)
  have hnn_neg : 0 ≤ ∫ x, (⟪v, φ x⟫_ℝ - ⟪vStar, φ x⟫_ℝ) *
      (Real.sin ⟪v, φ x⟫_ℝ - Real.sin ⟪vStar, φ x⟫_ℝ) ∂PNeg :=
    integral_nonneg fun x ↦ mul_sin_sub_nonneg_of_Icc (hvr x) (hrange x)
  have hae_zero : ∀ᵐ x ∂PNeg, (⟪v, φ x⟫_ℝ - ⟪vStar, φ x⟫_ℝ) *
      (Real.sin ⟪v, φ x⟫_ℝ - Real.sin ⟪vStar, φ x⟫_ℝ) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_sin_sub_nonneg_of_Icc (hvr x) (hrange x))
      ((L.integrable_comp hint_neg).congr (.of_forall fun x ↦ by simp [L, mul_comm]))).mp
      (by linarith)
  exact sub_eq_zero.mp (hsep (v - vStar) (hae_zero.mono fun x hx ↦ by
    rw [inner_sub_left, sub_eq_zero]; exact eq_of_mul_sin_sub_eq_zero_of_Icc (hvr x) (hrange x) hx))

/-- A measure with a strictly positive measurable density relative to an `IsOpenPosMeasure`
is itself an `IsOpenPosMeasure`. -/
theorem isOpenPosMeasure_withDensity_of_pos [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳]
    {ν : Measure 𝒳} [ν.IsOpenPosMeasure] {f : 𝒳 → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) :
    (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))).IsOpenPosMeasure := by
  refine ⟨fun U hUo hUne hU0 ↦ ?_⟩; rw [withDensity_apply _ hUo.measurableSet] at hU0
  have hae := (ae_restrict_iff' hUo.measurableSet).mpr
    ((setLIntegral_eq_zero_iff' hUo.measurableSet hf_meas.ennreal_ofReal.aemeasurable).mp hU0)
  have hnull : ν U = 0 := by
    rw [← Measure.restrict_apply_univ (μ := ν) U]
    exact measure_mono_null (fun x _ ↦ by simp [hf_pos x]) (ae_iff.mp hae)
  exact hUo.measure_ne_zero ν hUne hnull

/-- **Proposition 4 (`\label{prop.optimal.score}`, Appendix F)**: if
`PPos = ν.withDensity (ofReal ∘ pPos)` and `PNeg = ν.withDensity (ofReal ∘ pNeg)` with
`pPos ≥ 0`, `pNeg > 0` on `𝒳`, `ν` has full support (`IsOpenPosMeasure`), `φ` is continuous and
integrable wrt `PPos, PNeg`, and `vStar` is the unique element representing `arctan (pPos / pNeg)`,
then `IsStationaryScoreTarget PPos PNeg φ vStar` holds. -/
theorem isStationaryScoreTarget_of_eq_arctan_ratio [CompleteSpace H] [TopologicalSpace 𝒳]
    [OpensMeasurableSpace 𝒳] {ν PPos PNeg : Measure 𝒳} [ν.IsOpenPosMeasure]
    {pPos pNeg : 𝒳 → ℝ} {φ : 𝒳 → H} {vStar : H}
    (hPPos : PPos = ν.withDensity (fun x ↦ ENNReal.ofReal (pPos x)))
    (hPNeg : PNeg = ν.withDensity (fun x ↦ ENNReal.ofReal (pNeg x)))
    (hpPos_meas : Measurable pPos) (hpNeg_meas : Measurable pNeg)
    (hpPos_nn : ∀ x, 0 ≤ pPos x) (hpNeg_pos : ∀ x, 0 < pNeg x)
    (hφ_cont : Continuous φ) (hIntPos : Integrable φ PPos) (hIntNeg : Integrable φ PNeg)
    (hvStar : ∀ x, ⟪vStar, φ x⟫_ℝ = Real.arctan (pPos x / pNeg x))
    (hvStar_uniq : ∀ v, (∀ x, ⟪v, φ x⟫_ℝ = Real.arctan (pPos x / pNeg x)) → v = vStar) :
    IsStationaryScoreTarget PPos PNeg φ vStar := by
  have hOpenPos : PNeg.IsOpenPosMeasure :=
    hPNeg ▸ isOpenPosMeasure_withDensity_of_pos hpNeg_meas hpNeg_pos
  refine isStationaryScoreTarget_of_eq_arctan_ratio_ae hPPos hPNeg hpPos_meas hpNeg_meas
    hpPos_nn hpNeg_pos hIntPos hIntNeg hvStar fun u hu ↦ ?_
  have hall0 : (fun x ↦ ⟪u, φ x⟫_ℝ) = 0 :=
    Measure.eq_of_ae_eq (μ := PNeg) hu (continuous_const.inner hφ_cont) continuous_zero
  exact add_eq_left.mp (hvStar_uniq (vStar + u) fun x ↦ by
    simp [inner_add_left, congrFun hall0 x, hvStar x])

end StationaryTarget

section LocalInteriorRegion

/-- Uniform interior margin lemma (**Appendix D**): if `‖φ x‖ ≤ 1`, `⟪vStar, φ x⟫_ℝ ∈ [R₁, R₂]`
with `0 < R₁`, `R₂ < π / 2`, and `δ m → 0`, then for large `m` every `v ∈ closedBall vStar (δ m)`
satisfies `∀ x, ⟪v, φ x⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)`. -/
theorem forall_mem_Ioo_of_closedBall_of_Icc_arctan {𝒳 H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : 𝒳 → H} {pPos pNeg : 𝒳 → ℝ} {vStar : H}
    {R₁ R₂ : ℝ} {δ : ℕ → ℝ} (hφ : ∀ x, ‖φ x‖ ≤ 1) (hR₁ : 0 < R₁) (hR₂ : R₂ < Real.pi / 2)
    (h_atan : ∀ x, Real.arctan (pPos x / pNeg x) ∈ Set.Icc R₁ R₂)
    (hvStar : ∀ x, ⟪vStar, φ x⟫_ℝ = Real.arctan (pPos x / pNeg x))
    (hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ v ∈ Metric.closedBall vStar (δ m),
      ∀ x, ⟪v, φ x⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2) := by
  let ε : ℝ := min R₁ (Real.pi / 2 - R₂)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_lim ε (lt_min hR₁ (sub_pos.mpr hR₂))
  refine ⟨N, fun m hm v hv x ↦ ?_⟩
  have hδ_lt : δ m < ε := (le_abs_self (δ m)).trans_lt (by simpa [Real.dist_eq] using hN m hm)
  have hdiff : |⟪v, φ x⟫_ℝ - ⟪vStar, φ x⟫_ℝ| ≤ δ m := by
    rw [← inner_sub_left]
    calc |⟪v - vStar, φ x⟫_ℝ| ≤ ‖v - vStar‖ * ‖φ x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v - vStar‖ * 1 := mul_le_mul_of_nonneg_left (hφ x) (norm_nonneg _)
      _ ≤ δ m := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
  have hdiff_lt := abs_sub_lt_iff.mp (hdiff.trans_lt hδ_lt)
  have hmem := (hvStar x) ▸ h_atan x
  have hε1 : ε ≤ R₁ := min_le_left _ _
  have hε2 : ε ≤ Real.pi / 2 - R₂ := min_le_right _ _
  exact ⟨by linarith [hmem.1, hdiff_lt.2], by linarith [hmem.2, hdiff_lt.1]⟩

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Assumption 2 (`\label{ass.local.region}`)**: `δ` is a positive antitone sequence such that
on `(PPos ^ p.1) × (PNeg ^ p.2)`, every `v` in `closedBall vStar (δ (min p.1 p.2))` keeps all
sample inner products strictly in `(0, π / 2)` with probability tending to `1` as
`(p.1, p.2) → (atTop ×ˢ atTop)`. -/
def HasLocalInteriorRegion (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (vStar : H) (δ : ℕ → ℝ) : Prop :=
  Antitone δ ∧ (∀ n, 0 < δ n) ∧ Filter.Tendsto (fun p : ℕ × ℕ ↦
    ((Measure.pi fun _ : Fin p.1 ↦ PPos).prod (Measure.pi fun _ : Fin p.2 ↦ PNeg)).real
      {ω : (Fin p.1 → 𝒳) × (Fin p.2 → 𝒳) | ∀ v ∈ Metric.closedBall vStar (δ (min p.1 p.2)),
        (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
        (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))}) (Filter.atTop ×ˢ Filter.atTop) (𝓝 1)

/-- Unfolding identity for `HasLocalInteriorRegion`. -/
theorem hasLocalInteriorRegion_def (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (vStar : H)
    (δ : ℕ → ℝ) : HasLocalInteriorRegion PPos PNeg φ vStar δ = (Antitone δ ∧ (∀ n, 0 < δ n) ∧
    Filter.Tendsto (fun p : ℕ × ℕ ↦
      ((Measure.pi fun _ : Fin p.1 ↦ PPos).prod (Measure.pi fun _ : Fin p.2 ↦ PNeg)).real
        {ω : (Fin p.1 → 𝒳) × (Fin p.2 → 𝒳) | ∀ v ∈ Metric.closedBall vStar (δ (min p.1 p.2)),
          (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))})
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 1)) := rfl

@[simp, grind =]
theorem hasLocalInteriorRegion_iff {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H}
    {δ : ℕ → ℝ} : HasLocalInteriorRegion PPos PNeg φ vStar δ ↔ Antitone δ ∧ (∀ n, 0 < δ n) ∧
    Filter.Tendsto (fun p : ℕ × ℕ ↦
      ((Measure.pi fun _ : Fin p.1 ↦ PPos).prod (Measure.pi fun _ : Fin p.2 ↦ PNeg)).real
        {ω : (Fin p.1 → 𝒳) × (Fin p.2 → 𝒳) | ∀ v ∈ Metric.closedBall vStar (δ (min p.1 p.2)),
          (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))})
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 1) := Iff.rfl

/-- **Proposition 5 (`\label{prop.neigh}`, Appendix D)**: under bounded features `‖φ x‖ ≤ 1`,
uniform interior margin `arctan (pPos x / pNeg x) ∈ [R₁, R₂] ⊆ (0, π / 2)`, and a positive
antitone radius sequence `δ n → 0`, `HasLocalInteriorRegion` holds. -/
theorem hasLocalInteriorRegion_of_Icc_arctan (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] {φ : 𝒳 → H} {pPos pNeg : 𝒳 → ℝ} {vStar : H} {R₁ R₂ : ℝ}
    {δ : ℕ → ℝ} (hφ : ∀ x, ‖φ x‖ ≤ 1) (hR₁ : 0 < R₁) (hR₂ : R₂ < Real.pi / 2)
    (h_atan : ∀ x, Real.arctan (pPos x / pNeg x) ∈ Set.Icc R₁ R₂)
    (hvStar : ∀ x, ⟪vStar, φ x⟫_ℝ = Real.arctan (pPos x / pNeg x)) (hδ_anti : Antitone δ)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0)) :
    HasLocalInteriorRegion PPos PNeg φ vStar δ := by
  refine ⟨hδ_anti, hδ_pos, ?_⟩
  obtain ⟨N, hN⟩ := forall_mem_Ioo_of_closedBall_of_Icc_arctan hφ hR₁ hR₂ h_atan hvStar hδ_lim
  refine tendsto_const_nhds.congr' (Filter.eventually_iff_exists_mem.mpr ⟨Set.Ici N ×ˢ Set.Ici N,
    Filter.prod_mem_prod (Filter.Ici_mem_atTop N) (Filter.Ici_mem_atTop N), fun p hp ↦ ?_⟩)
  have huniv : {ω : (Fin p.1 → 𝒳) × (Fin p.2 → 𝒳) |
      ∀ v ∈ Metric.closedBall vStar (δ (min p.1 p.2)),
        (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
        (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun v hv ↦ ⟨fun i ↦ hN (min p.1 p.2) (le_min hp.1 hp.2) v hv (ω.1 i),
      fun j ↦ hN (min p.1 p.2) (le_min hp.1 hp.2) v hv (ω.2 j)⟩
  dsimp only; rw [huniv]; simp [measureReal_def]

end LocalInteriorRegion

section SpectralRangeCondition

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Assumption 3 (`\label{ass.2}`)**: range-space smoothness condition
`vStar ∈ ℛ((hessianOp PPos PNeg φ vStar) ^ β)`. -/
def InHessianRangePow (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (vStar : H) (β : ℝ) : Prop :=
  ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ν : s → ℝ),
    (∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) ∧ (∀ e, 0 ≤ ν e) ∧
    (∀ e, (ν e) ^ β = 0 → b.repr vStar e = 0) ∧ b.InSpectralSpace (fun e ↦ (ν e) ^ β) (-2) vStar

/-- Unfolding identity for `InHessianRangePow`. -/
theorem inHessianRangePow_def (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H) (vStar : H) (β : ℝ) :
    InHessianRangePow PPos PNeg φ vStar β = ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ν : s → ℝ),
      (∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) ∧ (∀ e, 0 ≤ ν e) ∧
      (∀ e, (ν e) ^ β = 0 → b.repr vStar e = 0) ∧
      b.InSpectralSpace (fun e ↦ (ν e) ^ β) (-2) vStar := rfl

@[simp, grind =]
theorem inHessianRangePow_iff {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H} {β : ℝ} :
    InHessianRangePow PPos PNeg φ vStar β ↔ ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ν : s → ℝ),
      (∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) ∧ (∀ e, 0 ≤ ν e) ∧
      (∀ e, (ν e) ^ β = 0 → b.repr vStar e = 0) ∧
      b.InSpectralSpace (fun e ↦ (ν e) ^ β) (-2) vStar := Iff.rfl

private lemma bounded_eigval_rpow_hessianOp {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {v₀ : H}
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ v₀ (b e) = ν e • b e) (hν : ∀ e, 0 ≤ ν e)
    {β : ℝ} (hβ : 0 ≤ β) : ∃ C, ∀ e, |(ν e) ^ β| ≤ C := by
  refine ⟨‖hessianOp PPos PNeg φ v₀‖ ^ β, fun e ↦ ?_⟩
  have hle : ν e ≤ ‖hessianOp PPos PNeg φ v₀‖ := calc
    ν e = ‖ν e • b e‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hν e), b.orthonormal.1 e, mul_one]
    _ = ‖hessianOp PPos PNeg φ v₀ (b e)‖ := by rw [heig e]
    _ ≤ ‖hessianOp PPos PNeg φ v₀‖ * ‖b e‖ := (hessianOp PPos PNeg φ v₀).le_opNorm _
    _ = ‖hessianOp PPos PNeg φ v₀‖ := by rw [b.orthonormal.1 e, mul_one]
  rw [abs_of_nonneg (Real.rpow_nonneg (hν e) β)]; exact Real.rpow_le_rpow (hν e) hle hβ

/-- Whenever `⟪v₀, φ x⟫_ℝ ∈ [0, π / 2]` for all `x`, `hessianOp PPos PNeg φ v₀`
admits a Hilbert basis of eigenvectors with nonnegative eigenvalues. -/
theorem exists_eigenbasis_hessianOp [CompleteSpace H] (PPos PNeg : Measure 𝒳) (φ : 𝒳 → H)
    {v₀ : H} (hv₀ : ∀ x, ⟪v₀, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ν : s → ℝ), ⇑b = ((↑) : s → H) ∧
      (∀ e, hessianOp PPos PNeg φ v₀ (b e) = ν e • b e) ∧ (∀ e, 0 ≤ ν e) := by
  have hcomp := isCompactOperator_hessianOp (PPos := PPos) (PNeg := PNeg) φ v₀
  have hpos := isPositive_hessianOp PPos PNeg φ hv₀
  obtain ⟨s, b, ν, hb, hev⟩ :=
    (hessianOp PPos PNeg φ v₀).exists_hilbertBasis_forall_hasEigenvector hcomp hpos.isSymmetric
  refine ⟨s, b, ν, hb, fun e ↦ by simpa [hb] using (hev e).apply_eq_smul, fun e ↦ ?_⟩
  have hap : hessianOp PPos PNeg φ v₀ (b e) = ν e • b e := by simpa [hb] using (hev e).apply_eq_smul
  have hnn := hpos.inner_nonneg_left (b e)
  rwa [hap, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    b.orthonormal.1 e, one_pow, mul_one] at hnn

/-- Equivalence between `InHessianRangePow` and membership in the range of
the fractional-power spectral multiplier `HilbertBasis.spectralPow`. -/
theorem inHessianRangePow_iff_exists_spectralPow {PPos PNeg : Measure 𝒳}
    {φ : 𝒳 → H} {vStar : H} {β : ℝ} (hβ : 0 ≤ β) : InHessianRangePow PPos PNeg φ vStar β ↔
      ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ν : s → ℝ) (hbd : ∃ C, ∀ e, |(ν e) ^ β| ≤ C),
        (∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) ∧ (∀ e, 0 ≤ ν e) ∧
        vStar ∈ Set.range (b.spectralPow ν β hbd) := by
  constructor
  · rintro ⟨s, b, ν, heig, hν, hker, hspec⟩
    have hbd := bounded_eigval_rpow_hessianOp heig hν hβ
    let c : s → ℝ := fun e ↦ ((ν e) ^ β)⁻¹ * b.repr vStar e
    have hc_mem : Memℓp c 2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mpr <| by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [HilbertBasis.inSpectralSpace_iff] at hspec
      exact hspec.congr fun e ↦ by
        rw [mul_pow, ← Real.rpow_natCast (((ν e) ^ β)⁻¹), Nat.cast_ofNat,
          Real.inv_rpow (Real.rpow_nonneg (hν e) β), ← Real.rpow_neg (Real.rpow_nonneg (hν e) β)]
    refine ⟨s, b, ν, hbd, heig, hν, b.repr.symm ⟨c, hc_mem⟩, b.repr.injective ?_⟩
    ext e; rw [b.repr_spectralPow, show b.repr (b.repr.symm ⟨c, hc_mem⟩) e = c e by simp]
    by_cases he : (ν e) ^ β = 0 <;> simp [c, he, hker]
  · rintro ⟨s, b, ν, hbd, heig, hν, ⟨g, rfl⟩⟩
    refine ⟨s, b, ν, heig, hν, fun e he ↦ by simp [b.repr_spectralPow, he], ?_⟩
    rw [HilbertBasis.inSpectralSpace_iff]
    refine Summable.of_nonneg_of_le (fun e ↦ mul_nonneg (Real.rpow_nonneg
        (Real.rpow_nonneg (hν e) β) _) (sq_nonneg _)) (fun e ↦ ?_)
      (by simpa [HilbertBasis.inSpectralSpace_iff] using b.inSpectralSpace_zero_exp ν g)
    rw [b.repr_spectralPow]
    by_cases he : (ν e) ^ β = 0
    · simp [he, sq_nonneg]
    · rw [Real.rpow_neg (Real.rpow_nonneg (hν e) β), Real.rpow_two, mul_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 he), one_mul]

end SpectralRangeCondition

/-! ### Appendix J: Log-likelihood ratio sample objective -/

section LogRatioObjective

variable {𝒳 E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unconstrained log-likelihood ratio sample objective from Appendix J
(`\label{eq.sample.obj.logratio}`). -/
noncomputable def logRatioSampleObj {nPos nNeg : ℕ} (h : 𝒳 → E) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : E) (v₀ : ℝ) : ℝ :=
  (nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin (Real.arctan (Real.exp (⟪v, h (xPos i)⟫_ℝ + v₀))) +
    (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos (Real.arctan (Real.exp (⟪v, h (xNeg j)⟫_ℝ + v₀)))

/-- Unfolding identity for `logRatioSampleObj`. -/
theorem logRatioSampleObj_def {nPos nNeg : ℕ} (h : 𝒳 → E) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : logRatioSampleObj h xPos xNeg = fun v v₀ ↦
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin (Real.arctan (Real.exp (⟪v, h (xPos i)⟫_ℝ + v₀))) +
        (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          Real.cos (Real.arctan (Real.exp (⟪v, h (xNeg j)⟫_ℝ + v₀))) := rfl

@[simp, grind =]
theorem logRatioSampleObj_apply {nPos nNeg : ℕ} (h : 𝒳 → E) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : E) (v₀ : ℝ) : logRatioSampleObj h xPos xNeg v v₀ =
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin (Real.arctan (Real.exp (⟪v, h (xPos i)⟫_ℝ + v₀))) +
        (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          Real.cos (Real.arctan (Real.exp (⟪v, h (xNeg j)⟫_ℝ + v₀))) := rfl

/-- Every value `arctan (exp t)` lies strictly inside `(0, π / 2)`. -/
theorem arctan_exp_mem_Ioo (t : ℝ) : Real.arctan (Real.exp t) ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨Real.arctan_pos.mpr (Real.exp_pos t), Real.arctan_lt_pi_div_two (Real.exp t)⟩

/-- Exponential-family arctangent-log-ratio identity. -/
theorem arctan_exp_log_div {pPos pNeg : 𝒳 → ℝ} (x : 𝒳) (hpPos : 0 < pPos x) (hpNeg : 0 < pNeg x) :
    Real.arctan (Real.exp (Real.log (pPos x / pNeg x))) = Real.arctan (pPos x / pNeg x) := by
  rw [Real.exp_log (div_pos hpPos hpNeg)]

/-- Exponential-family log-ratio identity for shared sufficient statistic `h`. -/
theorem arctan_exp_exponentialFamily {h : 𝒳 → E} {θPos θNeg : E} {cPos cNeg : ℝ}
    (hcPos : 0 < cPos) (hcNeg : 0 < cNeg) {pPos pNeg : 𝒳 → ℝ}
    (hpPos : ∀ x, pPos x = cPos * Real.exp ⟪θPos, h x⟫_ℝ)
    (hpNeg : ∀ x, pNeg x = cNeg * Real.exp ⟪θNeg, h x⟫_ℝ) (x : 𝒳) :
    Real.arctan (Real.exp (⟪θPos - θNeg, h x⟫_ℝ + Real.log (cPos / cNeg))) =
      Real.arctan (pPos x / pNeg x) := by
  rw [hpPos x, hpNeg x, Real.exp_add, Real.exp_log (div_pos hcPos hcNeg), inner_sub_left,
    Real.exp_sub]; congr 1; ring

/-- When `u : H` represents `x ↦ arctan (exp (⟪v, h x⟫_ℝ + v₀))`, `u ∈ arcFeasibleSet` and
`logRatioSampleObj h xPos xNeg v v₀ = -empiricalArcLoss φ xPos xNeg u`. -/
theorem logRatioSampleObj_eq_neg_empiricalArcLoss {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : 𝒳 → H} {h : 𝒳 → E} {nPos nNeg : ℕ}
    {xPos : Fin nPos → 𝒳} {xNeg : Fin nNeg → 𝒳} {v : E} {v₀ : ℝ} {u : H}
    (hu : ∀ x, ⟪u, φ x⟫_ℝ = Real.arctan (Real.exp (⟪v, h x⟫_ℝ + v₀))) :
    u ∈ arcFeasibleSet φ xPos xNeg ∧
      logRatioSampleObj h xPos xNeg v v₀ = -empiricalArcLoss φ xPos xNeg u :=
  ⟨⟨fun i ↦ Set.Ioo_subset_Icc_self (hu (xPos i) ▸ arctan_exp_mem_Ioo _),
    fun j ↦ Set.Ioo_subset_Icc_self (hu (xNeg j) ▸ arctan_exp_mem_Ioo _)⟩,
    by simp [logRatioSampleObj_apply, empiricalArcLoss_apply, hu]; ring⟩

end LogRatioObjective

/-! ### Concrete `[Nontrivial]` RKHS Witness on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitness
/-- Unit-norm feature map on `Bool` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def boolTwoFeature (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 10, if b then Real.sqrt (99 / 100) else -Real.sqrt (99 / 100)]

/-- Unfolding identity for `boolTwoFeature`. -/
theorem boolTwoFeature_def :
    boolTwoFeature = fun b ↦
      WithLp.toLp 2 ![1 / 10, if b then Real.sqrt (99 / 100) else -Real.sqrt (99 / 100)] := rfl

@[simp, grind =]
theorem boolTwoFeature_apply (b : Bool) :
    boolTwoFeature b =
      WithLp.toLp 2 ![1 / 10, if b then Real.sqrt (99 / 100) else -Real.sqrt (99 / 100)] := rfl

/-- Uniform probability measure on `Bool`. -/
noncomputable def boolTwoMeasure : Measure Bool := Measure.uniformOfFinset Finset.univ

/-- Unfolding identity for `boolTwoMeasure`. -/
theorem boolTwoMeasure_def : boolTwoMeasure = Measure.uniformOfFinset Finset.univ := rfl

/-- Stationary score target `vStar = (10 * π / 4, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def boolTwoTarget : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10 * Real.pi / 4, 0]

/-- Unfolding identity for `boolTwoTarget`. -/
theorem boolTwoTarget_def :
    boolTwoTarget = WithLp.toLp 2 ![10 * Real.pi / 4, 0] := rfl

instance instIsProbabilityMeasureBoolTwoMeasure : IsProbabilityMeasure boolTwoMeasure := by
  refine ⟨?_⟩; rw [boolTwoMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Uniform probability measure on `Bool` assigns measure `1 / 2` to each singleton. -/
@[simp] theorem boolTwoMeasure_apply_singleton (b : Bool) :
    boolTwoMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [boolTwoMeasure, Measure.uniformOfFinset_apply_singleton b]; simp

instance instIsOpenPosMeasureBoolTwoMeasure : boolTwoMeasure.IsOpenPosMeasure := by
  refine ⟨fun U _ ⟨b, hb⟩ hU0 ↦ ?_⟩
  have hsingle : boolTwoMeasure {b} = (2 : ℝ≥0∞)⁻¹ := boolTwoMeasure_apply_singleton b
  have hle : boolTwoMeasure {b} ≤ boolTwoMeasure U := measure_mono (Set.singleton_subset_iff.mpr hb)
  rw [hsingle, hU0] at hle; exact (ENNReal.inv_ne_zero.mpr (by simp)).elim (le_zero_iff.mp hle)

private lemma inner_boolTwoFeature (u : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    ⟪u, boolTwoFeature b⟫_ℝ = u 0 * (1 / 10) +
      u 1 * (if b then Real.sqrt (99 / 100) else -Real.sqrt (99 / 100)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [boolTwoFeature, mul_comm]
private lemma sqrt99_div_sqrt100_sq :
    Real.sqrt 99 / Real.sqrt 100 * (Real.sqrt 99 / Real.sqrt 100) = 99 / 100 := by
  rw [← sq, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
/-- Every feature vector `boolTwoFeature b` has unit norm `1`. -/
theorem norm_boolTwoFeature (b : Bool) : ‖boolTwoFeature b‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_boolTwoFeature]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, boolTwoFeature, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul, neg_neg,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 99)] <;>
    [rw [sqrt99_div_sqrt100_sq]; rw [sqrt99_div_sqrt100_sq]] <;> norm_num
/-- At `boolTwoTarget`, every sample inner product equals `π / 4`. -/
theorem inner_boolTwoTarget_boolTwoFeature (b : Bool) :
    ⟪boolTwoTarget, boolTwoFeature b⟫_ℝ = Real.pi / 4 := by
  rw [inner_boolTwoFeature]; simp [boolTwoTarget]; ring
/-- `boolTwoTarget` is the unique vector representing `arctan (1 / 1)`. -/
theorem eq_boolTwoTarget_of_inner_eq {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ b : Bool, ⟪v, boolTwoFeature b⟫_ℝ = Real.arctan (1 / 1)) : v = boolTwoTarget := by
  have htrue := hv true; have hfalse := hv false
  rw [inner_boolTwoFeature] at htrue hfalse
  simp only [↓reduceIte, Bool.false_eq_true, div_one, Real.arctan_one] at htrue hfalse
  have hv1 : v 1 = 0 := (mul_eq_zero.mp (by linarith :
    v 1 * Real.sqrt (99 / 100) = 0)).resolve_right (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hv0 : v 0 = 10 * Real.pi / 4 := by rw [hv1, zero_mul, add_zero] at htrue; linarith
  ext i; fin_cases i <;> [simpa [boolTwoTarget] using hv0; simpa [boolTwoTarget] using hv1]

/-- Verification of **Assumption 1** and **Proposition 4** on the two-point `Bool` witness. -/
theorem isStationaryScoreTarget_boolTwo :
    IsStationaryScoreTarget boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget :=
  isStationaryScoreTarget_of_eq_arctan_ratio (ν := boolTwoMeasure)
    (by simp : boolTwoMeasure = boolTwoMeasure.withDensity fun _ ↦ ENNReal.ofReal 1)
    (by simp : boolTwoMeasure = boolTwoMeasure.withDensity fun _ ↦ ENNReal.ofReal 1)
    measurable_const measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one)
    continuous_of_discreteTopology Integrable.of_finite Integrable.of_finite
    (fun b ↦ by rw [inner_boolTwoTarget_boolTwoFeature b, div_one, Real.arctan_one])
    (fun _ hv ↦ eq_boolTwoTarget_of_inner_eq hv)

/-- Verification of **Assumption 2** and **Proposition 5** on the two-point `Bool` witness. -/
theorem hasLocalInteriorRegion_boolTwo : HasLocalInteriorRegion boolTwoMeasure boolTwoMeasure
    boolTwoFeature boolTwoTarget (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) :=
  hasLocalInteriorRegion_of_Icc_arctan boolTwoMeasure boolTwoMeasure (pPos := fun _ ↦ 1)
    (pNeg := fun _ ↦ 1) (R₁ := Real.pi / 8) (R₂ := 3 * Real.pi / 8)
    (fun b ↦ (norm_boolTwoFeature b).le) (by positivity) (by linarith [Real.pi_pos])
    (fun _ ↦ by rw [div_one, Real.arctan_one]; exact ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩)
    (fun b ↦ by rw [inner_boolTwoTarget_boolTwoFeature b, div_one, Real.arctan_one])
    (fun _ _ hmn ↦ by gcongr) (fun _ ↦ by positivity) (by simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0)))

private lemma integral_boolTwoMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b : Bool, f b ∂boolTwoMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [integral_fintype .of_finite]
  have hr (b : Bool) : boolTwoMeasure.real {b} = (1 / 2 : ℝ) := by
    rw [measureReal_def, boolTwoMeasure, Measure.uniformOfFinset_apply_singleton b]; simp
  simp [hr]

/-- Verification of **Assumption 3** (`InHessianRangePow` at `β = 1`) on the two-point `Bool`
witness via diagonalization in the standard basis of `EuclideanSpace ℝ (Fin 2)`. -/
theorem inHessianRangePow_boolTwo :
    InHessianRangePow boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget 1 := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Set.range e
  let eqv : Fin 2 ≃ s := Equiv.ofInjective e e.orthonormal.linearIndependent.injective
  let b := HilbertBasis.mk ((orthonormal_subtype_range e.orthonormal.linearIndependent.injective).2
    e.orthonormal) (by rw [Subtype.range_coe]; exact le_of_eq e.dense_span.symm)
  let ν : s → ℝ := fun x ↦ if eqv.symm x = 0 then Real.sqrt 2 / 100 else 99 * Real.sqrt 2 / 100
  have he0 : e 0 = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [e]
  have he1 : e 1 = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp [e]
  have hhess (u : EuclideanSpace ℝ (Fin 2)) :
      hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget u = (Real.sqrt 2 / 2) •
        (InnerProductSpace.rankOne ℝ (boolTwoFeature true) (boolTwoFeature true) u +
          InnerProductSpace.rankOne ℝ (boolTwoFeature false) (boolTwoFeature false) u) := by
    have hPos := integral_boolTwoMeasure (fun x ↦ Real.sin ⟪boolTwoTarget, boolTwoFeature x⟫_ℝ •
      InnerProductSpace.rankOne ℝ (boolTwoFeature x) (boolTwoFeature x))
    have hNeg := integral_boolTwoMeasure (fun x ↦ Real.cos ⟪boolTwoTarget, boolTwoFeature x⟫_ℝ •
      InnerProductSpace.rankOne ℝ (boolTwoFeature x) (boolTwoFeature x))
    have hsin (x : Bool) : Real.sin ⟪boolTwoTarget, boolTwoFeature x⟫_ℝ = Real.sqrt 2 / 2 := by
      rw [inner_boolTwoTarget_boolTwoFeature x, Real.sin_pi_div_four]
    have hcos (x : Bool) : Real.cos ⟪boolTwoTarget, boolTwoFeature x⟫_ℝ = Real.sqrt 2 / 2 := by
      rw [inner_boolTwoTarget_boolTwoFeature x, Real.cos_pi_div_four]
    rw [hessianOp_def]; simp_rw [hsin] at hPos ⊢; simp_rw [hcos] at hNeg ⊢
    rw [hPos]; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply]; module
  have heig : ∀ x : s,
      hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget (b x) = ν x • b x := by
    intro x
    have hx_eq : b x = e (eqv.symm x) := by
      rw [show b x = (x : EuclideanSpace ℝ (Fin 2)) by simp [b, HilbertBasis.coe_mk]]
      simpa [eqv] using
        (Equiv.apply_ofInjective_symm e.orthonormal.linearIndependent.injective x).symm
    rw [hx_eq, hhess]; by_cases hk : eqv.symm x = 0
    · have h0 (b' : Bool) : ⟪boolTwoFeature b', e 0⟫_ℝ = 1 / 10 := by
        rw [real_inner_comm, inner_boolTwoFeature, he0]; simp
      rw [hk, show ν x = Real.sqrt 2 / 100 by simp [ν, hk], InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, h0, h0, he0]
      ext j; fin_cases j
      · simp [boolTwoFeature]; ring
      · simp [boolTwoFeature]
    · have hk1 : eqv.symm x = 1 := by omega
      have h1 (b' : Bool) : ⟪boolTwoFeature b', e 1⟫_ℝ =
          if b' then Real.sqrt (99 / 100) else -Real.sqrt (99 / 100) := by
        rw [real_inner_comm, inner_boolTwoFeature, he1]; simp
      rw [hk1, show ν x = 99 * Real.sqrt 2 / 100 by simp [ν, hk1], InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, h1, h1, he1]
      ext j; fin_cases j
      · simp [boolTwoFeature]
      · simp [boolTwoFeature, sqrt99_div_sqrt100_sq]; ring
  have hν_pos : ∀ x : s, 0 < ν x := fun x ↦ by dsimp [ν]; split_ifs <;> positivity
  refine ⟨s, b, ν, heig, fun x ↦ (hν_pos x).le, fun x hx ↦ ?_, ?_⟩
  · rw [Real.rpow_one] at hx; exact absurd hx (hν_pos x).ne'
  · rw [HilbertBasis.inSpectralSpace_iff]
    let _ : Fintype s := Fintype.ofFinite s; exact (hasSum_fintype _).summable

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` over `Bool`. -/
theorem existsUnique_empiricalArcEstimator_boolTwo : Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    IsStationaryScoreTarget boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget ∧
    HasLocalInteriorRegion boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget
      (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) ∧
    InHessianRangePow boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget 1 ∧
    (∃! v : EuclideanSpace ℝ (Fin 2), v ∈ arcFeasibleSet boolTwoFeature ![true] ![false] ∧
      IsMinOn (regArcObj boolTwoFeature ![true] ![false] 1)
        (arcFeasibleSet boolTwoFeature ![true] ![false]) v) :=
  ⟨inferInstance, isStationaryScoreTarget_boolTwo, hasLocalInteriorRegion_boolTwo,
    inHessianRangePow_boolTwo,
    existsUnique_isMinOn_regArcObj boolTwoFeature ![true] ![false] zero_lt_one⟩

end ConcreteWitness

end Papers.arxiv_2110_09651
