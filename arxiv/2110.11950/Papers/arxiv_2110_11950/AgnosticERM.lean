module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Javanmard and Mohammad Mehrabi, "Adversarial robustness for latent models: Revisiting the
robust-standard accuracies tradeoff", arXiv:2110.11950 (v2), https://arxiv.org/abs/2110.11950.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2110_11950.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Structure-Agnostic Linear Classifiers and Adversarial ERM (`arXiv:2110.11950`)

Formalizes Section 3.3 and Appendix A.6 (`\label{thm: agnostic}`) of Javanmard and Mehrabi
(`arXiv:2110.11950v2`) under standard Lean axioms (`linearClassifier`, `logisticLoss`,
`advErmLoss`, `advErmSimplifiedLoss`, `boundaryRisk_linearClassifier_le`,
`lpBoundaryRisk_linearClassifier_le`, `tendsto_lpBoundaryRisk_linearClassifier`,
`starProjection_ker_transpose_eq_zero_of_isMinOn`, `lpBoundaryRisk_advErm_le`, and
`tendsto_lpBoundaryRisk_advErm`).
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2110_11950

/-! ### Linear classifiers, logistic loss, and adversarial ERM objective -/

section LinearClassifierAndLoss

/-- Linear binary sign classifier `h_θ(x) = sign(⟪x, θ⟫)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linearClassifier {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  binarySign ⟪x, θ⟫

/-- Definitional unfolding of `linearClassifier`. -/
theorem linearClassifier_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    linearClassifier θ = fun x ↦ binarySign ⟪x, θ⟫ := (rfl)

@[simp] theorem linearClassifier_apply {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) :
    linearClassifier θ x = binarySign ⟪x, θ⟫ := (rfl)

/-- Every output of `linearClassifier θ` lies in `{1, -1}`. -/
theorem linearClassifier_mem {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) :
    linearClassifier θ x = 1 ∨ linearClassifier θ x = -1 := binarySign_mem _

/-- At `θ = 0`, `linearClassifier 0` is identically `-1`. -/
theorem linearClassifier_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linearClassifier (0 : EuclideanSpace ℝ (Fin d)) x = -1 := by simp

/-- `linearClassifier θ` is Borel measurable. -/
@[fun_prop] theorem measurable_linearClassifier {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (linearClassifier θ) :=
  linearClassifier_def θ ▸
    measurable_binarySign.comp (continuous_id.inner continuous_const).measurable

/-- Standard logistic loss `ℓ(t) = log(1 + exp(-t))` (`sample_paper_aj8.tex`). -/
noncomputable def logisticLoss (t : ℝ) : ℝ := Real.log (1 + Real.exp (-t))

/-- Definitional unfolding of `logisticLoss`. -/
theorem logisticLoss_def : logisticLoss = fun t ↦ Real.log (1 + Real.exp (-t)) := (rfl)

@[simp] theorem logisticLoss_apply (t : ℝ) :
    logisticLoss t = Real.log (1 + Real.exp (-t)) := (rfl)

/-- `logisticLoss` is strictly positive everywhere. -/
theorem logisticLoss_pos (t : ℝ) : 0 < logisticLoss t :=
  Real.log_pos (by linarith [Real.exp_pos (-t)])

/-- `logisticLoss` is nonnegative everywhere. -/
theorem logisticLoss_nonneg (t : ℝ) : 0 ≤ logisticLoss t := (logisticLoss_pos t).le

/-- `logisticLoss` is strictly decreasing on `ℝ`. -/
theorem strictAnti_logisticLoss : StrictAnti logisticLoss := fun a b hab ↦ by
  rw [logisticLoss_apply, logisticLoss_apply]
  exact Real.log_lt_log (add_pos zero_lt_one (Real.exp_pos (-b))) (by gcongr)

/-- `logisticLoss` is continuous on `ℝ`. -/
theorem continuous_logisticLoss : Continuous logisticLoss :=
  logisticLoss_def ▸ (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log
    fun x ↦ (add_pos zero_lt_one (Real.exp_pos (-x))).ne'

/-- Adversarial ERM objective `(1 / n) ∑_i sup_{u ∈ B_ε(x_i)} ℓ(y_i ⟪u, θ⟫)`. -/
noncomputable def advErmLoss {d n : ℕ} (ℓ : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, sSup ((fun u ↦ ℓ (y i * ⟪u, θ⟫)) '' Metric.closedBall (x i) ε)

/-- Definitional unfolding of `advErmLoss`. -/
theorem advErmLoss_def {d n : ℕ} (ℓ : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ε : ℝ) : advErmLoss ℓ x y ε = fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      sSup ((fun u ↦ ℓ (y i * ⟪u, θ⟫)) '' Metric.closedBall (x i) ε) := (rfl)

@[simp] theorem advErmLoss_apply {d n : ℕ} (ℓ : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : advErmLoss ℓ x y ε θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        sSup ((fun u ↦ ℓ (y i * ⟪u, θ⟫)) '' Metric.closedBall (x i) ε) := (rfl)

/-- Closed-form simplified adversarial ERM objective `(1 / n) ∑_i ℓ(y_i ⟪x_i, θ⟫ - ε ‖θ‖)`
(`\label{eq: tmp9}`, `\label{eq: agnostic-ERM}`). -/
noncomputable def advErmSimplifiedLoss {d n : ℕ} (ℓ : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (y i * ⟪x i, θ⟫ - ε * ‖θ‖)

/-- Definitional unfolding of `advErmSimplifiedLoss`. -/
theorem advErmSimplifiedLoss_def {d n : ℕ} (ℓ : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ε : ℝ) : advErmSimplifiedLoss ℓ x y ε = fun θ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (y i * ⟪x i, θ⟫ - ε * ‖θ‖) := (rfl)

@[simp] theorem advErmSimplifiedLoss_apply {d n : ℕ} (ℓ : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : advErmSimplifiedLoss ℓ x y ε θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (y i * ⟪x i, θ⟫ - ε * ‖θ‖) := (rfl)

end LinearClassifierAndLoss

/-! ### Orthogonal decomposition along `ker Wᵀ` and `range W` -/

section KernelRangeDecomposition

private lemma toEuclideanLin_transpose_eq_adjoint {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    Wᵀ.toEuclideanLin = LinearMap.adjoint W.toEuclideanLin := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial W,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- The kernel of `Wᵀ` equals the orthogonal complement `(range W)ᗮ`. -/
theorem ker_transpose_eq_orthogonal_range {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    LinearMap.ker Wᵀ.toEuclideanLin = (LinearMap.range W.toEuclideanLin)ᗮ := by
  ext u; rw [LinearMap.mem_ker, Submodule.mem_orthogonal]; constructor
  · rintro hu _ ⟨z, rfl⟩; rw [toEuclideanLin_transpose_eq_adjoint] at hu
    change ⟪W.toEuclideanLin z, u⟫ = 0
    rw [← LinearMap.adjoint_inner_right W.toEuclideanLin z u, hu, inner_zero_right]
  · intro hu; rw [toEuclideanLin_transpose_eq_adjoint, ← inner_self_eq_zero (𝕜 := ℝ)]
    have hadj := hu _ ⟨LinearMap.adjoint W.toEuclideanLin u, rfl⟩
    rwa [← LinearMap.adjoint_inner_right] at hadj

/-- The orthogonal complement of `ker Wᵀ` equals `range W`. -/
theorem orthogonal_ker_transpose_eq_range {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    (LinearMap.ker Wᵀ.toEuclideanLin)ᗮ = LinearMap.range W.toEuclideanLin := by
  have := Submodule.HasOrthogonalProjection.ofCompleteSpace (LinearMap.range W.toEuclideanLin)
  rw [ker_transpose_eq_orthogonal_range, Submodule.orthogonal_orthogonal]

/-- Every `θ` decomposes as `θ = P_{ker Wᵀ}(θ) + W α` for some `α`. -/
theorem exists_decomposition_ker_transpose {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ∃ α : EuclideanSpace ℝ (Fin k),
      θ = (LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ + W.toEuclideanLin α := by
  let K := LinearMap.ker Wᵀ.toEuclideanLin
  obtain ⟨α, hα⟩ : Kᗮ.starProjection θ ∈ LinearMap.range W.toEuclideanLin :=
    orthogonal_ker_transpose_eq_range W ▸ Submodule.starProjection_apply_mem Kᗮ θ
  exact ⟨α, (hα ▸ Submodule.starProjection_add_starProjection_orthogonal (K := K) θ).symm⟩

/-- Pythagoras identity `‖θ‖² = ‖P_{ker Wᵀ}(θ)‖² + ‖W α‖²` (`\label{thm: agnostic}`). -/
theorem norm_sq_eq_starProjection_ker_transpose_add {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) {α : EuclideanSpace ℝ (Fin k)}
    (hα : θ = (LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ + W.toEuclideanLin α) :
    ‖θ‖ ^ 2 =
      ‖(LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ‖ ^ 2 + ‖W.toEuclideanLin α‖ ^ 2 :=
  add_left_cancel (hα.symm.trans (Submodule.starProjection_add_starProjection_orthogonal
    (K := LinearMap.ker Wᵀ.toEuclideanLin) θ).symm) ▸
    Submodule.norm_sq_eq_add_norm_sq_starProjection θ (LinearMap.ker Wᵀ.toEuclideanLin)

/-- Singular value lower bound `σ_min(W) ‖W α‖ ≤ ‖Wᵀ W α‖` (`supplement2.tex`). -/
theorem minSingularValue_mul_norm_toEuclideanLin_le {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) (α : EuclideanSpace ℝ (Fin k)) :
    minSingularValue W * ‖W.toEuclideanLin α‖ ≤ ‖(Wᵀ * W).toEuclideanLin α‖ := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  have hsq : ‖W.toEuclideanLin α‖ ^ 2 ≤ ‖α‖ * ‖(Wᵀ * W).toEuclideanLin α‖ := by
    calc ‖W.toEuclideanLin α‖ ^ 2
        = ⟪W.toEuclideanLin α, W.toEuclideanLin α⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪α, LinearMap.adjoint W.toEuclideanLin (W.toEuclideanLin α)⟫ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪α, (Wᵀ * W).toEuclideanLin α⟫ := by
          rw [← toEuclideanLin_transpose_eq_adjoint, ← LinearMap.comp_apply,
            ← Matrix.toLpLin_mul_same 2]
      _ ≤ ‖α‖ * ‖(Wᵀ * W).toEuclideanLin α‖ := real_inner_le_norm _ _
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hα)
  calc (minSingularValue W * ‖W.toEuclideanLin α‖) * ‖α‖
      = (minSingularValue W * ‖α‖) * ‖W.toEuclideanLin α‖ := by ring
    _ ≤ ‖W.toEuclideanLin α‖ * ‖W.toEuclideanLin α‖ :=
        mul_le_mul_of_nonneg_right (minSingularValue_mul_norm_le hW α) (norm_nonneg _)
    _ = ‖W.toEuclideanLin α‖ ^ 2 := (sq _).symm
    _ ≤ ‖(Wᵀ * W).toEuclideanLin α‖ * ‖α‖ := by
        linarith [mul_comm ‖α‖ ‖(Wᵀ * W).toEuclideanLin α‖]

/-- Equivalence between `Wᵀ θ ≠ 0` and `‖P_{ker Wᵀ}(θ)‖ < ‖θ‖`, guarding against
`0 ^ (-1/2) = 0` totalization defaults when `θ ∈ ker Wᵀ`. -/
theorem toEuclideanLin_transpose_ne_zero_iff_norm_starProjection_lt {d k : ℕ}
    (W : Matrix (Fin d) (Fin k) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Wᵀ.toEuclideanLin θ ≠ 0 ↔ ‖(LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ‖ < ‖θ‖ := by
  let K := LinearMap.ker Wᵀ.toEuclideanLin
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection θ K
  have hker : Wᵀ.toEuclideanLin θ = 0 ↔ Kᗮ.starProjection θ = 0 := by
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm (a := θ),
      Submodule.starProjection_eq_self_iff]; rfl
  refine ⟨fun hne ↦ ?_, fun hlt heq ↦ ?_⟩
  · have := sq_pos_of_pos (norm_pos_iff.mpr (mt hker.mpr hne))
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg θ) (by linarith)
  · rw [hker.mp heq, norm_zero, zero_pow two_ne_zero, add_zero] at hpyth
    linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero]

/-- Whenever `Wᵀ θ ≠ 0`, the projection factor `1 - ‖P_{ker Wᵀ}(θ)‖² / ‖θ‖²` is positive. -/
theorem one_sub_norm_starProjection_sq_div_pos {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : Wᵀ.toEuclideanLin θ ≠ 0) :
    0 < 1 - ‖(LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ‖ ^ 2 / ‖θ‖ ^ 2 := by
  have hlt := (toEuclideanLin_transpose_ne_zero_iff_norm_starProjection_lt W θ).mp hθ
  rw [sub_pos, div_lt_one (sq_pos_of_pos (lt_of_le_of_lt (norm_nonneg _) hlt))]
  exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero

end KernelRangeDecomposition

/-! ### Boundary risk bounds for general linear classifiers (`thm: agnostic`, Part 1) -/

section GeneralLinearClassifier

private lemma exists_mul_le_zero_of_sInf_ball_le_zero {E : Type*} {B : Set E} {x : E}
    (hx : x ∈ B) {h : E → ℝ} (hh : ∀ u, h u = 1 ∨ h u = -1)
    (hinf : sInf ((fun x' ↦ h x * h x') '' B) ≤ 0) : ∃ x' ∈ B, h x * h x' ≤ 0 := by
  by_contra hnot; push Not at hnot
  have hne : ((fun x' ↦ h x * h x') '' B).Nonempty := ⟨h x * h x, x, hx, rfl⟩
  have hge1 : ∀ r ∈ (fun x' ↦ h x * h x') '' B, (1 : ℝ) ≤ r := by
    rintro _ ⟨x', hx', rfl⟩; have hpos := hnot x' hx'; dsimp only
    rcases hh x with h1 | h1 <;> rcases hh x' with h2 | h2 <;> rw [h1, h2] at hpos ⊢ <;> linarith
  linarith [le_csInf hne hge1]

private lemma lpBoundaryRisk_eq_zero_of_empty {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsFiniteMeasure P] {p ε : ℝ} (hε : 0 ≤ ε)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1)
    (huniq : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ∀ x' ∈ lpClosedBall q.1 p ε, ¬ (h q.1 * h x' ≤ 0)) : lpBoundaryRisk P p ε h = 0 := by
  rw [lpBoundaryRisk_eq P p hε hm hh hy]
  have hempty : {q : EuclideanSpace ℝ (Fin d) × ℝ | 0 ≤ h q.1 * q.2 ∧
      sInf ((fun x' ↦ h q.1 * h x') '' lpClosedBall q.1 p ε) ≤ 0} = ∅ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hinf; obtain ⟨x', hx', hle⟩ :=
      exists_mul_le_zero_of_sInf_ball_le_zero (self_mem_lpClosedBall q.1 p hε) hh hinf
    exact huniq q x' hx' hle
  rw [hempty, measureReal_empty]

private lemma gaussianReal_real_Icc_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal m v).real (Set.Icc a b) ≤ (b - a) / Real.sqrt (2 * Real.pi * v) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m hv (Set.Icc a b), ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg m v x)]
  have hle : ∀ x, gaussianPDFReal m v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := fun x ↦ by
    rw [gaussianPDFReal_def]; dsimp only
    have hexp : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)
  exact (integral_mono_of_nonneg (ae_of_all _ (gaussianPDFReal_nonneg m v))
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (ae_of_all _ hle)).trans_eq (by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ← div_eq_mul_inv])

private lemma tendsto_lpBoundaryRisk_gmm_id
    (k : ℕ → ℕ) (π : ℕ → unitInterval) (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d))) (θ : ∀ d, EuclideanSpace ℝ (Fin d))
    {p : ℝ} (ε F : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hle : ∀ᶠ d in Filter.atTop, lpBoundaryRisk (gmmJointMeasure (π d) (W d) id (μ d)) p (ε d)
      (linearClassifier (θ d)) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * F d)
    (hF : Filter.Tendsto F Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun d ↦ lpBoundaryRisk (gmmJointMeasure (π d) (W d) id (μ d)) p (ε d)
      (linearClassifier (θ d))) Filter.atTop (𝓝 0) := by
  have hG : Filter.Tendsto (fun d ↦ (Real.sqrt (2 * Real.pi))⁻¹ * F d) Filter.atTop (𝓝 0) := by
    have h := hF.const_mul (Real.sqrt (2 * Real.pi))⁻¹; rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG ?_ hle
  filter_upwards [hε] with d hdε
  have : IsProbabilityMeasure (gmmJointMeasure (π d) (W d) id (μ d)) :=
    isProbabilityMeasure_gmmJointMeasure (π d) (W d) measurable_id (μ d)
  exact lpBoundaryRisk_nonneg _ p hdε (measurable_linearClassifier (θ d))
    (linearClassifier_mem (θ d)) (ae_snd_gmmJointMeasure (π d) (W d) measurable_id (μ d))

/-- When `θ = 0`, `linearClassifier 0` is constant and its `ℓ_p` boundary risk vanishes. -/
theorem lpBoundaryRisk_linearClassifier_zero {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsFiniteMeasure P]
    (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    lpBoundaryRisk P p ε (linearClassifier (0 : EuclideanSpace ℝ (Fin d))) = 0 :=
  lpBoundaryRisk_eq_zero_of_empty P hε (measurable_linearClassifier 0)
    (linearClassifier_mem 0) hy fun _ _ _ ↦ by simp only [linearClassifier_zero]; norm_num

/-- When `θ = 0`, the `ℓ₂` boundary risk of `linearClassifier 0` vanishes. -/
theorem boundaryRisk_linearClassifier_zero {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsFiniteMeasure P] {ε : ℝ} (hε : 0 ≤ ε) (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    boundaryRisk P ε (linearClassifier (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  simpa only [lpBoundaryRisk_two_eq] using lpBoundaryRisk_linearClassifier_zero P 2 hε hy

/-- For `p ≥ 2` and `ε = 0`, any `{±1}`-valued measurable classifier has zero `ℓ_p`
boundary risk. -/
theorem lpBoundaryRisk_radius_zero {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsFiniteMeasure P] {p : ℝ} (hp : 2 ≤ p) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    lpBoundaryRisk P p 0 h = 0 :=
  lpBoundaryRisk_eq_zero_of_empty P le_rfl hm hh hy fun q x' hx' hle ↦ by
    have hdist : dist x' q.1 ≤ 0 := by
      simpa [Metric.mem_closedBall] using lpClosedBall_subset_closedBall q.1 hp 0 hx'
    rw [dist_eq_norm] at hdist
    rw [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _)))] at hle
    rcases hh q.1 with h1 | h1 <;> rw [h1] at hle <;> linarith

/-- Intermediate `ℓ₂` boundary risk bound (`\label{eq: agnostic-tmp1}` in `supplement2.tex`):
for `Wᵀ θ ≠ 0` and `ε ≥ 0`, `BR(h_θ) ≤ ε ‖θ‖ / (√(2π) ‖Wᵀ θ‖)`. -/
theorem boundaryRisk_linearClassifier_le_norm_div {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (μ : EuclideanSpace ℝ (Fin k))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : Wᵀ.toEuclideanLin θ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryRisk (gmmJointMeasure π W id μ) ε (linearClassifier θ) ≤
      ε * ‖θ‖ / (Real.sqrt (2 * Real.pi) * ‖Wᵀ.toEuclideanLin θ‖) := by
  set P := gmmJointMeasure π W id μ
  have : IsProbabilityMeasure P := isProbabilityMeasure_gmmJointMeasure π W measurable_id μ
  have hh := linearClassifier_mem θ; have hy := ae_snd_gmmJointMeasure π W measurable_id μ
  rw [boundaryRisk_eq P hε (measurable_linearClassifier θ) hh hy]
  set r : ℝ := ε * ‖θ‖
  set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q | (q.2 = 1 ∧ ⟪q.1, θ⟫ ∈ Set.Icc 0 r) ∨ (q.2 = -1 ∧ ⟪q.1, θ⟫ ∈ Set.Icc (-r) 0)}
  have hf : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪q.1, θ⟫) :=
    (continuous_id.inner continuous_const).measurable.comp measurable_fst
  have hS_meas : MeasurableSet S :=
    ((measurableSet_eq_fun measurable_snd measurable_const).inter
      (measurableSet_Icc.preimage hf)).union
    ((measurableSet_eq_fun measurable_snd measurable_const).inter (measurableSet_Icc.preimage hf))
  have hBR_le_S : P.real {q | 0 ≤ linearClassifier θ q.1 * q.2 ∧
      sInf ((fun x' ↦ linearClassifier θ q.1 * linearClassifier θ x') ''
        Metric.closedBall q.1 ε) ≤ 0} ≤ P.real S := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (hy.mono fun q hqy hq ↦ ?_))
    obtain ⟨x', hx'B, hx'le⟩ :=
      exists_mul_le_zero_of_sInf_ball_le_zero (Metric.mem_closedBall_self hε) hh hq.2
    rw [Metric.mem_closedBall, dist_eq_norm] at hx'B
    have hdiff : |⟪q.1, θ⟫ - ⟪x', θ⟫| ≤ r := by
      rw [← inner_sub_left]; exact (abs_real_inner_le_norm _ _).trans
        (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hx'B (norm_nonneg θ))
    rcases hqy with hq_pos | hq_neg
    · have hq1 := (hh q.1).resolve_right fun h1 ↦ by
        have h0 := hq.1; rw [h1, hq_pos] at h0; linarith
      have hx'1 := (hh x').resolve_left fun h1 ↦ by rw [hq1, h1] at hx'le; linarith
      exact Or.inl ⟨hq_pos, (binarySign_eq_one_iff.mp hq1).le,
        by linarith [binarySign_eq_neg_one_iff.mp hx'1, (abs_le.mp hdiff).2]⟩
    · have hq1 := (hh q.1).resolve_left fun h1 ↦ by
        have h0 := hq.1; rw [h1, hq_neg] at h0; linarith
      have hx'1 := (hh x').resolve_right fun h1 ↦ by rw [hq1, h1] at hx'le; linarith
      exact Or.inr ⟨hq_neg, by linarith [binarySign_eq_one_iff.mp hx'1, (abs_le.mp hdiff).1],
        binarySign_eq_neg_one_iff.mp hq1⟩
  set v : EuclideanSpace ℝ (Fin k) := Wᵀ.toEuclideanLin θ
  have hv_inner : ∀ z, ⟪W.toEuclideanLin z, θ⟫ = ⟪v, z⟫ := fun z ↦ by
    dsimp only [v]; rw [toEuclideanLin_transpose_eq_adjoint,
      ← LinearMap.adjoint_inner_right W.toEuclideanLin z θ, real_inner_comm]
  have hS1 : {z | (coordMap id (W.toEuclideanLin z), (1 : ℝ)) ∈ S} =
      (fun z ↦ ⟪v, z⟫) ⁻¹' Set.Icc 0 r := by ext z; simp [S, hv_inner z]; norm_num
  have hS2 : {z | (coordMap id (W.toEuclideanLin z), (-1 : ℝ)) ∈ S} =
      (fun z ↦ ⟪v, z⟫) ⁻¹' Set.Icc (-r) 0 := by ext z; simp [S, hv_inner z]; norm_num
  have hL_meas : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪v, z⟫) :=
    (continuous_const.inner continuous_id).measurable
  set v0 : ℝ≥0 := (‖v‖ ^ 2).toNNReal
  have hv0_coe : (v0 : ℝ) = ‖v‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hθ
  have hv0_ne : v0 ≠ 0 := fun h0 ↦
    (sq_pos_of_pos hnorm_pos).ne' (hv0_coe ▸ congrArg NNReal.toReal h0)
  have hsqrt_v0 : Real.sqrt (2 * Real.pi * v0) = Real.sqrt (2 * Real.pi) * ‖v‖ := by
    rw [hv0_coe, Real.sqrt_mul (by positivity), Real.sqrt_sq hnorm_pos.le]
  have hterm : ∀ (m₀ : EuclideanSpace ℝ (Fin k)) {a b : ℝ}, a ≤ b → b - a = r →
      (multivariateGaussian m₀ (1 : Matrix (Fin k) (Fin k) ℝ)).real
        ((fun z ↦ ⟪v, z⟫) ⁻¹' Set.Icc a b) ≤ r / (Real.sqrt (2 * Real.pi) * ‖v‖) :=
    fun m₀ {a b} hab hba ↦ by
      rw [← map_measureReal_apply hL_meas measurableSet_Icc,
        TauCeti.Probability.map_inner_multivariateGaussian m₀ v Matrix.PosSemidef.one,
        Matrix.toLpLin_one 2, LinearMap.id_apply, real_inner_self_eq_norm_sq]
      simpa [hsqrt_v0, hba] using gaussianReal_real_Icc_le ⟪v, m₀⟫ hv0_ne hab
  have hr_nn : 0 ≤ r := mul_nonneg hε (norm_nonneg θ)
  refine hBR_le_S.trans ?_; rw [measureReal_gmmJointMeasure π W measurable_id μ hS_meas, hS1, hS2]
  linarith [mul_le_mul_of_nonneg_left (hterm μ hr_nn (sub_zero r)) π.2.1,
    mul_le_mul_of_nonneg_left (hterm (-μ) (neg_nonpos.mpr hr_nn) (zero_sub (-r) ▸ neg_neg r))
      (sub_nonneg.mpr π.2.2)]

/-- Non-asymptotic `ℓ₂` boundary risk bound for a general linear classifier `h_θ`
(`BR(h_θ) ≤ (√(2π))⁻¹ * (ε / σ_min(W) * (1 - ‖P_{ker Wᵀ}(θ)‖² / ‖θ‖²)⁻¹/²)`). -/
theorem boundaryRisk_linearClassifier_le {d k : ℕ} (π : unitInterval)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : Function.Injective W.mulVec)
    (μ : EuclideanSpace ℝ (Fin k)) {θ : EuclideanSpace ℝ (Fin d)} (hθ : Wᵀ.toEuclideanLin θ ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryRisk (gmmJointMeasure π W id μ) ε (linearClassifier θ) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (ε / minSingularValue W *
        (1 - ‖(LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ‖ ^ 2 / ‖θ‖ ^ 2) ^
          (-(1 : ℝ) / 2)) := by
  let K := LinearMap.ker Wᵀ.toEuclideanLin
  obtain ⟨α, hα⟩ := exists_decomposition_ker_transpose W θ
  have hk0 : Wᵀ.toEuclideanLin (K.starProjection θ) = 0 := Submodule.starProjection_apply_mem K θ
  have hWα_ne : W.toEuclideanLin α ≠ 0 := fun h0 ↦ hθ <| by
    rw [hα, map_add, hk0, zero_add, h0, map_zero]
  have hk_ne : NeZero k := ⟨fun hk' ↦ hWα_ne (by
    have hα0 : α = 0 := by subst hk'; exact Subsingleton.elim α 0
    rw [hα0, map_zero])⟩
  have hWα_pos : 0 < ‖W.toEuclideanLin α‖ := norm_pos_iff.mpr hWα_ne
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr fun h0 ↦ hθ (by rw [h0, map_zero])
  have hWT_pos : 0 < ‖Wᵀ.toEuclideanLin θ‖ := norm_pos_iff.mpr hθ
  have hratio_le : ‖W.toEuclideanLin α‖ / ‖Wᵀ.toEuclideanLin θ‖ ≤ (minSingularValue W)⁻¹ := by
    rw [div_le_iff₀ hWT_pos, inv_mul_eq_div, le_div_iff₀' (minSingularValue_pos hW),
      show Wᵀ.toEuclideanLin θ = (Wᵀ * W).toEuclideanLin α from by
        rw [hα, map_add, hk0, zero_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2]]
    exact minSingularValue_mul_norm_toEuclideanLin_le hW α
  have hpyth := norm_sq_eq_starProjection_ker_transpose_add W θ hα
  have hr_eq : 1 - ‖K.starProjection θ‖ ^ 2 / ‖θ‖ ^ 2 = (‖W.toEuclideanLin α‖ / ‖θ‖) ^ 2 := by
    field_simp [(sq_pos_of_pos hθ_pos).ne']; linarith
  have hrpow_eq : (1 - ‖K.starProjection θ‖ ^ 2 / ‖θ‖ ^ 2) ^ (-(1 : ℝ) / 2) =
      ‖θ‖ / ‖W.toEuclideanLin α‖ := by
    rw [hr_eq, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (sq_nonneg _),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (div_pos hWα_pos hθ_pos).le, inv_div]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine (boundaryRisk_linearClassifier_le_norm_div π W μ hθ hε).trans ?_; rw [hrpow_eq]
  calc ε * ‖θ‖ / (Real.sqrt (2 * Real.pi) * ‖Wᵀ.toEuclideanLin θ‖)
      = (ε * ‖θ‖ / Real.sqrt (2 * Real.pi)) *
          ((‖W.toEuclideanLin α‖ / ‖Wᵀ.toEuclideanLin θ‖) / ‖W.toEuclideanLin α‖) := by
          field_simp [hsqrt_pos.ne', hWα_pos.ne', hWT_pos.ne']
    _ ≤ (ε * ‖θ‖ / Real.sqrt (2 * Real.pi)) *
          ((minSingularValue W)⁻¹ / ‖W.toEuclideanLin α‖) := by gcongr
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (ε / minSingularValue W * (‖θ‖ / ‖W.toEuclideanLin α‖)) := by ring

/-- Non-asymptotic `ℓ_p` (`p ≥ 2`) boundary risk bound for a general linear classifier `h_θ`. -/
theorem lpBoundaryRisk_linearClassifier_le {d k : ℕ} (π : unitInterval)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : Function.Injective W.mulVec)
    (μ : EuclideanSpace ℝ (Fin k)) {θ : EuclideanSpace ℝ (Fin d)} (hθ : Wᵀ.toEuclideanLin θ ≠ 0)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 ≤ ε) :
    lpBoundaryRisk (gmmJointMeasure π W id μ) p ε (linearClassifier θ) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue W *
        (1 - ‖(LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ‖ ^ 2 / ‖θ‖ ^ 2) ^
          (-(1 : ℝ) / 2)) := by
  have : IsProbabilityMeasure (gmmJointMeasure π W id μ) :=
    isProbabilityMeasure_gmmJointMeasure π W measurable_id μ
  exact (lpBoundaryRisk_le_boundaryRisk_mul _ hp hε (linearClassifier_mem θ)
    (ae_snd_gmmJointMeasure π W measurable_id μ)).trans
    (boundaryRisk_linearClassifier_le π hW μ hθ
      (mul_nonneg hε (Real.rpow_nonneg (Nat.cast_nonneg d) _)))

/-- Theorem (`\label{thm: agnostic}`, Part 1, `sample_paper_aj8.tex`): under the latent Gaussian
mixture model with `φ = id` and `p ≥ 2`, if `(W d)ᵀ (θ d) ≠ 0` eventually and
`(ε_p d^(1/2 - 1/p) / σ_min(W)) * (1 - ‖P_{ker Wᵀ}(θ)‖² / ‖θ‖²)^(-1/2) → 0`,
then the `ℓ_p` boundary risk of `h_θ` converges to `0`. -/
theorem tendsto_lpBoundaryRisk_linearClassifier
    (k : ℕ → ℕ) (π : ℕ → unitInterval) (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (hW : ∀ᶠ d in Filter.atTop, Function.Injective (W d).mulVec)
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d))) (θ : ∀ d, EuclideanSpace ℝ (Fin d))
    (hθ : ∀ᶠ d in Filter.atTop, (W d)ᵀ.toEuclideanLin (θ d) ≠ 0) {p : ℝ} (hp : 2 ≤ p)
    (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hcond : Filter.Tendsto
      (fun d ↦ (ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d)) *
        (1 - ‖(LinearMap.ker (W d)ᵀ.toEuclideanLin).starProjection (θ d)‖ ^ 2 /
          ‖θ d‖ ^ 2) ^ (-(1 : ℝ) / 2)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun d ↦ lpBoundaryRisk (gmmJointMeasure (π d) (W d) id (μ d)) p (ε d)
      (linearClassifier (θ d))) Filter.atTop (𝓝 0) := by
  refine tendsto_lpBoundaryRisk_gmm_id k π W μ θ ε _ hε ?_ hcond
  filter_upwards [hW, hθ, hε] with d hdW hdθ hdε
  exact lpBoundaryRisk_linearClassifier_le (π d) hdW (μ d) hdθ hp hdε

end GeneralLinearClassifier

/-! ### Adversarial ERM simplification and kernel orthogonality (`thm: agnostic`, Part 2) -/

section AdversarialERM

/-- Closed-form inner adversarial maximization (`\label{eq: tmp9}`):
`sup_{u ∈ B_ε(x)} ℓ(y ⟪u, θ⟫) = ℓ(y ⟪x, θ⟫ - ε ‖θ‖)` for antitone `ℓ`, `y ∈ {±1}`, `ε ≥ 0`. -/
theorem sSup_loss_closedBall_eq {d : ℕ} {ℓ : ℝ → ℝ} (hℓ : Antitone ℓ)
    (x θ : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y = 1 ∨ y = -1) {ε : ℝ} (hε : 0 ≤ ε) :
    sSup ((fun u ↦ ℓ (y * ⟪u, θ⟫)) '' Metric.closedBall x ε) = ℓ (y * ⟪x, θ⟫ - ε * ‖θ‖) := by
  have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hy_sq : y ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hle : ∀ r ∈ (fun u ↦ ℓ (y * ⟪u, θ⟫)) '' Metric.closedBall x ε,
      r ≤ ℓ (y * ⟪x, θ⟫ - ε * ‖θ‖) := by
    rintro _ ⟨u, huB, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm] at huB
    have hdiff : |y * ⟪u, θ⟫ - y * ⟪x, θ⟫| ≤ ε * ‖θ‖ := by
      rw [← mul_sub, abs_mul, ← inner_sub_left, hy_abs, one_mul]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right huB (norm_nonneg θ))
    exact hℓ (by linarith [(abs_le.mp hdiff).1])
  refine le_antisymm (csSup_le ⟨ℓ (y * ⟪x, θ⟫), x, Metric.mem_closedBall_self hε, rfl⟩ hle)
    (le_csSup ⟨ℓ (y * ⟪x, θ⟫ - ε * ‖θ‖), hle⟩ ?_)
  by_cases hθ : θ = 0
  · exact ⟨x, Metric.mem_closedBall_self hε, by simp [hθ]⟩
  · have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
    let uStar : EuclideanSpace ℝ (Fin d) := x - ((ε * y) / ‖θ‖) • θ
    refine ⟨uStar, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm,
        show uStar - x = -(((ε * y) / ‖θ‖) • θ) by simp [uStar], norm_neg, norm_smul,
        Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hε, hy_abs, mul_one, abs_of_pos hθ_pos,
        div_mul_cancel₀ _ hθ_pos.ne']
    · have hinner : ⟪uStar, θ⟫ = ⟪x, θ⟫ - ((ε * y) / ‖θ‖) * ‖θ‖ ^ 2 := by
        simp [uStar, inner_sub_left, inner_smul_left]
      dsimp only; rw [hinner, show y * (⟪x, θ⟫ - ((ε * y) / ‖θ‖) * ‖θ‖ ^ 2) =
          y * ⟪x, θ⟫ - y ^ 2 * ε * (‖θ‖ ^ 2 / ‖θ‖) by ring,
        hy_sq, sq, mul_div_cancel_right₀ _ hθ_pos.ne', one_mul]

/-- Equivalence between `advErmLoss` and `advErmSimplifiedLoss` (`\label{eq: tmp9}`). -/
theorem advErmLoss_eq_simplified {d n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Antitone ℓ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {ε : ℝ} (hε : 0 ≤ ε) (θ : EuclideanSpace ℝ (Fin d)) :
    advErmLoss ℓ x y ε θ = advErmSimplifiedLoss ℓ x y ε θ := by
  rw [advErmLoss_apply, advErmSimplifiedLoss_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ sSup_loss_closedBall_eq hℓ (x i) θ (hy i) hε

/-- Almost every `(x, y)` from `gmmJointMeasure π W id μ` satisfies `x ∈ range W` and
`y ∈ {1, -1}`. -/
theorem ae_mem_range_and_label_gmmJointMeasure {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (μ : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ q ∂gmmJointMeasure π W id μ,
      q.1 ∈ LinearMap.range W.toEuclideanLin ∧ (q.2 = 1 ∨ q.2 = -1) := by
  have hmW : Measurable W.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).measurable
  have hrng : MeasurableSet (LinearMap.range W.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d))) :=
    (Submodule.isClosed_of_finiteDimensional _).measurableSet
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × ℝ |
      ¬ (q.1 ∈ LinearMap.range W.toEuclideanLin ∧ (q.2 = 1 ∨ q.2 = -1))} :=
    ((hrng.preimage measurable_fst).inter
      ((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const))).compl
  rw [ae_iff, gmmJointMeasure_eq π W measurable_id μ, add_apply, smul_apply, smul_apply,
    Measure.map_apply (by simpa [coordMap_id] using hmW.prodMk measurable_const) hset,
    Measure.map_apply (by simpa [coordMap_id] using hmW.prodMk measurable_const) hset]
  have hemp : ∀ c : ℝ, c = 1 ∨ c = -1 → (fun z ↦ (coordMap id (W.toEuclideanLin z), c)) ⁻¹'
      {q | ¬ (q.1 ∈ LinearMap.range W.toEuclideanLin ∧ (q.2 = 1 ∨ q.2 = -1))} = ∅ :=
    fun c hc ↦ by ext z; rcases hc with rfl | rfl <;> simp
  rw [hemp 1 (.inl rfl), hemp (-1) (.inr rfl), measure_empty]; simp

/-- Core ERM orthogonality theorem (`supplement2.tex`): for `n ≥ 1`, `ε > 0`, `x_i ∈ range W`,
`y_i ∈ {±1}`, and strictly decreasing `ℓ`, any minimizer `θ̂^ε` of `advErmLoss ℓ x y ε` has
zero projection onto `ker Wᵀ`. -/
theorem starProjection_ker_transpose_eq_zero_of_isMinOn {d k n : ℕ} (hn : 0 < n)
    (W : Matrix (Fin d) (Fin k) ℝ)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ LinearMap.range W.toEuclideanLin)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) {ℓ : ℝ → ℝ} (hℓ : StrictAnti ℓ)
    {ε : ℝ} (hε : 0 < ε) {θhat : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (advErmLoss ℓ x y ε) Set.univ θhat) :
    (LinearMap.ker Wᵀ.toEuclideanLin).starProjection θhat = 0 := by
  let K := LinearMap.ker Wᵀ.toEuclideanLin
  let θ₀ := K.starProjection θhat; let θ₁ := Kᗮ.starProjection θhat
  have hdecomp := (Submodule.starProjection_add_starProjection_orthogonal (K := K) θhat).symm
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection θhat K
  have hinner_eq : ∀ i, ⟪x i, θhat⟫ = ⟪x i, θ₁⟫ := fun i ↦ by
    have hxi : x i ∈ Kᗮ := by rw [orthogonal_ker_transpose_eq_range W]; exact hx i
    rw [hdecomp, inner_add_right, Submodule.inner_left_of_mem_orthogonal
      (Submodule.starProjection_apply_mem K θhat) hxi, zero_add]
  by_contra hθ₀
  have hθ₀_pos : 0 < ‖θ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ₀)
  have hnorm_lt : ‖θ₁‖ < ‖θhat‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg θhat) (by linarith)
  have hsum_lt : ∑ i : Fin n, ℓ (y i * ⟪x i, θ₁⟫ - ε * ‖θ₁‖) <
      ∑ i : Fin n, ℓ (y i * ⟪x i, θhat⟫ - ε * ‖θhat‖) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦
      hℓ (by rw [hinner_eq i]; linarith [mul_lt_mul_of_pos_left hnorm_lt hε])
  have hsimp_lt : advErmSimplifiedLoss ℓ x y ε θ₁ < advErmSimplifiedLoss ℓ x y ε θhat := by
    rw [advErmSimplifiedLoss_apply, advErmSimplifiedLoss_apply]
    exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr (Nat.cast_pos.mpr hn))
  rw [← advErmLoss_eq_simplified hℓ.antitone x hy hε.le θ₁,
    ← advErmLoss_eq_simplified hℓ.antitone x hy hε.le θhat] at hsimp_lt
  exact absurd hsimp_lt (not_lt.mpr (hmin (Set.mem_univ θ₁)))

/-- Any minimizer `θ̂^ε` of `advErmLoss ℓ x y ε` (`ε > 0`, `n ≥ 1`, `ℓ` strictly decreasing,
`x_i ∈ range W`, `y_i ∈ {±1}`) lies in `range W`. -/
theorem mem_range_of_isMinOn_advErmLoss {d k n : ℕ} (hn : 0 < n) (W : Matrix (Fin d) (Fin k) ℝ)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ LinearMap.range W.toEuclideanLin)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) {ℓ : ℝ → ℝ} (hℓ : StrictAnti ℓ)
    {ε : ℝ} (hε : 0 < ε) {θhat : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (advErmLoss ℓ x y ε) Set.univ θhat) :
    θhat ∈ LinearMap.range W.toEuclideanLin := by
  rw [← orthogonal_ker_transpose_eq_range W, ← Submodule.starProjection_apply_eq_zero_iff]
  exact starProjection_ker_transpose_eq_zero_of_isMinOn hn W hx hy hℓ hε hmin

/-- Non-asymptotic `ℓ_p` (`p ≥ 2`) boundary risk bound for an adversarial ERM minimizer `θ̂^ε`
(handling both `θ̂^ε = 0` and `θ̂^ε ≠ 0`). -/
theorem lpBoundaryRisk_advErm_le {d k n : ℕ} (hn : 0 < n) (π : unitInterval)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : Function.Injective W.mulVec)
    (μ : EuclideanSpace ℝ (Fin k))
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ LinearMap.range W.toEuclideanLin)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) {ℓ : ℝ → ℝ} (hℓ : StrictAnti ℓ)
    {εTrain : ℝ} (hεTrain : 0 < εTrain) {θhat : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (advErmLoss ℓ x y εTrain) Set.univ θhat) {p ε : ℝ} (hp : 2 ≤ p)
    (hε : 0 ≤ ε) : lpBoundaryRisk (gmmJointMeasure π W id μ) p ε (linearClassifier θhat) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue W) := by
  have : IsProbabilityMeasure (gmmJointMeasure π W id μ) :=
    isProbabilityMeasure_gmmJointMeasure π W measurable_id μ
  have hσ_nn : 0 ≤ minSingularValue W := LinearMap.singularValues_nonneg _ _
  by_cases hθ : θhat = 0
  · subst hθ; rw [lpBoundaryRisk_linearClassifier_zero _ p hε
      (ae_snd_gmmJointMeasure π W measurable_id μ)]; positivity
  · have hproj0 := starProjection_ker_transpose_eq_zero_of_isMinOn hn W hx hy hℓ hεTrain hmin
    have hWT_ne : Wᵀ.toEuclideanLin θhat ≠ 0 := fun h0 ↦ hθ <|
      (Submodule.starProjection_eq_self_iff.mpr h0).symm.trans hproj0
    simpa [hproj0] using lpBoundaryRisk_linearClassifier_le π hW μ hWT_ne hp hε

/-- Theorem (`\label{thm: agnostic}`, Part 2, `sample_paper_aj8.tex`): any sequence of minimizers
`θ̂^{ε_train}` of `advErmLoss ℓ x y ε_train` satisfies `lpBoundaryRisk → 0` under
`ε_p d^(1/2 - 1/p) / σ_min(W) → 0`. -/
theorem tendsto_lpBoundaryRisk_advErm
    (k n : ℕ → ℕ) (hn : ∀ᶠ d in Filter.atTop, 0 < n d) (π : ℕ → unitInterval)
    (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (hW : ∀ᶠ d in Filter.atTop, Function.Injective (W d).mulVec)
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d))) (x : ∀ d, Fin (n d) → EuclideanSpace ℝ (Fin d))
    (hx : ∀ᶠ d in Filter.atTop, ∀ i, x d i ∈ LinearMap.range (W d).toEuclideanLin)
    (y : ∀ d, Fin (n d) → ℝ) (hy : ∀ᶠ d in Filter.atTop, ∀ i, y d i = 1 ∨ y d i = -1)
    (ℓ : ℝ → ℝ) (hℓ : StrictAnti ℓ) (εTrain : ℕ → ℝ)
    (hεTrain : ∀ᶠ d in Filter.atTop, 0 < εTrain d) (θhat : ∀ d, EuclideanSpace ℝ (Fin d))
    (hmin : ∀ᶠ d in Filter.atTop,
      IsMinOn (advErmLoss ℓ (x d) (y d) (εTrain d)) Set.univ (θhat d))
    {p : ℝ} (hp : 2 ≤ p) (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hcond : Filter.Tendsto
      (fun d ↦ ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun d ↦ lpBoundaryRisk (gmmJointMeasure (π d) (W d) id (μ d)) p (ε d)
      (linearClassifier (θhat d))) Filter.atTop (𝓝 0) := by
  refine tendsto_lpBoundaryRisk_gmm_id k π W μ θhat ε _ hε ?_ hcond
  filter_upwards [hn, hW, hx, hy, hεTrain, hmin, hε] with d hdn hdW hdx hdy hdεT hdmin hdε
  exact lpBoundaryRisk_advErm_le hdn (π d) hdW (μ d) hdx hdy hℓ hdεT hdmin hp hdε

/-- Same-radius specialization of `tendsto_lpBoundaryRisk_advErm` allowing `ε d = 0`. -/
theorem tendsto_lpBoundaryRisk_advErm_sameRadius
    (k n : ℕ → ℕ) (hn : ∀ᶠ d in Filter.atTop, 0 < n d) (π : ℕ → unitInterval)
    (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (hW : ∀ᶠ d in Filter.atTop, Function.Injective (W d).mulVec)
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d))) (x : ∀ d, Fin (n d) → EuclideanSpace ℝ (Fin d))
    (hx : ∀ᶠ d in Filter.atTop, ∀ i, x d i ∈ LinearMap.range (W d).toEuclideanLin)
    (y : ∀ d, Fin (n d) → ℝ) (hy : ∀ᶠ d in Filter.atTop, ∀ i, y d i = 1 ∨ y d i = -1)
    (ℓ : ℝ → ℝ) (hℓ : StrictAnti ℓ) (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (θhat : ∀ d, EuclideanSpace ℝ (Fin d))
    (hmin : ∀ᶠ d in Filter.atTop, IsMinOn (advErmLoss ℓ (x d) (y d) (ε d)) Set.univ (θhat d))
    {p : ℝ} (hp : 2 ≤ p)
    (hcond : Filter.Tendsto
      (fun d ↦ ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun d ↦ lpBoundaryRisk (gmmJointMeasure (π d) (W d) id (μ d)) p (ε d)
      (linearClassifier (θhat d))) Filter.atTop (𝓝 0) := by
  refine tendsto_lpBoundaryRisk_gmm_id k π W μ θhat ε _ hε ?_ hcond
  filter_upwards [hn, hW, hx, hy, hmin, hε] with d hdn hdW hdx hdy hdmin hdε
  rcases eq_or_lt_of_le hdε with h0 | hpos
  · have : IsProbabilityMeasure (gmmJointMeasure (π d) (W d) id (μ d)) :=
      isProbabilityMeasure_gmmJointMeasure (π d) (W d) measurable_id (μ d)
    simpa [← h0] using (lpBoundaryRisk_radius_zero (gmmJointMeasure (π d) (W d) id (μ d)) hp
      (measurable_linearClassifier (θhat d)) (linearClassifier_mem (θhat d))
      (ae_snd_gmmJointMeasure (π d) (W d) measurable_id (μ d))).le
  · exact lpBoundaryRisk_advErm_le hdn (π d) hdW (μ d) hdx hdy hℓ hpos hdmin hp hdε

end AdversarialERM

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- Non-vacuity witness for `lpBoundaryRisk_linearClassifier_le` on a `3 × 2` lifting matrix `W`
and classifier `θ` having nonzero components in both `ker Wᵀ` and `range W`. -/
theorem nonvacuity_linearClassifier_part1 :
    ∃ (π : unitInterval) (W : Matrix (Fin 3) (Fin 2) ℝ) (μ : EuclideanSpace ℝ (Fin 2))
      (θ : EuclideanSpace ℝ (Fin 3)), Function.Injective W.mulVec ∧ Wᵀ.toEuclideanLin θ ≠ 0 ∧
      (LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ ≠ 0 ∧
      lpBoundaryRisk (gmmJointMeasure π W id μ) 3 (1 / 2) (linearClassifier θ) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ((1 / 2) * (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / (3 : ℝ)) /
          minSingularValue W * (1 - ‖(LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ‖ ^ 2 /
            ‖θ‖ ^ 2) ^ (-(1 : ℝ) / 2)) := by
  let π : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let W : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let θ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 1]
  have hW : Function.Injective W.mulVec := fun u v huv ↦ by
    have h0 := congrFun huv 0; have h1 := congrFun huv 1
    simp only [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hθ : Wᵀ.toEuclideanLin θ ≠ 0 := fun h0 ↦ by
    have hval : ⟪WithLp.toLp 2 ![1, 0], Wᵀ.toEuclideanLin θ⟫ = 0 := by rw [h0, inner_zero_right]
    rw [toEuclideanLin_transpose_eq_adjoint, LinearMap.adjoint_inner_right] at hval
    have hc : ⟪W.toEuclideanLin (WithLp.toLp 2 ![1, 0]), θ⟫ = 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [W, θ, Matrix.toLpLin_apply]; norm_num
    linarith
  have hproj : (LinearMap.ker Wᵀ.toEuclideanLin).starProjection θ ≠ 0 := fun h0 ↦ by
    rw [Submodule.starProjection_apply_eq_zero_iff, orthogonal_ker_transpose_eq_range W] at h0
    obtain ⟨α, hα⟩ := h0
    have hc (j : Fin 3) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hα
    have h0' := hc 0; have h1' := hc 1; have h2' := hc 2
    simp [W, θ, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] at h0' h1' h2'; linarith
  exact ⟨π, W, μ, θ, hW, hθ, hproj,
    lpBoundaryRisk_linearClassifier_le π hW μ hθ (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for `starProjection_ker_transpose_eq_zero_of_isMinOn` and
`lpBoundaryRisk_advErm_le` using `logisticLoss` (`n = 10`, `ε = 1`, `d = 3`, `k = 2`), proving
a genuinely nonzero minimizer `θ̂ ≠ 0` exists and satisfies `P_{ker Wᵀ}(θ̂) = 0`. -/
theorem nonvacuity_advErm_logistic :
    ∃ (π : unitInterval) (W : Matrix (Fin 3) (Fin 2) ℝ) (μ : EuclideanSpace ℝ (Fin 2))
      (x : Fin 10 → EuclideanSpace ℝ (Fin 3)) (y : Fin 10 → ℝ) (θhat : EuclideanSpace ℝ (Fin 3)),
      Function.Injective W.mulVec ∧ (∀ i, x i ∈ LinearMap.range W.toEuclideanLin) ∧
      (∀ i, y i = 1 ∨ y i = -1) ∧ θhat ≠ 0 ∧
      IsMinOn (advErmLoss logisticLoss x y 1) Set.univ θhat ∧
      (LinearMap.ker Wᵀ.toEuclideanLin).starProjection θhat = 0 ∧
      lpBoundaryRisk (gmmJointMeasure π W id μ) 2 1 (linearClassifier θhat) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 * (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 : ℝ)) / minSingularValue W) := by
  let π : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let W : Matrix (Fin 3) (Fin 2) ℝ := !![6, 0; 0, 1; 0, 0]
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![6, 0, 0]
  let x : Fin 10 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ x0
  let y : Fin 10 → ℝ := fun i ↦ if i.1 < 9 then 1 else -1
  have hW : Function.Injective W.mulVec := fun u v huv ↦ by
    have h0 := congrFun huv 0; have h1 := congrFun huv 1
    simp only [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add] at h0 h1
    have hu0 : u 0 = v 0 := by linarith
    have hu1 : u 1 = v 1 := by linarith
    ext i; fin_cases i <;> [exact hu0; exact hu1]
  have hx : ∀ i, x i ∈ LinearMap.range W.toEuclideanLin := fun _ ↦ ⟨WithLp.toLp 2 ![1, 0], by
    ext j; fin_cases j <;> simp [W, x, x0, Matrix.toLpLin_apply]⟩
  have hy : ∀ i, y i = 1 ∨ y i = -1 := fun i ↦ by dsimp [y]; split_ifs <;> simp
  let R : EuclideanSpace ℝ (Fin 3) → ℝ := advErmSimplifiedLoss logisticLoss x y 1
  have hR_eq : advErmLoss logisticLoss x y 1 = R := funext fun θ ↦
    advErmLoss_eq_simplified strictAnti_logisticLoss.antitone x hy zero_le_one θ
  have hR_exp : ∀ θ, R θ = (10 : ℝ)⁻¹ * (9 * logisticLoss (⟪x0, θ⟫ - ‖θ‖) +
      logisticLoss (-⟪x0, θ⟫ - ‖θ‖)) := fun θ ↦ by
    simp only [R, advErmSimplifiedLoss_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simp [x, y]; ring
  have hlin : Continuous fun θ ↦ ⟪x0, θ⟫ := continuous_const.inner continuous_id
  have hR_cont : Continuous R := (funext hR_exp) ▸ continuous_const.mul
    ((continuous_const.mul (continuous_logisticLoss.comp (hlin.sub continuous_norm))).add
      (continuous_logisticLoss.comp (hlin.neg.sub continuous_norm)))
  have hcoercive : ∀ θ, (1 / 5 : ℝ) * ‖θ‖ ≤ R θ := fun θ ↦ by
    have hlog : ∀ t : ℝ, -t ≤ logisticLoss t := fun t ↦ by
      rw [logisticLoss_apply]; nth_rw 1 [← Real.log_exp (-t)]
      exact Real.log_le_log (Real.exp_pos (-t)) (by linarith)
    linarith [hlog (⟪x0, θ⟫ - ‖θ‖), hlog (-⟪x0, θ⟫ - ‖θ‖),
      logisticLoss_nonneg (⟪x0, θ⟫ - ‖θ‖), hR_exp θ]
  set r0 : ℝ := 5 * R 0 + 1
  have hr0_pos : 0 < r0 := by
    have h0 := hcoercive 0; simp only [norm_zero, mul_zero] at h0; linarith
  obtain ⟨θhat, _, hmin_ball⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    r0).exists_isMinOn (Metric.nonempty_closedBall.mpr hr0_pos.le) hR_cont.continuousOn
  have hmin_R : IsMinOn R Set.univ θhat := fun θ _ ↦ by
    by_cases hmem : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r0
    · exact hmin_ball hmem
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
      have h1 := hmin_ball (Metric.mem_closedBall_self hr0_pos.le); have h2 := hcoercive θ
      have h3 : R 0 < (1 / 5 : ℝ) * r0 := by simp [r0]; linarith
      exact h1.trans (h3.trans (by linarith)).le
  have hmin : IsMinOn (advErmLoss logisticLoss x y 1) Set.univ θhat := by rwa [hR_eq]
  have hθ_ne : θhat ≠ 0 := by
    let θt : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
    have hexp1 : Real.exp (-1) ≤ 1 / 2 := Real.exp_neg 1 ▸ one_div (Real.exp 1) ▸
      one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
      have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (1 / 2)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2)).ne'] at hm; linarith
    have hexp52 : Real.exp (-(5 / 2 : ℝ)) ≤ 1 / 4 := by
      have h52 := Real.exp_le_exp.mpr (by norm_num : -(5 / 2 : ℝ) ≤ -2)
      have h2 : Real.exp (-2 : ℝ) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (-1 : ℝ)]
    have hexp72 : Real.exp (7 / 2 : ℝ) ≤ 128 := by
      rw [show (7 / 2 : ℝ) = (7 : ℕ) * (1 / 2) by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 7).trans (by norm_num)
    have hnorm_t : ‖θt‖ = 1 / 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [θt]
    have hinner_t : ⟪x0, θt⟫ = 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [x0, θt]; norm_num
    have hR0 : R 0 = Real.log 2 := by rw [hR_exp 0]; simp [logisticLoss_apply]; norm_num; ring
    have hRt_lt : R θt < Real.log 2 := by
      have hp1 := pow_le_pow_left₀ (by positivity)
        (by linarith : 1 + Real.exp (-(5 / 2 : ℝ)) ≤ 5 / 4) 9
      have hprod : (1 + Real.exp (-(5 / 2 : ℝ))) ^ 9 * (1 + Real.exp (7 / 2 : ℝ)) < 2 ^ 10 := by
        linarith [mul_le_mul hp1 (by linarith : 1 + Real.exp (7 / 2 : ℝ) ≤ 129)
          (by positivity) (by positivity), show (5 / 4 : ℝ) ^ 9 * 129 < 2 ^ 10 by norm_num]
      have hlog_lt := Real.log_lt_log (by positivity) hprod
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_lt
      have hRt : R θt = (10 : ℝ)⁻¹ * (9 * Real.log (1 + Real.exp (-(5 / 2 : ℝ))) +
          Real.log (1 + Real.exp (7 / 2 : ℝ))) := by
        rw [hR_exp θt, hinner_t, hnorm_t, logisticLoss_apply, logisticLoss_apply]; norm_num
      rw [hRt]; norm_num at hlog_lt ⊢; linarith
    intro h0; linarith [show R 0 ≤ R θt by simpa [h0] using hmin_R (Set.mem_univ θt), hR0, hRt_lt]
  exact ⟨π, W, μ, x, y, θhat, hW, hx, hy, hθ_ne, hmin,
    starProjection_ker_transpose_eq_zero_of_isMinOn (by decide) W hx hy strictAnti_logisticLoss
      zero_lt_one hmin,
    lpBoundaryRisk_advErm_le (by decide) π hW μ hx hy strictAnti_logisticLoss
      zero_lt_one hmin le_rfl zero_le_one⟩

end NonVacuity

end Papers.arxiv_2110_11950
