module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CauchyBinetMinors
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2108_08694.ChiralAndStrain
public import Papers.arxiv_2108_08694.FirstSubmodelSolutions
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.HedgehogTopologicalCharge
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.SkyrmeModel
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.Topology.Order.ProjIcc

/-!
# BPS Energy Bounds, Sum-of-Squares Decomposition, and Self-Duality

Formalization of Section 3.1 (eq. (238)–(301)) of `arXiv:2108.08694v3` (Fadhilla–Gunara–Atmaja)
under standard Lean axioms:

* **First submodel BPS bound** (eq. (238)–(246)): pointwise square completion on the strain tensor
  and topological charge density, generalized Skyrme energy domination, and the integrated radial
  BPS bound `E ≥ 2 |B| √(γ₀ γ_d) Vol(S^d) ⟨√V⟩_{S^d}` with saturation along Bogomolnyi profiles;
* **Second submodel BPS bound** (eq. (258)–(301)): pointwise elementary symmetric AM–GM bound,
  repaired sum-of-squares decomposition (with `Nat.choose (2 * k) k` in place of the printed
  `C^2_{d/2}`), self-duality equivalence (eq. (277) ↔ (280)), `d ≥ 4` hedgehog rigidity
  `∀ i, w_i² = 1`, the combinatorial inequality
  `|∏ w_i| * C(2k, k) ≤ 2 * √(K_{k-1} K_k)` with equality characterization, and the integrated
  radial second-submodel BPS bound.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2108_08694

/-! ### 1. First Submodel Pointwise Square Completion and Domination (eq. (238)–(246)) -/

/-- Determinant of `metricStrainTensor J gInv` factors as `(∏ i, gInv i) * det (Jᵀ J)` for
nonnegative inverse metric weights `gInv`. -/
theorem det_metricStrainTensor {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    {gInv : Fin d → ℝ} (hg : ∀ i, 0 ≤ gInv i) :
    (metricStrainTensor J gInv).det =
      (∏ i : Fin d, gInv i) * (Matrix.rightCauchyGreen J).det := by
  rw [metricStrainTensor_eq_diag_mul_rightCauchyGreen_mul_diag, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal]
  have hsq : (∏ i : Fin d, Real.sqrt (gInv i)) * (∏ i : Fin d, Real.sqrt (gInv i)) =
      ∏ i : Fin d, gInv i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hg i)
  calc
    (∏ i, Real.sqrt (gInv i)) * (Matrix.rightCauchyGreen J).det * (∏ i, Real.sqrt (gInv i)) =
        ((∏ i, Real.sqrt (gInv i)) * (∏ i, Real.sqrt (gInv i))) *
          (Matrix.rightCauchyGreen J).det := by ring
    _ = _ := by rw [hsq]

private lemma det_rightCauchyGreen_nonneg {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    0 ≤ (Matrix.rightCauchyGreen J).det := by
  rw [← skyrmeTermAntisym_top]
  exact skyrmeTermAntisym_nonneg d J

/-- Pointwise square-completion identity for the first BPS submodel (eq. (238)):
`γ_d skyrmeTermAntisym d J + γ₀ V = (√(γ_d det D) - σ √(γ₀ V))² + 2 σ √(γ₀ γ_d V det D)`. -/
theorem firstSubmodel_pointwise_square_completion {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) {γ₀ γd V σ : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) (hV : 0 ≤ V) (hσ : σ ^ 2 = 1) :
    γd * skyrmeTermAntisym d J + γ₀ * V =
      (Real.sqrt (γd * (Matrix.rightCauchyGreen J).det) - σ * Real.sqrt (γ₀ * V)) ^ 2 +
        2 * σ * Real.sqrt (γ₀ * γd * V * (Matrix.rightCauchyGreen J).det) := by
  have hdet_nn : 0 ≤ (Matrix.rightCauchyGreen J).det := det_rightCauchyGreen_nonneg J
  have hA : 0 ≤ γd * (Matrix.rightCauchyGreen J).det := mul_nonneg hγd hdet_nn
  have hB : 0 ≤ γ₀ * V := mul_nonneg hγ₀ hV
  have hprod : Real.sqrt (γ₀ * γd * V * (Matrix.rightCauchyGreen J).det) =
      Real.sqrt (γd * (Matrix.rightCauchyGreen J).det) * Real.sqrt (γ₀ * V) := by
    rw [show γ₀ * γd * V * (Matrix.rightCauchyGreen J).det =
        (γd * (Matrix.rightCauchyGreen J).det) * (γ₀ * V) by ring, Real.sqrt_mul hA]
  rw [skyrmeTermAntisym_top, hprod, sub_sq, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, hσ]
  ring

/-- Pointwise BPS lower bound for the first submodel on `J : Matrix (Fin (d + 1)) (Fin d) ℝ`. -/
theorem firstSubmodel_pointwise_bound {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    {γ₀ γd V : ℝ} (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) (hV : 0 ≤ V) :
    2 * Real.sqrt (γ₀ * γd * V * (Matrix.rightCauchyGreen J).det) ≤
      γd * skyrmeTermAntisym d J + γ₀ * V := by
  have hcomp := firstSubmodel_pointwise_square_completion J hγ₀ hγd hV (σ := 1) (one_pow 2)
  linarith [sq_nonneg (Real.sqrt (γd * (Matrix.rightCauchyGreen J).det) - 1 * Real.sqrt (γ₀ * V))]

/-- Pointwise BPS lower bound for a differentiable sphere-valued Skyrme field in terms of
`|topologicalChargeDensity φ x|` (eq. (240)). -/
theorem firstSubmodel_pointwise_bound_of_sphere {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ φ x) {γ₀ γd V : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) (hV : 0 ≤ V) :
    2 * Real.sqrt (γ₀ * γd * V) * |topologicalChargeDensity φ x| ≤
      γd * skyrmeTermAntisym d (skyrmeJacobian φ x) + γ₀ * V := by
  have hdet := topologicalChargeDensity_sq_eq_det_rightCauchyGreen hsphere hdiff
  have hsqrt : Real.sqrt (γ₀ * γd * V * (Matrix.rightCauchyGreen (skyrmeJacobian φ x)).det) =
      Real.sqrt (γ₀ * γd * V) * |topologicalChargeDensity φ x| := by
    rw [← hdet, Real.sqrt_mul (mul_nonneg (mul_nonneg hγ₀ hγd) hV), Real.sqrt_sq_eq_abs]
  rw [mul_assoc 2, ← hsqrt]
  exact firstSubmodel_pointwise_bound (skyrmeJacobian φ x) hγ₀ hγd hV

private lemma metricStrainTensor_eq_rightCauchyGreen {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) :
    metricStrainTensor J gInv = Matrix.rightCauchyGreen (weightedJacobian J gInv) := by
  rw [metricStrainTensor_def, Matrix.rightCauchyGreen_def]

/-- Metric-weighted pointwise square completion for the first BPS submodel. -/
theorem firstSubmodel_metric_square_completion {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) {gInv : Fin d → ℝ} (hg : ∀ i, 0 ≤ gInv i)
    {γ₀ γd V σ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) (hV : 0 ≤ V) (hσ : σ ^ 2 = 1) :
    γd * skyrmeTermAntisymMetric d J gInv + γ₀ * V =
      (Real.sqrt (γd * (metricStrainTensor J gInv).det) - σ * Real.sqrt (γ₀ * V)) ^ 2 +
        2 * σ * Real.sqrt (γ₀ * γd * V * (metricStrainTensor J gInv).det) := by
  rw [skyrmeTermAntisymMetric_eq_skyrmeTermAntisym d J hg, metricStrainTensor_eq_rightCauchyGreen]
  exact firstSubmodel_pointwise_square_completion (weightedJacobian J gInv) hγ₀ hγd hV hσ

/-- Metric-weighted pointwise BPS lower bound for the first submodel. -/
theorem firstSubmodel_metric_bound {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) {gInv : Fin d → ℝ} (hg : ∀ i, 0 ≤ gInv i)
    {γ₀ γd V : ℝ} (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) (hV : 0 ≤ V) :
    2 * Real.sqrt (γ₀ * γd * V * (metricStrainTensor J gInv).det) ≤
      γd * skyrmeTermAntisymMetric d J gInv + γ₀ * V := by
  have hcomp := firstSubmodel_metric_square_completion J hg hγ₀ hγd hV (σ := 1) (one_pow 2)
  linarith [sq_nonneg (Real.sqrt (γd * (metricStrainTensor J gInv).det) - 1 * Real.sqrt (γ₀ * V))]

/-- Metric-weighted pointwise BPS lower bound in terms of `√(∏ gInv) * |topologicalChargeDensity|`.
-/
theorem firstSubmodel_metric_bound_of_sphere {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ φ x) {gInv : Fin d → ℝ} (hg : ∀ i, 0 ≤ gInv i)
    {γ₀ γd V : ℝ} (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) (hV : 0 ≤ V) :
    2 * Real.sqrt (γ₀ * γd * V * ∏ i : Fin d, gInv i) * |topologicalChargeDensity φ x| ≤
      γd * skyrmeTermAntisymMetric d (skyrmeJacobian φ x) gInv + γ₀ * V := by
  have hdet := topologicalChargeDensity_sq_eq_det_rightCauchyGreen hsphere hdiff
  have hsqrt : Real.sqrt (γ₀ * γd * V * (metricStrainTensor (skyrmeJacobian φ x) gInv).det) =
      Real.sqrt (γ₀ * γd * V * ∏ i : Fin d, gInv i) * |topologicalChargeDensity φ x| := by
    rw [det_metricStrainTensor _ hg, ← hdet,
      show γ₀ * γd * V * ((∏ i : Fin d, gInv i) * topologicalChargeDensity φ x ^ 2) =
        (γ₀ * γd * V * ∏ i : Fin d, gInv i) * topologicalChargeDensity φ x ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg (mul_nonneg (mul_nonneg hγ₀ hγd) hV)
        (Finset.prod_nonneg fun i _ ↦ hg i)),
      Real.sqrt_sq_eq_abs]
  rw [mul_assoc 2, ← hsqrt]
  exact firstSubmodel_metric_bound (skyrmeJacobian φ x) hg hγ₀ hγd hV

/-- Generalized Skyrme energy density dominates the First Submodel energy density whenever all
lower-order couplings `γ n` (`n ∈ Ico 1 d`) are nonnegative (Section 3.1 after eq. (246)). -/
theorem firstSubmodel_le_neg_generalizedSkyrmeLagrangian {d : ℕ} (hd : 1 ≤ d)
    (γ₀ : ℝ) {γ : ℕ → ℝ} (hγ : ∀ n ∈ Finset.Ico 1 d, 0 ≤ γ n) (V : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    γ₀ * V + γ d * skyrmeTermAntisym d J ≤ -generalizedSkyrmeLagrangian d γ₀ γ V J := by
  rw [generalizedSkyrmeLagrangian_def, neg_neg]
  have hIcc : Finset.Icc 1 d = insert d (Finset.Ico 1 d) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsplit : ∑ n ∈ Finset.Icc 1 d, γ n * skyrmeTermAntisym n J =
      γ d * skyrmeTermAntisym d J + ∑ n ∈ Finset.Ico 1 d, γ n * skyrmeTermAntisym n J := by
    rw [hIcc, Finset.sum_insert (by simp)]
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ico 1 d, γ n * skyrmeTermAntisym n J :=
    Finset.sum_nonneg fun n hn ↦ mul_nonneg (hγ n hn) (skyrmeTermAntisym_nonneg n J)
  linarith [hsplit]

/-- Metric-weighted version of `firstSubmodel_le_neg_generalizedSkyrmeLagrangian`. -/
theorem firstSubmodel_le_neg_generalizedSkyrmeLagrangian_metric {d : ℕ} (hd : 1 ≤ d)
    (γ₀ : ℝ) {γ : ℕ → ℝ} (hγ : ∀ n ∈ Finset.Ico 1 d, 0 ≤ γ n) (V : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) {gInv : Fin d → ℝ} (hg : ∀ i, 0 ≤ gInv i) :
    γ₀ * V + γ d * skyrmeTermAntisymMetric d J gInv ≤
      -generalizedSkyrmeLagrangian d γ₀ γ V (weightedJacobian J gInv) := by
  rw [skyrmeTermAntisymMetric_eq_skyrmeTermAntisym d J hg]
  exact firstSubmodel_le_neg_generalizedSkyrmeLagrangian hd γ₀ hγ V (weightedJacobian J gInv)

/-- Generalized Skyrme energy density dominates the Second Submodel energy density in even
dimension `2 * k` when `0 ≤ γ₀ * V` and all off-middle couplings are nonnegative. -/
theorem secondSubmodel_le_neg_generalizedSkyrmeLagrangian {k : ℕ} (hk : 1 ≤ k)
    {γ₀ V : ℝ} (hγ₀V : 0 ≤ γ₀ * V) {γ : ℕ → ℝ}
    (hγ : ∀ n ∈ (Finset.Icc 1 (2 * k)).erase k, 0 ≤ γ n)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) :
    γ k * skyrmeTermAntisym k J ≤ -generalizedSkyrmeLagrangian (2 * k) γ₀ γ V J := by
  rw [generalizedSkyrmeLagrangian_def, neg_neg]
  have hk_mem : k ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.mpr ⟨hk, by omega⟩
  have hsplit : ∑ n ∈ Finset.Icc 1 (2 * k), γ n * skyrmeTermAntisym n J =
      γ k * skyrmeTermAntisym k J +
        ∑ n ∈ (Finset.Icc 1 (2 * k)).erase k, γ n * skyrmeTermAntisym n J :=
    (Finset.add_sum_erase _ (fun n ↦ γ n * skyrmeTermAntisym n J) hk_mem).symm
  have hsum_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 (2 * k)).erase k, γ n * skyrmeTermAntisym n J :=
    Finset.sum_nonneg fun n hn ↦ mul_nonneg (hγ n hn) (skyrmeTermAntisym_nonneg n J)
  linarith [hsplit]

/-! ### 2. Integrated First Submodel Radial BPS Bound (eq. (242)) -/

/-- Sphere average `⟨sqrtV⟩_{S^d} = (Vol(S^{d-1}) / Vol(S^d)) ∫_0^π sin^{d-1} θ · sqrtV θ dθ`
for a radial profile on `[0, π]`. -/
def firstSubmodelTargetAverage (d : ℕ) (sqrtV : ℝ → ℝ) : ℝ :=
  (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * sqrtV θ

/-- Definitional unfolding of `firstSubmodelTargetAverage`. -/
theorem firstSubmodelTargetAverage_def (d : ℕ) (sqrtV : ℝ → ℝ) :
    firstSubmodelTargetAverage d sqrtV =
      (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * sqrtV θ := by rfl

/-- Evaluation formula for `firstSubmodelTargetAverage`. -/
@[simp]
theorem firstSubmodelTargetAverage_apply (d : ℕ) (sqrtV : ℝ → ℝ) :
    firstSubmodelTargetAverage d sqrtV =
      (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * sqrtV θ := by rfl

/-- Normalization `firstSubmodelTargetAverage d (fun _ ↦ 1) = 1` for `1 ≤ d`. -/
theorem firstSubmodelTargetAverage_one {d : ℕ} (hd : 1 ≤ d) :
    firstSubmodelTargetAverage d (fun _ ↦ 1) = 1 := by
  rw [firstSubmodelTargetAverage_apply]
  simp_rw [mul_one]
  have hvol : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  calc
    (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) =
        (TauCeti.roundSphereVolume (d - 1) *
          ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1)) / TauCeti.roundSphereVolume d := by
      ring
    _ = TauCeti.roundSphereVolume d / TauCeti.roundSphereVolume d := by
      rw [roundSphereVolume_pred_mul_integral_sin_pow hd]
    _ = 1 := div_self hvol

/-- Radial energy density of the first BPS submodel for a general potential `V : ℝ → ℝ`. -/
def firstSubmodelGeneralEnergyDensity (d : ℕ) (B γ₀ γd : ℝ) (V : ℝ → ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  γd * B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2 + γ₀ * V (ξ r)

/-- Definitional unfolding of `firstSubmodelGeneralEnergyDensity`. -/
theorem firstSubmodelGeneralEnergyDensity_def (d : ℕ) (B γ₀ γd : ℝ) (V : ℝ → ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r =
      γd * B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2 + γ₀ * V (ξ r) := by rfl

/-- Evaluation formula for `firstSubmodelGeneralEnergyDensity`. -/
@[simp]
theorem firstSubmodelGeneralEnergyDensity_apply (d : ℕ) (B γ₀ γd : ℝ) (V : ℝ → ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r =
      γd * B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2 + γ₀ * V (ξ r) := by rfl

/-- For `V = pionMassPotential s`, `firstSubmodelGeneralEnergyDensity` agrees with
`firstSubmodelEnergyDensity`. -/
theorem firstSubmodelGeneralEnergyDensity_pionMassPotential (d : ℕ) (B γ₀ γd s : ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelGeneralEnergyDensity d B γ₀ γd (pionMassPotential s) ξ r =
      firstSubmodelEnergyDensity d B γ₀ γd s ξ r := by
  rw [firstSubmodelGeneralEnergyDensity_apply, firstSubmodelEnergyDensity_apply,
    firstSubmodelKineticDensity_apply, firstSubmodelPotentialDensity_apply]

/-- Radial square-completion identity for `r^(d - 1) * firstSubmodelGeneralEnergyDensity` at
`r > 0`. -/
theorem firstSubmodelGeneralEnergyDensity_radial_square_completion {d : ℕ}
    {B γ₀ γd σ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) (hσ : σ ^ 2 = 1)
    {V : ℝ → ℝ} {ξ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hVr : 0 ≤ V (ξ r)) :
    r ^ (d - 1) * firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r =
      (Real.sqrt γd * B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r / Real.sqrt (r ^ (d - 1)) -
          σ * Real.sqrt (γ₀ * V (ξ r) * r ^ (d - 1))) ^ 2 +
        2 * σ * Real.sqrt (γ₀ * γd) *
          (B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r * Real.sqrt (V (ξ r))) := by
  have hrpow : 0 < r ^ (d - 1) := pow_pos hr _
  have hr_ne : r ^ (d - 1) ≠ 0 := hrpow.ne'
  have h1 : (Real.sqrt γd * B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r /
      Real.sqrt (r ^ (d - 1))) ^ 2 =
      r ^ (d - 1) * (γd * B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) := by
    rw [div_pow, Real.sq_sqrt hrpow.le, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγd,
      ← pow_mul, mul_comm (d - 1) 2, div_pow,
      show r ^ (2 * (d - 1)) = r ^ (d - 1) * r ^ (d - 1) by rw [← pow_add, two_mul]]
    field_simp [hr_ne]
  have h2 : (σ * Real.sqrt (γ₀ * V (ξ r) * r ^ (d - 1))) ^ 2 = r ^ (d - 1) * (γ₀ * V (ξ r)) := by
    rw [mul_pow, hσ, one_mul, Real.sq_sqrt (mul_nonneg (mul_nonneg hγ₀ hVr) hrpow.le)]
    ring
  have hcross : (Real.sqrt γd * B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r /
        Real.sqrt (r ^ (d - 1))) *
      (σ * Real.sqrt (γ₀ * V (ξ r) * r ^ (d - 1))) =
      σ * Real.sqrt (γ₀ * γd) *
        (B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r * Real.sqrt (V (ξ r))) := by
    have hsq1 : Real.sqrt (γ₀ * V (ξ r) * r ^ (d - 1)) =
        Real.sqrt γ₀ * Real.sqrt (V (ξ r)) * Real.sqrt (r ^ (d - 1)) := by
      rw [Real.sqrt_mul (mul_nonneg hγ₀ hVr), Real.sqrt_mul hγ₀ (V (ξ r))]
    have hrs : Real.sqrt (r ^ (d - 1)) ≠ 0 := (Real.sqrt_pos.mpr hrpow).ne'
    rw [hsq1, Real.sqrt_mul hγ₀ γd]
    field_simp [hrs]
  rw [firstSubmodelGeneralEnergyDensity_apply, mul_add, sub_sq, h1, h2, mul_assoc 2, hcross]
  ring

private lemma firstSubmodelGeneralEnergyDensity_pointwise_abs_lower {d : ℕ}
    {B γ₀ γd : ℝ} (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) {V : ℝ → ℝ} {ξ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hVr : 0 ≤ V (ξ r)) :
    2 * |B| * Real.sqrt (γ₀ * γd) *
        |Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)| ≤
      r ^ (d - 1) * firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r := by
  have hcomp_p := firstSubmodelGeneralEnergyDensity_radial_square_completion
    (d := d) (B := B) (σ := 1) hγ₀ hγd (one_pow 2) hr hVr
  have hcomp_n := firstSubmodelGeneralEnergyDensity_radial_square_completion
    (d := d) (B := B) (σ := -1) hγ₀ hγd (by norm_num) hr hVr
  set X : ℝ := B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r * Real.sqrt (V (ξ r))
  have hX_abs : |B| * |Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)| = |X| := by
    have hid : B * (Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)) = -X := by
      dsimp only [X]; ring
    rw [← abs_mul, hid, abs_neg]
  rw [show 2 * |B| * Real.sqrt (γ₀ * γd) *
      |Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)| =
    2 * Real.sqrt (γ₀ * γd) *
      (|B| * |Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)|) by ring, hX_abs]
  rcases le_total 0 X with hX | hX
  · rw [abs_of_nonneg hX]
    linarith [sq_nonneg (Real.sqrt γd * B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r /
      Real.sqrt (r ^ (d - 1)) - 1 * Real.sqrt (γ₀ * V (ξ r) * r ^ (d - 1)))]
  · rw [abs_of_nonpos hX]
    linarith [sq_nonneg (Real.sqrt γd * B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r /
      Real.sqrt (r ^ (d - 1)) - (-1) * Real.sqrt (γ₀ * V (ξ r) * r ^ (d - 1)))]

private lemma firstSubmodelGeneralEnergyDensity_nonneg {d : ℕ} {B γ₀ γd : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) {V : ℝ → ℝ} {ξ : ℝ → ℝ} {r : ℝ} (hVr : 0 ≤ V (ξ r)) :
    0 ≤ firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r := by
  rw [firstSubmodelGeneralEnergyDensity_apply]
  have hpow : 0 ≤ (Real.sin (ξ r) / r) ^ (2 * (d - 1)) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγd (sq_nonneg _)) hpow)
    (sq_nonneg _)) (mul_nonneg hγ₀ hVr)

private lemma continuous_sin_pow_mul_sqrtV_projIcc (d : ℕ) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 Real.pi)) :
    Continuous (fun θ : ℝ ↦ Real.sin θ ^ (d - 1) *
      Real.sqrt (V (Set.projIcc 0 Real.pi Real.pi_pos.le θ))) :=
  (Real.continuous_sin.pow (d - 1)).mul
    (Real.continuous_sqrt.comp ((continuousOn_iff_continuous_domRestrict.mp hV_cont).comp
      continuous_projIcc))

private lemma integral_sin_pow_mul_sqrtV_projIcc_eq (d : ℕ) (V : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) *
        Real.sqrt (V (Set.projIcc 0 Real.pi Real.pi_pos.le θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.sqrt (V θ) := by
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  rw [congrArg Subtype.val (Set.projIcc_of_mem Real.pi_pos.le hθ)]

private lemma hasDerivAt_neg_integral_sin_pow_sqrtV (d : ℕ) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 Real.pi)) {ξ : ℝ → ℝ} {r : ℝ}
    (hξ_diff : DifferentiableAt ℝ ξ r) (hξ_mem : ξ r ∈ Set.Icc 0 Real.pi) :
    let g : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (d - 1) *
      Real.sqrt (V (Set.projIcc 0 Real.pi Real.pi_pos.le θ))
    HasDerivAt (fun t ↦ -(∫ θ in (0 : ℝ)..ξ t, g θ))
      (Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)) r := by
  intro g
  have hg_cont : Continuous g := continuous_sin_pow_mul_sqrtV_projIcc d hV_cont
  have hF : HasDerivAt (fun u ↦ ∫ θ in (0 : ℝ)..u, g θ) (g (ξ r)) (ξ r) :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (ξ r))
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  refine ((hF.comp r hξ_diff.hasDerivAt).neg).congr_deriv ?_
  dsimp only [g]
  rw [congrArg Subtype.val (Set.projIcc_of_mem Real.pi_pos.le hξ_mem)]
  ring

/-- **Integrated radial First Submodel BPS energy lower bound** (eq. (242)):
for `d : ℕ`, `0 ≤ γ₀, γ_d`, `V ≥ 0` continuous on `[0, π]`, and a radial profile `ξ` with
`ξ 0 = π`, `ξ(r) → 0`, `ξ r ∈ [0, π]` on `(0, ∞)`,
`Vol(S^{d-1}) ∫_0^∞ r^{d-1} ε_I(r) dr ≥ 2 |B| √(γ₀ γ_d) Vol(S^d) ⟨√V⟩_{S^d}`. -/
theorem firstSubmodel_bps_bound {d : ℕ} {B γ₀ γd : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 Real.pi))
    (hV_nn : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ V θ)
    {ξ : ℝ → ℝ} (hξ_cont : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ0 : ξ 0 = Real.pi)
    (hξ_top : Filter.Tendsto ξ Filter.atTop (𝓝 0))
    (hξ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ξ r)
    (hξ_mem : ∀ r ∈ Set.Ioi (0 : ℝ), ξ r ∈ Set.Icc 0 Real.pi)
    (hint : MeasureTheory.IntegrableOn
      (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r) (Set.Ioi 0)) :
    2 * |B| * Real.sqrt (γ₀ * γd) * TauCeti.roundSphereVolume d *
        firstSubmodelTargetAverage d (fun θ ↦ Real.sqrt (V θ)) ≤
      TauCeti.roundSphereVolume (d - 1) *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (d - 1) * firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r := by
  have hvol_pred : 0 ≤ TauCeti.roundSphereVolume (d - 1) :=
    (TauCeti.roundSphereVolume_pos (d - 1)).le
  have hvol_d_ne : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  by_cases hzero : |B| * Real.sqrt (γ₀ * γd) = 0
  · have hlhs : 2 * |B| * Real.sqrt (γ₀ * γd) * TauCeti.roundSphereVolume d *
        firstSubmodelTargetAverage d (fun θ ↦ Real.sqrt (V θ)) = 0 := by
      rw [show 2 * |B| * Real.sqrt (γ₀ * γd) = 2 * (|B| * Real.sqrt (γ₀ * γd)) by ring, hzero,
        mul_zero, zero_mul, zero_mul]
    rw [hlhs]
    refine mul_nonneg hvol_pred (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_)
    exact mul_nonneg (pow_nonneg (le_of_lt hr) _)
      (firstSubmodelGeneralEnergyDensity_nonneg hγ₀ hγd (hV_nn (ξ r) (hξ_mem r hr)))
  · have hc_pos : 0 < 2 * |B| * Real.sqrt (γ₀ * γd) := by
      have hnn : 0 ≤ |B| * Real.sqrt (γ₀ * γd) := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have hpos : 0 < |B| * Real.sqrt (γ₀ * γd) := lt_of_le_of_ne hnn (Ne.symm hzero)
      linarith
    let c : ℝ := 2 * |B| * Real.sqrt (γ₀ * γd)
    let g : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (d - 1) *
      Real.sqrt (V (Set.projIcc 0 Real.pi Real.pi_pos.le θ))
    have hg_cont : Continuous g := continuous_sin_pow_mul_sqrtV_projIcc d hV_cont
    have hξ_cont_Ioi : ContinuousOn ξ (Set.Ioi 0) := fun r hr ↦
      (hξ_diff r hr).continuousAt.continuousWithinAt
    have hmeas_sin : AEStronglyMeasurable (fun r ↦ Real.sin (ξ r) ^ (d - 1))
        (volume.restrict (Set.Ioi 0)) :=
      ((Real.continuous_sin.pow (d - 1)).comp_continuousOn hξ_cont_Ioi).aestronglyMeasurable
        measurableSet_Ioi
    have hmeas_V : AEStronglyMeasurable (fun r ↦ Real.sqrt (V (ξ r)))
        (volume.restrict (Set.Ioi 0)) := by
      have hm : AEStronglyMeasurable
          (fun r ↦ Real.sqrt (V (Set.projIcc 0 Real.pi Real.pi_pos.le (ξ r))))
          (volume.restrict (Set.Ioi 0)) :=
        ((Real.continuous_sqrt.comp ((continuousOn_iff_continuous_domRestrict.mp hV_cont).comp
          continuous_projIcc)).comp_continuousOn hξ_cont_Ioi).aestronglyMeasurable
          measurableSet_Ioi
      exact hm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        dsimp only
        rw [congrArg Subtype.val (Set.projIcc_of_mem Real.pi_pos.le (hξ_mem r hr))])
    have hint_top : IntegrableOn
        (fun r ↦ Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r))
        (Set.Ioi 0) := by
      refine (hint.const_mul c⁻¹).mono'
        ((hmeas_sin.mul hmeas_V).mul (aestronglyMeasurable_deriv ξ _).neg) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
      rw [Real.norm_eq_abs, mul_comm c⁻¹, le_mul_inv_iff₀' hc_pos]
      exact firstSubmodelGeneralEnergyDensity_pointwise_abs_lower hγ₀ hγd hr
        (hV_nn (ξ r) (hξ_mem r hr))
    have hprim : Continuous (fun u ↦ -(∫ θ in (0 : ℝ)..u, g θ)) :=
      (intervalIntegral.continuous_primitive (fun x y ↦ hg_cont.intervalIntegrable x y) 0).neg
    have htend : Filter.Tendsto (fun r ↦ -(∫ θ in (0 : ℝ)..ξ r, g θ)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, intervalIntegral.integral_same, neg_zero] using
        hprim.continuousAt.tendsto.comp hξ_top
    have hint_eval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t ↦ -(∫ θ in (0 : ℝ)..ξ t, g θ))
      ((hprim.continuousAt.continuousWithinAt).comp hξ_cont (fun _ _ ↦ Set.mem_univ _))
      (fun r hr ↦ hasDerivAt_neg_integral_sin_pow_sqrtV d hV_cont (hξ_diff r hr) (hξ_mem r hr))
      hint_top htend
    have hI_val : ∫ r in Set.Ioi (0 : ℝ),
        Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.sqrt (V θ) := by
      rw [hint_eval, hξ0, sub_neg_eq_add, zero_add, integral_sin_pow_mul_sqrtV_projIcc_eq]
    have hmono : c * ∫ r in Set.Ioi (0 : ℝ),
          Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r) ≤
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (d - 1) * firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (hint_top.const_mul c) hint measurableSet_Ioi
        fun r hr ↦ ?_
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hc_pos.le).trans
        (firstSubmodelGeneralEnergyDensity_pointwise_abs_lower hγ₀ hγd hr
          (hV_nn (ξ r) (hξ_mem r hr)))
    rw [hI_val] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hvol_pred
    have hLHS : 2 * |B| * Real.sqrt (γ₀ * γd) * TauCeti.roundSphereVolume d *
        firstSubmodelTargetAverage d (fun θ ↦ Real.sqrt (V θ)) =
        TauCeti.roundSphereVolume (d - 1) *
          (c * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.sqrt (V θ)) := by
      rw [firstSubmodelTargetAverage_apply]
      dsimp only [c]
      field_simp [hvol_d_ne]
    rwa [hLHS]

/-- Saturation of the radial First Submodel BPS bound along a Bogomolnyi solution satisfying
`B * (sin (ξ r) / r) ^ (d - 1) * deriv ξ r + √(γ₀ / γ_d) * √(V (ξ r)) = 0` with `0 ≤ B` and
`0 < γ_d`. -/
theorem firstSubmodel_bps_bound_saturation {d : ℕ} {B γ₀ γd : ℝ}
    (hB : 0 ≤ B) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γd) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 Real.pi))
    (hV_nn : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ V θ)
    {ξ : ℝ → ℝ} (hξ_cont : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ0 : ξ 0 = Real.pi)
    (hξ_top : Filter.Tendsto ξ Filter.atTop (𝓝 0))
    (hξ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ξ r)
    (hξ_mem : ∀ r ∈ Set.Ioi (0 : ℝ), ξ r ∈ Set.Icc 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioi (0 : ℝ),
      B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r +
        Real.sqrt (γ₀ / γd) * Real.sqrt (V (ξ r)) = 0) :
    TauCeti.roundSphereVolume (d - 1) *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (d - 1) * firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r =
      2 * |B| * Real.sqrt (γ₀ * γd) * TauCeti.roundSphereVolume d *
        firstSubmodelTargetAverage d (fun θ ↦ Real.sqrt (V θ)) := by
  have hvol_d_ne : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  have hsq_zero : ∀ r ∈ Set.Ioi (0 : ℝ),
      Real.sqrt γd * B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r / Real.sqrt (r ^ (d - 1)) -
        (-1) * Real.sqrt (γ₀ * V (ξ r) * r ^ (d - 1)) = 0 := by
    intro r (hr : 0 < r)
    have hrpow : 0 < r ^ (d - 1) := pow_pos hr _
    have hrs : Real.sqrt (r ^ (d - 1)) ≠ 0 := (Real.sqrt_pos.mpr hrpow).ne'
    have hVr : 0 ≤ V (ξ r) := hV_nn (ξ r) (hξ_mem r hr)
    have hbog_r : B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r =
        -(r ^ (d - 1) * (Real.sqrt (γ₀ / γd) * Real.sqrt (V (ξ r)))) := by
      have h1 := hbog r hr
      rw [div_pow] at h1
      have h2 : B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r / r ^ (d - 1) =
          -(Real.sqrt (γ₀ / γd) * Real.sqrt (V (ξ r))) := by
        linarith [show B * (Real.sin (ξ r) ^ (d - 1) / r ^ (d - 1)) * deriv ξ r =
          B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r / r ^ (d - 1) by ring]
      exact ((div_eq_iff hrpow.ne').mp h2).trans (by ring)
    have hsqrt_gd : Real.sqrt γd * Real.sqrt (γ₀ / γd) = Real.sqrt γ₀ := by
      rw [Real.sqrt_div hγ₀ γd]; field_simp [(Real.sqrt_pos.mpr hγd).ne']
    have hsqrt_num : Real.sqrt (γ₀ * V (ξ r) * r ^ (d - 1)) =
        Real.sqrt γ₀ * Real.sqrt (V (ξ r)) * Real.sqrt (r ^ (d - 1)) := by
      rw [Real.sqrt_mul (mul_nonneg hγ₀ hVr), Real.sqrt_mul hγ₀ (V (ξ r))]
    rw [neg_one_mul, sub_neg_eq_add, hsqrt_num,
      show Real.sqrt γd * B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r =
        Real.sqrt γd * (B * Real.sin (ξ r) ^ (d - 1) * deriv ξ r) by ring,
      hbog_r, show Real.sqrt γd * -(r ^ (d - 1) * (Real.sqrt (γ₀ / γd) * Real.sqrt (V (ξ r)))) =
        -(r ^ (d - 1) * ((Real.sqrt γd * Real.sqrt (γ₀ / γd)) * Real.sqrt (V (ξ r)))) by ring,
      hsqrt_gd]
    field_simp [hrs]
    rw [Real.sq_sqrt hrpow.le]
    ring
  have hpt : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ (d - 1) * firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r =
        2 * |B| * Real.sqrt (γ₀ * γd) *
          (Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)) := by
    intro r hr
    have hcomp := firstSubmodelGeneralEnergyDensity_radial_square_completion
      (d := d) (B := B) (σ := -1) hγ₀ hγd.le (by norm_num) hr (hV_nn (ξ r) (hξ_mem r hr))
    rw [hsq_zero r hr, sq, mul_zero, zero_add] at hcomp
    rw [abs_of_nonneg hB]
    linarith [hcomp]
  by_cases hzero : |B| * Real.sqrt (γ₀ * γd) = 0
  · have heq0 : Set.EqOn
        (fun r ↦ r ^ (d - 1) * firstSubmodelGeneralEnergyDensity d B γ₀ γd V ξ r) 0
        (Set.Ioi 0) := fun r hr ↦ by
      dsimp only
      rw [hpt r hr, Pi.zero_apply,
        show 2 * |B| * Real.sqrt (γ₀ * γd) = 2 * (|B| * Real.sqrt (γ₀ * γd)) by ring,
        hzero, mul_zero, zero_mul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq0]
    simp only [Pi.zero_def, MeasureTheory.integral_zero, mul_zero,
      show 2 * |B| * Real.sqrt (γ₀ * γd) = 2 * (|B| * Real.sqrt (γ₀ * γd)) by ring,
      hzero, zero_mul]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB fun h ↦ by simp [← h] at hzero
    have hnn : ∀ r ∈ Set.Ioi (0 : ℝ),
        0 ≤ Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r) := by
      intro r (hr : 0 < r)
      have h1 := hbog r hr
      rw [div_pow] at h1
      have h2 : B * (Real.sin (ξ r) ^ (d - 1) / r ^ (d - 1)) * (-deriv ξ r) =
          Real.sqrt (γ₀ / γd) * Real.sqrt (V (ξ r)) := by linarith
      have hmul_eq : B / r ^ (d - 1) *
          (Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)) =
          Real.sqrt (γ₀ / γd) * Real.sqrt (V (ξ r)) * Real.sqrt (V (ξ r)) := by
        calc
          B / r ^ (d - 1) * (Real.sin (ξ r) ^ (d - 1) * Real.sqrt (V (ξ r)) * (-deriv ξ r)) =
              (B * (Real.sin (ξ r) ^ (d - 1) / r ^ (d - 1)) * (-deriv ξ r)) *
                Real.sqrt (V (ξ r)) := by ring
          _ = _ := by rw [h2]
      exact nonneg_of_mul_nonneg_right (by rw [hmul_eq]; positivity)
        (div_pos hB_pos (pow_pos hr _))
    let g : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (d - 1) *
      Real.sqrt (V (Set.projIcc 0 Real.pi Real.pi_pos.le θ))
    have hg_cont : Continuous g := continuous_sin_pow_mul_sqrtV_projIcc d hV_cont
    have hprim : Continuous (fun u ↦ -(∫ θ in (0 : ℝ)..u, g θ)) :=
      (intervalIntegral.continuous_primitive (fun x y ↦ hg_cont.intervalIntegrable x y) 0).neg
    have htend : Filter.Tendsto (fun r ↦ -(∫ θ in (0 : ℝ)..ξ r, g θ)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, intervalIntegral.integral_same, neg_zero] using
        hprim.continuousAt.tendsto.comp hξ_top
    have hint_eval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
      (g := fun t ↦ -(∫ θ in (0 : ℝ)..ξ t, g θ))
      ((hprim.continuousAt.continuousWithinAt).comp hξ_cont (fun _ _ ↦ Set.mem_univ _))
      (fun r hr ↦ hasDerivAt_neg_integral_sin_pow_sqrtV d hV_cont (hξ_diff r hr) (hξ_mem r hr))
      hnn htend
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_const_mul,
      hint_eval, hξ0, sub_neg_eq_add, zero_add, integral_sin_pow_mul_sqrtV_projIcc_eq,
      firstSubmodelTargetAverage_apply]
    field_simp [hvol_d_ne]

/-- Specialization of `firstSubmodel_bps_bound_saturation` to `IsFirstSubmodelBogomolnyiPm (-1)` on
`pionMassPotential s` for `0 ≤ s`. -/
theorem firstSubmodel_bps_bound_pionMass_saturation {d : ℕ} {B γ₀ γd s : ℝ}
    (hB : 0 ≤ B) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γd) (hs : 0 ≤ s)
    {ξ : ℝ → ℝ} (hξ_cont : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ0 : ξ 0 = Real.pi)
    (hξ_top : Filter.Tendsto ξ Filter.atTop (𝓝 0))
    (hξ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ξ r)
    (hξ_mem : ∀ r ∈ Set.Ioi (0 : ℝ), ξ r ∈ Set.Icc 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioi (0 : ℝ), IsFirstSubmodelBogomolnyiPm (-1) d B γ₀ γd s ξ r) :
    TauCeti.roundSphereVolume (d - 1) *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (d - 1) * firstSubmodelEnergyDensity d B γ₀ γd s ξ r =
      2 * |B| * Real.sqrt (γ₀ * γd) * TauCeti.roundSphereVolume d *
        firstSubmodelTargetAverage d (fun θ ↦ Real.sqrt (pionMassPotential s θ)) := by
  have hcont : Continuous (pionMassPotential s) := by
    have hfun : pionMassPotential s = fun θ ↦ (1 - Real.cos θ) ^ s :=
      funext fun θ ↦ pionMassPotential_apply s θ
    rw [hfun]
    exact (continuous_const.sub Real.continuous_cos).rpow_const fun _ ↦ Or.inr hs
  have hbog' : ∀ r ∈ Set.Ioi (0 : ℝ),
      B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r +
        Real.sqrt (γ₀ / γd) * Real.sqrt (pionMassPotential s (ξ r)) = 0 := fun r hr ↦ by
    simpa only [isFirstSubmodelBogomolnyiPm_iff, neg_mul, one_mul, sub_neg_eq_add] using hbog r hr
  have h := firstSubmodel_bps_bound_saturation hB hγ₀ hγd hcont.continuousOn
    (fun θ _ ↦ pionMassPotential_nonneg s θ) hξ_cont hξ0 hξ_top hξ_diff hξ_mem hbog'
  simpa only [firstSubmodelGeneralEnergyDensity_pionMassPotential] using h

/-- **General (non-radial) integrated First Submodel BPS energy lower bound** (eq. (238)–(242)):
for any differentiable sphere-valued map `φ : ℝ^d → S^d` and nonnegative potential `V ≥ 0`,
`2 √(γ₀ γ_d) ∫ x, √(V (φ x)) |topologicalChargeDensity φ x| ≤ ∫ x, (γ_d ℒ_{2d} + γ₀ V)`. -/
theorem firstSubmodel_general_integral_bps_bound {d : ℕ} {γ₀ γd : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hγd : 0 ≤ γd) {V : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) (hdiff : Differentiable ℝ φ) (hV : ∀ y, 0 ≤ V y)
    (hint_kin : MeasureTheory.Integrable (fun x ↦ skyrmeTermAntisym d (skyrmeJacobian φ x)))
    (hint_pot : MeasureTheory.Integrable (fun x ↦ V (φ x)))
    (hint_charge : MeasureTheory.Integrable
      (fun x ↦ Real.sqrt (V (φ x)) * |topologicalChargeDensity φ x|)) :
    2 * Real.sqrt (γ₀ * γd) * ∫ x, Real.sqrt (V (φ x)) * |topologicalChargeDensity φ x| ≤
      ∫ x, (γd * skyrmeTermAntisym d (skyrmeJacobian φ x) + γ₀ * V (φ x)) := by
  have hpt : ∀ x,
      2 * Real.sqrt (γ₀ * γd) * (Real.sqrt (V (φ x)) * |topologicalChargeDensity φ x|) ≤
        γd * skyrmeTermAntisym d (skyrmeJacobian φ x) + γ₀ * V (φ x) := fun x ↦ by
    have h := firstSubmodel_pointwise_bound_of_sphere hsphere (hdiff x) hγ₀ hγd (hV (φ x))
    rw [Real.sqrt_mul (mul_nonneg hγ₀ hγd)] at h; linarith [h]
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono (hint_charge.const_mul _)
    ((hint_kin.const_mul γd).add (hint_pot.const_mul γ₀)) hpt

/-! ### 3. Second Submodel Pointwise AM–GM and Sum-of-Squares Decomposition (eq. (258)–(301)) -/

private lemma sqrt_eigenvalues_prod_eq_det_sqrt {m : ℕ} (J : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    ∏ i : Fin m, Real.sqrt ((Matrix.isHermitian_rightCauchyGreen J).eigenvalues i) =
      Real.sqrt (Matrix.rightCauchyGreen J).det := by
  let hH := Matrix.isHermitian_rightCauchyGreen J
  have hpsd := Matrix.posSemidef_rightCauchyGreen J
  have hlam_sq : (fun i ↦ Real.sqrt (hH.eigenvalues i) ^ 2) = hH.eigenvalues := funext fun i ↦
    Real.sq_sqrt (hpsd.eigenvalues_nonneg i)
  have hsq : (∏ i : Fin m, Real.sqrt (hH.eigenvalues i)) ^ 2 = (Matrix.rightCauchyGreen J).det := by
    rw [← Finset.prod_pow, hlam_sq, hH.det_eq_prod_eigenvalues]; rfl
  rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _)]

/-- **Pointwise second-submodel AM–GM inequality** (eq. (261)–(266)):
in even spatial dimension `d = 2 * k`,
`C(2k, k) √(det (Jᵀ J)) ≤ skyrmeTermAntisym k J`. -/
theorem secondSubmodel_amgm_bound (k : ℕ) (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) :
    (Nat.choose (2 * k) k : ℝ) * Real.sqrt (Matrix.rightCauchyGreen J).det ≤
      skyrmeTermAntisym k J := by
  let hH := Matrix.isHermitian_rightCauchyGreen J
  have hpsd := Matrix.posSemidef_rightCauchyGreen J
  let lam : Fin (2 * k) → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
  have hlam_sq : (fun i ↦ lam i ^ 2) = hH.eigenvalues := funext fun i ↦
    Real.sq_sqrt (hpsd.eigenvalues_nonneg i)
  have heig : (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval hH.eigenvalues =
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) := by
    rw [hlam_sq]
  rw [← sqrt_eigenvalues_prod_eq_det_sqrt J,
    skyrmeTermAntisym_eq_esymm_eigenvalues (d := 2 * k) (n := k) (by omega), heig]
  exact Matrix.middle_esymm_amgm k lam

/-- Equality characterization in `secondSubmodel_amgm_bound` when `0 < det (Jᵀ J)`:
equality holds iff all strain eigenvalues are equal. -/
theorem secondSubmodel_amgm_eq_iff (k : ℕ) {J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ}
    (hdet : 0 < (Matrix.rightCauchyGreen J).det) :
    (Nat.choose (2 * k) k : ℝ) * Real.sqrt (Matrix.rightCauchyGreen J).det =
        skyrmeTermAntisym k J ↔
      ∀ i j : Fin (2 * k),
        (Matrix.isHermitian_rightCauchyGreen J).eigenvalues i =
          (Matrix.isHermitian_rightCauchyGreen J).eigenvalues j := by
  let hH := Matrix.isHermitian_rightCauchyGreen J
  have hpsd := Matrix.posSemidef_rightCauchyGreen J
  have heig_pos : ∀ i : Fin (2 * k), 0 < hH.eigenvalues i := fun i ↦ by
    refine lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) fun hi0 ↦ hdet.ne' ?_
    change (hH.eigenvalues |> fun _ ↦ (Matrix.rightCauchyGreen J).det) = 0
    rw [hH.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi0.symm
  let lam : Fin (2 * k) → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
  have hlam_pos : ∀ i : Fin (2 * k), 0 < lam i := fun i ↦ Real.sqrt_pos.mpr (heig_pos i)
  have hlam_sq : (fun i ↦ lam i ^ 2) = hH.eigenvalues := funext fun i ↦
    Real.sq_sqrt (heig_pos i).le
  have heig : (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval hH.eigenvalues =
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) := by
    rw [hlam_sq]
  rw [← sqrt_eigenvalues_prod_eq_det_sqrt J,
    skyrmeTermAntisym_eq_esymm_eigenvalues (d := 2 * k) (n := k) (by omega), heig,
    Matrix.middle_esymm_amgm_eq_iff k hlam_pos]
  exact ⟨fun h i j ↦ by
    have hsq := congrArg (· ^ 2) (h i j)
    dsimp only [lam] at hsq
    rwa [Real.sq_sqrt (heig_pos i).le, Real.sq_sqrt (heig_pos j).le] at hsq,
    fun h i j ↦ by dsimp only [lam]; rw [h i j]⟩

/-- Sphere-valued topological charge density version of `secondSubmodel_amgm_bound`. -/
theorem secondSubmodel_amgm_bound_of_sphere (k : ℕ)
    {φ : EuclideanSpace ℝ (Fin (2 * k)) → EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin (2 * k))}
    (hdiff : DifferentiableAt ℝ φ x) :
    (Nat.choose (2 * k) k : ℝ) * |topologicalChargeDensity φ x| ≤
      skyrmeTermAntisym k (skyrmeJacobian φ x) := by
  have hdet := topologicalChargeDensity_sq_eq_det_rightCauchyGreen hsphere hdiff
  rw [← Real.sqrt_sq_eq_abs, hdet]
  exact secondSubmodel_amgm_bound k (skyrmeJacobian φ x)

/-- Metric-weighted version of `secondSubmodel_amgm_bound`. -/
theorem secondSubmodel_amgm_bound_metric (k : ℕ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) {gInv : Fin (2 * k) → ℝ}
    (hg : ∀ i, 0 ≤ gInv i) :
    (Nat.choose (2 * k) k : ℝ) * Real.sqrt (metricStrainTensor J gInv).det ≤
      skyrmeTermAntisymMetric k J gInv := by
  rw [skyrmeTermAntisymMetric_eq_skyrmeTermAntisym k J hg, metricStrainTensor_eq_rightCauchyGreen]
  exact secondSubmodel_amgm_bound k (weightedJacobian J gInv)

/-- Metric-weighted sphere-valued topological charge density version of `secondSubmodel_amgm_bound`.
-/
theorem secondSubmodel_amgm_bound_metric_of_sphere (k : ℕ)
    {φ : EuclideanSpace ℝ (Fin (2 * k)) → EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin (2 * k))}
    (hdiff : DifferentiableAt ℝ φ x) {gInv : Fin (2 * k) → ℝ} (hg : ∀ i, 0 ≤ gInv i) :
    (Nat.choose (2 * k) k : ℝ) * Real.sqrt (∏ i : Fin (2 * k), gInv i) *
        |topologicalChargeDensity φ x| ≤
      skyrmeTermAntisymMetric k (skyrmeJacobian φ x) gInv := by
  have hdet := topologicalChargeDensity_sq_eq_det_rightCauchyGreen hsphere hdiff
  have hsqrt : Real.sqrt (metricStrainTensor (skyrmeJacobian φ x) gInv).det =
      Real.sqrt (∏ i : Fin (2 * k), gInv i) * |topologicalChargeDensity φ x| := by
    rw [det_metricStrainTensor _ hg, ← hdet,
      Real.sqrt_mul (Finset.prod_nonneg fun i _ ↦ hg i), Real.sqrt_sq_eq_abs]
  rw [mul_assoc, ← hsqrt]
  exact secondSubmodel_amgm_bound_metric k (skyrmeJacobian φ x) hg

/-- **Repaired signed sum-of-squares decomposition** (eq. (290), (295), (299) repaired, with
`Nat.choose (2 * k) k` in place of the printed `C^2_{d/2}`):
for `σ ^ 2 = 1`,
`e_k(λ₁², …, λ_{2k}²) = (1/2) ∑_{|S|=k} (∏_S λ_i + σ ∏_{U\S} λ_j)² - σ C(2k, k) ∏_i λ_i`. -/
theorem secondSubmodel_sum_sq_decomposition (k : ℕ) (lam : Fin (2 * k) → ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) =
      (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
          ((∏ i ∈ S, lam i) + σ * ∏ j ∈ Finset.univ \ S, lam j) ^ 2 -
        σ * (Nat.choose (2 * k) k : ℝ) * ∏ i : Fin (2 * k), lam i := by
  let U : Finset (Fin (2 * k)) := Finset.univ
  have hexpand : ∀ S ∈ U.powersetCard k,
      ((∏ i ∈ S, lam i) + σ * ∏ j ∈ U \ S, lam j) ^ 2 =
        (∏ i ∈ S, lam i ^ 2) + (∏ j ∈ U \ S, lam j ^ 2) +
          2 * σ * ∏ i : Fin (2 * k), lam i := fun S _ ↦ by
    have hprod : (∏ j ∈ U \ S, lam j) * (∏ i ∈ S, lam i) = ∏ i : Fin (2 * k), lam i :=
      Finset.prod_sdiff (Finset.subset_univ S)
    rw [add_sq, mul_pow, hσ, one_mul, ← Finset.prod_pow, ← Finset.prod_pow]
    calc
      (∏ i ∈ S, lam i ^ 2) + 2 * (∏ i ∈ S, lam i) * (σ * ∏ j ∈ U \ S, lam j) +
          ∏ j ∈ U \ S, lam j ^ 2 =
          (∏ i ∈ S, lam i ^ 2) + (∏ j ∈ U \ S, lam j ^ 2) +
            2 * σ * ((∏ j ∈ U \ S, lam j) * (∏ i ∈ S, lam i)) := by ring
      _ = _ := by rw [hprod]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfirst : (∑ S ∈ U.powersetCard k, ∏ i ∈ S, lam i ^ 2) =
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) := by
    simp [MvPolynomial.esymm, map_sum, map_prod, U]
  have hcard_c : ∀ {S : Finset (Fin (2 * k))}, S ∈ U.powersetCard k →
      (U \ S) ∈ U.powersetCard k := fun {S} hS ↦ by
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, hS.2]; omega⟩
  have hsecond : (∑ S ∈ U.powersetCard k, ∏ j ∈ U \ S, lam j ^ 2) =
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) := by
    rw [← hfirst]
    exact Finset.sum_bij (fun S _ ↦ U \ S) (fun _ hS ↦ hcard_c hS)
      (fun _ _ _ _ h12 ↦ by
        simpa only [U, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using
          congrArg (U \ ·) h12)
      (fun T hT ↦ ⟨U \ T, hcard_c hT, Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)⟩)
      (fun _ _ ↦ rfl)
  have hthird : (∑ _ ∈ U.powersetCard k, 2 * σ * ∏ i : Fin (2 * k), lam i) =
      2 * σ * ((Nat.choose (2 * k) k : ℝ) * ∏ i : Fin (2 * k), lam i) := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [hfirst, hsecond, hthird]; ring

-- Subtraction (`σ = -1`) specialization of `secondSubmodel_sum_sq_decomposition` via
-- `Matrix.middle_esymm_sum_sq_decomposition`.
private lemma secondSubmodel_sum_sq_decomposition_sub (k : ℕ) (lam : Fin (2 * k) → ℝ) :
    (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) =
      (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
          ((∏ i ∈ S, lam i) - ∏ j ∈ Finset.univ \ S, lam j) ^ 2 +
        (Nat.choose (2 * k) k : ℝ) * ∏ i : Fin (2 * k), lam i := by
  linarith [Matrix.middle_esymm_sum_sq_decomposition k lam]

/-- Repaired matrix sum-of-squares decomposition for `skyrmeTermAntisym k J` (eq. (295)/(299)
repaired with `Nat.choose (2 * k) k`). -/
theorem secondSubmodel_matrix_sum_sq_decomposition (k : ℕ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) :
    let lam : Fin (2 * k) → ℝ := fun i ↦
      Real.sqrt ((Matrix.isHermitian_rightCauchyGreen J).eigenvalues i)
    skyrmeTermAntisym k J =
      (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
          ((∏ i ∈ S, lam i) - ∏ j ∈ Finset.univ \ S, lam j) ^ 2 +
        (Nat.choose (2 * k) k : ℝ) * Real.sqrt (Matrix.rightCauchyGreen J).det := by
  intro lam
  have hlam_sq : (fun i ↦ lam i ^ 2) = (Matrix.isHermitian_rightCauchyGreen J).eigenvalues :=
    funext fun i ↦ Real.sq_sqrt ((Matrix.posSemidef_rightCauchyGreen J).eigenvalues_nonneg i)
  have heig : (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval
        (Matrix.isHermitian_rightCauchyGreen J).eigenvalues =
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) := by
    rw [hlam_sq]
  rw [skyrmeTermAntisym_eq_esymm_eigenvalues (d := 2 * k) (n := k) (by omega),
    heig, secondSubmodel_sum_sq_decomposition_sub k lam, sqrt_eigenvalues_prod_eq_det_sqrt J]

/-- Metric-weighted repaired matrix sum-of-squares decomposition for
`skyrmeTermAntisymMetric k J gInv`. -/
theorem secondSubmodel_metric_sum_sq_decomposition (k : ℕ)
    (J : Matrix (Fin (2 * k + 1)) (Fin (2 * k)) ℝ) {gInv : Fin (2 * k) → ℝ}
    (hg : ∀ i, 0 ≤ gInv i) :
    let lam : Fin (2 * k) → ℝ := fun i ↦
      Real.sqrt ((Matrix.isHermitian_rightCauchyGreen (weightedJacobian J gInv)).eigenvalues i)
    skyrmeTermAntisymMetric k J gInv =
      (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
          ((∏ i ∈ S, lam i) - ∏ j ∈ Finset.univ \ S, lam j) ^ 2 +
        (Nat.choose (2 * k) k : ℝ) * Real.sqrt (metricStrainTensor J gInv).det := by
  rw [skyrmeTermAntisymMetric_eq_skyrmeTermAntisym k J hg, metricStrainTensor_eq_rightCauchyGreen]
  exact secondSubmodel_matrix_sum_sq_decomposition k (weightedJacobian J gInv)

/-! ### 4. Self-Duality Equivalence and Hedgehog Rigidity (eq. (277) ↔ (280)) -/

/-- **Self-duality implication** (eq. (277) → (280)):
if at least `k` eigenvalues `lam i` are nonzero and every `k`-subset satisfies
`∏_{i ∈ S} λ_i + σ ∏_{j ∉ S} λ_j = 0`, then ALL `2k` eigenvalues are nonzero and share the same
square `λ_i² = λ_j²`. When eigenvalues may be negative (or when selecting the `+` anti-soliton
`σ = 1` vs `-` soliton `σ = -1` branch), full equivalence additionally requires the global
sign-product condition `0 < (-σ) * ∏ i, lam i` (see `secondSubmodel_selfDual_iff_of_ne_zero`). -/
theorem secondSubmodel_selfDual_sq_eq (k : ℕ) {lam : Fin (2 * k) → ℝ} (σ : ℝ)
    (hcard : k ≤ (Finset.univ.filter fun i ↦ lam i ≠ 0).card)
    (hsd : ∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
      (∏ i ∈ S, lam i) + σ * (∏ j ∈ Finset.univ \ S, lam j) = 0) :
    (∀ i, lam i ≠ 0) ∧ (∀ i j, lam i ^ 2 = lam j ^ 2) := by
  have hne : ∀ i, lam i ≠ 0 := by
    obtain ⟨R, hRA, hRcard⟩ := Finset.exists_subset_card_eq hcard
    have hRmem : R ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hRcard⟩
    have hR_prod : (∏ x ∈ R, lam x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦ (Finset.mem_filter.mp (hRA hx)).2
    have hcomp_prod : (∏ y ∈ Finset.univ \ R, lam y) ≠ 0 := fun hcomp ↦ by
      have h0 := hsd R hRmem
      rw [hcomp, mul_zero, add_zero] at h0
      exact hR_prod h0
    intro i
    by_cases hiR : i ∈ R
    · exact (Finset.mem_filter.mp (hRA hiR)).2
    · exact Finset.prod_ne_zero_iff.mp hcomp_prod i
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiR⟩)
  refine ⟨hne, fun i j ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 i
  let U : Finset (Fin (2 * k)) := Finset.univ
  let W : Finset (Fin (2 * k)) := U \ {i, j}
  have hWcard : W.card = 2 * k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hij,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨R, hRW, hRcard⟩ := Finset.exists_subset_card_eq (s := W) (n := k - 1) (by omega)
  have hiR : i ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hRW h)).2 (by simp)
  have hjR : j ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hRW h)).2 (by simp)
  let Q : Finset (Fin (2 * k)) := W \ R
  have hiQ : i ∉ Q := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (by simp)
  have hjQ : j ∉ Q := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (by simp)
  have hc₁ : U \ insert i R = insert j Q := by
    ext x; simp only [U, W, Q, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and]
    by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all
  have hc₂ : U \ insert j R = insert i Q := by
    ext x; simp only [U, W, Q, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and]
    by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all
  have hp₁ := hsd (insert i R) (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiR, hRcard]; omega⟩)
  have hp₂ := hsd (insert j R) (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjR, hRcard]; omega⟩)
  rw [hc₁, Finset.prod_insert hiR, Finset.prod_insert hjQ] at hp₁
  rw [hc₂, Finset.prod_insert hjR, Finset.prod_insert hiQ] at hp₂
  have h1 : lam i * ∏ x ∈ R, lam x = -σ * (lam j * ∏ x ∈ Q, lam x) := by linarith
  have h2 : lam j * ∏ x ∈ R, lam x = -σ * (lam i * ∏ x ∈ Q, lam x) := by linarith
  have hmul : (lam i ^ 2 - lam j ^ 2) * ∏ x ∈ R, lam x = 0 := by
    calc
      (lam i ^ 2 - lam j ^ 2) * ∏ x ∈ R, lam x =
          lam i * (lam i * ∏ x ∈ R, lam x) - lam j * (lam j * ∏ x ∈ R, lam x) := by ring
      _ = lam i * (-σ * (lam j * ∏ x ∈ Q, lam x)) -
            lam j * (-σ * (lam i * ∏ x ∈ Q, lam x)) := by rw [h1, h2]
      _ = 0 := by ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun x _ ↦ hne x))

/-- **Positive self-duality equivalence** (eq. (277) ↔ (280)):
for `∀ i, 0 < lam i`, `∀ |S| = k, ∏_S λ = ∏_{U \ S} λ` iff all `lam i` are equal (here the
positivity hypothesis fixes `0 < ∏ i, lam i` on the `σ = -1` soliton branch; for signed nonzero
eigenvalues on either `+` (`σ = 1`) or `-` (`σ = -1`) branch, see
`secondSubmodel_selfDual_iff_of_ne_zero`). -/
theorem secondSubmodel_selfDual_iff_of_pos (k : ℕ) {lam : Fin (2 * k) → ℝ}
    (hpos : ∀ i, 0 < lam i) :
    (∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        ∏ i ∈ S, lam i = ∏ j ∈ Finset.univ \ S, lam j) ↔
      ∀ i j, lam i = lam j := by
  constructor
  · intro hsd
    have hcard : k ≤ (Finset.univ.filter fun i ↦ lam i ≠ 0).card := by
      have hf : (Finset.univ.filter fun i ↦ lam i ≠ 0) = Finset.univ :=
        Finset.filter_eq_self.mpr fun i _ ↦ (hpos i).ne'
      rw [hf, Finset.card_univ, Fintype.card_fin]
      omega
    have hsq := (secondSubmodel_selfDual_sq_eq k (-1) hcard fun S hS ↦ by
      linarith [hsd S hS]).2
    intro i j
    exact (sq_eq_sq₀ (hpos i).le (hpos j).le).mp (hsq i j)
  · intro heq S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hCcard : (Finset.univ \ S : Finset (Fin (2 * k))).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, hScard]; omega
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hS0 := Finset.card_eq_zero.mp hScard; subst hS0; simp
    · have hconst : ∀ x, lam x = lam ⟨0, by omega⟩ := fun x ↦ heq x ⟨0, by omega⟩
      simp_rw [hconst, Finset.prod_const, hScard, hCcard]

/-- Nonnegative self-duality equivalence when at least `k` eigenvalues are nonzero. -/
theorem secondSubmodel_selfDual_iff_of_nonneg (k : ℕ) {lam : Fin (2 * k) → ℝ}
    (hnn : ∀ i, 0 ≤ lam i) (hcard : k ≤ (Finset.univ.filter fun i ↦ lam i ≠ 0).card) :
    (∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        ∏ i ∈ S, lam i = ∏ j ∈ Finset.univ \ S, lam j) ↔
      (∀ i, 0 < lam i) ∧ (∀ i j, lam i = lam j) := by
  constructor
  · intro hsd
    have hne := (secondSubmodel_selfDual_sq_eq k (-1) hcard fun S hS ↦ by
      linarith [hsd S hS]).1
    have hpos : ∀ i, 0 < lam i := fun i ↦ lt_of_le_of_ne (hnn i) (hne i).symm
    exact ⟨hpos, (secondSubmodel_selfDual_iff_of_pos k hpos).mp hsd⟩
  · rintro ⟨hpos, heq⟩
    exact (secondSubmodel_selfDual_iff_of_pos k hpos).mpr heq

/-- **Signed non-vanishing self-duality equivalence** (eq. (277) ↔ (280) with sign-product):
for `1 ≤ k`, `∀ i, lam i ≠ 0`, and `σ ^ 2 = 1` (`+` anti-soliton `σ = 1` vs `-` soliton `σ = -1`),
`∀ |S| = k, ∏_S λ + σ ∏_{U \ S} λ = 0` iff all squares `lam i ^ 2` are equal and
`0 < (-σ) * ∏ i, lam i`. -/
theorem secondSubmodel_selfDual_iff_of_ne_zero (k : ℕ) (hk : 1 ≤ k) {lam : Fin (2 * k) → ℝ}
    (hne : ∀ i, lam i ≠ 0) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        (∏ i ∈ S, lam i) + σ * (∏ j ∈ Finset.univ \ S, lam j) = 0) ↔
      (∀ i j, lam i ^ 2 = lam j ^ 2) ∧ (0 < (-σ) * ∏ i : Fin (2 * k), lam i) := by
  constructor
  · intro hsd
    have hcard : k ≤ (Finset.univ.filter fun i ↦ lam i ≠ 0).card := by
      rw [Finset.filter_eq_self.mpr fun i _ ↦ hne i, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (2 * k)))) (n := k)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hS := hsd S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩)
    set B : ℝ := ∏ j ∈ Finset.univ \ S, lam j
    have hA : ∏ i ∈ S, lam i = (-σ) * B := by linarith
    have hB_sq : 0 < B ^ 2 := sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j)
    have hprod : (-σ) * ∏ i : Fin (2 * k), lam i = B ^ 2 := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S)]
      change (-σ) * (B * ∏ i ∈ S, lam i) = B ^ 2
      rw [hA, show (-σ) * (B * ((-σ) * B)) = σ ^ 2 * B ^ 2 by ring, hσ, one_mul]
    exact ⟨(secondSubmodel_selfDual_sq_eq k σ hcard hsd).2, hprod ▸ hB_sq⟩
  · rintro ⟨hsq, hpos⟩ S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hCcard : (Finset.univ \ S : Finset (Fin (2 * k))).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, hScard]; omega
    let i₀ : Fin (2 * k) := ⟨0, by omega⟩
    have hsq_eq : (∏ i ∈ S, lam i) ^ 2 = (∏ j ∈ Finset.univ \ S, lam j) ^ 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      have hconst : ∀ i, lam i ^ 2 = lam i₀ ^ 2 := fun i ↦ hsq i i₀
      simp_rw [hconst, Finset.prod_const, hScard, hCcard]
    set A : ℝ := ∏ i ∈ S, lam i; set B : ℝ := ∏ j ∈ Finset.univ \ S, lam j
    have hdiff : (A + σ * B) * (A - σ * B) = 0 := by
      calc (A + σ * B) * (A - σ * B) = A ^ 2 - σ ^ 2 * B ^ 2 := by ring
        _ = 0 := by rw [hσ, one_mul, hsq_eq, sub_self]
    have hne0 : A - σ * B ≠ 0 := fun h ↦ by
      have hprod : (-σ) * ∏ i : Fin (2 * k), lam i = -(B ^ 2) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        change (-σ) * (B * A) = -(B ^ 2)
        rw [sub_eq_zero.mp h, show (-σ) * (B * (σ * B)) = -(σ ^ 2 * B ^ 2) by ring, hσ, one_mul]
      linarith [sq_nonneg B]
    exact (mul_eq_zero.mp hdiff).resolve_right hne0

/-- Special `d = 2` (`k = 1`) self-duality equivalence: the two `1`-subset equations reduce to the
single relation `lam 0 + σ * lam 1 = 0` when `σ ^ 2 = 1`. -/
theorem secondSubmodel_selfDual_dim_two (lam : Fin 2 → ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (∀ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
        (∏ i ∈ S, lam i) + σ * (∏ j ∈ Finset.univ \ S, lam j) = 0) ↔
      lam 0 + σ * lam 1 = 0 := by
  have h0c : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
  have h1c : (Finset.univ \ ({1} : Finset (Fin 2))) = {0} := by decide
  constructor
  · intro h
    simpa only [h0c, Finset.prod_singleton] using
      h {0} (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)
  · intro h01 S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS.2
    subst ha
    have hcases : a = 0 ∨ a = 1 := by
      fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hcases with rfl | rfl
    · simpa only [h0c, Finset.prod_singleton] using h01
    · rw [h1c, Finset.prod_singleton, Finset.prod_singleton]
      have hmul : lam 1 + σ * lam 0 = σ * (σ * lam 1 + lam 0) := by
        calc
          lam 1 + σ * lam 0 = σ ^ 2 * lam 1 + σ * lam 0 := by rw [hσ, one_mul]
          _ = σ * (σ * lam 1 + lam 0) := by ring
      rw [hmul, add_comm (σ * lam 1) (lam 0), h01, mul_zero]

/-- **Hedgehog self-duality rigidity theorem** (footnote 3 of `arXiv:2108.08694v3`):
for `2 ≤ k` (`d = 2 * k ≥ 4`), if `sinDivR ≠ 0` and all entries of
`hedgehogStrainEigenvaluesEven k w xiDeriv sinDivR` are equal, then `∀ i : Fin k, w i ^ 2 = 1`,
`|∏ i : Fin k, (w i : ℝ)| = 1`, and `xiDeriv ^ 2 = sinDivR ^ 2`. -/
theorem hedgehog_selfDual_rigidity {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℤ)
    (xiDeriv sinDivR : ℝ) (hsin : sinDivR ≠ 0)
    (heq : ∀ a b : Fin (2 * k),
      hedgehogStrainEigenvaluesEven k w xiDeriv sinDivR a =
        hedgehogStrainEigenvaluesEven k w xiDeriv sinDivR b) :
    (∀ i : Fin k, w i ^ 2 = 1) ∧ |∏ i : Fin k, (w i : ℝ)| = 1 ∧ xiDeriv ^ 2 = sinDivR ^ 2 := by
  have h1 : hedgehogStrainEigenvaluesEven k w xiDeriv sinDivR ⟨1, by omega⟩ = sinDivR ^ 2 := by
    simp [hedgehogStrainEigenvaluesEven_apply, show (1 : ℕ) < k by omega]
  have h01 : xiDeriv ^ 2 = sinDivR ^ 2 := by
    have h0 := heq ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [h1] at h0
    simpa [hedgehogStrainEigenvaluesEven_apply] using h0
  have hw : ∀ i : Fin k, w i ^ 2 = 1 := fun i ↦ by
    have hi := heq ⟨k + i.val, by omega⟩ ⟨1, by omega⟩
    rw [h1] at hi
    simp only [hedgehogStrainEigenvaluesEven_apply,
      show k + i.val ≠ 0 by omega, ↓reduceDIte, show ¬ k + i.val < k by omega] at hi
    have hidx : (⟨k + i.val - k, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at hi
    exact_mod_cast (mul_right_cancel₀ (pow_ne_zero 2 hsin)
      (by simpa [one_mul] using hi.trans (one_mul _).symm) : (w i : ℝ) ^ 2 = 1)
  have hprod : |∏ i : Fin k, (w i : ℝ)| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, ← Finset.prod_pow,
      show (∏ i : Fin k, (w i : ℝ) ^ 2) = ∏ _i : Fin k, (1 : ℝ) from
        Finset.prod_congr rfl fun i _ ↦ by exact_mod_cast hw i,
      Finset.prod_const_one, Real.sqrt_one]
  exact ⟨hw, hprod, h01⟩

/-! ### 5. Hedgehog Combinatorial Inequality and Integrated Second Submodel BPS Bound -/

/-- Nonnegativity of `windingK d n w` for all `d, n : ℕ` and `w : Fin (d / 2) → ℤ`. -/
theorem windingK_nonneg (d n : ℕ) (w : Fin (d / 2) → ℤ) : 0 ≤ windingK d n w := by
  rw [windingK_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

private lemma prod_hedgehogStrainEigenvaluesEven {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℤ) (α : ℝ) :
    ∏ j : Fin (2 * k), hedgehogStrainEigenvaluesEven k w α 1 j =
      α ^ 2 * (∏ i : Fin k, (w i : ℝ)) ^ 2 := by
  let e : Fin (k + k) ≃ Fin (2 * k) := finCongr (two_mul k).symm
  rw [← Equiv.prod_comp e (hedgehogStrainEigenvaluesEven k w α 1), Fin.prod_univ_add]
  have hleft : (∏ a : Fin k, hedgehogStrainEigenvaluesEven k w α 1 (e (Fin.castAdd k a))) =
      α ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Fin.prod_univ_succ]
    have h0 : hedgehogStrainEigenvaluesEven (m + 1) w α 1 (e (Fin.castAdd (m + 1) 0)) = α ^ 2 := by
      simp [e, hedgehogStrainEigenvaluesEven_apply]
    have hrest : (∏ a : Fin m, hedgehogStrainEigenvaluesEven (m + 1) w α 1
        (e (Fin.castAdd (m + 1) a.succ))) = 1 := Finset.prod_eq_one fun a _ ↦ by
      have ha := a.isLt
      simp [e, hedgehogStrainEigenvaluesEven_apply, show a.val + 1 < m + 1 by omega]
    rw [h0, hrest, mul_one]
  have hright : (∏ i : Fin k, hedgehogStrainEigenvaluesEven k w α 1 (e (Fin.natAdd k i))) =
      (∏ i : Fin k, (w i : ℝ)) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hedgehogStrainEigenvaluesEven_apply,
      show k + i.val ≠ 0 by omega, ↓reduceDIte, show ¬ k + i.val < k by omega, one_pow, mul_one]
    rw [show (⟨k + i.val - k, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
  rw [hleft, hright]

private lemma windingK_div_sqrt_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b / Real.sqrt (b / a) = Real.sqrt (a * b) := by
  rw [Real.sqrt_div hb.le, Real.sqrt_mul ha.le, div_div_eq_mul_div,
    div_eq_iff (Real.sqrt_pos.mpr hb).ne']
  calc
    b * Real.sqrt a = Real.sqrt a * (Real.sqrt b * Real.sqrt b) := by
      rw [Real.mul_self_sqrt hb.le]; ring
    _ = Real.sqrt a * Real.sqrt b * Real.sqrt b := by ring

private lemma hedgehog_amgm_setup {k : ℕ} (hk : 1 ≤ k) {w : Fin k → ℤ} (hw : ∀ i, w i ≠ 0) :
    let w' : Fin ((2 * k) / 2) → ℤ := w ∘ Fin.cast (by omega)
    let Ksub := windingK (2 * k) (k - 1) w'
    let Khalf := windingK (2 * k) k w'
    let α := Real.sqrt (Khalf / Ksub)
    let lam : Fin (2 * k) → ℝ := fun j ↦ Real.sqrt (hedgehogStrainEigenvaluesEven k w α 1 j)
    0 < Ksub ∧ 0 < Khalf ∧ 0 < α ∧ (∀ j, 0 < lam j) ∧
      (∏ j : Fin (2 * k), lam j = α * |∏ i : Fin k, (w i : ℝ)|) ∧
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun j ↦ lam j ^ 2) = 2 * Khalf ∧
      Khalf / α = Real.sqrt (Ksub * Khalf) := by
  intro w' Ksub Khalf α lam
  have hKsub : 0 < Ksub := windingK_pos (by omega) (by omega) fun j ↦ hw _
  have hKhalf : 0 < Khalf := windingK_pos (by omega) (by omega) fun j ↦ hw _
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hKhalf hKsub)
  have hα_sq : α ^ 2 = Khalf / Ksub := Real.sq_sqrt (div_nonneg hKhalf.le hKsub.le)
  have hlam_ev : ∀ j : Fin (2 * k), 0 < hedgehogStrainEigenvaluesEven k w α 1 j := fun j ↦ by
    simp only [hedgehogStrainEigenvaluesEven_apply]
    split_ifs
    · exact sq_pos_of_pos hα_pos
    · norm_num
    · exact mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (hw ⟨j.val - k, by omega⟩)))
        (by positivity)
  have hlam_pos : ∀ j : Fin (2 * k), 0 < lam j := fun j ↦ Real.sqrt_pos.mpr (hlam_ev j)
  have hlam_sq : (fun j ↦ lam j ^ 2) = hedgehogStrainEigenvaluesEven k w α 1 := funext fun j ↦
    Real.sq_sqrt (hlam_ev j).le
  have hprod_lam : ∏ j : Fin (2 * k), lam j = α * |∏ i : Fin k, (w i : ℝ)| := by
    have hsq : (∏ j : Fin (2 * k), lam j) ^ 2 = (α * |∏ i : Fin k, (w i : ℝ)|) ^ 2 := by
      rw [← Finset.prod_pow, hlam_sq, prod_hedgehogStrainEigenvaluesEven hk w α, mul_pow, sq_abs]
    exact (sq_eq_sq₀ (Finset.prod_nonneg fun j _ ↦ (hlam_pos j).le)
      (mul_nonneg hα_pos.le (abs_nonneg _))).mp hsq
  have hesymm : (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun j ↦ lam j ^ 2) = 2 * Khalf := by
    rw [hlam_sq, esymm_hedgehogStrainEigenvaluesEven hk hk w α 1, one_pow, one_pow, mul_one,
      one_mul, hα_sq, div_mul_cancel₀ _ hKsub.ne']
    change Khalf + Khalf = 2 * Khalf
    ring
  exact ⟨hKsub, hKhalf, hα_pos, hlam_pos, hprod_lam, hesymm, windingK_div_sqrt_ratio hKsub hKhalf⟩

/-- **Hedgehog combinatorial inequality** (Section 3.1 / eq. (269)):
for `1 ≤ k` and any `w : Fin k → ℤ`,
`|∏ i, w_i| * C(2k, k) ≤ 2 * √({}_{2k}K_{k-1}(w) * {}_{2k}K_k(w))`. -/
theorem abs_prod_mul_choose_le_two_sqrt_windingK {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℤ) :
    |∏ i : Fin k, (w i : ℝ)| * (Nat.choose (2 * k) k : ℝ) ≤
      2 * Real.sqrt (windingK (2 * k) (k - 1) (w ∘ Fin.cast (by omega)) *
        windingK (2 * k) k (w ∘ Fin.cast (by omega))) := by
  by_cases hw : ∀ i : Fin k, w i ≠ 0
  · obtain ⟨_, _, hα_pos, _, hprod_lam, hesymm, hKdiv⟩ := hedgehog_amgm_setup hk hw
    have hamgm := Matrix.middle_esymm_amgm k
      (fun j ↦ Real.sqrt (hedgehogStrainEigenvaluesEven k w
        (Real.sqrt (windingK (2 * k) k (w ∘ Fin.cast (by omega)) /
          windingK (2 * k) (k - 1) (w ∘ Fin.cast (by omega)))) 1 j))
    rw [hprod_lam, hesymm] at hamgm
    rw [← hKdiv, mul_div_assoc', le_div_iff₀ hα_pos]
    linarith [hamgm]
  · push Not at hw
    obtain ⟨i₀, hi₀⟩ := hw
    have hprod0 : (∏ i : Fin k, (w i : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod0, abs_zero, zero_mul]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- **Equality characterization in `abs_prod_mul_choose_le_two_sqrt_windingK`**:
for `1 ≤ k` and nonzero `w : Fin k → ℤ`, equality holds iff `k = 1 ∨ ∀ i, w i ^ 2 = 1`. -/
theorem abs_prod_mul_choose_eq_two_sqrt_windingK_iff {k : ℕ} (hk : 1 ≤ k)
    {w : Fin k → ℤ} (hw : ∀ i, w i ≠ 0) :
    |∏ i : Fin k, (w i : ℝ)| * (Nat.choose (2 * k) k : ℝ) =
        2 * Real.sqrt (windingK (2 * k) (k - 1) (w ∘ Fin.cast (by omega)) *
          windingK (2 * k) k (w ∘ Fin.cast (by omega))) ↔
      k = 1 ∨ ∀ i : Fin k, w i ^ 2 = 1 := by
  let w' : Fin ((2 * k) / 2) → ℤ := w ∘ Fin.cast (by omega)
  let α : ℝ := Real.sqrt (windingK (2 * k) k w' / windingK (2 * k) (k - 1) w')
  let lam : Fin (2 * k) → ℝ := fun j ↦ Real.sqrt (hedgehogStrainEigenvaluesEven k w α 1 j)
  obtain ⟨hKsub, hKhalf, hα_pos, hlam_pos, hprod_lam, hesymm, hKdiv⟩ := hedgehog_amgm_setup hk hw
  have hα_sq : α ^ 2 = windingK (2 * k) k w' / windingK (2 * k) (k - 1) w' :=
    Real.sq_sqrt (div_nonneg hKhalf.le hKsub.le)
  have heq_iff :
      (|∏ i : Fin k, (w i : ℝ)| * (Nat.choose (2 * k) k : ℝ) =
          2 * Real.sqrt (windingK (2 * k) (k - 1) w' * windingK (2 * k) k w')) ↔
        (Nat.choose (2 * k) k : ℝ) * (∏ j : Fin (2 * k), lam j) =
          (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun j ↦ lam j ^ 2) := by
    rw [hprod_lam, hesymm, ← hKdiv, show 2 * (windingK (2 * k) k w' / α) =
      (2 * windingK (2 * k) k w') / α by ring, eq_div_iff hα_pos.ne']
    constructor <;> intro h <;> linarith
  rw [heq_iff, Matrix.middle_esymm_amgm_eq_iff k hlam_pos]
  constructor
  · intro heq_lam
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact Or.inl rfl
    · right
      have hev_eq : ∀ a b : Fin (2 * k),
          hedgehogStrainEigenvaluesEven k w α 1 a = hedgehogStrainEigenvaluesEven k w α 1 b :=
        fun a b ↦ by
          have h := congrArg (· ^ 2) (heq_lam a b)
          have hnn : ∀ j, 0 ≤ hedgehogStrainEigenvaluesEven k w α 1 j := fun j ↦ by
            simp only [hedgehogStrainEigenvaluesEven_apply]; split_ifs <;> positivity
          rwa [Real.sq_sqrt (hnn a), Real.sq_sqrt (hnn b)] at h
      exact (hedgehog_selfDual_rigidity hk2 w α 1 one_ne_zero hev_eq).1
  · rintro (rfl | hw1)
    · have hK0 : windingK 2 0 w' = 1 := by simp [w']
      have hK1 : windingK 2 1 w' = (w 0 : ℝ) ^ 2 := by
        simp only [w', windingK_even even_two, Nat.reduceDiv, tsub_self, show 1 + 1 = 2 by rfl,
          Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, tsub_zero,
          Nat.choose_zero_right, Nat.cast_one, one_mul, MvPolynomial.esymm_one,
          MvPolynomial.eval_X, Fin.sum_univ_one, Function.comp_apply]
        norm_num
      have hα_w : α ^ 2 = (w 0 : ℝ) ^ 2 := by rw [hα_sq, Nat.sub_self, hK0, hK1, div_one]
      intro i j
      have hev : ∀ x : Fin (2 * 1), hedgehogStrainEigenvaluesEven 1 w α 1 x = (w 0 : ℝ) ^ 2 :=
        fun x ↦ by fin_cases x <;> simp [hedgehogStrainEigenvaluesEven_apply, hα_w]
      change Real.sqrt _ = Real.sqrt _
      rw [hev i, hev j]
    · have hKsub_eq : windingK (2 * k) (k - 1) w' = (Nat.choose (2 * k - 1) (k - 1) : ℝ) :=
        windingK_of_sq_eq_one (by omega) fun j ↦ hw1 _
      have hKhalf_eq : windingK (2 * k) k w' = (Nat.choose (2 * k - 1) k : ℝ) :=
        windingK_of_sq_eq_one (by omega) fun j ↦ hw1 _
      have hsym : Nat.choose (2 * k - 1) (k - 1) = Nat.choose (2 * k - 1) k := by
        have h := Nat.choose_symm (n := 2 * k - 1) (k := k - 1) (by omega)
        rw [show 2 * k - 1 - (k - 1) = k by omega] at h
        exact h.symm
      have hα1 : α = 1 := by
        dsimp only [α]
        have hne : (Nat.choose (2 * k - 1) k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        rw [hKsub_eq, hKhalf_eq, hsym, div_self hne, Real.sqrt_one]
      intro i j
      have hev : ∀ x : Fin (2 * k), hedgehogStrainEigenvaluesEven k w α 1 x = 1 := fun x ↦ by
        simp only [hedgehogStrainEigenvaluesEven_apply, hα1, one_pow, mul_one]
        split_ifs <;> [rfl; rfl; exact_mod_cast hw1 _]
      change Real.sqrt _ = Real.sqrt _
      rw [hev i, hev j]

private lemma even_windingK_cast_identities (k : ℕ) (w : Fin ((2 * k) / 2) → ℤ) :
    (∏ i : Fin k, ((w ∘ Fin.cast (by omega : k = (2 * k) / 2)) i : ℝ) =
      ∏ i : Fin ((2 * k) / 2), (w i : ℝ)) ∧
    (Nat.choose (2 * k) k = Nat.choose (2 * k) ((2 * k) / 2)) ∧
    (windingK (2 * k) (k - 1) ((w ∘ Fin.cast (by omega : k = (2 * k) / 2)) ∘
        Fin.cast (by omega : (2 * k) / 2 = k)) =
      windingK (2 * k) ((2 * k) / 2 - 1) w) ∧
    (windingK (2 * k) k ((w ∘ Fin.cast (by omega : k = (2 * k) / 2)) ∘
        Fin.cast (by omega : (2 * k) / 2 = k)) =
      windingK (2 * k) ((2 * k) / 2) w) := by
  have hdiv : (2 * k) / 2 = k := by omega
  have hw_eq : (w ∘ Fin.cast (by omega : k = (2 * k) / 2)) ∘
      Fin.cast (by omega : (2 * k) / 2 = k) = w := by ext i; rfl
  refine ⟨Fintype.prod_equiv (Fin.castOrderIso hdiv.symm).toEquiv _ _ fun _ ↦ rfl,
    congrArg (Nat.choose (2 * k)) hdiv.symm, ?_, ?_⟩
  · rw [hw_eq]; exact congrArg (fun n ↦ windingK (2 * k) n w) (by omega)
  · rw [hw_eq]; exact congrArg (fun n ↦ windingK (2 * k) n w) hdiv.symm

/-- Even-dimensional wrapper for `abs_prod_mul_choose_le_two_sqrt_windingK`. -/
theorem abs_prod_mul_choose_le_two_sqrt_windingK_of_even {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (w : Fin (d / 2) → ℤ) :
    |∏ i : Fin (d / 2), (w i : ℝ)| * (Nat.choose d (d / 2) : ℝ) ≤
      2 * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w) := by
  obtain ⟨k, hdk⟩ := hd_even
  have hk2 : d = 2 * k := by omega
  subst hk2
  obtain ⟨hprod, hch, hw1, hw2⟩ := even_windingK_cast_identities k w
  simpa only [hprod, hch, hw1, hw2] using
    abs_prod_mul_choose_le_two_sqrt_windingK (by omega : 1 ≤ k) (w ∘ Fin.cast (by omega))

/-- Even-dimensional equality characterization for
`abs_prod_mul_choose_le_two_sqrt_windingK_of_even`:
for `2 ≤ d` even and nonzero `w : Fin (d / 2) → ℤ`, equality holds iff `d = 2 ∨ ∀ i, w i ^ 2 = 1`.
-/
theorem abs_prod_mul_choose_eq_two_sqrt_windingK_iff_of_even {d : ℕ} (hd : 2 ≤ d)
    (hd_even : Even d) {w : Fin (d / 2) → ℤ} (hw : ∀ i, w i ≠ 0) :
    |∏ i : Fin (d / 2), (w i : ℝ)| * (Nat.choose d (d / 2) : ℝ) =
        2 * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w) ↔
      d = 2 ∨ ∀ i : Fin (d / 2), w i ^ 2 = 1 := by
  obtain ⟨k, hdk⟩ := hd_even
  have hk2 : d = 2 * k := by omega
  subst hk2
  obtain ⟨hprod, hch, hw1, hw2⟩ := even_windingK_cast_identities k w
  have hiff := abs_prod_mul_choose_eq_two_sqrt_windingK_iff (by omega : 1 ≤ k)
    (w := w ∘ Fin.cast (by omega)) fun i ↦ hw _
  simp only [hprod, hch, hw1, hw2] at hiff
  rw [hiff]
  constructor <;> rintro (hk_eq | hsq)
  · exact Or.inl (by omega)
  · exact Or.inr fun i ↦ hsq ⟨i.val, by omega⟩
  · exact Or.inl (by omega)
  · exact Or.inr fun i ↦ hsq _

private lemma secondSubmodel_radial_amgm_pointwise {k : ℕ} (hk : 1 ≤ k) {Ksub Khalf : ℝ}
    (hKsub : 0 ≤ Ksub) (hKhalf : 0 ≤ Khalf) {ξ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    2 * Real.sqrt (Ksub * Khalf) * |Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r)| ≤
      r ^ (2 * k - 1) * ((Ksub * deriv ξ r ^ 2 + Khalf * (Real.sin (ξ r) / r) ^ 2) *
        (Real.sin (ξ r) / r) ^ (2 * k - 2)) := by
  let X : ℝ := Real.sqrt (r * Ksub) * Real.sin (ξ r) ^ (k - 1) * (-deriv ξ r)
  let Y : ℝ := Real.sqrt (r⁻¹ * Khalf) * Real.sin (ξ r) ^ k
  have hX2 : X ^ 2 =
      r ^ (2 * k - 1) * (Ksub * deriv ξ r ^ 2 * (Real.sin (ξ r) / r) ^ (2 * k - 2)) := by
    dsimp only [X]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hr.le hKsub), neg_sq, ← pow_mul, div_pow,
      show r ^ (2 * k - 1) = r * r ^ (2 * k - 2) by rw [← pow_succ']; congr 1; omega,
      show Real.sin (ξ r) ^ ((k - 1) * 2) = Real.sin (ξ r) ^ (2 * k - 2) by congr 1; omega]
    field_simp [pow_ne_zero (2 * k - 2) hr.ne']
  have hY2 : Y ^ 2 = r ^ (2 * k - 1) *
      (Khalf * (Real.sin (ξ r) / r) ^ 2 * (Real.sin (ξ r) / r) ^ (2 * k - 2)) := by
    dsimp only [Y]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hr.le) hKhalf), ← pow_mul, div_pow,
      div_pow, show Real.sin (ξ r) ^ (k * 2) =
        Real.sin (ξ r) ^ 2 * Real.sin (ξ r) ^ (2 * k - 2) by rw [← pow_add]; congr 1; omega]
    field_simp [hr.ne', pow_ne_zero 2 hr.ne', pow_ne_zero (2 * k - 2) hr.ne']
    rw [show r ^ (2 * k - 1) = r * r ^ (2 * k - 2) by rw [← pow_succ']; congr 1; omega]
    ring
  have hXY : |X * Y| =
      Real.sqrt (Ksub * Khalf) * |Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r)| := by
    have hsqrt_id : Real.sqrt (r * Ksub) * Real.sqrt (r⁻¹ * Khalf) =
        Real.sqrt (Ksub * Khalf) := by
      rw [← Real.sqrt_mul (mul_nonneg hr.le hKsub),
        show r * Ksub * (r⁻¹ * Khalf) = (r * r⁻¹) * (Ksub * Khalf) by ring,
        mul_inv_cancel₀ hr.ne', one_mul]
    have hsin_pow : Real.sin (ξ r) ^ (k - 1) * Real.sin (ξ r) ^ k =
        Real.sin (ξ r) ^ (2 * k - 1) := by rw [← pow_add]; congr 1; omega
    rw [show X * Y = (Real.sqrt (r * Ksub) * Real.sqrt (r⁻¹ * Khalf)) *
        (Real.sin (ξ r) ^ (k - 1) * Real.sin (ξ r) ^ k * (-deriv ξ r)) by dsimp only [X, Y]; ring,
      hsqrt_id, hsin_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have ham : 2 * |X * Y| ≤ X ^ 2 + Y ^ 2 := by
    rcases le_total 0 (X * Y) with hxy | hxy
    · rw [abs_of_nonneg hxy]; linarith [sq_nonneg (X - Y)]
    · rw [abs_of_nonpos hxy]; linarith [sq_nonneg (X + Y)]
  rw [hXY, hX2, hY2] at ham
  linarith [ham]

/-- **Integrated radial Second Submodel BPS energy lower bound** (eq. (269)):
for `1 ≤ k`, `d = 2 * k`, `0 ≤ γ`, and radial profile `ξ` with `ξ 0 = π` and `ξ(r) → 0`,
`Vol(S^{d-1}) ∫_0^∞ r^{d-1} ε_II(r) dr ≥ |B| γ C(d, k) Vol(S^d)` where `B = ∏ w_i`. -/
theorem secondSubmodel_bps_bound {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 ≤ γ) (w : Fin k → ℤ)
    {ξ : ℝ → ℝ} (hξ_cont : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ0 : ξ 0 = Real.pi)
    (hξ_top : Filter.Tendsto ξ Filter.atTop (𝓝 0))
    (hξ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ξ r)
    (hint : MeasureTheory.IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * k - 1) * (γ *
        (windingK (2 * k) (k - 1) (w ∘ Fin.cast (by omega)) * deriv ξ r ^ 2 +
          windingK (2 * k) k (w ∘ Fin.cast (by omega)) * (Real.sin (ξ r) / r) ^ 2) *
        (Real.sin (ξ r) / r) ^ (2 * k - 2)))
      (Set.Ioi 0)) :
    |∏ i : Fin k, (w i : ℝ)| * γ * (Nat.choose (2 * k) k : ℝ) *
        TauCeti.roundSphereVolume (2 * k) ≤
      TauCeti.roundSphereVolume (2 * k - 1) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k - 1) * (γ *
          (windingK (2 * k) (k - 1) (w ∘ Fin.cast (by omega)) * deriv ξ r ^ 2 +
            windingK (2 * k) k (w ∘ Fin.cast (by omega)) * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (2 * k - 2)) := by
  let w' : Fin ((2 * k) / 2) → ℤ := w ∘ Fin.cast (by omega)
  let Ksub : ℝ := windingK (2 * k) (k - 1) w'
  let Khalf : ℝ := windingK (2 * k) k w'
  have hKsub_nn : 0 ≤ Ksub := windingK_nonneg (2 * k) (k - 1) w'
  have hKhalf_nn : 0 ≤ Khalf := windingK_nonneg (2 * k) k w'
  have hvol_pred : 0 ≤ TauCeti.roundSphereVolume (2 * k - 1) :=
    (TauCeti.roundSphereVolume_pos (2 * k - 1)).le
  have hcomb := abs_prod_mul_choose_le_two_sqrt_windingK hk w
  have hpt_abs : ∀ r ∈ Set.Ioi (0 : ℝ),
      |∏ i : Fin k, (w i : ℝ)| * γ * (Nat.choose (2 * k) k : ℝ) *
          |Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r)| ≤
        r ^ (2 * k - 1) * (γ * (Ksub * deriv ξ r ^ 2 + Khalf * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (2 * k - 2)) := fun r hr ↦ by
    calc
      |∏ i : Fin k, (w i : ℝ)| * γ * (Nat.choose (2 * k) k : ℝ) *
          |Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r)| =
          (γ * (|∏ i : Fin k, (w i : ℝ)| * (Nat.choose (2 * k) k : ℝ))) *
            |Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r)| := by ring
      _ ≤ (γ * (2 * Real.sqrt (Ksub * Khalf))) *
            |Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hγ) (abs_nonneg _)
      _ = γ * (2 * Real.sqrt (Ksub * Khalf) *
            |Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r)|) := by ring
      _ ≤ γ * (r ^ (2 * k - 1) * ((Ksub * deriv ξ r ^ 2 + Khalf * (Real.sin (ξ r) / r) ^ 2) *
            (Real.sin (ξ r) / r) ^ (2 * k - 2))) :=
        mul_le_mul_of_nonneg_left
          (secondSubmodel_radial_amgm_pointwise hk hKsub_nn hKhalf_nn hr) hγ
      _ = _ := by ring
  by_cases hzero : |∏ i : Fin k, (w i : ℝ)| * γ = 0
  · have hlhs : |∏ i : Fin k, (w i : ℝ)| * γ * (Nat.choose (2 * k) k : ℝ) *
        TauCeti.roundSphereVolume (2 * k) = 0 := by rw [hzero, zero_mul, zero_mul]
    rw [hlhs]
    refine mul_nonneg hvol_pred (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_)
    have hpow : 0 ≤ (Real.sin (ξ r) / r) ^ (2 * k - 2) := by
      rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    exact mul_nonneg (pow_nonneg (le_of_lt hr) _)
      (mul_nonneg (mul_nonneg hγ (add_nonneg (mul_nonneg hKsub_nn (sq_nonneg _))
        (mul_nonneg hKhalf_nn (sq_nonneg _)))) hpow)
  · let c : ℝ := |∏ i : Fin k, (w i : ℝ)| * γ * (Nat.choose (2 * k) k : ℝ)
    have hc_pos : 0 < c := by
      have hnn : 0 ≤ |∏ i : Fin k, (w i : ℝ)| * γ := mul_nonneg (abs_nonneg _) hγ
      exact mul_pos (lt_of_le_of_ne hnn (Ne.symm hzero))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hξ_cont_Ioi : ContinuousOn ξ (Set.Ioi 0) := fun r hr ↦
      (hξ_diff r hr).continuousAt.continuousWithinAt
    have hmeas_sin : AEStronglyMeasurable (fun r ↦ Real.sin (ξ r) ^ (2 * k - 1))
        (volume.restrict (Set.Ioi 0)) :=
      ((Real.continuous_sin.pow (2 * k - 1)).comp_continuousOn hξ_cont_Ioi).aestronglyMeasurable
        measurableSet_Ioi
    have hint_top : IntegrableOn
        (fun r ↦ Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r)) (Set.Ioi 0) := by
      refine (hint.const_mul c⁻¹).mono'
        (hmeas_sin.mul (aestronglyMeasurable_deriv ξ _).neg) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
      rw [Real.norm_eq_abs, mul_comm c⁻¹, le_mul_inv_iff₀' hc_pos]
      exact hpt_abs r hr
    have hcharge := integral_hedgehogTopologicalCharge_radial (2 * k) (fun _ ↦ (1 : ℤ))
      hξ_cont hξ0 hξ_top hξ_diff hint_top
    simp only [Int.cast_one, Finset.prod_const_one, one_mul] at hcharge
    have hmono : c * ∫ r in Set.Ioi (0 : ℝ),
          Real.sin (ξ r) ^ (2 * k - 1) * (-deriv ξ r) ≤
        ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k - 1) * (γ *
          (Ksub * deriv ξ r ^ 2 + Khalf * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (2 * k - 2)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (hint_top.const_mul c) hint measurableSet_Ioi
        fun r hr ↦ ?_
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hc_pos.le).trans (hpt_abs r hr)
    rw [hcharge] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hvol_pred
    have hLHS : TauCeti.roundSphereVolume (2 * k - 1) *
          (c * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k - 1)) =
        |∏ i : Fin k, (w i : ℝ)| * γ * (Nat.choose (2 * k) k : ℝ) *
          TauCeti.roundSphereVolume (2 * k) := by
      dsimp only [c]
      calc
        TauCeti.roundSphereVolume (2 * k - 1) *
            (|∏ i : Fin k, (w i : ℝ)| * γ * (Nat.choose (2 * k) k : ℝ) *
              ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k - 1)) =
            |∏ i : Fin k, (w i : ℝ)| * γ * (Nat.choose (2 * k) k : ℝ) *
              (TauCeti.roundSphereVolume (2 * k - 1) *
                ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k - 1)) := by ring
        _ = _ := by rw [roundSphereVolume_pred_mul_integral_sin_pow (d := 2 * k) (by omega)]
    rwa [hLHS] at hmul

/-- Even-dimensional wrapper for `secondSubmodel_bps_bound`. -/
theorem secondSubmodel_bps_bound_of_even {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d) {γ : ℝ}
    (hγ : 0 ≤ γ) (w : Fin (d / 2) → ℤ)
    {ξ : ℝ → ℝ} (hξ_cont : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ0 : ξ 0 = Real.pi)
    (hξ_top : Filter.Tendsto ξ Filter.atTop (𝓝 0))
    (hξ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ξ r)
    (hint : MeasureTheory.IntegrableOn
      (fun r : ℝ ↦ r ^ (d - 1) * (γ *
        (windingK d (d / 2 - 1) w * deriv ξ r ^ 2 +
          windingK d (d / 2) w * (Real.sin (ξ r) / r) ^ 2) *
        (Real.sin (ξ r) / r) ^ (d - 2)))
      (Set.Ioi 0)) :
    |∏ i : Fin (d / 2), (w i : ℝ)| * γ * (Nat.choose d (d / 2) : ℝ) *
        TauCeti.roundSphereVolume d ≤
      TauCeti.roundSphereVolume (d - 1) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (γ *
          (windingK d (d / 2 - 1) w * deriv ξ r ^ 2 +
            windingK d (d / 2) w * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (d - 2)) := by
  obtain ⟨k, hdk⟩ := hd_even
  have hk2 : d = 2 * k := by omega
  subst hk2
  obtain ⟨hprod, hch, hw1, hw2⟩ := even_windingK_cast_identities k w
  simpa only [hprod, hch, hw1, hw2] using
    secondSubmodel_bps_bound (by omega : 1 ≤ k) hγ (w ∘ Fin.cast (by omega))
      hξ_cont hξ0 hξ_top hξ_diff (by simpa only [hw1, hw2] using hint)

/-- **General (non-radial) integrated Second Submodel BPS energy lower bound** (eq. (261)–(269)):
for any differentiable sphere-valued map `φ : ℝ^(2k) → S^(2k)` and `0 ≤ γ`,
`γ * C(2k, k) * ∫ x, |topologicalChargeDensity φ x| ≤ ∫ x, γ * skyrmeTermAntisym k (J x)`. -/
theorem secondSubmodel_general_integral_bps_bound {k : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {φ : EuclideanSpace ℝ (Fin (2 * k)) → EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) (hdiff : Differentiable ℝ φ)
    (hint_kin : MeasureTheory.Integrable (fun x ↦ skyrmeTermAntisym k (skyrmeJacobian φ x)))
    (hint_charge : MeasureTheory.Integrable (fun x ↦ |topologicalChargeDensity φ x|)) :
    γ * (Nat.choose (2 * k) k : ℝ) * ∫ x, |topologicalChargeDensity φ x| ≤
      ∫ x, γ * skyrmeTermAntisym k (skyrmeJacobian φ x) := by
  have hpt : ∀ x,
      (γ * (Nat.choose (2 * k) k : ℝ)) * |topologicalChargeDensity φ x| ≤
        γ * skyrmeTermAntisym k (skyrmeJacobian φ x) := fun x ↦ by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (secondSubmodel_amgm_bound_of_sphere k hsphere (hdiff x)) hγ
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono (hint_charge.const_mul _) (hint_kin.const_mul γ) hpt

end Papers.arxiv_2108_08694
