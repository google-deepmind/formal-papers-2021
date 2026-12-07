module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaolin Ji, Shige Peng, Ying Peng, Xichuan
   Zhang, "A Novel Control Method for Solving High-Dimensional Hamiltonian Systems Through Deep
   Neural Networks", arXiv:2111.02636, https://arxiv.org/abs/2111.02636, DOI:
   https://doi.org/10.1137/24m1647084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02636.Defs
public import Papers.arxiv_2111_02636.HamiltonianWellPosedness
public import Papers.arxiv_2111_02636.NumericalMethod
public import Papers.arxiv_2111_02636.StochasticMaximumPrinciple

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
import PaperLib.Probability.StochasticCalculus.MonotoneFBSDE
import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 2.2 Main Theorems: Optimal Control to Hamiltonian System and Pre-Dual Reformulation

Formalizes the forward-control-to-Hamiltonian reduction and envelope theory from Section 2.2
of `arXiv:2111.02636v2` under standard Lean axioms:

* `controlledState_trunc_indist`: horizon-`T` truncation of admissible controlled trajectories.
* `norm_hamOpA_zero_le` and `integrableOn_norm_sq_hamOpA_zero`: uniform bound and $L^2((0,T])$
  integrability of $A(t, 0)$ derived from `SatisfiesAssu1Lipschitz`, `SatisfiesAssu1PosMonotone`,
  and `SatisfiesAssu2`.
* `phi_inner_gradient_le_sub` and `legendreCost_inner_gradient_le_sub`: supporting-hyperplane
  convexity inequalities induced by `SatisfiesAssu1PosMonotone`.
* `extendedHamiltonian_sup_eq_hamiltonian`: inverse Legendre-Fenchel biconjugacy `\eqref{eq-H-uv}`.
* `thm2_optimalControl_solves_hamiltonianSystem`: Theorem 2 (`\label{thm-main}`, `L332-444`),
  including `\eqref{eq-yzF-solution-1}` and `\eqref{eq-yzF-solution}`.
* `prop3_dualPreFunc_reformulation`: Proposition 3 (`\label{cor-1}`, `L447-529`), including
  `\eqref{eq-J-solution-F}`, `\eqref{eq-F-max}`, `\eqref{eq-Fy-zero}`, `\eqref{eq-yzF-solution-F}`,
  and `\eqref{eq-y_F}`.

## Source correspondence

* `2021-1120-Hsys.tex`: `\label{thm-main}` (`L332-444`),
  `\label{cor-1}` (`L447-529`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2111_02636

/-! ### 1. Private Gradient, Dual-Space, and Predictability Helpers -/

section Helpers

private def phaseInlCLM' (n d : ℕ) : State n →L[ℝ] PhaseSpace n d :=
  ((WithLp.linearEquiv 2 ℝ (State n × DualSpace n d)).symm.toLinearMap.comp
    (LinearMap.inl ℝ (State n) (DualSpace n d))).toContinuousLinearMap

private def phaseMidCLM' (n d : ℕ) : State n →L[ℝ] PhaseSpace n d :=
  (phaseDualInrCLM n d).comp (dualInlCLM n d)

private def phaseInrCLM' (n d : ℕ) : MatrixSpace n d →L[ℝ] PhaseSpace n d :=
  (phaseDualInrCLM n d).comp (dualInrCLM n d)

private lemma phaseInlCLM'_apply {n d : ℕ} (x : State n) :
    phaseInlCLM' n d x = mkPhase x 0 0 := by
  dsimp only [phaseInlCLM']; rw [mkPhase_def]; dsimp only; rw [mkDual_zero]; rfl

private lemma phaseMidCLM'_apply {n d : ℕ} (y : State n) :
    phaseMidCLM' n d y = mkPhase 0 y 0 := by
  simp only [phaseMidCLM', ContinuousLinearMap.comp_apply, dualInlCLM_apply,
    phaseDualInrCLM_apply, mkPhase_def]

private lemma phaseInrCLM'_apply {n d : ℕ} (z : MatrixSpace n d) :
    phaseInrCLM' n d z = mkPhase 0 0 z := by
  simp only [phaseInrCLM', ContinuousLinearMap.comp_apply, dualInrCLM_apply,
    phaseDualInrCLM_apply, mkPhase_def]

private lemma differentiable_H_x {n d : ℕ} {H : PhaseSpace n d → ℝ}
    (hH : Differentiable ℝ H) (y : State n) (z : MatrixSpace n d) :
    Differentiable ℝ (fun x' ↦ H (mkPhase x' y z)) := by
  have heq : (fun x' ↦ H (mkPhase x' y z)) =
      H ∘ fun x' ↦ mkPhase 0 y z + phaseInlCLM' n d x' := by
    ext x'
    rw [Function.comp_apply, phaseInlCLM'_apply, ← mkPhase_add, zero_add, add_zero, add_zero]
  rw [heq]
  exact hH.comp ((differentiable_const _).add (phaseInlCLM' n d).differentiable)

private lemma differentiable_H_y {n d : ℕ} {H : PhaseSpace n d → ℝ}
    (hH : Differentiable ℝ H) (x : State n) (z : MatrixSpace n d) :
    Differentiable ℝ (fun y' ↦ H (mkPhase x y' z)) := by
  have heq : (fun y' ↦ H (mkPhase x y' z)) =
      H ∘ fun y' ↦ mkPhase x 0 z + phaseMidCLM' n d y' := by
    ext y'
    rw [Function.comp_apply, phaseMidCLM'_apply, ← mkPhase_add, add_zero, zero_add, add_zero]
  rw [heq]
  exact hH.comp ((differentiable_const _).add (phaseMidCLM' n d).differentiable)

private lemma differentiable_H_z {n d : ℕ} {H : PhaseSpace n d → ℝ}
    (hH : Differentiable ℝ H) (x y : State n) :
    Differentiable ℝ (fun z' ↦ H (mkPhase x y z')) := by
  have heq : (fun z' ↦ H (mkPhase x y z')) =
      H ∘ fun z' ↦ mkPhase x y 0 + phaseInrCLM' n d z' := by
    ext z'
    rw [Function.comp_apply, phaseInrCLM'_apply, ← mkPhase_add, add_zero, add_zero, zero_add]
  rw [heq]
  exact hH.comp ((differentiable_const _).add (phaseInrCLM' n d).differentiable)

private lemma fst_le_ae_timeMeasure_prod' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually <| by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.2

private lemma gradient_comp_add_clm' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : F → ℝ} {c : F} {L : E →L[ℝ] F} (proj : F → E) {y : E}
    (hg : DifferentiableAt ℝ g (c + L y)) (h_adj : ∀ u h, ⟪u, L h⟫_ℝ = ⟪proj u, h⟫_ℝ) :
    gradient (fun y' ↦ g (c + L y')) y = proj (gradient g (c + L y)) := by
  have hfd := hg.hasGradientAt.hasFDerivAt.comp y (L.hasFDerivAt.const_add c)
  have hgr : HasGradientAt (fun y' ↦ g (c + L y')) (proj (gradient g (c + L y))) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, h_adj]
  exact hgr.gradient

private lemma norm_mkDual_le' {n d : ℕ} (y : State n) (z : MatrixSpace n d) :
    ‖mkDual y z‖ ≤ ‖y‖ + ‖z‖ := by
  have hsq : ‖mkDual y z‖ ^ 2 ≤ (‖y‖ + ‖z‖) ^ 2 := by
    rw [norm_sq_mkDual]; nlinarith [norm_nonneg y, norm_nonneg z]
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ ‖y‖ + ‖z‖)] using Real.sqrt_le_sqrt hsq

private lemma norm_mkPhase_le' {n d : ℕ} (x y : State n) (z : MatrixSpace n d) :
    ‖mkPhase x y z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  have hsq : ‖mkPhase x y z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by
    rw [norm_sq_mkPhase]; nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg z]
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ ‖x‖ + ‖y‖ + ‖z‖)] using Real.sqrt_le_sqrt hsq

private lemma norm_phase_le' {n d : ℕ} (w : PhaseSpace n d) :
    ‖phaseX w‖ ≤ ‖w‖ ∧ ‖phaseY w‖ ≤ ‖w‖ ∧ ‖phaseZ w‖ ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = ‖phaseX w‖ ^ 2 + ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by
    conv_lhs => rw [← mkPhase_eta w, norm_sq_mkPhase]
  refine ⟨?_, ?_, ?_⟩ <;> exact (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖phaseX w‖, sq_nonneg ‖phaseY w‖, sq_nonneg ‖phaseZ w‖])
    (norm_nonneg w)).2

private lemma continuous_phaseX {n d : ℕ} : Continuous (phaseX (n := n) (d := d)) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hw' ↦ by
    rw [dist_eq_norm] at hw' ⊢; rw [← phaseX_sub]; exact (norm_phase_le' _).1.trans_lt hw'⟩

private lemma continuous_phaseY {n d : ℕ} : Continuous (phaseY (n := n) (d := d)) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hw' ↦ by
    rw [dist_eq_norm] at hw' ⊢; rw [← phaseY_sub]; exact (norm_phase_le' _).2.1.trans_lt hw'⟩

private lemma continuous_phaseZ {n d : ℕ} : Continuous (phaseZ (n := n) (d := d)) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hw' ↦ by
    rw [dist_eq_norm] at hw' ⊢; rw [← phaseZ_sub]; exact (norm_phase_le' _).2.2.trans_lt hw'⟩

private lemma continuous_matrixCol {n d : ℕ} (j : Fin d) :
    Continuous (fun z : MatrixSpace n d ↦ matrixCol z j) :=
  Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε, hε, fun z' hz' ↦ by
    rw [dist_eq_norm] at hz' ⊢; rw [← matrixCol_sub]
    have hsq : ‖matrixCol (z' - z) j‖ ^ 2 ≤ ‖z' - z‖ ^ 2 := by
      rw [← sum_norm_sq_matrixCol (z' - z)]
      exact Finset.single_le_sum (f := fun k ↦ ‖matrixCol (z' - z) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
    exact hrt.trans_lt hz'⟩

private lemma dual_grad_legendreCost_mkDual {n d : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hH_cd : ContDiff ℝ 2 (H t)) (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    (x u : State n) (v : MatrixSpace n d) :
    gradient (fun uv : DualSpace n d ↦ legendreCost H t x (dualY uv) (dualZ uv))
        (mkDual u v) =
      mkDual (gradient (fun u' ↦ legendreCost H t x u' v) u)
        (gradient (fun v' ↦ legendreCost H t x u v') v) := by
  let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
  have hHt_cd : ContDiff ℝ 2 Ht := hH_cd.comp ((WithLp.linearEquiv 2 ℝ
    (State n × DualSpace n d)).symm.toLinearMap.toContinuousLinearMap).contDiff
  have hfib := isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht hH_cd
  have hdual_cd : ContDiff ℝ 2 (fun uv : DualSpace n d ↦
      legendreCost H t x (dualY uv) (dualZ uv)) := by
    rw [show (fun uv : DualSpace n d ↦ legendreCost H t x (dualY uv) (dualZ uv)) =
        fun uv ↦ Convex.parametricFenchel Ht (x, uv) from
      funext fun uv ↦ by rw [legendreCost_apply, mkDual_eta]]
    exact (Convex.contDiff_parametricFenchel hHt_cd hfib).comp (contDiff_const.prodMk contDiff_id)
  let g : DualSpace n d → ℝ := fun uv ↦ legendreCost H t x (dualY uv) (dualZ uv)
  have hg_diff : Differentiable ℝ g := hdual_cd.differentiable (by norm_num)
  have hu : gradient (fun u' ↦ legendreCost H t x u' v) u = dualY (gradient g (mkDual u v)) := by
    have heq : (fun u' : State n ↦ legendreCost H t x u' v) =
        fun u' ↦ g (mkDual 0 v + dualInlCLM n d u') := funext fun u' ↦ by
      simp [g, ← mkDual_add]
    have hadj : ∀ (p : DualSpace n d) (h : State n),
        ⟪p, dualInlCLM n d h⟫_ℝ = ⟪dualY p, h⟫_ℝ := fun p h ↦ by
      rw [← mkDual_eta p, dualInlCLM_apply, inner_mkDual, inner_zero_right, add_zero, dualY_mkDual]
    rw [heq, gradient_comp_add_clm' dualY (hg_diff _) hadj, dualInlCLM_apply, ← mkDual_add,
      zero_add, add_zero]
  have hv : gradient (fun v' ↦ legendreCost H t x u v') v = dualZ (gradient g (mkDual u v)) := by
    have heq : (fun v' : MatrixSpace n d ↦ legendreCost H t x u v') =
        fun v' ↦ g (mkDual u 0 + dualInrCLM n d v') := funext fun v' ↦ by
      simp [g, ← mkDual_add]
    have hadj : ∀ (p : DualSpace n d) (h : MatrixSpace n d),
        ⟪p, dualInrCLM n d h⟫_ℝ = ⟪dualZ p, h⟫_ℝ := fun p h ↦ by
      rw [← mkDual_eta p, dualInrCLM_apply, inner_mkDual, inner_zero_right, zero_add, dualZ_mkDual]
    rw [heq, gradient_comp_add_clm' dualZ (hg_diff _) hadj, dualInrCLM_apply, ← mkDual_add,
      add_zero, zero_add]
  rw [hu, hv, mkDual_eta]

private lemma phase_grad_legendreCost_mkPhase {n d : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hH_cd : ContDiff ℝ 2 (H t)) (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    (x u : State n) (v : MatrixSpace n d) :
    let g : PhaseSpace n d → ℝ := fun w ↦ legendreCost H t (phaseX w) (phaseY w) (phaseZ w)
    gradient g (mkPhase x u v) = mkPhase
      (gradient (fun x' ↦ legendreCost H t x' u v) x)
      (gradient (fun u' ↦ legendreCost H t x u' v) u)
      (gradient (fun v' ↦ legendreCost H t x u v') v) := by
  intro g
  have hg_diff : Differentiable ℝ g :=
    (contDiff_legendreCost hmono ht hH_cd).differentiable (by norm_num)
  have hx : gradient (fun x' ↦ legendreCost H t x' u v) x =
      phaseX (gradient g (mkPhase x u v)) := by
    have heq : (fun x' : State n ↦ legendreCost H t x' u v) =
        fun x' ↦ g (mkPhase 0 u v + phaseInlCLM' n d x') := funext fun x' ↦ by
      rw [phaseInlCLM'_apply, ← mkPhase_add, zero_add, add_zero, add_zero]
      simp [g]
    have hadj : ∀ (w : PhaseSpace n d) (h : State n),
        ⟪w, phaseInlCLM' n d h⟫_ℝ = ⟪phaseX w, h⟫_ℝ := fun w h ↦ by
      rw [← mkPhase_eta w, phaseInlCLM'_apply, inner_mkPhase, phaseX_mkPhase]; simp
    rw [heq, gradient_comp_add_clm' phaseX (hg_diff _) hadj, phaseInlCLM'_apply, ← mkPhase_add,
      zero_add, add_zero, add_zero]
  have hu : gradient (fun u' ↦ legendreCost H t x u' v) u =
      phaseY (gradient g (mkPhase x u v)) := by
    have heq : (fun u' : State n ↦ legendreCost H t x u' v) =
        fun u' ↦ g (mkPhase x 0 v + phaseMidCLM' n d u') := funext fun u' ↦ by
      rw [phaseMidCLM'_apply, ← mkPhase_add, add_zero, zero_add, add_zero]
      simp [g]
    have hadj : ∀ (w : PhaseSpace n d) (h : State n),
        ⟪w, phaseMidCLM' n d h⟫_ℝ = ⟪phaseY w, h⟫_ℝ := fun w h ↦ by
      rw [← mkPhase_eta w, phaseMidCLM'_apply, inner_mkPhase, phaseY_mkPhase]; simp
    rw [heq, gradient_comp_add_clm' phaseY (hg_diff _) hadj, phaseMidCLM'_apply, ← mkPhase_add,
      add_zero, zero_add, add_zero]
  have hv : gradient (fun v' ↦ legendreCost H t x u v') v =
      phaseZ (gradient g (mkPhase x u v)) := by
    have heq : (fun v' : MatrixSpace n d ↦ legendreCost H t x u v') =
        fun v' ↦ g (mkPhase x u 0 + phaseInrCLM' n d v') := funext fun v' ↦ by
      rw [phaseInrCLM'_apply, ← mkPhase_add, add_zero, add_zero, zero_add]
      simp [g]
    have hadj : ∀ (w : PhaseSpace n d) (h : MatrixSpace n d),
        ⟪w, phaseInrCLM' n d h⟫_ℝ = ⟪phaseZ w, h⟫_ℝ := fun w h ↦ by
      rw [← mkPhase_eta w, phaseInrCLM'_apply, inner_mkPhase, phaseZ_mkPhase]; simp
    rw [heq, gradient_comp_add_clm' phaseZ (hg_diff _) hadj, phaseInrCLM'_apply, ← mkPhase_add,
      add_zero, add_zero, zero_add]
  rw [hx, hu, hv, mkPhase_eta]

private lemma measurable_ite_gradient_ofLp' {ι : Type*} [Fintype ι]
    {T : ℝ≥0} {g : ℝ≥0 → EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι}
    (hg_meas : ∀ z, Measurable (fun t ↦ g t z))
    (hg_diff : ∀ t ≤ T, DifferentiableAt ℝ (g t) y) (i : ι) :
    Measurable (fun t : ℝ≥0 ↦ if t ≤ T then (gradient (g t) y).ofLp i else 0) := by
  classical
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
  refine measurable_of_tendsto_metrizable
    (f := fun k : ℕ ↦ fun t : ℝ≥0 ↦
      if t ≤ T then ((k : ℝ) + 1) * (g t (y + (1 / ((k : ℝ) + 1)) • e) - g t y) else 0)
    (fun k ↦ .ite measurableSet_Iic (measurable_const.mul ((hg_meas _).sub (hg_meas _)))
      measurable_const) (tendsto_pi_nhds.mpr fun t ↦ ?_)
  by_cases ht : t ≤ T
  · simp only [ht, ↓reduceIte]
    have h1 : fderiv ℝ (g t) y e = (gradient (g t) y).ofLp i := by
      rw [← inner_gradient_left]
      simpa [e] using EuclideanSpace.inner_single_right i (1 : ℝ) (gradient (g t) y)
    have hcomp : HasDerivAt (fun s : ℝ ↦ g t (y + s • e)) ((gradient (g t) y).ofLp i) 0 := by
      rw [← h1]
      have hfd : HasFDerivAt (g t) (fderiv ℝ (g t) y) (y + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using (hg_diff t ht).hasFDerivAt
      simpa only [Function.comp_def, one_smul] using
        hfd.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add y)
    refine (hcomp.tendsto_slope_zero_right.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun k ↦ one_div_pos.mpr (by positivity)⟩)).congr fun k ↦ ?_
    simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, zero_smul, add_zero]
  · simp only [ht, ↓reduceIte, tendsto_const_nhds_iff]

private lemma inner_gradient_le_sub_of_monotone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : E → ℝ} (hg_cd : ContDiff ℝ 1 g)
    (hmono : ∀ p q : E, 0 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ) (p q : E) :
    ⟪gradient g p, q - p⟫_ℝ ≤ g q - g p := by
  let φ : ℝ → ℝ := fun s ↦ g (p + s • (q - p)) - s * ⟪gradient g p, q - p⟫_ℝ
  have hderiv (s : ℝ) :
      HasDerivAt φ ⟪gradient g (p + s • (q - p)) - gradient g p, q - p⟫_ℝ s := by
    have hline : HasDerivAt (fun r : ℝ ↦ p + r • (q - p)) (q - p) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (q - p)).const_add p
    have hg_line : HasDerivAt (fun r : ℝ ↦ g (p + r • (q - p)))
        ⟪gradient g (p + s • (q - p)), q - p⟫_ℝ s :=
      (((hg_cd.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s hline).congr_deriv
        inner_gradient_left.symm
    have hlin : HasDerivAt (fun r : ℝ ↦ r * ⟪gradient g p, q - p⟫_ℝ) ⟪gradient g p, q - p⟫_ℝ s :=
      by simpa only [one_mul] using (hasDerivAt_id' s).mul_const _
    exact (hg_line.sub hlin).congr_deriv (by rw [inner_sub_left])
  have hmono_φ : MonotoneOn φ (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hderiv s).deriv]
        have hs_pos : 0 < s := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hs).1
        have hm := hmono (p + s • (q - p)) p
        rw [show (p + s • (q - p)) - p = s • (q - p) by abel, inner_smul_right] at hm
        exact nonneg_of_mul_nonneg_right hm hs_pos
  have h01 := hmono_φ (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [φ, zero_smul, add_zero, zero_mul, sub_zero, one_smul, add_sub_cancel] at h01
  linarith

private lemma brownianIntegrable_ite_hamOpA_coord
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ M₀ : ℝ}
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁) (hM₀ : 0 ≤ M₀)
    (hA0_bd : ∀ t ≤ T, ‖hamOpA H t 0‖ ≤ M₀)
    {κ : Type*} [Fintype κ] (G : ℝ≥0 → PhaseSpace n d → EuclideanSpace ℝ κ)
    (hG_meas : ∀ w (i : κ), Measurable (fun t ↦ if t ≤ T then (G t w).ofLp i else 0))
    (hG_cont : ∀ t ≤ T, Continuous (G t))
    (hG_bd : ∀ t ≤ T, ∀ w, ‖G t w‖ ≤ ‖hamOpA H t w‖)
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hY_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (Y t ω).ofLp i))
    (hZ_bi : ∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j)))
    (i : κ) :
    BrownianIntegrable ℱ P (fun t ω ↦
      if t ≤ T then (G t (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp i else 0) := by
  obtain ⟨hX_pred, hX_lp⟩ := forall_brownianIntegrable_ofLp_iff.mp hX_bi
  obtain ⟨hY_pred, hY_lp⟩ := forall_brownianIntegrable_ofLp_iff.mp hY_bi
  obtain ⟨hZ_pred, hZ_lp⟩ :=
    forall_brownianIntegrable_ofLp_iff.mp (fun q : Fin n × Fin d ↦ hZ_bi q.1 q.2)
  have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
  have hcont_mk : Continuous (fun p : State n × State n × MatrixSpace n d ↦
      mkPhase p.1 p.2.1 p.2.2) := by
    simp_rw [mkPhase_def, mkDual_def]
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_fst.prodMk ((WithLp.prod_continuous_toLp 2 _ _).comp continuous_snd))
  have hw_meas : @Measurable (ℝ≥0 × Ω) (PhaseSpace n d) ℱ.predictable _
      (Function.uncurry fun t ω ↦ mkPhase (X t ω) (Y t ω) (Z t ω)) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hcont_mk.measurable.comp
      (hX_pred.measurable.prodMk (hY_pred.measurable.prodMk hZ_pred.measurable))
  let F : ℝ≥0 → Ω → PhaseSpace n d → EuclideanSpace ℝ κ :=
    fun t _ w ↦ if t ≤ T then G t w else 0
  have hpred : IsStronglyPredictable ℱ
      (fun t ω ↦ (F t ω (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp i) :=
    isStronglyPredictable_caratheodory_comp (F := F)
      (fun w j ↦ by
        have heq : (fun t ω ↦ (F t ω w).ofLp j) =
            fun t (_ : Ω) ↦ if t ≤ T then (G t w).ofLp j else 0 := by
          ext t ω; dsimp only [F]; by_cases ht : t ≤ T <;> simp [ht]
        rw [heq]
        exact ((hG_meas w j).comp ℱ.measurable_fst_predictable).stronglyMeasurable)
      (fun t _ ↦ by
        dsimp only [F]; by_cases ht : t ≤ T
        · simp only [ht, ↓reduceIte]; exact hG_cont t ht
        · simp only [ht, ↓reduceIte]; exact continuous_const)
      hw_meas i
  have hpred' : IsStronglyPredictable ℱ
      (fun t ω ↦ if t ≤ T then (G t (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp i else 0) := by
    have heq : (fun t ω ↦ if t ≤ T then (G t (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp i else 0) =
        fun t ω ↦ (F t ω (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp i := by
      ext t ω; dsimp only [F]; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]; exact hpred
  refine ⟨hpred', fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  let K : ℝ := max β₁ M₀
  have hK : 0 ≤ K := le_trans hM₀ (le_max_right _ _)
  have hdom : MemLp (fun p : ℝ≥0 × Ω ↦
      K * (‖X p.1 p.2‖ + ‖Y p.1 p.2‖ + ‖Z p.1 p.2‖ + 1)) 2 ((timeMeasure S).prod P) :=
    ((((hX_lp S).norm.add (hY_lp S).norm).add (hZ_lp S).norm).add (memLp_const 1)).const_mul K
  refine hdom.mono (hpred'.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (.of_forall fun ⟨t, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  by_cases ht : t ≤ T
  · simp only [ht, ↓reduceIte]
    let w := mkPhase (X t ω) (Y t ω) (Z t ω)
    have hA_bd : ‖hamOpA H t w‖ ≤ β₁ * ‖w‖ + M₀ := by
      have h1 := norm_le_norm_sub_add (hamOpA H t w) (hamOpA H t 0)
      have h2 := hlip'.2.1 t ht w 0
      rw [sub_zero] at h2
      linarith [hA0_bd t ht]
    have hw_bd : ‖w‖ ≤ ‖X t ω‖ + ‖Y t ω‖ + ‖Z t ω‖ := norm_mkPhase_le' _ _ _
    have hK_bd : β₁ * ‖w‖ + M₀ ≤ K * (‖X t ω‖ + ‖Y t ω‖ + ‖Z t ω‖ + 1) := by
      have h1 : β₁ * ‖w‖ ≤ K * (‖X t ω‖ + ‖Y t ω‖ + ‖Z t ω‖) :=
        mul_le_mul (le_max_left _ _) hw_bd (norm_nonneg w) hK
      have h2 : M₀ ≤ K * 1 := by rw [mul_one]; exact le_max_right β₁ M₀
      linarith
    exact ((PiLp.norm_apply_le _ i).trans ((hG_bd t ht w).trans (hA_bd.trans hK_bd))).trans
      (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  · simp only [ht, ↓reduceIte, norm_zero, Real.norm_eq_abs]
    have := norm_nonneg (X t ω); have := norm_nonneg (Y t ω); have := norm_nonneg (Z t ω)
    exact (mul_nonneg hK (by positivity)).trans (le_abs_self _)

private lemma brownianIntegrable_hamGradX_comp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ M₀ : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁) (hM₀ : 0 ≤ M₀)
    (hA0_bd : ∀ t ≤ T, ‖hamOpA H t 0‖ ≤ M₀)
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hY_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (Y t ω).ofLp i))
    (hZ_bi : ∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j)))
    (i : Fin n) :
    BrownianIntegrable ℱ P (fun t ω ↦
      (if t ≤ T then -hamGradX H t (X t ω) (Y t ω) (Z t ω) else 0).ofLp i) := by
  let G : ℝ≥0 → PhaseSpace n d → State n :=
    fun t w ↦ -hamGradX H t (phaseX w) (phaseY w) (phaseZ w)
  have hmeas : ∀ w (k : Fin n), Measurable (fun t ↦ if t ≤ T then (G t w).ofLp k else 0) :=
    fun w k ↦ by
      have heq : (fun t ↦ if t ≤ T then (G t w).ofLp k else 0) = fun t ↦
          -(if t ≤ T then (gradient (fun x' ↦ H t (mkPhase x' (phaseY w) (phaseZ w)))
            (phaseX w)).ofLp k else 0) := by
        ext t; by_cases ht : t ≤ T <;> simp [ht, G, hamGradX_apply]
      rw [heq]
      exact (measurable_ite_gradient_ofLp' (y := phaseX w) (fun x' ↦ hH_meas _)
        (fun t ht ↦ differentiable_H_x ((hH_cd t ht).differentiable (by norm_num)) _ _ _) k).neg
  have hcont : ∀ t ≤ T, Continuous (G t) := fun t ht ↦ by
    have heq : G t = fun w ↦ phaseX (hamOpA H t w) := funext fun w ↦ by
      rw [hamOpA_apply, phaseX_mkPhase]
    have hA_cont : Continuous (hamOpA H t) := Metric.continuous_iff.mpr fun w ε hε ↦ by
      have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
      refine ⟨ε / β₁, div_pos hε hlip'.1, fun w' hw' ↦ ?_⟩
      exact (hlip'.2.1 t ht w' w).trans_lt
        (by rw [dist_eq_norm, lt_div_iff₀' hlip'.1] at hw'; exact hw')
    rw [heq]; exact continuous_phaseX.comp hA_cont
  have hbd : ∀ t ≤ T, ∀ w, ‖G t w‖ ≤ ‖hamOpA H t w‖ := fun t _ w ↦ by
    simpa [G, hamOpA_apply] using (norm_phase_le' (hamOpA H t w)).1
  have hret : (fun t ω ↦ (if t ≤ T then -hamGradX H t (X t ω) (Y t ω) (Z t ω) else 0).ofLp i) =
      fun t ω ↦ if t ≤ T then (G t (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp i else 0 := by
    ext t ω; by_cases ht : t ≤ T <;> simp [ht, G]
  rw [hret]
  exact brownianIntegrable_ite_hamOpA_coord hlip hM₀ hA0_bd G hmeas hcont hbd hX_bi hY_bi hZ_bi i

end Helpers

/-! ### 2. Horizon-`T` Control Truncation and Origin Bound for `A(t, 0)` -/

section TruncationAndBounds

/-- Stopping an admissible control `(u, v)` at horizon `T` produces an admissible control whose
trajectory `controlledState` is indistinguishable from `t ↦ x (min t T)`. -/
theorem controlledState_trunc_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) (a : State n)
    {u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hadm : IsAdmissibleControl ℱ P u v) :
    let uT : ℝ≥0 → Ω → State n := fun t ω ↦ if t ≤ T then u t ω else 0
    let vT : ℝ≥0 → Ω → MatrixSpace n d := fun t ω ↦ if t ≤ T then v t ω else 0
    IsAdmissibleControl ℱ P uT vT ∧
      (controlledState hB a uT vT ≡ᵐ[P] fun t ω ↦ controlledState hB a u v (min t T) ω) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, controlledState hB a uT vT t ω = controlledState hB a u v t ω) := by
  have := hB.isProbabilityMeasure
  intro uT vT
  rw [isAdmissibleControl_iff] at hadm
  have hadmT : IsAdmissibleControl ℱ P uT vT := by
    rw [isAdmissibleControl_iff]; refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · have heq : (fun t ω ↦ (uT t ω).ofLp i) = fun t ω ↦ if t ≤ T then (u t ω).ofLp i else 0 := by
        ext t ω; by_cases ht : t ≤ T <;> simp [uT, ht]
      rw [heq]; exact (hadm.1 i).ite_le_const T
    · have heq : (fun t ω ↦ (vT t ω).ofLp (i, j)) =
          fun t ω ↦ if t ≤ T then (v t ω).ofLp (i, j) else 0 := by
        ext t ω; by_cases ht : t ≤ T <;> simp [vT, ht]
      rw [heq]; exact (hadm.2 i j).ite_le_const T
  have hx_ito := isVectorMultiItoProcess_controlledState hB hc a (isAdmissibleControl_iff.mpr hadm)
  have hxT_ito := isVectorMultiItoProcess_controlledState hB hc a hadmT
  have hcont_stop : ∀ᵐ ω ∂P, Continuous (fun t ↦ controlledState hB a u v (min t T) ω) :=
    hx_ito.ae_continuous.mono fun ω hω ↦ hω.comp (continuous_id.min continuous_const)
  have hind : controlledState hB a uT vT ≡ᵐ[P]
      fun t ω ↦ controlledState hB a u v (min t T) ω := by
    rw [indist_iff_forall_ae_eq hxT_ito.ae_continuous hcont_stop]; intro t
    have hito (i : Fin n) (j : Fin d) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ (vT s ω').ofLp (i, j)) t =ᵐ[P]
          fun ω ↦ (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ (v s ω').ofLp (i, j)) (min t T) ω := by
      have heq : (fun s ω' ↦ (vT s ω').ofLp (i, j)) =
          fun s ω' ↦ if s ≤ T then (v s ω').ofLp (i, j) else 0 := by
        ext s ω'; by_cases hs : s ≤ T <;> simp [vT, hs]
      rw [heq]
      exact ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_indicator_Iic_indist (hc j)
        (hadm.2 i j) T).ae_eq_eval t
    filter_upwards [ae_all_iff.mpr fun q : Fin n × Fin d ↦ hito q.1 q.2] with ω hω
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    simp only [controlledState_ofLp]
    have hdrift : ∫ s in Set.Ioc 0 t, (uT s ω).ofLp i ∂nnvolume =
        ∫ s in Set.Ioc 0 (min t T), (u s ω).ofLp i ∂nnvolume := by
      rw [show (fun s ↦ (uT s ω).ofLp i) =
          (Set.Iic T).indicator (fun s ↦ (u s ω).ofLp i) from by
        ext s; by_cases hs : s ≤ T <;> simp [uT, hs],
        setIntegral_indicator measurableSet_Iic,
        show Set.Ioc 0 t ∩ Set.Iic T = Set.Ioc 0 (min t T) from by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]; tauto]
    rw [hdrift, show (∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ (vT s ω').ofLp (i, j)) t ω) =
        ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ (v s ω').ofLp (i, j)) (min t T) ω from
      Finset.sum_congr rfl fun j _ ↦ hω (i, j)]
  exact ⟨hadmT, hind, hind.mono fun ω hω t ht ↦ by simpa only [min_eq_left ht] using hω t⟩

/-- Uniform origin bound on `‖hamOpA H t 0‖` for `t ≤ T`, derived from `SatisfiesAssu1Lipschitz`,
`SatisfiesAssu1PosMonotone`, and `SatisfiesAssu2 T (legendreCost H) C` via the dual envelope at
$(u, v) = (0, 0)$. -/
theorem norm_hamOpA_zero_le {n d : ℕ} {T : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t))
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    {t : ℝ≥0} (ht : t ≤ T) :
    ‖hamOpA H t 0‖ ≤ C * (1 + 2 * β₁) := by
  have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
  have hf' := satisfiesAssu2_iff.mp hf_assu
  let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
  have hHt_cd : ContDiff ℝ 2 Ht := (hH_cd t ht).comp ((WithLp.linearEquiv 2 ℝ
    (State n × DualSpace n d)).symm.toLinearMap.toContinuousLinearMap).contDiff
  have hfib := isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht (hH_cd t ht)
  let p₀ : DualSpace n d := Convex.parametricLegendreInv Ht (0, 0)
  have hp₀_eq : p₀ = mkDual (gradient (fun u' ↦ legendreCost H t 0 u' 0) 0)
      (gradient (fun v' ↦ legendreCost H t 0 0 v') 0) := by
    dsimp only [p₀]
    rw [← Convex.gradient_snd_parametricFenchel (H := Ht) (hfib 0).1 (hfib 0).2 0,
      show (fun w : DualSpace n d ↦ Convex.parametricFenchel Ht (0, w)) =
        fun uv ↦ legendreCost H t 0 (dualY uv) (dualZ uv) from
        funext fun uv ↦ by rw [legendreCost_apply, mkDual_eta],
      ← mkDual_zero, dual_grad_legendreCost_mkDual ht (hH_cd t ht) hmono 0 0 0]
  have hp₀_bd : ‖p₀‖ ≤ 2 * C := by
    rw [hp₀_eq]
    have h1 := hf'.2.2.2.1 t ht 0 0 0
    have h2 := hf'.2.2.2.2.1 t ht 0 0 0
    simp only [norm_zero, zero_add] at h1 h2
    exact (norm_mkDual_le' _ _).trans (by linarith)
  have hgrad_yz : gradient (fun yz : DualSpace n d ↦ Ht (0, yz)) p₀ = 0 := by
    simpa [p₀] using Dynamics.gradient_legendreInv (hfib 0).1 (hfib 0).2 0
  have hY0 : hamGradY H t 0 (dualY p₀) (dualZ p₀) = 0 := by
    have hsp := hamGradYZ_mkDual (H := H) (t := t) (x := 0) (y := dualY p₀) (z := dualZ p₀)
      ((hfib 0).1.contDiff.differentiable (by norm_num) _)
    rw [hamGradYZ_apply, mkDual_eta] at hsp
    have h0 := hgrad_yz.symm.trans hsp
    rw [← mkDual_zero, dual_eq_iff, dualY_mkDual, dualZ_mkDual, dualY_mkDual, dualZ_mkDual] at h0
    exact h0.1.symm
  have hZ0 : hamGradZ H t 0 (dualY p₀) (dualZ p₀) = 0 := by
    have hsp := hamGradYZ_mkDual (H := H) (t := t) (x := 0) (y := dualY p₀) (z := dualZ p₀)
      ((hfib 0).1.contDiff.differentiable (by norm_num) _)
    rw [hamGradYZ_apply, mkDual_eta] at hsp
    have h0 := hgrad_yz.symm.trans hsp
    rw [← mkDual_zero, dual_eq_iff, dualY_mkDual, dualZ_mkDual, dualY_mkDual, dualZ_mkDual] at h0
    exact h0.2.symm
  have hX_eq : -hamGradX H t 0 (dualY p₀) (dualZ p₀) =
      gradient (fun x' ↦ legendreCost H t x' 0 0) 0 := by
    have hfst := Convex.gradient_fst_parametricFenchel hHt_cd hfib 0 0
    rw [show (fun q : State n ↦ Convex.parametricFenchel Ht (q, 0)) =
        fun q ↦ legendreCost H t q 0 0 from funext fun q ↦ by
      rw [legendreCost_apply, mkDual_zero],
      show (fun q : State n ↦ Ht (q, p₀)) =
        fun q ↦ H t (mkPhase q (dualY p₀) (dualZ p₀)) from funext fun q ↦ by
      rw [mkPhase_def]; dsimp only [Ht]; rw [mkDual_eta]] at hfst
    rw [← hamGradX_apply] at hfst; exact hfst.symm
  let w₀ : PhaseSpace n d := mkPhase 0 (dualY p₀) (dualZ p₀)
  have hAw₀_bd : ‖hamOpA H t w₀‖ ≤ C := by
    rw [hamOpA_apply, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, hX_eq, hY0, hZ0]
    have hnorm : ‖mkPhase (gradient (fun x' ↦ legendreCost H t x' 0 0) 0)
        (0 : State n) (0 : MatrixSpace n d)‖ =
        ‖gradient (fun x' ↦ legendreCost H t x' 0 0) 0‖ := by
      have hsq : ‖mkPhase (gradient (fun x' ↦ legendreCost H t x' 0 0) 0) (0 : State n)
          (0 : MatrixSpace n d)‖ ^ 2 =
          ‖gradient (fun x' ↦ legendreCost H t x' 0 0) 0‖ ^ 2 := by
        simp only [norm_sq_mkPhase, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm]
    simpa only [norm_zero, zero_add, mul_one] using hf'.2.2.1 t ht 0 0 0
  have hw₀_bd : ‖w₀‖ ≤ 2 * C := by
    have hsq : ‖w₀‖ ^ 2 = ‖p₀‖ ^ 2 := by
      dsimp only [w₀]; rw [norm_sq_mkPhase, norm_zero, zero_pow two_ne_zero, zero_add,
        ← norm_sq_mkDual, mkDual_eta]
    rwa [← Real.sqrt_sq (norm_nonneg w₀), hsq, Real.sqrt_sq (norm_nonneg p₀)]
  have hdiff_lip : ‖hamOpA H t 0 - hamOpA H t w₀‖ ≤ 2 * β₁ * C := by
    have h := hlip'.2.1 t ht 0 w₀
    rw [zero_sub, norm_neg] at h
    exact h.trans (by nlinarith [hlip'.1])
  have htri := norm_le_norm_sub_add (hamOpA H t 0) (hamOpA H t w₀)
  linarith

/-- Square-integrability of `t ↦ ‖hamOpA H t 0‖ ^ 2` on `Set.Ioc 0 T` under the hypotheses of
Theorem 2 (`hH_cd`, `hH_meas`, `hlip`, `hmono`, `hf_assu`). -/
theorem integrableOn_norm_sq_hamOpA_zero {n d : ℕ} {T : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t))
    (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    (hf_assu : SatisfiesAssu2 T (legendreCost H) C) :
    IntegrableOn (fun t ↦ ‖hamOpA H t 0‖ ^ 2) (Set.Ioc 0 T) nnvolume := by
  have hp0 : phaseX (0 : PhaseSpace n d) = 0 ∧ phaseY (0 : PhaseSpace n d) = 0 ∧
      phaseZ (0 : PhaseSpace n d) = 0 := by simp [← mkPhase_zero]
  have hX_meas (i : Fin n) :
      Measurable (fun t ↦ if t ≤ T then (hamGradX H t 0 0 0).ofLp i else 0) := by
    simp_rw [hamGradX_apply]
    exact measurable_ite_gradient_ofLp' (y := (0 : State n))
      (fun x' ↦ hH_meas (mkPhase x' 0 0))
      (fun t ht ↦ differentiable_H_x ((hH_cd t ht).differentiable (by norm_num)) 0 0 0) i
  have hY_meas (i : Fin n) :
      Measurable (fun t ↦ if t ≤ T then (hamGradY H t 0 0 0).ofLp i else 0) := by
    simp_rw [hamGradY_apply]
    exact measurable_ite_gradient_ofLp' (y := (0 : State n))
      (fun y' ↦ hH_meas (mkPhase 0 y' 0))
      (fun t ht ↦ differentiable_H_y ((hH_cd t ht).differentiable (by norm_num)) 0 0 0) i
  have hZ_meas (p : Fin n × Fin d) :
      Measurable (fun t ↦ if t ≤ T then (hamGradZ H t 0 0 0).ofLp p else 0) := by
    simp_rw [hamGradZ_apply]
    exact measurable_ite_gradient_ofLp' (y := (0 : MatrixSpace n d))
      (fun z' ↦ hH_meas (mkPhase 0 0 z'))
      (fun t ht ↦ differentiable_H_z ((hH_cd t ht).differentiable (by norm_num)) 0 0 0) p
  have hmeas_ite : Measurable (fun t : ℝ≥0 ↦ if t ≤ T then ‖hamOpA H t 0‖ ^ 2 else 0) := by
    have heq : (fun t : ℝ≥0 ↦ if t ≤ T then ‖hamOpA H t 0‖ ^ 2 else 0) = fun t ↦
        (∑ i : Fin n, (if t ≤ T then (hamGradX H t 0 0 0).ofLp i else 0) ^ 2) +
        (∑ i : Fin n, (if t ≤ T then (hamGradY H t 0 0 0).ofLp i else 0) ^ 2) +
        (∑ p : Fin n × Fin d, (if t ≤ T then (hamGradZ H t 0 0 0).ofLp p else 0) ^ 2) := by
      ext t; by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte, hamOpA_apply, hp0.1, hp0.2.1, hp0.2.2, norm_sq_mkPhase,
          norm_neg, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      · simp [ht]
    rw [heq]
    exact ((Finset.measurable_sum _ fun i _ ↦ (hX_meas i).pow_const 2).add
      (Finset.measurable_sum _ fun i _ ↦ (hY_meas i).pow_const 2)).add
      (Finset.measurable_sum _ fun p _ ↦ (hZ_meas p).pow_const 2)
  have haesm : AEStronglyMeasurable (fun t ↦ ‖hamOpA H t 0‖ ^ 2)
      (nnvolume.restrict (Set.Ioc 0 T)) := by
    refine hmeas_ite.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ite_eq_left ht.2
  have hfin : (nnvolume.restrict (Set.Ioc 0 T)) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top
  let _ : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) := ⟨hfin⟩
  refine ((integrable_const ((C * (1 + 2 * β₁)) ^ 2)).mono haesm ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_hamOpA_zero_le hH_cd hlip hmono hf_assu ht.2) 2

end TruncationAndBounds

/-! ### 3. Supporting-Hyperplane Inequalities and Inverse Legendre-Fenchel Identity -/

section ConvexityAndLegendre

/-- Supporting-hyperplane inequality for `Φ` from `ContDiff ℝ 1 Φ` and
`SatisfiesAssu1PosMonotone`. -/
theorem phi_inner_gradient_le_sub {n d : ℕ} {T : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hΦ_cd : ContDiff ℝ 1 Φ) (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    (x x' : State n) :
    ⟪phiGrad Φ x, x' - x⟫_ℝ ≤ Φ x' - Φ x := by
  have hm := satisfiesAssu1PosMonotone_iff.mp hmono
  rw [phiGrad_apply]
  exact inner_gradient_le_sub_of_monotone hΦ_cd (fun p q ↦ by
    have h1 := hm.2.2 p q; simp only [phiGrad_apply] at h1
    have hβ := hm.1.le; have hs := sq_nonneg ‖p - q‖
    linarith [mul_nonneg hβ hs]) x x'

/-- Joint `(x, u, v)` supporting-hyperplane inequality for `legendreCost H t` induced by
`SatisfiesAssu1PosMonotone` and `ContDiff ℝ 2 (H t)`. -/
theorem legendreCost_inner_gradient_le_sub {n d : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hH_cd : ContDiff ℝ 2 (H t)) (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    (x x' y : State n) (z : MatrixSpace n d) (u' : State n) (v' : MatrixSpace n d) :
    let u := hamGradY H t x y z
    let v := hamGradZ H t x y z
    ⟪-hamGradX H t x y z, x' - x⟫_ℝ + ⟪y, u' - u⟫_ℝ + ⟪z, v' - v⟫_ℝ ≤
      legendreCost H t x' u' v' - legendreCost H t x u v := by
  intro u v
  let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
  have hHt_cd : ContDiff ℝ 2 Ht := hH_cd.comp ((WithLp.linearEquiv 2 ℝ
    (State n × DualSpace n d)).symm.toLinearMap.toContinuousLinearMap).contDiff
  have hfib : ∀ q : State n, Dynamics.IsLocallyUniformlyConvex (fun p : DualSpace n d ↦ Ht (q, p)) ∧
      Dynamics.IsSuperlinear (fun p : DualSpace n d ↦ Ht (q, p)) :=
    isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht hH_cd
  let fPhase : PhaseSpace n d → ℝ := fun w ↦ legendreCost H t (phaseX w) (phaseY w) (phaseZ w)
  have hf_cd : ContDiff ℝ 2 fPhase := contDiff_legendreCost hmono ht hH_cd
  have hgrad_inv (w : PhaseSpace n d) :
      let xw := phaseX w; let uw := phaseY w; let vw := phaseZ w
      let p := Convex.parametricLegendreInv Ht (xw, mkDual uw vw)
      gradient fPhase w = mkPhase (-hamGradX H t xw (dualY p) (dualZ p)) (dualY p) (dualZ p) ∧
        hamGradY H t xw (dualY p) (dualZ p) = uw ∧
        hamGradZ H t xw (dualY p) (dualZ p) = vw := by
    intro xw uw vw p
    have hp_grad : gradient (fun yz : DualSpace n d ↦ Ht (xw, yz)) p = mkDual uw vw := by
      dsimp only [p]; rw [Convex.parametricLegendreInv_apply]
      exact Dynamics.gradient_legendreInv (hfib xw).1 (hfib xw).2 (mkDual uw vw)
    have hsplit : gradient (fun yz : DualSpace n d ↦ Ht (xw, yz)) p =
        mkDual (hamGradY H t xw (dualY p) (dualZ p)) (hamGradZ H t xw (dualY p) (dualZ p)) := by
      have h := hamGradYZ_mkDual (H := H) (t := t) (x := xw) (y := dualY p) (z := dualZ p)
        ((hfib xw).1.contDiff.differentiable (by norm_num) _)
      simpa only [hamGradYZ_apply, mkDual_eta] using h
    have huv := (dual_eq_iff _ _).mp (hsplit.symm.trans hp_grad)
    simp only [dualY_mkDual, dualZ_mkDual] at huv
    have hfst := Convex.gradient_fst_parametricFenchel hHt_cd hfib xw (mkDual uw vw)
    rw [show (fun q : State n ↦ Convex.parametricFenchel Ht (q, mkDual uw vw)) =
        fun q ↦ legendreCost H t q uw vw from funext fun q ↦ by rw [legendreCost_apply],
      show (fun q : State n ↦ Ht (q, p)) =
        fun q ↦ H t (mkPhase q (dualY p) (dualZ p)) from funext fun q ↦ by
      rw [mkPhase_def]; dsimp only [Ht]; rw [mkDual_eta]] at hfst
    have hsnd := Convex.gradient_snd_parametricFenchel (H := Ht)
      (hfib xw).1 (hfib xw).2 (mkDual uw vw)
    rw [show (fun q : DualSpace n d ↦ Convex.parametricFenchel Ht (xw, q)) =
        fun q ↦ legendreCost H t xw (dualY q) (dualZ q) from funext fun q ↦ by
      rw [legendreCost_apply, mkDual_eta],
      dual_grad_legendreCost_mkDual ht hH_cd hmono xw uw vw] at hsnd
    have hduv := (dual_eq_iff _ _).mp hsnd
    simp only [dualY_mkDual, dualZ_mkDual] at hduv
    refine ⟨?_, huv.1, huv.2⟩
    conv_lhs => rw [← mkPhase_eta w]
    rw [phase_grad_legendreCost_mkPhase ht hH_cd hmono xw uw vw, hfst, ← hamGradX_apply,
      hduv.1, hduv.2]
  have hf_mono : ∀ w₁ w₂ : PhaseSpace n d,
      0 ≤ ⟪gradient fPhase w₁ - gradient fPhase w₂, w₁ - w₂⟫_ℝ := by
    intro w₁ w₂
    obtain ⟨hg₁, hu₁, hv₁⟩ := hgrad_inv w₁
    obtain ⟨hg₂, hu₂, hv₂⟩ := hgrad_inv w₂
    let p₁ := Convex.parametricLegendreInv Ht (phaseX w₁, mkDual (phaseY w₁) (phaseZ w₁))
    let p₂ := Convex.parametricLegendreInv Ht (phaseX w₂, mkDual (phaseY w₂) (phaseZ w₂))
    let q₁ : PhaseSpace n d := mkPhase (phaseX w₁) (dualY p₁) (dualZ p₁)
    let q₂ : PhaseSpace n d := mkPhase (phaseX w₂) (dualY p₂) (dualZ p₂)
    have hA := (satisfiesAssu1PosMonotone_iff.mp hmono).2.1 t ht q₁ q₂
    have hA_nn : 0 ≤ ⟪hamOpA H t q₁ - hamOpA H t q₂, q₁ - q₂⟫_ℝ :=
      le_trans (mul_nonneg (satisfiesAssu1PosMonotone_iff.mp hmono).1.le (sq_nonneg _)) hA
    have hid : ⟪gradient fPhase w₁ - gradient fPhase w₂, w₁ - w₂⟫_ℝ =
        ⟪hamOpA H t q₁ - hamOpA H t q₂, q₁ - q₂⟫_ℝ := by
      rw [hg₁, hg₂, ← mkPhase_sub, ← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_sub,
        inner_mkPhase, hamOpA_apply, hamOpA_apply, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase,
        phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, ← mkPhase_sub,
        show q₁ - q₂ = mkPhase (phaseX w₁ - phaseX w₂) (dualY p₁ - dualY p₂)
          (dualZ p₁ - dualZ p₂) from by dsimp only [q₁, q₂]; rw [← mkPhase_sub],
        inner_mkPhase]
      dsimp only [q₁, q₂, p₁, p₂]
      simp only [phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase]
      rw [hu₁, hu₂, hv₁, hv₂,
        real_inner_comm (phaseY w₁ - phaseY w₂) _,
        real_inner_comm (phaseZ w₁ - phaseZ w₂) _]
    rw [hid]; exact hA_nn
  have hsupp := inner_gradient_le_sub_of_monotone (hf_cd.of_le (by norm_num)) hf_mono
    (mkPhase x u v) (mkPhase x' u' v')
  have hgrad_at : gradient fPhase (mkPhase x u v) =
      mkPhase (-hamGradX H t x y z) y z := by
    have hxy : gradient (fun yz' : DualSpace n d ↦ Ht (x, yz')) (mkDual y z) = mkDual u v := by
      have h := hamGradYZ_mkDual (H := H) (t := t) (x := x) (y := y) (z := z)
        ((hfib x).1.contDiff.differentiable (by norm_num) _)
      simpa only [hamGradYZ_apply, u, v] using h
    have hcouple := Convex.gradient_fst_eq_neg_parametricFenchel_of_gradient_snd hHt_cd hfib hxy
    rw [show (fun q : State n ↦ Convex.parametricFenchel Ht (q, mkDual u v)) =
        fun q ↦ legendreCost H t q u v from funext fun q ↦ by rw [legendreCost_apply],
      show (fun q : DualSpace n d ↦ Convex.parametricFenchel Ht (x, q)) =
        fun q ↦ legendreCost H t x (dualY q) (dualZ q) from funext fun q ↦ by
      rw [legendreCost_apply, mkDual_eta],
      dual_grad_legendreCost_mkDual ht hH_cd hmono x u v] at hcouple
    have hduv := (dual_eq_iff _ _).mp hcouple.2
    simp only [dualY_mkDual, dualZ_mkDual] at hduv
    have hfx : gradient (fun x'' ↦ legendreCost H t x'' u v) x = -hamGradX H t x y z := by
      have h1 : gradient (fun q ↦ Ht (q, mkDual y z)) x = hamGradX H t x y z := by
        rw [hamGradX_apply]; simp only [Ht, mkPhase_def]
      rw [hcouple.1] at h1; rw [← h1, neg_neg]
    rw [phase_grad_legendreCost_mkPhase ht hH_cd hmono x u v, hfx, hduv.1, hduv.2]
  rw [hgrad_at, ← mkPhase_sub, inner_mkPhase] at hsupp
  simpa only [fPhase, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase] using hsupp

/-- Inverse Legendre-Fenchel biconjugacy identity `\eqref{eq-H-uv}` (`L384-385`):
$H(t, x, y, z) = \sup_{u, v} \bigl(\langle y, u \rangle + \langle z, v \rangle
- f(t, x, u, v)\bigr)$, with unique global maximizer `(H_y(t, x, y, z), H_z(t, x, y, z))`. -/
theorem extendedHamiltonian_sup_eq_hamiltonian {n d : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hH_cd : ContDiff ℝ 2 (H t)) (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    (x y : State n) (z : MatrixSpace n d) :
    H t (mkPhase x y z) = Dynamics.fenchelDual
      (fun uv : DualSpace n d ↦ legendreCost H t x (dualY uv) (dualZ uv)) (mkDual y z) ∧
    (∀ u v, extendedHamiltonian H t x u v y z ≤ H t (mkPhase x y z)) ∧
    IsMaxOn (fun uv : DualSpace n d ↦ extendedHamiltonian H t x (dualY uv) (dualZ uv) y z)
      Set.univ (mkDual (hamGradY H t x y z) (hamGradZ H t x y z)) ∧
    (∀ u₀ v₀, IsMaxOn (fun uv : DualSpace n d ↦
        extendedHamiltonian H t x (dualY uv) (dualZ uv) y z) Set.univ (mkDual u₀ v₀) →
      u₀ = hamGradY H t x y z ∧ v₀ = hamGradZ H t x y z) := by
  let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
  have hfib := isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht hH_cd x
  have hinv : Dynamics.fenchelDual
      (fun uv : DualSpace n d ↦ legendreCost H t x (dualY uv) (dualZ uv)) (mkDual y z) =
      H t (mkPhase x y z) := by
    rw [show (fun uv : DualSpace n d ↦ legendreCost H t x (dualY uv) (dualZ uv)) =
        fun uv ↦ Convex.parametricFenchel Ht (x, uv) from
      funext fun uv ↦ by rw [legendreCost_apply, mkDual_eta],
      Convex.parametricFenchel_involutive hfib.1 hfib.2 (mkDual y z)]
    dsimp only [Ht]; rw [mkPhase_def]
  have hmax_iff (u₀ : State n) (v₀ : MatrixSpace n d) :
      IsMaxOn (fun uv : DualSpace n d ↦ extendedHamiltonian H t x (dualY uv) (dualZ uv) y z)
        Set.univ (mkDual u₀ v₀) ↔ u₀ = hamGradY H t x y z ∧ v₀ = hamGradZ H t x y z := by
    have heq : (fun uv : DualSpace n d ↦ extendedHamiltonian H t x (dualY uv) (dualZ uv) y z) =
        fun uv ↦ ⟪mkDual y z, uv⟫_ℝ - Convex.parametricFenchel Ht (x, uv) := funext fun uv ↦ by
      rw [extendedHamiltonian_apply, legendreCost_apply, mkDual_eta, ← mkDual_eta uv,
        inner_mkDual, dualY_mkDual, dualZ_mkDual]
    rw [heq, Convex.isMaxOn_parametricFenchel_dual hfib.1 hfib.2 (mkDual y z) (mkDual u₀ v₀)]
    have hsp := hamGradYZ_mkDual (H := H) (t := t) (x := x) (y := y) (z := z)
      (hfib.1.contDiff.differentiable (by norm_num) _)
    rw [hamGradYZ_apply] at hsp
    change mkDual u₀ v₀ = gradient (fun q : DualSpace n d ↦ Ht (x, q)) (mkDual y z) ↔ _
    rw [hsp, dual_eq_iff, dualY_mkDual, dualZ_mkDual, dualY_mkDual, dualZ_mkDual]
  have hle (u : State n) (v : MatrixSpace n d) :
      extendedHamiltonian H t x u v y z ≤ H t (mkPhase x y z) := by
    have hmax := (hmax_iff (hamGradY H t x y z) (hamGradZ H t x y z)).mpr ⟨rfl, rfl⟩
    have h1 : extendedHamiltonian H t x u v y z ≤
        extendedHamiltonian H t x (hamGradY H t x y z) (hamGradZ H t x y z) y z := by
      simpa only [Set.mem_ofPred_eq, dualY_mkDual, dualZ_mkDual] using
        hmax (Set.mem_univ (mkDual u v))
    have hopt_val : extendedHamiltonian H t x (hamGradY H t x y z) (hamGradZ H t x y z) y z =
        H t (mkPhase x y z) := by
      have hgrad_yz : gradient (fun q : DualSpace n d ↦ Ht (x, q)) (mkDual y z) =
          mkDual (hamGradY H t x y z) (hamGradZ H t x y z) := by
        have h := hamGradYZ_mkDual (H := H) (t := t) (x := x) (y := y) (z := z)
          (hfib.1.contDiff.differentiable (by norm_num) _)
        rwa [hamGradYZ_apply] at h
      have heq_f := (Convex.inner_sub_eq_fenchelDual_iff_gradient_eq hfib.1 hfib.2 (mkDual y z)
        (mkDual (hamGradY H t x y z) (hamGradZ H t x y z))).mpr hgrad_yz
      rw [← Convex.parametricFenchel_apply Ht
          (x, mkDual (hamGradY H t x y z) (hamGradZ H t x y z)),
        ← legendreCost_apply, inner_mkDual] at heq_f
      rw [extendedHamiltonian_apply, ← heq_f,
        show H t (WithLp.toLp 2 (x, mkDual y z)) = H t (mkPhase x y z) from by rw [mkPhase_def]]
      ring
    exact h1.trans_eq hopt_val
  exact ⟨hinv.symm, hle, (hmax_iff _ _).mpr ⟨rfl, rfl⟩, fun u₀ v₀ h ↦ (hmax_iff u₀ v₀).mp h⟩

end ConvexityAndLegendre

/-! ### 4. Theorem 2 and Proposition 3 -/

section MainForwardTheorems

/-- **Theorem 2 (`\label{thm-main}`, `L332-444`)**: Every optimal control `(uStar, vStar)` of the
Legendre-Fenchel control problem yields a unique adapted solution `(xTrunc, yStar, zStar)` of the
stochastic Hamiltonian system `\eqref{eq:Ham_sys}`, where `xTrunc` agrees with `xStar` on `[0, T]`
(in fact `xTrunc ≡ᵐ[P] fun t ω ↦ xStar (min t T) ω`), `(yStar, zStar)` solves the adjoint BSDE
`\eqref{eq-yzF-solution}` and satisfies the conditional expectation formula
`\eqref{eq-yzF-solution-1}`, and `(uStar, vStar)` coincides `((timeMeasure T).prod P)`-a.e. with
`(H_y, H_z)(t, xStar, yStar, zStar)`. -/
theorem thm2_optimalControl_solves_hamiltonianSystem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω)) (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hΦ_cd : ContDiff ℝ 1 Φ) (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂) (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n d}
    (hopt : IsOptimalControl hB T a H Φ uStar vStar) :
    let xStar := controlledState hB a uStar vStar
    let xTrunc := controlledState hB a (fun t ω ↦ if t ≤ T then uStar t ω else 0)
      (fun t ω ↦ if t ≤ T then vStar t ω else 0)
    ∃ (yStar : ℝ≥0 → Ω → State n) (zStar : ℝ≥0 → Ω → MatrixSpace n d),
      (xTrunc ≡ᵐ[P] fun t ω ↦ xStar (min t T) ω) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, xTrunc t ω = xStar t ω) ∧
      IsHamiltonianSolution hB T a H Φ xTrunc yStar zStar ∧
      (∀ t ω, T < t → zStar t ω = 0) ∧
      (∀ (X' Y' : ℝ≥0 → Ω → State n) (Z' : ℝ≥0 → Ω → MatrixSpace n d),
        IsHamiltonianSolution hB T a H Φ X' Y' Z' →
          X' ≡ᵐ[P] xTrunc ∧ Y' ≡ᵐ[P] yStar ∧
            Function.uncurry Z' =ᵐ[(timeMeasure T).prod P] Function.uncurry zStar ∧
            (∀ᵐ ω ∂P, ∀ t ≤ T, X' t ω = xStar t ω)) ∧
      (IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) yStar (yStar 0)
        (fun t ω ↦ if t ≤ T then gradient (fun x' ↦
          legendreCost H t x' (uStar t ω) (vStar t ω)) (xStar t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0) ∧
        (yStar T =ᵐ[P] fun ω ↦ -phiGrad Φ (xStar T ω))) ∧
      (∀ t ≤ T, yStar t =ᵐ[P] P[fun ω ↦ (∫ s in Set.Ioc t T, -gradient (fun x' ↦
        legendreCost H s x' (uStar s ω) (vStar s ω)) (xStar s ω) ∂nnvolume) -
          phiGrad Φ (xStar T ω) | ℱ t]) ∧
      (Function.uncurry uStar =ᵐ[(timeMeasure T).prod P] fun p ↦
        hamGradY H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2)) ∧
      (Function.uncurry vStar =ᵐ[(timeMeasure T).prod P] fun p ↦
        hamGradZ H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2)) ∧
      (Function.uncurry yStar =ᵐ[(timeMeasure T).prod P] fun p ↦ gradient (fun u' ↦
        legendreCost H p.1 (xStar p.1 p.2) u' (vStar p.1 p.2)) (uStar p.1 p.2)) ∧
      (Function.uncurry zStar =ᵐ[(timeMeasure T).prod P] fun p ↦ gradient (fun v' ↦
        legendreCost H p.1 (xStar p.1 p.2) (uStar p.1 p.2) v') (vStar p.1 p.2)) ∧
      (∀ᵐ p ∂((timeMeasure T).prod P),
        hamGradX H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) =
          -gradient (fun x' ↦ legendreCost H p.1 x' (uStar p.1 p.2) (vStar p.1 p.2))
            (xStar p.1 p.2) ∧
        H p.1 (mkPhase (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2)) =
          extendedHamiltonian H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
            (yStar p.1 p.2) (zStar p.1 p.2)) := by
  have := hB.isProbabilityMeasure
  intro xStar xTrunc
  have hadm := (isOptimalControl_iff.mp hopt).1
  obtain ⟨hadmT, htrunc_ind, htrunc_le⟩ := controlledState_trunc_indist hB hc T a hadm
  obtain ⟨yStar, zStar, hy_ito, hz_bi, hz_gt, hy_T, hy_ce, hy_stat, hz_stat, _⟩ :=
    stochasticMaximumPrinciple_legendreCost hB hc hmeas T hnat hH_cd hH_meas hΦ_cd hlip hmono
      hf_assu hopt
  let μT := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod' (P := P) T
  have hx_ae_μT : Function.uncurry xTrunc =ᵐ[μT] Function.uncurry xStar := by
    refine (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)
      |>.tendsto_ae.eventually htrunc_le).and hT_ae |>.mono fun p ⟨hpω, hpT⟩ ↦ ?_
    exact hpω p.1 hpT
  have hx_T_eq : xTrunc T =ᵐ[P] xStar T := htrunc_le.mono fun ω hω ↦ hω T le_rfl
  have henv_ae : ∀ᵐ p ∂μT,
      uStar p.1 p.2 = hamGradY H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) ∧
      vStar p.1 p.2 = hamGradZ H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) ∧
      hamGradX H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) =
        -gradient (fun x' ↦ legendreCost H p.1 x' (uStar p.1 p.2) (vStar p.1 p.2))
          (xStar p.1 p.2) ∧
      H p.1 (mkPhase (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2)) =
        extendedHamiltonian H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
          (yStar p.1 p.2) (zStar p.1 p.2) := by
    filter_upwards [hT_ae, hy_stat, hz_stat] with p hpT hy hz
    let t := p.1; let x := xStar t p.2; let u := uStar t p.2; let v := vStar t p.2
    let y := yStar t p.2; let z := zStar t p.2
    let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
    have hHt_cd : ContDiff ℝ 2 Ht := (hH_cd t hpT).comp ((WithLp.linearEquiv 2 ℝ
      (State n × DualSpace n d)).symm.toLinearMap.toContinuousLinearMap).contDiff
    have hfib := isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono hpT (hH_cd t hpT)
    have hgrad_f : gradient (fun uv : DualSpace n d ↦ Convex.parametricFenchel Ht (x, uv))
        (mkDual u v) = mkDual y z := by
      rw [show (fun uv : DualSpace n d ↦ Convex.parametricFenchel Ht (x, uv)) =
          fun uv ↦ legendreCost H t x (dualY uv) (dualZ uv) from
        funext fun uv ↦ by rw [legendreCost_apply, mkDual_eta],
        dual_grad_legendreCost_mkDual hpT (hH_cd t hpT) hmono x u v]
      have hy' : gradient (fun u' ↦ legendreCost H t x u' v) u = y := hy.symm
      have hz' : gradient (fun v' ↦ legendreCost H t x u v') v = z := hz.symm
      rw [hy', hz']
    have huv_eq : mkDual u v = gradient (fun yz' : DualSpace n d ↦ Ht (x, yz')) (mkDual y z) := by
      have hmx := (Convex.isMaxOn_parametricFenchel_dual_iff_gradient_eq
        (hfib x).1 (hfib x).2 (mkDual y z) (mkDual u v)).mpr hgrad_f
      exact (Convex.isMaxOn_parametricFenchel_dual (hfib x).1 (hfib x).2
        (mkDual y z) (mkDual u v)).mp hmx
    have hsp := hamGradYZ_mkDual (H := H) (t := t) (x := x) (y := y) (z := z)
      ((hfib x).1.contDiff.differentiable (by norm_num) _)
    rw [hamGradYZ_apply] at hsp
    have hcomp := (dual_eq_iff _ _).mp (huv_eq.trans hsp)
    simp only [dualY_mkDual, dualZ_mkDual] at hcomp
    have hfst := (Convex.gradient_fst_eq_neg_parametricFenchel_of_gradient_snd
      hHt_cd hfib huv_eq.symm).1
    rw [show (fun q : State n ↦ Convex.parametricFenchel Ht (q, mkDual u v)) =
        fun q ↦ legendreCost H t q u v from funext fun q ↦ by rw [legendreCost_apply]] at hfst
    have hHx : hamGradX H t x y z = gradient (fun q ↦ Ht (q, mkDual y z)) x := by
      rw [hamGradX_apply]; simp only [Ht, mkPhase_def]
    have heq_f := (Convex.inner_sub_eq_fenchelDual_iff_gradient_eq
      (hfib x).1 (hfib x).2 (mkDual y z) (mkDual u v)).mpr huv_eq.symm
    rw [← Convex.parametricFenchel_apply Ht (x, mkDual u v), ← legendreCost_apply,
      inner_mkDual] at heq_f
    have hH_ext : H t (mkPhase x y z) = extendedHamiltonian H t x u v y z := by
      rw [extendedHamiltonian_apply, ← heq_f,
        show H p.1 (WithLp.toLp 2 (x, mkDual y z)) = H t (mkPhase x y z) from by
          rw [mkPhase_def]]
      ring
    exact ⟨hcomp.1, hcomp.2, by rw [hHx, hfst], hH_ext⟩
  have hxT_ito := isVectorMultiItoProcess_controlledState hB hc a hadmT
  have hxT_bi := hxT_ito.brownianIntegrable_coord hc
  have hy_bi := hy_ito.brownianIntegrable_coord hc
  have hf'_c : 0 ≤ C * (1 + 2 * β₁) :=
    mul_nonneg (satisfiesAssu2_iff.mp hf_assu).1.le
      (by linarith [(satisfiesAssu1Lipschitz_iff.mp hlip).1])
  have hA0_bd : ∀ t ≤ T, ‖hamOpA H t 0‖ ≤ C * (1 + 2 * β₁) :=
    fun t ht ↦ norm_hamOpA_zero_le hH_cd hlip hmono hf_assu ht
  have hX_ham : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      xTrunc (fun _ ↦ a)
      (fun t ω ↦ if t ≤ T then hamGradY H t (xTrunc t ω) (yStar t ω) (zStar t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ H t (xTrunc t ω) (yStar t ω)
        (zStar t ω)) j else 0) := by
    have hY_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then hamGradY H t (xTrunc t ω) (yStar t ω) (zStar t ω) else 0).ofLp i) :=
      fun i ↦ by
        let G : ℝ≥0 → PhaseSpace n d → State n :=
          fun t w ↦ hamGradY H t (phaseX w) (phaseY w) (phaseZ w)
        have hmeas_G : ∀ w (k : Fin n),
            Measurable (fun t ↦ if t ≤ T then (G t w).ofLp k else 0) := fun w k ↦ by
          have heq : (fun t ↦ if t ≤ T then (G t w).ofLp k else 0) = fun t ↦ if t ≤ T then
              (gradient (fun y' ↦ H t (mkPhase (phaseX w) y' (phaseZ w))) (phaseY w)).ofLp k
              else 0 := by
            ext t; by_cases ht : t ≤ T <;> simp [ht, G, hamGradY_apply]
          rw [heq]
          exact measurable_ite_gradient_ofLp' (y := phaseY w)
            (fun y' ↦ hH_meas (mkPhase (phaseX w) y' (phaseZ w)))
            (fun t ht ↦ differentiable_H_y ((hH_cd t ht).differentiable (by norm_num)) _ _ _) k
        have hcont_G : ∀ t ≤ T, Continuous (G t) := fun t ht ↦ by
          have heq : G t = fun w ↦ phaseY (hamOpA H t w) := funext fun w ↦ by
            rw [hamOpA_apply, phaseY_mkPhase]
          have hA_cont : Continuous (hamOpA H t) := by
            have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
            refine Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε / β₁, div_pos hε hlip'.1,
              fun w' hw' ↦ (hlip'.2.1 t ht w' w).trans_lt ?_⟩
            rw [dist_eq_norm, lt_div_iff₀' hlip'.1] at hw'; exact hw'
          rw [heq]; exact continuous_phaseY.comp hA_cont
        have hbd_G : ∀ t ≤ T, ∀ w, ‖G t w‖ ≤ ‖hamOpA H t w‖ := fun t _ w ↦ by
          simpa [G, hamOpA_apply] using (norm_phase_le' (hamOpA H t w)).2.1
        have heq_ret : (fun t ω ↦ (if t ≤ T then hamGradY H t (xTrunc t ω) (yStar t ω)
              (zStar t ω) else 0).ofLp i) =
            fun t ω ↦ if t ≤ T then (G t (mkPhase (xTrunc t ω) (yStar t ω) (zStar t ω))).ofLp i
              else 0 := by
          ext t ω; by_cases ht : t ≤ T <;> simp [ht, G, xTrunc]
        rw [heq_ret]
        exact brownianIntegrable_ite_hamOpA_coord hlip hf'_c hA0_bd G hmeas_G hcont_G hbd_G
          hxT_bi hy_bi hz_bi i
    have hZ_bi : ∀ j : Fin d, ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then matrixCol (hamGradZ H t (xTrunc t ω) (yStar t ω) (zStar t ω)) j
          else 0).ofLp i) := fun j i ↦ by
      let G : ℝ≥0 → PhaseSpace n d → State n :=
        fun t w ↦ matrixCol (hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)) j
      have hmeas_G : ∀ w (k : Fin n),
          Measurable (fun t ↦ if t ≤ T then (G t w).ofLp k else 0) := fun w k ↦ by
        have heq : (fun t ↦ if t ≤ T then (G t w).ofLp k else 0) = fun t ↦ if t ≤ T then
            (gradient (fun z' ↦ H t (mkPhase (phaseX w) (phaseY w) z')) (phaseZ w)).ofLp (k, j)
            else 0 := by
          ext t; by_cases ht : t ≤ T <;> simp [ht, G, hamGradZ_apply]
        rw [heq]
        exact measurable_ite_gradient_ofLp' (y := phaseZ w)
          (fun z' ↦ hH_meas (mkPhase (phaseX w) (phaseY w) z'))
          (fun t ht ↦ differentiable_H_z ((hH_cd t ht).differentiable (by norm_num)) _ _ _) (k, j)
      have hcont_G : ∀ t ≤ T, Continuous (G t) := fun t ht ↦ by
        have heq : G t = fun w ↦ matrixCol (phaseZ (hamOpA H t w)) j := funext fun w ↦ by
          rw [hamOpA_apply, phaseZ_mkPhase]
        have hA_cont : Continuous (hamOpA H t) := by
          have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
          refine Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε / β₁, div_pos hε hlip'.1,
            fun w' hw' ↦ (hlip'.2.1 t ht w' w).trans_lt ?_⟩
          rw [dist_eq_norm, lt_div_iff₀' hlip'.1] at hw'; exact hw'
        rw [heq]; exact (continuous_matrixCol j).comp (continuous_phaseZ.comp hA_cont)
      have hbd_G : ∀ t ≤ T, ∀ w, ‖G t w‖ ≤ ‖hamOpA H t w‖ := fun t _ w ↦ by
        have h1 : ‖G t w‖ ^ 2 ≤ ‖hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)‖ ^ 2 := by
          dsimp only [G]
          rw [← sum_norm_sq_matrixCol (hamGradZ H t (phaseX w) (phaseY w) (phaseZ w))]
          exact Finset.single_le_sum
            (f := fun k : Fin d ↦
              ‖matrixCol (hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)) k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        have h2 : ‖hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)‖ ≤ ‖hamOpA H t w‖ := by
          simpa [hamOpA_apply] using (norm_phase_le' (hamOpA H t w)).2.2
        exact (abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg (G t w)]) (norm_nonneg _)).2.trans h2
      have heq_ret : (fun t ω ↦ (if t ≤ T then matrixCol (hamGradZ H t (xTrunc t ω)
            (yStar t ω) (zStar t ω)) j else 0).ofLp i) =
          fun t ω ↦ if t ≤ T then (G t (mkPhase (xTrunc t ω) (yStar t ω) (zStar t ω))).ofLp i
            else 0 := by
        ext t ω; by_cases ht : t ≤ T <;> simp [ht, G, xTrunc]
      rw [heq_ret]
      exact brownianIntegrable_ite_hamOpA_coord hlip hf'_c hA0_bd G hmeas_G hcont_G hbd_G
        hxT_bi hy_bi hz_bi i
    have hxT_ite : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        xTrunc (fun _ ↦ a) (fun t ω ↦ if t ≤ T then uStar t ω else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (vStar t ω) j else 0) := by
      rwa [show (fun j t ω ↦ if t ≤ T then matrixCol (vStar t ω) j else 0) =
          fun j t ω ↦ matrixCol (if t ≤ T then vStar t ω else 0) j from by
        ext j t ω i; by_cases ht : t ≤ T <;> simp [ht]]
    refine hxT_ite.congr_ite_drift_diff hc hY_bi hZ_bi ?_ fun j ↦ ?_
    · filter_upwards [hT_ae, hx_ae_μT, henv_ae] with p hpT hxp ⟨hu, _, _, _⟩
      dsimp only [Function.uncurry] at hxp ⊢; rw [ite_eq_left hpT, ite_eq_left hpT, hxp, hu]
    · filter_upwards [hT_ae, hx_ae_μT, henv_ae] with p hpT hxp ⟨_, hv, _, _⟩
      dsimp only [Function.uncurry] at hxp ⊢; rw [ite_eq_left hpT, ite_eq_left hpT, hxp, hv]
  have hY_ham : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      yStar (yStar 0)
      (fun t ω ↦ if t ≤ T then -hamGradX H t (xTrunc t ω) (yStar t ω) (zStar t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0) := by
    have hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then -hamGradX H t (xTrunc t ω) (yStar t ω) (zStar t ω) else 0).ofLp i) := by
      dsimp only [xTrunc]
      exact brownianIntegrable_hamGradX_comp hH_cd hH_meas hlip hf'_c hA0_bd hxT_bi hy_bi hz_bi
    have hZ_bi' : ∀ j : Fin d, ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then matrixCol (zStar t ω) j else 0).ofLp i) := fun j i ↦ by
      have heq : (fun t ω ↦ (if t ≤ T then matrixCol (zStar t ω) j else 0).ofLp i) =
          fun t ω ↦ if t ≤ T then (zStar t ω).ofLp (i, j) else 0 := by
        ext t ω; by_cases ht : t ≤ T <;> simp [ht]
      rw [heq]; exact (hz_bi i j).ite_le_const T
    refine hy_ito.congr_ite_drift_diff hc hX_bi hZ_bi' ?_ fun _ ↦ EventuallyEq.rfl
    filter_upwards [hT_ae, hx_ae_μT, henv_ae] with p hpT hxp ⟨_, _, hHx, _⟩
    dsimp only [Function.uncurry] at hxp ⊢; rw [ite_eq_left hpT, ite_eq_left hpT, hxp, hHx, neg_neg]
  have hy_T' : yStar T =ᵐ[P] fun ω ↦ -phiGrad Φ (xTrunc T ω) := by
    filter_upwards [hy_T, hx_T_eq] with ω h1 h2; rw [h1, h2]
  have hsol : IsHamiltonianSolution hB T a H Φ xTrunc yStar zStar :=
    (isHamiltonianSolution_iff).mpr ⟨hX_ham, hY_ham, hy_T', hz_bi⟩
  refine ⟨yStar, zStar, htrunc_ind, htrunc_le, hsol, hz_gt, fun X' Y' Z' hsol' ↦ ?_,
    ⟨hy_ito, hy_T⟩, hy_ce, henv_ae.mono fun p h ↦ h.1, henv_ae.mono fun p h ↦ h.2.1,
    hy_stat, hz_stat, henv_ae.mono fun p h ↦ ⟨h.2.2.1, h.2.2.2⟩⟩
  obtain ⟨hX', hY', hZ'⟩ := thm1_ham_sys_unique hB hc (Or.inl hmono) hsol' hsol
  exact ⟨hX', hY', hZ', (hX'.and htrunc_le).mono fun ω ⟨h1, h2⟩ t ht ↦ (h1 t).trans (h2 t ht)⟩

/-- **Proposition 3 (`\label{cor-1}`, `L447-529`)**: Under Theorem 2's assumptions, for any
optimal control `(uStar, vStar)` and the associated `(yStar, zStar)`, `dualPreFunc H` is
`((timeMeasure T).prod P)`-integrable and attains `costFunctional` (`\eqref{eq-J-solution-F}`),
`(yStar, zStar)` uniquely maximizes `dualPreFunc H` and solves `\eqref{eq-Fy-zero}`, and `(yStar,
zStar)` satisfies the pre-dual BSDE `\eqref{eq-yzF-solution-F}` and conditional expectation
formula `\eqref{eq-y_F}`. -/
theorem prop3_dualPreFunc_reformulation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω)) (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hΦ_cd : ContDiff ℝ 1 Φ) (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂) (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n d}
    (hopt : IsOptimalControl hB T a H Φ uStar vStar) :
    let xStar := controlledState hB a uStar vStar
    ∃ (yStar : ℝ≥0 → Ω → State n) (zStar : ℝ≥0 → Ω → MatrixSpace n d),
      IsHamiltonianSolution hB T a H Φ
        (controlledState hB a (fun t ω ↦ if t ≤ T then uStar t ω else 0)
          (fun t ω ↦ if t ≤ T then vStar t ω else 0)) yStar zStar ∧
      Integrable (fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1 (xStar p.1 p.2) (uStar p.1 p.2)
        (vStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2)) ((timeMeasure T).prod P) ∧
      (∀ᵐ p ∂((timeMeasure T).prod P),
        legendreCost H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2) =
          dualPreFunc H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
            (yStar p.1 p.2) (zStar p.1 p.2)) ∧
      costFunctional hB T a H Φ uStar vStar =
        ∫ ω, ((∫ t in Set.Ioc 0 T, dualPreFunc H t (xStar t ω) (uStar t ω) (vStar t ω)
          (yStar t ω) (zStar t ω) ∂nnvolume) + Φ (xStar T ω)) ∂P ∧
      (∀ᵐ p ∂((timeMeasure T).prod P),
        IsMaxOn (fun yz : DualSpace n d ↦ dualPreFunc H p.1 (xStar p.1 p.2)
          (uStar p.1 p.2) (vStar p.1 p.2) (dualY yz) (dualZ yz)) Set.univ
          (mkDual (yStar p.1 p.2) (zStar p.1 p.2)) ∧
        ∀ yz : DualSpace n d,
          IsMaxOn (fun yz' : DualSpace n d ↦ dualPreFunc H p.1 (xStar p.1 p.2)
            (uStar p.1 p.2) (vStar p.1 p.2) (dualY yz') (dualZ yz')) Set.univ yz →
            yz = mkDual (yStar p.1 p.2) (zStar p.1 p.2)) ∧
      (∀ᵐ p ∂((timeMeasure T).prod P),
        dualPreFunc_gradY H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
          (yStar p.1 p.2) (zStar p.1 p.2) = 0 ∧
        dualPreFunc_gradZ H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
          (yStar p.1 p.2) (zStar p.1 p.2) = 0) ∧
      (∀ᵐ p ∂((timeMeasure T).prod P),
        dualPreFunc_gradX H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
          (yStar p.1 p.2) (zStar p.1 p.2) =
          -hamGradX H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2)) ∧
      (IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) yStar (yStar 0)
        (fun t ω ↦ if t ≤ T then dualPreFunc_gradX H t (xStar t ω) (uStar t ω) (vStar t ω)
          (yStar t ω) (zStar t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0) ∧
        (yStar T =ᵐ[P] fun ω ↦ -phiGrad Φ (xStar T ω))) ∧
      (∀ t ≤ T, yStar t =ᵐ[P] P[fun ω ↦ (∫ s in Set.Ioc t T,
        -dualPreFunc_gradX H s (xStar s ω) (uStar s ω) (vStar s ω) (yStar s ω) (zStar s ω)
          ∂nnvolume) - phiGrad Φ (xStar T ω) | ℱ t]) := by
  have := hB.isProbabilityMeasure
  intro xStar
  obtain ⟨yStar, zStar, _, _, hsol, _, _, ⟨hy_ito, hy_T⟩, hy_ce, hu_eq, hv_eq, _, _, hHx_H⟩ :=
    thm2_optimalControl_solves_hamiltonianSystem hB hc hmeas T hnat hH_cd hH_meas hΦ_cd hlip
      hmono hf_assu hopt
  let μT := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod' (P := P) T
  have hf_eq_F : (fun p : ℝ≥0 × Ω ↦
      legendreCost H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)) =ᵐ[μT]
      fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
        (yStar p.1 p.2) (zStar p.1 p.2) := by
    filter_upwards [hHx_H] with p ⟨_, hH⟩
    rw [extendedHamiltonian_apply] at hH
    rw [dualPreFunc_apply, hH]; ring
  have hrun_int : Integrable (fun p : ℝ≥0 × Ω ↦
      legendreCost H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)) μT := by
    let g := fun t x u v ↦ if t ≤ T then legendreCost H t x u v else 0
    have hg_assu : SatisfiesAssu2 T g C := by
      have ha := satisfiesAssu2_iff.mp hf_assu; rw [satisfiesAssu2_iff]
      refine ⟨ha.1, fun t ht ↦ ?_, fun t ht x u v ↦ ?_, fun t ht x u v ↦ ?_,
        fun t ht x u v ↦ ?_, fun t ht ↦ ?_⟩ <;>
        · dsimp only [g]; simp only [ite_eq_left ht]
          first | exact ha.2.1 t ht | exact ha.2.2.1 t ht x u v | exact ha.2.2.2.1 t ht x u v |
            exact ha.2.2.2.2.1 t ht x u v | exact ha.2.2.2.2.2 t ht
    have hg_meas : ∀ x u v, Measurable (fun t ↦ g t x u v) := by
      intro x u v
      obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (DualSpace n d)
      let seq (k : ℕ) (t : ℝ≥0) : EReal :=
        ((⟪D k, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, D k))) : ℝ)
      have heq : (fun t : ℝ≥0 ↦ g t x u v) =
          fun t : ℝ≥0 ↦ if t ≤ T then (⨆ k : ℕ, seq k t).toReal else 0 := by
        ext t; dsimp only [g]; split_ifs with ht
        · obtain ⟨_, hsup⟩ :=
            isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht (hH_cd t ht) x
          have hHt_cont : Continuous (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) :=
            (hH_cd t ht).continuous.comp
              ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
          let φ : DualSpace n d → ℝ := fun yz ↦ ⟪yz, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, yz))
          have hφ_cont : Continuous φ := (continuous_id.inner continuous_const).sub hHt_cont
          have hbdd := Dynamics.bddAbove_fenchelDual_range hHt_cont hsup (mkDual u v)
          have hle : ⨆ k : ℕ, seq k t ≤ (sSup (Set.range φ) : ℝ) :=
            iSup_le fun k ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨D k, rfl⟩)
          have hne_top : ⨆ k : ℕ, seq k t ≠ ⊤ := ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))
          have hne_bot : ⨆ k : ℕ, seq k t ≠ ⊥ := fun hbot ↦ by
            have h0 : seq 0 t ≤ ⨆ k : ℕ, seq k t := le_iSup (fun k ↦ seq k t) 0
            rw [hbot] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
          have hreal : (⨆ k : ℕ, seq k t).toReal = sSup (Set.range φ) := by
            refine le_antisymm ?_ (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_)
            · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]; exact hle
            · rintro _ ⟨yz, rfl⟩; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
              obtain ⟨δ, hδ, hball⟩ :=
                Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := yz)) ε hε
              obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hD yz δ hδ
              have hdist : φ yz < φ (D k) + ε := by
                have := hball (by rwa [dist_comm])
                rw [Real.dist_eq, abs_sub_lt_iff] at this; linarith
              have hk_real : φ (D k) ≤ (⨆ m : ℕ, seq m t).toReal := by
                rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
                exact le_iSup (fun m ↦ seq m t) k
              linarith
          rw [legendreCost_apply, Convex.parametricFenchel_apply, Dynamics.fenchelDual_apply]
          exact hreal.symm
        · rfl
      rw [heq]
      exact .ite measurableSet_Iic
        (Measurable.iSup fun k ↦ continuous_coe_real_ereal.measurable.comp
          (measurable_const.sub (hH_meas _))).ereal_toReal measurable_const
    have hadm := (isOptimalControl_iff.mp hopt).1
    have hx_bi := (isVectorMultiItoProcess_controlledState hB hc a hadm).brownianIntegrable_coord hc
    exact (integrable_runningCost_comp hg_assu hg_meas hx_bi hadm).congr
      (hT_ae.mono fun p hp ↦ ite_eq_left hp)
  have hF_int : Integrable (fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1 (xStar p.1 p.2) (uStar p.1 p.2)
      (vStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2)) μT := hrun_int.congr hf_eq_F
  have hJ_eq : costFunctional hB T a H Φ uStar vStar =
      ∫ ω, ((∫ t in Set.Ioc 0 T, dualPreFunc H t (xStar t ω) (uStar t ω) (vStar t ω)
        (yStar t ω) (zStar t ω) ∂nnvolume) + Φ (xStar T ω)) ∂P := by
    have hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1) := by
      have h_l := satisfiesAssu1Lipschitz_iff.mp hlip
      refine ⟨max β₁ ‖phiGrad Φ 0‖, le_trans h_l.1.le (le_max_left _ _), fun x ↦ ?_⟩
      have h0 := h_l.2.2 x 0; rw [sub_zero] at h0
      have := norm_le_norm_sub_add (phiGrad Φ x) (phiGrad Φ 0)
      have : β₁ * ‖x‖ ≤ max β₁ ‖phiGrad Φ 0‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
      have : ‖phiGrad Φ 0‖ ≤ max β₁ ‖phiGrad Φ 0‖ * 1 := by
        simpa only [mul_one] using le_max_right β₁ ‖phiGrad Φ 0‖
      linarith
    have hadm := (isOptimalControl_iff.mp hopt).1
    have hx_ito := isVectorMultiItoProcess_controlledState hB hc a hadm
    have hterm := integrable_terminalCost_comp hΦ_cd hΦ_growth (hx_ito.memLp T)
    have hrun_ω : Integrable (fun ω ↦ ∫ t in Set.Ioc 0 T,
        legendreCost H t (xStar t ω) (uStar t ω) (vStar t ω) ∂nnvolume) P := by
      simpa only [timeMeasure_eq_nnvolume_restrict] using hrun_int.integral_prod_right
    have hF_ω : Integrable (fun ω ↦ ∫ t in Set.Ioc 0 T, dualPreFunc H t (xStar t ω) (uStar t ω)
        (vStar t ω) (yStar t ω) (zStar t ω) ∂nnvolume) P := by
      simpa only [timeMeasure_eq_nnvolume_restrict] using hF_int.integral_prod_right
    rw [costFunctional_apply, integral_add hrun_ω hterm, integral_add hF_ω hterm]
    congr 1
    rw [show (∫ ω, ∫ t in Set.Ioc 0 T, legendreCost H t (xStar t ω) (uStar t ω) (vStar t ω)
        ∂nnvolume ∂P) = ∫ p, legendreCost H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
        ∂((timeMeasure T).prod P) by
        simpa only [timeMeasure_eq_nnvolume_restrict] using (integral_prod_symm _ hrun_int).symm,
      show (∫ ω, ∫ t in Set.Ioc 0 T, dualPreFunc H t (xStar t ω) (uStar t ω) (vStar t ω)
        (yStar t ω) (zStar t ω) ∂nnvolume ∂P) = ∫ p, dualPreFunc H p.1 (xStar p.1 p.2)
        (uStar p.1 p.2) (vStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) ∂((timeMeasure T).prod P) by
        simpa only [timeMeasure_eq_nnvolume_restrict] using (integral_prod_symm _ hF_int).symm]
    exact integral_congr_ae hf_eq_F
  have hmax_F : ∀ᵐ p ∂μT,
      IsMaxOn (fun yz : DualSpace n d ↦ dualPreFunc H p.1 (xStar p.1 p.2)
        (uStar p.1 p.2) (vStar p.1 p.2) (dualY yz) (dualZ yz)) Set.univ
        (mkDual (yStar p.1 p.2) (zStar p.1 p.2)) ∧
      ∀ yz : DualSpace n d,
        IsMaxOn (fun yz' : DualSpace n d ↦ dualPreFunc H p.1 (xStar p.1 p.2)
          (uStar p.1 p.2) (vStar p.1 p.2) (dualY yz') (dualZ yz')) Set.univ yz →
          yz = mkDual (yStar p.1 p.2) (zStar p.1 p.2) := by
    filter_upwards [hT_ae, hf_eq_F] with p hpT heq
    have hfib := isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone
      hmono hpT (hH_cd p.1 hpT) (xStar p.1 p.2)
    have heq_fn (yz : DualSpace n d) : dualPreFunc H p.1 (xStar p.1 p.2) (uStar p.1 p.2)
        (vStar p.1 p.2) (dualY yz) (dualZ yz) =
        ⟪yz, mkDual (uStar p.1 p.2) (vStar p.1 p.2)⟫_ℝ -
          H p.1 (WithLp.toLp 2 (xStar p.1 p.2, yz)) := by
      rw [dualPreFunc_apply, ← mkDual_eta yz, inner_mkDual, dualY_mkDual, dualZ_mkDual, mkPhase_def]
    simp_rw [heq_fn]
    have hmx : IsMaxOn (fun yz : DualSpace n d ↦ ⟪yz, mkDual (uStar p.1 p.2) (vStar p.1 p.2)⟫_ℝ -
        H p.1 (WithLp.toLp 2 (xStar p.1 p.2, yz))) Set.univ
        (mkDual (yStar p.1 p.2) (zStar p.1 p.2)) := by
      refine (Convex.inner_sub_eq_fenchelDual_iff_isMaxOn hfib.1 hfib.2 _ _).mp ?_
      rw [← heq_fn, dualY_mkDual, dualZ_mkDual, ← heq, legendreCost_apply,
        Convex.parametricFenchel_apply]
    exact ⟨hmx, fun yz hyz ↦ Convex.unique_isMaxOn_inner_sub hfib.1 hyz hmx⟩
  have hF_grad0 : ∀ᵐ p ∂μT,
      dualPreFunc_gradY H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
        (yStar p.1 p.2) (zStar p.1 p.2) = 0 ∧
      dualPreFunc_gradZ H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
        (yStar p.1 p.2) (zStar p.1 p.2) = 0 := by
    filter_upwards [hT_ae, hu_eq, hv_eq] with p hpT hu hv
    dsimp only [Function.uncurry] at hu hv
    have hcd := (hH_cd p.1 hpT).differentiable (by norm_num)
    have hdiffY : DifferentiableAt ℝ
        (fun y' ↦ H p.1 (mkPhase (xStar p.1 p.2) y' (zStar p.1 p.2))) (yStar p.1 p.2) :=
      differentiable_H_y hcd (xStar p.1 p.2) (zStar p.1 p.2) _
    have hdiffZ : DifferentiableAt ℝ
        (fun z' ↦ H p.1 (mkPhase (xStar p.1 p.2) (yStar p.1 p.2) z')) (zStar p.1 p.2) :=
      differentiable_H_z hcd (xStar p.1 p.2) (yStar p.1 p.2) _
    rw [dualPreFunc_gradY_eq hdiffY, dualPreFunc_gradZ_eq hdiffZ, hu, hv, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  have hFx_eq : ∀ᵐ p ∂μT,
      dualPreFunc_gradX H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
        (yStar p.1 p.2) (zStar p.1 p.2) =
        -hamGradX H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) := by
    filter_upwards [hT_ae] with p hpT
    have hcd := (hH_cd p.1 hpT).differentiable (by norm_num)
    exact dualPreFunc_gradX_eq (differentiable_H_x hcd (yStar p.1 p.2) (zStar p.1 p.2) _)
  have hFx_ito_eq : (fun t ω ↦ if t ≤ T then dualPreFunc_gradX H t (xStar t ω) (uStar t ω)
      (vStar t ω) (yStar t ω) (zStar t ω) else 0) = fun t ω ↦ if t ≤ T then
      -hamGradX H t (xStar t ω) (yStar t ω) (zStar t ω) else 0 := by
    funext t ω; by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte]
      exact dualPreFunc_gradX_eq
        (differentiable_H_x ((hH_cd t ht).differentiable (by norm_num)) _ _ _)
    · simp [ht]
  have hy_ito_F : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      yStar (yStar 0) (fun t ω ↦ if t ≤ T then dualPreFunc_gradX H t (xStar t ω) (uStar t ω)
        (vStar t ω) (yStar t ω) (zStar t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0) := by
    have hadm := (isOptimalControl_iff.mp hopt).1
    have hx_bi := (isVectorMultiItoProcess_controlledState hB hc a hadm).brownianIntegrable_coord hc
    have hy_bi := hy_ito.brownianIntegrable_coord hc
    have hf'_c : 0 ≤ C * (1 + 2 * β₁) :=
      mul_nonneg (satisfiesAssu2_iff.mp hf_assu).1.le
        (by linarith [(satisfiesAssu1Lipschitz_iff.mp hlip).1])
    have hA0_bd : ∀ t ≤ T, ‖hamOpA H t 0‖ ≤ C * (1 + 2 * β₁) :=
      fun t ht ↦ norm_hamOpA_zero_le hH_cd hlip hmono hf_assu ht
    have hbi_Fx : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then dualPreFunc_gradX H t (xStar t ω) (uStar t ω) (vStar t ω)
          (yStar t ω) (zStar t ω) else 0).ofLp i) := fun i ↦ by
      have heq : (fun t ω ↦ (if t ≤ T then dualPreFunc_gradX H t (xStar t ω) (uStar t ω)
            (vStar t ω) (yStar t ω) (zStar t ω) else 0).ofLp i) =
          fun t ω ↦ (if t ≤ T then -hamGradX H t (xStar t ω) (yStar t ω)
            (zStar t ω) else 0).ofLp i := by
        ext t ω; rw [congrFun (congrFun hFx_ito_eq t) ω]
      rw [heq]; dsimp only [xStar]
      exact brownianIntegrable_hamGradX_comp hH_cd hH_meas hlip hf'_c hA0_bd hx_bi hy_bi
        hsol.brownianIntegrable_Z i
    have hZ_bi' : ∀ j : Fin d, ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then matrixCol (zStar t ω) j else 0).ofLp i) := fun j i ↦ by
      have heq : (fun t ω ↦ (if t ≤ T then matrixCol (zStar t ω) j else 0).ofLp i) =
          fun t ω ↦ if t ≤ T then (zStar t ω).ofLp (i, j) else 0 := by
        ext t ω; by_cases ht : t ≤ T <;> simp [ht]
      rw [heq]; exact (hsol.brownianIntegrable_Z i j).ite_le_const T
    refine hy_ito.congr_ite_drift_diff hc hbi_Fx hZ_bi' ?_ fun _ ↦ EventuallyEq.rfl
    filter_upwards [hT_ae, hFx_eq, hHx_H] with p hpT hFx ⟨hHx, _⟩
    dsimp only [Function.uncurry]; rw [ite_eq_left hpT, ite_eq_left hpT, hFx, hHx, neg_neg]
  have hy_ce_F (t : ℝ≥0) (ht : t ≤ T) : yStar t =ᵐ[P] P[fun ω ↦ (∫ s in Set.Ioc t T,
      -dualPreFunc_gradX H s (xStar s ω) (uStar s ω) (vStar s ω) (yStar s ω) (zStar s ω)
        ∂nnvolume) - phiGrad Φ (xStar T ω) | ℱ t] := by
    have hy_ito_F' : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        yStar (yStar 0)
        (fun t ω ↦ if t ≤ T then -(-dualPreFunc_gradX H t (xStar t ω) (uStar t ω) (vStar t ω)
          (yStar t ω) (zStar t ω)) else 0)
        (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (zStar t ω).ofLp (i, j)) else 0) := by
      simpa only [neg_neg, matrixCol_def] using hy_ito_F
    refine (linearBSDE_zero_condExp_ae_eq hB hc
      (h := fun s ω ↦ -dualPreFunc_gradX H s (xStar s ω) (uStar s ω) (vStar s ω)
        (yStar s ω) (zStar s ω))
      (ξ := fun ω ↦ -phiGrad Φ (xStar T ω)) (Z := zStar) hy_ito_F' hy_T ht).trans
      (condExp_congr_ae (.of_forall fun ω ↦ ?_))
    dsimp only; rw [add_comm, ← sub_eq_add_neg]
  exact ⟨yStar, zStar, hsol, hF_int, hf_eq_F, hJ_eq, hmax_F, hF_grad0, hFx_eq,
    ⟨hy_ito_F, hy_T⟩, hy_ce_F⟩

end MainForwardTheorems

end Papers.arxiv_2111_02636

end
