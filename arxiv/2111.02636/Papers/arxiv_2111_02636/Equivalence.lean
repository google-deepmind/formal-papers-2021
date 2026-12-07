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
public import Papers.arxiv_2111_02636.MainTheorems
public import Papers.arxiv_2111_02636.StochasticMaximumPrinciple

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
import PaperLib.Probability.StochasticCalculus.MonotoneFBSDE
import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 2.2 Equivalence Theorem and Supporting Envelope Bounds

Formalizes the strict convexity of `legendreCost`, the converse to Theorem 2, and the full
equivalence between the stochastic Hamiltonian system `\eqref{eq:Ham_sys}` and the Legendre-Fenchel
stochastic optimal control problem `\eqref{eq:sys_two_net_linear}`-`\eqref{eq:cost-two-net}`
(`L289-290`, `L311`) from `arXiv:2111.02636v2` under standard Lean axioms.

Also provides the monotonicity-free envelope origin bound `norm_hamOpA_zero_le_of_fib` and
Carathéodory predictability helper `brownianIntegrable_hamOpA_coord` used in non-monotone
Hamiltonian systems.

## Source correspondence

* `2021-1120-Hsys.tex`: Section 2.2 strict convexity (`L289-290`),
  control-to-Hamiltonian equivalence (`L311`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2111_02636

/-! ### 0. Shared Predictability, Integrability, and Envelope Helpers -/

section Helpers

private lemma fst_le_ae_timeMeasure_prod'' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually <| by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.2

private lemma ae_prod_all_of_ite_gt' {Ω α : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SFinite P] {T : ℝ≥0} {f g : ℝ≥0 → Ω → α} (hf : ∀ t ω, T < t → f t ω = g t ω)
    (heq : Function.uncurry f =ᵐ[(timeMeasure T).prod P] Function.uncurry g) (S : ℝ≥0) :
    Function.uncurry f =ᵐ[(timeMeasure S).prod P] Function.uncurry g := by
  change ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
    Function.uncurry f p = Function.uncurry g p at heq
  change ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P),
    Function.uncurry f p = Function.uncurry g p
  rw [ae_iff] at heq ⊢
  let B : Set (ℝ≥0 × Ω) := {p | ¬ Function.uncurry f p = Function.uncurry g p}
  have hB_sub : B ⊆ Set.Iic T ×ˢ Set.univ := by
    rintro ⟨t, ω⟩ ht
    refine ⟨?_, Set.mem_univ _⟩
    by_contra hnot
    exact ht (hf t ω (lt_of_not_ge hnot))
  have hsub_meas :
      ((timeMeasure S).prod P).restrict (Set.Iic T ×ˢ Set.univ) ≤ (timeMeasure T).prod P := by
    rw [← Measure.prod_restrict]
    refine Measure.prod_mono ?_ Measure.restrict_le_self
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    exact Measure.restrict_mono (s := Set.Iic T ∩ Set.Ioc 0 S) (s' := Set.Ioc 0 T)
      (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
  refine le_antisymm ?_ bot_le
  calc ((timeMeasure S).prod P) B
      = ((timeMeasure S).prod P) (B ∩ (Set.Iic T ×ˢ Set.univ)) := by
          rw [Set.inter_eq_left.mpr hB_sub]
    _ = (((timeMeasure S).prod P).restrict (Set.Iic T ×ˢ Set.univ)) B := by
          rw [Measure.restrict_apply' (measurableSet_Iic.prod MeasurableSet.univ)]
    _ ≤ ((timeMeasure T).prod P) B := hsub_meas B
    _ = 0 := heq

private lemma ae_ae_prod_right' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {p : ℝ≥0 × Ω → Prop}
    (hp : ∀ᵐ q ∂((timeMeasure T).prod P), p q) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), p (s, ω) :=
  Measure.ae_ae_of_ae_prod <|
    (Measure.measurePreserving_swap
      (μ := P) (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae.eventually hp

private lemma norm_mkDual_le'' {n d : ℕ} (y : State n) (z : MatrixSpace n d) :
    ‖mkDual y z‖ ≤ ‖y‖ + ‖z‖ := by
  have hsq : ‖mkDual y z‖ ^ 2 ≤ (‖y‖ + ‖z‖) ^ 2 := by
    rw [norm_sq_mkDual]; nlinarith [norm_nonneg y, norm_nonneg z]
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ ‖y‖ + ‖z‖)] using Real.sqrt_le_sqrt hsq

private lemma norm_mkPhase_le'' {n d : ℕ} (x y : State n) (z : MatrixSpace n d) :
    ‖mkPhase x y z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  have hsq : ‖mkPhase x y z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by
    rw [norm_sq_mkPhase]; nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg z]
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ ‖x‖ + ‖y‖ + ‖z‖)] using Real.sqrt_le_sqrt hsq

private lemma norm_phase_le'' {n d : ℕ} (w : PhaseSpace n d) :
    ‖phaseX w‖ ≤ ‖w‖ ∧ ‖phaseY w‖ ≤ ‖w‖ ∧ ‖phaseZ w‖ ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = ‖phaseX w‖ ^ 2 + ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by
    conv_lhs => rw [← mkPhase_eta w, norm_sq_mkPhase]
  refine ⟨?_, ?_, ?_⟩ <;> exact (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖phaseX w‖, sq_nonneg ‖phaseY w‖, sq_nonneg ‖phaseZ w‖])
    (norm_nonneg w)).2

private lemma continuous_phaseY'' {n d : ℕ} : Continuous (phaseY (n := n) (d := d)) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hw' ↦ by
    rw [dist_eq_norm] at hw' ⊢; rw [← phaseY_sub]; exact (norm_phase_le'' _).2.1.trans_lt hw'⟩

private lemma continuous_phaseZ'' {n d : ℕ} : Continuous (phaseZ (n := n) (d := d)) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hw' ↦ by
    rw [dist_eq_norm] at hw' ⊢; rw [← phaseZ_sub]; exact (norm_phase_le'' _).2.2.trans_lt hw'⟩

private lemma phaseInlCLM''_apply {n d : ℕ} (x : State n) :
    ((WithLp.linearEquiv 2 ℝ (State n × DualSpace n d)).symm.toLinearMap.comp
      (LinearMap.inl ℝ (State n) (DualSpace n d))).toContinuousLinearMap x = mkPhase x 0 0 := by
  rw [mkPhase_def]; dsimp only; rw [mkDual_zero]; rfl

private lemma differentiable_H_x'' {n d : ℕ} {H : PhaseSpace n d → ℝ}
    (hH : Differentiable ℝ H) (y : State n) (z : MatrixSpace n d) :
    Differentiable ℝ (fun x' ↦ H (mkPhase x' y z)) := by
  let L : State n →L[ℝ] PhaseSpace n d :=
    ((WithLp.linearEquiv 2 ℝ (State n × DualSpace n d)).symm.toLinearMap.comp
      (LinearMap.inl ℝ (State n) (DualSpace n d))).toContinuousLinearMap
  have heq : (fun x' ↦ H (mkPhase x' y z)) = H ∘ fun x' ↦ mkPhase 0 y z + L x' := by
    ext x'
    rw [Function.comp_apply, phaseInlCLM''_apply, ← mkPhase_add, zero_add, add_zero, add_zero]
  rw [heq]; exact hH.comp ((differentiable_const _).add L.differentiable)

private lemma differentiable_H_y'' {n d : ℕ} {H : PhaseSpace n d → ℝ}
    (hH : Differentiable ℝ H) (x : State n) (z : MatrixSpace n d) :
    Differentiable ℝ (fun y' ↦ H (mkPhase x y' z)) := by
  let L : State n →L[ℝ] PhaseSpace n d := (phaseDualInrCLM n d).comp (dualInlCLM n d)
  have heq : (fun y' ↦ H (mkPhase x y' z)) = H ∘ fun y' ↦ mkPhase x 0 z + L y' := by
    ext y'
    have hL : L y' = mkPhase 0 y' 0 := by
      simp [L, ContinuousLinearMap.comp_apply, dualInlCLM_apply, phaseDualInrCLM_apply, mkPhase_def]
    rw [Function.comp_apply, hL, ← mkPhase_add, add_zero, zero_add, add_zero]
  rw [heq]; exact hH.comp ((differentiable_const _).add L.differentiable)

private lemma differentiable_H_z'' {n d : ℕ} {H : PhaseSpace n d → ℝ}
    (hH : Differentiable ℝ H) (x y : State n) :
    Differentiable ℝ (fun z' ↦ H (mkPhase x y z')) := by
  let L : MatrixSpace n d →L[ℝ] PhaseSpace n d := (phaseDualInrCLM n d).comp (dualInrCLM n d)
  have heq : (fun z' ↦ H (mkPhase x y z')) = H ∘ fun z' ↦ mkPhase x y 0 + L z' := by
    ext z'
    have hL : L z' = mkPhase 0 0 z' := by
      simp [L, ContinuousLinearMap.comp_apply, dualInrCLM_apply, phaseDualInrCLM_apply, mkPhase_def]
    rw [Function.comp_apply, hL, ← mkPhase_add, add_zero, add_zero, zero_add]
  rw [heq]; exact hH.comp ((differentiable_const _).add L.differentiable)

private lemma gradient_comp_add_clm'' {E F : Type*}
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

private lemma dual_grad_legendreCost_mkDual_of_fib {n d : ℕ} {t : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ}
    (hH_cd : ContDiff ℝ 2 (H t))
    (hfib : ∀ x' : State n,
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x', yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x', yz))))
    (x u : State n) (v : MatrixSpace n d) :
    gradient (fun uv : DualSpace n d ↦ legendreCost H t x (dualY uv) (dualZ uv))
        (mkDual u v) =
      mkDual (gradient (fun u' ↦ legendreCost H t x u' v) u)
        (gradient (fun v' ↦ legendreCost H t x u v') v) := by
  let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
  have hHt_cd : ContDiff ℝ 2 Ht := hH_cd.comp ((WithLp.linearEquiv 2 ℝ
    (State n × DualSpace n d)).symm.toLinearMap.toContinuousLinearMap).contDiff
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
    rw [heq, gradient_comp_add_clm'' dualY (hg_diff _) hadj, dualInlCLM_apply, ← mkDual_add,
      zero_add, add_zero]
  have hv : gradient (fun v' ↦ legendreCost H t x u v') v = dualZ (gradient g (mkDual u v)) := by
    have heq : (fun v' : MatrixSpace n d ↦ legendreCost H t x u v') =
        fun v' ↦ g (mkDual u 0 + dualInrCLM n d v') := funext fun v' ↦ by
      simp [g, ← mkDual_add]
    have hadj : ∀ (p : DualSpace n d) (h : MatrixSpace n d),
        ⟪p, dualInrCLM n d h⟫_ℝ = ⟪dualZ p, h⟫_ℝ := fun p h ↦ by
      rw [← mkDual_eta p, dualInrCLM_apply, inner_mkDual, inner_zero_right, zero_add, dualZ_mkDual]
    rw [heq, gradient_comp_add_clm'' dualZ (hg_diff _) hadj, dualInrCLM_apply, ← mkDual_add,
      add_zero, zero_add]
  rw [hu, hv, mkDual_eta]

private lemma integrable_inner_of_memLp_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp only [h1, h2]

end Helpers

section SharedPaperHelpers

/-- Congruence of truncated `controlledState` under `((timeMeasure T).prod P)`-a.e. equal
admissible controls `(u₁, v₁)` and `(u₂, v₂)`. -/
theorem controlledState_trunc_ae_eq_of_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) (a : State n)
    {u₁ u₂ : ℝ≥0 → Ω → State n} {v₁ v₂ : ℝ≥0 → Ω → MatrixSpace n d}
    (hadm₁ : IsAdmissibleControl ℱ P u₁ v₁) (hadm₂ : IsAdmissibleControl ℱ P u₂ v₂)
    (hu : Function.uncurry u₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry u₂)
    (hv : Function.uncurry v₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry v₂) :
    controlledState hB a (fun t ω ↦ if t ≤ T then u₁ t ω else 0)
        (fun t ω ↦ if t ≤ T then v₁ t ω else 0) ≡ᵐ[P]
      controlledState hB a (fun t ω ↦ if t ≤ T then u₂ t ω else 0)
        (fun t ω ↦ if t ≤ T then v₂ t ω else 0) ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T, controlledState hB a u₁ v₁ t ω = controlledState hB a u₂ v₂ t ω) := by
  have := hB.isProbabilityMeasure
  let uT₁ := fun t ω ↦ if t ≤ T then u₁ t ω else 0
  let vT₁ := fun t ω ↦ if t ≤ T then v₁ t ω else 0
  let uT₂ := fun t ω ↦ if t ≤ T then u₂ t ω else 0
  let vT₂ := fun t ω ↦ if t ≤ T then v₂ t ω else 0
  obtain ⟨hadmT₁, _, hle₁⟩ := controlledState_trunc_indist hB hc T a hadm₁
  obtain ⟨hadmT₂, _, hle₂⟩ := controlledState_trunc_indist hB hc T a hadm₂
  have hx₁ := isVectorMultiItoProcess_controlledState hB hc a hadmT₁
  have hx₂ := isVectorMultiItoProcess_controlledState hB hc a hadmT₂
  have huT : Function.uncurry uT₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry uT₂ := by
    filter_upwards [fst_le_ae_timeMeasure_prod'' (P := P) T, hu] with p hpT hp
    dsimp only [Function.uncurry, uT₁, uT₂] at hp ⊢
    rw [ite_eq_left hpT, ite_eq_left hpT, hp]
  have hvT : Function.uncurry vT₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry vT₂ := by
    filter_upwards [fst_le_ae_timeMeasure_prod'' (P := P) T, hv] with p hpT hp
    dsimp only [Function.uncurry, vT₁, vT₂] at hp ⊢
    rw [ite_eq_left hpT, ite_eq_left hpT, hp]
  have hind : controlledState hB a uT₁ vT₁ ≡ᵐ[P] controlledState hB a uT₂ vT₂ := by
    rw [indist_iff_forall_ae_eq hx₁.ae_continuous hx₂.ae_continuous]
    intro t
    have hdrift (i : Fin n) :
        (fun ω ↦ ∫ s in Set.Ioc 0 t, (uT₁ s ω).ofLp i ∂nnvolume) =ᵐ[P]
          fun ω ↦ ∫ s in Set.Ioc 0 t, (uT₂ s ω).ofLp i ∂nnvolume := by
      have hu_t : Function.uncurry (fun s ω ↦ (uT₁ s ω).ofLp i) =ᵐ[(timeMeasure t).prod P]
          Function.uncurry (fun s ω ↦ (uT₂ s ω).ofLp i) :=
        (ae_prod_all_of_ite_gt' (fun s ω hs ↦ by simp [uT₁, uT₂, not_le_of_gt hs]) huT t).mono
          fun p hp ↦ congrArg (fun v : State n ↦ v.ofLp i) hp
      filter_upwards [ae_ae_prod_right' hu_t] with ω hω
      rw [← timeMeasure_eq_nnvolume_restrict]
      exact integral_congr_ae hω
    have hito (i : Fin n) (j : Fin d) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω ↦ (vT₁ s ω).ofLp (i, j)) t =ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω ↦ (vT₂ s ω).ofLp (i, j)) t := by
      have hv_S (S : ℝ≥0) :
          Function.uncurry (fun s ω ↦ (vT₁ s ω).ofLp (i, j)) =ᵐ[(timeMeasure S).prod P]
            Function.uncurry (fun s ω ↦ (vT₂ s ω).ofLp (i, j)) :=
        (ae_prod_all_of_ite_gt' (fun s ω hs ↦ by simp [vT₁, vT₂, not_le_of_gt hs]) hvT S).mono
          fun p hp ↦ congrArg (fun v : MatrixSpace n d ↦ v.ofLp (i, j)) hp
      exact ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_congr_indist (hc j)
        ((isAdmissibleControl_iff.mp hadmT₁).2 i j)
        ((isAdmissibleControl_iff.mp hadmT₂).2 i j).isStronglyPredictable hv_S).ae_eq_eval t
    filter_upwards [ae_all_iff.mpr hdrift,
      ae_all_iff.mpr fun q : Fin n × Fin d ↦ hito q.1 q.2] with ω hdr hdi
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    simp only [controlledState_ofLp]
    rw [hdr i, Finset.sum_congr rfl fun j _ ↦ hdi (i, j)]
  refine ⟨hind, ?_⟩
  filter_upwards [hle₁, hle₂, hind] with ω h₁ h₂ h3 t ht
  rw [← h₁ t ht, ← h₂ t ht, h3 t]

/-- Integrability of running and terminal costs in `costFunctional` for any admissible control. -/
theorem integrable_costFunctional_of_admissible
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ) (C : ℝ)
    (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_growth : ∃ CΦ ≥ 0, ∀ x, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1))
    (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    (hf_meas : ∀ x u v, Measurable (fun t ↦ if t ≤ T then legendreCost H t x u v else 0))
    {u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hadm : IsAdmissibleControl ℱ P u v) :
    let x := controlledState hB a u v
    Integrable (fun p : ℝ≥0 × Ω ↦ legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2))
        ((timeMeasure T).prod P) ∧
      Integrable (fun ω ↦ Φ (x T ω)) P ∧
      costFunctional hB T a H Φ u v =
        (∫ p, legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) ∂((timeMeasure T).prod P)) +
          ∫ ω, Φ (x T ω) ∂P := by
  intro x
  let g := fun t x' u' v' ↦ if t ≤ T then legendreCost H t x' u' v' else 0
  have hg_assu : SatisfiesAssu2 T g C := by
    have ha := satisfiesAssu2_iff.mp hf_assu
    rw [satisfiesAssu2_iff]
    refine ⟨ha.1, fun t ht ↦ ?_, fun t ht x' u' v' ↦ ?_, fun t ht x' u' v' ↦ ?_,
      fun t ht x' u' v' ↦ ?_, fun t ht ↦ ?_⟩ <;>
      · dsimp only [g]; simp only [ite_eq_left ht]
        first | exact ha.2.1 t ht | exact ha.2.2.1 t ht x' u' v' | exact ha.2.2.2.1 t ht x' u' v' |
          exact ha.2.2.2.2.1 t ht x' u' v' | exact ha.2.2.2.2.2 t ht
  have hx_ito := isVectorMultiItoProcess_controlledState hB hc a hadm
  have hT_ae := fst_le_ae_timeMeasure_prod'' (P := P) T
  have hrun : Integrable (fun p : ℝ≥0 × Ω ↦ legendreCost H p.1 (x p.1 p.2) (u p.1 p.2)
      (v p.1 p.2)) ((timeMeasure T).prod P) :=
    (integrable_runningCost_comp hg_assu hf_meas (hx_ito.brownianIntegrable_coord hc) hadm).congr
      (hT_ae.mono fun p hp ↦ ite_eq_left hp)
  have hrun_ω : Integrable (fun ω ↦ ∫ t in Set.Ioc 0 T,
      legendreCost H t (x t ω) (u t ω) (v t ω) ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hrun.integral_prod_right
  have hterm := integrable_terminalCost_comp hΦ_cd hΦ_growth (hx_ito.memLp T)
  refine ⟨hrun, hterm, ?_⟩
  rw [costFunctional_apply, integral_add hrun_ω hterm]
  congr 1
  simpa only [timeMeasure_eq_nnvolume_restrict] using (integral_prod_symm _ hrun).symm

/-- Measurability of `t ↦ if t ≤ T then legendreCost H t x u v else 0` assuming only fiberwise
local uniform convexity and superlinearity. -/
theorem measurable_ite_legendreCost_of_fib {n d : ℕ} {T : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hH_fib : ∀ t ≤ T, ∀ x : State n,
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))))
    (x u : State n) (v : MatrixSpace n d) :
    Measurable (fun t : ℝ≥0 ↦ if t ≤ T then legendreCost H t x u v else 0) := by
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (DualSpace n d)
  let seq (k : ℕ) (t : ℝ≥0) : EReal :=
    ((⟪D k, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, D k))) : ℝ)
  have heq : (fun t : ℝ≥0 ↦ if t ≤ T then legendreCost H t x u v else 0) =
      fun t : ℝ≥0 ↦ if t ≤ T then (⨆ k : ℕ, seq k t).toReal else 0 := by
    ext t; split_ifs with ht
    · obtain ⟨_, hsup⟩ := hH_fib t ht x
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

/-- Linear growth of `phiGrad Φ` implied by `SatisfiesAssu1Lipschitz`. -/
theorem phiGrad_linear_growth {n : ℕ} {Φ : State n → ℝ} {β₁ : ℝ}
    (hβ₁ : 0 < β₁) (hΦ_lip : ∀ x x' : State n, ‖phiGrad Φ x - phiGrad Φ x'‖ ≤ β₁ * ‖x - x'‖) :
    ∃ CΦ ≥ 0, ∀ x : State n, ‖phiGrad Φ x‖ ≤ CΦ * (‖x‖ + 1) := by
  refine ⟨max β₁ ‖phiGrad Φ 0‖, le_trans hβ₁.le (le_max_left _ _), fun x ↦ ?_⟩
  have h0 := hΦ_lip x 0; rw [sub_zero] at h0
  have := norm_le_norm_sub_add (phiGrad Φ x) (phiGrad Φ 0)
  have : β₁ * ‖x‖ ≤ max β₁ ‖phiGrad Φ 0‖ * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
  have : ‖phiGrad Φ 0‖ ≤ max β₁ ‖phiGrad Φ 0‖ * 1 := by
    simpa only [mul_one] using le_max_right β₁ ‖phiGrad Φ 0‖
  linarith

/-- Measurability of `t ↦ if t ≤ T then (gradient (g t) y).ofLp i else 0`. -/
theorem measurable_ite_gradient_ofLp'' {ι : Type*} [Fintype ι]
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

/-- Uniform origin bound on `‖hamOpA H t 0‖` for `t ≤ T` derived solely from `ContDiff ℝ 2`,
fiberwise local uniform convexity/superlinearity, `SatisfiesAssu1Lipschitz`, and `SatisfiesAssu2`
(without monotonicity). -/
theorem norm_hamOpA_zero_le_of_fib {n d : ℕ} {T : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t))
    (hH_fib : ∀ t ≤ T, ∀ x : State n,
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))))
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    {t : ℝ≥0} (ht : t ≤ T) :
    ‖hamOpA H t 0‖ ≤ C * (1 + 2 * β₁) := by
  have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
  have hf' := satisfiesAssu2_iff.mp hf_assu
  let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
  have hHt_cd : ContDiff ℝ 2 Ht := (hH_cd t ht).comp ((WithLp.linearEquiv 2 ℝ
    (State n × DualSpace n d)).symm.toLinearMap.toContinuousLinearMap).contDiff
  have hfib := hH_fib t ht
  let p₀ : DualSpace n d := Convex.parametricLegendreInv Ht (0, 0)
  have hp₀_eq : p₀ = mkDual (gradient (fun u' ↦ legendreCost H t 0 u' 0) 0)
      (gradient (fun v' ↦ legendreCost H t 0 0 v') 0) := by
    dsimp only [p₀]
    rw [← Convex.gradient_snd_parametricFenchel (H := Ht) (hfib 0).1 (hfib 0).2 0,
      show (fun w : DualSpace n d ↦ Convex.parametricFenchel Ht (0, w)) =
        fun uv ↦ legendreCost H t 0 (dualY uv) (dualZ uv) from
        funext fun uv ↦ by rw [legendreCost_apply, mkDual_eta],
      ← mkDual_zero, dual_grad_legendreCost_mkDual_of_fib (hH_cd t ht) hfib 0 0 0]
  have hp₀_bd : ‖p₀‖ ≤ 2 * C := by
    rw [hp₀_eq]
    have h1 := hf'.2.2.2.1 t ht 0 0 0
    have h2 := hf'.2.2.2.2.1 t ht 0 0 0
    simp only [norm_zero, zero_add] at h1 h2
    exact (norm_mkDual_le'' _ _).trans (by linarith)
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

/-- Carathéodory composition yields `BrownianIntegrable` for `hamOpA`-bounded coefficients
applied to `BrownianIntegrable` processes `(X, Y, Z)`. -/
theorem brownianIntegrable_hamOpA_coord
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
      rw [sub_zero] at h2; linarith [hA0_bd t ht]
    have hw_bd : ‖w‖ ≤ ‖X t ω‖ + ‖Y t ω‖ + ‖Z t ω‖ := norm_mkPhase_le'' _ _ _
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

/-- `BrownianIntegrable` for `hamGradY`, `hamGradZ`, and `-hamGradX` composed with
`BrownianIntegrable` processes `(X, Y, Z)` under `SatisfiesAssu1Lipschitz`, fiberwise local
uniform convexity/superlinearity, and `SatisfiesAssu2`. -/
theorem brownianIntegrable_hamGrads_comp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hH_fib : ∀ t ≤ T, ∀ x : State n,
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))))
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
    (hX_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hY_bi : ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (Y t ω).ofLp i))
    (hZ_bi : ∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) :
    (∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
      (if t ≤ T then hamGradY H t (X t ω) (Y t ω) (Z t ω) else 0).ofLp i)) ∧
    (∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦
      (if t ≤ T then hamGradZ H t (X t ω) (Y t ω) (Z t ω) else 0).ofLp (i, j))) ∧
    (∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
      (if t ≤ T then -hamGradX H t (X t ω) (Y t ω) (Z t ω) else 0).ofLp i)) := by
  have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
  have hf' := satisfiesAssu2_iff.mp hf_assu
  have hM₀_nn : 0 ≤ C * (1 + 2 * β₁) := mul_nonneg hf'.1.le (by linarith [hlip'.1])
  have hA0_bd : ∀ t ≤ T, ‖hamOpA H t 0‖ ≤ C * (1 + 2 * β₁) :=
    fun t ht ↦ norm_hamOpA_zero_le_of_fib hH_cd hH_fib hlip hf_assu ht
  have hA_cont : ∀ t ≤ T, Continuous (hamOpA H t) := fun t ht ↦
    Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε / β₁, div_pos hε hlip'.1, fun w' hw' ↦
      (hlip'.2.1 t ht w' w).trans_lt (by rwa [dist_eq_norm, lt_div_iff₀' hlip'.1] at hw')⟩
  have hcd_phaseX : Continuous (phaseX (n := n) (d := d)) :=
    Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hw' ↦ by
      rw [dist_eq_norm] at hw' ⊢; rw [← phaseX_sub]; exact (norm_phase_le'' _).1.trans_lt hw'⟩
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · let GY : ℝ≥0 → PhaseSpace n d → State n :=
      fun t w ↦ hamGradY H t (phaseX w) (phaseY w) (phaseZ w)
    have hmeas : ∀ w k, Measurable (fun t ↦ if t ≤ T then (GY t w).ofLp k else 0) :=
      fun w k ↦ by
        have heq : (fun t ↦ if t ≤ T then (GY t w).ofLp k else 0) = fun t ↦
            if t ≤ T then (gradient (fun y' ↦ H t (mkPhase (phaseX w) y' (phaseZ w)))
              (phaseY w)).ofLp k else 0 := by
          ext t; by_cases ht : t ≤ T <;> simp [ht, GY, hamGradY_apply]
        rw [heq]
        exact measurable_ite_gradient_ofLp'' (y := phaseY w)
          (fun y' ↦ hH_meas (mkPhase (phaseX w) y' (phaseZ w)))
          (fun t ht ↦ differentiable_H_y'' ((hH_cd t ht).differentiable (by norm_num)) _ _ _) k
    have hcont : ∀ t ≤ T, Continuous (GY t) := fun t ht ↦ by
      rw [show GY t = fun w ↦ phaseY (hamOpA H t w) from
        funext fun w ↦ by rw [hamOpA_apply, phaseY_mkPhase]]
      exact continuous_phaseY''.comp (hA_cont t ht)
    have hbd : ∀ t ≤ T, ∀ w, ‖GY t w‖ ≤ ‖hamOpA H t w‖ := fun t _ w ↦ by
      simpa [GY, hamOpA_apply] using (norm_phase_le'' (hamOpA H t w)).2.1
    have heq_ret : (fun t ω ↦ (if t ≤ T then hamGradY H t (X t ω) (Y t ω) (Z t ω)
          else 0).ofLp i) =
        fun t ω ↦ if t ≤ T then (GY t (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp i else 0 := by
      ext t ω; by_cases ht : t ≤ T <;> simp [ht, GY]
    rw [heq_ret]
    exact brownianIntegrable_hamOpA_coord hlip hM₀_nn hA0_bd GY hmeas hcont hbd hX_bi hY_bi hZ_bi i
  · let GZ : ℝ≥0 → PhaseSpace n d → MatrixSpace n d :=
      fun t w ↦ hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)
    have hmeas : ∀ w p, Measurable (fun t ↦ if t ≤ T then (GZ t w).ofLp p else 0) :=
      fun w p ↦ by
        have heq : (fun t ↦ if t ≤ T then (GZ t w).ofLp p else 0) = fun t ↦
            if t ≤ T then (gradient (fun z' ↦ H t (mkPhase (phaseX w) (phaseY w) z'))
              (phaseZ w)).ofLp p else 0 := by
          ext t; by_cases ht : t ≤ T <;> simp [ht, GZ, hamGradZ_apply]
        rw [heq]
        exact measurable_ite_gradient_ofLp'' (y := phaseZ w)
          (fun z' ↦ hH_meas (mkPhase (phaseX w) (phaseY w) z'))
          (fun t ht ↦ differentiable_H_z'' ((hH_cd t ht).differentiable (by norm_num)) _ _ _) p
    have hcont : ∀ t ≤ T, Continuous (GZ t) := fun t ht ↦ by
      rw [show GZ t = fun w ↦ phaseZ (hamOpA H t w) from
        funext fun w ↦ by rw [hamOpA_apply, phaseZ_mkPhase]]
      exact continuous_phaseZ''.comp (hA_cont t ht)
    have hbd : ∀ t ≤ T, ∀ w, ‖GZ t w‖ ≤ ‖hamOpA H t w‖ := fun t _ w ↦ by
      simpa [GZ, hamOpA_apply] using (norm_phase_le'' (hamOpA H t w)).2.2
    have heq_ret : (fun t ω ↦ (if t ≤ T then hamGradZ H t (X t ω) (Y t ω) (Z t ω)
          else 0).ofLp (i, j)) =
        fun t ω ↦ if t ≤ T then (GZ t (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp (i, j) else 0 := by
      ext t ω; by_cases ht : t ≤ T <;> simp [ht, GZ]
    rw [heq_ret]
    exact brownianIntegrable_hamOpA_coord hlip hM₀_nn hA0_bd GZ hmeas hcont hbd
      hX_bi hY_bi hZ_bi (i, j)
  · let GX : ℝ≥0 → PhaseSpace n d → State n :=
      fun t w ↦ -hamGradX H t (phaseX w) (phaseY w) (phaseZ w)
    have hmeas : ∀ w k, Measurable (fun t ↦ if t ≤ T then (GX t w).ofLp k else 0) :=
      fun w k ↦ by
        have heq : (fun t ↦ if t ≤ T then (GX t w).ofLp k else 0) = fun t ↦
            -(if t ≤ T then (gradient (fun x' ↦ H t (mkPhase x' (phaseY w) (phaseZ w)))
              (phaseX w)).ofLp k else 0) := by
          ext t; by_cases ht : t ≤ T <;> simp [ht, GX, hamGradX_apply]
        rw [heq]
        exact (measurable_ite_gradient_ofLp'' (y := phaseX w)
          (fun x' ↦ hH_meas (mkPhase x' (phaseY w) (phaseZ w)))
          (fun t ht ↦ differentiable_H_x'' ((hH_cd t ht).differentiable (by norm_num)) _ _ _) k).neg
    have hcont : ∀ t ≤ T, Continuous (GX t) := fun t ht ↦ by
      rw [show GX t = fun w ↦ phaseX (hamOpA H t w) from
        funext fun w ↦ by rw [hamOpA_apply, phaseX_mkPhase]]
      exact hcd_phaseX.comp (hA_cont t ht)
    have hbd : ∀ t ≤ T, ∀ w, ‖GX t w‖ ≤ ‖hamOpA H t w‖ := fun t _ w ↦ by
      simpa [GX, hamOpA_apply] using (norm_phase_le'' (hamOpA H t w)).1
    have heq_ret : (fun t ω ↦ (if t ≤ T then -hamGradX H t (X t ω) (Y t ω) (Z t ω)
          else 0).ofLp i) =
        fun t ω ↦ if t ≤ T then (GX t (mkPhase (X t ω) (Y t ω) (Z t ω))).ofLp i else 0 := by
      ext t ω; by_cases ht : t ≤ T <;> simp [ht, GX]
    rw [heq_ret]
    exact brownianIntegrable_hamOpA_coord hlip hM₀_nn hA0_bd GX hmeas hcont hbd hX_bi hY_bi hZ_bi i

end SharedPaperHelpers

/-! ### 1. Strict Convexity of the Legendre-Fenchel Cost (`L289-290`) -/

section StrictConvexity

/-- Under `SatisfiesAssu1PosMonotone` and `ContDiff ℝ 2 (H t)`, the dual fiber
`(u, v) ↦ legendreCost H t x u v` is globally strictly convex on `DualSpace n d` (`L289-290`). -/
theorem strictConvexOn_dual_legendreCost {n d : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂) (hH_cd : ContDiff ℝ 2 (H t)) (x : State n) :
    StrictConvexOn ℝ Set.univ
      (fun uv : DualSpace n d ↦ legendreCost H t x (dualY uv) (dualZ uv)) := by
  obtain ⟨hluc, hsup⟩ := isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht hH_cd x
  refine Convex.strictConvexOn_of_isLocallyUniformlyConvex ?_
  simpa only [legendreCost_apply, mkDual_eta, Convex.parametricFenchel_apply] using
    Dynamics.isLocallyUniformlyConvex_fenchelDual hluc hsup

end StrictConvexity

/-! ### 2. Converse of Theorem 2 and Full Equivalence (`L311`) -/

section Equivalence

/-- **Converse of Theorem 2 (`L311`)**: every adapted solution `(X, Y, Z)` of the stochastic
Hamiltonian system `\eqref{eq:Ham_sys}` yields an optimal control
`(uStar, vStar) = (H_y(t, X, Y, Z), H_z(t, X, Y, Z)) 1_{[0, T]}` minimizing `costFunctional`
over all admissible controls, with `controlledState hB a uStar vStar ≡ᵐ[P] X`. -/
theorem optimalControl_of_isHamiltonianSolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hΦ_cd : ContDiff ℝ 1 Φ) (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂) (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
    (hsol : IsHamiltonianSolution hB T a H Φ X Y Z) :
    let uStar : ℝ≥0 → Ω → State n :=
      fun t ω ↦ if t ≤ T then hamGradY H t (X t ω) (Y t ω) (Z t ω) else 0
    let vStar : ℝ≥0 → Ω → MatrixSpace n d :=
      fun t ω ↦ if t ≤ T then hamGradZ H t (X t ω) (Y t ω) (Z t ω) else 0
    IsOptimalControl hB T a H Φ uStar vStar ∧
      controlledState hB a uStar vStar ≡ᵐ[P] X := by
  have := hB.isProbabilityMeasure
  intro uStar vStar
  have hx_bi := hsol.itoX.brownianIntegrable_coord hc
  have hy_bi := hsol.itoY.brownianIntegrable_coord hc
  have hz_bi := hsol.brownianIntegrable_Z
  have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
  have hfib : ∀ t ≤ T, ∀ x : State n,
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) :=
    fun t ht x ↦ isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht (hH_cd t ht) x
  obtain ⟨hY_bi, hZ_bi, _⟩ :=
    brownianIntegrable_hamGrads_comp hH_cd hH_meas hfib hlip hf_assu hx_bi hy_bi hz_bi
  have hadmStar : IsAdmissibleControl ℱ P uStar vStar := by
    rw [isAdmissibleControl_iff]; exact ⟨hY_bi, hZ_bi⟩
  have hxStar_ito := isVectorMultiItoProcess_controlledState hB hc a hadmStar
  have hxStar_ind : controlledState hB a uStar vStar ≡ᵐ[P] X := by
    rw [indist_iff_forall_ae_eq hxStar_ito.ae_continuous hsol.itoX.ae_continuous]
    intro t
    have hcoord (i : Fin n) :
        (fun ω ↦ (controlledState hB a uStar vStar t ω).ofLp i) =ᵐ[P]
          fun ω ↦ (X t ω).ofLp i := by
      filter_upwards [(hsol.itoX.coord i).ae_eq t] with ω hω
      rw [hω, controlledState_ofLp]
      have hdrift_eq : (∫ s in Set.Ioc 0 t, (uStar s ω).ofLp i ∂nnvolume) =
          ∫ s in Set.Ioc 0 t, (if s ≤ T then hamGradY H s (X s ω) (Y s ω) (Z s ω)
            else 0).ofLp i ∂nnvolume := rfl
      rw [hdrift_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiff_eq : (fun s ω' ↦ if s ≤ T then (matrixCol (hamGradZ H s (X s ω') (Y s ω')
          (Z s ω')) j).ofLp i else 0) = fun s ω' ↦ (vStar s ω').ofLp (i, j) := by
        ext s ω'; by_cases hs : s ≤ T <;> simp [vStar, hs]
      simp only [apply_ite (fun v : State n ↦ v.ofLp i), PiLp.zero_apply, hdiff_eq]
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    exact WithLp.ofLp_injective 2 (funext hω)
  rw [isOptimalControl_iff]
  refine ⟨⟨hadmStar, fun u v hadm ↦ ?_⟩, hxStar_ind⟩
  have hΦ_gr := phiGrad_linear_growth hlip'.1 hlip'.2.2
  have hf_meas := measurable_ite_legendreCost_of_fib hH_cd hH_meas hfib
  obtain ⟨hrStar, htStar, hJStar⟩ := integrable_costFunctional_of_admissible hB hc T a H Φ C
    hΦ_cd hΦ_gr hf_assu hf_meas hadmStar
  obtain ⟨hr, ht, hJ⟩ := integrable_costFunctional_of_admissible hB hc T a H Φ C
    hΦ_cd hΦ_gr hf_assu hf_meas hadm
  let x := controlledState hB a u v
  let xStar := controlledState hB a uStar vStar
  let μT := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod'' (P := P) T
  have hxStar_μT : Function.uncurry xStar =ᵐ[μT] Function.uncurry X :=
    (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
      hxStar_ind |>.mono fun p hp ↦ hp p.1
  have hΔX := (isVectorMultiItoProcess_controlledState hB hc a hadm).sub hc hsol.itoX
  have hibp := hΔX.integral_inner_sub_eq hc (isCrossOrthogonalBrownian_of_indep hB hc) hsol.itoY T
  simp only [sub_self, Pi.zero_apply, inner_zero_left, integral_zero, sub_zero] at hibp
  have hibp_int := hΔX.integrable_inner_ibp hc hsol.itoY T
  have hterm_le : ∫ ω, -⟪x T ω - X T ω, Y T ω⟫_ℝ ∂P ≤
      ∫ ω, (Φ (x T ω) - Φ (xStar T ω)) ∂P := by
    have hXT : xStar T =ᵐ[P] X T := hxStar_ind.ae_eq_eval T
    have hlhs_int : Integrable (fun ω ↦ -⟪x T ω - X T ω, Y T ω⟫_ℝ) P :=
      (integrable_inner_of_memLp_two (hΔX.memLp T) (hsol.itoY.memLp T)).neg
    have hrhs_int : Integrable (fun ω ↦ Φ (x T ω) - Φ (xStar T ω)) P := ht.sub htStar
    refine integral_mono_ae hlhs_int hrhs_int ?_
    filter_upwards [hsol.terminal_ae, hXT] with ω hYT hXT_ω
    rw [hYT, hXT_ω, inner_neg_right, neg_neg, real_inner_comm]
    exact phi_inner_gradient_le_sub hΦ_cd hmono (X T ω) (x T ω)
  have hrun_le : ∫ ω, ⟪x T ω - X T ω, Y T ω⟫_ℝ ∂P ≤
      ∫ p, (legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) -
        legendreCost H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)) ∂μT := by
    rw [show (fun ω ↦ ⟪x T ω - X T ω, Y T ω⟫_ℝ) =
        fun ω ↦ ⟪(controlledState hB a u v - X) T ω, Y T ω⟫_ℝ from rfl, hibp]
    refine integral_mono_ae hibp_int (hr.sub hrStar) ?_
    filter_upwards [hT_ae, hxStar_μT] with p hpT hpX
    dsimp only [Function.uncurry, Pi.sub_apply] at hpX ⊢
    have hu_eq : uStar p.1 p.2 = hamGradY H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) :=
      ite_eq_left hpT
    have hv_eq : vStar p.1 p.2 = hamGradZ H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) :=
      ite_eq_left hpT
    simp only [hpX, hu_eq, hv_eq, ite_eq_left hpT]
    have hdiff_col : (∑ j : Fin d, ⟪matrixCol (v p.1 p.2) j - matrixCol (hamGradZ H p.1
        (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) j, matrixCol (Z p.1 p.2) j⟫_ℝ) =
        ⟪Z p.1 p.2, v p.1 p.2 - hamGradZ H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)⟫_ℝ := by
      simp_rw [← matrixCol_sub]
      rw [sum_inner_matrixCol, real_inner_comm]
    rw [hdiff_col, real_inner_comm (-hamGradX H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) _]
    exact legendreCost_inner_gradient_le_sub hpT (hH_cd p.1 hpT) hmono
      (X p.1 p.2) (x p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) (v p.1 p.2)
  have hadd := add_le_add hrun_le hterm_le
  rw [integral_neg, add_neg_cancel, integral_sub hr hrStar, integral_sub ht htStar] at hadd
  rw [hJStar, hJ]; linarith

/-- **Full equivalence and global uniqueness (`L311`)**: under `SatisfiesAssu1Lipschitz`,
`SatisfiesAssu1PosMonotone`, and `SatisfiesAssu2 (legendreCost H)`, the stochastic Hamiltonian
system and the Legendre-Fenchel optimal control problem each admit a unique solution, and an
admissible control `(u, v)` is optimal if and only if its truncated trajectory lifts to an
`IsHamiltonianSolution` `(xTrunc, Y, Z)` with `(u, v) = (H_y, H_z)(t, xTrunc, Y, Z)` a.e. -/
theorem isOptimalControl_iff_hamiltonianSystem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω)) (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hΦ_cd : ContDiff ℝ 1 Φ) (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂) (hf_assu : SatisfiesAssu2 T (legendreCost H) C) :
    (∃ (uStar : ℝ≥0 → Ω → State n) (vStar : ℝ≥0 → Ω → MatrixSpace n d),
      IsOptimalControl hB T a H Φ uStar vStar ∧
      ∀ u v, IsOptimalControl hB T a H Φ u v →
        Function.uncurry u =ᵐ[(timeMeasure T).prod P] Function.uncurry uStar ∧
        Function.uncurry v =ᵐ[(timeMeasure T).prod P] Function.uncurry vStar ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T, controlledState hB a u v t ω = controlledState hB a uStar vStar t ω)) ∧
    (∀ (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d),
      IsAdmissibleControl ℱ P u v →
      let xTrunc := controlledState hB a (fun t ω ↦ if t ≤ T then u t ω else 0)
        (fun t ω ↦ if t ≤ T then v t ω else 0)
      (IsOptimalControl hB T a H Φ u v ↔
        ∃ (Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n d),
          IsHamiltonianSolution hB T a H Φ xTrunc Y Z ∧
          Function.uncurry u =ᵐ[(timeMeasure T).prod P]
            (fun p ↦ hamGradY H p.1 (xTrunc p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) ∧
          Function.uncurry v =ᵐ[(timeMeasure T).prod P]
            fun p ↦ hamGradZ H p.1 (xTrunc p.1 p.2) (Y p.1 p.2) (Z p.1 p.2))) := by
  have := hB.isProbabilityMeasure
  have hA0_int := integrableOn_norm_sq_hamOpA_zero hH_cd hH_meas hlip hmono hf_assu
  obtain ⟨X₀, Y₀, Z₀, hsol₀, _, huniq₀⟩ := thm1_ham_sys_exists_unique hB hc hmeas T hnat
    hH_meas (fun t ht ↦ (hH_cd t ht).differentiable (by norm_num)) hA0_int hlip (Or.inl hmono)
  let u₀ : ℝ≥0 → Ω → State n :=
    fun t ω ↦ if t ≤ T then hamGradY H t (X₀ t ω) (Y₀ t ω) (Z₀ t ω) else 0
  let v₀ : ℝ≥0 → Ω → MatrixSpace n d :=
    fun t ω ↦ if t ≤ T then hamGradZ H t (X₀ t ω) (Y₀ t ω) (Z₀ t ω) else 0
  obtain ⟨hopt₀, hx₀_ind⟩ := optimalControl_of_isHamiltonianSolution hB hc T hH_cd hH_meas hΦ_cd
    hlip hmono hf_assu hsol₀
  let μT := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod'' (P := P) T
  have huniq_ctrl : ∀ u v, IsOptimalControl hB T a H Φ u v →
      Function.uncurry u =ᵐ[μT] Function.uncurry u₀ ∧
      Function.uncurry v =ᵐ[μT] Function.uncurry v₀ ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, controlledState hB a u v t ω = controlledState hB a u₀ v₀ t ω) := by
    intro u v hopt
    obtain ⟨Y, Z, _, htr_le, hsol, _, _, _, _, hu_eq, hv_eq, _, _, _⟩ :=
      thm2_optimalControl_solves_hamiltonianSystem hB hc hmeas T hnat hH_cd hH_meas hΦ_cd hlip
        hmono hf_assu hopt
    obtain ⟨hX_ind, hY_ind, hZ_ae⟩ := huniq₀ _ _ _ hsol
    have hx_μT : Function.uncurry (controlledState hB a u v) =ᵐ[μT] Function.uncurry X₀ := by
      filter_upwards [hT_ae,
        (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
          (hX_ind.and htr_le)] with p hpT ⟨h1, h2⟩
      exact (h2 p.1 hpT).symm.trans (h1 p.1)
    have hy_μT : Function.uncurry Y =ᵐ[μT] Function.uncurry Y₀ :=
      (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
        hY_ind |>.mono fun p hp ↦ hp p.1
    have hgrad_ae : ∀ᵐ p ∂μT,
        hamGradY H p.1 (controlledState hB a u v p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) =
          hamGradY H p.1 (X₀ p.1 p.2) (Y₀ p.1 p.2) (Z₀ p.1 p.2) ∧
        hamGradZ H p.1 (controlledState hB a u v p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) =
          hamGradZ H p.1 (X₀ p.1 p.2) (Y₀ p.1 p.2) (Z₀ p.1 p.2) := by
      filter_upwards [hx_μT, hy_μT, hZ_ae] with p hxp hyp hzp
      dsimp only [Function.uncurry] at hxp hyp hzp
      rw [hxp, hyp, hzp]; exact ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hT_ae, hu_eq, hgrad_ae] with p hpT hu ⟨hgY, _⟩
      dsimp only [Function.uncurry] at hu ⊢; dsimp only [u₀]; rw [ite_eq_left hpT, hu, hgY]
    · filter_upwards [hT_ae, hv_eq, hgrad_ae] with p hpT hv ⟨_, hgZ⟩
      dsimp only [Function.uncurry] at hv ⊢; dsimp only [v₀]; rw [ite_eq_left hpT, hv, hgZ]
    · filter_upwards [htr_le, hX_ind, hx₀_ind] with ω h1 h2 h3 t ht
      exact (h1 t ht).symm.trans ((h2 t).trans (h3 t).symm)
  refine ⟨⟨u₀, v₀, hopt₀, huniq_ctrl⟩, fun u v hadm ↦ ?_⟩
  intro xTrunc
  constructor
  · intro hopt
    obtain ⟨Y, Z, _, htr_le, hsol, _, _, _, _, hu_eq, hv_eq, _, _, _⟩ :=
      thm2_optimalControl_solves_hamiltonianSystem hB hc hmeas T hnat hH_cd hH_meas hΦ_cd hlip
        hmono hf_assu hopt
    have hx_μT : Function.uncurry (controlledState hB a u v) =ᵐ[μT] Function.uncurry xTrunc := by
      filter_upwards [hT_ae,
        (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
          htr_le] with p hpT hp
      exact (hp p.1 hpT).symm
    refine ⟨Y, Z, hsol, ?_, ?_⟩
    · filter_upwards [hu_eq, hx_μT] with p hu hx
      dsimp only [Function.uncurry] at hx ⊢; rwa [← hx]
    · filter_upwards [hv_eq, hx_μT] with p hv hx
      dsimp only [Function.uncurry] at hx ⊢; rwa [← hx]
  · rintro ⟨Y, Z, hsol, hu_eq, hv_eq⟩
    let u₁ : ℝ≥0 → Ω → State n :=
      fun t ω ↦ if t ≤ T then hamGradY H t (xTrunc t ω) (Y t ω) (Z t ω) else 0
    let v₁ : ℝ≥0 → Ω → MatrixSpace n d :=
      fun t ω ↦ if t ≤ T then hamGradZ H t (xTrunc t ω) (Y t ω) (Z t ω) else 0
    obtain ⟨hopt₁, _⟩ := optimalControl_of_isHamiltonianSolution hB hc T hH_cd hH_meas hΦ_cd
      hlip hmono hf_assu hsol
    have hu_μT : Function.uncurry u =ᵐ[μT] Function.uncurry u₁ := by
      filter_upwards [hT_ae, hu_eq] with p hpT hu
      dsimp only [Function.uncurry] at hu ⊢; dsimp only [u₁]; rw [ite_eq_left hpT, hu]
    have hv_μT : Function.uncurry v =ᵐ[μT] Function.uncurry v₁ := by
      filter_upwards [hT_ae, hv_eq] with p hpT hv
      dsimp only [Function.uncurry] at hv ⊢; dsimp only [v₁]; rw [ite_eq_left hpT, hv]
    obtain ⟨_, hx_le⟩ := controlledState_trunc_ae_eq_of_ae_eq hB hc T a hadm
      (isOptimalControl_iff.mp hopt₁).1 hu_μT hv_μT
    have hΦ_gr := phiGrad_linear_growth (satisfiesAssu1Lipschitz_iff.mp hlip).1
      (satisfiesAssu1Lipschitz_iff.mp hlip).2.2
    have hfib : ∀ t ≤ T, ∀ x : State n,
        Dynamics.IsLocallyUniformlyConvex
          (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
        Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) :=
      fun t ht x ↦ isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht (hH_cd t ht) x
    have hf_meas := measurable_ite_legendreCost_of_fib hH_cd hH_meas hfib
    obtain ⟨_, _, hJ⟩ := integrable_costFunctional_of_admissible hB hc T a H Φ C
      hΦ_cd hΦ_gr hf_assu hf_meas hadm
    obtain ⟨_, _, hJ₁⟩ := integrable_costFunctional_of_admissible hB hc T a H Φ C
      hΦ_cd hΦ_gr hf_assu hf_meas (isOptimalControl_iff.mp hopt₁).1
    have hcost_eq : costFunctional hB T a H Φ u v = costFunctional hB T a H Φ u₁ v₁ := by
      rw [hJ, hJ₁]
      have hx_μT : Function.uncurry (controlledState hB a u v) =ᵐ[μT]
          Function.uncurry (controlledState hB a u₁ v₁) := by
        filter_upwards [hT_ae,
          (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
            hx_le] with p hpT hp
        exact hp p.1 hpT
      have hT_eq : controlledState hB a u v T =ᵐ[P] controlledState hB a u₁ v₁ T :=
        hx_le.mono fun ω hω ↦ hω T le_rfl
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [hx_μT, hu_μT, hv_μT] with p hx hu hv
        dsimp only [Function.uncurry] at hx hu hv ⊢
        rw [hx, hu, hv]
      · exact integral_congr_ae (hT_eq.mono fun ω hω ↦ congrArg Φ hω)
    rw [isOptimalControl_iff]
    exact ⟨hadm, fun u' v' hadm' ↦ hcost_eq ▸ (isOptimalControl_iff.mp hopt₁).2 u' v' hadm'⟩

end Equivalence

end Papers.arxiv_2111_02636

end
