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
public import Papers.arxiv_2111_02636.Equivalence
public import Papers.arxiv_2111_02636.HamiltonianWellPosedness
public import Papers.arxiv_2111_02636.MainTheorems
public import Papers.arxiv_2111_02636.NumericalMethod
public import Papers.arxiv_2111_02636.StochasticMaximumPrinciple

import PaperLib.Analysis.Convex.SublevelCoercivity
import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
import PaperLib.Probability.StochasticCalculus.MonotoneFBSDE
import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 2.2 Remarks and Section 3.2 Continuous-Time Case-2 Dual Reformulation

Formalizes the remaining theoretical results from Sections 2.2 and 3.2 of `arXiv:2111.02636v2`
under standard Lean axioms:

1. **Affine-control generalization (`L541-549`)**: `affineControl_legendre_biconjugacy`
   establishes Legendre-Fenchel duality and biconjugacy for affine drift and diffusion
   coefficients `b(u) = α₁ + α₂ u` and `σ(v) = β₁ + β₂ v`.
2. **Non-monotone Hamiltonian systems (`L551-559`)**:
   * `thm2_without_monotonicity` derives an `IsHamiltonianSolution` from any optimal control
     under fiberwise local uniform convexity/superlinearity, `SatisfiesAssu1Lipschitz`, and
     `SatisfiesAssu2` without Assumption 1(ii).
   * `exists_nonunique_hamiltonianSolution_without_monotonicity` exhibits a `C²`, Lipschitz,
     strictly convex system violating monotonicity with distinct adapted solutions.
3. **Continuous-time Case-2 constrained reformulation (`L680-722`, `L771-777`)**:
   `dualPreCostFunctional`, `IsDualConstraintSatisfied`, `dualRunObjective`, weak/strong
   duality (`dualPreCostFunctional_le_costFunctional_and_eq_iff`), equivalence with
   `\eqref{eq-J-F}`, and full constrained optimal control equivalence
   (`constrainedDualOpt_iff_isOptimalControl`).

## Source correspondence

* `2021-1120-Hsys.tex`: Section 2.2 remarks (`L541-559`),
  Section 3.2 continuous-time Case-2 problem `\eqref{eq-Fyz-sys}`-`\eqref{eq-Fyz-state}` and
  `\eqref{eq-J-F}` (`L680-722`, `L771-777`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2111_02636

/-! ### 0. Private Helpers -/

section Helpers

private lemma fst_le_ae_timeMeasure_prod_r {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually <| by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.2

private lemma norm_phase_le_r {n d : ℕ} (w : PhaseSpace n d) :
    ‖phaseX w‖ ≤ ‖w‖ ∧ ‖phaseY w‖ ≤ ‖w‖ ∧ ‖phaseZ w‖ ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = ‖phaseX w‖ ^ 2 + ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by
    conv_lhs => rw [← mkPhase_eta w, norm_sq_mkPhase]
  refine ⟨?_, ?_, ?_⟩ <;> exact (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖phaseX w‖, sq_nonneg ‖phaseY w‖, sq_nonneg ‖phaseZ w‖])
    (norm_nonneg w)).2

private lemma contDiff_lin_r {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (hb : ∀ x, ‖f x‖ ≤ 1 * ‖x‖) {k : WithTop ℕ∞} : ContDiff ℝ k f :=
  (LinearMap.mkContinuous { toFun := f, map_add' := ha, map_smul' := hs } 1 hb).contDiff

private lemma cd_phaseY_r {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseY (n := n) (d := d)) :=
  contDiff_lin_r (fun w₁ w₂ ↦ by
      conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseY_mkPhase])
    (fun c w ↦ by conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseY_mkPhase])
    fun w ↦ (norm_phase_le_r w).2.1.trans (by simp)

private lemma cd_phaseZ_r {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseZ (n := n) (d := d)) :=
  contDiff_lin_r (fun w₁ w₂ ↦ by
      conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseZ_mkPhase])
    (fun c w ↦ by conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseZ_mkPhase])
    fun w ↦ (norm_phase_le_r w).2.2.trans (by simp)

private lemma toLp_pair_eq_mkPhase_r {n d : ℕ} (x : State n) (yz : DualSpace n d) :
    WithLp.toLp 2 (x, yz) = mkPhase x (dualY yz) (dualZ yz) := by
  rw [mkPhase_def]; dsimp only; rw [mkDual_eta]

private lemma dualPreFunc_eq_inner_sub_r {n d : ℕ} (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (t : ℝ≥0) (x u : State n) (v : MatrixSpace n d) (yz : DualSpace n d) :
    dualPreFunc H t x u v (dualY yz) (dualZ yz) =
      ⟪yz, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, yz)) := by
  rw [dualPreFunc_apply, ← mkDual_eta yz, inner_mkDual, dualY_mkDual, dualZ_mkDual, mkPhase_def]

private lemma dual_fiber_diff_of_luc_r {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    {x y : State n} {z : MatrixSpace n d}
    (hluc : Dynamics.IsLocallyUniformlyConvex
      (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz)))) :
    DifferentiableAt ℝ (fun y' ↦ H t (mkPhase x y' z)) y ∧
      DifferentiableAt ℝ (fun z' ↦ H t (mkPhase x y z')) z ∧
      DifferentiableAt ℝ (fun yz' : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz'))) (mkDual y z) := by
  have hd : Differentiable ℝ (fun yz' : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz'))) :=
    hluc.contDiff.differentiable (by norm_num)
  have h1 : (fun y' : State n ↦ H t (mkPhase x y' z)) =
      (fun yz' : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz'))) ∘
        (fun y' : State n ↦ dualInlCLM n d y' + mkDual 0 z) := by
    ext y'; simp [mkPhase_def, dualInlCLM_apply, ← mkDual_add]
  have h2 : (fun z' : MatrixSpace n d ↦ H t (mkPhase x y z')) =
      (fun yz' : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz'))) ∘
        (fun z' : MatrixSpace n d ↦ mkDual y 0 + dualInrCLM n d z') := by
    ext z'; simp [mkPhase_def, dualInrCLM_apply, ← mkDual_add]
  exact ⟨h1 ▸ (hd _).comp y ((dualInlCLM n d).differentiableAt.add_const _),
    h2 ▸ (hd _).comp z ((dualInrCLM n d).differentiableAt.const_add _), hd _⟩

private lemma gradient_comp_add_clm_r {E F : Type*}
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

private lemma dual_grad_legendreCost_mkDual_r {n d : ℕ} {t : ℝ≥0}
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
    rw [heq, gradient_comp_add_clm_r dualY (hg_diff _) hadj, dualInlCLM_apply, ← mkDual_add,
      zero_add, add_zero]
  have hv : gradient (fun v' ↦ legendreCost H t x u v') v = dualZ (gradient g (mkDual u v)) := by
    have heq : (fun v' : MatrixSpace n d ↦ legendreCost H t x u v') =
        fun v' ↦ g (mkDual u 0 + dualInrCLM n d v') := funext fun v' ↦ by
      simp [g, ← mkDual_add]
    have hadj : ∀ (p : DualSpace n d) (h : MatrixSpace n d),
        ⟪p, dualInrCLM n d h⟫_ℝ = ⟪dualZ p, h⟫_ℝ := fun p h ↦ by
      rw [← mkDual_eta p, dualInrCLM_apply, inner_mkDual, inner_zero_right, zero_add, dualZ_mkDual]
    rw [heq, gradient_comp_add_clm_r dualZ (hg_diff _) hadj, dualInrCLM_apply, ← mkDual_add,
      add_zero, zero_add]
  rw [hu, hv, mkDual_eta]

end Helpers

/-! ### 1. Section 2.2 Remarks: Affine Control Generalization & Non-Monotone Systems -/

section Remarks

/-- **Affine-control Legendre-Fenchel duality (`L541-549`)**: when drift and diffusion are
affine in `(u, v)` (`b(u) = α₁ + α₂ u`, `σ(v) = β₁ + β₂ v`) with surjective linear operators `α₂`
and `β₂`, the affine running cost `f_aff(u, v) = sup_{y, z} (⟪y, b(u)⟫ + ⟪z, σ(v)⟫ - H(t,x,y,z))`
equals `legendreCost H t x (b(u)) (σ(v))`, and its inverse Legendre-Fenchel transform over `(u, v)`
recovers `H(t, x, y, z)`. -/
theorem affineControl_legendre_biconjugacy {n d : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂_m : ℝ}
    (hH_cd : ContDiff ℝ 2 (H t)) (hmono : SatisfiesAssu1PosMonotone T H Φ β₂_m)
    (x : State n) (α₁ : State n) (α₂ : State n →L[ℝ] State n)
    (β₁ : MatrixSpace n d) (β₂ : MatrixSpace n d →L[ℝ] MatrixSpace n d)
    (hα₂ : Function.Surjective α₂) (hβ₂ : Function.Surjective β₂) :
    let b : State n → State n := fun u ↦ α₁ + α₂ u
    let σ : MatrixSpace n d → MatrixSpace n d := fun v ↦ β₁ + β₂ v
    let fAff : State n → MatrixSpace n d → ℝ := fun u v ↦
      sSup (Set.range fun yz : DualSpace n d ↦
        ⟪dualY yz, b u⟫_ℝ + ⟪dualZ yz, σ v⟫_ℝ - H t (mkPhase x (dualY yz) (dualZ yz)))
    (∀ u v, fAff u v = legendreCost H t x (b u) (σ v)) ∧
    (∀ y z, sSup (Set.range fun uv : DualSpace n d ↦
        ⟪y, b (dualY uv)⟫_ℝ + ⟪z, σ (dualZ uv)⟫_ℝ - fAff (dualY uv) (dualZ uv)) =
      H t (mkPhase x y z)) := by
  intro b σ fAff
  have hf_eq (u : State n) (v : MatrixSpace n d) :
      fAff u v = legendreCost H t x (b u) (σ v) := by
    rw [legendreCost_apply, Convex.parametricFenchel_apply, Dynamics.fenchelDual_apply]
    dsimp only [fAff]
    congr 1; ext r
    simp only [Set.mem_range]
    refine exists_congr fun yz ↦ ?_
    rw [← mkDual_eta yz, inner_mkDual, dualY_mkDual, dualZ_mkDual, mkPhase_def]
  refine ⟨hf_eq, fun y z ↦ ?_⟩
  have hsurj :
      Function.Surjective (fun uv : DualSpace n d ↦ mkDual (b (dualY uv)) (σ (dualZ uv))) :=
    fun p ↦ by
      obtain ⟨u, hu⟩ := hα₂ (dualY p - α₁)
      obtain ⟨v, hv⟩ := hβ₂ (dualZ p - β₁)
      refine ⟨mkDual u v, ?_⟩
      dsimp only
      rw [dualY_mkDual, dualZ_mkDual, show b u = dualY p by simp [b, hu],
        show σ v = dualZ p by simp [σ, hv], mkDual_eta]
  have heq : (Set.range fun uv : DualSpace n d ↦
      ⟪y, b (dualY uv)⟫_ℝ + ⟪z, σ (dualZ uv)⟫_ℝ - fAff (dualY uv) (dualZ uv)) =
      Set.range fun uv : DualSpace n d ↦
        extendedHamiltonian H t x (dualY uv) (dualZ uv) y z := by
    ext r; simp only [Set.mem_range]; constructor
    · rintro ⟨uv, rfl⟩
      refine ⟨mkDual (b (dualY uv)) (σ (dualZ uv)), ?_⟩
      rw [extendedHamiltonian_apply, dualY_mkDual, dualZ_mkDual, hf_eq]
    · rintro ⟨w, rfl⟩
      obtain ⟨uv, huv⟩ := hsurj w
      refine ⟨uv, ?_⟩
      have h1 := congrArg dualY huv; have h2 := congrArg dualZ huv
      rw [dualY_mkDual] at h1; rw [dualZ_mkDual] at h2
      rw [extendedHamiltonian_apply, hf_eq, h1, h2]
  rw [heq]
  have hinv := (extendedHamiltonian_sup_eq_hamiltonian ht hH_cd hmono x y z).1
  rw [hinv, Dynamics.fenchelDual_apply]
  congr 1; ext r; simp only [Set.mem_range]
  refine exists_congr fun uv ↦ ?_
  rw [extendedHamiltonian_apply, legendreCost_apply, mkDual_eta, ← mkDual_eta uv,
    inner_mkDual, dualY_mkDual, dualZ_mkDual, real_inner_comm (dualY uv) y,
    real_inner_comm (dualZ uv) z]

/-- **Section 2.2 Remark on non-monotone Hamiltonian systems (`L551-557`)**: whenever dual fibers
of `H` are locally uniformly convex and superlinear, `H` and `Φ` satisfy `SatisfiesAssu1Lipschitz`,
and `legendreCost H` satisfies `SatisfiesAssu2`, any optimal control `(uStar, vStar)` produces an
adapted solution `(xTrunc, yStar, zStar)` of `IsHamiltonianSolution` even without Assumption 1(ii).
-/
theorem thm2_without_monotonicity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω)) (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ C : ℝ}
    (hH_cd : ∀ t ≤ T, ContDiff ℝ 2 (H t)) (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hH_fib : ∀ t ≤ T, ∀ x : State n,
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))))
    (hΦ_cd : ContDiff ℝ 1 Φ) (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hf_assu : SatisfiesAssu2 T (legendreCost H) C)
    {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n d}
    (hopt : IsOptimalControl hB T a H Φ uStar vStar) :
    let xTrunc := controlledState hB a (fun t ω ↦ if t ≤ T then uStar t ω else 0)
      (fun t ω ↦ if t ≤ T then vStar t ω else 0)
    ∃ (yStar : ℝ≥0 → Ω → State n) (zStar : ℝ≥0 → Ω → MatrixSpace n d),
      IsHamiltonianSolution hB T a H Φ xTrunc yStar zStar := by
  have := hB.isProbabilityMeasure
  intro xTrunc
  let xStar := controlledState hB a uStar vStar
  have hadm := (isOptimalControl_iff.mp hopt).1
  obtain ⟨hadmT, _, htrunc_le⟩ := controlledState_trunc_indist hB hc T a hadm
  have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
  have hΦ_growth := phiGrad_linear_growth hlip'.1 hlip'.2.2
  let g := fun t x u v ↦ if t ≤ T then legendreCost H t x u v else 0
  have hg_assu : SatisfiesAssu2 T g C := by
    have ha := satisfiesAssu2_iff.mp hf_assu; rw [satisfiesAssu2_iff]
    refine ⟨ha.1, fun t ht ↦ ?_, fun t ht x u v ↦ ?_, fun t ht x u v ↦ ?_,
      fun t ht x u v ↦ ?_, fun t ht ↦ ?_⟩ <;>
      · dsimp only [g]; simp only [ite_eq_left ht]
        first | exact ha.2.1 t ht | exact ha.2.2.1 t ht x u v | exact ha.2.2.2.1 t ht x u v |
          exact ha.2.2.2.2.1 t ht x u v | exact ha.2.2.2.2.2 t ht
  have hg_meas : ∀ x u v, Measurable (fun t ↦ g t x u v) :=
    measurable_ite_legendreCost_of_fib hH_cd hH_meas hH_fib
  have hcost_eq (u v) : costFunctionalOf hB T a g Φ u v = costFunctional hB T a H Φ u v := by
    rw [costFunctionalOf_apply, costFunctional_apply]
    exact integral_congr_ae (.of_forall fun ω ↦ congrArg (· + _)
      (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ite_eq_left ht.2))
  have hopt_g : IsOptimalControlOf hB T a g Φ uStar vStar := by
    rw [isOptimalControl_iff] at hopt
    rw [isOptimalControlOf_iff]
    exact ⟨hopt.1, fun u v ha ↦ by rw [hcost_eq, hcost_eq]; exact hopt.2 u v ha⟩
  obtain ⟨yStar, zStar, hy_ito, hz_bi, _, hy_T, _, hy_stat, hz_stat, _⟩ :=
    stochasticMaximumPrinciple_linear hB hc hmeas T hnat hg_assu hg_meas hΦ_cd hΦ_growth hopt_g
  let μT := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod_r (P := P) T
  have hx_ae_μT : Function.uncurry xTrunc =ᵐ[μT] Function.uncurry xStar :=
    (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
      htrunc_le |>.and hT_ae |>.mono fun p ⟨hpω, hpT⟩ ↦ hpω p.1 hpT
  have hx_T_eq : xTrunc T =ᵐ[P] xStar T := htrunc_le.mono fun ω hω ↦ hω T le_rfl
  have henv_ae : ∀ᵐ p ∂μT,
      uStar p.1 p.2 = hamGradY H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) ∧
      vStar p.1 p.2 = hamGradZ H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) ∧
      hamGradX H p.1 (xStar p.1 p.2) (yStar p.1 p.2) (zStar p.1 p.2) =
        -gradient (fun x' ↦ legendreCost H p.1 x' (uStar p.1 p.2) (vStar p.1 p.2))
          (xStar p.1 p.2) := by
    filter_upwards [hT_ae, hy_stat, hz_stat] with p hpT hy hz
    let t := p.1; let x := xStar t p.2; let u := uStar t p.2; let v := vStar t p.2
    let y := yStar t p.2; let z := zStar t p.2
    let Ht : State n × DualSpace n d → ℝ := fun xp ↦ H t (WithLp.toLp 2 xp)
    have hHt_cd : ContDiff ℝ 2 Ht := (hH_cd t hpT).comp ((WithLp.linearEquiv 2 ℝ
      (State n × DualSpace n d)).symm.toLinearMap.toContinuousLinearMap).contDiff
    have hfib := hH_fib t hpT
    have hgrad_f : gradient (fun uv : DualSpace n d ↦ Convex.parametricFenchel Ht (x, uv))
        (mkDual u v) = mkDual y z := by
      rw [show (fun uv : DualSpace n d ↦ Convex.parametricFenchel Ht (x, uv)) =
          fun uv ↦ legendreCost H t x (dualY uv) (dualZ uv) from
        funext fun uv ↦ by rw [legendreCost_apply, mkDual_eta],
        dual_grad_legendreCost_mkDual_r (hH_cd t hpT) hfib x u v]
      have hy_g : gradient (fun u' ↦ legendreCost H t x u' v) u = y := by
        have heq : (fun u' ↦ g t x u' v) = fun u' ↦ legendreCost H t x u' v :=
          funext fun u' ↦ by dsimp only [g, t]; rw [ite_eq_left hpT]
        rw [← heq]; exact hy.symm
      have hz_g : gradient (fun v' ↦ legendreCost H t x u v') v = z := by
        have heq : (fun v' ↦ g t x u v') = fun v' ↦ legendreCost H t x u v' :=
          funext fun v' ↦ by dsimp only [g, t]; rw [ite_eq_left hpT]
        rw [← heq]; exact hz.symm
      rw [hy_g, hz_g]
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
    exact ⟨hcomp.1, hcomp.2, by rw [hHx, hfst]⟩
  have hxT_ito := isVectorMultiItoProcess_controlledState hB hc a hadmT
  have hxT_bi := hxT_ito.brownianIntegrable_coord hc
  have hy_bi := hy_ito.brownianIntegrable_coord hc
  obtain ⟨hbi_Y, hbi_Z', hbi_X⟩ :=
    brownianIntegrable_hamGrads_comp hH_cd hH_meas hH_fib hlip hf_assu hxT_bi hy_bi hz_bi
  have hbi_Z : ∀ j : Fin d, ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
      (if t ≤ T then matrixCol (hamGradZ H t (xTrunc t ω) (yStar t ω) (zStar t ω)) j
        else 0).ofLp i) := fun j i ↦ by
    have heq : (fun t ω ↦ (if t ≤ T then matrixCol (hamGradZ H t (xTrunc t ω) (yStar t ω)
        (zStar t ω)) j else 0).ofLp i) =
        fun t ω ↦ (if t ≤ T then hamGradZ H t (xTrunc t ω) (yStar t ω) (zStar t ω)
          else 0).ofLp (i, j) := by
      ext t ω; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]; exact hbi_Z' i j
  have hX_ham : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      xTrunc (fun _ ↦ a)
      (fun t ω ↦ if t ≤ T then hamGradY H t (xTrunc t ω) (yStar t ω) (zStar t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ H t (xTrunc t ω) (yStar t ω)
        (zStar t ω)) j else 0) := by
    have hxT_ite : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        xTrunc (fun _ ↦ a) (fun t ω ↦ if t ≤ T then uStar t ω else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (vStar t ω) j else 0) := by
      rwa [show (fun j t ω ↦ if t ≤ T then matrixCol (vStar t ω) j else 0) =
          fun j t ω ↦ matrixCol (if t ≤ T then vStar t ω else 0) j from by
        ext j t ω i; by_cases ht : t ≤ T <;> simp [ht]]
    refine hxT_ite.congr_ite_drift_diff hc hbi_Y hbi_Z ?_ fun j ↦ ?_
    · filter_upwards [hT_ae, hx_ae_μT, henv_ae] with p hpT hxp ⟨hu, _, _⟩
      dsimp only [Function.uncurry] at hxp ⊢; rw [ite_eq_left hpT, ite_eq_left hpT, hxp, hu]
    · filter_upwards [hT_ae, hx_ae_μT, henv_ae] with p hpT hxp ⟨_, hv, _⟩
      dsimp only [Function.uncurry] at hxp ⊢; rw [ite_eq_left hpT, ite_eq_left hpT, hxp, hv]
  have hY_ham : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      yStar (yStar 0)
      (fun t ω ↦ if t ≤ T then -hamGradX H t (xTrunc t ω) (yStar t ω) (zStar t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (zStar t ω) j else 0) := by
    have hZ_bi' : ∀ j : Fin d, ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then matrixCol (zStar t ω) j else 0).ofLp i) := fun j i ↦ by
      have heq : (fun t ω ↦ (if t ≤ T then matrixCol (zStar t ω) j else 0).ofLp i) =
          fun t ω ↦ if t ≤ T then (zStar t ω).ofLp (i, j) else 0 := by
        ext t ω; by_cases ht : t ≤ T <;> simp [ht]
      rw [heq]; exact (hz_bi i j).ite_le_const T
    refine hy_ito.congr_ite_drift_diff hc hbi_X hZ_bi' ?_ fun _ ↦ EventuallyEq.rfl
    filter_upwards [hT_ae, hx_ae_μT, henv_ae] with p hpT hxp ⟨_, _, hHx⟩
    dsimp only [Function.uncurry] at hxp ⊢
    have hgx : gradient (fun x' ↦ g p.1 x' (uStar p.1 p.2) (vStar p.1 p.2)) (xStar p.1 p.2) =
        gradient (fun x' ↦ legendreCost H p.1 x' (uStar p.1 p.2) (vStar p.1 p.2))
          (xStar p.1 p.2) := by
      have heq : (fun x' ↦ g p.1 x' (uStar p.1 p.2) (vStar p.1 p.2)) =
          fun x' ↦ legendreCost H p.1 x' (uStar p.1 p.2) (vStar p.1 p.2) :=
        funext fun _ ↦ by simp [g, hpT]
      rw [heq]
    rw [ite_eq_left hpT, ite_eq_left hpT, hxp, hgx, hHx, neg_neg]
  have hy_T' : yStar T =ᵐ[P] fun ω ↦ -phiGrad Φ (xTrunc T ω) := by
    filter_upwards [hy_T, hx_T_eq] with ω h1 h2; rw [h1, h2]
  exact ⟨yStar, zStar, (isHamiltonianSolution_iff).mpr ⟨hX_ham, hY_ham, hy_T', hz_bi⟩⟩

/-- **Non-uniqueness without monotonicity (`L558-559`)**: on `PhaseSpace 1 1` with `T = 1` and
`a = 0`, the quadratic Hamiltonian $H(t, x, y, z) = \frac{1}{2}\|y\|^2 + \frac{1}{2}\|z\|^2$ and
terminal cost $\Phi(x) = -\frac{1}{2}\|x\|^2$ are $C^2$, globally Lipschitz in $A$ and $\Phi_x$,
strictly convex in $(y, z)$, and satisfy `SatisfiesAssu2` for `legendreCost H`, yet violate
monotonicity and admit distinct `IsHamiltonianSolution` triples (`c = 0` vs `c = 1` on
`piGluedWienerProcess (Fin 1)`). -/
theorem exists_nonunique_hamiltonianSolution_without_monotonicity :
    let Ω := Fin 1 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 1)
    let B : Fin 1 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 1)
    let hm : ∀ t, StronglyMeasurable (fun ω (j : Fin 1) ↦ B j t ω) := fun t ↦
      (Measurable.of_eval fun j ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply j)).stronglyMeasurable
    let ℱ := Filtration.natural (fun u ω (j : Fin 1) ↦ B j u ω) hm
    let hB : IsFilteredIndepPreBrownian ℱ B P :=
      isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
    let H : ℝ≥0 → PhaseSpace 1 1 → ℝ :=
      fun _ w ↦ (1 / 2 : ℝ) * ‖phaseY w‖ ^ 2 + (1 / 2 : ℝ) * ‖phaseZ w‖ ^ 2
    let Φ : State 1 → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
    Nontrivial Ω ∧
      (∀ t : ℝ≥0, ContDiff ℝ 2 (H t)) ∧
      (∀ t x, StrictConvexOn ℝ Set.univ (fun yz : DualSpace 1 1 ↦ H t (WithLp.toLp 2 (x, yz)))) ∧
      SatisfiesAssu1Lipschitz 1 H Φ 1 ∧
      SatisfiesAssu2 1 (legendreCost H) 1 ∧
      (∀ β₂, ¬ SatisfiesAssu1PosMonotone 1 H Φ β₂) ∧
      (∀ β₂, ¬ SatisfiesAssu1NegMonotone 1 H Φ β₂) ∧
      ∃ (X₀ X₁ Y₀ Y₁ : ℝ≥0 → Ω → State 1) (Z₀ Z₁ : ℝ≥0 → Ω → MatrixSpace 1 1),
        IsHamiltonianSolution hB 1 0 H Φ X₀ Y₀ Z₀ ∧
        IsHamiltonianSolution hB 1 0 H Φ X₁ Y₁ Z₁ ∧
        ¬ (X₀ ≡ᵐ[P] X₁) ∧ ¬ (Y₀ ≡ᵐ[P] Y₁) := by
  intro Ω P B hm ℱ hB H Φ
  have hP : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) := fun j ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  have hH_yz (t : ℝ≥0) (x : State 1) (yz : DualSpace 1 1) :
      H t (WithLp.toLp 2 (x, yz)) = (1 / 2 : ℝ) * ‖yz‖ ^ 2 := by
    rw [toLp_pair_eq_mkPhase_r]
    dsimp only [H]
    rw [phaseY_mkPhase, phaseZ_mkPhase, ← mul_add, ← norm_sq_mkDual, mkDual_eta]
  have hgradX (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) : hamGradX H t x y z = 0 := by
    rw [hamGradX_apply, show (fun x' : State 1 ↦ H t (mkPhase x' y z)) =
        fun _ ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 from funext fun _ ↦ by
      dsimp only [H]; rw [phaseY_mkPhase, phaseZ_mkPhase], gradient_fun_const]
  have hgradY (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) : hamGradY H t x y z = y := by
    rw [hamGradY_apply, show (fun y' : State 1 ↦ H t (mkPhase x y' z)) =
        fun y' ↦ (1 : ℝ) / 2 * ‖y'‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 from funext fun y' ↦ by
      dsimp only [H]; rw [phaseY_mkPhase, phaseZ_mkPhase], TauCeti.gradient_mul_norm_sq_add]
    simp
  have hgradZ (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) : hamGradZ H t x y z = z := by
    rw [hamGradZ_apply, show (fun z' : MatrixSpace 1 1 ↦ H t (mkPhase x y z')) =
        fun z' ↦ (1 : ℝ) / 2 * ‖z'‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 from funext fun z' ↦ by
      dsimp only [H]; rw [phaseY_mkPhase, phaseZ_mkPhase]; ring, TauCeti.gradient_mul_norm_sq_add]
    simp
  have hA_eq (t : ℝ≥0) (w : PhaseSpace 1 1) : hamOpA H t w = mkPhase 0 (phaseY w) (phaseZ w) := by
    rw [hamOpA_apply, hgradX, hgradY, hgradZ, neg_zero]
  have hphi_grad (x : State 1) : phiGrad Φ x = -x := by
    rw [phiGrad_apply, show Φ = fun x' : State 1 ↦ (-1 : ℝ) / 2 * ‖x'‖ ^ 2 + 0 from funext fun x' ↦
      by simp [Φ]; ring, TauCeti.gradient_mul_norm_sq_add]; simp
  have hcd (t : ℝ≥0) : ContDiff ℝ 2 (H t) :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseY_r)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseZ_r))
  have hsc (t : ℝ≥0) (x : State 1) :
      StrictConvexOn ℝ Set.univ (fun yz : DualSpace 1 1 ↦ H t (WithLp.toLp 2 (x, yz))) := by
    rw [show (fun yz : DualSpace 1 1 ↦ H t (WithLp.toLp 2 (x, yz))) =
        fun yz ↦ (1 / 2 : ℝ) * ‖yz‖ ^ 2 from funext (hH_yz t x)]
    refine ⟨convex_univ, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
    simpa only [smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm a (1 / 2 : ℝ),
      mul_left_comm b (1 / 2 : ℝ)] using
      mul_lt_mul_of_pos_left (Convex.strictConvexOn_univ_norm_sq.2 hp hq hpq ha hb hab)
        (by norm_num : (0 : ℝ) < 1 / 2)
  have hlip : SatisfiesAssu1Lipschitz 1 H Φ 1 := by
    rw [satisfiesAssu1Lipschitz_iff]
    refine ⟨one_pos, fun t _ w w' ↦ ?_, fun x x' ↦ ?_⟩
    · rw [hA_eq, hA_eq, ← mkPhase_sub, one_mul,
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_mkPhase]
      conv_rhs => rw [← mkPhase_eta w, ← mkPhase_eta w', ← mkPhase_sub, norm_sq_mkPhase]
      simp
    · rw [hphi_grad, hphi_grad, neg_sub_neg, norm_sub_rev, one_mul]
  have hf_eq (t : ℝ≥0) (x u : State 1) (v : MatrixSpace 1 1) :
      legendreCost H t x u v = (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    let g : DualSpace 1 1 → ℝ := fun yz ↦ H t (WithLp.toLp 2 (x, yz))
    have hg_eq : g = fun yz ↦ (1 / 2 : ℝ) * ‖yz‖ ^ 2 := funext (hH_yz t x)
    have hg_cd : ContDiff ℝ 2 g := hg_eq ▸ contDiff_const.mul (contDiff_norm_sq ℝ)
    have hgrad_id (r : DualSpace 1 1) : gradient g r = r := by
      rw [hg_eq, show (fun yz : DualSpace 1 1 ↦ (1 / 2 : ℝ) * ‖yz‖ ^ 2) =
          fun yz ↦ (1 : ℝ) / 2 * ‖yz‖ ^ 2 + 0 from by ext; ring,
        TauCeti.gradient_mul_norm_sq_add]; simp
    have hmono : ∀ p q : DualSpace 1 1,
        (1 : ℝ) * ‖p - q‖ ^ 2 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ := fun p q ↦ by
      rw [hgrad_id, hgrad_id, real_inner_self_eq_norm_sq, one_mul]
    have hluc := Convex.isLocallyUniformlyConvex_of_strongMono_gradient hg_cd one_pos hmono
    rw [legendreCost_apply, Convex.parametricFenchel_apply,
      Dynamics.fenchelDual_eq_of_gradient_eq hluc (hgrad_id (mkDual u v))]
    change ⟪mkDual u v, mkDual u v⟫_ℝ - g (mkDual u v) = _
    simp_rw [hg_eq, real_inner_self_eq_norm_sq, norm_sq_mkDual]; ring
  have hassu2 : SatisfiesAssu2 1 (legendreCost H) 1 := by
    rw [satisfiesAssu2_iff, show legendreCost H =
        fun _ _ u v ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 from by
      ext t x u v; exact hf_eq t x u v]
    have hgr {κ : Type} [Fintype κ] (u : EuclideanSpace ℝ κ) (c : ℝ) :
        ‖gradient (fun u' : EuclideanSpace ℝ κ ↦ (1 / 2 : ℝ) * ‖u'‖ ^ 2 + c) u‖ = ‖u‖ := by
      rw [show (1 / 2 : ℝ) = (1 : ℝ) / 2 by norm_num, TauCeti.gradient_mul_norm_sq_add, one_smul]
    refine ⟨one_pos, fun _ _ ↦ ?_, fun _ _ x u v ↦ ?_, fun _ _ x u v ↦ ?_,
      fun _ _ x u v ↦ ?_, fun _ _ ↦ by simp⟩
    · exact (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseY_r)).add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseZ_r))
    · rw [gradient_fun_const, norm_zero]; positivity
    · rw [show (fun u' : State 1 ↦ (1 / 2 : ℝ) * ‖u'‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) =
          fun u' ↦ (1 / 2 : ℝ) * ‖u'‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 from rfl, hgr]
      linarith [norm_nonneg x, norm_nonneg v]
    · rw [show (fun v' : MatrixSpace 1 1 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v'‖ ^ 2) =
          fun v' ↦ (1 / 2 : ℝ) * ‖v'‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 from by ext; ring, hgr]
      linarith [norm_nonneg x, norm_nonneg u]
  have hno_pos : ∀ β₂, ¬ SatisfiesAssu1PosMonotone 1 H Φ β₂ := by
    intro β₂ hpos; rw [satisfiesAssu1PosMonotone_iff] at hpos
    let x₁ : State 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have h1 := hpos.2.1 0 bot_le (mkPhase x₁ 0 0) 0
    rw [← mkPhase_zero] at h1
    simp only [hA_eq, phaseY_mkPhase, phaseZ_mkPhase, sub_self, inner_zero_left, ← mkPhase_sub,
      sub_zero, norm_sq_mkPhase, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at h1
    have hnorm : 0 < ‖x₁‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [x₁]
    nlinarith [hpos.1]
  have hno_neg : ∀ β₂, ¬ SatisfiesAssu1NegMonotone 1 H Φ β₂ := by
    intro β₂ hneg; rw [satisfiesAssu1NegMonotone_iff] at hneg
    let y₁ : State 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have h1 := hneg.2.1 0 bot_le (mkPhase 0 y₁ 0) 0
    rw [← mkPhase_zero] at h1
    simp only [hA_eq, phaseY_mkPhase, phaseZ_mkPhase, ← mkPhase_sub, sub_zero, zero_add, add_zero,
      real_inner_self_eq_norm_sq, norm_sq_mkPhase, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h1
    have hnorm : 0 < ‖y₁‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [y₁]
    nlinarith [hneg.1]
  let mkSol (c : State 1) : (ℝ≥0 → Ω → State 1) × (ℝ≥0 → Ω → State 1) ×
      (ℝ≥0 → Ω → MatrixSpace 1 1) :=
    (fun t _ ↦ (min (t : ℝ) 1) • c, fun _ _ ↦ c, 0)
  have hsol_of (c : State 1) :
      IsHamiltonianSolution hB 1 0 H Φ (mkSol c).1 (mkSol c).2.1 (mkSol c).2.2 := by
    have hbi0 : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
      brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    have hito0 := (hB.coord_isFilteredPreBrownianReal 0).itoIntegral_zero_indist (hc 0)
    have hbi_c (i : Fin 1) : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦
        if t ≤ 1 then c.ofLp i else 0) := by
      have hpred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ if t ≤ 1 then c.ofLp i else 0) :=
        ((Measurable.ite measurableSet_Iic measurable_const measurable_const).comp
          ℱ.measurable_fst_predictable).stronglyMeasurable
      refine ⟨hpred, fun S ↦ MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
        |c.ofLp i| (.of_forall fun ⟨t, _⟩ ↦ by
          dsimp only [Function.uncurry]; split_ifs <;> simp [abs_nonneg])⟩
    rw [isHamiltonianSolution_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, .of_forall fun ω ↦ ?_, fun _ _ ↦ hbi0⟩
    · rw [isMultiItoProcess_iff]
      have hcont : Continuous (fun t : ℝ≥0 ↦ ((min (t : ℝ) 1) • c).ofLp i) :=
        ((NNReal.continuous_coe.min continuous_const).mul continuous_const)
      refine ⟨stronglyMeasurable_const, memLp_const _,
        StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
          (fun _ ↦ hcont), .of_forall (fun _ ↦ hcont), fun _ ↦ memLp_const _, ?_,
        fun j ↦ by
          rw [show (fun s ω ↦ (if s ≤ (1 : ℝ≥0) then
              matrixCol (hamGradZ H s ((mkSol c).1 s ω) ((mkSol c).2.1 s ω)
                ((mkSol c).2.2 s ω)) j else 0).ofLp i) = 0 from by
            ext s ω; by_cases hs : s ≤ 1 <;> simp [hs, hgradZ, mkSol]]
          exact hbi0,
        fun t ↦ ?_⟩
      · simpa only [hgradY, apply_ite (fun v : State 1 ↦ v.ofLp i), PiLp.zero_apply] using hbi_c i
      · filter_upwards [hito0.ae_eq_eval t] with ω h0
        rw [Fin.sum_univ_one]
        have hdiff0 : (fun s ω' ↦ (if s ≤ (1 : ℝ≥0) then
            matrixCol (hamGradZ H s ((mkSol c).1 s ω') ((mkSol c).2.1 s ω')
              ((mkSol c).2.2 s ω')) 0 else 0).ofLp i) = 0 := by
          ext s ω'; by_cases hs : s ≤ 1 <;> simp [hs, hgradZ, mkSol]
        rw [hdiff0, h0]
        simp only [Pi.zero_apply, add_zero, mkSol, PiLp.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, hgradY]
        have hint : (∫ s in Set.Ioc 0 t, (if s ≤ 1 then c else 0).ofLp i ∂nnvolume) =
            min (t : ℝ) 1 * c.ofLp i := by
          have heq : (fun s : ℝ≥0 ↦ (if s ≤ (1 : ℝ≥0) then c else 0).ofLp i) =
              (Set.Iic (1 : ℝ≥0)).indicator (fun _ ↦ c.ofLp i) := by
            ext s; by_cases hs : s ≤ 1 <;> simp [hs]
          rw [heq, setIntegral_indicator measurableSet_Iic,
            show Set.Ioc 0 t ∩ Set.Iic (1 : ℝ≥0) = Set.Ioc 0 (min t 1) from by
              ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]; tauto,
            setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
          rw [smul_eq_mul, NNReal.coe_min, NNReal.coe_one]
        rw [hint, zero_add]
    · rw [isMultiItoProcess_iff]
      refine ⟨by dsimp only [mkSol]; exact stronglyMeasurable_const,
        by dsimp only [mkSol]; exact memLp_const _,
        MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
          (fun _ ↦ by dsimp only [mkSol]; exact stronglyMeasurable_const)
          (fun _ ↦ by dsimp only [mkSol]; exact continuous_const),
        .of_forall (fun _ ↦ by dsimp only [mkSol]; exact continuous_const),
        fun _ ↦ by dsimp only [mkSol]; exact memLp_const _, ?_,
        fun j ↦ by
          rw [show (fun s ω ↦ (if s ≤ (1 : ℝ≥0) then
              matrixCol ((mkSol c).2.2 s ω) j else 0).ofLp i) = 0 from by
            ext s ω; by_cases hs : s ≤ 1 <;> simp [hs, mkSol]]
          exact hbi0,
        fun t ↦ ?_⟩
      · rw [show (fun s ω ↦ (if s ≤ (1 : ℝ≥0) then -hamGradX H s ((mkSol c).1 s ω)
            ((mkSol c).2.1 s ω) ((mkSol c).2.2 s ω) else 0).ofLp i) = 0 from by
          ext s ω; by_cases hs : s ≤ 1 <;> simp [hs, hgradX]]
        exact hbi0
      · filter_upwards [hito0.ae_eq_eval t] with ω h0
        rw [Fin.sum_univ_one]
        have hdiff0 : (fun s ω' ↦ (if s ≤ (1 : ℝ≥0) then
            matrixCol ((mkSol c).2.2 s ω') 0 else 0).ofLp i) = 0 := by
          ext s ω'; by_cases hs : s ≤ 1 <;> simp [hs, mkSol]
        rw [hdiff0, h0]
        simp [mkSol, hgradX]
    · simp [mkSol, hphi_grad]
  let c₁ : State 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  refine ⟨inferInstance, hcd, hsc, hlip, hassu2, hno_pos, hno_neg,
    (mkSol 0).1, (mkSol c₁).1, (mkSol 0).2.1, (mkSol c₁).2.1, (mkSol 0).2.2, (mkSol c₁).2.2,
    hsol_of 0, hsol_of c₁, fun hX ↦ ?_, fun hY ↦ ?_⟩
  · obtain ⟨ω, hω⟩ := (hX.ae_eq_eval 1).exists
    have h0 := congrArg (fun v : State 1 ↦ v.ofLp 0) hω
    simp [mkSol, c₁] at h0
  · obtain ⟨ω, hω⟩ := (hY.ae_eq_eval 0).exists
    have h0 := congrArg (fun v : State 1 ↦ v.ofLp 0) hω
    simp [mkSol, c₁] at h0

end Remarks

/-! ### 2. Continuous-Time Case-2 Reformulation (`\eqref{eq-Fyz-sys}`-`\eqref{eq-J-F}`) -/

section ContinuousCase2

/-- Continuous-time Case-2 pre-dual cost functional
$\mathbb{E}\bigl[\int_0^T F(t, x_t, u_t, v_t, y_t, z_t)\,dt + \Phi(x_T)\bigr]$
(`\eqref{eq-Fyz-sys}`, `\eqref{eq-J-solution-F}`). -/
def dualPreCostFunctional
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (u y : ℝ≥0 → Ω → State n) (v z : ℝ≥0 → Ω → MatrixSpace n d) : ℝ :=
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    dualPreFunc H t (controlledState hB a u v t ω) (u t ω) (v t ω) (y t ω) (z t ω) ∂nnvolume) +
    Φ (controlledState hB a u v T ω)) ∂P

theorem dualPreCostFunctional_def
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ) :
    dualPreCostFunctional hB T a H Φ = fun u y v z ↦
      ∫ ω, ((∫ t in Set.Ioc 0 T,
        dualPreFunc H t (controlledState hB a u v t ω) (u t ω) (v t ω) (y t ω) (z t ω) ∂nnvolume) +
        Φ (controlledState hB a u v T ω)) ∂P := by rfl

theorem dualPreCostFunctional_apply
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (u y : ℝ≥0 → Ω → State n) (v z : ℝ≥0 → Ω → MatrixSpace n d) :
    dualPreCostFunctional hB T a H Φ u y v z =
      ∫ ω, ((∫ t in Set.Ioc 0 T,
        dualPreFunc H t (controlledState hB a u v t ω) (u t ω) (v t ω) (y t ω) (z t ω) ∂nnvolume) +
        Φ (controlledState hB a u v T ω)) ∂P := by rfl

/-- Alternative continuous-time Case-2 dual objective
$\mathbb{E}\bigl[\int_0^T F(t, x_t, u_t, v_t, y_t, z_t)\,dt\bigr]$ (`\eqref{eq-J-F}`,
`L771-777`). -/
def dualRunObjective
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (u y : ℝ≥0 → Ω → State n) (v z : ℝ≥0 → Ω → MatrixSpace n d) : ℝ :=
  ∫ ω, (∫ t in Set.Ioc 0 T,
    dualPreFunc H t (controlledState hB a u v t ω) (u t ω) (v t ω) (y t ω) (z t ω) ∂nnvolume) ∂P

theorem dualRunObjective_apply
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (u y : ℝ≥0 → Ω → State n) (v z : ℝ≥0 → Ω → MatrixSpace n d) :
    dualRunObjective hB T a H u y v z =
      ∫ ω, (∫ t in Set.Ioc 0 T,
        dualPreFunc H t (controlledState hB a u v t ω) (u t ω) (v t ω) (y t ω) (z t ω)
          ∂nnvolume) ∂P := by rfl

/-- Continuous-time state-constraint predicate `\eqref{eq-Fy-zero}` / `\eqref{eq-Fyz-state}`:
$F_y = 0$ and $F_z = 0$ `((timeMeasure T).prod P)`-a.e. -/
def IsDualConstraintSatisfied
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (u y : ℝ≥0 → Ω → State n) (v z : ℝ≥0 → Ω → MatrixSpace n d) : Prop :=
  ∀ᵐ p ∂((timeMeasure T).prod P),
    dualPreFunc_gradY H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
      (y p.1 p.2) (z p.1 p.2) = 0 ∧
    dualPreFunc_gradZ H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
      (y p.1 p.2) (z p.1 p.2) = 0

@[simp] theorem isDualConstraintSatisfied_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (u y : ℝ≥0 → Ω → State n) (v z : ℝ≥0 → Ω → MatrixSpace n d) :
    IsDualConstraintSatisfied hB T a H u y v z ↔
      ∀ᵐ p ∂((timeMeasure T).prod P),
        dualPreFunc_gradY H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
          (y p.1 p.2) (z p.1 p.2) = 0 ∧
        dualPreFunc_gradZ H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
          (y p.1 p.2) (z p.1 p.2) = 0 := Iff.rfl

/-- **Continuous-time Case-2 weak duality and constraint characterization
(`\eqref{eq-Fyz-sys}`-`\eqref{eq-Fyz-state}`, `\eqref{eq-J-F}`)**:
1. Globally `dualPreCostFunctional ≤ costFunctional`, with equality iff `IsDualConstraintSatisfied`.
2. `IsDualConstraintSatisfied` holds iff `(y_t, z_t)` maximizes `dualPreFunc` pointwise a.e.,
   and iff `(y, z)` globally maximizes `dualRunObjective` (`\eqref{eq-J-F}`). -/
theorem dualPreCostFunctional_le_costFunctional_and_eq_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (u y : ℝ≥0 → Ω → State n) (v z : ℝ≥0 → Ω → MatrixSpace n d)
    (hfib : ∀ᵐ p ∂((timeMeasure T).prod P),
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦
        H p.1 (WithLp.toLp 2 (controlledState hB a u v p.1 p.2, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦
        H p.1 (WithLp.toLp 2 (controlledState hB a u v p.1 p.2, yz))))
    (hint_F : Integrable (fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1
      (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2) (z p.1 p.2))
      ((timeMeasure T).prod P))
    (hint_f : Integrable (fun p : ℝ≥0 × Ω ↦ legendreCost H p.1
      (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2))
      ((timeMeasure T).prod P))
    (hint_Φ : Integrable (fun ω ↦ Φ (controlledState hB a u v T ω)) P) :
    dualPreCostFunctional hB T a H Φ u y v z ≤ costFunctional hB T a H Φ u v ∧
    (dualPreCostFunctional hB T a H Φ u y v z = costFunctional hB T a H Φ u v ↔
      IsDualConstraintSatisfied hB T a H u y v z) ∧
    (IsDualConstraintSatisfied hB T a H u y v z ↔
      ∀ᵐ p ∂((timeMeasure T).prod P), IsMaxOn (fun yz : DualSpace n d ↦
        dualPreFunc H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
          (dualY yz) (dualZ yz)) Set.univ (mkDual (y p.1 p.2) (z p.1 p.2))) ∧
    dualRunObjective hB T a H u y v z ≤
      ∫ p, legendreCost H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
        ∂((timeMeasure T).prod P) ∧
    (dualRunObjective hB T a H u y v z =
      ∫ p, legendreCost H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
        ∂((timeMeasure T).prod P) ↔ IsDualConstraintSatisfied hB T a H u y v z) := by
  let x := controlledState hB a u v
  let μT := (timeMeasure T).prod P
  have hpt_le : ∀ᵐ p ∂μT, dualPreFunc H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2)
      (y p.1 p.2) (z p.1 p.2) ≤ legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) := by
    filter_upwards [hfib] with p ⟨hluc, hsup⟩
    have hle := Dynamics.inner_le_add_fenchelDual hluc hsup (mkDual (y p.1 p.2) (z p.1 p.2))
      (mkDual (u p.1 p.2) (v p.1 p.2))
    rw [legendreCost_apply, Convex.parametricFenchel_apply]
    rw [dualPreFunc_apply, inner_mkDual] at *
    linarith [show H p.1 (WithLp.toLp 2 (x p.1 p.2, mkDual (y p.1 p.2) (z p.1 p.2))) =
      H p.1 (mkPhase (x p.1 p.2) (y p.1 p.2) (z p.1 p.2)) from by rw [mkPhase_def]]
  have hF_ω : Integrable (fun ω ↦ ∫ t in Set.Ioc 0 T,
      dualPreFunc H t (x t ω) (u t ω) (v t ω) (y t ω) (z t ω) ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hint_F.integral_prod_right
  have hf_ω : Integrable (fun ω ↦ ∫ t in Set.Ioc 0 T,
      legendreCost H t (x t ω) (u t ω) (v t ω) ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hint_f.integral_prod_right
  have hint_F' : Integrable (fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1 (x p.1 p.2) (u p.1 p.2)
      (v p.1 p.2) (y p.1 p.2) (z p.1 p.2)) ((nnvolume.restrict (Set.Ioc 0 T)).prod P) := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hint_F
  have hint_f' : Integrable (fun p : ℝ≥0 × Ω ↦ legendreCost H p.1 (x p.1 p.2) (u p.1 p.2)
      (v p.1 p.2)) ((nnvolume.restrict (Set.Ioc 0 T)).prod P) := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hint_f
  have hJ_run : dualRunObjective hB T a H u y v z =
      ∫ p, dualPreFunc H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2) (z p.1 p.2) ∂μT := by
    dsimp only [x, μT]; rw [dualRunObjective_apply, timeMeasure_eq_nnvolume_restrict]
    exact (integral_prod_symm _ hint_F').symm
  have hJ_F : dualPreCostFunctional hB T a H Φ u y v z =
      (∫ p, dualPreFunc H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2) (z p.1 p.2) ∂μT) +
        ∫ ω, Φ (x T ω) ∂P := by
    rw [dualPreCostFunctional_apply, integral_add hF_ω hint_Φ]
    change dualRunObjective hB T a H u y v z + ∫ ω, Φ (x T ω) ∂P = _
    rw [hJ_run]
  have hJ_f : costFunctional hB T a H Φ u v =
      (∫ p, legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) ∂μT) +
        ∫ ω, Φ (x T ω) ∂P := by
    rw [costFunctional_apply, integral_add hf_ω hint_Φ]; congr 1
    dsimp only [x, μT]; rw [timeMeasure_eq_nnvolume_restrict]
    exact (integral_prod_symm _ hint_f').symm
  have hle_int : ∫ p, dualPreFunc H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2)
      (z p.1 p.2) ∂μT ≤ ∫ p, legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) ∂μT :=
    integral_mono_ae hint_F hint_f hpt_le
  have hmax_iff : IsDualConstraintSatisfied hB T a H u y v z ↔
      ∀ᵐ p ∂μT, IsMaxOn (fun yz : DualSpace n d ↦ dualPreFunc H p.1 (x p.1 p.2)
        (u p.1 p.2) (v p.1 p.2) (dualY yz) (dualZ yz)) Set.univ
        (mkDual (y p.1 p.2) (z p.1 p.2)) := by
    constructor <;> intro h <;> filter_upwards [hfib, h] with p ⟨hluc, _⟩ hp
    · obtain ⟨hdy, hdz, hcd⟩ := dual_fiber_diff_of_luc_r hluc
      have hgrad_yz : gradient (fun yz' : DualSpace n d ↦
          H p.1 (WithLp.toLp 2 (x p.1 p.2, yz'))) (mkDual (y p.1 p.2) (z p.1 p.2)) =
          mkDual (u p.1 p.2) (v p.1 p.2) := by
        have hsp := hamGradYZ_mkDual (H := H) (t := p.1) (x := x p.1 p.2)
          (y := y p.1 p.2) (z := z p.1 p.2) hcd
        rw [hamGradYZ_apply] at hsp
        rw [dualPreFunc_gradY_eq hdy, sub_eq_zero] at hp
        rw [dualPreFunc_gradZ_eq hdz, sub_eq_zero] at hp
        rw [hsp, ← hp.1, ← hp.2]
      have hmx := (Convex.isMaxOn_inner_sub_iff_gradient_eq hluc _ _).mpr hgrad_yz
      simp_rw [dualPreFunc_eq_inner_sub_r]; exact hmx
    · obtain ⟨hdy, hdz, hcd⟩ := dual_fiber_diff_of_luc_r hluc
      simp_rw [dualPreFunc_eq_inner_sub_r] at hp
      have hgrad_yz := (Convex.isMaxOn_inner_sub_iff_gradient_eq hluc _ _).mp hp
      have hsp := hamGradYZ_mkDual (H := H) (t := p.1) (x := x p.1 p.2)
        (y := y p.1 p.2) (z := z p.1 p.2) hcd
      rw [hamGradYZ_apply] at hsp
      have hcomp := (dual_eq_iff _ _).mp (hsp.symm.trans hgrad_yz)
      simp only [dualY_mkDual, dualZ_mkDual] at hcomp
      rw [dualPreFunc_gradY_eq hdy, dualPreFunc_gradZ_eq hdz, hcomp.1, hcomp.2, sub_self, sub_self]
      exact ⟨rfl, rfl⟩
  have heq_int : (∫ p, dualPreFunc H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2)
      (z p.1 p.2) ∂μT = ∫ p, legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) ∂μT) ↔
      IsDualConstraintSatisfied hB T a H u y v z := by
    have hdiff_nonneg : ∀ᵐ p ∂μT, 0 ≤ legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) -
        dualPreFunc H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2) (z p.1 p.2) :=
      hpt_le.mono fun _ h ↦ sub_nonneg.mpr h
    rw [eq_comm, ← sub_eq_zero, ← integral_sub hint_f hint_F,
      integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hint_f.sub hint_F), hmax_iff]
    constructor <;> intro h <;> filter_upwards [hfib, h] with p ⟨hluc, hsup⟩ hp
    · have heq : ⟪mkDual (y p.1 p.2) (z p.1 p.2), mkDual (u p.1 p.2) (v p.1 p.2)⟫_ℝ -
          H p.1 (WithLp.toLp 2 (x p.1 p.2, mkDual (y p.1 p.2) (z p.1 p.2))) =
          Dynamics.fenchelDual (fun yz : DualSpace n d ↦
            H p.1 (WithLp.toLp 2 (x p.1 p.2, yz))) (mkDual (u p.1 p.2) (v p.1 p.2)) := by
        have hF : dualPreFunc H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2) (z p.1 p.2) =
            legendreCost H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) := (sub_eq_zero.mp hp).symm
        rw [dualPreFunc_apply, ← inner_mkDual, legendreCost_apply, Convex.parametricFenchel_apply]
          at hF
        simpa only [mkPhase_def] using hF
      have hmx := (Convex.inner_sub_eq_fenchelDual_iff_isMaxOn hluc hsup _ _).mp heq
      simp_rw [dualPreFunc_eq_inner_sub_r]; exact hmx
    · simp_rw [dualPreFunc_eq_inner_sub_r] at hp
      have heq := (Convex.inner_sub_eq_fenchelDual_iff_isMaxOn hluc hsup _ _).mpr hp
      dsimp only [Pi.zero_apply]
      rw [legendreCost_apply, Convex.parametricFenchel_apply, ← heq, inner_mkDual,
        dualPreFunc_apply, show WithLp.toLp 2 (x p.1 p.2, mkDual (y p.1 p.2) (z p.1 p.2)) =
        mkPhase (x p.1 p.2) (y p.1 p.2) (z p.1 p.2) from by rw [mkPhase_def], sub_self]
  refine ⟨by rw [hJ_F, hJ_f]; linarith, ?_, hmax_iff, hJ_run ▸ hle_int, hJ_run ▸ heq_int⟩
  rw [hJ_F, hJ_f, add_right_cancel_iff]; exact heq_int

/-- **Equivalence between constrained Case-2 optimal control and unconstrained optimal control
(`\eqref{eq-Fyz-sys}`-`\eqref{eq-Fyz-state}`)**: under `hH_cd`, `hH_meas`, `hΦ_cd`, `hlip`,
`hmono`, and `hf_assu`, an admissible control `(uStar, vStar)` minimizes `costFunctional` iff
there exist dual processes `(yStar, zStar)` satisfying `IsDualConstraintSatisfied` (with
integrable `dualPreFunc`) that minimize `dualPreCostFunctional` over all constrained pairs
`(u, v, y, z)`. -/
theorem constrainedDualOpt_iff_isOptimalControl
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
    (hadmStar : IsAdmissibleControl ℱ P uStar vStar) :
    IsOptimalControl hB T a H Φ uStar vStar ↔
      ∃ (yStar : ℝ≥0 → Ω → State n) (zStar : ℝ≥0 → Ω → MatrixSpace n d),
        Integrable (fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1
          (controlledState hB a uStar vStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)
          (yStar p.1 p.2) (zStar p.1 p.2)) ((timeMeasure T).prod P) ∧
        IsDualConstraintSatisfied hB T a H uStar yStar vStar zStar ∧
        ∀ (u y : ℝ≥0 → Ω → State n) (v z : ℝ≥0 → Ω → MatrixSpace n d),
          IsAdmissibleControl ℱ P u v →
          Integrable (fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1
            (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2) (z p.1 p.2))
            ((timeMeasure T).prod P) →
          IsDualConstraintSatisfied hB T a H u y v z →
          dualPreCostFunctional hB T a H Φ uStar yStar vStar zStar ≤
            dualPreCostFunctional hB T a H Φ u y v z := by
  have := hB.isProbabilityMeasure
  let μT := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod_r (P := P) T
  have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
  have hΦ_gr := phiGrad_linear_growth hlip'.1 hlip'.2.2
  have hfib : ∀ t ≤ T, ∀ x : State n,
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) :=
    fun t ht x ↦ isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone hmono ht (hH_cd t ht) x
  have hf_meas := measurable_ite_legendreCost_of_fib hH_cd hH_meas hfib
  have hdual_eq {u y : ℝ≥0 → Ω → State n} {v z : ℝ≥0 → Ω → MatrixSpace n d}
      (hadm : IsAdmissibleControl ℱ P u v)
      (hint_F : Integrable (fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1
        (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2) (z p.1 p.2)) μT)
      (hcon : IsDualConstraintSatisfied hB T a H u y v z) :
      dualPreCostFunctional hB T a H Φ u y v z = costFunctional hB T a H Φ u v := by
    obtain ⟨_, _, _⟩ := integrable_costFunctional_of_admissible hB hc T a H Φ C hΦ_cd hΦ_gr hf_assu
      hf_meas hadm
    have hfib_ae : ∀ᵐ p ∂μT,
        Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦
          H p.1 (WithLp.toLp 2 (controlledState hB a u v p.1 p.2, yz))) ∧
        Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦
          H p.1 (WithLp.toLp 2 (controlledState hB a u v p.1 p.2, yz))) :=
      hT_ae.mono fun p hpT ↦ hfib p.1 hpT _
    exact (dualPreCostFunctional_le_costFunctional_and_eq_iff hB T a H Φ u y v z hfib_ae hint_F
      (by assumption) (by assumption)).2.1.mpr hcon
  constructor
  · intro hopt
    obtain ⟨yStar, zStar, _, hF_int, _, hJ_eq, _, hcon, _, _, _⟩ :=
      prop3_dualPreFunc_reformulation hB hc hmeas T hnat hH_cd hH_meas hΦ_cd hlip hmono hf_assu
        hopt
    refine ⟨yStar, zStar, hF_int, hcon, fun u y v z hadm hint_F hcon' ↦ ?_⟩
    rw [dualPreCostFunctional_apply, ← hJ_eq, hdual_eq hadm hint_F hcon']
    exact (isOptimalControl_iff.mp hopt).2 u v hadm
  · rintro ⟨yStar, zStar, hF_int, hconStar, hmin⟩
    rw [isOptimalControl_iff]
    refine ⟨hadmStar, fun u v hadm ↦ ?_⟩
    rw [← hdual_eq hadmStar hF_int hconStar]
    let invPair : ℝ≥0 → Ω → DualSpace n d := fun t ω ↦
      Convex.parametricLegendreInv (fun xp : State n × DualSpace n d ↦ H t (WithLp.toLp 2 xp))
        (controlledState hB a u v t ω, mkDual (u t ω) (v t ω))
    let y : ℝ≥0 → Ω → State n := fun t ω ↦ dualY (invPair t ω)
    let z : ℝ≥0 → Ω → MatrixSpace n d := fun t ω ↦ dualZ (invPair t ω)
    obtain ⟨hf_int, _, _⟩ := integrable_costFunctional_of_admissible hB hc T a H Φ C hΦ_cd hΦ_gr
      hf_assu hf_meas hadm
    have hpt_eq : ∀ᵐ p ∂μT,
        dualPreFunc H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
          (y p.1 p.2) (z p.1 p.2) =
          legendreCost H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2) ∧
        dualPreFunc_gradY H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
          (y p.1 p.2) (z p.1 p.2) = 0 ∧
        dualPreFunc_gradZ H p.1 (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2)
          (y p.1 p.2) (z p.1 p.2) = 0 := by
      filter_upwards [hT_ae] with p hpT
      let xp := controlledState hB a u v p.1 p.2
      let up := u p.1 p.2; let vp := v p.1 p.2
      obtain ⟨hluc, hsup⟩ := hfib p.1 hpT xp
      obtain ⟨hdy, hdz, hcd⟩ := dual_fiber_diff_of_luc_r hluc
      have hgrad_inv : gradient (fun yz : DualSpace n d ↦
          H p.1 (WithLp.toLp 2 (xp, yz))) (invPair p.1 p.2) = mkDual up vp := by
        dsimp only [invPair]; rw [Convex.parametricLegendreInv_apply]
        exact Dynamics.gradient_legendreInv hluc hsup (mkDual up vp)
      have heq_f := (Convex.inner_sub_eq_fenchelDual_iff_gradient_eq
        hluc hsup (invPair p.1 p.2) (mkDual up vp)).mpr hgrad_inv
      have hF_eq : dualPreFunc H p.1 xp up vp (y p.1 p.2) (z p.1 p.2) =
          legendreCost H p.1 xp up vp := by
        rw [dualPreFunc_apply, legendreCost_apply, Convex.parametricFenchel_apply, ← heq_f,
          ← inner_mkDual, mkDual_eta, toLp_pair_eq_mkPhase_r]
      have hsp := hamGradYZ_mkDual (H := H) (t := p.1) (x := xp) (y := y p.1 p.2) (z := z p.1 p.2)
        (by simpa only [mkDual_eta] using hcd)
      rw [hamGradYZ_apply, mkDual_eta] at hsp
      have hcomp := (dual_eq_iff _ _).mp (hsp.symm.trans hgrad_inv)
      simp only [dualY_mkDual, dualZ_mkDual] at hcomp
      rw [dualPreFunc_gradY_eq hdy, dualPreFunc_gradZ_eq hdz, hcomp.1, hcomp.2, sub_self, sub_self]
      exact ⟨hF_eq, rfl, rfl⟩
    have hint_F' : Integrable (fun p : ℝ≥0 × Ω ↦ dualPreFunc H p.1
        (controlledState hB a u v p.1 p.2) (u p.1 p.2) (v p.1 p.2) (y p.1 p.2) (z p.1 p.2))
        μT := hf_int.congr (hpt_eq.mono fun _ h ↦ h.1.symm)
    have hcon' : IsDualConstraintSatisfied hB T a H u y v z :=
      hpt_eq.mono fun _ h ↦ ⟨h.2.1, h.2.2⟩
    exact (hmin u y v z hadm hint_F' hcon').trans_eq (hdual_eq hadm hint_F' hcon')

end ContinuousCase2

end Papers.arxiv_2111_02636

end
