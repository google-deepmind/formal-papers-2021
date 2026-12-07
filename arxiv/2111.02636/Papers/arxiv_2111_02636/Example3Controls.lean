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
public import Papers.arxiv_2111_02636.Examples
public import Papers.arxiv_2111_02636.NumericalMethod
public import TauCeti.Probability.Process.Filtration.NullAugmentation

import Papers.arxiv_2111_02636.RemarksAndDualCase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 4.3 Optimal Control and Algorithm 2 Stationarity for Example 3 (`L1106-1143`)

Formalizes the softmax Lipschitz bound, Assumption 1(i) and Assumption 2 verifications,
non-monotone Theorem 2 optimal-control reduction, and Algorithm 2 Case-2 stationarity
characterizations for Example 3 (`L1106-1143`) of `arXiv:2111.02636v2` under standard Lean
axioms.

## Main declarations

* `norm_ex3Softmax_sub_le`: global $1$-Lipschitz bound for `ex3Softmax`.
* `satisfiesAssu1Lipschitz_ex3H`: Assumption 1(i) with Lipschitz constant `4`.
* `satisfiesAssu2_legendreCost_ex3H`: Assumption 2 with growth constant `Real.log n + 2`.
* `ex3_optimalControl_solves_hamiltonianSystem`: non-monotone optimal-control reduction.
* `ex3_dualPreFunc_stationarity_iff` and `ex3_case2Loss_stationarity`: pointwise and discrete
  Algorithm 2 Case-2 stationarity characterizations.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02636

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 0. Private Helpers -/

section Helpers

private def coordCLM_ec3 {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ where
  toFun x := x.ofLp i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ)

private lemma coordCLM_ec3_apply {ι : Type*} (i : ι) (x : EuclideanSpace ℝ ι) :
    coordCLM_ec3 i x = x.ofLp i := rfl

private lemma norm_phase_le_ec3 {n d : ℕ} (w : PhaseSpace n d) :
    ‖phaseX w‖ ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = ‖phaseX w‖ ^ 2 + ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by
    conv_lhs => rw [← mkPhase_eta w, norm_sq_mkPhase]
  exact (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖phaseX w‖, sq_nonneg ‖phaseY w‖, sq_nonneg ‖phaseZ w‖])
    (norm_nonneg w)).2

private lemma cd_phaseX_ec3 {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseX (n := n) (d := d)) :=
  (LinearMap.mkContinuous
    { toFun := phaseX (n := n) (d := d)
      map_add' := fun w₁ w₂ ↦ by
        conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseX_mkPhase]
      map_smul' := fun c w ↦ by
        dsimp only [RingHom.id_apply]
        conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseX_mkPhase] } 1
    fun w ↦ (norm_phase_le_ec3 w).trans (by simp)).contDiff

private lemma dualPreFunc_eq_inner_sub_ec3 {n d : ℕ} (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (t : ℝ≥0) (x u : State n) (v : MatrixSpace n d) (yz : DualSpace n d) :
    dualPreFunc H t x u v (dualY yz) (dualZ yz) =
      ⟪yz, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, yz)) := by
  rw [dualPreFunc_apply, ← mkDual_eta yz, inner_mkDual, dualY_mkDual, dualZ_mkDual, mkPhase_def]

private lemma dual_fiber_diff_of_luc_ec3 {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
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

private lemma gradient_comp_add_clm_ec3 {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g' : F → ℝ} {c : F} {L : E →L[ℝ] F} (proj : F → E) {y : E}
    (hg' : DifferentiableAt ℝ g' (c + L y)) (h_adj : ∀ u' h, ⟪u', L h⟫_ℝ = ⟪proj u', h⟫_ℝ) :
    gradient (fun y' ↦ g' (c + L y')) y = proj (gradient g' (c + L y)) := by
  have hfd := hg'.hasGradientAt.hasFDerivAt.comp y (L.hasFDerivAt.const_add c)
  have hgr : HasGradientAt (fun y' ↦ g' (c + L y')) (proj (gradient g' (c + L y))) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, h_adj]
  exact hgr.gradient

private lemma dual_grad_legendreCost_mkDual_ec3 {n d : ℕ} {t : ℝ≥0}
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
    rw [heq, gradient_comp_add_clm_ec3 dualY (hg_diff _) hadj, dualInlCLM_apply, ← mkDual_add,
      zero_add, add_zero]
  have hv : gradient (fun v' ↦ legendreCost H t x u v') v = dualZ (gradient g (mkDual u v)) := by
    have heq : (fun v' : MatrixSpace n d ↦ legendreCost H t x u v') =
        fun v' ↦ g (mkDual u 0 + dualInrCLM n d v') := funext fun v' ↦ by
      simp [g, ← mkDual_add]
    have hadj : ∀ (p : DualSpace n d) (h : MatrixSpace n d),
        ⟪p, dualInrCLM n d h⟫_ℝ = ⟪dualZ p, h⟫_ℝ := fun p h ↦ by
      rw [← mkDual_eta p, dualInrCLM_apply, inner_mkDual, inner_zero_right, zero_add, dualZ_mkDual]
    rw [heq, gradient_comp_add_clm_ec3 dualZ (hg_diff _) hadj, dualInrCLM_apply, ← mkDual_add,
      add_zero, zero_add]
  rw [hu, hv, mkDual_eta]

end Helpers

/-! ### 1. Example 3: Softmax Lipschitz, Assumption 2, and Case-2 Stationarity (`L1106-1143`) -/

section Example3Controls

/-- Global $1$-Lipschitz bound for `ex3Softmax` on `State n` (`[NeZero n]`):
`‖ex3Softmax y₁ - ex3Softmax y₂‖ ≤ ‖y₁ - y₂‖`. -/
theorem norm_ex3Softmax_sub_le {n : ℕ} [NeZero n] (y₁ y₂ : State n) :
    ‖ex3Softmax y₁ - ex3Softmax y₂‖ ≤ ‖y₁ - y₂‖ := by
  have hS_pos (y : State n) : 0 < ∑ j : Fin n, Real.exp (y.ofLp j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (y.ofLp j)) Finset.univ_nonempty
  let eCLM (i : Fin n) : State n := EuclideanSpace.single i (1 : ℝ)
  have hexp_fd (y : State n) (i : Fin n) :
      HasFDerivAt (Real.exp ∘ coordCLM_ec3 i)
        (Real.exp (y.ofLp i) • coordCLM_ec3 i) y :=
    HasDerivAt.comp_hasFDerivAt y (Real.hasDerivAt_exp ((coordCLM_ec3 i) y))
      (coordCLM_ec3 i).hasFDerivAt
  have hS_fd (y : State n) :
      HasFDerivAt (fun y' : State n ↦ ∑ j : Fin n, Real.exp (y'.ofLp j))
        (∑ j : Fin n, Real.exp (y.ofLp j) • coordCLM_ec3 j) y :=
    HasFDerivAt.fun_sum fun j _ ↦ hexp_fd y j
  have hofLp_sum (c : Fin n → State n) (k : Fin n) :
      (∑ i : Fin n, c i).ofLp k = ∑ i : Fin n, (c i).ofLp k := by
    suffices ∀ s : Finset (Fin n), (∑ i ∈ s, c i).ofLp k = ∑ i ∈ s, (c i).ofLp k from this _
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert hi, ih]
  have hsm_eq : ex3Softmax (n := n) = fun y ↦
      ∑ i : Fin n, ((ex3Softmax y).ofLp i) • eCLM i := by
    ext y k; rw [hofLp_sum]
    rw [Finset.sum_eq_single k
      (fun i _ hik ↦ by simp [eCLM, hik.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [eCLM]
  have hdiff_pt (y : State n) : DifferentiableAt ℝ (ex3Softmax (n := n)) y ∧
      ‖fderiv ℝ (ex3Softmax (n := n)) y‖ ≤ 1 := by
    let S := ∑ j : Fin n, Real.exp (y.ofLp j)
    have hS : 0 < S := hS_pos y
    let Df_coord (i : Fin n) : State n →L[ℝ] ℝ :=
      (ex3Softmax y).ofLp i • (coordCLM_ec3 i -
        ∑ j : Fin n, (ex3Softmax y).ofLp j • coordCLM_ec3 j)
    have hcoord_fd (i : Fin n) :
        HasFDerivAt (fun y' : State n ↦ (ex3Softmax y').ofLp i) (Df_coord i) y := by
      have hinv := (hasDerivAt_inv hS.ne').comp_hasFDerivAt y (hS_fd y)
      have hmul := HasFDerivAt.mul (hexp_fd y i) hinv
      have hcongr : (fun y' : State n ↦ (ex3Softmax y').ofLp i) =
          (Real.exp ∘ coordCLM_ec3 i) *
            (fun y' : State n ↦ (∑ j : Fin n, Real.exp (y'.ofLp j))⁻¹) :=
        funext fun y' ↦ by rw [ex3Softmax_ofLp, div_eq_mul_inv]; rfl
      refine (hcongr ▸ hmul).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      dsimp only [Df_coord, Function.comp_apply]
      simp only [add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
        coordCLM_ec3_apply, smul_eq_mul, ex3Softmax_ofLp]
      have heq_s : (∑ j : Fin n, Real.exp (y.ofLp j) / S * h.ofLp j) =
          (∑ j : Fin n, Real.exp (y.ofLp j) * h.ofLp j) / S := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq_s]
      change Real.exp (y.ofLp i) * (-(S ^ 2)⁻¹ * ∑ j : Fin n, Real.exp (y.ofLp j) * h.ofLp j) +
          S⁻¹ * (Real.exp (y.ofLp i) * h.ofLp i) =
        Real.exp (y.ofLp i) / S * (h.ofLp i - (∑ j : Fin n, Real.exp (y.ofLp j) * h.ofLp j) / S)
      simp only [div_eq_mul_inv, sq, mul_inv]; ring
    let Df : State n →L[ℝ] State n :=
      ∑ i : Fin n, (Df_coord i).smulRight (eCLM i)
    have hfd : HasFDerivAt (ex3Softmax (n := n)) Df y := by
      rw [hsm_eq]; exact HasFDerivAt.fun_sum fun i _ ↦ (hcoord_fd i).smul_const (eCLM i)
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    let p := fun i : Fin n ↦ (ex3Softmax y).ofLp i
    let m : ℝ := ∑ j : Fin n, p j * h.ofLp j
    have hp_nn (i : Fin n) : 0 ≤ p i := by
      dsimp only [p]; rw [ex3Softmax_ofLp]; exact div_nonneg (Real.exp_pos _).le hS.le
    have hp_sum : ∑ i : Fin n, p i = 1 := by
      simp only [p, ex3Softmax_ofLp, ← Finset.sum_div]; exact div_self hS.ne'
    have hp_le1 (i : Fin n) : p i ≤ 1 := by
      simpa only [hp_sum] using Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ i)
    have hDf_apply (k : Fin n) : (Df h).ofLp k = p k * (h.ofLp k - m) := by
      simp only [Df, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      rw [hofLp_sum, Finset.sum_eq_single k
        (fun i _ hik ↦ by simp [eCLM, hik.symm])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [eCLM, Df_coord, p, m, coordCLM_ec3_apply]
    simp_rw [hDf_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    have h1 : (∑ i : Fin n, p i ^ 2 * (h.ofLp i - m) ^ 2) ≤
        ∑ i : Fin n, p i * (h.ofLp i - m) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (by nlinarith [hp_nn i, hp_le1 i]) (sq_nonneg _)
    have h2 : (∑ i : Fin n, p i * (h.ofLp i - m) ^ 2) =
        (∑ i : Fin n, p i * h.ofLp i ^ 2) - m ^ 2 := by
      have hid : (∑ i : Fin n, p i * (h.ofLp i - m) ^ 2) =
          (∑ i : Fin n, p i * h.ofLp i ^ 2) - 2 * m * (∑ i : Fin n, p i * h.ofLp i) +
            m ^ 2 * (∑ i : Fin n, p i) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hid, hp_sum]; change (∑ i, p i * h.ofLp i ^ 2) - 2 * m * m + m ^ 2 * 1 = _; ring
    have h3 : (∑ i : Fin n, p i * h.ofLp i ^ 2) ≤ ∑ i : Fin n, h.ofLp i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hp_le1 i)
    linarith [sq_nonneg m]
  exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ (hdiff_pt y).1)
    (fun y _ ↦ (hdiff_pt y).2) (Set.mem_univ y₂) (Set.mem_univ y₁)).trans
    (by rw [one_mul, norm_sub_rev])

/-- Assumption 1(i) (`SatisfiesAssu1Lipschitz`) holds for `ex3H` and `ex3Phi` for every `[NeZero n]`
with explicit Lipschitz constant `4`. -/
theorem satisfiesAssu1Lipschitz_ex3H (n : ℕ) [NeZero n] (T : ℝ≥0) :
    SatisfiesAssu1Lipschitz T (ex3H (n := n)) ex3Phi 4 := by
  rw [satisfiesAssu1Lipschitz_iff]
  refine ⟨by norm_num, fun t _ w w' ↦ ?_, fun x x' ↦ ?_⟩
  · have hA (u : PhaseSpace n n) : hamOpA ex3H t u = mkPhase
        (-((2 / 5 : ℝ) • phaseX u + diagVec (phaseZ u)))
        (ex3Softmax (phaseY u) + phaseY u) ((2 : ℝ) • phaseZ u + diagMatrix (phaseX u)) := by
      rw [hamOpA_apply, hamGradX_ex3H, hamGradY_ex3H, hamGradZ_ex3H]
    have hdiagVec (z : MatrixSpace n n) : ‖diagVec z‖ ≤ ‖z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [diagVec_ofLp] using Finset.single_le_sum
          (f := fun j : Fin n ↦ ‖z.ofLp (i, j)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hdiagMat (x : State n) : ‖diagMatrix x‖ = ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_diagMatrix x)
    have hsq : ‖hamOpA ex3H t w - hamOpA ex3H t w'‖ ^ 2 ≤ (4 * ‖w - w'‖) ^ 2 := by
      rw [hA w, hA w', ← mkPhase_sub, norm_sq_mkPhase]
      have hX_bd : ‖-((2 / 5 : ℝ) • phaseX w + diagVec (phaseZ w)) -
          -((2 / 5 : ℝ) • phaseX w' + diagVec (phaseZ w'))‖ ≤
          (2 / 5 : ℝ) * ‖phaseX w - phaseX w'‖ + ‖phaseZ w - phaseZ w'‖ := by
        rw [show -((2 / 5 : ℝ) • phaseX w + diagVec (phaseZ w)) -
            -((2 / 5 : ℝ) • phaseX w' + diagVec (phaseZ w')) =
            -((2 / 5 : ℝ) • (phaseX w - phaseX w') + diagVec (phaseZ w - phaseZ w')) by
              ext i; simp; ring, norm_neg]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hdiagVec _))
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hY_bd : ‖(ex3Softmax (phaseY w) + phaseY w) -
          (ex3Softmax (phaseY w') + phaseY w')‖ ≤ 2 * ‖phaseY w - phaseY w'‖ := by
        rw [show (ex3Softmax (phaseY w) + phaseY w) - (ex3Softmax (phaseY w') + phaseY w') =
            (ex3Softmax (phaseY w) - ex3Softmax (phaseY w')) + (phaseY w - phaseY w') by abel]
        linarith [norm_add_le (ex3Softmax (phaseY w) - ex3Softmax (phaseY w'))
          (phaseY w - phaseY w'), norm_ex3Softmax_sub_le (phaseY w) (phaseY w')]
      have hZ_bd : ‖((2 : ℝ) • phaseZ w + diagMatrix (phaseX w)) -
          ((2 : ℝ) • phaseZ w' + diagMatrix (phaseX w'))‖ ≤
          2 * ‖phaseZ w - phaseZ w'‖ + ‖phaseX w - phaseX w'‖ := by
        rw [show ((2 : ℝ) • phaseZ w + diagMatrix (phaseX w)) -
            ((2 : ℝ) • phaseZ w' + diagMatrix (phaseX w')) =
            (2 : ℝ) • (phaseZ w - phaseZ w') + diagMatrix (phaseX w - phaseX w') by
              ext ⟨i, j⟩; by_cases hij : i = j <;> simp [hij] <;> ring]
        refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (hdiagMat _)))
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hX_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hX_bd
      have hY_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hY_bd
      have hZ_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hZ_bd
      conv_rhs => rw [← mkPhase_eta w, ← mkPhase_eta w', ← mkPhase_sub, mul_pow, norm_sq_mkPhase]
      nlinarith [sq_nonneg (‖phaseX w - phaseX w'‖ - ‖phaseZ w - phaseZ w'‖),
        sq_nonneg ‖phaseX w - phaseX w'‖, sq_nonneg ‖phaseY w - phaseY w'‖,
        sq_nonneg ‖phaseZ w - phaseZ w'‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · rw [phiGrad_ex3Phi, phiGrad_ex3Phi]; nlinarith [norm_nonneg (x - x')]

/-- Assumption 2 (`SatisfiesAssu2`) holds for `legendreCost ex3H` for every `[NeZero n]` with
explicit linear-growth constant `Real.log n + 2`. -/
theorem satisfiesAssu2_legendreCost_ex3H (n : ℕ) [NeZero n] (T : ℝ≥0) :
    SatisfiesAssu2 T (legendreCost (n := n) ex3H) (Real.log n + 2) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
  have hC_pos : 0 < Real.log (n : ℝ) + 2 := by linarith
  let Ht : State n × DualSpace n n → ℝ := fun xp ↦ ex3H 0 (WithLp.toLp 2 xp)
  have hHt_cd : ContDiff ℝ 2 Ht := (contDiff_ex3H n 0).comp ((WithLp.linearEquiv 2 ℝ
    (State n × DualSpace n n)).symm.toLinearMap.toContinuousLinearMap).contDiff
  have hfib (x : State n) := isLocallyUniformlyConvex_and_isSuperlinear_ex3H (n := n) 0 x
  have hf_eq_t (t : ℝ≥0) (x u : State n) (v : MatrixSpace n n) :
      legendreCost (n := n) ex3H t x u v = Convex.parametricFenchel Ht (x, mkDual u v) := by
    rw [legendreCost_apply, Convex.parametricFenchel_apply, Convex.parametricFenchel_apply]
    congr 1; funext yz; dsimp only [Ht]
    have hmk : WithLp.toLp 2 (x, mkDual (dualY yz) (dualZ yz)) =
        mkPhase x (dualY yz) (dualZ yz) := by rw [mkPhase_def]
    rw [← mkDual_eta yz, hmk, ex3H_mkPhase, ex3H_mkPhase]
  have hdiagVec (z : MatrixSpace n n) : ‖diagVec z‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [diagVec_ofLp] using Finset.single_le_sum
        (f := fun j : Fin n ↦ ‖z.ofLp (i, j)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hdiagMat (x : State n) : ‖diagMatrix x‖ = ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_diagMatrix x)
  have hsm_bd (y : State n) : ‖ex3Softmax y‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
    have hS : 0 < ∑ j : Fin n, Real.exp (y.ofLp j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hp_nn (i : Fin n) : 0 ≤ (ex3Softmax y).ofLp i := by
      rw [ex3Softmax_ofLp]; exact div_nonneg (Real.exp_pos _).le hS.le
    have hp_sum : ∑ i : Fin n, (ex3Softmax y).ofLp i = 1 := by
      simp only [ex3Softmax_ofLp, ← Finset.sum_div]; exact div_self hS.ne'
    have hp_le (i : Fin n) : (ex3Softmax y).ofLp i ≤ 1 := by
      simpa only [hp_sum] using Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ i)
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hp_sum
    rw [Real.norm_eq_abs, sq_abs, sq]; exact mul_le_of_le_one_left (hp_nn i) (hp_le i)
  have hgrad_bd (t : ℝ≥0) (x u : State n) (v : MatrixSpace n n) :
      let pStar := Convex.parametricLegendreInv Ht (x, mkDual u v)
      gradient (fun u' ↦ legendreCost ex3H t x u' v) u = dualY pStar ∧
      gradient (fun v' ↦ legendreCost ex3H t x u v') v = dualZ pStar ∧
      gradient (fun x' ↦ legendreCost ex3H t x' u v) x =
        -((2 / 5 : ℝ) • x + diagVec (dualZ pStar)) ∧
      ‖dualZ pStar‖ ≤ (1 / 2 : ℝ) * (‖v‖ + ‖x‖) ∧
      ‖dualY pStar‖ ≤ ‖u‖ + 1 := by
    intro pStar
    have hinv_grad : gradient (fun yz : DualSpace n n ↦ Ht (x, yz)) pStar = mkDual u v := by
      dsimp only [pStar]; rw [Convex.parametricLegendreInv_apply]
      exact Dynamics.gradient_legendreInv (hfib x).1 (hfib x).2 (mkDual u v)
    have hsp := hamGradYZ_mkDual (H := ex3H) (t := 0) (x := x) (y := dualY pStar) (z := dualZ pStar)
      (by simpa only [mkDual_eta] using (hfib x).1.contDiff.differentiable (by norm_num) pStar)
    rw [hamGradYZ_apply, mkDual_eta] at hsp
    have hcomp := (dual_eq_iff _ _).mp (hinv_grad.symm.trans hsp)
    simp only [dualY_mkDual, dualZ_mkDual, hamGradY_ex3H, hamGradZ_ex3H] at hcomp
    have hz_eq : dualZ pStar = (1 / 2 : ℝ) • (v - diagMatrix x) := by rw [hcomp.2]; module
    have hz_bd : ‖dualZ pStar‖ ≤ (1 / 2 : ℝ) * (‖v‖ + ‖x‖) := by
      rw [hz_eq, norm_smul, Real.norm_of_nonneg (by norm_num), ← hdiagMat x]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    have hy_eq : dualY pStar = u - ex3Softmax (dualY pStar) := by rw [hcomp.1]; abel
    have hy_bd : ‖dualY pStar‖ ≤ ‖u‖ + 1 := by
      rw [hy_eq]; linarith [norm_sub_le u (ex3Softmax (dualY pStar)), hsm_bd (dualY pStar)]
    have huv_grad : mkDual (gradient (fun u' ↦ legendreCost ex3H t x u' v) u)
        (gradient (fun v' ↦ legendreCost ex3H t x u v') v) = pStar := by
      rw [← dual_grad_legendreCost_mkDual_ec3 (contDiff_ex3H n t)
        (fun x' ↦ isLocallyUniformlyConvex_and_isSuperlinear_ex3H t x') x u v,
        show (fun uv : DualSpace n n ↦ legendreCost ex3H t x (dualY uv) (dualZ uv)) =
          fun uv ↦ Convex.parametricFenchel Ht (x, uv) from funext fun uv ↦ by
            rw [hf_eq_t, mkDual_eta],
        Convex.gradient_snd_parametricFenchel (hfib x).1 (hfib x).2 (mkDual u v)]
    have huv := (dual_eq_iff _ _).mp huv_grad
    simp only [dualY_mkDual, dualZ_mkDual] at huv
    have hx_grad : gradient (fun x' ↦ legendreCost ex3H t x' u v) x =
        -((2 / 5 : ℝ) • x + diagVec (dualZ pStar)) := by
      have hfst := (Convex.gradient_fst_eq_neg_parametricFenchel_of_gradient_snd hHt_cd hfib
        hinv_grad).1
      rw [show (fun q : State n ↦ Convex.parametricFenchel Ht (q, mkDual u v)) =
          fun q ↦ legendreCost ex3H t q u v from funext fun q ↦ by rw [hf_eq_t],
        show (fun q : State n ↦ Ht (q, pStar)) = fun q ↦ ex3H 0 (mkPhase q (dualY pStar)
          (dualZ pStar)) from funext fun q ↦ by
            dsimp only [Ht]; rw [mkPhase_def]; dsimp only; rw [mkDual_eta],
        ← hamGradX_apply, hamGradX_ex3H] at hfst
      exact neg_eq_iff_eq_neg.mp hfst.symm
    exact ⟨huv.1, huv.2, hx_grad, hz_bd, hy_bd⟩
  rw [satisfiesAssu2_iff]
  refine ⟨hC_pos, fun t _ ↦ ?_, fun t _ x u v ↦ ?_, fun t _ x u v ↦ ?_,
    fun t _ x u v ↦ ?_, fun t _ ↦ ?_⟩
  · have heq : (fun w : PhaseSpace n n ↦ legendreCost ex3H t (phaseX w) (phaseY w) (phaseZ w)) =
        (Convex.parametricFenchel Ht) ∘ fun w ↦ (phaseX w, mkDual (phaseY w) (phaseZ w)) := by
      ext w; rw [Function.comp_apply, hf_eq_t]
    have hmap : ContDiff ℝ 2 (fun w : PhaseSpace n n ↦
        (phaseX w, mkDual (phaseY w) (phaseZ w))) := by
      let hsnd : PhaseSpace n n →L[ℝ] DualSpace n n :=
        ((LinearMap.snd ℝ (State n) (DualSpace n n)).comp
          (WithLp.linearEquiv 2 ℝ (State n × DualSpace n n)).toLinearMap).toContinuousLinearMap
      have hid : (fun w : PhaseSpace n n ↦ mkDual (phaseY w) (phaseZ w)) = hsnd := by
        funext w
        dsimp only [hsnd, ContinuousLinearMap.coe_mk', LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_coe, WithLp.linearEquiv_apply, LinearMap.snd_apply]
        rw [phaseY_def, phaseZ_def, mkDual_eta]; rfl
      exact cd_phaseX_ec3.prodMk (hid ▸ (hsnd.contDiff (n := (2 : WithTop ℕ∞))))
    rw [heq]
    exact ((Convex.contDiff_parametricFenchel hHt_cd hfib).comp hmap).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  · obtain ⟨_, _, hgx, hz_bd, _⟩ := hgrad_bd t x u v
    rw [hgx, norm_neg]
    have hbd : ‖(2 / 5 : ℝ) • x + diagVec (dualZ (Convex.parametricLegendreInv Ht
        (x, mkDual u v)))‖ ≤ (9 / 10 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖v‖ := by
      have h1 := norm_add_le ((2 / 5 : ℝ) • x)
        (diagVec (dualZ (Convex.parametricLegendreInv Ht (x, mkDual u v))))
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
      linarith [hdiagVec (dualZ (Convex.parametricLegendreInv Ht (x, mkDual u v)))]
    nlinarith [norm_nonneg x, norm_nonneg u, norm_nonneg v]
  · obtain ⟨hgu, _, _, _, hy_bd⟩ := hgrad_bd t x u v
    rw [hgu]; nlinarith [norm_nonneg x, norm_nonneg u, norm_nonneg v]
  · obtain ⟨_, hgv, _, hz_bd, _⟩ := hgrad_bd t x u v
    rw [hgv]; nlinarith [norm_nonneg x, norm_nonneg u, norm_nonneg v]
  · have hlow : -Real.log (n : ℝ) ≤ legendreCost (n := n) (d := n) ex3H t 0 0 0 := by
      have hle := Dynamics.inner_le_add_fenchelDual (hfib 0).1 (hfib 0).2 (0 : DualSpace n n) 0
      rw [hf_eq_t, Convex.parametricFenchel_apply]; dsimp only; rw [mkDual_zero]
      simp only [inner_zero_left] at hle
      have h0 : Ht (0, 0) = Real.log (n : ℝ) := by
        dsimp only [Ht]
        rw [show (WithLp.toLp 2 (0, 0) : PhaseSpace n n) = mkPhase 0 0 0 from by
          rw [mkPhase_def]; dsimp only; rw [mkDual_zero], ex3H_mkPhase]
        simp
      linarith
    have hup : legendreCost (n := n) (d := n) ex3H t 0 0 0 ≤ 1 / 2 := by
      rw [hf_eq_t, Convex.parametricFenchel_apply]; dsimp only
      rw [mkDual_zero, Dynamics.fenchelDual_apply]
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨yz, rfl⟩
      dsimp only; rw [inner_zero_right, zero_sub]
      let y := dualY yz; let z := dualZ yz
      have hHt : Ht (0, yz) = Real.log (∑ i : Fin n, Real.exp (y.ofLp i)) +
          (1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
        dsimp only [Ht]
        rw [← mkDual_eta yz, show WithLp.toLp 2 (0, mkDual (dualY yz) (dualZ yz)) =
          mkPhase 0 (dualY yz) (dualZ yz) from by rw [mkPhase_def], ex3H_mkPhase]
        simp [y, z]
      have hi0 : Fin n := ⟨0, hn_pos⟩
      have hexp_le : Real.exp (y.ofLp hi0) ≤ ∑ i : Fin n, Real.exp (y.ofLp i) :=
        Finset.single_le_sum (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ hi0)
      have hlog_ge : y.ofLp hi0 ≤ Real.log (∑ i : Fin n, Real.exp (y.ofLp i)) := by
        rw [← Real.log_exp (y.ofLp hi0)]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      have hy_bd : -y.ofLp hi0 ≤ ‖y‖ :=
        (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y hi0)
      rw [hHt]
      nlinarith [sq_nonneg (‖y‖ - 1), sq_nonneg ‖z‖]
    rw [abs_le]; constructor <;> linarith

/-- **Non-monotone Theorem 2 specialization for Example 3 (`L551-557`, `L1106-1125`)**:
even though `ex3H` violates `SatisfiesAssu1PosMonotone` (`not_satisfiesAssu1PosMonotone_ex3H`), any
optimal control `(uStar, vStar)` of the Example 3 control problem solves the Hamiltonian system
`\eqref{Ex4Hsys}` via `thm2_without_monotonicity`. -/
theorem ex3_optimalControl_solves_hamiltonianSystem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} [NeZero n] {B : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin n) ↦ B j t ω)) (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n n}
    (hopt : IsOptimalControl hB T a ex3H ex3Phi uStar vStar) :
    let xTrunc := controlledState hB a (fun t ω ↦ if t ≤ T then uStar t ω else 0)
      (fun t ω ↦ if t ≤ T then vStar t ω else 0)
    ∃ (yStar : ℝ≥0 → Ω → State n) (zStar : ℝ≥0 → Ω → MatrixSpace n n),
      IsHamiltonianSolution hB T a ex3H ex3Phi xTrunc yStar zStar :=
  thm2_without_monotonicity hB hc hmeas T hnat (fun t _ ↦ contDiff_ex3H n t)
    (fun w ↦ by simp_rw [ex3H_def]; exact measurable_const)
    (fun t _ x ↦ isLocallyUniformlyConvex_and_isSuperlinear_ex3H t x)
    (by
      rw [ex3Phi_def]
      exact (contDiff_const.mul (contDiff_norm_sq ℝ)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (satisfiesAssu1Lipschitz_ex3H n T) (satisfiesAssu2_legendreCost_ex3H n T) hopt

/-- **Pointwise and Algorithm 2 Case-2 stationarity for Example 3 (`L1120-1143`)**:
1. Pointwise `F_y = 0 ∧ F_z = 0` holds iff `u = ex3Softmax y + y` and `v = 2 z + diagMatrix x`,
   iff `(y, z)` maximizes `dualPreFunc ex3H` and attains `legendreCost ex3H`. -/
theorem ex3_dualPreFunc_stationarity_iff {n : ℕ} [NeZero n] (t : ℝ≥0) (x u : State n)
    (v : MatrixSpace n n) (y : State n) (z : MatrixSpace n n) :
    (dualPreFunc_gradY ex3H t x u v y z = 0 ∧ dualPreFunc_gradZ ex3H t x u v y z = 0) ↔
      (u = ex3Softmax y + y ∧ v = (2 : ℝ) • z + diagMatrix x) ∧
    IsMaxOn (fun yz : DualSpace n n ↦ dualPreFunc ex3H t x u v (dualY yz) (dualZ yz)) Set.univ
      (mkDual y z) ∧
    dualPreFunc ex3H t x u v y z = legendreCost ex3H t x u v := by
  have hfib := isLocallyUniformlyConvex_and_isSuperlinear_ex3H (n := n) t x
  obtain ⟨hdy, hdz, _⟩ := dual_fiber_diff_of_luc_ec3 (H := ex3H) (t := t) (x := x) (y := y)
    (z := z) hfib.1
  have hgrad_iff : (dualPreFunc_gradY ex3H t x u v y z = 0 ∧
      dualPreFunc_gradZ ex3H t x u v y z = 0) ↔
      (u = ex3Softmax y + y ∧ v = (2 : ℝ) • z + diagMatrix x) := by
    rw [dualPreFunc_gradY_eq hdy, dualPreFunc_gradZ_eq hdz, hamGradY_ex3H, hamGradZ_ex3H,
      sub_eq_zero, sub_eq_zero]
  have hmax_iff : (dualPreFunc_gradY ex3H t x u v y z = 0 ∧
      dualPreFunc_gradZ ex3H t x u v y z = 0) ↔
      IsMaxOn (fun yz : DualSpace n n ↦ dualPreFunc ex3H t x u v (dualY yz) (dualZ yz))
        Set.univ (mkDual y z) := by
    rw [hgrad_iff]
    simp_rw [dualPreFunc_eq_inner_sub_ec3]
    rw [Convex.isMaxOn_inner_sub_iff_gradient_eq hfib.1]
    have hsp := hamGradYZ_mkDual (H := ex3H) (t := t) (x := x) (y := y) (z := z)
      ((hfib.1.contDiff.differentiable (by norm_num)) _)
    rw [hamGradYZ_apply, hamGradY_ex3H, hamGradZ_ex3H] at hsp
    rw [hsp, dual_eq_iff, dualY_mkDual, dualZ_mkDual, dualY_mkDual, dualZ_mkDual,
      eq_comm (a := u), eq_comm (a := v)]
  have hval_iff : IsMaxOn (fun yz : DualSpace n n ↦ dualPreFunc ex3H t x u v (dualY yz)
      (dualZ yz)) Set.univ (mkDual y z) ↔
      dualPreFunc ex3H t x u v y z = legendreCost ex3H t x u v := by
    simp_rw [dualPreFunc_eq_inner_sub_ec3]
    rw [legendreCost_apply, Convex.parametricFenchel_apply,
      ← Convex.inner_sub_eq_fenchelDual_iff_isMaxOn hfib.1 hfib.2,
      ← dualPreFunc_eq_inner_sub_ec3 ex3H t x u v (mkDual y z), dualY_mkDual, dualZ_mkDual]
  constructor
  · intro h; have hm := hmax_iff.mp h; exact ⟨hgrad_iff.mp h, hm, hval_iff.mp hm⟩
  · rintro ⟨h1, _, _⟩; exact hgrad_iff.mpr h1

/-- **Algorithm 2 Case-2 loss and stationarity characterization for Example 3 (`L1120-1143`)**:
`case2Loss2 = 0` iff every rollout step satisfies `(u, v) = (ex3Softmax y + y, 2 z + diagMatrix x)`,
and `case2Loss1 = discreteCost (legendreCost ex3H)` iff `case2Loss2 = 0`. -/
theorem ex3_case2Loss_stationarity {T : ℝ≥0} {n M : ℕ} [NeZero n] (hM : 0 < M)
    (π : TimePartition T) (a : State n) (act : ℝ → ℝ) (dB : Fin M → Fin π.steps → Fin n → ℝ)
    (θ_uv θ_yz : Case1ParamIdx n n → ℝ) :
    let r := case2Rollout π a act dB θ_uv θ_yz
    (case2Loss2 π a ex3H act dB θ_uv θ_yz = 0 ↔ ∀ (m : Fin M) (i : Fin π.steps),
      r.1.2.1 m i = ex3Softmax (r.2.1 m i) + r.2.1 m i ∧
      r.1.2.2 m i = (2 : ℝ) • r.2.2 m i + diagMatrix (r.1.1 m i.castSucc)) ∧
    case2Loss1 π a ex3H ex3Phi act dB θ_uv θ_yz ≤
      discreteCost π (legendreCost ex3H) ex3Phi r.1.1 r.1.2.1 r.1.2.2 ∧
    (case2Loss1 π a ex3H ex3Phi act dB θ_uv θ_yz =
      discreteCost π (legendreCost ex3H) ex3Phi r.1.1 r.1.2.1 r.1.2.2 ↔
      case2Loss2 π a ex3H act dB θ_uv θ_yz = 0) := by
  intro r
  have hfib : ∀ (m : Fin M) (i : Fin π.steps),
      Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n n ↦
        ex3H (π.nodes i.castSucc) (WithLp.toLp 2 (r.1.1 m i.castSucc, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n n ↦
        ex3H (π.nodes i.castSucc) (WithLp.toLp 2 (r.1.1 m i.castSucc, yz))) :=
    fun m i ↦ isLocallyUniformlyConvex_and_isSuperlinear_ex3H _ _
  obtain ⟨hstat, _, _⟩ := case2Loss2_eq_zero_iff hM π a ex3H act dB θ_uv θ_yz hfib
  obtain ⟨hle, heq⟩ := case2Loss1_le_discreteCost_and_eq_iff hM π a ex3H ex3Phi act dB θ_uv θ_yz
    hfib
  refine ⟨hstat.trans (forall₂_congr fun m i ↦ ?_), hle, heq⟩
  dsimp only [r]
  constructor
  · intro h
    exact ((ex3_dualPreFunc_stationarity_iff (π.nodes i.castSucc) (r.1.1 m i.castSucc)
      (r.1.2.1 m i) (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i)).mp h).1
  · intro h
    refine (ex3_dualPreFunc_stationarity_iff (π.nodes i.castSucc) (r.1.1 m i.castSucc)
      (r.1.2.1 m i) (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i)).mpr ⟨h, ?_⟩
    have hgrad : dualPreFunc_gradY ex3H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i)
        (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i) = 0 ∧
        dualPreFunc_gradZ ex3H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i)
        (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i) = 0 := by
      have hfib_pt := (hfib m i).1
      obtain ⟨hdy, hdz, _⟩ := dual_fiber_diff_of_luc_ec3 hfib_pt
      rw [dualPreFunc_gradY_eq hdy, dualPreFunc_gradZ_eq hdz, hamGradY_ex3H, hamGradZ_ex3H,
        h.1, h.2, sub_self, sub_self]
      exact ⟨rfl, rfl⟩
    exact ((ex3_dualPreFunc_stationarity_iff (π.nodes i.castSucc) (r.1.1 m i.castSucc)
      (r.1.2.1 m i) (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i)).mp hgrad).2

end Example3Controls

end Papers.arxiv_2111_02636

end

end
