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
public import Papers.arxiv_2111_02636.ExamplesUniqueness

import Papers.arxiv_2111_02636.Equivalence
import Papers.arxiv_2111_02636.MainTheorems
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section 4.1 Optimal Control Formulation for Example 1 (`L828-886`)

Formalizes the stochastic optimal control formulation, optimality/uniqueness from any Hamiltonian
solution, full control-Hamiltonian equivalence, and benchmark Riccati control solution for
Example 1 (`L828-886`) of `arXiv:2111.02636v2` under standard Lean axioms.

## Main declarations

* `satisfiesAssu1Lipschitz_ex1H`: Assumption 1(i) Lipschitz bound for `(ex1H, ex1Phi Q)`.
* `ex1_optimalControl_of_isHamiltonianSolution`: direct quadratic cost-gap optimality and
  uniqueness from any symmetric PSD solution `(X, Y, Z)` (without `SatisfiesAssu1PosMonotone`).
* `ex1_isOptimalControl_iff_hamiltonianSystem`: full control-Hamiltonian equivalence for Ex. 1.
* `ex1_benchmark_optimalControl`: unique optimal control for `ex1BenchmarkMatrix n lam`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02636

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 0. Private Helpers -/

section Helpers

private lemma fst_le_ae_timeMeasure_prod_ec1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually <| by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.2

private lemma integrable_inner_of_memLp_two_ec1 {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2; simp only [h1, h2]

private lemma norm_matrix_mulVec_le_ofMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : State n) : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ ‖ofMatrix M‖ * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 fun j : Fin n ↦ M i j : State n) x
  have hsq := sq_le_sq.mpr (hcs.trans_eq (abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (norm_nonneg _))).symm)
  rw [PiLp.inner_apply, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
    ofMatrix_apply] at hsq ⊢
  simpa only [mul_comm (x.ofLp _)] using hsq

private lemma isLinearItoSDESolution_zero_ec1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (A : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) :
    IsLinearItoSDESolution ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      A 0 0 0 0 0 := fun i ↦ by
  rw [isMultiItoProcess_iff]
  have hbi0 (f : ℝ≥0 → Ω → ℝ) (hf : ∀ s ω, f s ω = 0) : BrownianIntegrable ℱ P f := by
    rw [show f = 0 from funext fun s ↦ funext (hf s)]
    exact (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  refine ⟨stronglyMeasurable_zero, MemLp.zero, stronglyMeasurable_zero,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ MemLp.zero, hbi0 _ (fun _ _ ↦ by simp),
    fun _ ↦ hbi0 _ (fun _ _ ↦ by simp), fun t ↦ ?_⟩
  have hsum0 : (∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
      (fun _ _ ↦ (0 : ℝ)) t) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have hcoord (j : Fin d) :=
      ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_zero_indist (hc j)).ae_eq_eval t
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ hω j
  filter_upwards [hsum0] with ω h0
  simp only [Pi.zero_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero, integral_zero,
    zero_add]
  rw [Finset.sum_apply] at h0
  exact h0.symm

private def coordCLM_ec1 {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ where
  toFun x := x.ofLp i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ)

end Helpers

/-! ### 1. Example 1: Optimal Control, Equivalence, and Benchmark Solution (`L828-886`) -/

section Example1Controls

/-- Assumption 1(i) (`SatisfiesAssu1Lipschitz`) holds for `ex1H` and `ex1Phi Q` for every
`Q : Matrix (Fin n) (Fin n) ℝ` with explicit Lipschitz constant
`max 2 ‖ofMatrix ((1 / 2 : ℝ) • (Q + Qᵀ))‖`. -/
theorem satisfiesAssu1Lipschitz_ex1H (n : ℕ) (T : ℝ≥0) (Q : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesAssu1Lipschitz T (ex1H (n := n)) (ex1Phi Q)
      (max 2 ‖ofMatrix ((1 / 2 : ℝ) • (Q + Qᵀ))‖) := by
  rw [satisfiesAssu1Lipschitz_iff]
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun t _ w w' ↦ ?_, fun x x' ↦ ?_⟩
  · have hsq : ‖hamOpA ex1H t w - hamOpA ex1H t w'‖ ^ 2 ≤ (2 * ‖w - w'‖) ^ 2 := by
      have hsub : (phaseX w + (1 / 2 : ℝ) • phaseY w) - (phaseX w' + (1 / 2 : ℝ) • phaseY w') =
          (phaseX w - phaseX w') + (1 / 2 : ℝ) • (phaseY w - phaseY w') := by module
      have hid : ‖(phaseX w - phaseX w') + (1 / 2 : ℝ) • (phaseY w - phaseY w')‖ ^ 2 ≤
          2 * ‖phaseX w - phaseX w'‖ ^ 2 + (1 / 2 : ℝ) * ‖phaseY w - phaseY w'‖ ^ 2 := by
        have h1 := norm_add_sq_real (phaseX w - phaseX w')
          ((1 / 2 : ℝ) • (phaseY w - phaseY w'))
        have h2 := abs_real_inner_le_norm (phaseX w - phaseX w')
          ((1 / 2 : ℝ) • (phaseY w - phaseY w'))
        have h2' : -‖phaseX w - phaseX w'‖ * ‖(1 / 2 : ℝ) • (phaseY w - phaseY w')‖ ≤
            ⟪phaseX w - phaseX w', (1 / 2 : ℝ) • (phaseY w - phaseY w')⟫_ℝ := by
          linarith [(abs_le.mp h2).1]
        have h2'' : ⟪phaseX w - phaseX w', (1 / 2 : ℝ) • (phaseY w - phaseY w')⟫_ℝ ≤
            ‖phaseX w - phaseX w'‖ * ‖(1 / 2 : ℝ) • (phaseY w - phaseY w')‖ := (abs_le.mp h2).2
        have h3 : ‖(1 / 2 : ℝ) • (phaseY w - phaseY w')‖ =
            (1 / 2 : ℝ) * ‖phaseY w - phaseY w'‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        rw [h3] at h1 h2' h2''
        nlinarith [sq_nonneg (‖phaseX w - phaseX w'‖ - (1 / 2 : ℝ) * ‖phaseY w - phaseY w'‖)]
      rw [hamOpA_ex1H, hamOpA_ex1H, ← mkPhase_sub, norm_sq_mkPhase]
      rw [show -(phaseY w) - -(phaseY w') = -(phaseY w - phaseY w') by abel,
        norm_neg, hsub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
      conv_rhs => rw [← mkPhase_eta w, ← mkPhase_eta w', ← mkPhase_sub, mul_pow, norm_sq_mkPhase]
      linarith [sq_nonneg ‖phaseX w - phaseX w'‖, sq_nonneg ‖phaseY w - phaseY w'‖,
        sq_nonneg ‖phaseZ w - phaseZ w'‖]
    have h2 : ‖hamOpA ex1H t w - hamOpA ex1H t w'‖ ≤ 2 * ‖w - w'‖ :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [phiGrad_ex1Phi, phiGrad_ex1Phi, ← smul_sub, ← WithLp.toLp_sub, ← Matrix.mulVec_sub,
      ← WithLp.ofLp_sub, show (1 / 2 : ℝ) • WithLp.toLp 2 ((Q + Qᵀ) *ᵥ (x - x').ofLp) =
        WithLp.toLp 2 (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ (x - x').ofLp) from by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact (norm_matrix_mulVec_le_ofMatrix _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma ex1Phi_contDiff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1 (ex1Phi Q) := by
  let L : State n →L[ℝ] State n :=
    { toFun := fun x ↦ WithLp.toLp 2 (Q *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (coordCLM_ec1 j).continuous) }
  have hL : ContDiff ℝ 1 L := L.contDiff
  have heq : ex1Phi Q = fun x ↦ (1 / 2 : ℝ) * ⟪L x, x⟫_ℝ :=
    funext fun x ↦ ex1Phi_apply Q x
  rw [heq]; exact contDiff_const.mul (ContDiff.inner ℝ hL contDiff_id)

private lemma ex1_fib (n : ℕ) (T : ℝ≥0) :
    ∀ t ≤ T, ∀ x' : State n,
      Dynamics.IsLocallyUniformlyConvex
        (fun yz : DualSpace n 1 ↦ ex1H t (WithLp.toLp 2 (x', yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n 1 ↦ ex1H t (WithLp.toLp 2 (x', yz))) :=
  fun t _ x' ↦ isLocallyUniformlyConvex_and_isSuperlinear_ex1H t x'

private lemma ex1_admissible_star
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} (Q : Matrix (Fin n) (Fin n) ℝ)
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n 1}
    (hsol : IsHamiltonianSolution hB T a ex1H (ex1Phi Q) X Y Z) :
    let uStar : ℝ≥0 → Ω → State n :=
      fun t ω ↦ if t ≤ T then hamGradY ex1H t (X t ω) (Y t ω) (Z t ω) else 0
    let vStar : ℝ≥0 → Ω → MatrixSpace n 1 :=
      fun t ω ↦ if t ≤ T then hamGradZ ex1H t (X t ω) (Y t ω) (Z t ω) else 0
    IsAdmissibleControl ℱ P uStar vStar := by
  have := hB.isProbabilityMeasure
  intro uStar vStar
  obtain ⟨hY_bi, hZ_bi, _⟩ := brownianIntegrable_hamGrads_comp (fun t _ ↦ contDiff_ex1H n t)
    (fun w ↦ by simp_rw [ex1H_apply]; exact measurable_const) (ex1_fib n T)
    (satisfiesAssu1Lipschitz_ex1H n T Q) (satisfiesAssu2_legendreCost_ex1H n T)
    (hsol.itoX.brownianIntegrable_coord hc) (hsol.itoY.brownianIntegrable_coord hc)
    hsol.brownianIntegrable_Z
  exact (isAdmissibleControl_iff).mpr ⟨hY_bi, hZ_bi⟩

private lemma ex1_costFunctional_sub_of_isHamiltonianSolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Q.IsSymm) {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n 1}
    (hsol : IsHamiltonianSolution hB T a ex1H (ex1Phi Q) X Y Z)
    {u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n 1}
    (hadm : IsAdmissibleControl ℱ P u v) :
    let uStar : ℝ≥0 → Ω → State n :=
      fun t ω ↦ if t ≤ T then hamGradY ex1H t (X t ω) (Y t ω) (Z t ω) else 0
    let vStar : ℝ≥0 → Ω → MatrixSpace n 1 :=
      fun t ω ↦ if t ≤ T then hamGradZ ex1H t (X t ω) (Y t ω) (Z t ω) else 0
    let x := controlledState hB a u v
    let μT := (timeMeasure T).prod P
    controlledState hB a uStar vStar ≡ᵐ[P] X ∧
    Integrable (fun p : ℝ≥0 × Ω ↦ ‖(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 +
      (1 / 4 : ℝ) * ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2) μT ∧
    Integrable (fun ω ↦ ⟪WithLp.toLp 2 (Q *ᵥ (x T ω - X T ω).ofLp), x T ω - X T ω⟫_ℝ) P ∧
    costFunctional hB T a ex1H (ex1Phi Q) u v -
        costFunctional hB T a ex1H (ex1Phi Q) uStar vStar =
      (∫ p, (‖(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 +
        (1 / 4 : ℝ) * ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2) ∂μT) +
      (1 / 2 : ℝ) * ∫ ω, ⟪WithLp.toLp 2 (Q *ᵥ (x T ω - X T ω).ofLp), x T ω - X T ω⟫_ℝ ∂P := by
  have := hB.isProbabilityMeasure
  intro uStar vStar x μT
  have hadmStar := ex1_admissible_star hB hc Q hsol
  have hxStar_ito := isVectorMultiItoProcess_controlledState hB hc a hadmStar
  have hxStar_ind : controlledState hB a uStar vStar ≡ᵐ[P] X := by
    rw [indist_iff_forall_ae_eq hxStar_ito.ae_continuous hsol.itoX.ae_continuous]
    intro t
    have hcoord (i : Fin n) :
        (fun ω ↦ (controlledState hB a uStar vStar t ω).ofLp i) =ᵐ[P]
          fun ω ↦ (X t ω).ofLp i := by
      filter_upwards [(hsol.itoX.coord i).ae_eq t] with ω hω
      rw [hω, controlledState_ofLp]
      have hdiff_eq : (fun s ω' ↦ if s ≤ T then (matrixCol (hamGradZ ex1H s (X s ω') (Y s ω')
          (Z s ω')) 0).ofLp i else 0) = fun s ω' ↦ (vStar s ω').ofLp (i, 0) := by
        ext s ω'; by_cases hs : s ≤ T <;> simp [vStar, hs]
      dsimp only [uStar]
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [apply_ite (fun w : State n ↦ w.ofLp i), PiLp.zero_apply, hdiff_eq]
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    exact WithLp.ofLp_injective 2 (funext hω)
  have hlip := satisfiesAssu1Lipschitz_ex1H n T Q
  have hf_assu := satisfiesAssu2_legendreCost_ex1H n T
  have hΦ_cd := ex1Phi_contDiff Q
  have hlip' := satisfiesAssu1Lipschitz_iff.mp hlip
  have hΦ_gr := phiGrad_linear_growth hlip'.1 hlip'.2.2
  have hf_meas := measurable_ite_legendreCost_of_fib (fun t _ ↦ contDiff_ex1H n t)
    (fun w ↦ by simp_rw [ex1H_apply]; exact measurable_const) (ex1_fib n T)
  obtain ⟨hrStar, htStar, hJStar⟩ := integrable_costFunctional_of_admissible hB hc T a ex1H
    (ex1Phi Q) 2 hΦ_cd hΦ_gr hf_assu hf_meas hadmStar
  obtain ⟨hr, ht, hJ⟩ := integrable_costFunctional_of_admissible hB hc T a ex1H
    (ex1Phi Q) 2 hΦ_cd hΦ_gr hf_assu hf_meas hadm
  let xStar := controlledState hB a uStar vStar
  have hT_ae := fst_le_ae_timeMeasure_prod_ec1 (P := P) T
  have hxStar_μT : Function.uncurry xStar =ᵐ[μT] Function.uncurry X :=
    (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
      hxStar_ind |>.mono fun p hp ↦ hp p.1
  have hxStar_T : xStar T =ᵐ[P] X T := hxStar_ind.ae_eq_eval T
  have hx_ito := isVectorMultiItoProcess_controlledState hB hc a hadm
  have hΔX := hx_ito.sub hc hsol.itoX
  have hibp := hΔX.integral_inner_sub_eq hc (isCrossOrthogonalBrownian_of_indep hB hc) hsol.itoY T
  simp only [sub_self, Pi.zero_apply, inner_zero_left, integral_zero, sub_zero] at hibp
  have hibp_int := hΔX.integrable_inner_ibp hc hsol.itoY T
  have hterm_id : ∫ ω, (ex1Phi Q (x T ω) - ex1Phi Q (xStar T ω) +
      ⟪x T ω - X T ω, Y T ω⟫_ℝ) ∂P =
      (1 / 2 : ℝ) * ∫ ω, ⟪WithLp.toLp 2 (Q *ᵥ (x T ω - X T ω).ofLp), x T ω - X T ω⟫_ℝ ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hsol.terminal_ae, hxStar_T] with ω hYT hXT
    rw [hYT, hXT, phiGrad_ex1Phi_of_isSymm hQ_symm, ex1Phi_apply, ex1Phi_apply, inner_neg_right]
    have hQ_sym_in (a b : State n) :
        ⟪WithLp.toLp 2 (Q *ᵥ a.ofLp), b⟫_ℝ = ⟪a, WithLp.toLp 2 (Q *ᵥ b.ofLp)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hQ_symm.apply j i]; ring
    have hmul : WithLp.toLp 2 (Q *ᵥ (x T ω - X T ω).ofLp) =
        WithLp.toLp 2 (Q *ᵥ (x T ω).ofLp) - WithLp.toLp 2 (Q *ᵥ (X T ω).ofLp) := by
      ext i; simp [Matrix.mulVec_sub]
    have h1 : ⟪WithLp.toLp 2 (Q *ᵥ (x T ω).ofLp), X T ω⟫_ℝ =
        ⟪x T ω, WithLp.toLp 2 (Q *ᵥ (X T ω).ofLp)⟫_ℝ := hQ_sym_in (x T ω) (X T ω)
    have hc1 : ⟪WithLp.toLp 2 (Q *ᵥ (X T ω).ofLp), X T ω⟫_ℝ =
        ⟪X T ω, WithLp.toLp 2 (Q *ᵥ (X T ω).ofLp)⟫_ℝ := real_inner_comm _ _
    have hc2 : ⟪WithLp.toLp 2 (Q *ᵥ (X T ω).ofLp), x T ω⟫_ℝ =
        ⟪x T ω, WithLp.toLp 2 (Q *ᵥ (X T ω).ofLp)⟫_ℝ := real_inner_comm _ _
    simp only [hmul, inner_sub_left, inner_sub_right, h1, hc1, hc2]
    ring
  have hrun_id : ∫ p, (legendreCost ex1H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) -
      legendreCost ex1H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)) ∂μT -
      ∫ ω, ⟪x T ω - X T ω, Y T ω⟫_ℝ ∂P =
      ∫ p, (‖(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 +
        (1 / 4 : ℝ) * ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2) ∂μT := by
    have hibp' : ∫ ω, ⟪x T ω - X T ω, Y T ω⟫_ℝ ∂P = _ := hibp
    have hsub_run := integral_sub (hr.sub hrStar) hibp_int
    dsimp only [Pi.sub_apply] at hibp' hsub_run ⊢
    dsimp only [x, xStar, uStar, vStar, μT] at hibp' hsub_run ⊢
    rw [hibp', ← hsub_run]
    refine integral_congr_ae ?_
    filter_upwards [hT_ae, hxStar_μT] with p hpT hpX
    dsimp only [Function.uncurry, Pi.sub_apply] at hpX ⊢
    have hpX' : controlledState hB a
        (fun t ω ↦ if t ≤ T then hamGradY ex1H t (X t ω) (Y t ω) (Z t ω) else 0)
        (fun t ω ↦ if t ≤ T then hamGradZ ex1H t (X t ω) (Y t ω) (Z t ω) else 0)
        p.1 p.2 = X p.1 p.2 := hpX
    rw [hpX']
    change legendreCost ex1H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) -
        legendreCost ex1H p.1 (X p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2) -
      (⟪x p.1 p.2 - X p.1 p.2,
          if p.1 ≤ T then -hamGradX ex1H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) else 0⟫_ℝ +
        ⟪Y p.1 p.2, u p.1 p.2 - uStar p.1 p.2⟫_ℝ +
        ∑ j, ⟪matrixCol (v p.1 p.2) j -
            if p.1 ≤ T then matrixCol (hamGradZ ex1H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) j
            else 0,
          if p.1 ≤ T then matrixCol (Z p.1 p.2) j else 0⟫_ℝ) =
      ‖(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 +
        (1 / 4 : ℝ) * ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2
    simp only [hpT, ↓reduceIte]
    rw [legendreCost_ex1H, legendreCost_ex1H]
    have hu_eq : uStar p.1 p.2 = X p.1 p.2 + (1 / 2 : ℝ) • Y p.1 p.2 := by
      simp [uStar, hpT, hamGradY_ex1H]
    have hv_eq : vStar p.1 p.2 = (2 : ℝ) • Z p.1 p.2 := by
      simp [vStar, hpT, hamGradZ_ex1H]
    have hY_eq : Y p.1 p.2 = (2 : ℝ) • (uStar p.1 p.2 - X p.1 p.2) := by rw [hu_eq]; module
    have hZ_eq : Z p.1 p.2 = (1 / 2 : ℝ) • vStar p.1 p.2 := by rw [hv_eq]; module
    have hdiff_col : (∑ j : Fin 1, ⟪matrixCol (v p.1 p.2) j -
        matrixCol (hamGradZ ex1H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) j,
        matrixCol (Z p.1 p.2) j⟫_ℝ) = ⟪v p.1 p.2 - vStar p.1 p.2, Z p.1 p.2⟫_ℝ := by
      rw [Fin.sum_univ_one]
      have hz' : matrixCol (hamGradZ ex1H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) 0 =
          matrixCol (vStar p.1 p.2) 0 := by simp [vStar, hpT]
      rw [hz', ← matrixCol_sub, ← Fin.sum_univ_one (f := fun j ↦ ⟪matrixCol _ j, _⟫_ℝ),
        sum_inner_matrixCol]
    rw [hdiff_col, hamGradX_ex1H, hY_eq, hZ_eq]
    have hcomm1 : ⟪x p.1 p.2 - X p.1 p.2, -((2 : ℝ) • (uStar p.1 p.2 - X p.1 p.2))⟫_ℝ =
        -2 * ⟪x p.1 p.2 - X p.1 p.2, uStar p.1 p.2 - X p.1 p.2⟫_ℝ := by
      rw [inner_neg_right, inner_smul_right]; ring
    have hcomm2 : ⟪(2 : ℝ) • (uStar p.1 p.2 - X p.1 p.2), u p.1 p.2 - uStar p.1 p.2⟫_ℝ =
        2 * ⟪u p.1 p.2 - uStar p.1 p.2, uStar p.1 p.2 - X p.1 p.2⟫_ℝ := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    have hcomm3 : ⟪v p.1 p.2 - vStar p.1 p.2, (1 / 2 : ℝ) • vStar p.1 p.2⟫_ℝ =
        (1 / 2 : ℝ) * ⟪v p.1 p.2 - vStar p.1 p.2, vStar p.1 p.2⟫_ℝ := by
      rw [inner_smul_right]
    have h1 : ⟪u p.1 p.2 - uStar p.1 p.2, uStar p.1 p.2 - X p.1 p.2⟫_ℝ -
        ⟪x p.1 p.2 - X p.1 p.2, uStar p.1 p.2 - X p.1 p.2⟫_ℝ =
        ⟪(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2), uStar p.1 p.2 - X p.1 p.2⟫_ℝ := by
      rw [← inner_sub_left]; congr 1; module
    have h2 : ‖(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 =
        ‖u p.1 p.2 - x p.1 p.2‖ ^ 2 -
        2 * ⟪(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2), uStar p.1 p.2 - X p.1 p.2⟫_ℝ -
        ‖uStar p.1 p.2 - X p.1 p.2‖ ^ 2 := by
      rw [norm_sub_sq_real]
      have hlin : ⟪u p.1 p.2 - x p.1 p.2, uStar p.1 p.2 - X p.1 p.2⟫_ℝ =
          ⟪(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2), uStar p.1 p.2 - X p.1 p.2⟫_ℝ +
          ‖uStar p.1 p.2 - X p.1 p.2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← inner_add_left]; congr 1; module
      linarith
    have h3 : ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2 = ‖v p.1 p.2‖ ^ 2 -
        2 * ⟪v p.1 p.2 - vStar p.1 p.2, vStar p.1 p.2⟫_ℝ - ‖vStar p.1 p.2‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]; ring
    rw [hcomm1, hcomm2, hcomm3]
    linarith
  have hY_T_int : Integrable (fun ω ↦ ⟪x T ω - X T ω, Y T ω⟫_ℝ) P :=
    integrable_inner_of_memLp_two_ec1 (hΔX.memLp T) (hsol.itoY.memLp T)
  have hgap_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖(u p.1 p.2 - x p.1 p.2) - (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 +
        (1 / 4 : ℝ) * ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2) μT := by
    have hu_lp := (forall_brownianIntegrable_ofLp_iff.mp (isAdmissibleControl_iff.mp hadm).1).2 T
    have hv_lp := (forall_brownianIntegrable_ofLp_iff.mp (fun q : Fin n × Fin 1 ↦
      (isAdmissibleControl_iff.mp hadm).2 q.1 q.2)).2 T
    have huS_lp :=
      (forall_brownianIntegrable_ofLp_iff.mp (isAdmissibleControl_iff.mp hadmStar).1).2 T
    have hvS_lp := (forall_brownianIntegrable_ofLp_iff.mp (fun q : Fin n × Fin 1 ↦
      (isAdmissibleControl_iff.mp hadmStar).2 q.1 q.2)).2 T
    have hx_lp := hx_ito.memLp_timeMeasure hc T
    have hX_lp := hsol.itoX.memLp_timeMeasure hc T
    have h1 : MemLp (fun p : ℝ≥0 × Ω ↦ (u p.1 p.2 - x p.1 p.2) -
        (uStar p.1 p.2 - X p.1 p.2)) 2 μT := (hu_lp.sub hx_lp).sub (huS_lp.sub hX_lp)
    have h2 : MemLp (fun p : ℝ≥0 × Ω ↦ v p.1 p.2 - vStar p.1 p.2) 2 μT := hv_lp.sub hvS_lp
    exact ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1).add
      (((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2).const_mul _)
  have hQ_int : Integrable (fun ω ↦
      ⟪WithLp.toLp 2 (Q *ᵥ (x T ω - X T ω).ofLp), x T ω - X T ω⟫_ℝ) P := by
    let L : State n →L[ℝ] State n :=
      { toFun := fun w ↦ WithLp.toLp 2 (Q *ᵥ w.ofLp)
        map_add' := fun w₁ w₂ ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c w ↦ by ext i; simp [Matrix.mulVec_smul]
        cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (coordCLM_ec1 j).continuous) }
    exact integrable_inner_of_memLp_two_ec1 (L.comp_memLp' (hΔX.memLp T)) (hΔX.memLp T)
  refine ⟨hxStar_ind, hgap_int, hQ_int, ?_⟩
  rw [hJ, hJStar]
  have hadd_sub :
      (∫ p, legendreCost ex1H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) ∂μT +
        ∫ ω, ex1Phi Q (x T ω) ∂P) -
      (∫ p, legendreCost ex1H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2) ∂μT +
        ∫ ω, ex1Phi Q (xStar T ω) ∂P) =
      (∫ p, (legendreCost ex1H p.1 (x p.1 p.2) (u p.1 p.2) (v p.1 p.2) -
        legendreCost ex1H p.1 (xStar p.1 p.2) (uStar p.1 p.2) (vStar p.1 p.2)) ∂μT) +
      ∫ ω, (ex1Phi Q (x T ω) - ex1Phi Q (xStar T ω)) ∂P := by
    rw [integral_sub hr hrStar, integral_sub ht htStar]; ring
  have hadd_term := integral_add (ht.sub htStar) hY_T_int
  have hrun_id' := hrun_id
  have hterm_id' := hterm_id
  dsimp only [Pi.add_apply, Pi.sub_apply, x, xStar, uStar, vStar, μT] at hadd_sub hadd_term
  dsimp only [Pi.add_apply, Pi.sub_apply, x, xStar, uStar, vStar, μT] at hrun_id' hterm_id' ⊢
  rw [hadd_sub, ← hrun_id', ← hterm_id', hadd_term]; ring

/-- **Optimality and control uniqueness for Example 1 (`L864-886`)**: for any symmetric PSD
terminal matrix `Q` and any `IsHamiltonianSolution` `(X, Y, Z)` of `(ex1H, ex1Phi Q)`, the
feedback pair `(uStar, vStar) = (1_{[0,T]} H_y, 1_{[0,T]} H_z)` is an `IsOptimalControl` whose
trajectory coincides with `X`, and every optimal control agrees `((timeMeasure T).prod P)`-a.e.
with `(uStar, vStar)`. -/
theorem ex1_optimalControl_of_isHamiltonianSolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Q.IsSymm) (hQ_psd : Q.PosSemidef)
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n 1}
    (hsol : IsHamiltonianSolution hB T a ex1H (ex1Phi Q) X Y Z) :
    let uStar : ℝ≥0 → Ω → State n :=
      fun t ω ↦ if t ≤ T then hamGradY ex1H t (X t ω) (Y t ω) (Z t ω) else 0
    let vStar : ℝ≥0 → Ω → MatrixSpace n 1 :=
      fun t ω ↦ if t ≤ T then hamGradZ ex1H t (X t ω) (Y t ω) (Z t ω) else 0
    IsOptimalControl hB T a ex1H (ex1Phi Q) uStar vStar ∧
    controlledState hB a uStar vStar ≡ᵐ[P] X ∧
    ∀ u v, IsOptimalControl hB T a ex1H (ex1Phi Q) u v →
      Function.uncurry u =ᵐ[(timeMeasure T).prod P] Function.uncurry uStar ∧
      Function.uncurry v =ᵐ[(timeMeasure T).prod P] Function.uncurry vStar ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, controlledState hB a u v t ω = controlledState hB a uStar vStar t ω) := by
  have := hB.isProbabilityMeasure
  intro uStar vStar
  have hadmStar := ex1_admissible_star hB hc Q hsol
  have hQ_nn (x : State n) : 0 ≤ ⟪WithLp.toLp 2 (Q *ᵥ x.ofLp), x⟫_ℝ := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, dotProduct,
      star_trivial, mul_comm] using hQ_psd.dotProduct_mulVec_nonneg x.ofLp
  have hopt : IsOptimalControl hB T a ex1H (ex1Phi Q) uStar vStar := by
    rw [isOptimalControl_iff]
    refine ⟨hadmStar, fun u v hadm ↦ ?_⟩
    obtain ⟨_, _, _, hgap⟩ :=
      ex1_costFunctional_sub_of_isHamiltonianSolution hB hc hQ_symm hsol hadm
    have h1 : 0 ≤ ∫ p, (‖(u p.1 p.2 - controlledState hB a u v p.1 p.2) -
        (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 + (1 / 4 : ℝ) * ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2)
        ∂((timeMeasure T).prod P) := integral_nonneg fun _ ↦ by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∫ ω, ⟪WithLp.toLp 2 (Q *ᵥ (controlledState hB a u v T ω -
        X T ω).ofLp), controlledState hB a u v T ω - X T ω⟫_ℝ ∂P :=
      mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ hQ_nn _)
    linarith
  have hxStar_ind : controlledState hB a uStar vStar ≡ᵐ[P] X :=
    (ex1_costFunctional_sub_of_isHamiltonianSolution hB hc hQ_symm hsol hadmStar).1
  refine ⟨hopt, hxStar_ind, fun u v hopt' ↦ ?_⟩
  have hadm := (isOptimalControl_iff.mp hopt').1
  obtain ⟨_, hgap_int, _, hgap⟩ :=
    ex1_costFunctional_sub_of_isHamiltonianSolution hB hc hQ_symm hsol hadm
  have hle1 := (isOptimalControl_iff.mp hopt).2 u v hadm
  have hle2 := (isOptimalControl_iff.mp hopt').2 uStar vStar hadmStar
  have hI1_nn : 0 ≤ ∫ p, (‖(u p.1 p.2 - controlledState hB a u v p.1 p.2) -
      (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 + (1 / 4 : ℝ) * ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2)
      ∂((timeMeasure T).prod P) := integral_nonneg fun _ ↦ by positivity
  have hI2_nn : 0 ≤ (1 / 2 : ℝ) * ∫ ω, ⟪WithLp.toLp 2 (Q *ᵥ (controlledState hB a u v T ω -
      X T ω).ofLp), controlledState hB a u v T ω - X T ω⟫_ℝ ∂P :=
    mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ hQ_nn _)
  have hI1_zero : ∫ p, (‖(u p.1 p.2 - controlledState hB a u v p.1 p.2) -
      (uStar p.1 p.2 - X p.1 p.2)‖ ^ 2 + (1 / 4 : ℝ) * ‖v p.1 p.2 - vStar p.1 p.2‖ ^ 2)
      ∂((timeMeasure T).prod P) = 0 := by linarith
  have hae_zero : ∀ᵐ p ∂((timeMeasure T).prod P),
      (u p.1 p.2 - controlledState hB a u v p.1 p.2 = uStar p.1 p.2 - X p.1 p.2) ∧
        v p.1 p.2 = vStar p.1 p.2 := by
    refine ((integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hgap_int).mp hI1_zero).mono
      fun p hp ↦ ?_
    dsimp only [Pi.zero_apply] at hp
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg ‖v p.1 p.2 - vStar p.1 p.2‖]))),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg ‖(u p.1 p.2 - controlledState hB a u v p.1 p.2) -
          (uStar p.1 p.2 - X p.1 p.2)‖])))⟩
  let uT : ℝ≥0 → Ω → State n := fun t ω ↦ if t ≤ T then u t ω else 0
  let vT : ℝ≥0 → Ω → MatrixSpace n 1 := fun t ω ↦ if t ≤ T then v t ω else 0
  obtain ⟨hadmT, _, htrunc_le⟩ := controlledState_trunc_indist hB hc T a hadm
  let xT := controlledState hB a uT vT
  let μT := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod_ec1 (P := P) T
  have hx_ae_μT : Function.uncurry xT =ᵐ[μT] Function.uncurry (controlledState hB a u v) :=
    (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
      htrunc_le |>.and hT_ae |>.mono fun p ⟨hω, hpT⟩ ↦ hω p.1 hpT
  have hΔx_lin : IsLinearItoSDESolution ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (fun t ↦ if t ≤ T then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) 0 0 0 0 (xT - X) := by
    have hdiff := (isVectorMultiItoProcess_controlledState hB hc a hadmT).sub hc hsol.itoX
    rw [show (fun _ ↦ a) - (fun _ ↦ a) = (0 : Ω → State n) from by ext; simp] at hdiff
    have hdrift_bi (i : Fin n) : BrownianIntegrable ℱ P
        (fun t ω ↦ (if t ≤ T then (xT - X) t ω else 0).ofLp i) := by
      have h1 := ((isVectorMultiItoProcess_controlledState hB hc a hadmT).brownianIntegrable_coord
        hc i).sub (hsol.itoX.brownianIntegrable_coord hc i)
      dsimp only [xT]
      simpa only [Pi.sub_apply, PiLp.sub_apply, apply_ite (fun w : State n ↦ w.ofLp i),
        PiLp.zero_apply] using h1.ite_le_const T
    have hbi0 (i : Fin n) : BrownianIntegrable ℱ P
        (fun t ω ↦ (if t ≤ T then (0 : State n) else 0).ofLp i) := by
      rw [show (fun t ω ↦ (if t ≤ T then (0 : State n) else 0).ofLp i) = 0 from by ext; simp]
      exact (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    rw [isLinearItoSDESolution_iff_isVectorMultiItoProcess,
      show (fun s ω ↦ WithLp.toLp 2 ((if s ≤ T then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) *ᵥ
        ((xT - X) s ω).ofLp) + (0 : ℝ≥0 → Ω → State n) s ω) =
        fun t ω ↦ if t ≤ T then (xT - X) t ω else 0 from by
          ext t ω i; by_cases ht : t ≤ T <;> simp [ht],
      show (fun k s ω ↦ WithLp.toLp 2 ((0 : Fin 1 → ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) k s *ᵥ
        ((xT - X) s ω).ofLp) + (0 : Fin 1 → ℝ≥0 → Ω → State n) k s ω) =
        fun _ t ω ↦ if t ≤ T then (0 : State n) else 0 from by ext; simp]
    have hdiff' : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        (xT - X) 0
        (fun t ω ↦ if t ≤ T then uT t ω - hamGradY ex1H t (X t ω) (Y t ω) (Z t ω) else 0)
        (fun j t ω ↦ if t ≤ T then
          matrixCol (vT t ω) j - matrixCol (hamGradZ ex1H t (X t ω) (Y t ω) (Z t ω)) j
          else 0) := by
      rwa [show ((fun t ω ↦ if t ≤ T then u t ω else 0) - fun t ω ↦
          if t ≤ T then hamGradY ex1H t (X t ω) (Y t ω) (Z t ω) else 0) =
          fun t ω ↦ if t ≤ T then uT t ω - hamGradY ex1H t (X t ω) (Y t ω) (Z t ω) else 0 from by
          ext t ω; by_cases ht : t ≤ T <;> simp [uT, ht],
        show ((fun j t ω ↦ matrixCol (if t ≤ T then v t ω else 0) j) - fun j t ω ↦
          if t ≤ T then matrixCol (hamGradZ ex1H t (X t ω) (Y t ω) (Z t ω)) j else 0) =
          fun j t ω ↦ if t ≤ T then
            matrixCol (vT t ω) j - matrixCol (hamGradZ ex1H t (X t ω) (Y t ω) (Z t ω)) j
            else 0 from by
          ext j t ω i; by_cases ht : t ≤ T <;> simp [vT, ht]] at hdiff
    refine hdiff'.congr_ite_drift_diff hc hdrift_bi (fun _ ↦ hbi0) ?_ fun j ↦ ?_
    · filter_upwards [hT_ae, hx_ae_μT, hae_zero] with p hpT hx_eq ⟨huv, _⟩
      dsimp only [Function.uncurry, Pi.sub_apply] at hx_eq ⊢
      have huStar_eq : uStar p.1 p.2 = hamGradY ex1H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) :=
        ite_eq_left hpT
      rw [ite_eq_left hpT, ite_eq_left hpT, show uT p.1 p.2 = u p.1 p.2 from ite_eq_left hpT,
        ← huStar_eq, hx_eq]
      rw [sub_eq_sub_iff_sub_eq_sub] at huv; exact huv
    · filter_upwards [hT_ae, hae_zero] with p hpT ⟨_, hv_eq⟩
      dsimp only [Function.uncurry, Pi.sub_apply]
      have hvStar_eq : vStar p.1 p.2 = hamGradZ ex1H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) :=
        ite_eq_left hpT
      rw [ite_eq_left hpT, ite_eq_left hpT, show vT p.1 p.2 = v p.1 p.2 from ite_eq_left hpT,
        ← hvStar_eq, hv_eq, sub_self]
  have hx_ind : xT ≡ᵐ[P] X := by
    have h0 := hΔx_lin.indist hc (fun _ i j ↦ ⟨1, fun _ ⟨_, _, hs⟩ ↦ hs ▸ by
        dsimp only; split_ifs <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩)
      (fun _ _ _ _ ↦ ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ by simp⟩)
      EventuallyEq.rfl (isLinearItoSDESolution_zero_ec1 hB hc _)
    exact h0.mono fun ω h t ↦ sub_eq_zero.mp (h t)
  have hx_X_μT : Function.uncurry (controlledState hB a u v) =ᵐ[μT] Function.uncurry X := by
    filter_upwards [hx_ae_μT,
      (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
        hx_ind] with p h1 h2
    exact h1.symm.trans (h2 p.1)
  refine ⟨?_, hae_zero.mono fun _ h ↦ h.2, ?_⟩
  · filter_upwards [hae_zero, hx_X_μT] with p ⟨huv, _⟩ hxx
    dsimp only [Function.uncurry] at hxx ⊢; rw [hxx] at huv; exact sub_left_inj.mp huv
  · filter_upwards [htrunc_le, hx_ind, hxStar_ind] with ω h1 h2 h3 t ht
    exact (h1 t ht).symm.trans ((h2 t).trans (h3 t).symm)

/-- **Full control-Hamiltonian equivalence for Example 1 (`L864-886`)**: for any symmetric PSD
terminal matrix `Q` admitting a solution `(X₀, Y₀, Z₀)` of `\eqref{Ex2Hsys}`, an admissible
control `(u, v)` is optimal iff its truncated controlled state lifts to an `IsHamiltonianSolution`
`(xTrunc, Y, Z)` with `(u, v) = (H_y, H_z)(t, xTrunc, Y, Z)` a.e. on `[0, T]`. -/
theorem ex1_isOptimalControl_iff_hamiltonianSystem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Q.IsSymm) (hQ_psd : Q.PosSemidef)
    {X₀ Y₀ : ℝ≥0 → Ω → State n} {Z₀ : ℝ≥0 → Ω → MatrixSpace n 1}
    (hsol₀ : IsHamiltonianSolution hB T a ex1H (ex1Phi Q) X₀ Y₀ Z₀)
    {u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n 1}
    (hadm : IsAdmissibleControl ℱ P u v) :
    let xTrunc := controlledState hB a (fun t ω ↦ if t ≤ T then u t ω else 0)
      (fun t ω ↦ if t ≤ T then v t ω else 0)
    IsOptimalControl hB T a ex1H (ex1Phi Q) u v ↔
      ∃ (Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n 1),
        IsHamiltonianSolution hB T a ex1H (ex1Phi Q) xTrunc Y Z ∧
        Function.uncurry u =ᵐ[(timeMeasure T).prod P]
          (fun p ↦ hamGradY ex1H p.1 (xTrunc p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) ∧
        Function.uncurry v =ᵐ[(timeMeasure T).prod P]
          fun p ↦ hamGradZ ex1H p.1 (xTrunc p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) := by
  have := hB.isProbabilityMeasure
  intro xTrunc
  let μT := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod_ec1 (P := P) T
  have hlip := satisfiesAssu1Lipschitz_ex1H n T Q
  have hf_assu := satisfiesAssu2_legendreCost_ex1H n T
  have hΦ_cd := ex1Phi_contDiff Q
  have hΦ_gr := phiGrad_linear_growth (satisfiesAssu1Lipschitz_iff.mp hlip).1
    (satisfiesAssu1Lipschitz_iff.mp hlip).2.2
  have hf_meas := measurable_ite_legendreCost_of_fib (fun t _ ↦ contDiff_ex1H n t)
    (fun w ↦ by simp_rw [ex1H_apply]; exact measurable_const) (ex1_fib n T)
  obtain ⟨_, hx₀_ind, huniq⟩ :=
    ex1_optimalControl_of_isHamiltonianSolution hB hc hQ_symm hQ_psd hsol₀
  constructor
  · intro hopt
    obtain ⟨hu_eq, hv_eq, _⟩ := huniq u v hopt
    have hadmStar := ex1_admissible_star hB hc Q hsol₀
    obtain ⟨hx_tr_ind, _⟩ := controlledState_trunc_ae_eq_of_ae_eq hB hc T a hadm hadmStar
      (by
        filter_upwards [hT_ae, hu_eq] with p hpT hu
        dsimp only [Function.uncurry] at hu ⊢; simp only [hpT, ↓reduceIte] at hu ⊢; exact hu)
      (by
        filter_upwards [hT_ae, hv_eq] with p hpT hv
        dsimp only [Function.uncurry] at hv ⊢; simp only [hpT, ↓reduceIte] at hv ⊢; exact hv)
    have hx_ind : xTrunc ≡ᵐ[P] X₀ := by
      have heq_s : controlledState hB a
          (fun t ω ↦ if t ≤ T then (if t ≤ T then hamGradY ex1H t (X₀ t ω) (Y₀ t ω) (Z₀ t ω)
            else 0) else 0)
          (fun t ω ↦ if t ≤ T then (if t ≤ T then hamGradZ ex1H t (X₀ t ω) (Y₀ t ω) (Z₀ t ω)
            else 0) else 0) =
          controlledState hB a (fun t ω ↦ if t ≤ T then hamGradY ex1H t (X₀ t ω) (Y₀ t ω)
            (Z₀ t ω) else 0)
            (fun t ω ↦ if t ≤ T then hamGradZ ex1H t (X₀ t ω) (Y₀ t ω) (Z₀ t ω) else 0) := by
        congr 1 <;> ext t ω <;> by_cases ht : t ≤ T <;> simp [ht]
      exact (heq_s ▸ hx_tr_ind).trans hx₀_ind
    have hx_μT : Function.uncurry xTrunc =ᵐ[μT] Function.uncurry X₀ :=
      (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually
        hx_ind |>.mono fun p hp ↦ hp p.1
    obtain ⟨hadmT, _, _⟩ := controlledState_trunc_indist hB hc T a hadm
    have hxT_ito := isVectorMultiItoProcess_controlledState hB hc a hadmT
    obtain ⟨hY_bi, hZ_bi', hX_bi⟩ := brownianIntegrable_hamGrads_comp (fun t _ ↦ contDiff_ex1H n t)
      (fun w ↦ by simp_rw [ex1H_apply]; exact measurable_const) (ex1_fib n T) hlip hf_assu
      (hxT_ito.brownianIntegrable_coord hc) (hsol₀.itoY.brownianIntegrable_coord hc)
      hsol₀.brownianIntegrable_Z
    have hZ_bi : ∀ j : Fin 1, ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then matrixCol (hamGradZ ex1H t (xTrunc t ω) (Y₀ t ω) (Z₀ t ω)) j
          else 0).ofLp i) := fun j i ↦ by
      have heq : (fun t ω ↦ (if t ≤ T then matrixCol (hamGradZ ex1H t (xTrunc t ω) (Y₀ t ω)
          (Z₀ t ω)) j else 0).ofLp i) = fun t ω ↦ (if t ≤ T then hamGradZ ex1H t (xTrunc t ω)
          (Y₀ t ω) (Z₀ t ω) else 0).ofLp (i, j) := by
        ext t ω; by_cases ht : t ≤ T <;> simp [ht]
      rw [heq]; exact hZ_bi' i j
    have hX_ham : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        xTrunc (fun _ ↦ a)
        (fun t ω ↦ if t ≤ T then hamGradY ex1H t (xTrunc t ω) (Y₀ t ω) (Z₀ t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ ex1H t (xTrunc t ω) (Y₀ t ω) (Z₀ t ω)) j
          else 0) := by
      have hxT_ite : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
          xTrunc (fun _ ↦ a) (fun t ω ↦ if t ≤ T then u t ω else 0)
          (fun j t ω ↦ if t ≤ T then matrixCol (v t ω) j else 0) := by
        rwa [show (fun j t ω ↦ if t ≤ T then matrixCol (v t ω) j else 0) =
            fun j t ω ↦ matrixCol (if t ≤ T then v t ω else 0) j from by
          ext j t ω i; by_cases ht : t ≤ T <;> simp [ht]]
      refine hxT_ite.congr_ite_drift_diff hc hY_bi hZ_bi ?_ fun j ↦ ?_
      · filter_upwards [hT_ae, hu_eq, hx_μT] with p hpT hu hx
        dsimp only [Function.uncurry] at hu hx ⊢
        simp only [hpT, ↓reduceIte] at hu ⊢; rw [hu, hx]
      · filter_upwards [hT_ae, hv_eq, hx_μT] with p hpT hv hx
        dsimp only [Function.uncurry] at hv hx ⊢
        simp only [hpT, ↓reduceIte] at hv ⊢; rw [hv, hx]
    have hZ₀_bi' : ∀ j : Fin 1, ∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦
        (if t ≤ T then matrixCol (Z₀ t ω) j else 0).ofLp i) := fun j i ↦ by
      have heq : (fun t ω ↦ (if t ≤ T then matrixCol (Z₀ t ω) j else 0).ofLp i) =
          fun t ω ↦ if t ≤ T then (Z₀ t ω).ofLp (i, j) else 0 := by
        ext t ω; by_cases ht : t ≤ T <;> simp [ht]
      rw [heq]; exact (hsol₀.brownianIntegrable_Z i j).ite_le_const T
    have hY_ham : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        Y₀ (Y₀ 0)
        (fun t ω ↦ if t ≤ T then -hamGradX ex1H t (xTrunc t ω) (Y₀ t ω) (Z₀ t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (Z₀ t ω) j else 0) := by
      refine hsol₀.itoY.congr_ite_drift_diff hc hX_bi hZ₀_bi' ?_ fun _ ↦ EventuallyEq.rfl
      filter_upwards [hT_ae, hx_μT] with p hpT hx
      dsimp only [Function.uncurry] at hx ⊢; rw [ite_eq_left hpT, ite_eq_left hpT, hx]
    have hy_T : Y₀ T =ᵐ[P] fun ω ↦ -phiGrad (ex1Phi Q) (xTrunc T ω) := by
      filter_upwards [hsol₀.terminal_ae, hx_ind.ae_eq_eval T] with ω hT hx
      rw [hT, hx]
    refine ⟨Y₀, Z₀, (isHamiltonianSolution_iff).mpr ⟨hX_ham, hY_ham, hy_T,
      hsol₀.brownianIntegrable_Z⟩, ?_, ?_⟩
    · filter_upwards [hT_ae, hu_eq, hx_μT] with p hpT hu hx
      dsimp only [Function.uncurry] at hu hx ⊢; rw [hu, ite_eq_left hpT, hx]
    · filter_upwards [hT_ae, hv_eq, hx_μT] with p hpT hv hx
      dsimp only [Function.uncurry] at hv hx ⊢; rw [hv, ite_eq_left hpT, hx]
  · rintro ⟨Y, Z, hsol, hu_eq, hv_eq⟩
    let u₁ : ℝ≥0 → Ω → State n :=
      fun t ω ↦ if t ≤ T then hamGradY ex1H t (xTrunc t ω) (Y t ω) (Z t ω) else 0
    let v₁ : ℝ≥0 → Ω → MatrixSpace n 1 :=
      fun t ω ↦ if t ≤ T then hamGradZ ex1H t (xTrunc t ω) (Y t ω) (Z t ω) else 0
    obtain ⟨hopt₁, _, _⟩ := ex1_optimalControl_of_isHamiltonianSolution hB hc hQ_symm hQ_psd hsol
    have hu_μT : Function.uncurry u =ᵐ[μT] Function.uncurry u₁ := by
      filter_upwards [hT_ae, hu_eq] with p hpT hu
      dsimp only [Function.uncurry] at hu ⊢; dsimp only [u₁]; rw [ite_eq_left hpT, hu]
    have hv_μT : Function.uncurry v =ᵐ[μT] Function.uncurry v₁ := by
      filter_upwards [hT_ae, hv_eq] with p hpT hv
      dsimp only [Function.uncurry] at hv ⊢; dsimp only [v₁]; rw [ite_eq_left hpT, hv]
    obtain ⟨_, hx_le⟩ := controlledState_trunc_ae_eq_of_ae_eq hB hc T a hadm
      (isOptimalControl_iff.mp hopt₁).1 hu_μT hv_μT
    obtain ⟨_, _, hJ⟩ := integrable_costFunctional_of_admissible hB hc T a ex1H (ex1Phi Q) 2
      hΦ_cd hΦ_gr hf_assu hf_meas hadm
    obtain ⟨_, _, hJ₁⟩ := integrable_costFunctional_of_admissible hB hc T a ex1H (ex1Phi Q) 2
      hΦ_cd hΦ_gr hf_assu hf_meas (isOptimalControl_iff.mp hopt₁).1
    have hcost_eq : costFunctional hB T a ex1H (ex1Phi Q) u v =
        costFunctional hB T a ex1H (ex1Phi Q) u₁ v₁ := by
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
        dsimp only [Function.uncurry] at hx hu hv ⊢; rw [hx, hu, hv]
      · exact integral_congr_ae (hT_eq.mono fun ω hω ↦ congrArg (ex1Phi Q) hω)
    rw [isOptimalControl_iff]
    exact ⟨hadm, fun u' v' hadm' ↦ hcost_eq ▸ (isOptimalControl_iff.mp hopt₁).2 u' v' hadm'⟩

/-- **Benchmark optimal control for Example 1 (`L864-907`)**: for `ex1BenchmarkMatrix n lam`
(`1 ≤ n`, `0 ≤ lam ≤ 1`), the Riccati feedback `u*(t) = (I_n - 1/2 K_t) x_t 1_{[0, T]}` and
`v* = 0` form the globally unique `IsOptimalControl` on `[0, T]` with trajectory `ex1StateX` and
running cost `‖u - x‖^2 + (1 / 4) ‖v‖^2`. -/
theorem ex1_benchmark_optimalControl
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} (hn : 1 ≤ n) {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) (a : State n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let Q := ex1BenchmarkMatrix n lam
    let X₀ : ℝ≥0 → Ω → State n := fun t _ ↦ ex1StateX n lam T a t
    let Y₀ : ℝ≥0 → Ω → State n := fun t ω ↦
      -WithLp.toLp 2 (ex1RiccatiK n lam T (min (t : ℝ) (T : ℝ)) *ᵥ (X₀ t ω).ofLp)
    let uStar : ℝ≥0 → Ω → State n := fun t ω ↦ if t ≤ T then
      X₀ t ω - (1 / 2 : ℝ) • WithLp.toLp 2 (ex1RiccatiK n lam T (t : ℝ) *ᵥ (X₀ t ω).ofLp)
      else 0
    IsOptimalControl hB T a ex1H (ex1Phi Q) uStar 0 ∧
    controlledState hB a uStar 0 ≡ᵐ[P] X₀ ∧
    (∀ u v, IsOptimalControl hB T a ex1H (ex1Phi Q) u v →
      Function.uncurry u =ᵐ[(timeMeasure T).prod P] Function.uncurry uStar ∧
      Function.uncurry v =ᵐ[(timeMeasure T).prod P] 0 ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, controlledState hB a u v t ω = ex1StateX n lam T a t)) ∧
    (∀ c : ℝ, a = c • ex2OneVec n → ∀ ω : Ω,
      Y₀ 0 ω = -(riccatiScalar T (1 + ((n : ℝ) - 1) * lam) 0 * c) • ex2OneVec n) := by
  intro Q X₀ Y₀ uStar
  have hsol : IsHamiltonianSolution hB T a ex1H (ex1Phi Q) X₀ Y₀ 0 :=
    isHamiltonianSolution_ex1_of_riccati hB hc (isSymm_ex1BenchmarkMatrix n lam)
      (ex1RiccatiK_T hn lam T)
      (fun t ht i j ↦ hasDerivAt_ex1RiccatiK hn h0 h1 T ht.2 i j)
      (isVectorMultiItoProcess_ex1StateX hn hB hc T a h0 h1)
  obtain ⟨hopt, hx_ind, huniq⟩ := ex1_optimalControl_of_isHamiltonianSolution hB hc
    (isSymm_ex1BenchmarkMatrix n lam) (posSemidef_ex1BenchmarkMatrix h0 h1) hsol
  have hu_eq : (fun t ω ↦ if t ≤ T then
      hamGradY ex1H t (X₀ t ω) (Y₀ t ω) ((0 : ℝ≥0 → Ω → MatrixSpace n 1) t ω) else 0) = uStar := by
    ext t ω i; by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte, hamGradY_ex1H, uStar, Y₀, min_eq_left (NNReal.coe_le_coe.mpr ht)]
      simp [sub_eq_add_neg]
    · simp [ht, uStar]
  have hv_eq : (fun t ω ↦ if t ≤ T then hamGradZ ex1H t (X₀ t ω) (Y₀ t ω)
      ((0 : ℝ≥0 → Ω → MatrixSpace n 1) t ω) else 0) = 0 := by
    ext t ω p; split_ifs <;> simp [hamGradZ_ex1H]
  rw [hu_eq, hv_eq] at hopt hx_ind huniq
  refine ⟨hopt, hx_ind, fun u v hopt' ↦ ?_, fun c ha ω ↦ ?_⟩
  · obtain ⟨hu', hv', hx'⟩ := huniq u v hopt'
    exact ⟨hu', hv', (hx'.and hx_ind).mono fun ω ⟨h1, h2⟩ t ht ↦ (h1 t ht).trans (h2 t)⟩
  · have hX0 : (X₀ 0 ω).ofLp = (c • ex2OneVec n).ofLp := by
      change (ex1StateX n lam T a 0).ofLp = _; rw [ex1StateX_zero hn h0 h1 T a, ha]
    have hPa : ex1AllOnesProj n *ᵥ (c • ex2OneVec n).ofLp = (c • ex2OneVec n).ofLp := by
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, ex1AllOnesProj_mulVec_oneVec hn]
    dsimp only [Y₀]; rw [ex1RiccatiK_def]; dsimp only
    rw [NNReal.coe_zero, min_eq_left T.coe_nonneg, hX0, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPa, sub_self, smul_zero, zero_add,
      WithLp.ofLp_smul, smul_smul]; ext i; simp

end Example1Controls

end Papers.arxiv_2111_02636

end

end
