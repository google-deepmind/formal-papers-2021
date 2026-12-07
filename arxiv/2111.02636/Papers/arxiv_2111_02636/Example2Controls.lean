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

import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 4.2 Optimal Control Formulation for Example 2 (`L1029-1070`)

Formalizes the affine-control Legendre-Fenchel biconjugacy, controlled-state lift, conditional and
global expectation formulas for $y_0$, and a concrete non-vacuity witness on
`piGluedWienerProcess (Fin 1)` for Example 2 (`L1029-1072`) of `arXiv:2111.02636v2` under standard
Lean axioms.

## Main declarations

* `ex2_extendedHamiltonian_biconjugacy`: Legendre-Fenchel biconjugacy and completing-the-square
  maximizer characterization for `ex2CtrlExtendedH`.
* `ex2_controlled_of_isHamiltonianSolution`: lifting any diagonal non-degenerate Hamiltonian
  solution to `\eqref{Ex3StateX}` and deriving the conditional/expectation formulas (`L1068-1070`).
* `ex2_y0_expectation_of_controlledBSDE`: direct expectation formula for $y_0$ from the controlled
  extended-Hamiltonian BSDE.
* `exists_nontrivial_ex2_control_witness`: explicit non-vacuity witness for Example 2 at `T = 1/10`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02636

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 0. Private Helpers -/

section Helpers

private lemma ae_ae_prod_right_ec2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {p : ℝ≥0 × Ω → Prop}
    (hp : ∀ᵐ q ∂((timeMeasure T).prod P), p q) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), p (s, ω) :=
  Measure.ae_ae_of_ae_prod <|
    (Measure.measurePreserving_swap
      (μ := P) (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae.eventually hp

end Helpers

/-! ### 1. Example 2: Affine Control Biconjugacy and Envelope $y_0$ Formula (`L1029-1070`) -/

section Example2Controls

/-- **Affine-control Legendre-Fenchel biconjugacy for Example 2 (`L1044-1064`)**:
1. On diagonal dual variables `(y, diagMatrix z)`, `dualPreFunc ex2H` reduces to the affine
   control inner product minus `ex2HVec`.
2. On the non-degenerate locus `cos x_i ≠ 0 ∧ sin x_i ≠ 0`, `legendreCost ex2H` at
   `(ex2CtrlDrift x u, ex2CtrlDiff x v)` equals `1/2 (‖x‖^2 + ‖u‖^2 + ‖v‖^2)`.
3. Completing the square shows `ex2CtrlExtendedH x u v y z = ex2HVec x y z - 1/2 (‖u - y ∘ cos x‖^2
   + ‖v - z ∘ sin x‖^2)`, so the maximum over `(u, v)` recovers `ex2HVec x y z` uniquely at
   `(y ∘ cos x, z ∘ sin x)`. -/
theorem ex2_extendedHamiltonian_biconjugacy {n : ℕ} (t : ℝ≥0) (x u v y z : State n) :
    dualPreFunc ex2H t x (ex2CtrlDrift x u) (ex2CtrlDiff x v) y (diagMatrix z) =
      ⟪y, ex2CtrlDrift x u⟫_ℝ + ⟪z, hadamardProd (ex2SinVec x) (v + ex2OneVec n)⟫_ℝ -
        ex2HVec x y z ∧
    ex2CtrlExtendedH x u v y z = ex2HVec x y z -
      (1 / 2 : ℝ) * (‖u - hadamardProd y (ex2CosVec x)‖ ^ 2 +
        ‖v - hadamardProd z (ex2SinVec x)‖ ^ 2) ∧
    ex2CtrlExtendedH x u v y z ≤ ex2HVec x y z ∧
    (IsMaxOn (fun uv : State n × State n ↦ ex2CtrlExtendedH x uv.1 uv.2 y z) Set.univ (u, v) ↔
      u = hadamardProd y (ex2CosVec x) ∧ v = hadamardProd z (ex2SinVec x)) ∧
    ((∀ i : Fin n, Real.cos (x.ofLp i) ≠ 0 ∧ Real.sin (x.ofLp i) ≠ 0) →
      legendreCost ex2H t x (ex2CtrlDrift x u) (ex2CtrlDiff x v) =
        (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
  have hval (u' v' : State n) : ex2CtrlExtendedH x u' v' y z = ex2HVec x y z -
      (1 / 2 : ℝ) * (‖u' - hadamardProd y (ex2CosVec x)‖ ^ 2 +
        ‖v' - hadamardProd z (ex2SinVec x)‖ ^ 2) := by
    rw [ex2CtrlExtendedH_apply, ex2HVec_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ex2CtrlDrift_ofLp,
      hadamardProd_ofLp, ex2SinVec_ofLp, ex2CosVec_ofLp, PiLp.add_apply, ex2OneVec_ofLp,
      EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq : ex2CtrlExtendedH x u v y z = ex2HVec x y z -
      (1 / 2 : ℝ) * (‖u - hadamardProd y (ex2CosVec x)‖ ^ 2 +
        ‖v - hadamardProd z (ex2SinVec x)‖ ^ 2) := hval u v
  have hmax : IsMaxOn (fun uv : State n × State n ↦ ex2CtrlExtendedH x uv.1 uv.2 y z)
      Set.univ (u, v) ↔ u = hadamardProd y (ex2CosVec x) ∧ v = hadamardProd z (ex2SinVec x) := by
    constructor
    · intro hm
      have hge : ex2CtrlExtendedH x (hadamardProd y (ex2CosVec x)) (hadamardProd z (ex2SinVec x))
          y z ≤ ex2CtrlExtendedH x u v y z :=
        hm (Set.mem_univ (hadamardProd y (ex2CosVec x), hadamardProd z (ex2SinVec x)))
      rw [hval, hval, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero,
        sub_zero] at hge
      exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
          (by nlinarith [sq_nonneg ‖v - hadamardProd z (ex2SinVec x)‖]))),
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
          (by nlinarith [sq_nonneg ‖u - hadamardProd y (ex2CosVec x)‖])))⟩
    · rintro ⟨rfl, rfl⟩ uv _
      change ex2CtrlExtendedH x uv.1 uv.2 y z ≤
        ex2CtrlExtendedH x (hadamardProd y (ex2CosVec x)) (hadamardProd z (ex2SinVec x)) y z
      rw [hval, hval, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero,
        sub_zero]
      linarith [sq_nonneg ‖uv.1 - hadamardProd y (ex2CosVec x)‖,
        sq_nonneg ‖uv.2 - hadamardProd z (ex2SinVec x)‖]
  refine ⟨?_, hsq, ?_, hmax, fun hx ↦ legendreCost_ex2H_controlled t hx⟩
  · rw [dualPreFunc_apply, ex2H_mkPhase_diagMatrix, ex2CtrlDiff_apply,
      inner_diagMatrix_right, diagVec_diagMatrix]
  · rw [hsq]
    nlinarith [sq_nonneg ‖u - hadamardProd y (ex2CosVec x)‖,
      sq_nonneg ‖v - hadamardProd z (ex2SinVec x)‖]

/-- **Controlled lifting and adjoint representation for Example 2 (`L1030-1070`)**: given any
`IsHamiltonianSolution hB T a ex2H ex2Phi X Y Z` with diagonal diffusion
`Z t ω = diagMatrix (zVec t ω)` whose state satisfies `cos(X_i) ≠ 0 ∧ sin(X_i) ≠ 0`
`((timeMeasure T).prod P)`-a.e., the controls `U = Y ∘ cos X` and `V = zVec ∘ sin X` drive `X`
via `\eqref{Ex3StateX}`, verify `Y = ex2OptY X U` and `zVec = ex2OptZ X V` a.e., and yield the
exact conditional-expectation and expectation formulas (`L1068-1070`) for `Y t` and `Y 0`. -/
theorem ex2_controlled_of_isHamiltonianSolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n n}
    (zVec : ℝ≥0 → Ω → State n) (hdiag : ∀ t ω, Z t ω = diagMatrix (zVec t ω))
    (hnd : ∀ᵐ p ∂((timeMeasure T).prod P),
      ∀ i : Fin n, Real.cos ((X p.1 p.2).ofLp i) ≠ 0 ∧ Real.sin ((X p.1 p.2).ofLp i) ≠ 0)
    (hsol : IsHamiltonianSolution hB T a ex2H ex2Phi X Y Z) :
    let U : ℝ≥0 → Ω → State n := fun t ω ↦ hadamardProd (Y t ω) (ex2CosVec (X t ω))
    let V : ℝ≥0 → Ω → State n := fun t ω ↦ hadamardProd (zVec t ω) (ex2SinVec (X t ω))
    let hxCtrl (t : ℝ≥0) (ω : Ω) : State n := WithLp.toLp 2 fun i : Fin n ↦
      -(U t ω).ofLp i * Real.tan ((X t ω).ofLp i) * ((U t ω).ofLp i + 1) +
        (V t ω).ofLp i * Real.cot ((X t ω).ofLp i) * ((V t ω).ofLp i + 1) - (X t ω).ofLp i
    IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X (fun _ ↦ a)
      (fun t ω ↦ if t ≤ T then ex2CtrlDrift (X t ω) (U t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (ex2CtrlDiff (X t ω) (V t ω)) j else 0) ∧
    (∀ᵐ p ∂((timeMeasure T).prod P),
      Y p.1 p.2 = ex2OptY (X p.1 p.2) (U p.1 p.2) ∧
      zVec p.1 p.2 = ex2OptZ (X p.1 p.2) (V p.1 p.2) ∧
      hxCtrl p.1 p.2 = gradient (fun x' ↦ ex2CtrlExtendedH x' (U p.1 p.2) (V p.1 p.2)
        (ex2OptY (X p.1 p.2) (U p.1 p.2)) (ex2OptZ (X p.1 p.2) (V p.1 p.2))) (X p.1 p.2)) ∧
    (∀ t ≤ T, Y t =ᵐ[P] P[fun ω ↦
      (∫ s in Set.Ioc t T, hxCtrl s ω ∂nnvolume) - phiGrad ex2Phi (X T ω) | ℱ t]) ∧
    ∫ ω, Y 0 ω ∂P =
      ∫ ω, ((∫ s in Set.Ioc 0 T, hxCtrl s ω ∂nnvolume) - phiGrad ex2Phi (X T ω)) ∂P := by
  have := hB.isProbabilityMeasure
  intro U V hxCtrl
  have hX_ctrl : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      X (fun _ ↦ a) (fun t ω ↦ if t ≤ T then ex2CtrlDrift (X t ω) (U t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (ex2CtrlDiff (X t ω) (V t ω)) j else 0) := by
    have hdrift : (fun t ω ↦ if t ≤ T then hamGradY ex2H t (X t ω) (Y t ω) (Z t ω) else 0) =
        fun t ω ↦ if t ≤ T then ex2CtrlDrift (X t ω) (U t ω) else 0 := by
      ext t ω i; split_ifs <;> simp [hamGradY_ex2H, U]
    have hdiff : (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ ex2H t (X t ω) (Y t ω) (Z t ω)) j
        else 0) = fun j t ω ↦ if t ≤ T then matrixCol (ex2CtrlDiff (X t ω) (V t ω)) j else 0 := by
      ext j t ω i; split_ifs with ht
      · simp [hdiag t ω, hamGradZ_ex2H_diagMatrix, V, ex2CtrlDiff_apply]
      · rfl
    have hx := hsol.itoX; rwa [hdrift, hdiff] at hx
  have hpt : ∀ᵐ p ∂((timeMeasure T).prod P),
      Y p.1 p.2 = ex2OptY (X p.1 p.2) (U p.1 p.2) ∧
      zVec p.1 p.2 = ex2OptZ (X p.1 p.2) (V p.1 p.2) ∧
      hxCtrl p.1 p.2 = gradient (fun x' ↦ ex2CtrlExtendedH x' (U p.1 p.2) (V p.1 p.2)
        (ex2OptY (X p.1 p.2) (U p.1 p.2)) (ex2OptZ (X p.1 p.2) (V p.1 p.2))) (X p.1 p.2) ∧
      hamGradX ex2H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) = hxCtrl p.1 p.2 := by
    filter_upwards [hnd] with p hp
    have hY_eq : Y p.1 p.2 = ex2OptY (X p.1 p.2) (U p.1 p.2) := by
      ext i; have hc := (hp i).1; simp [U, ex2OptY_ofLp, hc]
    have hZ_eq : zVec p.1 p.2 = ex2OptZ (X p.1 p.2) (V p.1 p.2) := by
      ext i; have hs := (hp i).2; simp [V, ex2OptZ_ofLp, hs]
    have hgr := (gradient_ex2CtrlExtendedH_x hp (u := U p.1 p.2) (v := V p.1 p.2)).symm
    have hHx : hamGradX ex2H p.1 (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) = hxCtrl p.1 p.2 := by
      rw [hamGradX_ex2H, hdiag p.1 p.2]
      ext i; have hc := (hp i).1; have hs := (hp i).2
      simp only [diagMatrix_ofLp, ite_true, hxCtrl, U, V, hadamardProd_ofLp,
        ex2CosVec_ofLp, ex2SinVec_ofLp, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
      field_simp
    exact ⟨hY_eq, hZ_eq, hgr, hHx⟩
  have hy_bsde : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      Y (Y 0) (fun t ω ↦ if t ≤ T then -hamGradX ex2H t (X t ω) (Y t ω) (Z t ω) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) := by
    simpa only [matrixCol_def] using hsol.itoY
  have hce : ∀ t ≤ T, Y t =ᵐ[P] P[fun ω ↦
      (∫ s in Set.Ioc t T, hxCtrl s ω ∂nnvolume) - phiGrad ex2Phi (X T ω) | ℱ t] := by
    intro t ht
    have hbase := linearBSDE_zero_condExp_ae_eq hB hc hy_bsde hsol.terminal_ae ht
    have hω_ae := ae_ae_prod_right_ec2 (hpt.mono fun p hp ↦ hp.2.2.2)
    have hcongr_in : (fun ω ↦ -phiGrad ex2Phi (X T ω) +
        ∫ s in Set.Ioc t T, hamGradX ex2H s (X s ω) (Y s ω) (Z s ω) ∂nnvolume) =ᵐ[P]
        fun ω ↦ (∫ s in Set.Ioc t T, hxCtrl s ω ∂nnvolume) - phiGrad ex2Phi (X T ω) := by
      filter_upwards [hω_ae] with ω hω
      rw [timeMeasure_eq_nnvolume_restrict] at hω
      have hres : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc t T)),
          hamGradX ex2H s (X s ω) (Y s ω) (Z s ω) = hxCtrl s ω :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t))
          hω
      have hint_eq : (∫ s in Set.Ioc t T, hamGradX ex2H s (X s ω) (Y s ω) (Z s ω) ∂nnvolume) =
          ∫ s in Set.Ioc t T, hxCtrl s ω ∂nnvolume := integral_congr_ae hres
      rw [hint_eq, add_comm, ← sub_eq_add_neg]
    exact hbase.trans (condExp_congr_ae hcongr_in)
  refine ⟨hX_ctrl, hpt.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, hce, ?_⟩
  exact (integral_congr_ae (hce 0 zero_le)).trans (MeasureTheory.integral_condExp (ℱ.le 0))

/-- **Direct expectation formula for $y_0$ in Example 2 (`L1065-1070`)**: for any adapted
process tuple `(X, U, V, Y, Z)` solving the controlled extended-Hamiltonian BSDE
`-dY_t = h_x(t, X_t, U_t, V_t, Y^*(X_t, U_t), Z^*(X_t, V_t)) dt - Z_t dB_t` with terminal value
`Y_T = -Φ_x(X_T)` on the non-degenerate locus `cos X_i ≠ 0 ∧ sin X_i ≠ 0`, `Y t` equals the
conditional expectation of `∫_t^T (-U_s tan X_s (U_s + 1) + V_s cot X_s (V_s + 1) - X_s) ds -
Φ_x(X_T)` given `ℱ_t`, and `E[Y_0]` equals the corresponding global expectation (`L1068-1070`). -/
theorem ex2_y0_expectation_of_controlledBSDE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} (X U V Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n n)
    (hY : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      Y (Y 0) (fun t ω ↦ if t ≤ T then -gradient (fun x' ↦
        ex2CtrlExtendedH x' (U t ω) (V t ω) (ex2OptY (X t ω) (U t ω))
          (ex2OptZ (X t ω) (V t ω))) (X t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (Z t ω) j else 0))
    (hYT : Y T =ᵐ[P] fun ω ↦ -phiGrad ex2Phi (X T ω))
    (hnd : ∀ᵐ p ∂((timeMeasure T).prod P),
      ∀ i : Fin n, Real.cos ((X p.1 p.2).ofLp i) ≠ 0 ∧ Real.sin ((X p.1 p.2).ofLp i) ≠ 0) :
    let hxCtrl (t : ℝ≥0) (ω : Ω) : State n := WithLp.toLp 2 fun i : Fin n ↦
      -(U t ω).ofLp i * Real.tan ((X t ω).ofLp i) * ((U t ω).ofLp i + 1) +
        (V t ω).ofLp i * Real.cot ((X t ω).ofLp i) * ((V t ω).ofLp i + 1) - (X t ω).ofLp i
    (∀ t ≤ T, Y t =ᵐ[P] P[fun ω ↦
      (∫ s in Set.Ioc t T, hxCtrl s ω ∂nnvolume) - phiGrad ex2Phi (X T ω) | ℱ t]) ∧
    ∫ ω, Y 0 ω ∂P =
      ∫ ω, ((∫ s in Set.Ioc 0 T, hxCtrl s ω ∂nnvolume) - phiGrad ex2Phi (X T ω)) ∂P := by
  have := hB.isProbabilityMeasure
  intro hxCtrl
  have hY' : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      Y (Y 0) (fun t ω ↦ if t ≤ T then -gradient (fun x' ↦
        ex2CtrlExtendedH x' (U t ω) (V t ω) (ex2OptY (X t ω) (U t ω))
          (ex2OptZ (X t ω) (V t ω))) (X t ω) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) := by
    simpa only [matrixCol_def] using hY
  have hω_ae := ae_ae_prod_right_ec2 (hnd.mono fun p hp ↦ gradient_ex2CtrlExtendedH_x hp
    (u := U p.1 p.2) (v := V p.1 p.2))
  have hce (t : ℝ≥0) (ht : t ≤ T) : Y t =ᵐ[P] P[fun ω ↦
      (∫ s in Set.Ioc t T, hxCtrl s ω ∂nnvolume) - phiGrad ex2Phi (X T ω) | ℱ t] := by
    have hbase := linearBSDE_zero_condExp_ae_eq hB hc hY' hYT ht
    have hcongr_in : (fun ω ↦ -phiGrad ex2Phi (X T ω) + ∫ s in Set.Ioc t T,
        gradient (fun x' ↦ ex2CtrlExtendedH x' (U s ω) (V s ω) (ex2OptY (X s ω) (U s ω))
          (ex2OptZ (X s ω) (V s ω))) (X s ω) ∂nnvolume) =ᵐ[P]
        fun ω ↦ (∫ s in Set.Ioc t T, hxCtrl s ω ∂nnvolume) - phiGrad ex2Phi (X T ω) := by
      filter_upwards [hω_ae] with ω hω
      rw [timeMeasure_eq_nnvolume_restrict] at hω
      have hres := ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)) hω
      have hint_eq : (∫ s in Set.Ioc t T, gradient (fun x' ↦ ex2CtrlExtendedH x' (U s ω) (V s ω)
            (ex2OptY (X s ω) (U s ω)) (ex2OptZ (X s ω) (V s ω))) (X s ω) ∂nnvolume) =
          ∫ s in Set.Ioc t T, hxCtrl s ω ∂nnvolume := integral_congr_ae hres
      rw [hint_eq, add_comm, ← sub_eq_add_neg]
    exact hbase.trans (condExp_congr_ae hcongr_in)
  exact ⟨hce, (integral_congr_ae (hce 0 zero_le)).trans (MeasureTheory.integral_condExp (ℱ.le 0))⟩

/-- Concrete non-vacuity witness for Example 2 (`a = ex2OneVec 1`, `T = 1/10`, `L1072`) on
`piGluedWienerProcess (Fin 1)`: verifies non-degeneracy `cos 1 ≠ 0 ∧ sin 1 ≠ 0`, running cost
`3 / 2`, and the controlled BSDE expectation formula `Y 0 ω = -(11 / 10 : ℝ) • ex2OneVec 1`. -/
theorem exists_nontrivial_ex2_control_witness :
    let Ω := Fin 1 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 1)
    let B : Fin 1 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 1)
    let hm : ∀ t, StronglyMeasurable (fun ω (j : Fin 1) ↦ B j t ω) := fun t ↦
      (Measurable.of_eval fun j ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply j)).stronglyMeasurable
    let ℱ := Filtration.natural (fun u ω (j : Fin 1) ↦ B j u ω) hm
    let hB : IsFilteredIndepPreBrownian ℱ B P :=
      isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
    let T : ℝ≥0 := 1 / 10
    let a := ex2OneVec 1
    let X : ℝ≥0 → Ω → State 1 := fun _ _ ↦ a
    let U : ℝ≥0 → Ω → State 1 := fun _ _ ↦ -a
    let V : ℝ≥0 → Ω → State 1 := fun _ _ ↦ -a
    let Y : ℝ≥0 → Ω → State 1 := fun t _ ↦ -((T : ℝ) - min (t : ℝ) (T : ℝ) + 1) • a
    Nontrivial Ω ∧
    (∀ i : Fin 1, Real.cos (a.ofLp i) ≠ 0 ∧ Real.sin (a.ofLp i) ≠ 0) ∧
    legendreCost ex2H T a (ex2CtrlDrift a (-a)) (ex2CtrlDiff a (-a)) = (3 / 2 : ℝ) ∧
    (IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X (fun _ ↦ a)
      (fun t ω ↦ if t ≤ T then ex2CtrlDrift (X t ω) (U t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (ex2CtrlDiff (X t ω) (V t ω)) j else 0)) ∧
    IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      Y (Y 0) (fun t ω ↦ if t ≤ T then -gradient (fun x' ↦
        ex2CtrlExtendedH x' (U t ω) (V t ω) (ex2OptY (X t ω) (U t ω))
          (ex2OptZ (X t ω) (V t ω))) (X t ω) else 0)
      (fun j t _ ↦ if t ≤ T then matrixCol (0 : MatrixSpace 1 1) j else 0) ∧
    ∫ ω, Y 0 ω ∂P = -(11 / 10 : ℝ) • a := by
  intro Ω P B hm ℱ hB T a X U V Y
  have hP := hB.isProbabilityMeasure
  have hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) := fun j ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  have hnd1 : ∀ i : Fin 1, Real.cos (a.ofLp i) ≠ 0 ∧ Real.sin (a.ofLp i) ≠ 0 := fun i ↦ by
    simp only [a, ex2OneVec_ofLp]
    have hcos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩
    have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos
      (by linarith [Real.pi_gt_three])
    exact ⟨hcos.ne', hsin.ne'⟩
  have hleg : legendreCost ex2H T a (ex2CtrlDrift a (-a)) (ex2CtrlDiff a (-a)) = (3 / 2 : ℝ) := by
    rw [legendreCost_ex2H_controlled T hnd1]
    simp only [a, EuclideanSpace.norm_sq_eq, ex2OneVec_ofLp, norm_neg, Real.norm_eq_abs, abs_one,
      one_pow, Fin.sum_univ_one]
    norm_num
  have hito0 := (hB.coord_isFilteredPreBrownianReal 0).itoIntegral_zero_indist (hc 0)
  have hX_ctrl : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      X (fun _ ↦ a) (fun t ω ↦ if t ≤ T then ex2CtrlDrift (X t ω) (U t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (ex2CtrlDiff (X t ω) (V t ω)) j else 0) := by
    intro i; rw [isMultiItoProcess_iff]
    have hbi0 : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    have hdr0 : (fun t ω ↦ (if t ≤ T then ex2CtrlDrift (X t ω) (U t ω) else 0).ofLp i) = 0 := by
      ext t ω; split_ifs <;> simp [X, U, a, ex2OneVec_ofLp]
    have hdf0 (j : Fin 1) : (fun t ω ↦
        (if t ≤ T then matrixCol (ex2CtrlDiff (X t ω) (V t ω)) j else 0).ofLp i) = 0 := by
      ext t ω; split_ifs <;> simp [X, V, a, ex2OneVec_ofLp]
    refine ⟨stronglyMeasurable_const, memLp_const (a.ofLp i),
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ by dsimp only [X]; exact stronglyMeasurable_const)
        (fun _ ↦ by dsimp only [X]; exact continuous_const),
      .of_forall (fun _ ↦ by dsimp only [X]; exact continuous_const),
      fun _ ↦ memLp_const (a.ofLp i), hdr0 ▸ hbi0, fun j ↦ (hdf0 j) ▸ hbi0, fun t ↦ ?_⟩
    filter_upwards [hito0.ae_eq_eval t] with ω h0
    rw [Fin.sum_univ_one, hdf0 0, h0]
    simp_rw [congr_fun₂ hdr0]
    simp [X]
  have hgrad_eq : gradient (fun x' ↦ ex2CtrlExtendedH x' (-a) (-a) (ex2OptY a (-a))
      (ex2OptZ a (-a))) a = -a := by
    rw [gradient_ex2CtrlExtendedH_x hnd1]
    ext i; simp [a]
  have hY_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      Y (Y 0) (fun t ω ↦ if t ≤ T then -gradient (fun x' ↦
        ex2CtrlExtendedH x' (U t ω) (V t ω) (ex2OptY (X t ω) (U t ω))
          (ex2OptZ (X t ω) (V t ω))) (X t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (0 : MatrixSpace 1 1) j else 0) := by
    intro i; rw [isMultiItoProcess_iff]
    have hbi0 : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    have hbi_a : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦
        (if t ≤ T then a else 0).ofLp i) := by
      have hm_t : Measurable (fun t : ℝ≥0 ↦ (if t ≤ T then a else 0).ofLp i) := by
        simp_rw [apply_ite (fun w : State 1 ↦ w.ofLp i), PiLp.zero_apply]
        exact .ite measurableSet_Iic measurable_const measurable_const
      have hpred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ (if t ≤ T then a else 0).ofLp i) :=
        (hm_t.comp ℱ.measurable_fst_predictable).stronglyMeasurable
      refine ⟨hpred, fun S ↦ MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
        |a.ofLp i| (.of_forall fun ⟨t, _⟩ ↦ by
          dsimp only [Function.uncurry]; split_ifs <;> simp [abs_nonneg])⟩
    have hdr : (fun t ω ↦ (if t ≤ T then -gradient (fun x' ↦ ex2CtrlExtendedH x' (U t ω) (V t ω)
        (ex2OptY (X t ω) (U t ω)) (ex2OptZ (X t ω) (V t ω))) (X t ω) else 0).ofLp i) =
        fun t (_ : Ω) ↦ (if t ≤ T then a else 0).ofLp i := by
      ext t ω; by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte, X, U, V, hgrad_eq, neg_neg]
      · simp [ht]
    have hdf (j : Fin 1) : (fun t (_ : Ω) ↦
        (if t ≤ T then matrixCol (0 : MatrixSpace 1 1) j else 0).ofLp i) =
        (0 : ℝ≥0 → Ω → ℝ) := by
      ext t ω; split_ifs <;> simp
    have hcont : Continuous
        (fun t : ℝ≥0 ↦ (Y t (fun _ _ ↦ ContinuousMap.const unitInterval 0)).ofLp i) :=
      (((continuous_const.sub (NNReal.continuous_coe.min continuous_const)).add
        continuous_const).neg).mul continuous_const
    refine ⟨stronglyMeasurable_const, memLp_const _,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ hcont), .of_forall (fun _ ↦ hcont), fun _ ↦ memLp_const _,
      hdr ▸ hbi_a, fun j ↦ (hdf j) ▸ hbi0, fun t ↦ ?_⟩
    filter_upwards [hito0.ae_eq_eval t] with ω h0
    rw [Fin.sum_univ_one, hdf 0, h0]
    simp_rw [congr_fun₂ hdr]
    simp only [Pi.zero_apply, add_zero]
    have hint : (∫ s in Set.Ioc 0 t, (if s ≤ T then a else 0).ofLp i ∂nnvolume) =
        min (t : ℝ) (T : ℝ) * a.ofLp i := by
      have heq : (fun s : ℝ≥0 ↦ (if s ≤ T then a else 0).ofLp i) =
          (Set.Iic T).indicator (fun _ ↦ a.ofLp i) := by
        ext s; by_cases hs : s ≤ T <;> simp [hs]
      rw [heq, setIntegral_indicator measurableSet_Iic,
        show Set.Ioc 0 t ∩ Set.Iic T = Set.Ioc 0 (min t T) from by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]; tauto,
        setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
        smul_eq_mul, NNReal.coe_min]
    rw [hint]
    simp only [Y, PiLp.smul_apply, smul_eq_mul, NNReal.coe_zero,
      min_eq_left T.coe_nonneg, sub_zero]; ring
  have hY0_int : ∫ ω, Y 0 ω ∂P = -(11 / 10 : ℝ) • a := by
    rw [integral_const, probReal_univ, one_smul]
    simp only [NNReal.coe_zero, min_eq_left T.coe_nonneg, sub_zero, T]
    norm_num
  exact ⟨inferInstance, hnd1, hleg, hX_ctrl, hY_ito, hY0_int⟩

end Example2Controls

end Papers.arxiv_2111_02636

end

end
