module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellConvergenceTaylor

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 4.6 (`thm:disc-to-cont`): Discrete-to-Continuous Cell Problem Convergence

This module proves **Theorem 4.6 (`thm:disc-to-cont`, line 563)** from Section 4.3
(`sec:ConvergenceDiscreteProblem`) of `TDFlows-JSCV6.tex`
(`arXiv:2106.00953v1`), together with the corresponding uniform $C^m$/Hölder estimates and
$\mathcal{O}(1/N)$ convergence for the shifted second-component corrector
`discreteCell2D v σ N (shiftedVel2 v (1 / N))` used in Section 4.4 (`Remark 4.4`):

1. **Exact error representation**: `discreteCell2D_sub_eq_discContResidual` expresses
   `χ_c - discreteCell2D v σ N (v.val c)` as `discreteCell2D v σ N (discContResidual v σ hσ c N)`.
2. **Theorem 4.6 (`theorem_4_2`)**: $\Vert \chi_1 - \hat v_{1,N} \Vert_{\mathbb{C}^{2,6,\alpha}}
   \le C / N$ uniformly in $N \ge 1$ (`discreteCell2D_converges_holder`,
   `supNorm_discreteCell1_sub_le`), plus uniform-in-`(N, q)` $C^m$ bounds
   `discreteCell2D_uniform_norm_iteratedFDeriv_le`.
3. **Shifted second-component velocity & corrector bounds**: uniform $C^m$ bounds and
   $\mathcal{O}(1/N)$ convergence in `spaceTimeHolderNorm 2 6 α` and `supNorm` for
   `discreteCell2D v σ N (shiftedVel2 v (1 / N))`.

## Main declarations

* `Papers.«arxiv-2106.00953».discreteCell2D_sub_eq_discContResidual`
* `Papers.«arxiv-2106.00953».discreteCell2D_converges_holder`
* `Papers.«arxiv-2106.00953».theorem_4_2`, `Papers.«arxiv-2106.00953».supNorm_discreteCell1_sub_le`
* `Papers.«arxiv-2106.00953».discreteCell2D_uniform_norm_iteratedFDeriv_le`
* `Papers.«arxiv-2106.00953».discreteCell2D_sub`,
  `Papers.«arxiv-2106.00953».discreteCell2D_shiftedVel2_uniform_norm_iteratedFDeriv_le`,
  `Papers.«arxiv-2106.00953».discreteCell2D_shiftedVel2_converges`,
  `Papers.«arxiv-2106.00953».supNorm_discreteCell2D_shiftedVel2_sub_le`

## Source correspondence & formalization notes

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 4.3 (`sec:ConvergenceDiscreteProblem`), Theorem 4.6 (`thm:disc-to-cont`, line 563),
  and the Remark 4.4 second-component cell approximation at line 743.
* Formalization notes: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Exact Error Representation and Theorem 4.6 (`thm:disc-to-cont`) -/

section Theorem4_2

private theorem flowOp2D_sub (v : VelocityField 2) (σ dt : ℝ)
    {φ ψ : SpaceTimeTorus 2 → ℝ} (hφm : StronglyMeasurable φ) {M₁ : ℝ} (hφb : ∀ p, |φ p| ≤ M₁)
    (hψm : StronglyMeasurable ψ) {M₂ : ℝ} (hψb : ∀ p, |ψ p| ≤ M₂) (p : SpaceTimeTorus 2) :
    flowOp2D v σ dt (fun q ↦ φ q - ψ q) p = flowOp2D v σ dt φ p - flowOp2D v σ dt ψ p := by
  have hint1 : Integrable φ (spaceTimeStepKernel2D v σ dt p) :=
    .of_bound hφm.aestronglyMeasurable M₁
      (Eventually.of_forall fun q ↦ by simpa only [Real.norm_eq_abs] using hφb q)
  have hint2 : Integrable ψ (spaceTimeStepKernel2D v σ dt p) :=
    .of_bound hψm.aestronglyMeasurable M₂
      (Eventually.of_forall fun q ↦ by simpa only [Real.norm_eq_abs] using hψb q)
  rw [flowOp2D_apply, flowOp2D_apply, flowOp2D_apply]
  exact integral_sub hint1 hint2

private lemma isMeanZeroSpace_sub_st {f g : SpaceTimeTorus 2 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hfm : IsMeanZeroSpace 2 f) (hgm : IsMeanZeroSpace 2 g) :
    IsMeanZeroSpace 2 (fun p ↦ f p - g p) := by
  rw [isMeanZeroSpace_iff]
  intro τ
  have hfi : Integrable (fun x : UnitAddTorus (Fin 2) ↦ f (τ, x)) volume :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hgi : Integrable (fun x : UnitAddTorus (Fin 2) ↦ g (τ, x)) volume :=
    (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change ∫ x : UnitAddTorus (Fin 2), (f (τ, x) - g (τ, x)) = 0
  rw [integral_sub hfi hgi, isMeanZeroSpace_iff.mp hfm τ, isMeanZeroSpace_iff.mp hgm τ, sub_zero]

/-- Exact discrete-cell equation representation of the error
$\chi_c - \hat v_{c,N} = \mathrm{discreteCell2D}(v, \sigma, N, \mathrm{discContResidual})$. -/
theorem discreteCell2D_sub_eq_discContResidual (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (c : Fin 2) {N : ℕ} (hN : 0 < N) :
    (fun p : SpaceTimeTorus 2 ↦
        continuousCellCorrector v.toGeneralVelocityField σ hσ c p -
          discreteCell2D v σ N (v.val c) p) =
      discreteCell2D v σ N (discContResidual v σ hσ c N) := by
  let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
  let w := discreteCell2D v σ N (v.val c)
  have hχ_sm : IsSmoothSpaceTime 2 χ := continuousCellCorrector_smooth _ σ hσ c
  have hχ_mean : IsMeanZeroSpace 2 χ := continuousCellCorrector_meanZero _ σ hσ c
  obtain ⟨Mχ, _, hMχ⟩ := hχ_sm.exists_abs_le
  have hw_sm : IsSmoothSpaceTime 2 w :=
    isSmoothSpaceTime_discreteCell2D v hσ hN (v.smooth c) (v.meanZero c)
  obtain ⟨Mc, hMc_nn, hMc⟩ := (v.smooth c).exists_abs_le
  have hw_mean : IsMeanZeroSpace 2 w :=
    discreteCell2D_meanZero v hσ hN hMc_nn (v.smooth c).measurable hMc (v.meanZero c)
  obtain ⟨Mw, _, hMw⟩ := hw_sm.exists_abs_le
  have hw_eq : ∀ p, w p = flowOp2D v σ (1 / (N : ℝ)) w p +
      (1 / (N : ℝ)) * v.val c (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) :=
    discreteCell2D_eq v hσ hN hMc_nn (v.smooth c).measurable hMc (v.meanZero c)
  have hr_sm := isSmoothSpaceTime_discContResidual v hσ c hN
  obtain ⟨Mr, hMr_nn, hMr⟩ := hr_sm.exists_abs_le
  have hr_mean := isMeanZeroSpace_discContResidual v σ hσ c N
  have hd_sm : StronglyMeasurable (fun p : SpaceTimeTorus 2 ↦ χ p - w p) :=
    (hχ_sm.continuous.sub hw_sm.continuous).measurable.stronglyMeasurable
  have hd_bd : ∀ p, |χ p - w p| ≤ Mχ + Mw := fun p ↦
    (abs_sub _ _).trans (add_le_add (hMχ p) (hMw p))
  have hd_mean : IsMeanZeroSpace 2 (fun p ↦ χ p - w p) :=
    isMeanZeroSpace_sub_st hχ_sm.continuous hw_sm.continuous hχ_mean hw_mean
  refine discreteCell2D_unique v hσ hN hMr_nn hr_sm.measurable hMr hr_mean hd_sm hd_bd hd_mean
    fun p ↦ ?_
  dsimp only [w] at hw_eq
  rw [flowOp2D_sub v σ (1 / (N : ℝ)) hχ_sm.measurable.stronglyMeasurable hMχ
      hw_sm.measurable.stronglyMeasurable hMw p,
    one_div_N_mul_discContResidual v σ hσ c hN p, hw_eq p]
  ring

/-- General anisotropic $\mathbb{C}^{p_1, p_2, \alpha}_0$ convergence estimate for any component
`c : Fin 2` of the discrete cell corrector at rate $\mathcal{O}(1/N)$. -/
theorem discreteCell2D_converges_holder (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) (c : Fin 2)
    (p₁ p₂ : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      spaceTimeHolderNorm p₁ p₂ α (fun p : SpaceTimeTorus 2 ↦
        continuousCellCorrector v.toGeneralVelocityField σ hσ c p -
          discreteCell2D v σ N (v.val c) p) ≤ C / (N : ℝ) := by
  obtain ⟨CH, hCH_nn, hCH_bd⟩ := spaceTimeHolderNorm_discreteCell2D_le v hσ p₁ p₂ hα
  choose CR hCR_nn hCR_bd using fun k : ℕ ↦ norm_iteratedFDeriv_discContResidual_lift_le v hσ c k
  let S : ℝ := ∑ k ∈ Finset.range (p₁ + p₂ + 2), CR k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hCR_nn k
  refine ⟨CH * S, mul_nonneg hCH_nn hS_nn, fun {N} hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [discreteCell2D_sub_eq_discContResidual v hσ c hN]
  have hr := hCH_bd hN (isSmoothSpaceTime_discContResidual v hσ c hN)
    (isMeanZeroSpace_discContResidual v σ hσ c N)
    (G := fun k ↦ CR k / (N : ℝ))
    (fun k _ ↦ div_nonneg (hCR_nn k) hNpos.le)
    (fun k _ q ↦ hCR_bd k hN q)
  refine hr.trans_eq ?_
  rw [← Finset.sum_div]
  dsimp only [S]
  ring

/-- **Theorem 4.6 (`thm:disc-to-cont`, line 563)**: the discrete cell corrector
`discreteCell1 v σ N` ($\hat v_{1,N}$) converges to the continuous cell corrector
$\chi_1 = \text{continuousCellCorrector } \mathbf{v}\,\sigma\,0$ in the anisotropic Hölder norm
`spaceTimeHolderNorm 2 6 α` ($\mathbb{C}^{2,6,\alpha}_0$) at rate $\mathcal{O}(\Delta t) =
\mathcal{O}(1/N)$, uniformly in $N \ge 1$. -/
theorem theorem_4_2 (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      spaceTimeHolderNorm 2 6 α (fun p : SpaceTimeTorus 2 ↦
        continuousCellCorrector v.toGeneralVelocityField σ hσ 0 p -
          discreteCell1 v σ N p) ≤ C / (N : ℝ) := by
  simpa only [discreteCell1_apply] using discreteCell2D_converges_holder v hσ 0 2 6 hα

/-- Uniform $L^\infty$ ($\mathcal{O}(1/N)$) convergence corollary of Theorem 4.6 for
`discreteCell1 v σ N`. -/
theorem supNorm_discreteCell1_sub_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      supNorm (fun p : SpaceTimeTorus 2 ↦
        continuousCellCorrector v.toGeneralVelocityField σ hσ 0 p -
          discreteCell1 v σ N p) ≤ C / (N : ℝ) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := theorem_4_2 v hσ (α := 0) zero_le_one
  exact ⟨C, hC_nn, fun hN ↦
    (supNorm_le_spaceTimeHolderNorm 2 6 0 _).trans (hC_bd hN)⟩

/-- Uniform-in-`(N, q)` $C^m$ bound on `liftFun2 (discreteCell2D v σ N (v.val c))`. -/
theorem discreteCell2D_uniform_norm_iteratedFDeriv_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (c : Fin 2) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ q : STVec,
      ‖iteratedFDeriv ℝ m (liftFun2 (discreteCell2D v σ N (v.val c))) q‖ ≤ C := by
  obtain ⟨CD, hCD_nn, hCD_bd⟩ := norm_iteratedFDeriv_discreteCell2D_lift_le v hσ m
  choose B hB_nn hB_bd using fun j : ℕ ↦ exists_norm_iteratedFDeriv_liftFun2_le (v.smooth c) j
  let S : ℝ := ∑ j ∈ Finset.range (m + 1), B j
  refine ⟨CD * S, mul_nonneg hCD_nn (Finset.sum_nonneg fun j _ ↦ hB_nn j), fun {N} hN q ↦ ?_⟩
  exact hCD_bd hN (v.smooth c) (v.meanZero c) (fun j _ ↦ hB_nn j) (fun j _ z ↦ hB_bd j z) q

end Theorem4_2

/-! ### 2. Shifted Second-Component Cell Approximation (Remark 4.4) -/

section ShiftedSecondComponent

/-- Homotopy Euclidean lift $(q, s) \mapsto v_2(q_1, q_2 + (s \, v_1(q), 0))$ connecting
`liftFun2 (v.val 1)` at `s = 0` to `liftFun2 (shiftedVel2 v dt)` at `s = dt`. -/
private def shiftedVel2Homotopy (v : VelocityField 2) (w : STVec × ℝ) : ℝ :=
  liftFun2 (v.val 1) (w.1.1, ![w.1.2 0 + w.2 * liftFun2 (v.val 0) w.1, w.1.2 1])

private lemma shiftedVel2Homotopy_apply (v : VelocityField 2) (q : STVec) (dt : ℝ) :
    shiftedVel2Homotopy v (q, dt) = liftFun2 (shiftedVel2 v dt) q := by
  simp only [shiftedVel2Homotopy, liftFun2_apply, shiftedVel2_apply, spaceTimeLift_apply]
  congr 2
  ext j
  fin_cases j <;> simp [QuotientAddGroup.mk_add]

private lemma shiftedVel2Homotopy_zero (v : VelocityField 2) (q : STVec) :
    shiftedVel2Homotopy v (q, 0) = liftFun2 (v.val 1) q := by
  simp only [shiftedVel2Homotopy, liftFun2_apply, zero_mul, add_zero]
  congr 2
  ext j
  fin_cases j <;> rfl

private lemma contDiff_shiftedVel2Homotopy (v : VelocityField 2) :
    ContDiff ℝ ∞ (shiftedVel2Homotopy v) := by
  have hv0 : ContDiff ℝ ∞ (liftFun2 (v.val 0)) := contDiff_liftFun2 (v.smooth 0)
  have hv1 : ContDiff ℝ ∞ (liftFun2 (v.val 1)) := contDiff_liftFun2 (v.smooth 1)
  have heq : shiftedVel2Homotopy v = fun w : STVec × ℝ ↦
      liftFun2 (v.val 1) (w.1.1, ![w.1.2 0 + w.2 * liftFun2 (v.val 0) w.1, w.1.2 1]) := rfl
  rw [heq]
  refine hv1.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr fun j ↦ ?_))
  fin_cases j
  · change ContDiff ℝ ∞ fun w : STVec × ℝ ↦ w.1.2 0 + w.2 * liftFun2 (v.val 0) w.1
    exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_snd.comp contDiff_fst)).add
      (contDiff_snd.mul (hv0.comp contDiff_fst))
  · change ContDiff ℝ ∞ fun w : STVec × ℝ ↦ w.1.2 1
    exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_snd.comp contDiff_fst)

private lemma periodic_liftFun2_shift (f : SpaceTimeTorus 2 → ℝ) (q : STVec) (m₀ m₁ m₂ : ℤ) :
    liftFun2 f (q.1 + m₀, ![q.2 0 + m₁, q.2 1 + m₂]) = liftFun2 f q := by
  have hz : ∀ m : ℤ, ((m : ℝ) : UnitAddCircle) = 0 := fun m ↦ by
    have h : ((m • (1 : ℝ) : ℝ) : UnitAddCircle) = 0 := by simp
    simpa only [zsmul_eq_mul, mul_one] using h
  simp only [liftFun2_apply, spaceTimeLift_apply]
  congr 1
  refine Prod.ext (by rw [QuotientAddGroup.mk_add, hz, add_zero]) ?_
  ext i
  fin_cases i
  · change ((q.2 0 + (m₁ : ℝ) : ℝ) : UnitAddCircle) = (q.2 0 : UnitAddCircle)
    rw [QuotientAddGroup.mk_add, hz, add_zero]
  · change ((q.2 1 + (m₂ : ℝ) : ℝ) : UnitAddCircle) = (q.2 1 : UnitAddCircle)
    rw [QuotientAddGroup.mk_add, hz, add_zero]

private lemma shiftedVel2Homotopy_periodic (v : VelocityField 2) (q : STVec) (dt : ℝ)
    (m₀ m₁ m₂ : ℤ) :
    shiftedVel2Homotopy v ((q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)])), dt) =
      shiftedVel2Homotopy v (q, dt) := by
  have hshift : (q.1 + m₀, ![q.2 0 + m₁, q.2 1 + m₂]) =
      q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)]) := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  have hv0 : liftFun2 (v.val 0) (q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)])) =
      liftFun2 (v.val 0) q := by
    rw [← hshift, periodic_liftFun2_shift]
  have hv1_arg : ((q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)])).1,
      ![(q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)])).2 0 + dt * liftFun2 (v.val 0) q,
        (q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)])).2 1]) =
      (q.1 + m₀, ![(q.2 0 + dt * liftFun2 (v.val 0) q) + m₁, q.2 1 + m₂]) := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> [change q.2 0 + (m₁ : ℝ) + dt * liftFun2 (v.val 0) q =
        q.2 0 + dt * liftFun2 (v.val 0) q + (m₁ : ℝ);
      change q.2 1 + (m₂ : ℝ) = q.2 1 + (m₂ : ℝ)] <;> ring
  dsimp only [shiftedVel2Homotopy]
  rw [hv0, hv1_arg]
  exact periodic_liftFun2_shift (v.val 1) (q.1, ![q.2 0 + dt * liftFun2 (v.val 0) q, q.2 1])
    m₀ m₁ m₂

private lemma periodic_shift_stvec' (q : STVec) :
    ∃ q₀ ∈ (Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
      ∃ m₀ m₁ m₂ : ℤ,
        q = q₀ + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)]) := by
  refine ⟨(q.1 - ⌊q.1⌋, ![q.2 0 - ⌊q.2 0⌋, q.2 1 - ⌊q.2 1⌋]),
    ⟨⟨Int.fract_nonneg q.1, (Int.fract_lt_one q.1).le⟩, fun i _ ↦ ?_⟩,
    ⌊q.1⌋, ⌊q.2 0⌋, ⌊q.2 1⌋, ?_⟩
  · fin_cases i <;> exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · refine Prod.ext (by simp) ?_
    ext i
    fin_cases i <;> simp

private lemma exists_norm_iteratedFDeriv_slice_le_of_periodic
    {H : STVec × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hper : ∀ (q : STVec) (s : ℝ) (m₀ m₁ m₂ : ℤ),
      H (q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)]), s) = H (q, s))
    (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q : STVec,
      ‖iteratedFDeriv ℝ m (fun z : STVec ↦ H (z, s)) q‖ ≤ B := by
  let K : Set (STVec × ℝ) :=
    ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) ×ˢ Set.Icc 0 1
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).prod isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨((0, 0), 0), ⟨⟨left_mem_Icc.mpr zero_le_one, fun _ _ ↦ left_mem_Icc.mpr zero_le_one⟩,
      left_mem_Icc.mpr zero_le_one⟩⟩
  let φ : STVec × ℝ → (STVec [×m]→L[ℝ] ℝ) := fun w ↦
    (iteratedFDeriv ℝ m H w).compContinuousLinearMap fun _ ↦ ContinuousLinearMap.inl ℝ STVec ℝ
  have hφ_cont : Continuous φ :=
    (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
      ((hH.iteratedFDeriv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous)
  obtain ⟨wmax, _, hwmax⟩ := hK.exists_isMaxOn hK_ne hφ_cont.norm.continuousOn
  refine ⟨max ‖φ wmax‖ 0, le_max_right _ _, fun s hs q ↦ ?_⟩
  obtain ⟨q₀, hq₀K, m₀, m₁, m₂, hq⟩ := periodic_shift_stvec' q
  let shift : STVec := ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)])
  have hshift_eq : (fun z : STVec ↦ H (z + shift, s)) = fun z : STVec ↦ H (z, s) :=
    funext fun z ↦ hper z s m₀ m₁ m₂
  have hderiv_shift : iteratedFDeriv ℝ m (fun z : STVec ↦ H (z, s)) q =
      iteratedFDeriv ℝ m (fun z : STVec ↦ H (z, s)) q₀ := by
    rw [hq, ← iteratedFDeriv_comp_add_right, hshift_eq]
  have hslice_eq : iteratedFDeriv ℝ m (fun z : STVec ↦ H (z, s)) q₀ = φ (q₀, s) := by
    let ι : STVec →ᴬ[ℝ] STVec × ℝ :=
      { toFun := fun z ↦ (z, s)
        linear := LinearMap.inl ℝ STVec ℝ
        map_vadd' := fun p v ↦ by simp
        cont := by fun_prop }
    have hι : ι.contLinear = ContinuousLinearMap.inl ℝ STVec ℝ := by ext z <;> rfl
    have hTS := hH.ftaylorSeries
    have hTS_comp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (H ∘ ⇑ι)
        (fun y k ↦ (ftaylorSeries ℝ H (ι y) k).compContinuousLinearMap fun _ ↦ ι.contLinear) :=
      hasFTaylorSeriesUpToOn_univ_iff.mp
        ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ι)
    simp only [hι] at hTS_comp
    have hcomp1 := hTS_comp.eq_iteratedFDeriv (m := m) (by simp) q₀
    have hcomp2 := hTS.eq_iteratedFDeriv (m := m) (by simp) (q₀, s)
    dsimp only [φ]
    rw [← hcomp2]
    exact hcomp1.symm
  rw [hderiv_shift, hslice_eq]
  exact (hwmax ⟨hq₀K, hs⟩).trans (le_max_left _ _)

/-- Every $m$-th space-time derivative of `liftFun2 (shiftedVel2 v dt)` is uniformly bounded for
`dt ∈ [0, 1]`. -/
theorem exists_norm_iteratedFDeriv_shiftedVel2_le (v : VelocityField 2) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ dt ∈ Set.Icc (0 : ℝ) 1, ∀ q : STVec,
      ‖iteratedFDeriv ℝ m (liftFun2 (shiftedVel2 v dt)) q‖ ≤ B := by
  obtain ⟨B, hB_nn, hB_bd⟩ := exists_norm_iteratedFDeriv_slice_le_of_periodic
    (contDiff_shiftedVel2Homotopy v) (shiftedVel2Homotopy_periodic v) m
  refine ⟨B, hB_nn, fun dt hdt q ↦ ?_⟩
  have heq : liftFun2 (shiftedVel2 v dt) = fun z : STVec ↦ shiftedVel2Homotopy v (z, dt) :=
    funext fun z ↦ (shiftedVel2Homotopy_apply v z dt).symm
  rw [heq]
  exact hB_bd dt hdt q

/-- Linearity of `discreteCell2D` under subtraction of smooth spatial-mean-zero forcing terms. -/
theorem discreteCell2D_sub (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {g₁ g₂ : SpaceTimeTorus 2 → ℝ} (hg₁ : IsSmoothSpaceTime 2 g₁) (hg₁m : IsMeanZeroSpace 2 g₁)
    (hg₂ : IsSmoothSpaceTime 2 g₂) (hg₂m : IsMeanZeroSpace 2 g₂) :
    discreteCell2D v σ N (fun p ↦ g₁ p - g₂ p) =
      fun p ↦ discreteCell2D v σ N g₁ p - discreteCell2D v σ N g₂ p := by
  let w₁ := discreteCell2D v σ N g₁
  let w₂ := discreteCell2D v σ N g₂
  have hw₁_sm : IsSmoothSpaceTime 2 w₁ := isSmoothSpaceTime_discreteCell2D v hσ hN hg₁ hg₁m
  have hw₂_sm : IsSmoothSpaceTime 2 w₂ := isSmoothSpaceTime_discreteCell2D v hσ hN hg₂ hg₂m
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hg₁.exists_abs_le
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hg₂.exists_abs_le
  obtain ⟨Mw₁, _, hMw₁⟩ := hw₁_sm.exists_abs_le
  obtain ⟨Mw₂, _, hMw₂⟩ := hw₂_sm.exists_abs_le
  have hw₁_eq := discreteCell2D_eq v hσ hN hM₁_nn hg₁.measurable hM₁ hg₁m
  have hw₂_eq := discreteCell2D_eq v hσ hN hM₂_nn hg₂.measurable hM₂ hg₂m
  have hsub_sm := isSmoothSpaceTime_sub hg₁ hg₂
  have hsub_mean := isMeanZeroSpace_sub_st hg₁.continuous hg₂.continuous hg₁m hg₂m
  obtain ⟨Msub, hMsub_nn, hMsub⟩ := hsub_sm.exists_abs_le
  refine (discreteCell2D_unique v hσ hN hMsub_nn hsub_sm.measurable hMsub hsub_mean
    (w := fun p ↦ w₁ p - w₂ p)
    (hw₁_sm.continuous.sub hw₂_sm.continuous).measurable.stronglyMeasurable
    (fun p ↦ (abs_sub _ _).trans (add_le_add (hMw₁ p) (hMw₂ p)))
    (isMeanZeroSpace_sub_st hw₁_sm.continuous hw₂_sm.continuous
      (discreteCell2D_meanZero v hσ hN hM₁_nn hg₁.measurable hM₁ hg₁m)
      (discreteCell2D_meanZero v hσ hN hM₂_nn hg₂.measurable hM₂ hg₂m))
    fun p ↦ ?_).symm
  rw [flowOp2D_sub v σ (1 / (N : ℝ)) hw₁_sm.measurable.stronglyMeasurable hMw₁
      hw₂_sm.measurable.stronglyMeasurable hMw₂ p]
  dsimp only [w₁, w₂]
  rw [hw₁_eq p, hw₂_eq p]
  ring

/-- Uniform-in-`(N, q)` $C^m$ bound on `liftFun2 (discreteCell2D v σ N (shiftedVel2 v (1 / N)))`. -/
theorem discreteCell2D_shiftedVel2_uniform_norm_iteratedFDeriv_le (v : VelocityField 2)
    {σ : ℝ} (hσ : σ ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ q : STVec,
      ‖iteratedFDeriv ℝ m
        (liftFun2 (discreteCell2D v σ N (shiftedVel2 v (1 / (N : ℝ))))) q‖ ≤ C := by
  obtain ⟨CD, hCD_nn, hCD_bd⟩ := norm_iteratedFDeriv_discreteCell2D_lift_le v hσ m
  choose B hB_nn hB_bd using fun j : ℕ ↦ exists_norm_iteratedFDeriv_shiftedVel2_le v j
  let S : ℝ := ∑ j ∈ Finset.range (m + 1), B j
  refine ⟨CD * S, mul_nonneg hCD_nn (Finset.sum_nonneg fun j _ ↦ hB_nn j), fun {N} hN q ↦ ?_⟩
  have hdt : (1 / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg N)⟩
  exact hCD_bd hN (isSmoothSpaceTime_shiftedVel2 v _) (shiftedVel2_meanZero v _)
    (fun j _ ↦ hB_nn j) (fun j _ z ↦ hB_bd j _ hdt z) q

private lemma norm_iteratedFDeriv_shiftedVel2_sub_lift_le (v : VelocityField 2) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ}, 0 < N → ∀ q : STVec,
      ‖iteratedFDeriv ℝ m
        (liftFun2 (fun p ↦ v.val 1 p - shiftedVel2 v (1 / (N : ℝ)) p)) q‖ ≤ B / (N : ℝ) := by
  let DH : STVec × ℝ → ℝ := fun w ↦ fderiv ℝ (shiftedVel2Homotopy v) w (0, 1)
  have hH_cd := contDiff_shiftedVel2Homotopy v
  have hDH_cd : ContDiff ℝ ∞ DH :=
    ((hH_cd.fderiv_right (by decide : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const)
  have hDH_per : ∀ (q : STVec) (s : ℝ) (m₀ m₁ m₂ : ℤ),
      DH (q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)]), s) = DH (q, s) := by
    intro q s m₀ m₁ m₂
    let sh : STVec × ℝ := (((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)]), 0)
    have hcomp : (fun w : STVec × ℝ ↦ shiftedVel2Homotopy v (w + sh)) =
        shiftedVel2Homotopy v := funext fun w ↦ by
      have heq : w + sh = (w.1 + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)]), w.2) :=
        Prod.ext rfl (add_zero w.2)
      rw [heq, shiftedVel2Homotopy_periodic v w.1 w.2 m₀ m₁ m₂]
    have hfd : fderiv ℝ (shiftedVel2Homotopy v) ((q, s) + sh) =
        fderiv ℝ (fun w : STVec × ℝ ↦ shiftedVel2Homotopy v (w + sh)) (q, s) := by
      rw [fderiv_comp_add_right]
    have hqs : (q, s) + sh = (q + ((m₀ : ℝ), ![(m₁ : ℝ), (m₂ : ℝ)]), s) :=
      Prod.ext rfl (add_zero s)
    dsimp only [DH]
    rw [← hqs, hfd, hcomp]
  choose BD hBD_nn hBD_bd using fun j : ℕ ↦
    exists_norm_iteratedFDeriv_slice_le_of_periodic hDH_cd hDH_per j
  refine ⟨BD m, hBD_nn m, fun {N} hN q₀ ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let dt : ℝ := 1 / (N : ℝ)
  have hdt_pos : 0 < dt := by positivity
  have hdt_le : dt ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNpos.le
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let F : STVec → ℝ → ℝ := fun z u ↦ DH (z, dt * u)
  have hF_cd : ∀ u : ℝ, ContDiff ℝ ∞ fun z : STVec ↦ F z u := fun u ↦
    hDH_cd.comp (contDiff_id.prodMk contDiff_const)
  have hF_joint : ContDiff ℝ ∞ fun w : STVec × ℝ ↦ DH (w.1, dt * w.2) :=
    hDH_cd.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hF_meas : ∀ j ≤ m, ∀ x ∈ Metric.ball q₀ 1,
      AEStronglyMeasurable (fun u ↦ iteratedFDeriv ℝ j (fun z ↦ F z u) x) ν :=
    fun j _ x _ ↦ (continuous_iteratedFDeriv_fst hF_joint j x).aestronglyMeasurable
  let L : ℕ → ℝ → ℝ := fun j u ↦ Set.Icc (0 : ℝ) 1 |>.indicator (fun _ ↦ BD j) u
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hL_int : ∀ j ≤ m, Integrable (L j) ν := fun j _ ↦
    .of_bound (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable (BD j)
      (Eventually.of_forall fun u ↦ by
        dsimp only [L]
        by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_of_nonneg (hBD_nn j)]
        · rw [Set.indicator_of_notMem hu, norm_zero]; exact hBD_nn j)
  have hF_bd : ∀ j ≤ m, ∀ x ∈ Metric.ball q₀ 1, ∀ᵐ u ∂ν,
      ‖iteratedFDeriv ℝ j (fun z ↦ F z u) x‖ ≤ L j u := fun j _ x _ ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hdtu : dt * u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hdt_pos.le hu.1,
        (mul_le_mul_of_nonneg_left hu.2 hdt_pos.le).trans (by simpa using hdt_le)⟩
    dsimp only [L]
    rw [Set.indicator_of_mem hu]
    exact hBD_bd j (dt * u) hdtu x
  have hftc : ∀ z : STVec,
      liftFun2 (fun p ↦ v.val 1 p - shiftedVel2 v dt p) z = -dt * ∫ u : ℝ, F z u ∂ν :=
    fun z ↦ by
      have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ shiftedVel2Homotopy v (z, dt * t)) (dt * F z s) s :=
        fun s _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ (z, dt * t)) (0, dt * 1) s :=
            (hasDerivAt_const s z).prodMk (((hasDerivAt_id' s).const_mul dt))
          have hcomp := ((hH_cd.differentiable (by decide) (z, dt * s)).hasFDerivAt).comp_hasDerivAt
            s hlin
          have hmul : (0, dt * 1) = dt • ((0 : STVec), (1 : ℝ)) := by
            ext <;> simp [smul_eq_mul]
          rw [hmul, ContinuousLinearMap.map_smul, smul_eq_mul] at hcomp
          exact hcomp
      have hint_s : IntervalIntegrable (fun s : ℝ ↦ dt * F z s) volume 0 1 :=
        ((hF_joint.continuous.comp (continuous_const.prodMk continuous_id)).const_mul
          dt).intervalIntegrable 0 1
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hint_s
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1))] at hsub
      have h0 : shiftedVel2Homotopy v (z, dt * 0) = liftFun2 (v.val 1) z := by
        rw [mul_zero, shiftedVel2Homotopy_zero]
      have h1 : shiftedVel2Homotopy v (z, dt * 1) = liftFun2 (shiftedVel2 v dt) z := by
        rw [mul_one, shiftedVel2Homotopy_apply]
      have hlhs : liftFun2 (fun p ↦ v.val 1 p - shiftedVel2 v dt p) z =
          -(shiftedVel2Homotopy v (z, dt * 1) - shiftedVel2Homotopy v (z, dt * 0)) := by
        rw [h0, h1, liftFun2_apply, liftFun2_apply, liftFun2_apply]
        ring
      change _ = -dt * ∫ u in Set.Icc (0 : ℝ) 1, F z u
      rw [hlhs, ← hsub]
      ring
  have hF_bd_all : ∀ j ≤ m, ∀ x ∈ Metric.ball q₀ 1, ∀ u : ℝ,
      ‖if u ∈ Set.Icc (0 : ℝ) 1 then iteratedFDeriv ℝ j (fun z ↦ F z u) x else 0‖ ≤ L j u :=
    fun j _ x _ u ↦ by
      dsimp only [L]
      split_ifs with hu
      · have hdtu : dt * u ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hdt_pos.le hu.1,
            (mul_le_mul_of_nonneg_left hu.2 hdt_pos.le).trans (by simpa using hdt_le)⟩
        rw [Set.indicator_of_mem hu]
        exact hBD_bd j (dt * u) hdtu x
      · rw [Set.indicator_of_notMem hu, norm_zero]
  let Fu : STVec → ℝ → ℝ := fun z u ↦ if u ∈ Set.Icc (0 : ℝ) 1 then F z u else 0
  have hFu_cd : ∀ u : ℝ, ContDiff ℝ ∞ fun z : STVec ↦ Fu z u := fun u ↦ by
    dsimp only [Fu]
    split_ifs
    · exact hF_cd u
    · exact contDiff_const
  have hzero_d : ∀ (j : ℕ) (x : STVec), iteratedFDeriv ℝ j (fun _ : STVec ↦ (0 : ℝ)) x = 0 :=
    fun j x ↦ by
      cases j with
      | zero => ext _; simp
      | succ j =>
        exact congrFun
          (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := STVec) (Nat.succ_ne_zero j) (0 : ℝ)) x
  have hFu_meas : ∀ j ≤ m, ∀ x ∈ Metric.ball q₀ 1,
      AEStronglyMeasurable (fun u ↦ iteratedFDeriv ℝ j (fun z ↦ Fu z u) x) ν :=
    fun j hj x hx ↦ by
      have heq : (fun u ↦ iteratedFDeriv ℝ j (fun z ↦ Fu z u) x) =
          (Set.Icc (0 : ℝ) 1).indicator (fun u ↦ iteratedFDeriv ℝ j (fun z ↦ F z u) x) :=
        funext fun u ↦ by
          dsimp only [Fu]
          split_ifs with hu
          · rw [Set.indicator_of_mem hu]
          · rw [Set.indicator_of_notMem hu, hzero_d]
      rw [heq]
      exact (hF_meas j hj x hx).indicator measurableSet_Icc
  have hFu_bd : ∀ j ≤ m, ∀ x ∈ Metric.ball q₀ 1, ∀ u : ℝ,
      ‖iteratedFDeriv ℝ j (fun z ↦ Fu z u) x‖ ≤ L j u := fun j hj x hx u ↦ by
    have heq : iteratedFDeriv ℝ j (fun z ↦ Fu z u) x =
        if u ∈ Set.Icc (0 : ℝ) 1 then iteratedFDeriv ℝ j (fun z ↦ F z u) x else 0 := by
      dsimp only [Fu]
      split_ifs
      · rfl
      · exact hzero_d j x
    rw [heq]
    exact hF_bd_all j hj x hx u
  have hdiff := contDiffAt_and_iteratedFDeriv_integral_of_bound (x₀ := q₀) one_pos m hFu_cd
    hFu_meas hL_int hFu_bd
  have hlift_eq : liftFun2 (fun p ↦ v.val 1 p - shiftedVel2 v dt p) =
      (-dt) • fun z : STVec ↦ ∫ u : ℝ, Fu z u ∂ν := funext fun z ↦ by
    rw [Pi.smul_apply, smul_eq_mul, hftc z]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    dsimp only [Fu]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hu h).symm
  rw [hlift_eq, iteratedFDeriv_const_smul_apply hdiff.1, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hdt_pos.le, hdiff.2]
  have hnorm_int : ‖∫ u : ℝ, iteratedFDeriv ℝ m (fun z ↦ Fu z u) q₀ ∂ν‖ ≤
      ∫ u : ℝ, L m u ∂ν :=
    norm_integral_le_of_norm_le (hL_int m le_rfl) (Eventually.of_forall fun u ↦
      hFu_bd m le_rfl q₀ (Metric.mem_ball_self one_pos) u)
  have hLm : ∫ u : ℝ, L m u ∂ν = BD m := by
    have heq : (fun u : ℝ ↦ L m u) =ᵐ[ν] fun _ ↦ BD m := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      dsimp only [L]
      rw [Set.indicator_of_mem hu]
    rw [integral_congr_ae heq, integral_const, Measure.real,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
  calc dt * ‖∫ u : ℝ, iteratedFDeriv ℝ m (fun z ↦ Fu z u) q₀ ∂ν‖
      ≤ dt * ∫ u : ℝ, L m u ∂ν := mul_le_mul_of_nonneg_left hnorm_int hdt_pos.le
    _ = BD m / (N : ℝ) := by rw [hLm]; dsimp only [dt]; ring

/-- **Shifted second-component cell convergence (`Remark 4.4`)**:
`discreteCell2D v σ N (shiftedVel2 v (1 / N))` converges to
$\chi_2 = \text{continuousCellCorrector } \mathbf{v}\,\sigma\,1$ in
`spaceTimeHolderNorm 2 6 α` at rate $\mathcal{O}(1/N)$, uniformly in $N \ge 1$. -/
theorem discreteCell2D_shiftedVel2_converges (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      spaceTimeHolderNorm 2 6 α (fun p : SpaceTimeTorus 2 ↦
        continuousCellCorrector v.toGeneralVelocityField σ hσ 1 p -
          discreteCell2D v σ N (shiftedVel2 v (1 / (N : ℝ))) p) ≤ C / (N : ℝ) := by
  let p₁ : ℕ := 2
  let p₂ : ℕ := 6
  let mdeg : ℕ := p₁ + p₂ + 1
  obtain ⟨CH, hCH_nn, hCH_bd⟩ := spaceTimeHolderNorm_le_of_iteratedFDeriv p₁ p₂ hα
  choose CD hCD_nn hCD_bd using fun k : ℕ ↦ norm_iteratedFDeriv_discreteCell2D_lift_le v hσ k
  choose CR hCR_nn hCR_bd using fun k : ℕ ↦ norm_iteratedFDeriv_discContResidual_lift_le v hσ 1 k
  choose BS hBS_nn hBS_bd using fun k : ℕ ↦ norm_iteratedFDeriv_shiftedVel2_sub_lift_le v k
  let B : ℕ → ℝ := fun k ↦
    CD k * ∑ j ∈ Finset.range (k + 1), (CR j + BS j)
  have hB_nn : ∀ k, 0 ≤ B k := fun k ↦ mul_nonneg (hCD_nn k)
    (Finset.sum_nonneg fun j _ ↦ add_nonneg (hCR_nn j) (hBS_nn j))
  let Ctot : ℝ := CH * ∑ k ∈ Finset.range (p₁ + p₂ + 2), B k
  refine ⟨Ctot, mul_nonneg hCH_nn (Finset.sum_nonneg fun k _ ↦ hB_nn k), fun {N} hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let χ₁ := continuousCellCorrector v.toGeneralVelocityField σ hσ 1
  let w₁ := discreteCell2D v σ N (v.val 1)
  let ws := discreteCell2D v σ N (shiftedVel2 v (1 / (N : ℝ)))
  have hχ₁_sm : IsSmoothSpaceTime 2 χ₁ := continuousCellCorrector_smooth _ σ hσ 1
  have hw₁_sm : IsSmoothSpaceTime 2 w₁ :=
    isSmoothSpaceTime_discreteCell2D v hσ hN (v.smooth 1) (v.meanZero 1)
  have hws_sm : IsSmoothSpaceTime 2 ws :=
    isSmoothSpaceTime_discreteCell2D v hσ hN
      (isSmoothSpaceTime_shiftedVel2 v _) (shiftedVel2_meanZero v _)
  have hdiff_sm : IsSmoothSpaceTime 2 (fun p ↦ χ₁ p - ws p) :=
    isSmoothSpaceTime_sub hχ₁_sm hws_sm
  have h1_sm : IsSmoothSpaceTime 2 (fun p ↦ χ₁ p - w₁ p) := isSmoothSpaceTime_sub hχ₁_sm hw₁_sm
  have h2_sm : IsSmoothSpaceTime 2 (fun p ↦ w₁ p - ws p) := isSmoothSpaceTime_sub hw₁_sm hws_sm
  have h1_eq : (fun p ↦ χ₁ p - w₁ p) = discreteCell2D v σ N (discContResidual v σ hσ 1 N) :=
    discreteCell2D_sub_eq_discContResidual v hσ 1 hN
  have h2_eq : (fun p ↦ w₁ p - ws p) =
      discreteCell2D v σ N (fun p ↦ v.val 1 p - shiftedVel2 v (1 / (N : ℝ)) p) :=
    (discreteCell2D_sub v hσ hN (v.smooth 1) (v.meanZero 1)
      (isSmoothSpaceTime_shiftedVel2 v _) (shiftedVel2_meanZero v _)).symm
  have hsplit : liftFun2 (fun p ↦ χ₁ p - ws p) =
      liftFun2 (fun p ↦ χ₁ p - w₁ p) + liftFun2 (fun p ↦ w₁ p - ws p) := funext fun q ↦ by
    simp only [liftFun2_apply, Pi.add_apply]; ring
  have hder_bd : ∀ k ≤ mdeg, ∀ q : STVec,
      ‖iteratedFDeriv ℝ k (liftFun2 (fun p ↦ χ₁ p - ws p)) q‖ ≤ B k / (N : ℝ) := fun k _ q ↦ by
    rw [hsplit, iteratedFDeriv_add_apply
      ((contDiff_liftFun2 h1_sm).contDiffAt.of_le (by simp))
      ((contDiff_liftFun2 h2_sm).contDiffAt.of_le (by simp))]
    have h1_bd : ‖iteratedFDeriv ℝ k (liftFun2 (fun p ↦ χ₁ p - w₁ p)) q‖ ≤
        CD k * ∑ j ∈ Finset.range (k + 1), CR j / (N : ℝ) := by
      rw [h1_eq]
      exact hCD_bd k hN (isSmoothSpaceTime_discContResidual v hσ 1 hN)
        (isMeanZeroSpace_discContResidual v σ hσ 1 N)
        (fun j _ ↦ div_nonneg (hCR_nn j) hNpos.le) (fun j _ z ↦ hCR_bd j hN z) q
    have h2_bd : ‖iteratedFDeriv ℝ k (liftFun2 (fun p ↦ w₁ p - ws p)) q‖ ≤
        CD k * ∑ j ∈ Finset.range (k + 1), BS j / (N : ℝ) := by
      rw [h2_eq]
      exact hCD_bd k hN (isSmoothSpaceTime_sub (v.smooth 1) (isSmoothSpaceTime_shiftedVel2 v _))
        (isMeanZeroSpace_sub_st (v.smooth 1).continuous
          (isSmoothSpaceTime_shiftedVel2 v _).continuous (v.meanZero 1) (shiftedVel2_meanZero v _))
        (fun j _ ↦ div_nonneg (hBS_nn j) hNpos.le) (fun j _ z ↦ hBS_bd j hN z) q
    refine (norm_add_le _ _).trans ((add_le_add h1_bd h2_bd).trans_eq ?_)
    dsimp only [B]
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    ring
  have hres := hCH_bd hdiff_sm (B := fun k ↦ B k / (N : ℝ))
    (fun k _ ↦ div_nonneg (hB_nn k) hNpos.le) hder_bd
  refine hres.trans_eq ?_
  rw [← Finset.sum_div]
  dsimp only [Ctot]
  ring

/-- Uniform $L^\infty$ ($\mathcal{O}(1/N)$) convergence corollary of Remark 4.4 for
`discreteCell2D v σ N (shiftedVel2 v (1 / N))`. -/
theorem supNorm_discreteCell2D_shiftedVel2_sub_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      supNorm (fun p : SpaceTimeTorus 2 ↦
        continuousCellCorrector v.toGeneralVelocityField σ hσ 1 p -
          discreteCell2D v σ N (shiftedVel2 v (1 / (N : ℝ))) p) ≤ C / (N : ℝ) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := discreteCell2D_shiftedVel2_converges v hσ (α := 0) zero_le_one
  exact ⟨C, hC_nn, fun hN ↦
    (supNorm_le_spaceTimeHolderNorm 2 6 0 _).trans (hC_bd hN)⟩

end ShiftedSecondComponent

end Papers.arxiv_2106_00953
