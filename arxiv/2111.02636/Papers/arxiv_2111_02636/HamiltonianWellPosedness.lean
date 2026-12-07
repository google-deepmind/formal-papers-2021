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
public import PaperLib.Probability.StochasticCalculus.MonotoneFBSDE
public import PaperLib.Probability.StochasticCalculus.MonotoneFBSDEExistence
public import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 2.1 Well-Posedness, Assumption 1(ii) Disproof, and Witnesses for `arXiv:2111.02636`

Formalizes Section 2.1 Theorem 1 (`\label{thm:exist_unique_thm}`, `L241--L268`) of
`arXiv:2111.02636v2`, the Case-1 erratum disproofs for `Assumption 1(ii)` vs. convexity of $H$
in $(y, z)$ (`not_strictConvexOn_and_negMonotone`), canonical systems (`stdHamPos`, `stdHamNeg`),
and joint non-vacuity witnesses on `piGluedWienerProcess (Fin 1)`.

## Source correspondence & errata

* `2021-1120-Hsys.tex`: `\label{assu:1}` (`L241--L261`),
  `\label{thm:exist_unique_thm}` (`L265--L268`).
* Assumption 1(ii) (`L254--L260`) writes negative monotonicity of $A$ alongside strict convexity of
  $H$ in $(y, z)$ (`L205`), which are mutually inconsistent for every `1 ≤ n`. Theorem 1 holds for
  both signs, and repaired `SatisfiesAssu1PosMonotone` is compatible with dual strict convexity.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02636

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 0. Private Phase-Space, Measurability, and Regularity Helpers -/

section Helpers

private def phaseInlCLM (n d : ℕ) : State n →L[ℝ] PhaseSpace n d :=
  ((WithLp.linearEquiv 2 ℝ (State n × DualSpace n d)).symm.toLinearMap.comp
    (LinearMap.inl ℝ (State n) (DualSpace n d))).toContinuousLinearMap

private def phaseMidCLM (n d : ℕ) : State n →L[ℝ] PhaseSpace n d :=
  (phaseDualInrCLM n d).comp (dualInlCLM n d)

private def phaseInrCLM (n d : ℕ) : MatrixSpace n d →L[ℝ] PhaseSpace n d :=
  (phaseDualInrCLM n d).comp (dualInrCLM n d)

private lemma phaseInlCLM_apply {n d : ℕ} (x : State n) :
    phaseInlCLM n d x = mkPhase x 0 0 := by
  dsimp only [phaseInlCLM]; rw [mkPhase_def]; dsimp only; rw [mkDual_zero]; rfl

private lemma phaseMidCLM_apply {n d : ℕ} (y : State n) :
    phaseMidCLM n d y = mkPhase 0 y 0 := by
  simp only [phaseMidCLM, ContinuousLinearMap.comp_apply, dualInlCLM_apply,
    phaseDualInrCLM_apply, mkPhase_def]

private lemma phaseInrCLM_apply {n d : ℕ} (z : MatrixSpace n d) :
    phaseInrCLM n d z = mkPhase 0 0 z := by
  simp only [phaseInrCLM, ContinuousLinearMap.comp_apply, dualInrCLM_apply,
    phaseDualInrCLM_apply, mkPhase_def]

private lemma toLp_pair_pair_eq_mkPhase {n d : ℕ} (x y : State n) (z : MatrixSpace n d) :
    WithLp.toLp 2 (x, WithLp.toLp 2 (y, z)) = mkPhase x y z := by rw [mkPhase_def, mkDual_def]

private lemma toLp_col_eq_matrixCol {n d : ℕ} (z : MatrixSpace n d) (j : Fin d) :
    WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (i, j)) = matrixCol z j := by rw [matrixCol_def]

private lemma measurable_ite_gradient_ofLp {ι : Type*} [Fintype ι]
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

private lemma measurable_ite_grad_add_clm {ι : Type*} [Fintype ι] {n d : ℕ}
    {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ}
    (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hH_diff : ∀ t ≤ T, Differentiable ℝ (H t))
    (L : EuclideanSpace ℝ ι →L[ℝ] PhaseSpace n d) (w₀ : PhaseSpace n d)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    Measurable (fun t ↦ if t ≤ T then (gradient (fun u ↦ H t (w₀ + L u)) v).ofLp i else 0) :=
  measurable_ite_gradient_ofLp (fun u ↦ hH_meas (w₀ + L u))
    (fun t ht ↦ (hH_diff t ht).comp ((differentiable_const _).add L.differentiable) _) i

private lemma brownianIntegrable_ite_of_sq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {F B : ℝ≥0 → ℝ}
    (hF_meas : Measurable (fun t ↦ if t ≤ T then F t else 0))
    (hB_int : IntegrableOn B (Set.Ioc 0 T) nnvolume)
    (hF_bd : ∀ t ≤ T, (F t) ^ 2 ≤ B t) :
    BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ if t ≤ T then F t else 0) := by
  have hpred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ if t ≤ T then F t else 0) :=
    (hF_meas.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have haesm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then F p.1 else 0)
      ((timeMeasure S).prod P) := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq haesm).mpr ?_
  have hsub : (timeMeasure S).restrict (Set.Iic T) ≤ timeMeasure T := by
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 S) (s' := Ioc 0 T)
      (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
  have hB_S : Integrable (fun t ↦ if t ≤ T then B t else 0) (timeMeasure S) := by
    rw [show (fun t ↦ if t ≤ T then B t else 0) = (Set.Iic T).indicator B from by
      ext t; by_cases ht : t ≤ T <;> simp [ht], integrable_indicator_iff measurableSet_Iic]
    exact (by rw [timeMeasure_def, ← nnvolume_def]; exact hB_int :
      Integrable B (timeMeasure T)).mono_measure hsub
  refine ((memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hB_S).comp_measurePreserving measurePreserving_fst)).mono'
    (haesm.pow 2) (.of_forall fun p ↦ ?_))
  by_cases hp : p.1 ≤ T
  · simpa [hp, Real.norm_of_nonneg (sq_nonneg _)] using hF_bd p.1 hp
  · simp [hp]

private lemma norm_phase_le {n d : ℕ} (w : PhaseSpace n d) :
    ‖phaseX w‖ ≤ ‖w‖ ∧ ‖phaseY w‖ ≤ ‖w‖ ∧ ‖phaseZ w‖ ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = ‖phaseX w‖ ^ 2 + ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by
    conv_lhs => rw [← mkPhase_eta w, norm_sq_mkPhase]
  refine ⟨?_, ?_, ?_⟩ <;> exact (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖phaseX w‖, sq_nonneg ‖phaseY w‖, sq_nonneg ‖phaseZ w‖])
    (norm_nonneg w)).2

private lemma contDiff_lin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (hb : ∀ x, ‖f x‖ ≤ 1 * ‖x‖) {k : WithTop ℕ∞} : ContDiff ℝ k f :=
  (LinearMap.mkContinuous { toFun := f, map_add' := ha, map_smul' := hs } 1 hb).contDiff

private lemma cd_phaseX {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseX (n := n) (d := d)) :=
  contDiff_lin (fun w₁ w₂ ↦ by
      conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseX_mkPhase])
    (fun c w ↦ by conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseX_mkPhase])
    fun w ↦ (norm_phase_le w).1.trans (by simp)

private lemma cd_phaseY {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseY (n := n) (d := d)) :=
  contDiff_lin (fun w₁ w₂ ↦ by
      conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseY_mkPhase])
    (fun c w ↦ by conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseY_mkPhase])
    fun w ↦ (norm_phase_le w).2.1.trans (by simp)

private lemma cd_phaseZ {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseZ (n := n) (d := d)) :=
  contDiff_lin (fun w₁ w₂ ↦ by
      conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseZ_mkPhase])
    (fun c w ↦ by conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseZ_mkPhase])
    fun w ↦ (norm_phase_le w).2.2.trans (by simp)

end Helpers

/-! ### 1. Global Existence and Uniqueness of the Stochastic Hamiltonian System (Theorem 1) -/

section Theorem1

private lemma thm1_ham_sys_exists_of_sign
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {s β₁ β₂ : ℝ}
    (hs : s = 1 ∨ s = -1) (hβ₂ : 0 < β₂)
    (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hH_diff : ∀ t ≤ T, Differentiable ℝ (H t))
    (hA0_int : IntegrableOn (fun t ↦ ‖hamOpA H t 0‖ ^ 2) (Set.Ioc 0 T) nnvolume)
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hA_mono : ∀ t ≤ T, ∀ w w' : PhaseSpace n d,
      β₂ * ‖w - w'‖ ^ 2 ≤ s * ⟪hamOpA H t w - hamOpA H t w', w - w'⟫_ℝ)
    (hg_mono : ∀ x x' : State n,
      β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪-phiGrad Φ x - (-phiGrad Φ x'), x - x'⟫_ℝ) :
    ∃ (X Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n d),
      IsHamiltonianSolution hB T a H Φ X Y Z ∧ ∀ t ω, T < t → Z t ω = 0 := by
  have := hB.isProbabilityMeasure
  let b : ℝ≥0 → Ω → PhaseSpace n d → State n :=
    fun t _ w ↦ hamGradY H t (phaseX w) (phaseY w) (phaseZ w)
  let σ : ℝ≥0 → Ω → PhaseSpace n d → MatrixSpace n d :=
    fun t _ w ↦ hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)
  let f : ℝ≥0 → Ω → PhaseSpace n d → State n :=
    fun t _ w ↦ hamGradX H t (phaseX w) (phaseY w) (phaseZ w)
  let g : Ω → State n → State n := fun _ x ↦ -phiGrad Φ x
  have hX_meas (w : PhaseSpace n d) (i : Fin n) :
      Measurable (fun t ↦ if t ≤ T then (hamGradX H t (phaseX w) (phaseY w) (phaseZ w)).ofLp i
        else 0) := by
    convert measurable_ite_grad_add_clm hH_meas hH_diff (phaseInlCLM n d)
      (mkPhase 0 (phaseY w) (phaseZ w)) (phaseX w) i using 3 with t
    simp [hamGradX_apply, phaseInlCLM_apply, ← mkPhase_add]
  have hY_meas (w : PhaseSpace n d) (i : Fin n) :
      Measurable (fun t ↦ if t ≤ T then (hamGradY H t (phaseX w) (phaseY w) (phaseZ w)).ofLp i
        else 0) := by
    convert measurable_ite_grad_add_clm hH_meas hH_diff (phaseMidCLM n d)
      (mkPhase (phaseX w) 0 (phaseZ w)) (phaseY w) i using 3 with t
    simp [hamGradY_apply, phaseMidCLM_apply, ← mkPhase_add]
  have hZ_meas (w : PhaseSpace n d) (i : Fin n) (j : Fin d) :
      Measurable (fun t ↦ if t ≤ T then (hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)).ofLp (i, j)
        else 0) := by
    convert measurable_ite_grad_add_clm hH_meas hH_diff (phaseInrCLM n d)
      (mkPhase (phaseX w) (phaseY w) 0) (phaseZ w) (i, j) using 3 with t
    simp [hamGradZ_apply, phaseInrCLM_apply, ← mkPhase_add]
  have hp0 : phaseX (0 : PhaseSpace n d) = 0 ∧ phaseY (0 : PhaseSpace n d) = 0 ∧
      phaseZ (0 : PhaseSpace n d) = 0 := by simp [← mkPhase_zero]
  have hbd_all (t : ℝ≥0) :
      ‖hamOpA H t 0‖ ^ 2 =
        ‖hamGradX H t 0 0 0‖ ^ 2 + ‖hamGradY H t 0 0 0‖ ^ 2 + ‖hamGradZ H t 0 0 0‖ ^ 2 := by
    rw [hamOpA_apply, hp0.1, hp0.2.1, hp0.2.2, norm_sq_mkPhase, norm_neg]
  have hcoord_sq {κ : Type} [Fintype κ] (v : EuclideanSpace ℝ κ) (k : κ) :
      (v.ofLp k) ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v k) 2
  obtain ⟨hβ₁, hA_lip_H, hΦ_lip⟩ := satisfiesAssu1Lipschitz_iff.mp hlip
  have hA_eq (t : ℝ≥0) (ω : Ω) (w : PhaseSpace n d) :
      WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) = hamOpA H t w := by
    rw [hamOpA_apply, mkPhase_def, mkDual_def]
  obtain ⟨X, Y, Z, hX, hY, hYT, hZ_bi, hZ_gt⟩ :=
    exists_monotoneFBSDESolution (b := b) (σ := σ) (f := f) (g := g)
      hB hc hmeas T hnat hs hβ₁ hβ₂
      (fun w i ↦ ((hY_meas w i).comp ℱ.measurable_fst_predictable).stronglyMeasurable)
      (fun w i j ↦ ((hZ_meas w i j).comp ℱ.measurable_fst_predictable).stronglyMeasurable)
      (fun w i ↦ ((hX_meas w i).comp ℱ.measurable_fst_predictable).stronglyMeasurable)
      (fun i ↦ brownianIntegrable_ite_of_sq_le (hY_meas 0 i) hA0_int fun t _ ↦ by
        rw [hbd_all t]
        have := hcoord_sq (hamGradY H t 0 0 0) i
        simp only [hp0.1, hp0.2.1, hp0.2.2] at this ⊢
        nlinarith [sq_nonneg ‖hamGradX H t 0 0 0‖, sq_nonneg ‖hamGradZ H t 0 0 0‖])
      (fun i j ↦ brownianIntegrable_ite_of_sq_le (hZ_meas 0 i j) hA0_int fun t _ ↦ by
        rw [hbd_all t]
        have := hcoord_sq (hamGradZ H t 0 0 0) (i, j)
        simp only [hp0.1, hp0.2.1, hp0.2.2] at this ⊢
        nlinarith [sq_nonneg ‖hamGradX H t 0 0 0‖, sq_nonneg ‖hamGradY H t 0 0 0‖])
      (fun i ↦ brownianIntegrable_ite_of_sq_le (hX_meas 0 i) hA0_int fun t _ ↦ by
        rw [hbd_all t]
        have := hcoord_sq (hamGradX H t 0 0 0) i
        simp only [hp0.1, hp0.2.1, hp0.2.2] at this ⊢
        nlinarith [sq_nonneg ‖hamGradY H t 0 0 0‖, sq_nonneg ‖hamGradZ H t 0 0 0‖])
      (fun t ht ω w w' ↦ by rw [hA_eq t ω w, hA_eq t ω w']; exact hA_lip_H t ht w w')
      (fun t ht ω w w' ↦ by rw [hA_eq t ω w, hA_eq t ω w']; exact hA_mono t ht w w')
      (fun _ ↦ stronglyMeasurable_const) (memLp_const _)
      (fun _ x x' ↦ by
        dsimp only [g]
        rw [show -phiGrad Φ x - -phiGrad Φ x' = -(phiGrad Φ x - phiGrad Φ x') by abel, norm_neg]
        exact hΦ_lip x x')
      (fun _ x x' ↦ hg_mono x x')
      stronglyMeasurable_const (memLp_const a)
  refine ⟨X, Y, Z, ?_, hZ_gt⟩
  rw [isHamiltonianSolution_iff]
  refine ⟨?_, ?_, hYT, hZ_bi⟩
  · simpa only [b, σ, toLp_pair_pair_eq_mkPhase, phaseX_mkPhase, phaseY_mkPhase,
      phaseZ_mkPhase, toLp_col_eq_matrixCol] using hX
  · simpa only [f, toLp_pair_pair_eq_mkPhase, phaseX_mkPhase, phaseY_mkPhase,
      phaseZ_mkPhase, toLp_col_eq_matrixCol] using hY

/-- **Uniqueness for the stochastic Hamiltonian system (Theorem 1)**: under either positive
(`SatisfiesAssu1PosMonotone`) or negative (`SatisfiesAssu1NegMonotone`) monotonicity — without
requiring Lipschitz continuity — any two `IsHamiltonianSolution` triples agree up to
indistinguishability of `X` and `Y` and `((timeMeasure T).prod P)`-a.e. equality of `Z`. -/
theorem thm1_ham_sys_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂ ∨ SatisfiesAssu1NegMonotone T H Φ β₂)
    {X₁ X₂ Y₁ Y₂ : ℝ≥0 → Ω → State n} {Z₁ Z₂ : ℝ≥0 → Ω → MatrixSpace n d}
    (hsol₁ : IsHamiltonianSolution hB T a H Φ X₁ Y₁ Z₁)
    (hsol₂ : IsHamiltonianSolution hB T a H Φ X₂ Y₂ Z₂) :
    X₁ ≡ᵐ[P] X₂ ∧ Y₁ ≡ᵐ[P] Y₂ ∧
      Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  let b : ℝ≥0 → Ω → PhaseSpace n d → State n :=
    fun t _ w ↦ hamGradY H t (phaseX w) (phaseY w) (phaseZ w)
  let σ : ℝ≥0 → Ω → PhaseSpace n d → MatrixSpace n d :=
    fun t _ w ↦ hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)
  let f : ℝ≥0 → Ω → PhaseSpace n d → State n :=
    fun t _ w ↦ hamGradX H t (phaseX w) (phaseY w) (phaseZ w)
  let g : Ω → State n → State n := fun _ x ↦ -phiGrad Φ x
  have hA_eq (t : ℝ≥0) (ω : Ω) (w : PhaseSpace n d) :
      WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) = hamOpA H t w := by
    rw [hamOpA_apply, mkPhase_def, mkDual_def]
  have mkX {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
      (hs : IsHamiltonianSolution hB T a H Φ X Y Z) :
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X (fun _ ↦ a)
        (fun t ω ↦ if t ≤ T then b t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 fun i ↦
          (σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))).ofLp (i, j) else 0) := by
    simpa only [b, σ, toLp_pair_pair_eq_mkPhase, phaseX_mkPhase, phaseY_mkPhase,
      phaseZ_mkPhase, toLp_col_eq_matrixCol] using hs.itoX
  have mkY {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
      (hs : IsHamiltonianSolution hB T a H Φ X Y Z) :
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
        (fun t ω ↦ if t ≤ T then -f t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 fun i ↦ (Z t ω).ofLp (i, j) else 0) := by
    simpa only [f, toLp_pair_pair_eq_mkPhase, phaseX_mkPhase, phaseY_mkPhase,
      phaseZ_mkPhase, toLp_col_eq_matrixCol] using hs.itoY
  have run {s : ℝ} (hs : s = 1 ∨ s = -1) (hβ₂ : 0 < β₂)
      (hA : ∀ t ≤ T, ∀ w w' : PhaseSpace n d,
        β₂ * ‖w - w'‖ ^ 2 ≤ s * ⟪hamOpA H t w - hamOpA H t w', w - w'⟫_ℝ)
      (hg : ∀ x x' : State n,
        β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪-phiGrad Φ x - (-phiGrad Φ x'), x - x'⟫_ℝ) :=
    monotoneFBSDESolution_indist (b := b) (σ := σ) (f := f) (g := g) hB hc hs hβ₂
      (fun t ht ω w w' ↦ by rw [hA_eq t ω w, hA_eq t ω w']; exact hA t ht w w')
      (fun _ x x' ↦ hg x x') EventuallyEq.rfl (mkX hsol₁) (mkY hsol₁)
      hsol₁.terminal_ae hsol₁.brownianIntegrable_Z (mkX hsol₂) (mkY hsol₂)
      hsol₂.terminal_ae hsol₂.brownianIntegrable_Z
  rcases hmono with hpos | hneg
  · obtain ⟨hβ₂, hA_pos, hΦ_pos⟩ := satisfiesAssu1PosMonotone_iff.mp hpos
    exact run (Or.inl rfl) hβ₂ (fun t ht w w' ↦ by simpa only [one_mul] using hA_pos t ht w w')
      fun x x' ↦ by
        rw [show -phiGrad Φ x - -phiGrad Φ x' = -(phiGrad Φ x - phiGrad Φ x') by abel,
          inner_neg_left]
        linarith [hΦ_pos x x']
  · obtain ⟨hβ₂, hA_neg, hΦ_neg⟩ := satisfiesAssu1NegMonotone_iff.mp hneg
    exact run (Or.inr rfl) hβ₂ (fun t ht w w' ↦ by linarith [hA_neg t ht w w']) fun x x' ↦ by
      rw [neg_neg, one_mul,
        show -phiGrad Φ x - -phiGrad Φ x' = -phiGrad Φ x + phiGrad Φ x' by abel]
      exact hΦ_neg x x'

/-- **Existence for the stochastic Hamiltonian system under repaired positive monotonicity**:
under `SatisfiesAssu1Lipschitz`, `SatisfiesAssu1PosMonotone`, time measurability, $x,y,z$
differentiability, and $L^2((0, T])$ square-integrability of `hamOpA H t 0`, there exists an
adapted `IsHamiltonianSolution` `(X, Y, Z)` with `Z t ω = 0` for `T < t`. -/
theorem thm1_ham_sys_exists_posMonotone
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ : ℝ}
    (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hH_diff : ∀ t ≤ T, Differentiable ℝ (H t))
    (hA0_int : IntegrableOn (fun t ↦ ‖hamOpA H t 0‖ ^ 2) (Set.Ioc 0 T) nnvolume)
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂) :
    ∃ (X Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n d),
      IsHamiltonianSolution hB T a H Φ X Y Z ∧ ∀ t ω, T < t → Z t ω = 0 := by
  obtain ⟨hβ₂, hA_pos, hΦ_pos⟩ := satisfiesAssu1PosMonotone_iff.mp hmono
  exact thm1_ham_sys_exists_of_sign hB hc hmeas T hnat (s := 1) (Or.inl rfl) hβ₂
    hH_meas hH_diff hA0_int hlip
    (fun t ht w w' ↦ by simpa only [one_mul] using hA_pos t ht w w')
    (fun x x' ↦ by
      rw [show -phiGrad Φ x - -phiGrad Φ x' = -(phiGrad Φ x - phiGrad Φ x') by abel,
        inner_neg_left]
      linarith [hΦ_pos x x'])

/-- **Existence for the stochastic Hamiltonian system under negative monotonicity**:
under `SatisfiesAssu1Lipschitz` and the paper's literal `SatisfiesAssu1NegMonotone`, there exists
an adapted `IsHamiltonianSolution` `(X, Y, Z)` with `Z t ω = 0` for `T < t`. -/
theorem thm1_ham_sys_exists_negMonotone
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ : ℝ}
    (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hH_diff : ∀ t ≤ T, Differentiable ℝ (H t))
    (hA0_int : IntegrableOn (fun t ↦ ‖hamOpA H t 0‖ ^ 2) (Set.Ioc 0 T) nnvolume)
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1NegMonotone T H Φ β₂) :
    ∃ (X Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n d),
      IsHamiltonianSolution hB T a H Φ X Y Z ∧ ∀ t ω, T < t → Z t ω = 0 := by
  obtain ⟨hβ₂, hA_neg, hΦ_neg⟩ := satisfiesAssu1NegMonotone_iff.mp hmono
  exact thm1_ham_sys_exists_of_sign hB hc hmeas T hnat (s := -1) (Or.inr rfl) hβ₂
    hH_meas hH_diff hA0_int hlip (fun t ht w w' ↦ by linarith [hA_neg t ht w w'])
    (fun x x' ↦ by
      rw [neg_neg, one_mul,
        show -phiGrad Φ x - -phiGrad Φ x' = -phiGrad Φ x + phiGrad Φ x' by abel]
      exact hΦ_neg x x')

/-- **Unified existence and uniqueness for the stochastic Hamiltonian system (Theorem 1)**:
under `SatisfiesAssu1Lipschitz` and either `SatisfiesAssu1PosMonotone` or
`SatisfiesAssu1NegMonotone`, there exists a globally unique `IsHamiltonianSolution` `(X, Y, Z)`
with `Z t ω = 0` for `T < t`. -/
theorem thm1_ham_sys_exists_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : Fin d) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₁ β₂ : ℝ}
    (hH_meas : ∀ w, Measurable (fun t ↦ H t w))
    (hH_diff : ∀ t ≤ T, Differentiable ℝ (H t))
    (hA0_int : IntegrableOn (fun t ↦ ‖hamOpA H t 0‖ ^ 2) (Set.Ioc 0 T) nnvolume)
    (hlip : SatisfiesAssu1Lipschitz T H Φ β₁)
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂ ∨ SatisfiesAssu1NegMonotone T H Φ β₂) :
    ∃ (X Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n d),
      IsHamiltonianSolution hB T a H Φ X Y Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ (X' Y' : ℝ≥0 → Ω → State n) (Z' : ℝ≥0 → Ω → MatrixSpace n d),
        IsHamiltonianSolution hB T a H Φ X' Y' Z' →
        X' ≡ᵐ[P] X ∧ Y' ≡ᵐ[P] Y ∧
          Function.uncurry Z' =ᵐ[(timeMeasure T).prod P] Function.uncurry Z := by
  rcases hmono with hpos | hneg
  · obtain ⟨X, Y, Z, hsol, hZ0⟩ := thm1_ham_sys_exists_posMonotone hB hc hmeas T hnat
      hH_meas hH_diff hA0_int hlip hpos
    exact ⟨X, Y, Z, hsol, hZ0, fun X' Y' Z' hsol' ↦
      thm1_ham_sys_unique hB hc (Or.inl hpos) hsol' hsol⟩
  · obtain ⟨X, Y, Z, hsol, hZ0⟩ := thm1_ham_sys_exists_negMonotone hB hc hmeas T hnat
      hH_meas hH_diff hA0_int hlip hneg
    exact ⟨X, Y, Z, hsol, hZ0, fun X' Y' Z' hsol' ↦
      thm1_ham_sys_unique hB hc (Or.inr hneg) hsol' hsol⟩

end Theorem1

/-! ### 2. Case-1 Erratum Disproofs for Assumption 1(ii) vs. Dual Convexity -/

section ErratumDisproofs

/-- **Case-1 erratum disproof (convexity vs. negative monotonicity)**: for every `1 ≤ n`, `d : ℕ`,
and `t ≤ T`, if `yz ↦ H t (x, yz)` is differentiable and convex on `DualSpace n d`, then
`SatisfiesAssu1NegMonotone T H Φ β₂` cannot hold for any `Φ` and `β₂`. -/
theorem not_convexOn_and_negMonotone {n d : ℕ} (hn : 1 ≤ n) {T t : ℝ≥0} (ht : t ≤ T)
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hdiff : ∀ x : State n,
      Differentiable ℝ (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))))
    (hconv : ∀ x : State n,
      ConvexOn ℝ Set.univ (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz)))) :
    ¬ SatisfiesAssu1NegMonotone T H Φ β₂ := by
  intro hneg
  obtain ⟨hβ₂, hA_neg, -⟩ := satisfiesAssu1NegMonotone_iff.mp hneg
  let i₀ : Fin n := ⟨0, hn⟩
  let y₁ : State n := EuclideanSpace.single i₀ (1 : ℝ)
  have hy₁_ne : y₁ ≠ 0 := fun h ↦ by simpa [y₁] using congrArg (fun v : State n ↦ v.ofLp i₀) h
  let p : DualSpace n d := mkDual y₁ 0
  let q : DualSpace n d := mkDual 0 0
  have hgrad := Convex.inner_gradient_sub_nonneg_of_convexOn (hconv 0) (hdiff 0) p q
  have hgp : gradient (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (0, yz))) p =
      mkDual (hamGradY H t 0 y₁ 0) (hamGradZ H t 0 y₁ 0) := by
    rw [← hamGradYZ_apply]; exact hamGradYZ_mkDual (hdiff 0 p)
  have hgq : gradient (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (0, yz))) q =
      mkDual (hamGradY H t 0 0 0) (hamGradZ H t 0 0 0) := by
    rw [← hamGradYZ_apply]; exact hamGradYZ_mkDual (hdiff 0 q)
  rw [hgp, hgq, ← mkDual_sub, show p - q = mkDual (y₁ - 0) (0 - 0) from (mkDual_sub _ _ _ _).symm,
    sub_zero, sub_zero, inner_mkDual] at hgrad
  have hA := hA_neg t ht (mkPhase 0 y₁ 0) (mkPhase 0 0 0)
  rw [hamOpA_apply, hamOpA_apply, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, phaseX_mkPhase,
    phaseY_mkPhase, phaseZ_mkPhase, ← mkPhase_sub, ← mkPhase_sub, sub_self, sub_zero, sub_zero,
    inner_mkPhase, inner_zero_right, zero_add, norm_sq_mkPhase, norm_zero, zero_pow two_ne_zero,
    zero_add] at hA
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hy₁_ne)]

/-- **Case-1 erratum disproof (strict convexity vs. negative monotonicity)**: for every `1 ≤ n`,
`d : ℕ`, and `t ≤ T`, if `yz ↦ H t (x, yz)` is differentiable and strictly convex on
`DualSpace n d` (as assumed in Theorem 2 and Proposition 3), then
`SatisfiesAssu1NegMonotone T H Φ β₂` fails for every `Φ` and `β₂`. -/
theorem not_strictConvexOn_and_negMonotone {n d : ℕ} (hn : 1 ≤ n) {T t : ℝ≥0} (ht : t ≤ T)
    {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hdiff : ∀ x : State n,
      Differentiable ℝ (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))))
    (hconv : ∀ x : State n,
      StrictConvexOn ℝ Set.univ (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz)))) :
    ¬ SatisfiesAssu1NegMonotone T H Φ β₂ :=
  not_convexOn_and_negMonotone hn ht hdiff fun x ↦ (hconv x).convexOn

/-- **Incompatibility of positive and negative monotonicity**: for every `1 ≤ n`,
`SatisfiesAssu1PosMonotone` and `SatisfiesAssu1NegMonotone` cannot hold simultaneously. -/
theorem not_satisfiesAssu1PosMonotone_and_negMonotone {n d : ℕ} (hn : 1 ≤ n)
    {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ β₂' : ℝ} :
    ¬ (SatisfiesAssu1PosMonotone T H Φ β₂ ∧ SatisfiesAssu1NegMonotone T H Φ β₂') := by
  rintro ⟨hpos, hneg⟩
  obtain ⟨hβ₂, hA_pos, -⟩ := satisfiesAssu1PosMonotone_iff.mp hpos
  obtain ⟨hβ₂', hA_neg, -⟩ := satisfiesAssu1NegMonotone_iff.mp hneg
  let i₀ : Fin n := ⟨0, hn⟩
  let x₁ : State n := EuclideanSpace.single i₀ (1 : ℝ)
  have hx₁_ne : x₁ ≠ 0 := fun h ↦ by simpa [x₁] using congrArg (fun v : State n ↦ v.ofLp i₀) h
  have h1 := hA_pos 0 (bot_le : (0 : ℝ≥0) ≤ T) (mkPhase x₁ 0 0) 0
  have h2 := hA_neg 0 (bot_le : (0 : ℝ≥0) ≤ T) (mkPhase x₁ 0 0) 0
  have hnw : 0 < ‖(mkPhase x₁ (0 : State n) (0 : MatrixSpace n d)) - 0‖ ^ 2 := by
    simp only [sub_zero, norm_sq_mkPhase, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx₁_ne)
  nlinarith

end ErratumDisproofs

/-! ### 3. Canonical Domain-Authentic Hamiltonian Systems -/

section CanonicalSystems

/-- Canonical positive-monotone Hamiltonian
$H^+(t, x, y, z) = \frac{1}{2}\|y\|^2 + \frac{1}{2}\|z\|^2 - \frac{1}{2}\|x\|^2$ on
`PhaseSpace 1 1`. -/
def stdHamPos (_t : ℝ≥0) (w : PhaseSpace 1 1) : ℝ :=
  (1 / 2 : ℝ) * ‖phaseY w‖ ^ 2 + (1 / 2 : ℝ) * ‖phaseZ w‖ ^ 2 - (1 / 2 : ℝ) * ‖phaseX w‖ ^ 2

/-- Definitional unfolding of `stdHamPos`. -/
theorem stdHamPos_def (t : ℝ≥0) : stdHamPos t = fun w ↦
    (1 / 2 : ℝ) * ‖phaseY w‖ ^ 2 + (1 / 2 : ℝ) * ‖phaseZ w‖ ^ 2 -
      (1 / 2 : ℝ) * ‖phaseX w‖ ^ 2 := by rfl

/-- Pointwise evaluation of `stdHamPos`. -/
theorem stdHamPos_apply (t : ℝ≥0) (w : PhaseSpace 1 1) : stdHamPos t w =
    (1 / 2 : ℝ) * ‖phaseY w‖ ^ 2 + (1 / 2 : ℝ) * ‖phaseZ w‖ ^ 2 -
      (1 / 2 : ℝ) * ‖phaseX w‖ ^ 2 := by rfl

/-- Evaluation of `stdHamPos` on `mkPhase x y z`. -/
@[simp] theorem stdHamPos_mkPhase (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) :
    stdHamPos t (mkPhase x y z) =
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [stdHamPos_apply, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase]

/-- Canonical quadratic terminal cost $\Phi^+(x) = \frac{1}{2}\|x\|^2$ on `State 1`. -/
def stdPhiPos (x : State 1) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `stdPhiPos`. -/
theorem stdPhiPos_def : stdPhiPos = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `stdPhiPos`. -/
@[simp] theorem stdPhiPos_apply (x : State 1) : stdPhiPos x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Canonical negative-monotone Hamiltonian $H^- = -H^+$ on `PhaseSpace 1 1`. -/
def stdHamNeg (t : ℝ≥0) (w : PhaseSpace 1 1) : ℝ := -stdHamPos t w

/-- Definitional unfolding of `stdHamNeg`. -/
theorem stdHamNeg_def (t : ℝ≥0) : stdHamNeg t = fun w ↦ -stdHamPos t w := by rfl

/-- Pointwise evaluation of `stdHamNeg`. -/
@[simp] theorem stdHamNeg_apply (t : ℝ≥0) (w : PhaseSpace 1 1) :
    stdHamNeg t w = -stdHamPos t w := by rfl

/-- Evaluation of `stdHamNeg` on `mkPhase x y z`. -/
theorem stdHamNeg_mkPhase (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) :
    stdHamNeg t (mkPhase x y z) =
      -((1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [stdHamNeg_apply, stdHamPos_mkPhase]

/-- Canonical negative-monotone terminal cost $\Phi^-(x) = -\Phi^+(x)$ on `State 1`. -/
def stdPhiNeg (x : State 1) : ℝ := -stdPhiPos x

/-- Definitional unfolding of `stdPhiNeg`. -/
theorem stdPhiNeg_def : stdPhiNeg = fun x ↦ -stdPhiPos x := by rfl

/-- Pointwise evaluation of `stdPhiNeg`. -/
@[simp] theorem stdPhiNeg_apply (x : State 1) : stdPhiNeg x = -stdPhiPos x := by rfl

/-- `stdHamPos t` is $C^2$ on `PhaseSpace 1 1`. -/
theorem contDiff_stdHamPos (t : ℝ≥0) : ContDiff ℝ 2 (stdHamPos t) := by
  rw [stdHamPos_def]
  exact ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseY)).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseZ))).sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseX))

/-- `stdPhiPos` is $C^2$ on `State 1`. -/
theorem contDiff_stdPhiPos : ContDiff ℝ 2 stdPhiPos :=
  stdPhiPos_def ▸ contDiff_const.mul (contDiff_norm_sq ℝ)

/-- `stdHamNeg t` is $C^2$ on `PhaseSpace 1 1`. -/
theorem contDiff_stdHamNeg (t : ℝ≥0) : ContDiff ℝ 2 (stdHamNeg t) :=
  stdHamNeg_def t ▸ (contDiff_stdHamPos t).neg

/-- `stdPhiNeg` is $C^2$ on `State 1`. -/
theorem contDiff_stdPhiNeg : ContDiff ℝ 2 stdPhiNeg :=
  stdPhiNeg_def ▸ contDiff_stdPhiPos.neg

/-- Exact $x$-partial gradient of `stdHamPos`: $H^+_x(t, x, y, z) = -x$. -/
theorem hamGradX_stdHamPos (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) :
    hamGradX stdHamPos t x y z = -x := by
  rw [hamGradX_apply, show (fun x' ↦ stdHamPos t (mkPhase x' y z)) =
      fun x' ↦ (-1 : ℝ) / 2 * ‖x'‖ ^ 2 + ((1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2) from
    funext fun x' ↦ by rw [stdHamPos_mkPhase]; ring, TauCeti.gradient_mul_norm_sq_add]; simp

/-- Exact $y$-partial gradient of `stdHamPos`: $H^+_y(t, x, y, z) = y$. -/
theorem hamGradY_stdHamPos (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) :
    hamGradY stdHamPos t x y z = y := by
  rw [hamGradY_apply, show (fun y' ↦ stdHamPos t (mkPhase x y' z)) =
      fun y' ↦ (1 : ℝ) / 2 * ‖y'‖ ^ 2 + ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2) from
    funext fun y' ↦ by rw [stdHamPos_mkPhase]; ring, TauCeti.gradient_mul_norm_sq_add]; simp

/-- Exact $z$-partial gradient of `stdHamPos`: $H^+_z(t, x, y, z) = z$. -/
theorem hamGradZ_stdHamPos (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) :
    hamGradZ stdHamPos t x y z = z := by
  rw [hamGradZ_apply, show (fun z' ↦ stdHamPos t (mkPhase x y z')) =
      fun z' ↦ (1 : ℝ) / 2 * ‖z'‖ ^ 2 + ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2) from
    funext fun z' ↦ by rw [stdHamPos_mkPhase]; ring, TauCeti.gradient_mul_norm_sq_add]; simp

/-- Exact operator evaluation `hamOpA stdHamPos t w = w`. -/
theorem hamOpA_stdHamPos (t : ℝ≥0) (w : PhaseSpace 1 1) : hamOpA stdHamPos t w = w := by
  rw [hamOpA_apply, hamGradX_stdHamPos, hamGradY_stdHamPos, hamGradZ_stdHamPos,
    neg_neg, mkPhase_eta]

/-- Exact terminal gradient `phiGrad stdPhiPos x = x`. -/
theorem phiGrad_stdPhiPos (x : State 1) : phiGrad stdPhiPos x = x := by
  rw [phiGrad_apply, show stdPhiPos = fun x' : State 1 ↦ (1 : ℝ) / 2 * ‖x'‖ ^ 2 + 0 from
    funext fun x' ↦ by rw [stdPhiPos_apply, add_zero], TauCeti.gradient_mul_norm_sq_add]; simp

/-- Exact $x$-partial gradient of `stdHamNeg`: $H^-_x(t, x, y, z) = x$. -/
theorem hamGradX_stdHamNeg (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) :
    hamGradX stdHamNeg t x y z = x := by
  rw [hamGradX_apply, show (fun x' ↦ stdHamNeg t (mkPhase x' y z)) =
      -(fun x' ↦ stdHamPos t (mkPhase x' y z)) from funext fun _ ↦ stdHamNeg_apply _ _,
    TauCeti.gradient_neg, ← hamGradX_apply, hamGradX_stdHamPos, neg_neg]

/-- Exact $y$-partial gradient of `stdHamNeg`: $H^-_y(t, x, y, z) = -y$. -/
theorem hamGradY_stdHamNeg (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) :
    hamGradY stdHamNeg t x y z = -y := by
  rw [hamGradY_apply, show (fun y' ↦ stdHamNeg t (mkPhase x y' z)) =
      -(fun y' ↦ stdHamPos t (mkPhase x y' z)) from funext fun _ ↦ stdHamNeg_apply _ _,
    TauCeti.gradient_neg, ← hamGradY_apply, hamGradY_stdHamPos]

/-- Exact $z$-partial gradient of `stdHamNeg`: $H^-_z(t, x, y, z) = -z$. -/
theorem hamGradZ_stdHamNeg (t : ℝ≥0) (x y : State 1) (z : MatrixSpace 1 1) :
    hamGradZ stdHamNeg t x y z = -z := by
  rw [hamGradZ_apply, show (fun z' ↦ stdHamNeg t (mkPhase x y z')) =
      -(fun z' ↦ stdHamPos t (mkPhase x y z')) from funext fun _ ↦ stdHamNeg_apply _ _,
    TauCeti.gradient_neg, ← hamGradZ_apply, hamGradZ_stdHamPos]

/-- Exact operator evaluation `hamOpA stdHamNeg t w = -w`. -/
theorem hamOpA_stdHamNeg (t : ℝ≥0) (w : PhaseSpace 1 1) : hamOpA stdHamNeg t w = -w := by
  rw [hamOpA_apply, hamGradX_stdHamNeg, hamGradY_stdHamNeg, hamGradZ_stdHamNeg,
    mkPhase_neg, mkPhase_eta]

/-- Exact terminal gradient `phiGrad stdPhiNeg x = -x`. -/
theorem phiGrad_stdPhiNeg (x : State 1) : phiGrad stdPhiNeg x = -x := by
  rw [phiGrad_apply, stdPhiNeg_def, show (fun x' ↦ -stdPhiPos x') = -stdPhiPos from rfl,
    TauCeti.gradient_neg, ← phiGrad_apply, phiGrad_stdPhiPos]

/-- `(stdHamPos, stdPhiPos)` satisfies `SatisfiesAssu1Lipschitz T stdHamPos stdPhiPos 1`. -/
theorem satisfiesAssu1Lipschitz_stdHamPos (T : ℝ≥0) :
    SatisfiesAssu1Lipschitz T stdHamPos stdPhiPos 1 := by
  rw [satisfiesAssu1Lipschitz_iff]
  exact ⟨one_pos, fun t _ w w' ↦ by simp [hamOpA_stdHamPos], fun x x' ↦ by simp [phiGrad_stdPhiPos]⟩

/-- `(stdHamPos, stdPhiPos)` satisfies `SatisfiesAssu1PosMonotone T stdHamPos stdPhiPos 1`. -/
theorem satisfiesAssu1PosMonotone_stdHamPos (T : ℝ≥0) :
    SatisfiesAssu1PosMonotone T stdHamPos stdPhiPos 1 := by
  rw [satisfiesAssu1PosMonotone_iff]
  exact ⟨one_pos, fun t _ w w' ↦ by simp [hamOpA_stdHamPos], fun x x' ↦ by simp [phiGrad_stdPhiPos]⟩

/-- Every $(y, z)$-fiber of `stdHamPos` is strictly convex on `DualSpace 1 1`. -/
theorem strictConvexOn_stdHamPos (t : ℝ≥0) (x : State 1) :
    StrictConvexOn ℝ Set.univ
      (fun yz : DualSpace 1 1 ↦ stdHamPos t (WithLp.toLp 2 (x, yz))) :=
  Convex.strictConvexOn_of_isLocallyUniformlyConvex
    (isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone
      (satisfiesAssu1PosMonotone_stdHamPos t) le_rfl (contDiff_stdHamPos t) x).1

/-- Exact Legendre-Fenchel running cost for `stdHamPos`:
$f^+(t, x, u, v) = \frac{1}{2}\|x\|^2 + \frac{1}{2}\|u\|^2 + \frac{1}{2}\|v\|^2$. -/
theorem legendreCost_stdHamPos (t : ℝ≥0) (x u : State 1) (v : MatrixSpace 1 1) :
    legendreCost stdHamPos t x u v =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hfib := (isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone
    (satisfiesAssu1PosMonotone_stdHamPos t) le_rfl (contDiff_stdHamPos t) x).1
  have hgrad : gradient (fun yz : DualSpace 1 1 ↦ stdHamPos t (WithLp.toLp 2 (x, yz)))
      (mkDual u v) = mkDual u v := by
    simpa only [hamGradYZ_apply, hamGradY_stdHamPos, hamGradZ_stdHamPos] using
      hamGradYZ_mkDual (H := stdHamPos) (t := t) (x := x) (y := u) (z := v)
        (hfib.contDiff.differentiable (by norm_num) (mkDual u v))
  rw [legendreCost_apply, Convex.parametricFenchel_apply,
    Dynamics.fenchelDual_eq_of_gradient_eq hfib hgrad]
  change ⟪mkDual u v, mkDual u v⟫_ℝ - stdHamPos t (WithLp.toLp 2 (x, mkDual u v)) = _
  rw [show WithLp.toLp 2 (x, mkDual u v) = mkPhase x u v by rw [mkPhase_def],
    stdHamPos_mkPhase, inner_mkDual, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- `legendreCost stdHamPos` satisfies `SatisfiesAssu2 T (legendreCost stdHamPos) 1`. -/
theorem satisfiesAssu2_legendreCost_stdHamPos (T : ℝ≥0) :
    SatisfiesAssu2 T (legendreCost stdHamPos) 1 := by
  rw [satisfiesAssu2_iff, show legendreCost stdHamPos =
      fun _ x u v ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 from by
    ext t x u v; exact legendreCost_stdHamPos t x u v]
  have hgr {κ : Type} [Fintype κ] (u : EuclideanSpace ℝ κ) (c : ℝ) :
      ‖gradient (fun u' : EuclideanSpace ℝ κ ↦ (1 / 2 : ℝ) * ‖u'‖ ^ 2 + c) u‖ = ‖u‖ := by
    rw [show (1 / 2 : ℝ) = (1 : ℝ) / 2 by norm_num, TauCeti.gradient_mul_norm_sq_add, one_smul]
  refine ⟨one_pos, fun _ _ ↦ ?_, fun _ _ x u v ↦ ?_, fun _ _ x u v ↦ ?_,
    fun _ _ x u v ↦ ?_, fun _ _ ↦ by simp⟩
  · exact ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseX)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseY))).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseZ))
  · rw [show (fun x' : State 1 ↦ (1 / 2 : ℝ) * ‖x'‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        (1 / 2 : ℝ) * ‖v‖ ^ 2) = fun x' ↦ (1 / 2 : ℝ) * ‖x'‖ ^ 2 +
        ((1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) from funext fun _ ↦ by ring, hgr]
    linarith [norm_nonneg u, norm_nonneg v]
  · rw [show (fun u' : State 1 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖u'‖ ^ 2 +
        (1 / 2 : ℝ) * ‖v‖ ^ 2) = fun u' ↦ (1 / 2 : ℝ) * ‖u'‖ ^ 2 +
        ((1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) from funext fun _ ↦ by ring, hgr]
    linarith [norm_nonneg x, norm_nonneg v]
  · rw [show (fun v' : MatrixSpace 1 1 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        (1 / 2 : ℝ) * ‖v'‖ ^ 2) = fun v' ↦ (1 / 2 : ℝ) * ‖v'‖ ^ 2 +
        ((1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2) from funext fun _ ↦ by ring, hgr]
    linarith [norm_nonneg x, norm_nonneg u]

/-- `(stdHamNeg, stdPhiNeg)` satisfies `SatisfiesAssu1Lipschitz T stdHamNeg stdPhiNeg 1`. -/
theorem satisfiesAssu1Lipschitz_stdHamNeg (T : ℝ≥0) :
    SatisfiesAssu1Lipschitz T stdHamNeg stdPhiNeg 1 := by
  rw [satisfiesAssu1Lipschitz_iff]
  exact ⟨one_pos,
    fun t _ w w' ↦ by rw [hamOpA_stdHamNeg, hamOpA_stdHamNeg, neg_sub_neg, norm_sub_rev, one_mul],
    fun x x' ↦ by rw [phiGrad_stdPhiNeg, phiGrad_stdPhiNeg, neg_sub_neg, norm_sub_rev, one_mul]⟩

/-- `(stdHamNeg, stdPhiNeg)` satisfies `SatisfiesAssu1NegMonotone T stdHamNeg stdPhiNeg 1`. -/
theorem satisfiesAssu1NegMonotone_stdHamNeg (T : ℝ≥0) :
    SatisfiesAssu1NegMonotone T stdHamNeg stdPhiNeg 1 := by
  rw [satisfiesAssu1NegMonotone_iff]
  refine ⟨one_pos, fun t _ w w' ↦ ?_, fun x x' ↦ ?_⟩
  · rw [hamOpA_stdHamNeg, hamOpA_stdHamNeg, show -w - -w' = -(w - w') by abel,
      inner_neg_left, real_inner_self_eq_norm_sq]; linarith
  · rw [phiGrad_stdPhiNeg, phiGrad_stdPhiNeg, neg_neg, show x + -x' = x - x' by abel,
      real_inner_self_eq_norm_sq, one_mul]

end CanonicalSystems

/-! ### 4. Joint Non-Vacuity Witnesses on `piGluedWienerProcess (Fin 1)` -/

section Witnesses

/-- **Joint non-vacuity witness (repaired positive monotonicity)**: on the nontrivial canonical
Wiener space `Fin 1 → ℕ → C(unitInterval, ℝ)` with `piGluedWienerProcess (Fin 1)`, `T = 1`, and
nonzero initial state `a ≠ 0`, `(stdHamPos, stdPhiPos)` satisfies `SatisfiesAssu1Lipschitz`,
`SatisfiesAssu1PosMonotone`, global dual strict convexity, `SatisfiesAssu2` for `legendreCost`,
and admits a globally unique `IsHamiltonianSolution`. -/
theorem exists_nontrivial_ham_sys_posMonotone_witness :
    let Ω := Fin 1 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 1)
    let B : Fin 1 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 1)
    let hm : ∀ t, StronglyMeasurable (fun ω (j : Fin 1) ↦ B j t ω) := fun t ↦
      (Measurable.of_eval fun j ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply j)).stronglyMeasurable
    let ℱ := Filtration.natural (fun u ω (j : Fin 1) ↦ B j u ω) hm
    let hB : IsFilteredIndepPreBrownian ℱ B P :=
      isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
    let a : State 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    Nontrivial Ω ∧ a ≠ 0 ∧
      SatisfiesAssu1Lipschitz 1 stdHamPos stdPhiPos 1 ∧
      SatisfiesAssu1PosMonotone 1 stdHamPos stdPhiPos 1 ∧
      (∀ t x, StrictConvexOn ℝ Set.univ
        (fun yz : DualSpace 1 1 ↦ stdHamPos t (WithLp.toLp 2 (x, yz)))) ∧
      SatisfiesAssu2 1 (legendreCost stdHamPos) 1 ∧
      ∃ (X Y : ℝ≥0 → Ω → State 1) (Z : ℝ≥0 → Ω → MatrixSpace 1 1),
        IsHamiltonianSolution hB 1 a stdHamPos stdPhiPos X Y Z ∧
        (∀ t ω, 1 < t → Z t ω = 0) ∧
        ∀ (X' Y' : ℝ≥0 → Ω → State 1) (Z' : ℝ≥0 → Ω → MatrixSpace 1 1),
          IsHamiltonianSolution hB 1 a stdHamPos stdPhiPos X' Y' Z' →
          X' ≡ᵐ[P] X ∧ Y' ≡ᵐ[P] Y ∧
            Function.uncurry Z' =ᵐ[(timeMeasure 1).prod P] Function.uncurry Z := by
  intro Ω P B hm ℱ hB a
  have hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) := fun j ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  have ha_ne : a ≠ 0 := fun h ↦ by simpa [a] using congrArg (fun v : State 1 ↦ v.ofLp 0) h
  have hA0_int : IntegrableOn (fun t ↦ ‖hamOpA stdHamPos t 0‖ ^ 2) (Set.Ioc 0 1) nnvolume := by
    simp only [hamOpA_stdHamPos, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; exact integrableOn_zero
  exact ⟨inferInstance, ha_ne, satisfiesAssu1Lipschitz_stdHamPos 1,
    satisfiesAssu1PosMonotone_stdHamPos 1, strictConvexOn_stdHamPos,
    satisfiesAssu2_legendreCost_stdHamPos 1,
    thm1_ham_sys_exists_unique hB hc hm 1 (ℱ.le_nullAugment P 1)
      (fun _ ↦ by simp only [stdHamPos_apply]; exact measurable_const)
      (fun t _ ↦ (contDiff_stdHamPos t).differentiable (by norm_num))
      hA0_int (satisfiesAssu1Lipschitz_stdHamPos 1)
      (Or.inl (satisfiesAssu1PosMonotone_stdHamPos 1))⟩

/-- **Joint non-vacuity witness (negative monotonicity)**: on the nontrivial canonical Wiener space
`Fin 1 → ℕ → C(unitInterval, ℝ)` with `piGluedWienerProcess (Fin 1)`, `T = 1`, and nonzero initial
state `a ≠ 0`, `(stdHamNeg, stdPhiNeg)` satisfies `SatisfiesAssu1Lipschitz` and
`SatisfiesAssu1NegMonotone` and admits a globally unique `IsHamiltonianSolution`. -/
theorem exists_nontrivial_ham_sys_negMonotone_witness :
    let Ω := Fin 1 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 1)
    let B : Fin 1 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 1)
    let hm : ∀ t, StronglyMeasurable (fun ω (j : Fin 1) ↦ B j t ω) := fun t ↦
      (Measurable.of_eval fun j ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply j)).stronglyMeasurable
    let ℱ := Filtration.natural (fun u ω (j : Fin 1) ↦ B j u ω) hm
    let hB : IsFilteredIndepPreBrownian ℱ B P :=
      isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
    let a : State 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    Nontrivial Ω ∧ a ≠ 0 ∧
      SatisfiesAssu1Lipschitz 1 stdHamNeg stdPhiNeg 1 ∧
      SatisfiesAssu1NegMonotone 1 stdHamNeg stdPhiNeg 1 ∧
      ∃ (X Y : ℝ≥0 → Ω → State 1) (Z : ℝ≥0 → Ω → MatrixSpace 1 1),
        IsHamiltonianSolution hB 1 a stdHamNeg stdPhiNeg X Y Z ∧
        (∀ t ω, 1 < t → Z t ω = 0) ∧
        ∀ (X' Y' : ℝ≥0 → Ω → State 1) (Z' : ℝ≥0 → Ω → MatrixSpace 1 1),
          IsHamiltonianSolution hB 1 a stdHamNeg stdPhiNeg X' Y' Z' →
          X' ≡ᵐ[P] X ∧ Y' ≡ᵐ[P] Y ∧
            Function.uncurry Z' =ᵐ[(timeMeasure 1).prod P] Function.uncurry Z := by
  intro Ω P B hm ℱ hB a
  have hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) := fun j ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  have ha_ne : a ≠ 0 := fun h ↦ by simpa [a] using congrArg (fun v : State 1 ↦ v.ofLp 0) h
  have hA0_int : IntegrableOn (fun t ↦ ‖hamOpA stdHamNeg t 0‖ ^ 2) (Set.Ioc 0 1) nnvolume := by
    simp only [hamOpA_stdHamNeg, neg_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]; exact integrableOn_zero
  exact ⟨inferInstance, ha_ne, satisfiesAssu1Lipschitz_stdHamNeg 1,
    satisfiesAssu1NegMonotone_stdHamNeg 1,
    thm1_ham_sys_exists_unique hB hc hm 1 (ℱ.le_nullAugment P 1)
      (fun _ ↦ by simp only [stdHamNeg_apply, stdHamPos_apply]; exact measurable_const)
      (fun t _ ↦ (contDiff_stdHamNeg t).differentiable (by norm_num))
      hA0_int (satisfiesAssu1Lipschitz_stdHamNeg 1)
      (Or.inr (satisfiesAssu1NegMonotone_stdHamNeg 1))⟩

end Witnesses

end Papers.arxiv_2111_02636
