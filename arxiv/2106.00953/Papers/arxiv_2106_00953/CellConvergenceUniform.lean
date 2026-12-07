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

public import Papers.arxiv_2106_00953.CellConvergencePeriodOps
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.HolderCompact
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Uniform-in-`N` $C^m$ Estimates and Anisotropic Space-Time Hölder Norm (`C^{p_1, p_2, \alpha}`)

Establishes uniform-in-$N$ $C^m$ estimates for the discrete cell problem solution
`discreteCell2D v σ N g` and connects them to the anisotropic space-time Hölder norm
$\mathbb{C}^{p_1, p_2, \alpha}(\mathbb{T} \times \mathbb{T}^2)$ built on `TauCeti.holderNorm`,
supporting Section 4.3 (`sec:ConvergenceDiscreteProblem`, Theorem 4.6 `thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):

1. **Uniform-in-`N` $C^m$ estimate (`norm_iteratedFDeriv_discreteCell2D_lift_le`)**: combines
   `norm_iteratedFDeriv_finiteCellSum_lift_le`, `norm_periodZeroMeanOp_le_uniform`,
   `norm_iteratedDeriv_periodZeroMeanOp_le`, and `norm_iteratedFDeriv_periodKernelCLM_le` via
   an inductive difference argument on `(I - T_τ) w_slice = G_slice`.
2. **Anisotropic space-time Hölder norm (`spaceTimeHolderNorm`)**: defines `iterPartialSpace`,
   `spaceTimePartial`, `spaceTimeHolderComponentNorm` (agreeing with `TauCeti.holderNorm`),
   and `spaceTimeHolderNorm`, together with nonnegativity, zero-iff characterization, and
   `spaceTimeHolderNorm_le_of_iteratedFDeriv`.
3. **Uniform Hölder stability (`spaceTimeHolderNorm_discreteCell2D_le`)**: packages the
   $\mathbb{C}^{p_1, p_2, \alpha}$ bound for `discreteCell2D v σ N g`.

## Main declarations

* `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_discreteCell2D_lift_le`
* `Papers.«arxiv-2106.00953».iterPartialSpace`, `Papers.«arxiv-2106.00953».spaceTimePartial`,
  `Papers.«arxiv-2106.00953».spaceTimeHolderComponentNorm`,
  `Papers.«arxiv-2106.00953».spaceTimeHolderNorm`
* `Papers.«arxiv-2106.00953».spaceTimeHolderComponentNorm_eq_tauCeti_holderNorm`,
  `Papers.«arxiv-2106.00953».spaceTimeHolderNorm_le_of_iteratedFDeriv`,
  `Papers.«arxiv-2106.00953».spaceTimeHolderNorm_discreteCell2D_le`

## Source correspondence

* Anisotropic space-time Hölder norm $\mathbb{C}^{p_1,p_2,\alpha}(\mathbb{T} \times \tilde Y)$
  (especially $\mathbb{C}^{2,6,\alpha}_0$) and uniform-in-$\Delta t$ resolvent stability for
  Theorem 4.6 (`thm:disc-to-cont`) in Section 4.3 of
  `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Uniform-in-`N` $C^m$ Bound for `discreteCell2D` -/

section UniformCellDerivatives

private lemma norm_iteratedFDeriv_comp_clm_right_le {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E₂ → G} (hf : ContDiff ℝ ∞ f)
    (L : E₁ →L[ℝ] E₂) (hL : ‖L‖ ≤ 1) (k : ℕ) (x : E₁) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  have hTS : HasFTaylorSeriesUpTo (⊤ : ℕ∞) f (ftaylorSeries ℝ f) := hf.ftaylorSeries
  let ι : E₁ →ᴬ[ℝ] E₂ := L.toContinuousAffineMap
  have hTS_comp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (f ∘ ⇑ι)
      (fun y n ↦ (ftaylorSeries ℝ f (ι y) n).compContinuousLinearMap fun _ ↦ ι.contLinear) :=
    hasFTaylorSeriesUpToOn_univ_iff.mp
      ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ι)
  have hcomp_eq : iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap fun _ ↦ L := by
    have hι : (⇑ι : E₁ → E₂) = L := rfl
    rw [← hι, ← hTS_comp.eq_iteratedFDeriv (by simp) x, ← hTS.eq_iteratedFDeriv (by simp) (ι x)]
    rfl
  rw [hcomp_eq]
  refine ((iteratedFDeriv ℝ k f (L x)).norm_compContinuousLinearMap_le _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simpa only [Finset.prod_const_one] using
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hL

private lemma norm_iteratedFDeriv_subtypeL_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ZeroMeanC2} (hu : ContDiff ℝ ∞ u) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (ZeroMeanC2.subtypeL ∘ u) x‖ = ‖iteratedFDeriv ℝ k u x‖ := by
  have hcomp := ZeroMeanC2.subtypeL.iteratedFDeriv_comp_left
    (hu.contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))) le_rfl (x := x)
  rw [hcomp]
  refine le_antisymm ?_ ?_
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v_t ↦ ?_
    rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      Submodule.subtypeL_apply]
    exact (iteratedFDeriv ℝ k u x).le_opNorm v_t
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v_t ↦ ?_
    have hnorm : ‖(iteratedFDeriv ℝ k u x) v_t‖ =
        ‖(ZeroMeanC2.subtypeL.compContinuousMultilinearMap (iteratedFDeriv ℝ k u x)) v_t‖ := by
      rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        Submodule.subtypeL_apply]
      rfl
    rw [hnorm]
    exact ContinuousMultilinearMap.le_opNorm _ v_t

private lemma norm_iteratedFDeriv_c0_slice_le_of_lift {F : ℝ → C(UnitAddTorus (Fin 2), ℝ)}
    {f : SpaceTimeTorus 2 → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hf : IsSmoothSpaceTime 2 f)
    (hF_eq : ∀ t x, F t x = f ((t : UnitAddCircle), x)) (k : ℕ) (t₀ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ q : STVec, ‖iteratedFDeriv ℝ k (liftFun2 f) q‖ ≤ B) :
    ‖iteratedFDeriv ℝ k F t₀‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun v_t ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hB (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).mpr
    fun x ↦ ?_
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 2 → ℝ, (fun c : Fin 2 ↦ (x₀ c : UnitAddCircle)) = x := by
    choose x₀ hx₀ using fun c : Fin 2 ↦ QuotientAddGroup.mk_surjective (x c)
    exact ⟨x₀, funext hx₀⟩
  let evalPt : C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦ ψ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun ψ ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm ψ x
  have hcomp_l := evalPt.iteratedFDeriv_comp_left
    (hF_cd.contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))) le_rfl (x := t₀)
  have hcomp_app := congrArg
    (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ ↦ M v_t) hcomp_l
  let ι : ℝ →ᴬ[ℝ] STVec :=
    { toFun := fun τ ↦ (τ, x₀)
      linear := LinearMap.inl ℝ ℝ (Fin 2 → ℝ)
      map_vadd' := fun p w ↦ by simp
      cont := by fun_prop }
  have hι_norm : ‖ι.contLinear‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z ↦ by
      rw [one_mul]
      change ‖(z, (0 : Fin 2 → ℝ))‖ ≤ ‖z‖
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg z)]
  have hfn : evalPt ∘ F = liftFun2 f ∘ ⇑ι := by
    ext τ
    rw [Function.comp_apply, Function.comp_apply, liftFun2_apply]
    have hιτ : ι τ = (τ, x₀) := rfl
    rw [hιτ]
    dsimp only [evalPt, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hF_eq, spaceTimeLift_apply, hx₀]
  have hTS : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (liftFun2 f) (ftaylorSeries ℝ (liftFun2 f)) :=
    (contDiff_liftFun2 hf).ftaylorSeries
  have hTS_comp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (liftFun2 f ∘ ⇑ι)
      (fun τ n ↦ (ftaylorSeries ℝ (liftFun2 f) (ι τ) n).compContinuousLinearMap
        fun _ ↦ ι.contLinear) :=
    hasFTaylorSeriesUpToOn_univ_iff.mp
      ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ι)
  have hcomp_eq : iteratedFDeriv ℝ k (liftFun2 f ∘ ⇑ι) t₀ =
      (iteratedFDeriv ℝ k (liftFun2 f) (t₀, x₀)).compContinuousLinearMap
        fun _ ↦ ι.contLinear := by
    rw [← hTS_comp.eq_iteratedFDeriv (by simp) t₀, ← hTS.eq_iteratedFDeriv (by simp) (t₀, x₀)]
    rfl
  change |evalPt ((iteratedFDeriv ℝ k F t₀) v_t)| ≤ _
  have hcomp_app' : (iteratedFDeriv ℝ k (evalPt ∘ F) t₀) v_t =
      evalPt ((iteratedFDeriv ℝ k F t₀) v_t) := by
    simpa [ContinuousLinearMap.compContinuousMultilinearMap_coe] using hcomp_app
  rw [← hcomp_app', hfn, hcomp_eq, ← Real.norm_eq_abs]
  have hle1 : ‖((iteratedFDeriv ℝ k (liftFun2 f) (t₀, x₀)).compContinuousLinearMap
      fun _ ↦ ι.contLinear) v_t‖ ≤
      ‖(iteratedFDeriv ℝ k (liftFun2 f) (t₀, x₀)).compContinuousLinearMap
        fun _ ↦ ι.contLinear‖ * ∏ i, ‖v_t i‖ :=
    ContinuousMultilinearMap.le_opNorm _ v_t
  have hle2 : ‖(iteratedFDeriv ℝ k (liftFun2 f) (t₀, x₀)).compContinuousLinearMap
      fun _ ↦ ι.contLinear‖ ≤ ‖iteratedFDeriv ℝ k (liftFun2 f) (t₀, x₀)‖ := by
    refine ((iteratedFDeriv ℝ k (liftFun2 f) (t₀, x₀)).norm_compContinuousLinearMap_le _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hι_norm
  exact hle1.trans (mul_le_mul_of_nonneg_right (hle2.trans (hbd (t₀, x₀)))
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

private def cwSeq (δ : ℝ) (CG CT : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / δ) * (CG n + ∑ i : Fin n, (n.choose ((i : ℕ) + 1) : ℝ) * CT ((i : ℕ) + 1) *
    cwSeq δ CG CT (n - ((i : ℕ) + 1)))
termination_by n
decreasing_by
  have := i.isLt
  omega

private lemma cwSeq_eq (δ : ℝ) (CG CT : ℕ → ℝ) (n : ℕ) :
    cwSeq δ CG CT n = (1 / δ) * (CG n +
      ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * CT (i + 1) *
        cwSeq δ CG CT (n - (i + 1))) := by
  conv_lhs => unfold cwSeq
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (n.choose (i + 1) : ℝ) * CT (i + 1) *
    cwSeq δ CG CT (n - (i + 1))) n]

private lemma cwSeq_nonneg {δ : ℝ} (hδ : 0 < δ) {CG CT : ℕ → ℝ}
    (hCG : ∀ j, 0 ≤ CG j) (hCT : ∀ j, 0 ≤ CT j) (n : ℕ) :
    0 ≤ cwSeq δ CG CT n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [cwSeq_eq]
    refine mul_nonneg (by positivity) (add_nonneg (hCG n) (Finset.sum_nonneg fun i hi ↦ ?_))
    have hi_lt : i < n := Finset.mem_range.mp hi
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCT (i + 1)))
      (ih (n - (i + 1)) (by omega))

private lemma norm_iteratedFDeriv_discreteCell2D_slice_le (v : VelocityField 2) {σ : ℝ}
    (hσ : σ ≠ 0) (m : ℕ) :
    ∃ Cw : ℕ → ℝ, (∀ j, 0 ≤ Cw j) ∧
      ∀ {N : ℕ}, 0 < N → ∀ {g : SpaceTimeTorus 2 → ℝ}, IsSmoothSpaceTime 2 g →
        IsMeanZeroSpace 2 g → ∀ {G : ℕ → ℝ}, (∀ j ≤ m, 0 ≤ G j) →
          (∀ j ≤ m, ∀ q : STVec, ‖iteratedFDeriv ℝ j (liftFun2 g) q‖ ≤ G j) →
          ∀ {hcont : ∀ τ : ℝ, Continuous fun x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x)},
          ∀ j ≤ m, ∀ τ : ℝ,
            ‖iteratedFDeriv ℝ j (fun t : ℝ ↦
              (⟨fun x ↦ discreteCell2D v σ N g ((t : UnitAddCircle), x), hcont t⟩ :
                C(UnitAddTorus (Fin 2), ℝ))) τ‖ ≤
              Cw j * ∑ r ∈ Finset.range (j + 1), G r := by
  obtain ⟨δ, hδ_pos, hδ_lt, hT_bd⟩ := norm_periodZeroMeanOp_le_uniform v hσ
  choose CT hCT_nn hCT_bd using fun j : ℕ ↦ norm_iteratedDeriv_periodZeroMeanOp_le v hσ j
  choose CG hCG_nn hCG_bd using fun j : ℕ ↦ norm_iteratedFDeriv_finiteCellSum_lift_le v j
  let Cw : ℕ → ℝ := cwSeq δ CG CT
  have hCw_eq : ∀ n : ℕ, Cw n = (1 / δ) * (CG n +
      ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * CT (i + 1) * Cw (n - (i + 1))) :=
    cwSeq_eq δ CG CT
  have hCw_nn : ∀ j : ℕ, 0 ≤ Cw j := cwSeq_nonneg hδ_pos hCG_nn hCT_nn
  refine ⟨Cw, hCw_nn, fun {N} hN {g} hg hgmean {G} hG_nn hG_bd {hcont} j hj τ₀ ↦ ?_⟩
  obtain ⟨M, hM, hgb⟩ := hg.exists_abs_le
  let K₁ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK₁ : IsCompact K₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let q₁ : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun u i ↦ (u i : UnitAddCircle)
  have hq₁ : Topology.IsQuotientMap q₁ := TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap
  have hK₁_surj : ∀ a : UnitAddTorus (Fin 2), ∃ u ∈ K₁, q₁ u = a := fun a ↦ by
    refine ⟨fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (a i) : ℝ), fun i _ ↦ ?_, ?_⟩
    · have h2 : (AddCircle.equivIco (1 : ℝ) 0 (a i) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (a i)).2
      exact ⟨h2.1, h2.2.le⟩
    · ext i
      exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := a i)
  have hW_lift : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) ↦
      discreteCell2D v σ N g ((p.1 : UnitAddCircle), q₁ p.2) := by
    simpa only [spaceTimeLift_apply] using
      isSmoothSpaceTime_iff.mp (isSmoothSpaceTime_discreteCell2D v hσ hN hg hgmean)
  obtain ⟨hWc, hW_cd⟩ := contDiff_continuousMap_of_lift hq₁ hK₁ hK₁_surj
    (H := ℝ) (F := fun τ x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x)) hW_lift
  have hG_lift : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) ↦
      finiteCellSum v σ N g ((p.1 : UnitAddCircle), q₁ p.2) := by
    simpa only [spaceTimeLift_apply] using
      isSmoothSpaceTime_iff.mp (isSmoothSpaceTime_finiteCellSum v hσ hN hg)
  obtain ⟨hGc, hG_cd⟩ := contDiff_continuousMap_of_lift hq₁ hK₁ hK₁_surj
    (H := ℝ) (F := fun τ x ↦ finiteCellSum v σ N g ((τ : UnitAddCircle), x)) hG_lift
  let W_map : ℝ → C(UnitAddTorus (Fin 2), ℝ) := fun t ↦
    ⟨fun x ↦ discreteCell2D v σ N g ((t : UnitAddCircle), x), hWc t⟩
  let G_map : ℝ → C(UnitAddTorus (Fin 2), ℝ) := fun t ↦
    ⟨fun x ↦ finiteCellSum v σ N g ((t : UnitAddCircle), x), hGc t⟩
  let w_slice : ℝ → ZeroMeanC2 := fun t ↦ projZeroMean (W_map t)
  let G_slice : ℝ → ZeroMeanC2 := fun t ↦ projZeroMean (G_map t)
  have hw_cd : ContDiff ℝ ∞ w_slice := projZeroMean.contDiff.comp hW_cd
  have hG_cd' : ContDiff ℝ ∞ G_slice := projZeroMean.contDiff.comp hG_cd
  have hw_coe : ZeroMeanC2.subtypeL ∘ w_slice = W_map := funext fun t ↦ by
    apply ContinuousMap.ext
    intro x
    have hm : torusMeanCLM (W_map t) = 0 := by
      rw [torusMeanCLM_apply]
      exact isMeanZeroSpace_iff.mp (discreteCell2D_meanZero v hσ hN hM hg.measurable hgb hgmean)
        (t : UnitAddCircle)
    rw [Function.comp_apply, Submodule.subtypeL_apply]
    dsimp only [w_slice]
    rw [projZeroMean_apply, hm, zero_smul, sub_zero]
  have hG_coe : ZeroMeanC2.subtypeL ∘ G_slice = G_map := funext fun t ↦ by
    apply ContinuousMap.ext
    intro x
    have hm : torusMeanCLM (G_map t) = 0 := by
      rw [torusMeanCLM_apply]
      exact isMeanZeroSpace_iff.mp (finiteCellSum_meanZero v σ N hg.measurable hgb hgmean)
        (t : UnitAddCircle)
    rw [Function.comp_apply, Submodule.subtypeL_apply]
    dsimp only [G_slice]
    rw [projZeroMean_apply, hm, zero_smul, sub_zero]
  have hw_rel : ∀ t : ℝ,
      w_slice t = G_slice t + periodZeroMeanOp v σ hN t (w_slice t) := fun t ↦ by
    apply Subtype.ext
    ext x
    have hw_t : (w_slice t : C(UnitAddTorus (Fin 2), ℝ)) x = W_map t x := by
      rw [← Submodule.subtypeL_apply ZeroMeanC2 (w_slice t)]
      exact congrArg (fun φ : C(UnitAddTorus (Fin 2), ℝ) ↦ φ x) (congrFun hw_coe t)
    have hG_t : (G_slice t : C(UnitAddTorus (Fin 2), ℝ)) x = G_map t x := by
      rw [← Submodule.subtypeL_apply ZeroMeanC2 (G_slice t)]
      exact congrArg (fun φ : C(UnitAddTorus (Fin 2), ℝ) ↦ φ x) (congrFun hG_coe t)
    change (w_slice t : C(UnitAddTorus (Fin 2), ℝ)) x = (G_slice t : C(UnitAddTorus (Fin 2), ℝ)) x +
      ((periodZeroMeanOp v σ hN t (w_slice t) : ZeroMeanC2) : C(UnitAddTorus (Fin 2), ℝ)) x
    rw [hw_t, hG_t, periodZeroMeanOp_apply v hσ]
    have hcoe_eq : ⇑(w_slice t : C(UnitAddTorus (Fin 2), ℝ)) =
        fun y ↦ discreteCell2D v σ N g ((t : UnitAddCircle), y) := funext fun y ↦ by
      rw [← Submodule.subtypeL_apply ZeroMeanC2 (w_slice t)]
      exact congrArg (fun φ : C(UnitAddTorus (Fin 2), ℝ) ↦ φ y) (congrFun hw_coe t)
    rw [hcoe_eq]
    dsimp only [W_map, G_map, ContinuousMap.coe_mk]
    rw [finiteCellSum_apply v σ N g]
    exact discreteCell2D_eq_finiteSum_add_periodOp2D v hσ hN hM hg.measurable hgb hgmean
      (t : UnitAddCircle) x
  have hG_bound : ∀ k ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ k G_slice t‖ ≤ CG k * ∑ r ∈ Finset.range (k + 1), G r := by
    intro k hk t
    rw [← norm_iteratedFDeriv_subtypeL_comp hG_cd' k t, hG_coe]
    have hsum_nn : 0 ≤ CG k * ∑ r ∈ Finset.range (k + 1), G r :=
      mul_nonneg (hCG_nn k) (Finset.sum_nonneg fun r hr ↦
        hG_nn r ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hk))
    refine norm_iteratedFDeriv_c0_slice_le_of_lift hG_cd
      (isSmoothSpaceTime_finiteCellSum v hσ hN hg) (fun _ _ ↦ rfl) k t hsum_nn ?_
    intro q
    exact hCG_bd k σ hN hg (fun r hr ↦ hG_nn r (hr.trans hk))
      (fun r hr z ↦ hG_bd r (hr.trans hk) z) q
  have hw_slice_bd : ∀ k ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ k w_slice t‖ ≤ Cw k * ∑ r ∈ Finset.range (k + 1), G r := by
    intro k
    induction k using Nat.strongRecOn with
    | ind n ih =>
      intro hn t₀
      let T : ℝ → ZeroMeanC2 →L[ℝ] ZeroMeanC2 := periodZeroMeanOp v σ hN
      let S : ℝ → ZeroMeanC2 →L[ℝ] ZeroMeanC2 := fun t ↦ T t - T t₀
      have hT_cd : ContDiff ℝ ∞ T := contDiff_periodZeroMeanOp v hσ hN
      have hS_cd : ContDiff ℝ ∞ S := hT_cd.sub contDiff_const
      have hT_tau_cd : ContDiff ℝ ∞ (fun t ↦ T t₀ (w_slice t)) :=
        (T t₀).contDiff.comp hw_cd
      have hS_app_cd : ContDiff ℝ ∞ (fun t ↦ S t (w_slice t)) := hS_cd.clm_apply hw_cd
      have heq_fn : (fun t ↦ w_slice t - T t₀ (w_slice t)) =
          fun t ↦ G_slice t + S t (w_slice t) := funext fun t ↦ by
        have h1 : w_slice t = G_slice t + T t (w_slice t) := hw_rel t
        have h2 := congrArg (· - T t₀ (w_slice t)) h1
        change w_slice t - T t₀ (w_slice t) = G_slice t + (T t - T t₀) (w_slice t)
        rw [h2, sub_apply]
        abel
      let ones : Fin n → ℝ := fun _ ↦ 1
      have hderiv_eq := congrArg (fun φ : ℝ → ZeroMeanC2 ↦ iteratedFDeriv ℝ n φ t₀ ones) heq_fn
      have hlhs_eq : iteratedFDeriv ℝ n (fun t ↦ w_slice t - T t₀ (w_slice t)) t₀ ones =
          iteratedFDeriv ℝ n w_slice t₀ ones - T t₀ (iteratedFDeriv ℝ n w_slice t₀ ones) := by
        have hsub := iteratedFDeriv_sub_apply (f := w_slice) (g := fun t ↦ T t₀ (w_slice t))
          (hw_cd.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
          (hT_tau_cd.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))) (x := t₀)
        change (iteratedFDeriv ℝ n (w_slice - fun t ↦ T t₀ (w_slice t)) t₀) ones = _
        rw [hsub, sub_apply]
        congr 1
        have hcomp := (T t₀).iteratedFDeriv_comp_left
          (hw_cd.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))) le_rfl (x := t₀)
        change iteratedFDeriv ℝ n ((T t₀) ∘ w_slice) t₀ ones = _
        rw [hcomp]
        rfl
      have hones_norm : ‖iteratedFDeriv ℝ n w_slice t₀‖ =
          ‖iteratedFDeriv ℝ n w_slice t₀ ones‖ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iteratedFDeriv]
      have hδ_lb : δ * ‖iteratedFDeriv ℝ n w_slice t₀‖ ≤
          ‖iteratedFDeriv ℝ n w_slice t₀ ones - T t₀ (iteratedFDeriv ℝ n w_slice t₀ ones)‖ := by
        rw [hones_norm]
        have hT_le : ‖T t₀ (iteratedFDeriv ℝ n w_slice t₀ ones)‖ ≤
            (1 - δ) * ‖iteratedFDeriv ℝ n w_slice t₀ ones‖ :=
          ((T t₀).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hT_bd hN t₀) (norm_nonneg _))
        have htri : ‖iteratedFDeriv ℝ n w_slice t₀ ones‖ -
            ‖T t₀ (iteratedFDeriv ℝ n w_slice t₀ ones)‖ ≤
            ‖iteratedFDeriv ℝ n w_slice t₀ ones - T t₀ (iteratedFDeriv ℝ n w_slice t₀ ones)‖ :=
          norm_sub_norm_le _ _
        linarith
      have hrhs_le1 :
          ‖iteratedFDeriv ℝ n (fun t ↦ G_slice t + S t (w_slice t)) t₀ ones‖ ≤
            ‖iteratedFDeriv ℝ n G_slice t₀‖ +
              ‖iteratedFDeriv ℝ n (fun t ↦ S t (w_slice t)) t₀‖ := by
        have hadd := iteratedFDeriv_add_apply (f := G_slice) (g := fun t ↦ S t (w_slice t))
          (hG_cd'.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
          (hS_app_cd.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))) (x := t₀)
        change ‖(iteratedFDeriv ℝ n (G_slice + fun t ↦ S t (w_slice t)) t₀) ones‖ ≤ _
        rw [hadd, add_apply]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (ContinuousMultilinearMap.le_opNorm _ ones).trans_eq ?_
          simp [ones, Finset.prod_const_one]
        · refine (ContinuousMultilinearMap.le_opNorm _ ones).trans_eq ?_
          simp [ones, Finset.prod_const_one]
      have hS_clm := norm_iteratedFDeriv_clm_apply hS_cd hw_cd t₀ (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hS0 : ‖iteratedFDeriv ℝ 0 S t₀‖ = 0 := by
        rw [norm_iteratedFDeriv_zero]
        simp [S]
      have hS_pos : ∀ i : ℕ, ‖iteratedFDeriv ℝ (i + 1) S t₀‖ ≤ CT (i + 1) := fun i ↦ by
        have hsub : iteratedFDeriv ℝ (i + 1) S t₀ =
            iteratedFDeriv ℝ (i + 1) T t₀ -
              iteratedFDeriv ℝ (i + 1) (fun _ : ℝ ↦ T t₀) t₀ :=
          iteratedFDeriv_sub_apply
            (hT_cd.contDiffAt.of_le (by simp : ((i + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
            ((contDiff_const (c := T t₀)).contDiffAt.of_le
              (by simp : ((i + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        rw [hsub, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, sub_zero,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hCT_bd (i + 1) hN t₀
      have hsumG_mono : ∀ k ≤ n, ∑ r ∈ Finset.range (k + 1), G r ≤
          ∑ r ∈ Finset.range (n + 1), G r := fun k hk ↦
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hk))
          fun r hr _ ↦ hG_nn r ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hn)
      have hS_bd : ‖iteratedFDeriv ℝ n (fun t ↦ S t (w_slice t)) t₀‖ ≤
          (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * CT (i + 1) * Cw (n - (i + 1))) *
            ∑ r ∈ Finset.range (n + 1), G r := by
        refine hS_clm.trans ?_
        rw [Finset.sum_range_succ', hS0, mul_zero, zero_mul, add_zero, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hsub_lt : n - (i + 1) < n := by omega
        have hsub_le : n - (i + 1) ≤ m := hsub_lt.le.trans hn
        have hih := ih (n - (i + 1)) hsub_lt hsub_le t₀
        have hih' : ‖iteratedFDeriv ℝ (n - (i + 1)) w_slice t₀‖ ≤
            Cw (n - (i + 1)) * ∑ r ∈ Finset.range (n + 1), G r :=
          hih.trans (mul_le_mul_of_nonneg_left (hsumG_mono _ (by omega)) (hCw_nn _))
        have h1 : (n.choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) S t₀‖ ≤
            (n.choose (i + 1) : ℝ) * CT (i + 1) :=
          mul_le_mul_of_nonneg_left (hS_pos i) (Nat.cast_nonneg _)
        have h2 := mul_le_mul h1 hih' (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hCT_nn (i + 1)))
        calc (n.choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) S t₀‖ *
              ‖iteratedFDeriv ℝ (n - (i + 1)) w_slice t₀‖
            ≤ (n.choose (i + 1) : ℝ) * CT (i + 1) *
                (Cw (n - (i + 1)) * ∑ r ∈ Finset.range (n + 1), G r) := h2
          _ = (n.choose (i + 1) : ℝ) * CT (i + 1) * Cw (n - (i + 1)) *
                ∑ r ∈ Finset.range (n + 1), G r := by ring
      have hδ_tot : δ * ‖iteratedFDeriv ℝ n w_slice t₀‖ ≤
          (CG n + ∑ i ∈ Finset.range n,
              (n.choose (i + 1) : ℝ) * CT (i + 1) * Cw (n - (i + 1))) *
            ∑ r ∈ Finset.range (n + 1), G r := by
        calc δ * ‖iteratedFDeriv ℝ n w_slice t₀‖
            ≤ ‖iteratedFDeriv ℝ n w_slice t₀ ones - T t₀ (iteratedFDeriv ℝ n w_slice t₀ ones)‖ :=
              hδ_lb
          _ = ‖iteratedFDeriv ℝ n (fun t ↦ G_slice t + S t (w_slice t)) t₀ ones‖ := by
              rw [← hlhs_eq, hderiv_eq]
          _ ≤ ‖iteratedFDeriv ℝ n G_slice t₀‖ +
                ‖iteratedFDeriv ℝ n (fun t ↦ S t (w_slice t)) t₀‖ := hrhs_le1
          _ ≤ CG n * ∑ r ∈ Finset.range (n + 1), G r +
                (∑ i ∈ Finset.range n,
                    (n.choose (i + 1) : ℝ) * CT (i + 1) * Cw (n - (i + 1))) *
                  ∑ r ∈ Finset.range (n + 1), G r := add_le_add (hG_bound n hn t₀) hS_bd
          _ = (CG n + ∑ i ∈ Finset.range n,
                (n.choose (i + 1) : ℝ) * CT (i + 1) * Cw (n - (i + 1))) *
                ∑ r ∈ Finset.range (n + 1), G r := by ring
      rw [hCw_eq n]
      calc ‖iteratedFDeriv ℝ n w_slice t₀‖
          = (1 / δ) * (δ * ‖iteratedFDeriv ℝ n w_slice t₀‖) := by
            field_simp [hδ_pos.ne']
        _ ≤ (1 / δ) * ((CG n + ∑ i ∈ Finset.range n,
              (n.choose (i + 1) : ℝ) * CT (i + 1) * Cw (n - (i + 1))) *
            ∑ r ∈ Finset.range (n + 1), G r) :=
            mul_le_mul_of_nonneg_left hδ_tot (by positivity)
        _ = (1 / δ) * (CG n + ∑ i ∈ Finset.range n,
              (n.choose (i + 1) : ℝ) * CT (i + 1) * Cw (n - (i + 1))) *
            ∑ r ∈ Finset.range (n + 1), G r := by ring
  have hw_eq_coe : (fun t : ℝ ↦
      (⟨fun x ↦ discreteCell2D v σ N g ((t : UnitAddCircle), x), hcont t⟩ :
        C(UnitAddTorus (Fin 2), ℝ))) = ZeroMeanC2.subtypeL ∘ w_slice := by
    ext t x
    rw [Function.comp_apply, Submodule.subtypeL_apply]
    exact (congrArg (fun φ : C(UnitAddTorus (Fin 2), ℝ) ↦ φ x) (congrFun hw_coe t)).symm
  rw [hw_eq_coe, norm_iteratedFDeriv_subtypeL_comp hw_cd j τ₀]
  exact hw_slice_bd j hj τ₀

/-- **Uniform-in-`N` $C^m$ stability of `discreteCell2D`**: for any `v : VelocityField 2`,
`σ ≠ 0`, and derivative order `m : ℕ`, there exists `C ≥ 0` depending only on `(v, σ, m)` such
that for every `N ≥ 1` and every smooth spatial-mean-zero `g`,
`‖D^m (liftFun2 (discreteCell2D v σ N g)) q‖ ≤ C * ∑ j ≤ m, G j` uniformly on `STVec`. -/
theorem norm_iteratedFDeriv_discreteCell2D_lift_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {g : SpaceTimeTorus 2 → ℝ},
      IsSmoothSpaceTime 2 g → IsMeanZeroSpace 2 g → ∀ {G : ℕ → ℝ}, (∀ j ≤ m, 0 ≤ G j) →
        (∀ j ≤ m, ∀ q : STVec, ‖iteratedFDeriv ℝ j (liftFun2 g) q‖ ≤ G j) →
        ∀ q : STVec,
          ‖iteratedFDeriv ℝ m (liftFun2 (discreteCell2D v σ N g)) q‖ ≤
            C * ∑ j ∈ Finset.range (m + 1), G j := by
  choose CG hCG_nn hCG_bd using fun j : ℕ ↦ norm_iteratedFDeriv_finiteCellSum_lift_le v j
  choose CK hCK_nn hCK_bd using fun j : ℕ ↦ norm_iteratedFDeriv_periodKernelCLM_le v hσ j
  obtain ⟨Cw, hCw_nn, hCw_bd⟩ := norm_iteratedFDeriv_discreteCell2D_slice_le v hσ m
  let C : ℝ := CG m + ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * CK i * Cw (m - i)
  have hC_nn : 0 ≤ C := add_nonneg (hCG_nn m) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCK_nn i)) (hCw_nn (m - i)))
  refine ⟨C, hC_nn, fun {N} hN {g} hg hgmean {G} hG_nn hG_bd q₀ ↦ ?_⟩
  obtain ⟨M, hM, hgb⟩ := hg.exists_abs_le
  let K₁ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK₁ : IsCompact K₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let q₁ : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun u i ↦ (u i : UnitAddCircle)
  have hq₁ : Topology.IsQuotientMap q₁ := TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap
  have hK₁_surj : ∀ a : UnitAddTorus (Fin 2), ∃ u ∈ K₁, q₁ u = a := fun a ↦ by
    refine ⟨fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (a i) : ℝ), fun i _ ↦ ?_, ?_⟩
    · have h2 : (AddCircle.equivIco (1 : ℝ) 0 (a i) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (a i)).2
      exact ⟨h2.1, h2.2.le⟩
    · ext i
      exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := a i)
  have hW_lift : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) ↦
      discreteCell2D v σ N g ((p.1 : UnitAddCircle), q₁ p.2) := by
    simpa only [spaceTimeLift_apply] using
      isSmoothSpaceTime_iff.mp (isSmoothSpaceTime_discreteCell2D v hσ hN hg hgmean)
  obtain ⟨hWc, hW_cd⟩ := contDiff_continuousMap_of_lift hq₁ hK₁ hK₁_surj
    (H := ℝ) (F := fun τ x ↦ discreteCell2D v σ N g ((τ : UnitAddCircle), x)) hW_lift
  let W_map : ℝ → C(UnitAddTorus (Fin 2), ℝ) := fun t ↦
    ⟨fun x ↦ discreteCell2D v σ N g ((t : UnitAddCircle), x), hWc t⟩
  let W_st : STVec → C(UnitAddTorus (Fin 2), ℝ) := W_map ∘ ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)
  have hW_st_cd : ContDiff ℝ ∞ W_st := hW_cd.comp (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).contDiff
  have hfin_cd : ContDiff ℝ ∞ (liftFun2 (finiteCellSum v σ N g)) :=
    contDiff_liftFun2 (isSmoothSpaceTime_finiteCellSum v hσ hN hg)
  have hper_cd : ContDiff ℝ ∞ (fun q : STVec ↦ periodKernelCLM v σ hN q (W_st q)) :=
    (contDiff_periodKernelCLM v hσ hN).clm_apply hW_st_cd
  have hsplit : liftFun2 (discreteCell2D v σ N g) =
      fun q : STVec ↦ liftFun2 (finiteCellSum v σ N g) q +
        periodKernelCLM v σ hN q (W_st q) := funext fun q ↦ by
    rw [liftFun2_apply, spaceTimeLift_apply,
      discreteCell2D_eq_finiteSum_add_periodOp2D v hσ hN hM hg.measurable hgb hgmean,
      liftFun2_apply, spaceTimeLift_apply, finiteCellSum_apply, periodKernelCLM_apply v hσ hN]
    dsimp only [W_st, W_map, Function.comp_apply, ContinuousLinearMap.coe_fst']
    rfl
  rw [hsplit]
  have hsum_eq : (fun q : STVec ↦ liftFun2 (finiteCellSum v σ N g) q +
      periodKernelCLM v σ hN q (W_st q)) =
      liftFun2 (finiteCellSum v σ N g) + fun q ↦ periodKernelCLM v σ hN q (W_st q) := rfl
  rw [hsum_eq, iteratedFDeriv_add_apply
    (hfin_cd.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (hper_cd.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)))]
  have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simpa using norm_fst_le z
  have hsumG_mono : ∀ k ≤ m, ∑ r ∈ Finset.range (k + 1), G r ≤
      ∑ r ∈ Finset.range (m + 1), G r := fun k hk ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hk))
      fun r hr _ ↦ hG_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hW_st_bd : ∀ k ≤ m, ‖iteratedFDeriv ℝ k W_st q₀‖ ≤
      Cw k * ∑ r ∈ Finset.range (m + 1), G r := fun k hk ↦ by
    refine (norm_iteratedFDeriv_comp_clm_right_le hW_cd
      (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)) hfst_norm k q₀).trans ?_
    exact (hCw_bd hN hg hgmean hG_nn hG_bd k hk q₀.1).trans
      (mul_le_mul_of_nonneg_left (hsumG_mono k hk) (hCw_nn k))
  have hper_bd : ‖iteratedFDeriv ℝ m (fun q ↦ periodKernelCLM v σ hN q (W_st q)) q₀‖ ≤
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * CK i * Cw (m - i)) *
        ∑ r ∈ Finset.range (m + 1), G r := by
    refine (norm_iteratedFDeriv_clm_apply (contDiff_periodKernelCLM v hσ hN) hW_st_cd q₀
      (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (periodKernelCLM v σ hN) q₀‖ *
          ‖iteratedFDeriv ℝ (m - i) W_st q₀‖
        ≤ (m.choose i : ℝ) * CK i * (Cw (m - i) * ∑ r ∈ Finset.range (m + 1), G r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hCK_bd i hN q₀) (Nat.cast_nonneg _))
            (hW_st_bd (m - i) (by omega)) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (hCK_nn i))
      _ = (m.choose i : ℝ) * CK i * Cw (m - i) * ∑ r ∈ Finset.range (m + 1), G r := by ring
  have hfin_bd := hCG_bd m σ hN hg hG_nn hG_bd q₀
  refine (norm_add_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ m (liftFun2 (finiteCellSum v σ N g)) q₀‖ +
        ‖iteratedFDeriv ℝ m (fun q ↦ periodKernelCLM v σ hN q (W_st q)) q₀‖
      ≤ CG m * ∑ r ∈ Finset.range (m + 1), G r +
          (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * CK i * Cw (m - i)) *
            ∑ r ∈ Finset.range (m + 1), G r := add_le_add hfin_bd hper_bd
    _ = C * ∑ r ∈ Finset.range (m + 1), G r := by dsimp only [C]; ring

end UniformCellDerivatives

/-! ### 2. Anisotropic Space-Time Hölder Norm and Uniform Bounds -/

section SpaceTimeHolderNorm

/-- Iterated spatial partial derivatives
$\partial_{x_1}^{\beta_1} \partial_{x_2}^{\beta_2} f$ on `SpaceTimeTorus 2`. -/
def iterPartialSpace (β₁ β₂ : ℕ) (f : SpaceTimeTorus 2 → ℝ) : SpaceTimeTorus 2 → ℝ :=
  (partialSpace 0)^[β₁] ((partialSpace 1)^[β₂] f)

/-- Definitional unfolding of `iterPartialSpace`. -/
theorem iterPartialSpace_def (β₁ β₂ : ℕ) (f : SpaceTimeTorus 2 → ℝ) :
    iterPartialSpace β₁ β₂ f = (partialSpace 0)^[β₁] ((partialSpace 1)^[β₂] f) := by
  rfl

/-- Iterated space-time mixed partial derivatives
$\partial_\tau^j \partial_{x_1}^{\beta_1} \partial_{x_2}^{\beta_2} f$ on `SpaceTimeTorus 2`. -/
def spaceTimePartial (j β₁ β₂ : ℕ) (f : SpaceTimeTorus 2 → ℝ) : SpaceTimeTorus 2 → ℝ :=
  (partialTau)^[j] (iterPartialSpace β₁ β₂ f)

/-- Definitional unfolding of `spaceTimePartial`. -/
theorem spaceTimePartial_def (j β₁ β₂ : ℕ) (f : SpaceTimeTorus 2 → ℝ) :
    spaceTimePartial j β₁ β₂ f = (partialTau)^[j] (iterPartialSpace β₁ β₂ f) := by
  rfl

/-- Component $\mathbb{C}^\alpha(\mathbb{T} \times \mathbb{T}^2)$ norm
$\Vert g \Vert_\infty + [g]_\alpha$ (agreeing with `TauCeti.holderNorm`). -/
def spaceTimeHolderComponentNorm (α : ℝ≥0) (g : SpaceTimeTorus 2 → ℝ) : ℝ :=
  supNorm g + (nnHolderNorm α g : ℝ)

/-- Definitional unfolding of `spaceTimeHolderComponentNorm`. -/
theorem spaceTimeHolderComponentNorm_def (α : ℝ≥0) (g : SpaceTimeTorus 2 → ℝ) :
    spaceTimeHolderComponentNorm α g = supNorm g + (nnHolderNorm α g : ℝ) := by
  rfl

/-- Nonnegativity of `spaceTimeHolderComponentNorm`. -/
@[simp] theorem spaceTimeHolderComponentNorm_nonneg (α : ℝ≥0) (g : SpaceTimeTorus 2 → ℝ) :
    0 ≤ spaceTimeHolderComponentNorm α g :=
  add_nonneg (supNorm_nonneg g) NNReal.zero_le_coe

/-- For continuous `g`, `spaceTimeHolderComponentNorm α g` equals `TauCeti.holderNorm α` of its
compact `BoundedContinuousFunction`. -/
theorem spaceTimeHolderComponentNorm_eq_tauCeti_holderNorm (α : ℝ≥0)
    {g : SpaceTimeTorus 2 → ℝ} (hg : Continuous g) :
    spaceTimeHolderComponentNorm α g =
      TauCeti.holderNorm α (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩) := by
  let F : BoundedContinuousFunction (SpaceTimeTorus 2) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
  have hnorm : ‖F‖ = supNorm g := by
    refine le_antisymm ?_ ?_
    · exact (BoundedContinuousFunction.norm_le (supNorm_nonneg g)).mpr fun p ↦ by
        rw [Real.norm_eq_abs, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
        exact abs_le_supNorm_of_continuous hg p
    · exact supNorm_le (norm_nonneg F) fun p ↦ by
        have hF : F p = g p := by
          rw [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
        rw [← hF, ← Real.norm_eq_abs]
        exact F.norm_coe_le_norm p
  have hcoe : (F : SpaceTimeTorus 2 → ℝ) = g := rfl
  rw [spaceTimeHolderComponentNorm_def, TauCeti.holderNorm_def, hnorm, hcoe]

/-- Anisotropic space-time Hölder norm $\Vert f \Vert_{\mathbb{C}^{p_1, p_2, \alpha}}$ summing
`spaceTimeHolderComponentNorm` over $0 \le j \le p_1$ time derivatives and $0 \le \beta_1 +
\beta_2 \le p_2$ spatial derivatives. -/
def spaceTimeHolderNorm (p₁ p₂ : ℕ) (α : ℝ≥0) (f : SpaceTimeTorus 2 → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p₁ + 1),
    ∑ β₁ ∈ Finset.range (p₂ + 1),
      ∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
        spaceTimeHolderComponentNorm α (spaceTimePartial j β₁ β₂ f)

/-- Definitional unfolding of `spaceTimeHolderNorm`. -/
theorem spaceTimeHolderNorm_def (p₁ p₂ : ℕ) (α : ℝ≥0) (f : SpaceTimeTorus 2 → ℝ) :
    spaceTimeHolderNorm p₁ p₂ α f =
      ∑ j ∈ Finset.range (p₁ + 1),
        ∑ β₁ ∈ Finset.range (p₂ + 1),
          ∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
            spaceTimeHolderComponentNorm α (spaceTimePartial j β₁ β₂ f) := by
  rfl

/-- Nonnegativity of `spaceTimeHolderNorm`. -/
@[simp] theorem spaceTimeHolderNorm_nonneg (p₁ p₂ : ℕ) (α : ℝ≥0) (f : SpaceTimeTorus 2 → ℝ) :
    0 ≤ spaceTimeHolderNorm p₁ p₂ α f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    spaceTimeHolderComponentNorm_nonneg α _

/-- `supNorm f` is bounded by `spaceTimeHolderNorm p₁ p₂ α f`. -/
theorem supNorm_le_spaceTimeHolderNorm (p₁ p₂ : ℕ) (α : ℝ≥0) (f : SpaceTimeTorus 2 → ℝ) :
    supNorm f ≤ spaceTimeHolderNorm p₁ p₂ α f := by
  have h0_mem : 0 ∈ Finset.range (p₁ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p₁)
  have h1_mem : 0 ∈ Finset.range (p₂ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p₂)
  have h2_mem : 0 ∈ Finset.range (p₂ + 1 - 0) := Finset.mem_range.mpr (Nat.zero_lt_succ p₂)
  have hcomp : supNorm f ≤ spaceTimeHolderComponentNorm α (spaceTimePartial 0 0 0 f) := by
    have heq : spaceTimePartial 0 0 0 f = f := rfl
    rw [heq, spaceTimeHolderComponentNorm_def]
    exact le_add_of_nonneg_right NNReal.zero_le_coe
  have hsingle2 : spaceTimeHolderComponentNorm α (spaceTimePartial 0 0 0 f) ≤
      ∑ β₂ ∈ Finset.range (p₂ + 1 - 0),
        spaceTimeHolderComponentNorm α (spaceTimePartial 0 0 β₂ f) :=
    Finset.single_le_sum
      (f := fun β₂ ↦ spaceTimeHolderComponentNorm α (spaceTimePartial 0 0 β₂ f))
      (fun _ _ ↦ spaceTimeHolderComponentNorm_nonneg α _) h2_mem
  have hsingle1 : (∑ β₂ ∈ Finset.range (p₂ + 1 - 0),
        spaceTimeHolderComponentNorm α (spaceTimePartial 0 0 β₂ f)) ≤
      ∑ β₁ ∈ Finset.range (p₂ + 1), ∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
        spaceTimeHolderComponentNorm α (spaceTimePartial 0 β₁ β₂ f) :=
    Finset.single_le_sum
      (f := fun β₁ ↦ ∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
        spaceTimeHolderComponentNorm α (spaceTimePartial 0 β₁ β₂ f))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ spaceTimeHolderComponentNorm_nonneg α _) h1_mem
  have hsingle0 : (∑ β₁ ∈ Finset.range (p₂ + 1), ∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
        spaceTimeHolderComponentNorm α (spaceTimePartial 0 β₁ β₂ f)) ≤
      spaceTimeHolderNorm p₁ p₂ α f :=
    Finset.single_le_sum
      (f := fun j ↦ ∑ β₁ ∈ Finset.range (p₂ + 1), ∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
        spaceTimeHolderComponentNorm α (spaceTimePartial j β₁ β₂ f))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        spaceTimeHolderComponentNorm_nonneg α _) h0_mem
  exact hcomp.trans (hsingle2.trans (hsingle1.trans hsingle0))

private def evalCMM {k : ℕ} (w : Fin k → STVec) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ STVec) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i : Fin k, ‖w i‖)
    fun M ↦ by
      rw [mul_comm]
      exact M.le_opNorm w

private lemma liftFun2_step_deriv {f h : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f)
    {k : ℕ} (w : Fin k → STVec)
    (hh : ∀ q : STVec, liftFun2 h q = iteratedFDeriv ℝ k (liftFun2 f) q w) (e : STVec)
    (q : STVec) :
    fderiv ℝ (liftFun2 h) q e = iteratedFDeriv ℝ (k + 1) (liftFun2 f) q (Fin.cons e w) := by
  have heq : liftFun2 h = evalCMM w ∘ iteratedFDeriv ℝ k (liftFun2 f) := funext hh
  have hcd : ContDiff ℝ ∞ (iteratedFDeriv ℝ k (liftFun2 f)) :=
    (contDiff_liftFun2 hf).iteratedFDeriv_right (by simp : (k : ℕ∞ω) + (∞ : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hfd : HasFDerivAt (evalCMM w ∘ iteratedFDeriv ℝ k (liftFun2 f))
      ((evalCMM w).comp (fderiv ℝ (iteratedFDeriv ℝ k (liftFun2 f)) q)) q :=
    (evalCMM w).hasFDerivAt.comp q (hcd.differentiable (by decide) q).hasFDerivAt
  rw [heq, hfd.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (iteratedFDeriv ℝ k (liftFun2 f)) q e) w = _
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
    continuousMultilinearCurryLeftEquiv_symm_apply, Fin.cons_zero, Fin.tail_cons]

private lemma liftFun2_partialTau_step {f h : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f)
    {k : ℕ} (w : Fin k → STVec)
    (hh : ∀ q : STVec, liftFun2 h q = iteratedFDeriv ℝ k (liftFun2 f) q w) :
    ∀ q : STVec, liftFun2 (partialTau h) q =
      iteratedFDeriv ℝ (k + 1) (liftFun2 f) q (Fin.cons (1, 0) w) := fun q ↦ by
  have heq : liftFun2 h = evalCMM w ∘ iteratedFDeriv ℝ k (liftFun2 f) := funext hh
  have hcd_h : ContDiff ℝ ∞ (liftFun2 h) := by
    rw [heq]
    exact (evalCMM w).contDiff.comp
      ((contDiff_liftFun2 hf).iteratedFDeriv_right (by simp : (k : ℕ∞ω) + (∞ : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  have hd_line : HasDerivAt (fun s : ℝ ↦ q + s • ((1 : ℝ), (0 : Fin 2 → ℝ))) (1, 0) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℝ), (0 : Fin 2 → ℝ))).const_add q
    simpa only [one_smul] using h1
  have hcomp := (hcd_h.differentiable (by decide)
    (q + (0 : ℝ) • ((1 : ℝ), (0 : Fin 2 → ℝ)))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_line
  simp only [zero_smul, add_zero] at hcomp
  have htau : (fun s : ℝ ↦ h ((spaceTimeLift q.1 q.2).1 + (s : UnitAddCircle),
      (spaceTimeLift q.1 q.2).2)) =
      liftFun2 h ∘ fun s : ℝ ↦ q + s • ((1 : ℝ), (0 : Fin 2 → ℝ)) := funext fun s ↦ by
    simp only [Function.comp_apply, liftFun2_apply, spaceTimeLift_apply]
    congr 2
    · change (q.1 : UnitAddCircle) + (s : UnitAddCircle) = ((q.1 + s * 1 : ℝ) : UnitAddCircle)
      rw [mul_one, QuotientAddGroup.mk_add]
    · ext i; simp
  rw [liftFun2_apply, partialTau_apply, htau, hcomp.deriv]
  exact liftFun2_step_deriv hf w hh (1, 0) q

private lemma liftFun2_partialSpace_step {f h : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f)
    {k : ℕ} (w : Fin k → STVec)
    (hh : ∀ q : STVec, liftFun2 h q = iteratedFDeriv ℝ k (liftFun2 f) q w) (c : Fin 2) :
    ∀ q : STVec, liftFun2 (partialSpace c h) q =
      iteratedFDeriv ℝ (k + 1) (liftFun2 f) q (Fin.cons (0, Pi.single c 1) w) := fun q ↦ by
  have heq : liftFun2 h = evalCMM w ∘ iteratedFDeriv ℝ k (liftFun2 f) := funext hh
  have hcd_h : ContDiff ℝ ∞ (liftFun2 h) := by
    rw [heq]
    exact (evalCMM w).contDiff.comp
      ((contDiff_liftFun2 hf).iteratedFDeriv_right (by simp : (k : ℕ∞ω) + (∞ : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  let e : STVec := (0, (Pi.single c (1 : ℝ) : Fin 2 → ℝ))
  have hd_line : HasDerivAt (fun s : ℝ ↦ q + s • e) e 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add q
    simpa only [one_smul] using h1
  have hcomp := (hcd_h.differentiable (by decide) (q + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hd_line
  simp only [zero_smul, add_zero] at hcomp
  have hspace : (fun s : ℝ ↦ h ((spaceTimeLift q.1 q.2).1,
      fun i ↦ (spaceTimeLift q.1 q.2).2 i + if i = c then (s : UnitAddCircle) else 0)) =
      liftFun2 h ∘ fun s : ℝ ↦ q + s • e := funext fun s ↦ by
    simp only [Function.comp_apply, liftFun2_apply, spaceTimeLift_apply, e]
    congr 2
    · simp
    · ext i
      by_cases hi : i = c
      · subst hi
        simp [QuotientAddGroup.mk_add]
      · simp [hi]
  rw [liftFun2_apply, partialSpace_apply, hspace, hcomp.deriv]
  exact liftFun2_step_deriv hf w hh e q

private lemma iteratedFDeriv_cast_fin {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {q : E} {m n : ℕ} (h : m = n)
    (w : Fin m → E) :
    iteratedFDeriv ℝ m f q w = iteratedFDeriv ℝ n f q (fun i ↦ w (Fin.cast h.symm i)) := by
  subst h; rfl

private lemma liftFun2_spaceTimePartial_eq_iteratedFDeriv {f : SpaceTimeTorus 2 → ℝ}
    (hf : IsSmoothSpaceTime 2 f) (j β₁ β₂ : ℕ) :
    ∃ w : Fin (j + β₁ + β₂) → STVec, (∀ i, ‖w i‖ ≤ 1) ∧
      ∀ q : STVec, liftFun2 (spaceTimePartial j β₁ β₂ f) q =
        iteratedFDeriv ℝ (j + β₁ + β₂) (liftFun2 f) q w := by
  have he_tau : ‖((1 : ℝ), (0 : Fin 2 → ℝ))‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs, abs_one]
  have he_sp : ∀ c : Fin 2, ‖((0 : ℝ), (Pi.single c (1 : ℝ) : Fin 2 → ℝ))‖ ≤ 1 := fun c ↦ by
    rw [Prod.norm_def]
    dsimp only
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      by_cases hi : i = c
      · subst hi; simp
      · simp [hi]
  have hβ2 : ∃ w : Fin β₂ → STVec, (∀ i, ‖w i‖ ≤ 1) ∧
      ∀ q : STVec, liftFun2 ((partialSpace 1)^[β₂] f) q =
        iteratedFDeriv ℝ β₂ (liftFun2 f) q w := by
    induction β₂ with
    | zero =>
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun q ↦ by simp⟩
    | succ β₂ ih =>
      obtain ⟨w, hw_norm, hw_eq⟩ := ih
      refine ⟨Fin.cons (0, (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) w, ?_, fun q ↦ ?_⟩
      · intro i
        refine Fin.cases (he_sp 1) (fun i' ↦ hw_norm i') i
      · rw [Function.iterate_succ_apply']
        exact liftFun2_partialSpace_step hf w hw_eq 1 q
  have hsp : ∃ w : Fin (β₁ + β₂) → STVec, (∀ i, ‖w i‖ ≤ 1) ∧
      ∀ q : STVec, liftFun2 (iterPartialSpace β₁ β₂ f) q =
        iteratedFDeriv ℝ (β₁ + β₂) (liftFun2 f) q w := by
    induction β₁ with
    | zero =>
      obtain ⟨w, hw_norm, hw_eq⟩ := hβ2
      have h0 : β₂ = 0 + β₂ := (zero_add β₂).symm
      refine ⟨fun i ↦ w (Fin.cast h0.symm i), fun i ↦ hw_norm _, fun q ↦ ?_⟩
      change liftFun2 ((partialSpace 1)^[β₂] f) q = _
      exact (hw_eq q).trans (iteratedFDeriv_cast_fin h0 w)
    | succ β₁ ih =>
      obtain ⟨w, hw_norm, hw_eq⟩ := ih
      have hsucc : (β₁ + β₂) + 1 = β₁ + 1 + β₂ := by omega
      let w0 : Fin ((β₁ + β₂) + 1) → STVec :=
        Fin.cons ((0 : ℝ), (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)) w
      refine ⟨fun i ↦ w0 (Fin.cast hsucc.symm i), ?_, fun q ↦ ?_⟩
      · intro i
        simpa only [w0] using Fin.cases (he_sp 0) (fun i' ↦ hw_norm i') (Fin.cast hsucc.symm i)
      · rw [iterPartialSpace_def, Function.iterate_succ_apply']
        exact (liftFun2_partialSpace_step hf w hw_eq 0 q).trans (iteratedFDeriv_cast_fin hsucc w0)
  induction j with
  | zero =>
    obtain ⟨w, hw_norm, hw_eq⟩ := hsp
    have h0 : β₁ + β₂ = 0 + β₁ + β₂ := by omega
    refine ⟨fun i ↦ w (Fin.cast h0.symm i), fun i ↦ hw_norm _, fun q ↦ ?_⟩
    rw [spaceTimePartial_def, Function.iterate_zero_apply]
    exact (hw_eq q).trans (iteratedFDeriv_cast_fin h0 w)
  | succ j ih =>
    obtain ⟨w, hw_norm, hw_eq⟩ := ih
    have hsucc : (j + β₁ + β₂) + 1 = (j + 1) + β₁ + β₂ := by omega
    let w0 : Fin ((j + β₁ + β₂) + 1) → STVec := Fin.cons ((1 : ℝ), (0 : Fin 2 → ℝ)) w
    refine ⟨fun i ↦ w0 (Fin.cast hsucc.symm i), ?_, fun q ↦ ?_⟩
    · intro i
      simpa only [w0] using Fin.cases he_tau (fun i' ↦ hw_norm i') (Fin.cast hsucc.symm i)
    · rw [spaceTimePartial_def, Function.iterate_succ_apply']
      exact (liftFun2_partialTau_step hf w hw_eq q).trans (iteratedFDeriv_cast_fin hsucc w0)

private lemma exists_lift_sub_norm_eq_dist (p₁ p₂ : SpaceTimeTorus 2) :
    ∃ q₁ q₂ : STVec, spaceTimeLift q₁.1 q₁.2 = p₁ ∧ spaceTimeLift q₂.1 q₂.2 = p₂ ∧
      ‖q₂ - q₁‖ = dist p₁ p₂ := by
  obtain ⟨τ₁, hτ₁⟩ := QuotientAddGroup.mk_surjective p₁.1
  choose x₁ hx₁ using fun c : Fin 2 ↦ QuotientAddGroup.mk_surjective (p₁.2 c)
  obtain ⟨dτ₀, hdτ₀⟩ := QuotientAddGroup.mk_surjective (p₂.1 - p₁.1)
  choose dx₀ hdx₀ using fun c : Fin 2 ↦ QuotientAddGroup.mk_surjective (p₂.2 c - p₁.2 c)
  let dτ : ℝ := dτ₀ - round dτ₀
  let dx : Fin 2 → ℝ := fun c ↦ dx₀ c - round (dx₀ c)
  have hint_zero : ∀ z : ℤ, ((z : ℝ) : UnitAddCircle) = 0 := fun z ↦ by
    have hz : ((z • (1 : ℝ) : ℝ) : UnitAddCircle) = 0 := by simp
    simpa only [zsmul_eq_mul, mul_one] using hz
  have hdτ_coe : (dτ : UnitAddCircle) = p₂.1 - p₁.1 := by
    dsimp only [dτ]
    rw [QuotientAddGroup.mk_sub, hint_zero, sub_zero, hdτ₀]
  have hdx_coe : ∀ c : Fin 2, (dx c : UnitAddCircle) = p₂.2 c - p₁.2 c := fun c ↦ by
    dsimp only [dx]
    rw [QuotientAddGroup.mk_sub, hint_zero, sub_zero, hdx₀]
  have hdτ_norm : ‖dτ‖ = ‖p₂.1 - p₁.1‖ := by
    rw [Real.norm_eq_abs, ← hdτ₀, UnitAddCircle.norm_eq]
  have hdx_norm : ∀ c : Fin 2, ‖dx c‖ = ‖p₂.2 c - p₁.2 c‖ := fun c ↦ by
    rw [Real.norm_eq_abs, ← hdx₀ c, UnitAddCircle.norm_eq]
  refine ⟨(τ₁, x₁), (τ₁ + dτ, x₁ + dx), ?_, ?_, ?_⟩
  · rw [spaceTimeLift_apply]
    exact Prod.ext hτ₁ (funext hx₁)
  · rw [spaceTimeLift_apply]
    refine Prod.ext ?_ (funext fun c ↦ ?_)
    · change ((τ₁ + dτ : ℝ) : UnitAddCircle) = p₂.1
      rw [QuotientAddGroup.mk_add, hτ₁, hdτ_coe, add_sub_cancel]
    · change ((x₁ c + dx c : ℝ) : UnitAddCircle) = p₂.2 c
      rw [QuotientAddGroup.mk_add, hx₁ c, hdx_coe c, add_sub_cancel]
  · have hsub : (τ₁ + dτ, x₁ + dx) - (τ₁, x₁) = (dτ, dx) := by
      refine Prod.ext (add_sub_cancel_left τ₁ dτ) ?_
      ext c
      exact add_sub_cancel_left (x₁ c) (dx c)
    rw [hsub, dist_comm, dist_eq_norm, Prod.norm_def, Prod.norm_def, hdτ_norm]
    congr 1
    have hnn : (Finset.univ.sup fun c : Fin 2 ↦ ‖dx c‖₊) =
        Finset.univ.sup fun c : Fin 2 ↦ ‖p₂.2 c - p₁.2 c‖₊ := by
      refine Finset.sup_congr rfl fun c _ ↦ NNReal.coe_injective ?_
      exact hdx_norm c
    rw [Pi.norm_def, Pi.norm_def, hnn]
    simp only [Prod.snd_sub, Pi.sub_apply]

/-- **Control of `spaceTimeHolderNorm p₁ p₂ α f` by Euclidean iterated Fréchet derivatives**:
for `α ≤ 1` and any `f` that is $C^\infty$ on `SpaceTimeTorus 2` with
`‖iteratedFDeriv ℝ k (liftFun2 f) q‖ ≤ B k` for all `k ≤ p₁ + p₂ + 1`,
`spaceTimeHolderNorm p₁ p₂ α f` is bounded by `C * ∑ k ∈ Finset.range (p₁ + p₂ + 2), B k`. -/
theorem spaceTimeHolderNorm_le_of_iteratedFDeriv (p₁ p₂ : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : SpaceTimeTorus 2 → ℝ}, IsSmoothSpaceTime 2 f →
      ∀ {B : ℕ → ℝ}, (∀ k ≤ p₁ + p₂ + 1, 0 ≤ B k) →
        (∀ k ≤ p₁ + p₂ + 1, ∀ q : STVec, ‖iteratedFDeriv ℝ k (liftFun2 f) q‖ ≤ B k) →
        spaceTimeHolderNorm p₁ p₂ α f ≤ C * ∑ k ∈ Finset.range (p₁ + p₂ + 2), B k := by
  let Nterms : ℕ := (p₁ + 1) * (p₂ + 1) * (p₂ + 1)
  refine ⟨4 * (Nterms : ℝ), by positivity, fun {f} hf {B} hB_nn hB_bd ↦ ?_⟩
  let S : ℝ := ∑ k ∈ Finset.range (p₁ + p₂ + 2), B k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k hk ↦
    hB_nn k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hcomp_bd : ∀ (j β₁ β₂ : ℕ), j ≤ p₁ → β₁ ≤ p₂ → β₂ ≤ p₂ + 1 - β₁ - 1 →
      spaceTimeHolderComponentNorm α (spaceTimePartial j β₁ β₂ f) ≤ 4 * S := by
    intro j β₁ β₂ hj hβ₁ hβ₂_lt
    have hsum_deg : j + β₁ + β₂ ≤ p₁ + p₂ := by omega
    obtain ⟨w, hw_norm, hw_eq⟩ := liftFun2_spaceTimePartial_eq_iteratedFDeriv hf j β₁ β₂
    have hk_le : j + β₁ + β₂ ≤ p₁ + p₂ := hsum_deg
    have hk1_le : j + β₁ + β₂ + 1 ≤ p₁ + p₂ + 1 := by omega
    let h := spaceTimePartial j β₁ β₂ f
    have hh_sm : IsSmoothSpaceTime 2 h := by
      rw [isSmoothSpaceTime_iff]
      have heq : (fun p : STVec ↦ h (spaceTimeLift p.1 p.2)) =
          evalCMM w ∘ iteratedFDeriv ℝ (j + β₁ + β₂) (liftFun2 f) := funext fun q ↦ by
        rw [← liftFun2_apply h q, hw_eq q]
        rfl
      rw [heq]
      exact (evalCMM w).contDiff.comp ((contDiff_liftFun2 hf).iteratedFDeriv_right
        (by simp : ((j + β₁ + β₂ : ℕ) : ℕ∞ω) + (∞ : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    have hh0 : ∀ p : SpaceTimeTorus 2, |h p| ≤ B (j + β₁ + β₂) := fun p ↦ by
      obtain ⟨τ₀, hτ₀⟩ := QuotientAddGroup.mk_surjective p.1
      choose x₀ hx₀ using fun c : Fin 2 ↦ QuotientAddGroup.mk_surjective (p.2 c)
      have hp_eq : spaceTimeLift τ₀ x₀ = p := by
        rw [spaceTimeLift_apply]
        exact Prod.ext hτ₀ (funext hx₀)
      rw [← hp_eq, ← liftFun2_apply h (τ₀, x₀), hw_eq (τ₀, x₀), ← Real.norm_eq_abs]
      refine (ContinuousMultilinearMap.le_opNorm _ w).trans ?_
      have hprod : ∏ i : Fin (j + β₁ + β₂), ‖w i‖ ≤ 1 := by
        simpa only [Finset.prod_const_one] using
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hw_norm i
      calc ‖iteratedFDeriv ℝ (j + β₁ + β₂) (liftFun2 f) (τ₀, x₀)‖ *
            ∏ i : Fin (j + β₁ + β₂), ‖w i‖
          ≤ ‖iteratedFDeriv ℝ (j + β₁ + β₂) (liftFun2 f) (τ₀, x₀)‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (j + β₁ + β₂) (liftFun2 f) (τ₀, x₀)‖ := mul_one _
        _ ≤ B (j + β₁ + β₂) := hB_bd _ (hk_le.trans (Nat.le_succ _)) (τ₀, x₀)
    have hgrad_bd : ∀ q : STVec, ‖fderiv ℝ (liftFun2 h) q‖ ≤ B (j + β₁ + β₂ + 1) := fun q ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (hB_nn _ hk1_le) fun u ↦ ?_
      rw [Real.norm_eq_abs, liftFun2_step_deriv hf w hw_eq u q, ← Real.norm_eq_abs]
      let cw : Fin (j + β₁ + β₂ + 1) → STVec := Fin.cons u w
      refine ((iteratedFDeriv ℝ (j + β₁ + β₂ + 1) (liftFun2 f) q).le_opNorm cw).trans ?_
      have hprod : ∏ i : Fin (j + β₁ + β₂ + 1), ‖cw i‖ ≤ ‖u‖ := by
        rw [Fin.prod_univ_succ]
        have h0 : cw 0 = u := rfl
        have htail : ∏ i : Fin (j + β₁ + β₂), ‖cw i.succ‖ ≤ 1 := by
          have heq : (fun i : Fin (j + β₁ + β₂) ↦ ‖cw i.succ‖) = fun i ↦ ‖w i‖ := rfl
          rw [heq]
          simpa only [Finset.prod_const_one] using
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hw_norm i
        rw [h0]
        exact mul_le_of_le_one_right (norm_nonneg u) htail
      calc ‖iteratedFDeriv ℝ (j + β₁ + β₂ + 1) (liftFun2 f) q‖ *
            ∏ i : Fin (j + β₁ + β₂ + 1), ‖cw i‖
          ≤ ‖iteratedFDeriv ℝ (j + β₁ + β₂ + 1) (liftFun2 f) q‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ ≤ B (j + β₁ + β₂ + 1) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hB_bd _ hk1_le q) (norm_nonneg u)
    have hlhs_cd : ContDiff ℝ ∞ (liftFun2 h) := contDiff_liftFun2 hh_sm
    have hLip : LipschitzWith (B (j + β₁ + β₂ + 1)).toNNReal h := by
      refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
      obtain ⟨q₁, q₂, hq₁, hq₂, hnorm⟩ := exists_lift_sub_norm_eq_dist p₁ p₂
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun q _ ↦ hlhs_cd.differentiable (by decide) q)
        (fun q _ ↦ hgrad_bd q) (mem_univ q₂) (mem_univ q₁)
      have heq1 : liftFun2 h q₁ = h p₁ := by rw [liftFun2_apply, hq₁]
      have heq2 : liftFun2 h q₂ = h p₂ := by rw [liftFun2_apply, hq₂]
      rw [Real.norm_eq_abs, norm_sub_rev q₁ q₂] at hmvt
      rw [Real.dist_eq, ← heq1, ← heq2, Real.coe_toNNReal _ (hB_nn _ hk1_le), ← hnorm]
      exact hmvt
    let M0 : ℝ≥0 := (B (j + β₁ + β₂)).toNNReal
    let L1 : ℝ≥0 := (B (j + β₁ + β₂ + 1)).toNNReal
    have hM0_val : (M0 : ℝ) = B (j + β₁ + β₂) :=
      Real.coe_toNNReal _ (hB_nn _ (hk_le.trans (Nat.le_succ _)))
    have hL1_val : (L1 : ℝ) = B (j + β₁ + β₂ + 1) := Real.coe_toNNReal _ (hB_nn _ hk1_le)
    have hh0' : ∀ p : SpaceTimeTorus 2, ‖h p‖ ≤ M0 := fun p ↦ by
      rw [hM0_val, Real.norm_eq_abs]; exact hh0 p
    have hH := TauCeti.PDE.holderWith_of_norm_le_of_lipschitzWith hα hh0' hLip
    let HS := TauCeti.PDE.holderSpaceOfBounds hh_sm.continuous hh0' hH
    have hHS_norm := TauCeti.PDE.norm_holderSpaceOfBounds_le hh_sm.continuous hh0' hH
    have hHS_eq :
        TauCeti.holderNorm α (BoundedContinuousFunction.mkOfCompact ⟨h, hh_sm.continuous⟩) =
          ‖HS‖ := by
      rw [TauCeti.HolderSpace.norm_eq_holderNorm]
      congr 1
      ext p
      rw [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      exact (TauCeti.PDE.holderSpaceOfBounds_apply hh_sm.continuous hh0' hH p).symm
    rw [spaceTimeHolderComponentNorm_eq_tauCeti_holderNorm α hh_sm.continuous, hHS_eq]
    have hBk_le : B (j + β₁ + β₂) ≤ S := Finset.single_le_sum (fun r hr ↦
      hB_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      (Finset.mem_range.mpr (by omega))
    have hBk1_le : B (j + β₁ + β₂ + 1) ≤ S := Finset.single_le_sum (fun r hr ↦
      hB_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      (Finset.mem_range.mpr (by omega))
    have hmax_le : ((max (2 * M0) L1 : ℝ≥0) : ℝ) ≤ 2 * S := by
      rw [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_ofNat, hM0_val, hL1_val]
      exact max_le (by linarith) (by linarith)
    calc ‖HS‖ ≤ (M0 : ℝ) + ((max (2 * M0) L1 : ℝ≥0) : ℝ) := hHS_norm
      _ ≤ S + 2 * S := add_le_add (by linarith [hM0_val]) hmax_le
      _ ≤ 4 * S := by linarith
  have hsum_j : spaceTimeHolderNorm p₁ p₂ α f ≤ (Nterms : ℝ) * (4 * S) := by
    dsimp only [spaceTimeHolderNorm]
    have hj_term : ∀ j ∈ Finset.range (p₁ + 1),
        (∑ β₁ ∈ Finset.range (p₂ + 1), ∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
          spaceTimeHolderComponentNorm α (spaceTimePartial j β₁ β₂ f)) ≤
          ((p₂ + 1) * (p₂ + 1) : ℕ) * (4 * S) := fun j hj ↦ by
      have hj_le : j ≤ p₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hβ1_term : ∀ β₁ ∈ Finset.range (p₂ + 1),
          (∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
            spaceTimeHolderComponentNorm α (spaceTimePartial j β₁ β₂ f)) ≤
            ((p₂ + 1 : ℕ) : ℝ) * (4 * S) := fun β₁ hβ₁ ↦ by
        have hβ1_le : β₁ ≤ p₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ₁)
        have hs1 : (∑ β₂ ∈ Finset.range (p₂ + 1 - β₁),
            spaceTimeHolderComponentNorm α (spaceTimePartial j β₁ β₂ f)) ≤
            ∑ _β₂ ∈ Finset.range (p₂ + 1 - β₁), (4 * S) :=
          Finset.sum_le_sum fun β₂ hβ₂ ↦
            hcomp_bd j β₁ β₂ hj_le hβ1_le
              (by have := Finset.mem_range.mp hβ₂; omega)
        refine hs1.trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (p₂ + 1) β₁)
          (by positivity)
      refine (Finset.sum_le_sum hβ1_term).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring_nf; rfl
    refine (Finset.sum_le_sum hj_term).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [Nterms]
    push_cast; ring_nf; rfl
  calc spaceTimeHolderNorm p₁ p₂ α f ≤ (Nterms : ℝ) * (4 * S) := hsum_j
    _ = 4 * (Nterms : ℝ) * S := by ring

/-- **Uniform-in-`N` anisotropic Hölder stability of `discreteCell2D`**: for any
`(p₁ p₂ : ℕ)` and `α ≤ 1`, `spaceTimeHolderNorm p₁ p₂ α (discreteCell2D v σ N g)` is uniformly
bounded in `N ≥ 1` by `C * ∑ k ≤ p₁ + p₂ + 1, G k`. -/
theorem spaceTimeHolderNorm_discreteCell2D_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (p₁ p₂ : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {g : SpaceTimeTorus 2 → ℝ},
      IsSmoothSpaceTime 2 g → IsMeanZeroSpace 2 g →
      ∀ {G : ℕ → ℝ}, (∀ k ≤ p₁ + p₂ + 1, 0 ≤ G k) →
        (∀ k ≤ p₁ + p₂ + 1, ∀ q : STVec, ‖iteratedFDeriv ℝ k (liftFun2 g) q‖ ≤ G k) →
        spaceTimeHolderNorm p₁ p₂ α (discreteCell2D v σ N g) ≤
          C * ∑ k ∈ Finset.range (p₁ + p₂ + 2), G k := by
  obtain ⟨CH, hCH_nn, hCH_bd⟩ := spaceTimeHolderNorm_le_of_iteratedFDeriv p₁ p₂ hα
  choose CD hCD_nn hCD_bd using fun k : ℕ ↦ norm_iteratedFDeriv_discreteCell2D_lift_le v hσ k
  let C : ℝ := CH * ∑ k ∈ Finset.range (p₁ + p₂ + 2), CD k
  refine ⟨C, mul_nonneg hCH_nn (Finset.sum_nonneg fun k _ ↦ hCD_nn k),
    fun {N} hN {g} hg hgmean {G} hG_nn hG_bd ↦ ?_⟩
  let S : ℝ := ∑ k ∈ Finset.range (p₁ + p₂ + 2), G k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k hk ↦
    hG_nn k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  let B : ℕ → ℝ := fun k ↦ CD k * S
  have hB_nn : ∀ k ≤ p₁ + p₂ + 1, 0 ≤ B k := fun k _ ↦ mul_nonneg (hCD_nn k) hS_nn
  have hB_bd : ∀ k ≤ p₁ + p₂ + 1, ∀ q : STVec,
      ‖iteratedFDeriv ℝ k (liftFun2 (discreteCell2D v σ N g)) q‖ ≤ B k := fun k hk q ↦ by
    have hsum_le : ∑ j ∈ Finset.range (k + 1), G j ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega))
        fun r hr _ ↦ hG_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    refine (hCD_bd k hN hg hgmean (fun j hj ↦ hG_nn j (hj.trans hk))
      (fun j hj z ↦ hG_bd j (hj.trans hk) z) q).trans ?_
    exact mul_le_mul_of_nonneg_left hsum_le (hCD_nn k)
  have hsm := isSmoothSpaceTime_discreteCell2D v hσ hN hg hgmean
  have hnorm := hCH_bd hsm hB_nn hB_bd
  refine hnorm.trans_eq ?_
  dsimp only [B, C, S]
  rw [← Finset.sum_mul]
  ring

end SpaceTimeHolderNorm

end Papers.arxiv_2106_00953
