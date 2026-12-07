module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bruna, M. Burger, A. Esposito, S. M.
   Schulz, "Phase Separation in Systems of Interacting Active Brownian Particles",
   arXiv:2110.07054 (v4), https://arxiv.org/abs/2110.07054. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07054.Models

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional `L²(Υ)` Energy Decay and Gateaux Linearization Around Homogeneous States

This module formalizes the `L²(Υ)` inner product and antisymmetric stability criterion, periodic
torus and phase-space smoothness calculus, and exact Gateaux linearization around the homogeneous
stationary state `f_*(x, θ) = φ / (2π)` for the two-dimensional local macroscopic PDE models
(Models 2, 3, and 4) in *Phase Separation in Systems of Interacting Active Brownian Particles*
(`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.phaseInner`, `Papers.arxiv_2110_07054.phaseL2Sq`,
  `Papers.arxiv_2110_07054.hasDerivAt_half_phaseL2Sq_eq_symmetric`,
  `Papers.arxiv_2110_07054.phaseL2Sq_le_exp_of_symmetric_coercive`: `L²(Υ)` inner product,
  cancellation of skew-symmetric parts, and exponential `L²(Υ)` decay from symmetric coercivity.
* `Papers.arxiv_2110_07054.isSmoothSpatial_spaceDensity`,
  `Papers.arxiv_2110_07054.isSmoothSpatial_polarisation_coord`,
  `Papers.arxiv_2110_07054.isSmoothSpatial_torusPartDeriv`,
  `Papers.arxiv_2110_07054.isSmoothPhase_phaseGradX_coord`,
  `Papers.arxiv_2110_07054.isSmoothPhase_phaseDerivTheta`: smoothness and continuity calculus for
  angular moments and periodic differential operators on `SpatialTorus` and `PhaseTorus`.
* `Papers.arxiv_2110_07054.hasDerivAt_model2RHS_homogeneousState`,
  `Papers.arxiv_2110_07054.hasDerivAt_model3RHS_homogeneousState`,
  `Papers.arxiv_2110_07054.hasDerivAt_model4RHS_homogeneousState`: exact Gateaux linearization of
  Models 2, 3, and 4 around `homogeneousState φ`.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{rem:antisymmetric}`,
  `\label{def_L}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### `L²(Υ)` inner product, squared norm, and antisymmetric stability criterion -/

/-- `L²(Υ)` inner product `⟨f, g⟩ = ∫_Υ f(ξ) g(ξ) dξ` on `PhaseTorus`. -/
def phaseInner (f g : PhaseTorus → ℝ) : ℝ := ∫ ξ : PhaseTorus, f ξ * g ξ

theorem phaseInner_def : phaseInner = fun f g ↦ ∫ ξ : PhaseTorus, f ξ * g ξ := by rfl

@[simp, grind =]
theorem phaseInner_apply (f g : PhaseTorus → ℝ) :
    phaseInner f g = ∫ ξ : PhaseTorus, f ξ * g ξ := by rfl

/-- Squared `L²(Υ)` norm `‖f‖²_{L²(Υ)} = ∫_Υ f(ξ)² dξ` on `PhaseTorus`. -/
def phaseL2Sq (f : PhaseTorus → ℝ) : ℝ := ∫ ξ : PhaseTorus, f ξ ^ 2

theorem phaseL2Sq_def : phaseL2Sq = fun f ↦ ∫ ξ : PhaseTorus, f ξ ^ 2 := by rfl

@[simp, grind =]
theorem phaseL2Sq_apply (f : PhaseTorus → ℝ) :
    phaseL2Sq f = ∫ ξ : PhaseTorus, f ξ ^ 2 := by rfl

/-- Symmetry of the `L²(Υ)` inner product. -/
theorem phaseInner_comm (f g : PhaseTorus → ℝ) : phaseInner f g = phaseInner g f := by
  rw [phaseInner_apply, phaseInner_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ mul_comm (f ξ) (g ξ))

/-- Diagonal identity `⟨f, f⟩ = ‖f‖²_{L²(Υ)}`. -/
theorem phaseInner_self_eq_phaseL2Sq (f : PhaseTorus → ℝ) : phaseInner f f = phaseL2Sq f := by
  rw [phaseInner_apply, phaseL2Sq_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (sq (f ξ)).symm)

/-- Nonnegativity of the squared `L²(Υ)` norm. -/
theorem phaseL2Sq_nonneg (f : PhaseTorus → ℝ) : 0 ≤ phaseL2Sq f := by
  rw [phaseL2Sq_apply]; exact integral_nonneg fun ξ ↦ sq_nonneg (f ξ)

/-- Any operator skew-symmetric on `f` in `phaseInner` has vanishing quadratic form at `f`. -/
theorem phaseInner_eq_zero_of_skewSymmetric {LAS : (PhaseTorus → ℝ) → PhaseTorus → ℝ}
    {f : PhaseTorus → ℝ} (hskew : phaseInner (LAS f) f = -phaseInner f (LAS f)) :
    phaseInner (LAS f) f = 0 := by
  rw [phaseInner_comm f (LAS f)] at hskew; linarith

/-- Adding a skew-symmetric part leaves the `L²(Υ)` quadratic form unchanged. -/
theorem phaseInner_add_antisymmetric {L LS LAS : (PhaseTorus → ℝ) → PhaseTorus → ℝ}
    {f : PhaseTorus → ℝ} (hdecomp : ∀ ξ, L f ξ = LS f ξ + LAS f ξ)
    (hLS : Integrable (fun ξ ↦ LS f ξ * f ξ))
    (hLAS : Integrable (fun ξ ↦ LAS f ξ * f ξ))
    (hskew : phaseInner (LAS f) f = -phaseInner f (LAS f)) :
    phaseInner (L f) f = phaseInner (LS f) f := by
  rw [phaseInner_apply]
  have heq : (fun ξ ↦ L f ξ * f ξ) = fun ξ ↦ LS f ξ * f ξ + LAS f ξ * f ξ :=
    funext fun ξ ↦ by rw [hdecomp ξ, add_mul]
  rw [heq, integral_add hLS hLAS, ← phaseInner_apply, ← phaseInner_apply,
    phaseInner_eq_zero_of_skewSymmetric hskew, add_zero]

private lemma hasDerivAt_integral_phaseTorus {G G' : ℝ → PhaseTorus → ℝ}
    (hG : Continuous (Function.uncurry G)) (hG' : Continuous (Function.uncurry G'))
    (hd : ∀ s ξ, HasDerivAt (fun r ↦ G r ξ) (G' s ξ) s) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ ξ : PhaseTorus, G s ξ) (∫ ξ : PhaseTorus, G' t ξ) t := by
  have hs : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ (univ : Set PhaseTorus)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG'.continuousOn
  have hslice : ∀ s, Continuous (G s) := fun s ↦ hG.comp (continuous_const.prodMk continuous_id)
  have hslice' : Continuous (G' t) := hG'.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.of_forall fun s ↦ (hslice s).aestronglyMeasurable)
    ((hslice t).integrable_of_hasCompactSupport (.of_compactSpace _))
    hslice'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ s hs_mem ↦ hM (s, ξ) ⟨hs_mem, trivial⟩)
    (integrable_const M)
    (Filter.Eventually.of_forall fun ξ s _ ↦ hd s ξ)).2

/-- Along any jointly continuous classical solution of `∂_t f = L f` decomposed into symmetric and
skew-symmetric parts `L = LS + LAS`, the time derivative of `(1 / 2) ‖f(t)‖²_{L²(Υ)}` equals
`⟨LS (f t), f t⟩`. -/
theorem hasDerivAt_half_phaseL2Sq_eq_symmetric {L LS LAS : (PhaseTorus → ℝ) → PhaseTorus → ℝ}
    {f : ℝ → PhaseTorus → ℝ} (hf_sol : IsClassicalSolution L f)
    (hf_cont : Continuous (Function.uncurry f))
    (hL_cont : Continuous (fun p : ℝ × PhaseTorus ↦ L (f p.1) p.2))
    (hdecomp : ∀ t ξ, L (f t) ξ = LS (f t) ξ + LAS (f t) ξ)
    (hLS_cont : ∀ t, Continuous (LS (f t)))
    (hLAS_skew : ∀ t, phaseInner (LAS (f t)) (f t) = -phaseInner (f t) (LAS (f t))) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * phaseL2Sq (f s)) (phaseInner (LS (f t)) (f t)) t := by
  rw [isClassicalSolution_iff] at hf_sol
  have hd_pt : ∀ s ξ,
      HasDerivAt (fun r ↦ (1 / 2 : ℝ) * f r ξ ^ 2) (L (f s) ξ * f s ξ) s := fun s ξ ↦ by
    have h1 := ((hf_sol s ξ).pow 2).const_mul (1 / 2 : ℝ)
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp [Pi.pow_apply])).congr_deriv (by push_cast; ring)
  have hG : Continuous (Function.uncurry fun s ξ ↦ (1 / 2 : ℝ) * f s ξ ^ 2) :=
    continuous_const.mul (hf_cont.pow 2)
  have hG' : Continuous (Function.uncurry fun s ξ ↦ L (f s) ξ * f s ξ) :=
    hL_cont.mul hf_cont
  have hint := hasDerivAt_integral_phaseTorus hG hG' hd_pt t
  have hft_cont : Continuous (f t) := hf_cont.comp (continuous_const.prodMk continuous_id)
  have hLt_cont : Continuous (L (f t)) := hL_cont.comp (continuous_const.prodMk continuous_id)
  have hLASt_cont : Continuous (LAS (f t)) := by
    have heq : LAS (f t) = fun ξ ↦ L (f t) ξ - LS (f t) ξ :=
      funext fun ξ ↦ by linarith [hdecomp t ξ]
    rw [heq]
    exact hLt_cont.sub (hLS_cont t)
  have hsym := phaseInner_add_antisymmetric (hdecomp t)
    (((hLS_cont t).mul hft_cont).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hLASt_cont.mul hft_cont).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hLAS_skew t)
  rw [← phaseInner_apply, hsym] at hint
  exact hint.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only
    rw [phaseL2Sq_apply, ← integral_const_mul])

/-- Exponential `L²(Υ)` decay from symmetric coercivity: if `∂_t f = L f` with `L = LS + LAS`,
`LAS` is skew-symmetric, and `⟨LS (f s), f s⟩ ≤ -κ ‖f(s)‖²_{L²(Υ)}` for `s ≥ 0`, then
`‖f(t)‖²_{L²(Υ)} ≤ exp (-2 κ t) ‖f(0)‖²_{L²(Υ)}` for all `t ≥ 0`. -/
theorem phaseL2Sq_le_exp_of_symmetric_coercive {L LS LAS : (PhaseTorus → ℝ) → PhaseTorus → ℝ}
    {f : ℝ → PhaseTorus → ℝ} {κ : ℝ} (hf_sol : IsClassicalSolution L f)
    (hf_cont : Continuous (Function.uncurry f))
    (hL_cont : Continuous (fun p : ℝ × PhaseTorus ↦ L (f p.1) p.2))
    (hdecomp : ∀ t ξ, L (f t) ξ = LS (f t) ξ + LAS (f t) ξ)
    (hLS_cont : ∀ t, Continuous (LS (f t)))
    (hLAS_skew : ∀ t, phaseInner (LAS (f t)) (f t) = -phaseInner (f t) (LAS (f t)))
    (hcoerc : ∀ s, 0 ≤ s → phaseInner (LS (f s)) (f s) ≤ -κ * phaseL2Sq (f s))
    {t : ℝ} (ht : 0 ≤ t) :
    phaseL2Sq (f t) ≤ Real.exp (-2 * κ * t) * phaseL2Sq (f 0) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * κ * s) * phaseL2Sq (f s)
  have hd_E : ∀ s, HasDerivAt (fun r ↦ phaseL2Sq (f r)) (2 * phaseInner (LS (f s)) (f s)) s :=
    fun s ↦ by
      have hhalf := hasDerivAt_half_phaseL2Sq_eq_symmetric hf_sol hf_cont hL_cont hdecomp
        hLS_cont hLAS_skew s
      exact ((hhalf.const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by dsimp only; ring)).congr_deriv (by ring)
  have hd_g : ∀ s, HasDerivAt g
      (Real.exp (2 * κ * s) * (2 * κ * phaseL2Sq (f s) + 2 * phaseInner (LS (f s)) (f s))) s :=
    fun s ↦ by
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * κ * r))
          (Real.exp (2 * κ * s) * (2 * κ)) s :=
        (Real.hasDerivAt_exp (2 * κ * s)).comp s
          (((hasDerivAt_id s).const_mul (2 * κ)).congr_deriv (by simp))
      exact ((hexp.mul (hd_E s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ rfl)).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hd_g s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd_g s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hd_g s).deriv]
    have h1 := hcoerc s hs.le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle : g t ≤ g 0 := hg_anti (mem_Ici.mpr le_rfl) ht ht
  have hexp_inv : Real.exp (-2 * κ * t) * g t = phaseL2Sq (f t) := by
    change Real.exp (-2 * κ * t) * (Real.exp (2 * κ * t) * phaseL2Sq (f t)) = _
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  have hg0 : g 0 = phaseL2Sq (f 0) := by
    change Real.exp (2 * κ * 0) * phaseL2Sq (f 0) = _
    simp
  calc phaseL2Sq (f t) = Real.exp (-2 * κ * t) * g t := hexp_inv.symm
    _ ≤ Real.exp (-2 * κ * t) * g 0 :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-2 * κ * t) * phaseL2Sq (f 0) := by rw [hg0]

/-! ### Periodic torus calculus, moment smoothness, and Gateaux linearization around `f_*` -/

/-- `C^n` smoothness on `ℝ` of each coordinate of `orientationVec` composed with the circle
quotient map. -/
theorem contDiff_orientationVec_coe_coord (i : Fin 2) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ (orientationVec (s : AngleCircle)).ofLp i) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp_rw [orientationVec_coe_zero]; exact Real.contDiff_cos
  · simp_rw [orientationVec_coe_one]; exact Real.contDiff_sin

/-- Constant scalar fields on `SpatialTorus` have `C^n` periodic lifts. -/
theorem contDiff_torusLift_const {n : WithTop ℕ∞} (c : ℝ) :
    ContDiff ℝ n (torusLift fun _ : SpatialTorus ↦ c) := by
  rw [show (torusLift fun _ : SpatialTorus ↦ c) = fun _ ↦ c from funext fun _ ↦ by simp]
  exact contDiff_const

/-- Addition preserves `C^n` regularity of `torusLift` on `SpatialTorus`. -/
theorem contDiff_torusLift_add {n : WithTop ℕ∞} {f g : SpatialTorus → ℝ}
    (hf : ContDiff ℝ n (torusLift f)) (hg : ContDiff ℝ n (torusLift g)) :
    ContDiff ℝ n (torusLift fun z ↦ f z + g z) := by
  rw [show (torusLift fun z ↦ f z + g z) = fun y ↦ torusLift f y + torusLift g y from
    funext fun _ ↦ by simp]
  exact hf.add hg

/-- Subtraction preserves `C^n` regularity of `torusLift` on `SpatialTorus`. -/
theorem contDiff_torusLift_sub {n : WithTop ℕ∞} {f g : SpatialTorus → ℝ}
    (hf : ContDiff ℝ n (torusLift f)) (hg : ContDiff ℝ n (torusLift g)) :
    ContDiff ℝ n (torusLift fun z ↦ f z - g z) := by
  rw [show (torusLift fun z ↦ f z - g z) = fun y ↦ torusLift f y - torusLift g y from
    funext fun _ ↦ by simp]
  exact hf.sub hg

/-- Negation preserves `C^n` regularity of `torusLift` on `SpatialTorus`. -/
theorem contDiff_torusLift_neg {n : WithTop ℕ∞} {f : SpatialTorus → ℝ}
    (hf : ContDiff ℝ n (torusLift f)) : ContDiff ℝ n (torusLift fun z ↦ -f z) := by
  rw [show (torusLift fun z ↦ -f z) = fun y ↦ -torusLift f y from funext fun _ ↦ by simp]
  exact hf.neg

/-- Pointwise multiplication preserves `C^n` regularity of `torusLift` on `SpatialTorus`. -/
theorem contDiff_torusLift_mul {n : WithTop ℕ∞} {f g : SpatialTorus → ℝ}
    (hf : ContDiff ℝ n (torusLift f)) (hg : ContDiff ℝ n (torusLift g)) :
    ContDiff ℝ n (torusLift fun z ↦ f z * g z) := by
  rw [show (torusLift fun z ↦ f z * g z) = fun y ↦ torusLift f y * torusLift g y from
    funext fun _ ↦ by simp]
  exact hf.mul hg

/-- Left constant scalar multiplication preserves `C^n` regularity of `torusLift`. -/
theorem contDiff_torusLift_const_mul {n : WithTop ℕ∞} (c : ℝ) {f : SpatialTorus → ℝ}
    (hf : ContDiff ℝ n (torusLift f)) : ContDiff ℝ n (torusLift fun z ↦ c * f z) :=
  contDiff_torusLift_mul (contDiff_torusLift_const c) hf

/-- Right constant scalar multiplication preserves `C^n` regularity of `torusLift`. -/
theorem contDiff_torusLift_mul_const {n : WithTop ℕ∞} {f : SpatialTorus → ℝ}
    (hf : ContDiff ℝ n (torusLift f)) (c : ℝ) : ContDiff ℝ n (torusLift fun z ↦ f z * c) :=
  contDiff_torusLift_mul hf (contDiff_torusLift_const c)

/-- Spatial divergence of a phase-space vector field equals `spatialDiv` on the fixed-angle
spatial slice. -/
theorem phaseDivX_eq_spatialDiv (F : PhaseTorus → Vec2) (ξ : PhaseTorus) :
    phaseDivX F ξ = spatialDiv (fun z ↦ F (z, ξ.2)) ξ.1 := by
  rw [phaseDivX_apply, spatialDiv_apply]

/-- Spatial Laplacian of a phase-space function equals `spatialDiv` of `phaseGradX` on the
fixed-angle spatial slice. -/
theorem phaseLaplacianX_eq_spatialDiv (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    phaseLaplacianX f ξ = spatialDiv (fun z ↦ phaseGradX f (z, ξ.2)) ξ.1 := by
  rw [phaseLaplacianX_apply, spatialDiv_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [phaseGradX_apply_coord]

/-- Spatial `C^n` regularity of `spaceDensity f` when `f` is `C^n` on `PhaseTorus`. -/
theorem isSmoothSpatial_spaceDensity {n : ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) : IsSmoothSpatial n (spaceDensity f) := by
  rw [isSmoothPhase_iff] at hf; rw [isSmoothSpatial_iff]
  have heq : torusLift (spaceDensity f) =
      fun y : Fin 2 → ℝ ↦ ∫ s in Ioc (0 : ℝ) (2 * Real.pi), phaseLift f (y, s) := by
    ext y; rw [torusLift_apply, spaceDensity_apply,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
        (fun θ ↦ f ((fun i ↦ (y i : UnitAddCircle)), θ)), zero_add,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [phaseLift_apply]
  rw [heq]
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne hf

/-- Spatial `C^n` regularity of each coordinate of `polarisation f` when `f` is `C^n` on
`PhaseTorus`. -/
theorem isSmoothSpatial_polarisation_coord {n : ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (j : Fin 2) :
    IsSmoothSpatial n (fun x ↦ (polarisation f x).ofLp j) := by
  rw [isSmoothPhase_iff] at hf; rw [isSmoothSpatial_iff]
  have heq : torusLift (fun x ↦ (polarisation f x).ofLp j) =
      fun y : Fin 2 → ℝ ↦ ∫ s in Ioc (0 : ℝ) (2 * Real.pi),
        phaseLift f (y, s) * (orientationVec (s : AngleCircle)).ofLp j := by
    ext y; rw [torusLift_apply, polarisation_apply_coord,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
        (fun θ ↦ f ((fun i ↦ (y i : UnitAddCircle)), θ) * (orientationVec θ).ofLp j), zero_add,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [phaseLift_apply]
  rw [heq]
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
    (hf.mul ((contDiff_orientationVec_coe_coord j).comp contDiff_snd))

/-- Spatial `C^m` regularity of `torusPartDeriv a i` when `a` is `C^n` with `m + 1 ≤ n`. -/
theorem isSmoothSpatial_torusPartDeriv (m : WithTop ℕ∞) {n : WithTop ℕ∞} {a : SpatialTorus → ℝ}
    (ha : IsSmoothSpatial n a) (hmn : m + 1 ≤ n) (i : Fin 2) :
    IsSmoothSpatial m (torusPartDeriv a i) := by
  rw [isSmoothSpatial_iff] at ha ⊢
  have ha1 : ContDiff ℝ 1 (torusLift a) := ha.of_le (le_trans le_add_self hmn)
  have heq : torusLift (torusPartDeriv a i) = fun y : Fin 2 → ℝ ↦
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) (fderiv ℝ (torusLift a) y) := by
    ext y; rw [torusLift_apply, torusPartDeriv_coe_eq_fderiv (ha1.differentiable one_ne_zero y)]
    rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp (ha.fderiv_right hmn)

/-- Partial derivative of a constant function on `SpatialTorus` vanishes. -/
theorem torusPartDeriv_const (c : ℝ) (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun _ : SpatialTorus ↦ c) i x = 0 := by
  rw [torusPartDeriv_apply]; exact deriv_const 0 c

/-- Linearity of `torusPartDeriv` under scalar multiplication. -/
theorem torusPartDeriv_const_mul (c : ℝ) (g : SpatialTorus → ℝ) (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun z ↦ c * g z) i x = c * torusPartDeriv g i x := by
  rw [torusPartDeriv_apply, torusPartDeriv_apply, deriv_const_mul_field]

/-- Additivity of `torusPartDeriv` on `C¹` functions on `SpatialTorus`. -/
theorem torusPartDeriv_add {f g : SpatialTorus → ℝ}
    (hf : ContDiff ℝ 1 (torusLift f)) (hg : ContDiff ℝ 1 (torusLift g))
    (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun z ↦ f z + g z) i x = torusPartDeriv f i x + torusPartDeriv g i x := by
  rw [torusPartDeriv_apply]
  exact ((hasDerivAt_torus_single hf i x 0).add (hasDerivAt_torus_single hg i x 0)).deriv.trans
    (by simp)

/-- Linearity of `addCircleDeriv` under scalar multiplication. -/
theorem addCircleDeriv_const_mul {T : ℝ} (c : ℝ) (g : AddCircle T → ℝ) (θ : AddCircle T) :
    addCircleDeriv (fun φ ↦ c * g φ) θ = c * addCircleDeriv g θ := by
  rw [addCircleDeriv_apply, addCircleDeriv_apply, deriv_const_mul_field]

/-- Additivity of `addCircleDeriv` on `C¹` functions on `AddCircle T`. -/
theorem addCircleDeriv_add {T : ℝ} {f g : AddCircle T → ℝ}
    (hf : ContDiff ℝ 1 fun s : ℝ ↦ f (s : AddCircle T))
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : AddCircle T)) (θ : AddCircle T) :
    addCircleDeriv (fun φ ↦ f φ + g φ) θ = addCircleDeriv f θ + addCircleDeriv g θ := by
  rw [addCircleDeriv_apply]
  exact ((hasDerivAt_addCircle hf θ 0).add (hasDerivAt_addCircle hg θ 0)).deriv.trans (by simp)

/-- Divergence of a spatially constant vector field on `SpatialTorus` vanishes. -/
theorem spatialDiv_const (v : Vec2) (x : SpatialTorus) :
    spatialDiv (fun _ : SpatialTorus ↦ v) x = 0 := by
  rw [spatialDiv_apply]; exact Finset.sum_eq_zero fun i _ ↦ torusPartDeriv_const (v.ofLp i) i x

/-- Additivity of `spatialDiv` on `C¹` vector fields on `SpatialTorus`. -/
theorem spatialDiv_add {F G : SpatialTorus → Vec2}
    (hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (F z).ofLp i))
    (hG : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (G z).ofLp i)) (x : SpatialTorus) :
    spatialDiv (fun z ↦ F z + G z) x = spatialDiv F x + spatialDiv G x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ torusPartDeriv_add (hF i) (hG i) i x

/-- Homogeneity of `spatialDiv` under constant scalar multiplication. -/
theorem spatialDiv_smul (c : ℝ) (F : SpatialTorus → Vec2) (x : SpatialTorus) :
    spatialDiv (fun z ↦ c • F z) x = c * spatialDiv F x := by
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ torusPartDeriv_const_mul c (fun z ↦ (F z).ofLp i) i x

private lemma hasDerivAt_linear_add_sq (L Q : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ δ * L + δ ^ 2 * Q) L 0 := by
  have h1 := (hasDerivAt_id (0 : ℝ)).mul_const L
  have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const Q
  exact (h1.add h2).congr_deriv (by simp)

private lemma spaceDensity_homogeneous_add_smul {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (φ δ : ℝ) (x : SpatialTorus) :
    spaceDensity (fun η ↦ homogeneousState φ η + δ * f η) x = φ + δ * spaceDensity f x := by
  have hfx_cont : Continuous (fun θ : AngleCircle ↦ f (x, θ)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hi1 : Integrable (fun θ : AngleCircle ↦ homogeneousState φ (x, θ)) := by
    simp_rw [homogeneousState_apply]
    exact integrable_const _
  have hi2 : Integrable (fun θ : AngleCircle ↦ δ * f (x, θ)) :=
    (hfx_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul δ
  rw [spaceDensity_apply, integral_add hi1 hi2, integral_const_mul, ← spaceDensity_apply,
    ← spaceDensity_apply, spaceDensity_homogeneousState]

private lemma polarisation_homogeneous_add_smul {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (φ δ : ℝ) (x : SpatialTorus) :
    polarisation (fun η ↦ homogeneousState φ η + δ * f η) x = δ • polarisation f x := by
  ext i
  have hfx_cont : Continuous (fun θ : AngleCircle ↦ f (x, θ)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have he_cont := continuous_orientationVec_coord i
  have hi1 : Integrable (fun θ : AngleCircle ↦
      homogeneousState φ (x, θ) * (orientationVec θ).ofLp i) := by
    simp_rw [homogeneousState_apply]
    exact (he_cont.const_mul (φ / (2 * Real.pi))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi2 : Integrable (fun θ : AngleCircle ↦ δ * (f (x, θ) * (orientationVec θ).ofLp i)) :=
    ((hfx_cont.mul he_cont).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul δ
  rw [polarisation_apply_coord]
  have heq : (fun θ : AngleCircle ↦ (homogeneousState φ (x, θ) + δ * f (x, θ)) *
      (orientationVec θ).ofLp i) =
      fun θ ↦ homogeneousState φ (x, θ) * (orientationVec θ).ofLp i +
        δ * (f (x, θ) * (orientationVec θ).ofLp i) := funext fun θ ↦ by ring
  rw [heq, integral_add hi1 hi2, integral_const_mul, ← polarisation_apply_coord,
    polarisation_homogeneousState]
  simp [polarisation_apply_coord]

private lemma spatialGrad_homogeneous_add_smul {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (φ δ : ℝ) (x : SpatialTorus) :
    spatialGrad (spaceDensity (fun η ↦ homogeneousState φ η + δ * f η)) x =
      δ • spatialGrad (spaceDensity f) x := by
  have hsd : spaceDensity (fun η ↦ homogeneousState φ η + δ * f η) =
      fun z ↦ φ + δ * spaceDensity f z :=
    funext (spaceDensity_homogeneous_add_smul hf φ δ)
  have hρ : ContDiff ℝ 1 (torusLift (spaceDensity f)) :=
    (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_spaceDensity (n := 1) hf)
  ext i
  rw [spatialGrad_apply_coord, hsd,
    torusPartDeriv_add (contDiff_torusLift_const φ) (contDiff_torusLift_const_mul δ hρ) i x,
    torusPartDeriv_const, zero_add, torusPartDeriv_const_mul]
  simp [spatialGrad_apply_coord]

private lemma phaseGradX_homogeneous_add_smul {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (φ δ : ℝ) (ξ : PhaseTorus) :
    phaseGradX (fun η ↦ homogeneousState φ η + δ * f η) ξ = δ • phaseGradX f ξ := by
  have hslice : ContDiff ℝ 1 (torusLift fun z ↦ f (z, ξ.2)) :=
    (isSmoothSpatial_iff 1 _).mp (hf.spatialSlice ξ.2)
  ext i
  rw [phaseGradX_apply_coord]
  have heq : (fun z : SpatialTorus ↦ homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) =
      fun z ↦ φ / (2 * Real.pi) + δ * f (z, ξ.2) := funext fun z ↦ by rw [homogeneousState_apply]
  rw [heq, torusPartDeriv_add (contDiff_torusLift_const _)
      (contDiff_torusLift_const_mul δ hslice) i ξ.1,
    torusPartDeriv_const, zero_add, torusPartDeriv_const_mul]
  simp [phaseGradX_apply_coord]

private lemma phaseLaplacianTheta_homogeneous_add_smul {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (φ δ : ℝ) (ξ : PhaseTorus) :
    phaseLaplacianTheta (fun η ↦ homogeneousState φ η + δ * f η) ξ =
      δ * phaseLaplacianTheta f ξ := by
  have hd1 : ∀ θ : AngleCircle,
      addCircleDeriv (fun ψ ↦ homogeneousState φ (ξ.1, ψ) + δ * f (ξ.1, ψ)) θ =
        δ * addCircleDeriv (fun ψ ↦ f (ξ.1, ψ)) θ := fun θ ↦ by
    have hconst : ContDiff ℝ 1 (fun s : ℝ ↦ homogeneousState φ (ξ.1, (s : AngleCircle))) := by
      have heq : (fun s : ℝ ↦ homogeneousState φ (ξ.1, (s : AngleCircle))) =
          fun _ ↦ φ / (2 * Real.pi) := funext fun _ ↦ homogeneousState_apply _ _
      rw [heq]; exact contDiff_const
    have hfl : ContDiff ℝ 1 (fun s : ℝ ↦ δ * f (ξ.1, (s : AngleCircle))) :=
      contDiff_const.mul ((hf.of_le (by norm_num)).angleSlice ξ.1)
    rw [addCircleDeriv_add hconst hfl θ]
    have hc0 : addCircleDeriv (fun ψ ↦ homogeneousState φ (ξ.1, ψ)) θ = 0 := by
      rw [addCircleDeriv_apply]
      have heq : (fun s : ℝ ↦ homogeneousState φ (ξ.1, θ + (s : AngleCircle))) =
          fun _ ↦ φ / (2 * Real.pi) := funext fun _ ↦ homogeneousState_apply _ _
      rw [heq]; exact deriv_const 0 _
    rw [hc0, zero_add, addCircleDeriv_const_mul]
  rw [phaseLaplacianTheta_apply, phaseLaplacianTheta_apply]
  simp_rw [hd1]
  exact addCircleDeriv_const_mul δ _ ξ.2

private lemma contDiff_torusLift_spaceDensity_one {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    ContDiff ℝ 1 (torusLift (spaceDensity f)) :=
  (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_spaceDensity (n := 1) hf)

private lemma contDiff_torusLift_spatialGrad_spaceDensity {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (torusLift fun z ↦ (spatialGrad (spaceDensity f) z).ofLp i) := by
  simp_rw [spatialGrad_apply_coord]
  exact (isSmoothSpatial_iff 1 _).mp
    (isSmoothSpatial_torusPartDeriv 1 (isSmoothSpatial_spaceDensity (n := 2) hf) le_rfl i)

private lemma phaseDivX_homogeneous_adv_expand (Pe φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (ξ : PhaseTorus) :
    ∃ Q : ℝ, ∀ δ : ℝ,
      -Pe * phaseDivX (fun η ↦ ((homogeneousState φ η + δ * f η) *
        (1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) η.1)) • orientationVec η.2) ξ =
      δ * (-(1 - φ) * Pe * advectionOp f ξ +
        (Pe * φ / (2 * Real.pi)) *
          spatialDiv (fun z ↦ spaceDensity f z • orientationVec ξ.2) ξ.1) +
        δ ^ 2 * Q := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le (by norm_num)
  have hslice1 : ContDiff ℝ 1 (torusLift fun z ↦ f (z, ξ.2)) :=
    (isSmoothSpatial_iff 1 _).mp (hf1.spatialSlice ξ.2)
  have hρ1 := contDiff_torusLift_spaceDensity_one hf1
  let A : SpatialTorus → Vec2 := fun z ↦ ((1 - φ) * f (z, ξ.2)) • orientationVec ξ.2
  let Qv : SpatialTorus → Vec2 := fun z ↦ (-(f (z, ξ.2) * spaceDensity f z)) • orientationVec ξ.2
  have hA : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (A z).ofLp i) := fun _ ↦
    contDiff_torusLift_mul_const (contDiff_torusLift_const_mul (1 - φ) hslice1) _
  have hQv : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (Qv z).ofLp i) := fun _ ↦
    contDiff_torusLift_mul_const (contDiff_torusLift_neg (contDiff_torusLift_mul hslice1 hρ1)) _
  refine ⟨-Pe * spatialDiv Qv ξ.1, fun δ ↦ ?_⟩
  have hvec : (fun z : SpatialTorus ↦ ((homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) *
      (1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) z)) • orientationVec ξ.2) =
      fun z ↦ (φ * (1 - φ) / (2 * Real.pi)) • orientationVec ξ.2 +
        (δ • A z + (-(δ * (φ / (2 * Real.pi)))) •
          (fun w ↦ spaceDensity f w • orientationVec ξ.2) z + δ ^ 2 • Qv z) := by
    ext z i; rw [spaceDensity_homogeneous_add_smul hf1 φ δ z, homogeneousState_apply]
    change ((φ / (2 * Real.pi) + δ * f (z, ξ.2)) * (1 - (φ + δ * spaceDensity f z))) *
        (orientationVec ξ.2).ofLp i =
      (φ * (1 - φ) / (2 * Real.pi)) * (orientationVec ξ.2).ofLp i +
        (δ * (((1 - φ) * f (z, ξ.2)) * (orientationVec ξ.2).ofLp i) +
          (-(δ * (φ / (2 * Real.pi)))) * (spaceDensity f z * (orientationVec ξ.2).ofLp i) +
          δ ^ 2 * (-(f (z, ξ.2) * spaceDensity f z) * (orientationVec ξ.2).ofLp i))
    ring
  have hAδ : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (δ • A z).ofLp i) :=
    fun i ↦ contDiff_torusLift_const_mul δ (hA i)
  have hρδ : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      ((-(δ * (φ / (2 * Real.pi)))) • (spaceDensity f z • orientationVec ξ.2)).ofLp i) :=
    fun _ ↦ contDiff_torusLift_const_mul _ (contDiff_torusLift_mul_const hρ1 _)
  have hQδ : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (δ ^ 2 • Qv z).ofLp i) :=
    fun i ↦ contDiff_torusLift_const_mul (δ ^ 2) (hQv i)
  rw [phaseDivX_eq_spatialDiv, hvec,
    spatialDiv_add (fun _ ↦ contDiff_torusLift_const _)
      (fun i ↦ contDiff_torusLift_add (contDiff_torusLift_add (hAδ i) (hρδ i)) (hQδ i)),
    spatialDiv_const, zero_add,
    spatialDiv_add (fun i ↦ contDiff_torusLift_add (hAδ i) (hρδ i)) hQδ,
    spatialDiv_add hAδ hρδ, spatialDiv_smul, spatialDiv_smul, spatialDiv_smul]
  have hA_eq : spatialDiv A ξ.1 = (1 - φ) * advectionOp f ξ := by
    have heq : A = fun z ↦ (1 - φ) • (f (z, ξ.2) • orientationVec ξ.2) := by
      ext z i; change ((1 - φ) * f (z, ξ.2)) * _ = (1 - φ) * (f (z, ξ.2) * _); ring
    rw [heq, spatialDiv_smul, advectionOp_apply, phaseDivX_apply, spatialDiv_apply]
  rw [hA_eq]; ring

private lemma phaseDivX_homogeneous_diff_expand (c φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (ξ : PhaseTorus) :
    ∃ Q : ℝ, ∀ δ : ℝ,
      phaseDivX (fun η ↦
        (1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) η.1) •
          phaseGradX (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) η +
        (c * (homogeneousState φ η + δ * f η)) •
          spatialGrad (spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ)) η.1) ξ =
      δ * ((1 - φ) * phaseLaplacianX f ξ +
        (c * φ / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1) +
        δ ^ 2 * Q := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le (by norm_num)
  have hslice2 : IsSmoothSpatial 2 (fun z ↦ f (z, ξ.2)) := hf.spatialSlice ξ.2
  have hslice1 : ContDiff ℝ 1 (torusLift fun z ↦ f (z, ξ.2)) :=
    (isSmoothSpatial_iff 1 _).mp (hslice2.of_le (by norm_num))
  have hgradf1 : ∀ i : Fin 2,
      ContDiff ℝ 1 (torusLift fun z ↦ (phaseGradX f (z, ξ.2)).ofLp i) := fun i ↦ by
    simp_rw [phaseGradX_apply_coord]
    exact (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_torusPartDeriv 1 hslice2 le_rfl i)
  have hρ1 := contDiff_torusLift_spaceDensity_one hf1
  have hgradρ1 := contDiff_torusLift_spatialGrad_spaceDensity hf
  let F1 : SpatialTorus → Vec2 := fun z ↦
    (1 - φ) • phaseGradX f (z, ξ.2) + (c * φ / (2 * Real.pi)) • spatialGrad (spaceDensity f) z
  let F2 : SpatialTorus → Vec2 := fun z ↦
    (-spaceDensity f z) • phaseGradX f (z, ξ.2) + (c * f (z, ξ.2)) • spatialGrad (spaceDensity f) z
  have hF1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (F1 z).ofLp i) := fun i ↦
    contDiff_torusLift_add (contDiff_torusLift_const_mul (1 - φ) (hgradf1 i))
      (contDiff_torusLift_const_mul (c * φ / (2 * Real.pi)) (hgradρ1 i))
  have hF2 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (F2 z).ofLp i) := fun i ↦
    contDiff_torusLift_add (contDiff_torusLift_mul (contDiff_torusLift_neg hρ1) (hgradf1 i))
      (contDiff_torusLift_mul (contDiff_torusLift_const_mul c hslice1) (hgradρ1 i))
  refine ⟨spatialDiv F2 ξ.1, fun δ ↦ ?_⟩
  have hv_diff : (fun z : SpatialTorus ↦
      (1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) z) •
        phaseGradX (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) (z, ξ.2) +
        (c * (homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2))) •
          spatialGrad (spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ)) z) =
      fun z ↦ δ • F1 z + δ ^ 2 • F2 z := by
    ext z i
    rw [spaceDensity_homogeneous_add_smul hf1 φ δ z,
      phaseGradX_homogeneous_add_smul hf1 φ δ (z, ξ.2),
      spatialGrad_homogeneous_add_smul hf1 φ δ z, homogeneousState_apply]
    change (1 - (φ + δ * spaceDensity f z)) * (δ * (phaseGradX f (z, ξ.2)).ofLp i) +
        (c * (φ / (2 * Real.pi) + δ * f (z, ξ.2))) *
          (δ * (spatialGrad (spaceDensity f) z).ofLp i) =
      δ * ((1 - φ) * (phaseGradX f (z, ξ.2)).ofLp i +
          (c * φ / (2 * Real.pi)) * (spatialGrad (spaceDensity f) z).ofLp i) +
        δ ^ 2 * (-spaceDensity f z * (phaseGradX f (z, ξ.2)).ofLp i +
          (c * f (z, ξ.2)) * (spatialGrad (spaceDensity f) z).ofLp i)
    ring
  rw [phaseDivX_eq_spatialDiv, hv_diff,
    spatialDiv_add (fun i ↦ contDiff_torusLift_const_mul δ (hF1 i))
      (fun i ↦ contDiff_torusLift_const_mul (δ ^ 2) (hF2 i)),
    spatialDiv_smul, spatialDiv_smul]
  have hF1_eq : spatialDiv F1 ξ.1 =
      (1 - φ) * phaseLaplacianX f ξ +
        (c * φ / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1 := by
    change spatialDiv (fun z ↦ (1 - φ) • phaseGradX f (z, ξ.2) +
      (c * φ / (2 * Real.pi)) • spatialGrad (spaceDensity f) z) ξ.1 = _
    rw [spatialDiv_add (fun i ↦ contDiff_torusLift_const_mul (1 - φ) (hgradf1 i))
      (fun i ↦ contDiff_torusLift_const_mul _ (hgradρ1 i)),
      spatialDiv_smul, spatialDiv_smul, phaseLaplacianX_eq_spatialDiv]
  rw [hF1_eq]

/-- Gateaux linearization of Model 2 around `homogeneousState φ` equals
`linearizedOp De Pe φ .model2`. -/
theorem hasDerivAt_model2RHS_homogeneousState (De : ℝ → ℝ) (Pe φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (ξ : PhaseTorus) :
    HasDerivAt
      (fun δ : ℝ ↦ model2RHS Pe (De φ) (fun η ↦ homogeneousState φ η + δ * f η) ξ)
      (linearizedOp De Pe φ .model2 f ξ) 0 := by
  have hslice1 : ContDiff ℝ 1 (torusLift fun z ↦ f (z, ξ.2)) :=
    (isSmoothSpatial_iff 1 _).mp ((hf.spatialSlice ξ.2).of_le (by norm_num))
  obtain ⟨Q, hQ⟩ := phaseDivX_homogeneous_adv_expand Pe φ hf ξ
  have hlapX : ∀ δ : ℝ,
      phaseLaplacianX (fun η ↦ homogeneousState φ η + δ * f η) ξ = δ * phaseLaplacianX f ξ :=
    fun δ ↦ by
      rw [phaseLaplacianX_apply, phaseLaplacianX_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd1 : torusPartDeriv (fun z ↦ homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) i =
          fun z ↦ δ * torusPartDeriv (fun w ↦ f (w, ξ.2)) i z := by
        ext z
        have hc : (fun w : SpatialTorus ↦ homogeneousState φ (w, ξ.2) + δ * f (w, ξ.2)) =
            fun w ↦ φ / (2 * Real.pi) + δ * f (w, ξ.2) :=
          funext fun _ ↦ by rw [homogeneousState_apply]
        rw [hc, torusPartDeriv_add (contDiff_torusLift_const _)
            (contDiff_torusLift_const_mul δ hslice1) i z,
          torusPartDeriv_const, zero_add, torusPartDeriv_const_mul]
      rw [hd1, torusPartDeriv_const_mul]
  have hflux : phaseDivX (linearizedFlux Pe .model2 f) ξ =
      (Pe / (2 * Real.pi)) * spatialDiv (fun z ↦ spaceDensity f z • orientationVec ξ.2) ξ.1 := by
    have heq : (fun z : SpatialTorus ↦ linearizedFlux Pe .model2 f (z, ξ.2)) =
        fun z ↦ (Pe / (2 * Real.pi)) • (spaceDensity f z • orientationVec ξ.2) := by
      ext z i; rw [linearizedFlux_model2]
      change (Pe / (2 * Real.pi) * spaceDensity f z) * _ =
        (Pe / (2 * Real.pi)) * (spaceDensity f z * _)
      ring
    rw [phaseDivX_eq_spatialDiv, heq, spatialDiv_smul]
  refine (hasDerivAt_linear_add_sq (linearizedOp De Pe φ .model2 f ξ) Q).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun δ ↦ ?_)
  dsimp only
  rw [model2RHS_apply, hQ δ, hlapX δ, phaseLaplacianTheta_homogeneous_add_smul hf φ δ ξ,
    linearizedOp_apply, alphaCoeff_model2, hflux]
  ring

/-- Gateaux linearization of Model 3 around `homogeneousState φ` equals
`linearizedOp De Pe φ .model3`. -/
theorem hasDerivAt_model3RHS_homogeneousState (De : ℝ → ℝ) (Pe φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (ξ : PhaseTorus) :
    HasDerivAt
      (fun δ : ℝ ↦ model3RHS Pe (fun η ↦ homogeneousState φ η + δ * f η) ξ)
      (linearizedOp De Pe φ .model3 f ξ) 0 := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le (by norm_num)
  have hslice1 : ContDiff ℝ 1 (torusLift fun z ↦ f (z, ξ.2)) :=
    (isSmoothSpatial_iff 1 _).mp (hf1.spatialSlice ξ.2)
  have hρ1 := contDiff_torusLift_spaceDensity_one hf1
  have hgradρ1 := contDiff_torusLift_spatialGrad_spaceDensity hf
  have hp1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (polarisation f z).ofLp i) := fun i ↦
    (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_polarisation_coord (n := 1) hf1 i)
  obtain ⟨Qadv, hQadv⟩ := phaseDivX_homogeneous_adv_expand Pe φ hf ξ
  obtain ⟨Qdiff, hQdiff⟩ := phaseDivX_homogeneous_diff_expand 3 φ hf ξ
  let Qpol : SpatialTorus → Vec2 := fun z ↦ f (z, ξ.2) • polarisation f z
  have hQpol : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (Qpol z).ofLp i) := fun i ↦
    contDiff_torusLift_mul hslice1 (hp1 i)
  have hpol_expand : ∀ δ : ℝ,
      phaseDivX (fun η ↦
        ((homogeneousState φ η + δ * f η) *
          (1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) η.1)) • orientationVec η.2 +
        (homogeneousState φ η + δ * f η) •
          polarisation (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) η.1) ξ =
      phaseDivX (fun η ↦
        ((homogeneousState φ η + δ * f η) *
          (1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) η.1)) • orientationVec η.2) ξ +
      (δ * (φ / (2 * Real.pi)) * spatialDiv (polarisation f) ξ.1 +
        δ ^ 2 * spatialDiv Qpol ξ.1) := fun δ ↦ by
    have h1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
        (((homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) *
          (1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) z)) •
            orientationVec ξ.2).ofLp i) := fun _ ↦ by
      have hs1 : ContDiff ℝ 1 (torusLift fun z ↦ homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) := by
        rw [show (fun z : SpatialTorus ↦ homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) =
          fun z ↦ φ / (2 * Real.pi) + δ * f (z, ξ.2) from funext fun _ ↦ by simp]
        exact contDiff_torusLift_add (contDiff_torusLift_const _)
          (contDiff_torusLift_const_mul δ hslice1)
      have hs2 : ContDiff ℝ 1 (torusLift fun z ↦
          1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) z) := by
        rw [show (fun z ↦ 1 - spaceDensity (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) z) =
          fun z ↦ (1 - φ) - δ * spaceDensity f z from
            funext fun z ↦ by rw [spaceDensity_homogeneous_add_smul hf1 φ δ z]; ring]
        exact contDiff_torusLift_sub (contDiff_torusLift_const _)
          (contDiff_torusLift_const_mul δ hρ1)
      exact contDiff_torusLift_mul_const (contDiff_torusLift_mul hs1 hs2) _
    have hp_eq : (fun z : SpatialTorus ↦ (homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) •
        polarisation (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) z) =
        fun z ↦ (δ * (φ / (2 * Real.pi))) • polarisation f z + δ ^ 2 • Qpol z := by
      ext z i; rw [polarisation_homogeneous_add_smul hf1 φ δ z, homogeneousState_apply]
      change (φ / (2 * Real.pi) + δ * f (z, ξ.2)) * (δ * (polarisation f z).ofLp i) =
        (δ * (φ / (2 * Real.pi))) * (polarisation f z).ofLp i +
          δ ^ 2 * (f (z, ξ.2) * (polarisation f z).ofLp i)
      ring
    have h2 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
        ((homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) •
          polarisation (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) z).ofLp i) := fun i ↦ by
      rw [show (fun z : SpatialTorus ↦
          ((homogeneousState φ (z, ξ.2) + δ * f (z, ξ.2)) •
            polarisation (fun ζ ↦ homogeneousState φ ζ + δ * f ζ) z).ofLp i) =
          fun z ↦ (δ * (φ / (2 * Real.pi))) * (polarisation f z).ofLp i +
            δ ^ 2 * (Qpol z).ofLp i from
        funext fun z ↦ congrArg (fun v : Vec2 ↦ v.ofLp i) (congrFun hp_eq z)]
      exact contDiff_torusLift_add (contDiff_torusLift_const_mul _ (hp1 i))
        (contDiff_torusLift_const_mul _ (hQpol i))
    rw [phaseDivX_eq_spatialDiv, phaseDivX_eq_spatialDiv, spatialDiv_add h1 h2, hp_eq,
      spatialDiv_add (fun i ↦ contDiff_torusLift_const_mul _ (hp1 i))
        (fun i ↦ contDiff_torusLift_const_mul _ (hQpol i)),
      spatialDiv_smul, spatialDiv_smul]
  have hflux : phaseDivX (linearizedFlux Pe .model3 f) ξ =
      (Pe / (2 * Real.pi)) *
          (spatialDiv (fun z ↦ spaceDensity f z • orientationVec ξ.2) ξ.1 -
            spatialDiv (polarisation f) ξ.1) +
        (3 / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1 := by
    have heq : (fun z : SpatialTorus ↦ linearizedFlux Pe .model3 f (z, ξ.2)) =
        fun z ↦ (Pe / (2 * Real.pi)) •
            (spaceDensity f z • orientationVec ξ.2 + (-1 : ℝ) • polarisation f z) +
          (3 / (2 * Real.pi)) • spatialGrad (spaceDensity f) z := by
      ext z i; rw [linearizedFlux_model3]
      change (Pe / (2 * Real.pi)) * (spaceDensity f z * _ - (polarisation f z).ofLp i) + _ =
        (Pe / (2 * Real.pi)) * (spaceDensity f z * _ + (-1) * (polarisation f z).ofLp i) + _
      ring
    rw [phaseDivX_eq_spatialDiv, heq,
      spatialDiv_add
        (fun i ↦ contDiff_torusLift_const_mul _
          (contDiff_torusLift_add (contDiff_torusLift_mul_const hρ1 _)
            (contDiff_torusLift_const_mul (-1) (hp1 i))))
        (fun i ↦ contDiff_torusLift_const_mul _ (hgradρ1 i)),
      spatialDiv_smul, spatialDiv_smul,
      spatialDiv_add (fun _ ↦ contDiff_torusLift_mul_const hρ1 _)
        (fun i ↦ contDiff_torusLift_const_mul (-1) (hp1 i)),
      spatialDiv_smul]
    ring
  refine (hasDerivAt_linear_add_sq (linearizedOp De Pe φ .model3 f ξ)
    (Qadv - Pe * spatialDiv Qpol ξ.1 + Qdiff)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun δ ↦ ?_)
  dsimp only
  rw [model3RHS_apply, hpol_expand δ, mul_add, hQadv δ, hQdiff δ,
    phaseLaplacianTheta_homogeneous_add_smul hf φ δ ξ,
    linearizedOp_apply, alphaCoeff_model3, hflux]
  ring

/-- Gateaux linearization of Model 4 around `homogeneousState φ` equals
`linearizedOp De Pe φ .model4`. -/
theorem hasDerivAt_model4RHS_homogeneousState (De : ℝ → ℝ) (Pe φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (ξ : PhaseTorus) :
    HasDerivAt
      (fun δ : ℝ ↦ model4RHS Pe (fun η ↦ homogeneousState φ η + δ * f η) ξ)
      (linearizedOp De Pe φ .model4 f ξ) 0 := by
  have hρ1 := contDiff_torusLift_spaceDensity_one (hf.of_le (by norm_num))
  have hgradρ1 := contDiff_torusLift_spatialGrad_spaceDensity hf
  obtain ⟨Qadv, hQadv⟩ := phaseDivX_homogeneous_adv_expand Pe φ hf ξ
  obtain ⟨Qdiff, hQdiff⟩ := phaseDivX_homogeneous_diff_expand 1 φ hf ξ
  have hflux : phaseDivX (linearizedFlux Pe .model4 f) ξ =
      (Pe / (2 * Real.pi)) * spatialDiv (fun z ↦ spaceDensity f z • orientationVec ξ.2) ξ.1 +
        (1 / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1 := by
    have heq : (fun z : SpatialTorus ↦ linearizedFlux Pe .model4 f (z, ξ.2)) =
        fun z ↦ (Pe / (2 * Real.pi)) • (spaceDensity f z • orientationVec ξ.2) +
          (1 / (2 * Real.pi)) • spatialGrad (spaceDensity f) z := by
      ext z i; rw [linearizedFlux_model4]
      change (Pe / (2 * Real.pi) * spaceDensity f z) * _ + (1 / (2 * Real.pi)) * _ =
        (Pe / (2 * Real.pi)) * (spaceDensity f z * _) + (1 / (2 * Real.pi)) * _
      ring
    rw [phaseDivX_eq_spatialDiv, heq,
      spatialDiv_add (fun _ ↦ contDiff_torusLift_const_mul _ (contDiff_torusLift_mul_const hρ1 _))
        (fun i ↦ contDiff_torusLift_const_mul _ (hgradρ1 i)),
      spatialDiv_smul, spatialDiv_smul]
  refine (hasDerivAt_linear_add_sq (linearizedOp De Pe φ .model4 f ξ)
    (Qadv + Qdiff)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun δ ↦ ?_)
  dsimp only
  have hdiff1 := hQdiff δ; simp only [one_mul] at hdiff1
  rw [model4RHS_apply, hQadv δ, hdiff1,
    phaseLaplacianTheta_homogeneous_add_smul hf φ δ ξ,
    linearizedOp_apply, alphaCoeff_model4, hflux]
  ring

/-- `C^m` phase-space regularity of each coordinate of `phaseGradX f` when `f` is `C^n` with
`m + 1 ≤ n`. -/
theorem isSmoothPhase_phaseGradX_coord {m n : WithTop ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (hmn : m + 1 ≤ n) (i : Fin 2) :
    IsSmoothPhase m (fun ξ ↦ (phaseGradX f ξ).ofLp i) := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le (le_trans le_add_self hmn)
  rw [isSmoothPhase_iff] at hf hf1 ⊢
  have heq : phaseLift (fun ξ ↦ (phaseGradX f ξ).ofLp i) =
      fun q : (Fin 2 → ℝ) × ℝ ↦
        (ContinuousLinearMap.apply ℝ ℝ ((Pi.single i (1 : ℝ), (0 : ℝ))))
          (fderiv ℝ (phaseLift f) q) := by
    ext ⟨y, s⟩
    rw [phaseLift_apply, phaseGradX_apply_coord]
    have hslice : ContDiff ℝ 1 (torusLift fun z ↦ f (z, (s : AngleCircle))) :=
      (isSmoothSpatial_iff 1 _).mp
        ((IsSmoothPhase.spatialSlice ((isSmoothPhase_iff 1 f).mpr hf1) (s : AngleCircle)))
    rw [torusPartDeriv_coe_eq_fderiv (hslice.differentiable one_ne_zero y)]
    have hcomp : torusLift (fun z ↦ f (z, (s : AngleCircle))) =
        (phaseLift f) ∘ fun z : Fin 2 → ℝ ↦ (z, s) :=
      funext fun z ↦ by rw [Function.comp_apply, torusLift_apply, phaseLift_apply]
    have hd1 : DifferentiableAt ℝ (phaseLift f) (y, s) := hf1.differentiable one_ne_zero (y, s)
    have hd2 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z, s))
        (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
    rw [hcomp, (hd1.hasFDerivAt.comp y hd2).fderiv]
    rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right hmn)

/-- `C^m` phase-space regularity of `phaseDerivTheta f` when `f` is `C^n` with `m + 1 ≤ n`. -/
theorem isSmoothPhase_phaseDerivTheta {m n : WithTop ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (hmn : m + 1 ≤ n) :
    IsSmoothPhase m (phaseDerivTheta f) := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le (le_trans le_add_self hmn)
  rw [isSmoothPhase_iff] at hf hf1 ⊢
  have heq : phaseLift (phaseDerivTheta f) =
      fun q : (Fin 2 → ℝ) × ℝ ↦
        (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 2 → ℝ), (1 : ℝ)))
          (fderiv ℝ (phaseLift f) q) := by
    ext ⟨y, s⟩
    rw [phaseLift_apply, phaseDerivTheta_apply, addCircleDeriv_coe]
    have hcomp : (fun r : ℝ ↦ f ((fun i ↦ (y i : UnitAddCircle)), (r : AngleCircle))) =
        (phaseLift f) ∘ fun r : ℝ ↦ (y, r) :=
      funext fun r ↦ by rw [Function.comp_apply, phaseLift_apply]
    have hd1 : DifferentiableAt ℝ (phaseLift f) (y, s) := hf1.differentiable one_ne_zero (y, s)
    have hd2 : HasDerivAt (fun r : ℝ ↦ (y, r)) ((0 : Fin 2 → ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
    rw [hcomp, (hd1.hasFDerivAt.comp_hasDerivAt s hd2).deriv]
    rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right hmn)

/-- Continuity of `phaseDivX F` when each coordinate of `F` is `C¹` on `PhaseTorus`. -/
theorem continuous_phaseDivX {F : PhaseTorus → Vec2}
    (hF : ∀ i : Fin 2, IsSmoothPhase 1 (fun ξ ↦ (F ξ).ofLp i)) :
    Continuous (phaseDivX F) := by
  have heq : phaseDivX F = fun ξ ↦ ∑ i : Fin 2, (phaseGradX (fun η ↦ (F η).ofLp i) ξ).ofLp i :=
    funext fun ξ ↦ by simp [phaseDivX_apply, phaseGradX_apply_coord]
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦ continuous_phaseGradX_coord (hF i) i

/-- Continuity of `phaseLaplacianX f` when `f` is `C²` on `PhaseTorus`. -/
theorem continuous_phaseLaplacianX {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    Continuous (phaseLaplacianX f) := by
  have heq : phaseLaplacianX f = phaseDivX (phaseGradX f) :=
    funext fun ξ ↦ by simp [phaseLaplacianX_apply, phaseDivX_apply, phaseGradX_apply_coord]
  rw [heq]
  exact continuous_phaseDivX fun i ↦ isSmoothPhase_phaseGradX_coord hf le_rfl i

/-- Continuity of `phaseLaplacianTheta f` when `f` is `C²` on `PhaseTorus`. -/
theorem continuous_phaseLaplacianTheta {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    Continuous (phaseLaplacianTheta f) := by
  have heq : phaseLaplacianTheta f = phaseDerivTheta (phaseDerivTheta f) :=
    funext fun ξ ↦ by simp [phaseLaplacianTheta_apply, phaseDerivTheta_apply]
  rw [heq]
  exact continuous_phaseDerivTheta (isSmoothPhase_phaseDerivTheta hf le_rfl)

/-- Lifting a `C^n` scalar field on `SpatialTorus` to `PhaseTorus` preserves `C^n` regularity. -/
theorem isSmoothPhase_of_spatial {n : WithTop ℕ∞} {a : SpatialTorus → ℝ}
    (ha : IsSmoothSpatial n a) : IsSmoothPhase n (fun ξ : PhaseTorus ↦ a ξ.1) := by
  rw [isSmoothSpatial_iff] at ha
  rw [isSmoothPhase_iff]
  have heq : phaseLift (fun ξ : PhaseTorus ↦ a ξ.1) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ torusLift a q.1 :=
    funext fun q ↦ by simp [phaseLift_apply, torusLift_apply]
  rw [heq]
  exact ha.comp contDiff_fst

/-- Each coordinate of `orientationVec` viewed on `PhaseTorus` is `C^n` for every `n`. -/
theorem isSmoothPhase_orientationVec_coord (n : WithTop ℕ∞) (i : Fin 2) :
    IsSmoothPhase n (fun ξ : PhaseTorus ↦ (orientationVec ξ.2).ofLp i) := by
  rw [isSmoothPhase_iff]
  have heq : phaseLift (fun ξ : PhaseTorus ↦ (orientationVec ξ.2).ofLp i) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ (orientationVec (q.2 : AngleCircle)).ofLp i :=
    funext fun q ↦ by simp [phaseLift_apply]
  rw [heq]
  exact (contDiff_orientationVec_coe_coord i).comp contDiff_snd

/-- Constant functions on `PhaseTorus` are `C^n` for every `n`. -/
theorem IsSmoothPhase.const (n : WithTop ℕ∞) (c : ℝ) :
    IsSmoothPhase n (fun _ : PhaseTorus ↦ c) := by
  rw [isSmoothPhase_iff, show phaseLift (fun _ ↦ c) = fun _ ↦ c from funext fun _ ↦ by simp]
  exact contDiff_const

/-- Addition preserves `IsSmoothPhase n`. -/
theorem IsSmoothPhase.add {n : WithTop ℕ∞} {f g : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (hg : IsSmoothPhase n g) : IsSmoothPhase n (fun ξ ↦ f ξ + g ξ) := by
  rw [isSmoothPhase_iff] at hf hg ⊢
  rw [show phaseLift (fun ξ ↦ f ξ + g ξ) = fun q ↦ phaseLift f q + phaseLift g q from
    funext fun _ ↦ by simp]
  exact hf.add hg

/-- Subtraction preserves `IsSmoothPhase n`. -/
theorem IsSmoothPhase.sub {n : WithTop ℕ∞} {f g : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (hg : IsSmoothPhase n g) : IsSmoothPhase n (fun ξ ↦ f ξ - g ξ) := by
  rw [isSmoothPhase_iff] at hf hg ⊢
  rw [show phaseLift (fun ξ ↦ f ξ - g ξ) = fun q ↦ phaseLift f q - phaseLift g q from
    funext fun _ ↦ by simp]
  exact hf.sub hg

/-- Negation preserves `IsSmoothPhase n`. -/
theorem IsSmoothPhase.neg {n : WithTop ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) : IsSmoothPhase n (fun ξ ↦ -f ξ) := by
  rw [isSmoothPhase_iff] at hf ⊢
  rw [show phaseLift (fun ξ ↦ -f ξ) = fun q ↦ -phaseLift f q from funext fun _ ↦ by simp]
  exact hf.neg

/-- Pointwise multiplication preserves `IsSmoothPhase n`. -/
theorem IsSmoothPhase.mul {n : WithTop ℕ∞} {f g : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (hg : IsSmoothPhase n g) : IsSmoothPhase n (fun ξ ↦ f ξ * g ξ) := by
  rw [isSmoothPhase_iff] at hf hg ⊢
  rw [show phaseLift (fun ξ ↦ f ξ * g ξ) = fun q ↦ phaseLift f q * phaseLift g q from
    funext fun _ ↦ by simp]
  exact hf.mul hg

/-- Left scalar multiplication preserves `IsSmoothPhase n`. -/
theorem IsSmoothPhase.const_mul {n : WithTop ℕ∞} (c : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) : IsSmoothPhase n (fun ξ ↦ c * f ξ) :=
  (IsSmoothPhase.const n c).mul hf

end Papers.arxiv_2110_07054
end

