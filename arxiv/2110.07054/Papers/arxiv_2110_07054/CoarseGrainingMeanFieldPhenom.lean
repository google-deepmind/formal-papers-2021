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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2110_07054.CoarseGrainingBBGKY
public import Papers.arxiv_2110_07054.EntropyDissipation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Mean-Field Limit, Local Contact Repulsion, and Phenomenological Closure (Model 1 & Model 2)

This module formalizes Sections 2.1, 2.2, and Appendix A.1 of *Phase Separation in Systems of
Interacting Active Brownian Particles* (`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.bbgkyInteractionFlux_meanField`,
  `Papers.arxiv_2110_07054.phaseDivX_bbgkyInteractionFlux_meanField`,
  `Papers.arxiv_2110_07054.tendsto_bbgky_meanField_rhs`,
  `Papers.arxiv_2110_07054.integral_nParticleFokkerPlanckRHS_prod`,
  `Papers.arxiv_2110_07054.tendsto_nParticleFokkerPlanckRHS_prod`: mean-field factorization of
  the BBGKY interaction flux (`χ = 1/N`, `F₂ = f ⊗ f`) and convergence as `N → ∞` to the
  unrescaled nonlocal mean-field PDE `unrescaledModel1RHS`.
* `Papers.arxiv_2110_07054.integral_inner_spatialGrad_const_mul`,
  `Papers.arxiv_2110_07054.integral_inner_spatialGrad_localContact`: local contact-limit
  nonnegativity connecting `∫_Υ ⟨∇_x g, ∇_x (c ρ_g)⟩ dξ` with `local_limit_repulsive_integral`.
* `Papers.arxiv_2110_07054.perpOrientationVec`,
  `Papers.arxiv_2110_07054.inner_orientationVec_sub`,
  `Papers.arxiv_2110_07054.orientationVec_orth_decomp`,
  `Papers.arxiv_2110_07054.hasFDerivAt_radial_polar_potential`,
  `Papers.arxiv_2110_07054.gradient_radial_polar_potential`,
  `Papers.arxiv_2110_07054.inner_radial_polar_force_orientationVec`,
  `Papers.arxiv_2110_07054.radial_polar_potential_grad_ne_paper`,
  `Papers.arxiv_2110_07054.exp_neg_radial_polar_potential_grad_ne_paper`,
  `Papers.arxiv_2110_07054.radial_polar_potential_grad_dropped_neg_ne_paper`,
  `Papers.arxiv_2110_07054.exp_neg_radial_polar_potential_grad_dropped_neg_ne_paper`:
  relative polar-coordinate gradient identity, orthogonal decomposition of `e(θ₁ - θ̃)`,
  projection onto `e(θ₁)`, and refutations with `r ↦ exp(-r)` witnesses for both the omitted
  `1 / ε` factor and the dropped minus sign in Appendix A.1.
* `Papers.arxiv_2110_07054.inner_proj_perp_unit`,
  `Papers.arxiv_2110_07054.phenom_parallel_e_coeff_eq`,
  `Papers.arxiv_2110_07054.phenom_parallel_coeff_eq`,
  `Papers.arxiv_2110_07054.exists_phenom_parallel_coeff_witness`,
  `Papers.arxiv_2110_07054.bbgky_phenom_closure_eq_unrescaledModel2RHS`,
  `Papers.arxiv_2110_07054.integral_unrescaledModel2RHS`,
  `Papers.arxiv_2110_07054.integral_model2RHS`: phenomenological orthogonal force projections
  for `G_e` and `G_‖`, non-vacuity witness with explicit pair correlation and potential, derivation
  of `unrescaledModel2RHS`, and the Model 2 macroscopic continuity equation.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  Section 2.1, Section 2.2 (`\label{sec:model2}`, lines 290–292), and Appendix A.1.

## Formalization Notes

* In Appendix A.1 (`\label{sec:model2_SM}`, line 959 of `p1_arxivF.tex`), the polar gradient formula
  for `x₂ = x₁ + r̃ e(θ₁ - θ̃)` omits the chain-rule factor `1 / ε` on the right-hand side,
  printing `-u'(r̃ / ε) e(θ₁ - θ̃)` instead of `-(u'(r̃ / ε) / ε) e(θ₁ - θ̃)`. In the subsequent
  polar integral (line 963) and coefficient `\label{Ge}` (lines 975–978), both the minus sign and
  `1 / ε` are omitted (printing `+u'(r̃ / ε) e(θ₁ - θ̃)`), and `g(ε r̃, θ̃)` from
  `\label{P2_decomp}` (line 956) is written `g(r̃, θ̃)`. The exact identity is proved in
  `gradient_radial_polar_potential`; the missing `1 / ε` factor is refuted in
  `radial_polar_potential_grad_ne_paper` with concrete witness
  `exp_neg_radial_polar_potential_grad_ne_paper`; and the dropped minus sign (which fails even
  when `ε = 1`) is refuted for all `ε > 0` in `radial_polar_potential_grad_dropped_neg_ne_paper`
  with concrete witness `exp_neg_radial_polar_potential_grad_dropped_neg_ne_paper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Private torus regularity and calculus helpers -/

private lemma integrable_compact_angle {g : AngleCircle → ℝ} (hg : Continuous g) :
    Integrable g volume :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma torusPartDeriv_torusConv {v a : SpatialTorus → ℝ}
    (hv : IsSmoothSpatial 1 v) (ha : Continuous a) (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (torusConv v a) i x = torusConv (torusPartDeriv v i) a x := by
  have hv1 : ContDiff ℝ 1 (torusLift v) := (isSmoothSpatial_iff 1 v).1 hv
  have hg_cont : Continuous fun p : SpatialTorus × SpatialTorus ↦ v (p.1 - p.2) * a p.2 :=
    ((continuous_of_contDiff_torusLift hv1).comp (continuous_fst.sub continuous_snd)).mul
      (ha.comp continuous_snd)
  have hg_cd : ∀ y : SpatialTorus, ContDiff ℝ 1 (torusLift fun z ↦ v (z - y) * a y) := fun y ↦ by
    rw [show torusLift (fun z : SpatialTorus ↦ v (z - y) * a y) =
        fun q ↦ torusLift (fun z ↦ v (z - y)) q * a y from
      funext fun _ ↦ by simp [torusLift_apply]]
    exact (contDiff_torusLift_sub_const hv1 y).mul contDiff_const
  have hg'_eq : ∀ (z y : SpatialTorus),
      torusPartDeriv (fun w ↦ v (w - y) * a y) i z = torusPartDeriv v i (z - y) * a y :=
    fun z y ↦ by
      rw [torusPartDeriv_apply, torusPartDeriv_apply]
      have heq : (fun s : ℝ ↦ v (z + (Pi.single i (s : UnitAddCircle) : SpatialTorus) - y) * a y) =
          fun s : ℝ ↦ v ((z - y) + (Pi.single i (s : UnitAddCircle) : SpatialTorus)) * a y :=
        funext fun s ↦ by
          rw [show z + (Pi.single i (s : UnitAddCircle) : SpatialTorus) - y =
            (z - y) + Pi.single i (s : UnitAddCircle) by abel]
      rw [heq, deriv_mul_const_field]
  have hg'_cont : Continuous fun p : SpatialTorus × SpatialTorus ↦
      torusPartDeriv (fun w ↦ v (w - p.2) * a p.2) i p.1 := by
    rw [show (fun p : SpatialTorus × SpatialTorus ↦
          torusPartDeriv (fun w ↦ v (w - p.2) * a p.2) i p.1) =
        fun p ↦ torusPartDeriv v i (p.1 - p.2) * a p.2 from
      funext fun p ↦ hg'_eq p.1 p.2]
    exact ((continuous_torusPartDeriv hv1 i).comp (continuous_fst.sub continuous_snd)).mul
      (ha.comp continuous_snd)
  rw [show torusConv v a = fun z ↦ ∫ y : SpatialTorus, v (z - y) * a y from
      funext (torusConv_apply v a),
    torusPartDeriv_integral_compact (g := fun z y ↦ v (z - y) * a y) hg_cont hg_cd hg'_cont x]
  refine (integral_congr_ae (Eventually.of_forall fun y ↦ hg'_eq x y)).trans ?_
  rw [torusConv_apply]

private lemma isSmoothSpatial_spaceDensity_nat {n : ℕ} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) : IsSmoothSpatial n (spaceDensity f) := by
  have hf_cont : Continuous f := hf.continuous
  rw [isSmoothPhase_iff] at hf
  rw [isSmoothSpatial_iff]
  have hsplit : torusLift (spaceDensity f) =
      fun y : Fin 2 → ℝ ↦ ∫ s in Ioc (0 : ℝ) (2 * Real.pi), phaseLift f (y, s) := by
    funext y
    rw [torusLift_apply, spaceDensity_apply,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
        (fun θ ↦ f ((fun i ↦ (y i : UnitAddCircle)), θ)),
      zero_add, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    congr 1; funext s; exact (phaseLift_apply f (y, s)).symm
  rw [hsplit]
  exact ContDiff.parametric_integral (μ := volume) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne hf

private lemma isSmoothPhase_one_phaseGradX_coord {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (i : Fin 2) : IsSmoothPhase 1 (fun ξ : PhaseTorus ↦ (phaseGradX f ξ).ofLp i) := by
  rw [isSmoothPhase_iff] at hf ⊢
  have heq : phaseLift (fun ξ : PhaseTorus ↦ (phaseGradX f ξ).ofLp i) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (phaseLift f) q (Pi.single i 1, 0) := funext fun q ↦ by
    rw [phaseLift_apply, phaseGradX_apply_coord, torusPartDeriv_coe]
    have hdiff : DifferentiableAt ℝ (phaseLift f) q :=
      (hf.of_le one_le_two).differentiable one_ne_zero q
    have hupd : ∀ r : ℝ, Function.update q.1 i r = q.1 + (r - q.1 i) • Pi.single i (1 : ℝ) :=
      fun r ↦ by
        ext j; by_cases hj : j = i <;> simp [hj]
    have h1a : HasDerivAt (fun r : ℝ ↦ q.1 + (r - q.1 i) • Pi.single i (1 : ℝ))
        (Pi.single i (1 : ℝ)) (q.1 i) := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - q.1 i) 1 (q.1 i) :=
        (hasDerivAt_id (q.1 i)).sub_const (q.1 i)
      simpa using (hsub.smul_const (Pi.single i (1 : ℝ))).const_add q.1
    have h1 : HasDerivAt (fun r : ℝ ↦ (q.1 + (r - q.1 i) • Pi.single i (1 : ℝ), q.2))
        (Pi.single i (1 : ℝ), (0 : ℝ)) (q.1 i) := by
      simpa using
        (h1a.hasFDerivAt.prodMk (hasDerivAt_const (q.1 i) q.2).hasFDerivAt).hasDerivAt
    have hfun : (fun r : ℝ ↦ torusLift (fun x ↦ f (x, (q.2 : AngleCircle)))
        (Function.update q.1 i r)) =
        phaseLift f ∘ fun r : ℝ ↦ (q.1 + (r - q.1 i) • Pi.single i (1 : ℝ), q.2) :=
      funext fun r ↦ by simp only [torusLift_apply, Function.comp_apply, phaseLift_apply, hupd r]
    have hdf : HasFDerivAt (phaseLift f) (fderiv ℝ (phaseLift f) q)
        (q.1 + (q.1 i - q.1 i) • Pi.single i (1 : ℝ), q.2) := by
      rw [show (q.1 + (q.1 i - q.1 i) • Pi.single i (1 : ℝ), q.2) = q by simp]
      exact hdiff.hasFDerivAt
    rw [hfun]
    exact (hdf.comp_hasDerivAt (q.1 i) h1).deriv
  rw [heq]
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (phaseLift f) := hf
  exact (hf'.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_torusLift_const_mul {c : ℝ} {a : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) :
    ContDiff ℝ 1 (torusLift fun y ↦ c * a y) := by
  rw [show torusLift (fun y ↦ c * a y) = fun z ↦ c * torusLift a z from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact contDiff_const.mul ha

private lemma contDiff_torusLift_mul {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b)) :
    ContDiff ℝ 1 (torusLift fun y ↦ a y * b y) := by
  rw [show torusLift (fun y ↦ a y * b y) = fun z ↦ torusLift a z * torusLift b z from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact ha.mul hb

private lemma contDiff_torusLift_one_sub_const_mul {c : ℝ} {a : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) :
    ContDiff ℝ 1 (torusLift fun y ↦ 1 - c * a y) := by
  rw [show torusLift (fun y ↦ 1 - c * a y) = fun z ↦ 1 - c * torusLift a z from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact contDiff_const.sub (contDiff_const.mul ha)

private lemma torusPartDeriv_add_local {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b))
    (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ a y + b y) i x = torusPartDeriv a i x + torusPartDeriv b i x := by
  rw [torusPartDeriv_apply]
  exact ((hasDerivAt_torus_single ha i x 0).add (hasDerivAt_torus_single hb i x 0)).deriv.trans
    (by simp)

private lemma phaseDivX_const_smul (c : ℝ) (F : PhaseTorus → Vec2) (ξ : PhaseTorus) :
    phaseDivX (fun η ↦ c • F η) ξ = c * phaseDivX F ξ := by
  simp only [phaseDivX_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ torusPartDeriv_const_mul_left c _ i ξ.1

private lemma phaseDivX_add_eq {F G : PhaseTorus → Vec2} (ξ : PhaseTorus)
    (hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (F (y, ξ.2)).ofLp i))
    (hG : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (G (y, ξ.2)).ofLp i)) :
    phaseDivX (fun η ↦ F η + G η) ξ = phaseDivX F ξ + phaseDivX G ξ := by
  simp only [phaseDivX_apply]
  simpa only [spatialDiv_apply] using spatialDiv_add_eq hF hG ξ.1

/-! ### Part 2 (§2.1): Mean-field limit and local contact repulsion -/

/-- Mean-field factorization of the BBGKY interaction flux: under `F₂(ξ₁, ξ₂) = f(ξ₁) f(ξ₂)` and
`χ = 1 / N` (`N ≥ 1`), the BBGKY interaction flux equals
`((N - 1) / N * f ξ₁) • ∇_x (meanFieldPotential u f) ξ₁.1`. -/
theorem bbgkyInteractionFlux_meanField {N : ℕ} (hN : 1 ≤ N) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 1 u) {f : PhaseTorus → ℝ} (hf : Continuous f) (ξ₁ : PhaseTorus) :
    bbgkyInteractionFlux (1 / (N : ℝ)) N u (fun p ↦ f p.1 * f p.2) ξ₁ =
      (((N - 1 : ℝ) / (N : ℝ)) * f ξ₁) • spatialGrad (meanFieldPotential u f) ξ₁.1 := by
  have _ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hN)
  have hu1 : ContDiff ℝ 1 (torusLift u) := (isSmoothSpatial_iff 1 u).1 hu
  have hgrad_cont : Continuous (spatialGrad u) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by
        rw [show (fun a ↦ (spatialGrad u a).ofLp i) = torusPartDeriv u i from
          funext fun a ↦ spatialGrad_apply_coord u a i]
        exact continuous_torusPartDeriv hu1 i)
  have hint_prod : Integrable (fun ξ₂ : PhaseTorus ↦
      (f ξ₁ * f ξ₂) • spatialGrad u (ξ₁.1 - ξ₂.1)) volume :=
    ((continuous_const.mul hf).smul
      (hgrad_cont.comp (continuous_const.sub continuous_fst))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hρ_cont : Continuous (spaceDensity f) := continuous_spaceDensity hf
  rw [bbgkyInteractionFlux_apply]
  refine PiLp.ext fun i ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul,
    spatialGrad_apply_coord, meanFieldPotential_def_eq]
  have heval : (∫ ξ₂ : PhaseTorus, (f ξ₁ * f ξ₂) • spatialGrad u (ξ₁.1 - ξ₂.1)).ofLp i =
      ∫ ξ₂ : PhaseTorus, ((f ξ₁ * f ξ₂) • spatialGrad u (ξ₁.1 - ξ₂.1)).ofLp i :=
    ((ContinuousLinearMap.proj i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).integral_comp_comm
      hint_prod |>.symm
  rw [heval]
  have hpt : (fun ξ₂ : PhaseTorus ↦ ((f ξ₁ * f ξ₂) • spatialGrad u (ξ₁.1 - ξ₂.1)).ofLp i) =
      fun ξ₂ ↦ f ξ₁ * (f ξ₂ * torusPartDeriv u i (ξ₁.1 - ξ₂.1)) := funext fun ξ₂ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, spatialGrad_apply_coord]; ring
  have hinner_c : Continuous fun ξ₂ : PhaseTorus ↦ f ξ₂ * torusPartDeriv u i (ξ₁.1 - ξ₂.1) :=
    hf.mul ((continuous_torusPartDeriv hu1 i).comp (continuous_const.sub continuous_fst))
  rw [hpt, integral_const_mul, integral_phaseTorus_eq hinner_c]
  have hslice : (fun x₂ : SpatialTorus ↦
        ∫ θ₂ : AngleCircle, f (x₂, θ₂) * torusPartDeriv u i (ξ₁.1 - x₂)) =
      fun x₂ ↦ torusPartDeriv u i (ξ₁.1 - x₂) * spaceDensity f x₂ := funext fun x₂ ↦ by
    rw [integral_mul_const, spaceDensity_apply, mul_comm]
  rw [hslice, ← torusConv_apply (torusPartDeriv u i) (spaceDensity f) ξ₁.1,
    ← torusPartDeriv_torusConv hu hρ_cont i ξ₁.1]
  ring
  where
    meanFieldPotential_def_eq : meanFieldPotential u f = torusConv u (spaceDensity f) :=
      funext (meanFieldPotential_apply u f)

/-- Spatial divergence of the mean-field BBGKY interaction flux for `N ≥ 1` scales
`phaseDivX (fun η ↦ f η • ∇_x 𝒰(f)(η.1))` by `(N - 1) / N`. -/
theorem phaseDivX_bbgkyInteractionFlux_meanField {N : ℕ} (hN : 1 ≤ N) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 1 u) {f : PhaseTorus → ℝ} (hf : Continuous f) (ξ₁ : PhaseTorus) :
    phaseDivX (bbgkyInteractionFlux (1 / (N : ℝ)) N u (fun p ↦ f p.1 * f p.2)) ξ₁ =
      ((N - 1 : ℝ) / (N : ℝ)) *
        phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ₁ := by
  have hflux : (bbgkyInteractionFlux (1 / (N : ℝ)) N u (fun p ↦ f p.1 * f p.2)) =
      fun η ↦ ((N - 1 : ℝ) / (N : ℝ)) • (f η • spatialGrad (meanFieldPotential u f) η.1) :=
    funext fun η ↦ by rw [bbgkyInteractionFlux_meanField hN hu hf η, smul_smul]
  rw [hflux, phaseDivX_const_smul]

/-- Mean-field limit of the BBGKY right-hand side as `N → ∞`: with `χ(N) = 1 / N` and
`F₂(ξ₁, ξ₂) = f(ξ₁) f(ξ₂)`, the right-hand side converges pointwise to `unrescaledModel1RHS`. -/
theorem tendsto_bbgky_meanField_rhs (v₀ DT DR : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (ξ₁ : PhaseTorus) :
    Tendsto (fun N : ℕ ↦
        -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ₁ +
          DT * phaseLaplacianX f ξ₁ +
          DR * phaseLaplacianTheta f ξ₁ +
          phaseDivX (bbgkyInteractionFlux (1 / (N : ℝ)) N u (fun p ↦ f p.1 * f p.2)) ξ₁)
      atTop (𝓝 (unrescaledModel1RHS v₀ DT DR u f ξ₁)) := by
  have hu1 : IsSmoothSpatial 1 u := hu.of_le one_le_two
  have hf_cont : Continuous f := (hf.of_le one_le_two).continuous
  let C₀ : ℝ :=
    -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ₁ +
      DT * phaseLaplacianX f ξ₁ + DR * phaseLaplacianTheta f ξ₁
  let D₀ : ℝ := phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ₁
  have hcoeff : Tendsto (fun N : ℕ ↦ ((N - 1 : ℝ) / (N : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine h1.congr' (eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hN)
    field_simp [hN0]
  have hlim : Tendsto (fun N : ℕ ↦ C₀ + ((N - 1 : ℝ) / (N : ℝ)) * D₀) atTop
      (𝓝 (unrescaledModel1RHS v₀ DT DR u f ξ₁)) := by
    rw [unrescaledModel1RHS_apply]
    simpa only [one_mul] using tendsto_const_nhds.add (hcoeff.mul_const D₀)
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
  dsimp only [C₀, D₀]
  rw [phaseDivX_bbgkyInteractionFlux_meanField hN hu1 hf_cont ξ₁]

private lemma integral_fin_prod_phaseTorus : ∀ (m : ℕ) {g : PhaseTorus → ℝ}, Continuous g →
    (∫ η : Fin m → PhaseTorus, ∏ i : Fin m, g (η i)) = (∫ ξ : PhaseTorus, g ξ) ^ m
  | 0, g, _ => by
    have hvol : (volume : Measure (Fin 0 → PhaseTorus)).real univ = 1 := by
      rw [Measure.real_def, volume_pi, Measure.pi_empty_univ]; simp
    rw [integral_unique, hvol, one_smul]
    simp
  | m + 1, g, hg => by
    rw [← (volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ PhaseTorus) 0).symm.integral_comp']
    have hpt : (fun p : PhaseTorus × (Fin m → PhaseTorus) ↦
          ∏ i : Fin (m + 1), g ((MeasurableEquiv.piFinSuccAbove
            (fun _ ↦ PhaseTorus) 0).symm p i)) =
        fun p ↦ g p.1 * ∏ j : Fin m, g (p.2 j) := funext fun p ↦ by
      have hcons : (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ PhaseTorus) 0).symm p = Fin.cons p.1 p.2 := by
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero]; rfl
      rw [hcons, Fin.prod_univ_succ]
      simp
    rw [hpt, Measure.volume_eq_prod,
      integral_prod_mul g (fun η : Fin m → PhaseTorus ↦ ∏ j : Fin m, g (η j)),
      integral_fin_prod_phaseTorus m hg, pow_succ']

/-- Exact BBGKY reduction of the `(k + 2)`-particle Fokker–Planck operator at a product state
`F(ξ) = ∏ i, f(ξ i)` (`∫_Υ f = 1`) with mean-field coupling `χ = 1 / (k + 2)`. -/
theorem integral_nParticleFokkerPlanckRHS_prod (v₀ DT DR : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (hf_mass : (∫ ξ : PhaseTorus, f ξ) = 1)
    (k : ℕ) (ξ₁ : PhaseTorus) :
    (∫ η : Fin (k + 1) → PhaseTorus,
        nParticleFokkerPlanckRHS v₀ DT DR (1 / ((k + 2 : ℕ) : ℝ)) u
          (fun ξ : Fin (k + 2) → PhaseTorus ↦ ∏ i, f (ξ i)) (Fin.cons ξ₁ η)) =
      -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ₁ +
        DT * phaseLaplacianX f ξ₁ + DR * phaseLaplacianTheta f ξ₁ +
        phaseDivX (bbgkyInteractionFlux (1 / ((k + 2 : ℕ) : ℝ)) (k + 2) u
          (fun p ↦ f p.1 * f p.2)) ξ₁ := by
  let F : (Fin (k + 2) → PhaseTorus) → ℝ := fun ξ ↦ ∏ i, f (ξ i)
  have hf_cd : ContDiff ℝ 2 (phaseLift f) := (isSmoothPhase_iff 2 f).1 hf
  have hF_cd : IsSmoothNParticle 2 F := by
    rw [isSmoothNParticle_iff]
    have hl : nParticleLift F = fun q : Fin (k + 2) → (Fin 2 → ℝ) × ℝ ↦
        ∏ i : Fin (k + 2), phaseLift f (q i) :=
      funext fun q ↦ by simp [F, nParticleLift_apply, phaseLift_apply]
    rw [hl]
    exact contDiff_prod fun i _ ↦ hf_cd.comp (contDiff_apply ℝ _ i)
  have hF_symm : ∀ (σ : Equiv.Perm (Fin (k + 2))) (ξ : Fin (k + 2) → PhaseTorus),
      F (ξ ∘ σ) = F ξ := fun σ ξ ↦ Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  have hf_cont : Continuous f := hf.continuous
  have hmarg1 : (fun p : PhaseTorus ↦ ∫ η : Fin (k + 1) → PhaseTorus, F (Fin.cons p η)) = f :=
    funext fun p ↦ by
      have hpt : (fun η : Fin (k + 1) → PhaseTorus ↦ F (Fin.cons p η)) =
          fun η ↦ f p * ∏ i : Fin (k + 1), f (η i) := funext fun η ↦ by
        dsimp only [F]; rw [Fin.prod_univ_succ]; simp
      rw [hpt, integral_const_mul, integral_fin_prod_phaseTorus (k + 1) hf_cont, hf_mass, one_pow,
        mul_one]
  have hmarg2 : (fun q : PhaseTorus × PhaseTorus ↦
        ∫ ζ : Fin k → PhaseTorus, F (Fin.cons q.1 (Fin.cons q.2 ζ))) =
      fun q ↦ f q.1 * f q.2 := funext fun q ↦ by
    have hpt : (fun ζ : Fin k → PhaseTorus ↦ F (Fin.cons q.1 (Fin.cons q.2 ζ))) =
        fun ζ ↦ (f q.1 * f q.2) * ∏ i : Fin k, f (ζ i) := funext fun ζ ↦ by
      dsimp only [F]; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.prod_univ_succ]; simp [mul_assoc]
    rw [hpt, integral_const_mul, integral_fin_prod_phaseTorus k hf_cont, hf_mass, one_pow, mul_one]
  have hmarg1' : ∀ p : PhaseTorus, (∫ η : Fin (k + 1) → PhaseTorus, F (Fin.cons p η)) = f p :=
    fun p ↦ congrFun hmarg1 p
  have hmarg2' : ∀ q : PhaseTorus × PhaseTorus,
      (∫ ζ : Fin k → PhaseTorus, F (Fin.cons q.1 (Fin.cons q.2 ζ))) = f q.1 * f q.2 :=
    fun q ↦ congrFun hmarg2 q
  have hbb := integral_nParticleFokkerPlanckRHS_eq_bbgky v₀ DT DR (1 / ((k + 2 : ℕ) : ℝ))
    hu hu_even hF_cd hF_symm ξ₁
  dsimp only [F] at hbb hmarg1' hmarg2'
  simp_rw [hmarg1', hmarg2'] at hbb
  exact hbb

/-- Convergence of the BBGKY-reduced `(k + 2)`-particle Fokker–Planck operator at a product state
`∏ i, f(ξ i)` (`∫_Υ f = 1`) to `unrescaledModel1RHS` as `k → ∞`. -/
theorem tendsto_nParticleFokkerPlanckRHS_prod (v₀ DT DR : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (hf_mass : (∫ ξ : PhaseTorus, f ξ) = 1)
    (ξ₁ : PhaseTorus) :
    Tendsto (fun k : ℕ ↦
        ∫ η : Fin (k + 1) → PhaseTorus,
          nParticleFokkerPlanckRHS v₀ DT DR (1 / ((k + 2 : ℕ) : ℝ)) u
            (fun ξ : Fin (k + 2) → PhaseTorus ↦ ∏ i, f (ξ i)) (Fin.cons ξ₁ η))
      atTop (𝓝 (unrescaledModel1RHS v₀ DT DR u f ξ₁)) := by
  have hlim := (tendsto_bbgky_meanField_rhs v₀ DT DR hu hf ξ₁).comp (tendsto_add_atTop_nat 2)
  refine hlim.congr fun k ↦ ?_
  exact (integral_nParticleFokkerPlanckRHS_prod v₀ DT DR hu hu_even hf hf_mass k ξ₁).symm

/-- Local contact-limit repulsion identity and nonnegativity (Eq. `\label{nonlinear-term_mfa}`):
when `𝒰(g) = c ρ_g` with `c ≥ 0`, `∫_Υ ⟨∇_x g, ∇_x (c ρ_g)⟩ dξ = c ∫_Ω ‖∇_x ρ_g‖² dx ≥ 0`. -/
theorem integral_inner_spatialGrad_const_mul {g : PhaseTorus → ℝ} (hg : IsSmoothPhase 1 g)
    {c : ℝ} (hc : 0 ≤ c) :
    (∫ ξ : PhaseTorus,
        ⟪phaseGradX g ξ, spatialGrad (fun x ↦ c * spaceDensity g x) ξ.1⟫) =
        c * ∫ x : SpatialTorus, ‖spatialGrad (spaceDensity g) x‖ ^ 2 ∧
      0 ≤ ∫ ξ : PhaseTorus,
        ⟪phaseGradX g ξ, spatialGrad (fun x ↦ c * spaceDensity g x) ξ.1⟫ := by
  have hu1 : (∫ _ : SpatialTorus, (1 : ℝ)) = 1 := by
    rw [integral_const, volume_real_spatialTorus_univ, smul_eq_mul, mul_one]
  have h1 : (0 : ℝ) ≤ ∫ y : SpatialTorus, (1 : ℝ) := by rw [hu1]; exact zero_le_one
  have hloc := local_limit_repulsive_integral (f := g) (u := fun _ : SpatialTorus ↦ (1 : ℝ))
    hg hc h1
  simp only [hu1, mul_one] at hloc
  exact ⟨hloc.1.trans hloc.2.1, (hloc.1.trans hloc.2.1).symm ▸ hloc.2.2⟩

/-- Direct contact-limit specialization of `local_limit_repulsive_integral` with `c = ∫_Ω u ≥ 0`. -/
theorem integral_inner_spatialGrad_localContact {g : PhaseTorus → ℝ} (hg : IsSmoothPhase 1 g)
    {u : SpatialTorus → ℝ} (hu : 0 ≤ ∫ y : SpatialTorus, u y) :
    0 ≤ ∫ ξ : PhaseTorus,
      ⟪phaseGradX g ξ, spatialGrad (fun x ↦ (∫ y : SpatialTorus, u y) * spaceDensity g x) ξ.1⟫ := by
  have hloc := local_limit_repulsive_integral (f := g) (u := u) (c := 1) hg zero_le_one hu
  simp only [one_mul] at hloc
  rw [hloc.1, hloc.2.1]
  exact hloc.2.2

/-! ### Part 3 (§2.2 & Appendix A.1): Polar gradient, orthogonal projection, and Model 2 -/

/-- Orthogonal unit orientation vector `e_⊥(θ) = (-sin θ, cos θ)` on `AngleCircle`. -/
def perpOrientationVec (θ : AngleCircle) : Vec2 :=
  WithLp.toLp 2 ![-(orientationVec θ).ofLp 1, (orientationVec θ).ofLp 0]

theorem perpOrientationVec_def (θ : AngleCircle) :
    perpOrientationVec θ =
      WithLp.toLp 2 ![-(orientationVec θ).ofLp 1, (orientationVec θ).ofLp 0] := by
  rfl

@[simp, grind =]
theorem perpOrientationVec_apply_zero (θ : AngleCircle) :
    (perpOrientationVec θ).ofLp 0 = -(orientationVec θ).ofLp 1 := by
  rfl

@[simp, grind =]
theorem perpOrientationVec_apply_one (θ : AngleCircle) :
    (perpOrientationVec θ).ofLp 1 = (orientationVec θ).ofLp 0 := by
  rfl

/-- First coordinate of `perpOrientationVec (s : AngleCircle)` is `-sin s`. -/
theorem perpOrientationVec_coe_zero (s : ℝ) :
    (perpOrientationVec (s : AngleCircle)).ofLp 0 = -Real.sin s := by
  simp

/-- Second coordinate of `perpOrientationVec (s : AngleCircle)` is `cos s`. -/
theorem perpOrientationVec_coe_one (s : ℝ) :
    (perpOrientationVec (s : AngleCircle)).ofLp 1 = Real.cos s := by
  simp

/-- `perpOrientationVec θ` has unit Euclidean norm for every `θ : AngleCircle`. -/
@[simp]
theorem norm_perpOrientationVec (θ : AngleCircle) : ‖perpOrientationVec θ‖ = 1 := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, perpOrientationVec_coe_zero,
    perpOrientationVec_coe_one]
  simp [Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]

/-- Exact orthogonality `⟨e(θ), e_⊥(θ)⟩ = 0` for every `θ : AngleCircle`. -/
@[simp]
theorem inner_orientationVec_perpOrientationVec (θ : AngleCircle) :
    ⟪orientationVec θ, perpOrientationVec θ⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, perpOrientationVec_apply_zero,
    perpOrientationVec_apply_one]
  ring

/-- Inner product `⟨e(θ₁ - θ̃), e(θ₁)⟩ = cos(θ̃)` in relative polar coordinates. -/
theorem inner_orientationVec_sub (θ₁ : AngleCircle) (θt : ℝ) :
    ⟪orientationVec (θ₁ - (θt : AngleCircle)), orientationVec θ₁⟫ = Real.cos θt := by
  obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
  rw [← AddCircle.coe_sub (2 * Real.pi) s₁ θt, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, orientationVec_coe_zero,
    orientationVec_coe_one, Real.cos_sub, Real.sin_sub]
  calc Real.cos s₁ * (Real.cos s₁ * Real.cos θt + Real.sin s₁ * Real.sin θt) +
        Real.sin s₁ * (Real.sin s₁ * Real.cos θt - Real.cos s₁ * Real.sin θt)
      = (Real.cos s₁ ^ 2 + Real.sin s₁ ^ 2) * Real.cos θt := by ring
    _ = Real.cos θt := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- Perpendicular projection `⟨e(θ₁ - θ̃), e_⊥(θ₁)⟩ = -sin(θ̃)` in relative polar coordinates. -/
theorem inner_orientationVec_sub_perp (θ₁ : AngleCircle) (θt : ℝ) :
    ⟪orientationVec (θ₁ - (θt : AngleCircle)), perpOrientationVec θ₁⟫ = -Real.sin θt := by
  obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
  rw [← AddCircle.coe_sub (2 * Real.pi) s₁ θt, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, orientationVec_coe_zero,
    orientationVec_coe_one, perpOrientationVec_coe_zero, perpOrientationVec_coe_one,
    Real.cos_sub, Real.sin_sub]
  calc -Real.sin s₁ * (Real.cos s₁ * Real.cos θt + Real.sin s₁ * Real.sin θt) +
        Real.cos s₁ * (Real.sin s₁ * Real.cos θt - Real.cos s₁ * Real.sin θt)
      = -(Real.cos s₁ ^ 2 + Real.sin s₁ ^ 2) * Real.sin θt := by ring
    _ = -Real.sin θt := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Exact orthonormal basis decomposition `e(θ₁ - θ̃) = cos(θ̃) e(θ₁) - sin(θ̃) e_⊥(θ₁)`. -/
theorem orientationVec_orth_decomp (θ₁ : AngleCircle) (θt : ℝ) :
    orientationVec (θ₁ - (θt : AngleCircle)) =
      Real.cos θt • orientationVec θ₁ - Real.sin θt • perpOrientationVec θ₁ := by
  obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
  rw [← AddCircle.coe_sub (2 * Real.pi) s₁ θt]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, orientationVec_coe_zero,
      perpOrientationVec_coe_zero, Real.cos_sub]
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, orientationVec_coe_one,
      perpOrientationVec_coe_one, Real.sin_sub]
    ring

/-- Fréchet derivative of a scaled radial pair potential `y ↦ u(‖y - x₂‖ / ε)` at
`x₁` when `x₂ = x₁ + r̃ e(θ₁ - θ̃)` with `r̃ > 0` and `ε > 0`. -/
theorem hasFDerivAt_radial_polar_potential {u : ℝ → ℝ} {u' r_tilde ε : ℝ}
    (hr : 0 < r_tilde) (hε : 0 < ε) (hu : HasDerivAt u u' (r_tilde / ε))
    {x₁ x₂ : Vec2} {θ₁ θt : AngleCircle}
    (hx₂ : x₂ = x₁ + r_tilde • orientationVec (θ₁ - θt)) :
    HasFDerivAt (fun y : Vec2 ↦ u (‖y - x₂‖ / ε))
      ((-(u' / ε)) • innerSL ℝ (orientationVec (θ₁ - θt))) x₁ := by
  have hdiff : x₁ - x₂ = -(r_tilde • orientationVec (θ₁ - θt)) := by rw [hx₂]; abel
  have hnorm : ‖x₁ - x₂‖ = r_tilde := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_orientationVec, mul_one]
  have hxne : x₁ - x₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
  have hnr : HasFDerivAt (fun y : Vec2 ↦ ‖y - x₂‖)
      (‖x₁ - x₂‖⁻¹ • innerSL ℝ (x₁ - x₂)) x₁ :=
    (((TauCeti.hasFDerivAt_norm_of_ne hxne).comp x₁
      ((hasFDerivAt_id x₁).sub_const x₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.comp_id _)
  have nr_eq : ‖x₁ - x₂‖⁻¹ • innerSL ℝ (x₁ - x₂) =
      (-1 : ℝ) • innerSL ℝ (orientationVec (θ₁ - θt)) := by
    rw [hnorm, hdiff, map_neg, map_smul, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', neg_smul]
  have hnr' : HasFDerivAt (fun y : Vec2 ↦ ‖y - x₂‖)
      ((-1 : ℝ) • innerSL ℝ (orientationVec (θ₁ - θt))) x₁ :=
    nr_eq ▸ hnr
  have hdiv : HasFDerivAt (fun y : Vec2 ↦ ‖y - x₂‖ / ε)
      ((-(ε⁻¹)) • innerSL ℝ (orientationVec (θ₁ - θt))) x₁ := by
    refine (((hasDerivAt_id (‖x₁ - x₂‖)).div_const ε).comp_hasFDerivAt x₁ hnr').congr_fderiv ?_
    rw [div_eq_mul_inv, one_mul, smul_smul]; ring_nf
  refine (hu.comp_hasFDerivAt_of_eq x₁ hdiv (by rw [hnorm])).congr_fderiv ?_
  rw [smul_smul]
  have hε0 : ε ≠ 0 := hε.ne'
  congr 1; field_simp [hε0]

/-- Exact gradient of a scaled radial pair potential in relative polar coordinates:
`∇_{x₁} u(‖x₁ - x₂‖ / ε) = -(u'(r̃ / ε) / ε) e(θ₁ - θ̃)` when `x₂ = x₁ + r̃ e(θ₁ - θ̃)`. -/
theorem gradient_radial_polar_potential {u : ℝ → ℝ} {u' r_tilde ε : ℝ}
    (hr : 0 < r_tilde) (hε : 0 < ε) (hu : HasDerivAt u u' (r_tilde / ε))
    {x₁ x₂ : Vec2} {θ₁ θt : AngleCircle}
    (hx₂ : x₂ = x₁ + r_tilde • orientationVec (θ₁ - θt)) :
    gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ =
      -(u' / ε) • orientationVec (θ₁ - θt) := by
  have hfd := hasFDerivAt_radial_polar_potential hr hε hu hx₂
  have hgrad : HasGradientAt (fun y : Vec2 ↦ u (‖y - x₂‖ / ε))
      (-(u' / ε) • orientationVec (θ₁ - θt)) x₁ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_
    ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial]
    simp
  exact hgrad.gradient

/-- Projection of the radial interaction force onto `e(θ₁)` in `\label{Ge}`:
`⟨∇_{x₁} u(‖x₁ - x₂‖ / ε), e(θ₁)⟩ = -(u'(r̃ / ε) / ε) cos(θ̃)`. -/
theorem inner_radial_polar_force_orientationVec {u : ℝ → ℝ} {u' r_tilde ε : ℝ}
    (hr : 0 < r_tilde) (hε : 0 < ε) (hu : HasDerivAt u u' (r_tilde / ε))
    {x₁ x₂ : Vec2} {θ₁ : AngleCircle} {θt : ℝ}
    (hx₂ : x₂ = x₁ + r_tilde • orientationVec (θ₁ - (θt : AngleCircle))) :
    ⟪gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁, orientationVec θ₁⟫ =
      -(u' / ε) * Real.cos θt := by
  rw [gradient_radial_polar_potential hr hε hu hx₂, inner_smul_left, conj_trivial,
    inner_orientationVec_sub]

/-- Refutation of the printed formula `-u'(r̃ / ε) e(θ₁ - θ̃)` in Appendix A.1 (`p1_arxivF.tex`,
line 959): whenever `ε ≠ 1` and `u'(r̃ / ε) ≠ 0`, the true gradient differs from `-u' • e`. -/
theorem radial_polar_potential_grad_ne_paper {u : ℝ → ℝ} {u' r_tilde ε : ℝ}
    (hr : 0 < r_tilde) (hε : 0 < ε) (hε1 : ε ≠ 1) (hu' : u' ≠ 0)
    (hu : HasDerivAt u u' (r_tilde / ε)) {x₁ x₂ : Vec2} {θ₁ θt : AngleCircle}
    (hx₂ : x₂ = x₁ + r_tilde • orientationVec (θ₁ - θt)) :
    gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ ≠ -u' • orientationVec (θ₁ - θt) := by
  rw [gradient_radial_polar_potential hr hε hu hx₂]
  intro h
  have hnorm := congrArg norm h
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, norm_orientationVec, mul_one, abs_div,
    abs_of_pos hε] at hnorm
  have hpos : 0 < |u'| := abs_pos.2 hu'
  have hdiv : |u'| / ε = |u'| := hnorm
  field_simp [hε.ne'] at hdiv
  exact hε1 hdiv.symm

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-x)) x :=
  (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

/-- Concrete radial witness `u(r) = exp(-r)` refuting the printed polar gradient formula
`-u'(r̃ / ε) e(θ₁ - θ̃)` whenever `ε > 0` and `ε ≠ 1`, verifying `HasDerivAt`, the exact
gradient, and strict inequality with the printed formula missing `1 / ε`. -/
theorem exp_neg_radial_polar_potential_grad_ne_paper {r_tilde ε : ℝ}
    (hr : 0 < r_tilde) (hε : 0 < ε) (hε1 : ε ≠ 1)
    {x₁ x₂ : Vec2} {θ₁ θt : AngleCircle}
    (hx₂ : x₂ = x₁ + r_tilde • orientationVec (θ₁ - θt)) :
    let u : ℝ → ℝ := fun r ↦ Real.exp (-r)
    let u' : ℝ := -Real.exp (-(r_tilde / ε))
    HasDerivAt u u' (r_tilde / ε) ∧
      gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ =
        (-(u' / ε)) • orientationVec (θ₁ - θt) ∧
      gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ ≠
        -u' • orientationVec (θ₁ - θt) := by
  intro u u'
  have hu : HasDerivAt u u' (r_tilde / ε) := hasDerivAt_exp_neg (r_tilde / ε)
  have hu' : u' ≠ 0 := neg_ne_zero.2 (Real.exp_pos _).ne'
  exact ⟨hu, gradient_radial_polar_potential hr hε hu hx₂,
    radial_polar_potential_grad_ne_paper hr hε hε1 hu' hu hx₂⟩

/-- Unconditional concrete instantiation of `exp_neg_radial_polar_potential_grad_ne_paper`
at `r̃ = 1`, `ε = 2`, `x₁ = 0`, `θ₁ = 0`, `θ̃ = 0`. -/
theorem exists_exp_neg_radial_polar_potential_grad_ne_paper :
    ∃ (r_tilde ε : ℝ) (x₁ x₂ : Vec2) (θ₁ θt : AngleCircle),
      0 < r_tilde ∧ 0 < ε ∧ ε ≠ 1 ∧
      x₂ = x₁ + r_tilde • orientationVec (θ₁ - θt) ∧
      HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-(r_tilde / ε))) (r_tilde / ε) ∧
      gradient (fun y : Vec2 ↦ Real.exp (-(‖y - x₂‖ / ε))) x₁ ≠
        Real.exp (-(r_tilde / ε)) • orientationVec (θ₁ - θt) := by
  refine ⟨1, 2, 0, 0 + (1 : ℝ) • orientationVec ((0 : AngleCircle) - 0), 0, 0,
    one_pos, two_pos, by norm_num, rfl, ?_⟩
  have h := exp_neg_radial_polar_potential_grad_ne_paper
    (r_tilde := 1) (ε := 2) one_pos two_pos (by norm_num)
    (x₁ := 0) (x₂ := 0 + (1 : ℝ) • orientationVec ((0 : AngleCircle) - 0))
    (θ₁ := 0) (θt := 0) rfl
  refine ⟨h.1, ?_⟩
  simpa only [neg_neg] using h.2.2

/-- Refutation of the sign-flipped integrand `+u'(r̃ / ε) e(θ₁ - θ̃)` in Appendix A.1: for every
`ε > 0` (including `ε = 1`), `r̃ > 0`, and differentiable `u` with
`u'(r̃ / ε) ≠ 0`, the exact spatial gradient `(-(1 / ε) * u') • e(θ₁ - θ̃)` is strictly
unequal to `u' • e(θ₁ - θ̃)`. -/
theorem radial_polar_potential_grad_dropped_neg_ne_paper {u : ℝ → ℝ} {u' r_tilde ε : ℝ}
    (hr : 0 < r_tilde) (hε : 0 < ε) (hu' : u' ≠ 0)
    (hu : HasDerivAt u u' (r_tilde / ε)) {x₁ x₂ : Vec2} {θ₁ θt : AngleCircle}
    (hx₂ : x₂ = x₁ + r_tilde • orientationVec (θ₁ - θt)) :
    gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ =
      (-(1 / ε) * u') • orientationVec (θ₁ - θt) ∧
    gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ ≠ u' • orientationVec (θ₁ - θt) := by
  have hgrad : gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ =
      (-(1 / ε) * u') • orientationVec (θ₁ - θt) := by
    rw [gradient_radial_polar_potential hr hε hu hx₂]
    congr 1; ring
  refine ⟨hgrad, ?_⟩
  intro heq
  rw [hgrad] at heq
  have hinner := congrArg (fun v : Vec2 ↦ ⟪v, orientationVec (θ₁ - θt)⟫) heq
  simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_orientationVec,
    one_pow, mul_one] at hinner
  have hmul : u' * (ε + 1) = 0 := by
    have hε0 : ε ≠ 0 := hε.ne'
    calc u' * (ε + 1) = ε * (u' - -(1 / ε) * u') := by field_simp [hε0]; ring
      _ = ε * (u' - u') := by rw [hinner]
      _ = 0 := by ring
  have hpos : (0 : ℝ) < ε + 1 := by linarith
  rcases mul_eq_zero.1 hmul with h0 | h0
  · exact hu' h0
  · linarith

/-- Concrete `u(r) = exp(-r)` witness refuting the sign-flipped `\label{Ge}` integrand
`+u'(r̃ / ε) e(θ₁ - θ̃)` for all `ε > 0` (including `ε = 1`). -/
theorem exp_neg_radial_polar_potential_grad_dropped_neg_ne_paper {r_tilde ε : ℝ}
    (hr : 0 < r_tilde) (hε : 0 < ε) {x₁ x₂ : Vec2} {θ₁ θt : AngleCircle}
    (hx₂ : x₂ = x₁ + r_tilde • orientationVec (θ₁ - θt)) :
    let u : ℝ → ℝ := fun r ↦ Real.exp (-r)
    let u' : ℝ := -Real.exp (-(r_tilde / ε))
    HasDerivAt u u' (r_tilde / ε) ∧
      gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ =
        (-(1 / ε) * u') • orientationVec (θ₁ - θt) ∧
      gradient (fun y : Vec2 ↦ u (‖y - x₂‖ / ε)) x₁ ≠ u' • orientationVec (θ₁ - θt) := by
  intro u u'
  have hu : HasDerivAt u u' (r_tilde / ε) := hasDerivAt_exp_neg (r_tilde / ε)
  have hu' : u' ≠ 0 := neg_ne_zero.2 (Real.exp_pos _).ne'
  have hdrop := radial_polar_potential_grad_dropped_neg_ne_paper hr hε hu' hu hx₂
  exact ⟨hu, hdrop.1, hdrop.2⟩

/-- Unconditional concrete `ε = 1`, `u(r) = exp(-r)` witness proving the sign discrepancy in
`\label{Ge}` persists even when `ε = 1` (where the omitted `1 / ε` factor equals `1`). -/
theorem exists_exp_neg_radial_polar_potential_grad_dropped_neg_eps_one :
    ∃ (r_tilde : ℝ) (x₁ x₂ : Vec2) (θ₁ θt : AngleCircle),
      0 < r_tilde ∧
      x₂ = x₁ + r_tilde • orientationVec (θ₁ - θt) ∧
      HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-r_tilde)) r_tilde ∧
      gradient (fun y : Vec2 ↦ Real.exp (-‖y - x₂‖)) x₁ =
        Real.exp (-r_tilde) • orientationVec (θ₁ - θt) ∧
      gradient (fun y : Vec2 ↦ Real.exp (-‖y - x₂‖)) x₁ ≠
        (-Real.exp (-r_tilde)) • orientationVec (θ₁ - θt) := by
  refine ⟨1, 0, 0 + (1 : ℝ) • orientationVec ((0 : AngleCircle) - 0), 0, 0,
    one_pos, rfl, ?_⟩
  have h := exp_neg_radial_polar_potential_grad_dropped_neg_ne_paper
    (r_tilde := 1) (ε := 1) one_pos one_pos
    (x₁ := 0) (x₂ := 0 + (1 : ℝ) • orientationVec ((0 : AngleCircle) - 0))
    (θ₁ := 0) (θt := 0) rfl
  simpa only [div_one, one_div, inv_one, neg_mul, one_mul, neg_neg] using h

/-- Leading-order advection vanishing equivalence from Appendix A.1:
`∇_x · (f e(θ)) = 0 ↔ ⟨e(θ), ∇_x f⟩ = 0`. -/
theorem phaseDivX_smul_orientationVec_eq_zero_iff (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    phaseDivX (fun η ↦ f η • orientationVec η.2) ξ = 0 ↔
      ⟪orientationVec ξ.2, phaseGradX f ξ⟫ = 0 := by
  rw [phaseDivX_smul_orientationVec, real_inner_comm]

/-- General orthogonal-projection identity for any unit vector `e : Vec2` (`‖e‖ = 1`):
`⟨v - ⟨e, v⟩ e, G_e e + G_‖ v⟩ = G_‖ (‖v‖² - ⟨e, v⟩²)`. -/
theorem inner_proj_perp_unit {e : Vec2} (he : ‖e‖ = 1) (v : Vec2) (G_e G_par : ℝ) :
    ⟪v - ⟪e, v⟫ • e, G_e • e + G_par • v⟫ = G_par * (‖v‖ ^ 2 - ⟪e, v⟫ ^ 2) := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_left, inner_sub_left,
    inner_smul_left, inner_smul_left, conj_trivial, hee, real_inner_self_eq_norm_sq,
    real_inner_comm v e]
  ring

/-- Parallel coefficient projection along `e(θ)`: when `G = G_e e(θ) + δG` with
`⟨e(θ), δG⟩ = 0`, taking the inner product with `e(θ)` recovers `G_e`. -/
theorem phenom_parallel_e_coeff_eq (θ : AngleCircle) (G_e : ℝ) {δG G : Vec2}
    (hG : G = G_e • orientationVec θ + δG) (hperp : ⟪orientationVec θ, δG⟫ = 0) :
    ⟪orientationVec θ, G⟫ = G_e := by
  rw [hG, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_orientationVec,
    one_pow, hperp, mul_one, add_zero]

/-- Phenomenological parallel-diffusivity projection formula: for
`G = G_e e(θ) + G_‖ ∇_x f` with `⟨e(θ), ∇_x f⟩ = 0` and `∇_x f ≠ 0`,
`⟨∇_x f - ⟨e(θ), ∇_x f⟩ e(θ), G⟩ / ‖∇_x f‖² = G_‖`. -/
theorem phenom_parallel_coeff_eq (f : PhaseTorus → ℝ) (ξ : PhaseTorus) (G_e G_par : ℝ)
    {G : Vec2} (hG : G = G_e • orientationVec ξ.2 + G_par • phaseGradX f ξ)
    (horth : ⟪orientationVec ξ.2, phaseGradX f ξ⟫ = 0) (hgrad : phaseGradX f ξ ≠ 0) :
    ⟪phaseGradX f ξ - ⟪orientationVec ξ.2, phaseGradX f ξ⟫ • orientationVec ξ.2, G⟫ /
        ‖phaseGradX f ξ‖ ^ 2 = G_par := by
  rw [hG, inner_proj_perp_unit (norm_orientationVec ξ.2) (phaseGradX f ξ) G_e G_par, horth]
  have hnorm_sq : ‖phaseGradX f ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hgrad)
  simp [hnorm_sq]

private lemma toCircle_unit_im_coe_phenom (r : ℝ) :
    (AddCircle.toCircle (r : UnitAddCircle) : ℂ).im = Real.sin (2 * Real.pi * r) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := r)
  rw [fourier_one] at h
  rw [h]
  have heq : (2 * Real.pi * Complex.I * (1 : ℤ) * (r : ℂ) / ((1 : ℝ) : ℂ)) =
      ↑(2 * Real.pi * r) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_im]

private lemma integral_unitAddCircle_im_eq_zero :
    (∫ y : UnitAddCircle, (AddCircle.toCircle y : ℂ).im) = 0 := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  have hpt : (fun s : ℝ ↦ (AddCircle.toCircle (s : UnitAddCircle) : ℂ).im) =
      fun s ↦ Real.sin (2 * Real.pi * s) := funext toCircle_unit_im_coe_phenom
  rw [hpt]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Real.cos (2 * Real.pi * t) / (2 * Real.pi))
        (Real.sin (2 * Real.pi * s)) s := fun s _ ↦ by
    have h1 := ((Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul (2 * Real.pi))).neg.div_const (2 * Real.pi)
    refine h1.congr_deriv ?_
    field_simp [Real.two_pi_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [Real.cos_two_pi]

private lemma integral_r_mul_exp_neg_three :
    (∫ r : ℝ in Ioi (0 : ℝ), r * Real.exp (-3 * r)) = 1 / 9 := by
  let F : ℝ → ℝ := fun r ↦ -((3 * r + 1) / 9) * Real.exp (-3 * r)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r * Real.exp (-3 * r)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -((3 * t + 1) / 9)) (-(1 / 3 : ℝ)) r :=
      (((((hasDerivAt_id r).const_mul 3).add_const 1).div_const 9).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-3 * t)) (-3 * Real.exp (-3 * r)) r :=
      (((Real.hasDerivAt_exp (-3 * r)).comp r
        ((hasDerivAt_id r).const_mul (-3))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * Real.exp (-3 * r) := fun r hr ↦
    mul_nonneg hr.le (Real.exp_pos _).le
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r * Real.exp (-3 * r)) atTop (𝓝 0) := by
      have hsc : Tendsto (fun r : ℝ ↦ (3 * r) ^ 1 * Real.exp (-(3 * r))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
      have heq : (fun r : ℝ ↦ r * Real.exp (-3 * r)) =
          fun r ↦ (1 / 3 : ℝ) * ((3 * r) ^ 1 * Real.exp (-(3 * r))) := funext fun r ↦ by
        simp [pow_one]; ring
      rw [heq]
      simpa using hsc.const_mul (1 / 3 : ℝ)
    have h2 : Tendsto (fun r : ℝ ↦ Real.exp (-3 * r)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)))).congr (fun r ↦ by
          simp [neg_mul])
    have hF : F = fun r ↦ -(1 / 3 : ℝ) * (r * Real.exp (-3 * r)) -
        (1 / 9 : ℝ) * Real.exp (-3 * r) := funext fun r ↦ by
      dsimp only [F]; ring
    rw [hF]
    simpa using (h1.const_mul (-(1 / 3 : ℝ))).sub (h2.const_mul (1 / 9 : ℝ))
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint]
  dsimp only [F]
  norm_num

/-- Non-vacuity witness for `phenom_parallel_coeff_eq` and `phenom_parallel_e_coeff_eq`:
constructs an explicit smooth strictly positive probability density `f` on `PhaseTorus`,
phase point `ξ`, nontrivial purely repulsive radial potential `u(r) = exp(-r)`, positive
anisotropic pair correlation `g(r̃, θ̃) = exp(-r̃) (1 + ½ cos θ̃)`, scale `ε = 1 / 2`,
leading-order coefficient `G_e = ζ f(ξ) ρ(ξ.1) ≠ 0`, parallel diffusivity coefficient
`G_par ≠ 0`, and interaction vector `G = G_e e(ξ.2) + G_par ∇_x f(ξ)` satisfying every
hypothesis of `phenom_parallel_coeff_eq` simultaneously. -/
theorem exists_phenom_parallel_coeff_witness :
    ∃ (f : PhaseTorus → ℝ) (ξ : PhaseTorus) (u : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
      (ε ζ G_e G_par : ℝ) (G : Vec2),
      IsSmoothPhase ⊤ f ∧
      (∀ η, 0 < f η) ∧
      (∫ η : PhaseTorus, f η) = 1 ∧
      0 < ε ∧ ε ≠ 1 ∧
      (∀ r, 0 < u r ∧ deriv u r < 0) ∧
      (∃ r₁ r₂, u r₁ ≠ u r₂) ∧
      (∀ r θ, 0 < g r θ) ∧
      (∃ r₁ r₂ θ₁ θ₂, g r₁ θ₁ ≠ g r₂ θ₂) ∧
      ζ = ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g r θ * (-(1 / ε) * deriv u (r / ε)) * Real.cos θ * r ∧
      0 < ζ ∧
      G_e = ζ * f ξ * spaceDensity f ξ.1 ∧
      G_e ≠ 0 ∧ G_par ≠ 0 ∧
      G = G_e • orientationVec ξ.2 + G_par • phaseGradX f ξ ∧
      ⟪orientationVec ξ.2, phaseGradX f ξ⟫ = 0 ∧
      phaseGradX f ξ ≠ 0 ∧
      ⟪orientationVec ξ.2, G⟫ = G_e ∧
      ⟪phaseGradX f ξ - ⟪orientationVec ξ.2, phaseGradX f ξ⟫ • orientationVec ξ.2, G⟫ /
          ‖phaseGradX f ξ‖ ^ 2 = G_par := by
  let f : PhaseTorus → ℝ := fun η ↦ (2 + (AddCircle.toCircle (η.1 1) : ℂ).im) / (4 * Real.pi)
  let ξ : PhaseTorus := (0, 0)
  let u : ℝ → ℝ := fun r ↦ Real.exp (-r)
  let g : ℝ → ℝ → ℝ := fun r θ ↦ Real.exp (-r) * (1 + (1 / 2 : ℝ) * Real.cos θ)
  let ε : ℝ := 1 / 2
  let ζ : ℝ := Real.pi / 9
  let G_e : ℝ := ζ * f ξ * spaceDensity f ξ.1
  let G_par : ℝ := 1
  let G : Vec2 := G_e • orientationVec ξ.2 + G_par • phaseGradX f ξ
  have hf_lift : phaseLift f = fun q : (Fin 2 → ℝ) × ℝ ↦
      (2 + Real.sin (2 * Real.pi * q.1 1)) / (4 * Real.pi) := funext fun q ↦ by
    simp only [f, phaseLift_apply, toCircle_unit_im_coe_phenom]
  have hf_sm : IsSmoothPhase ⊤ f := by
    rw [isSmoothPhase_iff, hf_lift]
    exact (contDiff_const.add (Real.contDiff_sin.comp
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst)))).div_const
      (4 * Real.pi)
  have hf_pos : ∀ η : PhaseTorus, 0 < f η := fun η ↦ by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (η.1 1)
    have hsin : -1 ≤ Real.sin (2 * Real.pi * r) := Real.neg_one_le_sin _
    dsimp only [f]
    rw [← hr, toCircle_unit_im_coe_phenom]
    exact div_pos (by linarith) (by positivity)
  have hrho : ∀ x : SpatialTorus,
      spaceDensity f x = (2 + (AddCircle.toCircle (x 1) : ℂ).im) / 2 := fun x ↦ by
    rw [spaceDensity_apply]
    simp only [f, integral_const, volume_real_angleCircle_univ, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
    ring
  have hf_mass : (∫ η : PhaseTorus, f η) = 1 := by
    rw [← integral_spaceDensity_eq hf_sm.continuous]
    simp_rw [hrho]
    have him_cont : Continuous fun x : SpatialTorus ↦ (AddCircle.toCircle (x 1) : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp
        ((AddCircle.continuous_toCircle (T := 1)).comp (continuous_apply 1)))
    have him_int : (∫ x : SpatialTorus, (AddCircle.toCircle (x 1) : ℂ).im) = 0 := by
      have : OpensMeasurableSpace UnitAddCircle := by infer_instance
      rw [← (volume_preserving_finTwoArrow UnitAddCircle).symm.integral_comp']
      have hpt : (fun p : UnitAddCircle × UnitAddCircle ↦
            (AddCircle.toCircle ((MeasurableEquiv.finTwoArrow.symm p) 1) : ℂ).im) =
          fun p ↦ (AddCircle.toCircle p.2 : ℂ).im := funext fun _ ↦ rfl
      have hc : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
          (AddCircle.toCircle p.2 : ℂ).im :=
        Complex.continuous_im.comp (continuous_subtype_val.comp
          ((AddCircle.continuous_toCircle (T := 1)).comp continuous_snd))
      rw [hpt, Measure.volume_eq_prod,
        integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
      simp_rw [integral_unitAddCircle_im_eq_zero, integral_zero]
    have hsplit : (fun x : SpatialTorus ↦ (2 + (AddCircle.toCircle (x 1) : ℂ).im) / 2) =
        fun x ↦ (1 : ℝ) + (1 / 2 : ℝ) * (AddCircle.toCircle (x 1) : ℂ).im := funext fun _ ↦ by ring
    rw [hsplit, integral_add (integrable_const _)
      ((him_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _),
      integral_const, volume_real_spatialTorus_univ, smul_eq_mul, mul_one,
      integral_const_mul, him_int, mul_zero, add_zero]
  have hu_deriv : ∀ t : ℝ, deriv u t = -Real.exp (-t) := fun t ↦
    (hasDerivAt_exp_neg t).deriv
  have hcos_int : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 := by
    have h0 := integral_orientationVec_coord 0
    rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ (orientationVec θ).ofLp 0), zero_add] at h0
    simpa [orientationVec_coe_zero] using h0
  have hcos_sq_int : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.cos θ) = Real.pi := by
    have h00 := integral_orientationVec_mul 0 0
    rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ (orientationVec θ).ofLp 0 * (orientationVec θ).ofLp 0), zero_add] at h00
    simpa [orientationVec_coe_zero] using h00
  have hzeta_eq : ζ = ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g r θ * (-(1 / ε) * deriv u (r / ε)) * Real.cos θ * r := by
    have hinner : ∀ r : ℝ, (∫ θ in (0 : ℝ)..(2 * Real.pi),
          g r θ * (-(1 / ε) * deriv u (r / ε)) * Real.cos θ * r) =
        Real.pi * (r * Real.exp (-3 * r)) := fun r ↦ by
      have hpt : (fun θ : ℝ ↦ g r θ * (-(1 / ε) * deriv u (r / ε)) * Real.cos θ * r) =
          fun θ ↦ (2 * r * Real.exp (-3 * r)) *
            (Real.cos θ + (1 / 2 : ℝ) * (Real.cos θ * Real.cos θ)) := funext fun θ ↦ by
        dsimp only [g, ε]
        rw [hu_deriv (r / (1 / 2 : ℝ))]
        have hexp : Real.exp (-r) * Real.exp (-(r / (1 / 2 : ℝ))) = Real.exp (-3 * r) := by
          rw [← Real.exp_add]
          congr 1; ring
        calc Real.exp (-r) * (1 + (1 / 2 : ℝ) * Real.cos θ) *
              (-(1 / (1 / 2 : ℝ)) * -Real.exp (-(r / (1 / 2 : ℝ)))) * Real.cos θ * r
            = 2 * r * (Real.exp (-r) * Real.exp (-(r / (1 / 2 : ℝ)))) *
                (Real.cos θ + (1 / 2 : ℝ) * (Real.cos θ * Real.cos θ)) := by ring
          _ = (2 * r * Real.exp (-3 * r)) *
                (Real.cos θ + (1 / 2 : ℝ) * (Real.cos θ * Real.cos θ)) := by rw [hexp]
      rw [hpt, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (f := fun θ ↦ Real.cos θ)
          (g := fun θ ↦ (1 / 2 : ℝ) * (Real.cos θ * Real.cos θ))
          (Real.continuous_cos.intervalIntegrable _ _)
          ((Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _ |>.const_mul _),
        hcos_int, intervalIntegral.integral_const_mul, hcos_sq_int]
      ring
    simp_rw [hinner, MeasureTheory.integral_const_mul, integral_r_mul_exp_neg_three]
    dsimp only [ζ]
    ring
  have hf_xi : f ξ = 1 / (2 * Real.pi) := by
    change (2 + (AddCircle.toCircle ((0 : ℝ) : UnitAddCircle) : ℂ).im) / (4 * Real.pi) = _
    rw [toCircle_unit_im_coe_phenom, mul_zero, Real.sin_zero]
    ring
  have hrho_xi : spaceDensity f ξ.1 = 1 := by
    rw [hrho]
    change (2 + (AddCircle.toCircle ((0 : ℝ) : UnitAddCircle) : ℂ).im) / 2 = 1
    rw [toCircle_unit_im_coe_phenom, mul_zero, Real.sin_zero]
    ring
  have hGe_val : G_e = 1 / 18 := by
    dsimp only [G_e, ζ]
    rw [hf_xi, hrho_xi]
    field_simp [Real.two_pi_pos.ne']
    norm_num
  have hgrad0 : (phaseGradX f ξ).ofLp 0 = 0 := by
    rw [phaseGradX_apply_coord, torusPartDeriv_apply]
    have hconst : (fun s : ℝ ↦ f (ξ.1 + Pi.single 0 (s : UnitAddCircle), ξ.2)) =
        fun _ ↦ f ξ := funext fun s ↦ by
      dsimp only [f]
      have h0 : (ξ.1 + (Pi.single 0 (s : UnitAddCircle) : SpatialTorus)) 1 = ξ.1 1 := by simp
      rw [h0]
    rw [hconst, deriv_const']
  have hgrad1 : (phaseGradX f ξ).ofLp 1 = 1 / 2 := by
    rw [phaseGradX_apply_coord, torusPartDeriv_apply]
    have hfun : (fun s : ℝ ↦ f (ξ.1 + Pi.single 1 (s : UnitAddCircle), ξ.2)) =
        fun s ↦ (2 + Real.sin (2 * Real.pi * s)) / (4 * Real.pi) := funext fun s ↦ by
      dsimp only [f, ξ]
      have h1 : ((0 : SpatialTorus) + (Pi.single 1 (s : UnitAddCircle) : SpatialTorus)) 1 =
          (s : UnitAddCircle) := by simp
      rw [h1, toCircle_unit_im_coe_phenom]
    have hd : HasDerivAt (fun s : ℝ ↦ (2 + Real.sin (2 * Real.pi * s)) / (4 * Real.pi))
        (1 / 2 : ℝ) 0 := by
      have hsin := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      have hdiv := ((hsin.const_add 2).div_const (4 * Real.pi))
      refine hdiv.congr_deriv ?_
      simp only [mul_zero, Real.cos_zero]
      field_simp [Real.two_pi_pos.ne']
      norm_num
    rw [hfun, hd.deriv]
  have horth : ⟪orientationVec ξ.2, phaseGradX f ξ⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, hgrad0, hgrad1]
    have hth : ξ.2 = ((0 : ℝ) : AngleCircle) := rfl
    rw [hth, orientationVec_coe_zero, orientationVec_coe_one, Real.cos_zero, Real.sin_zero]
    ring
  have hgrad_ne : phaseGradX f ξ ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : Vec2 ↦ v.ofLp 1) h0
    rw [hgrad1] at hc
    simp at hc
  have hu_ne : u 0 ≠ u 1 := by
    dsimp only [u]
    rw [neg_zero, Real.exp_zero]
    exact (Real.exp_lt_one_iff.2 (by norm_num)).ne'
  refine ⟨f, ξ, u, g, ε, ζ, G_e, G_par, G, hf_sm, hf_pos, hf_mass, by norm_num, by norm_num,
    fun r ↦ ⟨Real.exp_pos _, by rw [hu_deriv]; exact neg_lt_zero.2 (Real.exp_pos _)⟩,
    ⟨0, 1, hu_ne⟩,
    fun r θ ↦ mul_pos (Real.exp_pos _) (by have := Real.neg_one_le_cos θ; linarith),
    ⟨0, 0, 0, Real.pi, by dsimp only [g]; simp; norm_num⟩,
    hzeta_eq, by dsimp only [ζ]; positivity, rfl, by rw [hGe_val]; norm_num, by norm_num, rfl,
    horth, hgrad_ne, ?_, ?_⟩
  · refine phenom_parallel_e_coeff_eq ξ.2 G_e rfl ?_
    rw [inner_smul_right, horth, mul_zero]
  · exact phenom_parallel_coeff_eq f ξ G_e G_par rfl horth hgrad_ne

/-- Phenomenological Model 2 closure: inserting
`G(ξ) = ((N - 1) ζ f(ξ) ρ(x)) e(θ) + G_‖ ∇_x f(ξ)` with `D_e = D_T + G_‖` and
`v₀ φ = (N - 1) ζ` into the one-particle Fokker–Planck right-hand side yields
`unrescaledModel2RHS v₀ De DR φ f ξ`. -/
theorem bbgky_phenom_closure_eq_unrescaledModel2RHS (v₀ DT De DR φ ζ G_par : ℝ) (N : ℕ)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (hDe : De = DT + G_par) (hvφ : v₀ * φ = ((N : ℝ) - 1) * ζ) (ξ : PhaseTorus) :
    let G : PhaseTorus → Vec2 := fun η ↦
      (((N : ℝ) - 1) * ζ * f η * spaceDensity f η.1) • orientationVec η.2 +
        G_par • phaseGradX f η;
    -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
        DT * phaseLaplacianX f ξ + DR * phaseLaplacianTheta f ξ +
        phaseDivX G ξ =
      unrescaledModel2RHS v₀ De DR φ f ξ := by
  intro G
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hf_x : ContDiff ℝ 1 (torusLift fun y ↦ f (y, ξ.2)) :=
    (isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice ξ.2)
  have hρ_1 : ContDiff ℝ 1 (torusLift (spaceDensity f)) :=
    (isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_spaceDensity_nat hf1)
  have hgf_x : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (phaseGradX f (y, ξ.2)).ofLp i) :=
    fun i ↦ (isSmoothSpatial_iff 1 _).1 ((isSmoothPhase_one_phaseGradX_coord hf i).spatialSlice ξ.2)
  have hG_split : phaseDivX G ξ =
      ((N : ℝ) - 1) * ζ *
          phaseDivX (fun η ↦ (f η * spaceDensity f η.1) • orientationVec η.2) ξ +
        G_par * phaseLaplacianX f ξ := by
    have h1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
        ((((N : ℝ) - 1) * ζ * f (y, ξ.2) * spaceDensity f y) • orientationVec ξ.2).ofLp i) :=
      fun i ↦ by
        rw [show (fun y ↦ ((((N : ℝ) - 1) * ζ * f (y, ξ.2) * spaceDensity f y) •
              orientationVec ξ.2).ofLp i) =
            fun y ↦ (((N : ℝ) - 1) * ζ * (orientationVec ξ.2).ofLp i) *
              (f (y, ξ.2) * spaceDensity f y) from funext fun _ ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul]; ring]
        exact contDiff_torusLift_const_mul (contDiff_torusLift_mul hf_x hρ_1)
    have h2 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
        (G_par • phaseGradX f (y, ξ.2)).ofLp i) := fun i ↦ by
      rw [show (fun y ↦ (G_par • phaseGradX f (y, ξ.2)).ofLp i) =
          fun y ↦ G_par * (phaseGradX f (y, ξ.2)).ofLp i from funext fun _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]]
      exact contDiff_torusLift_const_mul (hgf_x i)
    have hG_eq : G = fun η ↦ (((N : ℝ) - 1) * ζ) • ((f η * spaceDensity f η.1) •
        orientationVec η.2) + G_par • phaseGradX f η := funext fun η ↦ by
      simp only [G, smul_smul]; ring_nf
    rw [hG_eq, phaseDivX_add_eq ξ (fun i ↦ by simpa [smul_smul, mul_assoc] using h1 i) h2,
      phaseDivX_const_smul, phaseDivX_const_smul]
    simp only [phaseDivX_apply, phaseLaplacianX_apply, phaseGradX_apply_coord]
  have hadv_split : phaseDivX (fun η ↦ (f η * (1 - φ * spaceDensity f η.1)) •
        orientationVec η.2) ξ =
      phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
        (-φ) * phaseDivX (fun η ↦ (f η * spaceDensity f η.1) • orientationVec η.2) ξ := by
    have hA : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
        (f (y, ξ.2) • orientationVec ξ.2).ofLp i) := fun i ↦ by
      rw [show (fun y ↦ (f (y, ξ.2) • orientationVec ξ.2).ofLp i) =
          fun y ↦ (orientationVec ξ.2).ofLp i * f (y, ξ.2) from funext fun _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_comm]]
      exact contDiff_torusLift_const_mul hf_x
    have hB : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
        ((-φ) • ((f (y, ξ.2) * spaceDensity f y) • orientationVec ξ.2)).ofLp i) := fun i ↦ by
      rw [show (fun y ↦ ((-φ) • ((f (y, ξ.2) * spaceDensity f y) • orientationVec ξ.2)).ofLp i) =
          fun y ↦ (-φ * (orientationVec ξ.2).ofLp i) * (f (y, ξ.2) * spaceDensity f y) from
        funext fun _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring]
      exact contDiff_torusLift_const_mul (contDiff_torusLift_mul hf_x hρ_1)
    have hsplit_fun : (fun η ↦ (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2) =
        fun η ↦ f η • orientationVec η.2 +
          (-φ) • ((f η * spaceDensity f η.1) • orientationVec η.2) := funext fun η ↦ by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit_fun, phaseDivX_add_eq ξ hA hB, phaseDivX_const_smul]
  rw [unrescaledModel2RHS_apply, hG_split, hadv_split, hDe]
  calc -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ + DT * phaseLaplacianX f ξ +
        DR * phaseLaplacianTheta f ξ +
        (((N : ℝ) - 1) * ζ *
            phaseDivX (fun η ↦ (f η * spaceDensity f η.1) • orientationVec η.2) ξ +
          G_par * phaseLaplacianX f ξ)
      = -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
          (v₀ * φ) * phaseDivX (fun η ↦ (f η * spaceDensity f η.1) • orientationVec η.2) ξ +
          (DT + G_par) * phaseLaplacianX f ξ + DR * phaseLaplacianTheta f ξ := by
        rw [hvφ]; ring
    _ = -v₀ * (phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
            (-φ) * phaseDivX (fun η ↦ (f η * spaceDensity f η.1) • orientationVec η.2) ξ) +
          (DT + G_par) * phaseLaplacianX f ξ + DR * phaseLaplacianTheta f ξ := by
        ring

/-- Macroscopic continuity equation for Model 2 obtained by integrating `unrescaledModel2RHS` over
the orientation circle: `∂_t ρ + v₀ ∇ · ((1 - φ ρ) p) = D_e Δρ` (lines 290–292). -/
theorem integral_unrescaledModel2RHS (v₀ De DR φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (x : SpatialTorus) :
    (∫ θ : AngleCircle, unrescaledModel2RHS v₀ De DR φ f (x, θ)) =
      -v₀ * spatialDiv (fun y ↦ (1 - φ * spaceDensity f y) • polarisation f y) x +
        De * spatialLaplacian (spaceDensity f) x := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hf_c : Continuous f := hf1.continuous
  have hρ_2 : IsSmoothSpatial 2 (spaceDensity f) := isSmoothSpatial_spaceDensity_nat hf
  have hρ_1 : ContDiff ℝ 1 (torusLift (spaceDensity f)) :=
    (isSmoothSpatial_iff 1 _).1 (hρ_2.of_le one_le_two)
  have hρ_c : Continuous (spaceDensity f) := continuous_of_contDiff_torusLift hρ_1
  have hgf_c : ∀ i : Fin 2, Continuous fun η : PhaseTorus ↦ (phaseGradX f η).ofLp i :=
    fun i ↦ continuous_phaseGradX_coord hf1 i
  have hgρ_c : ∀ i : Fin 2, Continuous (torusPartDeriv (spaceDensity f) i) :=
    fun i ↦ continuous_torusPartDeriv hρ_1 i
  have hgf_diag_c : ∀ i : Fin 2, Continuous fun η : PhaseTorus ↦
      torusPartDeriv (fun y ↦ (phaseGradX f (y, η.2)).ofLp i) i η.1 := fun i ↦
    (continuous_phaseGradX_coord (isSmoothPhase_one_phaseGradX_coord hf i) i).congr
      fun η ↦ by simp [phaseGradX_apply_coord]
  have hadv_part_eq : ∀ (i : Fin 2) (y : SpatialTorus) (θ : AngleCircle),
      torusPartDeriv (fun z ↦ (f (z, θ) * (1 - φ * spaceDensity f z)) * (orientationVec θ).ofLp i)
        i y =
      ((phaseGradX f (y, θ)).ofLp i * (1 - φ * spaceDensity f y) +
        f (y, θ) * (-φ * torusPartDeriv (spaceDensity f) i y)) * (orientationVec θ).ofLp i :=
    fun i y θ ↦ by
      have hs := (isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice θ)
      have h1m := contDiff_torusLift_one_sub_const_mul (c := φ) hρ_1
      have hc1 : ContDiff ℝ 1 (torusLift fun _ : SpatialTorus ↦ (1 : ℝ)) := by
        rw [show torusLift (fun _ : SpatialTorus ↦ (1 : ℝ)) = fun _ ↦ 1 from
          funext fun _ ↦ by simp [torusLift_apply]]
        exact contDiff_const
      have hcφρ : ContDiff ℝ 1 (torusLift fun z ↦ φ * spaceDensity f z) :=
        contDiff_torusLift_const_mul hρ_1
      have hd1m : torusPartDeriv (fun z ↦ 1 - φ * spaceDensity f z) i y =
          -φ * torusPartDeriv (spaceDensity f) i y := by
        rw [show (fun z ↦ 1 - φ * spaceDensity f z) = fun z ↦ 1 + -(φ * spaceDensity f z) from
            funext fun _ ↦ sub_eq_add_neg _ _,
          torusPartDeriv_add_local hc1 (by
            rw [show torusLift (fun z ↦ -(φ * spaceDensity f z)) =
                fun w ↦ -torusLift (fun z ↦ φ * spaceDensity f z) w from
              funext fun _ ↦ by simp [torusLift_apply]]
            exact hcφρ.neg) i y,
          torusPartDeriv_apply (g := fun _ ↦ 1), deriv_const', zero_add,
          show (fun z ↦ -(φ * spaceDensity f z)) = fun z ↦ (-φ) * spaceDensity f z from
            funext fun _ ↦ by ring,
          torusPartDeriv_const_mul_left]
      rw [show (fun z ↦ (f (z, θ) * (1 - φ * spaceDensity f z)) * (orientationVec θ).ofLp i) =
          fun z ↦ (orientationVec θ).ofLp i * (f (z, θ) * (1 - φ * spaceDensity f z)) from
        funext fun _ ↦ by ring,
        torusPartDeriv_const_mul_left, torusPartDeriv_mul hs h1m i y, hd1m,
        ← phaseGradX_apply_coord f (y, θ) i]
      ring
  have hadv_part_c : ∀ i : Fin 2, Continuous fun p : PhaseTorus ↦
      torusPartDeriv (fun z ↦ ((f (z, p.2) * (1 - φ * spaceDensity f z)) •
        orientationVec p.2).ofLp i) i p.1 := fun i ↦ by
    simp_rw [PiLp.smul_apply, smul_eq_mul, hadv_part_eq i]
    exact (((hgf_c i).mul (continuous_const.sub (continuous_const.mul
      (hρ_c.comp continuous_fst)))).add
      (hf_c.mul (continuous_const.mul ((hgρ_c i).comp continuous_fst)))).mul
      ((continuous_orientationVec_coord i).comp continuous_snd)
  have hadv_c : Continuous fun η : PhaseTorus ↦
      phaseDivX (fun p ↦ (f p * (1 - φ * spaceDensity f p.1)) • orientationVec p.2) η := by
    simp_rw [phaseDivX_apply]; exact continuous_finsetSum _ fun i _ ↦ hadv_part_c i
  have hlapX_c : Continuous (phaseLaplacianX f) := by
    rw [show phaseLaplacianX f = fun η : PhaseTorus ↦
        ∑ i : Fin 2, torusPartDeriv (fun y ↦ (phaseGradX f (y, η.2)).ofLp i) i η.1 from
      funext fun η ↦ by simp only [phaseLaplacianX_apply, phaseGradX_apply_coord]]
    exact continuous_finsetSum _ fun i _ ↦ hgf_diag_c i
  have hθ_cd : ContDiff ℝ 1 fun s : ℝ ↦ phaseDerivTheta f (x, (s : AngleCircle)) :=
    ((isSmoothPhase_one_phaseDerivTheta hf).of_le le_rfl).angleSlice x
  have hθ_c : Continuous fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ) := by
    rw [show (fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ)) =
        addCircleDeriv (fun θ ↦ phaseDerivTheta f (x, θ)) from
      funext fun θ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]]
    exact continuous_addCircleDeriv hθ_cd
  have hcx : Continuous fun θ : AngleCircle ↦ (x, θ) := continuous_const.prodMk continuous_id
  have hi1 : Integrable (fun θ : AngleCircle ↦ -v₀ * phaseDivX
      (fun p ↦ (f p * (1 - φ * spaceDensity f p.1)) • orientationVec p.2) (x, θ)) volume :=
    (integrable_compact_angle (hadv_c.comp hcx)).const_mul (-v₀)
  have hi2 : Integrable (fun θ : AngleCircle ↦ De * phaseLaplacianX f (x, θ)) volume :=
    (integrable_compact_angle (hlapX_c.comp hcx)).const_mul De
  have hi3 : Integrable (fun θ : AngleCircle ↦ DR * phaseLaplacianTheta f (x, θ)) volume :=
    (integrable_compact_angle hθ_c).const_mul DR
  have hsplit : (∫ θ : AngleCircle, unrescaledModel2RHS v₀ De DR φ f (x, θ)) =
      -v₀ * (∫ θ : AngleCircle,
          phaseDivX (fun p ↦ (f p * (1 - φ * spaceDensity f p.1)) • orientationVec p.2) (x, θ)) +
        De * (∫ θ : AngleCircle, phaseLaplacianX f (x, θ)) +
        DR * (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ)) := by
    have hfun : (fun θ : AngleCircle ↦ unrescaledModel2RHS v₀ De DR φ f (x, θ)) = fun θ ↦
        (-v₀ * phaseDivX (fun p ↦ (f p * (1 - φ * spaceDensity f p.1)) • orientationVec p.2)
            (x, θ) +
          De * phaseLaplacianX f (x, θ)) + DR * phaseLaplacianTheta f (x, θ) :=
      funext fun θ ↦ unrescaledModel2RHS_apply v₀ De DR φ f (x, θ)
    have hi12 : Integrable (fun θ : AngleCircle ↦
        -v₀ * phaseDivX (fun p ↦ (f p * (1 - φ * spaceDensity f p.1)) • orientationVec p.2)
          (x, θ) +
          De * phaseLaplacianX f (x, θ)) volume := hi1.add hi2
    rw [hfun, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hθ0 : (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ)) = 0 := by
    rw [show (fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ)) =
        addCircleDeriv (fun θ ↦ phaseDerivTheta f (x, θ)) from
      funext fun θ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]]
    exact integral_addCircleDeriv_eq_zero hθ_cd
  have hadv_int : (∫ θ : AngleCircle,
        phaseDivX (fun p ↦ (f p * (1 - φ * spaceDensity f p.1)) • orientationVec p.2) (x, θ)) =
      spatialDiv (fun y ↦ (1 - φ * spaceDensity f y) • polarisation f y) x := by
    have hcomm : ∀ i : Fin 2,
        (∫ θ : AngleCircle, torusPartDeriv
            (fun y ↦ ((f (y, θ) * (1 - φ * spaceDensity f y)) • orientationVec θ).ofLp i) i x) =
          torusPartDeriv (fun y ↦ (1 - φ * spaceDensity f y) * (polarisation f y).ofLp i) i x :=
      fun i ↦ by
        have hGc : Continuous fun p : SpatialTorus × AngleCircle ↦
            ((f (p.1, p.2) * (1 - φ * spaceDensity f p.1)) • orientationVec p.2).ofLp i := by
          simp only [PiLp.smul_apply, smul_eq_mul]
          exact (hf_c.mul (continuous_const.sub (continuous_const.mul
            (hρ_c.comp continuous_fst)))).mul
            ((continuous_orientationVec_coord i).comp continuous_snd)
        have hGsm : ∀ θ : AngleCircle, ContDiff ℝ 1 (torusLift fun y ↦
            ((f (y, θ) * (1 - φ * spaceDensity f y)) • orientationVec θ).ofLp i) := fun θ ↦ by
          rw [show torusLift (fun y ↦
              ((f (y, θ) * (1 - φ * spaceDensity f y)) • orientationVec θ).ofLp i) = fun z ↦
              torusLift (fun y ↦ f (y, θ)) z * (1 - φ * torusLift (spaceDensity f) z) *
                (orientationVec θ).ofLp i from funext fun _ ↦ by
            simp [PiLp.smul_apply, smul_eq_mul, torusLift_apply]]
          exact (((isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice θ)).mul
            (contDiff_const.sub (contDiff_const.mul hρ_1))).mul contDiff_const
        rw [← torusPartDeriv_integral_compact
          (g := fun y θ ↦ ((f (y, θ) * (1 - φ * spaceDensity f y)) • orientationVec θ).ofLp i)
          hGc hGsm (hadv_part_c i) x]
        congr 1; ext y
        simp only [PiLp.smul_apply, smul_eq_mul, polarisation_apply_coord, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun θ ↦ by ring)
    simp_rw [phaseDivX_apply]
    rw [integral_finsetSum Finset.univ
      (f := fun i θ ↦ torusPartDeriv (fun y ↦
        ((f (y, θ) * (1 - φ * spaceDensity f y)) • orientationVec θ).ofLp i) i x) fun i _ ↦
      integrable_compact_angle ((hadv_part_c i).comp hcx)]
    simp_rw [hcomm, spatialDiv_apply]
    rfl
  have hlap_int : (∫ θ : AngleCircle, phaseLaplacianX f (x, θ)) =
      spatialLaplacian (spaceDensity f) x := by
    simp_rw [phaseLaplacianX_apply, spatialLaplacian_apply]
    rw [integral_finsetSum Finset.univ
      (f := fun i θ ↦ torusPartDeriv (torusPartDeriv (fun y ↦ f (y, θ)) i) i x) fun i _ ↦
      integrable_compact_angle ((hgf_diag_c i).comp hcx |>.congr fun θ ↦ by
        simp [phaseGradX_apply_coord])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hGc : Continuous fun p : SpatialTorus × AngleCircle ↦
        torusPartDeriv (fun z ↦ f (z, p.2)) i p.1 :=
      (hgf_c i).congr fun p ↦ by rw [phaseGradX_apply_coord]
    have hGsm : ∀ θ : AngleCircle,
        ContDiff ℝ 1 (torusLift fun y ↦ torusPartDeriv (fun z ↦ f (z, θ)) i y) := fun θ ↦ by
      rw [show torusLift (fun y ↦ torusPartDeriv (fun z ↦ f (z, θ)) i y) =
          torusLift (fun y ↦ (phaseGradX f (y, θ)).ofLp i) from funext fun _ ↦ by
        simp [torusLift_apply, phaseGradX_apply_coord]]
      exact (isSmoothSpatial_iff 1 _).1
        ((isSmoothPhase_one_phaseGradX_coord hf i).spatialSlice θ)
    have hG'c : Continuous fun p : SpatialTorus × AngleCircle ↦
        torusPartDeriv (fun y ↦ torusPartDeriv (fun z ↦ f (z, p.2)) i y) i p.1 :=
      (hgf_diag_c i).congr fun p ↦ by simp [phaseGradX_apply_coord]
    rw [← torusPartDeriv_integral_compact
      (g := fun y θ ↦ torusPartDeriv (fun z ↦ f (z, θ)) i y) hGc hGsm hG'c x]
    exact congrArg (fun g ↦ torusPartDeriv g i x) (funext fun y ↦ by
      rw [← spatialGrad_apply_coord (spaceDensity f) y i, spatialGrad_spaceDensity_coord hf1 y i]
      simp [phaseGradX_apply_coord])
  rw [hsplit, hadv_int, hlap_int, hθ0]; ring

/-- Rescaled Model 2 macroscopic continuity equation obtained by integrating `model2RHS` over
the orientation circle: `∂_t ρ + Pe ∇ · ((1 - ρ) p) = D_e Δρ`. -/
theorem integral_model2RHS (Pe De : ℝ) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (x : SpatialTorus) :
    (∫ θ : AngleCircle, model2RHS Pe De f (x, θ)) =
      -Pe * spatialDiv (fun y ↦ (1 - spaceDensity f y) • polarisation f y) x +
        De * spatialLaplacian (spaceDensity f) x := by
  have heq : (fun θ : AngleCircle ↦ model2RHS Pe De f (x, θ)) =
      fun θ ↦ unrescaledModel2RHS Pe De 1 1 f (x, θ) := funext fun θ ↦ by
    simp only [model2RHS_apply, unrescaledModel2RHS_apply, one_mul]
  simpa only [heq, one_mul] using integral_unrescaledModel2RHS Pe De 1 1 hf x

end Papers.arxiv_2110_07054
end
