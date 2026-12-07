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

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2110_07054.EntropyDissipation

/-!
# `N`-Particle Active Brownian Fokker–Planck Operator and Regularity

This module formalizes the pairwise interaction potential `U`, `N`-particle periodic lift and
regularity predicate `IsSmoothNParticle`, `N`-particle Fokker–Planck operator
`nParticleFokkerPlanckRHS`, BBGKY interaction flux `bbgkyInteractionFlux`, parametric torus
differentiation and marginal smoothness lemmas, and continuity/integrability of the single-particle
Fokker–Planck terms for *Phase Separation in Systems of Interacting Active Brownian Particles*
(`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.torusPartDeriv_integral_compact`,
  `Papers.arxiv_2110_07054.addCircleDeriv_integral_compact`,
  `Papers.arxiv_2110_07054.isSmoothSpatial_one_torusPartDeriv`,
  `Papers.arxiv_2110_07054.isSmoothPhase_one_phaseDerivTheta`,
  `Papers.arxiv_2110_07054.contDiff_torusLift_sub_const`: periodic torus calculus and parametric
  differentiation identities.
* `Papers.arxiv_2110_07054.totalPairPotential`,
  `Papers.arxiv_2110_07054.spatialGrad_totalPairPotential_update`: pairwise interaction energy and
  its tagged-particle spatial gradient.
* `Papers.arxiv_2110_07054.nParticleLift`,
  `Papers.arxiv_2110_07054.IsSmoothNParticle`,
  `Papers.arxiv_2110_07054.nParticleSingleTerm`,
  `Papers.arxiv_2110_07054.nParticleFokkerPlanckRHS`,
  `Papers.arxiv_2110_07054.bbgkyInteractionFlux`: `N`-particle Fokker–Planck operator and BBGKY
  first-hierarchy interaction flux.
* `Papers.arxiv_2110_07054.continuous_nParticle_singleFluxDiv`,
  `Papers.arxiv_2110_07054.integrable_nParticle_term`,
  `Papers.arxiv_2110_07054.isSmoothPhase_marginal_one`: regularity, continuity, integrability, and
  marginal smoothness for `N`-particle phase-space densities.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{sec:derivation}`, `\label{interaction_G}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Common torus calculus and parametric differentiation -/

private lemma torusPartDeriv_add_eq {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b))
    (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ a y + b y) i x = torusPartDeriv a i x + torusPartDeriv b i x := by
  rw [torusPartDeriv_apply]
  exact ((hasDerivAt_torus_single ha i x 0).add (hasDerivAt_torus_single hb i x 0)).deriv.trans
    (by simp)

private lemma torusPartDeriv_sub_eq {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b))
    (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ a y - b y) i x = torusPartDeriv a i x - torusPartDeriv b i x := by
  rw [torusPartDeriv_apply]
  exact ((hasDerivAt_torus_single ha i x 0).sub (hasDerivAt_torus_single hb i x 0)).deriv.trans
    (by simp)

/-- Left constant scaling rule for `torusPartDeriv` on `SpatialTorus`. -/
theorem torusPartDeriv_const_mul_left (c : ℝ) (a : SpatialTorus → ℝ) (i : Fin 2)
    (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ c * a y) i x = c * torusPartDeriv a i x := by
  rw [torusPartDeriv_apply, torusPartDeriv_apply, deriv_const_mul_field]

/-- Finite-sum linearity of `torusPartDeriv` for `C¹` torus functions. -/
theorem torusPartDeriv_sum_eq {ι : Type*} (s : Finset ι) (a : ι → SpatialTorus → ℝ)
    (ha : ∀ j ∈ s, ContDiff ℝ 1 (torusLift (a j))) (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ ∑ j ∈ s, a j y) i x = ∑ j ∈ s, torusPartDeriv (a j) i x := by
  rw [torusPartDeriv_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ s, a j (x + Pi.single i (t : UnitAddCircle)))
      (∑ j ∈ s, torusPartDeriv (a j) i (x + Pi.single i ((0 : ℝ) : UnitAddCircle))) 0 :=
    HasDerivAt.fun_sum fun j hj ↦ hasDerivAt_torus_single (ha j hj) i x 0
  simpa [torusPartDeriv_apply] using hd.deriv

/-- Shift-invariance of `torusPartDeriv` under a constant spatial translation `y ↦ g (y - b)`. -/
theorem torusPartDeriv_shift_sub (g : SpatialTorus → ℝ) (i : Fin 2) (x b : SpatialTorus) :
    torusPartDeriv (fun y ↦ g (y - b)) i x = torusPartDeriv g i (x - b) := by
  rw [torusPartDeriv_apply, torusPartDeriv_apply]
  have heq : (fun s : ℝ ↦ g (x + Pi.single i (s : UnitAddCircle) - b)) =
      fun s : ℝ ↦ g ((x - b) + Pi.single i (s : UnitAddCircle)) := funext fun s ↦ by
    rw [show x + Pi.single i (s : UnitAddCircle) - b =
      (x - b) + Pi.single i (s : UnitAddCircle) by abel]
  rw [heq]

/-- Additivity of `spatialDiv` for `C¹` vector fields on `SpatialTorus`. -/
theorem spatialDiv_add_eq {F G : SpatialTorus → Vec2}
    (hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (F y).ofLp i))
    (hG : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (G y).ofLp i)) (x : SpatialTorus) :
    spatialDiv (fun y ↦ F y + G y) x = spatialDiv F x + spatialDiv G x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ torusPartDeriv_add_eq (hF i) (hG i) i x

/-- Subtractivity of `spatialDiv` for `C¹` vector fields on `SpatialTorus`. -/
theorem spatialDiv_sub_eq {F G : SpatialTorus → Vec2}
    (hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (F y).ofLp i))
    (hG : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦ (G y).ofLp i)) (x : SpatialTorus) :
    spatialDiv (fun y ↦ F y - G y) x = spatialDiv F x - spatialDiv G x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ torusPartDeriv_sub_eq (hF i) (hG i) i x

/-- Translation by `-b` preserves `C^n` regularity of `torusLift`. -/
theorem contDiff_torusLift_sub_const {u : SpatialTorus → ℝ} {n : WithTop ℕ∞}
    (hu : ContDiff ℝ n (torusLift u)) (b : SpatialTorus) :
    ContDiff ℝ n (torusLift fun y : SpatialTorus ↦ u (y - b)) := by
  obtain ⟨w, rfl⟩ := surjective_coe b
  have heq : torusLift (fun y : SpatialTorus ↦ u (y - fun j ↦ (w j : UnitAddCircle))) =
      fun q : Fin 2 → ℝ ↦ torusLift u (q - w) := funext fun q ↦ by
    rw [torusLift_apply, torusLift_apply]; congr 1
  rw [heq]; exact hu.comp (contDiff_id.sub contDiff_const)

/-- Reflection-translation `y ↦ u (a - y)` preserves `C^n` regularity of `torusLift`. -/
theorem contDiff_torusLift_const_sub {u : SpatialTorus → ℝ} {n : WithTop ℕ∞}
    (hu : ContDiff ℝ n (torusLift u)) (a : SpatialTorus) :
    ContDiff ℝ n (torusLift fun y : SpatialTorus ↦ u (a - y)) := by
  obtain ⟨w, rfl⟩ := surjective_coe a
  have heq : torusLift (fun y : SpatialTorus ↦ u ((fun j ↦ (w j : UnitAddCircle)) - y)) =
      fun q : Fin 2 → ℝ ↦ torusLift u (w - q) := funext fun q ↦ by
    rw [torusLift_apply, torusLift_apply]; congr 1
  rw [heq]; exact hu.comp (contDiff_const.sub contDiff_id)

private lemma torusLift_const_eq (c : ℝ) :
    torusLift (fun _ : SpatialTorus ↦ c) = fun _ ↦ c :=
  funext fun _ ↦ by rw [torusLift_apply]

private lemma contDiff_torusLift_const_mul {c : ℝ} {a : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) :
    ContDiff ℝ 1 (torusLift fun y : SpatialTorus ↦ c * a y) := by
  rw [show torusLift (fun y : SpatialTorus ↦ c * a y) = fun z ↦ c * torusLift a z from
    funext fun _ ↦ by simp [torusLift_apply]]
  exact contDiff_const.mul ha

private lemma contDiff_torusLift_mul {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b)) :
    ContDiff ℝ 1 (torusLift fun y : SpatialTorus ↦ a y * b y) := by
  rw [show torusLift (fun y : SpatialTorus ↦ a y * b y) = fun z ↦ torusLift a z * torusLift b z
    from funext fun _ ↦ by simp [torusLift_apply]]
  exact ha.mul hb

private lemma contDiff_torusLift_sub {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b)) :
    ContDiff ℝ 1 (torusLift fun y : SpatialTorus ↦ a y - b y) := by
  rw [show torusLift (fun y : SpatialTorus ↦ a y - b y) = fun z ↦ torusLift a z - torusLift b z
    from funext fun _ ↦ by simp [torusLift_apply]]
  exact ha.sub hb

/-- Differentiation under the integral sign for `torusPartDeriv` over a compact measure space. -/
theorem torusPartDeriv_integral_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : SpatialTorus → α → ℝ} (hg_cont : Continuous (fun p : SpatialTorus × α ↦ g p.1 p.2))
    (hg_cd : ∀ a : α, ContDiff ℝ 1 (torusLift fun y ↦ g y a)) {i : Fin 2}
    (hg'_cont : Continuous (fun p : SpatialTorus × α ↦
      torusPartDeriv (fun y ↦ g y p.2) i p.1))
    (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ ∫ a : α, g y a ∂μ) i x =
      ∫ a : α, torusPartDeriv (fun y ↦ g y a) i x ∂μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg'_cont.continuousOn
  let F : ℝ → α → ℝ := fun s a ↦ g (x + Pi.single i (s : UnitAddCircle)) a
  let F' : ℝ → α → ℝ :=
    fun s a ↦ torusPartDeriv (fun y ↦ g y a) i (x + Pi.single i (s : UnitAddCircle))
  have hFt : ∀ s : ℝ, Continuous (F s) := fun s ↦
    hg_cont.comp (continuous_const.prodMk continuous_id)
  have hF'0 : Continuous (F' 0) := hg'_cont.comp (continuous_const.prodMk continuous_id)
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ a : α, F s a ∂μ) (∫ a : α, F' 0 a ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) (α := α)
      (μ := μ) (F := F) (F' := F') (x₀ := (0 : ℝ)) (bound := fun _ ↦ M) (s := univ)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun s ↦ (hFt s).aestronglyMeasurable)
      ((hFt 0).integrable_of_hasCompactSupport (.of_compactSpace _))
      hF'0.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a s _ ↦
        hM (x + Pi.single i (s : UnitAddCircle), a) (mem_univ _))
      (integrable_const M)
      (Filter.Eventually.of_forall fun a s _ ↦ hasDerivAt_torus_single (hg_cd a) i x s)).2
  rw [torusPartDeriv_apply]
  change deriv (fun s : ℝ ↦ ∫ a : α, F s a ∂μ) 0 = _
  rw [hd.deriv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only [F']; simp

/-- Differentiation under the integral sign for `addCircleDeriv` over a compact measure space. -/
theorem addCircleDeriv_integral_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : AngleCircle → α → ℝ} (hg_cont : Continuous (fun p : AngleCircle × α ↦ g p.1 p.2))
    (hg_cd : ∀ a : α, ContDiff ℝ 1 fun s : ℝ ↦ g (s : AngleCircle) a)
    (hg'_cont : Continuous (fun p : AngleCircle × α ↦
      addCircleDeriv (fun ψ ↦ g ψ p.2) p.1))
    (θ : AngleCircle) :
    addCircleDeriv (fun ψ ↦ ∫ a : α, g ψ a ∂μ) θ =
      ∫ a : α, addCircleDeriv (fun ψ ↦ g ψ a) θ ∂μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg'_cont.continuousOn
  let F : ℝ → α → ℝ := fun s a ↦ g (θ + (s : AngleCircle)) a
  let F' : ℝ → α → ℝ := fun s a ↦ addCircleDeriv (fun ψ ↦ g ψ a) (θ + (s : AngleCircle))
  have hFt : ∀ s : ℝ, Continuous (F s) := fun s ↦
    hg_cont.comp (continuous_const.prodMk continuous_id)
  have hF'0 : Continuous (F' 0) := hg'_cont.comp (continuous_const.prodMk continuous_id)
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ a : α, F s a ∂μ) (∫ a : α, F' 0 a ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) (α := α)
      (μ := μ) (F := F) (F' := F') (x₀ := (0 : ℝ)) (bound := fun _ ↦ M) (s := univ)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun s ↦ (hFt s).aestronglyMeasurable)
      ((hFt 0).integrable_of_hasCompactSupport (.of_compactSpace _))
      hF'0.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a s _ ↦ hM (θ + (s : AngleCircle), a) (mem_univ _))
      (integrable_const M)
      (Filter.Eventually.of_forall fun a s _ ↦
        hasDerivAt_addCircle (u := fun ψ ↦ g ψ a) (hg_cd a) θ s)).2
  rw [addCircleDeriv_apply]
  change deriv (fun s : ℝ ↦ ∫ a : α, F s a ∂μ) 0 = _
  rw [hd.deriv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only [F']; simp

/-- Spatial `C¹` regularity of `torusPartDeriv u i` for `C²` functions `u` on `SpatialTorus`. -/
theorem isSmoothSpatial_one_torusPartDeriv {u : SpatialTorus → ℝ} (hu : IsSmoothSpatial 2 u)
    (i : Fin 2) : IsSmoothSpatial 1 (torusPartDeriv u i) := by
  rw [isSmoothSpatial_iff] at hu ⊢
  have heq : torusLift (torusPartDeriv u i) =
      fun z : Fin 2 → ℝ ↦ fderiv ℝ (torusLift u) z (Pi.single i 1) := funext fun z ↦ by
    rw [torusLift_apply,
      torusPartDeriv_coe_eq_fderiv ((hu.of_le one_le_two).differentiable one_ne_zero z)]
  rw [heq]
  have hu' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (torusLift u) := hu
  exact (hu'.fderiv_right le_rfl).clm_apply contDiff_const

/-- Product rule for `torusPartDeriv` against a shifted spatial partial derivative
`y ↦ torusPartDeriv u r (y - b)`. -/
theorem torusPartDeriv_mul_torusPartDeriv_sub {g u : SpatialTorus → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) (hu : IsSmoothSpatial 2 u) (r : Fin 2)
    (x b : SpatialTorus) :
    torusPartDeriv (fun y ↦ g y * torusPartDeriv u r (y - b)) r x =
      torusPartDeriv g r x * torusPartDeriv u r (x - b) +
        g x * torusPartDeriv (torusPartDeriv u r) r (x - b) := by
  rw [torusPartDeriv_mul hg (contDiff_torusLift_sub_const
    ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) b) r x,
    torusPartDeriv_shift_sub]

/-- Product-rule expansion for `∂_r (g(y) ∑_{j ∈ s} ∂_r u(y - b j))`. -/
theorem torusPartDeriv_mul_sum_partDeriv_sub {ι : Type*} (s : Finset ι)
    {g u : SpatialTorus → ℝ} (hg : ContDiff ℝ 1 (torusLift g))
    (hu : IsSmoothSpatial 2 u) (b : ι → SpatialTorus) (r : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun y ↦ g y * ∑ j ∈ s, torusPartDeriv u r (y - b j)) r x =
      torusPartDeriv g r x * ∑ j ∈ s, torusPartDeriv u r (x - b j) +
        g x * ∑ j ∈ s, torusPartDeriv (torusPartDeriv u r) r (x - b j) := by
  have hu_r := (isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)
  rw [show (fun y ↦ g y * ∑ j ∈ s, torusPartDeriv u r (y - b j)) =
      fun y ↦ ∑ j ∈ s, g y * torusPartDeriv u r (y - b j) from
        funext fun _ ↦ Finset.mul_sum _ _ _,
    torusPartDeriv_sum_eq s _
      (fun j _ ↦ contDiff_torusLift_mul hg (contDiff_torusLift_sub_const hu_r (b j))) r x]
  simp_rw [torusPartDeriv_mul_torusPartDeriv_sub hg hu r x]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Phase-space `C¹` regularity of `phaseDerivTheta f` for `C²` functions `f` on `PhaseTorus`. -/
theorem isSmoothPhase_one_phaseDerivTheta {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    IsSmoothPhase 1 (phaseDerivTheta f) := by
  rw [isSmoothPhase_iff] at hf ⊢
  have heq : phaseLift (phaseDerivTheta f) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (phaseLift f) q (0, 1) := funext fun q ↦ by
    rw [phaseLift_apply, phaseDerivTheta_apply, addCircleDeriv_coe]
    have hdiff := (hf.of_le one_le_two).differentiable one_ne_zero q
    have h1 : HasDerivAt (fun s : ℝ ↦ (q.1, s)) (0, (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hfun : (fun s : ℝ ↦ f (fun i ↦ (q.1 i : UnitAddCircle), (s : AngleCircle))) =
        phaseLift f ∘ fun s : ℝ ↦ (q.1, s) := funext fun _ ↦ by simp [phaseLift_apply]
    rw [hfun]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2 h1).deriv
  rw [heq]
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (phaseLift f) := hf
  exact (hf'.fderiv_right le_rfl).clm_apply contDiff_const

/-! ### Pairwise interaction potential and `N`-particle Fokker–Planck operator -/

/-- Pairwise interaction energy `∑_{i < j} u(x_i - x_j)` for `N` particles on `SpatialTorus`. -/
def totalPairPotential (u : SpatialTorus → ℝ) {N : ℕ} (x : Fin N → SpatialTorus) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), u (x p.1 - x p.2)

theorem totalPairPotential_def (u : SpatialTorus → ℝ) (N : ℕ) :
    totalPairPotential u (N := N) = fun x ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), u (x p.1 - x p.2) := by
  rfl

@[simp, grind =]
theorem totalPairPotential_apply (u : SpatialTorus → ℝ) {N : ℕ} (x : Fin N → SpatialTorus) :
    totalPairPotential u x =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), u (x p.1 - x p.2) := by
  rfl

private lemma spatialGrad_u_sub_update {u : SpatialTorus → ℝ}
    (hu_even : ∀ z : SpatialTorus, u (-z) = u z) (a b : SpatialTorus) :
    spatialGrad (fun y ↦ u (a - y)) b = spatialGrad u (b - a) := by
  ext i
  rw [spatialGrad_apply_coord, spatialGrad_apply_coord, torusPartDeriv_apply, torusPartDeriv_apply]
  have heq : (fun s : ℝ ↦ u (a - (b + Pi.single i (s : UnitAddCircle)))) =
      fun s : ℝ ↦ u ((b - a) + Pi.single i (s : UnitAddCircle)) := funext fun s ↦ by
    rw [show a - (b + Pi.single i (s : UnitAddCircle)) =
      -((b - a) + Pi.single i (s : UnitAddCircle)) by abel]
    exact hu_even _
  rw [heq]

private lemma spatialGrad_u_sub_const {u : SpatialTorus → ℝ} (a b : SpatialTorus) :
    spatialGrad (fun y ↦ u (y - b)) a = spatialGrad u (a - b) := by
  ext i
  rw [spatialGrad_apply_coord, spatialGrad_apply_coord, torusPartDeriv_apply, torusPartDeriv_apply]
  have heq : (fun s : ℝ ↦ u (a + Pi.single i (s : UnitAddCircle) - b)) =
      fun s : ℝ ↦ u ((a - b) + Pi.single i (s : UnitAddCircle)) := funext fun s ↦ by
    rw [show a + Pi.single i (s : UnitAddCircle) - b =
      (a - b) + Pi.single i (s : UnitAddCircle) by abel]
  rw [heq]

/-- Tagged-particle gradient of the pairwise interaction energy for an even `C¹` pair potential:
`∇_{x_i} U(x) = ∑_{j ≠ i} ∇ u(x_i - x_j)`. -/
theorem spatialGrad_totalPairPotential_update {N : ℕ} {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 1 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    (x : Fin N → SpatialTorus) (i : Fin N) :
    spatialGrad (fun y ↦ totalPairPotential u (Function.update x i y)) (x i) =
      ∑ j ∈ Finset.univ.erase i, spatialGrad u (x i - x j) := by
  let S : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hu1 : ContDiff ℝ 1 (torusLift u) := (isSmoothSpatial_iff 1 u).1 hu
  have hterm_cd : ∀ p ∈ S, ContDiff ℝ 1 (torusLift fun y : SpatialTorus ↦
      u (Function.update x i y p.1 - Function.update x i y p.2)) := by
    rintro ⟨a, b⟩ hp
    have hab : a ≠ b := ne_of_lt (Finset.mem_filter.1 hp).2
    by_cases ha : a = i
    · subst ha
      rw [show (fun y ↦ u (Function.update x a y a - Function.update x a y b)) =
          fun y ↦ u (y - x b) from
        funext fun y ↦ by rw [Function.update_self, Function.update_of_ne hab.symm]]
      exact contDiff_torusLift_sub_const hu1 (x b)
    · by_cases hb : b = i
      · subst hb
        rw [show (fun y ↦ u (Function.update x b y a - Function.update x b y b)) =
            fun y ↦ u (x a - y) from
          funext fun y ↦ by rw [Function.update_of_ne ha, Function.update_self]]
        exact contDiff_torusLift_const_sub hu1 (x a)
      · rw [show (fun y ↦ u (Function.update x i y a - Function.update x i y b)) =
            fun _ ↦ u (x a - x b) from
          funext fun y ↦ by rw [Function.update_of_ne ha, Function.update_of_ne hb],
          torusLift_const_eq]
        exact contDiff_const
  refine PiLp.ext fun k ↦ ?_
  rw [spatialGrad_apply_coord]
  simp_rw [totalPairPotential_apply]
  rw [torusPartDeriv_sum_eq S _ hterm_cd k (x i)]
  have hdis : Disjoint (S.filter fun p ↦ p.1 = i) (S.filter fun p ↦ p.2 = i) :=
    Finset.disjoint_left.2 fun ⟨a, b⟩ h1 h2 ↦
      (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2.ne
        ((Finset.mem_filter.1 h1).2.trans (Finset.mem_filter.1 h2).2.symm)
  have hfilter_or : S.filter (fun p ↦ p.1 = i ∨ p.2 = i) =
      S.filter (fun p ↦ p.1 = i) ∪ S.filter (fun p ↦ p.2 = i) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 = i ∨ p.2 = i),
    hfilter_or, Finset.sum_union hdis]
  have hthird : ∑ p ∈ S.filter (fun p ↦ ¬(p.1 = i ∨ p.2 = i)),
      torusPartDeriv (fun y ↦ u (Function.update x i y p.1 - Function.update x i y p.2))
        k (x i) = 0 := Finset.sum_eq_zero fun ⟨a, b⟩ hp ↦ by
    obtain ⟨ha, hb⟩ := not_or.1 (Finset.mem_filter.1 hp).2
    rw [show (fun y ↦ u (Function.update x i y a - Function.update x i y b)) =
        fun _ ↦ u (x a - x b) from
      funext fun y ↦ by rw [Function.update_of_ne ha, Function.update_of_ne hb],
      torusPartDeriv_apply]
    exact deriv_const 0 _
  have hleft : ∑ p ∈ S.filter (fun p ↦ p.1 = i),
      torusPartDeriv (fun y ↦ u (Function.update x i y p.1 - Function.update x i y p.2))
        k (x i) =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ i < j),
        (spatialGrad u (x i - x j)).ofLp k := by
    refine Finset.sum_bij (fun p _ ↦ p.2) (fun ⟨a, b⟩ hp ↦ ?_) (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 h ↦ ?_)
      (fun j hj ↦ ⟨(i, j), Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩, rfl⟩, rfl⟩)
      (fun ⟨a, b⟩ hp ↦ ?_)
    · rcases Finset.mem_filter.1 hp with ⟨hpS, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2
        ⟨(Finset.mem_filter.1 hpS).2.ne', Finset.mem_univ _⟩, (Finset.mem_filter.1 hpS).2⟩
    · rcases Finset.mem_filter.1 h1 with ⟨_, rfl⟩; rcases Finset.mem_filter.1 h2 with ⟨_, rfl⟩
      exact Prod.ext rfl h
    · rcases Finset.mem_filter.1 hp with ⟨hpS, rfl⟩
      rw [show (fun y ↦ u (Function.update x a y a - Function.update x a y b)) =
          fun y ↦ u (y - x b) from funext fun y ↦ by
        rw [Function.update_self, Function.update_of_ne (Finset.mem_filter.1 hpS).2.ne.symm],
        ← spatialGrad_apply_coord, spatialGrad_u_sub_const]
  have hright : ∑ p ∈ S.filter (fun p ↦ p.2 = i),
      torusPartDeriv (fun y ↦ u (Function.update x i y p.1 - Function.update x i y p.2))
        k (x i) =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ ¬ i < j),
        (spatialGrad u (x i - x j)).ofLp k := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun ⟨a, b⟩ hp ↦ ?_) (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 h ↦ ?_)
      (fun j hj ↦ ?_) (fun ⟨a, b⟩ hp ↦ ?_)
    · rcases Finset.mem_filter.1 hp with ⟨hpS, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2
        ⟨(Finset.mem_filter.1 hpS).2.ne, Finset.mem_univ _⟩,
        not_lt.2 (Finset.mem_filter.1 hpS).2.le⟩
    · rcases Finset.mem_filter.1 h1 with ⟨_, rfl⟩; rcases Finset.mem_filter.1 h2 with ⟨_, rfl⟩
      exact Prod.ext h rfl
    · rcases Finset.mem_filter.1 hj with ⟨hje, hnot⟩
      exact ⟨(j, i), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        lt_of_le_of_ne (not_lt.1 hnot) (Finset.mem_erase.1 hje).1⟩, rfl⟩, rfl⟩
    · rcases Finset.mem_filter.1 hp with ⟨hpS, rfl⟩
      rw [show (fun y ↦ u (Function.update x b y a - Function.update x b y b)) =
          fun y ↦ u (x a - y) from funext fun y ↦ by
        rw [Function.update_of_ne (Finset.mem_filter.1 hpS).2.ne, Function.update_self],
        ← spatialGrad_apply_coord, spatialGrad_u_sub_update hu_even]
  rw [hthird, add_zero, hleft, hright, Finset.sum_filter_add_sum_filter_not,
    WithLp.ofLp_sum, Finset.sum_apply]

/-- Coordinatewise representation of `∇_{x_i} U` along coordinate `k` as a function of `y`. -/
theorem spatialGrad_totalPairPotential_update_coord {N : ℕ} {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 1 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    (x : Fin N → SpatialTorus) (i : Fin N) (k : Fin 2) :
    (fun y : SpatialTorus ↦
      (spatialGrad (fun z ↦ totalPairPotential u (Function.update x i z)) y).ofLp k) =
      fun y ↦ ∑ j ∈ Finset.univ.erase i, torusPartDeriv u k (y - x j) :=
  funext fun y ↦ by
    have hs := spatialGrad_totalPairPotential_update hu hu_even (Function.update x i y) i
    have hupd_self : (fun z ↦ totalPairPotential u (Function.update (Function.update x i y) i z)) =
        fun z ↦ totalPairPotential u (Function.update x i z) := by
      ext z; congr 1; ext m; by_cases hm : m = i <;> simp [hm]
    rw [hupd_self, Function.update_self] at hs
    rw [hs, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), spatialGrad_apply_coord]

/-- `C¹` torus-lift regularity of the `k`-th coordinate of `∇_{x_i} U` for even `C²` potentials. -/
theorem contDiff_torusLift_totalPairPotential_update_coord {N : ℕ} {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    (x : Fin N → SpatialTorus) (i : Fin N) (k : Fin 2) :
    ContDiff ℝ 1 (torusLift fun y : SpatialTorus ↦
      (spatialGrad (fun z ↦ totalPairPotential u (Function.update x i z)) y).ofLp k) := by
  rw [spatialGrad_totalPairPotential_update_coord (hu.of_le one_le_two) hu_even x i k,
    show (torusLift fun y : SpatialTorus ↦
      ∑ j ∈ Finset.univ.erase i, torusPartDeriv u k (y - x j)) =
      fun z ↦ ∑ j ∈ Finset.univ.erase i, torusLift (fun y ↦ torusPartDeriv u k (y - x j)) z
      from funext fun z ↦ by simp [torusLift_apply]]
  exact ContDiff.sum fun j _ ↦ contDiff_torusLift_sub_const
    ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu k)) (x j)

/-- Periodic lift of an `N`-particle phase-space density to `Fin N → (Fin 2 → ℝ) × ℝ`. -/
def nParticleLift {N : ℕ} (F : (Fin N → PhaseTorus) → ℝ)
    (q : Fin N → (Fin 2 → ℝ) × ℝ) : ℝ :=
  F fun i ↦ (fun j ↦ ((q i).1 j : UnitAddCircle), ((q i).2 : AngleCircle))

theorem nParticleLift_def {N : ℕ} (F : (Fin N → PhaseTorus) → ℝ) :
    nParticleLift F = fun q ↦
      F fun i ↦ (fun j ↦ ((q i).1 j : UnitAddCircle), ((q i).2 : AngleCircle)) := by
  rfl

@[simp, grind =]
theorem nParticleLift_apply {N : ℕ} (F : (Fin N → PhaseTorus) → ℝ)
    (q : Fin N → (Fin 2 → ℝ) × ℝ) :
    nParticleLift F q =
      F fun i ↦ (fun j ↦ ((q i).1 j : UnitAddCircle), ((q i).2 : AngleCircle)) := by
  rfl

/-- `C^n` regularity of an `N`-particle density on `Fin N → PhaseTorus` via its periodic lift. -/
def IsSmoothNParticle (n : WithTop ℕ∞) {N : ℕ} (F : (Fin N → PhaseTorus) → ℝ) : Prop :=
  ContDiff ℝ n (nParticleLift F)

@[simp, grind =]
theorem isSmoothNParticle_iff (n : WithTop ℕ∞) {N : ℕ} (F : (Fin N → PhaseTorus) → ℝ) :
    IsSmoothNParticle n F ↔ ContDiff ℝ n (nParticleLift F) := by
  rfl

/-- Single-particle Fokker–Planck operator term for particle `i` in the `N`-particle system. -/
def nParticleSingleTerm (v₀ DT DR χ : ℝ) (u : SpatialTorus → ℝ) {N : ℕ}
    (F : (Fin N → PhaseTorus) → ℝ) (ξ : Fin N → PhaseTorus) (i : Fin N) : ℝ :=
  spatialDiv (fun y ↦
      DT • spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y -
        (v₀ * F (Function.update ξ i (y, (ξ i).2))) • orientationVec (ξ i).2 +
        (χ * F (Function.update ξ i (y, (ξ i).2))) •
          spatialGrad (fun z ↦ totalPairPotential u
            (Function.update (fun k ↦ (ξ k).1) i z)) y) (ξ i).1 +
    DR * addCircleDeriv
      (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ) (ξ i).2

theorem nParticleSingleTerm_def (v₀ DT DR χ : ℝ) (u : SpatialTorus → ℝ) (N : ℕ)
    (F : (Fin N → PhaseTorus) → ℝ) :
    nParticleSingleTerm v₀ DT DR χ u F = fun ξ i ↦
      spatialDiv (fun y ↦
          DT • spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y -
            (v₀ * F (Function.update ξ i (y, (ξ i).2))) • orientationVec (ξ i).2 +
            (χ * F (Function.update ξ i (y, (ξ i).2))) •
              spatialGrad (fun z ↦ totalPairPotential u
                (Function.update (fun k ↦ (ξ k).1) i z)) y) (ξ i).1 +
        DR * addCircleDeriv
          (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ)
          (ξ i).2 := by
  rfl

@[simp, grind =]
theorem nParticleSingleTerm_apply (v₀ DT DR χ : ℝ) (u : SpatialTorus → ℝ) {N : ℕ}
    (F : (Fin N → PhaseTorus) → ℝ) (ξ : Fin N → PhaseTorus) (i : Fin N) :
    nParticleSingleTerm v₀ DT DR χ u F ξ i =
      spatialDiv (fun y ↦
          DT • spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y -
            (v₀ * F (Function.update ξ i (y, (ξ i).2))) • orientationVec (ξ i).2 +
            (χ * F (Function.update ξ i (y, (ξ i).2))) •
              spatialGrad (fun z ↦ totalPairPotential u
                (Function.update (fun k ↦ (ξ k).1) i z)) y) (ξ i).1 +
        DR * addCircleDeriv
          (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ)
          (ξ i).2 := by
  rfl

/-- `N`-particle Fokker–Planck right-hand side on `(PhaseTorus)^N`:
`∑_i (∇_{x_i} · [D_T ∇_{x_i} F - v₀ e(θ_i) F + χ ∇_{x_i} U(x) F] + D_R ∂_{θ_i}^2 F)`. -/
def nParticleFokkerPlanckRHS (v₀ DT DR χ : ℝ) (u : SpatialTorus → ℝ) {N : ℕ}
    (F : (Fin N → PhaseTorus) → ℝ) (ξ : Fin N → PhaseTorus) : ℝ :=
  ∑ i : Fin N, nParticleSingleTerm v₀ DT DR χ u F ξ i

theorem nParticleFokkerPlanckRHS_def (v₀ DT DR χ : ℝ) (u : SpatialTorus → ℝ) (N : ℕ)
    (F : (Fin N → PhaseTorus) → ℝ) :
    nParticleFokkerPlanckRHS v₀ DT DR χ u F = fun ξ ↦
      ∑ i : Fin N,
        (spatialDiv (fun y ↦
            DT • spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y -
              (v₀ * F (Function.update ξ i (y, (ξ i).2))) • orientationVec (ξ i).2 +
              (χ * F (Function.update ξ i (y, (ξ i).2))) •
                spatialGrad (fun z ↦ totalPairPotential u
                  (Function.update (fun k ↦ (ξ k).1) i z)) y) (ξ i).1 +
          DR * addCircleDeriv
            (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ)
            (ξ i).2) := by
  rfl

@[simp, grind =]
theorem nParticleFokkerPlanckRHS_apply (v₀ DT DR χ : ℝ) (u : SpatialTorus → ℝ) {N : ℕ}
    (F : (Fin N → PhaseTorus) → ℝ) (ξ : Fin N → PhaseTorus) :
    nParticleFokkerPlanckRHS v₀ DT DR χ u F ξ =
      ∑ i : Fin N,
        (spatialDiv (fun y ↦
            DT • spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y -
              (v₀ * F (Function.update ξ i (y, (ξ i).2))) • orientationVec (ξ i).2 +
              (χ * F (Function.update ξ i (y, (ξ i).2))) •
                spatialGrad (fun z ↦ totalPairPotential u
                  (Function.update (fun k ↦ (ξ k).1) i z)) y) (ξ i).1 +
          DR * addCircleDeriv
            (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ)
            (ξ i).2) := by
  rfl

/-- Expansion of `nParticleFokkerPlanckRHS` as a sum of `nParticleSingleTerm` contributions. -/
theorem nParticleFokkerPlanckRHS_eq_sum_nParticleSingleTerm (v₀ DT DR χ : ℝ)
    (u : SpatialTorus → ℝ) {N : ℕ} (F : (Fin N → PhaseTorus) → ℝ)
    (ξ : Fin N → PhaseTorus) :
    nParticleFokkerPlanckRHS v₀ DT DR χ u F ξ =
      ∑ i : Fin N, nParticleSingleTerm v₀ DT DR χ u F ξ i := by
  rfl

/-- BBGKY first-hierarchy interaction flux
`G(ξ₁) = χ (N - 1) ∫_Υ F₂(ξ₁, ξ₂) ∇_{x₁} u(x₁ - x₂) dξ₂`. -/
def bbgkyInteractionFlux (χ : ℝ) (N : ℕ) (u : SpatialTorus → ℝ)
    (F₂ : PhaseTorus × PhaseTorus → ℝ) (ξ₁ : PhaseTorus) : Vec2 :=
  (χ * (N - 1 : ℝ)) • ∫ ξ₂ : PhaseTorus, F₂ (ξ₁, ξ₂) • spatialGrad u (ξ₁.1 - ξ₂.1)

theorem bbgkyInteractionFlux_def (χ : ℝ) (N : ℕ) (u : SpatialTorus → ℝ)
    (F₂ : PhaseTorus × PhaseTorus → ℝ) :
    bbgkyInteractionFlux χ N u F₂ = fun ξ₁ ↦
      (χ * (N - 1 : ℝ)) • ∫ ξ₂ : PhaseTorus, F₂ (ξ₁, ξ₂) • spatialGrad u (ξ₁.1 - ξ₂.1) := by
  rfl

@[simp, grind =]
theorem bbgkyInteractionFlux_apply (χ : ℝ) (N : ℕ) (u : SpatialTorus → ℝ)
    (F₂ : PhaseTorus × PhaseTorus → ℝ) (ξ₁ : PhaseTorus) :
    bbgkyInteractionFlux χ N u F₂ ξ₁ =
      (χ * (N - 1 : ℝ)) • ∫ ξ₂ : PhaseTorus, F₂ (ξ₁, ξ₂) • spatialGrad u (ξ₁.1 - ξ₂.1) := by
  rfl

/-! ### `N`-particle directional derivative continuity and marginal regularity -/

private abbrev LiftCoord := (Fin 2 → ℝ) × ℝ

private def liftPhase (p : LiftCoord) : PhaseTorus :=
  (fun j ↦ (p.1 j : UnitAddCircle), (p.2 : AngleCircle))

private def liftNPhase {N : ℕ} (q : Fin N → LiftCoord) : Fin N → PhaseTorus :=
  fun i ↦ liftPhase (q i)

private lemma isOpenQuotientMap_liftPhase : IsOpenQuotientMap liftPhase :=
  isOpenQuotientMap_coe.prodMap QuotientAddGroup.isOpenQuotientMap_mk

private lemma isOpenQuotientMap_nParticle {N : ℕ} : IsOpenQuotientMap (@liftNPhase N) :=
  IsOpenQuotientMap.piMap fun _ ↦ isOpenQuotientMap_liftPhase

/-- Any `C^n` `N`-particle density on `Fin N → PhaseTorus` is continuous. -/
theorem continuous_of_isSmoothNParticle {n : WithTop ℕ∞} {N : ℕ}
    {F : (Fin N → PhaseTorus) → ℝ} (hF : IsSmoothNParticle n F) : Continuous F :=
  isOpenQuotientMap_nParticle.isQuotientMap.continuous_iff.2 hF.continuous

private lemma nParticleLift_rep {N : ℕ} (ξ : Fin N → PhaseTorus) :
    ∃ q : Fin N → LiftCoord, liftNPhase q = ξ :=
  ⟨fun i ↦ (fun j ↦ ((ξ i).1 j).out, (ξ i).2.out), by ext i <;> simp [liftNPhase, liftPhase]⟩

/-- Freezing all coordinates except particle `i` preserves `C²` regularity on `PhaseTorus`. -/
theorem isSmoothPhase_slice_nParticle {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF : IsSmoothNParticle 2 F) (i : Fin N) (ξ : Fin N → PhaseTorus) :
    IsSmoothPhase 2 fun η : PhaseTorus ↦ F (Function.update ξ i η) := by
  rw [isSmoothNParticle_iff] at hF
  rw [isSmoothPhase_iff]
  obtain ⟨q, rfl⟩ := nParticleLift_rep ξ
  have heq : phaseLift (fun η : PhaseTorus ↦ F (Function.update (liftNPhase q) i η)) =
      fun p : LiftCoord ↦ nParticleLift F (Function.update q i p) := funext fun p ↦ by
    rw [phaseLift_apply, nParticleLift_apply]
    congr 1; funext k; by_cases hk : k = i <;> simp [liftNPhase, liftPhase, hk]
  rw [heq]
  have hupd : ContDiff ℝ 2 (fun p : LiftCoord ↦ Function.update q i p) :=
    contDiff_pi.2 fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [Function.update_self]; exact contDiff_id
      · simp only [Function.update_of_ne hk]; exact contDiff_const
  exact hF.comp hupd

private def singleSpatialCLM {N : ℕ} (i : Fin N) : (Fin 2 → ℝ) →L[ℝ] (Fin N → LiftCoord) :=
  let lm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin N → LiftCoord) :=
    (LinearMap.single ℝ (fun _ : Fin N ↦ LiftCoord) i).comp (LinearMap.inl ℝ (Fin 2 → ℝ) ℝ)
  have hcont : Continuous lm := continuous_pi fun m ↦ by
    by_cases hm : m = i
    · subst hm
      simp only [lm, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.single_apply,
        Pi.single_eq_same]
      exact continuous_id.prodMk continuous_const
    · simp only [lm, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_of_ne hm]
      exact continuous_const
  ⟨lm, hcont⟩

private lemma hasFDerivAt_update_spatial {N : ℕ} (q : Fin N → LiftCoord) (i : Fin N) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ Function.update q i (z, (q i).2))
      (singleSpatialCLM i) (q i).1 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hz : (fun h : Fin 2 → ℝ ↦
      Function.update q i ((q i).1 + h, (q i).2) - Function.update q i ((q i).1, (q i).2) -
        singleSpatialCLM i h) = fun _ ↦ 0 := funext fun h ↦ by
    funext m; by_cases hm : m = i
    · subst hm; ext <;> simp [singleSpatialCLM]
    · simp [singleSpatialCLM, hm]
  rw [hz]; exact Asymptotics.isLittleO_zero _ _

private lemma hasDerivAt_update_angle {N : ℕ} (q : Fin N → LiftCoord) (i : Fin N) :
    HasDerivAt (fun r : ℝ ↦ Function.update q i ((q i).1, r))
      (Pi.single i ((0 : Fin 2 → ℝ), (1 : ℝ)) : Fin N → LiftCoord) (q i).2 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  let d : Fin N → LiftCoord := Pi.single i ((0 : Fin 2 → ℝ), (1 : ℝ))
  have hz : (fun h : ℝ ↦
      Function.update q i ((q i).1, (q i).2 + h) - Function.update q i ((q i).1, (q i).2) -
        h • d) = fun _ ↦ 0 := funext fun h ↦ by
    funext m; by_cases hm : m = i
    · subst hm; ext <;> simp [d]
    · simp [d, hm]
  rw [hz]; exact Asymptotics.isLittleO_zero _ _

private lemma hasFDerivAt_nParticle_fderiv {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF : ContDiff ℝ 2 (nParticleLift F)) (q : Fin N → LiftCoord) (dvec : Fin N → LiftCoord) :
    HasFDerivAt (fun w ↦ fderiv ℝ (nParticleLift F) w dvec)
      ((ContinuousLinearMap.apply ℝ ℝ dvec).comp (fderiv ℝ (fderiv ℝ (nParticleLift F)) q)) q :=
  have hF' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (nParticleLift F) := hF
  (ContinuousLinearMap.apply ℝ ℝ dvec).hasFDerivAt.comp q
    (((hF'.fderiv_right le_rfl).differentiable one_ne_zero q).hasFDerivAt)

private lemma continuous_nParticle_secondFDeriv {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF : ContDiff ℝ 2 (nParticleLift F)) (dvec : Fin N → LiftCoord) :
    Continuous fun q ↦ fderiv ℝ (fderiv ℝ (nParticleLift F)) q dvec dvec :=
  have hF' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (nParticleLift F) := hF
  (((hF'.fderiv_right le_rfl).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const

private lemma nParticle_x_dir_deriv_eq {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF1 : ContDiff ℝ 1 (nParticleLift F)) (i : Fin N) (k : Fin 2) (q : Fin N → LiftCoord) :
    torusPartDeriv (fun y ↦ F (Function.update (liftNPhase q) i (y, (liftNPhase q i).2))) k
        (liftNPhase q i).1 =
      fderiv ℝ (nParticleLift F) q (Pi.single i (Pi.single k 1, 0)) := by
  have hcomp : torusLift (fun y : SpatialTorus ↦
      F (Function.update (liftNPhase q) i (y, (liftNPhase q i).2))) =
      nParticleLift F ∘ fun z : Fin 2 → ℝ ↦ Function.update q i (z, (q i).2) :=
    funext fun z ↦ by
      rw [torusLift_apply, Function.comp_apply, nParticleLift_apply]
      congr 1; funext m; by_cases hm : m = i <;> simp [liftNPhase, liftPhase, hm]
  have hφ0 : Function.update q i ((q i).1, (q i).2) = q := by
    funext m; by_cases hm : m = i <;> simp [hm]
  have hc := (by rw [hφ0]; exact (hF1.differentiable one_ne_zero q).hasFDerivAt :
      HasFDerivAt (nParticleLift F) (fderiv ℝ (nParticleLift F) q)
        (Function.update q i ((q i).1, (q i).2))).comp (q i).1 (hasFDerivAt_update_spatial q i)
  rw [← hcomp] at hc
  change torusPartDeriv (fun y ↦ F (Function.update (liftNPhase q) i (y, (liftNPhase q i).2))) k
      (fun j ↦ ((q i).1 j : UnitAddCircle)) = _
  rw [torusPartDeriv_coe_eq_fderiv hc.differentiableAt, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply]; congr 1

/-- Continuity of the first spatial partial derivative of a `C²` `N`-particle density. -/
theorem continuous_nParticle_partDeriv {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF : IsSmoothNParticle 2 F) (i : Fin N) (k : Fin 2) :
    Continuous fun ξ : Fin N → PhaseTorus ↦
      torusPartDeriv (fun y ↦ F (Function.update ξ i (y, (ξ i).2))) k (ξ i).1 := by
  rw [isSmoothNParticle_iff] at hF
  refine isOpenQuotientMap_nParticle.isQuotientMap.continuous_iff.2 ?_
  rw [show ((fun ξ : Fin N → PhaseTorus ↦
        torusPartDeriv (fun y ↦ F (Function.update ξ i (y, (ξ i).2))) k (ξ i).1) ∘
        liftNPhase) =
      fun q ↦ fderiv ℝ (nParticleLift F) q (Pi.single i (Pi.single k 1, 0)) from
    funext fun q ↦ nParticle_x_dir_deriv_eq (hF.of_le one_le_two) i k q]
  exact ((hF.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Continuity of the diagonal second spatial partial derivative of a `C²` `N`-particle
density. -/
theorem continuous_nParticle_secondPartDeriv {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF : IsSmoothNParticle 2 F) (i : Fin N) (k : Fin 2) :
    Continuous fun ξ : Fin N → PhaseTorus ↦
      torusPartDeriv (fun y ↦
        torusPartDeriv (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) k y) k (ξ i).1 := by
  rw [isSmoothNParticle_iff] at hF
  refine isOpenQuotientMap_nParticle.isQuotientMap.continuous_iff.2 ?_
  let dvec : Fin N → LiftCoord := Pi.single i (Pi.single k 1, 0)
  rw [show ((fun ξ : Fin N → PhaseTorus ↦
        torusPartDeriv (fun y ↦
          torusPartDeriv (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) k y) k (ξ i).1) ∘
        liftNPhase) = fun q ↦ fderiv ℝ (fderiv ℝ (nParticleLift F)) q dvec dvec from
      funext fun q ↦ by
    dsimp only [Function.comp_apply]
    have h1 : ∀ z : Fin 2 → ℝ, torusLift (fun y : SpatialTorus ↦ torusPartDeriv
        (fun w ↦ F (Function.update (liftNPhase q) i (w, (liftNPhase q i).2))) k y) z =
        fderiv ℝ (nParticleLift F) (Function.update q i (z, (q i).2)) dvec := fun z ↦ by
      rw [torusLift_apply,
        show (fun w ↦ F (Function.update (liftNPhase q) i (w, (liftNPhase q i).2))) =
          fun w ↦ F (Function.update (liftNPhase (Function.update q i (z, (q i).2))) i
            (w, (liftNPhase (Function.update q i (z, (q i).2)) i).2)) from funext fun w ↦ by
          congr 1; funext m; by_cases hm : m = i <;> simp [liftNPhase, liftPhase, hm],
        show (fun j ↦ (z j : UnitAddCircle)) =
          (liftNPhase (Function.update q i (z, (q i).2)) i).1 from by simp [liftNPhase, liftPhase]]
      exact nParticle_x_dir_deriv_eq (hF.of_le one_le_two) i k _
    have hφ0 : Function.update q i ((q i).1, (q i).2) = q := by
      funext m; by_cases hm : m = i <;> simp [hm]
    have hc := (by rw [hφ0]; exact hasFDerivAt_nParticle_fderiv hF q dvec :
        HasFDerivAt (fun w ↦ fderiv ℝ (nParticleLift F) w dvec) _
          (Function.update q i ((q i).1, (q i).2))).comp (q i).1 (hasFDerivAt_update_spatial q i)
    rw [show ((fun w ↦ fderiv ℝ (nParticleLift F) w dvec) ∘
        fun z : Fin 2 → ℝ ↦ Function.update q i (z, (q i).2)) =
        torusLift (fun y : SpatialTorus ↦ torusPartDeriv (fun w ↦
          F (Function.update (liftNPhase q) i (w, (liftNPhase q i).2))) k y) from
      (funext h1).symm] at hc
    change torusPartDeriv (fun y ↦ torusPartDeriv (fun w ↦
      F (Function.update (liftNPhase q) i (w, (liftNPhase q i).2))) k y) k
      (fun j ↦ ((q i).1 j : UnitAddCircle)) = _
    rw [torusPartDeriv_coe_eq_fderiv hc.differentiableAt, hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [show singleSpatialCLM i (Pi.single k 1) = dvec from by
      funext m; by_cases hm : m = i <;> simp [singleSpatialCLM, dvec, hm]]]
  exact continuous_nParticle_secondFDeriv hF dvec

private lemma nParticle_theta_dir_deriv_eq {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF1 : ContDiff ℝ 1 (nParticleLift F)) (i : Fin N) (q : Fin N → LiftCoord) :
    addCircleDeriv (fun ϕ ↦ F (Function.update (liftNPhase q) i ((liftNPhase q i).1, ϕ)))
        (liftNPhase q i).2 =
      fderiv ℝ (nParticleLift F) q (Pi.single i (0, 1)) := by
  have hcomp : (fun r : ℝ ↦
      F (Function.update (liftNPhase q) i ((liftNPhase q i).1, (r : AngleCircle)))) =
      nParticleLift F ∘ fun r : ℝ ↦ Function.update q i ((q i).1, r) := funext fun r ↦ by
    rw [Function.comp_apply, nParticleLift_apply]
    congr 1; funext m; by_cases hm : m = i <;> simp [liftNPhase, liftPhase, hm]
  have hφ0 : Function.update q i ((q i).1, (q i).2) = q := by
    funext m; by_cases hm : m = i <;> simp [hm]
  have hF_fd : HasFDerivAt (nParticleLift F) (fderiv ℝ (nParticleLift F) q)
      (Function.update q i ((q i).1, (q i).2)) := by
    rw [hφ0]; exact (hF1.differentiable one_ne_zero q).hasFDerivAt
  change addCircleDeriv
      (fun ϕ ↦ F (Function.update (liftNPhase q) i ((liftNPhase q i).1, ϕ)))
      ((q i).2 : AngleCircle) = _
  rw [addCircleDeriv_coe, hcomp,
    (hF_fd.comp_hasDerivAt (q i).2 (hasDerivAt_update_angle q i)).deriv]

/-- Continuity of the first angular derivative of a `C²` `N`-particle density. -/
theorem continuous_nParticle_thetaDeriv {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF : IsSmoothNParticle 2 F) (i : Fin N) :
    Continuous fun ξ : Fin N → PhaseTorus ↦
      addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) (ξ i).2 := by
  rw [isSmoothNParticle_iff] at hF
  refine isOpenQuotientMap_nParticle.isQuotientMap.continuous_iff.2 ?_
  rw [show ((fun ξ : Fin N → PhaseTorus ↦
        addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) (ξ i).2) ∘
        liftNPhase) = fun q ↦ fderiv ℝ (nParticleLift F) q (Pi.single i (0, 1)) from
    funext fun q ↦ nParticle_theta_dir_deriv_eq (hF.of_le one_le_two) i q]
  exact ((hF.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Continuity of the second angular derivative of a `C²` `N`-particle density. -/
theorem continuous_nParticle_secondThetaDeriv {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ}
    (hF : IsSmoothNParticle 2 F) (i : Fin N) :
    Continuous fun ξ : Fin N → PhaseTorus ↦
      addCircleDeriv
        (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ) (ξ i).2 := by
  rw [isSmoothNParticle_iff] at hF
  refine isOpenQuotientMap_nParticle.isQuotientMap.continuous_iff.2 ?_
  let dvec : Fin N → LiftCoord := Pi.single i (0, 1)
  rw [show ((fun ξ : Fin N → PhaseTorus ↦ addCircleDeriv
        (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ) (ξ i).2) ∘
        liftNPhase) = fun q ↦ fderiv ℝ (fderiv ℝ (nParticleLift F)) q dvec dvec from
      funext fun q ↦ by
    dsimp only [Function.comp_apply]
    have h1 : ∀ s : ℝ,
        addCircleDeriv (fun ϕ ↦ F (Function.update (liftNPhase q) i ((liftNPhase q i).1, ϕ)))
          (s : AngleCircle) =
          fderiv ℝ (nParticleLift F) (Function.update q i ((q i).1, s)) dvec := fun s ↦ by
      rw [show (fun ϕ ↦ F (Function.update (liftNPhase q) i ((liftNPhase q i).1, ϕ))) =
          fun ϕ ↦ F (Function.update (liftNPhase (Function.update q i ((q i).1, s))) i
            ((liftNPhase (Function.update q i ((q i).1, s)) i).1, ϕ)) from funext fun ϕ ↦ by
          congr 1; funext m; by_cases hm : m = i <;> simp [liftNPhase, liftPhase, hm],
        show (s : AngleCircle) = (liftNPhase (Function.update q i ((q i).1, s)) i).2 from
          by simp [liftNPhase, liftPhase]]
      exact nParticle_theta_dir_deriv_eq (hF.of_le one_le_two) i _
    have hφ0 : Function.update q i ((q i).1, (q i).2) = q := by
      funext m; by_cases hm : m = i <;> simp [hm]
    have hc := (by rw [hφ0]; exact hasFDerivAt_nParticle_fderiv hF q dvec :
        HasFDerivAt (fun w ↦ fderiv ℝ (nParticleLift F) w dvec) _
          (Function.update q i ((q i).1, (q i).2))).comp_hasDerivAt (q i).2
        (hasDerivAt_update_angle q i)
    change addCircleDeriv (fun ψ ↦ addCircleDeriv (fun ϕ ↦
        F (Function.update (liftNPhase q) i ((liftNPhase q i).1, ϕ))) ψ)
      ((q i).2 : AngleCircle) = _
    rw [addCircleDeriv_coe, funext h1]
    exact hc.deriv]
  exact continuous_nParticle_secondFDeriv hF dvec

/-- Coordinatewise expansion of `nParticleSingleTerm` for a `C²` density and even `C²`
potential. -/
theorem nParticleSingleTerm_eq (v₀ DT DR χ : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F)
    (ξ : Fin N → PhaseTorus) (i : Fin N) :
    nParticleSingleTerm v₀ DT DR χ u F ξ i =
      -v₀ * ∑ r : Fin 2,
          torusPartDeriv (fun y ↦ F (Function.update ξ i (y, (ξ i).2))) r (ξ i).1 *
            (orientationVec (ξ i).2).ofLp r +
        DT * ∑ r : Fin 2,
          torusPartDeriv (fun y ↦
            torusPartDeriv (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) r y) r (ξ i).1 +
        DR * addCircleDeriv
          (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ) (ξ i).2 +
        χ * ∑ r : Fin 2,
          torusPartDeriv (fun y ↦ F (Function.update ξ i (y, (ξ i).2)) *
            ∑ j ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ j).1)) r (ξ i).1 := by
  rw [nParticleSingleTerm_apply]
  have hU_y := spatialGrad_totalPairPotential_update_coord (hu.of_le one_le_two) hu_even
    (fun m ↦ (ξ m).1) i
  have hU_cd := contDiff_torusLift_totalPairPotential_update_coord hu hu_even (fun m ↦ (ξ m).1) i
  have hF_y : ContDiff ℝ 1 (torusLift fun y ↦ F (Function.update ξ i (y, (ξ i).2))) :=
    ((isSmoothSpatial_iff 2 _).1
      ((isSmoothPhase_slice_nParticle hF i ξ).spatialSlice (ξ i).2)).of_le one_le_two
  have hF_grad : ∀ k : Fin 2, ContDiff ℝ 1 (torusLift fun y : SpatialTorus ↦
      (spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y).ofLp k) := fun k ↦ by
    rw [show (fun y ↦ (spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y).ofLp k) =
        torusPartDeriv (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) k from
      funext fun y ↦ spatialGrad_apply_coord _ y k]
    exact (isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv
      ((isSmoothPhase_slice_nParticle hF i ξ).spatialSlice (ξ i).2) k)
  have h1 : ∀ k : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
      (DT • spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y).ofLp k) :=
    fun k ↦ by simpa [PiLp.smul_apply, smul_eq_mul] using contDiff_torusLift_const_mul (hF_grad k)
  have h2 : ∀ k : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
      ((v₀ * F (Function.update ξ i (y, (ξ i).2))) • orientationVec (ξ i).2).ofLp k) :=
    fun k ↦ by
      simpa [PiLp.smul_apply, smul_eq_mul, mul_comm, mul_assoc, mul_left_comm] using
        contDiff_torusLift_const_mul (c := v₀ * (orientationVec (ξ i).2).ofLp k) hF_y
  have h12 : ∀ k : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
      (DT • spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y -
        (v₀ * F (Function.update ξ i (y, (ξ i).2))) • orientationVec (ξ i).2).ofLp k) :=
    fun k ↦ by simpa [PiLp.sub_apply] using contDiff_torusLift_sub (h1 k) (h2 k)
  have h3 : ∀ k : Fin 2, ContDiff ℝ 1 (torusLift fun y ↦
      ((χ * F (Function.update ξ i (y, (ξ i).2))) •
        spatialGrad (fun z ↦ totalPairPotential u
          (Function.update (fun m ↦ (ξ m).1) i z)) y).ofLp k) := fun k ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using
      contDiff_torusLift_mul (contDiff_torusLift_const_mul hF_y) (hU_cd k)
  rw [spatialDiv_add_eq h12 h3, spatialDiv_sub_eq h1 h2]
  simp only [spatialDiv_apply]
  have ht1 : ∑ r : Fin 2, torusPartDeriv (fun y ↦
      (DT • spatialGrad (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) y).ofLp r) r (ξ i).1 =
      DT * ∑ r : Fin 2, torusPartDeriv (fun y ↦
        torusPartDeriv (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) r y) r (ξ i).1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simpa only [PiLp.smul_apply, smul_eq_mul, spatialGrad_apply_coord] using
      torusPartDeriv_const_mul_left DT _ r (ξ i).1
  have ht2 : ∑ r : Fin 2, torusPartDeriv (fun y ↦
      ((v₀ * F (Function.update ξ i (y, (ξ i).2))) • orientationVec (ξ i).2).ofLp r) r (ξ i).1 =
      v₀ * ∑ r : Fin 2, torusPartDeriv (fun y ↦ F (Function.update ξ i (y, (ξ i).2))) r (ξ i).1 *
        (orientationVec (ξ i).2).ofLp r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (fun y ↦ ((v₀ * F (Function.update ξ i (y, (ξ i).2))) •
        orientationVec (ξ i).2).ofLp r) = fun y ↦ (v₀ * (orientationVec (ξ i).2).ofLp r) *
          F (Function.update ξ i (y, (ξ i).2)) from
      funext fun _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring,
      torusPartDeriv_const_mul_left]; ring
  have ht3 : ∑ r : Fin 2, torusPartDeriv (fun y ↦
      ((χ * F (Function.update ξ i (y, (ξ i).2))) • spatialGrad (fun z ↦ totalPairPotential u
        (Function.update (fun m ↦ (ξ m).1) i z)) y).ofLp r) r (ξ i).1 =
      χ * ∑ r : Fin 2, torusPartDeriv (fun y ↦ F (Function.update ξ i (y, (ξ i).2)) *
        ∑ j ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ j).1)) r (ξ i).1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (fun y ↦ ((χ * F (Function.update ξ i (y, (ξ i).2))) •
        spatialGrad (fun z ↦ totalPairPotential u
          (Function.update (fun m ↦ (ξ m).1) i z)) y).ofLp r) =
        fun y ↦ χ * (F (Function.update ξ i (y, (ξ i).2)) *
          ∑ j ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ j).1)) from funext fun y ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, congrFun (hU_y r) y]; ring,
      torusPartDeriv_const_mul_left]
  rw [ht1, ht2, ht3]; ring

/-- Continuity of the single-particle Fokker–Planck contribution `nParticleSingleTerm` for a `C²`
`N`-particle density and an even `C²` pair potential. -/
theorem continuous_nParticle_singleFluxDiv (v₀ DT DR χ : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    {N : ℕ} {F : (Fin N → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F) (i : Fin N) :
    Continuous fun ξ : Fin N → PhaseTorus ↦ nParticleSingleTerm v₀ DT DR χ u F ξ i := by
  have hu1 : ContDiff ℝ 1 (torusLift u) := (isSmoothSpatial_iff 1 u).1 (hu.of_le one_le_two)
  have hF_cont : Continuous F := continuous_of_isSmoothNParticle hF
  rw [show (fun ξ : Fin N → PhaseTorus ↦ nParticleSingleTerm v₀ DT DR χ u F ξ i) = fun ξ ↦
      -v₀ * ∑ r : Fin 2,
          torusPartDeriv (fun y ↦ F (Function.update ξ i (y, (ξ i).2))) r (ξ i).1 *
            (orientationVec (ξ i).2).ofLp r +
        DT * ∑ r : Fin 2,
          torusPartDeriv (fun y ↦
            torusPartDeriv (fun z ↦ F (Function.update ξ i (z, (ξ i).2))) r y) r (ξ i).1 +
        DR * addCircleDeriv
          (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Function.update ξ i ((ξ i).1, ϕ))) ψ) (ξ i).2 +
        χ * ∑ r : Fin 2,
          (torusPartDeriv (fun y ↦ F (Function.update ξ i (y, (ξ i).2))) r (ξ i).1 *
              ∑ j ∈ Finset.univ.erase i, torusPartDeriv u r ((ξ i).1 - (ξ j).1) +
            F ξ * ∑ j ∈ Finset.univ.erase i,
              torusPartDeriv (torusPartDeriv u r) r ((ξ i).1 - (ξ j).1)) from funext fun ξ ↦ by
    rw [nParticleSingleTerm_eq v₀ DT DR χ hu hu_even hF ξ i]
    have hF_y : ContDiff ℝ 1 (torusLift fun y ↦ F (Function.update ξ i (y, (ξ i).2))) :=
      ((isSmoothSpatial_iff 2 _).1
        ((isSmoothPhase_slice_nParticle hF i ξ).spatialSlice (ξ i).2)).of_le one_le_two
    congr 1; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [torusPartDeriv_mul_sum_partDeriv_sub (Finset.univ.erase i) hF_y hu
      (fun j ↦ (ξ j).1) r (ξ i).1,
      show F (Function.update ξ i ((ξ i).1, (ξ i).2)) = F ξ from
        congrArg F (Function.update_eq_self i ξ)]]
  have hsub : ∀ j : Fin N, Continuous fun ξ : Fin N → PhaseTorus ↦ (ξ i).1 - (ξ j).1 :=
    fun j ↦ (continuous_fst.comp (continuous_apply i)).sub
      (continuous_fst.comp (continuous_apply j))
  refine (((Continuous.add ?_ ?_).add ?_).add ?_)
  · exact continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      (continuous_nParticle_partDeriv hF i r).mul
        ((continuous_orientationVec_coord r).comp (continuous_snd.comp (continuous_apply i))))
  · exact continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      continuous_nParticle_secondPartDeriv hF i r)
  · exact continuous_const.mul (continuous_nParticle_secondThetaDeriv hF i)
  · exact continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      ((continuous_nParticle_partDeriv hF i r).mul (continuous_finsetSum _ fun j _ ↦
        (continuous_torusPartDeriv hu1 r).comp (hsub j))).add (hF_cont.mul
        (continuous_finsetSum _ fun j _ ↦ (continuous_torusPartDeriv
          ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) r).comp
          (hsub j))))

/-- Integrability of each single-particle Fokker–Planck contribution with particle `1` fixed. -/
theorem integrable_nParticle_term (v₀ DT DR χ : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    {N : ℕ} {F : (Fin (N + 1) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F)
    (ξ₁ : PhaseTorus) (i : Fin (N + 1)) :
    Integrable (fun η : Fin N → PhaseTorus ↦
      nParticleSingleTerm v₀ DT DR χ u F (Fin.cons ξ₁ η) i) volume := by
  have : OpensMeasurableSpace PhaseTorus := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin N → PhaseTorus) := Pi.opensMeasurableSpace
  have hc := (continuous_nParticle_singleFluxDiv v₀ DT DR χ hu hu_even hF i).comp
    (continuous_const.finCons (f := fun _ : Fin N → PhaseTorus ↦ ξ₁) continuous_id)
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma contDiff_integral_phaseTorus_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ∞} {G : E → PhaseTorus → ℝ}
    (hG : ContDiff ℝ n (fun p : E × LiftCoord ↦ G p.1 (liftPhase p.2))) :
    ContDiff ℝ n (fun x : E ↦ ∫ ξ : PhaseTorus, G x ξ) := by
  have hGc : Continuous (Function.uncurry G) :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_liftPhase).isQuotientMap.continuous_iff.2
      (by simpa [Function.comp_def, Function.uncurry] using hG.continuous)
  have hsplit : ∀ x : E, (∫ ξ : PhaseTorus, G x ξ) =
      ∫ y₁ in Ioc (0 : ℝ) 1, ∫ y₂ in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) (2 * Real.pi),
        G x (![(y₁ : UnitAddCircle), (y₂ : UnitAddCircle)], (s : AngleCircle)) := fun x ↦ by
    have hGx : Continuous (G x) := hGc.comp (continuous_const.prodMk continuous_id)
    rw [integral_phaseTorus_eq hGx]
    simp_rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun θ ↦ G x (_, θ)),
      zero_add, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [← (volume_preserving_finTwoArrow UnitAddCircle).symm.integral_comp']
    have he : ∀ p : UnitAddCircle × UnitAddCircle,
        (MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm p = ![p.1, p.2] := fun p ↦ by
      ext i; fin_cases i <;> rfl
    simp_rw [he]
    have hc1 : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
        ∫ s in Ioc (0 : ℝ) (2 * Real.pi), G x (![p.1, p.2], (s : AngleCircle)) := by
      have hmap : Continuous fun q : (UnitAddCircle × UnitAddCircle) × ℝ ↦
          G x (![q.1.1, q.1.2], (q.2 : AngleCircle)) :=
        hGx.comp ((continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_fst.comp continuous_fst;
            exact continuous_snd.comp continuous_fst]).prodMk
          (QuotientAddGroup.continuous_mk.comp continuous_snd))
      obtain ⟨M, hM⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn
        (hmap.continuousOn : ContinuousOn _ (univ ×ˢ Icc 0 (2 * Real.pi)))
      exact continuous_of_dominated (bound := fun _ ↦ M)
        (fun p ↦ (hmap.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun p ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          hM (p, s) ⟨mem_univ _, Ioc_subset_Icc_self hs⟩)
        (integrable_const M)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦
          hmap.comp (continuous_id.prodMk continuous_const))
    rw [show (volume : Measure (UnitAddCircle × UnitAddCircle)) = volume.prod volume from rfl,
      integral_prod _ (hc1.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp_rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add,
      intervalIntegral.integral_of_le zero_le_one]
  rw [funext hsplit]
  let F3 : ((E × ℝ) × ℝ) → ℝ → ℝ :=
    fun p s ↦ G p.1.1 (![(p.1.2 : UnitAddCircle), (p.2 : UnitAddCircle)], (s : AngleCircle))
  have hcd3 : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry F3) := by
    rw [show Function.uncurry F3 = (fun p : E × LiftCoord ↦ G p.1 (liftPhase p.2)) ∘
        fun q : ((E × ℝ) × ℝ) × ℝ ↦ (q.1.1.1, (![q.1.1.2, q.1.2], q.2)) by
      ext q; simp only [Function.comp_apply, Function.uncurry, F3, liftPhase]
      congr 2; ext i; fin_cases i <;> rfl]
    refine hG.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_pi.2 fun i ↦ ?_).prodMk contDiff_snd))
    fin_cases i
    · exact contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
    · exact contDiff_snd.comp contDiff_fst
  let F2 : (E × ℝ) → ℝ → ℝ := fun p y₂ ↦ ∫ s in Ioc (0 : ℝ) (2 * Real.pi), F3 (p, y₂) s
  have h2 : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry F2) :=
    ContDiff.parametric_integral (μ := volume) isCompact_Icc Ioc_subset_Icc_self
      measure_Ioc_lt_top.ne hcd3
  let F1 : E → ℝ → ℝ := fun x y₁ ↦ ∫ y₂ in Ioc (0 : ℝ) 1, F2 (x, y₁) y₂
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry F1) :=
    ContDiff.parametric_integral (μ := volume) isCompact_Icc Ioc_subset_Icc_self
      measure_Ioc_lt_top.ne h2
  exact ContDiff.parametric_integral (μ := volume) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne h1

private lemma contDiff_integral_fin_phaseTorus_param {k : ℕ} :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}
      {G : E → (Fin k → PhaseTorus) → ℝ},
      ContDiff ℝ n (fun p : E × (Fin k → LiftCoord) ↦ G p.1 (liftNPhase p.2)) →
      ContDiff ℝ n (fun x : E ↦ ∫ η : Fin k → PhaseTorus, G x η) := by
  have : OpensMeasurableSpace PhaseTorus := Prod.opensMeasurableSpace
  induction k with
  | zero =>
    intro E _ _ n G hG
    have hconst : (fun x : E ↦ ∫ η : Fin 0 → PhaseTorus, G x η) = fun x ↦ G x Fin.elim0 :=
      funext fun x ↦ by
        rw [integral_unique, show (volume : Measure (Fin 0 → PhaseTorus)).real univ = 1 by
          rw [Measure.real_def, volume_pi, Measure.pi_empty_univ]; simp, one_smul]; congr 1
    rw [hconst, show (fun x : E ↦ G x Fin.elim0) =
        (fun p : E × (Fin 0 → LiftCoord) ↦ G p.1 (liftNPhase p.2)) ∘
          fun x ↦ (x, fun m ↦ m.elim0) from by
      ext x; simp only [Function.comp_apply]; congr 1; exact Subsingleton.elim _ _]
    exact hG.comp (contDiff_id.prodMk contDiff_const)
  | succ k ih =>
    intro E _ _ n G hG
    have : OpensMeasurableSpace (Fin k → PhaseTorus) := Pi.opensMeasurableSpace
    have hGc : Continuous (Function.uncurry G) :=
      (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_nParticle).isQuotientMap.continuous_iff.2
        (by simpa [Function.comp_def, Function.uncurry] using hG.continuous)
    have hsplit : (fun x : E ↦ ∫ η : Fin (k + 1) → PhaseTorus, G x η) =
        fun x ↦ ∫ ζ : Fin k → PhaseTorus, ∫ ξ₂ : PhaseTorus, G x (Fin.cons ξ₂ ζ) :=
      funext fun x ↦ by
        rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ PhaseTorus) 0).symm
          |>.integral_comp']
        rw [show (fun p : PhaseTorus × (Fin k → PhaseTorus) ↦
            G x ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ PhaseTorus) 0).symm p)) =
            fun p ↦ G x (Fin.cons p.1 p.2) from funext fun p ↦ by
          simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.insertNth_zero]; rfl]
        exact integral_prod_symm _ ((hGc.comp (continuous_const.prodMk
          (continuous_fst.finCons continuous_snd))).integrable_of_hasCompactSupport
          (.of_compactSpace _))
    rw [hsplit]
    have hinner : ContDiff ℝ n (fun p : (E × (Fin k → LiftCoord)) × LiftCoord ↦
        G p.1.1 (Fin.cons (liftPhase p.2) (liftNPhase p.1.2))) := by
      rw [show (fun p : (E × (Fin k → LiftCoord)) × LiftCoord ↦
          G p.1.1 (Fin.cons (liftPhase p.2) (liftNPhase p.1.2))) =
          (fun q : E × (Fin (k + 1) → LiftCoord) ↦ G q.1 (liftNPhase q.2)) ∘
            fun p ↦ (p.1.1, Fin.cons p.2 p.1.2) by
        ext p; simp only [Function.comp_apply]; congr 1; funext m
        cases m using Fin.cases <;> simp [liftNPhase]]
      refine hG.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.2 fun m ↦ ?_))
      cases m using Fin.cases with
      | zero => exact contDiff_snd
      | succ j =>
        exact (contDiff_apply ℝ (fun _ : Fin k ↦ LiftCoord) j).comp
          (contDiff_snd.comp contDiff_fst)
    exact ih (G := fun (x : E) (ζ : Fin k → PhaseTorus) ↦ ∫ ξ₂ : PhaseTorus, G x (Fin.cons ξ₂ ζ))
      (contDiff_integral_phaseTorus_param hinner)

/-- Smoothness of the one-particle marginal `f(ξ₁) = ∫ F(ξ₁, η) dη` from `C^n` `N`-particle
regularity (`n : ℕ∞`). -/
theorem isSmoothPhase_marginal_one {n : ℕ∞} {k : ℕ} {F : (Fin (k + 1) → PhaseTorus) → ℝ}
    (hF : IsSmoothNParticle n F) :
    IsSmoothPhase n fun ξ₁ : PhaseTorus ↦ ∫ η : Fin k → PhaseTorus, F (Fin.cons ξ₁ η) := by
  rw [isSmoothNParticle_iff] at hF
  rw [isSmoothPhase_iff, show phaseLift (fun ξ₁ ↦ ∫ η : Fin k → PhaseTorus, F (Fin.cons ξ₁ η)) =
      fun x : LiftCoord ↦ ∫ η : Fin k → PhaseTorus, F (Fin.cons (liftPhase x) η) from
    funext fun x ↦ by rw [phaseLift_apply]; rfl]
  refine contDiff_integral_fin_phaseTorus_param (n := n)
    (G := fun (x : LiftCoord) (η : Fin k → PhaseTorus) ↦ F (Fin.cons (liftPhase x) η)) ?_
  rw [show (fun p : LiftCoord × (Fin k → LiftCoord) ↦
      F (Fin.cons (liftPhase p.1) (liftNPhase p.2))) = nParticleLift F ∘ fun p ↦ Fin.cons p.1 p.2
      by ext p; simp only [Function.comp_apply, nParticleLift_apply]; congr 1; funext m
         cases m using Fin.cases <;> rfl]
  refine hF.comp (contDiff_pi.2 fun m ↦ ?_)
  cases m using Fin.cases with
  | zero => exact contDiff_fst
  | succ j => exact (contDiff_apply ℝ (fun _ : Fin k ↦ LiftCoord) j).comp contDiff_snd

/-- Spatial `C¹` regularity of the `(k + 2)`-to-`2`-particle integrated interaction density
`y ↦ ∫ F(y, θ₁, ξ₂, ζ) ∂_r u(y - x₂) dζ`. -/
theorem isSmoothSpatial_integral_cons_pairMul {k : ℕ} {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) {F : (Fin (k + 2) → PhaseTorus) → ℝ}
    (hF : IsSmoothNParticle 2 F) (θ₁ : AngleCircle) (ξ₂ : PhaseTorus) (r : Fin 2) :
    IsSmoothSpatial 1 fun y : SpatialTorus ↦
      ∫ ζ : Fin k → PhaseTorus,
        F (Fin.cons (y, θ₁) (Fin.cons ξ₂ ζ)) * torusPartDeriv u r (y - ξ₂.1) := by
  have hF_cd := ((isSmoothNParticle_iff 2 F).1 hF).of_le one_le_two
  obtain ⟨z₁, hz₁⟩ := QuotientAddGroup.mk_surjective θ₁
  let q₂ : LiftCoord := (fun j ↦ (ξ₂.1 j).out, ξ₂.2.out)
  have hmap1 : ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin k → LiftCoord) ↦
      F (Fin.cons ((fun i ↦ (p.1 i : UnitAddCircle)), θ₁)
        (Fin.cons ξ₂ (liftNPhase p.2)))) := by
    rw [show (fun p : (Fin 2 → ℝ) × (Fin k → LiftCoord) ↦
        F (Fin.cons ((fun i ↦ (p.1 i : UnitAddCircle)), θ₁)
          (Fin.cons ξ₂ (liftNPhase p.2)))) =
        nParticleLift F ∘ fun p ↦ Fin.cons (p.1, z₁) (Fin.cons q₂ p.2) by
      ext p; simp only [Function.comp_apply, nParticleLift_apply]; congr 1; funext m
      cases m using Fin.cases with
      | zero => simp [hz₁]
      | succ m =>
        cases m using Fin.cases with
        | zero => exact Prod.ext (funext fun j ↦ by simp [q₂]) (by simp [q₂])
        | succ j => rfl]
    refine hF_cd.comp (contDiff_pi.2 fun m ↦ ?_)
    cases m using Fin.cases with
    | zero => exact contDiff_fst.prodMk contDiff_const
    | succ m =>
      cases m using Fin.cases with
      | zero => exact contDiff_const
      | succ j => exact (contDiff_apply ℝ (fun _ : Fin k ↦ LiftCoord) j).comp contDiff_snd
  have hu_cd := contDiff_torusLift_sub_const
    ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) ξ₂.1
  rw [torusLift_def] at hu_cd
  rw [isSmoothSpatial_iff, torusLift_def]
  exact contDiff_integral_fin_phaseTorus_param (n := 1)
    (G := fun (y : Fin 2 → ℝ) (ζ : Fin k → PhaseTorus) ↦
      F (Fin.cons ((fun i ↦ (y i : UnitAddCircle)), θ₁) (Fin.cons ξ₂ ζ)) *
        torusPartDeriv u r ((fun i ↦ (y i : UnitAddCircle)) - ξ₂.1))
    (hmap1.mul (hu_cd.comp contDiff_fst))

end Papers.arxiv_2110_07054
end
