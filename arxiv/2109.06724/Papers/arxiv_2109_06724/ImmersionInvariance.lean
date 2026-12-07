module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Guadalupe Romero, Bowen Yi, "Immersion
   and invariance orbital stabilization of underactuated mechanical systems with collocated
   pre-feedback", arXiv:2109.06724 (v2), https://arxiv.org/abs/2109.06724. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2109_06724.Defs

/-!
# Immersion and Invariance Orbital Stabilization Framework

This module formalizes the general immersion and invariance (I&I) orbital stabilization framework
for control-affine nonlinear systems from the Appendix of Romero and Yi (`arXiv:2109.06724v2`).

## Main declarations

- `fbi_cancel_by_canonicalImmersionControl`: solvability of the invariance condition on the
  immersed manifold via `c(π(ξ))`.
- `immersion_lift_trajectory`, `immersion_lift_periodic_orbit`: lifting target trajectories and
  non-trivial periodic orbits to closed-loop trajectories on `ℳ`.
- `isAugmentedTrajectory_of_closedLoop`: embedding any differentiable closed-loop trajectory into
  the augmented `(x, z)` system (`\eqref{auxsys}`) with `z = φ ∘ x`.
- `closedLoop_omegaLimit_subset_manifold`: proof that bounded closed-loop trajectories with
  `φ(x(t)) → 0` have nonempty compact `ω`-limit set inside `ℳ` and satisfy
  `dist(x(t), ℳ) → 0`.
- `proposition1_ii_orbital_stabilization`: **Proposition 1**.

## Source correspondence

- Appendix, Proposition 1, equations `\eqref{sys}`, `\eqref{tardyn}`,
  `\eqref{fbi}`, `\eqref{impman}`, `\eqref{auxsys}`, `\eqref{concon}`, and `\eqref{c}` of
  `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology
open scoped Matrix

section GeneralII

variable {n m p q r : ℕ}

/-- If `g^⊥(π(ξ)) ϖ(ξ) = 0`, `ker g^⊥(π(ξ)) ≤ range g(π(ξ))`, and `g(π(ξ))ᵀ g(π(ξ))` is
invertible, then the FBI residual `ϖ(ξ)` lies in the column space of `g(π(ξ))` and is cancelled
by `canonicalImmersionControl`. -/
theorem fbi_cancel_by_canonicalImmersionControl
    {f : StateVec n → StateVec n}
    {g : StateVec n → Matrix (Fin n) (Fin m) ℝ}
    {gPerp : StateVec n → StateVec n →ₗ[ℝ] StateVec q}
    {α : StateVec p → StateVec p}
    {π : StateVec p → StateVec n}
    {ξ : StateVec p}
    (hfbi : gPerp (π ξ) (fbiResidual f α π ξ) = 0)
    (hexact : LinearMap.ker (gPerp (π ξ)) ≤ LinearMap.range (mulVecStateLin (g (π ξ))))
    (hgram : IsUnit (((g (π ξ))ᵀ * g (π ξ)).det)) :
    f (π ξ) + mulVecState (g (π ξ)) (canonicalImmersionControl f g α π ξ) =
      fderiv ℝ π ξ (α ξ) := by
  have hmem : fbiResidual f α π ξ ∈ LinearMap.range (mulVecStateLin (g (π ξ))) :=
    hexact hfbi
  rcases hmem with ⟨u₀, hu₀⟩
  rw [mulVecStateLin_apply] at hu₀
  have hgram_eq :
      mulVecState ((g (π ξ))ᵀ * g (π ξ)) u₀ =
        mulVecState (g (π ξ))ᵀ (fbiResidual f α π ξ) := by
    rw [mulVecState_mul, hu₀]
  have hu₀_eq :
      u₀ = mulVecState (((g (π ξ))ᵀ * g (π ξ))⁻¹)
        (mulVecState (g (π ξ))ᵀ (fbiResidual f α π ξ)) := by
    rw [← hgram_eq, ← mulVecState_mul, Matrix.nonsing_inv_mul _ hgram, mulVecState_one]
  have hcan : mulVecState (g (π ξ)) (canonicalImmersionControl f g α π ξ) =
      -fbiResidual f α π ξ := by
    rw [canonicalImmersionControl_def, mulVecState_neg, ← hu₀_eq, hu₀]
  rw [hcan, fbiResidual_def]
  abel

/-- Lifting a trajectory `ξ` of the target system `ξ̇ = α(ξ)` along the immersion `π` gives a
trajectory `π ∘ ξ` of the closed-loop system on the invariant manifold `ℳ = {x | φ(x) = 0}`. -/
theorem immersion_lift_trajectory
    {f : StateVec n → StateVec n}
    {g : StateVec n → Matrix (Fin n) (Fin m) ℝ}
    {gPerp : StateVec n → StateVec n →ₗ[ℝ] StateVec q}
    {α : StateVec p → StateVec p}
    {π : StateVec p → StateVec n}
    {φ : StateVec n → StateVec r}
    {v : StateVec n → StateVec r → StateVec m}
    (hfbi : IsFBISolution f gPerp α π)
    (hexact : ∀ ξ, LinearMap.ker (gPerp (π ξ)) ≤ LinearMap.range (mulVecStateLin (g (π ξ))))
    (hgram : ∀ ξ, IsUnit (((g (π ξ))ᵀ * g (π ξ)).det))
    (hπ_diff : ∀ ξ, DifferentiableAt ℝ π ξ)
    (hφ_zero : ∀ ξ, φ (π ξ) = 0)
    (hcon : ∀ ξ, v (π ξ) 0 = canonicalImmersionControl f g α π ξ)
    {ξ : ℝ → StateVec p}
    (hξ : IsTrajectoryOf α ξ) :
    IsTrajectoryOf (closedLoopVectorField f g v φ) (π ∘ ξ) := by
  rw [isTrajectoryOf_iff] at hξ ⊢
  intro t ht
  have hcomp : HasDerivAt (π ∘ ξ) (fderiv ℝ π (ξ t) (α (ξ t))) t := by
    simpa using ((hπ_diff (ξ t)).hasFDerivAt.comp t (hξ t ht).hasFDerivAt).hasDerivAt
  have hvec :
      closedLoopVectorField f g v φ ((π ∘ ξ) t) = fderiv ℝ π (ξ t) (α (ξ t)) := by
    simp only [Function.comp_apply, closedLoopVectorField_apply, hφ_zero (ξ t), hcon (ξ t)]
    exact fbi_cancel_by_canonicalImmersionControl
      ((isFBISolution_iff f gPerp α π).mp hfbi (ξ t)) (hexact (ξ t)) (hgram (ξ t))
  rwa [hvec]

/-- Lifting a non-trivial periodic orbit `ξ` of the target dynamics along an injective immersion
`π` produces a non-trivial periodic orbit `π ∘ ξ` of the closed-loop system lying on `ℳ`. -/
theorem immersion_lift_periodic_orbit
    {f : StateVec n → StateVec n}
    {g : StateVec n → Matrix (Fin n) (Fin m) ℝ}
    {gPerp : StateVec n → StateVec n →ₗ[ℝ] StateVec q}
    {α : StateVec p → StateVec p}
    {π : StateVec p → StateVec n}
    {φ : StateVec n → StateVec r}
    {v : StateVec n → StateVec r → StateVec m}
    (hfbi : IsFBISolution f gPerp α π)
    (hexact : ∀ ξ, LinearMap.ker (gPerp (π ξ)) ≤ LinearMap.range (mulVecStateLin (g (π ξ))))
    (hgram : ∀ ξ, IsUnit (((g (π ξ))ᵀ * g (π ξ)).det))
    (hπ_diff : ∀ ξ, DifferentiableAt ℝ π ξ)
    (hπ_inj : Function.Injective π)
    (hφ_zero : ∀ ξ, φ (π ξ) = 0)
    (hcon : ∀ ξ, v (π ξ) 0 = canonicalImmersionControl f g α π ξ)
    {ξ : ℝ → StateVec p} {T : ℝ}
    (hξ_per : IsNonTrivialPeriodicOrbit α ξ T) :
    IsNonTrivialPeriodicOrbit (closedLoopVectorField f g v φ) (π ∘ ξ) T ∧
      ∀ t : ℝ, (π ∘ ξ) t ∈ {x : StateVec n | φ x = 0} := by
  rw [isNonTrivialPeriodicOrbit_iff] at hξ_per ⊢
  rcases hξ_per with ⟨hT, ⟨t₁, t₂, ht₁, ht₂, hne⟩, htraj, hper⟩
  refine ⟨⟨hT, ⟨t₁, t₂, ht₁, ht₂, fun h => hne (hπ_inj h)⟩, ?_, ?_⟩, ?_⟩
  · exact immersion_lift_trajectory hfbi hexact hgram hπ_diff hφ_zero hcon htraj
  · intro t ht
    simp only [Function.comp_apply, hper t ht]
  · intro t
    simp only [Set.mem_ofPred_eq, Function.comp_apply, hφ_zero]

/-- Any trajectory `x` of the closed-loop system `ẋ = f(x) + g(x) v(x, φ(x))` along which `φ`
is differentiable embeds into the augmented system (`\eqref{auxsys}`) with `z(t) = φ(x(t))`. -/
theorem isAugmentedTrajectory_of_closedLoop
    {f : StateVec n → StateVec n}
    {g : StateVec n → Matrix (Fin n) (Fin m) ℝ}
    {v : StateVec n → StateVec r → StateVec m}
    {φ : StateVec n → StateVec r}
    {x : ℝ → StateVec n}
    (hx : IsTrajectoryOf (closedLoopVectorField f g v φ) x)
    (hφ_diff : ∀ t ≥ 0, DifferentiableAt ℝ φ (x t)) :
    IsAugmentedTrajectory f g v φ x (fun t => φ (x t)) := by
  rw [isTrajectoryOf_iff] at hx
  rw [isAugmentedTrajectory_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    simpa [closedLoopVectorField_apply] using hx t ht
  · intro t ht
    have hx' := hx t ht
    rw [closedLoopVectorField_apply] at hx'
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hφ_diff t ht).hasFDerivAt.comp t hx'.hasFDerivAt).hasDerivAt

/-- A bounded trajectory `x` on `[0, ∞)` in `StateVec n` satisfying `φ(x(t)) → 0` for
continuous `φ` has nonempty compact `ω`-limit set contained in `ℳ = {y | φ y = 0}` and
converges to `ℳ` in distance (`infDist(x(t), ℳ) → 0`). -/
theorem closedLoop_omegaLimit_subset_manifold
    {φ : StateVec n → StateVec r} (hφ_cont : Continuous φ)
    {x : ℝ → StateVec n}
    (hbdd : Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)))
    (hconv : Tendsto (fun t => φ (x t)) atTop (𝓝 0)) :
    (ODE.omegaLimitSet x).Nonempty ∧
      IsCompact (ODE.omegaLimitSet x) ∧
      ODE.omegaLimitSet x ⊆ {y : StateVec n | φ y = 0} ∧
      Tendsto (fun t => Metric.infDist (x t) {y : StateVec n | φ y = 0}) atTop (𝓝 0) := by
  have himg_eq : x '' Set.Ici (0 : ℝ) = Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1) := by
    ext y
    simp [Set.mem_image, Set.mem_range]
  have hcomp_cl : IsCompact (closure (x '' Set.Ici (0 : ℝ))) := by
    rw [himg_eq]
    exact hbdd.isCompact_closure
  have hne : (ODE.omegaLimitSet x).Nonempty :=
    ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp_cl
  have hcomp_om : IsCompact (ODE.omegaLimitSet x) :=
    ODE.isCompact_omegaLimitSet_of_isCompact_closure hcomp_cl
  have hsub : ODE.omegaLimitSet x ⊆ {y : StateVec n | φ y = 0} := by
    intro y hy
    rw [Set.mem_ofPred_eq]
    by_contra hne0
    have hnorm_pos : 0 < ‖φ y‖ := norm_pos_iff.mpr hne0
    have hev : ∀ᶠ t in atTop, ‖φ (x t)‖ ≤ ‖φ y‖ / 2 := by
      have htend_norm : Tendsto (fun t => ‖φ (x t)‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hconv
      exact (tendsto_order.1 htend_norm).2 (‖φ y‖ / 2) (half_pos hnorm_pos) |>.mono
        fun _ h => h.le
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    have hmem_cl : y ∈ closure (x '' Set.Ici T) := by
      rw [ODE.omegaLimitSet_eq_iInter_closure] at hy
      exact Set.mem_iInter.mp hy T
    have hclosed_ball : IsClosed {w : StateVec n | ‖φ w‖ ≤ ‖φ y‖ / 2} :=
      isClosed_le hφ_cont.norm continuous_const
    have himg_sub : x '' Set.Ici T ⊆ {w : StateVec n | ‖φ w‖ ≤ ‖φ y‖ / 2} := by
      rintro w ⟨t, ht, rfl⟩
      exact hT t ht
    have hy_le : ‖φ y‖ ≤ ‖φ y‖ / 2 := closure_minimal himg_sub hclosed_ball hmem_cl
    linarith
  have hinf_om : Tendsto (fun t => Metric.infDist (x t) (ODE.omegaLimitSet x)) atTop (𝓝 0) :=
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp_cl
  have hinf_le : ∀ t : ℝ,
      Metric.infDist (x t) {y : StateVec n | φ y = 0} ≤
        Metric.infDist (x t) (ODE.omegaLimitSet x) := fun t =>
    Metric.infDist_le_infDist_of_subset hsub hne
  have hinf_man :
      Tendsto (fun t => Metric.infDist (x t) {y : StateVec n | φ y = 0}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinf_om
      (Eventually.of_forall fun _ => Metric.infDist_nonneg)
      (Eventually.of_forall hinf_le)
  exact ⟨hne, hcomp_om, hsub, hinf_man⟩

/-- **Proposition 1** (Immersion and invariance orbital stabilization, Appendix):
Given a family `{ξ_c}_{c ∈ I}` of non-trivial periodic orbits of the target system `ξ̇ = α(ξ)`
(**Y1**), a solution `π` to the FBI immersion equation (**Y2**), an implicit manifold representation
`ℳ = {x | φ(x) = 0} = range π` (**Y3**), and boundedness plus manifold attractivity `z(t) → 0`
for all augmented trajectories satisfying `v(π(ξ), 0) = c(π(ξ))` (**Y4**), the closed-loop system
`ẋ = f(x) + g(x) v(x, φ(x))` admits an invariant family of non-trivial periodic orbits `π ∘ ξ_c`
on `ℳ`, and every closed-loop trajectory `x` along which `φ` is differentiable (with `φ`
continuous) is bounded, satisfies `φ(x(t)) → 0`, and approaches `ℳ` (`dist(x(t), ℳ) → 0`). -/
theorem proposition1_ii_orbital_stabilization
    {ι : Type*}
    {f : StateVec n → StateVec n}
    {g : StateVec n → Matrix (Fin n) (Fin m) ℝ}
    {gPerp : StateVec n → StateVec n →ₗ[ℝ] StateVec q}
    {α : StateVec p → StateVec p}
    {π : StateVec p → StateVec n}
    {φ : StateVec n → StateVec r}
    {v : StateVec n → StateVec r → StateVec m}
    {ξFamily : ι → ℝ → StateVec p}
    {periodFamily : ι → ℝ}
    (hY1 : ∀ idx : ι, IsNonTrivialPeriodicOrbit α (ξFamily idx) (periodFamily idx))
    (hY2 : IsFBISolution f gPerp α π)
    (hexact : ∀ ξ, LinearMap.ker (gPerp (π ξ)) ≤ LinearMap.range (mulVecStateLin (g (π ξ))))
    (hgram : ∀ ξ, IsUnit (((g (π ξ))ᵀ * g (π ξ)).det))
    (hπ_diff : ∀ ξ, DifferentiableAt ℝ π ξ)
    (hπ_inj : Function.Injective π)
    (hY3 : IsImplicitManifold π φ)
    (hY4_con : ∀ ξ, v (π ξ) 0 = canonicalImmersionControl f g α π ξ)
    (hY4_attr : ∀ x z, IsAugmentedTrajectory f g v φ x z →
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
        Tendsto z atTop (𝓝 0)) :
    (∀ idx : ι,
      IsNonTrivialPeriodicOrbit (closedLoopVectorField f g v φ)
        (π ∘ ξFamily idx) (periodFamily idx) ∧
      ∀ t : ℝ, (π ∘ ξFamily idx) t ∈ {x : StateVec n | φ x = 0}) ∧
    (∀ x : ℝ → StateVec n, IsTrajectoryOf (closedLoopVectorField f g v φ) x →
      (∀ t ≥ 0, DifferentiableAt ℝ φ (x t)) → Continuous φ →
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
        Tendsto (fun t => φ (x t)) atTop (𝓝 0) ∧
        Tendsto (fun t => Metric.infDist (x t) {y : StateVec n | φ y = 0}) atTop (𝓝 0)) := by
  have hφ_zero : ∀ ξ, φ (π ξ) = 0 := by
    intro ξ
    have hmem : π ξ ∈ Set.range π := ⟨ξ, rfl⟩
    rw [isImplicitManifold_iff] at hY3
    rw [← hY3] at hmem
    exact hmem
  refine ⟨fun idx => ?_, ?_⟩
  · exact immersion_lift_periodic_orbit hY2 hexact hgram hπ_diff hπ_inj hφ_zero hY4_con (hY1 idx)
  · intro x hx hφ_diff hφ_cont
    obtain ⟨hbdd, hconv⟩ := hY4_attr x (fun t => φ (x t))
      (isAugmentedTrajectory_of_closedLoop hx hφ_diff)
    have hman := closedLoop_omegaLimit_subset_manifold hφ_cont hbdd hconv
    exact ⟨hbdd, hconv, hman.2.2.2⟩

end GeneralII

end Papers.arxiv_2109_06724
