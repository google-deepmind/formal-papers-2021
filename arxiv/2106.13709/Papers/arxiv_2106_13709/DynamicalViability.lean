module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir García-Morales, "A constructive
   theory of shape", arXiv:2106.13709, https://arxiv.org/abs/2106.13709, DOI:
   https://doi.org/10.1016/j.chaos.2021.111426. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13709.ShapeEmbedding
public import TauCeti.Dynamics.Flow.ClosedOrbit

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Dynamical Viability, Positively Invariant Shape Families, and Periodic Orbit Embeddings

This module develops under standard Lean axioms the dynamical-systems and viability theory of
constructive $\kappa$-families of open and closed shapes over trajectories of general constrained
evolutions, autonomous ordinary differential equations, continuous semiflows and flows, discrete
iterations, forward-Euler discretizations, and periodic orbits.

## Main declarations

* **Viable trajectories and positively invariant sets**:
  `Papers.arxiv_2106_13709.openShape_mem_of_viable_trajectory`,
  `Papers.arxiv_2106_13709.closedShape_mem_of_viable_trajectory`,
  `Papers.arxiv_2106_13709.mapsTo_openShape_Icc_of_viable_trajectory`,
  `Papers.arxiv_2106_13709.openShape_mem_Icc_of_viable_trajectory`,
  `Papers.arxiv_2106_13709.mapsTo_closedShape_Ici_of_viable_trajectory`,
  `Papers.arxiv_2106_13709.closedShape_mem_Ici_of_viable_trajectory`.
* **Autonomous ODEs, continuous flows, discrete maps, and forward-Euler landmarks**:
  `Papers.arxiv_2106_13709.openShape_mem_of_ode_positivelyInvariant`,
  `Papers.arxiv_2106_13709.closedShape_mem_of_ode_positivelyInvariant`,
  `Papers.arxiv_2106_13709.mapsTo_openShape_Icc_of_ode_positivelyInvariant`,
  `Papers.arxiv_2106_13709.openShape_mem_Icc_of_ode_positivelyInvariant`,
  `Papers.arxiv_2106_13709.openShape_mem_of_flow_invariant`,
  `Papers.arxiv_2106_13709.closedShape_mem_of_flow_invariant`,
  `Papers.arxiv_2106_13709.openShape_mem_of_flow_forwardInvariant`,
  `Papers.arxiv_2106_13709.closedShape_mem_of_flow_forwardInvariant`,
  `Papers.arxiv_2106_13709.eulerLandmarks_mem_of_mapsTo`,
  `Papers.arxiv_2106_13709.openShape_discreteMapLandmarks_mem`,
  `Papers.arxiv_2106_13709.closedShape_discreteMapLandmarks_mem`,
  `Papers.arxiv_2106_13709.openShape_eulerLandmarks_mem`,
  `Papers.arxiv_2106_13709.closedShape_eulerLandmarks_mem`.
* **Planar harmonic periodic-orbit period analysis and discrepancy counterexample**:
  `Papers.arxiv_2106_13709.contDiff_harmonicField`,
  `Papers.arxiv_2106_13709.minimalPeriod_unitCircleOrbit`,
  `Papers.arxiv_2106_13709.not_periodic_unitCircleOrbit_of_mem_Ioo`,
  `Papers.arxiv_2106_13709.unitCircleThreeLandmarks_mem_image_Icc`,
  `Papers.arxiv_2106_13709.unitCircleThreeLandmarks_mem_range`,
  `Papers.arxiv_2106_13709.injective_unitCircleThreeLandmarks`,
  `Papers.arxiv_2106_13709.affineIndependent_unitCircleThreeLandmarks`,
  `Papers.arxiv_2106_13709.closedShape_unitCircleThreeLandmarks_lt_at_one`,
  `Papers.arxiv_2106_13709.closedShape_unitCircleThreeLandmarks_ne_at_one`,
  `Papers.arxiv_2106_13709.not_periodic_closedShape_unitCircleThreeLandmarks`,
  `Papers.arxiv_2106_13709.exists_periodic_ode_orbit_not_periodic_closedShape`.
* **Periodic-orbit shape embeddings and time-rescaled closed shapes**:
  `Papers.arxiv_2106_13709.closedShape_periodic_nat_and_mem_convexHull_of_periodic_orbit`,
  `Papers.arxiv_2106_13709.closedShape_periodic_nat_and_mem_convexHull_of_periodicTrajectory`,
  `Papers.arxiv_2106_13709.rescaledClosedShape`, `Papers.arxiv_2106_13709.rescaledClosedShape_def`,
  `Papers.arxiv_2106_13709.rescaledClosedShape_apply`,
  `Papers.arxiv_2106_13709.rescaledClosedShape_periodic`,
  `Papers.arxiv_2106_13709.rescaledClosedShape_add_zsmul`,
  `Papers.arxiv_2106_13709.rescaledClosedShape_mem_of_convex`,
  `Papers.arxiv_2106_13709.rescaledClosedShape_mem_convexHull`,
  `Papers.arxiv_2106_13709.rescaledClosedShape_periodic_and_mem_convexHull_of_periodic_orbit`,
  `Papers.arxiv_2106_13709.rescaledClosedShape_periodic_and_mem_convexHull_of_periodicTrajectory`.
* **Planar harmonic flow and joint non-vacuity witness**:
  `Papers.arxiv_2106_13709.harmonicFlow`, `Papers.arxiv_2106_13709.harmonicFlow_euclid2_one_zero`,
  `Papers.arxiv_2106_13709.isInvariant_harmonicFlow_closedBall`,
  `Papers.arxiv_2106_13709.unitCirclePeriodicTrajectory`,
  `Papers.arxiv_2106_13709.unitCircle_joint_viability_witness`.

## Source correspondence

Formalizes Section IV (lines 255–306) of Vladimir García-Morales,
*A constructive theory of shape* (`shapetheory.tex`,
`arXiv:2106.13709v2`):

* Section IV (lines 257–283, Eqs. (27), (29)–(31)): forward-Euler and discrete-map landmark
  invariance `eulerLandmarks_mem_of_mapsTo`, `openShape_eulerLandmarks_mem`,
  `closedShape_eulerLandmarks_mem`, `openShape_discreteMapLandmarks_mem`, and
  `closedShape_discreteMapLandmarks_mem`.
* Section IV (lines 286–300, Eqs. (32)–(33), Theorem IV.1): convex viability and positive
  invariance of $\kappa$-deformed curves across general viable trajectories
  (`openShape_mem_of_viable_trajectory`, `openShape_mem_Icc_of_viable_trajectory`,
  `closedShape_mem_of_viable_trajectory`), autonomous ODEs
  (`openShape_mem_of_ode_positivelyInvariant`, `openShape_mem_Icc_of_ode_positivelyInvariant`,
  `closedShape_mem_of_ode_positivelyInvariant`), and continuous semiflows/flows
  (`openShape_mem_of_flow_invariant`, `closedShape_mem_of_flow_invariant`,
  `openShape_mem_of_flow_forwardInvariant`, `closedShape_mem_of_flow_forwardInvariant`).
* Section IV (lines 301–305, Theorem IV.2): periodic-orbit convex-hull confinement and periodicity
  for both the direct $N$-periodic closed shape
  (`closedShape_periodic_nat_and_mem_convexHull_of_periodic_orbit`,
  `closedShape_periodic_nat_and_mem_convexHull_of_periodicTrajectory`) and the $T$-periodic
  time-reparametrized closed shape (`rescaledClosedShape`,
  `rescaledClosedShape_periodic_and_mem_convexHull_of_periodic_orbit`,
  `rescaledClosedShape_periodic_and_mem_convexHull_of_periodicTrajectory`), instantiated jointly on
  the planar harmonic oscillator (`unitCircle_joint_viability_witness`).

## Formalization notes

* **Theorem IV.2 (Section IV, lines 303–305, `arXiv:2106.13709v2`)**:
  For a closed periodic orbit $\mathbf{y}(t) = \mathbf{y}(t + T)$ of period $T$ with $N$ sampled
  landmarks $\mathbf{r}_0, \dots, \mathbf{r}_{N-1}$ on the orbit, the compiled text states that
  $\mathbf{r}_\kappa(t)$ given directly by Eq. (15) is a closed curve with period $T$
  contained in $\mathrm{conv}_{\mathbf{r}}$. Because Eq. (15) defines
  $\mathbf{r}_\kappa(t)$ using the periodic kernel $\Pi_\kappa(t - j, 1/2; N)$ of period $N$ (as
  recorded in Section II, line 182), the parameter $t$ advances across one landmark per unit
  time, so
  the unrescaled curve has period $N$ rather than $T$ whenever $T \neq N$. This statement
  discrepancy is documented via the smooth planar autonomous ODE counterexample
  `not_periodic_closedShape_unitCircleThreeLandmarks` and
  `exists_periodic_ode_orbit_not_periodic_closedShape` ($T = 1$, $N = 3$), paired with both repaired
  formulations: `closedShape_periodic_nat_and_mem_convexHull_of_periodic_orbit` (confirming period
  $N$ and confinement in $\mathrm{conv}_{\mathbf{r}}$ for Eq. (15) directly) and
  `rescaledClosedShape_periodic_and_mem_convexHull_of_periodic_orbit` (confirming period $T$ and
  confinement in $\mathrm{conv}_{\mathbf{r}}$ after the time reparametrization $t \mapsto Nt/T$).
-/

@[expose] public section

namespace Papers.arxiv_2106_13709

/-! ### 1. Viable Trajectories and Positively Invariant $\kappa$-Shapes -/

private lemma viable_mem_of_nonneg {E : Type*} {S : Set E} {y : ℝ → E}
    (hy0 : y 0 ∈ S) (hy : ∀ t > 0, y t ∈ S) {t : ℝ} (ht : 0 ≤ t) : y t ∈ S := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact hy0
  · exact hy t hpos

section ViableTrajectories

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If $S \subseteq E$ is convex and $y : \mathbb{R} \to E$ satisfies $y(0) \in S$ and $y(t) \in S$
for all $t > 0$, then for $N \neq 0$, $\tau_j \ge 0$, and $\kappa > 0$, every point of
`openShape N (fun j ↦ y (τ j)) κ` belongs to $S$. -/
theorem openShape_mem_of_viable_trajectory {S : Set E} (hS : Convex ℝ S)
    {y : ℝ → E} (hy0 : y 0 ∈ S) (hy : ∀ t > 0, y t ∈ S) {N : ℕ} [NeZero N]
    {τ : Fin N → ℝ} (hτ : ∀ j, 0 ≤ τ j) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (fun j ↦ y (τ j)) κ t ∈ S :=
  openShape_mem_of_convex hS (fun j ↦ viable_mem_of_nonneg hy0 hy (hτ j)) hκ t

/-- If $S \subseteq E$ is convex and $y : \mathbb{R} \to E$ satisfies $y(0) \in S$ and $y(t) \in S$
for all $t > 0$, then for $N \neq 0$, $\tau_j \ge 0$, and $\kappa > 0$, every point of
`closedShape N (fun j ↦ y (τ j)) κ` belongs to $S$. -/
theorem closedShape_mem_of_viable_trajectory {S : Set E} (hS : Convex ℝ S)
    {y : ℝ → E} (hy0 : y 0 ∈ S) (hy : ∀ t > 0, y t ∈ S) {N : ℕ} [NeZero N]
    {τ : Fin N → ℝ} (hτ : ∀ j, 0 ≤ τ j) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape N (fun j ↦ y (τ j)) κ t ∈ S :=
  closedShape_mem_of_convex hS (fun j ↦ viable_mem_of_nonneg hy0 hy (hτ j)) hκ t

end ViableTrajectories

/-- For a convex set $S \subseteq \mathbb{R}^D$, a trajectory $y$ with $y(0) \in S$ and $y(t) \in S$
for all $t > 0$, and $N \neq 0$ landmarks $r_j$ sampled along $y$ at nonnegative times, `openShape`
maps $[0, N - 1]$ into $S$ for every $\kappa > 0$. -/
theorem mapsTo_openShape_Icc_of_viable_trajectory {D N : ℕ} [NeZero N]
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : Convex ℝ S)
    {y : ℝ → EuclideanSpace ℝ (Fin D)} (hy0 : y 0 ∈ S) (hy : ∀ t > 0, y t ∈ S)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, ∃ t ≥ 0, r j = y t) {κ : ℝ} (hκ : 0 < κ) :
    Set.MapsTo (openShape N r κ) (Set.Icc 0 ((N : ℝ) - 1)) S := by
  intro t _; refine openShape_mem_of_convex hS (fun j ↦ ?_) hκ t
  obtain ⟨τ, hτ, hrj⟩ := hr j; rw [hrj]; exact viable_mem_of_nonneg hy0 hy hτ

/-- Euclidean positive-invariance confinement on $[0, N - 1]$: if $S \subseteq \mathbb{R}^D$ is
convex, $y(0) \in S$, $y(t) \in S$ for all $t > 0$, and each landmark $r_j$ ($0 \le j < N$) is
taken on $y$ at some nonnegative time, then $\mathrm{openShape}(N, r, \kappa, t) \in S$ for every
$\kappa > 0$ and $t \in [0, N - 1]$. -/
theorem openShape_mem_Icc_of_viable_trajectory {D N : ℕ} [NeZero N]
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : Convex ℝ S)
    {y : ℝ → EuclideanSpace ℝ (Fin D)} (hy0 : y 0 ∈ S) (hy : ∀ t > 0, y t ∈ S)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, ∃ t ≥ 0, r j = y t)
    {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : t ∈ Set.Icc 0 ((N : ℝ) - 1)) :
    openShape N r κ t ∈ S :=
  mapsTo_openShape_Icc_of_viable_trajectory hS hy0 hy hr hκ ht

/-- For a convex set $S \subseteq \mathbb{R}^D$, a trajectory $y$ with $y(0) \in S$ and $y(t) \in S$
for all $t > 0$, and $N \neq 0$ landmarks $r_j$ sampled along $y$ at nonnegative times,
`closedShape` maps $[0, \infty)$ into $S$ for every $\kappa > 0$. -/
theorem mapsTo_closedShape_Ici_of_viable_trajectory {D N : ℕ} [NeZero N]
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : Convex ℝ S)
    {y : ℝ → EuclideanSpace ℝ (Fin D)} (hy0 : y 0 ∈ S) (hy : ∀ t > 0, y t ∈ S)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, ∃ t ≥ 0, r j = y t) {κ : ℝ} (hκ : 0 < κ) :
    Set.MapsTo (closedShape N r κ) (Set.Ici 0) S := by
  intro t _; refine closedShape_mem_of_convex hS (fun j ↦ ?_) hκ t
  obtain ⟨τ, hτ, hrj⟩ := hr j; rw [hrj]; exact viable_mem_of_nonneg hy0 hy hτ

/-- Euclidean positive-invariance confinement on $[0, \infty)$ for closed $\kappa$-shapes over
landmarks sampled along a viable trajectory in a convex set $S \subseteq \mathbb{R}^D$. -/
theorem closedShape_mem_Ici_of_viable_trajectory {D N : ℕ} [NeZero N]
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : Convex ℝ S)
    {y : ℝ → EuclideanSpace ℝ (Fin D)} (hy0 : y 0 ∈ S) (hy : ∀ t > 0, y t ∈ S)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, ∃ t ≥ 0, r j = y t)
    {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    closedShape N r κ t ∈ S :=
  mapsTo_closedShape_Ici_of_viable_trajectory hS hy0 hy hr hκ ht

/-! ### 2. Autonomous ODEs, Semiflows/Flows, Discrete Maps, and Forward-Euler Landmarks -/

section ODEViability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ode_mem_of_positivelyInvariant {F : E → E} {S : Set E}
    (hinv : ODE.IsPositivelyInvariant F S) {y₀ : E} {y : ℝ → E}
    (hy : ODE.IsGlobalForwardODESol F Set.univ y₀ y) (hy₀ : y₀ ∈ S)
    {t : ℝ} (ht : 0 ≤ t) : y t ∈ S := by
  have hy0_eq : y 0 = y₀ := hy.apply_zero
  rw [← hy0_eq] at hy hy₀; exact (ODE.isPositivelyInvariant_iff.mp hinv) y hy hy₀ t ht

/-- If $S \subseteq E$ is convex and positively invariant for $F : E \to E$, then for every global
forward ODE solution $y$ of $\dot{y} = F(y)$ starting at $y_0 \in S$, $N \neq 0$ sample times
$\tau_j \ge 0$, and $\kappa > 0$, all points of `openShape N (fun j ↦ y (τ j)) κ` lie in $S$. -/
theorem openShape_mem_of_ode_positivelyInvariant {F : E → E} {S : Set E}
    (hS : Convex ℝ S) (hinv : ODE.IsPositivelyInvariant F S)
    {y₀ : E} {y : ℝ → E} (hy : ODE.IsGlobalForwardODESol F Set.univ y₀ y) (hy₀ : y₀ ∈ S)
    {N : ℕ} [NeZero N] {τ : Fin N → ℝ} (hτ : ∀ j, 0 ≤ τ j) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (fun j ↦ y (τ j)) κ t ∈ S :=
  openShape_mem_of_convex hS (fun j ↦ ode_mem_of_positivelyInvariant hinv hy hy₀ (hτ j)) hκ t

/-- Closed-shape counterpart of `ConstructiveShape.openShape_mem_of_ode_positivelyInvariant` for
landmarks sampled at nonnegative times along a global forward ODE solution in a convex positively
invariant set $S \subseteq E$. -/
theorem closedShape_mem_of_ode_positivelyInvariant {F : E → E} {S : Set E}
    (hS : Convex ℝ S) (hinv : ODE.IsPositivelyInvariant F S)
    {y₀ : E} {y : ℝ → E} (hy : ODE.IsGlobalForwardODESol F Set.univ y₀ y) (hy₀ : y₀ ∈ S)
    {N : ℕ} [NeZero N] {τ : Fin N → ℝ} (hτ : ∀ j, 0 ≤ τ j) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape N (fun j ↦ y (τ j)) κ t ∈ S :=
  closedShape_mem_of_convex hS (fun j ↦ ode_mem_of_positivelyInvariant hinv hy hy₀ (hτ j)) hκ t

end ODEViability

/-- For a convex positively invariant set $S \subseteq \mathbb{R}^D$ of $F$ and $N \neq 0$ landmarks
$r_j$ sampled at nonnegative times along a global forward ODE solution starting at $y_0 \in S$,
`openShape` maps $[0, N - 1]$ into $S$ for every $\kappa > 0$. -/
theorem mapsTo_openShape_Icc_of_ode_positivelyInvariant {D N : ℕ} [NeZero N]
    {F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : Convex ℝ S) (hinv : ODE.IsPositivelyInvariant F S)
    {y₀ : EuclideanSpace ℝ (Fin D)} {y : ℝ → EuclideanSpace ℝ (Fin D)}
    (hy : ODE.IsGlobalForwardODESol F Set.univ y₀ y) (hy₀ : y₀ ∈ S)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, ∃ t ≥ 0, r j = y t) {κ : ℝ} (hκ : 0 < κ) :
    Set.MapsTo (openShape N r κ) (Set.Icc 0 ((N : ℝ) - 1)) S := by
  intro t _; refine openShape_mem_of_convex hS (fun j ↦ ?_) hκ t
  obtain ⟨τ, hτ, hrj⟩ := hr j; rw [hrj]; exact ode_mem_of_positivelyInvariant hinv hy hy₀ hτ

/-- Euclidean $[0, N - 1]$ specialization of autonomous ODE positive invariance for open
$\kappa$-shapes over landmarks sampled along a global forward ODE solution starting in a convex
positively invariant set $S \subseteq \mathbb{R}^D$. -/
theorem openShape_mem_Icc_of_ode_positivelyInvariant {D N : ℕ} [NeZero N]
    {F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : Convex ℝ S) (hinv : ODE.IsPositivelyInvariant F S)
    {y₀ : EuclideanSpace ℝ (Fin D)} {y : ℝ → EuclideanSpace ℝ (Fin D)}
    (hy : ODE.IsGlobalForwardODESol F Set.univ y₀ y) (hy₀ : y₀ ∈ S)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, ∃ t ≥ 0, r j = y t)
    {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : t ∈ Set.Icc 0 ((N : ℝ) - 1)) :
    openShape N r κ t ∈ S :=
  mapsTo_openShape_Icc_of_ode_positivelyInvariant hS hinv hy hy₀ hr hκ ht

section FlowViability

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- If $S \subseteq E$ is convex and invariant under a continuous semiflow or flow
$\phi : \mathrm{Flow}\,\tau_{\mathrm{mon}}\,E$, then for $y_0 \in S$, $N \neq 0$ sample times, and
$\kappa > 0$, every point of the resulting open $\kappa$-shape belongs to $S$. -/
theorem openShape_mem_of_flow_invariant
    {τ_mon : Type*} [AddMonoid τ_mon] [TopologicalSpace τ_mon] (ϕ : Flow τ_mon E)
    {S : Set E} (hS : Convex ℝ S) (hinv : IsInvariant ϕ S) {y₀ : E} (hy₀ : y₀ ∈ S)
    {N : ℕ} [NeZero N] (times : Fin N → τ_mon) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (fun j ↦ ϕ (times j) y₀) κ t ∈ S :=
  openShape_mem_of_convex hS (fun j ↦ hinv (times j) hy₀) hκ t

/-- Closed-shape counterpart of `ConstructiveShape.openShape_mem_of_flow_invariant` for landmarks
sampled along an orbit of a continuous semiflow or flow in a convex invariant set $S \subseteq E$.
-/
theorem closedShape_mem_of_flow_invariant
    {τ_mon : Type*} [AddMonoid τ_mon] [TopologicalSpace τ_mon] (ϕ : Flow τ_mon E)
    {S : Set E} (hS : Convex ℝ S) (hinv : IsInvariant ϕ S) {y₀ : E} (hy₀ : y₀ ∈ S)
    {N : ℕ} [NeZero N] (times : Fin N → τ_mon) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape N (fun j ↦ ϕ (times j) y₀) κ t ∈ S :=
  closedShape_mem_of_convex hS (fun j ↦ hinv (times j) hy₀) hκ t

/-- If $S \subseteq E$ is convex and forward-invariant under an ordered-time flow
$\phi : \mathrm{Flow}\,\tau_{\mathrm{mon}}\,E$, then open $\kappa$-shapes over landmarks sampled at
nonnegative times from $y_0 \in S$ remain in $S$ for all $\kappa > 0$. -/
theorem openShape_mem_of_flow_forwardInvariant
    {τ_mon : Type*} [AddMonoid τ_mon] [Preorder τ_mon] [TopologicalSpace τ_mon]
    (ϕ : Flow τ_mon E) {S : Set E} (hS : Convex ℝ S) (hinv : IsForwardInvariant ϕ S)
    {y₀ : E} (hy₀ : y₀ ∈ S) {N : ℕ} [NeZero N] {times : Fin N → τ_mon}
    (htimes : ∀ j, 0 ≤ times j) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (fun j ↦ ϕ (times j) y₀) κ t ∈ S :=
  openShape_mem_of_convex hS (fun j ↦ hinv (htimes j) hy₀) hκ t

/-- Closed-shape counterpart of `ConstructiveShape.openShape_mem_of_flow_forwardInvariant` for
landmarks sampled at nonnegative times in a convex forward-invariant set $S \subseteq E$. -/
theorem closedShape_mem_of_flow_forwardInvariant
    {τ_mon : Type*} [AddMonoid τ_mon] [Preorder τ_mon] [TopologicalSpace τ_mon]
    (ϕ : Flow τ_mon E) {S : Set E} (hS : Convex ℝ S) (hinv : IsForwardInvariant ϕ S)
    {y₀ : E} (hy₀ : y₀ ∈ S) {N : ℕ} [NeZero N] {times : Fin N → τ_mon}
    (htimes : ∀ j, 0 ≤ times j) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape N (fun j ↦ ϕ (times j) y₀) κ t ∈ S :=
  closedShape_mem_of_convex hS (fun j ↦ hinv (htimes j) hy₀) hκ t

end FlowViability

section DiscreteAndEulerViability

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every forward-Euler landmark remains in $S \subseteq E$ whenever $y \mapsto y + \delta F(y)$
maps $S$ into $S$ and $r_0 \in S$. -/
theorem eulerLandmarks_mem_of_mapsTo {F : E → E} {δ : ℝ} {r₀ : E} {N : ℕ} {S : Set E}
    (hF : Set.MapsTo (eulerStep F δ) S S) (hr₀ : r₀ ∈ S) (j : Fin N) :
    eulerLandmarks F δ r₀ N j ∈ S := by
  rw [eulerLandmarks_apply]
  exact hF.iterate j.1 hr₀

/-- If $S \subseteq E$ is convex and invariant under $G : E \to E$, then for $y_0 \in S$,
$N \neq 0$, and $\kappa > 0$, `openShape N (discreteMapLandmarks G y₀ N) κ` stays in $S$. -/
theorem openShape_discreteMapLandmarks_mem {G : E → E} {S : Set E}
    (hS : Convex ℝ S) (hG : Set.MapsTo G S S) {y₀ : E} (hy₀ : y₀ ∈ S)
    (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (discreteMapLandmarks G y₀ N) κ t ∈ S :=
  openShape_mem_of_convex hS (discreteMapLandmarks_mem_of_mapsTo hG hy₀) hκ t

/-- If $S \subseteq E$ is convex and invariant under $G : E \to E$, then for $y_0 \in S$,
$N \neq 0$, and $\kappa > 0$, `closedShape N (discreteMapLandmarks G y₀ N) κ` stays in $S$. -/
theorem closedShape_discreteMapLandmarks_mem {G : E → E} {S : Set E}
    (hS : Convex ℝ S) (hG : Set.MapsTo G S S) {y₀ : E} (hy₀ : y₀ ∈ S)
    (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape N (discreteMapLandmarks G y₀ N) κ t ∈ S :=
  closedShape_mem_of_convex hS (discreteMapLandmarks_mem_of_mapsTo hG hy₀) hκ t

/-- If $S \subseteq E$ is convex and preserved by $y \mapsto y + \delta F(y)$, then for $r_0 \in S$,
$N \neq 0$, and $\kappa > 0$, `openShape N (eulerLandmarks F δ r₀ N) κ` stays in $S$. -/
theorem openShape_eulerLandmarks_mem {F : E → E} {δ : ℝ} {S : Set E}
    (hS : Convex ℝ S) (hF : Set.MapsTo (eulerStep F δ) S S) {r₀ : E} (hr₀ : r₀ ∈ S)
    (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (eulerLandmarks F δ r₀ N) κ t ∈ S :=
  openShape_mem_of_convex hS (eulerLandmarks_mem_of_mapsTo hF hr₀) hκ t

/-- If $S \subseteq E$ is convex and preserved by $y \mapsto y + \delta F(y)$, then for $r_0 \in S$,
$N \neq 0$, and $\kappa > 0$, `closedShape N (eulerLandmarks F δ r₀ N) κ` stays in $S$. -/
theorem closedShape_eulerLandmarks_mem {F : E → E} {δ : ℝ} {S : Set E}
    (hS : Convex ℝ S) (hF : Set.MapsTo (eulerStep F δ) S S) {r₀ : E} (hr₀ : r₀ ∈ S)
    (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape N (eulerLandmarks F δ r₀ N) κ t ∈ S :=
  closedShape_mem_of_convex hS (eulerLandmarks_mem_of_mapsTo hF hr₀) hκ t

end DiscreteAndEulerViability

/-! ### 3. Planar Harmonic Periodic-Orbit Period Analysis and Counterexample -/

private lemma euclid2_eq_smul_basis (x y : ℝ) :
    euclid2 x y = x • euclid2 1 0 + y • euclid2 0 1 := by
  rw [euclid2_smul, euclid2_smul, euclid2_add]
  ring_nf

private lemma euclid2_proj_eq (p : EuclideanSpace ℝ (Fin 2)) :
    euclid2 (p 0) (p 1) = p := by
  ext i; fin_cases i
  · exact euclid2_apply_zero (p 0) (p 1)
  · exact euclid2_apply_one (p 0) (p 1)

/-- The planar linear harmonic vector field $p \mapsto (-2\pi p_1, 2\pi p_0)$ is smooth ($C^\infty$)
on $\mathbb{R}^2$. -/
theorem contDiff_harmonicField : ContDiff ℝ ⊤ harmonicField := by
  let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (euclid2 1 0)
  let l1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (euclid2 0 1)
  have hl0 (p : EuclideanSpace ℝ (Fin 2)) : l0 p = p 0 := by
    simp [l0, PiLp.inner_apply, Fin.sum_univ_two]
  have hl1 (p : EuclideanSpace ℝ (Fin 2)) : l1 p = p 1 := by
    simp [l1, PiLp.inner_apply, Fin.sum_univ_two]
  have hfun : harmonicField = fun p ↦
      (-2 * Real.pi * l1 p) • euclid2 1 0 + (2 * Real.pi * l0 p) • euclid2 0 1 := by
    funext p; rw [harmonicField_apply, hl0, hl1, ← euclid2_eq_smul_basis]
  rw [hfun]
  exact ((contDiff_const.mul l1.contDiff).smul contDiff_const).add
    ((contDiff_const.mul l0.contDiff).smul contDiff_const)

/-- Two times $t_1, t_2 \in \mathbb{R}$ map to the same point along
`ConstructiveShape.unitCircleOrbit` if and only if $t_1 - t_2$ is an integer, establishing that
$T = 1$ is the fundamental positive period of `ConstructiveShape.unitCircleOrbit`. -/
theorem minimalPeriod_unitCircleOrbit (t₁ t₂ : ℝ) :
    unitCircleOrbit t₁ = unitCircleOrbit t₂ ↔ ∃ k : ℤ, t₁ - t₂ = k := by
  constructor
  · intro h
    have h0 : Real.cos (2 * Real.pi * t₁) = Real.cos (2 * Real.pi * t₂) := by
      simpa only [unitCircleOrbit_apply, euclid2_apply_zero] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 : Real.sin (2 * Real.pi * t₁) = Real.sin (2 * Real.pi * t₂) := by
      simpa only [unitCircleOrbit_apply, euclid2_apply_one] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hcos : Real.cos (2 * Real.pi * (t₁ - t₂)) = 1 := by
      rw [show 2 * Real.pi * (t₁ - t₂) = 2 * Real.pi * t₁ - 2 * Real.pi * t₂ by ring,
        Real.cos_sub, h0, h1, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (2 * Real.pi * (t₁ - t₂))).mp hcos
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact ⟨k, mul_left_cancel₀ hpi (by linarith)⟩
  · rintro ⟨k, hk⟩
    rw [show t₁ = t₂ + k * (1 : ℝ) by linarith]
    exact periodic_unitCircleOrbit.int_mul k t₂

/-- `ConstructiveShape.unitCircleOrbit` has no period strictly between $0$ and $1$. -/
theorem not_periodic_unitCircleOrbit_of_mem_Ioo {T : ℝ} (hT : T ∈ Set.Ioo 0 1) :
    ¬ Function.Periodic unitCircleOrbit T := by
  intro hper
  have heq : unitCircleOrbit T = unitCircleOrbit 0 := by simpa using hper 0
  obtain ⟨k, hk⟩ := (minimalPeriod_unitCircleOrbit T 0).mp heq
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [hT.1])
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hT.2])
  omega

/-- Each of the three landmarks in `ConstructiveShape.unitCircleThreeLandmarks` lies in the image of
$[0, 1]$ under `ConstructiveShape.unitCircleOrbit`. -/
theorem unitCircleThreeLandmarks_mem_image_Icc (j : Fin 3) :
    unitCircleThreeLandmarks j ∈ unitCircleOrbit '' Set.Icc 0 1 := by
  rw [unitCircleThreeLandmarks_def]
  fin_cases j
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  · exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Every landmark in `ConstructiveShape.unitCircleThreeLandmarks` belongs to
$\mathrm{range}(\mathrm{unitCircleOrbit})$. -/
theorem unitCircleThreeLandmarks_mem_range (j : Fin 3) :
    unitCircleThreeLandmarks j ∈ Set.range unitCircleOrbit :=
  Set.image_subset_range unitCircleOrbit (Set.Icc 0 1) (unitCircleThreeLandmarks_mem_image_Icc j)

/-- The three landmarks $((1, 0), (0, 1), (-1, 0))$ in `ConstructiveShape.unitCircleThreeLandmarks`
are pairwise distinct. -/
theorem injective_unitCircleThreeLandmarks : Function.Injective unitCircleThreeLandmarks := by
  have hx : ∀ j : Fin 3, unitCircleThreeLandmarks j 0 = ![1, 0, -1] j := by
    intro j; fin_cases j <;> simp
  intro i j hij
  have h0 : (![1, 0, -1] : Fin 3 → ℝ) i = ![1, 0, -1] j := by rw [← hx i, ← hx j, hij]
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h0

/-- The three landmarks $((1, 0), (0, 1), (-1, 0))$ in `ConstructiveShape.unitCircleThreeLandmarks`
are affinely independent (non-collinear) in $\mathbb{R}^2$. -/
theorem affineIndependent_unitCircleThreeLandmarks :
    AffineIndependent ℝ unitCircleThreeLandmarks := by
  rw [affineIndependent_iff]
  intro s w hw hsum i hi
  classical
  let w' : Fin 3 → ℝ := fun j ↦ if j ∈ s then w j else 0
  have hw'_sum : ∑ j : Fin 3, w' j = 0 := by simpa [w', Finset.sum_ite_mem] using hw
  have hw'_vec : ∑ j : Fin 3, w' j • unitCircleThreeLandmarks j = 0 := by
    have hite : (∑ j : Fin 3, if j ∈ s then w j • unitCircleThreeLandmarks j else 0) =
        ∑ j ∈ s, w j • unitCircleThreeLandmarks j := by simp [Finset.sum_ite_mem]
    rw [← hsum, ← hite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [w']; split_ifs <;> simp
  have hc0 : w' 0 - w' 2 = 0 := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw'_vec
    rw [Fin.sum_univ_three] at h
    simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitCircleThreeLandmarks_zero, unitCircleThreeLandmarks_one, unitCircleThreeLandmarks_two,
      euclid2_apply_zero, WithLp.ofLp_zero, Pi.zero_apply] at h
    linarith
  have hc1 : w' 1 = 0 := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw'_vec
    rw [Fin.sum_univ_three] at h
    simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitCircleThreeLandmarks_zero, unitCircleThreeLandmarks_one, unitCircleThreeLandmarks_two,
      euclid2_apply_one, WithLp.ofLp_zero, Pi.zero_apply] at h
    linarith
  rw [Fin.sum_univ_three] at hw'_sum
  have hw'0 : w' 0 = 0 := by linarith
  have hw'2 : w' 2 = 0 := by linarith
  have hw'i : w' i = 0 := by fin_cases i <;> assumption
  simpa [w', hi] using hw'i

/-- For every $\kappa > 0$, the vertical coordinate of `closedShape 3 unitCircleThreeLandmarks κ`
is strictly larger at $t = 0 + 1$ than at $t = 0$. -/
theorem closedShape_unitCircleThreeLandmarks_lt_at_one {κ : ℝ} (hκ : 0 < κ) :
    closedShape 3 unitCircleThreeLandmarks κ 0 1 <
      closedShape 3 unitCircleThreeLandmarks κ (0 + 1) 1 := by
  rw [zero_add, closedShape_euclid_apply, closedShape_euclid_apply,
    closedShape_eq_div_sum_piKappa, closedShape_eq_div_sum_piKappa]
  simp only [smul_eq_mul]
  have hden_pos : 0 < ∑ j : Fin 3, piKappa κ ((0 : ℝ) - j) (1 / 2) (3 : ℕ) :=
    sum_piKappa_half_pos 3 hκ 0
  have hden_eq : (∑ j : Fin 3, piKappa κ ((1 : ℝ) - j) (1 / 2) (3 : ℕ)) =
      ∑ j : Fin 3, piKappa κ ((0 : ℝ) - j) (1 / 2) (3 : ℕ) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have hper : piKappa κ ((-2 : ℝ) + 3) (1 / 2) 3 = piKappa κ (-2 : ℝ) (1 / 2) 3 :=
      piKappa_periodic κ (1 / 2) 3 (-2)
    have harg1 : (-2 : ℝ) + 3 = 1 := by norm_num
    have h12 : (1 : ℝ) - 2 = -1 := by norm_num
    simp only [sub_zero, sub_self, zero_sub, h12]
    rw [harg1] at hper; rw [hper]; ring
  have hnum0 : (∑ j : Fin 3, piKappa κ ((0 : ℝ) - j) (1 / 2) (3 : ℕ) *
      unitCircleThreeLandmarks j 1) = piKappa κ (-1) (1 / 2) (3 : ℕ) := by
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, sub_zero,
      unitCircleThreeLandmarks_zero, euclid2_apply_one, mul_zero, Fin.val_one, Nat.cast_one,
      zero_sub, unitCircleThreeLandmarks_one, mul_one, zero_add, Fin.val_two, Nat.cast_ofNat,
      unitCircleThreeLandmarks_two, add_zero]
  have hnum1 : (∑ j : Fin 3, piKappa κ ((1 : ℝ) - j) (1 / 2) (3 : ℕ) *
      unitCircleThreeLandmarks j 1) = piKappa κ 0 (1 / 2) (3 : ℕ) := by
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, sub_zero,
      unitCircleThreeLandmarks_zero, euclid2_apply_one, mul_zero, Fin.val_one, Nat.cast_one,
      sub_self, unitCircleThreeLandmarks_one, mul_one, zero_add, Fin.val_two, Nat.cast_ofNat,
      unitCircleThreeLandmarks_two, add_zero]
  rw [hden_eq, hnum0, hnum1]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hden_pos)
  rw [piKappa_neg_left, piKappa_apply, piKappa_apply]
  have hy_pos : 0 < Real.sin (Real.pi * (1 / 2) / (3 : ℕ)) := sin_pi_div_two_nat_pos 3
  have hsin0 : Real.sin (Real.pi * 0 / ((3 : ℕ) : ℝ)) = 0 := by simp
  have hsin1_pos : 0 < Real.sin (Real.pi * 1 / ((3 : ℕ) : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [hsin0]
  exact (bKappa_lt_bKappa_iff_abs_lt hκ hy_pos).mpr
    (by rw [abs_zero, abs_of_pos hsin1_pos]; exact hsin1_pos)

/-- For every $\kappa > 0$, `closedShape 3 unitCircleThreeLandmarks κ` takes distinct values at
$t = 0 + 1$ and $t = 0$, despite all three landmarks lying on `unitCircleOrbit`. -/
theorem closedShape_unitCircleThreeLandmarks_ne_at_one {κ : ℝ} (hκ : 0 < κ) :
    closedShape 3 unitCircleThreeLandmarks κ (0 + 1) ≠
      closedShape 3 unitCircleThreeLandmarks κ 0 :=
  fun heq ↦ (closedShape_unitCircleThreeLandmarks_lt_at_one hκ).ne'
    (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)

/-- For every $\kappa > 0$, the closed $\kappa$-shape over `unitCircleThreeLandmarks` is not
periodic with the dynamical period $T = 1$ of `ConstructiveShape.unitCircleOrbit`. -/
theorem not_periodic_closedShape_unitCircleThreeLandmarks {κ : ℝ} (hκ : 0 < κ) :
    ¬ Function.Periodic (closedShape 3 unitCircleThreeLandmarks κ) 1 :=
  fun hper ↦ closedShape_unitCircleThreeLandmarks_ne_at_one hκ (hper 0)

/-- Existence of a smooth planar autonomous vector field $F$, a global forward ODE solution $y$ of
$F$ with fundamental positive period $T > 0$, and $N = 3$ distinct non-collinear landmarks $r$ on
$\mathrm{range}(y)$ such that `closedShape 3 r κ` fails to have period $T$ for every $\kappa > 0$.
-/
theorem exists_periodic_ode_orbit_not_periodic_closedShape :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (y : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) (r : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ F ∧ ODE.IsGlobalForwardODESol F Set.univ (y 0) y ∧ 0 < T ∧
      Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
      Function.Injective r ∧ AffineIndependent ℝ r ∧ (∀ j, r j ∈ Set.range y) ∧
      ∀ κ > 0, ¬ Function.Periodic (closedShape 3 r κ) T := by
  refine ⟨harmonicField, unitCircleOrbit, 1, unitCircleThreeLandmarks, contDiff_harmonicField, ?_,
    zero_lt_one, periodic_unitCircleOrbit, fun _ hT' ↦ not_periodic_unitCircleOrbit_of_mem_Ioo hT',
    injective_unitCircleThreeLandmarks, affineIndependent_unitCircleThreeLandmarks,
    unitCircleThreeLandmarks_mem_range,
    fun _ hκ ↦ not_periodic_closedShape_unitCircleThreeLandmarks hκ⟩
  have hy0 : unitCircleOrbit 0 = euclid2 1 0 := by simp [unitCircleOrbit_apply]
  rw [hy0]
  exact isGlobalForwardODESol_unitCircleOrbit

/-! ### 4. Repaired Periodic-Orbit Shape Embeddings (`closedShape` and `rescaledClosedShape`) -/

private lemma range_eq_image_Icc_add_of_periodic {X : Type*} {y : ℝ → X} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic y T) (s : ℝ) :
    Set.range y = y '' Set.Icc s (s + T) := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_range y (Set.Icc s (s + T)))
  rintro _ ⟨u, rfl⟩
  let k : ℤ := ⌊(u - s) / T⌋
  refine ⟨u - k * T, ⟨?_, ?_⟩, ?_⟩
  · have hle : (k : ℝ) * T ≤ u - s := (le_div_iff₀ hT).mp (Int.floor_le ((u - s) / T))
    linarith
  · have hlt : u - s < ((k : ℝ) + 1) * T :=
      (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((u - s) / T))
    linarith
  · simpa [sub_add_cancel] using (hper.int_mul k (u - k * T)).symm

private lemma range_eq_image_Icc_of_periodic {X : Type*} {y : ℝ → X} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic y T) : Set.range y = y '' Set.Icc 0 T := by
  simpa only [zero_add] using range_eq_image_Icc_add_of_periodic hT hper 0

/-- For any periodic trajectory $y : \mathbb{R} \to \mathbb{R}^D$ of period $T > 0$, any $N \neq 0$
landmarks $r_j$ sampled on $\mathrm{range}(y)$, and any $\kappa > 0$, the direct closed shape
`closedShape N r κ` has period $N$ and lies in $\mathrm{conv}(\mathrm{range}(r))$,
$\mathrm{conv}(\mathrm{range}(y))$, and $\mathrm{conv}(y([0, T]))$. -/
theorem closedShape_periodic_nat_and_mem_convexHull_of_periodic_orbit {D N : ℕ} [NeZero N]
    {y : ℝ → EuclideanSpace ℝ (Fin D)} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic y T)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, r j ∈ Set.range y) {κ : ℝ} (hκ : 0 < κ) :
    Function.Periodic (closedShape N r κ) N ∧
      (∀ t > 0, closedShape N r κ t ∈ convexHull ℝ (Set.range r)) ∧
      (∀ t : ℝ, closedShape N r κ t ∈ convexHull ℝ (Set.range r) ∧
        closedShape N r κ t ∈ convexHull ℝ (Set.range y) ∧
        closedShape N r κ t ∈ convexHull ℝ (y '' Set.Icc 0 T)) := by
  have hsub_range : Set.range r ⊆ Set.range y := Set.range_subset_iff.mpr hr
  have hrange_eq : Set.range y = y '' Set.Icc 0 T := range_eq_image_Icc_of_periodic hT hper
  refine ⟨closedShape_periodic N r κ, fun t _ ↦ closedShape_mem_convexHull N r hκ t, fun t ↦ ?_⟩
  have hmem : closedShape N r κ t ∈ convexHull ℝ (Set.range r) :=
    closedShape_mem_convexHull N r hκ t
  refine ⟨hmem, convexHull_mono hsub_range hmem, ?_⟩
  rw [← hrange_eq]
  exact convexHull_mono hsub_range hmem

/-- Specialization of `closedShape` periodic-orbit confinement to a `Flow.PeriodicTrajectory` of a
continuous real flow $\phi$ on $\mathbb{R}^D$: for $N \neq 0$ landmarks $r_j$ on
$\mathrm{orbit}(\phi, \gamma.\mathrm{point})$ and $\kappa > 0$, `closedShape N r κ` has period $N$
and lies in $\mathrm{conv}(\mathrm{range}(r))$ and
$\mathrm{conv}((\cdot \mapsto \phi(\cdot, \gamma.\mathrm{point}))([0, \gamma.\mathrm{period}]))$. -/
theorem closedShape_periodic_nat_and_mem_convexHull_of_periodicTrajectory {D N : ℕ} [NeZero N]
    {ϕ : Flow ℝ (EuclideanSpace ℝ (Fin D))} (γ : Flow.PeriodicTrajectory ϕ)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, r j ∈ ϕ.orbit γ.point)
    {κ : ℝ} (hκ : 0 < κ) :
    Function.Periodic (closedShape N r κ) N ∧
      (∀ t : ℝ, closedShape N r κ t ∈ convexHull ℝ (Set.range r) ∧
        closedShape N r κ t ∈ convexHull ℝ (ϕ.orbit γ.point) ∧
        closedShape N r κ t ∈
          convexHull ℝ ((fun s ↦ ϕ s γ.point) '' Set.Icc 0 γ.period)) := by
  have hper : Function.Periodic (fun s ↦ ϕ s γ.point) γ.period := fun s ↦ by
    dsimp only; rw [ϕ.map_add, γ.apply_period]
  have hr' : ∀ j, r j ∈ Set.range (fun s ↦ ϕ s γ.point) := by
    simpa only [ϕ.orbit_eq_range] using hr
  obtain ⟨hp, _, hmem⟩ :=
    closedShape_periodic_nat_and_mem_convexHull_of_periodic_orbit γ.period_pos hper hr' hκ
  refine ⟨hp, fun t ↦ ?_⟩
  rw [ϕ.orbit_eq_range]; exact hmem t

section RescaledClosedShape

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Time-reparametrized closed $\kappa$-shape $\mathbf{r}_\kappa(N t / T) =
\mathrm{closedShape}(N, r, \kappa, N t / T)$, rescaling the $N$-landmark cycle to period $T$. -/
noncomputable def rescaledClosedShape (N : ℕ) (T : ℝ) (r : Fin N → E) (κ t : ℝ) : E :=
  closedShape N r κ ((N : ℝ) * t / T)

/-- Function-level definitional formula for `ConstructiveShape.rescaledClosedShape`. -/
theorem rescaledClosedShape_def (N : ℕ) (T : ℝ) (r : Fin N → E) :
    rescaledClosedShape N T r = fun κ t ↦ closedShape N r κ ((N : ℝ) * t / T) := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.rescaledClosedShape`. -/
@[grind =]
theorem rescaledClosedShape_apply (N : ℕ) (T : ℝ) (r : Fin N → E) (κ t : ℝ) :
    rescaledClosedShape N T r κ t = closedShape N r κ ((N : ℝ) * t / T) := rfl

/-- `ConstructiveShape.rescaledClosedShape` vanishes on the identically zero landmark family. -/
@[simp, grind =]
theorem rescaledClosedShape_zero_right (N : ℕ) (T κ t : ℝ) :
    rescaledClosedShape N T (0 : Fin N → E) κ t = 0 := by
  rw [rescaledClosedShape_apply, closedShape_zero_right]

/-- For $N \neq 0$ and $\kappa > 0$, `ConstructiveShape.rescaledClosedShape` of a constant landmark
family equals that constant vector. -/
@[simp]
theorem rescaledClosedShape_const (N : ℕ) [NeZero N] (T : ℝ) (c : E) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : rescaledClosedShape N T (fun _ ↦ c) κ t = c := by
  rw [rescaledClosedShape_apply, closedShape_const N c hκ]

/-- For every nonzero target period $T \neq 0$, `ConstructiveShape.rescaledClosedShape N T r κ` is
periodic in $t$ with period $T$. -/
theorem rescaledClosedShape_periodic (N : ℕ) {T : ℝ} (hT : T ≠ 0) (r : Fin N → E) (κ : ℝ) :
    Function.Periodic (rescaledClosedShape N T r κ) T := by
  intro t
  rw [rescaledClosedShape_apply, rescaledClosedShape_apply,
    show (N : ℝ) * (t + T) / T = (N : ℝ) * t / T + N by field_simp [hT]]
  exact closedShape_periodic N r κ ((N : ℝ) * t / T)

/-- Integer-multiple shift invariance $\mathrm{rescaledClosedShape}(N, T, r, \kappa, t + kT) =
\mathrm{rescaledClosedShape}(N, T, r, \kappa, t)$ for $T \neq 0$ and $k \in \mathbb{Z}$. -/
theorem rescaledClosedShape_add_zsmul (N : ℕ) {T : ℝ} (hT : T ≠ 0) (r : Fin N → E)
    (κ t : ℝ) (k : ℤ) :
    rescaledClosedShape N T r κ (t + k * T) = rescaledClosedShape N T r κ t :=
  (rescaledClosedShape_periodic N hT r κ).int_mul k t

/-- If all $N$ landmarks lie in a convex set $S \subseteq E$, then for $N \neq 0$ and $\kappa > 0$
every point of `ConstructiveShape.rescaledClosedShape` belongs to $S$. -/
theorem rescaledClosedShape_mem_of_convex {N : ℕ} [NeZero N] (T : ℝ) {r : Fin N → E} {S : Set E}
    (hS : Convex ℝ S) (hr : ∀ j, r j ∈ S) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    rescaledClosedShape N T r κ t ∈ S := by
  rw [rescaledClosedShape_apply]
  exact closedShape_mem_of_convex hS hr hκ ((N : ℝ) * t / T)

/-- For $N \neq 0$ and $\kappa > 0$, every point of `ConstructiveShape.rescaledClosedShape` lies in
the convex hull of its landmarks. -/
theorem rescaledClosedShape_mem_convexHull (N : ℕ) [NeZero N] (T : ℝ) (r : Fin N → E)
    {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    rescaledClosedShape N T r κ t ∈ convexHull ℝ (Set.range r) := by
  rw [rescaledClosedShape_apply]
  exact closedShape_mem_convexHull N r hκ ((N : ℝ) * t / T)

end RescaledClosedShape

/-- Coordinate evaluation of `ConstructiveShape.rescaledClosedShape` in $\mathbb{R}^D$. -/
@[simp, grind =]
theorem rescaledClosedShape_euclid_apply {D : ℕ} (N : ℕ) (T : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin D)) (κ t : ℝ) (i : Fin D) :
    rescaledClosedShape N T r κ t i = rescaledClosedShape N T (fun j ↦ r j i) κ t := by
  rw [rescaledClosedShape_apply, rescaledClosedShape_apply, closedShape_euclid_apply]

/-- Time-reparametrized periodic-orbit theorem: if $y : \mathbb{R} \to \mathbb{R}^D$ is periodic
with period $T > 0$ and $N \neq 0$ landmarks $r_j$ are sampled on $y([0, T])$, then for every
$\kappa > 0$, `rescaledClosedShape N T r κ` is periodic with period $T$, stays in
$\mathrm{conv}(\mathrm{range}(r))$ for all $t > 0$ (and all $t \in \mathbb{R}$), and stays inside
$\mathrm{conv}(\mathrm{range}(y))$ and $\mathrm{conv}(y([s, s + T]))$ across every period window
$[s, s + T]$. -/
theorem rescaledClosedShape_periodic_and_mem_convexHull_of_periodic_orbit {D N : ℕ} [NeZero N]
    {y : ℝ → EuclideanSpace ℝ (Fin D)} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic y T)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, r j ∈ y '' Set.Icc 0 T)
    {κ : ℝ} (hκ : 0 < κ) :
    Function.Periodic (rescaledClosedShape N T r κ) T ∧
      (∀ t > 0, rescaledClosedShape N T r κ t ∈ convexHull ℝ (Set.range r)) ∧
      (∀ t : ℝ, rescaledClosedShape N T r κ t ∈ convexHull ℝ (Set.range y) ∧
        ∀ s : ℝ, rescaledClosedShape N T r κ t ∈ convexHull ℝ (y '' Set.Icc s (s + T))) := by
  have hsub_range : Set.range r ⊆ Set.range y :=
    (Set.range_subset_iff.mpr hr).trans (Set.image_subset_range y (Set.Icc 0 T))
  refine ⟨rescaledClosedShape_periodic N hT.ne' r κ,
    fun t _ ↦ rescaledClosedShape_mem_convexHull N T r hκ t, fun t ↦ ?_⟩
  have hmem_range : rescaledClosedShape N T r κ t ∈ convexHull ℝ (Set.range y) :=
    convexHull_mono hsub_range (rescaledClosedShape_mem_convexHull N T r hκ t)
  refine ⟨hmem_range, fun s ↦ ?_⟩
  rwa [← range_eq_image_Icc_add_of_periodic hT hper s]

/-- Specialization of `ConstructiveShape.rescaledClosedShape` to a `Flow.PeriodicTrajectory` of a
continuous real flow $\phi$ on $\mathbb{R}^D$: for $N \neq 0$ landmarks $r_j$ on
$\mathrm{orbit}(\phi, \gamma.\mathrm{point})$ and $\kappa > 0$,
`rescaledClosedShape N γ.period r κ` has period $\gamma.\mathrm{period} > 0$ and remains in
$\mathrm{conv}(\mathrm{range}(r))$ and $\mathrm{conv}(\mathrm{orbit}(\phi, \gamma.\mathrm{point}))$.
-/
theorem rescaledClosedShape_periodic_and_mem_convexHull_of_periodicTrajectory {D N : ℕ} [NeZero N]
    {ϕ : Flow ℝ (EuclideanSpace ℝ (Fin D))} (γ : Flow.PeriodicTrajectory ϕ)
    {r : Fin N → EuclideanSpace ℝ (Fin D)} (hr : ∀ j, r j ∈ ϕ.orbit γ.point)
    {κ : ℝ} (hκ : 0 < κ) :
    Function.Periodic (rescaledClosedShape N γ.period r κ) γ.period ∧
      (∀ t : ℝ, rescaledClosedShape N γ.period r κ t ∈ convexHull ℝ (Set.range r) ∧
        rescaledClosedShape N γ.period r κ t ∈ convexHull ℝ (ϕ.orbit γ.point)) := by
  refine ⟨rescaledClosedShape_periodic N γ.period_pos.ne' r κ, fun t ↦ ?_⟩
  have hmem : rescaledClosedShape N γ.period r κ t ∈ convexHull ℝ (Set.range r) :=
    rescaledClosedShape_mem_convexHull N γ.period r hκ t
  exact ⟨hmem, convexHull_mono (Set.range_subset_iff.mpr hr) hmem⟩

/-! ### 5. Planar Harmonic Flow and Joint Intended-Domain Viability Witness -/

/-- Continuous planar rotation flow $(t, p) \mapsto \mathrm{planarRot}(2\pi t)(p)$ generated by
`ConstructiveShape.harmonicField` on $\mathbb{R}^2$. -/
noncomputable def harmonicFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t p := planarRot (2 * Real.pi * t) p
  cont' := by
    let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (euclid2 1 0)
    let l1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (euclid2 0 1)
    have hl0 (p : EuclideanSpace ℝ (Fin 2)) : l0 p = p 0 := by
      simp [l0, PiLp.inner_apply, Fin.sum_univ_two]
    have hl1 (p : EuclideanSpace ℝ (Fin 2)) : l1 p = p 1 := by
      simp [l1, PiLp.inner_apply, Fin.sum_univ_two]
    have hfun : Function.uncurry (fun t (p : EuclideanSpace ℝ (Fin 2)) ↦
        planarRot (2 * Real.pi * t) p) = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          (Real.cos (2 * Real.pi * q.1) * l0 q.2 - Real.sin (2 * Real.pi * q.1) * l1 q.2) •
            euclid2 1 0 +
          (Real.sin (2 * Real.pi * q.1) * l0 q.2 + Real.cos (2 * Real.pi * q.1) * l1 q.2) •
            euclid2 0 1 := by
      funext ⟨t, p⟩
      rw [Function.uncurry_apply_pair, planarRot_apply, hl0, hl1, ← euclid2_eq_smul_basis]
    rw [hfun]; fun_prop
  map_add' t₁ t₂ p := by
    simp only [planarRot_apply, euclid2_apply_zero, euclid2_apply_one]
    rw [show 2 * Real.pi * (t₁ + t₂) = 2 * Real.pi * t₁ + 2 * Real.pi * t₂ by ring,
      Real.cos_add, Real.sin_add]
    ext i; fin_cases i <;> simp <;> ring
  map_zero' p := by
    simp only [mul_zero, planarRot_apply, Real.cos_zero, one_mul, Real.sin_zero, zero_mul,
      sub_zero, zero_add]
    exact euclid2_proj_eq p

@[simp, grind =]
theorem harmonicFlow_apply (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    harmonicFlow t p = planarRot (2 * Real.pi * t) p := rfl

/-- Evaluating `ConstructiveShape.harmonicFlow` from $(1, 0)$ reproduces
`ConstructiveShape.unitCircleOrbit`. -/
theorem harmonicFlow_euclid2_one_zero (t : ℝ) :
    harmonicFlow t (euclid2 1 0) = unitCircleOrbit t := by
  rw [harmonicFlow_apply, planarRot_apply, unitCircleOrbit_apply]; simp

/-- Every closed disk $\overline{B}(0, R) \subseteq \mathbb{R}^2$ is invariant under
`ConstructiveShape.harmonicFlow`. -/
theorem isInvariant_harmonicFlow_closedBall (R : ℝ) :
    IsInvariant harmonicFlow (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  intro t p hp
  rw [Metric.mem_closedBall, dist_zero_right, harmonicFlow_apply,
    (planarRot (2 * Real.pi * t)).norm_map]
  simpa only [Metric.mem_closedBall, dist_zero_right] using hp

/-- The unit-circle orbit starting at $(1, 0)$ with period $1$ packaged as a
`Flow.PeriodicTrajectory` of `ConstructiveShape.harmonicFlow`. -/
noncomputable def unitCirclePeriodicTrajectory : Flow.PeriodicTrajectory harmonicFlow where
  point := euclid2 1 0
  period := 1
  period_pos := zero_lt_one
  apply_period := by
    rw [harmonicFlow_euclid2_one_zero]
    have hp := periodic_unitCircleOrbit 0
    simpa only [zero_add, unitCircleOrbit_apply, mul_zero, Real.cos_zero, Real.sin_zero] using hp
  exists_apply_ne := by
    refine ⟨1 / 2, fun heq ↦ ?_⟩
    rw [harmonicFlow_euclid2_one_zero, unitCircleOrbit_apply,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, Real.sin_pi] at heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num at h0

@[simp]
theorem point_unitCirclePeriodicTrajectory :
    unitCirclePeriodicTrajectory.point = euclid2 1 0 := rfl

@[simp]
theorem period_unitCirclePeriodicTrajectory :
    unitCirclePeriodicTrajectory.period = 1 := rfl

/-- Joint non-vacuity witness on the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$,
the smooth planar harmonic vector field and flow, the period-$1$ trajectory `unitCircleOrbit`, and
the three non-collinear landmarks `unitCircleThreeLandmarks`, simultaneously verifying convexity,
autonomous ODE positive invariance, continuous flow invariance, fundamental period $1$, open-shape
closed-disk viability, closed-shape convex-hull confinement with period $3$ (and failure of period
$1$), and rescaled closed-shape period $1$ with convex-hull confinement. -/
theorem unitCircle_joint_viability_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    S.Nonempty ∧ Convex ℝ S ∧ ODE.IsPositivelyInvariant harmonicField S ∧
    IsInvariant harmonicFlow S ∧
    ODE.IsGlobalForwardODESol harmonicField Set.univ (euclid2 1 0) unitCircleOrbit ∧
    Function.Periodic unitCircleOrbit 1 ∧
    (∀ T ∈ Set.Ioo 0 1, ¬ Function.Periodic unitCircleOrbit T) ∧
    Function.Injective unitCircleThreeLandmarks ∧
    AffineIndependent ℝ unitCircleThreeLandmarks ∧
    (∀ κ > 0,
      Function.Periodic (closedShape 3 unitCircleThreeLandmarks κ) 3 ∧
      ¬ Function.Periodic (closedShape 3 unitCircleThreeLandmarks κ) 1 ∧
      Function.Periodic (rescaledClosedShape 3 1 unitCircleThreeLandmarks κ) 1 ∧
      ∀ t : ℝ,
        openShape 3 unitCircleThreeLandmarks κ t ∈ S ∧
        closedShape 3 unitCircleThreeLandmarks κ t ∈
          convexHull ℝ (Set.range unitCircleThreeLandmarks) ∧
        rescaledClosedShape 3 1 unitCircleThreeLandmarks κ t ∈
          convexHull ℝ (Set.range unitCircleThreeLandmarks)) := by
  dsimp only
  have hS_conv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    convex_closedBall 0 1
  have hr_eq :
      unitCircleThreeLandmarks = fun j : Fin 3 ↦ unitCircleOrbit (![0, 1 / 4, 1 / 2] j) := by
    ext j i; fin_cases j <;> simp [unitCircleThreeLandmarks_def]
  have hτ_nonneg : ∀ j : Fin 3, (0 : ℝ) ≤ ![0, 1 / 4, 1 / 2] j := by
    intro j; fin_cases j <;> norm_num
  have hy0_mem : euclid2 1 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa [unitCircleOrbit_apply] using unitCircleOrbit_mem_closedBall 0
  refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, hS_conv,
    isPositivelyInvariant_harmonicField_closedBall 1, isInvariant_harmonicFlow_closedBall 1,
    isGlobalForwardODESol_unitCircleOrbit, periodic_unitCircleOrbit,
    fun _ hT ↦ not_periodic_unitCircleOrbit_of_mem_Ioo hT,
    injective_unitCircleThreeLandmarks, affineIndependent_unitCircleThreeLandmarks,
    fun κ hκ ↦ ⟨closedShape_periodic 3 unitCircleThreeLandmarks κ,
      not_periodic_closedShape_unitCircleThreeLandmarks hκ,
      rescaledClosedShape_periodic 3 one_ne_zero unitCircleThreeLandmarks κ,
      fun t ↦ ⟨?_, closedShape_mem_convexHull 3 unitCircleThreeLandmarks hκ t,
        rescaledClosedShape_mem_convexHull 3 1 unitCircleThreeLandmarks hκ t⟩⟩⟩
  rw [hr_eq]
  exact openShape_mem_of_ode_positivelyInvariant hS_conv
    (isPositivelyInvariant_harmonicField_closedBall 1) isGlobalForwardODESol_unitCircleOrbit
    hy0_mem hτ_nonneg hκ t

end Papers.arxiv_2106_13709
