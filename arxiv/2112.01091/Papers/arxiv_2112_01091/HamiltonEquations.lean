module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01091.BulkHamiltonian

/-!
# Hamilton's Equations, the Hydrodynamic PDE, Stationary Profiles, and Attractors

This module formalizes Hamilton's equations of motion, the macroscopic hydrodynamic PDE,
stationary elliptic profiles, and attractor profiles from Section 2 and Section 4 of Angèle
Bouley and Claudio Landim, *Thermodynamics of nonequilibrium driven
diffusive systems in weak contact with boundary reservoirs* (`arXiv:2112.01091v2`):

1. **Hamilton's equations and hydrodynamic PDE** (`SolvesHamiltonEqs`, `SolvesHydrodynamicEq`):
   the classical system $\partial_t u = \delta \mathcal{H} / \delta F$,
   $\partial_t F = -\delta \mathcal{H} / \delta \rho$ with weak-contact boundary conditions, and
   the equivalence `solvesHamiltonEqs_zero_iff` showing $(u(t), 0)$ solves Hamilton's equations iff
   $u$ solves the hydrodynamic equation `\eqref{3-08}` / `\eqref{3-08b}`.
2. **Stationary and attractor profiles** (`IsStationaryProfile`, `IsAttractorProfile`): the
   stationary elliptic system `\eqref{3-09}`, constant-in-time solutions
   (`IsStationaryProfile.solvesHydrodynamicEq`, `solvesHydrodynamicEq_const_iff`), and global
   attractivity `\eqref{3-10}`.

## Main declarations

* `Papers.arxiv_2112_01091.SolvesHamiltonEqs`,
  `Papers.arxiv_2112_01091.SolvesHydrodynamicEq`,
  `Papers.arxiv_2112_01091.IsStationaryProfile`,
  `Papers.arxiv_2112_01091.IsAttractorProfile`.
* `Papers.arxiv_2112_01091.solvesHamiltonEqs_zero_iff`,
  `Papers.arxiv_2112_01091.SolvesHydrodynamicEq.solvesHamiltonEqs_zero`,
  `Papers.arxiv_2112_01091.IsStationaryProfile.solvesHydrodynamicEq`,
  `Papers.arxiv_2112_01091.solvesHydrodynamicEq_const_iff`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec0}`, lines 358–448)
  and Section 4 (`\label{sec3}`, lines 946–961):
  - Hamilton's equations (lines 360–401) — `SolvesHamiltonEqs`.
  - `\eqref{3-08}`, `\eqref{3-08b}` — `SolvesHydrodynamicEq`, `solvesHamiltonEqs_zero_iff`,
    `SolvesHydrodynamicEq.solvesHamiltonEqs_zero`.
  - `\eqref{3-09}`, `\eqref{3-10}` — `IsStationaryProfile`, `IsAttractorProfile`,
    `IsStationaryProfile.solvesHydrodynamicEq`, `solvesHydrodynamicEq_const_iff`.

## Formalization Notes

None for Hamilton's equations and the hydrodynamic PDE of Section 2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2112_01091

variable {d : ℕ}

/-- Classical solution predicate for Hamilton's equations of motion (Section 2, lines 360–401)
on a time set `I` with possibly time-dependent driving `(E, λ)`:
`∂_t u = δℋ / δF`, `∂_t F = -δℋ / δρ`, together with the Robin-type boundary conditions
`(J_{E(t)}(u(t)) + 2 σ(u(t)) ∇F(t)) · n = -δℋ^{bd}_{λ(t)} / δF (u(t), F(t))` and
`D(u(t)) ∇F(t) · n = δℋ^{bd}_{λ(t)} / δρ (u(t), F(t))`. -/
def SolvesHamiltonEqs (M : DiffusiveMedium d)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (u F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ M.domain,
    HasDerivAt (fun s ↦ u s x) (bulkHamiltonianDerivF M (E t) (u t) (F t) x) t) ∧
  (∀ t ∈ I, ∀ x ∈ M.domain,
    HasDerivAt (fun s ↦ F s x) (-bulkHamiltonianDerivRho M (E t) (u t) (F t) x) t) ∧
  (∀ t ∈ I, ∀ y ∈ frontier M.domain,
    ⟪current M (E t) (u t) y +
        (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (u t y)) (∇ (F t) y),
      outerUnitNormal M.domain y⟫_ℝ = -bdHamiltonianDerivF M (lam t) (u t) (F t) y) ∧
  (∀ t ∈ I, ∀ y ∈ frontier M.domain,
    ⟪Matrix.toEuclideanLin (M.diffusivity (u t y)) (∇ (F t) y),
      outerUnitNormal M.domain y⟫_ℝ = bdHamiltonianDerivRho M (lam t) (u t) (F t) y)

/-- Definitional expansion of `SolvesHamiltonEqs`. -/
theorem solvesHamiltonEqs_def (M : DiffusiveMedium d)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (u F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesHamiltonEqs M E lam I u F =
      ((∀ t ∈ I, ∀ x ∈ M.domain,
        HasDerivAt (fun s ↦ u s x) (bulkHamiltonianDerivF M (E t) (u t) (F t) x) t) ∧
      (∀ t ∈ I, ∀ x ∈ M.domain,
        HasDerivAt (fun s ↦ F s x) (-bulkHamiltonianDerivRho M (E t) (u t) (F t) x) t) ∧
      (∀ t ∈ I, ∀ y ∈ frontier M.domain,
        ⟪current M (E t) (u t) y +
            (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (u t y)) (∇ (F t) y),
          outerUnitNormal M.domain y⟫_ℝ = -bdHamiltonianDerivF M (lam t) (u t) (F t) y) ∧
      (∀ t ∈ I, ∀ y ∈ frontier M.domain,
        ⟪Matrix.toEuclideanLin (M.diffusivity (u t y)) (∇ (F t) y),
          outerUnitNormal M.domain y⟫_ℝ = bdHamiltonianDerivRho M (lam t) (u t) (F t) y)) :=
  rfl

/-- Characterization of `SolvesHamiltonEqs`. -/
@[simp, grind =]
theorem solvesHamiltonEqs_iff {M : DiffusiveMedium d}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {u F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesHamiltonEqs M E lam I u F ↔
      (∀ t ∈ I, ∀ x ∈ M.domain,
        HasDerivAt (fun s ↦ u s x) (bulkHamiltonianDerivF M (E t) (u t) (F t) x) t) ∧
      (∀ t ∈ I, ∀ x ∈ M.domain,
        HasDerivAt (fun s ↦ F s x) (-bulkHamiltonianDerivRho M (E t) (u t) (F t) x) t) ∧
      (∀ t ∈ I, ∀ y ∈ frontier M.domain,
        ⟪current M (E t) (u t) y +
            (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (u t y)) (∇ (F t) y),
          outerUnitNormal M.domain y⟫_ℝ = -bdHamiltonianDerivF M (lam t) (u t) (F t) y) ∧
      (∀ t ∈ I, ∀ y ∈ frontier M.domain,
        ⟪Matrix.toEuclideanLin (M.diffusivity (u t y)) (∇ (F t) y),
          outerUnitNormal M.domain y⟫_ℝ = bdHamiltonianDerivRho M (lam t) (u t) (F t) y) :=
  Iff.rfl

/-- Classical solution predicate for the hydrodynamic equation `\eqref{3-08}` / `\eqref{3-08b}`:
`∂_t u + ∇ · J_{E(t)}(u) = 0` on `M.domain` and
`J_{E(t)}(u) · n = -δℋ^{bd}_{λ(t)} / δF (u, 0)` on `∂Ω`. -/
def SolvesHydrodynamicEq (M : DiffusiveMedium d)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ M.domain,
    HasDerivAt (fun s ↦ u s x) (-(divergence (current M (E t) (u t)) x)) t) ∧
  (∀ t ∈ I, ∀ y ∈ frontier M.domain,
    ⟪current M (E t) (u t) y, outerUnitNormal M.domain y⟫_ℝ =
      -bdHamiltonianDerivF M (lam t) (u t) 0 y)

/-- Definitional expansion of `SolvesHydrodynamicEq`. -/
theorem solvesHydrodynamicEq_def (M : DiffusiveMedium d)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesHydrodynamicEq M E lam I u =
      ((∀ t ∈ I, ∀ x ∈ M.domain,
        HasDerivAt (fun s ↦ u s x) (-(divergence (current M (E t) (u t)) x)) t) ∧
      (∀ t ∈ I, ∀ y ∈ frontier M.domain,
        ⟪current M (E t) (u t) y, outerUnitNormal M.domain y⟫_ℝ =
          -bdHamiltonianDerivF M (lam t) (u t) 0 y)) :=
  rfl

/-- Characterization of `SolvesHydrodynamicEq`. -/
@[simp, grind =]
theorem solvesHydrodynamicEq_iff {M : DiffusiveMedium d}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesHydrodynamicEq M E lam I u ↔
      (∀ t ∈ I, ∀ x ∈ M.domain,
        HasDerivAt (fun s ↦ u s x) (-(divergence (current M (E t) (u t)) x)) t) ∧
      (∀ t ∈ I, ∀ y ∈ frontier M.domain,
        ⟪current M (E t) (u t) y, outerUnitNormal M.domain y⟫_ℝ =
          -bdHamiltonianDerivF M (lam t) (u t) 0 y) :=
  Iff.rfl

/-- Zero-momentum characterization (Section 2, `\eqref{3-08}`): the pair `(u(t), 0)` solves
Hamilton's equations iff `u` solves the hydrodynamic equation. -/
theorem solvesHamiltonEqs_zero_iff (M : DiffusiveMedium d)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesHamiltonEqs M E lam I u 0 ↔ SolvesHydrodynamicEq M E lam I u := by
  have hzero : (∇ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) = 0 := gradient_const' 0
  have hb : ∀ t x,
      bulkHamiltonianDerivF M (E t) (u t) ((0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) t) x =
        -(divergence (current M (E t) (u t)) x) := fun t x ↦ by
    rw [bulkHamiltonianDerivF_def]
    have h0 : (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) t = 0 := rfl
    simp only [h0, hzero, Pi.zero_apply, map_zero, smul_zero, add_zero]
  have hcur : ∀ t y,
      current M (E t) (u t) y +
        (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (u t y))
          (∇ ((0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) t) y) =
        current M (E t) (u t) y := fun t y ↦ by
    have h0 : (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) t = 0 := rfl
    simp only [h0, hzero, Pi.zero_apply, map_zero, smul_zero, add_zero]
  simp only [solvesHamiltonEqs_iff, solvesHydrodynamicEq_iff, hb, hcur]
  constructor
  · rintro ⟨h1, _, h3, _⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun t _ x _ ↦ ?_, h3, fun t _ y _ ↦ ?_⟩
    · have h0 : (fun s : ℝ ↦ (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) s x) = fun _ ↦ 0 := rfl
      rw [h0]
      have h0' : (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) t = 0 := rfl
      rw [h0', bulkHamiltonianDerivRho_zero, neg_zero]
      exact hasDerivAt_const t 0
    · have h0' : (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) t = 0 := rfl
      rw [h0']
      simp only [hzero, Pi.zero_apply, map_zero, inner_zero_left, bdHamiltonianDerivRho_zero]

/-- If `u` solves the hydrodynamic equation, then `(u, 0)` solves Hamilton's equations. -/
theorem SolvesHydrodynamicEq.solvesHamiltonEqs_zero {M : DiffusiveMedium d}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : SolvesHydrodynamicEq M E lam I u) :
    SolvesHamiltonEqs M E lam I u 0 :=
  (solvesHamiltonEqs_zero_iff M E lam I u).mpr hu

/-- Stationary elliptic profile `\eqref{3-09}` for time-independent driving `(E, λ)`:
`∇ · J_E(ρ) = 0` on `M.domain` and `J_E(ρ) · n = -δℋ^{bd}_λ / δF (ρ, 0)` on `∂Ω`. -/
def IsStationaryProfile (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ M.domain, divergence (current M E rho) x = 0) ∧
  (∀ y ∈ frontier M.domain,
    ⟪current M E rho y, outerUnitNormal M.domain y⟫_ℝ = -bdHamiltonianDerivF M lam rho 0 y)

/-- Definitional expansion of `IsStationaryProfile`. -/
theorem isStationaryProfile_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStationaryProfile M E lam rho =
      ((∀ x ∈ M.domain, divergence (current M E rho) x = 0) ∧
      (∀ y ∈ frontier M.domain,
        ⟪current M E rho y, outerUnitNormal M.domain y⟫_ℝ = -bdHamiltonianDerivF M lam rho 0 y)) :=
  rfl

/-- Characterization of `IsStationaryProfile`. -/
@[simp, grind =]
theorem isStationaryProfile_iff {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rho : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStationaryProfile M E lam rho ↔
      (∀ x ∈ M.domain, divergence (current M E rho) x = 0) ∧
      (∀ y ∈ frontier M.domain,
        ⟪current M E rho y, outerUnitNormal M.domain y⟫_ℝ = -bdHamiltonianDerivF M lam rho 0 y) :=
  Iff.rfl

/-- A stationary profile gives a constant-in-time solution of the hydrodynamic equation. -/
theorem IsStationaryProfile.solvesHydrodynamicEq {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rho : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstat : IsStationaryProfile M E lam rho) (I : Set ℝ) :
    SolvesHydrodynamicEq M (fun _ ↦ E) (fun _ ↦ lam) I (fun _ ↦ rho) := by
  refine ⟨fun t _ x hx ↦ ?_, fun _ _ y hy ↦ hstat.2 y hy⟩
  rw [hstat.1 x hx, neg_zero]
  exact hasDerivAt_const t (rho x)

/-- Constant-in-time functions solve `\eqref{3-08}` on a nonempty time set iff `ρ` satisfies
`\eqref{3-09}`. -/
theorem solvesHydrodynamicEq_const_iff {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rho : EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : I.Nonempty) :
    SolvesHydrodynamicEq M (fun _ ↦ E) (fun _ ↦ lam) I (fun _ ↦ rho) ↔
      IsStationaryProfile M E lam rho := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t₀, ht₀⟩ := hI
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ h2 t₀ ht₀ y hy⟩
    have huniq := (h1 t₀ ht₀ x hx).unique (hasDerivAt_const t₀ (rho x))
    linarith
  · intro hstat
    exact hstat.solvesHydrodynamicEq I

/-- Attractor property `\eqref{3-10}` for a stationary profile `\bar{ρ}_{E, λ}` relative to a
solution operator `sol` sending each admissible `C²` initial datum `γ` to a trajectory solving
the hydrodynamic equation on `(0, ∞)` and converging pointwise to `\bar{ρ}_{E, λ}` as
`t → +∞`. -/
def IsAttractorProfile (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (sol : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoBar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsStationaryProfile M E lam rhoBar ∧
  ∀ gamma : EuclideanSpace ℝ (Fin d) → ℝ, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen U → closure M.domain ⊆ U → ContDiffOn ℝ 2 gamma U →
    MapsTo gamma U M.densityRange →
    sol gamma 0 = gamma ∧
    SolvesHydrodynamicEq M (fun _ ↦ E) (fun _ ↦ lam) (Set.Ioi 0) (sol gamma) ∧
    ∀ x ∈ M.domain, Tendsto (fun t ↦ sol gamma t x) atTop (𝓝 (rhoBar x))

/-- Definitional expansion of `IsAttractorProfile`. -/
theorem isAttractorProfile_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (sol : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (rhoBar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAttractorProfile M E lam sol rhoBar =
      (IsStationaryProfile M E lam rhoBar ∧
      ∀ gamma : EuclideanSpace ℝ (Fin d) → ℝ, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen U → closure M.domain ⊆ U → ContDiffOn ℝ 2 gamma U →
        MapsTo gamma U M.densityRange →
        sol gamma 0 = gamma ∧
        SolvesHydrodynamicEq M (fun _ ↦ E) (fun _ ↦ lam) (Set.Ioi 0) (sol gamma) ∧
        ∀ x ∈ M.domain, Tendsto (fun t ↦ sol gamma t x) atTop (𝓝 (rhoBar x))) :=
  rfl

/-- Characterization of `IsAttractorProfile`. -/
@[simp, grind =]
theorem isAttractorProfile_iff {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {sol : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAttractorProfile M E lam sol rhoBar ↔
      IsStationaryProfile M E lam rhoBar ∧
      ∀ gamma : EuclideanSpace ℝ (Fin d) → ℝ, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen U → closure M.domain ⊆ U → ContDiffOn ℝ 2 gamma U →
        MapsTo gamma U M.densityRange →
        sol gamma 0 = gamma ∧
        SolvesHydrodynamicEq M (fun _ ↦ E) (fun _ ↦ lam) (Set.Ioi 0) (sol gamma) ∧
        ∀ x ∈ M.domain, Tendsto (fun t ↦ sol gamma t x) atTop (𝓝 (rhoBar x)) :=
  Iff.rfl

end Papers.arxiv_2112_01091

end
